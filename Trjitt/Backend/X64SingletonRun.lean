import Trjitt.Backend.X64WinProbeSite

/-!
# The stub of a lone window access on x86-64, instruction by instruction

`emitSingleton` serves a slice whose only window operation is its first one. It is called with the guest
address in `rdx` and the fault pc and block refund packed in `rcx`, the refund `low` too large. `lone_run`: it comes back with a host
pointer in `rdx`, from the region table or the guessed region entry (`WinPtr`) or from the translation helper, or it stands behind
`add rsp, 8` of its fault path with the block debit returned.

The helper is a parameter (`HelperAt`), so loads and stores share the proof; a store may call the host.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout
open Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64Adequacy (KX.mov32ri)
open Trjitt.Backend.X64OpSimSlow (Reach oreach_of_exec LoadsAt StoresAt returned_anyTop)
open Trjitt.Backend.X64WinProbeSite (tables_of_fastFrame codeK_at)
open Trjitt.Backend.X64CallKit (Item ItemsAt)
open Trjitt.Backend.CodeSep (X64BytesAt)
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Emit.X64Stepper

/-! ## 1. The translation helper, for loads and stores -/

/-- The code at image offset `T` translates an address for an access of `W` bytes: it returns the host
    pointer or 0 in `rax`, possibly under a new layout of guest memory, and `Q` relates them. Under `vk` it
    leaves the vector registers alone. With the meter below 0 it may refuse: 0, whatever the guest does there. -/
def HelperAt (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (cfg : AgaveConfig) (img : ByteArray) (T W : Nat)
    (vk : Prop) (Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top : Nat) (va : UInt64),
    232 ≤ hi →
    Entry a.profile.feat env s hi W → CallbackReady a.profile.feat env hi top s →
    s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = va.toBitVec →
    CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
    GuestMapped ver a.profile.feat env HL m s policy → HL.Servable a.profile.feat env m s →
    TablesHold ver cfg env top s.proc.mm.mem →
    Reach a H s (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
      HL'.flatPtr = HL.flatPtr ∧ HL'.Servable a.profile.feat env m s' ∧
      GuestMapped ver a.profile.feat env HL' m s' policy ∧ TablesHold ver cfg env top s'.proc.mm.mem ∧
      (res ≠ 0 → vk → s'.cpu.vec = s.cpu.vec ∧ HL' = HL) ∧
      (Q HL' m va res s' ∨ res = 0 ∧ (s.cpu.gpr.get x64Cu).toInt < 0))

section Helper

variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {cfg : AgaveConfig} {img : ByteArray} {T : Nat}

/-- A successful singleton load may have refreshed its layout and the
window tables. The caller keeps only the XMM words specified in Returned. -/
theorem helper_load_oracle {policy : HostLayout → GuestMem → Prop}
    {H : HostCallContract ver a.profile env sys policy} (h : LoadsAt a H cfg img T) (w : MemWidth) :
    HelperAt a H cfg img T w.bytes.toNat False
      (fun HL' m va res s' => LoadTranslated ver a.profile.feat cfg env HL' m w va res s' policy) := by
  intro HL m s hi top va room E C rip ax load hm sv tab
  refine X64Arch.OReach.mono (h.scalar HL m s hi top w va room E C rip ax load hm sv) ?_
  rintro u ⟨L, res, ret, _, flat, srv, mapped, refresh, out⟩
  exact ⟨L, res, ret, flat, srv, mapped, refresh tab, fun _ => False.elim, out⟩

#trjitt_verify_axioms helper_load_oracle

theorem helper_load (h : LoadsAt a H cfg img T) (w : MemWidth) :
    HelperAt a H cfg img T w.bytes.toNat True
      (fun HL' m va res s' => LoadTranslated ver a.profile.feat cfg env HL' m w va res s') := by
  intro HL m s hi top va h232 hE hC hrip hax hload hm hsv htab
  have hbel := hC.below
  have htop := hC.room
  cases hl : m.loadWithCfg cfg w va with
  | some v =>
    refine oreach_of_exec ((h.hit HL m s hi env.stack.len w va v hl hE (by have := hE.top; omega)
      hrip hax hload hm).mono ?_)
    rintro s' ⟨res, R, hvec, hchk, LT⟩
    refine ⟨HL, res, returned_anyTop R, rfl, hsv.frame R.pkru hchk (fun _ => rfl) rfl, LT.mapped,
      ?_, fun _ _ => ⟨hvec, rfl⟩, .inl LT⟩
    exact TablesHold.of_bytes hE.env htop hm LT.mapped rfl rfl (fun x hx => by
      unfold TableBytes at hx
      exact R.frames x (by omega) (by omega) (by unfold TableBytes; omega)) htab
  | none =>
    refine X64Arch.OReach.mono (h.run HL m s hi top w.bytes.toNat va h232 hE hC hrip hax hload hm
      hsv) ?_
    rintro s' ⟨HL', res, R, -, hflat, hsv', hm', htab', hout | ⟨h0, hlow⟩⟩
    rotate_left
    · exact ⟨HL', res, R, hflat, hsv', hm', htab' htab, fun hne => absurd h0 hne, .inr ⟨h0, hlow⟩⟩
    have LT := loadTranslated_of_out hm' h.gaps hout
    have h0 := LT.fault hl
    exact ⟨HL', res, R, hflat, hsv', hm', htab' htab, fun hne => absurd h0 hne, .inl LT⟩

theorem helper_store (h : StoresAt a H cfg img T) (w : MemWidth) (v : UInt64) :
    HelperAt a H cfg img T w.bytes.toNat False
      (fun HL' m va res s' => Translated ver a.profile.feat cfg env HL' m w va v res s') := by
  intro HL m s hi top va _ hE hC hrip hax hload hm hsv htab
  refine X64Arch.OReach.mono (h HL m s hi top w va v hE hC hrip hax hload hm hsv htab) ?_
  rintro s' ⟨HL', res, R, ST | SR, ht⟩
  · exact ⟨HL', res, R, ST.flat, ST.serv hsv, ST.trans.mapped, ht, fun _ => False.elim, .inl ST.trans⟩
  · obtain ⟨hlow, h0, hL, hsv', hm'⟩ := SR
    exact ⟨HL, res, R, rfl, hsv' hsv, hm', ht, fun _ => False.elim, .inr ⟨h0, hlow⟩⟩

end Helper

/-! ## 2. The code -/

/-- From behind the guessed entry to the refund on the meter, `low` too large. -/
def askHead : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.pop64 rcx), .ins (movqXmmFromGprBytes 6 rcx),
   .ins (Trjitt.Emit.X64Encoder.shift32imm .shr rcx 22), .ins (alu64rr .add x64Cu rcx)]

/-- The call of the helper and the test of its answer. -/
def askTail (span helper : UInt32) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rr rax rdx), .ins (Trjitt.Emit.X64Encoder.mov32ri rcx span),
   .rel [0xE8#8] helper, .ins (movqGprFromXmmBytes rcx 6), .ins (Trjitt.Emit.X64Encoder.test64rr rax rax)]

/-- What the packed refund is too large by goes off the meter, or comes back on it. -/
def lowItems (low : UInt32) (op : X64AluOp) : List Item := X64CallKit.optIns (low == 0) (alu64ri32 op x64Cu (Int32.ofUInt32 low))

/-- From behind the guessed entry to the test of the helper's answer. -/
def askItems (low span helper : UInt32) : List Item := askHead ++ (lowItems low .sub ++ askTail span helper)

/-- The way back with a translated pointer: take the block debit again. -/
def doneItems (low : UInt32) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rr rdx rax), .ins (Trjitt.Emit.X64Encoder.shift32imm .shr rcx 22),
   .ins (alu64rr .sub x64Cu rcx)] ++ (lowItems low .add ++ [.ins Trjitt.Emit.X64Encoder.ret])

/-- The stub in the image: the lookup from `A`, the return of a hit behind it, the miss path at `M`, which
    first tries the guessed region entry, its branch from `K` to the way back at `J` or the fault path at `N`. -/
structure LoneCode (img : ByteArray) (off : UInt32 → Nat) (d : Int32) (wr : Bool) (low span helper : UInt32)
    (A B D F M J N : Nat) : Prop where
  look : ProbeLookCode (fun k bs => X64BytesAt img k (bs.map byteToU8)) rdx rcx d span A B D F M
  ret  : X64BytesAt img (F + (add64rm rdx rcx d).length + (Trjitt.Emit.X64Encoder.pop64 rcx).length)
           (Trjitt.Emit.X64Encoder.ret.map byteToU8)
  tries : ItemsAt img off M (tryItems wr span rdx rcx)
  ask  : ItemsAt img off (M + tryEnd wr span) (askItems low span helper)
  je   : JccP (fun k bs => X64BytesAt img k (bs.map byteToU8))
           (M + tryEnd wr span + X64CallKit.itemsLen (askItems low span helper))
           .e J N
  done : ItemsAt img off J (doneItems low)
  drop : X64BytesAt img N ((alu64ri32 .add rsp 8).map byteToU8)

/-! ## 3. The run -/

/-- What the stub keeps, from its first instruction in `s` to `t`, whether or not the host was called. -/
structure After (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL HL' : HostLayout)
    (m : GuestMem) (hp top : Nat) (img : ByteArray) (vk : Prop) (s t : State)
    (policy : HostLayout → GuestMem → Prop := X64HostOracle.TableOk) : Prop where
  tf     : t.cpu.rflags.tf = false
  ac     : t.cpu.rflags.ac = false
  df     : t.cpu.rflags.df = false
  shstk  : t.thread.shstk = none
  rsp    : t.cpu.gpr.get rsp = Addr.add env.stack.base (hp + 8)
  pkru   : t.cpu.pkru = s.cpu.pkru
  env_ok : EnvOk feat env t
  flat   : HL'.flatPtr = HL.flatPtr
  serv   : HL'.Servable feat env m t
  mapped : GuestMapped ver feat env HL' m t policy
  tables : TablesHold ver cfg env top t.proc.mm.mem
  tramp  : TrampOk feat env t.proc.mm.mem
  codeR  : X86SpanPerm feat s env.code .read → X86SpanPerm feat t env.code .read
  loaded : CodeBuf.LoadedX64 feat t env.code.base img
  frames : ∀ x : Addr, env.stack.base.toNat + hp ≤ x.toNat → x.toNat < env.stack.base.toNat + top + 272 →
             ¬ TableBytes env top x → t.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x
  /-- Under `vk` nothing moved, and the vector registers are kept. -/
  vec    : vk → HL' = HL ∧ ∀ y : Fin 16, y ≠ 6 → xmmLo t y = xmmLo s y

/-- The block refund in the packed argument, which holds `low` more. -/
def packedRefund (low : UInt32) (pk : BitVec 64) : BitVec 64 :=
  ((pk.setWidth 32) >>> 22).setWidth 64 - (Int32.ofUInt32 low).toBitVec.signExtend 64

theorem refund_back (x r l : BitVec 64) : x + (r - l) - r + l = x := by bv_omega

theorem low_zero {low : UInt32} (h : (low == 0) = true) : (Int32.ofUInt32 low).toBitVec.signExtend 64 = 0#64 := by
  rw [eq_of_beq h]; decide +kernel

section Run

variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys policy} {cfg : AgaveConfig} {img : ByteArray}
  {HL : HostLayout} {m : GuestMem} {s : State} {hp top T A B D F M J N : Nat}
  {vk : Prop} {Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop}
  {d : Int32} {low span helper : UInt32} {off : UInt32 → Nat}

/-- How the stub ends. -/
inductive LoneEnd (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout)
    (m : GuestMem) (hp top : Nat) (img : ByteArray) (low : UInt32) (span : Nat) (wr : Bool) (N : Nat) (va : UInt64) (vk : Prop)
    (Q : HostLayout → GuestMem → UInt64 → BitVec 64 → State → Prop) (s t : State)
    (policy : HostLayout → GuestMem → Prop := X64HostOracle.TableOk) : Prop
  /-- Back at the call site with the window's pointer. -/
  | hit (h : After ver cfg feat env HL HL m hp top img vk s t policy)
      (rip : t.cpu.rip = rd64 s.proc.mm.mem (Addr.add env.stack.base hp))
      (keep : Keep [rax, rcx, rdx, rsp] s.cpu.gpr t.cpu.gpr)
      (win : WinPtr HL m va.toNat span wr (t.cpu.gpr.get rdx))
  /-- Back at the call site with a pointer that is good for this access. -/
  | done (HL' : HostLayout) (u : State) (h : After ver cfg feat env HL HL' m hp top img vk s t policy)
      (rip : t.cpu.rip = rd64 s.proc.mm.mem (Addr.add env.stack.base hp))
      (keep : Keep [rax, rcx, rdx, rsp] s.cpu.gpr t.cpu.gpr)
      (ne : t.cpu.gpr.get rdx ≠ 0) (q : Q HL' m va (t.cpu.gpr.get rdx) u)
      (mem : t.proc.mm.mem = u.proc.mm.mem) (pkru : t.cpu.pkru = u.cpu.pkru)
  /-- On the fault path, behind `add rsp, 8`: the address in `rdx`, the packed argument in `rcx`, and the
      block refund returned to the meter. The guest's access fails, or the meter is below 0. -/
  | fault (HL' : HostLayout) (u : State) (h : After ver cfg feat env HL HL' m hp top img False s t policy)
      (rip : t.cpu.rip = Addr.add env.code.base (N + (alu64ri32 .add rsp 8).length))
      (keep : Keep [rax, rcx, rsp, x64Cu] s.cpu.gpr t.cpu.gpr)
      (packed : t.cpu.gpr.get rcx = s.cpu.gpr.get rcx)
      (cu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + packedRefund low (s.cpu.gpr.get rcx))
      (q : Q HL' m va 0 u ∨ (t.cpu.gpr.get x64Cu).toInt < 0)

theorem after_of_fast {hi : Nat} {t : State} (hE : ProbeEntry ver cfg a.profile.feat env HL m s hp top policy)
    (hsv : HL.Servable a.profile.feat env m s) (htr : TrampOk a.profile.feat env s.proc.mm.mem)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img) (hlen : img.size ≤ env.code.len)
    (hhi : hi ≤ hp) (htf : t.cpu.rflags.tf = false) (hac : t.cpu.rflags.ac = false)
    (hdf : t.cpu.rflags.df = false) (hss : t.thread.shstk = none)
    (hsp : t.cpu.gpr.get rsp = Addr.add env.stack.base (hp + 8)) (hpk : t.cpu.pkru = s.cpu.pkru)
    (hf : MemFrame (FastW env hi) s.proc.mm.mem t.proc.mm.mem) (hv : t.cpu.vec = s.cpu.vec) :
    After ver cfg a.profile.feat env HL HL m hp top img vk s t policy := by
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have hdis := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  have hm := mapped_of_frame hE.mapped henv (show hi ≤ env.stack.len by omega) hpk hf
  exact
    { tf := htf, ac := hac, df := hdf, shstk := hss, rsp := hsp, pkru := hpk
      env_ok := envOk_of_frame henv hpk hf
      flat := rfl
      serv := hsv.frame hpk hf.check (fun _ => rfl) rfl
      mapped := hm
      tables := tables_of_fastFrame henv (by omega) htop hE.mapped hpk hf hE.tables
      tramp := by
        refine TrampOk.of_eq (hf.rd64 fun i hi' => ?_) htr
        have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
          span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i) (by show 0xB0 + i ≤ 0x918; omega)
        show ¬ FastW env hi (Addr.add (Addr.add env.ctx 0xB0) i)
        rw [addr_add_add]
        unfold FastW StackBelow
        omega
      codeR := spanPerm_frame hpk hf.check
      loaded := loaded_of_frame henv (by omega) hlen hpk hf hload
      frames := fun x h1 h2 _ => hf.read x (by unfold FastW StackBelow; omega)
      vec := fun _ => ⟨rfl, fun y _ => by unfold xmmLo; rw [hv]⟩ }

/-- The same behind the helper, which returned in `u`: `t` has the memory of `u`. -/
theorem after_of_returned {HL' : HostLayout} {res : BitVec 64} {s5 u t : State}
    (hE : ProbeEntry ver cfg a.profile.feat env HL m s hp top policy)
    (htr : TrampOk a.profile.feat env s.proc.mm.mem)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img) (hlen : img.size ≤ env.code.len)
    (hpk5 : s5.cpu.pkru = s.cpu.pkru) (hf : MemFrame (FastW env hp) s.proc.mm.mem s5.proc.mm.mem)
    (R : Returned a.profile.feat env (hp - 8) top s5 res u) (hflat : HL'.flatPtr = HL.flatPtr)
    (hsv : HL'.Servable a.profile.feat env m u) (hm : GuestMapped ver a.profile.feat env HL' m u policy)
    (htab : TablesHold ver cfg env top u.proc.mm.mem)
    (htf : t.cpu.rflags.tf = false) (hac : t.cpu.rflags.ac = false)
    (hdf : t.cpu.rflags.df = false) (hss : t.thread.shstk = none)
    (hsp : t.cpu.gpr.get rsp = Addr.add env.stack.base (hp + 8)) (hpk : t.cpu.pkru = u.cpu.pkru)
    (hmem : t.proc.mm.mem = u.proc.mm.mem) (hv : t.cpu.vec = u.cpu.vec) (hvu : vk → u.cpu.vec = s5.cpu.vec ∧ HL' = HL)
    (hv5 : s5.cpu.vec = vecSetXmmLo s.cpu.vec 6 (s.cpu.gpr.get rcx)) :
    After ver cfg a.profile.feat env HL HL' m hp top img vk s t policy := by
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have hdis := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  have hl5 := loaded_of_frame henv (by omega) hlen hpk5 hf hload
  have hchk : ∀ (feat : Features) (pk : BitVec 32) (acc : Access) (x : Addr),
      t.proc.mm.mem.check feat pk acc x = u.proc.mm.mem.check feat pk acc x := fun _ _ _ _ => by rw [hmem]
  exact
    { tf := htf, ac := hac, df := hdf, shstk := hss, rsp := hsp
      pkru := hpk.trans (R.pkru.trans hpk5)
      env_ok := envOk_of_sameMem R.env_ok hmem hpk
      flat := hflat
      serv := hsv.frame hpk hchk (fun _ => rfl) rfl
      mapped := hm.frame R.env_ok hpk hchk (fun _ _ => by rw [hmem])
      tables := by rw [hmem]; exact htab
      tramp := by
        rw [hmem]
        refine R.tramp (TrampOk.of_eq (hf.rd64 fun i hi' => ?_) htr)
        have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
          span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i) (by show 0xB0 + i ≤ 0x918; omega)
        show ¬ FastW env hp (Addr.add (Addr.add env.ctx 0xB0) i)
        rw [addr_add_add]
        unfold FastW StackBelow
        omega
      codeR := fun h => by
        refine spanPerm_frame hpk hchk fun i hi => ?_
        obtain ⟨g1, g2⟩ := spanPerm_frame hpk5 hf.check h i hi
        exact ⟨g1, by rw [R.pkru, (R.code i hi).2]; exact g2⟩
      loaded := fun i hi => by
        obtain ⟨g1, g2, g3⟩ := hl5 i hi
        obtain ⟨k1, k2⟩ := R.code i (by omega)
        exact ⟨g1, by rw [hpk, hmem, R.pkru, k2]; exact g2, by rw [hmem]; exact k1.trans g3⟩
      frames := fun x h1 h2 h3 => by
        rw [hmem]
        exact (R.frames x (by omega) (by omega) h3).trans (hf.read x (by unfold FastW StackBelow; omega))
      vec := fun h => ⟨(hvu h).2, fun y hy => by
        unfold xmmLo
        rw [hv, (hvu h).1, hv5]
        rw [vecSetXmmLo_ne _ hy]⟩ }

/-- Behind the refund. -/
def headEnd (M : Nat) : Nat :=
  M + (Trjitt.Emit.X64Encoder.pop64 rcx).length + 5 + (Trjitt.Emit.X64Encoder.shift32imm .shr rcx 22).length + 3

/-- Where the helper returns to. -/
def askRet (M : Nat) (low span : UInt32) : Nat :=
  headEnd M + X64CallKit.itemsLen (lowItems low .sub) + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5

theorem askHead_end (M : Nat) : M + X64CallKit.itemsLen askHead = headEnd M := by
  have e1 : (movqXmmFromGprBytes 6 rcx).length = 5 := by decide +kernel
  have e3 : (alu64rr .add x64Cu rcx).length = 3 := by decide +kernel
  simp only [askHead, X64CallKit.itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, e1, e3, headEnd]
  omega

theorem askItems_end (M : Nat) (low span helper : UInt32) :
    M + X64CallKit.itemsLen (askItems low span helper) = askRet M low span + 5 + 3 := by
  have e2 : (movqGprFromXmmBytes rcx 6).length = 5 := by decide +kernel
  have e4 : (Trjitt.Emit.X64Encoder.mov64rr rax rdx).length = 3 := by decide +kernel
  have e5 : (Trjitt.Emit.X64Encoder.test64rr rax rax).length = 3 := by decide +kernel
  have e6 : [0xE8#8].length = 1 := rfl
  have e7 : X64CallKit.itemsLen (askTail span helper) = 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5 + 5 + 3 := by
    simp only [askTail, X64CallKit.itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, e2, e4, e5, e6]
    omega
  unfold askItems askRet
  rw [X64OpSimCall.itemsLen_append, X64OpSimCall.itemsLen_append, ← Nat.add_assoc, askHead_end, e7]
  omega

/-- The items of the call in the image. -/
theorem askTail_at {M : Nat} (C : ItemsAt img off M (askItems low span helper)) :
    ItemsAt img off M askHead ∧ ItemsAt img off (headEnd M) (lowItems low .sub) ∧
      ItemsAt img off (headEnd M + X64CallKit.itemsLen (lowItems low .sub)) (askTail span helper) := by
  unfold askItems at C
  obtain ⟨c1, c2⟩ := X64CallKit.itemsAt_append.mp C
  rw [askHead_end] at c2
  obtain ⟨c2, c3⟩ := X64CallKit.itemsAt_append.mp c2
  exact ⟨c1, c2, c3⟩

/-- `sub r15, low` or `add r15, low`, left out when `low` is 0. -/
theorem low_run {X : Act} {s' : State} {e : Addr} {k o : Nat} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    {vs : List (BitVec 64)} (op : X64AluOp) (hop : op = .sub ∨ op = .add)
    (h : Run X s' ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs)
    (c : low ≠ 0 → CodeK a.profile.feat X (Addr.add e k) (alu64ri32 op x64Cu (Int32.ofUInt32 low))) :
    ExecReach a.profile s' (fun t => ∃ cf' zf', Run X t
      ⟨Addr.add e (k + X64CallKit.itemsLen (lowItems low op)), g.set x64Cu (if op = .sub
        then g.get x64Cu - (Int32.ofUInt32 low).toBitVec.signExtend 64 else g.get x64Cu + (Int32.ofUInt32 low).toBitVec.signExtend 64),
        mem, vec, cf', zf'⟩ o vs) := by
  by_cases h0 : (low == 0) = true
  · refine ExecReach.refl ⟨cf, zf, ?_⟩
    have e1 : lowItems low op = [] := by unfold lowItems X64CallKit.optIns; rw [h0]; rfl
    rw [e1, low_zero h0, BitVec.sub_zero, BitVec.add_zero, ite_self, X64CallKit.gprs_set_get]
    exact h
  · have hc := c fun e => h0 (by rw [e]; rfl)
    have e1 : k + X64CallKit.itemsLen (lowItems low op) = k + (alu64ri32 op x64Cu (Int32.ofUInt32 low)).length := by
      unfold lowItems X64CallKit.optIns; rw [ite_eq_right h0]
      simp only [X64CallKit.itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, Nat.add_zero]
    rw [e1]
    rcases hop with rfl | rfl
    · rw [ite_eq_left rfl]
      exact (ExecReach.of_steps (Run.reg h (K.sub64ri h.is x64Cu _ _ (h.code hc) rfl) (gprs_get_set_ne _ (by decide) _))).mono
        fun t ht => ⟨_, _, ht⟩
    · rw [ite_eq_right (by decide)]
      exact (ExecReach.of_steps (Run.reg h (K.add64ri h.is x64Cu _ _ (h.code hc) rfl) (gprs_get_set_ne _ (by decide) _))).mono
        fun t ht => ⟨_, _, ht⟩

/-- The instruction of `lowItems` where there is one. -/
theorem lowItems_at {k : Nat} {op : X64AluOp} (h : ItemsAt img off k (lowItems low op)) (h0 : low ≠ 0) :
    X64BytesAt img k ((alu64ri32 op x64Cu (Int32.ofUInt32 low)).map byteToU8) := by
  unfold lowItems X64CallKit.optIns at h
  rw [ite_eq_right (by simpa using h0)] at h
  exact h.1

/-- The miss path to the helper's first instruction. -/
theorem ask_run {q : Nat} {va : UInt64} {ov av : BitVec 64} {mem : ZellicX86.Memory} {cf zf : Bool} {s1 : State}
    (henv : EnvOk a.profile.feat env s) (hq : q + 8 ≤ env.stack.len)
    (hlen : img.size ≤ env.code.len) (hsz : img.size < 2 ^ 31) (hin : askRet M low span < img.size)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (C : ItemsAt img off M (askItems low span helper)) (hT : off helper < img.size)
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add env.code.base M,
      pr rdx rcx s.cpu.gpr (Addr.add env.stack.base q) ov av va.toBitVec, mem, s.cpu.vec, cf, zf⟩
      q [s.cpu.gpr.get rcx]) :
    ExecReach a.profile s1 (fun t => ∃ g mem' cf' zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
      ⟨Addr.add env.code.base (off helper), g, mem', vecSetXmmLo s.cpu.vec 6 (s.cpu.gpr.get rcx), cf', zf'⟩
      q [Addr.add env.code.base (askRet M low span)] ∧
      g.get rax = va.toBitVec ∧ g.get rcx = span.toBitVec.setWidth 64 ∧ g.get rdx = va.toBitVec ∧
      g.get x64Cu = s.cpu.gpr.get x64Cu + packedRefund low (s.cpu.gpr.get rcx) ∧
      Keep [rax, rcx, rdx, rsp, x64Cu] s.cpu.gpr g) := by
  have h31 : askRet M low span < 2 ^ 31 := Nat.lt_trans hin hsz
  have hwo : Pair rdx rcx := .inl ⟨rfl, rfl⟩
  have hX : ActOk a.profile.feat ⟨s, FastW env (q + 8), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have code : ∀ {k : Nat} {bs : List Byte}, X64BytesAt img k (bs.map byteToU8) →
      CodeK a.profile.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add env.code.base k) bs :=
    fun h => codeK_at henv hq hload hlen h
  obtain ⟨C1, C2, C3⟩ := askTail_at C
  simp only [askHead, ItemsAt] at C1
  obtain ⟨c1, c2, c3, c4, -⟩ := C1
  simp only [askTail, ItemsAt] at C3
  obtain ⟨c5, c6, c7, -⟩ := C3
  refine ExecReach.trans (ExecReach.of_steps (Run.pop hX h rcx _ (code c1) (by decide) rfl)) fun s2 h2 => ?_
  rw [pr_set_sp hwo, pr_set_o hwo] at h2
  refine ExecReach.trans (ExecReach.of_steps
    (Run.reg h2 (K.movqXmmFromGpr h2.is 6 rcx _ (h2.code (code c2)) rfl) rfl)) fun s3 h3 => ?_
  rw [pr_o hwo] at h3
  refine ExecReach.trans (ExecReach.of_steps
    (Run.regFl h3 (X64CallKit.KY.shr32 h3.is rcx 22 (by decide) (by decide) (h3.code (code c3))) rfl)) ?_
  rintro s4 ⟨_, _, h4⟩
  rw [pr_o hwo, pr_set_o hwo] at h4
  refine ExecReach.trans (ExecReach.of_steps
    (Run.reg h4 (K.add64rr h4.is x64Cu rcx _ (h4.code (code c4)) rfl) rfl)) fun s5' h5' => ?_
  refine ExecReach.trans (low_run (low := low) .sub (.inl rfl) h5' fun h0 => code (lowItems_at C2 h0)) ?_
  rintro s5 ⟨_, _, h5⟩
  rw [ite_eq_left rfl, gprs_get_set_self, gprs_set_set_self] at h5
  refine ExecReach.trans (ExecReach.of_steps
    (Run.reg h5 (K.mov64rr h5.is rax rdx _ (h5.code (code c5)) rfl) rfl)) fun s6 h6 => ?_
  refine ExecReach.trans (ExecReach.of_steps
    (Run.reg h6 (KX.mov32ri h6.is rcx span _ (h6.code (code c6)) rfl) rfl)) fun s7 h7 => ?_
  have hTc : Addr.canonical a.profile.feat.la57 (Addr.add env.code.base (off helper)) = true := (hload _ hT).1
  have hW : ∀ i, i < 8 → FastW env (q + 8) (Addr.add (Addr.add env.stack.base q) i) := fun i hi =>
    Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  refine (ExecReach.of_steps (Run.call hX h7 _ _ (code c7) hW (rel32_target_exact _ _ _ h31 (Nat.lt_trans hT hsz)) hTc)).mono
    fun s8 h8 => ⟨_, _, _, _, h8, rfl, rfl, rfl, ?_, ?_⟩
  · refine Eq.trans (b := s.cpu.gpr.get x64Cu + ((s.cpu.gpr.get rcx).setWidth 32 >>> 22).setWidth 64 -
      (Int32.ofUInt32 low).toBitVec.signExtend 64) rfl ?_
    unfold packedRefund
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5⟩ := hr
    unfold pr
    rw [gprs_get_set_ne _ (Ne.symm n4), gprs_get_set_ne _ (Ne.symm n2), gprs_get_set_ne _ (Ne.symm n1),
      gprs_get_set_ne _ (Ne.symm n5), gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ (Ne.symm n1),
      gprs_get_set_ne _ (Ne.symm n2), gprs_get_set_ne _ (Ne.symm n4)]

/-- **The miss path**: return the refund to the meter, ask the helper, and either take the debit again and
    return, or drop the return address. -/
theorem miss_run {q sp : Nat} {wr : Bool} {va : UInt64} {ov av : BitVec 64} {mem : ZellicX86.Memory}
    {cf zf : Bool} {s1 : State}
    (hE : ProbeEntry ver cfg a.profile.feat env HL m s (q + 8) top policy)
    (hq232 : 232 ≤ q) (hal : (env.stack.base.toNat + q) % 16 = 0)
    (hsv : HL.Servable a.profile.feat env m s) (htr : TrampOk a.profile.feat env s.proc.mm.mem)
    (hs0 : 0 < span.toNat) (hlen : img.size ≤ env.code.len) (hsz : img.size < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (C : LoneCode img off d wr low span helper A B D F M J N) (hT : off helper < img.size)
    (hH : HelperAt a H cfg img (off helper) span.toNat vk Q) (hw : s.cpu.gpr.get rdx = va.toBitVec)
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add env.code.base (M + tryEnd wr span),
      pr rdx rcx s.cpu.gpr (Addr.add env.stack.base q) ov av va.toBitVec, mem, s.cpu.vec, cf, zf⟩
      q [s.cpu.gpr.get rcx]) :
    Reach a H s1 (fun t => LoneEnd ver cfg a.profile.feat env HL m (q + 8) top img low sp wr N va vk Q s t policy) := by
  have henv := hE.env_ok
  have hroom := hE.room
  have hbel := hE.below
  have htop := hE.topIn
  have hje := C.je
  rw [askItems_end] at hje
  have hin : askRet (M + tryEnd wr span) low span + 5 + 3 < img.size := by
    rcases hje with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;>
      · have h1 := hb.1
        rw [List.length_map] at h1
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h1
  refine X64Arch.OReach.trans (oreach_of_exec (ask_run henv (by omega) hlen hsz (by omega) hload C.ask hT h)) ?_
  rintro s8 ⟨g, mem8, cf8, zf8, h8, gax, gcx, gdx, gcu, gk⟩
  have hf8 : MemFrame (FastW env (q + 8)) s.proc.mm.mem s8.proc.mm.mem := by rw [h8.is.mem]; exact h8.frame
  have hk8 : ∀ o, q + 8 ≤ o → o + 8 ≤ env.stack.len →
      rd64 s8.proc.mm.mem (Addr.add env.stack.base o) = rd64 s.proc.mm.mem (Addr.add env.stack.base o) :=
    fun o h1 h2 => hf8.rd64 (fastW_above henv h1 h2)
  have hw0 : rd64 s8.proc.mm.mem (Addr.add env.stack.base q) = Addr.add env.code.base (askRet (M + tryEnd wr span) low span) := by
    rw [h8.is.mem]; exact h8.words 0 (by simp)
  have hE8 : Entry a.profile.feat env s8 q span.toNat :=
    { tf := h8.is.tf, ac := h8.is.ac, df := h8.is.df.trans hE.df, shstk := h8.is.shstk
      rsp := by rw [h8.is.gpr]; exact h8.sp
      room := by omega
      top := by omega
      ctx := by rw [hk8 _ (by omega) (by omega)]; exact hE.ctx
      rcx := by
        rw [h8.is.gpr]
        refine gcx.trans (BitVec.eq_of_toNat_eq ?_)
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
      wpos := hs0
      wlt := span.toNat_lt
      ret := by rw [hw0]; exact (hload _ (by omega)).1
      env := envOk_of_frame henv h8.is.pkru hf8 }
  have hC8 : CallbackReady a.profile.feat env q top s8 :=
    { align := hal
      below := by omega
      room := htop
      entryRsp := (hk8 (q + 64) (by omega) (by omega)).trans hE.entry
      tramp := by
        have hdis := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
        dsimp only at hdis
        refine TrampOk.of_eq (hf8.rd64 fun i hi' => ?_) htr
        have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
          span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i) (by show 0xB0 + i ≤ 0x918; omega)
        show ¬ FastW env (q + 8) (Addr.add (Addr.add env.ctx 0xB0) i)
        rw [addr_add_add]
        unfold FastW StackBelow
        omega }
  have hl8 := loaded_of_frame henv (by omega) hlen h8.is.pkru hf8 hload
  refine X64Arch.OReach.trans (hH HL m s8 q top va hq232 hE8 hC8 h8.is.rip (by rw [h8.is.gpr]; exact gax) hl8
    (mapped_of_frame hE.mapped henv (by omega) h8.is.pkru hf8)
    (hsv.frame h8.is.pkru hf8.check (fun _ => rfl) rfl)
    (tables_of_fastFrame henv (by omega) htop hE.mapped h8.is.pkru hf8 hE.tables)) ?_
  rintro u ⟨HL', res, R, hflat, hsvu, hmu, htab, hvu, hq⟩
  -- back in the stub
  have henvu := R.env_ok
  have hX : ActOk a.profile.feat ⟨u, FastW env (q + 8), env.stack⟩ :=
    ⟨henvu.stack_canon, henvu.stack_read, henvu.stack_write⟩
  have hlu : CodeBuf.LoadedX64 a.profile.feat u env.code.base img := fun i hi => by
    obtain ⟨g1, g2, g3⟩ := hl8 i hi
    obtain ⟨k1, k2⟩ := R.code i (by omega)
    exact ⟨g1, by rw [R.pkru, k2]; exact g2, k1.trans g3⟩
  have code : ∀ {k : Nat} {bs : List Byte}, X64BytesAt img k (bs.map byteToU8) →
      CodeK a.profile.feat ⟨u, FastW env (q + 8), env.stack⟩ (Addr.add env.code.base k) bs :=
    fun h => codeK_at henvu (by omega) hlu hlen h
  have hC := (askTail_at C.ask).2.2
  simp only [askTail, ItemsAt] at hC
  obtain ⟨-, -, -, c8, c9, -⟩ := hC
  have r0 : Run ⟨u, FastW env (q + 8), env.stack⟩ u ⟨Addr.add env.code.base (askRet (M + tryEnd wr span) low span), u.cpu.gpr,
      u.proc.mm.mem, u.cpu.vec, u.cpu.rflags.cf, u.cpu.rflags.zf⟩ (q + 8) [] :=
    Run.resume R.tf R.ac R.shstk henvu.noalias (R.rip.trans hw0) R.rsp (by show q + 8 + 8 * 0 ≤ _; omega)
      (fun i hi => absurd hi (by simp))
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (Run.reg r0 (K.movqGprFromXmm r0.is rcx 6 _ (r0.code (code c8)) rfl) (gprs_get_set_ne _ (by decide) _)))) ?_
  intro u1 r1
  have hx6 : (u.cpu.vec.zmm (xmmOf (6 : Fin 16).val)).setWidth 64 = s.cpu.gpr.get rcx := by
    refine R.xmm6.trans ?_
    unfold xmmLo
    rw [h8.is.vec]
    exact vecSetXmmLo_self _ _ _
  rw [hx6] at r1
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (Run.reg r1 (K.test64rr r1.is rax rax _ (r1.code (code c9)) rfl) rfl))) fun u2 r2 => ?_
  have hax : (u.cpu.gpr.set rcx (s.cpu.gpr.get rcx)).get rax = res :=
    (gprs_get_set_ne _ (by decide) _).trans R.rax
  rw [hax, BitVec.and_self] at r2
  have hall : ∀ r, r ≠ rax → r ≠ rsp → u.cpu.gpr.get r = g.get r := fun r n1 n2 => by
    rw [R.keep r (by simp [n1, n2]), h8.is.gpr]
  have hje' := hje.imp (Q := fun k bs => CodeK a.profile.feat ⟨u, FastW env (q + 8), env.stack⟩
    (Addr.add env.code.base k) bs) (fun k bs h => code h)
  have hsp1 : (u.cpu.gpr.set rcx (s.cpu.gpr.get rcx)).get rsp = Addr.add env.stack.base (q + 8) :=
    (gprs_get_set_ne _ (by decide) _).trans R.rsp
  by_cases hz : res = 0
  · -- the fault path
    subst hz
    have hdl : 0 < (alu64ri32 .add rsp 8).length := by decide +kernel
    have hNin : N < img.size := by
      have h1 := C.drop.1
      rw [List.length_map] at h1
      omega
    refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
      (Run.jcc_taken r2 hje' rfl rfl (hlu _ hNin).1))) fun u3 r3 => ?_
    refine oreach_of_exec (ExecReach.of_steps ((K.add64ri r3.is rsp 8 _ (r3.code (code C.drop)) rfl).mono
      fun t ht => ?_))
    have hsp : t.cpu.gpr.get rsp = Addr.add env.stack.base (q + 8 + 8) := by
      rw [ht.gpr, gprs_get_set_self, hsp1, sext_i32_8]
      exact addr_add_add _ _ _
    have hg : ∀ r, r ≠ rsp → r ≠ rcx → t.cpu.gpr.get r = u.cpu.gpr.get r := fun r n1 n2 => by
      rw [ht.gpr, gprs_get_set_ne _ (Ne.symm n1), gprs_get_set_ne _ (Ne.symm n2)]
    have hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + packedRefund low (s.cpu.gpr.get rcx) := by
      rw [hg _ (by decide) (by decide), hall _ (by decide) (by decide), gcu]
    refine .fault HL' u (after_of_returned hE htr hload hlen h8.is.pkru hf8 R hflat hsvu hmu htab ht.tf ht.ac
      (ht.df.trans R.df) ht.shstk hsp ht.pkru ht.mem ht.vec False.elim h8.is.vec) ht.rip (fun r hr => ?_) ?_ hcu (hq.imp id fun h => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨n1, n2, n3, n4⟩ := hr
      rw [hg r n3 n2, hall r n1 n3]
      by_cases n5 : r = rdx
      · subst n5; exact gdx.trans hw.symm
      · exact gk r (by simp [n1, n2, n3, n4, n5])
    · rw [ht.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_self]
    · rw [hcu, ← gcu]; rw [h8.is.gpr] at h; exact h.2
  · -- the way back
    replace hq := hq.resolve_right fun h => hz h.1
    refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
      (Run.jcc_fall r2 hje' rfl (cc_e_f (beq_eq_false_iff_ne.mpr hz))))) fun u3 r3 => ?_
    have hD := C.done
    unfold doneItems at hD
    obtain ⟨D1, D2⟩ := X64CallKit.itemsAt_append.mp hD
    obtain ⟨D2, D3⟩ := X64CallKit.itemsAt_append.mp D2
    simp only [ItemsAt] at D1 D3
    obtain ⟨d1, d2, d3, -⟩ := D1
    have d4 := D3.1
    refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
      (Run.reg r3 (K.mov64rr r3.is rdx rax _ (r3.code (code d1)) rfl) (gprs_get_set_ne _ (by decide) _)))) ?_
    intro u4 r4
    rw [hax] at r4
    have hcx4 : ((u.cpu.gpr.set rcx (s.cpu.gpr.get rcx)).set rdx res).get rcx = s.cpu.gpr.get rcx := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
    have st5 := X64CallKit.KY.shr32 r4.is rcx 22 (by decide) (by decide) (r4.code (code d2))
    rw [hcx4] at st5
    refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
      (Run.regFl r4 st5 (gprs_get_set_ne _ (by decide) _)))) ?_
    rintro u5 ⟨_, _, r5⟩
    refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
      (Run.reg r5 (K.sub64rr r5.is x64Cu rcx _ (r5.code (code d3)) rfl) (gprs_get_set_ne _ (by decide) _)))) ?_
    intro u6' r6'
    have e3 : ∀ j : Nat, j + X64CallKit.itemsLen [.ins (Trjitt.Emit.X64Encoder.mov64rr rdx rax),
        .ins (Trjitt.Emit.X64Encoder.shift32imm .shr rcx 22), .ins (alu64rr .sub x64Cu rcx)] =
        j + (Trjitt.Emit.X64Encoder.mov64rr rdx rax).length + (Trjitt.Emit.X64Encoder.shift32imm .shr rcx 22).length +
          (alu64rr .sub x64Cu rcx).length := fun j => by
      simp only [X64CallKit.itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len]; omega
    rw [e3] at D2 d4
    refine X64Arch.OReach.trans (oreach_of_exec (low_run (low := low) .add (.inr rfl) r6' fun h0 => code (lowItems_at D2 h0))) ?_
    rintro u6 ⟨_, _, r6⟩
    rw [ite_eq_right (by decide), gprs_get_set_self, gprs_set_set_self] at r6
    have hretW : rd64 u.proc.mm.mem (Addr.add env.stack.base (q + 8)) =
        rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8)) := by
      rw [← hk8 (q + 8) (Nat.le_refl _) (by omega)]
      refine rd64_congr fun i hi => R.frames _ ?_ ?_ ?_ <;>
        (try unfold TableBytes) <;> rw [addr_add_add, span_add_toNat henv.stack_canon (by omega)] <;> omega
    refine oreach_of_exec (ExecReach.of_steps ((Run.ret hX r6 (code d4) (show q + 8 + 8 ≤ env.stack.len by omega)
      (fastW_above henvu (Nat.le_refl _) (by omega)) (by
        show Addr.canonical _ (rd64 u.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true
        rw [hretW]; exact hE.ret)).mono ?_))
    rintro t ⟨ht, -⟩
    have hg : ∀ r, r ≠ rsp → r ≠ rcx → r ≠ rdx → r ≠ x64Cu → t.cpu.gpr.get r = u.cpu.gpr.get r :=
      fun r n1 n2 n3 n4 => by
        rw [ht.gpr, gprs_get_set_ne _ (Ne.symm n1), gprs_get_set_ne _ (Ne.symm n4), gprs_get_set_ne _ (Ne.symm n2),
          gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ (Ne.symm n2)]
    have hdx : t.cpu.gpr.get rdx = res := by
      rw [ht.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_self]
    have hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
      rw [ht.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_self, gprs_get_set_self,
        gprs_get_set_ne _ (show rcx ≠ x64Cu by decide), gprs_get_set_ne _ (show rdx ≠ x64Cu by decide),
        gprs_get_set_ne _ (show rcx ≠ x64Cu by decide), hall _ (by decide) (by decide), gcu]
      exact refund_back _ _ _
    refine .done HL' u (after_of_returned hE htr hload hlen h8.is.pkru hf8 R hflat hsvu hmu htab ht.tf ht.ac
      (ht.df.trans R.df) ht.shstk (by rw [ht.gpr]; dsimp only; rw [gprs_get_set_self]) ht.pkru ht.mem ht.vec (hvu hz) h8.is.vec)
      (ht.rip.trans hretW) (fun r hr => ?_) (by rw [hdx]; exact hz) (by rw [hdx]; exact hq) ht.mem ht.pkru
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4⟩ := hr
    by_cases n5 : r = x64Cu
    · subst n5; exact hcu
    · rw [hg r n4 n2 n3 n5, hall r n1 n4]
      exact gk r (by simp [n1, n2, n3, n4, n5])

/-- **The stub.** Called with the guest address in `rdx`, it ends in one of the three ways of `LoneEnd`. -/
theorem lone_run [X64OpSimWinGuard.WindowBounds policy] {wr : Bool} {va : UInt64}
    (hd : d = if wr then frameOffWrWinTbl else frameOffRoWinTbl)
    (hE : ProbeEntry ver cfg a.profile.feat env HL m s hp top policy)
    (hhp : 240 ≤ hp) (hal : (env.stack.base.toNat + (hp - 8)) % 16 = 0)
    (hsv : HL.Servable a.profile.feat env m s) (htr : TrampOk a.profile.feat env s.proc.mm.mem)
    (hs0 : 0 < span.toNat) (hlen : img.size ≤ env.code.len) (hsz : img.size < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (C : LoneCode img off d wr low span helper A B D F M J N) (hT : off helper < img.size)
    (hH : HelperAt a H cfg img (off helper) span.toNat vk Q)
    (hrip : s.cpu.rip = Addr.add env.code.base A) (hw : s.cpu.gpr.get rdx = va.toBitVec) :
    Reach a H s (fun t => LoneEnd ver cfg a.profile.feat env HL m hp top img low span.toNat wr N va vk Q s t policy) := by
  have hwo : Pair rdx rcx := .inl ⟨rfl, rfl⟩
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have hX : ActOk a.profile.feat ⟨s, FastW env hp, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have code : ∀ {k : Nat} {bs : List Byte}, X64BytesAt img k (bs.map byteToU8) →
      CodeK a.profile.feat ⟨s, FastW env hp, env.stack⟩ (Addr.add env.code.base k) bs :=
    fun h => codeK_at henv (by omega) hload hlen h
  have hMend : M + tryEnd wr span < img.size := by
    have h1 := (askTail_at C.ask).1.1.1
    rw [List.length_map] at h1
    have : 0 < (Trjitt.Emit.X64Encoder.pop64 rcx).length := by decide +kernel
    omega
  have hMin : M < img.size := by omega
  refine X64Arch.OReach.trans (oreach_of_exec (probe_lookup_run hwo hd hE hs0
    (X64WinProbeSite.probeLookCode_imp (fun k bs h => code h) C.look) (hload _ hMin).1 hrip hw)) ?_
  rintro s1 (⟨ov, av, mem, cf, zf, h⟩ | ⟨av, res, mem, cf, h, hW⟩)
  · obtain ⟨q, rfl⟩ : ∃ q, hp = q + 8 := ⟨hp - 8, by have := hE.room; omega⟩
    rw [Nat.add_sub_cancel] at h hal
    have T := (tryCode_of_items hwo C.tries).imp (Q := fun k bs => CodeK a.profile.feat ⟨s, FastW env (q + 8), env.stack⟩
      (Addr.add (Addr.add env.code.base M) k) bs) (fun k bs h => by rw [addr_add_add]; exact code h)
    refine X64Arch.OReach.trans (oreach_of_exec (try_run (HL := HL) hwo henv (by omega) hE.ctx hE.ret hE.mapped
      (by rw [addr_add_add]; exact (hload _ hMend).1) T (by rw [addr_add_zero]; exact h))) ?_
    rintro s2 (⟨av', res, cf', ht, hf, hW⟩ | ⟨cx, av', cf', zf', h2⟩)
    · refine oreach_of_exec (ExecReach.refl ?_)
      refine .hit (after_of_fast hE hsv htr hload hlen (Nat.le_refl _) ht.tf ht.ac (ht.df.trans hE.df) ht.shstk
        (by rw [ht.gpr]; exact pr_sp hwo) ht.pkru (by rw [ht.mem]; exact hf) ht.vec) ht.rip ?_
        (by rw [ht.gpr, pr_w hwo]; exact hW)
      intro r hr
      rw [ht.gpr]
      refine pr_keep hwo r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
      exact ⟨hr.1, hr.2.2.1, hr.2.2.2⟩
    · rw [addr_add_add] at h2
      exact miss_run hE (by omega) hal hsv htr hs0 hlen hsz hload C hT hH hw h2
  refine oreach_of_exec (ExecReach.of_steps ((Run.ret hX h (code C.ret) (show hp + 8 ≤ env.stack.len by omega)
    (fastW_above henv (Nat.le_refl _) (by omega)) hE.ret).mono ?_))
  rintro t ⟨ht, hf⟩
  dsimp only at ht
  rw [pr_set_sp hwo] at ht
  refine .hit (after_of_fast hE hsv htr hload hlen (Nat.le_refl _) ht.tf ht.ac (ht.df.trans hE.df) ht.shstk
    (by rw [ht.gpr]; exact pr_sp hwo) ht.pkru (by rw [ht.mem]; exact hf) ht.vec) ht.rip ?_ (by rw [ht.gpr, pr_w hwo]; exact hW)
  intro r hr
  rw [ht.gpr]
  refine pr_keep hwo r ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
  exact ⟨hr.1, hr.2.2.1, hr.2.2.2⟩

end Run

#trjitt_verify_axioms helper_load
#trjitt_verify_axioms helper_store
#trjitt_verify_axioms miss_run
#trjitt_verify_axioms lone_run

end Trjitt.Backend.X64StoreFault
