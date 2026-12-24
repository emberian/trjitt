-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiSem
import Trjitt.ExportsProved
import Trjitt.Backend.X64TxRun
import Trjitt.Backend.Arm64TxRun

/-!
# Compiled programs that call compiled programs

`cpi_image_x64` and `cpi_image_arm64`: a transaction of programs that call each other runs in native code as it does on the reference interpreter. Every
program is an image that the C interface returns (`compileFor`, either pipeline, every version, any layout hint).

**The machine** (`X64.machine`, `Arm64.machine`) is the processor's with one more transition: at the callback the runtime answers (`X64.answers`). For a syscall that
calls a program this is a run of machine code again. The runtime places the called program's image and state in an address space of its own, that machine
makes as many steps as it takes to come back behind its call, with calls of its own one level less deep, and the runtime reads the result there: the exit
code and the units in the context, and after `ok` the result, the input and the accounts behind the pointers of the context and the return data on its own side
(`X64.Shown`). What it read decides how the caller goes on. The reference interpreter does not occur in any of this.

**What is asked.** The runtime's bookkeeping is `Runtime`, with the laws `Runtime.Wf` and `Starts`: what a program is started on is a state its image may be
started on. The runtime's own syscalls and its store faults are a host that meets the contract of every compiled program (`hosts`). `memoryHost` is one.
That a caller and the program it calls do not share an address space is how the machine is made here. In a process they do, and then the runtime has to give the
called program a context and a stack of its own. On x86-64 a called program is placed so that the runtime answers its memory syscalls too, and not
the image. As for one image, the theorems say that there is such a run: a host may have choices, and a step is a relation.

**How it is proved.** By induction on how deep calls may go. If calls to depth `d` run right, the runtime that makes them meets the contract that code compiled
against the syscalls `cpi … (d + 1)` was proved with, and the theorem about one image gives a run on it.
-/

namespace Trjitt.CpiNative

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved Trjitt.Cpi
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64HostOracle (HostSide HostLayout ExtEntry flatPtrOff flatLenOff)
open Trjitt.Backend.X64ProgramSim (StackOk)

set_option autoImplicit false

/-- A program as the runtime holds it: a verified text, the pipeline it was compiled with and the layout hint. -/
structure Program where
  text  : Text
  opt   : OptPreset
  order : Array UInt32

/-- The image for an architecture, as the C interface numbers them: 1 is ARM64, 2 is x86-64. -/
abbrev Program.image (p : Program) (arch : UInt32) : CompiledArtifact := compileFor arch p.order (p.text.ir p.opt) (planFor (p.text.ir p.opt))

/-- A state the runtime may start a program on: the registers and the entry, memory as the C interface takes it, and a stack of the configured size. -/
structure Begins (T : Text) (vm : VmState) : Prop where
  start : T.Starts vm
  mem   : TxMem T.ver vm.mem
  stack : StackOk T.ver T.cfg vm

section
variable {γ : Type} (X : γ → Program) (K : Runtime γ)

/-- The program of an invocation, for the interpreter. -/
abbrev progs : γ → VerifiedProgram := fun c => (X c).text.prog

/-- What the runtime starts is a state the program may be started on. -/
def Starts : Prop := ∀ {c h vm c' v}, K.ask c h vm = .run c' v → Begins (X c').text v

end

/-- The handler that gives this answer to everything. -/
abbrev always (o : StepOutcome) : SyscallHandler := fun _ _ => o

theorem code_ok {e : UInt32} {code : ExitCode} (h1 : code ≠ .syscallAbort → e = code.toUInt32) (h2 : code = .syscallAbort → e ≠ 0) : e = 0 ↔ code = .ok := by
  cases code <;> first
    | exact ⟨fun _ => rfl, fun _ => h1 (by decide)⟩
    | exact ⟨fun h => absurd h (h2 rfl), fun h => by cases h⟩
    | exact ⟨fun h => absurd ((h1 (by decide)).symm.trans h) (by decide), fun h => by cases h⟩

theorem bytes_eq {x y : ByteArray} {P : Nat → BitVec 8} (h0 : x.size = y.size) (h1 : ∀ i, i < x.size → P i = (x.get! i).toBitVec)
    (h2 : ∀ i, i < y.size → P i = (y.get! i).toBitVec) : x = y := by
  apply ByteArray.ext
  refine Array.ext h0 fun i hx hy => ?_
  have := UInt8.toBitVec_inj.mp ((h1 i hx).symm.trans (h2 i hy))
  change x.data[i]! = y.data[i]! at this
  rwa [getElem!_pos _ i hx, getElem!_pos _ i hy] at this

/-! ## x86-64 -/

namespace X64

open ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64EntryLive

/-- **What the runtime reads after `ok`**, in the context, behind its pointers and on its own side. -/
structure Reads (a : X64Abi) (l : Left) (m : HostedState) : Prop where
  r0       : l.r0 = readRetR0 a m.1.1
  cu       : l.cu = readRemCu a m.1.1
  ret      : l.ret = (m.2.returnData, m.2.returnProgramId)
  size     : l.input.size = ((oracleEnv a).field64 m.1.1.proc.mm.mem (flatLenOff .input)).toNat
  input    : ∀ i, i < l.input.size → m.1.1.proc.mm.mem.readByte (Addr.add ((oracleEnv a).field64 m.1.1.proc.mm.mem (flatPtrOff .input)) i) = (l.input.get! i).toBitVec
  count    : l.accounts.size = ((oracleEnv a).field64 m.1.1.proc.mm.mem 0x110).toNat
  accounts : ∀ i, i < l.accounts.size → ∃ e : ExtEntry, e.At m.1.1.proc.mm.mem (Addr.add ((oracleEnv a).field64 m.1.1.proc.mm.mem 0x108) (32 * i)) ∧
              (l.accounts[i]!).size = e.len.toNat ∧ ∀ k, k < (l.accounts[i]!).size → m.1.1.proc.mm.mem.readByte (e.hostPtr.add k) = ((l.accounts[i]!).get! k).toBitVec

/-- **How a called program ended**, as the runtime reads it. -/
inductive Shown (a : X64Abi) (m : HostedState) : Ended → Prop
  | ok (l : Left) (code : readExitCode a m.1.1 = 0) (h : Reads a l m) : Shown a m (.ok l)
  | failed (code : readExitCode a m.1.1 ≠ 0) : Shown a m (.failed (readRemCu a m.1.1))

/-- The runtime has just called an image: the ABI, the return data it keeps, and a guest stack of the configured size. -/
structure Called (arch : X64Arch) (a : X64Abi) (p : Program) (vm : VmState) (m : HostedState) : Prop where
  call  : AbiCall arch.profile a (p.image 2).code p.text.ver p.text.cfg vm m.1.1
  side  : m.2 = .of vm
  stack : StackOk p.text.ver p.text.cfg vm

section
variable {γ : Type} (arch : X64Arch) (X : γ → Program) (K : Runtime γ)

/-- The runtime's own syscalls and store faults: for every invocation and placement a host that meets the contract. -/
abbrev Hosts : Type := ∀ (d : Nat) (c : γ) (a : X64Abi), HostCallContract (X c).text.ver arch.profile (oracleEnv a) (K.base d c)

/-- The callback is for a syscall that calls a program. -/
def Invokes (a : X64Abi) (s : State) : Prop :=
  (oracleEnv a).faultKind s.proc.mm.mem = 0 ∧ K.calls (.ofBitVec ((oracleEnv a).syscallId s.proc.mm.mem)) = true

/-- The processor, and `answer` at the callback. -/
def machineOf (a : X64Abi) (answer : State → HostSide → State → HostSide → Prop) : HostMachine HostedState where
  step s t := (arch.machine.step s.1 t.1 ∧ t.2 = s.2) ∨ (AtCallback (oracleEnv a) s.1.1 ∧ answer s.1.1 s.2 t.1.1 t.2 ∧ t.1.2 = s.1.2)

/-- The callback returns to the caller, which finds the outcome `o` of its syscall `h` in the context and in its memory. -/
def Gives (c : γ) (a : X64Abi) (L : HostLayout) (vm : VmState) (h : UInt32) (o : StepOutcome) (s t : State) (g' : HostSide) : Prop :=
  SysVReturn arch.profile.feat (oracleEnv a) s t ∧ SyscallResult (X c).text.ver arch.profile.feat (oracleEnv a) (always o) L vm h s t ∧ SideResult (always o) vm h g'

/-- **What the runtime does at the callback** of invocation `c`, placed at `a`, when calls may go `d` deep: `s` and `g` are the state at the callback and what
    the runtime keeps for itself, `t` and `g'` those after its return. A syscall that calls a program is answered by what a run of that program's image leaves
    in the machine it ran on. -/
def answers (R : Hosts arch X K) : Nat → γ → X64Abi → State → HostSide → State → HostSide → Prop
  | 0, c, a => fun s g t g' =>
    (¬ Invokes K a s → (R 0 c a).call s g t g') ∧
    (Invokes K a s → ∃ L vm h, SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm h s ∧ g = .of vm ∧ Gives arch X c a L vm h (.halt .syscallAbort vm) s t g')
  | d + 1, c, a => fun s g t g' =>
    (¬ Invokes K a s → (R (d + 1) c a).call s g t g') ∧
    (Invokes K a s → ∃ L vm h, SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm h s ∧ g = .of vm ∧
      match K.ask c h vm with
      | .refuse cu => Gives arch X c a L vm h (.halt .syscallAbort { vm with cu := cu }) s t g'
      | .answer vm' => Gives arch X c a L vm h (.cont vm') s t g'
      | .run c' v => ∃ (a' : X64Abi) (m0 m1 : HostedState) (k : Nat) (e : Ended), Called arch a' (X c') v m0 ∧
          StepN (machineOf arch a' (answers R d c' a')) k m0 m1 ∧ atCleanReturn a' m1.1.1 ∧ Shown a' m1 e ∧ Gives arch X c a L vm h (K.settle c h vm c' e) s t g')

/-- **The machine that runs invocation `c`**, with calls at most `d` deep. -/
abbrev machine (R : Hosts arch X K) (d : Nat) (c : γ) (a : X64Abi) : HostMachine HostedState := machineOf arch a (answers arch X K R d c a)

end

/-! ### What is read is what was left -/

theorem reads_of {a : X64Abi} {vm : VmState} {m : HostedState} (h0 : readRetR0 a m.1.1 = vm.getReg 0) (h1 : readRemCu a m.1.1 = vm.cu)
    (h2 : X64ProgramMem.HostReads a vm.mem m.1.1) (h3 : m.2 = .of vm) : Reads a (.of vm) m where
  r0 := h0.symm
  cu := h1.symm
  ret := by rw [h3]; rfl
  size := by rw [h2.size .input, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h2.fit.1 .input)]; rfl
  input := h2.bytes .input
  count := by rw [h2.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2.fit.2.1]; exact Array.size_map
  accounts := fun i hi => by
    have hi : i < vm.mem.extRegions.size := by simpa [Left.of] using hi
    have e0 : (Left.of vm).accounts[i]! = (vm.mem.extRegions[i]!).data := by
      show (vm.mem.extRegions.map (·.data))[i]! = _
      rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi, Array.getElem_map]
    obtain ⟨e, h4, -, h5, h6⟩ := h2.account i hi
    refine ⟨e, h4, ?_, ?_⟩ <;> rw [e0]
    · rw [h5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h2.fit.2.2 i hi)]
    · exact h6

theorem shown_of {a : X64Abi} {code : ExitCode} {vm : VmState} {m : HostedState}
    (h : ExportsProved.Reads (readExitCode a m.1.1) (readRemCu a m.1.1) (readHaltPc a m.1.1) (readRetR0 a m.1.1) code vm)
    (hm : code = .ok → X64ProgramMem.HostReads a vm.mem m.1.1 ∧ m.2 = .of vm) : Shown a m (.of (.halt code vm)) := by
  have hc := code_ok h.exit h.abort
  by_cases e : code = .ok
  · subst e; exact .ok _ (hc.mpr rfl) (reads_of (h.r0 rfl) h.cu (hm rfl).1 (hm rfl).2)
  · have : Ended.of (.halt code vm) = .failed (readRemCu a m.1.1) := by rw [h.cu]; cases code <;> first | exact absurd rfl e | rfl
    rw [this]; exact .failed fun h0 => e (hc.mp h0)

/-- **Reading is a function**: a state shows one end. -/
theorem Shown.unique {a : X64Abi} {m : HostedState} {e e' : Ended} (h : Shown a m e) (h' : Shown a m e') : e = e' := by
  cases h with
  | failed c => cases h' with
    | failed => rfl
    | ok l' c' => exact absurd c' c
  | ok l c h => cases h' with
    | failed c' => exact absurd c c'
    | ok l' c' h' =>
      obtain ⟨i, ac, r, u, d⟩ := l
      obtain ⟨i', ac', r', u', d'⟩ := l'
      have e1 : i = i' := bytes_eq (h.size.trans h'.size.symm) h.input h'.input
      have e3 : r = r' := h.r0.trans h'.r0.symm
      have e4 : u = u' := h.cu.trans h'.cu.symm
      have e5 : d = d' := h.ret.trans h'.ret.symm
      have hs : ac.size = ac'.size := h.count.trans h'.count.symm
      have e2 : ac = ac' := by
        refine Array.ext hs fun j hj hj' => ?_
        obtain ⟨x, x1, x2, x3⟩ := h.accounts j hj
        obtain ⟨y, y1, y2, y3⟩ := h'.accounts j hj'
        obtain ⟨p1, p2, p3, p4⟩ := x1
        obtain ⟨q1, q2, q3, q4⟩ := y1
        have := bytes_eq (x2.trans ((congrArg BitVec.toNat (p2.symm.trans q2)).trans y2.symm)) x3 (by
          rw [show x.hostPtr = y.hostPtr from p3.symm.trans q3]; exact y3)
        dsimp only at this
        rwa [getElem!_pos _ j hj, getElem!_pos _ j hj'] at this
      subst e1 e2 e3 e4 e5; rfl

/-! ### The induction -/

section
variable {γ : Type} {arch : X64Arch} {X : γ → Program} {K : Runtime γ}

theorem invokes_iff {ver : Version} {a : X64Abi} {L : HostLayout} {vm : VmState} {h : UInt32} {s : State} (he : SyscallEntry ver arch.profile.feat (oracleEnv a) L vm h s) :
    Invokes K a s ↔ K.calls h = true := by
  unfold Invokes; rw [he.id]; exact ⟨fun h => h.2, fun h => ⟨he.kind, h⟩⟩

theorem not_invokes {ver : Version} {a : X64Abi} {L : HostLayout} {m : GuestMem} {v : UInt64} {w : Nat} {cu : BitVec 64} {s : State}
    (he : FaultEntry ver arch.profile.feat (oracleEnv a) L m v w cu s) : ¬ Invokes K a s := fun h => absurd (he.kind.symm.trans h.1) (by decide)

theorem result_congr {ver : Version} {feat : Features} {env : HostEnv} {sys sys' : SyscallHandler} {L : HostLayout} {vm : VmState} {h : UInt32} {s t : State} {g' : HostSide}
    (e : sys h vm = sys' h vm) (r : SyscallResult ver feat env sys L vm h s t ∧ SideResult sys vm h g') :
    SyscallResult ver feat env sys' L vm h s t ∧ SideResult sys' vm h g' := by
  refine ⟨?_, fun vm' h' => r.2 vm' (e.trans h')⟩
  have r := r.1
  unfold SyscallResult at r ⊢
  rw [e] at r; exact r

/-- **Calls to depth `d` run right**: on every state the runtime starts a program on, its image comes back and shows the end the interpreter computes. -/
def Right (arch : X64Arch) (X : γ → Program) (K : Runtime γ) (R : Hosts arch X K) (d : Nat) : Prop :=
  ∀ (c : γ) (v : VmState), Begins (X c).text v → ∃ (a : X64Abi) (m0 m1 : HostedState) (k : Nat), Called arch a (X c) v m0 ∧
    StepN (machine arch X K R d c a) k m0 m1 ∧ atCleanReturn a m1.1.1 ∧ Shown a m1 (.of (runFuel (progs X c) (cpi (progs X) K d c) (enough v) v))

/-- The runtime can give every outcome of a syscall of `cpi`. -/
theorem gives (W : K.Wf) {d : Nat} {c : γ} {a : X64Abi} {L : HostLayout} {vm : VmState} {h : UInt32} {s : State}
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm h s) :
    ∃ t g', specCall (X c).text.ver arch.profile (oracleEnv a) (cpi (progs X) K d c) s (.of vm) t g' ∧ Gives arch X c a L vm h (cpi (progs X) K d c h vm) s t g' := by
  obtain ⟨t, g', h1, -⟩ := (memoryHost (X c).text.ver arch.profile (oracleEnv a) (cpi_memory (P := progs X) W d c)).returns (.inr ⟨L, vm, h, he, rfl⟩)
  exact ⟨t, g', h1, h1.1, result_congr rfl (h1.2.2 L vm h he rfl)⟩

/-- **The runtime that runs images meets the contract** that code compiled against `cpi` was proved with. -/
theorem contract (W : K.Wf) (S : Starts X K) {R : Hosts arch X K} (d : Nat) (ih : ∀ e, d = e + 1 → Right arch X K R e) (c : γ) (a : X64Abi) :
    ∃ N : HostCallContract (X c).text.ver arch.profile (oracleEnv a) (cpi (progs X) K d c),
      (X64StoreFault.ServesFaults (R d c a) → X64StoreFault.ServesFaults N) ∧ ∀ s g t g', N.call s g t g' → answers arch X K R d c a s g t g' := by
  have own : ∀ {s g t g'}, answers arch X K R d c a s g t g' → ¬ Invokes K a s → (R d c a).call s g t g' := fun h => by
    cases d <;> (unfold answers at h; exact h.1)
  have mine : ∀ {s g t g'}, ¬ Invokes K a s → (R d c a).call s g t g' → answers arch X K R d c a s g t g' := fun h h1 => by
    cases d <;> (unfold answers; exact ⟨fun _ => h1, fun h2 => absurd h2 h⟩)
  refine ⟨{
    call := fun s g t g' => answers arch X K R d c a s g t g' ∧ (Invokes K a s → specCall (X c).text.ver arch.profile (oracleEnv a) (cpi (progs X) K d c) s g t g')
    canServe := (R d c a).canServe
    sysv := fun {s g t g'} h => by
      by_cases hi : Invokes K a s
      · exact (h.2 hi).1
      · exact (R d c a).sysv (own h.1 hi)
    fault_sound := fun h he => (R d c a).fault_sound (own h.1 (not_invokes he)) he
    fault_live := fun h he => (R d c a).fault_live (own h.1 (not_invokes he)) he
    sys_sound := fun {s t g' L vm hash} h he => by
      by_cases hi : Invokes K a s
      · exact (h.2 hi).2.2 _ _ _ he rfl
      · refine result_congr (cpi_base ?_).symm ((R d c a).sys_sound (own h.1 hi) he)
        exact Bool.eq_false_iff.mpr fun e => hi ((invokes_iff he).mpr e)
    returns := fun {s g} h => ?_ }, id, fun _ _ _ _ h => h.1⟩
  rcases h with ⟨L, m, v, w, cu, he⟩ | ⟨L, vm, hash, he, rfl⟩
  · obtain ⟨t, g', h⟩ := (R d c a).returns (.inl ⟨L, m, v, w, cu, he⟩)
    exact ⟨t, g', mine (not_invokes he) h, fun hi => absurd hi (not_invokes he)⟩
  by_cases hi : Invokes K a s
  case neg =>
    obtain ⟨t, g', h⟩ := (R d c a).returns (.inr ⟨L, vm, hash, he, rfl⟩)
    exact ⟨t, g', mine hi h, fun h => absurd h hi⟩
  have hc := (invokes_iff he).mp hi
  obtain ⟨t, g', h1, h2⟩ := gives (X := X) W (d := d) he
  refine ⟨t, g', ?_, fun _ => h1⟩
  cases d with
  | zero =>
    unfold answers
    refine ⟨fun h => absurd hi h, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
    unfold cpi at h2; rw [ite_eq_left hc] at h2; exact h2
  | succ d =>
    unfold answers
    refine ⟨fun h => absurd hi h, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
    unfold cpi at h2; rw [ite_eq_left hc] at h2
    cases ha : K.ask c hash vm with
    | refuse cu => rw [ha] at h2; exact h2
    | answer vm' => rw [ha] at h2; exact h2
    | run c' v =>
      rw [ha] at h2
      obtain ⟨a', m0, m1, k, r1, r2, r3, r4⟩ := ih d rfl c' v (S ha)
      exact ⟨a', m0, m1, k, _, r1, r2, r3, r4, h2⟩

theorem StepN.mono {M M' : HostMachine HostedState} (h : ∀ s t, M.step s t → M'.step s t) {k : Nat} {s t : HostedState} (r : StepN M k s t) : StepN M' k s t := by
  induction r with
  | zero => exact .zero _
  | succ h1 _ ih => exact .succ (h _ _ h1) ih

/-- The syscalls of an invocation answer memory calls as the built-in ones do if the runtime's own do and none of these is a call into a program. -/
theorem answers_mem {d : Nat} {c : γ} {cfg : AgaveConfig} (h : ∀ hash ∈ X64MemRoutine.memHashes, K.calls hash = false) (own : X64OpSimCall.AnswersMem (K.base d c) cfg) :
    X64OpSimCall.AnswersMem (cpi (progs X) K d c) cfg := by
  obtain ⟨sc, h1, h2⟩ := own
  exact ⟨sc, h1, fun hash hm vm => (cpi_base (h hash hm)).trans (h2 hash hm vm)⟩

/-- What the images and the runtime have to be. -/
structure Setting (arch : X64Arch) (X : γ → Program) (K : Runtime γ) (R : Hosts arch X K) : Prop where
  runtime : K.Wf
  starts  : Starts X K
  serves  : ∀ d c a, X64StoreFault.ServesFaults (R d c a)
  small   : ∀ c, 3 * ((X c).image 2).code.size < 2 ^ 31

/-- **An image can be placed and called** on every state its program may begin on. -/
theorem enter (arch : X64Arch) (p : Program) (small : 3 * (p.image 2).code.size < 2 ^ 31) {v : VmState} (B : Begins p.text v) :
    ∃ (a : X64Abi) (m : HostedState), AbiWf a ∧ X64OpSimCall.StackRoom a p.text.cfg ∧ (p.image 2).code.size ≤ a.codeLen ∧ a.answers = false ∧ Called arch a p v m := by
  have hc : (p.image 2).code.size < 2 ^ 31 - 4096 := by omega
  have A := X64EntryLive.txEntry_call (prof := arch.profile) B.mem
    (X64EntryLive.txPlacement_wf p.text.hcfg.callDepth_lt B.mem fun _ => false) (img := (p.image 2).code) hc
  exact ⟨_, ((X64EntryLive.txEntry (X64EntryLive.txPlacement p.text.cfg.maxCallDepth v.mem.extRegions.size) (p.image 2).code (fun _ => false) v, 0), .of v),
    A.wf, A.room, A.pre.env.imgFits, rfl, A, rfl, B.stack⟩

/-- One image, once the calls it makes run right. -/
theorem one {R : Hosts arch X K} (Z : Setting arch X K R) (d : Nat) (ih : ∀ e, d = e + 1 → Right arch X K R e) (c : γ) {a : X64Abi} (wf : AbiWf a)
    (room : X64OpSimCall.StackRoom a (X c).text.cfg) (fits : ((X c).image 2).code.size ≤ a.codeLen)
    (mem : a.answers = true → X64OpSimCall.AnswersMem (cpi (progs X) K d c) (X c).text.cfg) {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : HostedState}
    (hvm : (X c).text.Starts vm) (hm : Called arch a (X c) vm m) (hf : vm.cu.toInt < fuel) (hrun : runFuel (progs X c) (cpi (progs X) K d c) fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN (machine arch X K R d c a) k m m' ∧ atCleanReturn a m'.1.1 ∧
      ExportsProved.Reads (readExitCode a m'.1.1) (readRemCu a m'.1.1) (readHaltPc a m'.1.1) (readRetR0 a m'.1.1) code vmF ∧
      (code = .ok → X64ProgramMem.HostReads a vmF.mem m'.1.1 ∧ m'.2 = .of vmF) := by
  obtain ⟨N, h1, h2⟩ := contract Z.runtime Z.starts d ih c a
  obtain ⟨hq, hb, -⟩ := cpi_units (P := progs X) Z.runtime d c
  let host : Host ⟨arch, a⟩ ((X c).image 2) (X c).text.ver (X c).text.cfg (cpi (progs X) K d c) := ⟨N, h1 (Z.serves d c a), wf, room, fits, mem⟩
  rcases image_x64_ends (X c).text (X c).opt (Z.small c) (cpi_targetWf Z.runtime d c) host hvm ⟨hm.call, hm.side, hm.stack⟩ hrun with ⟨k, m', r1, r2, r3, r4, r5⟩ | ⟨h3, h4⟩
  · refine ⟨k, m', r1, StepN.mono (fun s t hs => ?_) r2, r3, r4, fun e => r5 e hq⟩
    rcases hs with hs | ⟨hs, hs', hs''⟩
    · exact .inl hs
    · exact .inr ⟨hs, h2 _ _ _ _ hs', hs''⟩
  · obtain ⟨code', w, h5, h6⟩ := run_enough (p := progs X c) hq hb fuel vm hf
    rw [hrun] at h5; cases h5
    exact absurd (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; exact h6 h3) h4

/-- Calls run right to every depth. -/
theorem right {R : Hosts arch X K} (Z : Setting arch X K R) : ∀ d, Right arch X K R d := by
  intro d
  induction d with
  | zero => exact go 0 (fun e h => by cases h)
  | succ d ih => exact go (d + 1) (fun e h => by cases h; exact ih)
where
  go (d : Nat) (ih : ∀ e, d = e + 1 → Right arch X K R e) : Right arch X K R d := fun c v B => by
    obtain ⟨code, w, h1, -⟩ := run_enough (p := progs X c) (cpi_units (P := progs X) Z.runtime d c).1 (cpi_units (P := progs X) Z.runtime d c).2.1 (enough v) v (by unfold enough; omega)
    obtain ⟨a, m0, wf, room, fits, quiet, C⟩ := enter arch (X c) (Z.small c) B
    obtain ⟨k, m1, -, r1, r2, r3, r4⟩ := one Z d ih c wf room fits (fun h => by rw [quiet] at h; cases h) B.start C (by unfold enough; omega) h1
    exact ⟨a, m0, m1, k, C, r1, r2, by rw [h1]; exact shown_of r3 r4⟩

end

end X64

/-- **Programs that call programs, x86-64.** The runtime calls the image of invocation `c` on a state `vm` that the program may start in, placed anywhere (`a`), and
    calls may go `d` deep. After some number of steps the image is back behind the call and shows what the reference interpreter computes with calls that the
    interpreter runs: exit code, units, halt position and result, and after `ok` the whole memory, accounts included, and the return data. On the way every call is
    a run of the called program's image. `fuel` is any step bound above the units there are. Where the runtime lets the image answer the
    memory syscalls itself (`answers`), they have to be the built-in ones (`mem`, and `X64.answers_mem`). -/
theorem cpi_image_x64 {γ : Type} {arch : X64Arch} {X : γ → Program} {K : Runtime γ} {R : X64.Hosts arch X K} (Z : X64.Setting arch X K R) (d : Nat) (c : γ)
    {a : X64Adequacy.X64Abi} (wf : X64Adequacy.AbiWf a) (room : X64OpSimCall.StackRoom a (X c).text.cfg) (fits : ((X c).image 2).code.size ≤ a.codeLen)
    (mem : a.answers = true → X64OpSimCall.AnswersMem (cpi (progs X) K d c) (X c).text.cfg)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState} (hvm : (X c).text.Starts vm) (hm : X64.Called arch a (X c) vm m) (hf : vm.cu.toInt < fuel)
    (hrun : runFuel (X c).text.prog (cpi (progs X) K d c) fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN (X64.machine arch X K R d c a) k m m' ∧ X64Adequacy.atCleanReturn a m'.1.1 ∧
      Reads (X64Adequacy.readExitCode a m'.1.1) (X64Adequacy.readRemCu a m'.1.1) (X64Adequacy.readHaltPc a m'.1.1) (X64Adequacy.readRetR0 a m'.1.1) code vmF ∧
      (code = .ok → X64ProgramMem.HostReads a vmF.mem m'.1.1 ∧ m'.2 = .of vmF) :=
  X64.one Z d (fun e _ => X64.right Z e) c wf room fits mem hvm hm hf hrun

/-! ## ARM64 -/

namespace Arm64

open BitVec Trjitt.Tactics.LnsymSim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64AdequacyBundle Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64ExtStepper (stepi_arm64_ext)
open Trjitt.Backend.X64HostOracle (SideResult)
open Trjitt.Backend.Arm64ProgramSim (codeAt ctxAt frameBase)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)

/-- **What the runtime reads after `ok`**, in the context, behind its pointers and on its own side. -/
structure Reads (s : Arm64Site) (env : HostEnv) (l : Left) (m : ArmHostedState) : Prop where
  r0       : l.r0 = readRetR0 s m
  cu       : l.cu = readRemCu s m
  ret      : l.ret = (m.2.returnData, m.2.returnProgramId)
  size     : l.input.size = (env.field64 m.1 (flatLenOff .input)).toNat
  input    : ∀ i, i < l.input.size → m.1.mem (env.field64 m.1 (flatPtrOff .input) + BitVec.ofNat 64 i) = (l.input.get! i).toBitVec
  count    : l.accounts.size = (env.field64 m.1 0x110).toNat
  accounts : ∀ i, i < l.accounts.size → ∃ e : ExtEntry, EntryAt e m.1 (env.field64 m.1 0x108 + BitVec.ofNat 64 (32 * i)) ∧
              (l.accounts[i]!).size = e.len.toNat ∧ ∀ k, k < (l.accounts[i]!).size → m.1.mem (e.hostPtr + BitVec.ofNat 64 k) = ((l.accounts[i]!).get! k).toBitVec

/-- **How a called program ended**, as the runtime reads it. -/
inductive Shown (s : Arm64Site) (env : HostEnv) (m : ArmHostedState) : Ended → Prop
  | ok (l : Left) (code : readExitCode s m = 0) (h : Reads s env l m) : Shown s env m (.ok l)
  | failed (code : readExitCode s m ≠ 0) : Shown s env m (.failed (readRemCu s m))

/-- An image, a context and a native stack in memory, with room for the deepest chain of calls inside the program. -/
structure Placed (s : Arm64Site) (env : HostEnv) (p : Program) : Prop where
  wf    : EnvWf env
  ctx   : env.ctx = s.ctx
  img   : ImageAt env s.base (p.image 1).code
  room  : s.fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len
  deep  : env.stack.base.toNat + 192 + 80 * p.text.cfg.maxCallDepth ≤ s.fb.toNat
  place : s.base ≠ 0#64 ∧ s.base.toNat + 2 ^ 32 ≤ 2 ^ 64

/-- The runtime has just called an image: the ABI, the return data it keeps, and a guest stack of the configured size. -/
structure Called (s : Arm64Site) (env : HostEnv) (p : Program) (vm : VmState) (m : ArmHostedState) : Prop where
  placed : Placed s env p
  call   : AbiCall p.text.ver env s.fb s.ra vm m.1
  at'    : AtWord s.base (p.image 1).code 0 m.1
  side   : m.2 = .of vm
  stack  : StackOk p.text.ver p.text.cfg vm

section
variable {γ : Type} (X : γ → Program) (K : Runtime γ)

/-- The runtime's own syscalls and store faults: for every invocation and placement a host that meets the contract. Where it lets an image answer memory
    syscalls itself (`answers`), its own have to be the built-in ones. -/
abbrev Hosts : Type := ∀ (d : Nat) (c : γ) (env : HostEnv), EnvWf env → (env.answers = true → MemSyscalls.BuiltinMem (K.base d c)) → HostCallContract (X c).text.ver env (K.base d c)

/-- The callback is for a syscall that calls a program. -/
def Invokes (env : HostEnv) (s : ArmState) : Prop := env.faultKind s = 0 ∧ K.calls (.ofBitVec (env.syscallId s)) = true

/-- The processor, and `answer` at the callback. -/
def machineOf (env : HostEnv) (answer : ArmState → HostSide → ArmState → HostSide → Prop) : HostMachine ArmHostedState where
  step s t := ((t.1 = stepi_arm64_ext s.1 ∨ RegBranch s.1 t.1) ∧ t.2 = s.2) ∨ (AtCallback env s.1 ∧ answer s.1 s.2 t.1 t.2)

/-- The callback returns to the caller, which finds the outcome `o` of its syscall `h` in the context and in its memory. -/
def Gives (c : γ) (env : HostEnv) (L : HostLayout) (vm : VmState) (h : UInt32) (o : StepOutcome) (s t : ArmState) (g' : HostSide) : Prop :=
  AapcsReturn env s t ∧ SyscallResult (X c).text.ver env (always o) L vm h t ∧ SideResult (always o) vm h g'

/-- **What the runtime does at the callback** of invocation `c`, with the context and the stack of `env`, when calls may go `d` deep. A syscall that calls a
    program is answered by what a run of that program's image leaves in the machine it ran on. -/
def answers (R : Hosts X K) : Nat → γ → HostEnv → ArmState → HostSide → ArmState → HostSide → Prop
  | 0, c, env => fun s g t g' =>
    (¬ Invokes K env s → ∃ hw hb, (R 0 c env hw hb).call s g t g') ∧
    (Invokes K env s → ∃ L vm h, SyscallEntry (X c).text.ver env L vm h s ∧ g = .of vm ∧ Gives X c env L vm h (.halt .syscallAbort vm) s t g')
  | d + 1, c, env => fun s g t g' =>
    (¬ Invokes K env s → ∃ hw hb, (R (d + 1) c env hw hb).call s g t g') ∧
    (Invokes K env s → ∃ L vm h, SyscallEntry (X c).text.ver env L vm h s ∧ g = .of vm ∧
      match K.ask c h vm with
      | .refuse cu => Gives X c env L vm h (.halt .syscallAbort { vm with cu := cu }) s t g'
      | .answer vm' => Gives X c env L vm h (.cont vm') s t g'
      | .run c' v => ∃ (p : Arm64Site) (env' : HostEnv) (m0 m1 : ArmHostedState) (k : Nat) (e : Ended), Called p env' (X c') v m0 ∧
          StepN (machineOf env' (answers R d c' env')) k m0 m1 ∧ atCleanReturn p m1 ∧ Shown p env' m1 e ∧ Gives X c env L vm h (K.settle c h vm c' e) s t g')

/-- **The machine that runs invocation `c`**, with calls at most `d` deep. -/
abbrev machine (R : Hosts X K) (d : Nat) (c : γ) (env : HostEnv) : HostMachine ArmHostedState := machineOf env (answers X K R d c env)

end

/-! ### What is read is what was left -/

theorem reads_of {s : Arm64Site} {env : HostEnv} {vm : VmState} {m : ArmHostedState} (h0 : readRetR0 s m = vm.getReg 0) (h1 : readRemCu s m = vm.cu)
    (h2 : Arm64ProgramSim.HostReads env vm.mem m.1) (h3 : m.2 = .of vm) : Reads s env (.of vm) m where
  r0 := h0.symm
  cu := h1.symm
  ret := by rw [h3]; rfl
  size := by rw [h2.size .input, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h2.fit.1 .input)]; rfl
  input := h2.bytes .input
  count := by rw [h2.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2.fit.2.1]; exact Array.size_map
  accounts := fun i hi => by
    have hi : i < vm.mem.extRegions.size := by simpa [Left.of] using hi
    have e0 : (Left.of vm).accounts[i]! = (vm.mem.extRegions[i]!).data := by
      show (vm.mem.extRegions.map (·.data))[i]! = _
      rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi, Array.getElem_map]
    obtain ⟨e, h4, -, h5, h6⟩ := h2.account i hi
    refine ⟨e, h4, ?_, ?_⟩ <;> rw [e0]
    · rw [h5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h2.fit.2.2 i hi)]
    · exact h6

theorem shown_of {s : Arm64Site} {env : HostEnv} {code : ExitCode} {vm : VmState} {m : ArmHostedState}
    (h : ExportsProved.Reads (readExitCode s m) (readRemCu s m) (readHaltPc s m) (readRetR0 s m) code vm)
    (hm : code = .ok → Arm64ProgramSim.HostReads env vm.mem m.1 ∧ m.2 = .of vm) : Shown s env m (.of (.halt code vm)) := by
  have hc := code_ok h.exit h.abort
  by_cases e : code = .ok
  · subst e; exact .ok _ (hc.mpr rfl) (reads_of (h.r0 rfl) h.cu (hm rfl).1 (hm rfl).2)
  · have : Ended.of (.halt code vm) = .failed (readRemCu s m) := by rw [h.cu]; cases code <;> first | exact absurd rfl e | rfl
    rw [this]; exact .failed fun h0 => e (hc.mp h0)

/-- **Reading is a function**: a state shows one end. -/
theorem Shown.unique {s : Arm64Site} {env : HostEnv} {m : ArmHostedState} {e e' : Ended} (h : Shown s env m e) (h' : Shown s env m e') : e = e' := by
  cases h with
  | failed c => cases h' with
    | failed => rfl
    | ok l' c' => exact absurd c' c
  | ok l c h => cases h' with
    | failed c' => exact absurd c c'
    | ok l' c' h' =>
      obtain ⟨i, ac, r, u, d⟩ := l
      obtain ⟨i', ac', r', u', d'⟩ := l'
      have e1 : i = i' := bytes_eq (h.size.trans h'.size.symm) h.input h'.input
      have e3 : r = r' := h.r0.trans h'.r0.symm
      have e4 : u = u' := h.cu.trans h'.cu.symm
      have e5 : d = d' := h.ret.trans h'.ret.symm
      have hs : ac.size = ac'.size := h.count.trans h'.count.symm
      have e2 : ac = ac' := by
        refine Array.ext hs fun j hj hj' => ?_
        obtain ⟨x, x1, x2, x3⟩ := h.accounts j hj
        obtain ⟨y, y1, y2, y3⟩ := h'.accounts j hj'
        obtain ⟨p1, p2, p3, p4⟩ := x1
        obtain ⟨q1, q2, q3, q4⟩ := y1
        have := bytes_eq (x2.trans ((congrArg BitVec.toNat (p2.symm.trans q2)).trans y2.symm)) x3 (by
          rw [show x.hostPtr = y.hostPtr from p3.symm.trans q3]; exact y3)
        dsimp only at this
        rwa [getElem!_pos _ j hj, getElem!_pos _ j hj'] at this
      subst e1 e2 e3 e4 e5; rfl

/-! ### The induction -/

section
variable {γ : Type} {X : γ → Program} {K : Runtime γ}

theorem invokes_iff {ver : Version} {env : HostEnv} {L : HostLayout} {vm : VmState} {h : UInt32} {s : ArmState} (he : SyscallEntry ver env L vm h s) :
    Invokes K env s ↔ K.calls h = true := by
  unfold Invokes; rw [he.id]; exact ⟨fun h => h.2, fun h => ⟨he.kind, h⟩⟩

theorem not_invokes {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {v : UInt64} {w : Nat} {cu : BitVec 64} {s : ArmState}
    (he : FaultEntry ver env L m v w cu s) : ¬ Invokes K env s := fun h => absurd (he.kind.symm.trans h.1) (by decide)

theorem result_congr {ver : Version} {env : HostEnv} {sys sys' : SyscallHandler} {L : HostLayout} {vm : VmState} {h : UInt32} {t : ArmState} {g' : HostSide}
    (e : sys h vm = sys' h vm) (r : SyscallResult ver env sys L vm h t ∧ SideResult sys vm h g') : SyscallResult ver env sys' L vm h t ∧ SideResult sys' vm h g' := by
  refine ⟨?_, fun vm' h' => r.2 vm' (e.trans h')⟩
  have r := r.1
  unfold SyscallResult at r ⊢
  rw [e] at r; exact r

/-- **Calls to depth `d` run right**: on every state the runtime starts a program on, its image comes back and shows the end the interpreter computes. -/
def Right (X : γ → Program) (K : Runtime γ) (R : Hosts X K) (d : Nat) : Prop :=
  ∀ (c : γ) (v : VmState), Begins (X c).text v → ∃ (p : Arm64Site) (env : HostEnv) (m0 m1 : ArmHostedState) (k : Nat), Called p env (X c) v m0 ∧
    StepN (machine X K R d c env) k m0 m1 ∧ atCleanReturn p m1 ∧ Shown p env m1 (.of (runFuel (progs X c) (cpi (progs X) K d c) (enough v) v))

/-- The runtime can give every outcome of a syscall of `cpi`. -/
abbrev giver (W : K.Wf) (d : Nat) (c : γ) {env : HostEnv} (hw : EnvWf env)
    (hm : env.answers = true → MemSyscalls.BuiltinMem (cpi (progs X) K d c)) : HostCallContract (X c).text.ver env (cpi (progs X) K d c) :=
  Arm64SlowMem.memoryHost (X c).text.ver env hw (cpi_memory W d c) hm

/-- **The runtime that runs images meets the contract** that code compiled against `cpi` was proved with. -/
theorem contract (W : K.Wf) (S : Starts X K) {R : Hosts X K} (d : Nat) (ih : ∀ e, d = e + 1 → Right X K R e) (c : γ) (env : HostEnv) (hw : EnvWf env)
    (hb : env.answers = true → MemSyscalls.BuiltinMem (K.base d c)) (hm : env.answers = true → MemSyscalls.BuiltinMem (cpi (progs X) K d c)) :
    ∃ N : HostCallContract (X c).text.ver env (cpi (progs X) K d c),
      (Arm64SlowMem.ServesFaults (R d c env hw hb) → Arm64SlowMem.ServesFaults N) ∧ ∀ s g t g', N.call s g t g' → answers X K R d c env s g t g' := by
  have own : ∀ {s g t g'}, answers X K R d c env s g t g' → ¬ Invokes K env s → (R d c env hw hb).call s g t g' := fun h hi => by
    cases d <;> (unfold answers at h; exact (h.1 hi).2.2)
  have mine : ∀ {s g t g'}, ¬ Invokes K env s → (R d c env hw hb).call s g t g' → answers X K R d c env s g t g' := fun h h1 => by
    cases d <;> (unfold answers; exact ⟨fun _ => ⟨hw, hb, h1⟩, fun h2 => absurd h2 h⟩)
  refine ⟨{
    mem := hm
    call := fun s g t g' => answers X K R d c env s g t g' ∧ (Invokes K env s → (giver (X := X) W d c hw hm).call s g t g')
    canServe := (R d c env hw hb).canServe
    aapcs := fun {s g t g'} h => by
      by_cases hi : Invokes K env s
      · exact (giver (X := X) W d c hw hm).aapcs (h.2 hi)
      · exact (R d c env hw hb).aapcs (own h.1 hi)
    fault_sound := fun h he => (R d c env hw hb).fault_sound (own h.1 (not_invokes he)) he
    fault_live := fun h he => (R d c env hw hb).fault_live (own h.1 (not_invokes he)) he
    sys_sound := fun {s t g' L vm hash} h he => by
      by_cases hi : Invokes K env s
      · exact (giver (X := X) W d c hw hm).sys_sound (h.2 hi) he
      · refine result_congr (cpi_base ?_).symm ((R d c env hw hb).sys_sound (own h.1 hi) he)
        exact Bool.eq_false_iff.mpr fun e => hi ((invokes_iff he).mpr e)
    returns := fun {s g} h => ?_ }, id, fun _ _ _ _ h => h.1⟩
  rcases h with ⟨L, m, v, w, cu, he⟩ | ⟨L, vm, hash, he, rfl⟩
  · obtain ⟨t, g', h⟩ := (R d c env hw hb).returns (.inl ⟨L, m, v, w, cu, he⟩)
    exact ⟨t, g', mine (not_invokes he) h, fun hi => absurd hi (not_invokes he)⟩
  by_cases hi : Invokes K env s
  case neg =>
    obtain ⟨t, g', h⟩ := (R d c env hw hb).returns (.inr ⟨L, vm, hash, he, rfl⟩)
    exact ⟨t, g', mine hi h, fun h => absurd h hi⟩
  have hc := (invokes_iff he).mp hi
  obtain ⟨t, g', h1⟩ := (giver (X := X) W d c hw hm).returns (.inr ⟨L, vm, hash, he, rfl⟩)
  have h2 : Gives X c env L vm hash (cpi (progs X) K d c hash vm) s t g' :=
    ⟨(giver (X := X) W d c hw hm).aapcs h1, result_congr rfl ((giver (X := X) W d c hw hm).sys_sound h1 he)⟩
  refine ⟨t, g', ?_, fun _ => h1⟩
  cases d with
  | zero =>
    unfold answers
    refine ⟨fun h => absurd hi h, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
    unfold cpi at h2; rw [ite_eq_left hc] at h2; exact h2
  | succ d =>
    unfold answers
    refine ⟨fun h => absurd hi h, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
    unfold cpi at h2; rw [ite_eq_left hc] at h2
    cases ha : K.ask c hash vm with
    | refuse cu => rw [ha] at h2; exact h2
    | answer vm' => rw [ha] at h2; exact h2
    | run c' v =>
      rw [ha] at h2
      obtain ⟨p, env', m0, m1, k, r1, r2, r3, r4⟩ := ih d rfl c' v (S ha)
      exact ⟨p, env', m0, m1, k, _, r1, r2, r3, r4, h2⟩

theorem StepN.mono {M M' : HostMachine ArmHostedState} (h : ∀ s t, M.step s t → M'.step s t) {k : Nat} {s t : ArmHostedState} (r : StepN M k s t) : StepN M' k s t := by
  induction r with
  | zero => exact .zero _
  | succ h1 _ ih => exact .succ (h _ _ h1) ih

/-- The syscalls of an invocation answer memory calls as the built-in ones do if the runtime's own do and none of these is a call into a program. -/
theorem builtin_mem {d : Nat} {c : γ} (h : ∀ hash ∈ MemSyscalls.memHashes, K.calls hash = false) (own : MemSyscalls.BuiltinMem (K.base d c)) :
    MemSyscalls.BuiltinMem (cpi (progs X) K d c) := by
  obtain ⟨cfg, h0, sc, h1, h2⟩ := own
  exact ⟨cfg, h0, sc, h1, fun hash hm vm => (cpi_base (h hash hm)).trans (h2 hash hm vm)⟩

/-- What the images and the runtime have to be. -/
structure Setting (X : γ → Program) (K : Runtime γ) (R : Hosts X K) : Prop where
  runtime : K.Wf
  starts  : Starts X K
  serves  : ∀ d c env hw hb, Arm64SlowMem.ServesFaults (R d c env hw hb)
  made    : ∀ c, ((X c).image 1).code.size ≠ 0

/-- Every ARM64 image is under 2 GiB. -/
theorem image_small (p : Program) : (p.image 1).code.size < 2 ^ 31 := by
  unfold Program.image
  rw [compileFor_arm64]; exact Arm64TargetCompile.target_small _ _ _

/-- **An image can be placed and called** on every state its program may begin on. -/
theorem enter (p : Program) {v : VmState} (B : Begins p.text v) :
    ∃ (s : Arm64Site) (env : HostEnv) (m : ArmHostedState), env.answers = false ∧ Called s env p v m := by
  have hd : p.text.cfg.maxCallDepth < 2 ^ 31 := p.text.hcfg.callDepth_lt
  have W := Arm64ProgramSim.txPlacement_wf (img := (p.image 1).code) hd (image_small p) B.mem
  have A := Arm64ProgramSim.txState_call (ra := 0#64) (cow := fun _ => false) B.mem W
  have P : Placed ⟨codeAt, ctxAt, frameBase p.text.cfg.maxCallDepth, 0#64⟩ ((Arm64ProgramSim.txPlacement p.text.cfg.maxCallDepth).env (p.image 1).code) p :=
    { wf := W.env, ctx := rfl, img := W.image, room := W.room, deep := W.deep
      place := ⟨show codeAt ≠ 0#64 by decide, show codeAt.toNat + 2 ^ 32 ≤ 2 ^ 64 by decide⟩ }
  exact ⟨_, _, (Arm64ProgramSim.txState (Arm64ProgramSim.txPlacement p.text.cfg.maxCallDepth) (p.image 1).code 0#64 (fun _ => false) v, .of v), rfl, P, A, Arm64ProgramSim.tx_at W, rfl, B.stack⟩

/-- One image, once the calls it makes run right. -/
theorem one {R : Hosts X K} (Z : Setting X K R) (d : Nat) (ih : ∀ e, d = e + 1 → Right X K R e) (c : γ) {p : Arm64Site} {env : HostEnv}
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : ArmHostedState}
    (mem : env.answers = true → MemSyscalls.BuiltinMem (K.base d c) ∧ ∀ hash ∈ MemSyscalls.memHashes, K.calls hash = false)
    (hvm : (X c).text.Starts vm) (hm : Called p env (X c) vm m) (hf : vm.cu.toInt < fuel) (hrun : runFuel (progs X c) (cpi (progs X) K d c) fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN (machine X K R d c env) k m m' ∧ atCleanReturn p m' ∧
      ExportsProved.Reads (readExitCode p m') (readRemCu p m') (readHaltPc p m') (readRetR0 p m') code vmF ∧
      (code = .ok → Arm64ProgramSim.HostReads env vmF.mem m'.1 ∧ m'.2 = .of vmF) := by
  obtain ⟨N, h1, h2⟩ := contract Z.runtime Z.starts d ih c env hm.placed.wf (fun h => (mem h).1) fun h => builtin_mem (mem h).2 (mem h).1
  obtain ⟨hq, hb, hn⟩ := cpi_units (P := progs X) Z.runtime d c
  let host : Arm64Host p ((X c).image 1) (X c).text.ver (X c).text.cfg (cpi (progs X) K d c) :=
    ⟨env, N, h1 (Z.serves d c env _ _), hm.placed.wf, hm.placed.ctx, hm.placed.img, hm.placed.room, hm.placed.deep, hm.placed.place⟩
  rcases image_arm64_ends (X c).text (X c).opt (Z.made c) (cpi_targetWf Z.runtime d c) host hvm ⟨hm.call, hm.at', hm.side, fun _ => hm.stack⟩ hrun with ⟨k, m', r1, r2, r3, r4, r5⟩ | ⟨h3, h4⟩
  · refine ⟨k, m', r1, StepN.mono (fun s t hs => ?_) r2, r3, r4, fun e => r5 e hq hn⟩
    rcases hs with hs | ⟨hs, hs'⟩
    · exact .inl hs
    · exact .inr ⟨hs, h2 _ _ _ _ hs'⟩
  · obtain ⟨code', w, h5, h6⟩ := run_enough (p := progs X c) hq hb fuel vm hf
    rw [hrun] at h5; cases h5
    exact absurd (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; exact h6 h3) h4

/-- Calls run right to every depth. -/
theorem right {R : Hosts X K} (Z : Setting X K R) : ∀ d, Right X K R d := by
  intro d
  induction d with
  | zero => exact go 0 (fun e h => by cases h)
  | succ d ih => exact go (d + 1) (fun e h => by cases h; exact ih)
where
  go (d : Nat) (ih : ∀ e, d = e + 1 → Right X K R e) : Right X K R d := fun c v B => by
    obtain ⟨code, w, h1, -⟩ := run_enough (p := progs X c) (cpi_units (P := progs X) Z.runtime d c).1 (cpi_units (P := progs X) Z.runtime d c).2.1 (enough v) v (by unfold enough; omega)
    obtain ⟨p, env, m0, quiet, C⟩ := enter (X c) B
    obtain ⟨k, m1, -, r1, r2, r3, r4⟩ := one Z d ih c (fun h => by rw [quiet] at h; cases h) B.start C (by unfold enough; omega) h1
    exact ⟨p, env, m0, m1, k, C, r1, r2, by rw [h1]; exact shown_of r3 r4⟩

end

end Arm64

/-- **Programs that call programs, ARM64**, the same: `p` is the placement of the image and `env` that of the context and the native stack. Where the runtime
    lets the image answer memory syscalls itself (`answers`), its own have to be the built-in ones and none of them a call into a program (`mem`). -/
theorem cpi_image_arm64 {γ : Type} {X : γ → Program} {K : Runtime γ} {R : Arm64.Hosts X K} (Z : Arm64.Setting X K R) (d : Nat) (c : γ)
    {p : Arm64AdequacyBundle.Arm64Site} {env : Arm64HostOracle.HostEnv} {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState}
    (mem : env.answers = true → MemSyscalls.BuiltinMem (K.base d c) ∧ ∀ hash ∈ MemSyscalls.memHashes, K.calls hash = false)
    (hvm : (X c).text.Starts vm) (hm : Arm64.Called p env (X c) vm m) (hf : vm.cu.toInt < fuel)
    (hrun : runFuel (X c).text.prog (cpi (progs X) K d c) fuel vm = .halt code vmF) :
    ∃ k m', 1 ≤ k ∧ StepN (Arm64.machine X K R d c env) k m m' ∧ Arm64AdequacyBundle.atCleanReturn p m' ∧
      Reads (Arm64AdequacyBundle.readExitCode p m') (Arm64AdequacyBundle.readRemCu p m') (Arm64AdequacyBundle.readHaltPc p m') (Arm64AdequacyBundle.readRetR0 p m') code vmF ∧
      (code = .ok → Arm64ProgramSim.HostReads env vmF.mem m'.1 ∧ m'.2 = .of vmF) :=
  Arm64.one Z d (fun e _ => Arm64.right Z e) c mem hvm hm hf hrun

/-- **The images are the ones the C interface returns.** When `trjitt_host_compile_with_registries` answers with status 0, its bytes are the image of a `Program`: of the text
    with its calls resolved, for the pipeline and the layout hint of the request. -/
theorem exported {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer arch : UInt32} {textVaddr : UInt64} {maxCallDepth stackFrameSize : UInt32}
    {syscallKeys funcKeysAndPcs order : ByteArray} (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).1 = 0) :
    ∃ p : Program, p.opt = o ∧ p.order = orderOf order ∧ Version.ofFlags sbpfVer = some p.text.ver ∧ p.text.entry = startPc.toNat ∧
      p.text.text = Trjitt.LegacyRegistry.resolveLegacyCalls p.text.ver syscallKeys funcKeysAndPcs code ∧
      (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs order).2 = (p.image arch).code := by
  obtain ⟨T, h1, -, h2, h3, h4⟩ := registries_export hdepth hdepth' hframe hslots hOk
  exact ⟨⟨T, o, orderOf order⟩, rfl, rfl, h1, h2, h3, h4.1⟩

#trjitt_verify_axioms X64.Shown.unique
#trjitt_verify_axioms X64.contract
#trjitt_verify_axioms Arm64.Shown.unique
#trjitt_verify_axioms Arm64.contract
#trjitt_verify_axioms X64.enter
#trjitt_verify_axioms Arm64.enter
#trjitt_verify_axioms Arm64.builtin_mem
#trjitt_verify_axioms cpi_image_x64
#trjitt_verify_axioms cpi_image_arm64
#trjitt_verify_axioms exported

end Trjitt.CpiNative
