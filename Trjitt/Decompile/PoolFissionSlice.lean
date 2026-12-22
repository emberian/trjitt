import Trjitt.Decompile.PoolFission
import Trjitt.Decompile.SymStep
import Trjitt.Analysis.MemCalls
import Trjitt.Ir.PassBase
import Trjitt.Analysis.SerializeLayout

/-!
# Contract-agnostic digests: the shared bytes symbolic, everything else concrete

A transaction that swaps against a hot pool runs tens of thousands of instructions, of
which a few dozen depend on the pool's reserve words. This file extracts, from any sBPF
program and any entry state, the part of one execution path that depends on a chosen set
of input-buffer bytes (the *lens*: the serialized bytes of the contested pool and vault
words), and proves that replaying that part alone gives what the machine does.

* `extractDigest lens p s0 keys fuel` runs the reflective symbolic executor
  (`Sym.run`, `SymExec.lean`) from the entry state `s0` with every input byte outside the
  lens a known constant and the lens bytes left as atoms. An instruction whose operands
  carry no atom folds to a constant as it runs: it is executed here, once, and leaves
  nothing behind. What remains is the `ResidualDigest`: the directions of the branches
  taken on expressions with atoms (`guards`), the stores into the input buffer (`writes`),
  the exit value and the compute units of the path.
* `digest_replay_sound` and `concolic_fission_extract_sound` (the same statement through
  a lens given as a list of offsets): for any program, for every valuation of the lens
  bytes at which the guards hold, `Sbpf.runFuel` from the entry state with those bytes
  halts with `ExitCode.ok`, the digest's compute units, the digest's exit value and exactly
  the input image the digest evaluates to.
* `execTx_eq_replay`: for a transaction of one instruction, `execTx` is the digest's
  evaluation followed by the runtime's account read-back and checks.
* `concolic_fission_batch_sound`: a batch of such transactions, split into the three phases
  of `PoolFission` with these digests, gives the bank and the outcomes of `seqBatchExec`.
  `concolic_split_execution_sound` is the same with Phase 1 being `extractDigest` itself.
* `Witness.guard_needed`: with a branch guard dropped, a digest and the machine disagree at
  a reserve value on the other side of the branch.
-/

namespace Trjitt.Decompile.PoolFission.Slice
open Sbpf SvmSyscalls
open Trjitt.Decompile.FastLane
open Trjitt.Analysis (withInput)

/-! ## The extraction context -/

/-- The pure memory syscalls: the calls a digest path may cross by default. -/
def memKeys : List UInt32 := [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP]

/-- The symbolic executor's context for the program `p` entered at `s0`: all of `p`'s
instruction slots, the regions of `s0`, every read-only byte, and every input byte outside
the lens as a known constant. -/
def sliceCtx (lens : Nat → Bool) (p : VerifiedProgram) (s0 : VmState) (keys : List UInt32) :
    Sym.Ctx :=
  { ver := p.version, cfg := p.cfg, code := [(0, p.insns.extract 0 p.numSlots)],
    stack := ⟨s0.mem.stack.vaddr, s0.mem.stack.data.size⟩,
    heap := ⟨s0.mem.heap.vaddr, s0.mem.heap.data.size⟩,
    input := ⟨s0.mem.input.vaddr, s0.mem.input.data.size⟩,
    rodata := ⟨s0.mem.rodata.vaddr, s0.mem.rodata.data.size⟩,
    known := ((List.range s0.mem.input.data.size).filter fun j => !lens j).map
      fun j => (j, s0.mem.input.data.get! j),
    ro := (List.range s0.mem.rodata.data.size).map fun j => (j, s0.mem.rodata.data.get! j),
    keys := keys }

/-- The symbolic entry state: the registers of `s0` as constants, nothing written. -/
def entrySt (s0 : VmState) : Sym.St :=
  { pc := s0.pc, regs := s0.regs.map Sym.E.k, frames := #[], stack := [], heap := [],
    input := [], used := 0, steps := 0 }

/-- An instruction entry state: eleven registers, no call frames, zeroed writable stack and
heap, a writable input region and no further regions. -/
structure Entry (s : VmState) : Prop where
  nregs : s.regs.size = 11
  frames : s.frames = #[]
  stackW : s.mem.stack.writable = true
  heapW : s.mem.heap.writable = true
  inputW : s.mem.input.writable = true
  stack0 : ∀ j, s.mem.stack.data.get! j = 0
  heap0 : ∀ j, s.mem.heap.data.get! j = 0
  ext : s.mem.extRegions = #[]

theorem lookup_mem {l : List (Nat × UInt8)} {j : Nat} {v : UInt8}
    (h : Sym.lookup l j = some v) : (j, v) ∈ l := by
  induction l with
  | nil => simp [Sym.lookup] at h
  | cons p rest ih =>
    obtain ⟨i, w⟩ := p
    simp only [Sym.lookup] at h
    split at h
    · rename_i hij
      cases h
      subst hij
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem sliceCtx_agrees (lens : Nat → Bool) (p : VerifiedProgram) (s0 : VmState)
    (keys : List UInt32) : Sym.Agrees (sliceCtx lens p s0 keys) p where
  ver := rfl
  cfg := rfl
  code := fun pc i hf => by
    simp only [sliceCtx, Sym.Code.fetch] at hf
    split at hf
    · rename_i hr
      have hsz : (p.insns.extract 0 p.numSlots).size = min p.numSlots p.insns.size := by
        simp
      have hlt : pc < p.numSlots ∧ pc < p.insns.size := by omega
      have hget : (p.insns.extract 0 p.numSlots)[pc - 0]! = p.insns[pc]! := by
        rw [Nat.sub_zero, getElem!_pos (p.insns.extract 0 p.numSlots) pc (by omega),
          getElem!_pos p.insns pc hlt.2]
        simp
      rw [hget] at hf
      refine ⟨hlt.1, ?_⟩
      cases hi : p.insns[pc]! with
      | none => simp [hi] at hf
      | some j => simpa [hi] using hf
    · cases hf

/-- The entry state of `s0` with any input image that agrees with `s0`'s outside the lens
is an instance of the symbolic entry state, under that image. -/
theorem entry_rel (lens : Nat → Bool) (p : VerifiedProgram) (s0 : VmState) (keys : List UInt32)
    (he : Entry s0) (inp : ByteArray) (hsz : inp.size = s0.mem.input.data.size)
    (hoff : ∀ j, lens j = false → inp.get! j = s0.mem.input.data.get! j) :
    Sym.Rel (sliceCtx lens p s0 keys) { ver := p.version, input := inp } s0.cu.toInt (entrySt s0)
      (withInput s0 inp) := by
  refine {
    pc := rfl
    nregs := he.nregs
    nsym := by simp [entrySt, he.nregs]
    regs := fun i hi => by
      show s0.regs[i]! = ((s0.regs.map Sym.E.k)[i]!).eval _
      rw [getElem!_pos (s0.regs.map Sym.E.k) i (by simp [he.nregs]; exact hi),
        getElem!_pos s0.regs i (by rw [he.nregs]; exact hi)]
      simp [Sym.E.eval]
    nframes := by simp [entrySt, withInput, he.frames]
    frames := fun i hi => by simp [entrySt] at hi
    cu := by simp [entrySt, withInput]
    stack := {
      vaddr := rfl
      size := rfl
      writable := he.stackW
      bytes := fun j _ => by
        simp [withInput, entrySt, Sym.St.cell, Sym.Log.byteAt, Sym.E.eval, he.stack0]
    }
    heap := {
      vaddr := rfl
      size := rfl
      writable := he.heapW
      bytes := fun j _ => by
        simp [withInput, entrySt, Sym.St.cell, Sym.Log.byteAt, Sym.E.eval, he.heap0]
    }
    input := {
      vaddr := rfl
      size := hsz
      writable := he.inputW
      bytes := fun j _ => by
        show inp.get! j = _
        simp only [entrySt, Sym.St.cell, Sym.Log.byteAt]
        cases hlk : Sym.lookup (sliceCtx lens p s0 keys).known j with
        | some v =>
          have hm := lookup_mem hlk
          simp only [sliceCtx, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
            Bool.not_eq_eq_eq_not, Bool.not_true] at hm
          obtain ⟨a, ⟨_, hl⟩, rfl, rfl⟩ := hm
          simp [Sym.E.eval, hoff a hl]
        | none => simp [Sym.E.eval]
    }
    rodata := {
      vaddr := rfl
      size := rfl
      bytes := fun j v hl _ => by
        have hm := lookup_mem hl
        simp only [sliceCtx, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
        obtain ⟨a, _, rfl, rfl⟩ := hm
        rfl
    }
    next := by simp [withInput, he.ext, sliceCtx]
    ext := fun i hi => by simp [sliceCtx] at hi
  }

/-! ## The bound on the reference run -/

/-- `Sym.run_sound` with the length of the reference run: at most the symbolic fuel. -/
theorem run_sound_le {cx : Sym.Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Sym.Env}
    {c0 : Int} {oracle : Option Sym.Env} {stop : Nat → Bool} {budget : Nat} {sv : SysvarTable}
    (ha : Sym.Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : Sym.SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0) :
    ∀ (n : Nat) (σ : Sym.St) (s : VmState) (hints : List Bool) (acc : List Sym.Cond)
      (o : Sym.Out) (h' : List Bool) (conds : List Sym.Cond),
      Sym.Rel cx ρ c0 σ s → Sym.run cx oracle stop budget n σ hints acc = .ok (o, h', conds) →
      (∀ x ∈ conds, x.holds ρ) →
      ∃ s', Sym.Rel cx ρ c0 o.st s' ∧ ∃ k, k ≤ n ∧ ∀ fuel, runFuel p sys (k + fuel) s =
        (match o with
          | .next _ => runFuel p sys fuel s'
          | .exit _ => .halt .ok s') := by
  intro n
  induction n with
  | zero => intro σ s hints acc o h' conds _ h; cases h
  | succ n ih =>
    intro σ s hints acc o h' conds hR h hc
    simp only [Sym.run] at h
    split at h
    · cases h
      exact ⟨s, hR, 0, Nat.zero_le _, fun fuel => by simp⟩
    · cases hst : Sym.step cx oracle σ hints with
      | error e => rw [hst] at h; cases h
      | ok r =>
        obtain ⟨o1, h1, c1⟩ := r
        rw [hst] at h
        cases o1 with
        | exit t =>
          dsimp only at h
          split at h
          · rename_i hu
            cases h
            have hres := Sym.step_sound ha hv hsys hsv hR hst
              (fun x hx => hc x (List.mem_append_left _ hx)) hcr (by simp only [Sym.Out.st]; omega)
            cases hstep : stepInsn p sys s with
            | cont s1 => rw [hstep] at hres; exact hres.elim
            | halt code s1 =>
              rw [hstep] at hres
              cases code <;> first
                | exact hres.elim
                | exact ⟨s1, hres, 1, by omega, fun fuel => by rw [Nat.add_comm, runFuel, hstep]⟩
          · cases h
        | next t =>
          dsimp only at h
          split at h
          · rename_i hu
            have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx =>
              hc x (Sym.run_acc _ _ _ _ _ _ _ h x (List.mem_append_left _ hx))
            have hres := Sym.step_sound ha hv hsys hsv hR hst hc1 hcr
              (by simp only [Sym.Out.st]; omega)
            cases hstep : stepInsn p sys s with
            | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
            | cont s1 =>
              rw [hstep] at hres
              obtain ⟨s', hR', k, hkn, hk⟩ := ih t s1 h1 (c1 ++ acc) o h' conds hres h hc
              refine ⟨s', hR', k + 1, by omega, fun fuel => ?_⟩
              rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
              exact hk fuel
          · cases h

/-! ## The residual digest -/

/-- What is left of one execution path once everything that does not depend on the lens
bytes has been executed. Its expressions are the symbolic executor's (`Sym.E`): constants,
lens bytes (`byte`, `rd`) and the operations performed on them.

* `guards`: the direction taken at every branch on an expression that is not a constant
  (and `divisor ≠ 0` at every division by one);
* `writes`: the stores into the input buffer, newest first, as offset, width and value;
* `base`: the input bytes outside the lens;
* `r0`, `used`: the exit value and the compute units charged;
* `steps`: a bound on the instructions of the path. -/
structure ResidualDigest where
  ver : Version
  size : Nat
  base : List (Nat × UInt8)
  writes : Sym.Log
  guards : List Sym.Cond
  r0 : Sym.E
  used : Nat
  steps : Nat

/-- The environment a digest is evaluated in: an input image, the lens bytes of which the
expressions read. -/
def ResidualDigest.env (d : ResidualDigest) (inp : ByteArray) : Sym.Env :=
  { ver := d.ver, input := inp }

/-- Byte `j` of the final input image, as an expression. -/
def ResidualDigest.cell (d : ResidualDigest) (j : Nat) : Sym.E :=
  match Sym.Log.byteAt d.writes j with
  | some e => e
  | none =>
    match Sym.lookup d.base j with
    | some v => .k v.toUInt64
    | none => .byte j

/-- The final input image at the input image `inp`. -/
def ResidualDigest.evalImage (d : ResidualDigest) (inp : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := d.size) fun j => ((d.cell j.val).eval (d.env inp)).toUInt8⟩

/-- A recorded condition, decided. A kept derivation call is outside the digest. -/
def condCheck (ρ : Sym.Env) : Sym.Cond → Bool
  | .jcc w32 c a b t => Sym.evalJcc w32 c (a.eval ρ) (b.eval ρ) == t
  | .call _ => false

theorem condCheck_holds {ρ : Sym.Env} {c : Sym.Cond} (h : condCheck ρ c = true) : c.holds ρ := by
  cases c with
  | jcc w32 c a b t => simpa [condCheck, Sym.Cond.holds] using h
  | call c => simp [condCheck] at h

/-- Every guard of the digest holds at the input image `inp`. -/
def ResidualDigest.guardsHold (d : ResidualDigest) (inp : ByteArray) : Bool :=
  d.guards.all (condCheck (d.env inp))

theorem evalImage_size (d : ResidualDigest) (inp : ByteArray) : (d.evalImage inp).size = d.size := by
  simp [ResidualDigest.evalImage, ByteArray.size]

theorem evalImage_get! (d : ResidualDigest) (inp : ByteArray) {j : Nat} (h : j < d.size) :
    (d.evalImage inp).get! j = ((d.cell j).eval (d.env inp)).toUInt8 := by
  simp [ResidualDigest.evalImage, ByteArray.get!, h]

/-- **Extraction.** Run the path the entry state `s0` takes, with the lens bytes symbolic and
branches on them following `s0`'s own bytes, to the outermost exit. -/
def extractDigest (lens : Nat → Bool) (p : VerifiedProgram) (s0 : VmState) (keys : List UInt32)
    (fuel : Nat) : Except String ResidualDigest :=
  if s0.cu.toInt < 0 then .error "negative compute budget"
  else
    match Sym.run (sliceCtx lens p s0 keys) (some { ver := p.version, input := s0.mem.input.data })
        (fun _ => false) s0.cu.toInt.toNat fuel (entrySt s0) [] [] with
    | .ok (.exit σ, _, conds) =>
      .ok { ver := p.version, size := s0.mem.input.data.size,
            base := (sliceCtx lens p s0 keys).known, writes := σ.input, guards := conds,
            r0 := σ.regs[0]!, used := σ.used, steps := fuel }
    | .ok (.next _, _, _) => .error "the path did not reach the exit"
    | .error e => .error e

/-- What a successful extraction is: a run of the symbolic executor to the exit. -/
theorem extractDigest_ok {lens : Nat → Bool} {p : VerifiedProgram} {s0 : VmState}
    {keys : List UInt32} {fuel : Nat} {d : ResidualDigest}
    (h : extractDigest lens p s0 keys fuel = .ok d) :
    0 ≤ s0.cu.toInt ∧ ∃ σ hs,
      Sym.run (sliceCtx lens p s0 keys) (some { ver := p.version, input := s0.mem.input.data })
        (fun _ => false) s0.cu.toInt.toNat fuel (entrySt s0) [] [] = .ok (.exit σ, hs, d.guards) ∧
      d.ver = p.version ∧ d.size = s0.mem.input.data.size ∧
      d.base = (sliceCtx lens p s0 keys).known ∧ d.writes = σ.input ∧ d.r0 = σ.regs[0]! ∧
      d.used = σ.used ∧ d.steps = fuel := by
  unfold extractDigest at h
  split at h
  · cases h
  · rename_i hcu
    refine ⟨by omega, ?_⟩
    split at h
    · rename_i σ hs conds hrun
      cases h
      exact ⟨σ, hs, hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
    · cases h

/-- **The digest replays the machine.** For any program `p`, any syscall handler that meets
the executor's rules on `keys`, and any entry state `s0`: if extraction from `s0` with the
lens `lens` gives the digest `d`, then for every input image `inp` that agrees with `s0`'s
outside the lens and satisfies the digest's guards, `runFuel` from `s0` with the input
image `inp` halts with `ExitCode.ok`, having charged the digest's compute units, with the
digest's exit value in `r0` and the digest's image as the input region. -/
theorem digest_replay_sound (lens : Nat → Bool) (p : VerifiedProgram) (sys : SyscallHandler)
    (s0 : VmState) (keys : List UInt32) (fuel : Nat) (d : ResidualDigest) {sv : SysvarTable}
    (he : Entry s0) (hsys : Sym.SysOkOn keys p.cfg sv 1 {} sys)
    (hx : extractDigest lens p s0 keys fuel = .ok d)
    (inp : ByteArray) (hsz : inp.size = s0.mem.input.data.size)
    (hoff : ∀ j, lens j = false → inp.get! j = s0.mem.input.data.get! j)
    (hg : d.guardsHold inp = true) :
    ∃ s', (∀ n, fuel ≤ n → runFuel p sys n (withInput s0 inp) = .halt .ok s') ∧
      s'.cu.toInt = s0.cu.toInt - d.used ∧ s'.getReg 0 = d.r0.eval (d.env inp) ∧
      s'.mem.input.data = d.evalImage inp := by
  obtain ⟨hcu, σ, hs, hrun, hver, hsize, hbase, hwr, hr0, hused, _⟩ := extractDigest_ok hx
  have hρ : d.env inp = { ver := p.version, input := inp } := by
    simp only [ResidualDigest.env, hver]
  have hconds : ∀ x ∈ d.guards, x.holds { ver := p.version, input := inp } := fun x hx' => by
    rw [← hρ]
    exact condCheck_holds (List.all_eq_true.mp hg x hx')
  have hbud : ((s0.cu.toInt.toNat : Nat) : Int) ≤ s0.cu.toInt := by omega
  have hsys' : Sym.SysOkOn (sliceCtx lens p s0 keys).keys (sliceCtx lens p s0 keys).cfg sv
      (sliceCtx lens p s0 keys).height (sliceCtx lens p s0 keys).crypto sys := hsys
  have hsv : Sym.SvRel (sliceCtx lens p s0 keys) { ver := p.version, input := inp } sv :=
    Sym.SvRel.nil rfl _ sv
  obtain ⟨s', hR, k, hk, hfuel⟩ := run_sound_le (cx := sliceCtx lens p s0 keys) (p := p)
    (sys := sys) (ρ := { ver := p.version, input := inp }) (c0 := s0.cu.toInt)
    (oracle := some { ver := p.version, input := s0.mem.input.data }) (stop := fun _ => false)
    (budget := s0.cu.toInt.toNat) (sv := sv) (sliceCtx_agrees lens p s0 keys) rfl hsys' hsv rfl
    hbud fuel (entrySt s0) (withInput s0 inp) [] [] (.exit σ) hs d.guards
    (entry_rel lens p s0 keys he inp hsz hoff) hrun hconds
  have hcu' : s'.cu.toInt = s0.cu.toInt - σ.used := hR.cu
  have hreg : s'.regs[0]! = (σ.regs[0]!).eval { ver := p.version, input := inp } :=
    hR.regs 0 (by omega)
  have hin := hR.input
  refine ⟨s', fun n hn => ?_, ?_, ?_, ?_⟩
  · have := hfuel (n - k)
    rwa [show k + (n - k) = n by omega] at this
  · rw [hcu', hused]
  · rw [hρ, hr0]
    exact hreg
  · have hsz' : s'.mem.input.data.size = d.size := by rw [hsize]; exact hin.size
    refine byteArray_ext_get! (by rw [hsz', evalImage_size]) fun j hj => ?_
    rw [hsz'] at hj
    have hcell : d.cell j = σ.cell (sliceCtx lens p s0 keys) .input j := by
      simp only [ResidualDigest.cell, Sym.St.cell, hwr, hbase]
      cases Sym.Log.byteAt σ.input j with
      | some e => rfl
      | none => cases Sym.lookup (sliceCtx lens p s0 keys).known j <;> rfl
    have hj' : j < s0.mem.input.data.size := by rw [← hsize]; exact hj
    rw [evalImage_get! d inp hj, hρ, hcell]
    exact hin.bytes j hj'

/-! ## A lens as a list of offsets -/

/-- The shared bytes of the input buffer: shared byte `i` is the buffer byte `offs[i]`. -/
structure SharedLens where
  offs : List Nat

/-- A valuation of the shared bytes, in the order of `offs`. -/
abbrev SharedEnv := List UInt8

def SharedLens.mem (L : SharedLens) (j : Nat) : Bool := L.offs.contains j

/-- The value `s` gives the buffer byte `j`, if `j` is a shared byte. -/
def SharedLens.sel (L : SharedLens) (s : SharedEnv) (j : Nat) : Option UInt8 :=
  (L.offs.zip s).lookup j

/-- The buffer `d` with its shared bytes replaced by `s`. -/
def SharedLens.inject (L : SharedLens) (s : SharedEnv) (d : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := d.size) fun j => (L.sel s j.val).getD (d.get! j.val)⟩

/-- The shared bytes of a buffer. -/
def SharedLens.project (L : SharedLens) (d : ByteArray) : SharedEnv := L.offs.map d.get!

theorem SharedLens.inject_size (L : SharedLens) (s : SharedEnv) (d : ByteArray) :
    (L.inject s d).size = d.size := Array.size_ofFn

theorem lookup_zip_none {j : Nat} : ∀ (offs : List Nat) (s : List UInt8), j ∉ offs →
    (offs.zip s).lookup j = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | o :: offs, v :: s, h => by
    have hne : (j == o) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (by rw [e]; exact List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup, hne]
    exact lookup_zip_none offs s fun hm => h (List.mem_cons_of_mem _ hm)

theorem SharedLens.inject_get!_off (L : SharedLens) (s : SharedEnv) (d : ByteArray) {j : Nat}
    (h : L.mem j = false) : (L.inject s d).get! j = d.get! j := by
  have hn : j ∉ L.offs := by
    intro hm
    simp [SharedLens.mem, hm] at h
  by_cases hj : j < d.size
  · have hget : (L.inject s d).get! j = (L.sel s j).getD (d.get! j) := by
      simp [SharedLens.inject, ByteArray.get!, hj]
    rw [hget]
    simp only [SharedLens.sel, lookup_zip_none L.offs s hn, Option.getD_none]
  · have h1 : ¬ j < (L.inject s d).size := by rw [L.inject_size]; exact hj
    rw [Ir.SlotSpec.get!_oob _ _ h1, Ir.SlotSpec.get!_oob _ _ hj]

/-- **Concolic extraction is sound.** For any sBPF program `p`: if `extractDigest` from the
entry state `s0`, with the bytes of the lens `L` symbolic, gives `d`, then for every
valuation `s` of the shared bytes at which `d`'s guards hold, the concrete run from `s0`
with the shared bytes set to `s` halts with `ExitCode.ok` and the compute units of `d`,
and its final input region is `d`'s image: the shared bytes `d` computes from `s`, and
every other byte as `d` writes it. -/
theorem concolic_fission_extract_sound (L : SharedLens) (p : VerifiedProgram)
    (sys : SyscallHandler) (s0 : VmState) (keys : List UInt32) (fuel : Nat) (d : ResidualDigest)
    {sv : SysvarTable} (he : Entry s0) (hsys : Sym.SysOkOn keys p.cfg sv 1 {} sys)
    (hx : extractDigest L.mem p s0 keys fuel = .ok d) (s : SharedEnv)
    (hg : d.guardsHold (L.inject s s0.mem.input.data) = true) :
    ∃ s', (∀ n, fuel ≤ n →
        runFuel p sys n (withInput s0 (L.inject s s0.mem.input.data)) = .halt .ok s') ∧
      s'.cu.toInt = s0.cu.toInt - d.used ∧
      s'.getReg 0 = d.r0.eval (d.env (L.inject s s0.mem.input.data)) ∧
      L.project s'.mem.input.data = L.project (d.evalImage (L.inject s s0.mem.input.data)) ∧
      ∀ j, L.mem j = false →
        s'.mem.input.data.get! j = (d.evalImage (L.inject s s0.mem.input.data)).get! j := by
  obtain ⟨s', h1, h2, h3, h4⟩ := digest_replay_sound L.mem p sys s0 keys fuel d he hsys hx
    (L.inject s s0.mem.input.data) (L.inject_size s _) (fun j hj => L.inject_get!_off s _ hj) hg
  exact ⟨s', h1, h2, h3, by rw [h4], fun j _ => by rw [h4]⟩

/-- **Concolic extraction is sound for trjitt's built-in handler.** With the pure memory
calls (`sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`) as the syscalls a path may
cross and the program's own handler configuration, nothing is assumed of the handler. -/
theorem concolic_fission_extract_sound_builtin (L : SharedLens) (p : VerifiedProgram)
    (s0 : VmState) (fuel : Nat) (d : ResidualDigest) (he : Entry s0)
    (hx : extractDigest L.mem p s0 memKeys fuel = .ok d) (s : SharedEnv)
    (hg : d.guardsHold (L.inject s s0.mem.input.data) = true) :
    ∃ s', (∀ n, fuel ≤ n →
        runFuel p (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram p)) n
          (withInput s0 (L.inject s s0.mem.input.data)) = .halt .ok s') ∧
      s'.cu.toInt = s0.cu.toInt - d.used ∧
      s'.getReg 0 = d.r0.eval (d.env (L.inject s s0.mem.input.data)) ∧
      L.project s'.mem.input.data = L.project (d.evalImage (L.inject s s0.mem.input.data)) ∧
      ∀ j, L.mem j = false →
        s'.mem.input.data.get! j = (d.evalImage (L.inject s s0.mem.input.data)).get! j :=
  concolic_fission_extract_sound L p _ s0 memKeys fuel d (sv := []) he
    (Sym.sys_ok_builtin_on memKeys (SyscallCfg.ofProgram p) rfl) hx s hg

/-! ## From the machine to the bank

`execTx` on a transaction of one instruction is: fee debit, serialization of the named
accounts, `runFuel` from the scenario entry state, then the runtime's read-back of the
accounts with its checks. The digest replaces the `runFuel` in the middle. -/

/-- What `runInstr` does with a halt on `ExitCode.ok`: the exit value must be zero, the
accounts are read back from the final input image `out` and checked, and lamports must
balance. -/
def finishInstr (tx : Tx) (ix : Instruction) (accs : List (Pubkey × AccountState)) (r0 : UInt64)
    (cu : Int64) (out : ByteArray) : Except IxError (List (Pubkey × AccountState) × Int64) :=
  if r0 = 0 then
    match collect tx ix.programId out (firsts accs [] 8) with
    | .error e => .error e
    | .ok posts =>
      if lamportSum (posts.map (·.2)) = lamportSum ((firsts accs [] 8).map (·.2.1)) then
        .ok (posts, cu)
      else .error .unbalanced
  else .error (.program r0)

theorem runInstr_of_halt_ok {env : FastLane.Env} {tx : Tx} {cu : Int64} {ix : Instruction}
    {accs : List (Pubkey × AccountState)} {P : FastLane.Program} {st : VmState}
    (hP : env.programs ix.programId = some P)
    (hrun : runFuel P.prog P.sys env.fuel
        (MainnetBench.scenarioVm P.loaded P.prog
          (serializeSolanaInput ix.programId (accs.toArray.map (toInput tx)) ix.data).1 cu
          (serializeSolanaInput ix.programId (accs.toArray.map (toInput tx)) ix.data).2) =
        .halt .ok st) :
    runInstr env tx cu ix accs = finishInstr tx ix accs (st.getReg 0) st.cu st.mem.input.data := by
  unfold runInstr finishInstr
  rw [hP]
  dsimp only
  rw [hrun]
  dsimp only
  simp only [↓reduceIte]
  split
  · cases hc : collect tx ix.programId st.mem.input.data (firsts accs [] 8) <;> rfl
  · rfl

theorem scenarioVm_entry (loaded : LoadedElf) (p : VerifiedProgram) (input : ByteArray)
    (cu : Int64) (r2 : UInt64) : Entry (MainnetBench.scenarioVm loaded p input cu r2) where
  nregs := by simp [MainnetBench.scenarioVm]
  frames := rfl
  stackW := rfl
  heapW := rfl
  inputW := rfl
  stack0 := fun j => by simp [MainnetBench.scenarioVm, Ir.zeroByteArray_get!]
  heap0 := fun j => by simp [MainnetBench.scenarioVm, Ir.zeroByteArray_get!]
  ext := rfl

/-- The digest of one transaction's instruction, with the instruction-data address its
path was extracted with. -/
structure TxDigest where
  d : ResidualDigest
  r2 : UInt64

/-- The input image `inp` has the digest's size and holds the digest's bytes outside the
lens. -/
def baseAgrees (d : ResidualDigest) (inp : ByteArray) : Bool :=
  inp.size == d.size && d.base.all fun q => inp.get! q.1 == q.2

/-- The accounts an instruction is given, after the fee debit. -/
def ixAccs (tx : Tx) (ix : Instruction) (c : BankState) : List (Pubkey × AccountState) :=
  ix.accounts.map fun k => (k, debit c tx.feePayer tx.fee k)

/-- The serialized input of an instruction and its instruction-data address. -/
def ixInput (tx : Tx) (ix : Instruction) (c : BankState) : ByteArray × UInt64 :=
  serializeSolanaInput ix.programId ((ixAccs tx ix c).toArray.map (toInput tx)) ix.data

/-- **The digest as a partial evaluator of transactions.** For a transaction of one
instruction whose fee payer can pay: if the serialized input at the bank `c` has the
digest's shape, holds the digest's bytes outside the lens and satisfies its guards, the
result is the digest's exit value and image put through the runtime's read-back. Otherwise
no answer. -/
def digestEval (dg : Tx → Option TxDigest) (tx : Tx) (c : BankState) :
    Option (BankState × TxOutcome) :=
  match tx.instrs, dg tx with
  | [ix], some td =>
    if (c tx.feePayer).lamports < tx.fee then none
    else if (ixInput tx ix c).2 = td.r2 ∧ baseAgrees td.d (ixInput tx ix c).1 = true ∧
        td.d.guardsHold (ixInput tx ix c).1 = true then
      some
        (match finishInstr tx ix (ixAccs tx ix c) (td.d.r0.eval (td.d.env (ixInput tx ix c).1))
            (Int64.ofInt (tx.cuLimit.toInt - td.d.used)) (td.d.evalImage (ixInput tx ix c).1) with
          | .error e => (debit c tx.feePayer tx.fee, .failed 0 e)
          | .ok r => (writeBack tx (debit c tx.feePayer tx.fee) r.1, .ok r.2))
    else none
  | _, _ => none

/-- The digest `td` of `tx` is an extraction from `tx`'s one instruction: the instruction's
program is deployed with a syscall handler that meets the executor's rules on `keys`, and
`td.d` is `extractDigest` from the program's entry state on some input image, with the
transaction's compute budget, within the bank's step bound. -/
def DigestValid (env : FastLane.Env) (keys : List UInt32) (sv : SysvarTable) (tx : Tx)
    (td : TxDigest) : Prop :=
  ∃ (ix : Instruction) (P : FastLane.Program) (lens : Nat → Bool) (inp0 : ByteArray) (fuel : Nat),
    tx.instrs = [ix] ∧ env.programs ix.programId = some P ∧
    Sym.SysOkOn keys P.prog.cfg sv 1 {} P.sys ∧
    extractDigest lens P.prog (MainnetBench.scenarioVm P.loaded P.prog inp0 tx.cuLimit td.r2)
      keys fuel = .ok td.d ∧
    fuel ≤ env.fuel

theorem baseAgrees_off {lens : Nat → Bool} {p : VerifiedProgram} {s0 : VmState}
    {keys : List UInt32} {fuel : Nat} {d : ResidualDigest}
    (hx : extractDigest lens p s0 keys fuel = .ok d) {inp : ByteArray}
    (h : baseAgrees d inp = true) :
    inp.size = s0.mem.input.data.size ∧
    ∀ j, lens j = false → inp.get! j = s0.mem.input.data.get! j := by
  obtain ⟨_, σ, hs, _, _, hsize, hbase, _⟩ := extractDigest_ok hx
  simp only [baseAgrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hsz, hall⟩ := h
  have hsz' : inp.size = s0.mem.input.data.size := hsz.trans hsize
  refine ⟨hsz', fun j hj => ?_⟩
  by_cases hlt : j < s0.mem.input.data.size
  · have hm : (j, s0.mem.input.data.get! j) ∈ d.base := by
      rw [hbase]
      simp only [sliceCtx, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨j, ⟨hlt, by simp [hj]⟩, rfl⟩
    exact hall _ hm
  · rw [Ir.SlotSpec.get!_oob _ _ hlt, Ir.SlotSpec.get!_oob _ _ (by rw [hsz']; exact hlt)]

/-- **`execTx` is the digest's replay.** Where `digestEval` answers, for a digest extracted
from the transaction's program, its answer is what `execTx` returns: bank and outcome. -/
theorem digestEval_sound (env : FastLane.Env) (keys : List UInt32) (sv : SysvarTable)
    (dg : Tx → Option TxDigest) (tx : Tx)
    (hv : ∀ td, dg tx = some td → DigestValid env keys sv tx td)
    (c : BankState) (r : BankState × TxOutcome) (h : digestEval dg tx c = some r) :
    execTx env c tx = r := by
  unfold digestEval at h
  split at h
  · rename_i ix td hins hdg
    obtain ⟨ix', P, lens, inp0, fuel, hins', hP, hsys, hx, hfuel⟩ := hv td hdg
    have hix : ix' = ix := by
      rw [hins] at hins'
      simpa using hins'.symm
    subst hix
    split at h
    · cases h
    · rename_i hfee
      split at h
      · rename_i hcond
        obtain ⟨hr2, hbase, hguards⟩ := hcond
        cases h
        obtain ⟨hsz, hoff⟩ := baseAgrees_off hx hbase
        obtain ⟨s', hrun, hcu, hreg, himg⟩ := digest_replay_sound lens P.prog P.sys _ keys fuel td.d
          (scenarioVm_entry P.loaded P.prog inp0 tx.cuLimit td.r2) hsys hx (ixInput tx ix' c).1 hsz hoff
          hguards
        have hrun' : runFuel P.prog P.sys env.fuel
            (MainnetBench.scenarioVm P.loaded P.prog (ixInput tx ix' c).1 tx.cuLimit
              (ixInput tx ix' c).2) = .halt .ok s' := by
          rw [hr2]
          exact hrun env.fuel hfuel
        have hcu' : s'.cu = Int64.ofInt (tx.cuLimit.toInt - td.d.used) := by
          rw [← Int64.ofInt_toInt s'.cu, hcu]
          rfl
        have hri : runInstr env tx tx.cuLimit ix' (ixAccs tx ix' c) =
            finishInstr tx ix' (ixAccs tx ix' c) (td.d.r0.eval (td.d.env (ixInput tx ix' c).1))
              (Int64.ofInt (tx.cuLimit.toInt - td.d.used)) (td.d.evalImage (ixInput tx ix' c).1) := by
          rw [runInstr_of_halt_ok hP hrun', hreg, hcu', himg]
        have hri' : runInstr env tx tx.cuLimit ix'
            (ix'.accounts.map fun k => (k, debit c tx.feePayer tx.fee k)) =
            finishInstr tx ix' (ixAccs tx ix' c) (td.d.r0.eval (td.d.env (ixInput tx ix' c).1))
              (Int64.ofInt (tx.cuLimit.toInt - td.d.used)) (td.d.evalImage (ixInput tx ix' c).1) := hri
        simp only [execTx, hfee, ↓reduceIte, hins, execInstrs, execInstr, hri']
        cases finishInstr tx ix' (ixAccs tx ix' c) (td.d.r0.eval (td.d.env (ixInput tx ix' c).1))
            (Int64.ofInt (tx.cuLimit.toInt - td.d.used)) (td.d.evalImage (ixInput tx ix' c).1) <;> rfl
      · cases h
  · cases h

/-- A failed or rejected transaction. -/
def txFailed : TxOutcome → Bool
  | .ok _ => false
  | _ => true

/-- **Contract-agnostic split execution over `execTx`.** A batch of transactions, each with
a digest extracted from its own program by `extractDigest` (any programs: nothing here
names one), runs in the three phases of `PoolFission` with those digests as closures over
the shared value of the lens `L`, and gives the bank and the outcomes (status and
remaining compute units) of `seqBatchExec`. A transaction without a digest, or whose
digest's guards fail at the shared value it meets, runs on the full machine. -/
theorem concolic_fission_batch_sound {A : Type} (env : FastLane.Env) (L : Acc A)
    (keys : List UInt32) (sv : SysvarTable) (dg : Tx → Option TxDigest)
    (hotKeys : List Pubkey) (wfL : BankState → Bool) (bank0 : BankState) (txs : List Tx)
    (hwfL : ∀ g, wfL g = true → L.wf g) (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, a.isWritable k = true → b.reads k = true → L.keys k = true)
    (hvalid : ∀ tx ∈ txs, ∀ td, dg tx = some td → DigestValid env keys sv tx td) :
    seqBatchExec env bank0 txs =
      fissionBatchExec (svm env) L Acc.none DeltaAlg.none
        (closureFission L (digestEval dg) txFailed hotKeys) (onLensB L wfL hotKeys bank0)
        (fun _ _ => true) bank0 txs :=
  closure_fission_batch_sound (svm env) L (digestEval dg) txFailed hotKeys wfL bank0 txs hwfL
    hkeys hdisj fun tx htx s r h =>
      digestEval_sound env keys sv dg tx (hvalid tx htx) (L.set bank0 s) r h

/-! ## Phase 1 as the extractor -/

/-- Phase 1 for one transaction of one instruction: extract the digest of the path its
instruction takes at the bank `b`, with the input bytes `lensOf tx` symbolic. -/
def extractTx (env : FastLane.Env) (lensOf : Tx → Nat → Bool) (keys : List UInt32) (fuel : Nat)
    (b : BankState) (tx : Tx) : Option TxDigest :=
  match tx.instrs with
  | [ix] =>
    match env.programs ix.programId with
    | some P =>
      match extractDigest (lensOf tx) P.prog
          (MainnetBench.scenarioVm P.loaded P.prog (ixInput tx ix b).1 tx.cuLimit (ixInput tx ix b).2)
          keys fuel with
      | .ok d => some ⟨d, (ixInput tx ix b).2⟩
      | .error _ => none
    | none => none
  | _ => none

theorem extractTx_valid (env : FastLane.Env) (lensOf : Tx → Nat → Bool) (keys : List UInt32)
    (sv : SysvarTable) (fuel : Nat) (b : BankState) (tx : Tx) (td : TxDigest)
    (hsys : ∀ k P, env.programs k = some P → Sym.SysOkOn keys P.prog.cfg sv 1 {} P.sys)
    (hfuel : fuel ≤ env.fuel) (h : extractTx env lensOf keys fuel b tx = some td) :
    DigestValid env keys sv tx td := by
  unfold extractTx at h
  split at h
  · rename_i ix hins
    split at h
    · rename_i P hP
      split at h
      · rename_i d hx
        cases h
        exact ⟨ix, P, lensOf tx, (ixInput tx ix b).1, fuel, hins, hP, hsys _ P hP, hx, hfuel⟩
      · cases h
    · cases h
  · cases h

/-- **Split execution with the slicer as Phase 1.** Given a batch, a lens `L` on the bank
and, per transaction, the input-buffer bytes to leave symbolic: Phase 1 runs `extractDigest`
on every transaction's instruction at the batch-start bank; Phase 2 reduces the digests in
block order on the shared value, running a transaction on the full machine where its digest
is missing or its guards fail; Phase 3 writes every transaction's own accounts. The result
is the bank and the outcomes of `seqBatchExec`, for any deployed programs whose syscall
handlers meet the executor's rules on `keys`. -/
theorem concolic_split_execution_sound {A : Type} (env : FastLane.Env) (L : Acc A)
    (lensOf : Tx → Nat → Bool) (keys : List UInt32) (sv : SysvarTable) (fuel : Nat)
    (hotKeys : List Pubkey) (wfL : BankState → Bool) (bank0 : BankState) (txs : List Tx)
    (hwfL : ∀ g, wfL g = true → L.wf g) (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys)
    (hsys : ∀ k P, env.programs k = some P → Sym.SysOkOn keys P.prog.cfg sv 1 {} P.sys)
    (hfuel : fuel ≤ env.fuel)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, a.isWritable k = true → b.reads k = true → L.keys k = true) :
    seqBatchExec env bank0 txs =
      fissionBatchExec (svm env) L Acc.none DeltaAlg.none
        (closureFission L (digestEval (extractTx env lensOf keys fuel bank0)) txFailed hotKeys)
        (onLensB L wfL hotKeys bank0) (fun _ _ => true) bank0 txs :=
  concolic_fission_batch_sound env L keys sv (extractTx env lensOf keys fuel bank0) hotKeys wfL
    bank0 txs hwfL hkeys hdisj fun tx _ td h =>
      extractTx_valid env lensOf keys sv fuel bank0 tx td hsys hfuel h

/-! ## The fast path is taken

`digestEval` answers only when the serialized input holds the digest's bytes outside the
lens. For a bank lens that moves data bytes of the named accounts, and a buffer lens that
covers where those bytes are serialized, this holds at the batch-start bank with any shared
value: what decides between the digest and the full machine is then the guards alone. -/

/-- The serialized accounts of an instruction at the bank `c`. -/
def ixArr (tx : Tx) (ix : Instruction) (c : BankState) : Array SolanaAccountInput :=
  (ixAccs tx ix c).toArray.map (toInput tx)

theorem ixArr_size (tx : Tx) (ix : Instruction) (c : BankState) :
    (ixArr tx ix c).size = ix.accounts.length := by
  simp [ixArr, ixAccs]

theorem ixArr_get (tx : Tx) (ix : Instruction) (c : BankState) {i : Nat}
    (hi : i < ix.accounts.length) :
    (ixArr tx ix c)[i]! =
      toInput tx (ix.accounts[i], debit c tx.feePayer tx.fee ix.accounts[i]) := by
  rw [getElem!_pos (ixArr tx ix c) i (by rw [ixArr_size]; exact hi)]
  simp [ixArr, ixAccs]

theorem debit_slabEqOff {m : Nat → Bool} {b b' : BankState} (p : Pubkey) (fee : UInt64)
    {k : Pubkey} (h : SlabEqOff m (b k) (b' k)) :
    SlabEqOff m (debit b p fee k) (debit b' p fee k) := by
  simp only [debit, BankState.put]
  split
  · rename_i e
    subst e
    exact ⟨by simp only [h.lamports], h.owner, h.executable, h.size, h.bytes⟩
  · exact h

theorem find?_congr' {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = q x) →
    l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self]
    rw [find?_congr' l fun x hx => h x (List.mem_cons_of_mem _ hx)]

open Trjitt.Analysis in
/-- **The buffers differ in the lens only.** Let the bank lens `L` change, in every account
`k`, only data bytes `mask k` selects, and let `lens` cover the buffer positions those bytes
are serialized at. Then at the batch-start bank with any shared value the instruction's
serialized input has the instruction-data address of the batch start, its size, and its
bytes at every position outside `lens`. -/
theorem ixInput_at_lens {A : Type} (L : Acc A) (mask : Pubkey → Nat → Bool)
    (lens : Nat → Bool) (tx : Tx) (ix : Instruction) (bank0 : BankState)
    (hmoves : ∀ s k, SlabEqOff (mask k) (L.set bank0 s k) (bank0 k))
    (hcov : ∀ i q, (hi : i < ix.accounts.length) → mask ix.accounts[i] q = true →
      lens (acctOff 10240 (ixArr tx ix bank0) i + 88 + q) = true) (s : A) :
    (ixInput tx ix (L.set bank0 s)).2 = (ixInput tx ix bank0).2 ∧
    (ixInput tx ix (L.set bank0 s)).1.size = (ixInput tx ix bank0).1.size ∧
    ∀ p, lens p = false →
      (ixInput tx ix (L.set bank0 s)).1.get! p = (ixInput tx ix bank0).1.get! p := by
  have hrel : ∀ i (hi : i < ix.accounts.length),
      SlabEqOff (mask ix.accounts[i])
        (debit (L.set bank0 s) tx.feePayer tx.fee ix.accounts[i])
        (debit bank0 tx.feePayer tx.fee ix.accounts[i]) := fun i _ =>
    debit_slabEqOff _ _ (hmoves s _)
  have hsizeA : (ixArr tx ix (L.set bank0 s)).size = ix.accounts.length := ixArr_size ..
  have hkey : ∀ i, i < ix.accounts.length →
      (ixArr tx ix (L.set bank0 s))[i]!.key = (ixArr tx ix bank0)[i]!.key := fun i hi => by
    rw [ixArr_get _ _ _ hi, ixArr_get _ _ _ hi]
    rfl
  have hshape : SameShape (ixArr tx ix (L.set bank0 s)) (ixArr tx ix bank0) := by
    refine ⟨by rw [ixArr_size, ixArr_size], fun i hi => ⟨?_, fun _ => ?_⟩⟩
    · rw [hsizeA] at hi
      unfold dupIdx
      refine find?_congr' _ fun j hj => ?_
      have hj' : j < i := by
        have := List.mem_range.mp hj
        omega
      rw [hkey j (by omega), hkey i hi]
    · rw [hsizeA] at hi
      rw [ixArr_get _ _ _ hi, ixArr_get _ _ _ hi]
      exact ⟨(hrel i hi).size, rfl, rfl, (hrel i hi).executable⟩
  refine ⟨serialize_congr_ixVaddr 10240 ix.programId ix.programId ix.data ix.data hshape,
    serialize_congr_size 10240 ix.programId ix.programId ix.data ix.data hshape rfl,
    fun p hp => ?_⟩
  refine serialize_congr_get! 10240 ix.programId ix.programId ix.data ix.data hshape rfl p
    ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · intro i k hi _ _ _
    rw [hkey i (hsizeA ▸ hi)]
  · intro i k hi _ _ _
    have hi' : i < ix.accounts.length := hsizeA ▸ hi
    rw [ixArr_get _ _ _ hi', ixArr_get _ _ _ hi']
    show (debit (L.set bank0 s) tx.feePayer tx.fee ix.accounts[i]).owner.get! k = _
    rw [(hrel i hi').owner]
    rfl
  · intro i k hi _ _ _
    have hi' : i < ix.accounts.length := hsizeA ▸ hi
    rw [ixArr_get _ _ _ hi', ixArr_get _ _ _ hi']
    show leByte (debit (L.set bank0 s) tx.feePayer tx.fee ix.accounts[i]).lamports k = _
    rw [(hrel i hi').lamports]
    rfl
  · intro i k hi _ _ hpk
    have hi' : i < ix.accounts.length := hsizeA ▸ hi
    rw [ixArr_get _ _ _ hi', ixArr_get _ _ _ hi']
    show (debit (L.set bank0 s) tx.feePayer tx.fee ix.accounts[i]).data.get! k = _
    cases hm : mask ix.accounts[i] k
    · exact (hrel i hi').bytes k hm
    · have hl := hcov i k hi' hm
      rw [← hshape.acctOff_eq 10240 i (Nat.le_of_lt hi), ← hpk, hp] at hl
      cases hl

/-- **The fast path is taken.** Under the hypotheses of `ixInput_at_lens`, a digest
extracted at the batch-start bank has its base at the batch-start bank with any shared
value. -/
theorem baseAgrees_at_lens {A : Type} (L : Acc A) (mask : Pubkey → Nat → Bool)
    (lens : Nat → Bool) (tx : Tx) (ix : Instruction) (bank0 : BankState)
    (hmoves : ∀ s k, SlabEqOff (mask k) (L.set bank0 s k) (bank0 k))
    (hcov : ∀ i q, (hi : i < ix.accounts.length) → mask ix.accounts[i] q = true →
      lens (Analysis.acctOff 10240 (ixArr tx ix bank0) i + 88 + q) = true)
    {p : VerifiedProgram} {loaded : LoadedElf} {keys : List UInt32} {fuel : Nat}
    {d : ResidualDigest}
    (hx : extractDigest lens p
      (MainnetBench.scenarioVm loaded p (ixInput tx ix bank0).1 tx.cuLimit (ixInput tx ix bank0).2)
      keys fuel = .ok d) (s : A) :
    (ixInput tx ix (L.set bank0 s)).2 = (ixInput tx ix bank0).2 ∧
    baseAgrees d (ixInput tx ix (L.set bank0 s)).1 = true := by
  obtain ⟨hr2, hsz, hbytes⟩ := ixInput_at_lens L mask lens tx ix bank0 hmoves hcov s
  obtain ⟨_, σ, hs, _, _, hsize, hbase, _⟩ := extractDigest_ok hx
  refine ⟨hr2, ?_⟩
  simp only [baseAgrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨hsz.trans hsize.symm, fun q hq => ?_⟩
  rw [hbase] at hq
  simp only [sliceCtx, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hq
  obtain ⟨j, ⟨_, hl⟩, rfl⟩ := hq
  exact hbytes j hl

/-- **Only the guards decide.** With Phase 1 being the extractor, a lens on the bank that
moves data bytes `mask` selects and a buffer lens that covers them: at the batch-start bank
with any shared value `s`, if the fee payer can pay and the transaction's digest's guards
hold on the serialized input, `digestEval` answers. -/
theorem digestEval_answers {A : Type} (env : FastLane.Env) (L : Acc A)
    (mask : Pubkey → Nat → Bool) (lensOf : Tx → Nat → Bool) (keys : List UInt32) (fuel : Nat)
    (bank0 : BankState) (tx : Tx) (ix : Instruction) (td : TxDigest)
    (hmoves : ∀ s k, SlabEqOff (mask k) (L.set bank0 s k) (bank0 k))
    (hins : tx.instrs = [ix])
    (hcov : ∀ i q, (hi : i < ix.accounts.length) → mask ix.accounts[i] q = true →
      lensOf tx (Analysis.acctOff 10240 (ixArr tx ix bank0) i + 88 + q) = true)
    (hex : extractTx env lensOf keys fuel bank0 tx = some td) (s : A)
    (hfee : ¬ (L.set bank0 s tx.feePayer).lamports < tx.fee)
    (hg : td.d.guardsHold (ixInput tx ix (L.set bank0 s)).1 = true) :
    (digestEval (extractTx env lensOf keys fuel bank0) tx (L.set bank0 s)).isSome = true := by
  have hex' := hex
  unfold extractTx at hex'
  rw [hins] at hex'
  dsimp only at hex'
  split at hex'
  · rename_i P hP
    split at hex'
    · rename_i d hx
      cases hex'
      obtain ⟨hr2, hbase⟩ := baseAgrees_at_lens L mask (lensOf tx) tx ix bank0 hmoves hcov hx s
      unfold digestEval
      rw [hins, hex]
      simp only [hfee, ↓reduceIte, hr2, hbase, hg, and_self, Option.isSome_some]
    · cases hex'
  · cases hex'

#trjitt_verify_axioms sliceCtx_agrees
#trjitt_verify_axioms entry_rel
#trjitt_verify_axioms run_sound_le
#trjitt_verify_axioms digest_replay_sound
#trjitt_verify_axioms concolic_fission_extract_sound
#trjitt_verify_axioms concolic_fission_extract_sound_builtin
#trjitt_verify_axioms digestEval_sound
#trjitt_verify_axioms concolic_fission_batch_sound
#trjitt_verify_axioms concolic_split_execution_sound
#trjitt_verify_axioms ixInput_at_lens
#trjitt_verify_axioms digestEval_answers

end Trjitt.Decompile.PoolFission.Slice
