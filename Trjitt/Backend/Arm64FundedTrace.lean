-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Tactics.OpenPrivate
import Trjitt.Backend.X64FundedUdiv128

/-!
# Checking the fast paths of a compiler-builtins family

The shared Effects compiler gives all registers and memory at return. A
deterministic path witness additionally names the count, including nested
calls. This lets straight-line reductions of a particular helper prove
equalities about both Effects and Cost.steps without reducing the entire
certificate or its cold paths in the kernel.
-/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedTrace
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile
open Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open X64FundedUdiv128
open_private Trjitt.Backend.X64FundedUdiv128.product
  Trjitt.Backend.X64FundedUdiv128.finish from Trjitt.Backend.X64FundedUdiv128

inductive Edge where
  | stop
  | next (pc : Nat) (r : Regs) (m : GuestMem)
  | call (f : Nat)
  | bad

def edge (p : VerifiedProgram) (i : Nat) (r : Regs) (m : GuestMem) : Option Insn → Edge
  | some .exit => .stop
  | some (.callImm f) => .call f
  | some (.alu64Imm op d x) => .next (i+1)
      (r.set d.toNat ((evalAlu64 p.version op true (r.get d.toNat) (sext32To64 x)).getD 0)) m
  | some (.alu64Reg op d a) => .next (i+1)
      (r.set d.toNat ((evalAlu64 p.version op false (r.get d.toNat) (r.get a.toNat)).getD 0)) m
  | some (.lddw d x) => .next (i+2) (r.set d.toNat x) m
  | some (.ldx w d a o) => .next (i+1)
      (r.set d.toNat ((m.loadWithCfg p.cfg w (ea (r.get a.toNat) o)).getD 0)) m
  | some (.stx .b8 d a o) => .next (i+1) r
      ((m.storeWithCfg p.cfg .b8 (ea (r.get d.toNat) o) (r.get a.toNat)).getD m)
  | some (.ja o) => .next (jumpTargetPc i o) r m
  | some (.jcc64Imm c d o x) =>
    .next (if evalJcc64 c (r.get d.toNat) (sext32To64 x) then jumpTargetPc i o else i+1) r m
  | some (.jcc64Reg c d a o) =>
    .next (if evalJcc64 c (r.get d.toNat) (r.get a.toNat) then jumpTargetPc i o else i+1) r m
  | _ => .bad

def front (p : VerifiedProgram) (i : Nat) (r : Regs) (m : GuestMem) := edge p i r m p.insns[i]!

inductive Path (p : VerifiedProgram) : Nat → Regs → GuestMem → Nat → Regs → GuestMem → Prop
  | stop {i r m} : front p i r m = .stop → Path p i r m 1 r m
  | step {i r m j u v k a b} : front p i r m = .next j u v →
      Path p j u v k a b → Path p i r m (k+1) a b
  | call {i r m f j u v k a b} : front p i r m = .call f →
      Path p f (r.set 10 (r.r10 + bump p)) m j u v →
      Path p (i+1) (back u r) v k a b → Path p i r m (j+k+1) a b

variable {p : VerifiedProgram} {i j n k : Nat} {r u a : Regs} {m v b : GuestMem}

theorem Path.unique (h : Path p i r m n u v) (h' : Path p i r m k a b) :
    n = k ∧ u = a ∧ v = b := by
  induction h generalizing k a b with
  | stop e => cases h' <;> simp_all
  | step e _ ih =>
    cases h' with
    | step f t =>
      rw [e] at f
      cases f
      have ⟨x,y,z⟩ := ih t
      exact ⟨congrArg Nat.succ x,y,z⟩
    | _ => simp_all
  | call e _ _ ih il =>
    cases h' with
    | call f h1 h2 =>
      rw [e] at f
      cases f
      obtain ⟨rfl,rfl,rfl⟩ := ih h1
      obtain ⟨rfl,rfl,rfl⟩ := il h2
      exact ⟨rfl,rfl,rfl⟩
    | _ => simp_all

def Leg (p : VerifiedProgram) (i : Nat) (r : Regs) (m : GuestMem)
    (n j : Nat) (u : Regs) (v : GuestMem) : Prop :=
  ∀ {k a b}, Path p j u v k a b → Path p i r m (k+n) a b

theorem Leg.trans {l : Nat} (h : Leg p i r m n j u v) (g : Leg p j u v k l a b) :
    Leg p i r m (n+k) l a b := by
  intro t x y z
  rw [show t + (n+k) = t+k+n by omega]
  exact h (g z)

theorem Leg.one {op : Insn} (hf : Fetch p i op) (he : edge p i r m (some op) = .next j u v) :
    Leg p i r m 1 j u v :=
  fun h => .step (by rw [front,hf.2]; exact he) h

theorem Path.exit (hf : Fetch p i .exit) : Path p i r m 1 r m := .stop (by rw [front,hf.2]; rfl)

theorem Leg.inner {f : Nat} (hf : Fetch p i (.callImm f)) (hx : Fetch p j .exit)
    (h : Leg p f (r.set 10 (r.r10 + bump p)) m n j u v) :
    Leg p i r m (n+2) (i+1) (back u r) v := by
  intro k a b t
  rw [show k+(n+2) = 1+n+k+1 by omega]
  exact .call (by rw [front,hf.2]; rfl) (h (.exit hx)) t

def observed (p : VerifiedProgram) (sys : SyscallHandler) (pcs : List Nat) : World p :=
  { product p sys pcs with
    Mem := GuestMem
    load := fun m w a => m.loadWithCfg p.cfg w a
    store := fun m a v => m.storeWithCfg p.cfg .b8 a v
    Go := fun s i r m n j t u => (product p sys pcs).Go s i r m n j t u ∧ Leg p i r m n j t u
    refl := ⟨(product p sys pcs).refl,fun h => h⟩
    trans := fun a b => ⟨(product p sys pcs).trans a.1 b.1,Leg.trans a.2 b.2⟩
    aluI := fun hf hv => ⟨(product p sys pcs).aluI hf hv, Leg.one hf (by simp only [edge,hv,Option.getD_some])⟩
    aluR := fun hf hv => ⟨(product p sys pcs).aluR hf hv, Leg.one hf (by simp only [edge,hv,Option.getD_some])⟩
    lddw := fun hf => ⟨(product p sys pcs).lddw hf, Leg.one hf rfl⟩
    ldx := fun hf hv => ⟨(product p sys pcs).ldx hf hv, Leg.one hf (by
      simp only [edge,hv,Option.getD_some])⟩
    stx := fun hf hv => ⟨(product p sys pcs).stx hf hv, Leg.one hf (by
      simp only [edge,hv,Option.getD_some])⟩
    ja := fun hf => ⟨(product p sys pcs).ja hf,Leg.one hf rfl⟩
    jccI := fun hf hs => ⟨(product p sys pcs).jccI hf hs,Leg.one hf rfl⟩
    jccR := fun hf => ⟨(product p sys pcs).jccR hf,Leg.one hf rfl⟩
    call := fun hf ht hi hr hx h => ⟨(product p sys pcs).call hf ht hi hr hx h.1,Leg.inner hf hx h.2⟩ }

def cost (s : Spec) (r : Regs) :=
  (charge s.cost).eval (operands (s.arg r 0) (s.arg r 1) (s.arg r 2) (s.arg r 3))

theorem cost_eq (s : Spec) (r : Regs) : cost s r = s.steps r := charge_eq _ _

theorem exact_path {s : Spec} {st : VmState} {sys : SyscallHandler}
    (cert : certifyAt p st.pc = some s) (fr : 0 < st.frames.size) (sz : st.regs.size = 11)
    (pre : Pre (vm p sys) s.depth s.len st (regs st).r10 (regs st).r1 st.mem)
    (ok : s.ok (regs st)) (hb : Budget st s.bound)
    (path : Path p st.pc (regs st) st.mem n u v) :
    n = cost s (regs st) ∧ n ≤ s.bound ∧
    (compileEffects p st.pc s.bound).eval p.cfg (regs st) st.mem = (u,v) ∧
    Reaches p sys st n (leave st n u v) ∧
    Post (vm p sys) s (s.words (regs st)) (regs st) st.mem u v := by
  let pcs := (needs p st.pc).flatMap fun t => (dfs p reach {} ({}, none) t).1.toList
  have hp : Pre (observed p sys pcs) s.depth s.len st (regs st).r10 (regs st).r1 st.mem :=
    ⟨pre.low,pre.high,pre.frames,pre.room,pre.fits,pre.out,pre.apart⟩
  obtain ⟨k,pc,R,M,hc,hl,hgo,hx,post⟩ :=
    certifyAt_sound (observed p sys pcs) cert st (regs st) st.mem hp ok
  obtain ⟨hn,rfl,rfl⟩ := path.unique (hgo.2 (.exit hx))
  rw [hn,Nat.add_comm 1,cost_eq]
  exact ⟨hc,hl,hgo.1.2 1 _ (finish hx _ _) s.bound (by omega),return_at fr sz hb hl hgo.1.1 hx,
    ⟨⟨post.frame.loads,post.frame.ok,post.frame.own⟩,post.inRegs,post.inMem⟩⟩

#trjitt_verify_axioms Path.unique
#trjitt_verify_axioms Leg.trans
#trjitt_verify_axioms Leg.one
#trjitt_verify_axioms Path.exit
#trjitt_verify_axioms Leg.inner
#trjitt_verify_axioms observed
#trjitt_verify_axioms cost_eq
#trjitt_verify_axioms exact_path
end Trjitt.Backend.Arm64FundedTrace
