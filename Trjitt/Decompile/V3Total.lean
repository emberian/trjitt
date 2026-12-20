import Trjitt.Decompile.V3Cert
import Trjitt.Decompile.V3Paths

/-! # Short input buffers

Interleave the decision tree with checks for the first inaccessible load.
The checker validates a complete prefix for each fault at its minimum input
size. A successful prefix extends monotonically to the actual buffer.
-/
namespace Trjitt.Decompile.V3
open Sbpf MainnetBench SvmSyscalls Sym
set_option maxRecDepth 32768
set_option maxHeartbeats 600000

abbrev vaultCtx (sz : Nat) := mkV3Ctx v3VaultCode v3VaultRoTable 40 false [] sz

structure Load where
  pc : Nat
  width : MemWidth
  dst : Reg
  off : Int16

def Load.addr (l : Load) : UInt64 := base + offU l.off
def Load.need (l : Load) := (l.addr - base).toNat + l.width.bytes.toNat

def Load.check (l : Load) (size : Nat) (hs : List Bool) (cs : List Cond) : Bool :=
  decide (base ≤ l.addr) && decide (l.pc < 47) &&
  decide (v3VaultCode.fetch l.pc = some (.ldx l.width l.dst 1 l.off)) &&
  checkV3Stop (vaultCtx size) l.pc 47 l.pc (v3EntryStSym 0) hs l.pc cs

inductive Verdict where
  | fault (l : Load)
  | done (e : Exit)

def Verdict.steps : Verdict → Nat
  | .fault l => l.pc + 1
  | .done e => e.steps

def Verdict.code : Verdict → ExitCode
  | .fault _ => .accessViolation
  | .done _ => .ok

def Verdict.result (b : ByteArray) (cu : Int64) (r2 : UInt64) (t : VmState) : Verdict → Prop
  | .done e => e.result b cu r2 t
  | .fault l =>
    t.pc = l.pc ∧ t.faultVaddr = l.addr ∧ t.faultLen = l.width.bytes.toUInt32 ∧
    t.faultKind = FAULT_LOAD_AV ∧ t.cu.toInt = cu.toInt - (l.pc + 1 : Nat) ∧ t.mem.input.data = b

def Verdict.Sound (v : Verdict) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (r2 : UInt64) :=
  ∃ t, (∀ fuel, runFuel v3VaultCert.prog sys (v.steps + fuel)
    (scenarioVm v3VaultCert.image v3VaultCert.prog b cu r2) = .halt v.code t) ∧
    Verdict.result b cu r2 t v

private theorem below {sh : Shape} {addr len : UInt64}
    (fit : sh.vaddr.toNat + sh.size < base.toNat) (ha : base ≤ addr) :
    sh.offsetOf addr len = none := by
  unfold Shape.offsetOf
  split
  · rename_i hg
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hg]
    have := UInt64.le_iff_toNat_le.mp ha
    exact ite_eq_right (by omega)
  · rfl

private theorem short_load {l : Load} {s : VmState} {ρ : Env} {t : St} {cu : Int} {size : Nat}
    (hR : Rel (vaultCtx size) ρ cu t s)
    (ha : base ≤ l.addr) (hshort : size < l.need) :
    s.mem.loadWithCfg v3VaultCert.prog.cfg l.width l.addr = none := by
  have hst := (hR.stack.offsetOf l.addr l.width.bytes).trans (below (by dsimp only [vaultCtx, mkV3Ctx]; decide) ha)
  have hhp := (hR.heap.offsetOf l.addr l.width.bytes).trans (below (by dsimp only [vaultCtx, mkV3Ctx]; decide) ha)
  have hro := (hR.rodata.offsetOf l.addr l.width.bytes).trans (below (by dsimp only [vaultCtx, mkV3Ctx]; decide) ha)
  have hin : s.mem.input.offsetOf l.addr l.width.bytes = none := by
    rw [hR.input.offsetOf]
    change (Shape.mk base size).offsetOf _ _ = _
    unfold Shape.offsetOf
    rw [ite_eq_left ha]
    exact ite_eq_right (Nat.not_le.mpr hshort)
  have hext : s.mem.extRegions = #[] := Array.eq_empty_of_size_eq_zero hR.next
  rw [v3VaultCert.decoded.2.2]
  change s.mem.load l.width l.addr = none
  simp only [GuestMem.load, hst, hin, hhp, hro, hext]
  rfl

theorem Load.sound {l : Load} {size : Nat} {hs : List Bool} {cs : List Cond}
    {b : ByteArray} {sys : SyscallHandler} {cu : Int64} {r2 : UInt64}
    (hc : l.check size hs cs) (hle : size ≤ b.size) (hshort : b.size < l.need)
    (hcu : (47 : Int) ≤ cu.toInt) (hv : ∀ x ∈ cs, x.holds (v3Env b [r2])) :
    (Verdict.fault l).Sound b sys cu r2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha, ht⟩, hf⟩, h⟩ := hc
  unfold checkV3Stop at h
  split at h <;> try contradiction
  rename_i t conds hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, h1⟩, hu⟩, hi⟩, rfl⟩ := h
  have hex := runExact_mono_inputSize (sz := b.size) (mkV3Ctx_mono v3VaultCode
    v3VaultRoTable 40 false [] size [] [] 1 {} (by decide)) rfl hle _ _ _ _ _ hr
  have hR := v3VaultCert.entry_rel_sym b [] b.size cu r2 0 [r2] [] [] 1 {} rfl rfl (by simp)
  obtain ⟨s, hrel, hk⟩ := runExact_sound (stop := (· == l.pc)) (ρ := v3Env b [r2])
    (c0 := cu.toInt) (v3VaultCert.agrees [] b.size) rfl
    (sys_ok_empty v3Cfg {} 1 {} sys) (SvRel.nil rfl _ {}) rfl hcu l.pc _ _ hs []
    (.next t) [] _ hR hex hv
  simp only [Out.st] at hrel
  have hpc := hrel.pc.trans hp
  have hr1 : s.getReg 1 = base := by
    have := hrel.regs 1 (by decide)
    rw [h1] at this
    exact this
  have hin : s.mem.input.data = b := by
    have hi' := rel_input_eq_apply hrel rfl (by simp [mkV3Ctx]) (by rw [hi]; simp)
    rw [hi] at hi'
    exact hi'
  have hpos : ¬s.cu ≤ 0 := by
    intro hl
    have := Int64.le_iff_toInt_le.mp hl
    change s.cu.toInt ≤ 0 at this
    have := hrel.cu
    omega
  have he : Fetch v3VaultCert.prog s.pc (.ldx l.width l.dst 1 l.off) := by
    rw [hpc]
    exact (v3VaultCert.agrees [] b.size).code _ _ hf
  have hload := short_load hrel ha hshort
  have hgap : s.mem.stack.isStackGapFault v3VaultCert.prog.cfg l.addr l.width.bytes = false := by
    rw [v3VaultCert.decoded.2.2]; rfl
  have hstep : stepInsn v3VaultCert.prog sys s =
      .halt .accessViolation { s with
        cu := s.cu - 1
        faultVaddr := l.addr
        faultLen := l.width.bytes.toUInt32
        faultKind := FAULT_LOAD_AV } := by
    rw [stepInsn, ite_eq_right hpos, ite_eq_right (Nat.not_le.mpr he.1), he.2]
    have addr : ({ s with cu := s.cu - 1 } : VmState).getReg 1 +
        Int64.toUInt64 (Int64.ofInt l.off.toInt) = l.addr := by
      change s.getReg 1 + _ = _
      rw [hr1]; rfl
    dsimp only
    rw [addr, hload, hgap]; rfl
  refine ⟨{ s with cu := s.cu - 1, faultVaddr := l.addr, faultLen := l.width.bytes.toUInt32, faultKind := FAULT_LOAD_AV }, fun f => ?_, hpc, rfl, rfl, rfl, ?_, hin⟩
  · have hh := hk (f + 1)
    simp only [Out.after] at hh
    rw [Verdict.steps, show l.pc + 1 + f = l.pc + (f + 1) by omega, hh, runFuel, hstep]
    rfl
  · change (s.cu - 1).toInt = _
    rw [cu_pred hpos, hrel.cu, hu]
    omega

inductive Guarded where
  | load (l : Load) (next : Guarded)
  | test (w : Bool) (cmp : JmpCond) (a b : E) (yes no : Guarded)
  | finish (d : Decision)

def Guarded.select (ρ : Env) : Guarded → Verdict
  | .load l k => if ρ.input.size < l.need then .fault l else k.select ρ
  | .test w cmp a b yes no =>
    if evalJcc w cmp (a.eval ρ) (b.eval ρ) then yes.select ρ else no.select ρ
  | .finish d => .done (d.select ρ)

def Guarded.check : Guarded → Nat → List Bool → List Cond → Bool
  | .load l k, n, hs, cs => l.check n hs cs && k.check l.need hs cs
  | .test w cmp a b yes no, n, hs, cs =>
    yes.check n (hs ++ [true]) (.jcc w cmp a b true :: cs) &&
    no.check n (hs ++ [false]) (.jcc w cmp a b false :: cs)
  | .finish d, n, hs, cs => d.check (vaultCtx n) 47 hs cs

theorem Guarded.sound {d : Guarded} {n : Nat} {hs : List Bool} {cs : List Cond}
    {b : ByteArray} {sys : SyscallHandler} {cu : Int64} {r2 : UInt64}
    (h : d.check n hs cs) (hle : n ≤ b.size)
    (hcu : (47 : Int) ≤ cu.toInt) (hv : ∀ x ∈ cs, x.holds (v3Env b [r2])) :
    (d.select (v3Env b [r2])).Sound b sys cu r2 := by
  induction d generalizing n hs cs with
  | load l k ih =>
    rw [check, Bool.and_eq_true] at h
    rw [select]
    split
    · exact Load.sound h.1 hle (by assumption) hcu hv
    · exact ih h.2 (Nat.le_of_not_lt (by assumption)) hv
  | test w cmp a rhs yes no iy ino =>
    rw [check, Bool.and_eq_true] at h
    rw [select]
    cases ht : evalJcc w cmp (a.eval (v3Env b [r2])) (rhs.eval (v3Env b [r2])) with
    | true =>
      apply iy h.1 hle
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ht
      · exact hv x hm
    | false =>
      apply ino h.2 hle
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ht
      · exact hv x hm
  | finish d =>
    rw [check] at h
    have hm := Decision.check_mono (size := b.size)
      (mkV3Ctx_mono v3VaultCode v3VaultRoTable 40 false [] n [] [] 1 {} (by decide)) rfl hle h
    rw [show withInputSize (vaultCtx n) b.size = vaultCtx b.size from rfl] at hm
    obtain ⟨_, _, hv', hx⟩ := Decision.path hm hv
    exact exit_sound (size := b.size) v3VaultCert hx rfl sys cu r2 hcu hv'

/-- Insert a load boundary before each header check, then before the two
instruction fields. Addresses already covered by previous reads need no cut. -/
private def guardLoads : List Load → Decision → Guarded
  | [], d => .load ⟨36,.b4,4,10368⟩ (.load ⟨38,.b8,7,10376⟩ (.finish d))
  | l :: ls, .test w cmp a b yes no =>
    .load l (.test w cmp a b (.finish yes) (guardLoads ls no))
  | _ :: _, d => .finish d

def vaultTotal : Guarded :=
  guardLoads [⟨0,.b8,2,0⟩, ⟨3,.b1,2,8⟩, ⟨6,.b1,2,9⟩, ⟨9,.b1,2,10⟩,
    ⟨14,.b8,2,48⟩, ⟨17,.b8,2,56⟩, ⟨20,.b8,2,64⟩, ⟨23,.b8,2,72⟩,
    ⟨26,.b8,2,88⟩, ⟨29,.b8,2,96⟩, ⟨33,.b8,2,10360⟩] vault

private theorem total_checked : vaultTotal.check 0 [] [] = true := by
  decide +kernel

/-- Every byte buffer, including truncations before any of the 13 checked input
loads. Rejections and access violations leave the input unchanged. -/
theorem v3Vault_elf_runFuel_all (b : ByteArray) (sys : SyscallHandler) (cu : Int64)
    (r2 : UInt64) (hcu : (47 : Int) ≤ cu.toInt) :
    (vaultTotal.select (v3Env b [r2])).Sound b sys cu r2 :=
  Guarded.sound total_checked (Nat.zero_le _) hcu (by simp)

#trjitt_verify_axioms v3Vault_elf_runFuel_all
#trjitt_verify_axioms Load.sound
#trjitt_verify_axioms Guarded.sound
end Trjitt.Decompile.V3
