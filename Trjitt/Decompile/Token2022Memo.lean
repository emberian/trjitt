import Trjitt.Decompile.Token2022Routes

/-!
The program checks the preceding sibling at PC 52657. A miss charges
100 CU, changes r0 to zero and leaves account memory alone. The built-in
syscall set does not supply this query. Keep its semantics explicit.
-/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Sym Token2022Static SvmSyscalls MainnetBench

abbrev sibling : UInt32 := 2914578376

def NoSibling (sys : SyscallHandler) : Prop :=
  ∀ s : VmState, 100 ≤ s.cu.toInt → ∃ t, sys sibling s = .cont t ∧ ChargeOk 100 s t

def missing (sc : SyscallCfg) : SyscallHandler := fun key s =>
  if key == sibling then
    if s.cu < 100 then .halt .outOfCompute s
    else .cont { s.setReg 0 0 with cu := s.cu - 100 }
  else solanaBuiltinSyscallHandler sc key s

theorem missing_valid (sc : SyscallCfg) (ha : sc.checkAligned = true) :
    NoSibling (missing sc) ∧
    SysOkOn allKeys sc.vm sc.sysvars sc.stackHeight sc.crypto (missing sc) := by
  constructor
  · intro s hb
    have hp : ¬s.cu < 100 := by rw [Int64.lt_iff_toInt_lt]; exact Int.not_lt.mpr hb
    simp only [missing, beq_self_eq_true, hp, ↓reduceIte]
    refine ⟨_,rfl,rfl,?_⟩
    have := s.cu.toInt_lt
    change (s.cu - 100).toInt = s.cu.toInt - 100
    rw [Int64.toInt_sub, show (100 : Int64).toInt = 100 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  · have h := sys_ok_builtin_on allKeys sc ha
    refine ⟨h.memcpy,h.memmove,h.memset,h.memcmp,h.log,?_,h.getSysvar,h.stackHeight,
      h.create,h.find,h.logPubkey,h.logData⟩
    intro key id sz n cost ty
    have a := h.typed key id sz n cost ty
    rcases ty with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact a

def resumeMemo (s : St) : St :=
  { s.put 0 (.k 0) with pc := s.pc + 1, used := s.used + 101, steps := s.steps + 1 }

def memoCheck (cx : Ctx) (a : Path) : Bool :=
  let hints := a.tests.filterMap fun x => match x with
    | .jcc _ _ _ _ t => some t
    | _ => none
  match Sym.run cx none (· == 52657) 2084 1495 entrySt hints [] with
  | .ok (.next s, [], cs) =>
    decide (cs = a.tests.reverse) && decide (s.pc = 52657) &&
    decide (cx.code.fetch s.pc = some (.callSyscall sibling)) &&
    decide (s.used + 101 ≤ 2084) &&
    match Sym.run cx none (fun _ => false) 2084 249 (resumeMemo s) [] [] with
    | .ok (.exit t, [], []) => decide (t.regs[0]! = .k 36) && decide (t.used = 2084)
    | _ => false
  | _ => false

set_option maxRecDepth 48000 in
set_option maxHeartbeats 6000000 in
theorem memo_checked (gaps : Bool) : memoCheck (ctx gaps .memo) memoPath = true := by
  cases gaps <;> decide +kernel

theorem memo_run {cx : Ctx} {a : Path} {p : VerifiedProgram} {sys : SyscallHandler}
    {sv : SysvarTable} {ρ : Env} {v : VmState} {cu : Int}
    (h : memoCheck cx a) (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (miss : NoSibling sys) (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto)
    (init : Rel cx ρ cu entrySt v) (hc : ∀ x ∈ a.tests, x.holds ρ)
    (hb : 2084 ≤ cu) (fuel : Nat) :
    ∃ out, runFuel p sys (1744 + fuel) v = .halt .ok out ∧
      out.getReg 0 = 36 ∧ out.cu.toInt = cu - 2084 := by
  unfold memoCheck at h
  dsimp only at h
  split at h
  · rename_i s cs h1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,pc⟩,fetch⟩,cost⟩,h⟩ := h
    split at h
    · rename_i t h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨u,rel,k,hk,run⟩ := run_sound_exact (budget := 2084) ha hv hsys hsv hcr hb
        _ _ _ _ _ _ _ _ init h1 (fun x hx => hc x (by simpa using hx))
      dsimp only [Out.st,Out.after] at rel hk run
      have hf : Fetch p u.pc (.callSyscall sibling) := rel.pc.symm ▸ ha.code _ _ fetch
      have pos := (rel.tick (by omega)).1
      have paid : 100 ≤ (Contract.args u).cu.toInt := by
        change 100 ≤ (u.cu-1).toInt
        rw [cu_pred pos, rel.cu]
        omega
      obtain ⟨w, hw, eq, charged⟩ := miss _ paid
      have mid : Rel cx ρ cu { s with pc := s.pc+1, used := s.used+101, steps := s.steps+1 }
          { Contract.args u with cu := w.cu } := by
        refine { rel with pc := ?_, cu := ?_ }
        · exact congrArg (· + 1) rel.pc
        · change w.cu.toInt = _
          rw [charged]
          change (u.cu-1).toInt - 100 = cu - ↑(s.used+101)
          rw [cu_pred pos,rel.cu]; omega
      have after : Rel cx ρ cu (resumeMemo s) w := by
        rw [eq]; exact mid.put (d := 0) (by decide) (.k 0)
      obtain ⟨out,fin,l,hl,run'⟩ := run_sound_exact (budget := 2084) ha hv hsys hsv hcr hb
        _ _ _ _ _ _ _ _ after h2 (by simp)
      dsimp only [Out.st,Out.after] at fin hl run'
      refine ⟨out,?_,?_,?_⟩
      · rw [show 1744 + fuel = k + (l + (1743-k-l+fuel) + 1) by omega,run,
          Contract.run_syscall hf pos,hw]
        exact run' _
      · change out.regs[0]! = _
        rw [fin.regs 0 (by decide),h.1]; rfl
      · rw [fin.cu,h.2]; rfl
    · cases h
  · cases h

theorem memo_rejected {elf b : ByteArray} {gaps : Bool} (c : Cert elf gaps) (pre : memoPath.Pre .memo b)
    {sys : SyscallHandler} {sv : SysvarTable}
    (ok : SysOkOn allKeys c.prog.cfg sv 1 {} sys)
    (miss : NoSibling sys) (cu : Int64) (fuel : Nat) (budget : 2084 ≤ cu.toInt) :
    ∃ out, runFuel c.prog sys (1744 + fuel) (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 36 ∧ out.cu.toInt = cu.toInt - 2084 := by
  have ha : Agrees (ctx gaps .memo) c.prog :=
    ⟨c.decoded.1.version.symm,c.decoded.2.2.symm,fun _ _ h => fetchRows c.rows h⟩
  rw [← ha.cfg] at ok
  have base := c.entry_rel b (known .memo) _ cu pre.1 pre.2.1
  exact memo_run (memo_checked gaps) ha rfl ok miss (SvRel.nil rfl (envOf b) sv) rfl
    ⟨base.pc,base.nregs,base.nsym,base.regs,base.nframes,base.frames,base.cu,base.stack,base.heap,
     base.input,⟨base.rodata.vaddr,base.rodata.size,fun _ _ h _ => literal_read c.bytes h⟩,
     base.next,base.ext⟩ pre.2.2 budget fuel

#trjitt_verify_axioms missing_valid
#trjitt_verify_axioms memo_checked
#trjitt_verify_axioms memo_run
#trjitt_verify_axioms memo_rejected
end Trjitt.Decompile.Token2022FullSpec
