import Trjitt.Decompile.Token2022FeeArithmetic

/-!
# TransferChecked fee execution

Each cut checks its exact CU charge, establishes the symbolic
relation at the next PC, and resets only the symbolic meter. The concrete
CU balance is threaded through the proof. At PC 46376 the checker follows
both carry tests through the callee and names the resulting words. At PCs
46406 and 46411, arithmetic equalities justify naming the numerator and
fee in the environment. The checker never receives a concrete VM trace.
-/
namespace Trjitt.Decompile.Token2022FullSpec.Fees
open Sbpf Sym Token2022 Token2022Static SvmSyscalls MainnetBench
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

variable {gaps : Bool} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env}
  {s : St} {v : VmState} {sv : SysvarTable}

structure Machine (gaps : Bool) (p : VerifiedProgram) (sys : SyscallHandler) (ρ : Env) (sv : SysvarTable) : Prop where
  agrees : Agrees (cx gaps) p
  version : ρ.ver = (cx gaps).ver
  builtin : SysOkOn (cx gaps).keys (cx gaps).cfg sv (cx gaps).height (cx gaps).crypto sys
  clock : SvRel (cx gaps) ρ sv
  crypto : ρ.crypto = (cx gaps).crypto

abbrev Ready (gaps : Bool) (ρ : Env) (s : St) (v : VmState) := Rel (cx gaps) ρ v.cu.toInt s v

theorem advance (mach : Machine gaps p sys ρ sv) (init : Ready gaps ρ s v)
    {pc n budget : Nat} {cs : List Cond} {k : St → Bool}
    (ok : cut gaps s pc n budget cs k) (holds : Holds ρ cs) (hb : (budget : Int) ≤ v.cu.toInt) :
    ∃ t w j, k t ∧ Ready gaps ρ t w ∧ j ≤ n ∧ Summary.Reaches p sys v j w ∧
      w.cu.toInt = v.cu.toInt - budget := by
  unfold cut at ok
  split at ok
  · rename_i t ts hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,hcu⟩,hk⟩ := ok
    obtain ⟨w,rel,j,hj,run⟩ := run_sound_exact mach.agrees mach.version mach.builtin mach.clock
      mach.crypto hb _ _ _ _ _ _ _ _ init hr (fun x hx => holds x (by simpa using hx))
    dsimp only [Out.st,Out.after] at rel run
    refine ⟨_,w,j,hk,?_,hj,fun fuel => by rw [Nat.add_comm]; exact run _,?_⟩
    · exact { rel with cu := by simp }
    · rw [rel.cu,hcu]
  · cases ok

theorem bindReg (init : Ready gaps ρ s v) (r : Reg) (hr : regOk r) (e : E)
    (he : (s.reg r).eval ρ = e.eval ρ) : Ready gaps ρ (s.put r e) v := by
  have h := init.put hr e
  rw [← he,← init.reg hr] at h
  have hl : r.toNat < v.regs.size := by rw [init.nregs]; simpa [regOk] using hr
  have eq : v.setReg r (v.getReg r) = v := by
    have hreg : v.regs.set! r.toNat v.regs[r.toNat]! = v.regs := by
      apply Array.ext
      · exact array_set_bang_size _ _ _
      · intro i h1 h2
        by_cases he : r.toNat = i
        · subst he; simp [Array.set!_eq_setIfInBounds,getElem!_pos,hl]
        · simp only [Array.set!_eq_setIfInBounds]
          exact Array.getElem_setIfInBounds_ne h2 he
    simp only [VmState.setReg,VmState.getReg,hreg]
  rwa [eq] at h

/-- Naming the product preserves both stack writes as well as r0. -/
theorem product_same {l h : E} (hl : l.eval ρ = lo.eval ρ) (hh : h.eval ρ = hi.eval ρ) :
    Same (cx gaps) ρ ρ (product gaps s l h) (product gaps s lo hi) := by
  refine ⟨rfl,rfl,?_,rfl,fun _ _ _ h => h,rfl,?_⟩
  · intro i il
    match i,il with
    | 0,_ => exact hh.symm
    | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ | 10,_ => rfl
    | _+11,h => omega
  · intro r _ j
    cases r <;> try rfl
    simp only [St.cell,product,List.cons_append,List.nil_append,Log.byteAt]
    split
    · simp only [Option.getD_some,mkBsel_eval,E.eval.eq_4,hh]
    · split
      · simp only [Option.getD_some,mkBsel_eval,E.eval.eq_4,hl]
      · rfl

variable {a m : UInt64} {r : UInt16} {b : ByteArray}

theorem multiply (mach : Machine gaps p sys (env b a r m) sv)
    (init : Ready gaps (env b a r m) (mulStart gaps s) v)
    (ok : mulCheck gaps s (carries a r).1 (carries a r).2)
    (ha : amount.eval (env b a r m) = a) (hr : rate.eval (env b a r m) = r.toUInt64)
    (hb : (mulCu (carries a r).1 (carries a r).2 : Int) ≤ v.cu.toInt) :
    ∃ t n, n ≤ 45 ∧ Summary.Reaches p sys v n t ∧
      Ready gaps (env b a r m) (product gaps s lo hi) t ∧
      t.cu.toInt = v.cu.toInt - mulCu (carries a r).1 (carries a r).2 := by
  let ρ := env b a r m
  let c := (carries a r).1
  let d := (carries a r).2
  have holds : Holds ρ (mulTests c d) := by
    refine cons.mpr ⟨?_,cons.mpr ⟨?_,nil _⟩⟩
    · change decide (Multi3.cross (rate.eval ρ) (amount.eval ρ) <
        Multi3.hi32 (amount.eval ρ) * Multi3.lo32 (rate.eval ρ)) = c
      rw [ha,hr]; rfl
    · change decide (Multi3.low (rate.eval ρ) (amount.eval ρ) <
        Multi3.lo32 (amount.eval ρ) * Multi3.lo32 (rate.eval ρ)) = d
      rw [ha,hr]; rfl
  obtain ⟨t,w,j,et,rel,le,run,cu⟩ := advance mach init ok holds hb
  have et := of_decide_eq_true et
  subst t
  refine ⟨w,j,le,run,rel.transfer (product_same ?_ ?_),cu⟩
  · change Multi3.low (rate.eval ρ) (amount.eval ρ) = _
    rw [ha,hr]; rfl
  · have high (u v : Bool) :
        (highExpr u v).eval ρ =
        Multi3.hi32 (amount.eval ρ) * Multi3.hi32 (rate.eval ρ) +
          ((0 : UInt64) * rate.eval ρ + amount.eval ρ * (0 : UInt64)) +
          ((if u = true then (1 : UInt64) else 0) <<< Multi3.sh |||
            Multi3.cross (rate.eval ρ) (amount.eval ρ) >>> Multi3.sh) +
          (if v = true then 1 else 0) := by cases u <;> cases v <;> rfl
    rw [high,ha,hr]
    exact Multi3.high_eq r.toUInt64 0 a 0 c d rfl rfl

def Quoted (gaps : Bool) (p : VerifiedProgram) (sys : SyscallHandler) (ρ : Env)
    (v : VmState) (cost : Nat) :=
  ∃ t w j, Ready gaps ρ t w ∧ j ≤ 263 ∧ Summary.Reaches p sys v j w ∧
    w.cu.toInt = v.cu.toInt - cost ∧
    (t.reg 1).eval ρ = fee.eval ρ ∧ finish gaps (fee.eval ρ == 0) t

theorem zero_path (mach : Machine gaps p sys ρ sv) (init : Ready gaps ρ s v)
    {nz : Bool} (hb : ((if nz then 3 else 2 : Nat) : Int) ≤ v.cu.toInt)
    (ok : zeroCheck gaps s nz) (hz : fee.eval ρ = 0) (ha : (amount.eval ρ != 0) = nz)
    (hr : nz → rate.eval ρ = 0) : Quoted gaps p sys ρ v (if nz then 3 else 2) := by
  have holds : Holds ρ ([cmp .ne amount (.k 0) nz] ++
      if nz then [cmp .eq rate (.k 0) true] else []) := by
    refine cat (cons.mpr ⟨ha,nil _⟩) ?_
    split
    · refine cons.mpr ⟨?_,nil _⟩
      exact beq_iff_eq.mpr (hr (by assumption))
    · exact nil _
  obtain ⟨t,w,j,ok,ready,le,run,cu⟩ := advance mach init ok holds hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨t,w,j,ready,by omega,run,cu,?_,?_⟩
  · rw [ok.1,hz]; rfl
  · rw [hz]; exact ok.2

theorem quote (mach : Machine gaps p sys (env b a r m) sv) (init : Ready gaps (env b a r m) s v)
    (ok : check gaps s) (hb : (quoteCu a r m : Int) ≤ v.cu.toInt)
    (ha : amount.eval (env b a r m) = a) (hr : rate.eval (env b a r m) = r.toUInt64)
    (hc : cap.eval (env b a r m) = m) (rateOk : r.toNat ≤ 10000) :
    Quoted gaps p sys (env b a r m) v (quoteCu a r m) := by
  let ρ := env b a r m
  simp only [check,prepare,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨go,za⟩,zr⟩,mul⟩,rs⟩,wide⟩,short⟩,one⟩ := ok
  unfold quoteCu at hb ⊢
  by_cases aa : a = 0
  · rw [ite_eq_left aa] at hb ⊢
    refine zero_path (nz := false) mach init hb za ?_ ?_ (by simp)
    · apply UInt64.toNat_inj.mp
      exact (price_nat a r m).trans (by simp [price,Schedule.charge,aa])
    · rw [ha,aa]; rfl
  rw [ite_eq_right aa] at hb ⊢
  have hn : (amount.eval ρ != 0) = true := bne_iff_ne.mpr (ha ▸ aa)
  by_cases rr0 : r = 0
  · rw [ite_eq_left rr0] at hb ⊢
    refine zero_path (nz := true) mach init hb zr ?_ hn (fun _ => hr.trans (by rw [rr0];rfl))
    apply UInt64.toNat_inj.mp
    exact (price_nat a r m).trans (by simp [price,Schedule.charge,rr0])
  rw [ite_eq_right rr0] at hb ⊢
  have hnr : (rate.eval ρ == 0) = false := by
    rw [hr,beq_eq_false_iff_ne]
    intro e
    exact rr0 (UInt16.toNat_inj.mp (by simpa using congrArg UInt64.toNat e))
  have holds : Holds ρ [cmp .ne amount (.k 0) true,cmp .eq rate (.k 0) false] :=
    cons.mpr ⟨hn,cons.mpr ⟨hnr,nil _⟩⟩
  obtain ⟨t,w,j,et,rel,le,run,cu⟩ := advance mach init go holds (by omega)
  have et := of_decide_eq_true et
  subst t
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  have hm := List.all_eq_true.mp (List.all_eq_true.mp mul _ (mem (carries a r).1))
    _ (mem (carries a r).2)
  obtain ⟨u,k,lk,run',rel',cu'⟩ := multiply mach rel hm ha hr (by omega)
  obtain ⟨hd,l,h⟩ := round a m rateOk b
  have rd := List.all_eq_true.mp rs (rounding a r) (by cases rounding a r <;> simp)
  obtain ⟨t,z,i,ok,rel'',li,run'',cu''⟩ := advance mach rel' rd hd (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨el,eh⟩,et⟩ := ok
  have mid := bindReg rel'' 2 rfl x (by rw [el]; exact l)
  have mid := bindReg mid 3 rfl y (by
    rw [show (t.put 2 x).reg 3 = t.reg 3 by
      simp [St.put,St.reg,Array.set!_eq_setIfInBounds,getElem!_def],eh]
    exact h)
  rw [et] at mid
  obtain ⟨tests,priceEq⟩ := select a m rateOk b aa rr0 hc
  have dv : division gaps (numerator gaps s) (divisionMode a r) (capped a r m) := by
    have bothOk : both gaps (divisionMode a r) s := by
      cases divisionMode a r with
      | wide => exact wide
      | short => exact short
      | one => exact one
    rw [both,Bool.and_eq_true] at bothOk
    cases capped a r m
    · exact bothOk.2
    · exact bothOk.1
  obtain ⟨t',w',j',endOk,out,lj,run3,cu3⟩ := advance mach mid dv tests (by omega)
  simp only [settleCheck,Bool.and_eq_true,decide_eq_true_eq] at endOk
  refine ⟨t',w',_,out,?_,((run.trans run').trans run'').trans run3,by omega,?_,?_⟩
  · omega
  · rw [endOk.1.1]; exact priceEq
  · cases (fee.eval (env b a r m) == 0) <;> first | exact endOk.1.2 | exact endOk.2

/-- The symbolic trace starts with five zero clock words. The remaining
words name the product, numerator and fee and are justified at their cuts. -/
theorem guard_env (a m : UInt64) (r : UInt16) (h : Holds (envOf b) (guards .fee)) :
    Holds (env b a r m) (guards .fee) := by
  let epoch := cmp .lt (.var 2) (.rd .b8 10876) false
  have check : (guards .fee).all (fun c => noVarsCond c || decide (c = epoch)) := by
    unfold epoch; decide +kernel
  intro c hc
  have ok := List.all_eq_true.mp check c hc
  rw [Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with hn|rfl
  · exact noVarsCond_holds (ρ := envOf b) (ρ' := env b a r m) rfl rfl hn (h c hc)
  · exact h _ hc

theorem final_holds (g : Holds ρ (guards .fee))
    (le : (fee.eval ρ).toNat ≤ (amount.eval ρ).toNat)
    (fit : (readU64LE ρ.input 21296).toNat +
      ((amount.eval ρ).toNat - (fee.eval ρ).toNat) < 2^64)
    (available : (readU64LE ρ.input 21406).toNat + (fee.eval ρ).toNat < 2^64) :
    Holds ρ (finalTests (fee.eval ρ == 0)) := by
  unfold finalTests
  refine cat (cat (cat (fun c hc => g c (List.mem_of_mem_drop (List.mem_of_mem_take hc)))
    ?_) ?_) (fun c hc => g c (List.mem_of_mem_drop hc))
  · refine cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨rfl,nil _⟩⟩⟩
    · exact decide_eq_false (fun h => Nat.not_lt_of_ge le (UInt64.lt_iff_toNat_lt.mp h))
    · apply safe_add (readU64LE ρ.input 21296) (amount.eval ρ - fee.eval ρ)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
      exact fit
  · split
    · exact nil _
    · exact cons.mpr ⟨safe_add _ _ available,nil _⟩

theorem done (mach : Machine gaps p sys ρ sv)
    (init : Ready gaps ρ s v) (hb : (finishCu (fee.eval ρ == 0) : Int) ≤ v.cu.toInt)
    (ok : finish gaps (fee.eval ρ == 0) s) (he : (s.reg 1).eval ρ = fee.eval ρ)
    (tests : Holds ρ (finalTests (fee.eval ρ == 0)))
    (sz : ρ.input.size = 42050) (kn : ∀ p ∈ known .fee, ρ.input.get! p.1 = p.2)
    (fuel : Nat) :
    ∃ out, runFuel p sys (1203 + fuel) v = .halt .ok out ∧ out.getReg 0 = 0 ∧
      out.mem.input.data = Sym.apply ρ (stores (fee.eval ρ == 0)) ρ.input ∧
      out.cu.toInt = v.cu.toInt - finishCu (fee.eval ρ == 0) := by
  have pin := bindReg init 1 rfl fee he
  unfold finish at ok
  dsimp only at ok
  split at ok
  · rename_i t ts hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rc⟩,buf⟩,cost⟩ := ok
    obtain ⟨w,rel,k,le,run⟩ := run_sound_exact mach.agrees mach.version
      mach.builtin mach.clock mach.crypto hb _ _ _ _ _ _ _ _ pin hr
      (fun c hc => tests c (by simpa using hc))
    dsimp only [Out.st,Out.after] at le run rel
    refine ⟨w,?_,?_,?_,?_⟩
    · rw [show 1203 + fuel = k + (1203-k+fuel) by omega,run]
    · rw [rel.reg (r := 0) rfl,rc];rfl
    · rw [rel_input_eq_apply rel sz rfl kn,buf]
      rw [buf,sz]
      generalize (fee.eval ρ == 0) = z
      have fit : (stores z).all (fun p => decide (p.1 + p.2.1.bytes.toNat ≤ 42050)) :=
        by cases z <;> decide +kernel
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp fit p hp)
    · rw [rel.cu,cost]
  · cases ok

#trjitt_verify_axioms advance
#trjitt_verify_axioms product_same
#trjitt_verify_axioms multiply
#trjitt_verify_axioms quote
#trjitt_verify_axioms done

theorem initial {elf : ByteArray} (c : Cert elf gaps) (a m : UInt64) (r : UInt16) (cu : Int64)
    (sz : b.size = 42050) (kn : ∀ x ∈ known .fee, b.get! x.1 = x.2) :
    Ready gaps (env b a r m) entrySt (t22Vm gaps c.image c.prog b cu) := by
  have base := c.entry_rel b (known .fee) 42050 cu sz kn
  have old : Ready gaps (envOf b) entrySt (t22Vm gaps c.image c.prog b cu) :=
    ⟨base.pc,base.nregs,base.nsym,base.regs,base.nframes,base.frames,base.cu,base.stack,
      base.heap,base.input,⟨base.rodata.vaddr,base.rodata.size,fun _ _ h _ => literal_read c.bytes h⟩,
      base.next,base.ext⟩
  apply old.transfer
  refine ⟨rfl,rfl,?_,rfl,?_,rfl,?_⟩
  · intro i h
    match i,h with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ | 10,_ => rfl
    | _+11,h => omega
  · intro i h
    simp [entrySt] at h
  · intro region h j
    have byte (i : Nat) : (inputByte (cx gaps) i).eval (env b a r m) =
        (inputByte (cx gaps) i).eval (envOf b) := by unfold inputByte; split <;> rfl
    cases region with
    | stack | heap => rfl
    | rodata => cases h rfl
    | input => exact congrArg UInt64.toUInt8 (byte j)
    | ext i => exact congrArg UInt64.toUInt8 (byte _)

theorem clock (b : ByteArray) (a m : UInt64) (r : UInt16) :
    SvRel (cx gaps) (env b a r m) [(SYSVAR_CLOCK_ID,zeroByteArray 40)] := by
  intro sh hs
  change sh ∈ [⟨SYSVAR_CLOCK_ID,0,40⟩] at hs
  rw [List.mem_singleton] at hs
  subst sh
  refine ⟨zeroByteArray 40,by simp [SysvarTable.find],zeroByteArray_size _,?_⟩
  intro j hj
  change j < 40 at hj
  rw [Ir.zeroByteArray_get!]
  have z : (env b a r m).vars.getD (0+j/8) 0 = 0 := by
    have h : j/8 < 5 := by omega
    generalize j/8 = n at *
    match n,h with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ => rfl
    | _+5,h => omega
  simp only [SvShape.byte,E.eval,z]
  simp

theorem execute (mach : Machine gaps p sys (env b a r m) sv) (init : Ready gaps (env b a r m) entrySt v)
    (verified : front gaps (check gaps))
    (sz : b.size = 42050) (kn : ∀ x ∈ known .fee, b.get! x.1 = x.2)
    (g : Holds (envOf b) (guards .fee))
    (ha : readU64LE b 42009 = a) (hr : readU16LE b 10892 = r) (hc : readU64LE b 10884 = m)
    (rateOk : r.toNat ≤ 10000)
    (fit : (readU64LE b 21296).toNat + (a.toNat - price a r m) < 2^64)
    (available : (readU64LE b 21406).toNat + price a r m < 2^64)
    (hb : (feeCu a r m : Int) ≤ v.cu.toInt) (fuel : Nat) :
    ∃ out, runFuel p sys (3220 + fuel) v = .halt .ok out ∧ out.getReg 0 = 0 ∧
      out.mem.input.data = Sym.apply (env b a r m) (stores ((price a r m).toUInt64 == 0)) b ∧
      out.cu.toInt = v.cu.toInt - feeCu a r m := by
  unfold feeCu at hb ⊢
  have guardsOk := guard_env a m r g
  have amt : amount.eval (env b a r m) = a := ha
  obtain ⟨s,w,i,ok,ready,li,ri,cu⟩ := advance mach init verified
    (fun c hc => guardsOk c (List.mem_of_mem_take hc)) (by omega)
  obtain ⟨t,z,j,rel,lj,rj,cu',he,hf⟩ := quote mach ready ok (by omega) amt
    (congrArg UInt16.toUInt64 hr) hc rateOk
  have priceEq : (fee.eval (env b a r m)).toNat = price a r m := price_nat a r m
  have tests := final_holds guardsOk (by rw [priceEq,amt];exact quote_le _ _ rateOk)
    (by rw [priceEq,amt]; exact fit) (by rw [priceEq];exact available)
  have budget : (finishCu (fee.eval (env b a r m) == 0) : Int) ≤ z.cu.toInt := by
    change (finishCu ((price a r m).toUInt64 == 0) : Int) ≤ _
    omega
  obtain ⟨out,run,rc,buf,cost⟩ := done mach rel budget hf he tests sz kn
    (2017-i-j+fuel)
  change out.cu.toInt = z.cu.toInt - finishCu ((price a r m).toUInt64 == 0) at cost
  refine ⟨out,?_,rc,buf,by omega⟩
  rw [show 3220+fuel = (1203+(2017-i-j+fuel))+(i+j) by omega,ri.trans rj,run]

#trjitt_verify_axioms initial
#trjitt_verify_axioms clock
#trjitt_verify_axioms execute
end Trjitt.Decompile.Token2022FullSpec.Fees
