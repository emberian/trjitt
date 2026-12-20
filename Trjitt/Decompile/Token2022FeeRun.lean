import Trjitt.Decompile.Token2022FeeArithmetic

/-!
# TransferChecked fee execution

Each cut consumes a bounded part of the fuel, establishes the symbolic
relation at the next PC, and resets only the symbolic meter. The concrete
CU balance is threaded through the proof. At PC 46376 the callee summary
provides the four writes needed to reconstruct that relation. At PCs
46406 and 46411, arithmetic equalities justify naming the numerator and
fee in the environment. The checker never receives a concrete VM trace.
-/
namespace Trjitt.Decompile.Token2022FullSpec.Fees
open Sbpf Sym Token2022 Token2022Static SvmSyscalls MainnetBench
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

variable {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env}
  {s : St} {v : VmState} {sv : SysvarTable}

structure Machine (p : VerifiedProgram) (sys : SyscallHandler) (ρ : Env) (sv : SysvarTable) : Prop where
  agrees : Agrees cx p
  version : ρ.ver = cx.ver
  builtin : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys
  clock : SvRel cx ρ sv
  crypto : ρ.crypto = cx.crypto

abbrev Ready (ρ : Env) (s : St) (v : VmState) := Rel cx ρ v.cu.toInt s v

theorem cost_bound {c : Ctx} {stop : Nat → Bool} {budget : Nat}
    {o : Out} {h' : List Bool} {cs : List Cond} :
    ∀ {n : Nat} {σ : St} {h : List Bool} {acc : List Cond}, σ.used ≤ budget →
    Sym.run c none stop budget n σ h acc = .ok (o,h',cs) → o.st.used ≤ budget := by
  intro n
  induction n with
  | zero => intros; contradiction
  | succ n ih =>
    intro σ h acc le ok
    rw [Sym.run] at ok
    split at ok
    · cases ok; exact le
    split at ok
    · cases ok
    · split at ok
      · cases ok; assumption
      · cases ok
    · split at ok
      · exact ih (by assumption) ok
      · cases ok

theorem advance (mach : Machine p sys ρ sv) (init : Ready ρ s v)
    {pc n budget : Nat} {cs : List Cond} {k : St → Bool}
    (ok : cut s pc n budget cs k) (holds : Holds ρ cs) (hb : (budget : Int) ≤ v.cu.toInt) :
    ∃ t w j, k t ∧ Ready ρ t w ∧ j ≤ n ∧ Summary.Reaches p sys v j w ∧
      v.cu.toInt - budget ≤ w.cu.toInt := by
  unfold cut at ok
  split at ok
  · rename_i t ts hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,hk⟩ := ok
    have le := cost_bound (by have := init.cu; omega) hr
    obtain ⟨w,rel,j,hj,run⟩ := run_sound_exact mach.agrees mach.version mach.builtin mach.clock
      mach.crypto hb _ _ _ _ _ _ _ _ init hr (fun x hx => holds x (by simpa using hx))
    dsimp only [Out.st,Out.after] at rel le run
    refine ⟨_,w,j,hk,?_,hj,fun fuel => by rw [Nat.add_comm]; exact run _,?_⟩
    · exact { rel with cu := by simp }
    · rw [rel.cu]; omega
  · cases ok

theorem bindReg (init : Ready ρ s v) (r : Reg) (hr : regOk r) (e : E)
    (he : (s.reg r).eval ρ = e.eval ρ) : Ready ρ (s.put r e) v := by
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

theorem mul_code (ha : Agrees cx p) : Multi3.Prog p := by
  have ok : Multi3.table.all (fun x => decide (cx.code.fetch x.1 = some x.2)) := by decide +kernel
  intro pc op h
  exact ha.code _ _ (of_decide_eq_true (List.all_eq_true.mp ok (pc,op) (Multi3.lookup_mem h)))

theorem stackStore (ha : Agrees cx p) (init : Ready ρ s v) {a : UInt64} {off : Nat}
    (slot : storeRegion cx a 8 = some (.stack,off)) (e : E) :
    ∃ m, v.mem.storeWithCfg p.cfg .b8 a (e.eval ρ) = some m ∧
      Ready ρ (s.write .stack off .b8 e) {v with mem := m} := by
  obtain ⟨_,hw,fit⟩ := store_dispatch (w := .b8) (v := e.eval ρ) init slot
  rw [ha.cfg] at hw
  exact ⟨_,hw,init.write (by decide) e fit⟩

theorem stackWritable (ha : Agrees cx p) (init : Ready ρ s v) {a : UInt64} {off : Nat}
    (slot : cx.stack.offsetOfGapped 4096 a 8 = some off) :
    MemFrame.Writable p.cfg v.mem a 8 := by
  refine ⟨.stack,off,?_,init.stack.writable⟩
  rw [← ha.cfg,MemFrame.locate,ite_eq_right (by decide)]
  rw [offsetOfGapped_shape init.stack.vaddr init.stack.size]
  change (match cx.stack.offsetOfGapped 4096 a 8 with
    | some o => some (MemRegionId.stack,o)
    | none => _) = _
  rw [slot]

theorem multiply (ha : Agrees cx p) (init : Ready ρ (mulStart s) v)
    (size : s.frames.size = 3)
    (low : lo.eval ρ = Multi3.low (rate.eval ρ) (amount.eval ρ))
    (high : hi.eval ρ = Multi3.high (rate.eval ρ) 0 (amount.eval ρ) 0)
    (hb : Summary.Budget v 45) :
    ∃ t n, n ≤ 45 ∧ Summary.Reaches p sys v n t ∧ Ready ρ (product s) t ∧
      v.cu.toInt - 45 ≤ t.cu.toInt := by
  have prog := mul_code ha
  have pc : v.pc = 46376 := init.pc
  have hf : Fetch p v.pc (.callImm Multi3.entry) := by
    rw [pc]
    exact ha.code _ _ (by decide +kernel)
  have ft := prog Multi3.entry (.stx .b8 10 3 (-16)) rfl
  have depth : v.frames.size = 3 := init.nframes.trans size
  have ok : Summary.CallOk p v Multi3.entry :=
    ⟨⟨ft.1,by rw [ft.2]; rfl⟩, by rw [depth,← ha.cfg]; decide⟩
  let u := Summary.enterCall p v Multi3.entry
  have arg (i : Nat) (lt : i < 10) : u.regs[i]! = ((mulStart s).regs[i]!).eval ρ := by
    change (v.regs.set! 10 _)[i]! = _
    rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]
    exact init.regs i (by omega)
  have g1 : u.getReg 1 = 8589963248 := arg 1 (by decide)
  have g2 : u.getReg 2 = rate.eval ρ := arg 2 (by decide)
  have g3 : u.getReg 3 = 0 := arg 3 (by decide)
  have g4 : u.getReg 4 = amount.eval ρ := arg 4 (by decide)
  have g5 : u.getReg 5 = 0 := arg 5 (by decide)
  have sp : v.getReg 10 = 8589963264 := init.regs 10 (by decide)
  have g10 : u.getReg 10 = 8589971456 := by
    change (v.regs.set! 10 (v.getReg 10 + callFrameBump p.version p.cfg))[10]! = _
    rw [getElem_bang_set_bang_self _ _ _ (by rw [init.nregs];decide),sp,← ha.ver,← ha.cfg]
    rfl
  have pre : Multi3.Pre p.cfg u := by
    constructor
    · simp [u,Summary.enterCall,Array.set!_eq_setIfInBounds,init.nregs]
    · exact Array.eq_empty_of_size_eq_zero init.next
    · rw [g10]; decide
    · rw [g1]; decide
    · rw [g10]
      exact ⟨stackWritable ha init (off := 20464) rfl,stackWritable ha init (off := 20472) rfl⟩
    · rw [g1]
      exact ⟨stackWritable ha init (off := 16368) rfl,stackWritable ha init (off := 16376) rfl⟩
    · rw [g1,g10]; left; decide
  obtain ⟨n,t,hn,run,frames,ret,_,_,_,_,_,cu,post⟩ :=
    (Multi3.summary sys prog).call hf ok pre hb
  change Multi3.Post p.cfg u t at post
  obtain ⟨m1,m2,m3,w1,w2,w3,w4⟩ := post.stores
  rw [g10,g3] at w1
  rw [g10,g1] at w2
  rw [g1,g2,g4,← low] at w3
  rw [g1,g2,g3,g4,g5,← high] at w4
  obtain ⟨_,st1,r1⟩ := stackStore ha init (a := 8589971456-16) (off := 20464) (by decide +kernel) (.k 0)
  simp only [E.eval] at st1
  rw [show u.mem = v.mem from rfl,st1] at w1
  cases w1
  obtain ⟨_,st2,r2⟩ := stackStore ha r1 (a := 8589971456-8) (off := 20472) (by decide +kernel) (.k 8589963248)
  simp only [E.eval] at st2
  rw [st2] at w2
  cases w2
  obtain ⟨_,st3,r3⟩ := stackStore ha r2 (a := 8589963248) (off := 16368) (by decide +kernel) lo
  simp only at st3
  rw [st3] at w3
  cases w3
  obtain ⟨_,st4,r4⟩ := stackStore ha r3 (a := 8589963248+8) (off := 16376) (by decide +kernel) hi
  simp only at st4
  rw [w4] at st4
  cases st4
  have regs := post.regs _ rfl
  rw [g1,g2,g3,g4,g5,← high] at regs
  simp only [u,Summary.enterCall,Array.back!_push] at regs
  have used : s.used = 0 := by
    have h : v.cu.toInt = v.cu.toInt - s.used := init.cu
    omega
  refine ⟨t,n,hn,run,?_,?_⟩
  · refine ⟨ret.trans (by rw [pc];rfl),by rw [regs];rfl,rfl,?_,
      by rw [frames]; exact init.nframes,?_,by simp [product,used],r4.stack,r4.heap,r4.input,r4.rodata,r4.next,r4.ext⟩
    · intro i il
      rw [regs]
      have h6 := init.reg (r := 6) rfl
      have h7 := init.reg (r := 7) rfl
      have h8 := init.reg (r := 8) rfl
      have h9 := init.reg (r := 9) rfl
      rw [h6,h7,h8,h9,sp]
      match i,il with
      | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ | 10,_ => rfl
      | _+11,h => omega
    · intro i il
      rw [frames]; exact init.frames i il
  · change n ≤ 45 at hn
    rw [cu,Summary.spent hb hn]
    omega

variable {a m : UInt64} {r : UInt16} {b : ByteArray}

def Quoted (p : VerifiedProgram) (sys : SyscallHandler) (ρ : Env) (v : VmState) :=
  ∃ t w j, Ready ρ t w ∧ j ≤ 263 ∧ Summary.Reaches p sys v j w ∧
    v.cu.toInt - 263 ≤ w.cu.toInt ∧
    (t.reg 1).eval ρ = fee.eval ρ ∧ finish (fee.eval ρ == 0) t

theorem zero_path (mach : Machine p sys ρ sv) (init : Ready ρ s v)
    (hb : 263 ≤ v.cu.toInt) {nz : Bool} (ok : zeroCheck s nz)
    (hz : fee.eval ρ = 0) (ha : (amount.eval ρ != 0) = nz)
    (hr : nz → rate.eval ρ = 0) : Quoted p sys ρ v := by
  have holds : Holds ρ ([cmp .ne amount (.k 0) nz] ++
      if nz then [cmp .eq rate (.k 0) true] else []) := by
    refine cat (cons.mpr ⟨ha,nil _⟩) ?_
    split
    · refine cons.mpr ⟨?_,nil _⟩
      exact beq_iff_eq.mpr (hr (by assumption))
    · exact nil _
  obtain ⟨t,w,j,ok,ready,le,run,cu⟩ := advance mach init ok holds (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨t,w,j,ready,by omega,run,by omega,?_,?_⟩
  · rw [ok.1,hz]; rfl
  · rw [hz]; exact ok.2

theorem quote (mach : Machine p sys (env b a r m) sv) (init : Ready (env b a r m) s v)
    (ok : check s) (hb : 263 ≤ v.cu.toInt)
    (ha : amount.eval (env b a r m) = a) (hr : rate.eval (env b a r m) = r.toUInt64)
    (hc : cap.eval (env b a r m) = m) (rateOk : r.toNat ≤ 10000) :
    Quoted p sys (env b a r m) v := by
  let ρ := env b a r m
  simp only [check,prepare,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨sz,go⟩,za⟩,zr⟩,rs⟩,wide⟩,short⟩,one⟩ := ok
  by_cases aa : a = 0
  · refine zero_path mach init hb za ?_ ?_ (by simp)
    · apply UInt64.toNat_inj.mp
      exact (price_nat a r m).trans (by simp [price,Schedule.charge,aa])
    · rw [ha,aa]; rfl
  have hn : (amount.eval ρ != 0) = true := bne_iff_ne.mpr (ha ▸ aa)
  by_cases rr0 : r = 0
  · refine zero_path mach init hb zr ?_ hn (fun _ => hr.trans (by rw [rr0];rfl))
    apply UInt64.toNat_inj.mp
    exact (price_nat a r m).trans (by simp [price,Schedule.charge,rr0])
  have hnr : (rate.eval ρ == 0) = false := by
    rw [hr,beq_eq_false_iff_ne]
    intro e
    exact rr0 (UInt16.toNat_inj.mp (by simpa using congrArg UInt64.toNat e))
  have holds : Holds ρ [cmp .ne amount (.k 0) true,cmp .eq rate (.k 0) false] :=
    cons.mpr ⟨hn,cons.mpr ⟨hnr,nil _⟩⟩
  obtain ⟨t,w,j,et,rel,le,run,cu⟩ := advance mach init go holds (by omega)
  have et := of_decide_eq_true et
  subst t
  obtain ⟨u,k,lk,run',rel',cu'⟩ := multiply (sys := sys) mach.agrees rel sz
    (by rw [ha,hr];rfl) (by rw [ha,hr];rfl) (by unfold Summary.Budget;omega)
  obtain ⟨d,hd,l,h⟩ := round a m rateOk b
  have rd := List.all_eq_true.mp rs d (by cases d <;> simp)
  obtain ⟨t,z,i,ok,rel'',li,run'',cu''⟩ := advance mach rel' rd hd (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨el,eh⟩,et⟩ := ok
  have mid := bindReg rel'' 2 rfl x (by rw [el]; exact l)
  have mid := bindReg mid 3 rfl y (by
    rw [show (t.put 2 x).reg 3 = t.reg 3 by
      simp [St.put,St.reg,Array.set!_eq_setIfInBounds,getElem!_def],eh]
    exact h)
  rw [et] at mid
  obtain ⟨mode,c,tests,priceEq⟩ := select a m rateOk b aa rr0 hc
  have dv : division (numerator s) mode c := by
    have bothOk : both mode s := by
      cases mode with
      | wide => exact wide
      | short => exact short
      | one => exact one
    rw [both,Bool.and_eq_true] at bothOk
    cases c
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

theorem done (mach : Machine p sys ρ sv)
    (init : Ready ρ s v) (hb : 1203 ≤ v.cu.toInt)
    (ok : finish (fee.eval ρ == 0) s) (he : (s.reg 1).eval ρ = fee.eval ρ)
    (tests : Holds ρ (finalTests (fee.eval ρ == 0)))
    (sz : ρ.input.size = 42050) (kn : ∀ p ∈ known .fee, ρ.input.get! p.1 = p.2)
    (fuel : Nat) :
    ∃ out, runFuel p sys (1203 + fuel) v = .halt .ok out ∧ out.getReg 0 = 0 ∧
      out.mem.input.data = Sym.apply ρ (stores (fee.eval ρ == 0)) ρ.input ∧
      v.cu.toInt - 1203 ≤ out.cu.toInt := by
  have pin := bindReg init 1 rfl fee he
  unfold finish at ok
  dsimp only at ok
  split at ok
  · rename_i t ts hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,rc⟩,buf⟩ := ok
    have cost := cost_bound (by have := pin.cu; omega) hr
    obtain ⟨w,rel,k,le,run⟩ := run_sound_exact (budget := 1203) mach.agrees mach.version
      mach.builtin mach.clock mach.crypto hb _ _ _ _ _ _ _ _ pin hr
      (fun c hc => tests c (by simpa using hc))
    dsimp only [Out.st,Out.after] at le run rel cost
    refine ⟨w,?_,?_,?_,?_⟩
    · rw [show 1203 + fuel = k + (1203-k+fuel) by omega,run]
    · rw [rel.reg (r := 0) rfl,rc];rfl
    · rw [rel_input_eq_apply rel sz rfl kn,buf]
      rw [buf,sz]
      generalize (fee.eval ρ == 0) = z
      have fit : (stores z).all (fun p => decide (p.1 + p.2.1.bytes.toNat ≤ 42050)) :=
        by cases z <;> decide +kernel
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp fit p hp)
    · rw [rel.cu];omega
  · cases ok

#trjitt_verify_axioms multiply
#trjitt_verify_axioms quote
#trjitt_verify_axioms done

theorem initial {elf : ByteArray} (c : Cert elf) (a m : UInt64) (r : UInt16) (cu : Int64)
    (sz : b.size = 42050) (kn : ∀ x ∈ known .fee, b.get! x.1 = x.2) :
    Ready (env b a r m) entrySt (scenarioVm c.image c.prog b cu) := by
  have base := c.entry_rel b (known .fee) 42050 cu sz kn
  have old : Ready (envOf b) entrySt (scenarioVm c.image c.prog b cu) :=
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
    have byte (i : Nat) : (inputByte cx i).eval (env b a r m) =
        (inputByte cx i).eval (envOf b) := by unfold inputByte; split <;> rfl
    cases region with
    | stack | heap => rfl
    | rodata => cases h rfl
    | input => exact congrArg UInt64.toUInt8 (byte j)
    | ext i => exact congrArg UInt64.toUInt8 (byte _)

theorem clock (b : ByteArray) (a m : UInt64) (r : UInt16) :
    SvRel cx (env b a r m) [(SYSVAR_CLOCK_ID,zeroByteArray 40)] := by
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

theorem execute (mach : Machine p sys (env b a r m) sv) (init : Ready (env b a r m) entrySt v)
    (verified : front check)
    (sz : b.size = 42050) (kn : ∀ x ∈ known .fee, b.get! x.1 = x.2)
    (g : Holds (envOf b) (guards .fee))
    (ha : readU64LE b 42009 = a) (hr : readU16LE b 10892 = r) (hc : readU64LE b 10884 = m)
    (rateOk : r.toNat ≤ 10000)
    (fit : (readU64LE b 21296).toNat + (a.toNat - price a r m) < 2^64)
    (available : (readU64LE b 21406).toNat + price a r m < 2^64)
    (hb : 3500 ≤ v.cu.toInt) (fuel : Nat) :
    ∃ out, runFuel p sys (3220 + fuel) v = .halt .ok out ∧ out.getReg 0 = 0 ∧
      out.mem.input.data = Sym.apply (env b a r m) (stores ((price a r m).toUInt64 == 0)) b ∧
      v.cu.toInt - 3500 ≤ out.cu.toInt := by
  have guardsOk := guard_env a m r g
  have amt : amount.eval (env b a r m) = a := ha
  obtain ⟨s,w,i,ok,ready,li,ri,cu⟩ := advance mach init verified
    (fun c hc => guardsOk c (List.mem_of_mem_take hc)) (by omega)
  obtain ⟨t,z,j,rel,lj,rj,cu',he,hf⟩ := quote mach ready ok (by omega) amt
    (congrArg UInt16.toUInt64 hr) hc rateOk
  have priceEq : (fee.eval (env b a r m)).toNat = price a r m := price_nat a r m
  have tests := final_holds guardsOk (by rw [priceEq,amt];exact quote_le _ _ rateOk)
    (by rw [priceEq,amt]; exact fit) (by rw [priceEq];exact available)
  obtain ⟨out,run,rc,buf,cost⟩ := done mach rel (by omega) hf he tests sz kn
    (2017-i-j+fuel)
  refine ⟨out,?_,rc,buf,by omega⟩
  rw [show 3220+fuel = (1203+(2017-i-j+fuel))+(i+j) by omega,ri.trans rj,run]

#trjitt_verify_axioms initial
#trjitt_verify_axioms clock
#trjitt_verify_axioms execute
end Trjitt.Decompile.Token2022FullSpec.Fees
