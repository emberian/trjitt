import Trjitt.Decompile.Token2022Entry
import Trjitt.Decompile.Token2022BankPaths
import Trjitt.Decompile.TlvAlgebra
import Trjitt.Decompile.VerifiedTokenFastPath
import Trjitt.Decompile.Summary

/-!
# Token-2022 owner TransferChecked with a read-only mint

`accepts` checks just serialized input bytes and comparisons. The same
answer applies to the production image and to the bank model's initializer.
`checked_instr` reads the accounts back through the bank's own checks.
-/
namespace Trjitt.Decompile.Token2022Bank
open Sbpf SvmSyscalls MainnetBench Token2022Static Layout

set_option maxRecDepth 48000
set_option maxHeartbeats 1200000

variable {elf b : ByteArray} {s d : Bool}

section Execution
open Sym

def test (b : ByteArray) : Cond → Bool
  | .jcc w op x y t => evalJcc w op (x.eval (envOf b)) (y.eval (envOf b)) == t
  | .call _ => false

def accepts (s d : Bool) (b : ByteArray) : Bool :=
  decide (b.size = ataInputSize s d) &&
  (layoutKnown s d false).all (fun p => b.get! p.1 == p.2) &&
  (tests s d).all (test b)

private theorem shift (l : List (Nat × UInt8)) (j : Nat) :
    lookup (roOffsets false l) (288+j) = lookup l j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,v⟩ := a
    simp [roOffsets,lookup] at ih ⊢
    rw [ih]

private theorem bank_entry (c : Token2022Cert elf false) (cu : Int64)
    (sz : b.size = ataInputSize s d)
    (kn : ∀ p ∈ layoutKnown s d false, b.get! p.1 = p.2) :
    Rel (context true s d) (envOf b) cu.toInt entrySt (scenarioVm c.image c.prog b cu) := by
  have base := c.entry_rel b _ _ cu sz kn
  refine ⟨base.pc,base.nregs,base.nsym,?_,base.nframes,base.frames,base.cu,?_,base.heap,
    base.input,?_,base.next,base.ext⟩
  · intro i hi
    rw [← base.regs i hi]
    simp [t22Vm,scenarioVm,c.version,Version.manualStackFrameBump,c.decoded.2.2,t22Cfg]
  · refine ⟨rfl,?_,rfl,fun j _ => ?_⟩
    · change (zeroByteArray (if !hasInternalCall c.prog then 4096
        else if c.image.version.stackFrameGaps then 131072 else 65536)).size = 131072
      rw [c.calls,c.version]
      exact zeroByteArray_size _
    · simp [scenarioVm,entrySt,St.cell,Log.byteAt,E.eval,Ir.zeroByteArray_get!]
  · refine ⟨?_,c.roSize,?_⟩
    · simp [scenarioVm,c.version,Version.lowerRodataVaddr,c.roAddr,context]
    · intro j v h hj
      change lookup roTable j = some v at h
      change j < 576528 at hj
      have hbyte := base.rodata.bytes (288+j) v ((shift roTable j).trans h)
        (by change 288+j < 576816; omega)
      exact (TlvAlgebra.append_get!_right (zeroByteArray 288) c.image.rodata j).symm.trans hbyte

def initial (bank : Bool) (c : Token2022Cert elf false) (b : ByteArray) (cu : Int64)
    (r2 : UInt64) :=
  if bank then scenarioVm c.image c.prog b cu r2
  else (t22Vm false c.image c.prog b cu).setReg 2 r2

/-- Read-only mint, four choices of base or ImmutableOwner accounts, and
an arbitrary initial r2. The log describes every byte of the output. -/
theorem ran (bank : Bool) (c : Token2022Cert elf false) (h : accepts s d b)
    {sc : SyscallCfg} (vm : sc.vm = c.prog.cfg) (cu : Int64) (r2 : UInt64) {fuel : Nat}
    (enough : ataSteps s d ≤ fuel) (budget : (ataCu s d : Int) ≤ cu.toInt) :
    ∃ out, runFuel c.prog (solanaBuiltinSyscallHandler sc) fuel (initial bank c b cu r2) =
        .halt .ok out ∧ out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - ataCu s d ∧
      out.mem.input.data = Sym.apply (envOf b) (stores s d) b := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨sz,kn⟩,guards⟩ := h
  have known : ∀ p ∈ layoutKnown s d false, b.get! p.1 = p.2 :=
    fun p hp => beq_iff_eq.mp (List.all_eq_true.mp kn p hp)
  have live : 0 < cu.toInt := by
    have : 0 < ataCu s d := by unfold ataCu; omega
    omega
  have pos : 0 < fuel := by unfold ataSteps at enough; omega
  have init : Rel (context bank s d) (envOf b) cu.toInt entrySt (initial bank c b cu 0) := by
    cases bank
    · exact c.entry_rel b _ _ cu sz known
    · exact bank_entry c cu sz known
  have ha : Agrees (context bank s d) c.prog := by
    have a := c.agrees (layoutKnown s d false) (ataInputSize s d)
    cases bank <;> exact ⟨a.ver,a.cfg,a.code⟩
  have sys : SysOkOn (context bank s d).keys (context bank s d).cfg {}
      (context bank s d).height (context bank s d).crypto (solanaBuiltinSyscallHandler sc) := by
    have built := sys_ok_t22Keys sc
    rw [vm,c.decoded.2.2] at built
    cases bank <;> exact built
  have ok := checked bank s d
  unfold plan at ok
  dsimp only at ok
  split at ok
  · rename_i t cs hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rc⟩,cost⟩,buf⟩ := ok
    have holds : ∀ x ∈ (tests s d).reverse, x.holds (envOf b) := by
      intro x hx
      have keep := List.all_eq_true.mp guards x (List.mem_reverse.mp hx)
      cases x with
      | call => cases keep
      | jcc => exact beq_iff_eq.mp keep
    obtain ⟨out,rel,k,le,run⟩ := run_sound_exact ha (by cases bank <;> rfl) sys
      (SvRel.nil (by cases bank <;> rfl) (envOf b) {}) (by cases bank <;> rfl) budget
      _ _ _ _ _ _ _ _ init hr holds
    dsimp only [Out.st,Out.after] at rel le run
    refine ⟨out,?_,?_,by rw [rel.cu,cost],?_⟩
    · have eq : runFuel c.prog (solanaBuiltinSyscallHandler sc) fuel (initial bank c b cu r2) =
          runFuel c.prog (solanaBuiltinSyscallHandler sc) fuel (initial bank c b cu 0) := by
        cases bank
        · exact c.run_r2 _ _ live r2 b pos
        · exact c.bank_r2 _ _ live r2 b pos
      rw [eq,show fuel = k + (fuel-k) by omega,run]
    · rw [rel.reg (r := 0) rfl,rc]; rfl
    · have fit : (stores s d).all (fun x =>
          decide (x.1 + x.2.1.bytes.toNat ≤ ataInputSize s d)) := by
        cases s <;> cases d <;> decide +kernel
      rw [rel_input_eq_apply (b := b) rel (by cases bank <;> exact sz) rfl
        (by cases bank <;> exact known),buf]
      rw [buf,sz]
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp fit p hp)
  · cases ok

#trjitt_verify_axioms ran
end Execution

open Analysis FastLane RoundTrip Token2022

/-- Little-endian serialization of the four words of the Token-2022 program id. -/
def programId : Pubkey :=
  let w (v : UInt64) : ByteArray := ⟨(Array.range 8).map (leByte v)⟩
  let k := Token.token2022Program
  w k.w0 ++ w k.w1 ++ w k.w2 ++ w k.w3

theorem programId_key : Token.readKey programId 0 = Token.token2022Program := by decide +kernel

abbrev Pair := Pubkey × AccountState

def input (tx : Tx) (S M D A : Pair) (ix : ByteArray) :=
  serializeSolanaInput programId ([S,M,D,A].toArray.map (toInput tx)) ix

/-- The bank supplies distinct, well-sized accounts. The executable guard
examines the actual serialization, including all signer and writable flags. -/
structure Accepted (tx : Tx) (S M D A : Pair) (ix : ByteArray) (s d : Bool) : Prop where
  real : TokenFastPath.Real [S,M,D,A]
  src : S.2.data.size = ataSrcLen s
  mint : M.2.data.size = 82
  dest : D.2.data.size = ataDstLen d
  auth : A.2.data.size = 0
  ixSize : ix.size = 10
  srcOwner : S.2.owner = programId
  dstOwner : D.2.owner = programId
  writeS : tx.isWritable S.1 = true
  readM : tx.isWritable M.1 = false
  writeD : tx.isWritable D.1 = true
  guard : accepts s d (input tx S M D A ix).1

variable {tx : Tx} {S M D A : Pair} {ix : ByteArray}

def setAmount (x : AccountState) (v : UInt64) : AccountState :=
  { x with data := write64 x.data 64 v }

def debitTokens (x : AccountState) (a : UInt64) := setAmount x (readU64LE x.data 64 - a)
def creditTokens (x : AccountState) (a : UInt64) := setAmount x (readU64LE x.data 64 + a)

private theorem read_amount {h : Nat} {out : ByteArray} {X : Pair} {v : UInt64}
    (R : Rec b h (toInput tx X)) (own : X.2.owner.size = 32)
    (small : X.2.data.size < 2^64) (size : out.size = b.size)
    (word : readU64LE out (h+152) = v)
    (same : ∀ k, 40 ≤ k → k < 88 + X.2.data.size → ¬(152 ≤ k ∧ k < 160) →
      out.get! (h+k) = b.get! (h+k)) :
    readAccount out h X.2 = some (setAmount X.2 v) := by
  have w (i : Nat) (lo : 40 ≤ i) (hi : i+8 ≤ 88) :
      readU64LE out (h+i) = readU64LE b (h+i) :=
    read64_congr fun k hk => by rw [Nat.add_assoc]; exact same _ (by omega) (by omega) (by omega)
  have fit : h+88+X.2.data.size+10240 ≤ b.size := R.fits
  refine readAccount_eq small own (write64_size ..) (by omega)
    ((w 72 (by decide) (by decide)).trans R.lamports)
    ((w 80 (by decide) (by decide)).trans R.len) ?_ ?_
  · intro i hi
    rw [Nat.add_assoc,same _ (by omega) (by omega) (by omega),← Nat.add_assoc]
    exact R.owner i hi
  · intro i hi
    rw [write64_get!]
    split
    · rw [← word,leByte_read _ _ _ (by omega),show h+152+(i-64) = h+88+i by omega]
    · rw [Nat.add_assoc,same _ (by omega) (by omega) (by omega),← Nat.add_assoc]
      exact R.data i hi

private theorem records (h : Accepted tx S M D A ix s d) :
    let b := (input tx S M D A ix).1
    Rec b first (toInput tx S) ∧ Rec b (ataMintH s) (toInput tx M) ∧
    Rec b (ataDstH s) (toInput tx D) ∧ Rec b (ataAuthH s d) (toInput tx A) ∧
    readU64LE b (ataIx s d+1) = readU64LE ix 1 := by
  let accs := [S,M,D,A].toArray.map (toInput tx)
  have n : accs.size = 4 := by simp [accs]
  have nd : NoDups accs := h.real.noDups tx
  have nxt (i : Nat) (hi : i < accs.size) :
      acctOff 10240 accs (i+1) = after (acctOff 10240 accs i) accs[i]!.data.size := by
    rw [acctOff_succ,recSize_of_none (nd i hi),after_eq]
    unfold rentOffset
    omega
  have a1 : acctOff 10240 accs 1 = ataMintH s := by
    rw [nxt 0 (by omega),TokenFastPath.inputs_at tx _ (by simp)]
    change after first S.2.data.size = _
    rw [h.src]; rfl
  have a2 : acctOff 10240 accs 2 = ataDstH s := by
    rw [nxt 1 (by omega),a1,TokenFastPath.inputs_at tx _ (by simp)]
    change after _ M.2.data.size = _
    rw [h.mint]; rfl
  have a3 : acctOff 10240 accs 3 = ataAuthH s d := by
    rw [nxt 2 (by omega),a2,TokenFastPath.inputs_at tx _ (by simp)]
    change after _ D.2.data.size = _
    rw [h.dest]; rfl
  have endIx : ixOff 10240 accs = ataIx s d := by
    rw [ixOff,ixLenOff,n,nxt 3 (by omega),a3,TokenFastPath.inputs_at tx _ (by simp)]
    change after _ A.2.data.size + 8 = _
    rw [h.auth]; rfl
  have recAt := fun i hi => record programId accs ix nd (i := i) hi
  have r0 := recAt 0 (by omega)
  have r1 := recAt 1 (by omega)
  have r2 := recAt 2 (by omega)
  have r3 := recAt 3 (by omega)
  rw [TokenFastPath.inputs_at tx _ (by simp)] at r0
  rw [a1,TokenFastPath.inputs_at tx _ (by simp)] at r1
  rw [a2,TokenFastPath.inputs_at tx _ (by simp)] at r2
  rw [a3,TokenFastPath.inputs_at tx _ (by simp)] at r3
  refine ⟨r0,r1,r2,r3,read64_congr ?_⟩
  intro k hk
  rw [Nat.add_assoc,← endIx]
  exact serialize_ix_get! 10240 programId accs ix (by rw [h.ixSize]; omega)

private theorem readback (h : Accepted tx S M D A ix s d) :
    let b := (input tx S M D A ix).1
    let out := Sym.apply (envOf b) (stores s d) b
    out = credited b 0 ∧
    readAccount out first S.2 = some (debitTokens S.2 (readU64LE ix 1)) ∧
    readAccount out (ataMintH s) M.2 = some M.2 ∧
    readAccount out (ataDstH s) D.2 = some (creditTokens D.2 (readU64LE ix 1)) ∧
    readAccount out (ataAuthH s d) A.2 = some A.2 := by
  intro b out
  obtain ⟨r0,r1,r2,r3,amt⟩ := records h
  have ls : readU64LE b (lengthField first) = (ataSrcLen s).toUInt64 := by rw [← h.src]; exact r0.len
  have lm : readU64LE b (lengthField (ataMintH s)) = 82 := by
    exact r1.len.trans (congrArg Nat.toUInt64 h.mint)
  have ld : readU64LE b (lengthField (ataDstH s)) = (ataDstLen d).toUInt64 := by
    rw [← h.dest]; exact r2.len
  have la : readU64LE b (lengthField (ataAuthH s d)) = 0 := by
    exact r3.len.trans (congrArg Nat.toUInt64 h.auth)
  have f : fields b = ⟨ataMintH s,ataDstH s,ataAuthH s d,ataIx s d⟩ := by
    have m : next b first = ataMintH s := by unfold next; rw [ls]; cases s <;> rfl
    have t : next b (ataMintH s) = ataDstH s := by unfold next; rw [lm]; rfl
    have u : next b (ataDstH s) = ataAuthH s d := by unfold next; rw [ld]; cases d <;> rfl
    unfold fields
    simp only [m,t,u]
    unfold next
    rw [la]; rfl
  have sameOut : out = credited b 0 := by
    have e := expectedIn_eq_credited b ls (mintLen := 82) (dstLen := (ataDstLen d).toUInt64)
      (by rw [f]; exact lm) (by rw [f]; exact ld) (by rw [f]; exact la)
    rw [f] at e
    exact e
  have order : first+88+S.2.data.size ≤ ataMintH s ∧ ataMintH s + 88 + M.2.data.size ≤ ataDstH s ∧
      ataDstH s+88+D.2.data.size ≤ ataAuthH s d ∧ 72 ≤ S.2.data.size ∧ 72 ≤ D.2.data.size := by
    rw [h.src,h.mint,h.dest]
    cases s <;> cases d <;> decide
  have fit : ataAuthH s d+88+A.2.data.size+10240 ≤ b.size := r3.fits
  have size : out.size = b.size := apply_size _ _ _
  have same := credited_untouched b
  rw [f,← sameOut] at same
  simp only [src,dst,amountField,data,inSpan,within64] at same
  have words : readU64LE out (first+152) = readU64LE S.2.data 64 - readU64LE ix 1 ∧
      readU64LE out (ataDstH s+152) = readU64LE D.2.data 64 + readU64LE ix 1 := by
    have sw : readU64LE b (first+152) = readU64LE S.2.data 64 := r0.word 64 order.2.2.2.1
    have dw : readU64LE b (ataDstH s+152) = readU64LE D.2.data 64 := r2.word 64 order.2.2.2.2
    have req : request (fields b) b = readU64LE ix 1 := by rw [f]; exact amt
    obtain ⟨es,ed,_,ea⟩ := stamp_inputs b
    have ss : (stamp b (fields b)).size = b.size := by simp [stamp,writeBytesLE_size]
    rw [sameOut]
    unfold credited settle
    rw [es,ed,ea,req,f]
    change readU64LE (write64 (write64 _ (first+152) _) (ataDstH s+152) _) (first+152) = _ ∧
      readU64LE (write64 (write64 _ (first+152) _) (ataDstH s+152) _) (ataDstH s+152) = _
    rw [f] at ss
    rw [keep _ _ (Or.inr (by omega)),read64_write64 _ _ _ (by omega),
      read64_write64 _ _ _ (by rw [write64_size]; omega)]
    change readU64LE b (first+152) - _ = _ ∧ readU64LE b (ataDstH s+152) + (_ - 0) = _
    rw [sw,dw,UInt64.sub_zero]
    exact ⟨rfl,rfl⟩
  refine ⟨sameOut,read_amount r0 (h.real.owners S (by simp)) (h.real.sizes S (by simp)) size words.1 ?_,
    r1.unchanged (h.real.sizes M (by simp)) (h.real.owners M (by simp)) size ?_,
    read_amount r2 (h.real.owners D (by simp)) (h.real.sizes D (by simp)) size words.2 ?_,
    r3.unchanged (h.real.sizes A (by simp)) (h.real.owners A (by simp)) size ?_⟩
  all_goals intros; apply same <;> omega

#trjitt_verify_axioms readback

private theorem collect_ok (h : Accepted tx S M D A ix s d) (out : ByteArray)
    (r0 : readAccount out first S.2 = some (debitTokens S.2 (readU64LE ix 1)))
    (r1 : readAccount out (ataMintH s) M.2 = some M.2)
    (r2 : readAccount out (ataDstH s) D.2 = some (creditTokens D.2 (readU64LE ix 1)))
    (r3 : readAccount out (ataAuthH s d) A.2 = some A.2) :
    collect tx programId out [(S.1,S.2,first),(M.1,M.2,ataMintH s),
      (D.1,D.2,ataDstH s),(A.1,A.2,ataAuthH s d)] =
      .ok [(S.1,debitTokens S.2 (readU64LE ix 1)),M,
        (D.1,creditTokens D.2 (readU64LE ix 1)),A] := by
  simp only [collect,r0,r1,r2,r3,h.writeS,h.writeD,TokenFastPath.checkAccount_owned h.srcOwner,
    TokenFastPath.checkAccount_owned h.dstOwner,TokenFastPath.checkAccount_same]

/-- On the production image, the serialized input and its instruction
pointer yield the same account updates and CU as `checked_instr` below. -/
theorem production_checked (c : Token2022Cert elf false) {sc : SyscallCfg}
    (vm : sc.vm = c.prog.cfg) (h : Accepted tx S M D A ix s d) {cu : Int64} {fuel : Nat}
    (enough : ataSteps s d ≤ fuel) (budget : (ataCu s d : Int) ≤ cu.toInt) :
    let args := input tx S M D A ix
    ∃ out, runFuel c.prog (solanaBuiltinSyscallHandler sc) fuel
        ((t22Vm false c.image c.prog args.1 cu).setReg 2 args.2) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - ataCu s d ∧
      out.mem.input.data = credited args.1 0 ∧
      collect tx programId out.mem.input.data [(S.1,S.2,first),(M.1,M.2,ataMintH s),
        (D.1,D.2,ataDstH s),(A.1,A.2,ataAuthH s d)] =
        .ok [(S.1,debitTokens S.2 (readU64LE ix 1)),M,
          (D.1,creditTokens D.2 (readU64LE ix 1)),A] := by
  intro args
  obtain ⟨out,run,rc,spent,buf⟩ := ran false c h.guard vm cu args.2 enough budget
  obtain ⟨image,r0,r1,r2,r3⟩ := readback h
  exact ⟨out,run,rc,spent,buf.trans image,by rw [buf]; exact collect_ok h _ r0 r1 r2 r3⟩

/-- Bank-level TransferChecked. The authority's and read-only mint's
records survive the length stamps and both token accounts keep their lamports. -/
theorem checked_instr (c : Token2022Cert elf false) {env : Env} {sc : SyscallCfg}
    (vm : sc.vm = c.prog.cfg)
    (deployed : env.programs programId = some ⟨c.image,c.prog,solanaBuiltinSyscallHandler sc⟩)
    (h : Accepted tx S M D A ix s d) {cu : Int64}
    (enough : ataSteps s d ≤ env.fuel) (budget : (ataCu s d : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨programId,[S.1,M.1,D.1,A.1],ix⟩ [S,M,D,A] =
      .ok ([(S.1,debitTokens S.2 (readU64LE ix 1)),M,
        (D.1,creditTokens D.2 (readU64LE ix 1)),A],cu - Int64.ofInt (ataCu s d)) := by
  let args := input tx S M D A ix
  obtain ⟨out,run,rc,spent,buf⟩ := ran true c h.guard vm cu args.2 enough budget
  have cost : out.cu = cu - Int64.ofInt (ataCu s d) := by
    apply Int64.toInt_inj.mp
    exact spent.trans (Summary.spent (s := scenarioVm c.image c.prog args.1 cu args.2)
      (N := ataCu s d) budget (Nat.le_refl _)).symm
  have ds := h.real.distinct
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    not_or,not_false_eq_true,List.nodup_nil,and_true] at ds
  obtain ⟨⟨n1,n2,n3⟩,⟨n4,n5⟩,n6⟩ := ds
  have fs : firsts [S,M,D,A] [] 8 =
      [(S.1,S.2,first),(M.1,M.2,ataMintH s),(D.1,D.2,ataDstH s),(A.1,A.2,ataAuthH s d)] := by
    simp [firsts,h.src,h.mint,h.dest,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,
      Ne.symm n6,ataMintH,ataDstH,ataAuthH,after_eq,first]
  obtain ⟨_,r0,r1,r2,r3⟩ := readback h
  unfold runInstr
  dsimp only
  rw [deployed]
  dsimp only
  change runFuel _ _ _ (scenarioVm c.image c.prog args.1 cu args.2) = _ at run
  dsimp only [args,input] at run
  rw [run]
  dsimp only
  rw [ite_eq_left rfl,ite_eq_left rc,buf,fs]
  rw [collect_ok h _ r0 r1 r2 r3]
  dsimp only
  rw [ite_eq_left,cost]
  simp only [lamportSum,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
    debitTokens,creditTokens,setAmount]

#trjitt_verify_axioms programId_key
#trjitt_verify_axioms production_checked
#trjitt_verify_axioms checked_instr
end Trjitt.Decompile.Token2022Bank
