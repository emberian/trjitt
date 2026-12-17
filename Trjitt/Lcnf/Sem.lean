/-
  Trjitt.Lcnf.Sem
  Pure Functional Big-Step / Fuel-Indexed Operational Semantics for Quantitative SolanaM LCNF.

  Models:
  - `.many` 64-bit computational scalars (`LcnfVal.u64`)
  - `.one` functional linear `GuestMem` world tokens (`LcnfVal.memTok`) — pure functional
    values inside `LcnfEnv`, with ZERO hidden mutable global state!
  - `.zero` erased compile-time ghost/proof values (`LcnfVal.erased`)
  - Lexical join points (`jpDecl` non-recursive & `jpLoop` bounded tail-join loops)
  - Exact Solana sBPF v3 arithmetic, checked division/modulo, comparison, and 4-region
    `GuestMem` load/store trap semantics
  - Fuel monotonicity (`evalLcnf_fuel_mono`)
-/

import Std.Data.TreeMap.Lemmas
import Trjitt.Lcnf.Syntax
import Trjitt.SbpfSem
import Trjitt.AxiomGate

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### 1. Runtime Values, Environments & Outcomes -/

/-- Runtime value in Quantitative SolanaM LCNF.
    Notice that `GuestMem` lives directly inside the functional `.one` linear token value! -/
inductive LcnfVal where
  | u64    (v : UInt64)
  | memTok (mem : GuestMem)
  | erased
  deriving Inhabited

/-- Shared `Nat` comparison bridge for `Std.TreeMap Nat _ compare` finite-map environments. -/
theorem nat_compare_eq_iff (a b : Nat) :
    compare a b = Ordering.eq ↔ a = b := by
  simp only [Ord.compare, compareOfLessAndEq]
  split
  · rename_i hlt
    exact ⟨fun h => Ordering.noConfusion h, fun heq => absurd heq (Nat.ne_of_lt hlt)⟩
  · split
    · rename_i _ heq
      exact ⟨fun _ => heq, fun _ => rfl⟩
    · rename_i _ hne
      exact ⟨fun h => Ordering.noConfusion h, fun heq => absurd heq hne⟩

/-- Variable environment: an association list from variable ids to values, newest binding
    first. A lookup returns the first entry with the requested id, so `set` shadows earlier
    bindings. The list form reduces well under `whnf` and in the kernel, which the proofs that
    `#trjitt_reflect_def` generates rely on: there a lookup of a literal id is closed by `rfl`. -/
structure LcnfEnv where
  entries : List (Nat × LcnfVal)

instance : Inhabited LcnfEnv := ⟨⟨[]⟩⟩

def LcnfEnv.empty : LcnfEnv := ⟨[]⟩

/-- First value bound to `k` in an association list. -/
def LcnfEnv.lookup : List (Nat × LcnfVal) → Nat → Option LcnfVal
  | [], _ => none
  | (id, v) :: rest, k => bif k == id then some v else LcnfEnv.lookup rest k

def LcnfEnv.get (env : LcnfEnv) (k : Nat) : Option LcnfVal :=
  LcnfEnv.lookup env.entries k

instance : CoeFun LcnfEnv (fun _ => Nat → Option LcnfVal) := ⟨LcnfEnv.get⟩

def LcnfEnv.set (env : LcnfEnv) (id : Nat) (v : LcnfVal) : LcnfEnv :=
  ⟨(id, v) :: env.entries⟩

@[simp] theorem LcnfEnv.empty_apply (k : Nat) : LcnfEnv.empty k = none := rfl

@[simp] theorem LcnfEnv.set_apply (env : LcnfEnv) (id k : Nat) (v : LcnfVal) :
    (env.set id v) k = if k == id then some v else env k := by
  change (bif k == id then some v else LcnfEnv.lookup env.entries k) = _
  cases k == id <;> rfl

@[simp] theorem LcnfEnv.set_self (env : LcnfEnv) (id : Nat) (v : LcnfVal) :
    (env.set id v) id = some v := by
  simp [LcnfEnv.set_apply]

@[simp] theorem LcnfEnv.set_ne (env : LcnfEnv) (id k : Nat) (v : LcnfVal) (h : k ≠ id) :
    (env.set id v) k = env k := by
  simp [LcnfEnv.set_apply, beq_eq_false_iff_ne.mpr h]

/-- Lexical join-point closure (for both non-recursive `jpDecl` and tail-join `jpLoop`). -/
structure LcnfJpEntry where
  jpId    : Nat
  params  : List LcnfParam
  declEnv : LcnfEnv
  jpBody  : LcnfCode
  isLoop  : Bool
  deriving Inhabited

abbrev LcnfJpEnv := List LcnfJpEntry

/-- Find join point `jpId` together with its exact lexical declaration tail `declJps`. -/
def findJpWithTail (jpId : Nat) : LcnfJpEnv → Option (LcnfJpEntry × LcnfJpEnv)
  | [] => none
  | entry :: rest =>
    if entry.jpId == jpId then some (entry, rest)
    else findJpWithTail jpId rest

/-- Execution outcome of `evalLcnf`. -/
inductive LcnfOutcome where
  /-- Clean return with return scalar `retVal` (`r0`) and final linear `GuestMem`. -/
  | ok        (retVal : UInt64) (mem : GuestMem)
  /-- Early `SvmStep` abort returning `errCode` in `r0` with current `GuestMem`. -/
  | abort     (errCode : UInt64) (mem : GuestMem)
  /-- Hardware/VM trap (`divByZeroOrOverflow` or `accessViolation`). -/
  | trap      (code : ExitCode)
  /-- Fuel budget exhausted (e.g. non-terminating or long `jpLoop`). -/
  | outOfFuel
  /-- Ill-typed or ill-scoped LCNF input. -/
  | typeError
  deriving Inhabited

/-! ### 2. Primitive Operation Classification & Exact Semantics -/

/-- Map 64-bit ALU primitives to their `Sbpf.AluOp`. -/
def primOpToAlu64? : LcnfPrimOp → Option AluOp
  | .add64         => some .add
  | .sub64         => some .sub
  | .mul64         => some .mul
  | .udiv64Checked => some .div
  | .umod64Checked => some .mod
  | .sdiv64Checked => some .sdiv
  | .smod64Checked => some .smod
  | .and64         => some .and
  | .or64          => some .or
  | .xor64         => some .xor
  | .shl64         => some .lsh
  | .shr64         => some .rsh
  | .arsh64        => some .arsh
  | _              => none

/-- Map 32-bit ALU primitives to their `Sbpf.AluOp`. -/
def primOpToAlu32? : LcnfPrimOp → Option AluOp
  | .add32         => some .add
  | .sub32         => some .sub
  | .mul32         => some .mul
  | .udiv32Checked => some .div
  | .umod32Checked => some .mod
  | .and32         => some .and
  | .or32          => some .or
  | .xor32         => some .xor
  | .shl32         => some .lsh
  | .shr32         => some .rsh
  | .arsh32        => some .arsh
  | _              => none

/-- Map 64-bit comparison primitives to their `Sbpf.JmpCond`. -/
def primOpToCmp? : LcnfPrimOp → Option JmpCond
  | .cmpEq  => some .eq
  | .cmpNe  => some .ne
  | .cmpLt  => some .slt
  | .cmpLe  => some .sle
  | .cmpGt  => some .sgt
  | .cmpGe  => some .sge
  | .cmpUlt => some .lt
  | .cmpUle => some .le
  | .cmpUgt => some .gt
  | .cmpUge => some .ge
  | _       => none

/-- Evaluate a primitive ALU or comparison operation (`none` iff divide-by-zero / signed div overflow). -/
def evalPrimOp (op : LcnfPrimOp) (a b : UInt64) : Option UInt64 :=
  match op with
  | .add64         => some (a + b)
  | .sub64         => some (a - b)
  | .mul64         => some (a * b)
  | .udiv64Checked => if b == 0 then none else some (a / b)
  | .umod64Checked => if b == 0 then none else some (a % b)
  | .sdiv64Checked => sdiv64Checked a b
  | .smod64Checked => smod64Checked a b
  | .and64         => some (a &&& b)
  | .or64          => some (a ||| b)
  | .xor64         => some (a ^^^ b)
  | .shl64         => some (a <<< (b &&& 63))
  | .shr64         => some (a >>> (b &&& 63))
  | .arsh64        => some (arsh64 a b)
  | .add32         => evalAlu32 .v3 .add  false a b
  | .sub32         => evalAlu32 .v3 .sub  false a b
  | .mul32         => evalAlu32 .v3 .mul  false a b
  | .udiv32Checked => evalAlu32 .v3 .div  false a b
  | .umod32Checked => evalAlu32 .v3 .mod  false a b
  | .and32         => evalAlu32 .v3 .and  false a b
  | .or32          => evalAlu32 .v3 .or   false a b
  | .xor32         => evalAlu32 .v3 .xor  false a b
  | .shl32         => evalAlu32 .v3 .lsh  false a b
  | .shr32         => evalAlu32 .v3 .rsh  false a b
  | .arsh32        => evalAlu32 .v3 .arsh false a b
  | .cmpEq         => some (if evalJcc64 .eq  a b then 1 else 0)
  | .cmpNe         => some (if evalJcc64 .ne  a b then 1 else 0)
  | .cmpLt         => some (if evalJcc64 .slt a b then 1 else 0)
  | .cmpLe         => some (if evalJcc64 .sle a b then 1 else 0)
  | .cmpGt         => some (if evalJcc64 .sgt a b then 1 else 0)
  | .cmpGe         => some (if evalJcc64 .sge a b then 1 else 0)
  | .cmpUlt        => some (if evalJcc64 .lt  a b then 1 else 0)
  | .cmpUle        => some (if evalJcc64 .le  a b then 1 else 0)
  | .cmpUgt        => some (if evalJcc64 .gt  a b then 1 else 0)
  | .cmpUge        => some (if evalJcc64 .ge  a b then 1 else 0)

theorem evalPrimOp_eq_alu64 (ver : Version) {op : LcnfPrimOp} {aop : AluOp}
    (h : primOpToAlu64? op = some aop) (a b : UInt64) :
    evalPrimOp op a b = evalAlu64 ver aop false a b := by
  cases op <;> simp [primOpToAlu64?] at h <;> subst h <;> simp [evalPrimOp, evalAlu64]

theorem evalPrimOp_eq_alu32 {op : LcnfPrimOp} {aop : AluOp}
    (h : primOpToAlu32? op = some aop) (a b : UInt64) :
    evalPrimOp op a b = evalAlu32 .v3 aop false a b := by
  cases op <;> simp [primOpToAlu32?] at h <;> subst h <;> rfl

theorem evalPrimOp_eq_cmp {op : LcnfPrimOp} {cond : JmpCond}
    (h : primOpToCmp? op = some cond) (a b : UInt64) :
    evalPrimOp op a b = some (if evalJcc64 cond a b then 1 else 0) := by
  cases op <;> simp [primOpToCmp?] at h <;> subst h <;> rfl

/-! ### 3. Argument Evaluation & Parameter Binding -/

/-- Evaluate an atomic `LcnfArg` in `env`. -/
def evalArg (env : LcnfEnv) : LcnfArg → Option LcnfVal
  | .var id   => env id
  | .litU64 v => some (.u64 v)
  | .erased   => some .erased

/-- Evaluate a computational `.many` argument to `UInt64`. -/
def evalArgU64 (env : LcnfEnv) (a : LcnfArg) : Option UInt64 :=
  match evalArg env a with
  | some (.u64 v) => some v
  | _             => none

/-- Evaluate a linear `.one` memory token argument to `GuestMem`. -/
def evalArgMem (env : LcnfEnv) (a : LcnfArg) : Option GuestMem :=
  match evalArg env a with
  | some (.memTok m) => some m
  | _                => none

/-- Evaluate an argument list against parameter quantities and bind them onto `baseEnv`.
    For `.zero` parameters, stores whatever value `evalArg curEnv a` yields (defaulting to `.erased`),
    so arbitrary ghost payloads may live in `.zero` slots without affecting computational results. -/
def bindJpParams (curEnv baseEnv : LcnfEnv) : List LcnfParam → List LcnfArg → Option LcnfEnv
  | [], [] => some baseEnv
  | p :: ps, a :: as =>
    match p.qty with
    | .zero =>
      let v := (evalArg curEnv a).getD .erased
      bindJpParams curEnv (baseEnv.set p.id v) ps as
    | .one =>
      match evalArgMem curEnv a with
      | some m => bindJpParams curEnv (baseEnv.set p.id (.memTok m)) ps as
      | none   => none
    | .many =>
      match evalArgU64 curEnv a with
      | some u => bindJpParams curEnv (baseEnv.set p.id (.u64 u)) ps as
      | none   => none
  | _, _ => none

/-- Compute effective guest virtual address `base + sext(off)` matching `SbpfSem.stepInsn`. -/
@[inline] def effMemAddr (base : UInt64) (off : Int16) : UInt64 :=
  base + Int64.toUInt64 (Int64.ofInt off.toInt)

/-! ### 4. Fuel-Indexed Big-Step Operational Semantics (`evalLcnf`) -/

/-- Pure total fuel-indexed operational semantics of Quantitative `SolanaM` LCNF (`evalLcnf`).
    Notice:
    - Functional `.one` `GuestMem` tokens flow purely through `env` (`LcnfVal.memTok`).
    - `.zero` binders bind ghost/erased values without touching memory or trapping.
    - `jpDecl` creates non-recursive lexical join closures; `jpLoop` creates tail-recursive
      loop join closures bounded by `fuel`. -/
def evalLcnf : Nat → LcnfEnv → LcnfJpEnv → LcnfCode → LcnfOutcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, env, jps, code =>
    match code with
    | .letVal param rhs body =>
      match param.qty with
      | .zero =>
        let v := match rhs with
          | .erasedProof => LcnfVal.erased
          | .arg a       => (evalArg env a).getD .erased
          | _            => LcnfVal.erased
        evalLcnf fuel (env.set param.id v) jps body
      | .one =>
        match rhs with
        | .arg a =>
          match evalArgMem env a with
          | some m => evalLcnf fuel (env.set param.id (.memTok m)) jps body
          | none   => .typeError
        | _ => .typeError
      | .many =>
        match rhs with
        | .arg a =>
          match evalArgU64 env a with
          | some u => evalLcnf fuel (env.set param.id (.u64 u)) jps body
          | none   => .typeError
        | .primOp op lhs rhsArg =>
          match evalArgU64 env lhs, evalArgU64 env rhsArg with
          | some lv, some rv =>
            match evalPrimOp op lv rv with
            | some res => evalLcnf fuel (env.set param.id (.u64 res)) jps body
            | none     => .trap .divByZeroOrOverflow
          | _, _ => .typeError
        | .endian k a =>
          match evalArgU64 env a with
          | some v => evalLcnf fuel (env.set param.id (.u64 (evalEndian k v))) jps body
          | none   => .typeError
        | .erasedProof => .typeError
    | .letMemLoad valParam tokOut w addr off tokIn body =>
      if valParam.qty != .many || tokOut.qty != .one then
        .typeError
      else
        match evalArgU64 env addr, evalArgMem env tokIn with
        | some baseAddr, some mem =>
          match mem.load w (effMemAddr baseAddr off) with
          | none   => .trap .accessViolation
          | some v =>
            let env' := (env.set valParam.id (.u64 v)).set tokOut.id (.memTok mem)
            evalLcnf fuel env' jps body
        | _, _ => .typeError
    | .letMemStore tokOut w addr off val tokIn body =>
      if tokOut.qty != .one then
        .typeError
      else
        match evalArgU64 env addr, evalArgU64 env val, evalArgMem env tokIn with
        | some baseAddr, some v, some mem =>
          match mem.store w (effMemAddr baseAddr off) v with
          | none      => .trap .accessViolation
          | some mem' =>
            evalLcnf fuel (env.set tokOut.id (.memTok mem')) jps body
        | _, _, _ => .typeError
    | .assertGuard cond lhs rhs errCode tok body =>
      match evalArgU64 env lhs, evalArgU64 env rhs, evalArgMem env tok with
      | some lv, some rv, some mem =>
        if evalJcc64 cond lv rv then
          evalLcnf fuel env jps body
        else
          .abort errCode mem
      | _, _, _ => .typeError
    | .jpDecl jpId params jpBody body =>
      let entry : LcnfJpEntry :=
        { jpId, params, declEnv := env, jpBody, isLoop := false }
      evalLcnf fuel env (entry :: jps) body
    | .jpLoop jpId params initArgs loopBody =>
      match bindJpParams env env params initArgs with
      | none      => .typeError
      | some env1 =>
        let entry : LcnfJpEntry :=
          { jpId, params, declEnv := env, jpBody := loopBody, isLoop := true }
        evalLcnf fuel env1 (entry :: jps) loopBody
    | .jmp jpId args =>
      match findJpWithTail jpId jps with
      | none => .typeError
      | some (entry, tailJps) =>
        match bindJpParams env entry.declEnv entry.params args with
        | none      => .typeError
        | some env' =>
          let nextJps := if entry.isLoop then entry :: tailJps else tailJps
          evalLcnf fuel env' nextJps entry.jpBody
    | .ifCond cond lhs rhs thenBranch elseBranch =>
      match evalArgU64 env lhs, evalArgU64 env rhs with
      | some lv, some rv =>
        if evalJcc64 cond lv rv then
          evalLcnf fuel env jps thenBranch
        else
          evalLcnf fuel env jps elseBranch
      | _, _ => .typeError
    | .casesTag scrut arms defaultArm =>
      match evalArgU64 env scrut with
      | none => .typeError
      | some tagVal =>
        match arms.find? (fun p => p.1 == tagVal) with
        | some (_, armCode) => evalLcnf fuel env jps armCode
        | none              => evalLcnf fuel env jps defaultArm
    | .abortWith errCode tok =>
      match evalArgMem env tok with
      | some mem => .abort errCode mem
      | none     => .typeError
    | .ret retVal tok =>
      match evalArgU64 env retVal, evalArgMem env tok with
      | some v, some mem => .ok v mem
      | _, _             => .typeError

/-! ### 5. Top-Level Function Entry Semantics (`initFunEnv` & `evalLcnfFun`) -/

/-- Populate initial environment for `LcnfFun` given computational `.many` arguments `argVals`,
    initial `GuestMem` `mem0`, and arbitrary `.zero`-quantity ghost payload provider `zeroEnv`. -/
def initFunEnvAux (env : LcnfEnv) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) : List LcnfParam → List UInt64 → Option LcnfEnv
  | [], [] => some env
  | p :: ps, args =>
    match p.qty with
    | .zero =>
      initFunEnvAux (env.set p.id ((zeroEnv p.id).getD .erased)) mem0 zeroEnv ps args
    | .one =>
      initFunEnvAux (env.set p.id (.memTok mem0)) mem0 zeroEnv ps args
    | .many =>
      match args with
      | v :: vs => initFunEnvAux (env.set p.id (.u64 v)) mem0 zeroEnv ps vs
      | []      => none
  | [], _ :: _ => none

/-- Initial environment for `f.params` with arbitrary `.zero` ghost values. -/
def initFunEnvWithGhost (params : List LcnfParam) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) : Option LcnfEnv :=
  initFunEnvAux LcnfEnv.empty mem0 zeroEnv params argVals

/-- Canonical initial environment for `f.params` (binding `.zero` params to `.erased`). -/
def initFunEnv (params : List LcnfParam) (argVals : List UInt64) (mem0 : GuestMem) : Option LcnfEnv :=
  initFunEnvWithGhost params argVals mem0 (fun _ => some .erased)

/-- Evaluate a top-level `LcnfFun` with arbitrary `.zero` ghost values. -/
def evalLcnfFunWithGhost (fuel : Nat) (f : LcnfFun) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) : LcnfOutcome :=
  match initFunEnvWithGhost f.params argVals mem0 zeroEnv with
  | none     => .typeError
  | some env => evalLcnf fuel env [] f.body

/-- Canonical evaluation of a top-level `LcnfFun`. -/
def evalLcnfFun (fuel : Nat) (f : LcnfFun) (argVals : List UInt64) (mem0 : GuestMem) : LcnfOutcome :=
  evalLcnfFunWithGhost fuel f argVals mem0 (fun _ => some .erased)

/-! ### 6. Fuel Monotonicity (`evalLcnf_fuel_mono`) -/

/-- Once `evalLcnf` reaches any non-`outOfFuel` outcome in `fuel` steps, running with any
    larger budget `fuel' ≥ fuel` produces the exact same outcome. -/
theorem evalLcnf_fuel_mono :
    ∀ {fuel fuel' : Nat} {env : LcnfEnv} {jps : LcnfJpEnv} {code : LcnfCode} {res : LcnfOutcome},
      evalLcnf fuel env jps code = res →
      res ≠ .outOfFuel →
      fuel ≤ fuel' →
      evalLcnf fuel' env jps code = res := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' env jps code res h hne _
    simp [evalLcnf] at h
    exact absurd h.symm hne
  | succ f ih =>
    intro fuel' env jps code res h hne hle
    cases fuel' with
    | zero => omega
    | succ f' =>
      have hff' : f ≤ f' := by omega
      cases code with
      | letVal param rhs body =>
        simp only [evalLcnf] at h ⊢
        cases hq : param.qty <;> simp only [hq] at h ⊢
        · exact ih h hne hff'
        · cases rhs with
          | arg a =>
            cases hm : evalArgMem env a <;> simp only [hm] at h ⊢
            · exact h
            · exact ih h hne hff'
          | _ => exact h
        · cases rhs with
          | arg a =>
            cases hu : evalArgU64 env a <;> simp only [hu] at h ⊢
            · exact h
            · exact ih h hne hff'
          | primOp op lhs rhsArg =>
            cases hl : evalArgU64 env lhs <;> cases hr : evalArgU64 env rhsArg <;>
              simp only [hl, hr] at h ⊢
            · exact h
            · exact h
            · exact h
            · cases hp : evalPrimOp op _ _ <;> simp only [hp] at h ⊢
              · exact h
              · exact ih h hne hff'
          | endian k a =>
            cases hu : evalArgU64 env a <;> simp only [hu] at h ⊢
            · exact h
            · exact ih h hne hff'
          | erasedProof => exact h
      | letMemLoad valParam tokOut w addr off tokIn body =>
        simp only [evalLcnf] at h ⊢
        cases hcond : (valParam.qty != .many || tokOut.qty != .one) <;>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · cases ha : evalArgU64 env addr <;> cases ht : evalArgMem env tokIn <;>
            simp only [ha, ht] at h ⊢
          · exact h
          · exact h
          · exact h
          · cases hld : GuestMem.load _ w (effMemAddr _ off) <;> simp only [hld] at h ⊢
            · exact h
            · exact ih h hne hff'
        · exact h
      | letMemStore tokOut w addr off val tokIn body =>
        simp only [evalLcnf] at h ⊢
        cases hcond : (tokOut.qty != .one) <;>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · cases ha : evalArgU64 env addr <;> cases hv : evalArgU64 env val <;>
            cases ht : evalArgMem env tokIn <;> simp only [ha, hv, ht] at h ⊢
          all_goals try exact h
          cases hst : GuestMem.store _ w (effMemAddr _ off) _ <;> simp only [hst] at h ⊢
          · exact h
          · exact ih h hne hff'
        · exact h
      | assertGuard cond lhs rhs errCode tok body =>
        simp only [evalLcnf] at h ⊢
        cases hl : evalArgU64 env lhs <;> cases hr : evalArgU64 env rhs <;>
          cases ht : evalArgMem env tok <;> simp only [hl, hr, ht] at h ⊢
        all_goals try exact h
        cases hc : evalJcc64 cond _ _ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact h
        · exact ih h hne hff'
      | jpDecl jpId params jpBody body =>
        simp only [evalLcnf] at h ⊢
        exact ih h hne hff'
      | jpLoop jpId params initArgs loopBody =>
        simp only [evalLcnf] at h ⊢
        cases hb : bindJpParams env env params initArgs <;> simp only [hb] at h ⊢
        · exact h
        · exact ih h hne hff'
      | jmp jpId args =>
        simp only [evalLcnf] at h ⊢
        cases hf : findJpWithTail jpId jps <;> simp only [hf] at h ⊢
        · exact h
        · rename_i pair
          cases hb : bindJpParams env pair.1.declEnv pair.1.params args <;> simp only [hb] at h ⊢
          · exact h
          · exact ih h hne hff'
      | ifCond cond lhs rhs t f =>
        simp only [evalLcnf] at h ⊢
        cases hl : evalArgU64 env lhs <;> cases hr : evalArgU64 env rhs <;>
          simp only [hl, hr] at h ⊢
        all_goals try exact h
        cases hc : evalJcc64 cond _ _ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact ih h hne hff'
        · exact ih h hne hff'
      | casesTag scrut arms defArm =>
        simp only [evalLcnf] at h ⊢
        cases hs : evalArgU64 env scrut <;> simp only [hs] at h ⊢
        · exact h
        · cases hf : arms.find? (fun p => p.1 == _) <;> simp only [hf] at h ⊢
          · exact ih h hne hff'
          · exact ih h hne hff'
      | abortWith errCode tok =>
        simp only [evalLcnf] at h ⊢; exact h
      | ret retVal tok =>
        simp only [evalLcnf] at h ⊢; exact h

#trjitt_verify_axioms Trjitt.Lcnf.evalLcnf_fuel_mono

end Trjitt.Lcnf
