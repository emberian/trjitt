-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeSound
import Trjitt.Decompile.KindBuild
import Trjitt.Decompile.KindHandover
import Trjitt.Decompile.VersionGuardMemo
import Trjitt.AxiomGate

/-!
# Version-stamped entry-guard hoisting and elision for merged trace graphs (`Graph` & `HGraph`)

The builders put a dispatch edge at node 0, sometimes behind bounds checks. Follow
that edge, using its argument count after trimming, and leave every dispatch check
in place. Graphs with guards directly at node 0 also work. The selected node must
be single-entry. A later jump or call continuation could see changed memory.

This module implements and proves machine-checked dual-entry hoisting for BOTH `Graph` and `HGraph`:

1. `PureGuardPrefix`, `stripEntryGuards`, `stripHEntryGuards`:
   Peels the dominating pure account-input prefix of the selected node, collects its exact `(addr, width)`
   `guardRanges` and `VersionGuardMemo` chunk mask (`chunksIn`), folds 64-bit equality guards
   (`v + c == k`) into constants, and drops dead pure loads, dead pure ALU/endian ops, and all
   elided single-sided `.miss` branches while compactly remapping remaining live variables.
2. `prefixHolds_of_memAgree` & `prefixHolds_of_versionGuardMemo`:
   Bridges `VersionGuardMemo.guardMemoOk` (exact version match or `SameHead ∧ Dirtied shift dirty ∧
   (guardChunks &&& dirty) = 0`) directly to `PrefixHolds`.
3. `prefixHolds_of_gtree_some` & `prefixHolds_of_htree_some`:
   Any successful full-entry evaluation of the selected node on `m_seen` witnesses `PrefixHolds ver m_seen pf`.
4. `stripEntryGuards_cert` & `stripGraph_grun_eq`:
   Whenever `PrefixHolds ver m pf` holds, executing `G.withEntry r` yields the exact same
   `grun` result as executing `G`, with no re-entry to either node.
5. `kindStampedEntry_sound` (`[AxiomGate OK]`):
   Composes `QFollows.sound` (for lowered sBPF code `Q_st` of `G.withEntry r`),
   `stripGraph_grun_eq`, and `Answers P sys L G F`, proving full `Undoable` + exact `SameEnd`.
6. `stripHEntryGuards_cert`, `stripHGraph_hrun_eq` & `kindHStampedEntry_sound` (`[AxiomGate OK]`):
   The identical theorem for handover-enabled `HGraph`s (`FollowsH`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf VersionGuardMemo EarlyKernel

deriving instance DecidableEq for GTree

/-! ## 1. Pure account-input guard prefix -/

/-- Where account inputs begin in guest virtual memory (`0x400000000`). -/
abbrev inputBase : UInt64 := 0x400000000

/-- A pure operation in the selected node's dominating prefix that depends only on constants and
    fixed-address account-input loads (`addr ≥ 0x400000000`). -/
inductive PrefixOp where
  | load (w : MemWidth) (addr : UInt64)
  | alu (w32 imm : Bool) (op : AluOp) (a b : Vl)
  | endian (e : EndianKind) (a : Vl)
  deriving DecidableEq, Repr, Inhabited

def PrefixOp.toGOp : PrefixOp → GOp
  | .load w addr => .load w (.k addr)
  | .alu w32 imm op a b => .alu w32 imm op a b
  | .endian e a => .endian e a

/-- A single-sided `.miss` branch in the selected node's dominating prefix whose condition depends solely on
    prefix pure values and constants. `keepYes = true` means the `no` arm was `.miss`. -/
structure PrefixGuard where
  w32 : Bool
  cond : JmpCond
  a : Vl
  b : Vl
  keepYes : Bool
  deriving DecidableEq, Repr, Inhabited

/-- One step peeled from the selected node's entry prefix. -/
inductive PrefixStep where
  | op (o : PrefixOp)
  | guard (g : PrefixGuard)
  deriving DecidableEq, Repr, Inhabited

/-- The extracted dominating pure-guard prefix of the selected node. -/
structure PureGuardPrefix where
  /-- Number of parameters at the guard-bearing node. -/
  n0 : Nat
  /-- Steps in execution order. -/
  steps : List PrefixStep
  deriving DecidableEq, Repr, Inhabited

/-- All fixed-address `(addr, width)` account-input loads performed by a prefix. -/
def PureGuardPrefix.ranges (pf : PureGuardPrefix) : List (UInt64 × MemWidth) :=
  pf.steps.filterMap fun
    | .op (.load w addr) => some (addr, w)
    | _ => none

/-- 64-bit `VersionGuardMemo` chunk mask at chunk shift `shift` for all bytes read by `pf.ranges`
    relative to a region `[base, base + len)`. -/
def PureGuardPrefix.chunksIn (pf : PureGuardPrefix) (base len : UInt64) (shift : UInt64) : UInt64 :=
  pf.ranges.foldl (init := 0) fun mask (addr, w) =>
    if base ≤ addr && (addr - base).toNat + w.bytes.toNat ≤ len.toNat then
      markRange shift mask (addr - base).toNat w.bytes.toNat
    else mask

/-- Deterministic FNV-1a schema identifier of the extracted prefix ranges (non-zero when non-empty). -/
def PureGuardPrefix.schemaId (pf : PureGuardPrefix) : UInt64 :=
  let rs := pf.ranges
  if rs.isEmpty then 0
  else
    let h := rs.foldl (init := (0xCBF29CE484222325 : UInt64)) fun acc (a, w) =>
      let acc := (acc ^^^ a) * 0x100000001B3
      (acc ^^^ w.bytes) * 0x100000001B3
    if h == 0 then 1 else h

/-- Every variable in `x` is a prefix-defined variable (`n0 ≤ i < n`) or a constant.
    Entry parameters `i < n0` (dynamic `r2`, units, midway regs) are excluded so prefix evaluation
    depends ONLY on guest memory `m`, never on `ρ`. -/
def Vl.inPrefix (n0 n : Nat) : Vl → Bool
  | .k _ => true
  | .v i _ => decide (n0 ≤ i ∧ i < n)

def evalPrefixVl (n0 : Nat) (vals : Array UInt64) : Vl → UInt64
  | .k c => c
  | .v i c => vals.getD (i - n0) 0 + c

def evalPrefixOp (ver : Version) (m : GuestMem) (vals : Array UInt64) (n0 : Nat) : PrefixOp → Option UInt64
  | .load w addr => m.load w addr
  | .alu w32 imm op a b => aluV ver w32 imm op (evalPrefixVl n0 vals a) (evalPrefixVl n0 vals b)
  | .endian e a => some (evalEndian e (evalPrefixVl n0 vals a))

/-- Evaluate a list of prefix steps purely against `m` (independent of entry parameters `ρ`),
    returning the array of prefix values iff every load/ALU succeeds and every guard holds. -/
def evalPrefixSteps (ver : Version) (m : GuestMem) (n0 : Nat) : List PrefixStep → Array UInt64 → Option (Array UInt64)
  | [], vals => some vals
  | .op o :: rest, vals =>
    (evalPrefixOp ver m vals n0 o).bind fun v => evalPrefixSteps ver m n0 rest (vals.push v)
  | .guard g :: rest, vals =>
    if jccV g.w32 g.cond (evalPrefixVl n0 vals g.a) (evalPrefixVl n0 vals g.b) == g.keepYes then
      evalPrefixSteps ver m n0 rest vals
    else none

/-- Every load/op in `pf` succeeds on `m` and every elided guard takes its kept branch. -/
def PrefixHolds (ver : Version) (m : GuestMem) (pf : PureGuardPrefix) : Prop :=
  (evalPrefixSteps ver m pf.n0 pf.steps #[]).isSome = true

/-! ## 2. Value substitution, dead-op pruning, and certificate checker -/

def substVl (env : Array Vl) : Vl → Vl
  | .k c => .k c
  | .v i c => (env.getD i (.v i 0)).plus c

def substGOp (env : Array Vl) : GOp → GOp
  | .alu w32 imm op a b => .alu w32 imm op (substVl env a) (substVl env b)
  | .endian e a => .endian e (substVl env a)
  | .load w a => .load w (substVl env a)
  | .store w a x => .store w (substVl env a) (substVl env x)

def substGTree : GTree → Array Vl → Nat → GTree
  | .op o k, env, next =>
    let o' := substGOp env o
    match o with
    | .store .. => .op o' (substGTree k env next)
    | _ => .op o' (substGTree k (env.push (.v next 0)) (next + 1))
  | .br w32 c a b y n, env, next =>
    .br w32 c (substVl env a) (substVl env b) (substGTree y env next) (substGTree n env next)
  | .jump j args, env, _ => .jump j (args.map (substVl env))
  | .done r u, env, _ => .done (substVl env r) (substVl env u)
  | .call h regs u j args, env, next =>
    let env' := (env.push (.v next 0)).push (.v (next + 1) 0)
    .call h (regs.map (substVl env)) (substVl env u) j (args.map (substVl env'))
  | .miss, _, _ => .miss

def substHTree : HTree → Array Vl → Nat → HTree
  | .op o k, env, next =>
    let o' := substGOp env o
    match o with
    | .store .. => .op o' (substHTree k env next)
    | _ => .op o' (substHTree k (env.push (.v next 0)) (next + 1))
  | .br w32 c a b y n, env, next =>
    .br w32 c (substVl env a) (substVl env b) (substHTree y env next) (substHTree n env next)
  | .jump j args, env, _ => .jump j (args.map (substVl env))
  | .done r u, env, _ => .done (substVl env r) (substVl env u)
  | .call h regs u j args, env, next =>
    let env' := (env.push (.v next 0)).push (.v (next + 1) 0)
    .call h (regs.map (substVl env)) (substVl env u) j (args.map (substVl env'))
  | .handover pc regs u, env, _ => .handover pc (regs.map (substVl env)) (substVl env u)
  | .miss, _, _ => .miss

def gtreeUsesVar (v : Nat) : GTree → Bool
  | .op o k =>
    let u (x : Vl) := match x with | .v i _ => i == v | .k _ => false
    (match o with
      | .alu _ _ _ a b => u a || u b
      | .endian _ a | .load _ a => u a
      | .store _ a x => u a || u x) || gtreeUsesVar v k
  | .br _ _ a b y n =>
    let u (x : Vl) := match x with | .v i _ => i == v | .k _ => false
    u a || u b || gtreeUsesVar v y || gtreeUsesVar v n
  | .jump _ args => args.any fun | .v i _ => i == v | .k _ => false
  | .done r x =>
    (match r with | .v i _ => i == v | .k _ => false) ||
    (match x with | .v i _ => i == v | .k _ => false)
  | .call _ regs x _ args =>
    regs.any (fun | .v i _ => i == v | .k _ => false) ||
    (match x with | .v i _ => i == v | .k _ => false) ||
    args.any (fun | .v i _ => i == v | .k _ => false)
  | .miss => false

def htreeUsesVar (v : Nat) : HTree → Bool
  | .op o k =>
    let u (x : Vl) := match x with | .v i _ => i == v | .k _ => false
    (match o with
      | .alu _ _ _ a b => u a || u b
      | .endian _ a | .load _ a => u a
      | .store _ a x => u a || u x) || htreeUsesVar v k
  | .br _ _ a b y n =>
    let u (x : Vl) := match x with | .v i _ => i == v | .k _ => false
    u a || u b || htreeUsesVar v y || htreeUsesVar v n
  | .jump _ args => args.any fun | .v i _ => i == v | .k _ => false
  | .done r x =>
    (match r with | .v i _ => i == v | .k _ => false) ||
    (match x with | .v i _ => i == v | .k _ => false)
  | .call _ regs x _ args =>
    regs.any (fun | .v i _ => i == v | .k _ => false) ||
    (match x with | .v i _ => i == v | .k _ => false) ||
    args.any (fun | .v i _ => i == v | .k _ => false)
  | .handover _ regs x =>
    regs.any (fun | .v i _ => i == v | .k _ => false) ||
    (match x with | .v i _ => i == v | .k _ => false)
  | .miss => false

/-- If a prefix guard asserts a 64-bit equality `v_i + c == k` (or `k == v_i + c`),
    extract `(i, k - c)` for constant folding. -/
def guardEqBind (g : PrefixGuard) : Option (Nat × UInt64) :=
  if g.w32 then none
  else if (g.cond == .eq && g.keepYes) || (g.cond == .ne && !g.keepYes) then
    match g.a, g.b with
    | .v i c, .k k => some (i, k - c)
    | .k k, .v i c => some (i, k - c)
    | _, _ => none
  else none

def peelGPrefix (n0 : Nat) : Nat → GTree → List PrefixStep × GTree
  | n, .op (.load w (.k addr)) k =>
    if inputBase ≤ addr then
      let (ps, body) := peelGPrefix n0 (n + 1) k
      (.op (.load w addr) :: ps, body)
    else ([], .op (.load w (.k addr)) k)
  | n, .op (.alu w32 imm op a b) k =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelGPrefix n0 (n + 1) k
      (.op (.alu w32 imm op a b) :: ps, body)
    else ([], .op (.alu w32 imm op a b) k)
  | n, .op (.endian e a) k =>
    if a.inPrefix n0 n then
      let (ps, body) := peelGPrefix n0 (n + 1) k
      (.op (.endian e a) :: ps, body)
    else ([], .op (.endian e a) k)
  | n, .br w32 c a b yes .miss =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelGPrefix n0 n yes
      (.guard ⟨w32, c, a, b, true⟩ :: ps, body)
    else ([], .br w32 c a b yes .miss)
  | n, .br w32 c a b .miss no =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelGPrefix n0 n no
      (.guard ⟨w32, c, a, b, false⟩ :: ps, body)
    else ([], .br w32 c a b .miss no)
  | _, t => ([], t)

def peelHPrefix (n0 : Nat) : Nat → HTree → List PrefixStep × HTree
  | n, .op (.load w (.k addr)) k =>
    if inputBase ≤ addr then
      let (ps, body) := peelHPrefix n0 (n + 1) k
      (.op (.load w addr) :: ps, body)
    else ([], .op (.load w (.k addr)) k)
  | n, .op (.alu w32 imm op a b) k =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelHPrefix n0 (n + 1) k
      (.op (.alu w32 imm op a b) :: ps, body)
    else ([], .op (.alu w32 imm op a b) k)
  | n, .op (.endian e a) k =>
    if a.inPrefix n0 n then
      let (ps, body) := peelHPrefix n0 (n + 1) k
      (.op (.endian e a) :: ps, body)
    else ([], .op (.endian e a) k)
  | n, .br w32 c a b yes .miss =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelHPrefix n0 n yes
      (.guard ⟨w32, c, a, b, true⟩ :: ps, body)
    else ([], .br w32 c a b yes .miss)
  | n, .br w32 c a b .miss no =>
    if a.inPrefix n0 n && b.inPrefix n0 n then
      let (ps, body) := peelHPrefix n0 n no
      (.guard ⟨w32, c, a, b, false⟩ :: ps, body)
    else ([], .br w32 c a b .miss no)
  | _, t => ([], t)

def rebuildGStripped (n0 : Nat) (ps : List PrefixStep) (body : GTree) : GTree :=
  let opsCount := ps.foldl (fun k s => match s with | .op _ => k + 1 | .guard _ => k) 0
  let baseEnv := (Array.range (n0 + opsCount)).map (Vl.v · 0)
  let eqEnv := ps.foldl (init := baseEnv) fun env s =>
    match s with
    | .guard g => match guardEqBind g with
      | some (i, k) => if n0 ≤ i && i < env.size then env.set! i (.k k) else env
      | none => env
    | .op _ => env
  let rec collectOps (k : Nat) : List PrefixStep → List (Nat × PrefixOp)
    | [] => []
    | .op o :: rest => (k, o) :: collectOps (k + 1) rest
    | .guard _ :: rest => collectOps k rest
  let indexedOps := collectOps n0 ps
  let bodySubst := substGTree body eqEnv (n0 + opsCount)
  let initLive : Array Bool := (Array.range (n0 + opsCount)).map fun i =>
    n0 ≤ i && gtreeUsesVar i bodySubst
  let live := indexedOps.reverse.foldl (init := initLive) fun lv (idx, o) =>
    if lv.getD idx false then
      let mark (lv : Array Bool) (x : Vl) : Array Bool :=
        match substVl eqEnv x with
        | .v j _ => if n0 ≤ j && j < lv.size then lv.set! j true else lv
        | .k _ => lv
      match o with
      | .load _ _ => lv
      | .alu _ _ _ a b => mark (mark lv a) b
      | .endian _ a => mark lv a
    else lv
  let initEnv := (Array.range n0).map (Vl.v · 0)
  let rec build (env : Array Vl) (next : Nat) : List (Nat × PrefixOp) → GTree
    | [] => substGTree body env next
    | (idx, o) :: rest =>
      match eqEnv.getD idx (.v idx 0) with
      | .k c => build (env.push (.k c)) next rest
      | _ =>
        if live.getD idx false then
          let o' := substGOp env o.toGOp
          .op o' (build (env.push (.v next 0)) (next + 1) rest)
        else
          build (env.push (.k 0)) next rest
  build initEnv n0 indexedOps

def rebuildHStripped (n0 : Nat) (ps : List PrefixStep) (body : HTree) : HTree :=
  let opsCount := ps.foldl (fun k s => match s with | .op _ => k + 1 | .guard _ => k) 0
  let baseEnv := (Array.range (n0 + opsCount)).map (Vl.v · 0)
  let eqEnv := ps.foldl (init := baseEnv) fun env s =>
    match s with
    | .guard g => match guardEqBind g with
      | some (i, k) => if n0 ≤ i && i < env.size then env.set! i (.k k) else env
      | none => env
    | .op _ => env
  let rec collectOps (k : Nat) : List PrefixStep → List (Nat × PrefixOp)
    | [] => []
    | .op o :: rest => (k, o) :: collectOps (k + 1) rest
    | .guard _ :: rest => collectOps k rest
  let indexedOps := collectOps n0 ps
  let bodySubst := substHTree body eqEnv (n0 + opsCount)
  let initLive : Array Bool := (Array.range (n0 + opsCount)).map fun i =>
    n0 ≤ i && htreeUsesVar i bodySubst
  let live := indexedOps.reverse.foldl (init := initLive) fun lv (idx, o) =>
    if lv.getD idx false then
      let mark (lv : Array Bool) (x : Vl) : Array Bool :=
        match substVl eqEnv x with
        | .v j _ => if n0 ≤ j && j < lv.size then lv.set! j true else lv
        | .k _ => lv
      match o with
      | .load _ _ => lv
      | .alu _ _ _ a b => mark (mark lv a) b
      | .endian _ a => mark lv a
    else lv
  let initEnv := (Array.range n0).map (Vl.v · 0)
  let rec build (env : Array Vl) (next : Nat) : List (Nat × PrefixOp) → HTree
    | [] => substHTree body env next
    | (idx, o) :: rest =>
      match eqEnv.getD idx (.v idx 0) with
      | .k c => build (env.push (.k c)) next rest
      | _ =>
        if live.getD idx false then
          let o' := substGOp env o.toGOp
          .op o' (build (env.push (.v next 0)) (next + 1) rest)
        else
          build (env.push (.k 0)) next rest
  build initEnv n0 indexedOps

/-! ## 3. Decidable substitution & strip certificates -/

/-- Every variable referenced by `x` is in-bounds (`i < n`) and live (`live i = true`). -/
def vlLive (n : Nat) (live : Nat → Bool) : Vl → Bool
  | .k _ => true
  | .v i _ => decide (i < n) && live i

def gopLive (n : Nat) (live : Nat → Bool) : GOp → Bool
  | .alu _ _ _ a b => vlLive n live a && vlLive n live b
  | .endian _ a | .load _ a => vlLive n live a
  | .store _ a x => vlLive n live a && vlLive n live x

def gtreeMatchesSubst (live : Nat → Bool) (env : Array Vl) (next : Nat) : GTree → GTree → Bool
  | .op o k, .op o' k' =>
    gopLive env.size live o && decide (o' = substGOp env o) &&
    match o with
    | .store .. => gtreeMatchesSubst live env next k k'
    | _ => gtreeMatchesSubst (fun i => if i == env.size then true else live i) (env.push (.v next 0)) (next + 1) k k'
  | .br w32 c a b y n, .br w32' c' a' b' y' n' =>
    decide (w32 = w32' ∧ c = c') && vlLive env.size live a && vlLive env.size live b &&
    decide (a' = substVl env a ∧ b' = substVl env b) &&
    gtreeMatchesSubst live env next y y' && gtreeMatchesSubst live env next n n'
  | .jump j args, .jump j' args' =>
    decide (j = j') && args.all (vlLive env.size live) && decide (args' = args.map (substVl env))
  | .done r u, .done r' u' =>
    vlLive env.size live r && vlLive env.size live u && decide (r' = substVl env r ∧ u' = substVl env u)
  | .call h regs u j args, .call h' regs' u' j' args' =>
    let live' (i : Nat) := if i == env.size || i == env.size + 1 then true else live i
    let env' := (env.push (.v next 0)).push (.v (next + 1) 0)
    decide (h = h' ∧ j = j') && regs.all (vlLive env.size live) && vlLive env.size live u &&
    decide (regs' = regs.map (substVl env) ∧ u' = substVl env u) &&
    args.all (vlLive (env.size + 2) live') && decide (args' = args.map (substVl env'))
  | .miss, .miss => true
  | _, _ => false

def htreeMatchesSubst (live : Nat → Bool) (env : Array Vl) (next : Nat) : HTree → HTree → Bool
  | .op o k, .op o' k' =>
    gopLive env.size live o && decide (o' = substGOp env o) &&
    match o with
    | .store .. => htreeMatchesSubst live env next k k'
    | _ => htreeMatchesSubst (fun i => if i == env.size then true else live i) (env.push (.v next 0)) (next + 1) k k'
  | .br w32 c a b y n, .br w32' c' a' b' y' n' =>
    decide (w32 = w32' ∧ c = c') && vlLive env.size live a && vlLive env.size live b &&
    decide (a' = substVl env a ∧ b' = substVl env b) &&
    htreeMatchesSubst live env next y y' && htreeMatchesSubst live env next n n'
  | .jump j args, .jump j' args' =>
    decide (j = j') && args.all (vlLive env.size live) && decide (args' = args.map (substVl env))
  | .done r u, .done r' u' =>
    vlLive env.size live r && vlLive env.size live u && decide (r' = substVl env r ∧ u' = substVl env u)
  | .call h regs u j args, .call h' regs' u' j' args' =>
    let live' (i : Nat) := if i == env.size || i == env.size + 1 then true else live i
    let env' := (env.push (.v next 0)).push (.v (next + 1) 0)
    decide (h = h' ∧ j = j') && regs.all (vlLive env.size live) && vlLive env.size live u &&
    decide (regs' = regs.map (substVl env) ∧ u' = substVl env u) &&
    args.all (vlLive (env.size + 2) live') && decide (args' = args.map (substVl env'))
  | .handover pc regs u, .handover pc' regs' u' =>
    decide (pc = pc') && regs.all (vlLive env.size live) && vlLive env.size live u &&
    decide (regs' = regs.map (substVl env) ∧ u' = substVl env u)
  | .miss, .miss => true
  | _, _ => false

def gtreeHasPrefix (n0 : Nat) : Nat → List PrefixStep → GTree → GTree → Bool
  | _, [], orig, body => decide (orig = body)
  | n, .op o :: rest, .op o' k, body =>
    decide (o' = o.toGOp) &&
    (match o with
      | .load _ addr => decide (inputBase ≤ addr)
      | .alu _ _ _ a b => a.inPrefix n0 n && b.inPrefix n0 n
      | .endian _ a => a.inPrefix n0 n) &&
    gtreeHasPrefix n0 (n + 1) rest k body
  | n, .guard g :: rest, .br w32 c a b y no, body =>
    decide (w32 = g.w32 ∧ c = g.cond ∧ a = g.a ∧ b = g.b) &&
    a.inPrefix n0 n && b.inPrefix n0 n &&
    if g.keepYes then decide (no = .miss) && gtreeHasPrefix n0 n rest y body
    else decide (y = .miss) && gtreeHasPrefix n0 n rest no body
  | _, _, _, _ => false

def htreeHasPrefix (n0 : Nat) : Nat → List PrefixStep → HTree → HTree → Bool
  | _, [], orig, body => decide (orig = body)
  | n, .op o :: rest, .op o' k, body =>
    decide (o' = o.toGOp) &&
    (match o with
      | .load _ addr => decide (inputBase ≤ addr)
      | .alu _ _ _ a b => a.inPrefix n0 n && b.inPrefix n0 n
      | .endian _ a => a.inPrefix n0 n) &&
    htreeHasPrefix n0 (n + 1) rest k body
  | n, .guard g :: rest, .br w32 c a b y no, body =>
    decide (w32 = g.w32 ∧ c = g.cond ∧ a = g.a ∧ b = g.b) &&
    a.inPrefix n0 n && b.inPrefix n0 n &&
    if g.keepYes then decide (no = .miss) && htreeHasPrefix n0 n rest y body
    else decide (y = .miss) && htreeHasPrefix n0 n rest no body
  | _, _, _, _ => false

def eqsJustified (n0 : Nat) (ps : List PrefixStep) (eqs : Array (Option UInt64)) : Bool :=
  (List.range eqs.size).all fun i =>
    match eqs[i]! with
    | none => true
    | some c => decide (n0 ≤ i) && ps.any fun
      | .guard g => guardEqBind g == some (i, c)
      | .op _ => false

def gstripWalk (eqs : Array (Option UInt64)) (body : GTree) :
    (Nat → Bool) → Array Vl → Nat → List PrefixStep → GTree → Bool
  | live, env, next, [], st => gtreeMatchesSubst live env next body st
  | live, env, next, .guard _ :: rest, st => gstripWalk eqs body live env next rest st
  | live, env, next, .op o :: rest, st =>
    let idx := env.size
    match eqs.getD idx none with
    | some c => gstripWalk eqs body (fun i => if i == idx then true else live i) (env.push (.k c)) next rest st
    | none =>
      match st with
      | .op o' k' =>
        if gopLive idx live o.toGOp && decide (o' = substGOp env o.toGOp) then
          gstripWalk eqs body (fun i => if i == idx then true else live i) (env.push (.v next 0)) (next + 1) rest k'
        else
          gstripWalk eqs body (fun i => if i == idx then false else live i) (env.push (.k 0)) next rest st
      | _ =>
        gstripWalk eqs body (fun i => if i == idx then false else live i) (env.push (.k 0)) next rest st

def hstripWalk (eqs : Array (Option UInt64)) (body : HTree) :
    (Nat → Bool) → Array Vl → Nat → List PrefixStep → HTree → Bool
  | live, env, next, [], st => htreeMatchesSubst live env next body st
  | live, env, next, .guard _ :: rest, st => hstripWalk eqs body live env next rest st
  | live, env, next, .op o :: rest, st =>
    let idx := env.size
    match eqs.getD idx none with
    | some c => hstripWalk eqs body (fun i => if i == idx then true else live i) (env.push (.k c)) next rest st
    | none =>
      match st with
      | .op o' k' =>
        if gopLive idx live o.toGOp && decide (o' = substGOp env o.toGOp) then
          hstripWalk eqs body (fun i => if i == idx then true else live i) (env.push (.v next 0)) (next + 1) rest k'
        else
          hstripWalk eqs body (fun i => if i == idx then false else live i) (env.push (.k 0)) next rest st
      | _ =>
        hstripWalk eqs body (fun i => if i == idx then false else live i) (env.push (.k 0)) next rest st

def gstripCertOk (n0 : Nat) (ps : List PrefixStep) (eqs : Array (Option UInt64)) (orig body stripped : GTree) : Bool :=
  gtreeHasPrefix n0 n0 ps orig body &&
  eqsJustified n0 ps eqs &&
  gstripWalk eqs body (fun i => decide (i < n0)) ((Array.range n0).map (Vl.v · 0)) n0 ps stripped

def hstripCertOk (n0 : Nat) (ps : List PrefixStep) (eqs : Array (Option UInt64)) (orig body stripped : HTree) : Bool :=
  htreeHasPrefix n0 n0 ps orig body &&
  eqsJustified n0 ps eqs &&
  hstripWalk eqs body (fun i => decide (i < n0)) ((Array.range n0).map (Vl.v · 0)) n0 ps stripped

def eqsOfPrefix (n0 : Nat) (ps : List PrefixStep) : Array (Option UInt64) :=
  let opsCount := ps.foldl (fun k s => match s with | .op _ => k + 1 | .guard _ => k) 0
  ps.foldl (init := Array.replicate (n0 + opsCount) none) fun eqs s =>
    match s with
    | .guard g => match guardEqBind g with
      | some (i, c) => if n0 ≤ i && i < eqs.size then eqs.set! i (some c) else eqs
      | none => eqs
    | .op _ => eqs

structure StrippedNode where
  prefix_ : PureGuardPrefix
  eqs : Array (Option UInt64)
  body : GTree
  stripped : GTree
  deriving DecidableEq

structure StrippedHNode where
  prefix_ : PureGuardPrefix
  eqs : Array (Option UInt64)
  body : HTree
  stripped : HTree
  deriving DecidableEq

def stripNodeGuards (n0 : Nat) (node : GTree) : Option StrippedNode :=
  let (ps, body) := peelGPrefix n0 n0 node
  let hasGuard := ps.any fun | .guard _ => true | .op _ => false
  if !hasGuard then none
  else
    let eqs := eqsOfPrefix n0 ps
    let stripped := rebuildGStripped n0 ps body
    if gstripCertOk n0 ps eqs node body stripped then
      some ⟨⟨n0, ps⟩, eqs, body, stripped⟩
    else none

def stripHNodeGuards (n0 : Nat) (node : HTree) : Option StrippedHNode :=
  let (ps, body) := peelHPrefix n0 n0 node
  let hasGuard := ps.any fun | .guard _ => true | .op _ => false
  if !hasGuard then none
  else
    let eqs := eqsOfPrefix n0 ps
    let stripped := rebuildHStripped n0 ps body
    if hstripCertOk n0 ps eqs node body stripped then
      some ⟨⟨n0, ps⟩, eqs, body, stripped⟩
    else none

/-- A successful strip certifies the arity and the substitution. -/
theorem stripNodeGuards_cert {n0 : Nat} {t : GTree} {r : StrippedNode}
    (h : stripNodeGuards n0 t = some r) :
    r.prefix_.n0 = n0 ∧ gstripCertOk n0 r.prefix_.steps r.eqs t r.body r.stripped = true := by
  simp only [stripNodeGuards] at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h

theorem stripHNodeGuards_cert {n0 : Nat} {t : HTree} {r : StrippedHNode}
    (h : stripHNodeGuards n0 t = some r) :
    r.prefix_.n0 = n0 ∧ hstripCertOk n0 r.prefix_.steps r.eqs t r.body r.stripped = true := by
  simp only [stripHNodeGuards] at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h


/-- The entry index and arity, with the checks preceding its jump left in place. -/
def GTree.dispatch : GTree → Option (Nat × Nat)
  | .jump j args => some (j, args.size)
  | .br _ _ _ _ .miss t => t.dispatch
  | .br _ _ _ _ t .miss => t.dispatch
  | _ => none

def HTree.dispatch : HTree → Option (Nat × Nat)
  | .jump j args => some (j, args.size)
  | _ => none

/-- After leaving the entry, neither the dispatcher nor the stripped node may
    be reached again, even as the continuation of a system call. -/
def away (entry j : Nat) : Bool := j != 0 && j != entry

def GTree.awayFrom (d : Nat) : GTree → Bool
  | .op _ k => k.awayFrom d
  | .br _ _ _ _ y n => y.awayFrom d && n.awayFrom d
  | .jump j _ | .call _ _ _ j _ => away d j
  | .done _ _ | .miss => true

def Graph.singleEntry (G : Graph) (d : Nat) : Bool :=
  (List.range G.nodes.size).all fun i =>
    (i == 0 && d != 0) || (G.nodes.getD i .miss).awayFrom d

structure StrippedEntry extends StrippedNode where
  index : Nat
  deriving DecidableEq

def Graph.withEntry (G : Graph) (r : StrippedEntry) : Graph :=
  ⟨G.nodes.setIfInBounds r.index r.stripped⟩

def stripEntryGuards (n0 : Nat) (G : Graph) : Option StrippedEntry := do
  let (d, arity) := (G.nodes.getD 0 .miss).dispatch.getD (0, n0)
  guard (d < G.nodes.size && (d != 0 || arity == n0) && G.singleEntry d)
  let r ← stripNodeGuards arity (G.nodes.getD d .miss)
  guard (!r.prefix_.ranges.isEmpty)
  return ⟨r, d⟩

theorem stripEntryGuards_cert {n0 : Nat} {G : Graph} {r : StrippedEntry}
    (h : stripEntryGuards n0 G = some r) :
    r.index < G.nodes.size ∧ G.singleEntry r.index = true ∧
    ((r.index = 0 ∧ n0 = r.prefix_.n0) ∨
     (r.index ≠ 0 ∧ (G.nodes.getD 0 .miss).dispatch = some (r.index, r.prefix_.n0))) ∧
    r.prefix_.ranges ≠ [] ∧
    gstripCertOk r.prefix_.n0 r.prefix_.steps r.eqs (G.nodes.getD r.index .miss) r.body r.stripped = true := by
  unfold stripEntryGuards at h
  generalize hd : (G.nodes.getD 0 .miss).dispatch = o at h
  cases o with
  | none =>
    simp only [Option.getD_none, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hg, v, hv, _, hr, rfl⟩ := h
    obtain ⟨ha, hc⟩ := stripNodeGuards_cert hv
    simp at hg hr
    exact ⟨hg.1, hg.2, .inl ⟨rfl, ha.symm⟩, hr, ha.symm ▸ hc⟩
  | some q =>
    obtain ⟨d, arity⟩ := q
    simp only [Option.getD_some, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hg, v, hv, _, hr, rfl⟩ := h
    obtain ⟨ha, hc⟩ := stripNodeGuards_cert hv
    simp at hg hr
    refine ⟨hg.1, hg.2.2, ?_, hr, ha.symm ▸ hc⟩
    by_cases hz : d = 0
    · exact .inl ⟨hz, (hg.2.1.resolve_left (fun ne => ne hz)).symm.trans ha.symm⟩
    · exact .inr ⟨hz, by simp only [hd, ha]⟩

def HTree.awayFrom (d : Nat) : HTree → Bool
  | .op _ k => k.awayFrom d
  | .br _ _ _ _ y n => y.awayFrom d && n.awayFrom d
  | .jump j _ | .call _ _ _ j _ => away d j
  | .done _ _ | .handover .. | .miss => true

def HGraph.singleEntry (G : HGraph) (d : Nat) : Bool :=
  (List.range G.nodes.size).all fun i =>
    (i == 0 && d != 0) || (G.nodes.getD i .miss).awayFrom d

structure StrippedHEntry extends StrippedHNode where
  index : Nat
  deriving DecidableEq

def HGraph.withEntry (G : HGraph) (r : StrippedHEntry) : HGraph :=
  ⟨G.nodes.setIfInBounds r.index r.stripped⟩

def stripHEntryGuards (n0 : Nat) (G : HGraph) : Option StrippedHEntry := do
  let (d, arity) := (G.nodes.getD 0 .miss).dispatch.getD (0, n0)
  guard (d < G.nodes.size && (d != 0 || arity == n0) && G.singleEntry d)
  let r ← stripHNodeGuards arity (G.nodes.getD d .miss)
  guard (!r.prefix_.ranges.isEmpty)
  return ⟨r, d⟩

theorem stripHEntryGuards_cert {n0 : Nat} {G : HGraph} {r : StrippedHEntry}
    (h : stripHEntryGuards n0 G = some r) :
    r.index < G.nodes.size ∧ G.singleEntry r.index = true ∧
    ((r.index = 0 ∧ n0 = r.prefix_.n0) ∨
     (r.index ≠ 0 ∧ (G.nodes.getD 0 .miss).dispatch = some (r.index, r.prefix_.n0))) ∧
    r.prefix_.ranges ≠ [] ∧
    hstripCertOk r.prefix_.n0 r.prefix_.steps r.eqs (G.nodes.getD r.index .miss) r.body r.stripped = true := by
  unfold stripHEntryGuards at h
  generalize hd : (G.nodes.getD 0 .miss).dispatch = o at h
  cases o with
  | none =>
    simp only [Option.getD_none, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hg, v, hv, _, hr, rfl⟩ := h
    obtain ⟨ha, hc⟩ := stripHNodeGuards_cert hv
    simp at hg hr
    exact ⟨hg.1, hg.2, .inl ⟨rfl, ha.symm⟩, hr, ha.symm ▸ hc⟩
  | some q =>
    obtain ⟨d, arity⟩ := q
    simp only [Option.getD_some, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hg, v, hv, _, hr, rfl⟩ := h
    obtain ⟨ha, hc⟩ := stripHNodeGuards_cert hv
    simp at hg hr
    refine ⟨hg.1, hg.2.2, ?_, hr, ha.symm ▸ hc⟩
    by_cases hz : d = 0
    · exact .inl ⟨hz, (hg.2.1.resolve_left (fun ne => ne hz)).symm.trans ha.symm⟩
    · exact .inr ⟨hz, by simp only [hd, ha]⟩

/-! ## 4. Soundness proofs -/

/-- Exact relation between original `ρ` and stripped `ρ'` under substitution `env`:
    every live index `i < ρ.size` maps to a well-scoped `env[i]` (`ok ρ'.size`) evaluating to `ρ[i]`. -/
def EnvRel (live : Nat → Bool) (env : Array Vl) (ρ ρ' : Vals) : Prop :=
  env.size = ρ.size ∧
  ∀ i, i < ρ.size → live i = true →
    (env.getD i (.v i 0)).ok ρ'.size = true ∧ (env.getD i (.v i 0)).ev ρ' = ρ.getD i 0

private theorem vl_ev_push {ρ : Vals} {x : Vl} {v : UInt64} (hok : x.ok ρ.size = true) :
    x.ev (ρ.push v) = x.ev ρ := by
  cases x with
  | k c => rfl
  | v j c =>
    simp only [Vl.ok, decide_eq_true_eq] at hok
    simp only [Vl.ev, Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hok, ↓reduceIte]

private theorem vl_ok_push {ρ : Vals} {x : Vl} {v : UInt64} (hok : x.ok ρ.size = true) :
    x.ok (ρ.push v).size = true := by
  cases x with
  | k _ => rfl
  | v j _ =>
    simp only [Vl.ok, decide_eq_true_eq, Array.size_push] at hok ⊢
    omega

private theorem envRel_push_val {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} (v : UInt64)
    (hR : EnvRel live env ρ ρ') :
    EnvRel (fun i => if i == env.size then true else live i) (env.push (.v ρ'.size 0)) (ρ.push v) (ρ'.push v) := by
  refine ⟨by simp [hR.1], fun i hi hl => ?_⟩
  simp only [Array.size_push] at hi
  have hsz := hR.1
  by_cases he : i = env.size
  · subst he
    refine ⟨?_, ?_⟩
    · simp [Array.getD_eq_getD_getElem?, Vl.ok]
    · have h1 : (env.push (.v ρ'.size 0)).getD env.size (.v env.size 0) = .v ρ'.size 0 := by
        simp [Array.getD_eq_getD_getElem?]
      have h2 : (ρ.push v).getD env.size 0 = v := by
        rw [hsz]; simp [Array.getD_eq_getD_getElem?]
      have h3 : (ρ'.push v).getD ρ'.size 0 = v := by
        simp [Array.getD_eq_getD_getElem?]
      rw [h1, h2]; simp [Vl.ev, h3]
  · have hlt : i < ρ.size := by omega
    have hlt_env : i < env.size := by omega
    have hl' : live i = true := by simpa [he] using hl
    obtain ⟨hok, hev⟩ := hR.2 i hlt hl'
    have hget : (env.push (.v ρ'.size 0)).getD i (.v i 0) = env.getD i (.v i 0) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt_env]
    have hgetρ : (ρ.push v).getD i 0 = ρ.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt]
    rw [hget, hgetρ]
    exact ⟨vl_ok_push hok, (vl_ev_push hok).trans hev⟩

private theorem envRel_push_const {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} (c : UInt64)
    (hR : EnvRel live env ρ ρ') :
    EnvRel (fun i => if i == env.size then true else live i) (env.push (.k c)) (ρ.push c) ρ' := by
  refine ⟨by simp [hR.1], fun i hi hl => ?_⟩
  simp only [Array.size_push] at hi
  have hsz := hR.1
  by_cases he : i = env.size
  · subst he
    refine ⟨?_, ?_⟩
    · simp [Array.getD_eq_getD_getElem?, Vl.ok]
    · have h1 : (env.push (.k c)).getD env.size (.v env.size 0) = .k c := by
        simp [Array.getD_eq_getD_getElem?]
      have h2 : (ρ.push c).getD env.size 0 = c := by
        rw [hsz]; simp [Array.getD_eq_getD_getElem?]
      rw [h1, h2]; rfl
  · have hlt : i < ρ.size := by omega
    have hlt_env : i < env.size := by omega
    have hl' : live i = true := by simpa [he] using hl
    have hget : (env.push (.k c)).getD i (.v i 0) = env.getD i (.v i 0) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt_env]
    have hgetρ : (ρ.push c).getD i 0 = ρ.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt]
    rw [hget, hgetρ]
    exact hR.2 i hlt hl'

private theorem envRel_push_dead {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} (v : UInt64)
    (hR : EnvRel live env ρ ρ') :
    EnvRel (fun i => if i == env.size then false else live i) (env.push (.k 0)) (ρ.push v) ρ' := by
  refine ⟨by simp [hR.1], fun i hi hl => ?_⟩
  simp only [Array.size_push] at hi
  have hsz := hR.1
  by_cases he : i = env.size
  · subst he; simp at hl
  · have hlt : i < ρ.size := by omega
    have hlt_env : i < env.size := by omega
    have hl' : live i = true := by simpa [he] using hl
    have hget : (env.push (.k 0)).getD i (.v i 0) = env.getD i (.v i 0) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt_env]
    have hgetρ : (ρ.push v).getD i 0 = ρ.getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hlt]
    rw [hget, hgetρ]
    exact hR.2 i hlt hl'

private theorem substVl_ev {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals}
    (hR : EnvRel live env ρ ρ') {x : Vl} (hx : vlLive env.size live x = true) :
    (substVl env x).ev ρ' = x.ev ρ := by
  cases x with
  | k c => rfl
  | v i c =>
    simp only [vlLive, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [substVl, Vl.ev_plus]
    have h := (hR.2 i (by rw [← hR.1]; exact hx.1) hx.2).2
    show (env.getD i (.v i 0)).ev ρ' + c = ρ.getD i 0 + c
    rw [h]

private theorem substVl_array_ev {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals}
    (hR : EnvRel live env ρ ρ') {xs : Array Vl} (hx : xs.all (vlLive env.size live) = true) :
    (xs.map (substVl env)).map (·.ev ρ') = xs.map (·.ev ρ) := by
  rw [Array.map_map]
  refine Array.map_congr_left fun x hmem => ?_
  have h1 := Array.all_eq_true'.mp hx x hmem
  exact substVl_ev hR h1

private theorem substGOp_eval {ver : Version} {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} {m : GuestMem}
    (hR : EnvRel live env ρ ρ') {o : GOp} (ho : gopLive env.size live o = true) :
    match o with
    | .store w a x =>
      gop ver ρ' m (substGOp env (.store w a x)) = (m.store w (a.ev ρ) (x.ev ρ)).map (fun m' => (ρ', m')) ∧
      gop ver ρ m (.store w a x) = (m.store w (a.ev ρ) (x.ev ρ)).map (fun m' => (ρ, m'))
    | _ =>
      ∃ ov : Option UInt64,
        gop ver ρ' m (substGOp env o) = ov.map (fun v => (ρ'.push v, m)) ∧
        gop ver ρ m o = ov.map (fun v => (ρ.push v, m)) := by
  cases o with
  | alu w32 imm op a b =>
    simp only [gopLive, Bool.and_eq_true] at ho
    refine ⟨aluV ver w32 imm op (a.ev ρ) (b.ev ρ), ?_, rfl⟩
    simp only [substGOp, gop, substVl_ev hR ho.1, substVl_ev hR ho.2]
  | endian e a =>
    refine ⟨some (evalEndian e (a.ev ρ)), ?_, rfl⟩
    simp only [substGOp, gop, substVl_ev hR ho, Option.map_some]
  | load w a =>
    refine ⟨m.load w (a.ev ρ), ?_, rfl⟩
    simp only [substGOp, gop, substVl_ev hR ho]
  | store w a x =>
    simp only [gopLive, Bool.and_eq_true] at ho
    exact ⟨by simp only [substGOp, gop, substVl_ev hR ho.1, substVl_ev hR ho.2], rfl⟩

/-- `gtreeMatchesSubst` guarantees exact `gtree` equality (up to `call` continuations, whose `args`
    evaluate identically on the substituted call return values). -/
private theorem gtreeMatchesSubst_sound (ver : Version) :
    ∀ {t t' : GTree} {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} {m : GuestMem},
      gtreeMatchesSubst live env ρ'.size t t' = true →
      EnvRel live env ρ ρ' →
      match gtree ver t ρ m, gtree ver t' ρ' m with
      | none, none => True
      | some (.jump j args₁ m₁), some (.jump j' args₂ m₂) => j = j' ∧ args₁ = args₂ ∧ m₁ = m₂
      | some (.done r₁ u₁ m₁), some (.done r₂ u₂ m₂) => r₁ = r₂ ∧ u₁ = u₂ ∧ m₁ = m₂
      | some (.call h₁ rs₁ u₁ j₁ args₁ ρ₁ m₁), some (.call h₂ rs₂ u₂ j₂ args₂ ρ₂ m₂) =>
        h₁ = h₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ j₁ = j₂ ∧ m₁ = m₂ ∧
        ∀ r0 cu, args₂.map (·.ev ((ρ₂.push r0).push cu)) = args₁.map (·.ev ((ρ₁.push r0).push cu))
      | _, _ => False
  | .miss, .miss, _, _, _, _, _, _, _ => trivial
  | .jump j args, .jump j' args', live, env, ρ, ρ', m, hm, hR => by
    simp only [gtreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨rfl, ha⟩, rfl⟩ := hm
    simp only [gtree, substVl_array_ev hR ha, and_self]
  | .done r u, .done r' u', live, env, ρ, ρ', m, hm, hR => by
    simp only [gtreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hr, hu⟩, rfl, rfl⟩ := hm
    simp only [gtree, substVl_ev hR hr, substVl_ev hR hu, and_self]
  | .call h regs u j args, .call h' regs' u' j' args', live, env, ρ, ρ', m, hm, hR => by
    simp only [gtreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hregs⟩, hu⟩, rfl, rfl⟩, hargs⟩, rfl⟩ := hm
    simp only [gtree, substVl_array_ev hR hregs, substVl_ev hR hu, true_and]
    intro r0 cu
    have hR1 := envRel_push_val r0 hR
    have hR2 := envRel_push_val cu hR1
    have hlive_eq : (fun i => if i == env.size + 1 then true else if i == env.size then true else live i) =
        (fun i => if i == env.size || i == env.size + 1 then true else live i) := by
      funext i
      by_cases h1 : i = env.size <;> by_cases h2 : i = env.size + 1 <;> simp [h1, h2]
    have hR2' : EnvRel (fun i => if i == env.size || i == env.size + 1 then true else live i)
        ((env.push (.v ρ'.size 0)).push (.v (ρ'.size + 1) 0)) ((ρ.push r0).push cu) ((ρ'.push r0).push cu) := by
      simp only [Array.size_push] at hR2
      rwa [hlive_eq] at hR2
    have hargs' : args.all (vlLive ((env.push (.v ρ'.size 0)).push (.v (ρ'.size + 1) 0)).size
        (fun i => if i == env.size || i == env.size + 1 then true else live i)) = true := by
      simpa [Array.size_push] using hargs
    exact substVl_array_ev hR2' hargs'
  | .br w32 c a b y n, .br w32' c' a' b' y' n', live, env, ρ, ρ', m, hm, hR => by
    simp only [gtreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩, rfl, rfl⟩, hy⟩, hn⟩ := hm
    simp only [gtree, substVl_ev hR ha, substVl_ev hR hb]
    by_cases hcond : jccV w32 c (a.ev ρ) (b.ev ρ) = true
    · simp only [hcond, ↓reduceIte]; exact gtreeMatchesSubst_sound ver hy hR
    · simp only [hcond]; exact gtreeMatchesSubst_sound ver hn hR
  | .op o k, .op o' k', live, env, ρ, ρ', m, hm, hR => by
    simp only [gtreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨ho, rfl⟩, hk⟩ := hm
    cases o with
    | store w a x =>
      have ⟨e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [gtree, e1, e2]
      cases hst : m.store w (a.ev ρ) (x.ev ρ) with
      | none => trivial
      | some m' =>
        simp only [Option.map_some, Option.bind_some]
        exact gtreeMatchesSubst_sound ver hk hR
    | alu w32 imm op a b =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [gtree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact gtreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
    | endian e a =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [gtree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact gtreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
    | load w a =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [gtree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact gtreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
  | .op .., .br .., _, _, _, _, _, hm, _ | .op .., .jump .., _, _, _, _, _, hm, _ | .op .., .done .., _, _, _, _, _, hm, _ | .op .., .call .., _, _, _, _, _, hm, _ | .op .., .miss, _, _, _, _, _, hm, _
  | .br .., .op .., _, _, _, _, _, hm, _ | .br .., .jump .., _, _, _, _, _, hm, _ | .br .., .done .., _, _, _, _, _, hm, _ | .br .., .call .., _, _, _, _, _, hm, _ | .br .., .miss, _, _, _, _, _, hm, _
  | .jump .., .op .., _, _, _, _, _, hm, _ | .jump .., .br .., _, _, _, _, _, hm, _ | .jump .., .done .., _, _, _, _, _, hm, _ | .jump .., .call .., _, _, _, _, _, hm, _ | .jump .., .miss, _, _, _, _, _, hm, _
  | .done .., .op .., _, _, _, _, _, hm, _ | .done .., .br .., _, _, _, _, _, hm, _ | .done .., .jump .., _, _, _, _, _, hm, _ | .done .., .call .., _, _, _, _, _, hm, _ | .done .., .miss, _, _, _, _, _, hm, _
  | .call .., .op .., _, _, _, _, _, hm, _ | .call .., .br .., _, _, _, _, _, hm, _ | .call .., .jump .., _, _, _, _, _, hm, _ | .call .., .done .., _, _, _, _, _, hm, _ | .call .., .miss, _, _, _, _, _, hm, _
  | .miss, .op .., _, _, _, _, _, hm, _ | .miss, .br .., _, _, _, _, _, hm, _ | .miss, .jump .., _, _, _, _, _, hm, _ | .miss, .done .., _, _, _, _, _, hm, _ | .miss, .call .., _, _, _, _, _, hm, _ =>
    by cases hm

/-- Identical substitution soundness for `HTree` (including `.handover` leaves). -/
private theorem htreeMatchesSubst_sound (ver : Version) :
    ∀ {t t' : HTree} {live : Nat → Bool} {env : Array Vl} {ρ ρ' : Vals} {m : GuestMem},
      htreeMatchesSubst live env ρ'.size t t' = true →
      EnvRel live env ρ ρ' →
      match htree ver t ρ m, htree ver t' ρ' m with
      | none, none => True
      | some (.jump j args₁ m₁), some (.jump j' args₂ m₂) => j = j' ∧ args₁ = args₂ ∧ m₁ = m₂
      | some (.done r₁ u₁ m₁), some (.done r₂ u₂ m₂) => r₁ = r₂ ∧ u₁ = u₂ ∧ m₁ = m₂
      | some (.handover pc₁ rs₁ u₁ m₁), some (.handover pc₂ rs₂ u₂ m₂) =>
        pc₁ = pc₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ m₁ = m₂
      | some (.call h₁ rs₁ u₁ j₁ args₁ ρ₁ m₁), some (.call h₂ rs₂ u₂ j₂ args₂ ρ₂ m₂) =>
        h₁ = h₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ j₁ = j₂ ∧ m₁ = m₂ ∧
        ∀ r0 cu, args₂.map (·.ev ((ρ₂.push r0).push cu)) = args₁.map (·.ev ((ρ₁.push r0).push cu))
      | _, _ => False
  | .miss, .miss, _, _, _, _, _, _, _ => trivial
  | .jump j args, .jump j' args', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨rfl, ha⟩, rfl⟩ := hm
    simp only [htree, substVl_array_ev hR ha, and_self]
  | .done r u, .done r' u', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hr, hu⟩, rfl, rfl⟩ := hm
    simp only [htree, substVl_ev hR hr, substVl_ev hR hu, and_self]
  | .handover pc regs u, .handover pc' regs' u', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨rfl, hregs⟩, hu⟩, rfl, rfl⟩ := hm
    simp only [htree, substVl_array_ev hR hregs, substVl_ev hR hu, and_self]
  | .call h regs u j args, .call h' regs' u' j' args', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hregs⟩, hu⟩, rfl, rfl⟩, hargs⟩, rfl⟩ := hm
    simp only [htree, substVl_array_ev hR hregs, substVl_ev hR hu, true_and]
    intro r0 cu
    have hR1 := envRel_push_val r0 hR
    have hR2 := envRel_push_val cu hR1
    have hlive_eq : (fun i => if i == env.size + 1 then true else if i == env.size then true else live i) =
        (fun i => if i == env.size || i == env.size + 1 then true else live i) := by
      funext i
      by_cases h1 : i = env.size <;> by_cases h2 : i = env.size + 1 <;> simp [h1, h2]
    have hR2' : EnvRel (fun i => if i == env.size || i == env.size + 1 then true else live i)
        ((env.push (.v ρ'.size 0)).push (.v (ρ'.size + 1) 0)) ((ρ.push r0).push cu) ((ρ'.push r0).push cu) := by
      simp only [Array.size_push] at hR2
      rwa [hlive_eq] at hR2
    have hargs' : args.all (vlLive ((env.push (.v ρ'.size 0)).push (.v (ρ'.size + 1) 0)).size
        (fun i => if i == env.size || i == env.size + 1 then true else live i)) = true := by
      simpa [Array.size_push] using hargs
    exact substVl_array_ev hR2' hargs'
  | .br w32 c a b y n, .br w32' c' a' b' y' n', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩, rfl, rfl⟩, hy⟩, hn⟩ := hm
    simp only [htree, substVl_ev hR ha, substVl_ev hR hb]
    by_cases hcond : jccV w32 c (a.ev ρ) (b.ev ρ) = true
    · simp only [hcond, ↓reduceIte]; exact htreeMatchesSubst_sound ver hy hR
    · simp only [hcond]; exact htreeMatchesSubst_sound ver hn hR
  | .op o k, .op o' k', live, env, ρ, ρ', m, hm, hR => by
    simp only [htreeMatchesSubst, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨ho, rfl⟩, hk⟩ := hm
    cases o with
    | store w a x =>
      have ⟨e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [htree, e1, e2]
      cases hst : m.store w (a.ev ρ) (x.ev ρ) with
      | none => trivial
      | some m' =>
        simp only [Option.map_some, Option.bind_some]
        exact htreeMatchesSubst_sound ver hk hR
    | alu w32 imm op a b =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [htree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact htreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
    | endian e a =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [htree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact htreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
    | load w a =>
      obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR ho
      simp only [htree, e1, e2]
      cases ov with
      | none => trivial
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        have hR' := envRel_push_val v hR
        exact htreeMatchesSubst_sound ver (by simpa [Array.size_push] using hk) hR'
  | .op .., .br .., _, _, _, _, _, hm, _ | .op .., .jump .., _, _, _, _, _, hm, _ | .op .., .done .., _, _, _, _, _, hm, _ | .op .., .call .., _, _, _, _, _, hm, _ | .op .., .handover .., _, _, _, _, _, hm, _ | .op .., .miss, _, _, _, _, _, hm, _
  | .br .., .op .., _, _, _, _, _, hm, _ | .br .., .jump .., _, _, _, _, _, hm, _ | .br .., .done .., _, _, _, _, _, hm, _ | .br .., .call .., _, _, _, _, _, hm, _ | .br .., .handover .., _, _, _, _, _, hm, _ | .br .., .miss, _, _, _, _, _, hm, _
  | .jump .., .op .., _, _, _, _, _, hm, _ | .jump .., .br .., _, _, _, _, _, hm, _ | .jump .., .done .., _, _, _, _, _, hm, _ | .jump .., .call .., _, _, _, _, _, hm, _ | .jump .., .handover .., _, _, _, _, _, hm, _ | .jump .., .miss, _, _, _, _, _, hm, _
  | .done .., .op .., _, _, _, _, _, hm, _ | .done .., .br .., _, _, _, _, _, hm, _ | .done .., .jump .., _, _, _, _, _, hm, _ | .done .., .call .., _, _, _, _, _, hm, _ | .done .., .handover .., _, _, _, _, _, hm, _ | .done .., .miss, _, _, _, _, _, hm, _
  | .call .., .op .., _, _, _, _, _, hm, _ | .call .., .br .., _, _, _, _, _, hm, _ | .call .., .jump .., _, _, _, _, _, hm, _ | .call .., .done .., _, _, _, _, _, hm, _ | .call .., .handover .., _, _, _, _, _, hm, _ | .call .., .miss, _, _, _, _, _, hm, _
  | .handover .., .op .., _, _, _, _, _, hm, _ | .handover .., .br .., _, _, _, _, _, hm, _ | .handover .., .jump .., _, _, _, _, _, hm, _ | .handover .., .done .., _, _, _, _, _, hm, _ | .handover .., .call .., _, _, _, _, _, hm, _ | .handover .., .miss, _, _, _, _, _, hm, _
  | .miss, .op .., _, _, _, _, _, hm, _ | .miss, .br .., _, _, _, _, _, hm, _ | .miss, .jump .., _, _, _, _, _, hm, _ | .miss, .done .., _, _, _, _, _, hm, _ | .miss, .call .., _, _, _, _, _, hm, _ | .miss, .handover .., _, _, _, _, _, hm, _ =>
    by cases hm

/-! ## 5. Prefix evaluation vs `gtree` / `htree` -/

private theorem evalPrefixVl_eq_ev {ρ vals : Vals} {x : Vl}
    (hx : x.inPrefix ρ.size (ρ.size + vals.size) = true) :
    evalPrefixVl ρ.size vals x = x.ev (ρ ++ vals) := by
  cases x with
  | k c => rfl
  | v i c =>
    simp only [Vl.inPrefix, decide_eq_true_eq] at hx
    simp only [evalPrefixVl, Vl.ev, Array.getD_eq_getD_getElem?, Array.getElem?_append]
    have hnot : ¬ i < ρ.size := by omega
    rw [ite_eq_right hnot]

private theorem evalPrefixOp_eq_gop {ver : Version} {m : GuestMem} {ρ vals : Vals} {o : PrefixOp}
    (ho : (match o with
      | .load _ addr => decide (inputBase ≤ addr)
      | .alu _ _ _ a b => a.inPrefix ρ.size (ρ.size + vals.size) && b.inPrefix ρ.size (ρ.size + vals.size)
      | .endian _ a => a.inPrefix ρ.size (ρ.size + vals.size)) = true) :
    gop ver (ρ ++ vals) m o.toGOp = (evalPrefixOp ver m vals ρ.size o).map fun v => (ρ ++ vals.push v, m) := by
  cases o with
  | load w addr =>
    simp only [PrefixOp.toGOp, gop, evalPrefixOp, Vl.ev, Array.push_append]
  | alu w32 imm op a b =>
    simp only [Bool.and_eq_true] at ho
    simp only [PrefixOp.toGOp, gop, evalPrefixOp, evalPrefixVl_eq_ev ho.1, evalPrefixVl_eq_ev ho.2, Array.push_append]
  | endian e a =>
    simp only [PrefixOp.toGOp, gop, evalPrefixOp, evalPrefixVl_eq_ev ho, Option.map_some, Array.push_append]

private theorem gtreeHasPrefix_eval (ver : Version) (m : GuestMem) (ρ : Vals) :
    ∀ {ps : List PrefixStep} {orig body : GTree} {vals valsEnd : Vals},
      gtreeHasPrefix ρ.size (ρ.size + vals.size) ps orig body = true →
      evalPrefixSteps ver m ρ.size ps vals = some valsEnd →
      gtree ver orig (ρ ++ vals) m = gtree ver body (ρ ++ valsEnd) m
  | [], orig, body, vals, valsEnd, hp, he => by
    simp only [gtreeHasPrefix, decide_eq_true_eq] at hp
    simp only [evalPrefixSteps, Option.some.injEq] at he
    rw [hp, he]
  | .op o :: rest, .op o' k, body, vals, valsEnd, hp, he => by
    simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨rfl, ho⟩, hrest⟩ := hp
    simp only [evalPrefixSteps, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, hrestE⟩ := he
    rw [gtree, evalPrefixOp_eq_gop ho, hv]
    simp only [Option.map_some, Option.bind_some]
    exact gtreeHasPrefix_eval ver m ρ (by simpa [Array.size_push, Nat.add_assoc] using hrest) hrestE
  | .guard g :: rest, .br w32 c a b y no, body, vals, valsEnd, hp, he => by
    simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := hp
    simp only [evalPrefixSteps] at he
    split at he
    · rename_i hcond
      simp only [beq_iff_eq] at hcond
      rw [evalPrefixVl_eq_ev ha, evalPrefixVl_eq_ev hb] at hcond
      cases hk : g.keepYes with
      | true =>
        rw [hk] at hrest hcond
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
        simp only [gtree, hcond, ↓reduceIte]
        exact gtreeHasPrefix_eval ver m ρ hrest.2 he
      | false =>
        rw [hk] at hrest hcond
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
        simp only [gtree, hcond, Bool.false_eq_true, ↓reduceIte]
        exact gtreeHasPrefix_eval ver m ρ hrest.2 he
    · cases he
  | .op _ :: _, .br .., _, _, _, hp, _ | .op _ :: _, .jump .., _, _, _, hp, _ | .op _ :: _, .done .., _, _, _, hp, _ | .op _ :: _, .call .., _, _, _, hp, _ | .op _ :: _, .miss, _, _, _, hp, _
  | .guard _ :: _, .op .., _, _, _, hp, _ | .guard _ :: _, .jump .., _, _, _, hp, _ | .guard _ :: _, .done .., _, _, _, hp, _ | .guard _ :: _, .call .., _, _, _, hp, _ | .guard _ :: _, .miss, _, _, _, hp, _ =>
    by cases hp

private theorem htreeHasPrefix_eval (ver : Version) (m : GuestMem) (ρ : Vals) :
    ∀ {ps : List PrefixStep} {orig body : HTree} {vals valsEnd : Vals},
      htreeHasPrefix ρ.size (ρ.size + vals.size) ps orig body = true →
      evalPrefixSteps ver m ρ.size ps vals = some valsEnd →
      htree ver orig (ρ ++ vals) m = htree ver body (ρ ++ valsEnd) m
  | [], orig, body, vals, valsEnd, hp, he => by
    simp only [htreeHasPrefix, decide_eq_true_eq] at hp
    simp only [evalPrefixSteps, Option.some.injEq] at he
    rw [hp, he]
  | .op o :: rest, .op o' k, body, vals, valsEnd, hp, he => by
    simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨rfl, ho⟩, hrest⟩ := hp
    simp only [evalPrefixSteps, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, hrestE⟩ := he
    rw [htree, evalPrefixOp_eq_gop ho, hv]
    simp only [Option.map_some, Option.bind_some]
    exact htreeHasPrefix_eval ver m ρ (by simpa [Array.size_push, Nat.add_assoc] using hrest) hrestE
  | .guard g :: rest, .br w32 c a b y no, body, vals, valsEnd, hp, he => by
    simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := hp
    simp only [evalPrefixSteps] at he
    split at he
    · rename_i hcond
      simp only [beq_iff_eq] at hcond
      rw [evalPrefixVl_eq_ev ha, evalPrefixVl_eq_ev hb] at hcond
      cases hk : g.keepYes with
      | true =>
        rw [hk] at hrest hcond
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
        simp only [htree, hcond, ↓reduceIte]
        exact htreeHasPrefix_eval ver m ρ hrest.2 he
      | false =>
        rw [hk] at hrest hcond
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
        simp only [htree, hcond, Bool.false_eq_true, ↓reduceIte]
        exact htreeHasPrefix_eval ver m ρ hrest.2 he
    · cases he
  | .op _ :: _, .br .., _, _, _, hp, _ | .op _ :: _, .jump .., _, _, _, hp, _ | .op _ :: _, .done .., _, _, _, hp, _ | .op _ :: _, .call .., _, _, _, hp, _ | .op _ :: _, .handover .., _, _, _, hp, _ | .op _ :: _, .miss, _, _, _, hp, _
  | .guard _ :: _, .op .., _, _, _, hp, _ | .guard _ :: _, .jump .., _, _, _, hp, _ | .guard _ :: _, .done .., _, _, _, hp, _ | .guard _ :: _, .call .., _, _, _, hp, _ | .guard _ :: _, .handover .., _, _, _, hp, _ | .guard _ :: _, .miss, _, _, _, hp, _ =>
    by cases hp

/-- **Witness from a full-entry run**: if `gtree` on the selected node returns `some res`, then `PrefixHolds`
    holds on `m`. -/
theorem prefixHolds_of_gtree_some {ver : Version} {m : GuestMem} {ρ : Vals}
    {ps : List PrefixStep} {orig body : GTree} {res : Res}
    (hp : gtreeHasPrefix ρ.size ρ.size ps orig body = true)
    (ht : gtree ver orig ρ m = some res) : PrefixHolds ver m ⟨ρ.size, ps⟩ := by
  have go : ∀ (ps : List PrefixStep) (orig : GTree) (vals : Vals),
      gtreeHasPrefix ρ.size (ρ.size + vals.size) ps orig body = true →
      gtree ver orig (ρ ++ vals) m = some res →
      (evalPrefixSteps ver m ρ.size ps vals).isSome = true := by
    intro ps
    induction ps with
    | nil => intro _ vals _ _; rfl
    | cons step rest ih =>
      intro orig vals hp ht
      cases step with
      | op o =>
        cases orig with
        | op o' k =>
          simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨rfl, ho⟩, hrest⟩ := hp
          rw [gtree, evalPrefixOp_eq_gop ho] at ht
          cases hv : evalPrefixOp ver m vals ρ.size o with
          | none => rw [hv] at ht; simp at ht
          | some v =>
            rw [hv] at ht
            simp only [Option.map_some, Option.bind_some] at ht
            simp only [evalPrefixSteps, hv, Option.bind_some]
            exact ih k (vals.push v) (by simpa [Array.size_push, Nat.add_assoc] using hrest) ht
        | _ => cases hp
      | guard g =>
        cases orig with
        | br w32 c a b y no =>
          simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := hp
          simp only [gtree, ← evalPrefixVl_eq_ev ha, ← evalPrefixVl_eq_ev hb] at ht
          cases hk : g.keepYes with
          | true =>
            rw [hk] at hrest
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨rfl, hrest⟩ := hrest
            cases hc : jccV g.w32 g.cond (evalPrefixVl ρ.size vals g.a) (evalPrefixVl ρ.size vals g.b) with
            | false => rw [hc] at ht; simp [gtree] at ht
            | true =>
              rw [hc] at ht; simp only [↓reduceIte] at ht
              simp only [evalPrefixSteps, hc, hk, beq_self_eq_true, ↓reduceIte]
              exact ih y vals hrest ht
          | false =>
            rw [hk] at hrest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨rfl, hrest⟩ := hrest
            cases hc : jccV g.w32 g.cond (evalPrefixVl ρ.size vals g.a) (evalPrefixVl ρ.size vals g.b) with
            | true => rw [hc] at ht; simp [gtree] at ht
            | false =>
              rw [hc] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
              simp only [evalPrefixSteps, hc, hk, beq_self_eq_true, ↓reduceIte]
              exact ih no vals hrest ht
        | _ => cases hp
  exact go ps orig #[] (by simpa using hp) (by simpa using ht)

/-- **Witness from a full-entry `HGraph` run**: if `htree` on the selected node returns `some res`, then
    `PrefixHolds` holds on `m`. -/
theorem prefixHolds_of_htree_some {ver : Version} {m : GuestMem} {ρ : Vals}
    {ps : List PrefixStep} {orig body : HTree} {res : HRes}
    (hp : htreeHasPrefix ρ.size ρ.size ps orig body = true)
    (ht : htree ver orig ρ m = some res) : PrefixHolds ver m ⟨ρ.size, ps⟩ := by
  have go : ∀ (ps : List PrefixStep) (orig : HTree) (vals : Vals),
      htreeHasPrefix ρ.size (ρ.size + vals.size) ps orig body = true →
      htree ver orig (ρ ++ vals) m = some res →
      (evalPrefixSteps ver m ρ.size ps vals).isSome = true := by
    intro ps
    induction ps with
    | nil => intro _ vals _ _; rfl
    | cons step rest ih =>
      intro orig vals hp ht
      cases step with
      | op o =>
        cases orig with
        | op o' k =>
          simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨rfl, ho⟩, hrest⟩ := hp
          rw [htree, evalPrefixOp_eq_gop ho] at ht
          cases hv : evalPrefixOp ver m vals ρ.size o with
          | none => rw [hv] at ht; simp at ht
          | some v =>
            rw [hv] at ht
            simp only [Option.map_some, Option.bind_some] at ht
            simp only [evalPrefixSteps, hv, Option.bind_some]
            exact ih k (vals.push v) (by simpa [Array.size_push, Nat.add_assoc] using hrest) ht
        | _ => cases hp
      | guard g =>
        cases orig with
        | br w32 c a b y no =>
          simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hp
          obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := hp
          simp only [htree, ← evalPrefixVl_eq_ev ha, ← evalPrefixVl_eq_ev hb] at ht
          cases hk : g.keepYes with
          | true =>
            rw [hk] at hrest
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨rfl, hrest⟩ := hrest
            cases hc : jccV g.w32 g.cond (evalPrefixVl ρ.size vals g.a) (evalPrefixVl ρ.size vals g.b) with
            | false => rw [hc] at ht; simp [htree] at ht
            | true =>
              rw [hc] at ht; simp only [↓reduceIte] at ht
              simp only [evalPrefixSteps, hc, hk, beq_self_eq_true, ↓reduceIte]
              exact ih y vals hrest ht
          | false =>
            rw [hk] at hrest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨rfl, hrest⟩ := hrest
            cases hc : jccV g.w32 g.cond (evalPrefixVl ρ.size vals g.a) (evalPrefixVl ρ.size vals g.b) with
            | true => rw [hc] at ht; simp [htree] at ht
            | false =>
              rw [hc] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
              simp only [evalPrefixSteps, hc, hk, beq_self_eq_true, ↓reduceIte]
              exact ih no vals hrest ht
        | _ => cases hp
  exact go ps orig #[] (by simpa using hp) (by simpa using ht)

/-! ## 6. Equality-guard folding and `gstripCertOk` / `hstripCertOk` soundness -/

private theorem evalPrefixSteps_extends {ver : Version} {m : GuestMem} {n0 : Nat} :
    ∀ {ps : List PrefixStep} {vals valsEnd : Vals},
      evalPrefixSteps ver m n0 ps vals = some valsEnd →
      vals.size ≤ valsEnd.size ∧ ∀ j, j < vals.size → valsEnd.getD j 0 = vals.getD j 0
  | [], vals, valsEnd, h => by
    simp only [evalPrefixSteps, Option.some.injEq] at h; subst h; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | .op o :: rest, vals, valsEnd, h => by
    simp only [evalPrefixSteps, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, hr⟩ := h
    obtain ⟨hsz, hget⟩ := evalPrefixSteps_extends hr
    refine ⟨by simp only [Array.size_push] at hsz; omega, fun j hj => ?_⟩
    rw [hget j (by simp only [Array.size_push]; omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hj, hj]
  | .guard g :: rest, vals, valsEnd, h => by
    simp only [evalPrefixSteps] at h
    split at h
    · exact evalPrefixSteps_extends h
    · cases h

private theorem guardEqBind_sound {g : PrefixGuard} {n0 i : Nat} {c : UInt64} {vals : Vals}
    (hb : guardEqBind g = some (i, c))
    (hj : jccV g.w32 g.cond (evalPrefixVl n0 vals g.a) (evalPrefixVl n0 vals g.b) = g.keepYes) :
    vals.getD (i - n0) 0 = c := by
  rcases g with ⟨w32, cond, a, b, keepYes⟩
  unfold guardEqBind at hb
  dsimp only at hb hj
  cases w32 with
  | true => simp at hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    split at hb
    · rename_i hck
      have heq_ab : evalPrefixVl n0 vals a = evalPrefixVl n0 vals b := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hck
        rcases hck with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc : cond = .eq := by revert h1; cases cond <;> decide
          rw [hc, h2] at hj; simpa [jccV, evalJcc64] using hj
        · have hc : cond = .ne := by revert h1; cases cond <;> decide
          rw [hc, h2] at hj; simpa [jccV, evalJcc64] using hj
      cases a <;> cases b
      · cases hb
      · rename_i k j d
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [evalPrefixVl] at heq_ab
        rw [heq_ab]; exact (UInt64.add_sub_cancel _ _).symm
      · rename_i j d k
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [evalPrefixVl] at heq_ab
        rw [← heq_ab]; exact (UInt64.add_sub_cancel _ _).symm
      · cases hb
    · cases hb

/-- Every guard in `ps` only references variables defined earlier in `ps`. -/
def prefixScoped (n0 : Nat) : Nat → List PrefixStep → Bool
  | _, [] => true
  | n, .op _ :: rest => prefixScoped n0 (n + 1) rest
  | n, .guard g :: rest => g.a.inPrefix n0 n && g.b.inPrefix n0 n && prefixScoped n0 n rest

private theorem gtreeHasPrefix_scoped {n0 : Nat} :
    ∀ {n : Nat} {ps : List PrefixStep} {orig body : GTree},
      gtreeHasPrefix n0 n ps orig body = true → prefixScoped n0 n ps = true
  | _, [], _, _, _ => rfl
  | n, .op o :: rest, .op o' k, body, h => by
    simp only [gtreeHasPrefix, Bool.and_eq_true] at h
    simp only [prefixScoped]
    exact gtreeHasPrefix_scoped h.2
  | n, .guard g :: rest, .br w32 c a b y no, body, h => by
    simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := h
    simp only [prefixScoped, ha, hb, Bool.and_true, Bool.true_and]
    cases hk : g.keepYes with
    | true =>
      rw [hk] at hrest; simp only [↓reduceIte, Bool.and_eq_true] at hrest
      exact gtreeHasPrefix_scoped hrest.2
    | false =>
      rw [hk] at hrest; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
      exact gtreeHasPrefix_scoped hrest.2
  | _, .op _ :: _, .br .., _, h | _, .op _ :: _, .jump .., _, h | _, .op _ :: _, .done .., _, h | _, .op _ :: _, .call .., _, h | _, .op _ :: _, .miss, _, h
  | _, .guard _ :: _, .op .., _, h | _, .guard _ :: _, .jump .., _, h | _, .guard _ :: _, .done .., _, h | _, .guard _ :: _, .call .., _, h | _, .guard _ :: _, .miss, _, h =>
    by cases h

private theorem htreeHasPrefix_scoped {n0 : Nat} :
    ∀ {n : Nat} {ps : List PrefixStep} {orig body : HTree},
      htreeHasPrefix n0 n ps orig body = true → prefixScoped n0 n ps = true
  | _, [], _, _, _ => rfl
  | n, .op o :: rest, .op o' k, body, h => by
    simp only [htreeHasPrefix, Bool.and_eq_true] at h
    simp only [prefixScoped]
    exact htreeHasPrefix_scoped h.2
  | n, .guard g :: rest, .br w32 c a b y no, body, h => by
    simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ha⟩, hb⟩, hrest⟩ := h
    simp only [prefixScoped, ha, hb, Bool.and_true, Bool.true_and]
    cases hk : g.keepYes with
    | true =>
      rw [hk] at hrest; simp only [↓reduceIte, Bool.and_eq_true] at hrest
      exact htreeHasPrefix_scoped hrest.2
    | false =>
      rw [hk] at hrest; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
      exact htreeHasPrefix_scoped hrest.2
  | _, .op _ :: _, .br .., _, h | _, .op _ :: _, .jump .., _, h | _, .op _ :: _, .done .., _, h | _, .op _ :: _, .call .., _, h | _, .op _ :: _, .handover .., _, h | _, .op _ :: _, .miss, _, h
  | _, .guard _ :: _, .op .., _, h | _, .guard _ :: _, .jump .., _, h | _, .guard _ :: _, .done .., _, h | _, .guard _ :: _, .call .., _, h | _, .guard _ :: _, .handover .., _, h | _, .guard _ :: _, .miss, _, h =>
    by cases h

private theorem guardEqBind_inPrefix {g : PrefixGuard} {n0 n i : Nat} {c : UInt64}
    (hb : guardEqBind g = some (i, c)) (ha : g.a.inPrefix n0 n = true) (hb' : g.b.inPrefix n0 n = true) :
    n0 ≤ i ∧ i < n := by
  rcases g with ⟨w32, cond, a, b, keepYes⟩
  unfold guardEqBind at hb
  dsimp only at hb ha hb'
  split at hb
  · cases hb
  · split at hb
    · cases a <;> cases b
      · cases hb
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simpa [Vl.inPrefix] using hb'
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simpa [Vl.inPrefix] using ha
      · cases hb
    · cases hb

private theorem guard_mem_evalPrefixSteps {ver : Version} {m : GuestMem} {n0 i : Nat} {c : UInt64} :
    ∀ {ps : List PrefixStep} {vals valsEnd : Vals},
      prefixScoped n0 (n0 + vals.size) ps = true →
      evalPrefixSteps ver m n0 ps vals = some valsEnd →
      (∃ g, PrefixStep.guard g ∈ ps ∧ guardEqBind g = some (i, c)) →
      valsEnd.getD (i - n0) 0 = c := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ ⟨_, hm, _⟩; cases hm
  | cons step rest ih =>
    intro vals valsEnd hsc he ⟨g, hmem, hb⟩
    cases step with
    | op o =>
      simp only [prefixScoped] at hsc
      simp only [evalPrefixSteps, Option.bind_eq_some_iff] at he
      obtain ⟨v, _, hrest⟩ := he
      rcases List.mem_cons.mp hmem with hm | hm
      · cases hm
      · exact ih (by simpa [Array.size_push, Nat.add_assoc] using hsc) hrest ⟨g, hm, hb⟩
    | guard g0 =>
      simp only [prefixScoped, Bool.and_eq_true] at hsc
      obtain ⟨⟨ha, hb0⟩, hsc'⟩ := hsc
      simp only [evalPrefixSteps] at he
      split at he
      · rename_i hcond
        rcases List.mem_cons.mp hmem with hm | hm
        · cases hm
          have hval := guardEqBind_sound hb (beq_iff_eq.mp hcond)
          have hin := guardEqBind_inPrefix hb ha hb0
          have hext := (evalPrefixSteps_extends he).2 (i - n0) (by omega)
          exact hext.trans hval
        · exact ih hsc' he ⟨g, hm, hb⟩
      · cases he

private theorem eqsJustified_val {ver : Version} {m : GuestMem} {n0 : Nat} {ps : List PrefixStep}
    {eqs : Array (Option UInt64)} {valsEnd : Vals}
    (hsc : prefixScoped n0 n0 ps = true) (heq : eqsJustified n0 ps eqs = true)
    (he : evalPrefixSteps ver m n0 ps #[] = some valsEnd) {i : Nat} {c : UInt64}
    (hi : eqs.getD i none = some c) :
    n0 ≤ i ∧ valsEnd.getD (i - n0) 0 = c := by
  have hlt : i < eqs.size := by
    by_cases h : i < eqs.size
    · exact h
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : eqs.size ≤ i)] at hi
  unfold eqsJustified at heq
  rw [List.all_eq_true] at heq
  have h1 := heq i (List.mem_range.mpr hlt)
  have hget : eqs[i]! = some c := by
    rw [getElem!_pos eqs i hlt]
    simpa [Array.getD_eq_getD_getElem?, hlt] using hi
  rw [hget] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨hge, s, hs, hgb⟩ := h1
  cases s with
  | op _ => cases hgb
  | guard g =>
    exact ⟨hge, guard_mem_evalPrefixSteps (by simpa using hsc) he ⟨g, hs, beq_iff_eq.mp hgb⟩⟩

private theorem gstripWalk_sound (ver : Version) (m : GuestMem) (ρ : Vals) {eqs : Array (Option UInt64)} {body : GTree} {valsEnd : Vals}
    (heqVal : ∀ i c, eqs.getD i none = some c → n0 ≤ i ∧ valsEnd.getD (i - n0) 0 = c) (hn0 : ρ.size = n0) :
    ∀ {ps : List PrefixStep} {live : Nat → Bool} {env : Array Vl} {vals ρ' : Vals} {st : GTree},
      gstripWalk eqs body live env ρ'.size ps st = true →
      EnvRel live env (ρ ++ vals) ρ' →
      evalPrefixSteps ver m n0 ps vals = some valsEnd →
      (∀ (orig : GTree), gtreeHasPrefix n0 (n0 + vals.size) ps orig body = true →
        match gtree ver body (ρ ++ valsEnd) m, gtree ver st ρ' m with
        | none, none => True
        | some (.jump j args₁ m₁), some (.jump j' args₂ m₂) => j = j' ∧ args₁ = args₂ ∧ m₁ = m₂
        | some (.done r₁ u₁ m₁), some (.done r₂ u₂ m₂) => r₁ = r₂ ∧ u₁ = u₂ ∧ m₁ = m₂
        | some (.call h₁ rs₁ u₁ j₁ args₁ ρ₁ m₁), some (.call h₂ rs₂ u₂ j₂ args₂ ρ₂ m₂) =>
          h₁ = h₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ j₁ = j₂ ∧ m₁ = m₂ ∧
          ∀ r0 cu, args₂.map (·.ev ((ρ₂.push r0).push cu)) = args₁.map (·.ev ((ρ₁.push r0).push cu))
        | _, _ => False) := by
  intro ps
  induction ps with
  | nil =>
    intro live env vals ρ' st hw hR he orig _
    simp only [evalPrefixSteps, Option.some.injEq] at he
    subst he
    simp only [gstripWalk] at hw
    exact gtreeMatchesSubst_sound ver hw hR
  | cons step rest ih =>
    intro live env vals ρ' st hw hR he orig hpref
    cases step with
    | guard g =>
      cases orig with
      | br w32 c a b y no =>
        simp only [gstripWalk] at hw
        simp only [evalPrefixSteps] at he
        split at he
        · simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hpref
          obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, _⟩, _⟩, hrest⟩ := hpref
          cases hk : g.keepYes with
          | true =>
            rw [hk] at hrest; simp only [↓reduceIte, Bool.and_eq_true] at hrest
            exact ih hw hR he y hrest.2
          | false =>
            rw [hk] at hrest; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
            exact ih hw hR he no hrest.2
        · cases he
      | _ => cases hpref
    | op o =>
      cases orig with
      | op o0 k =>
        simp only [gtreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hpref
        obtain ⟨⟨rfl, ho⟩, hrestP⟩ := hpref
        simp only [evalPrefixSteps, Option.bind_eq_some_iff] at he
        obtain ⟨v, hv, hrestE⟩ := he
        have hext := (evalPrefixSteps_extends hrestE).2 vals.size (by simp)
        have hv_eq : valsEnd.getD vals.size 0 = v := by
          rw [hext]; simp [Array.getD_eq_getD_getElem?]
        have hidx : env.size = n0 + vals.size := by rw [hR.1, Array.size_append, hn0]
        have hpush : (ρ ++ vals).push v = ρ ++ vals.push v := by simp [Array.push_append]
        simp only [gstripWalk] at hw
        cases heq : eqs.getD env.size none with
        | some c =>
          rw [heq] at hw
          obtain ⟨hge, hc_end⟩ := heqVal env.size c heq
          have hv_c : v = c := by rw [← hv_eq, ← hc_end, hidx]; congr 1; omega
          subst hv_c
          have hR' := envRel_push_const v hR
          rw [hpush] at hR'
          exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
        | none =>
          rw [heq] at hw
          cases st with
          | op o' k' =>
            dsimp only at hw
            split at hw
            · rename_i hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
              obtain ⟨holive, rfl⟩ := hmatch
              have hop_eq : gop ver ρ' m (substGOp env o.toGOp) = some (ρ'.push v, m) := by
                have hgop := evalPrefixOp_eq_gop (ver := ver) (m := m) (ρ := ρ) (vals := vals) (by rw [hn0]; exact ho)
                rw [hn0, hv, Option.map_some, ← hpush] at hgop
                cases o with
                | load w addr =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
                | alu w32 imm op a b =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
                | endian e a =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
              simp only [gtree, hop_eq, Option.bind_some]
              have hR' := envRel_push_val v hR
              rw [hpush] at hR'
              exact ih (by simpa [Array.size_push] using hw) hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
            · have hR' := envRel_push_dead v hR
              rw [hpush] at hR'
              exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
          | _ =>
            have hR' := envRel_push_dead v hR
            rw [hpush] at hR'
            exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
      | _ => cases hpref

private theorem hstripWalk_sound (ver : Version) (m : GuestMem) (ρ : Vals) {eqs : Array (Option UInt64)} {body : HTree} {valsEnd : Vals}
    (heqVal : ∀ i c, eqs.getD i none = some c → n0 ≤ i ∧ valsEnd.getD (i - n0) 0 = c) (hn0 : ρ.size = n0) :
    ∀ {ps : List PrefixStep} {live : Nat → Bool} {env : Array Vl} {vals ρ' : Vals} {st : HTree},
      hstripWalk eqs body live env ρ'.size ps st = true →
      EnvRel live env (ρ ++ vals) ρ' →
      evalPrefixSteps ver m n0 ps vals = some valsEnd →
      (∀ (orig : HTree), htreeHasPrefix n0 (n0 + vals.size) ps orig body = true →
        match htree ver body (ρ ++ valsEnd) m, htree ver st ρ' m with
        | none, none => True
        | some (.jump j args₁ m₁), some (.jump j' args₂ m₂) => j = j' ∧ args₁ = args₂ ∧ m₁ = m₂
        | some (.done r₁ u₁ m₁), some (.done r₂ u₂ m₂) => r₁ = r₂ ∧ u₁ = u₂ ∧ m₁ = m₂
        | some (.handover pc₁ rs₁ u₁ m₁), some (.handover pc₂ rs₂ u₂ m₂) =>
          pc₁ = pc₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ m₁ = m₂
        | some (.call h₁ rs₁ u₁ j₁ args₁ ρ₁ m₁), some (.call h₂ rs₂ u₂ j₂ args₂ ρ₂ m₂) =>
          h₁ = h₂ ∧ rs₁ = rs₂ ∧ u₁ = u₂ ∧ j₁ = j₂ ∧ m₁ = m₂ ∧
          ∀ r0 cu, args₂.map (·.ev ((ρ₂.push r0).push cu)) = args₁.map (·.ev ((ρ₁.push r0).push cu))
        | _, _ => False) := by
  intro ps
  induction ps with
  | nil =>
    intro live env vals ρ' st hw hR he orig _
    simp only [evalPrefixSteps, Option.some.injEq] at he
    subst he
    simp only [hstripWalk] at hw
    exact htreeMatchesSubst_sound ver hw hR
  | cons step rest ih =>
    intro live env vals ρ' st hw hR he orig hpref
    cases step with
    | guard g =>
      cases orig with
      | br w32 c a b y no =>
        simp only [hstripWalk] at hw
        simp only [evalPrefixSteps] at he
        split at he
        · simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hpref
          obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, _⟩, _⟩, hrest⟩ := hpref
          cases hk : g.keepYes with
          | true =>
            rw [hk] at hrest; simp only [↓reduceIte, Bool.and_eq_true] at hrest
            exact ih hw hR he y hrest.2
          | false =>
            rw [hk] at hrest; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
            exact ih hw hR he no hrest.2
        · cases he
      | _ => cases hpref
    | op o =>
      cases orig with
      | op o0 k =>
        simp only [htreeHasPrefix, Bool.and_eq_true, decide_eq_true_eq] at hpref
        obtain ⟨⟨rfl, ho⟩, hrestP⟩ := hpref
        simp only [evalPrefixSteps, Option.bind_eq_some_iff] at he
        obtain ⟨v, hv, hrestE⟩ := he
        have hext := (evalPrefixSteps_extends hrestE).2 vals.size (by simp)
        have hv_eq : valsEnd.getD vals.size 0 = v := by
          rw [hext]; simp [Array.getD_eq_getD_getElem?]
        have hidx : env.size = n0 + vals.size := by rw [hR.1, Array.size_append, hn0]
        have hpush : (ρ ++ vals).push v = ρ ++ vals.push v := by simp [Array.push_append]
        simp only [hstripWalk] at hw
        cases heq : eqs.getD env.size none with
        | some c =>
          rw [heq] at hw
          obtain ⟨hge, hc_end⟩ := heqVal env.size c heq
          have hv_c : v = c := by rw [← hv_eq, ← hc_end, hidx]; congr 1; omega
          subst hv_c
          have hR' := envRel_push_const v hR
          rw [hpush] at hR'
          exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
        | none =>
          rw [heq] at hw
          cases st with
          | op o' k' =>
            dsimp only at hw
            split at hw
            · rename_i hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
              obtain ⟨holive, rfl⟩ := hmatch
              have hop_eq : gop ver ρ' m (substGOp env o.toGOp) = some (ρ'.push v, m) := by
                have hgop := evalPrefixOp_eq_gop (ver := ver) (m := m) (ρ := ρ) (vals := vals) (by rw [hn0]; exact ho)
                rw [hn0, hv, Option.map_some, ← hpush] at hgop
                cases o with
                | load w addr =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
                | alu w32 imm op a b =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
                | endian e a =>
                  obtain ⟨ov, e1, e2⟩ := substGOp_eval (ver := ver) (m := m) hR holive
                  rw [hgop] at e2
                  cases ov with
                  | none => simp at e2
                  | some v' =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                    have hv' : v' = v := by
                      have := congrArg (fun a : Vals => a.getD (ρ ++ vals).size 0) e2.1
                      simpa [Array.getD_eq_getD_getElem?] using this.symm
                    rw [e1, hv']; rfl
              simp only [htree, hop_eq, Option.bind_some]
              have hR' := envRel_push_val v hR
              rw [hpush] at hR'
              exact ih (by simpa [Array.size_push] using hw) hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
            · have hR' := envRel_push_dead v hR
              rw [hpush] at hR'
              exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
          | _ =>
            have hR' := envRel_push_dead v hR
            rw [hpush] at hR'
            exact ih hw hR' hrestE k (by simpa [Array.size_push, Nat.add_assoc] using hrestP)
      | _ => cases hpref

private theorem envRel_init (ρ : Vals) :
    EnvRel (fun i => decide (i < ρ.size)) ((Array.range ρ.size).map (Vl.v · 0)) ρ ρ := by
  refine ⟨by simp, fun i hi _ => ?_⟩
  have hget : ((Array.range ρ.size).map (Vl.v · 0)).getD i (.v i 0) = .v i 0 := by
    simp [Array.getD_eq_getD_getElem?, hi]
  rw [hget]
  exact ⟨by simp [Vl.ok, hi], by simp [Vl.ev]⟩

/-! ## 7. Graph-level & `HGraph`-level equivalence (`grun` & `hrun`) -/


private theorem GTree.dispatch_sound {t : GTree} {d a : Nat}
    (hd : t.dispatch = some (d, a)) (ver : Version) (ρ : Vals) (m : GuestMem) :
    gtree ver t ρ m = none ∨ ∃ vs : Vals, vs.size = a ∧ gtree ver t ρ m = some (.jump d vs m) := by
  induction t with
  | jump j args =>
    simp only [GTree.dispatch, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact .inr ⟨_, Array.size_map, rfl⟩
  | br w c x y l r ihl ihr =>
    simp only [gtree]
    by_cases hl : l = .miss
    · subst l
      rw [GTree.dispatch] at hd
      split
      · exact .inl rfl
      · exact ihr hd
    by_cases hr : r = .miss
    · subst r
      rw [GTree.dispatch] at hd <;> try exact hl
      split
      · exact ihl hd
      · exact .inl rfl
    · unfold GTree.dispatch at hd
      split at hd <;> grind
  | _ => cases hd

private theorem gtree_away {ver : Version} {d : Nat} :
    ∀ {t : GTree} {ρ : Vals} {m : GuestMem} {res : Res},
      t.awayFrom d = true → gtree ver t ρ m = some res →
      match res with
      | .jump j _ _ => away d j = true
      | .call _ _ _ j _ _ _ => away d j = true
      | .done .. => True
  | .op o k, ρ, m, res, hnz, ht => by
    simp only [GTree.awayFrom] at hnz
    simp only [gtree, Option.bind_eq_some_iff] at ht
    obtain ⟨q, _, hk⟩ := ht
    exact gtree_away hnz hk
  | .br w32 c a b y n, ρ, m, res, hnz, ht => by
    simp only [GTree.awayFrom, Bool.and_eq_true] at hnz
    simp only [gtree] at ht
    split at ht
    · exact gtree_away hnz.1 ht
    · exact gtree_away hnz.2 ht
  | .jump j args, ρ, m, res, hnz, ht => by
    simp only [GTree.awayFrom] at hnz
    simp only [gtree, Option.some.injEq] at ht; subst ht; exact hnz
  | .call h regs u j args, ρ, m, res, hnz, ht => by
    simp only [GTree.awayFrom] at hnz
    simp only [gtree, Option.some.injEq] at ht; subst ht; exact hnz
  | .done r u, ρ, m, res, _, ht => by
    simp only [gtree, Option.some.injEq] at ht; subst ht; trivial
  | .miss, _, _, _, _, ht => by simp [gtree] at ht

private theorem Graph.away_get {G : Graph} {d i : Nat} (h : G.singleEntry d = true)
    (hi : i ≠ 0 ∨ d = 0) : (G.nodes.getD i .miss).awayFrom d = true := by
  by_cases hl : i < G.nodes.size
  · have e := List.all_eq_true.mp h i (List.mem_range.mpr hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
    exact e.resolve_left fun ⟨e, h⟩ => h (hi.resolve_left (fun ne => ne e))
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hl), GTree.awayFrom]

private theorem gseg_away {ver : Version} {G : Graph} {r : StrippedEntry}
    (hs : G.singleEntry r.index = true) :
    ∀ (f i : Nat) (ρ : Vals) (m : GuestMem), away r.index i = true →
      gseg ver (G.withEntry r) f i ρ m = gseg ver G f i ρ m ∧
      ∀ h regs u j args vs m', gseg ver G f i ρ m = some (.call h regs u j args vs m') → away r.index j = true
  | 0, _, _, _, _ => ⟨rfl, by intros; contradiction⟩
  | f + 1, i, ρ, m, hi => by
    simp only [away, Bool.and_eq_true, bne_iff_ne] at hi
    have hnd : (G.withEntry r).nodes.getD i .miss = G.nodes.getD i .miss := by
      simp [Graph.withEntry, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hi.2.symm]
    unfold gseg
    rw [hnd]
    cases ht : gtree ver (G.nodes.getD i .miss) ρ m with
    | none => exact ⟨rfl, by intros; contradiction⟩
    | some res =>
      have ha := gtree_away (Graph.away_get hs (.inl hi.1)) ht
      cases res with
      | jump j vs m' => exact gseg_away hs f j vs m' ha
      | call _ _ _ _ _ _ _ =>
        refine ⟨rfl, fun _ _ _ _ _ _ _ he => ?_⟩
        cases he
        exact ha
      | _ => exact ⟨rfl, fun _ _ _ _ _ _ _ e => by cases e⟩

private theorem grun_away {ver : Version} {sys : SyscallHandler} {G : Graph} {r : StrippedEntry}
    (hs : G.singleEntry r.index = true) :
    ∀ (f n j : Nat) (ρ : Vals) (m : GuestMem) (rd rp : ByteArray), away r.index j = true →
      grun ver sys (G.withEntry r) f n j ρ m rd rp = grun ver sys G f n j ρ m rd rp
  | _, 0, _, _, _, _, _, _ => rfl
  | f, n + 1, j, ρ, m, rd, rp, hj => by
    unfold grun
    obtain ⟨e, ec⟩ := gseg_away (ver := ver) (r := r) hs f j ρ m hj
    rw [e]
    cases ht : gseg ver G f j ρ m with
    | none => rfl
    | some res =>
      cases res with
      | call _ _ _ _ _ _ _ =>
        dsimp only
        split
        · split
          · exact grun_away hs f n _ _ _ _ _ (ec _ _ _ _ _ _ _ ht)
          · rfl
        · rfl
      | _ => rfl

/-- The stub consumes exactly one node on both paths. A failed bound or
    exhausted fuel is represented by a zero-fuel segment on both sides. -/
private theorem gseg_dispatch {G : Graph} {r : StrippedEntry} (ver : Version) (f : Nat) (ρ : Vals) (m : GuestMem)
    (hd : (r.index = 0 ∧ ρ.size = r.prefix_.n0) ∨
      (r.index ≠ 0 ∧ (G.nodes.getD 0 .miss).dispatch = some (r.index, r.prefix_.n0))) :
    ∃ (k : Nat) (vs : Vals), vs.size = r.prefix_.n0 ∧
      gseg ver G f 0 ρ m = gseg ver G k r.index vs m ∧
      gseg ver (G.withEntry r) f 0 ρ m = gseg ver (G.withEntry r) k r.index vs m := by
  rcases hd with ⟨hz, ha⟩ | ⟨hz, hd⟩
  · exact ⟨f, ρ, ha, by rw [hz], by rw [hz]⟩
  have hnd : (G.withEntry r).nodes.getD 0 .miss = G.nodes.getD 0 .miss := by
    simp [Graph.withEntry, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hz]
  cases f with
  | zero => exact ⟨0, Array.replicate _ 0, Array.size_replicate, rfl, rfl⟩
  | succ f =>
    rcases GTree.dispatch_sound hd ver ρ m with he | ⟨vs, ha, he⟩
    · exact ⟨0, Array.replicate _ 0, Array.size_replicate, by simp only [gseg, he], by simp only [gseg, hnd, he]⟩
    · exact ⟨f, vs, ha, by simp only [gseg, he], by simp only [gseg, hnd, he]⟩

/-- Full entry success certifies the prefix on the original memory, including
    when the selected node is behind the initial edge. -/
theorem prefixHolds_of_grun {G : Graph} {r : StrippedEntry} {ver : Version} {sys : SyscallHandler}
    {f n : Nat} {ρ : Vals} {m : GuestMem} {rd rp : ByteArray} {out : Outcome}
    (hc : stripEntryGuards ρ.size G = some r)
    (h : grun ver sys G f n 0 ρ m rd rp = some out) : PrefixHolds ver m r.prefix_ := by
  obtain ⟨_, _, hd, _, hcert⟩ := stripEntryGuards_cert hc
  obtain ⟨k, vs, ha, he, _⟩ := gseg_dispatch ver f ρ m hd
  cases n with
  | zero => cases h
  | succ n =>
    unfold grun at h
    rw [he] at h
    cases k with
    | zero => cases h
    | succ k =>
      unfold gseg at h
      cases ht : gtree ver (G.nodes.getD r.index .miss) vs m with
      | none => rw [ht] at h; cases h
      | some res =>
        simp only [gstripCertOk, Bool.and_eq_true] at hcert
        have e := prefixHolds_of_gtree_some (ps := r.prefix_.steps) (body := r.body)
          (by rw [ha]; exact hcert.1.1) ht
        rw [ha] at e
        exact e

/-- A stamp hit changes neither the result nor the fuel budget. -/
theorem stripGraph_grun_eq {ver : Version} {sys : SyscallHandler} {G : Graph}
    {r : StrippedEntry} {f n : Nat} {ρ : Vals} {m : GuestMem} {rd rp : ByteArray}
    (hc : stripEntryGuards ρ.size G = some r) (hp : PrefixHolds ver m r.prefix_) :
    grun ver sys (G.withEntry r) f n 0 ρ m rd rp = grun ver sys G f n 0 ρ m rd rp := by
  obtain ⟨hpos, hnz, hd, _, hcert⟩ := stripEntryGuards_cert hc
  obtain ⟨k, vs, ha, he, he'⟩ := gseg_dispatch ver f ρ m hd
  cases n with
  | zero => rfl
  | succ n =>
    unfold grun
    rw [he, he']
    cases k with
    | zero => rfl
    | succ k =>
      let ps := r.prefix_.steps
      let eqs := r.eqs
      let body := r.body
      let stripped := r.stripped
      have hpf : PrefixHolds ver m ⟨vs.size, ps⟩ := by rw [ha]; exact hp
      rw [← ha] at hcert
      simp only [gstripCertOk, Bool.and_eq_true] at hcert
      obtain ⟨⟨hpref, heqj⟩, hwalk⟩ := hcert
      obtain ⟨valsEnd, hvals⟩ := Option.isSome_iff_exists.mp hpf
      have hsc := gtreeHasPrefix_scoped hpref
      have heqVal : ∀ i c, eqs.getD i none = some c → vs.size ≤ i ∧ valsEnd.getD (i - vs.size) 0 = c :=
        fun i c hi => eqsJustified_val hsc heqj hvals hi
      have hpref0 : gtreeHasPrefix vs.size (vs.size + (#[] : Vals).size) ps (G.nodes.getD r.index .miss) body = true := by
        simpa only [Array.size_empty, Nat.add_zero] using hpref
      have hrel := gstripWalk_sound ver m vs heqVal rfl (vals := #[]) hwalk (by simpa using envRel_init vs) hvals (G.nodes.getD r.index .miss) hpref0
      have hev0 := gtreeHasPrefix_eval ver m vs (vals := #[]) hpref0 hvals
      simp only [Array.append_empty] at hev0
      rw [← hev0] at hrel
      have hnode : (G.withEntry r).nodes.getD r.index .miss = stripped := by
        simp [Graph.withEntry, Array.getD_eq_getD_getElem?, hpos, stripped]
      have hnz0 := Graph.away_get (i := r.index) hnz (Classical.em _ |>.symm)
      unfold gseg
      rw [hnode]
      cases ht1 : gtree ver (G.nodes.getD r.index .miss) vs m with
      | none =>
        rw [ht1] at hrel
        cases ht2 : gtree ver stripped vs m with
        | none => rfl
        | some _ => rw [ht2] at hrel; exact hrel.elim
      | some res1 =>
        rw [ht1] at hrel
        cases ht2 : gtree ver stripped vs m with
        | none => rw [ht2] at hrel; cases res1 <;> exact hrel.elim
        | some res2 =>
          rw [ht2] at hrel
          have hres_nz := gtree_away hnz0 ht1
          cases res1 <;> cases res2
          all_goals first | exact hrel.elim | skip
          · obtain ⟨rfl, rfl, rfl⟩ := hrel
            dsimp only
            obtain ⟨es, ec⟩ := gseg_away (ver := ver) (r := r) hnz k _ _ _ hres_nz
            rw [es]
            cases hs : gseg ver G k _ _ _ with
            | none => rfl
            | some r =>
              cases r with
              | jump _ _ _ => rfl
              | done _ _ _ => rfl
              | call h regs u j' args ρ' m' =>
                have hj' := ec _ _ _ _ _ _ _ hs
                dsimp only
                split
                · split
                  · exact grun_away hnz f n j' _ _ _ _ hj'
                  · rfl
                · rfl
          · obtain ⟨rfl, rfl, rfl⟩ := hrel; rfl
          · obtain ⟨rfl, rfl, rfl, rfl, rfl, hargs⟩ := hrel
            dsimp only
            split
            · split
              · rw [hargs]
                exact grun_away hnz f n _ _ _ _ _ hres_nz
              · rfl
            · rfl

private theorem HTree.dispatch_sound {t : HTree} {d a : Nat}
    (hd : t.dispatch = some (d, a)) (ver : Version) (ρ : Vals) (m : GuestMem) :
    htree ver t ρ m = none ∨ ∃ vs : Vals, vs.size = a ∧ htree ver t ρ m = some (.jump d vs m) := by
  cases t with
  | jump j args =>
    simp only [HTree.dispatch, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact .inr ⟨_, Array.size_map, rfl⟩
  | _ => cases hd

private theorem htree_away {ver : Version} {d : Nat} :
    ∀ {t : HTree} {ρ : Vals} {m : GuestMem} {res : HRes},
      t.awayFrom d = true → htree ver t ρ m = some res →
      match res with
      | .jump j _ _ => away d j = true
      | .call _ _ _ j _ _ _ => away d j = true
      | .done .. | .handover .. => True
  | .op o k, ρ, m, res, hnz, ht => by
    simp only [HTree.awayFrom] at hnz
    simp only [htree, Option.bind_eq_some_iff] at ht
    obtain ⟨q, _, hk⟩ := ht
    exact htree_away hnz hk
  | .br w32 c a b y n, ρ, m, res, hnz, ht => by
    simp only [HTree.awayFrom, Bool.and_eq_true] at hnz
    simp only [htree] at ht
    split at ht
    · exact htree_away hnz.1 ht
    · exact htree_away hnz.2 ht
  | .jump j args, ρ, m, res, hnz, ht => by
    simp only [HTree.awayFrom] at hnz
    simp only [htree, Option.some.injEq] at ht; subst ht; exact hnz
  | .call h regs u j args, ρ, m, res, hnz, ht => by
    simp only [HTree.awayFrom] at hnz
    simp only [htree, Option.some.injEq] at ht; subst ht; exact hnz
  | .done r u, ρ, m, res, _, ht => by
    simp only [htree, Option.some.injEq] at ht; subst ht; trivial
  | .handover .., ρ, m, res, _, ht => by
    simp only [htree, Option.some.injEq] at ht; subst ht; trivial
  | .miss, _, _, _, _, ht => by simp [htree] at ht

private theorem HGraph.away_get {G : HGraph} {d i : Nat} (h : G.singleEntry d = true)
    (hi : i ≠ 0 ∨ d = 0) : (G.nodes.getD i .miss).awayFrom d = true := by
  by_cases hl : i < G.nodes.size
  · have e := List.all_eq_true.mp h i (List.mem_range.mpr hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
    exact e.resolve_left fun ⟨e, h⟩ => h (hi.resolve_left (fun ne => ne e))
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hl), HTree.awayFrom]

private theorem hseg_away {ver : Version} {G : HGraph} {r : StrippedHEntry}
    (hs : G.singleEntry r.index = true) :
    ∀ (f i : Nat) (ρ : Vals) (m : GuestMem), away r.index i = true →
      hseg ver (G.withEntry r) f i ρ m = hseg ver G f i ρ m ∧
      ∀ h regs u j args vs m', hseg ver G f i ρ m = some (.call h regs u j args vs m') → away r.index j = true
  | 0, _, _, _, _ => ⟨rfl, by intros; contradiction⟩
  | f + 1, i, ρ, m, hi => by
    simp only [away, Bool.and_eq_true, bne_iff_ne] at hi
    have hnd : (G.withEntry r).nodes.getD i .miss = G.nodes.getD i .miss := by
      simp [HGraph.withEntry, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hi.2.symm]
    unfold hseg
    rw [hnd]
    cases ht : htree ver (G.nodes.getD i .miss) ρ m with
    | none => exact ⟨rfl, by intros; contradiction⟩
    | some res =>
      have ha := htree_away (HGraph.away_get hs (.inl hi.1)) ht
      cases res with
      | jump j vs m' => exact hseg_away hs f j vs m' ha
      | call _ _ _ _ _ _ _ =>
        refine ⟨rfl, fun _ _ _ _ _ _ _ he => ?_⟩
        cases he
        exact ha
      | _ => exact ⟨rfl, fun _ _ _ _ _ _ _ e => by cases e⟩

private theorem hrun_away {ver : Version} {sys : SyscallHandler} {G : HGraph} {r : StrippedHEntry}
    (hs : G.singleEntry r.index = true) :
    ∀ (f n j : Nat) (ρ : Vals) (m : GuestMem) (rd rp : ByteArray), away r.index j = true →
      hrun ver sys (G.withEntry r) f n j ρ m rd rp = hrun ver sys G f n j ρ m rd rp
  | _, 0, _, _, _, _, _, _ => rfl
  | f, n + 1, j, ρ, m, rd, rp, hj => by
    unfold hrun
    obtain ⟨e, ec⟩ := hseg_away (ver := ver) (r := r) hs f j ρ m hj
    rw [e]
    cases ht : hseg ver G f j ρ m with
    | none => rfl
    | some res =>
      cases res with
      | call _ _ _ _ _ _ _ =>
        dsimp only
        split
        · split
          · exact hrun_away hs f n _ _ _ _ _ (ec _ _ _ _ _ _ _ ht)
          · rfl
        · rfl
      | _ => rfl

/-- The stub consumes exactly one node on both paths. A failed bound or
    exhausted fuel is represented by a zero-fuel segment on both sides. -/
private theorem hseg_dispatch {G : HGraph} {r : StrippedHEntry} (ver : Version) (f : Nat) (ρ : Vals) (m : GuestMem)
    (hd : (r.index = 0 ∧ ρ.size = r.prefix_.n0) ∨
      (r.index ≠ 0 ∧ (G.nodes.getD 0 .miss).dispatch = some (r.index, r.prefix_.n0))) :
    ∃ (k : Nat) (vs : Vals), vs.size = r.prefix_.n0 ∧
      hseg ver G f 0 ρ m = hseg ver G k r.index vs m ∧
      hseg ver (G.withEntry r) f 0 ρ m = hseg ver (G.withEntry r) k r.index vs m := by
  rcases hd with ⟨hz, ha⟩ | ⟨hz, hd⟩
  · exact ⟨f, ρ, ha, by rw [hz], by rw [hz]⟩
  have hnd : (G.withEntry r).nodes.getD 0 .miss = G.nodes.getD 0 .miss := by
    simp [HGraph.withEntry, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hz]
  cases f with
  | zero => exact ⟨0, Array.replicate _ 0, Array.size_replicate, rfl, rfl⟩
  | succ f =>
    rcases HTree.dispatch_sound hd ver ρ m with he | ⟨vs, ha, he⟩
    · exact ⟨0, Array.replicate _ 0, Array.size_replicate, by simp only [hseg, he], by simp only [hseg, hnd, he]⟩
    · exact ⟨f, vs, ha, by simp only [hseg, he], by simp only [hseg, hnd, he]⟩

/-- Full entry success certifies the prefix on the original memory, including
    when the selected node is behind the initial edge. -/
theorem prefixHolds_of_hrun {G : HGraph} {r : StrippedHEntry} {ver : Version} {sys : SyscallHandler}
    {f n : Nat} {ρ : Vals} {m : GuestMem} {rd rp : ByteArray} {out : HOutcome}
    (hc : stripHEntryGuards ρ.size G = some r)
    (h : hrun ver sys G f n 0 ρ m rd rp = some out) : PrefixHolds ver m r.prefix_ := by
  obtain ⟨_, _, hd, _, hcert⟩ := stripHEntryGuards_cert hc
  obtain ⟨k, vs, ha, he, _⟩ := hseg_dispatch ver f ρ m hd
  cases n with
  | zero => cases h
  | succ n =>
    unfold hrun at h
    rw [he] at h
    cases k with
    | zero => cases h
    | succ k =>
      unfold hseg at h
      cases ht : htree ver (G.nodes.getD r.index .miss) vs m with
      | none => rw [ht] at h; cases h
      | some res =>
        simp only [hstripCertOk, Bool.and_eq_true] at hcert
        have e := prefixHolds_of_htree_some (ps := r.prefix_.steps) (body := r.body)
          (by rw [ha]; exact hcert.1.1) ht
        rw [ha] at e
        exact e

/-- A stamp hit changes neither the result nor the fuel budget. -/
theorem stripHGraph_hrun_eq {ver : Version} {sys : SyscallHandler} {G : HGraph}
    {r : StrippedHEntry} {f n : Nat} {ρ : Vals} {m : GuestMem} {rd rp : ByteArray}
    (hc : stripHEntryGuards ρ.size G = some r) (hp : PrefixHolds ver m r.prefix_) :
    hrun ver sys (G.withEntry r) f n 0 ρ m rd rp = hrun ver sys G f n 0 ρ m rd rp := by
  obtain ⟨hpos, hnz, hd, _, hcert⟩ := stripHEntryGuards_cert hc
  obtain ⟨k, vs, ha, he, he'⟩ := hseg_dispatch ver f ρ m hd
  cases n with
  | zero => rfl
  | succ n =>
    unfold hrun
    rw [he, he']
    cases k with
    | zero => rfl
    | succ k =>
      let ps := r.prefix_.steps
      let eqs := r.eqs
      let body := r.body
      let stripped := r.stripped
      have hpf : PrefixHolds ver m ⟨vs.size, ps⟩ := by rw [ha]; exact hp
      rw [← ha] at hcert
      simp only [hstripCertOk, Bool.and_eq_true] at hcert
      obtain ⟨⟨hpref, heqj⟩, hwalk⟩ := hcert
      obtain ⟨valsEnd, hvals⟩ := Option.isSome_iff_exists.mp hpf
      have hsc := htreeHasPrefix_scoped hpref
      have heqVal : ∀ i c, eqs.getD i none = some c → vs.size ≤ i ∧ valsEnd.getD (i - vs.size) 0 = c :=
        fun i c hi => eqsJustified_val hsc heqj hvals hi
      have hpref0 : htreeHasPrefix vs.size (vs.size + (#[] : Vals).size) ps (G.nodes.getD r.index .miss) body = true := by
        simpa only [Array.size_empty, Nat.add_zero] using hpref
      have hrel := hstripWalk_sound ver m vs heqVal rfl (vals := #[]) hwalk (by simpa using envRel_init vs) hvals (G.nodes.getD r.index .miss) hpref0
      have hev0 := htreeHasPrefix_eval ver m vs (vals := #[]) hpref0 hvals
      simp only [Array.append_empty] at hev0
      rw [← hev0] at hrel
      have hnode : (G.withEntry r).nodes.getD r.index .miss = stripped := by
        simp [HGraph.withEntry, Array.getD_eq_getD_getElem?, hpos, stripped]
      have hnz0 := HGraph.away_get (i := r.index) hnz (Classical.em _ |>.symm)
      unfold hseg
      rw [hnode]
      cases ht1 : htree ver (G.nodes.getD r.index .miss) vs m with
      | none =>
        rw [ht1] at hrel
        cases ht2 : htree ver stripped vs m with
        | none => rfl
        | some _ => rw [ht2] at hrel; exact hrel.elim
      | some res1 =>
        rw [ht1] at hrel
        cases ht2 : htree ver stripped vs m with
        | none => rw [ht2] at hrel; cases res1 <;> exact hrel.elim
        | some res2 =>
          rw [ht2] at hrel
          have hres_nz := htree_away hnz0 ht1
          cases res1 <;> cases res2
          all_goals first | exact hrel.elim | skip
          · obtain ⟨rfl, rfl, rfl⟩ := hrel
            dsimp only
            obtain ⟨es, ec⟩ := hseg_away (ver := ver) (r := r) hnz k _ _ _ hres_nz
            rw [es]
            cases hs : hseg ver G k _ _ _ with
            | none => rfl
            | some r =>
              cases r with
              | jump _ _ _ => rfl
              | done _ _ _ => rfl
              | handover _ _ _ _ => rfl
              | call h regs u j' args ρ' m' =>
                have hj' := ec _ _ _ _ _ _ _ hs
                dsimp only
                split
                · split
                  · exact hrun_away hnz f n j' _ _ _ _ hj'
                  · rfl
                · rfl
          · obtain ⟨rfl, rfl, rfl⟩ := hrel; rfl
          · obtain ⟨rfl, rfl, rfl, rfl, rfl, hargs⟩ := hrel
            dsimp only
            split
            · split
              · rw [hargs]
                exact hrun_away hnz f n _ _ _ _ _ hres_nz
              · rfl
            · rfl
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := hrel; rfl

/-! ## 8. Bridge to `VersionGuardMemo` stamps -/

private theorem evalPrefixSteps_congr {ver : Version} {m₁ m₂ : GuestMem} {n0 : Nat} :
    ∀ {ps : List PrefixStep} {vals : Vals},
      (∀ w addr, PrefixStep.op (.load w addr) ∈ ps → m₁.load w addr = m₂.load w addr) →
      evalPrefixSteps ver m₁ n0 ps vals = evalPrefixSteps ver m₂ n0 ps vals
  | [], _, _ => rfl
  | .op o :: rest, vals, h => by
    have hop : evalPrefixOp ver m₁ vals n0 o = evalPrefixOp ver m₂ vals n0 o := by
      cases o with
      | load w addr => exact h w addr (List.mem_cons_self ..)
      | alu _ _ _ _ _ => rfl
      | endian _ _ => rfl
    simp only [evalPrefixSteps, hop]
    cases evalPrefixOp ver m₂ vals n0 o with
    | none => rfl
    | some v => exact evalPrefixSteps_congr fun w a hm => h w a (List.mem_cons_of_mem _ hm)
  | .guard g :: rest, vals, h => by
    simp only [evalPrefixSteps]
    split
    · exact evalPrefixSteps_congr fun w a hm => h w a (List.mem_cons_of_mem _ hm)
    · rfl

/-- If `m₁` and `m₂` agree on every `(addr, width) ∈ pf.ranges`, then `PrefixHolds` transfers verbatim. -/
theorem prefixHolds_of_memAgree {ver : Version} {m₁ m₂ : GuestMem} {pf : PureGuardPrefix}
    (h : ∀ addr w, (addr, w) ∈ pf.ranges → m₁.load w addr = m₂.load w addr) :
    PrefixHolds ver m₁ pf ↔ PrefixHolds ver m₂ pf := by
  have heq : evalPrefixSteps ver m₁ pf.n0 pf.steps #[] = evalPrefixSteps ver m₂ pf.n0 pf.steps #[] := by
    refine evalPrefixSteps_congr fun w addr hmem => h addr w ?_
    unfold PureGuardPrefix.ranges
    exact List.mem_filterMap.mpr ⟨.op (.load w addr), hmem, rfl⟩
  simp only [PrefixHolds, heq]

/-- Helper: `PureGuardPrefix.chunksIn` sets the `chunkBit` for every byte read inside `[base, base + len)`. -/
theorem chunksIn_covers {pf : PureGuardPrefix} {base len shift : UInt64}
    {addr : UInt64} {w : MemWidth} {i : Nat}
    (hmem : (addr, w) ∈ pf.ranges) (hlo : base ≤ addr)
    (hhi : (addr - base).toNat + w.bytes.toNat ≤ len.toNat) (hi : i < w.bytes.toNat) :
    (pf.chunksIn base len shift &&& chunkBit ((addr - base).toNat + i).toUInt64 shift) ≠ 0 := by
  have fold_keeps : ∀ (l : List (UInt64 × MemWidth)) (mask b : UInt64), (mask &&& b) ≠ 0 →
      (l.foldl (fun m (a, wd) =>
        if base ≤ a && (a - base).toNat + wd.bytes.toNat ≤ len.toNat then markRange shift m (a - base).toNat wd.bytes.toNat else m) mask &&& b) ≠ 0 := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons p l ih =>
      intro mask b h
      simp only [List.foldl_cons]
      refine ih _ b ?_
      split
      · exact markRange_keeps shift b _ _ _ h
      · exact h
  have fold_covers : ∀ (l : List (UInt64 × MemWidth)) (mask : UInt64), (addr, w) ∈ l →
      (l.foldl (fun m (a, wd) =>
        if base ≤ a && (a - base).toNat + wd.bytes.toNat ≤ len.toNat then markRange shift m (a - base).toNat wd.bytes.toNat else m) mask &&&
        chunkBit ((addr - base).toNat + i).toUInt64 shift) ≠ 0 := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons p l ih =>
      intro mask hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · refine fold_keeps l _ _ ?_
        have hcond : (base ≤ addr && (addr - base).toNat + w.bytes.toNat ≤ len.toNat) = true := by
          simp only [hlo, hhi, decide_true, Bool.and_true]
        rw [ite_eq_left hcond]
        exact markRange_covers shift w.bytes.toNat mask (addr - base).toNat ((addr - base).toNat + i) (by omega) (by omega)
      · exact ih _ hm
  exact fold_covers pf.ranges 0 hmem

/-- A load is the little-endian word of the mapped account at this offset.
Each view describes one memory independently. -/
def PrefixView (pf : PureGuardPrefix) (base : UInt64) (m : GuestMem) (a : GAcct) : Prop :=
  ∀ addr w, (addr, w) ∈ pf.ranges → base ≤ addr ∧
    (addr - base).toNat + w.bytes.toNat ≤ a.len ∧
    m.load w addr = some (leNat a.data (addr - base).toNat w.bytes.toNat).toUInt64

/-- The registry names exact word guards for the saved prefix. A schema
number alone cannot identify the contents of a prefix. -/
def PrefixWords (pf : PureGuardPrefix) (base : UInt64) (a : GAcct)
    (gs : Array AccountGuard) : Prop :=
  ∀ addr w, (addr, w) ∈ pf.ranges →
    (⟨.data (addr - base).toNat, w.bytes.toNat,
      .eq (leNat a.data (addr - base).toNat w.bytes.toNat)⟩ : AccountGuard) ∈ gs

/-- A nonempty prefix, saved image and live table lookup. The requested
schema is supplied independently of the stamp the record carries. -/
structure PrefixMemo (pf : PureGuardPrefix) (saved live : GuestMem)
    (r : VersionGuardMemo.Rec) (want : UInt64) : Prop where
  reads : pf.ranges ≠ []
  hit : r.hit want = true
  source : ∃ R shiftOf a v gs base,
    VersionGuardMemo.Run R shiftOf ⟨a, v, {}⟩ r ∧ R want = some gs ∧
    PrefixWords pf base a gs ∧ PrefixView pf base saved a ∧ PrefixView pf base live r.acct

/-- The table history proves the registered word tests on the current
account. Decode the two views separately to transfer the saved prefix. -/
theorem prefixHolds_of_versionGuardMemo {ver : Version} {m₁ m₂ : GuestMem} {pf : PureGuardPrefix}
    {r : VersionGuardMemo.Rec} {want : UInt64}
    (memo : PrefixMemo pf m₁ m₂ r want) (h1 : PrefixHolds ver m₁ pf) :
    PrefixHolds ver m₂ pf := by
  obtain ⟨R, shiftOf, a, v, gs, base, history, lookup, words, saved, live⟩ := memo.source
  have holds := evalGuards_iff.mp (history.hit_sound lookup memo.hit)
  refine (prefixHolds_of_memAgree fun addr w hm => ?_).mp h1
  have eq := holds _ (words addr w hm)
  simp only [AccountGuard.eval, Bool.and_eq_true, AccountGuard.value, Test.run, beq_iff_eq] at eq
  rw [(saved addr w hm).2.2, (live addr w hm).2.2, eq.2]

namespace StampExample

def acct (x : UInt8) : GAcct := {
  lam := 7, owner := fun _ => 0, len := 65, exec := false
  data := fun i => if i = 0 then 3 else if i = 64 then x else 0 }

def mem (x : UInt8) : GuestMem := {
  rodata := ⟨0, .empty, false⟩, stack := ⟨0x200000000, .empty, true⟩
  heap := ⟨0x300000000, .empty, true⟩
  input := ⟨inputBase, ⟨(#[(3 : UInt8)] ++ Array.replicate 63 (0 : UInt8)).push x⟩, true⟩ }

def gs : Array AccountGuard := #[⟨.data 0, 1, .eq 3⟩]
def registry : Registry := fun i => if i = 1 then some gs else none
def saved : VersionGuardMemo.Rec := ⟨acct 5, 7, ⟨1, 7, guardChunks 6 gs, 0⟩⟩
def live : VersionGuardMemo.Rec := ⟨acct 9, 7 + 1, saved.stamp.commit true 2⟩

theorem history : VersionGuardMemo.Run registry (fun _ => 6) ⟨acct 5, 7, {}⟩ live := by
  have first : VersionGuardMemo.Run registry (fun _ => 6) ⟨acct 5, 7, {}⟩ saved :=
    .tail (.refl _) (.stamp (id := 1) (gs := gs) rfl (by
      intro g hg
      simp [gs] at hg
      subst g
      decide) (by decide +kernel))
  refine .tail first (.commit (fun _ => ⟨⟨fun _ => rfl, rfl⟩, rfl⟩) (fun _ i hi => ?_) (by decide))
  by_cases he : i = 64
  · subst i; decide
  · exact absurd (by simp [acct, saved, he]) hi

theorem memo {pf : PureGuardPrefix} (h : pf.ranges = [(inputBase, .b1)]) :
    PrefixMemo pf (mem 5) (mem 9) live 1 := by
  refine ⟨by rw [h]; simp, by decide, registry, _, _, _, gs, inputBase, history, rfl, ?_, ?_, ?_⟩
  all_goals
    intro a w hw
    rw [h, List.mem_singleton] at hw
    cases hw
  · simp [gs, acct, leNat]
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨by decide, by decide, rfl⟩

def guardPrefix : PureGuardPrefix :=
  ⟨2, [.op (.load .b1 inputBase), .guard ⟨false, .eq, .v 2 0, .k 3, true⟩]⟩

/-- Version 8 changed byte 64. The guard on byte 0 survives, while a
different request misses despite identical loaded bytes. -/
theorem memo_survives_other_chunk :
    PrefixMemo guardPrefix (mem 5) (mem 9) live 1 ∧
    saved.ver ≠ live.ver ∧ (mem 5).load .b1 (inputBase + 64) = some 5 ∧
    (mem 9).load .b1 (inputBase + 64) = some 9 ∧
    PrefixHolds .v3 (mem 5) guardPrefix ∧ PrefixHolds .v3 (mem 9) guardPrefix ∧
    live.hit 2 = false ∧ ¬ PrefixMemo guardPrefix (mem 5) (mem 9) live 2 := by
  have hit : PrefixMemo guardPrefix (mem 5) (mem 9) live 1 := memo rfl
  have miss : live.hit 2 = false := by decide
  exact ⟨hit, by decide, rfl, rfl, rfl, prefixHolds_of_versionGuardMemo hit rfl, miss,
    fun h => by have := h.hit; rw [miss] at this; cases this⟩

end StampExample

/-! ## 9. End-to-end `kindStampedEntry_sound` and `kindHStampedEntry_sound` -/

/-- A table hit on a saved, nonempty guard prefix justifies the
single-entry specialization. Every exit is undoable. A success with
r0 = 1 also yields the original program's end observations. -/
theorem kindStampedEntry_sound {P Q_st : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {C : CallSpec}
    {Y : Lay} {G : Graph} {A : Array QSt} {F : Nat}
    {r : StrippedEntry}
    (hS : Obeys sys C)
    (hG : Answers P sys L G F)
    (hcert : stripEntryGuards (startSize L) G = some r)
    (hN : QFollows Q_st L C P.version Y (G.withEntry r) A)
    {p q z : VmState} (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeBegins Q_st L Y p q)
    {saved : GuestMem} {rec_ : VersionGuardMemo.Rec} {want : UInt64}
    (memo : PrefixMemo r.prefix_ saved p.mem rec_ want)
    (held : PrefixHolds P.version saved r.prefix_)
    {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62)
    (hrun : runFuel Q_st (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧
      (Y.free = false → ∀ u, UndoStarts Y z.mem u →
        ∃ k w, k ≤ 9 * Y.pairs + 3 ∧ (∀ e, runFuel undoProg sys (k + e) u = .halt .ok w) ∧
          MemRel (OwnAddr L) w.mem p.mem ∧ SameAccounts w.mem p.mem) ∧
      (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) := by
  have hpf := prefixHolds_of_versionGuardMemo memo held
  have hsz : (startVals L p).size = startSize L := startVals_size hp
  obtain ⟨s, hs, h0⟩ := hN.start
  have e := qentails_sound hN.lay (hN.wf 0 s hs) h0 (code_begins (Q := Q_st) hN.lay hp hq)
  rw [startArgs_ev hp] at e
  obtain ⟨h1, h2⟩ := code_run hN.gaps hS hN.lay hN.wf hN.nodes n 0 s _ _ q hs e hrun
  refine ⟨h1, ?_, fun a b => ?_⟩
  · intro hfree u hu
    obtain ⟨es, hJ⟩ := h1.2.resolve_left (by simp [hfree])
    exact rollback_journal hN.lay (h1.1.same hJ.takes.lay.symm) hJ hu
  obtain ⟨n', out, g1, g2⟩ := h2 a b
  rw [hN.version, hq.data.1, hq.data.2] at g1
  rw [stripGraph_grun_eq (r := r) (by rw [hsz]; exact hcert) hpf] at g1
  obtain ⟨k, y, y1, y2, y3, y4, y5, y6⟩ := hG hp hn hcu g1 g2.paid
  refine ⟨k, y, y1, by rw [g2.ret, y2], by rw [g2.units, y3], ⟨g2.data.1.trans y4.symm, g2.data.2.trans y5.symm⟩, ?_⟩
  have hW : World L z.mem := h1.1
  obtain ⟨w1, w2⟩ := accounts_same hW (g2.mem.mono fun _ => Lay.own_addr hN.lay)
  refine ⟨y6.1.trans w1.symm, fun ix a1 a2 i hi => ?_⟩
  rw [y6.2 ix a1 a2 i hi]
  exact (w2 ix a1 a2 i (by rw [(w1.reg ix).2.1, ← (y6.1.reg ix).2.1]; exact hi)).symm

/-- **Main Theorem A2 for `HGraph` (`kindHStampedEntry_sound`)**:
    For any handover-enabled trace graph `G` satisfying `FollowsH P L S G A F`, its stripped
    stamped graph `G.withEntry r` produces the exact same `.done` / `.handover` outcomes
    on a table hit for the saved prefix of its single-entry guarded node. -/
theorem kindHStampedEntry_sound {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {S : CallSpec}
    {G : HGraph} {A : Array KSt} {F : Nat}
    {r : StrippedHEntry}
    (hS : Obeys sys S)
    (hC : FollowsH P L S G A F)
    (hcert : stripHEntryGuards 2 G = some r)
    {p : VmState} (hp : Starts P L p) {f n : Nat} (hf : f * F < 2 ^ 62) (hcu : 0 ≤ p.cu.toInt)
    {saved : GuestMem} {rec_ : VersionGuardMemo.Rec} {want : UInt64}
    (memo : PrefixMemo r.prefix_ saved p.mem rec_ want)
    (held : PrefixHolds P.version saved r.prefix_)
    {out : HOutcome}
    (h : hrun P.version sys (G.withEntry r) f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out)
    (ho : out.unitsOk) :
    match out with
    | .done o =>
      ∃ k z, (∀ e, runFuel P sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = o.r0 ∧
        z.cu.toUInt64 = o.units ∧ z.returnData = o.returnData ∧
        z.returnProgramId = o.returnProgramId ∧ SameAccounts z.mem o.mem
    | .handover hs =>
      ∃ k q, Steps P sys k p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs ∧
        ∀ e, runFuel P sys (k + e) p = runFuel P sys e q := by
  have hpf := prefixHolds_of_versionGuardMemo memo held
  have h' : hrun P.version sys G f n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId = some out := by
    rw [← stripHGraph_hrun_eq (ρ := #[p.regs[2]!, p.cu.toUInt64]) hcert hpf]
    exact h
  have hres := hC.sound hS hp hf hcu h' ho
  cases out with
  | done o => exact hres
  | handover hs => exact hres

namespace StampExample
open DefiWitness

def prog : VerifiedProgram := {
  version := .v3, entryPc := 0, numSlots := 5
  insns := #[some (.ldx .b1 0 1 0), some (.jcc64Imm .eq 0 1 3), some .exit,
    some (.alu64Imm .mov 0 1), some .exit]
  isLeader := Array.replicate 5 true, blocks := #[], pcToBlock := Array.replicate 5 (some 0) }

def advice (σ : KSt) (_ _ : Unit) : HAdvice × (Unit × Unit) × Unit :=
  let a : HAdvice := match σ.pc with
    | 0 => .ops [.load .b1 (.k inputBase)]
    | 1 => .branch false .eq (.v 2 0) (.k 3) true false
    | 3 => .handover 3 (σ.regs.map (·.getD (.k 0))) (σ.units.getD (.k 0))
    | _ => .stop
  (a, ((), ()), ())

def woven := (WovenH.make prog defiLims defiCallSpec advice 4 (startSt prog defiLims) () ()).1
def linked := knitH #[woven] (fun _ => (1, #[.v 0 0, .v 1 0]))

def hargs : Array Vl := #[.v 0 0, .v 1 0]

def hleaf : HTree :=
  .handover 3 #[.k 3, .k inputBase, .v 0 0, .k 0, .k 0, .k 0,
    .k 0, .k 0, .k 0, .k 0, .k 0x200001000] (.v 1 (0 - 2))

def htested : HTree :=
  .op (.load .b1 (.k inputBase)) (.br false .eq (.v 2 0) (.k 3) hleaf .miss)

def seenInputs : Seen := { Seen.new prog with
  flags := ⟨#[1,3,0,1,1,0]⟩, area := ⟨#[8,0,0,0,0,0]⟩ }

def built : Graph := (build prog defiLims defiCallSpec seenInputs false 1 32 [] 0).graph

def args : Array Vl := #[.v 1 0]
def leaf : GTree := .done (.k 1) (.v 0 (0 - 4))
def tested : GTree :=
  .op (.load .b1 (.k inputBase)) (.br false .ne (.v 1 0) (.k 3) .miss leaf)

set_option maxRecDepth 8192 in
/-- The trimmed build passes just the budget to node 1. A stamp hit
survives the write at byte 64 and removes the load and branch. -/
theorem built_guard_hit :
    ∃ r, stripEntryGuards 2 built = some r ∧ r.index = 1 ∧
      r.prefix_.ranges = [(inputBase, .b1)] ∧ r.stripped = leaf ∧
      PrefixMemo r.prefix_ (mem 5) (mem 9) live 1 ∧ PrefixHolds .v3 (mem 5) r.prefix_ ∧
      grun .v3 defaultSyscallHandler (built.withEntry r)
        2 1 0 #[0, 20] (mem 9) .empty .empty = some ⟨1, 16, mem 9, .empty, .empty⟩ := by
  let r : StrippedEntry := ⟨⟨⟨1, [.op (.load .b1 inputBase),
    .guard ⟨false, .ne, .v 1 0, .k 3, false⟩]⟩, #[none, some 3], leaf, leaf⟩, 1⟩
  refine ⟨r, ?_, rfl, rfl, rfl, memo rfl, rfl, ?_⟩
  · unfold r leaf
    cbv
  · have nodes : built.nodes = #[.jump 1 args, tested] := by unfold args tested leaf; cbv
    unfold Graph.withEntry
    rw [nodes]
    cbv

set_option maxRecDepth 8192 in
/-- A knitH edge carries r2 and the budget. Removing the successor's
guard leads to handover at pc 3 with 18 units from the initial 20. -/
theorem knitH_guard_handover :
    FollowsH prog defiLims defiCallSpec linked.1 linked.2 4 ∧
    ∃ r, stripHEntryGuards 2 linked.1 = some r ∧ r.index = 1 ∧
      r.prefix_.ranges = [(inputBase, .b1)] ∧ r.stripped = hleaf ∧
      PrefixMemo r.prefix_ (mem 5) (mem 9) live 1 ∧ PrefixHolds .v3 (mem 5) r.prefix_ ∧
      hrun .v3 defaultSyscallHandler (linked.1.withEntry r)
        2 1 0 #[7, 20] (mem 9) .empty .empty =
        some (.handover ⟨3, #[3, inputBase, 7, 0, 0, 0, 0, 0, 0, 0, 0x200001000], 18,
          mem 9, .empty, .empty⟩) := by
  let r : StrippedHEntry := ⟨⟨guardPrefix, #[none, none, some 3], hleaf, hleaf⟩, 1⟩
  refine ⟨knitH_follows (P := prog) (L := defiLims) (C := defiCallSpec) (n := 4)
    rfl #[woven] (fun _ => (1, hargs)), r, ?_, rfl, rfl, rfl, memo rfl, rfl, ?_⟩
  · unfold r
    decide +kernel
  · have nodes : linked.1.nodes = #[.jump 1 hargs, htested] := by decide +kernel
    unfold HGraph.withEntry
    rw [nodes]
    cbv

end StampExample

#trjitt_verify_axioms StampExample.memo_survives_other_chunk
#trjitt_verify_axioms StampExample.built_guard_hit
#trjitt_verify_axioms StampExample.knitH_guard_handover

namespace StampWitness
open DefiWitness

def prog : VerifiedProgram :=
  { defiSwapProg with
    numSlots := 4, isLeader := Array.replicate 4 true,
    pcToBlock := Array.replicate 4 (some 0),
    insns := #[some (.ldx .b8 3 1 0), some (.jcc64Imm .ne 3 1 7), some .exit, some .exit] }

def seenHot : Seen := { Seen.new prog with flags := ⟨#[1, 5, 1, 0, 0]⟩ }

def built : Graph := (build prog defiLims defiCallSpec seenHot false 1 20 [] 0).graph

def advice (σ : KSt) (_ _ : Unit) : HAdvice × (Unit × Unit) × Unit :=
  (match σ.pc with
    | 0 => .ops [.load .b8 (.k inputBase)]
    | 1 => .branch false .ne (.v 2 0) (.k 7) false true
    | _ => .done (.k 0) (.v 1 (0 - 3)), ((), ()), ())

def knitted : HGraph × Array KSt :=
  knitH #[(WovenH.make prog defiLims defiCallSpec advice 3 (startSt prog defiLims) () ()).1]
    (fun _ => (1, startArgs defiLims))

def guardSteps (n : Nat) : List PrefixStep :=
  [.op (.load .b8 inputBase), .guard ⟨false, .ne, .v n 0, .k 7, false⟩]

def hot : GuestMem :=
  { (default : GuestMem) with input := ⟨inputBase, ⟨#[7, 0, 0, 0, 0, 0, 0, 0]⟩, true⟩ }

/-- Trimming drops the unused r2. The jump passes just the budget, so the
    loaded account word has index 1, not the pre-trim index 2. -/
theorem built_strip :
    ∃ r, stripEntryGuards 2 built = some r ∧ r.index = 1 ∧
      r.prefix_.steps = guardSteps 1 ∧ r.prefix_.ranges = [(inputBase, .b8)] ∧
      r.stripped = .done (.k 0) (.v 0 (0 - 3)) ∧ PrefixHolds .v3 hot r.prefix_ := by
  let t := GTree.done (.k 0) (.v 0 (0 - 3))
  exact ⟨⟨⟨⟨1, guardSteps 1⟩, #[none, some 7], t, t⟩, 1⟩, by unfold t; cbv, rfl, rfl, rfl, rfl, rfl⟩

/-- The same program knitted with both parameters retained. -/
theorem knitted_strip :
    FollowsH prog defiLims defiCallSpec knitted.1 knitted.2 3 ∧
    ∃ r, stripHEntryGuards 2 knitted.1 = some r ∧ r.index = 1 ∧
      r.prefix_.steps = guardSteps 2 ∧ r.prefix_.ranges = [(inputBase, .b8)] ∧
      r.stripped = .done (.k 0) (.v 1 (0 - 3)) ∧ PrefixHolds .v3 hot r.prefix_ := by
  let t := HTree.done (.k 0) (.v 1 (0 - 3))
  exact ⟨knitH_follows (P := prog) (L := defiLims) (C := defiCallSpec) (n := 3) rfl
      #[(WovenH.make prog defiLims defiCallSpec advice 3 (startSt prog defiLims) () ()).1]
      (fun _ => (1, startArgs defiLims)),
    ⟨⟨⟨2, guardSteps 2⟩, #[none, none, some 7], t, t⟩, 1⟩, by unfold t; decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms built_strip
#trjitt_verify_axioms knitted_strip

end StampWitness

#trjitt_verify_axioms GTree.dispatch_sound
#trjitt_verify_axioms gtree_away
#trjitt_verify_axioms Graph.away_get
#trjitt_verify_axioms gseg_away
#trjitt_verify_axioms grun_away
#trjitt_verify_axioms gseg_dispatch
#trjitt_verify_axioms prefixHolds_of_grun
#trjitt_verify_axioms HTree.dispatch_sound
#trjitt_verify_axioms htree_away
#trjitt_verify_axioms HGraph.away_get
#trjitt_verify_axioms hseg_away
#trjitt_verify_axioms hrun_away
#trjitt_verify_axioms hseg_dispatch
#trjitt_verify_axioms prefixHolds_of_hrun
#trjitt_verify_axioms stripNodeGuards_cert
#trjitt_verify_axioms stripHNodeGuards_cert
#trjitt_verify_axioms stripEntryGuards_cert
#trjitt_verify_axioms stripHEntryGuards_cert
#trjitt_verify_axioms prefixHolds_of_gtree_some
#trjitt_verify_axioms prefixHolds_of_htree_some
#trjitt_verify_axioms stripGraph_grun_eq
#trjitt_verify_axioms stripHGraph_hrun_eq
#trjitt_verify_axioms prefixHolds_of_memAgree
#trjitt_verify_axioms chunksIn_covers
#trjitt_verify_axioms prefixHolds_of_versionGuardMemo
#trjitt_verify_axioms kindStampedEntry_sound
#trjitt_verify_axioms kindHStampedEntry_sound

end Trjitt.Decompile.Kind
