import Trjitt.Ir.OpHeadsPasses
import Trjitt.Ir.OpHeadsRules
import Trjitt.Ir.FusedPipeline

/-!
# The fusion of macros and branches starts its blocks at operations

A fused operation covers slots that were operations of their own. None of them may stay a block start.
`diamondInteriorSafe` counts the edges into each: with `buildExactFlow_sound`, the edges from inside the span
(`SpanFlow.into`) are all there are.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf Trjitt.Backend.Reach
open Trjitt.Ir.FusedPipeline Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. Three edges into a slot are counted as more than two -/

theorem push_bang_lt {α : Type} [Inhabited α] (a : Array α) (v : α) {i : Nat} (hi : i < a.size) :
    (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos (a.push v) i (by rw [Array.size_push]; omega), getElem!_pos a i hi, Array.getElem_push_lt hi]

theorem push_bang_eq {α : Type} [Inhabited α] (a : Array α) (v : α) : (a.push v)[a.size]! = v := by
  rw [getElem!_pos (a.push v) a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

/-- Every leader scanned so far starts the block its slot maps to. -/
structure BlockAt (p : PackedIrProg) (pc : Nat) (starts : Array UInt32) (p2b : ByteArray) : Prop where
  size  : p2b.size = 4 * p.numSlots
  few   : starts.size ≤ pc
  start : ∀ q, q < pc → p.isLeader q = true → ∃ b, b < starts.size ∧ readU32LE p2b (4 * q) = b.toUInt32 ∧ starts[b]!.toNat = q

theorem toUInt32_of_lt {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem partition_blockAt (p : PackedIrProg) (hn : p.numSlots < 2 ^ 32) : ∀ (rem pc : Nat) (starts ends : Array UInt32)
    (p2b : ByteArray), pc + rem = p.numSlots → BlockAt p pc starts p2b →
    BlockAt p p.numSlots (partitionBlocksLoop p rem pc starts ends p2b).1 (partitionBlocksLoop p rem pc starts ends p2b).2.2
  | 0, pc, starts, ends, p2b, h, I => by
    obtain rfl : pc = p.numSlots := by omega
    exact I
  | rem + 1, pc, starts, ends, p2b, h, I => by
    have hs := I.size
    have old : ∀ (v : UInt32) q, q < pc → readU32LE (writeU32LE p2b (4 * pc) v) (4 * q) = readU32LE p2b (4 * q) :=
      fun v q hq => readU32LE_writeU32LE_disjoint _ _ _ _ (by omega)
    unfold partitionBlocksLoop
    split
    · refine partition_blockAt p hn rem (pc + 1) _ _ _ (by omega) ⟨by rw [writeU32LE_size, hs], by rw [Array.size_push]; have := I.few; omega, fun q hq hl => ?_⟩
      by_cases e : q = pc
      · subst e
        exact ⟨starts.size, by rw [Array.size_push]; omega, readU32LE_writeU32LE_self _ _ _ (by omega),
          by rw [push_bang_eq]; exact toUInt32_of_lt (by omega)⟩
      · obtain ⟨b, h1, h2, h3⟩ := I.start q (by omega) hl
        exact ⟨b, by rw [Array.size_push]; omega, by rw [old _ q (by omega)]; exact h2, by rw [push_bang_lt _ _ h1]; exact h3⟩
    · rename_i hnl
      refine partition_blockAt p hn rem (pc + 1) _ _ _ (by omega) ⟨by rw [writeU32LE_size, hs], by have := I.few; omega, fun q hq hl => ?_⟩
      have e : q ≠ pc := fun e => hnl (e ▸ hl)
      obtain ⟨b, h1, h2, h3⟩ := I.start q (by omega) hl
      exact ⟨b, h1, by rw [old _ q (by omega)]; exact h2, h3⟩

/-- A block start with edges from three slots has a count above two. -/
theorem no_third_edge {p : PackedIrProg} (hn : p.numSlots < 2 ^ 32) {t a b c : Nat} (ht : t < p.numSlots)
    (hl : hotLeader p t) (ha : a < p.numSlots) (hb : b < p.numSlots) (hc : c < p.numSlots) (hab : a ≠ b)
    (ea : HasFlowEdge p a t) (eb : HasFlowEdge p b t) (ec : HasFlowEdge p c t)
    (hd : (buildExactFlow p (buildFlowBlocksOnlyCfg p)).inDegOf t = 2) : c = a ∨ c = b := by
  have S := buildExactFlow_sound p (buildFlowBlocksOnlyCfg p)
  have B : BlockAt (directView p) p.numSlots (buildFlowBlocksOnlyCfg p).blockStart (buildFlowBlocksOnlyCfg p).pcToBlock :=
    partition_blockAt (directView p) hn p.numSlots 0 #[] #[] _ (Nat.zero_add _)
      ⟨zeroByteArray_size _, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨k, k1, k2, k3⟩ := B.start t ht hl
  have few := B.few
  have k4 : k.toUInt32.toNat = k := toUInt32_of_lt (by omega)
  have key : ∀ q, q < p.numSlots → HasFlowEdge p q t →
      q = ((buildExactFlow p (buildFlowBlocksOnlyCfg p)).predPc0Of k.toUInt32.toNat).toNat ∨
      q = ((buildExactFlow p (buildFlowBlocksOnlyCfg p)).predPc1Of k.toUInt32.toNat).toNat := fun q hq he =>
    S.edgeBlk2 hn q hq t ht he hd k.toUInt32 (by
      unfold CfgSummary.blockOfPc
      have := B.size
      first
        | (rw [ite_eq_left (by show _ ≤ _; rw [this]; show _ ≤ 4 * p.numSlots; omega)]; exact k2)
        | exact k2) (fun h => by
        have := congrArg UInt32.toNat h
        rw [k4] at this
        have h5 : noBlockId.toNat = 2 ^ 32 - 1 := by decide
        omega) (by rw [k4]; exact k1) (by rw [k4]; exact k1) (by rw [k4]; exact k3)
  rcases key a ha ea with h1 | h1 <;> rcases key b hb eb with h2 | h2 <;> rcases key c hc ec with h3 | h3 <;>
    first | (exact absurd (h1.trans h2.symm) hab) | exact .inl (h3.trans h1.symm) | exact .inr (h3.trans h2.symm)

/-! ## 2. What `diamondInteriorSafe` says -/

theorem noInterior_spec {p : PackedIrProg} {pc : Nat} : ∀ {n : Nat}, noInteriorLeaders p pc n = true →
    ∀ k, 1 ≤ k → k ≤ n → p.isLeader (pc + k) = false
  | 0, _, k, h1, h2 => by omega
  | n + 1, h, k, h1, h2 => by
    unfold noInteriorLeaders at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : k = n + 1
    · subst e; rw [← Nat.add_assoc]; simpa using a
    · exact noInterior_spec b k h1 (by omega)

theorem safe_go {p : PackedIrProg} {flow : ExactFlow} {pc d : Nat} : ∀ {n : Nat}, diamondInteriorSafe.go p flow pc d n = true →
    ∀ k, 1 ≤ k → k ≤ n → pc + k ≠ p.entryPc ∧ flow.inDegOf (pc + k) = if k = d then 2 else 1
  | 0, _, k, h1, h2 => by omega
  | n + 1, h, k, h1, h2 => by
    unfold diamondInteriorSafe.go at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    by_cases e : k = n + 1
    · subst e
      refine ⟨by simpa using a, ?_⟩
      have b := beq_iff_eq.mp b
      rw [b]
      by_cases hd : n + 1 = d
      · subst hd; simp
      · simp [hd]
    · exact safe_go c k h1 (by omega)

theorem safe_spec {p : PackedIrProg} {flow : ExactFlow} {pc n d : Nat} (h : diamondInteriorSafe p flow pc n d = true) :
    (flow.hasCallReg = true → noInteriorLeaders p pc (n - 1) = true) ∧
    ∀ k, 1 ≤ k → k < n → pc + k ≠ p.entryPc ∧ flow.inDegOf (pc + k) = if k = d then 2 else 1 := by
  unfold diamondInteriorSafe at h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun hc => by rw [hc] at a; simpa using a, fun k h1 h2 => safe_go b k h1 (by omega)⟩

/-! ## 3. What the scanner leaves behind -/

theorem test_clear_self (bs : BitSet) (i : Nat) : (bs.clear i).test i = false := by
  have key : ∀ (k : Fin 8) (x : Fin 256),
      (((UInt8.ofNat x.val &&& ~~~((1 : UInt8) <<< k.val.toUInt8)) >>> k.val.toUInt8) &&& 1 == 1) = false := by decide +kernel
  unfold BitSet.test BitSet.clear
  by_cases h : i / 8 < bs.bytes.size
  · simp only [h, ↓reduceIte, ByteArray.size_set!]
    rw [byteArray_get!_set!_self_pb _ _ _ h]
    have := key ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ⟨(bs.bytes.get! (i / 8)).toNat, UInt8.toNat_lt _⟩
    simpa using this
  · simp only [h, ↓reduceIte]

theorem clearLeadersSpan_test {e : Nat} {pc : Nat} : ∀ {n : Nat} {bs : BitSet} {i : Nat},
    (clearLeadersSpan e bs pc n).test i = true → bs.test i = true ∧ (pc < i → i ≤ pc + n → i = e)
  | 0, bs, i, h => ⟨h, fun h1 h2 => by omega⟩
  | n + 1, bs, i, h => by
    unfold clearLeadersSpan at h
    dsimp only at h
    obtain ⟨a, b⟩ := clearLeadersSpan_test h
    by_cases hi : i = pc + n + 1
    · subst hi
      split at a
      · rw [test_clear_self] at a; cases a
      · rename_i hne
        exact ⟨a, fun _ _ => by simpa using hne⟩
    · refine ⟨?_, fun h1 h2 => b h1 (by omega)⟩
      split at a
      · rwa [bitSet_test_clear_ne_smr _ _ _ (Ne.symm hi)] at a
      · exact a

/-- The span a fired rule covers in the output `out`. -/
structure Fired (p : PackedIrProg) (fl : ProgFlags) (flow : ExactFlow) (out : PackedIrProg) (q n : Nat) : Prop where
  le     : q + n ≤ p.numSlots
  clears : ∀ k, 1 ≤ k → k < n → out.isLeader (q + k) = true →
    q + k = p.entryPc ∨ (fl.hasCallReg = true ∧ noInteriorLeaders p q (n - 1) = false)
  span   : ∃ d, SpanFlow p q (out.getSlot q) n d ∧ diamondInteriorSafe p flow q n d = true

/-- What the fusion of `p` gives. -/
structure Scanned (p : PackedIrProg) (fl : ProgFlags) (flow : ExactFlow) (out : PackedIrProg) : Prop where
  num     : out.numSlots = p.numSlots
  entry   : out.entryPc = p.entryPc
  bits    : out.leaders.bytes.size = p.leaders.bytes.size
  leaders : ∀ i, out.isLeader i = true → p.isLeader i = true
  /-- With a `callx` every block start stays one. -/
  keep    : fl.hasCallReg = true → out.leaders = p.leaders
  empty   : ∀ i, (out.getSlot i == .empty) = (p.getSlot i == .empty)
  slots   : ∀ q, out.getSlot q = p.getSlot q ∨ ∃ n, Fired p fl flow out q n

theorem size_clearLeadersSpan (e pc : Nat) : ∀ (n : Nat) (bs : BitSet), (clearLeadersSpan e bs pc n).bytes.size = bs.bytes.size
  | 0, _ => rfl
  | n + 1, bs => by
    unfold clearLeadersSpan
    dsimp only
    rw [size_clearLeadersSpan e pc n]
    split
    · unfold BitSet.clear; dsimp only; split <;> simp [ByteArray.size_set!]
    · rfl

theorem scannerLoop_scanned (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray) (flow : ExactFlow)
    (hsz : p.slots.size = 16 * p.numSlots) : ∀ fuel pc winSt hw p2, p2.slots.size = p.slots.size →
      Scanned p fl flow p2 → (∀ q, pc ≤ q → p2.getSlot q = p.getSlot q) →
      Scanned p fl flow (applyCertifiedScannerLoop p fl m live (scanMacroAt p fl m live flow) fuel pc winSt hw p2)
  | 0, _, _, _, p2, _, S, _ => by unfold applyCertifiedScannerLoop; exact S
  | fuel + 1, pc, winSt, hw, p2, hs, S, hT => by
    unfold applyCertifiedScannerLoop
    split
    · exact S
    rename_i hlt
    have hpc : pc < p.numSlots := by omega
    cases hm : scanMacroAt p fl m live flow pc winSt.1 (by rw [hw]; rfl) with
    | none =>
      dsimp only
      exact scannerLoop_scanned p fl m live flow hsz fuel (pc + 1) _ _ p2 hs S fun q hq => hT q (by omega)
    | some r =>
      dsimp only
      obtain ⟨hc, d, hspan, hsafe⟩ := scanMacroAt_flow hm
      generalize hp' : p2.setSlot pc r.op2 = p'
      have hself : p'.getSlot pc = r.op2 := by
        rw [← hp']; exact PackedIrProg.getSlot_setSlot_self p2 pc r.op2 (by rw [hs, hsz]; omega) r.op2_wf
      have hne : ∀ q, q ≠ pc → p'.getSlot q = p2.getSlot q := fun q hq => by
        rw [← hp']; exact PackedIrProg.getSlot_setSlot_ne p2 pc q r.op2 (Ne.symm hq)
      have hL : p'.leaders = p2.leaders := by rw [← hp', PackedIrProg.setSlot_leaders]
      have hS : p'.slots.size = p.slots.size := by rw [← hp', PackedIrProg.setSlot_slots_size]; exact hs
      have hN : p'.numSlots = p.numSlots := by rw [← hp', PackedIrProg.setSlot_numSlots]; exact S.num
      have hE : p'.entryPc = p.entryPc := by rw [← hp', PackedIrProg.setSlot_entryPc]; exact S.entry
      have hpos := r.span_pos
      generalize hp'' : (if r.clrInteriorLeaders = true then
          { p' with leaders := clearLeadersSpan p.entryPc p'.leaders pc (r.span - 1) } else p') = p''
      have gs : ∀ q, p''.getSlot q = p'.getSlot q := fun q => by rw [← hp'']; split <;> rfl
      have gl : ∀ i, p''.isLeader i = true → p2.isLeader i = true ∧
          (r.clrInteriorLeaders = true → pc < i → i < pc + r.span → i = p.entryPc) := fun i h => by
        rw [← hp''] at h
        split at h
        · have h : (clearLeadersSpan p.entryPc p'.leaders pc (r.span - 1)).test i = true := h
          obtain ⟨a, b⟩ := clearLeadersSpan_test h
          exact ⟨by rw [hL] at a; exact a, fun _ h1 h2 => b h1 (by omega)⟩
        · rename_i hcl
          exact ⟨by unfold PackedIrProg.isLeader at h ⊢; rwa [hL] at h, fun h => absurd h hcl⟩
      refine scannerLoop_scanned p fl m live flow hsz fuel (pc + r.span) _ _ p'' ?_ ?_ fun q hq => ?_
      · rw [← hp'']; split <;> exact hS
      · refine ⟨?_, ?_, ?_, fun i h => S.leaders i (gl i h).1, fun hc => ?_, fun i => ?_, fun q => ?_⟩
        · rw [← hp'']; split <;> exact hN
        · rw [← hp'']; split <;> exact hE
        · rw [← hp'']
          split
          · show (clearLeadersSpan _ _ _ _).bytes.size = _
            rw [size_clearLeadersSpan, hL]; exact S.bits
          · rw [hL]; exact S.bits
        · rw [← hp'']
          split
          · rename_i hcl
            rw [r.clr_noCallReg hcl] at hc; cases hc
          · rw [hL]; exact S.keep hc
        · rw [gs]
          by_cases e : i = pc
          · subst e; rw [hself, r.op2_nonEmpty, r.p1_nonEmpty]
          · rw [hne i e]; exact S.empty i
        · by_cases e : q = pc
          · subst e
            refine .inr ⟨r.span, r.pc_end_le, fun k h1 h2 h => ?_, d, by rw [gs, hself]; exact hspan, hsafe⟩
            obtain ⟨a, b⟩ := gl _ h
            have a := S.leaders _ a
            rcases hc with hc | hc
            · cases hf : fl.hasCallReg with
              | false => rw [hf] at hc; exact .inl (b hc (by omega) (by omega))
              | true =>
                right
                refine ⟨rfl, ?_⟩
                cases hi : noInteriorLeaders p q (r.span - 1) with
                | false => rfl
                | true => rw [noInterior_spec hi k h1 (by omega)] at a; cases a
            · rw [noInterior_spec hc k h1 (by omega)] at a; cases a
          · rw [gs, hne q e]
            rcases S.slots q with h | ⟨n, F⟩
            · exact .inl h
            · refine .inr ⟨n, F.le, fun k h1 h2 h => F.clears k h1 h2 (gl _ h).1, ?_⟩
              have := F.span
              rwa [gs, hne q e]
      · rw [gs, hne q (by omega)]; exact hT q (by omega)

/-! ## 4. The output starts its blocks at operations -/

theorem strides_unit {p : PackedIrProg} {a : Nat} : ∀ {n : Nat}, (∀ j, j < n → (p.getSlot (a + j)).slotStride = 1) → Strides p a (a + n)
  | 0, _ => .refl _
  | n + 1, h => by
    have := (strides_unit (n := n) fun j hj => h j (by omega)).snoc
    rwa [h n (by omega)] at this

theorem slotSpan_eq_stride (op : IrOpView) : op.slotSpan = op.slotStride := by
  cases op with
  | macroOp k sp =>
    show (if sp == 0 then 1 else sp.toNat) = if sp.toNat == 0 then 1 else sp.toNat
    by_cases h : sp = 0
    · subst h; rfl
    · have : sp.toNat ≠ 0 := fun hc => h (UInt8.toNat_inj.mp hc)
      simp [h, this]
  | _ => rfl

/-- An edge goes to the next operation, or comes from a transfer of control. -/
theorem edge_cases {p : PackedIrProg} {s t : Nat} (he : HasFlowEdge p s t) :
    t = s + (p.getSlot s).slotStride ∨ ((p.getSlot s).isBlockTerminator = true ∧ t ∈ starts p s (p.getSlot s)) := by
  unfold HasFlowEdge at he
  generalize p.getSlot s = op at he
  cases op with
  | empty | exit | callImm | callSyscall | callReg => exact he.elim
  | ja off => exact .inr ⟨rfl, by rw [he]; exact List.mem_cons_self⟩
  | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | fusedCmpBranch =>
    rcases he with rfl | rfl
    · exact .inr ⟨rfl, List.mem_cons_self⟩
    · exact .inl rfl
  | macroOp k sp =>
    cases k with
    | pubkeyEqBranch =>
      rcases he with he | he
      · exact .inr ⟨rfl, by rw [he]; exact List.mem_cons_self⟩
      · exact .inr ⟨rfl, by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    | _ => exact .inl ((show t = _ from he).trans (by rw [slotSpan_eq_stride]))
  | _ => exact .inl he

/-- An edge leads from an operation to an operation. -/
theorem edge_lands {p : PackedIrProg} (F : HeadsWf p) {s t : Nat} (hs : Strides p 0 s) (hlt : s < p.numSlots)
    (ht : t < p.numSlots) (he : HasFlowEdge p s t) : Strides p 0 t := by
  rcases edge_cases he with rfl | ⟨h1, h2⟩
  · exact hs.snoc
  · exact F.lands hs hlt h1 h2 ht

theorem scanFlagsLoop_callReg (p : PackedIrProg) : ∀ (n i : Nat) (fl : ProgFlags),
    (scanProgFlagsLoop p n i fl).hasCallReg = true → fl.hasCallReg = true ∨ ∃ q r, i ≤ q ∧ q < i + n ∧ p.getSlot q = .callReg r
  | 0, _, _, h => .inl h
  | n + 1, i, fl, h => by
    unfold scanProgFlagsLoop at h
    rcases scanFlagsLoop_callReg p n (i + 1) _ h with h | ⟨q, r, h1, h2, h3⟩
    · cases ho : p.getSlot i with
      | callReg r => exact .inr ⟨i, r, Nat.le_refl _, by omega, ho⟩
      | _ => rw [ho] at h; exact .inl h
    · exact .inr ⟨q, r, by omega, by omega, h3⟩

/-- An operation of the output is one of the input. -/
theorem Scanned.down {p out : PackedIrProg} {fl : ProgFlags} {flow : ExactFlow} (S : Scanned p fl flow out) {a b : Nat}
    (h : Strides out a b) : Strides p 0 a → Strides p 0 b := by
  induction h with
  | refl => exact id
  | @step a b _ ih =>
    refine fun h => ih ?_
    rcases S.slots a with e | ⟨n, G⟩
    · rw [e]; exact h.snoc
    · obtain ⟨d, G, -⟩ := G.span
      rw [G.stride]
      exact h.trans (strides_unit G.unit)

theorem Scanned.heads {p out : PackedIrProg} {fl : ProgFlags} {flow : ExactFlow} (S : Scanned p fl flow out)
    (hflow : (∀ q, flow.inDegOf q = 3) ∨ flow = buildExactFlow p (buildFlowBlocksOnlyCfg p)) (hfl : fl = scanProgFlags p)
    (hwf : PackedIrWf p) (hn : p.numSlots < 2 ^ 32) (F : HeadsWf p) : HeadsWf out := by
  have down : ∀ {a b}, Strides out a b → Strides p 0 a → Strides p 0 b := S.down
  -- an operation of the input is one of the output, or covered by a fused one
  have cover : ∀ {i}, Strides p 0 i → ∀ m a, Strides out 0 a → a ≤ i → i - a ≤ m →
      Strides out 0 i ∨ ∃ a n, Strides out 0 a ∧ a < i ∧ i < a + n ∧ Fired p fl flow out a n := by
    intro i hi m
    induction m with
    | zero => intro a ha h1 h2; obtain rfl : a = i := by omega
              exact .inl ha
    | succ m ih =>
      intro a ha h1 h2
      by_cases e : a = i
      · subst e; exact .inl ha
      by_cases h3 : a + (out.getSlot a).slotStride ≤ i
      · have := (out.getSlot a).slotStride_pos
        exact ih _ ha.snoc h3 (by omega)
      · rcases S.slots a with e | ⟨n, G⟩
        · rw [e] at h3
          exact ((down ha (.refl _)).not_inside hi (by omega) (by omega)).elim
        · obtain ⟨d, G', -⟩ := G.span
          rw [G'.stride] at h3
          exact .inr ⟨a, n, ha, by omega, by omega, G⟩
  have up : ∀ {i}, Strides p 0 i → (∀ a n, Strides out 0 a → a < i → i < a + n → ¬ Fired p fl flow out a n) → Strides out 0 i :=
    fun {i} hi h => (cover hi i 0 (.refl _) (Nat.zero_le _) (by omega)).resolve_right
      fun ⟨a, n, h1, h2, h3, h4⟩ => h a n h1 h2 h3 h4
  -- the counts are those of `buildExactFlow`
  have real : ∀ {a n i}, a < i → i < a + n → Fired p fl flow out a n → flow = buildExactFlow p (buildFlowBlocksOnlyCfg p) :=
    fun {a n i} h1 h2 G => hflow.resolve_left fun h => by
      obtain ⟨d, -, hs⟩ := G.span
      have := ((safe_spec hs).2 (i - a) (by omega) (by omega)).2
      rw [h] at this
      split at this <;> exact absurd this (by decide)
  have small : ∀ {a n i}, a < i → i < a + n → Fired p fl flow out a n → ¬ flow.inDegOf i ≥ 3 := fun {a n i} h1 h2 G hd => by
    obtain ⟨d, -, hs⟩ := G.span
    have := ((safe_spec hs).2 (i - a) (by omega) (by omega)).2
    rw [show a + (i - a) = i by omega] at this
    rw [this] at hd
    split at hd <;> exact absurd hd (by decide)
  -- every edge into a covered slot starts in its span
  have inside : ∀ {a n i s}, Strides out 0 a → a < i → i < a + n → Fired p fl flow out a n → Strides p 0 s → s < p.numSlots →
      HasFlowEdge p s i → a ≤ s ∧ s < a + n := by
    intro a n i s ha h1 h2 G hs hsn he
    have R := real h1 h2 G
    have X := buildExactFlow_sound p (buildFlowBlocksOnlyCfg p)
    have hle := G.le
    obtain ⟨d, G', hs'⟩ := G.span
    obtain ⟨-, hd⟩ := (safe_spec hs').2 (i - a) (by omega) (by omega)
    obtain ⟨⟨j, j1, j2⟩, two⟩ := G'.into (i - a) (by omega) (by omega)
    rw [show a + (i - a) = i by omega] at hd j2 two
    rw [R] at hd
    by_cases e : i - a = d
    · rw [ite_eq_left e] at hd
      obtain ⟨x, y, x1, y1, xy, ex, ey⟩ := two e
      have pa := down ha (.refl _)
      have px : ∀ x, x < n → Strides p 0 (a + x) := fun x hx => pa.trans (strides_unit fun j hj => G'.unit j (by omega))
      have hl : hotLeader p i := by
        rcases edge_cases ex with cx | ⟨h1, h2⟩
        · rcases edge_cases ey with cy | ⟨h1, h2⟩
          · rw [G'.unit _ x1] at cx
            rw [G'.unit _ y1] at cy
            omega
          · exact F.marks (px y y1) (by omega) h1 (.inr h2) (by omega)
        · exact F.marks (px x x1) (by omega) h1 (.inr h2) (by omega)
      rcases no_third_edge hn (by omega) hl (by omega) (by omega) hsn (by omega) ex ey he hd with rfl | rfl <;> omega
    · rw [ite_eq_right e] at hd
      have := X.edgeUnique s hsn (a + j) (by omega) i (by omega) he j2 hd
      omega
  refine .of_edges ?_ (fun _ => ?_) (fun i hi h => ?_) fun q i hq hlt ht hm hi => ?_
  · rw [S.num, S.bits]; exact F.bits
  · rw [S.entry]
    refine up (F.entry hwf.entryLt) fun a n _ h1 h2 G => ?_
    obtain ⟨d, -, hs⟩ := G.span
    exact ((safe_spec hs).2 (p.entryPc - a) (by omega) (by omega)).1 (by omega)
  · rw [S.num] at hi
    refine up (F.leader hi (S.leaders i h)) fun a n _ h1 h2 G => ?_
    obtain ⟨d, -, hs⟩ := G.span
    obtain ⟨s1, s2⟩ := safe_spec hs
    rcases G.clears (i - a) (by omega) (by omega) (by rw [show a + (i - a) = i by omega]; exact h) with e | ⟨hc, hf⟩
    · exact (s2 (i - a) (by omega) (by omega)).1 e
    · have R := real h1 h2 G
      cases hh : flow.hasCallReg with
      | true => rw [s1 hh] at hf; cases hf
      | false =>
        have hle := G.le
        rw [hfl] at hc
        rcases scanFlagsLoop_callReg p _ _ _ hc with h | ⟨q, r, -, q2, q3⟩
        · cases h
        · rw [R] at hh
          exact (buildExactFlow_sound p _).noCallReg hh q (by omega) r q3
  · rw [S.num] at hlt hi
    have hq' := hq.snoc
    have pq := down hq (.refl _)
    rcases S.slots q with e | ⟨nq, Q⟩
    · -- an operation the pass left alone
      rw [e] at ht hm hq'
      have hm' := mem_starts_congr (fun j _ => S.empty j) hi hm
      refine up (F.lands pq hlt ht hm' hi) fun a n ha h1 h2 G => ?_
      have R := real h1 h2 G
      have X := buildExactFlow_sound p (buildFlowBlocksOnlyCfg p)
      have by_edge : HasFlowEdge p q i → False := fun he => by
        obtain ⟨b1, b2⟩ := inside ha h1 h2 G pq hlt he
        obtain ⟨d, G', -⟩ := G.span
        by_cases c : a = q
        · subst c
          have := G'.unit 0 (by omega)
          rw [Nat.add_zero, ← e, G'.stride] at this
          omega
        · exact ha.not_inside hq (by omega) (by rw [G'.stride]; exact b2)
      have by_barrier : flow.inDegOf i ≥ 3 → False := small h1 h2 G
      rw [R] at by_barrier
      have hop : p.getSlot q = p.getSlot q := rfl
      generalize ho : p.getSlot q = op at hm' ht
      cases op with
      | ja off => exact by_edge (by unfold HasFlowEdge; rw [ho]; exact List.mem_singleton.mp hm')
      | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | fusedCmpBranch =>
        refine by_edge (by
          unfold HasFlowEdge; rw [ho]
          rcases List.mem_cons.mp hm' with h | h
          · exact .inl h
          · exact .inr (List.mem_singleton.mp h))
      | callImm t =>
        have B := X.callImmBarr q hlt t ho
        have hm' : i ∈ (if p.getSlot t.toNat == .empty then [q + 1] else [t.toNat, q + 1]) := hm'
        split at hm'
        · rw [List.mem_singleton.mp hm'] at by_barrier hi; exact by_barrier (B.2 hi)
        · rcases List.mem_cons.mp hm' with h | h
          · rw [h] at by_barrier hi; exact by_barrier (B.1 hi)
          · rw [List.mem_singleton.mp h] at by_barrier hi; exact by_barrier (B.2 hi)
      | callSyscall t =>
        rw [List.mem_singleton.mp hm'] at by_barrier hi
        exact by_barrier (X.callSysBarr q hlt t ho hi)
      | callReg | exit => cases hm'
      | macroOp k sp =>
        cases k with
        | pubkeyEqBranch =>
          refine by_edge (by
            unfold HasFlowEdge; rw [ho]
            rcases List.mem_cons.mp hm' with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.mp h))
        | _ => cases ht
      | _ => cases ht
    · -- a fused branch
      obtain ⟨d, Q', -⟩ := Q.span
      obtain ⟨-, chain, two, goes⟩ := Q'.branch ht
      have hle := Q.le
      rcases goes _ _ hm with rfl | he
      · rwa [Q'.stride] at hq'
      have pl : Strides p 0 (q + (nq - 1)) := pq.trans (strides_unit fun j hj => Q'.unit j (by omega))
      refine up (edge_lands F pl (by omega) hi he) fun a n ha h1 h2 G => ?_
      obtain ⟨b1, b2⟩ := inside ha h1 h2 G pl (by omega) he
      obtain ⟨da, G', hs'⟩ := G.span
      by_cases c : a = q
      · subst c
        obtain rfl : n = nq := G'.stride.symm.trans Q'.stride
        obtain ⟨dz, -, -, -⟩ := G'.branch ht
        have hd := ((safe_spec hs').2 (i - a) (by omega) (by omega)).2
        rw [ite_eq_right (by omega), show a + (i - a) = i by omega, real h1 h2 G] at hd
        have e2 := chain (i - a - 1) (by omega)
        rw [show a + (i - a - 1) + 1 = i by omega] at e2
        have := (buildExactFlow_sound p _).edgeUnique _ (by omega) _ (by omega) i hi he e2 hd
        omega
      · by_cases c2 : a < q
        · exact ha.not_inside hq c2 (by rw [G'.stride]; omega)
        · exact hq.not_inside ha (by omega) (by rw [Q'.stride]; omega)

/-- The fusion returns its input, or what the scanner makes of it. -/
theorem runMacroAndBranchFusion_flow (p : PackedIrProg) (hwf : PackedIrWf p) : runMacroAndBranchFusion p = p ∨
    ∃ flow, ((∀ q, flow.inDegOf q = 3) ∨ flow = buildExactFlow p (buildFlowBlocksOnlyCfg p)) ∧
      Scanned p (scanProgFlags p) flow (runMacroAndBranchFusion p) := by
  have key : ∀ flow : ExactFlow, ((∀ q, flow.inDegOf q = 3) ∨ flow = buildExactFlow p (buildFlowBlocksOnlyCfg p)) → ∀ out,
      out = (if p.slots.size = 16 * p.numSlots then
        applyCertifiedScannerWithFlags (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p (scanProgFlags p) rfl
      else p) → out = p ∨ ∃ flow, ((∀ q, flow.inDegOf q = 3) ∨ flow = buildExactFlow p (buildFlowBlocksOnlyCfg p)) ∧
        Scanned p (scanProgFlags p) flow out := fun flow hf out ho => by
    split at ho
    · unfold applyCertifiedScannerWithFlags at ho
      split at ho
      · exact .inl ho
      · subst ho
        exact .inr ⟨flow, hf, scannerLoop_scanned p _ _ _ flow hwf.slotsSize _ _ _ _ p rfl
          ⟨rfl, rfl, rfl, fun _ h => h, fun _ => rfl, fun _ => rfl, fun _ => .inl rfl⟩ (fun _ _ => rfl)⟩
    · exact .inl ho
  refine key _ ?_ _ rfl
  split
  · exact .inl fun _ => rfl
  · exact .inr rfl

theorem macroAndBranchFusionPass_heads (p : PackedIrProg) (hwf : PackedIrWf p) (hn : p.numSlots < 2 ^ 32) (F : HeadsWf p) :
    HeadsWf (macroAndBranchFusionPass.run p) := by
  change HeadsWf (runMacroAndBranchFusion p)
  rcases runMacroAndBranchFusion_flow p hwf with h | ⟨flow, hf, S⟩
  · rw [h]; exact F
  · exact S.heads hf rfl hwf hn F

theorem macroAndBranchFusionPass_empty (p : PackedIrProg) (hwf : PackedIrWf p) (i : Nat) :
    ((macroAndBranchFusionPass.run p).getSlot i == .empty) = (p.getSlot i == .empty) := by
  change ((runMacroAndBranchFusion p).getSlot i == .empty) = _
  rcases runMacroAndBranchFusion_flow p hwf with h | ⟨flow, -, S⟩
  · rw [h]
  · exact S.empty i

/-! ## 5. The choice of entries for indirect calls -/

theorem agrees_strides {p : PackedIrProg} (hag : ∀ i, i < p.numSlots → DirectEntries.agrees p i = true) {q : Nat}
    (hq : q < p.numSlots) (h : (p.getSlot q == .empty) = false) : Strides p 0 q :=
  strides_of_agrees hag q hq fun he => by rw [he] at h; cases h

theorem scan_size (p : PackedIrProg) : ∀ (n pc : Nat) (bs : BitSet) {out : BitSet}, DirectEntries.scan p n pc bs = some out →
    out.bytes.size = bs.bytes.size
  | 0, _, _, _, h => by injection h with h; rw [h]
  | n + 1, pc, bs, out, h => by
    rw [DirectEntries.scan] at h
    split at h
    · rw [scan_size p n _ _ h]
      dsimp only
      split <;> (repeat' split) <;> simp only [BitSet.size_set, DirectEntries.markCandidate_size]
    · cases h

/-- The scan marks operations only. -/
theorem scan_strides {p : PackedIrProg} (F : HeadsWf p) (hag : ∀ i, i < p.numSlots → DirectEntries.agrees p i = true) :
    ∀ (n pc : Nat) (bs : BitSet) {out : BitSet}, pc + n ≤ p.numSlots → DirectEntries.scan p n pc bs = some out →
      (∀ i, i < p.numSlots → bs.test i = true → Strides p 0 i) → ∀ i, i < p.numSlots → out.test i = true → Strides p 0 i
  | 0, _, _, _, _, h, hb => by injection h with h; rw [← h]; exact hb
  | n + 1, pc, bs, out, hle, h, hb => by
    rw [DirectEntries.scan] at h
    split at h
    · refine scan_strides F hag n (pc + 1) _ (by omega) h fun i hi hm => ?_
      have on : (p.getSlot pc == .empty) = false → Strides p 0 pc := agrees_strides hag (by omega)
      have go : ∀ {t}, (p.getSlot pc).isBlockTerminator = true → t ∈ starts p pc (p.getSlot pc) → t = i →
          (p.getSlot pc == .empty) = false → Strides p 0 i := fun h1 h2 e h3 => by
        subst e; exact F.lands (on h3) (by omega) h1 h2 hi
      have cand : ∀ {b : BitSet} {t}, (DirectEntries.markCandidate p b t).test i = true → b.test i = true ∨ Strides p 0 i :=
        fun h => (DirectEntries.markCandidate_cases h).imp_right fun ⟨e, h1, h2⟩ => by
          subst e; exact agrees_strides hag h1 h2
      have next := fun h => (on h).snoc
      generalize p.getSlot pc = op at hm on go next
      cases op with
      | callImm t =>
        rcases test_set_cases hm with rfl | hm
        · exact next rfl
        · exact (cand hm).elim (hb i hi) id
      | callReg | callSyscall | exit =>
        rcases test_set_cases hm with rfl | hm
        · exact next rfl
        · exact hb i hi hm
      | lddw d v =>
        dsimp only at hm
        split at hm
        · exact (cand hm).elim (hb i hi) id
        · exact hb i hi hm
      | ja off | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
        dsimp only at hm
        split at hm
        · rcases test_set_cases hm with e | hm
          · exact go rfl List.mem_cons_self e.symm rfl
          · exact hb i hi hm
        · exact hb i hi hm
      | _ => exact hb i hi hm
    · cases h

theorem directEntries_heads (p : PackedIrProg) (hwf : PackedIrWf p) (F : HeadsWf p) :
    HeadsWf (DirectEntries.specialize.run p) := by
  have key : (p.numSlots + 7) / 8 ≤ (DirectEntries.landingSet p).bytes.size ∧
      ∀ i, i < p.numSlots → (DirectEntries.landingSet p).test i = true → Strides p 0 i := by
    unfold DirectEntries.landingSet
    split
    · split
      · rename_i bs he
        split
        · refine ⟨by rw [BitSet.size_set, BitSet.size_set, scan_size p _ _ _ he]; show _ ≤ (zeroByteArray _).size; rw [zeroByteArray_size]; exact Nat.le_refl _,
            fun i hi h => ?_⟩
          rcases test_set_cases h with rfl | h
          · exact F.entry hi
          · rcases test_set_cases h with rfl | h
            · exact .refl _
            · refine scan_strides F (fun i hi => DirectEntries.scan_ok p bs _ _ _ he i (by omega) (by omega)) _ _ _ (by omega) he
                (fun j _ h => ?_) i hi h
              rw [FastFrontend.bitSet_test_empty] at h; cases h
        · exact ⟨F.bits, fun i hi h => F.leader hi h⟩
      · exact ⟨F.bits, fun i hi h => F.leader hi h⟩
    · exact ⟨F.bits, fun i hi h => F.leader hi h⟩
  exact F.of_slots (p' := DirectEntries.specialize.run p) hwf rfl rfl key.1 key.2 fun q _ => .refl _

/-- `lddw r0, 5; exit; call 1; exit; callx r1; exit`, v3. The call goes to the second slot of the `lddw`. -/
def callIntoWide : PackedIrProg :=
  let ops : List IrOpView := [.lddw 0 5, .empty, .exit, .callImm 1, .exit, .callReg 1, .exit]
  { version := .v3, cfg := .forVersion .v3, entryPc := 0, numSlots := 7
    slots := ops.foldl (fun b op => writeU64LE (writeU64LE (b ++ ⟨Array.replicate 16 0⟩) b.size op.encodeSlot.1) (b.size + 8) op.encodeSlot.2) .empty
    leaders := (BitSet.empty 7).set 0
    rawText := ⟨#[0x18, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0,
      0x85, 0x10, 0, 0, 0xfd, 0xff, 0xff, 0xff, 0x95, 0, 0, 0, 0, 0, 0, 0, 0x8d, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩ }

/-- The scan runs and does not make slot 1 a leader. As one, it would end the block of the `lddw` in the middle of it. -/
theorem callIntoWide_leaders : (scanProgFlags callIntoWide).hasCallReg = true ∧
    (DirectEntries.scan callIntoWide 7 0 (BitSet.empty 7)).isSome = true ∧
    (List.range 7).map (DirectEntries.specialize.run callIntoWide).isLeader = [true, false, false, true, true, true, true] := by
  decide +kernel

/-! ## 6. The whole pipeline -/

theorem optimizePackedFusedFull_heads (p : PackedIrProg) (hwf : PackedIrWf p) (hn : p.numSlots < 2 ^ 32) (F : HeadsWf p) :
    HeadsWf (optimizePackedFusedFull.run p) := by
  rw [optimizePackedFusedFull_run_eq]
  have w1 := DirectEntries.specialize.wf p hwf
  have h1 := directEntries_heads p hwf F
  generalize e1 : DirectEntries.specialize.run p = p1 at w1 h1 ⊢
  have n1 : p1.numSlots = p.numSlots := by rw [← e1]; rfl
  have w1a := IntrinsicCollapse.intrinsicCollapsePass.wf p1 w1
  have h1a := intrinsicCollapseCore_heads p1 w1 h1
  have n1a := IntrinsicCollapse.intrinsicCollapsePass_numSlots_eq p1
  generalize IntrinsicCollapse.intrinsicCollapsePass.run p1 = p1a at w1a h1a n1a ⊢
  have w1b := LeafInline.leafInlinePass.wf p1a w1a
  have h1b := leafInlineCore_heads p1a w1a h1a
  have n1b := LeafInline.leafInlinePass_numSlots_eq p1a
  generalize LeafInline.leafInlinePass.run p1a = p1b at w1b h1b n1b ⊢
  have w1c := StackAliasFold.stackAliasFoldPass.wf p1b w1b
  have h1c := stackAliasFold_heads p1b w1b h1b
  have n1c := StackAliasFold.stackAliasFoldPass_numSlots_eq p1b
  generalize StackAliasFold.stackAliasFoldPass.run p1b = p1c at w1c h1c n1c ⊢
  have w2 := optimizePackedForwardWin.wf p1c w1c
  have h2 := optimizePackedForwardWin_heads p1c w1c h1c
  have n2 := optimizePackedForwardWin_numSlots_eq p1c
  generalize optimizePackedForwardWin.run p1c = p2 at w2 h2 n2 ⊢
  have w3 := chainWindowPass.wf p2 w2
  have h3 := chainWindowPass_heads p2 w2 h2
  have n3 := chainWindowPass_numSlots_eq p2
  generalize chainWindowPass.run p2 = p3 at w3 h3 n3 ⊢
  have w4 := deadDefElimPass.wf p3 w3
  have h4 := deadDefElimPass_heads p3 w3 h3
  have n4 : (deadDefElimPass.run p3).numSlots = p3.numSlots := (deadDef_structure p3).1.numSlots_eq
  generalize deadDefElimPass.run p3 = p4 at w4 h4 n4 ⊢
  exact macroAndBranchFusionPass_heads p4 w4 (by omega) h4

/-- The pipeline empties no slot and fills none. -/
theorem optimizePackedFusedFull_empty (p : PackedIrProg) (hwf : PackedIrWf p) {i : Nat} (hi : i < p.numSlots) :
    ((optimizePackedFusedFull.run p).getSlot i == .empty) = (p.getSlot i == .empty) := by
  rw [optimizePackedFusedFull_run_eq]
  let p0 := DirectEntries.specialize.run p
  have hi0 : i < p0.numSlots := hi
  let p1 := IntrinsicCollapse.intrinsicCollapsePass.run p0
  have hi1 : i < p1.numSlots := by
    rw [IntrinsicCollapse.intrinsicCollapsePass_numSlots_eq]; exact hi0
  let p2 := LeafInline.leafInlinePass.run p1
  have hi2 : i < p2.numSlots := by
    rw [LeafInline.leafInlinePass_numSlots_eq]; exact hi1
  let p3 := StackAliasFold.stackAliasFoldPass.run p2
  have hi3 : i < p3.numSlots := by
    rw [StackAliasFold.stackAliasFoldPass_numSlots_eq]; exact hi2
  have w := deadDefElimPass.wf _ (chainWindowPass.wf _ (optimizePackedForwardWin.wf _
    (StackAliasFold.stackAliasFoldPass.wf _ (LeafInline.leafInlinePass.wf _
      (IntrinsicCollapse.intrinsicCollapsePass.wf _ (DirectEntries.specialize.wf p hwf))))))
  exact (macroAndBranchFusionPass_empty _ w i).trans ((deadDefElimPass_flow _ i).empty.trans
    ((chainWindowPass_flow _ i).empty.trans ((optimizePackedForwardWin_flow p3 i hi3).empty.trans
      ((stackAliasFold_flow p2 i hi2).empty.trans ((leafInlineCore_flow p1 i hi1).empty.trans
        (intrinsicCollapseCore_flow p0 i hi0).empty)))))

#trjitt_verify_axioms macroAndBranchFusionPass_heads
#trjitt_verify_axioms directEntries_heads
#trjitt_verify_axioms callIntoWide_leaders
#trjitt_verify_axioms optimizePackedFusedFull_heads
#trjitt_verify_axioms optimizePackedFusedFull_empty

end Trjitt.Ir
