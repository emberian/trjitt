import Trjitt.Decompile.Fee
import Trjitt.Decompile.Token2022FeePaths

/-! Arithmetic invariants for the dividend normalization and the two
32-bit quotient digits used when the rounded numerator has a high word. -/
namespace Trjitt.Decompile.Token2022FullSpec.Fees
open Sbpf Sym Token2022
set_option maxHeartbeats 320000
set_option maxRecDepth 32000

def spread (a d : UInt64) := a ||| (a >>> d)

def Band (a : UInt64) (n d : Nat) :=
  ∀ i, (n ≤ i → a.toNat.testBit i = false) ∧ (i < n → n ≤ i+d → a.toNat.testBit i = true)

theorem twice {a : UInt64} {n : Nat} {d : UInt64} (h : Band a n d.toNat)
    (lt : d.toNat < 64) : Band (spread a d) n (d.toNat+d.toNat) := by
  intro i
  rw [spread,UInt64.toNat_or,UInt64.toNat_shiftRight,Nat.mod_eq_of_lt lt,
    Nat.testBit_or,Nat.testBit_shiftRight]
  constructor
  · intro ge
    rw [(h i).1 ge,(h _).1 (by omega)]; rfl
  · intro hi le
    by_cases hs : n ≤ i+d.toNat
    · rw [(h i).2 hi hs]; rfl
    · rw [(h (d.toNat+i)).2 (by omega) (by omega),Bool.or_true]

def mask (a : UInt64) := spread (spread (spread (spread (spread (spread a 1) 2) 4) 8) 16) 32

theorem mask_eq (a : UInt64) (ha : a.toNat ≠ 0) :
    (mask a).toNat = 2^(a.toNat.log2+1)-1 := by
  let n := a.toNat.log2+1
  have le : n ≤ 64 := (Nat.log2_lt ha).mpr a.toNat_lt
  have h : Band a n 1 := by
    intro i
    constructor
    · intro ge
      exact Nat.testBit_lt_two_pow ((Nat.log2_lt ha).mp ge)
    · intro il ig
      rw [show i = a.toNat.log2 by unfold n at *; omega]
      exact Nat.testBit_log2 ha
  have h := twice (d := 1) h (by decide)
  have h := twice (d := 2) h (by decide)
  have h := twice (d := 4) h (by decide)
  have h := twice (d := 8) h (by decide)
  have h := twice (d := 16) h (by decide)
  have h : Band (mask a) n 64 := twice (d := 32) h (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · exact ((h i).2 hi (by omega)).trans (decide_eq_true hi).symm
  · exact ((h i).1 (by omega)).trans (decide_eq_false hi).symm

def population (m : UInt64) : UInt64 :=
  let v : UInt64 := m ^^^ 18446744073709551615
  let u : UInt64 := v - ((v >>> 1) &&& 6148914691236517205)
  let w : UInt64 := (u &&& (3689348814741910323 : UInt64)) + ((u >>> 2) &&& 3689348814741910323)
  (((w + (w >>> 4)) &&& 1085102592571150095) * 72340172838076673) >>> 56

theorem population_masks (n : Nat) (le : n ≤ 64) :
    (population (2^n-1 : Nat).toUInt64).toNat = 64-n := by
  have all : (List.range 65).all (fun k =>
      decide ((population (2^k-1 : Nat).toUInt64).toNat = 64-k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all n (List.mem_range.mpr (by omega)))

theorem smear_eval (a : E) (d : UInt64) (ρ : Env) :
    (smear a d).eval ρ = spread (a.eval ρ) (d &&& 63) := rfl

theorem clz_eval (e : E) (ρ : Env) (hn : (e.eval ρ).toNat ≠ 0) :
    ((clz e).eval ρ).toNat = 63 - (e.eval ρ).toNat.log2 := by
  simp only [clz,rr,ri,E.eval.eq_6,E.eval.eq_1,evalAlu,evalAlu64,
    Bool.false_eq_true,↓reduceIte,Bool.false_and,Option.getD_some,smear_eval]
  change (population (mask (e.eval ρ))).toNat = _
  have h := mask_eq _ hn
  have h' := congrArg UInt64.ofNat h
  rw [UInt64.ofNat_toNat] at h'
  rw [h',population_masks _ ((Nat.log2_lt hn).mpr (e.eval ρ).toNat_lt)]
  omega

theorem combine (a b : UInt64) (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    (a <<< 32 ||| b).toNat = 2^32 * a.toNat + b.toNat := by
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl,Nat.shiftLeft_eq]
  rw [show a.toNat * 2^32 % 2^64 = 2^32 * a.toNat by omega]
  exact (Nat.two_pow_add_eq_or_of_lt hb _).symm

def digit (l h : UInt64) := ((h <<< 32 ||| Multi3.hi32 l) / 10000)

theorem ediv (ρ : Env) (e : E) : (div10k e).eval ρ = e.eval ρ / 10000 := rfl
theorem emul (ρ : Env) (e : E) : (mul10k e).eval ρ = e.eval ρ * 10000 := rfl
theorem esub (ρ : Env) (a b : E) : (rr .sub a b).eval ρ = a.eval ρ - b.eval ρ := rfl
theorem eor (ρ : Env) (a b : E) : (rr .or a b).eval ρ = a.eval ρ ||| b.eval ρ := rfl
theorem eshl (ρ : Env) (e : E) : (shl e).eval ρ = e.eval ρ <<< Multi3.sh := rfl
theorem eshr (ρ : Env) (e : E) : (shr e).eval ρ = e.eval ρ >>> Multi3.sh := rfl

theorem long_eval (ρ : Env) (h : (y.eval ρ).toNat < 10000) :
    (longQuot.eval ρ).toNat = ((x.eval ρ).toNat + 2^64 * (y.eval ρ).toNat) / 10000 := by
  let a := x.eval ρ
  let b := y.eval ρ
  change b.toNat < 10000 at h
  have zero : b / 10000 = 0 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_div]; exact Nat.div_eq_of_lt h)
  let q := digit a b
  let r := Multi3.hi32 a - q*10000
  let v := (r <<< 32 ||| Multi3.lo32 a)
  simp only [longQuot,ediv,emul,esub,eor,eshl,eshr]
  change ( _ : UInt64).toNat = (a.toNat+2^64*b.toNat)/10000
  rw [show (y.eval ρ / 10000) = 0 from zero,UInt64.zero_mul,UInt64.sub_zero]
  change (q <<< 32 ||| v/10000).toNat = _
  have al := a.toNat_lt
  have hh := Multi3.hi32_toNat a
  have hl := Multi3.lo32_toNat a
  have qn : q.toNat = (2^32*b.toNat + a.toNat/2^32)/10000 := by
    unfold q digit
    rw [UInt64.toNat_div,combine _ _ (by omega) (by omega),hh]; rfl
  have ql : q.toNat < 2^32 := by omega
  have rn : (r <<< 32) = ((UInt64.ofNat ((2^32*b.toNat+a.toNat/2^32)%10000)) <<< 32) := by
    apply UInt64.toNat_inj.mp
    unfold r
    simp only [UInt64.toNat_shiftLeft,UInt64.toNat_sub,UInt64.toNat_mul,UInt64.toNat_ofNat',
      show (32 : UInt64).toNat % 64 = 32 from rfl,show (10000 : UInt64).toNat = 10000 from rfl,
      Nat.shiftLeft_eq,hh]
    omega
  have vn : v.toNat = 2^32*((2^32*b.toNat+a.toNat/2^32)%10000)+a.toNat%2^32 := by
    unfold v
    rw [rn,combine _ _ (by rw [UInt64.toNat_ofNat']; omega) (by omega),
      UInt64.toNat_ofNat',hl]
    omega
  rw [combine _ _ ql (by rw [UInt64.toNat_div]; simp; omega),UInt64.toNat_div]
  change 2^32*q.toNat + v.toNat/10000 = _
  omega

def Holds (ρ : Env) (cs : List Cond) := ∀ c ∈ cs, c.holds ρ

theorem cons {ρ : Env} {c : Cond} {cs : List Cond} :
    Holds ρ (c :: cs) ↔ c.holds ρ ∧ Holds ρ cs := by simp [Holds]

theorem nil (ρ : Env) : Holds ρ [] := by simp [Holds]

theorem cat {ρ : Env} {as bs : List Cond} (a : Holds ρ as) (b : Holds ρ bs) :
    Holds ρ (as ++ bs) := by simp only [Holds,List.mem_append] at *; grind

def divMode (l h : UInt64) : Division :=
  if h.toNat = 0 then (if l.toNat < 16384 then .one else .short) else .wide

/-- PC 63964 dispatches on the difference in leading zero counts.
The low-only equal-width case has quotient one. -/
theorem divide (ρ : Env) (large : 10000 ≤ (x.eval ρ).toNat + 2^64*(y.eval ρ).toNat)
    (small : (y.eval ρ).toNat < 10000) :
    let d := divMode (x.eval ρ) (y.eval ρ)
    Holds ρ (divTests d) ∧
      ((quotient d).eval ρ).toNat = ((x.eval ρ).toNat + 2^64*(y.eval ρ).toNat) / 10000 := by
  by_cases h : (y.eval ρ).toNat = 0
  · have hy : y.eval ρ = 0 := UInt64.toNat_inj.mp h
    have hx : (x.eval ρ).toNat ≠ 0 := by omega
    have hc := clz_eval x ρ hx
    have hl : (x.eval ρ).toNat.log2 < 64 := (Nat.log2_lt hx).mpr (x.eval ρ).toNat_lt
    have l14 := Nat.log2_lt (n := (x.eval ρ).toNat) (k := 14) hx
    have hc' : ((clz x).eval ρ + 64).toNat = ((clz x).eval ρ).toNat+64 := by
      rw [UInt64.toNat_add]; simp; omega
    by_cases hs : (x.eval ρ).toNat < 16384
    · simp only [divMode,h,hs,↓reduceIte]
      constructor
      · simp only [divTests,cons,cmp,Cond.holds,evalJcc,evalJcc64,E.eval.eq_1,nil,
          and_true,hy]
        change _ ∧ decide (((clz x).eval ρ + 64) ≥ 114) = true ∧ _
        simp [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,hc']
        omega
      · change 1 = _
        omega
    · simp only [divMode,h,hs,↓reduceIte]
      constructor
      · simp only [divTests,cons,cmp,Cond.holds,evalJcc,evalJcc64,E.eval.eq_1,nil,and_true]
        change (y.eval ρ != 0) = false ∧ decide (114 ≤ (clz x).eval ρ + 64) = false ∧
          decide (Multi3.lo32 ((clz x).eval ρ + 64) ≤ 63) = false
        simp [hy,UInt64.le_iff_toNat_le,Multi3.lo32_toNat,hc']
        omega
      · change (x.eval ρ / 10000).toNat = _
        rw [UInt64.toNat_div]
        simp
  · simp only [divMode,h,↓reduceIte]
    refine ⟨?_,long_eval ρ small⟩
    have hc := clz_eval y ρ h
    simp only [divTests,cons,cmp,Cond.holds,evalJcc,evalJcc64,E.eval.eq_1,nil,and_true]
    change (y.eval ρ != 0) = true ∧ decide (114 ≤ (clz y).eval ρ) = false ∧
      decide (Multi3.lo32 ((clz y).eval ρ) ≤ 63) = true
    have hy : y.eval ρ ≠ 0 := fun e => h (by rw [e]; rfl)
    simp [hy,UInt64.le_iff_toNat_le,Multi3.lo32_toNat]
    omega

def price (a : UInt64) (r : UInt16) (m : UInt64) :=
  Schedule.charge ⟨m,r.toNat⟩ a

def words (a : UInt64) (r : UInt16) (m : UInt64) :=
  let n := a.toNat*r.toNat + 9999
  [0,0,0,0,0,Multi3.low r.toUInt64 a,Multi3.high r.toUInt64 0 a 0,
    n.toUInt64,(n/2^64).toUInt64,(price a r m).toUInt64]

def env (b : ByteArray) (a : UInt64) (r : UInt16) (m : UInt64) :=
  { Token2022Static.envOf b with vars := words a r m }

variable {a m : UInt64} {r : UInt16} {b : ByteArray}

theorem bound (a : UInt64) (hr : r.toNat ≤ 10000) :
    a.toNat*r.toNat ≤ a.toNat*10000 := Nat.mul_le_mul_left _ hr

theorem quote_le (a m : UInt64) (hr : r.toNat ≤ 10000) : price a r m ≤ a.toNat := by
  dsimp only [price,Schedule.charge]
  have := bound a hr
  omega

theorem price_nat (a : UInt64) (r : UInt16) (m : UInt64) :
    (price a r m).toUInt64.toNat = price a r m := by
  change (UInt64.ofNat _).toNat = _
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) m.toNat_lt

theorem mul_exact (a : UInt64) (hr : r.toNat ≤ 10000) :
    (Multi3.low r.toUInt64 a).toNat + 2^64*(Multi3.high r.toUInt64 0 a 0).toNat =
      a.toNat*r.toNat := by
  rw [Multi3.low_high]
  simp only [show (0 : UInt64).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero,
    UInt16.toNat_toUInt64,Nat.mul_comm r.toNat]
  have := bound a hr
  have := a.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)]

def roundMode (l u : UInt64) : Round :=
  if 18446744073709541616 < l.toNat then .carry else if u.toNat = 9999 then .top else .normal

def carries (a : UInt64) (r : UInt16) : Bool × Bool :=
  (decide (Multi3.cross r.toUInt64 a < Multi3.hi32 a * Multi3.lo32 r.toUInt64),
   decide (Multi3.low r.toUInt64 a < Multi3.lo32 a * Multi3.lo32 r.toUInt64))

def rounding (a : UInt64) (r : UInt16) :=
  roundMode (Multi3.low r.toUInt64 a) (Multi3.high r.toUInt64 0 a 0)

def divisionMode (a : UInt64) (r : UInt16) :=
  let n := a.toNat*r.toNat + 9999
  divMode n.toUInt64 (n/2^64).toUInt64

def capped (a : UInt64) (r : UInt16) (m : UInt64) :=
  decide (m.toNat < (a.toNat*r.toNat + 9999)/10000)

/-- Exact cost from the fee entry to the settlement cut at PC 46411. -/
def quoteCu (a : UInt64) (r : UInt16) (m : UInt64) : Nat :=
  if a = 0 then 2 else if r = 0 then 3 else
    8 + mulCu (carries a r).1 (carries a r).2 + roundCu (rounding a r) +
    divCu (divisionMode a r) (capped a r m)

/-- Exact whole-instruction CU for the fee layout, including syscalls.
The upper bound 3500 remains sufficient for every amount and schedule. -/
def feeCu (a : UInt64) (r : UInt16) (m : UInt64) : Nat :=
  2034 + quoteCu a r m + finishCu ((price a r m).toUInt64 == 0)

theorem feeCu_le (a : UInt64) (r : UInt16) (m : UInt64) : feeCu a r m ≤ 3500 := by
  have hm : ∀ c d, mulCu c d ≤ 45 := by intro c d; unfold mulCu; omega
  have hr : ∀ d, roundCu d ≤ 23 := by intro d; cases d <;> decide
  have hd : ∀ d c, divCu d c ≤ 148 := by intro d c; cases d <;> cases c <;> decide
  have hf : ∀ z, finishCu z ≤ 1203 := by intro z; cases z <;> decide
  have := hm (carries a r).1 (carries a r).2
  have := hr (rounding a r)
  have := hd (divisionMode a r) (capped a r m)
  have := hf ((price a r m).toUInt64 == 0)
  unfold feeCu quoteCu
  split
  · omega
  · split <;> omega

#trjitt_verify_axioms feeCu_le

theorem round (a m : UInt64) (hr : r.toNat ≤ 10000) (b : ByteArray) :
    let ρ := env b a r m
    let d := rounding a r
    Holds ρ (roundTests d) ∧ (ri .add lo 9999).eval ρ = x.eval ρ ∧
      (rr .add hi (.k (if d = .carry then 1 else 0))).eval ρ = y.eval ρ := by
  let ρ := env b a r m
  let l := lo.eval ρ
  let u := hi.eval ρ
  have prod : l.toNat + 2^64*u.toNat = a.toNat*r.toNat := mul_exact a hr
  have al := a.toNat_lt
  have bl := bound a hr
  have ll := l.toNat_lt
  have el : (l+9999).toNat = (l.toNat + 9999) % 2^64 := by rw [UInt64.toNat_add]; rfl
  have low : (ri .add lo 9999).eval ρ = x.eval ρ := by
    apply UInt64.toNat_inj.mp
    change (l+9999).toNat = (UInt64.ofNat (a.toNat*r.toNat+9999)).toNat
    rw [UInt64.toNat_ofNat']
    omega
  have high : (y.eval ρ).toNat = (a.toNat*r.toNat+9999)/2^64 := by
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have solve (d : Round) (h : if d = .carry then l.toNat > 18446744073709541616
      else l.toNat ≤ 18446744073709541616)
      (hh : d = .top ↔ u.toNat = 9999) :
      Holds ρ (roundTests d) ∧ (ri .add lo 9999).eval ρ = x.eval ρ ∧
        (rr .add hi (.k (if d = .carry then 1 else 0))).eval ρ = y.eval ρ := by
    refine ⟨?_,low,?_⟩
    · cases d <;> simp [roundTests,cons,nil,cmp,Cond.holds,evalJcc,evalJcc64,
        show ∀ n, (E.k n).eval ρ = n from fun _ => rfl,
        show (ri .add lo 9999).eval ρ = l+9999 from rfl,← UInt64.toNat_inj,
        UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← show u = hi.eval ρ from rfl,
        ← show l = lo.eval ρ from rfl,el] at * <;> omega
    · apply UInt64.toNat_inj.mp
      change (u+(if d = .carry then 1 else 0)).toNat = _
      rw [UInt64.toNat_add,high]
      split <;> simp_all only [↓reduceIte,UInt64.toNat_ofNat] <;> omega
  have mode : rounding a r = roundMode l u := rfl
  rw [mode]
  unfold roundMode
  split
  · exact solve .carry (by assumption) (by simp; omega)
  · split
    · exact solve .top (by simp; omega) (by simp; assumption)
    · exact solve .normal (by simp; omega) (by simp; assumption)

theorem select (a m : UInt64) (hr : r.toNat ≤ 10000) (b : ByteArray)
    (positive : a ≠ 0) (nonzero : r ≠ 0) (hc : cap.eval (env b a r m) = m) :
    let ρ := env b a r m
    let d := divisionMode a r
    let c := capped a r m
    Holds ρ (divTests d ++ [cmp .lt cap (quotient d) c]) ∧
      (if c then cap else quotient d).eval ρ = fee.eval ρ := by
  let ρ := env b a r m
  have ax : a.toNat ≠ 0 := fun h => positive (UInt64.toNat_inj.mp h)
  have rx : r.toNat ≠ 0 := fun h => nonzero (UInt16.toNat_inj.mp h)
  have lp := Nat.mul_pos (Nat.pos_of_ne_zero ax) (Nat.pos_of_ne_zero rx)
  have al := a.toNat_lt
  have bp := bound a hr
  have hy : (y.eval ρ).toNat = (a.toNat*r.toNat+9999)/2^64 := by
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have hx : (x.eval ρ).toNat = (a.toNat*r.toNat+9999)%2^64 := UInt64.toNat_ofNat'
  have num : (x.eval ρ).toNat + 2^64*(y.eval ρ).toNat = a.toNat*r.toNat+9999 := by omega
  let d := divisionMode a r
  obtain ⟨hd,eq⟩ := divide ρ (by omega) (by omega)
  change ((quotient d).eval ρ).toNat = _ at eq
  rw [num] at eq
  have hc' : cap.eval ρ = m := hc
  have priceEq : (fee.eval ρ).toNat = min m.toNat ((quotient d).eval ρ).toNat := by
    rw [eq]; exact price_nat a r m
  let c := decide (m < (quotient d).eval ρ)
  have hcapped : capped a r m = c := by
    unfold capped c
    simp only [UInt64.lt_iff_toNat_lt,eq]
  rw [hcapped]
  refine ⟨cat hd ?_,?_⟩
  · rw [cons]
    refine ⟨?_,nil _⟩
    change decide (cap.eval ρ < (quotient d).eval ρ) = c
    rw [hc']
  · apply UInt64.toNat_inj.mp
    rw [priceEq]
    unfold c
    split
    · rename_i h
      rw [hc',Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h)))]
    · rename_i h
      rw [Nat.min_eq_right (Nat.le_of_not_lt (fun u => h (decide_eq_true
        (UInt64.lt_iff_toNat_lt.mpr u))))]

theorem safe_add (a d : UInt64) (ok : a.toNat + d.toNat < 2^64) :
    decide (a+d < a) = false := by
  rw [decide_eq_false_iff_not,UInt64.lt_iff_toNat_lt,UInt64.toNat_add,Nat.mod_eq_of_lt ok]
  omega

#trjitt_verify_axioms clz_eval
#trjitt_verify_axioms long_eval
#trjitt_verify_axioms round
#trjitt_verify_axioms select
end Trjitt.Decompile.Token2022FullSpec.Fees
