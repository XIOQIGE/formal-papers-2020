module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Tropical.BigOperators

/-!
# Semirings and Abstraction Homomorphisms for Weighted Automata

This module defines the algebraic structures used in `arXiv:2001.06272`
(*Pumping lemmas for weighted automata*, Chattopadhyay–Mazowiecki–Muscholl–Riveros):

* `ENat` (`ℕ∞`) represents `ℕ_{+,×} = (ℕ ∪ {∞}, +, ·, 0, 1)`.
* `MinTropical ENat` represents `ℕ_{min,+} = (ℕ ∪ {+∞}, min, +, +∞, 0)`.
* `MaxPlusNat` wraps `MaxTropical (WithBot ℕ)` with a `CommSemiring` instance for
  `ℕ_{max,+} = (ℕ ∪ {-∞}, max, +, -∞, 0)`.
* `BoolSR` and `BoolInf` are the finite abstraction semirings `𝔹` and `𝔹_∞`, with semiring
  homomorphisms `minPlusToBool`, `maxPlusToBool`, and `natInfToBoolInf`.
-/

public section

namespace Papers.arxiv_2001_06272

/-- The max-plus semiring `ℕ_{max,+} = (ℕ ∪ {-∞}, max, +, -∞, 0)`, defined as a thin wrapper
around Mathlib's `MaxTropical (WithBot ℕ)` equipped with a `CommSemiring` instance. -/
@[ext]
structure MaxPlusNat where
  /-- Underlying `MaxTropical (WithBot ℕ)` element. -/
  toMaxTropical : MaxTropical (WithBot ℕ)
deriving DecidableEq

namespace MaxPlusNat

/-- Construct a `MaxPlusNat` element from `WithBot ℕ`. -/
def ofWithBot (x : WithBot ℕ) : MaxPlusNat := ⟨MaxTropical.trop x⟩

/-- Extract the underlying `WithBot ℕ` value. -/
def untrop (x : MaxPlusNat) : WithBot ℕ := MaxTropical.untrop x.toMaxTropical

/-- Embed a natural number into `MaxPlusNat`. -/
def ofNatVal (n : ℕ) : MaxPlusNat := ofWithBot (n : WithBot ℕ)

@[simp]
theorem untrop_ofWithBot (x : WithBot ℕ) : (ofWithBot x).untrop = x := by
  rfl

@[simp]
theorem ofWithBot_untrop (x : MaxPlusNat) : ofWithBot x.untrop = x := by
  cases x; rfl

@[simp]
theorem untrop_ofNatVal (n : ℕ) : (ofNatVal n).untrop = (n : WithBot ℕ) := by
  rfl

theorem untrop_injective : Function.Injective untrop := by
  intro a b h
  rw [← ofWithBot_untrop a, ← ofWithBot_untrop b, h]

@[simp]
theorem untrop_inj {a b : MaxPlusNat} : a.untrop = b.untrop ↔ a = b :=
  untrop_injective.eq_iff

instance instLinearOrder : LinearOrder MaxPlusNat :=
  LinearOrder.lift' untrop untrop_injective

@[simp]
theorem le_iff_untrop_le {a b : MaxPlusNat} : a ≤ b ↔ a.untrop ≤ b.untrop := by
  rfl

@[simp]
theorem lt_iff_untrop_lt {a b : MaxPlusNat} : a < b ↔ a.untrop < b.untrop := by
  rfl

instance instZero : Zero MaxPlusNat := ⟨ofWithBot ⊥⟩

instance instOne : One MaxPlusNat := ⟨ofWithBot (0 : ℕ)⟩

instance instAdd : Add MaxPlusNat := ⟨fun a b ↦ ofWithBot (max a.untrop b.untrop)⟩

instance instMul : Mul MaxPlusNat := ⟨fun a b ↦ ofWithBot (a.untrop + b.untrop)⟩

@[simp] theorem untrop_zero : (0 : MaxPlusNat).untrop = ⊥ := by rfl
@[simp] theorem untrop_one : (1 : MaxPlusNat).untrop = (0 : ℕ) := by rfl
@[simp] theorem untrop_add (a b : MaxPlusNat) : (a + b).untrop = max a.untrop b.untrop := by rfl
@[simp] theorem untrop_mul (a b : MaxPlusNat) : (a * b).untrop = a.untrop + b.untrop := by rfl

@[simp] theorem ofWithBot_bot : ofWithBot ⊥ = 0 := by rfl
@[simp] theorem ofWithBot_zero : ofWithBot (0 : WithBot ℕ) = 1 := by rfl

@[simp]
theorem ofWithBot_max (a b : WithBot ℕ) : ofWithBot (max a b) = ofWithBot a + ofWithBot b := by
  rfl

@[simp]
theorem ofWithBot_add (a b : WithBot ℕ) : ofWithBot (a + b) = ofWithBot a * ofWithBot b := by
  rfl

instance instCommSemiring : CommSemiring MaxPlusNat where
  add_assoc a b c := by
    apply untrop_injective
    simp only [untrop_add, max_assoc]
  zero_add a := by
    apply untrop_injective
    simp only [untrop_add, untrop_zero, max_eq_right bot_le]
  add_zero a := by
    apply untrop_injective
    simp only [untrop_add, untrop_zero, max_eq_left bot_le]
  add_comm a b := by
    apply untrop_injective
    simp only [untrop_add, max_comm]
  nsmul := nsmulRec
  left_distrib a b c := by
    apply untrop_injective
    simp only [untrop_mul, untrop_add, add_max]
  right_distrib a b c := by
    apply untrop_injective
    simp only [untrop_mul, untrop_add, max_add]
  zero_mul a := by
    apply untrop_injective
    simp only [untrop_mul, untrop_zero, WithBot.bot_add]
  mul_zero a := by
    apply untrop_injective
    simp only [untrop_mul, untrop_zero, WithBot.add_bot]
  mul_assoc a b c := by
    apply untrop_injective
    simp only [untrop_mul, add_assoc]
  one_mul a := by
    apply untrop_injective
    simp only [untrop_mul, untrop_one]
    exact zero_add a.untrop
  mul_one a := by
    apply untrop_injective
    simp only [untrop_mul, untrop_one]
    exact add_zero a.untrop
  mul_comm a b := by
    apply untrop_injective
    simp only [untrop_mul, add_comm]

instance instNoZeroDivisors : NoZeroDivisors MaxPlusNat where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h' : a.untrop + b.untrop = ⊥ := by
      simpa only [untrop_mul, untrop_zero] using congrArg untrop h
    rcases WithBot.add_eq_bot.mp h' with ha | hb
    · exact Or.inl (untrop_injective ha)
    · exact Or.inr (untrop_injective hb)

@[simp]
theorem add_eq_zero_iff {a b : MaxPlusNat} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [← untrop_inj, untrop_add, untrop_zero, max_eq_bot]

theorem untrop_prod {ι : Type*} (s : Finset ι) (f : ι → MaxPlusNat) :
    (∏ i ∈ s, f i).untrop = ∑ i ∈ s, (f i).untrop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, untrop_one]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, untrop_mul, ih]

theorem untrop_list_prod (l : List MaxPlusNat) :
    l.prod.untrop = (l.map untrop).sum := by
  induction l with
  | nil => simp only [List.prod_nil, List.map_nil, List.sum_nil, untrop_one]; rfl
  | cons a l ih =>
    simp [untrop_mul, ih]

theorem untrop_sum {ι : Type*} (s : Finset ι) (f : ι → MaxPlusNat) :
    (∑ i ∈ s, f i).untrop = s.sup (fun i ↦ (f i).untrop) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.sup_empty, untrop_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, untrop_add, ih]

theorem sum_eq_zero_iff {ι : Type*} {s : Finset ι} {f : ι → MaxPlusNat} :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_zero_iff, ih]
    simp

theorem untrop_pow (a : MaxPlusNat) (k : ℕ) : (a ^ k).untrop = k • a.untrop := by
  induction k with
  | zero => simp only [pow_zero, zero_nsmul, untrop_one]; rfl
  | succ k ih =>
    rw [pow_succ, untrop_mul, ih, succ_nsmul]

theorem le_sum_of_mem {ι : Type*} {s : Finset ι} {f : ι → MaxPlusNat} {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  rw [le_iff_untrop_le, untrop_sum]
  exact Finset.le_sup (f := fun j ↦ (f j).untrop) hi

theorem sum_le_iff {ι : Type*} {s : Finset ι} {f : ι → MaxPlusNat} {b : MaxPlusNat} :
    ∑ j ∈ s, f j ≤ b ↔ ∀ j ∈ s, f j ≤ b := by
  rw [le_iff_untrop_le, untrop_sum, Finset.sup_le_iff]
  rfl

theorem exists_eq_sum_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → MaxPlusNat) : ∃ i ∈ s, f i = ∑ j ∈ s, f j := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hs
  exact ⟨i, hi, le_antisymm (le_sum_of_mem hi) (sum_le_iff.mpr hmax)⟩

end MaxPlusNat

/-- The Boolean semiring `𝔹 = ({0, 1}, ∨, ∧, 0, 1)`. -/
inductive BoolSR : Type
  /-- Additive identity `0`. -/
  | zero
  /-- Multiplicative identity `1`. -/
  | one
deriving DecidableEq

namespace BoolSR

instance instFintype : Fintype BoolSR where
  elems := {.zero, .one}
  complete x := by cases x <;> simp

instance instZero : Zero BoolSR := ⟨.zero⟩
instance instOne : One BoolSR := ⟨.one⟩

/-- Boolean disjunction as semiring addition. -/
def add : BoolSR → BoolSR → BoolSR
  | .zero, x => x
  | .one, _ => .one

/-- Boolean conjunction as semiring multiplication. -/
def mul : BoolSR → BoolSR → BoolSR
  | .zero, _ => .zero
  | .one, x => x

instance instAdd : Add BoolSR := ⟨add⟩
instance instMul : Mul BoolSR := ⟨mul⟩

instance instCommSemiring : CommSemiring BoolSR where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

@[simp]
theorem add_eq_zero_iff {a b : BoolSR} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> decide

@[simp]
theorem mul_eq_zero_iff {a b : BoolSR} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  cases a <;> cases b <;> decide

@[simp]
theorem one_ne_zero' : (1 : BoolSR) ≠ 0 := by decide

theorem eq_one_iff_ne_zero {a : BoolSR} : a = 1 ↔ a ≠ 0 := by
  cases a <;> decide

theorem sum_eq_zero_iff {ι : Type*} {s : Finset ι} {f : ι → BoolSR} :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_zero_iff, ih]
    simp

theorem sum_eq_one_iff {ι : Type*} {s : Finset ι} {f : ι → BoolSR} :
    ∑ i ∈ s, f i = 1 ↔ ∃ i ∈ s, f i = 1 := by
  rw [eq_one_iff_ne_zero, ne_eq, sum_eq_zero_iff]
  push Not
  simp [← eq_one_iff_ne_zero]

end BoolSR

/-- The extended Boolean semiring `𝔹_∞ = ({0, 1, ∞}, ∨, ∧, 0, 1)` used to abstract `ℕ_{+,×}`. -/
inductive BoolInf : Type
  /-- Additive identity `0`. -/
  | zero
  /-- Multiplicative identity `1`. -/
  | one
  /-- Absorbing positive infinity `∞`. -/
  | top
deriving DecidableEq

namespace BoolInf

instance instFintype : Fintype BoolInf where
  elems := {.zero, .one, .top}
  complete x := by cases x <;> simp

instance instZero : Zero BoolInf := ⟨.zero⟩
instance instOne : One BoolInf := ⟨.one⟩

/-- Addition on `𝔹_∞`: `0` is identity, `1 + 1 = 1`, and `∞ + x = ∞`. -/
def add : BoolInf → BoolInf → BoolInf
  | .zero, x => x
  | x, .zero => x
  | .top, _ => .top
  | _, .top => .top
  | .one, .one => .one

/-- Multiplication on `𝔹_∞`: `0 * x = 0`, `1` is identity, and `∞ * ∞ = ∞`. -/
def mul : BoolInf → BoolInf → BoolInf
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .top, .top => .top

instance instAdd : Add BoolInf := ⟨add⟩
instance instMul : Mul BoolInf := ⟨mul⟩

instance instCommSemiring : CommSemiring BoolInf where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

end BoolInf

/-- Abstraction semiring homomorphism `h₁ : ℕ_{min,+} → 𝔹`, sending `+∞` (`0`) to `0` and
finite elements to `1`. -/
noncomputable def minPlusToBool : MinTropical ENat →+* BoolSR where
  toFun x := by classical exact if x = 0 then 0 else 1
  map_one' := by
    classical
    have h : (1 : MinTropical ENat) ≠ 0 := by
      intro h1
      have h2 := congrArg MinTropical.untrop h1
      simp at h2
    simp [h]
  map_mul' a b := by
    classical
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := by
          intro h
          rcases MinTropical.mul_eq_zero_iff.mp h with h1 | h2
          · exact ha h1
          · exact hb h2
        simp [ha, hb, hab]
  map_zero' := by classical simp
  map_add' a b := by
    classical
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb]
    · have hab : a + b ≠ 0 := by
        intro h
        exact ha (MinTropical.add_eq_zero_iff.mp h).1
      simp only [ha, hab, ↓reduceIte]
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]; rfl

@[simp]
theorem minPlusToBool_eq_zero_iff (x : MinTropical ENat) :
    minPlusToBool x = 0 ↔ x = 0 := by
  classical
  change (if x = 0 then (0 : BoolSR) else 1) = 0 ↔ x = 0
  split_ifs with h <;> simp [h]

@[simp]
theorem minPlusToBool_eq_one_iff (x : MinTropical ENat) :
    minPlusToBool x = 1 ↔ x ≠ 0 := by
  rw [BoolSR.eq_one_iff_ne_zero, ne_eq, minPlusToBool_eq_zero_iff]

/-- Abstraction semiring homomorphism `h₂ : ℕ_{max,+} → 𝔹`, sending `-∞` (`0`) to `0` and
finite elements to `1`. -/
def maxPlusToBool : MaxPlusNat →+* BoolSR where
  toFun x := if x = 0 then 0 else 1
  map_one' := by
    have h : (1 : MaxPlusNat) ≠ 0 := by
      intro h1
      have := congrArg MaxPlusNat.untrop h1
      simp at this
    simp only [h, ↓reduceIte]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp only [ha, zero_mul, ↓reduceIte]
    · by_cases hb : b = 0
      · simp only [hb, mul_zero, ↓reduceIte]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hb, hab, ↓reduceIte, mul_one]
  map_zero' := by simp only [↓reduceIte]
  map_add' a b := by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp only [ha, hb, add_zero, ↓reduceIte]
      · simp only [ha, hb, zero_add, ↓reduceIte]
    · have hab : a + b ≠ 0 := by
        intro h
        exact ha (MaxPlusNat.add_eq_zero_iff.mp h).1
      simp only [ha, hab, ↓reduceIte]
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte, add_zero]
      · simp only [hb, ↓reduceIte]; rfl

@[simp]
theorem maxPlusToBool_eq_zero_iff (x : MaxPlusNat) :
    maxPlusToBool x = 0 ↔ x = 0 := by
  change (if x = 0 then (0 : BoolSR) else 1) = 0 ↔ x = 0
  split_ifs with h <;> simp [h]

@[simp]
theorem maxPlusToBool_eq_one_iff (x : MaxPlusNat) :
    maxPlusToBool x = 1 ↔ x ≠ 0 := by
  rw [BoolSR.eq_one_iff_ne_zero, ne_eq, maxPlusToBool_eq_zero_iff]

/-- Abstraction semiring homomorphism `h₃ : ℕ_{+,×} → 𝔹_∞`, mapping `0 ↦ 0`, `∞ ↦ ∞`,
and nonzero finite numbers to `1`. -/
noncomputable def natInfToBoolInf : ENat →+* BoolInf where
  toFun x := by classical exact if x = 0 then .zero else if x = ⊤ then .top else .one
  map_one' := by
    classical
    have h1 : (1 : ENat) ≠ 0 := one_ne_zero
    have h2 : (1 : ENat) ≠ ⊤ := ENat.one_ne_top
    simp only [h1, h2, ↓reduceIte]
    rfl
  map_mul' a b := by
    classical
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, ↓reduceIte]
      change BoolInf.zero = (0 : BoolInf) * _
      rw [zero_mul]; rfl
    · by_cases hb0 : b = 0
      · simp only [hb0, mul_zero, ↓reduceIte]
        change BoolInf.zero = _ * (0 : BoolInf)
        rw [mul_zero]; rfl
      · by_cases hat : a = ⊤
        · subst hat
          rw [ENat.top_mul hb0]
          simp only [ENat.top_ne_zero, hb0, ↓reduceIte]
          by_cases hbt : b = ⊤
          · simp only [hbt, ↓reduceIte]; rfl
          · simp only [hbt, ↓reduceIte]; rfl
        · by_cases hbt : b = ⊤
          · subst hbt
            rw [ENat.mul_top ha0]
            simp only [ENat.top_ne_zero, ha0, hat, ↓reduceIte]; rfl
          · have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
            obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hat
            obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hbt
            have hab_t : ((m : ENat) * (n : ENat)) ≠ ⊤ := by
              rw [← ENat.natCast_mul]
              exact ENat.natCast_ne_top _
            simp only [ha0, hb0, hab0, hat, hbt, hab_t, ↓reduceIte]; rfl
  map_zero' := by classical simp only [↓reduceIte]; rfl
  map_add' a b := by
    classical
    by_cases ha0 : a = 0
    · simp only [ha0, zero_add, ↓reduceIte]
      change _ = (0 : BoolInf) + _
      rw [zero_add]
    · by_cases hb0 : b = 0
      · simp only [hb0, add_zero, ↓reduceIte]
        change _ = _ + (0 : BoolInf)
        rw [add_zero]
      · by_cases hat : a = ⊤
        · subst hat
          simp only [top_add, ENat.top_ne_zero, hb0, ↓reduceIte]
          by_cases hbt : b = ⊤
          · simp only [hbt, ↓reduceIte]; rfl
          · simp only [hbt, ↓reduceIte]; rfl
        · by_cases hbt : b = ⊤
          · subst hbt
            simp only [add_top, ENat.top_ne_zero, ha0, hat, ↓reduceIte]; rfl
          · have hab0 : a + b ≠ 0 := fun h ↦ ha0 (add_eq_zero.mp h).1
            have hab_t : a + b ≠ ⊤ := by
              intro h
              rcases ENat.add_eq_top.mp h with h1 | h2
              · exact hat h1
              · exact hbt h2
            simp only [ha0, hb0, hab0, hat, hbt, hab_t, ↓reduceIte]; rfl

@[simp]
theorem natInfToBoolInf_eq_zero_iff (x : ENat) :
    natInfToBoolInf x = 0 ↔ x = 0 := by
  classical
  change (if x = 0 then BoolInf.zero else if x = ⊤ then BoolInf.top else BoolInf.one) = 0 ↔ x = 0
  split_ifs with h1 h2
  · simp [h1]; rfl
  · constructor
    · intro h; cases h
    · intro hx; exact absurd hx h1
  · constructor
    · intro h; cases h
    · intro hx; exact absurd hx h1

@[simp]
theorem natInfToBoolInf_eq_top_iff (x : ENat) :
    natInfToBoolInf x = BoolInf.top ↔ x = ⊤ := by
  classical
  change (if x = 0 then BoolInf.zero else if x = ⊤ then BoolInf.top else BoolInf.one) =
      BoolInf.top ↔ x = ⊤
  split_ifs with h1 h2
  · simp [h1, ENat.zero_ne_top]
  · simp [h2]
  · simp [h2]

theorem natInfToBoolInf_pos_iff (x : ENat) :
    natInfToBoolInf x ≠ 0 ↔ 0 < x := by
  rw [ne_eq, natInfToBoolInf_eq_zero_iff, pos_iff_ne_zero]

end Papers.arxiv_2001_06272
