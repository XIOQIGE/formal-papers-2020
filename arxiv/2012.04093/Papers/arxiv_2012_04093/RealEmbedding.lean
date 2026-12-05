module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04093.Defs
public import Papers.arxiv_2012_04093.SemiringsAndAdjoint
public import Papers.arxiv_2012_04093.Integers
public import Papers.arxiv_2012_04093.QuotientAndRealFields
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Groupoid

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real Exponential Embedding, Groupoid Equivalence, Power Tower, and Tropical Limit

This module formalizes the real exponential embedding of `NatLevel`, `ZSquare`, and `QBox` into
`ℝ` (`9-embedding.tex` L1–166), Erratum #3 on the reversed inclusions `\mathbb{N}_{n+1} ⊂
\mathbb{N}_n` and `\mathbb{R}_{n+1} ⊂ \mathbb{R}_n`, the real hyperoperations `bullet` (`•_n`),
`eq:lebron`, the maps `ψ`, `ψ_□`, `ψ_⊠` and their equivariance and worked examples, the groupoid
category equivalence, Euler's infinite power tower convergence theorem on `(e^{-e}, e^{1/e})`, the
probability and log semirings (`eq:harris`), and the `ω → +∞` max-tropical limit. All results use
standard Lean axioms.

## Source correspondence & errata

- `9-embedding.tex` L1–166 (`def:siberia`, `eq:lebron`, `eq:inftower`, `eq:harris`);
  `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).
- Erratum #3 (`9-embedding.tex` L14–16): refutes `ℕ_n ⊆ ℕ_{n+1}` and `ℝ_n ⊆ ℝ_{n+1}` for all
  `n : ℕ`, proves the sharp descending inclusions `ℕ_{n+1} ⊂ ℕ_n` and `ℝ_{n+1} ⊂ ℝ_n`, and
  formalizes incomparability when `ω > 0` is non-integer.
-/

public section

namespace Papers.arxiv_2012_04093

open scoped Topology

/-! ### Section 1: `expOmega`, `logOmega`, and Embedded Level Sets -/
section ExpLogAndLevelSets
/-- Base-`ω` exponential `exp_ω(a) = exp(a * log ω)` on `ℝ`. -/
noncomputable def expOmega (ω a : ℝ) : ℝ := Real.exp (a * Real.log ω)
theorem expOmega_def (ω a : ℝ) : expOmega ω a = Real.exp (a * Real.log ω) := by rfl
/-- Base-`ω` logarithm `ln_ω(a) = log a / log ω` on `ℝ`. -/
noncomputable def logOmega (ω a : ℝ) : ℝ := Real.log a / Real.log ω
theorem logOmega_def (ω a : ℝ) : logOmega ω a = Real.log a / Real.log ω := by rfl
theorem expOmega_eq_rpow {ω : ℝ} (hω : 0 < ω) (a : ℝ) : expOmega ω a = ω ^ a := by
  rw [expOmega_def, Real.rpow_def_of_pos hω, mul_comm]
@[simp] theorem expOmega_zero (ω : ℝ) : expOmega ω 0 = 1 := by simp [expOmega_def]
theorem expOmega_one {ω : ℝ} (hω : 0 < ω) : expOmega ω 1 = ω := by
  rw [expOmega_def, one_mul, Real.exp_log hω]
@[simp] theorem logOmega_one (ω : ℝ) : logOmega ω 1 = 0 := by simp [logOmega_def]
theorem logOmega_self {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) : logOmega ω ω = 1 := by
  rw [logOmega_def, div_self (Real.log_ne_zero_of_pos_of_ne_one hω0 hω1)]
@[simp] theorem logOmega_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (a : ℝ) :
    logOmega ω (expOmega ω a) = a := by
  rw [logOmega_def, expOmega_def, Real.log_exp,
    mul_div_cancel_right₀ a (Real.log_ne_zero_of_pos_of_ne_one hω0 hω1)]
@[simp] theorem expOmega_logOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) {a : ℝ} (ha : 0 < a) :
    expOmega ω (logOmega ω a) = a := by
  rw [expOmega_def, logOmega_def, div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one hω0 hω1),
    Real.exp_log ha]
theorem expOmega_pos (ω a : ℝ) : 0 < expOmega ω a := Real.exp_pos _
theorem expOmega_ne_zero (ω a : ℝ) : expOmega ω a ≠ 0 := (expOmega_pos ω a).ne'
theorem expOmega_add (ω a b : ℝ) : expOmega ω (a + b) = expOmega ω a * expOmega ω b := by
  simp only [expOmega_def, add_mul, Real.exp_add]
theorem expOmega_neg (ω a : ℝ) : expOmega ω (-a) = (expOmega ω a)⁻¹ := by
  simp only [expOmega_def, neg_mul, Real.exp_neg]
theorem expOmega_injective {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) :
    Function.Injective (expOmega ω) := fun _ _ h ↦ by
  simpa [logOmega_expOmega hω0 hω1] using congrArg (logOmega ω) h
theorem expOmega_strictMono {ω : ℝ} (hω : 1 < ω) : StrictMono (expOmega ω) := fun _ _ hab ↦
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab (Real.log_pos hω))
theorem expOmega_strictAnti {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) : StrictAnti (expOmega ω) :=
  fun _ _ hab ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hab (Real.log_neg hω0 hω1))
theorem range_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) :
    Set.range (expOmega ω) = Set.Ioi 0 :=
  Set.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; exact expOmega_pos ω x,
    fun hy ↦ ⟨logOmega ω y, expOmega_logOmega hω0 hω1 hy⟩⟩
theorem iterate_expOmega_injective {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    Function.Injective ((expOmega ω)^[n]) := (expOmega_injective hω0 hω1).iterate n
theorem iterate_expOmega_strictMono {ω : ℝ} (hω : 1 < ω) (n : ℕ) :
    StrictMono ((expOmega ω)^[n]) := by
  induction n with | zero => exact strictMono_id | succ _ ih =>
    rw [Function.iterate_succ']; exact (expOmega_strictMono hω).comp ih
@[simp] theorem iterate_logOmega_iterate_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1)
    (n : ℕ) (a : ℝ) : (logOmega ω)^[n] ((expOmega ω)^[n] a) = a := by
  induction n generalizing a with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', logOmega_expOmega hω0 hω1, ih]
/-- Level-`n` real image `ℝ_n = exp_ω^n(ℝ)`. -/
noncomputable def realRSet (ω : ℝ) (n : ℕ) : Set ℝ := Set.range ((expOmega ω)^[n])
/-- Level-`n` rational image `ℚ_n = exp_ω^n(ℚ)`. -/
noncomputable def ratRSet (ω : ℝ) (n : ℕ) : Set ℝ :=
  (expOmega ω)^[n] '' Set.range (Rat.cast : ℚ → ℝ)
/-- Level-`n` integer image `ℤ_n = exp_ω^n(ℤ)`. -/
noncomputable def intRSet (ω : ℝ) (n : ℕ) : Set ℝ :=
  (expOmega ω)^[n] '' Set.range (Int.cast : ℤ → ℝ)
/-- Level-`n` natural image `ℕ_n = exp_ω^n(ℕ)`. -/
noncomputable def natRSet (ω : ℝ) (n : ℕ) : Set ℝ :=
  (expOmega ω)^[n] '' Set.range (Nat.cast : ℕ → ℝ)
private theorem mem_img_range {α : Type*} (f : α → ℝ) (ω : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ (expOmega ω)^[n] '' Set.range f ↔ ∃ a : α, (expOmega ω)^[n] (f a) = x :=
  ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩, by rintro ⟨a, rfl⟩; exact ⟨f a, ⟨a, rfl⟩, rfl⟩⟩
@[simp] theorem realRSet_zero (ω : ℝ) : realRSet ω 0 = Set.univ := by simp [realRSet]
theorem mem_realRSet_iff (ω : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ realRSet ω n ↔ ∃ y : ℝ, (expOmega ω)^[n] y = x := Iff.rfl
theorem mem_ratRSet_iff (ω : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ ratRSet ω n ↔ ∃ q : ℚ, (expOmega ω)^[n] (q : ℝ) = x := mem_img_range Rat.cast ω n x
theorem mem_intRSet_iff (ω : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ intRSet ω n ↔ ∃ k : ℤ, (expOmega ω)^[n] (k : ℝ) = x := mem_img_range Int.cast ω n x
theorem mem_natRSet_iff (ω : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ natRSet ω n ↔ ∃ k : ℕ, (expOmega ω)^[n] (k : ℝ) = x := mem_img_range Nat.cast ω n x
theorem iterate_expOmega_mem_realRSet (ω : ℝ) (n : ℕ) (x : ℝ) :
    (expOmega ω)^[n] x ∈ realRSet ω n := ⟨x, rfl⟩
theorem realRSet_succ_subset (ω : ℝ) (n : ℕ) : realRSet ω (n + 1) ⊆ realRSet ω n := by
  rintro _ ⟨y, rfl⟩; exact ⟨expOmega ω y, (Function.iterate_succ_apply (expOmega ω) n y).symm⟩
theorem iterate_expOmega_iterate_logOmega_eq_self {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1)
    {n : ℕ} {a : ℝ} (ha : a ∈ realRSet ω n) : (expOmega ω)^[n] ((logOmega ω)^[n] a) = a := by
  rcases ha with ⟨x, rfl⟩; rw [iterate_logOmega_iterate_expOmega hω0 hω1]
theorem ratRSet_subset_realRSet (ω : ℝ) (n : ℕ) : ratRSet ω n ⊆ realRSet ω n := fun _ hx ↦ by
  obtain ⟨q, rfl⟩ := (mem_ratRSet_iff ω n _).mp hx; exact ⟨(q : ℝ), rfl⟩
theorem intRSet_subset_ratRSet (ω : ℝ) (n : ℕ) : intRSet ω n ⊆ ratRSet ω n := fun _ hx ↦ by
  obtain ⟨k, rfl⟩ := (mem_intRSet_iff ω n _).mp hx; exact (mem_ratRSet_iff ω n _).mpr ⟨k, by simp⟩
theorem natRSet_subset_intRSet (ω : ℝ) (n : ℕ) : natRSet ω n ⊆ intRSet ω n := fun _ hx ↦ by
  obtain ⟨k, rfl⟩ := (mem_natRSet_iff ω n _).mp hx; exact (mem_intRSet_iff ω n _).mpr ⟨k, by simp⟩
theorem expOmega_natCast (w₀ k : ℕ) (hw : 0 < w₀) :
    expOmega (w₀ : ℝ) (k : ℝ) = ((E w₀ k : ℕ) : ℝ) := by
  rw [expOmega_eq_rpow (Nat.cast_pos.mpr hw), Real.rpow_natCast, E_eq_pow]; norm_cast
theorem iterate_expOmega_natCast (w₀ n k : ℕ) (hw : 0 < w₀) :
    (expOmega (w₀ : ℝ))^[n] (k : ℝ) = (((E w₀)^[n] k : ℕ) : ℝ) := by
  induction n generalizing k with | zero => rfl | succ _ ih =>
    simp only [Function.iterate_succ_apply, expOmega_natCast w₀ k hw, ih]
theorem natRSet_eq_cast_natLevelSet {w₀ : ℕ} (hw : 0 < w₀) (n : ℕ) :
    natRSet (w₀ : ℝ) n = Nat.cast '' natLevelSet w₀ n := by
  ext x; rw [mem_natRSet_iff, Set.mem_image]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, iterate_E_mem_natLevelSet w₀ n k,
      hk ▸ (iterate_expOmega_natCast w₀ n k hw).symm⟩,
    fun ⟨_, hk, hx⟩ ↦ let ⟨k, hk'⟩ := mem_natLevelSet_iff.mp hk
      ⟨k, by rw [iterate_expOmega_natCast w₀ n k hw, hk', hx]⟩⟩
/-- Bundled carrier subtype for `ℝ_n`. -/
@[ext] structure RealLevel (ω : ℝ) (n : ℕ) where
  /-- Underlying value. -/ val : ℝ
  /-- Membership in `realRSet ω n`. -/ mem : val ∈ realRSet ω n
/-- Bundled carrier subtype for `ℚ_n`. -/
@[ext] structure RatRLevel (ω : ℝ) (n : ℕ) where
  /-- Underlying value. -/ val : ℝ
  /-- Membership in `ratRSet ω n`. -/ mem : val ∈ ratRSet ω n
/-- Bundled carrier subtype for `ℤ_n`. -/
@[ext] structure IntRLevel (ω : ℝ) (n : ℕ) where
  /-- Underlying value. -/ val : ℝ
  /-- Membership in `intRSet ω n`. -/ mem : val ∈ intRSet ω n
/-- Bundled carrier subtype for `ℕ_n`. -/
@[ext] structure NatRLevel (ω : ℝ) (n : ℕ) where
  /-- Underlying value. -/ val : ℝ
  /-- Membership in `natRSet ω n`. -/ mem : val ∈ natRSet ω n
end ExpLogAndLevelSets

/-! ### Section 2: Erratum #3 (`9-embedding.tex` L14–16) -/
section ErratumThree
theorem iterate_expOmega_zero_notMem_realRSet_succ {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    (expOmega ω)^[n] 0 ∉ realRSet ω (n + 1) := by
  rintro ⟨y, hy⟩; rw [Function.iterate_succ_apply] at hy
  exact expOmega_ne_zero ω y (iterate_expOmega_injective hω0 hω1 n hy)
theorem iterate_expOmega_zero_notMem_natRSet_succ {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    (expOmega ω)^[n] 0 ∉ natRSet ω (n + 1) := fun h ↦
  iterate_expOmega_zero_notMem_realRSet_succ hω0 hω1 n (ratRSet_subset_realRSet ω (n + 1)
    (intRSet_subset_ratRSet ω (n + 1) (natRSet_subset_intRSet ω (n + 1) h)))
/-- Counterexample refuting `ℕ_n ⊆ ℕ_{n+1}` in `9-embedding.tex` L14 for `w₀ ≥ 2` and `n : ℕ`. -/
theorem not_natRSet_subset_succ {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    ¬ (natRSet (w₀ : ℝ) n ⊆ natRSet (w₀ : ℝ) (n + 1)) := fun hsub ↦
  iterate_expOmega_zero_notMem_natRSet_succ (by exact_mod_cast lt_of_lt_of_le (by omega) hw)
    (by exact_mod_cast (by omega : w₀ ≠ 1)) n (hsub ((mem_natRSet_iff _ n _).mpr ⟨0, by simp⟩))
/-- Counterexample refuting `ℝ_n ⊆ ℝ_{n+1}` in `9-embedding.tex` L14 for `ω > 0, ω ≠ 1`. -/
theorem not_realRSet_subset_succ {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    ¬ (realRSet ω n ⊆ realRSet ω (n + 1)) := fun hsub ↦
  iterate_expOmega_zero_notMem_realRSet_succ hω0 hω1 n
    (hsub (iterate_expOmega_mem_realRSet ω n 0))
/-- Repaired sharp strict inclusion `ℝ_{n+1} ⊂ ℝ_n` for all `0 < ω, ω ≠ 1` and `n : ℕ`. -/
theorem realRSet_succ_ssubset {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    realRSet ω (n + 1) ⊂ realRSet ω n :=
  ⟨realRSet_succ_subset ω n, not_realRSet_subset_succ hω0 hω1 n⟩
/-- Repaired sharp strict inclusion `ℕ_{n+1} ⊂ ℕ_n` for all integer bases `w₀ ≥ 2` and `n : ℕ`. -/
theorem natRSet_succ_ssubset {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    natRSet (w₀ : ℝ) (n + 1) ⊂ natRSet (w₀ : ℝ) n := by
  have hw0 : 0 < w₀ := lt_of_lt_of_le (by omega) hw
  refine ⟨?_, not_natRSet_subset_succ hw n⟩
  rw [natRSet_eq_cast_natLevelSet hw0, natRSet_eq_cast_natLevelSet hw0]
  exact Set.image_mono (natLevelSet_succ_subset w₀ n)
/-- Non-integer `ω` remark (`9-embedding.tex` L15–16): when `ω > 0` is non-integer,
neither `ℕ_n ⊆ ℕ_{n+1}` nor `ℕ_{n+1} ⊆ ℕ_n` holds for any `n : ℕ`. -/
theorem natRSet_noninteger_incomparable {ω : ℝ} (hω0 : 0 < ω)
    (hω_nonint : ω ∉ Set.range (Nat.cast : ℕ → ℝ)) (n : ℕ) :
    ¬ (natRSet ω n ⊆ natRSet ω (n + 1)) ∧ ¬ (natRSet ω (n + 1) ⊆ natRSet ω n) := by
  have hω1 : ω ≠ 1 := fun h ↦ hω_nonint ⟨1, by simp [h]⟩
  refine ⟨fun hsub ↦ iterate_expOmega_zero_notMem_natRSet_succ hω0 hω1 n
    (hsub ((mem_natRSet_iff ω n _).mpr ⟨0, by simp⟩)), fun hsub ↦ ?_⟩
  obtain ⟨k, hk⟩ := (mem_natRSet_iff ω n _).mp <| hsub ((mem_natRSet_iff ω (n + 1) _).mpr
    ⟨1, by rw [Function.iterate_succ_apply, Nat.cast_one, expOmega_one hω0]⟩)
  exact hω_nonint ⟨k, iterate_expOmega_injective hω0 hω1 n hk⟩
/-- Incomparability of integer level sets (`9-embedding.tex` L14): for every `w₀ ≥ 2` and
`n : ℕ`, neither `ℤ_n ⊆ ℤ_{n+1}` nor `ℤ_{n+1} ⊆ ℤ_n` holds. -/
theorem intRSet_incomparable {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    ¬ (intRSet (w₀ : ℝ) n ⊆ intRSet (w₀ : ℝ) (n + 1)) ∧
      ¬ (intRSet (w₀ : ℝ) (n + 1) ⊆ intRSet (w₀ : ℝ) n) := by
  have hw0 : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hw
  have hw1 : (w₀ : ℝ) ≠ 1 := by exact_mod_cast (by omega : w₀ ≠ 1)
  refine ⟨fun hsub ↦ iterate_expOmega_zero_notMem_realRSet_succ hw0 hw1 n
    (ratRSet_subset_realRSet _ _ (intRSet_subset_ratRSet _ _
      (hsub ((mem_intRSet_iff _ n _).mpr ⟨0, by simp⟩)))), fun hsub ↦ ?_⟩
  obtain ⟨k, hk⟩ := (mem_intRSet_iff (w₀ : ℝ) n _).mp <| hsub
    ((mem_intRSet_iff (w₀ : ℝ) (n + 1) _).mpr
      ⟨-1, by rw [Function.iterate_succ_apply, Int.cast_neg, Int.cast_one, expOmega_neg,
        expOmega_one hw0]⟩)
  have hkinv : (k : ℝ) = (w₀ : ℝ)⁻¹ := iterate_expOmega_injective hw0 hw1 n hk
  have hw_gt1 : (1 : ℝ) < (w₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 1 < 2) hw
  have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp (hkinv ▸ inv_pos.mpr hw0)
  have hk_lt1 : k < (1 : ℤ) := by exact_mod_cast (hkinv ▸ inv_lt_one_of_one_lt₀ hw_gt1)
  omega
/-- Incomparability of rational level sets (`9-embedding.tex` L14): for every `w₀ ≥ 2` and
`n : ℕ`, neither `ℚ_n ⊆ ℚ_{n+1}` nor `ℚ_{n+1} ⊆ ℚ_n` holds. -/
theorem ratRSet_incomparable {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    ¬ (ratRSet (w₀ : ℝ) n ⊆ ratRSet (w₀ : ℝ) (n + 1)) ∧
      ¬ (ratRSet (w₀ : ℝ) (n + 1) ⊆ ratRSet (w₀ : ℝ) n) := by
  have hw0 : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hw
  have hw1 : (w₀ : ℝ) ≠ 1 := by exact_mod_cast (by omega : w₀ ≠ 1)
  refine ⟨fun hsub ↦ iterate_expOmega_zero_notMem_realRSet_succ hw0 hw1 n
    (ratRSet_subset_realRSet _ _ (hsub ((mem_ratRSet_iff _ n _).mpr ⟨0, by simp⟩))),
    fun hsub ↦ ?_⟩
  obtain ⟨q, hq⟩ := (mem_ratRSet_iff (w₀ : ℝ) n _).mp <| hsub
    ((mem_ratRSet_iff (w₀ : ℝ) (n + 1) _).mpr ⟨(1 / (w₀ : ℚ) : ℚ), rfl⟩)
  rw [Function.iterate_succ_apply] at hq
  have hqeq : expOmega (w₀ : ℝ) (((1 / (w₀ : ℚ) : ℚ) : ℝ)) = (q : ℝ) :=
    (iterate_expOmega_injective hw0 hw1 n hq).symm
  have hrpow : (w₀ : ℝ) = (q : ℝ) ^ w₀ := by
    have hinv : (((1 / (w₀ : ℚ) : ℚ) : ℝ)) = (w₀ : ℝ)⁻¹ := by push_cast; rw [one_div]
    calc (w₀ : ℝ) = ((w₀ : ℝ) ^ (w₀ : ℝ)⁻¹) ^ (w₀ : ℝ) := by
          rw [← Real.rpow_mul hw0.le, inv_mul_cancel₀ hw0.ne', Real.rpow_one]
      _ = (expOmega (w₀ : ℝ) (((1 / (w₀ : ℚ) : ℚ) : ℝ))) ^ w₀ := by
          rw [hinv, expOmega_eq_rpow hw0, Real.rpow_natCast]
      _ = (q : ℝ) ^ w₀ := by rw [hqeq]
  have hqpow : (w₀ : ℚ) = q ^ w₀ := Rat.cast_injective (by simpa using hrpow)
  have hmul : (w₀ : ℤ) * (q.den : ℤ) ^ w₀ = q.num ^ w₀ := by
    have h1 : q ^ w₀ * (q.den : ℚ) ^ w₀ = (q.num : ℚ) ^ w₀ := by
      rw [← mul_pow, Rat.mul_den_eq_num]
    rw [← hqpow] at h1
    exact_mod_cast h1
  have hnat : w₀ * q.den ^ w₀ = q.num.natAbs ^ w₀ := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hden_pow : q.den ^ w₀ = 1 :=
    (q.reduced.pow w₀ w₀).symm.eq_one_of_dvd ⟨w₀, mul_comm w₀ (q.den ^ w₀) ▸ hnat.symm⟩
  have hnum_pow : q.num.natAbs ^ w₀ = w₀ := by rw [← hnat, hden_pow, mul_one]
  rcases le_or_gt q.num.natAbs 1 with ha | ha
  · have hle : q.num.natAbs ^ w₀ ≤ 1 := by
      calc q.num.natAbs ^ w₀ ≤ 1 ^ w₀ := Nat.pow_le_pow_left ha w₀
        _ = 1 := one_pow w₀
    omega
  · have hlt : w₀ < q.num.natAbs ^ w₀ :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha w₀)
    omega
end ErratumThree

/-! ### Section 3: Operations `•_n`, Cauchy `RBox 0`, Inverses `T_n`, and `eq:lebron` -/
section BulletAndRealFields
theorem rBoxRingEquivReal_zero_mk_add (w₀ : ℕ) [Fact (2 ≤ w₀)] (a b : CauSeq (QBox w₀ 0) abs) :
    rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk (a + b)) =
      rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk a) +
        rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk b) := by rw [← rBox_mk_add, map_add]
theorem rBoxRingEquivReal_zero_mk_mul (w₀ : ℕ) [Fact (2 ≤ w₀)] (a b : CauSeq (QBox w₀ 0) abs) :
    rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk (a * b)) =
      rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk a) *
        rBoxRingEquivReal w₀ 0 (CauSeq.Completion.mk b) := by rw [← rBox_mk_mul, map_mul]
/-- Real commutative hyperoperations `•_n` (`def:siberia`, `9-embedding.tex` L28–39). -/
noncomputable def bullet (ω : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => a + b
  | 1, a, b => a * b
  | n + 2, a, b => expOmega ω (bullet ω (n + 1) (logOmega ω a) (logOmega ω b))
@[simp] theorem bullet_zero (ω a b : ℝ) : bullet ω 0 a b = a + b := by rfl
@[simp] theorem bullet_one (ω a b : ℝ) : bullet ω 1 a b = a * b := by rfl
theorem bullet_add_two (ω : ℝ) (n : ℕ) (a b : ℝ) :
    bullet ω (n + 2) a b = expOmega ω (bullet ω (n + 1) (logOmega ω a) (logOmega ω b)) := by rfl
theorem bullet_succ_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (a b : ℝ) :
    bullet ω (n + 1) (expOmega ω a) (expOmega ω b) = expOmega ω (bullet ω n a b) := by
  rcases n with _ | _ <;> simp [bullet_add_two, expOmega_add, logOmega_expOmega hω0 hω1]
theorem bullet_iterate_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x y : ℝ) :
    bullet ω n ((expOmega ω)^[n] x) ((expOmega ω)^[n] y) = (expOmega ω)^[n] (x + y) := by
  induction n with
  | zero => simp
  | succ _ ih => simp only [Function.iterate_succ_apply', bullet_succ_expOmega hω0 hω1, ih]
theorem bullet_succ_iterate_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x y : ℝ) :
    bullet ω (n + 1) ((expOmega ω)^[n] x) ((expOmega ω)^[n] y) = (expOmega ω)^[n] (x * y) := by
  induction n with
  | zero => simp
  | succ _ ih =>
    simp only [Function.iterate_succ_apply', bullet_add_two, logOmega_expOmega hω0 hω1, ih]
/-- Canonical map sending `x : ℝ` into `RealLevel ω n`. -/
noncomputable def toRealLevel (ω : ℝ) (n : ℕ) (x : ℝ) : RealLevel ω n :=
  ⟨(expOmega ω)^[n] x, iterate_expOmega_mem_realRSet ω n x⟩
@[simp] theorem toRealLevel_val (ω : ℝ) (n : ℕ) (x : ℝ) :
    (toRealLevel ω n x).val = (expOmega ω)^[n] x := by rfl
/-- Canonical inverse map sending `a : RealLevel ω n` to `(logOmega ω)^[n] a.val`. -/
noncomputable def ofRealLevel (ω : ℝ) (n : ℕ) (a : RealLevel ω n) : ℝ := (logOmega ω)^[n] a.val
theorem ofRealLevel_def (ω : ℝ) (n : ℕ) (a : RealLevel ω n) :
    ofRealLevel ω n a = (logOmega ω)^[n] a.val := by rfl
@[simp] theorem ofRealLevel_toRealLevel {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x : ℝ) :
    ofRealLevel ω n (toRealLevel ω n x) = x := iterate_logOmega_iterate_expOmega hω0 hω1 n x
@[simp] theorem toRealLevel_ofRealLevel {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ)
    (a : RealLevel ω n) : toRealLevel ω n (ofRealLevel ω n a) = a :=
  RealLevel.ext <| iterate_expOmega_iterate_logOmega_eq_self hω0 hω1 a.mem
theorem ofRealLevel_injective {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    Function.Injective (ofRealLevel ω n) := fun _ _ h ↦ by
  simpa [toRealLevel_ofRealLevel hω0 hω1] using congrArg (toRealLevel ω n) h
/-- Additive inverse `T_n` in `(ℝ_n, •_n, •_{n+1})`. -/
noncomputable def realInvAdd (ω : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  (expOmega ω)^[n] (-((logOmega ω)^[n] a))
/-- Multiplicative inverse `T_{n+1}` in `(ℝ_n, •_n, •_{n+1})` (`9-embedding.tex` L43–45). -/
noncomputable def realInvMul (ω : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  (expOmega ω)^[n] (((logOmega ω)^[n] a)⁻¹)
@[simp] theorem realInvAdd_zero_level (ω a : ℝ) : realInvAdd ω 0 a = -a := by rfl
@[simp] theorem realInvMul_zero_level (ω a : ℝ) : realInvMul ω 0 a = a⁻¹ := by rfl
theorem realInvAdd_iterate_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x : ℝ) :
    realInvAdd ω n ((expOmega ω)^[n] x) = (expOmega ω)^[n] (-x) := by
  rw [realInvAdd, iterate_logOmega_iterate_expOmega hω0 hω1]
theorem realInvMul_iterate_expOmega {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x : ℝ) :
    realInvMul ω n ((expOmega ω)^[n] x) = (expOmega ω)^[n] x⁻¹ := by
  rw [realInvMul, iterate_logOmega_iterate_expOmega hω0 hω1]
theorem realInvAdd_succ_eq_realInvMul {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) {n : ℕ} {a : ℝ}
    (ha : a ∈ realRSet ω (n + 1)) : realInvAdd ω (n + 1) a = realInvMul ω n a := by
  rcases ha with ⟨x, rfl⟩
  rw [realInvAdd_iterate_expOmega hω0 hω1 (n + 1) x, Function.iterate_succ_apply, expOmega_neg,
    Function.iterate_succ_apply (expOmega ω) n x, realInvMul_iterate_expOmega hω0 hω1]
/-- Embedded natural element `k_n = exp_ω^n(k)` in `ℝ_n` (`9-embedding.tex` L40–42). -/
noncomputable def natRElem (ω : ℝ) (n k : ℕ) : ℝ := (expOmega ω)^[n] (k : ℝ)
/-- Union `U_{ℤ,□} = Σ n, ZSquare w₀ n`. -/
abbrev UZSquare (w₀ : ℕ) [Fact (2 ≤ w₀)] : Type := (n : ℕ) × ZSquare w₀ n
/-- Union `U_{ℚ,⊠} = Σ n, QBox w₀ n`. -/
abbrev UQBox (w₀ : ℕ) [Fact (2 ≤ w₀)] : Type := (n : ℕ) × QBox w₀ n
/-- Union `U_ℤ = ⋃ n, ℤ_n` in `ℝ`. -/
noncomputable def uIntRSet (ω : ℝ) : Set ℝ := ⋃ n : ℕ, intRSet ω n
/-- Union `U_ℚ = ⋃ n, ℚ_n` in `ℝ`. -/
noncomputable def uRatRSet (ω : ℝ) : Set ℝ := ⋃ n : ℕ, ratRSet ω n
private theorem ringEquiv_add_val {T S : Type*} [Semiring T] [Semiring S] {ω : ℝ}
    [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} (val : T → ℝ) (e : T ≃+* S) (f : S → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hf : ∀ s, val (e.symm s) = (expOmega ω)^[n] (f s))
    (a b : T) : val (a + b) = bullet ω n (val a) (val b) := by
  rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ← map_add, hf, hf, hf, hadd,
    bullet_iterate_expOmega Fact.out Fact.out]
private theorem ringEquiv_mul_val {T S : Type*} [Semiring T] [Semiring S] {ω : ℝ}
    [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} (val : T → ℝ) (e : T ≃+* S) (f : S → ℝ)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hf : ∀ s, val (e.symm s) = (expOmega ω)^[n] (f s))
    (a b : T) : val (a * b) = bullet ω (n + 1) (val a) (val b) := by
  rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ← map_mul, hf, hf, hf, hmul,
    bullet_succ_iterate_expOmega Fact.out Fact.out]
/-- Equivalence `RealLevel ω n ≃ ℝ`. -/
noncomputable def realLevelEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    RealLevel ω n ≃ ℝ where
  toFun := ofRealLevel ω n; invFun := toRealLevel ω n
  left_inv := toRealLevel_ofRealLevel Fact.out Fact.out n
  right_inv := ofRealLevel_toRealLevel Fact.out Fact.out n
noncomputable instance instFieldRealLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    Field (RealLevel ω n) := (realLevelEquiv ω n).field
noncomputable instance instLinearOrderRealLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    LinearOrder (RealLevel ω n) :=
  LinearOrder.lift' (ofRealLevel ω n) (ofRealLevel_injective Fact.out Fact.out n)
theorem RealLevel.le_iff {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealLevel ω n) : a ≤ b ↔ ofRealLevel ω n a ≤ ofRealLevel ω n b := by rfl
theorem RealLevel.lt_iff {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealLevel ω n) : a < b ↔ ofRealLevel ω n a < ofRealLevel ω n b := by rfl
/-- Canonical ring isomorphism `ℝ ≃+* RealLevel ω n` given by `(expOmega ω)^[n]`. -/
noncomputable def realLevelEquivReal (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    ℝ ≃+* RealLevel ω n := (Equiv.ringEquiv (realLevelEquiv ω n)).symm
@[simp] theorem realLevelEquivReal_apply (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ)
    (x : ℝ) : realLevelEquivReal ω n x = toRealLevel ω n x := by rfl
@[simp] theorem realLevelEquivReal_symm_apply (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ)
    (a : RealLevel ω n) : (realLevelEquivReal ω n).symm a = ofRealLevel ω n a := by rfl
noncomputable instance instIsStrictOrderedRingRealLevel
    (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) : IsStrictOrderedRing (RealLevel ω n) :=
  Function.Injective.isStrictOrderedRing (realLevelEquivReal ω n).symm (map_zero _) (map_one _)
    (map_add _) (map_mul _) (fun {a b} ↦ (RealLevel.le_iff a b).symm)
    (fun {a b} ↦ (RealLevel.lt_iff a b).symm)
theorem realLevelEquivReal_strictMono (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    StrictMono (realLevelEquivReal ω n) := fun _ _ hxy ↦ by
  rwa [RealLevel.lt_iff, realLevelEquivReal_apply, realLevelEquivReal_apply,
    ofRealLevel_toRealLevel Fact.out Fact.out, ofRealLevel_toRealLevel Fact.out Fact.out]
@[simp] theorem RealLevel.zero_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} :
    ((0 : RealLevel ω n).val) = (expOmega ω)^[n] 0 := by
  rw [← map_zero (realLevelEquivReal ω n)]; rfl
@[simp] theorem RealLevel.one_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} :
    ((1 : RealLevel ω n).val) = (expOmega ω)^[n] 1 := by
  rw [← map_one (realLevelEquivReal ω n)]; rfl
@[simp] theorem RealLevel.add_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealLevel ω n) : (a + b).val = bullet ω n a.val b.val :=
  ringEquiv_add_val RealLevel.val (realLevelEquivReal ω n).symm id (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) a b
@[simp] theorem RealLevel.mul_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealLevel ω n) : (a * b).val = bullet ω (n + 1) a.val b.val :=
  ringEquiv_mul_val RealLevel.val (realLevelEquivReal ω n).symm id (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) a b
@[simp] theorem RealLevel.neg_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a : RealLevel ω n) : (-a).val = realInvAdd ω n a.val := by
  rw [← (realLevelEquivReal ω n).apply_symm_apply a, ← map_neg]
  exact (realInvAdd_iterate_expOmega Fact.out Fact.out n _).symm
@[simp] theorem RealLevel.inv_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a : RealLevel ω n) : (a⁻¹).val = realInvMul ω n a.val := by
  rw [← (realLevelEquivReal ω n).apply_symm_apply a, ← map_inv₀]
  exact (realInvMul_iterate_expOmega Fact.out Fact.out n _).symm
/-- Equivalence `NatRLevel ω n ≃ ℕ` for `0 < ω, ω ≠ 1`. -/
noncomputable def natRLevelEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    NatRLevel ω n ≃ ℕ where
  toFun a := Nat.floor ((logOmega ω)^[n] a.val)
  invFun k := ⟨(expOmega ω)^[n] (k : ℝ), (mem_natRSet_iff ω n _).mpr ⟨k, rfl⟩⟩
  left_inv a := NatRLevel.ext <| let ⟨k, hk⟩ := (mem_natRSet_iff ω n a.val).mp a.mem
    by simp [← hk, iterate_logOmega_iterate_expOmega Fact.out Fact.out]
  right_inv k := by simp [iterate_logOmega_iterate_expOmega Fact.out Fact.out]
noncomputable instance instCommSemiringNatRLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    CommSemiring (NatRLevel ω n) := (natRLevelEquiv ω n).commSemiring
/-- Ring isomorphism `NatRLevel ω n ≃+* ℕ`. -/
noncomputable def natRLevelRingEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    NatRLevel ω n ≃+* ℕ := Equiv.ringEquiv (natRLevelEquiv ω n)
@[simp] theorem NatRLevel.add_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : NatRLevel ω n) : (a + b).val = bullet ω n a.val b.val :=
  ringEquiv_add_val NatRLevel.val (natRLevelRingEquiv ω n) Nat.cast Nat.cast_add (fun _ ↦ rfl) a b
@[simp] theorem NatRLevel.mul_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : NatRLevel ω n) : (a * b).val = bullet ω (n + 1) a.val b.val :=
  ringEquiv_mul_val NatRLevel.val (natRLevelRingEquiv ω n) Nat.cast Nat.cast_mul (fun _ ↦ rfl) a b
/-- Equivalence `IntRLevel ω n ≃ ℤ` for `0 < ω, ω ≠ 1`. -/
noncomputable def intRLevelEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    IntRLevel ω n ≃ ℤ where
  toFun a := Int.floor ((logOmega ω)^[n] a.val)
  invFun k := ⟨(expOmega ω)^[n] (k : ℝ), (mem_intRSet_iff ω n _).mpr ⟨k, rfl⟩⟩
  left_inv a := IntRLevel.ext <| let ⟨k, hk⟩ := (mem_intRSet_iff ω n a.val).mp a.mem
    by simp [← hk, iterate_logOmega_iterate_expOmega Fact.out Fact.out]
  right_inv k := by simp [iterate_logOmega_iterate_expOmega Fact.out Fact.out]
noncomputable instance instCommRingIntRLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    CommRing (IntRLevel ω n) := (intRLevelEquiv ω n).commRing
/-- Ring isomorphism `IntRLevel ω n ≃+* ℤ`. -/
noncomputable def intRLevelRingEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    IntRLevel ω n ≃+* ℤ := Equiv.ringEquiv (intRLevelEquiv ω n)
noncomputable instance instIsDomainIntRLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    IsDomain (IntRLevel ω n) :=
  Function.Injective.isDomain (intRLevelRingEquiv ω n) (intRLevelRingEquiv ω n).injective
@[simp] theorem IntRLevel.add_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : IntRLevel ω n) : (a + b).val = bullet ω n a.val b.val :=
  ringEquiv_add_val IntRLevel.val (intRLevelRingEquiv ω n) Int.cast Int.cast_add (fun _ ↦ rfl) a b
@[simp] theorem IntRLevel.mul_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : IntRLevel ω n) : (a * b).val = bullet ω (n + 1) a.val b.val :=
  ringEquiv_mul_val IntRLevel.val (intRLevelRingEquiv ω n) Int.cast Int.cast_mul (fun _ ↦ rfl) a b
/-- Equivalence `RatRLevel ω n ≃ ℚ` for `0 < ω, ω ≠ 1`. -/
noncomputable def ratRLevelEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    RatRLevel ω n ≃ ℚ where
  toFun a := Classical.choose ((mem_ratRSet_iff ω n a.val).mp a.mem)
  invFun q := ⟨(expOmega ω)^[n] (q : ℝ), (mem_ratRSet_iff ω n _).mpr ⟨q, rfl⟩⟩
  left_inv a := RatRLevel.ext (Classical.choose_spec ((mem_ratRSet_iff ω n a.val).mp a.mem))
  right_inv q := Rat.cast_injective <| iterate_expOmega_injective Fact.out Fact.out n <|
    Classical.choose_spec ((mem_ratRSet_iff ω n _).mp ((mem_ratRSet_iff ω n _).mpr ⟨q, rfl⟩))
noncomputable instance instFieldRatRLevel (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    Field (RatRLevel ω n) := (ratRLevelEquiv ω n).field
/-- Field isomorphism `RatRLevel ω n ≃+* ℚ`. -/
noncomputable def ratRLevelRingEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    RatRLevel ω n ≃+* ℚ := Equiv.ringEquiv (ratRLevelEquiv ω n)
@[simp] theorem RatRLevel.add_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RatRLevel ω n) : (a + b).val = bullet ω n a.val b.val :=
  ringEquiv_add_val RatRLevel.val (ratRLevelRingEquiv ω n) Rat.cast Rat.cast_add (fun _ ↦ rfl) a b
@[simp] theorem RatRLevel.mul_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RatRLevel ω n) : (a * b).val = bullet ω (n + 1) a.val b.val :=
  ringEquiv_mul_val RatRLevel.val (ratRLevelRingEquiv ω n) Rat.cast Rat.cast_mul (fun _ ↦ rfl) a b

/-! #### Equation `eq:lebron`: `expOmega` is exponential on `ℝ_n`, `U_ℤ`, and `U_ℚ` -/
theorem realRSet_inter_succ_nonempty (ω : ℝ) (n : ℕ) :
    (realRSet ω n ∩ realRSet ω (n + 1)).Nonempty :=
  ⟨(expOmega ω)^[n + 1] 0, realRSet_succ_subset ω n ⟨0, rfl⟩, ⟨0, rfl⟩⟩
theorem intRSet_inter_succ_nonempty (ω : ℝ) (n : ℕ) :
    (intRSet ω n ∩ intRSet ω (n + 1)).Nonempty :=
  ⟨(expOmega ω)^[n + 1] 0, (mem_intRSet_iff ω n _).mpr ⟨1, by
    rw [Function.iterate_succ_apply, expOmega_zero, Int.cast_one]⟩,
    (mem_intRSet_iff ω (n + 1) _).mpr ⟨0, by simp⟩⟩
theorem ratRSet_inter_succ_nonempty (ω : ℝ) (n : ℕ) :
    (ratRSet ω n ∩ ratRSet ω (n + 1)).Nonempty :=
  let ⟨x, h1, h2⟩ := intRSet_inter_succ_nonempty ω n
  ⟨x, intRSet_subset_ratRSet ω n h1, intRSet_subset_ratRSet ω (n + 1) h2⟩
/-- Equation `eq:lebron` (`9-embedding.tex` L57–58): on `ℝ_n ∩ ℝ_{n+1}`,
`Ad_{exp_ω^{n+1}}(•_0) = Ad_{exp_ω^n}(•_1) = •_{n+1}`. -/
theorem eq_lebron_real {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) {x y : ℝ}
    (hx : x ∈ realRSet ω n ∩ realRSet ω (n + 1))
    (hy : y ∈ realRSet ω n ∩ realRSet ω (n + 1)) :
    adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y =
        adConj ((expOmega ω)^[n]) (bullet ω 1) x y ∧
      adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y = bullet ω (n + 1) x y := by
  rcases hx.2 with ⟨a, rfl⟩; rcases hy.2 with ⟨b, rfl⟩
  rw [adConj_apply (iterate_expOmega_injective hω0 hω1 (n + 1)), bullet_zero,
    Function.iterate_succ_apply (expOmega ω) n a, Function.iterate_succ_apply (expOmega ω) n b,
    adConj_apply (iterate_expOmega_injective hω0 hω1 n), bullet_one,
    bullet_succ_iterate_expOmega hω0 hω1, ← expOmega_add, Function.iterate_succ_apply]
  exact ⟨rfl, rfl⟩
theorem eq_lebron_int {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) {x y : ℝ}
    (hx : x ∈ intRSet ω n ∩ intRSet ω (n + 1)) (hy : y ∈ intRSet ω n ∩ intRSet ω (n + 1)) :
    adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y =
        adConj ((expOmega ω)^[n]) (bullet ω 1) x y ∧
      adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y = bullet ω (n + 1) x y :=
  have m : ∀ {k z}, z ∈ intRSet ω k → z ∈ realRSet ω k := fun h ↦
    ratRSet_subset_realRSet _ _ (intRSet_subset_ratRSet _ _ h)
  eq_lebron_real hω0 hω1 n ⟨m hx.1, m hx.2⟩ ⟨m hy.1, m hy.2⟩
theorem eq_lebron_rat {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) {x y : ℝ}
    (hx : x ∈ ratRSet ω n ∩ ratRSet ω (n + 1)) (hy : y ∈ ratRSet ω n ∩ ratRSet ω (n + 1)) :
    adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y =
        adConj ((expOmega ω)^[n]) (bullet ω 1) x y ∧
      adConj ((expOmega ω)^[n + 1]) (bullet ω 0) x y = bullet ω (n + 1) x y :=
  eq_lebron_real hω0 hω1 n ⟨ratRSet_subset_realRSet _ _ hx.1, ratRSet_subset_realRSet _ _ hx.2⟩
    ⟨ratRSet_subset_realRSet _ _ hy.1, ratRSet_subset_realRSet _ _ hy.2⟩
/-- Exponentiality of `expOmega ω` on `ℝ` (`9-embedding.tex` L55–59, `eq:lebron`). -/
theorem isExponentialOn_expOmega_real {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) :
    IsExponentialOn Set.univ (bullet ω 0) (bullet ω 1) (expOmega ω) := fun n ↦ by
  simp only [Set.image_univ]
  exact ⟨realRSet_inter_succ_nonempty ω n,
    fun _ hx _ hy ↦ (eq_lebron_real hω0 hω1 n hx hy).1.symm⟩
/-- Exponentiality of `expOmega ω` on `U_ℤ` (`9-embedding.tex` L60–61). -/
theorem isExponentialOn_expOmega_int {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) :
    IsExponentialOn (Set.range (Int.cast : ℤ → ℝ)) (bullet ω 0) (bullet ω 1) (expOmega ω) :=
  fun n ↦ ⟨intRSet_inter_succ_nonempty ω n,
    fun _ hx _ hy ↦ (eq_lebron_int hω0 hω1 n hx hy).1.symm⟩
/-- Exponentiality of `expOmega ω` on `U_ℚ` (`9-embedding.tex` L60–61). -/
theorem isExponentialOn_expOmega_rat {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) :
    IsExponentialOn (Set.range (Rat.cast : ℚ → ℝ)) (bullet ω 0) (bullet ω 1) (expOmega ω) :=
  fun n ↦ ⟨ratRSet_inter_succ_nonempty ω n,
    fun _ hx _ hy ↦ (eq_lebron_rat hω0 hω1 n hx hy).1.symm⟩
end BulletAndRealFields

/-! ### Section 4: Embeddings `ψ`, `ψ_□`, `ψ_⊠`, Equivariances, and Worked Examples -/
section EmbeddingsAndEquivariance
theorem two_le_cast_pos_fact (w₀ : ℕ) [Fact (2 ≤ w₀)] : Fact (0 < (w₀ : ℝ)) :=
  ⟨by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) Fact.out⟩
theorem two_le_cast_ne_one_fact (w₀ : ℕ) [Fact (2 ≤ w₀)] : Fact ((w₀ : ℝ) ≠ 1) :=
  ⟨by exact_mod_cast (by have hw : 2 ≤ w₀ := Fact.out; omega : w₀ ≠ 1)⟩
attribute [local instance] two_le_cast_pos_fact two_le_cast_ne_one_fact
/-- Embedding `ψ` into `RBox w₀ 0` (`9-embedding.tex` L66–67). -/
noncomputable def psiRBox (w₀ : ℕ) [Fact (2 ≤ w₀)] (k : NatLevel w₀ 0) : RBox w₀ 0 :=
  CauSeq.Completion.ofRat (natToQBox w₀ 0 k)
/-- Real embedding `ψ(k) = k` on `ℕ` (`9-embedding.tex` L66–67). -/
noncomputable def psi (_w₀ k : ℕ) : ℝ := (k : ℝ)
theorem psi_def (w₀ k : ℕ) : psi w₀ k = (k : ℝ) := by rfl
theorem rBoxRingEquivReal_psiRBox (w₀ : ℕ) [Fact (2 ≤ w₀)] (k : NatLevel w₀ 0) :
    rBoxRingEquivReal w₀ 0 (psiRBox w₀ k) = psi w₀ k.val := by
  rw [psiRBox, rBoxRingEquivReal_ofRat, natToQBox_apply, ← zSquareToQBox_apply,
    qBoxRingEquivRat_zSquareToQBox, zSquareRingEquivInt_mkZ, ofNatLevel_zero, Nat.cast_zero,
    sub_zero, Rat.cast_intCast, Int.cast_natCast, ofNatLevel_def, Function.iterate_zero_apply]
  rfl
theorem psi_natLevel_eq (w₀ n : ℕ) [Fact (2 ≤ w₀)] (x : NatLevel w₀ n) :
    psi w₀ x.val = (expOmega (w₀ : ℝ))^[n] (ofNatLevel w₀ n x : ℝ) := by
  have hx : x.val = (E w₀)^[n] (ofNatLevel w₀ n x) := by
    rw [← toNatLevel_val, toNatLevel_ofNatLevel Fact.out n x]
  rw [psi_def, hx, iterate_expOmega_natCast w₀ n _ (lt_of_lt_of_le (by decide : 0 < 2) Fact.out)]
private theorem psiSquare_well_defined {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : NatLevel w₀ n × NatLevel w₀ n) (hab : zCongr w₀ n a b) :
    bullet (w₀ : ℝ) n (psi w₀ a.1.val) (realInvAdd (w₀ : ℝ) n (psi w₀ a.2.val)) =
      bullet (w₀ : ℝ) n (psi w₀ b.1.val) (realInvAdd (w₀ : ℝ) n (psi w₀ b.2.val)) := by
  have hr : (ofNatLevel w₀ n a.1 : ℝ) + ofNatLevel w₀ n b.2 =
      ofNatLevel w₀ n a.2 + ofNatLevel w₀ n b.1 := by
    have hz := congrArg (ofNatLevel w₀ n) ((zCongr_apply a b).mp hab)
    exact_mod_cast (by simpa [ofNatLevel_add] using hz)
  simp only [psi_natLevel_eq, realInvAdd_iterate_expOmega Fact.out Fact.out,
    bullet_iterate_expOmega Fact.out Fact.out]; congr 1; linarith
/-- Integer embedding `ψ_□ : U_{ℤ,□} → U_ℤ` (`9-embedding.tex` L68–71). -/
noncomputable def psiSquare (w₀ : ℕ) [Fact (2 ≤ w₀)] : UZSquare w₀ → ℝ
  | ⟨n, z⟩ => ZSquare.lift
    (fun p ↦ bullet (w₀ : ℝ) n (psi w₀ p.1.val) (realInvAdd (w₀ : ℝ) n (psi w₀ p.2.val)))
    psiSquare_well_defined z
theorem psiSquare_mkZ (w₀ n : ℕ) [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) :
    psiSquare w₀ ⟨n, mkZ x y⟩ =
      bullet (w₀ : ℝ) n (psi w₀ x.val) (realInvAdd (w₀ : ℝ) n (psi w₀ y.val)) := by
  change ZSquare.lift _ _ (mkZ x y) = _; rw [ZSquare.lift_mkZ]
theorem psiSquare_eq_iterate_expOmega (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    psiSquare w₀ ⟨n, a⟩ = (expOmega (w₀ : ℝ))^[n] (zSquareRingEquivInt w₀ n a : ℝ) := by
  induction a using ZSquare.induction_on with | _ x y =>
    rw [psiSquare_mkZ, psi_natLevel_eq, psi_natLevel_eq, realInvAdd_iterate_expOmega Fact.out
      Fact.out, bullet_iterate_expOmega Fact.out Fact.out, zSquareRingEquivInt_mkZ]
    push_cast; ring_nf
private theorem psiBox_well_defined {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ n × ZSquareNZ w₀ n) (hab : qSetoid w₀ n a b) :
    bullet (w₀ : ℝ) (n + 1) (psiSquare w₀ ⟨n, a.1⟩)
        (realInvMul (w₀ : ℝ) n (psiSquare w₀ ⟨n, a.2.1⟩)) =
      bullet (w₀ : ℝ) (n + 1) (psiSquare w₀ ⟨n, b.1⟩)
        (realInvMul (w₀ : ℝ) n (psiSquare w₀ ⟨n, b.2.1⟩)) := by
  have h : (zSquareRingEquivInt w₀ n a.1 : ℝ) * (zSquareRingEquivInt w₀ n b.2.1 : ℝ) =
      (zSquareRingEquivInt w₀ n b.1 : ℝ) * (zSquareRingEquivInt w₀ n a.2.1 : ℝ) := by
    simpa [map_mul, Int.cast_mul] using
      congrArg (fun z ↦ (zSquareRingEquivInt w₀ n z : ℝ)) ((qSetoid_apply a b).mp hab)
  have nz : ∀ z : ZSquareNZ w₀ n, (zSquareRingEquivInt w₀ n z.1 : ℝ) ≠ 0 := fun z ↦
    Int.cast_ne_zero.mpr (by simpa using (zSquareRingEquivInt w₀ n).injective.ne z.2)
  have ha2 := nz a.2; have hb2 := nz b.2
  simp only [psiSquare_eq_iterate_expOmega, realInvMul_iterate_expOmega Fact.out Fact.out,
    bullet_succ_iterate_expOmega Fact.out Fact.out]; congr 1; field_simp; linarith
/-- Rational embedding `ψ_⊠ : U_{ℚ,⊠} → U_ℚ` (`9-embedding.tex` L72–75). -/
noncomputable def psiBox (w₀ : ℕ) [Fact (2 ≤ w₀)] : UQBox w₀ → ℝ
  | ⟨n, q⟩ => QBox.lift
    (fun p ↦ bullet (w₀ : ℝ) (n + 1) (psiSquare w₀ ⟨n, p.1⟩)
      (realInvMul (w₀ : ℝ) n (psiSquare w₀ ⟨n, p.2.1⟩)))
    psiBox_well_defined q
theorem psiBox_mkQ (w₀ n : ℕ) [Fact (2 ≤ w₀)] (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    psiBox w₀ ⟨n, mkQ x y⟩ =
      bullet (w₀ : ℝ) (n + 1) (psiSquare w₀ ⟨n, x⟩)
        (realInvMul (w₀ : ℝ) n (psiSquare w₀ ⟨n, y.1⟩)) := by
  change QBox.lift _ _ (mkQ x y) = _; rw [QBox.lift_mkQ]
theorem psiBox_eq_iterate_expOmega (w₀ n : ℕ) [Fact (2 ≤ w₀)] (q : QBox w₀ n) :
    psiBox w₀ ⟨n, q⟩ = (expOmega (w₀ : ℝ))^[n] (qBoxRingEquivRat w₀ n q : ℝ) := by
  induction q using QBox.induction_on with | _ x y =>
    rw [psiBox_mkQ, psiSquare_eq_iterate_expOmega, psiSquare_eq_iterate_expOmega,
      realInvMul_iterate_expOmega Fact.out Fact.out,
      bullet_succ_iterate_expOmega Fact.out Fact.out, qBoxRingEquivRat_mkQ]; push_cast
    rw [div_eq_mul_inv]
theorem psi_base_eq (w₀ : ℕ) : psi w₀ w₀ = (w₀ : ℝ) := by rfl
theorem psi_mem_natRSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : NatLevel w₀ n) :
    psi w₀ a.val ∈ natRSet (w₀ : ℝ) n :=
  (mem_natRSet_iff (w₀ : ℝ) n _).mpr ⟨ofNatLevel w₀ n a, (psi_natLevel_eq w₀ n a).symm⟩
theorem psiSquare_mem_intRSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    psiSquare w₀ ⟨n, a⟩ ∈ intRSet (w₀ : ℝ) n :=
  (mem_intRSet_iff (w₀ : ℝ) n _).mpr
    ⟨zSquareRingEquivInt w₀ n a, (psiSquare_eq_iterate_expOmega w₀ n a).symm⟩
theorem psiBox_mem_ratRSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] (q : QBox w₀ n) :
    psiBox w₀ ⟨n, q⟩ ∈ ratRSet (w₀ : ℝ) n :=
  (mem_ratRSet_iff (w₀ : ℝ) n _).mpr
    ⟨qBoxRingEquivRat w₀ n q, (psiBox_eq_iterate_expOmega w₀ n q).symm⟩
/-- Level-`n` semiring isomorphism `NatLevel w₀ n ≃+* NatRLevel (w₀ : ℝ) n`. -/
noncomputable def psiNatEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    NatLevel w₀ n ≃+* NatRLevel (w₀ : ℝ) n :=
  (natLevelRingEquiv w₀ n).symm.trans (natRLevelRingEquiv (w₀ : ℝ) n).symm
/-- Level-`n` ring isomorphism `ZSquare w₀ n ≃+* IntRLevel (w₀ : ℝ) n`. -/
noncomputable def psiSquareEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquare w₀ n ≃+* IntRLevel (w₀ : ℝ) n :=
  (zSquareRingEquivInt w₀ n).trans (intRLevelRingEquiv (w₀ : ℝ) n).symm
/-- Level-`n` field isomorphism `QBox w₀ n ≃+* RatRLevel (w₀ : ℝ) n`. -/
noncomputable def psiBoxEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    QBox w₀ n ≃+* RatRLevel (w₀ : ℝ) n :=
  (qBoxRingEquivRat w₀ n).trans (ratRLevelRingEquiv (w₀ : ℝ) n).symm
@[simp] theorem psiNatEquiv_apply_val (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : NatLevel w₀ n) :
    (psiNatEquiv w₀ n a).val = psi w₀ a.val := by
  change (expOmega (w₀ : ℝ))^[n] (((natLevelRingEquiv w₀ n).symm a : ℕ) : ℝ) = _
  rw [natLevelRingEquiv_symm_apply, psi_natLevel_eq]
@[simp] theorem psiSquareEquiv_apply_val (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    (psiSquareEquiv w₀ n a).val = psiSquare w₀ ⟨n, a⟩ := by
  change (expOmega (w₀ : ℝ))^[n] (zSquareRingEquivInt w₀ n a : ℝ) = _
  exact (psiSquare_eq_iterate_expOmega w₀ n a).symm
@[simp] theorem psiBoxEquiv_apply_val (w₀ n : ℕ) [Fact (2 ≤ w₀)] (q : QBox w₀ n) :
    (psiBoxEquiv w₀ n q).val = psiBox w₀ ⟨n, q⟩ := by
  change (expOmega (w₀ : ℝ))^[n] (qBoxRingEquivRat w₀ n q : ℝ) = _
  exact (psiBox_eq_iterate_expOmega w₀ n q).symm

/-! #### Six Equivariance Equations (`9-embedding.tex` L84–103) -/
theorem expOmega_psi (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : NatLevel w₀ n) :
    expOmega (w₀ : ℝ) (psi w₀ a.val) = psi w₀ a.stepE.val := by
  rw [psi_def, psi_def, NatLevel.stepE_val,
    expOmega_natCast w₀ a.val (lt_of_lt_of_le (by decide : 0 < 2) Fact.out)]
private theorem zSquareRingEquivInt_stepESquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    zSquareRingEquivInt w₀ (n + 1) (stepESquare a) = zSquareRingEquivInt w₀ n a := by
  induction a using ZSquare.induction_on with | _ x y => simp only [stepESquare_mkZ,
    zSquareRingEquivInt_mkZ, ofNatLevel_def, NatLevel.stepE_val, Function.iterate_succ_apply,
    L_E Fact.out]
private theorem qBoxRingEquivRat_stepEBox {w₀ n : ℕ} [Fact (2 ≤ w₀)] (q : QBox w₀ n) :
    qBoxRingEquivRat w₀ (n + 1) (stepEBox q) = qBoxRingEquivRat w₀ n q := by
  induction q using QBox.induction_on with | _ x y =>
    rw [stepEBox_mkQ, qBoxRingEquivRat_mkQ, qBoxRingEquivRat_mkQ, stepESquareNZ_val,
      zSquareRingEquivInt_stepESquare, zSquareRingEquivInt_stepESquare]
theorem expOmega_psiSquare (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : ZSquare w₀ n) :
    expOmega (w₀ : ℝ) (psiSquare w₀ ⟨n, a⟩) = psiSquare w₀ ⟨n + 1, stepESquare a⟩ := by
  rw [psiSquare_eq_iterate_expOmega, psiSquare_eq_iterate_expOmega,
    zSquareRingEquivInt_stepESquare, Function.iterate_succ_apply']
theorem realInvAdd_psiSquare (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : ZSquare w₀ n) :
    realInvAdd (w₀ : ℝ) n (psiSquare w₀ ⟨n, a⟩) = psiSquare w₀ ⟨n, invT a⟩ := by
  rw [psiSquare_eq_iterate_expOmega, psiSquare_eq_iterate_expOmega,
    realInvAdd_iterate_expOmega Fact.out Fact.out, ← neg_eq_invT, map_neg, Int.cast_neg]
theorem expOmega_psiBox (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : QBox w₀ n) :
    expOmega (w₀ : ℝ) (psiBox w₀ ⟨n, a⟩) = psiBox w₀ ⟨n + 1, stepEBox a⟩ := by
  rw [psiBox_eq_iterate_expOmega, psiBox_eq_iterate_expOmega, qBoxRingEquivRat_stepEBox,
    Function.iterate_succ_apply']
theorem realInvAdd_psiBox (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : QBox w₀ n) :
    realInvAdd (w₀ : ℝ) n (psiBox w₀ ⟨n, a⟩) = psiBox w₀ ⟨n, -a⟩ := by
  rw [psiBox_eq_iterate_expOmega, psiBox_eq_iterate_expOmega,
    realInvAdd_iterate_expOmega Fact.out Fact.out, map_neg, Rat.cast_neg]
theorem realInvAdd_psiBox_kalimanZero (w₀ : ℕ) [Fact (2 ≤ w₀)] (a : QBox w₀ 0) :
    realInvAdd (w₀ : ℝ) 0 (psiBox w₀ ⟨0, a⟩) = psiBox w₀ ⟨0, kalimanTZero w₀ a⟩ := by
  rw [kalimanTZero_apply, realInvAdd_psiBox]
theorem realInvAdd_psiBox_kalimanSucc (w₀ m : ℕ) [Fact (2 ≤ w₀)] (a : QBox w₀ (m + 1)) :
    realInvAdd (w₀ : ℝ) (m + 1) (psiBox w₀ ⟨m + 1, a⟩) =
      match kalimanT (Sum.inr a : QBoxNZ w₀ m ⊕ QBox w₀ (m + 1)) with
      | Sum.inl b => psiBox w₀ ⟨m, b.1⟩
      | Sum.inr b => psiBox w₀ ⟨m + 1, b⟩ := by rw [kalimanT_inr, realInvAdd_psiBox]
theorem realInvMul_psiBox (w₀ : ℕ) [Fact (2 ≤ w₀)] {n : ℕ} (a : QBox w₀ n) :
    realInvMul (w₀ : ℝ) n (psiBox w₀ ⟨n, a⟩) = psiBox w₀ ⟨n, a⁻¹⟩ := by
  rw [psiBox_eq_iterate_expOmega, psiBox_eq_iterate_expOmega,
    realInvMul_iterate_expOmega Fact.out Fact.out, map_inv₀, Rat.cast_inv]
theorem realInvMul_psiBox_kaliman (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : QBoxNZ w₀ n) :
    realInvMul (w₀ : ℝ) n (psiBox w₀ ⟨n, a.1⟩) =
      match kalimanT (Sum.inl a : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) with
      | Sum.inl b => psiBox w₀ ⟨n, b.1⟩
      | Sum.inr b => psiBox w₀ ⟨n + 1, b⟩ := by rw [kalimanT_inl, realInvMul_psiBox]

/-! #### Numerical Examples and Intermediate-Level Criterion (`9-embedding.tex` L105–119) -/
private theorem zSquareRingEquivInt_natCastSquare (w₀ n k : ℕ) [Fact (2 ≤ w₀)] :
    zSquareRingEquivInt w₀ n (natCastSquare w₀ n k) = (k : ℤ) := by
  rw [natCastSquare_def, zSquareRingEquivInt_mkZ, ofNatLevel_toNatLevel Fact.out,
    @ofNatLevel_zero w₀ _ n, Nat.cast_zero, sub_zero]
private theorem natToQBox_toNatLevel_eq (w₀ n k : ℕ) [Fact (2 ≤ w₀)] :
    natToQBox w₀ n (toNatLevel w₀ n k) = (k : QBox w₀ n) := by
  rw [natToQBox_apply, ← natCastSquare_def, natCastSquare_eq_natCast, ← zSquareToQBox_apply,
    map_natCast]
theorem natToQBox_toNatLevel_ne_zero (w₀ n : ℕ) {k : ℕ} (hk : k ≠ 0) [Fact (2 ≤ w₀)] :
    natToQBox w₀ n (toNatLevel w₀ n k) ≠ 0 := by
  rw [natToQBox_toNatLevel_eq]; intro h
  exact hk (by simpa using congrArg (qBoxRingEquivRat w₀ n) h)
/-- Worked example (`9-embedding.tex` L108–111): for `w₀ = 2`, `16_{0,□}`, `4_{1,□}`, `2_{2,□}`
all map to `16 : ℝ` under `ψ_□`. -/
theorem psiSquare_example_base_two :
    let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
    psiSquare 2 ⟨0, natCastSquare 2 0 16⟩ = 16 ∧
      psiSquare 2 ⟨1, natCastSquare 2 1 4⟩ = 16 ∧
      psiSquare 2 ⟨2, natCastSquare 2 2 2⟩ = 16 := by
  let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
  simp only [psiSquare_eq_iterate_expOmega, zSquareRingEquivInt_natCastSquare, Int.cast_ofNat,
    Nat.cast_ofNat, Function.iterate_zero_apply, Function.iterate_succ_apply,
    expOmega_eq_rpow (by norm_num : (0 : ℝ) < 2)]
  norm_num
/-- Worked example (`9-embedding.tex` L113–116): for `w₀ = 4`, `2_{0,⊠}`, `T_{2,⊠}(2_{1,⊠})`, and
`T_{3,⊠}(T_{2,⊠}(2_{2,⊠}))` all map to `2 : ℝ` under `ψ_⊠`. -/
theorem psiBox_example_base_four :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    let a0 := natToQBox 4 0 (toNatLevel 4 0 2)
    let t2a1 : QBox 4 1 := match kalimanT (Sum.inl ⟨natToQBox 4 1 (toNatLevel 4 1 2),
        natToQBox_toNatLevel_ne_zero 4 1 (by decide)⟩ : QBoxNZ 4 1 ⊕ QBox 4 2) with
      | Sum.inl b => b.1 | Sum.inr _ => 0
    let t2a2 : QBox 4 2 := match kalimanT (Sum.inr (natToQBox 4 2 (toNatLevel 4 2 2)) :
        QBoxNZ 4 1 ⊕ QBox 4 2) with
      | Sum.inl _ => 0 | Sum.inr b => b
    let t3t2a2 : QBox 4 2 := match kalimanT (Sum.inl ⟨t2a2, by
        dsimp only [t2a2]; rw [kalimanT_inr]; dsimp only
        exact neg_ne_zero.mpr (natToQBox_toNatLevel_ne_zero 4 2 (by decide))⟩ :
        QBoxNZ 4 2 ⊕ QBox 4 3) with
      | Sum.inl b => b.1 | Sum.inr _ => 0
    psiBox 4 ⟨0, a0⟩ = 2 ∧ psiBox 4 ⟨1, t2a1⟩ = 2 ∧ psiBox 4 ⟨2, t3t2a2⟩ = 2 := by
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩; dsimp only
  have h4r : ∀ x : ℝ, (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) := fun x ↦ by
    rw [(by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)), ← Real.rpow_mul (by norm_num)]
  simp only [kalimanT_inr, kalimanT_inl, psiBox_eq_iterate_expOmega, natToQBox_toNatLevel_eq,
    map_inv₀, map_neg, map_natCast, Rat.cast_neg, Rat.cast_inv, Rat.cast_natCast,
    Function.iterate_zero_apply, Function.iterate_succ_apply]
  simp only [Nat.cast_ofNat, expOmega_eq_rpow (by norm_num : (0 : ℝ) < 4)]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [h4r, (by norm_num : (2 : ℝ) * (2 : ℝ)⁻¹ = 1), Real.rpow_one]
  · rw [h4r, h4r, (by norm_num : (2 : ℝ) * (-(2 : ℝ))⁻¹ = -1), Real.rpow_neg_one,
      (by norm_num : (2 : ℝ) * (2 : ℝ)⁻¹ = 1), Real.rpow_one]
/-- Criterion for the reader question (`9-embedding.tex` L118). -/
theorem psiBox_intermediate_exists_iff (w₀ : ℕ) [Fact (2 ≤ w₀)] {n r m : ℕ}
    (hnr : n ≤ r) (hrm : r ≤ m) (a : QBox w₀ n) (b : QBox w₀ m)
    (heq : psiBox w₀ ⟨n, a⟩ = psiBox w₀ ⟨m, b⟩) :
    (∃ c : QBox w₀ r, psiBox w₀ ⟨r, c⟩ = psiBox w₀ ⟨m, b⟩) ↔
      psiBox w₀ ⟨m, b⟩ ∈ ratRSet (w₀ : ℝ) r ∧
        (expOmega (w₀ : ℝ))^[m - r] (qBoxRingEquivRat w₀ m b : ℝ) ∈
          Set.range (Rat.cast : ℚ → ℝ) ∧
        (logOmega (w₀ : ℝ))^[r - n] (qBoxRingEquivRat w₀ n a : ℝ) ∈
          Set.range (Rat.cast : ℚ → ℝ) := by
  set qb : ℝ := (qBoxRingEquivRat w₀ m b : ℝ)
  have hr : (expOmega (w₀ : ℝ))^[m] qb =
      (expOmega (w₀ : ℝ))^[r] ((expOmega (w₀ : ℝ))^[m - r] qb) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hrm]
  have hlog : (logOmega (w₀ : ℝ))^[r - n] (qBoxRingEquivRat w₀ n a : ℝ) =
      (expOmega (w₀ : ℝ))^[m - r] qb := by
    rw [psiBox_eq_iterate_expOmega, psiBox_eq_iterate_expOmega, hr, ← Nat.add_sub_cancel' hnr,
      Function.iterate_add_apply] at heq
    rw [iterate_expOmega_injective Fact.out Fact.out n heq,
      iterate_logOmega_iterate_expOmega Fact.out Fact.out, Nat.add_sub_cancel' hnr]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨_, ⟨q, hq⟩, _⟩ ↦ ⟨(qBoxRingEquivRat w₀ r).symm q, by
    rw [psiBox_eq_iterate_expOmega, RingEquiv.apply_symm_apply, psiBox_eq_iterate_expOmega,
      hr, hq]⟩⟩
  have hm := hc ▸ psiBox_mem_ratRSet w₀ r c
  rw [psiBox_eq_iterate_expOmega, psiBox_eq_iterate_expOmega, hr] at hc
  have hq := iterate_expOmega_injective Fact.out Fact.out r hc
  exact ⟨hm, ⟨_, hq⟩, hlog ▸ ⟨_, hq⟩⟩
end EmbeddingsAndEquivariance

/-! ### Section 5: Groupoid Category Isomorphism (`9-embedding.tex` L120–131) -/
section GroupoidCategory
open CategoryTheory
attribute [local instance] two_le_cast_pos_fact two_le_cast_ne_one_fact
/-- Iterated upward level-shift isomorphism `QBox w₀ n ≃+* QBox w₀ (n + k)`. -/
noncomputable def qBoxShiftUp (w₀ : ℕ) [Fact (2 ≤ w₀)] (n : ℕ) :
    ∀ k : ℕ, QBox w₀ n ≃+* QBox w₀ (n + k)
  | 0 => RingEquiv.refl _
  | k + 1 => (qBoxShiftUp w₀ n k).trans (stepEBoxRingEquiv w₀ (n + k))
theorem qBoxShiftUp_compat_rat {w₀ : ℕ} [Fact (2 ≤ w₀)] (n k : ℕ) (a : QBox w₀ n) :
    qBoxRingEquivRat w₀ (n + k) (qBoxShiftUp w₀ n k a) = qBoxRingEquivRat w₀ n a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qBoxShiftUp, RingEquiv.trans_apply, stepEBoxRingEquiv_apply]
    exact (qBoxRingEquivRat_stepEBox _).trans ih
/-- Canonical transport isomorphism `QBox w₀ n ≃+* QBox w₀ m` via `stepEBox` and `stepLBox`. -/
noncomputable def qBoxShift (w₀ : ℕ) [Fact (2 ≤ w₀)] (n m : ℕ) : QBox w₀ n ≃+* QBox w₀ m :=
  (qBoxRingEquivRat w₀ n).trans (qBoxRingEquivRat w₀ m).symm
theorem qBoxShift_add_left (w₀ n k : ℕ) [Fact (2 ≤ w₀)] :
    qBoxShift w₀ n (n + k) = qBoxShiftUp w₀ n k := by
  ext a; apply (qBoxRingEquivRat w₀ (n + k)).injective
  rw [qBoxShift, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, qBoxShiftUp_compat_rat]
theorem qBoxShift_add_right (w₀ n k : ℕ) [Fact (2 ≤ w₀)] :
    qBoxShift w₀ (n + k) n = (qBoxShiftUp w₀ n k).symm := by
  ext a; apply (qBoxRingEquivRat w₀ n).injective
  rw [qBoxShift, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    ← qBoxShiftUp_compat_rat n k ((qBoxShiftUp w₀ n k).symm a), RingEquiv.apply_symm_apply]
/-- Object type of the groupoid of rational exponential fields `{(ℚ_{n,⊠}, ⊕_{n,⊠}, ⊗_{n,⊠})}`. -/
@[ext] structure QBoxGroupoid (w₀ : ℕ) where
  /-- Exponential level index `n ∈ ℕ`. -/ level : ℕ
/-- Morphism in `QBoxGroupoid w₀`, a field isomorphism `QBox w₀ X.level ≃+* QBox w₀ Y.level`. -/
@[ext] structure QBoxHom (w₀ : ℕ) [Fact (2 ≤ w₀)] (X Y : QBoxGroupoid w₀) where
  /-- Underlying field isomorphism. -/ map : QBox w₀ X.level ≃+* QBox w₀ Y.level
noncomputable instance instGroupoidQBoxGroupoid (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    CategoryTheory.Groupoid (QBoxGroupoid w₀) where
  Hom X Y := QBoxHom w₀ X Y
  id _ := ⟨RingEquiv.refl _⟩; comp f g := ⟨f.map.trans g.map⟩; inv f := ⟨f.map.symm⟩
  id_comp _ := QBoxHom.ext (RingEquiv.ext fun _ ↦ rfl)
  comp_id _ := QBoxHom.ext (RingEquiv.ext fun _ ↦ rfl)
  assoc _ _ _ := QBoxHom.ext (RingEquiv.ext fun _ ↦ rfl)
  inv_comp f := QBoxHom.ext (RingEquiv.ext fun a ↦ f.map.apply_symm_apply a)
  comp_inv f := QBoxHom.ext (RingEquiv.ext fun a ↦ f.map.symm_apply_apply a)
theorem qBoxHom_eq {w₀ : ℕ} [Fact (2 ≤ w₀)] {X Y : QBoxGroupoid w₀} (f g : X ⟶ Y) : f = g :=
  QBoxHom.ext <| RingEquiv.ext fun a ↦ by
    have ha : a = ((qBoxRingEquivRat w₀ X.level a : ℚ) : QBox w₀ X.level) :=
      (qBoxRingEquivRat w₀ X.level).injective (by simp)
    change f.map a = g.map a; rw [ha, map_ratCast f.map, map_ratCast g.map]
/-- Morphism `E_⊠^m : n ⟶ n + m` in `QBoxGroupoid w₀`. -/
noncomputable def qBoxHomE (w₀ n m : ℕ) [Fact (2 ≤ w₀)] : (⟨n⟩ : QBoxGroupoid w₀) ⟶ ⟨n + m⟩ :=
  ⟨qBoxShiftUp w₀ n m⟩
/-- Morphism `L_⊠^m : n + m ⟶ n` in `QBoxGroupoid w₀`. -/
noncomputable def qBoxHomL (w₀ n m : ℕ) [Fact (2 ≤ w₀)] : (⟨n + m⟩ : QBoxGroupoid w₀) ⟶ ⟨n⟩ :=
  ⟨(qBoxShiftUp w₀ n m).symm⟩
/-- Canonical level-shift isomorphism `RatRLevel ω n ≃+* RatRLevel ω m`. -/
noncomputable def ratRLevelShift (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n m : ℕ) :
    RatRLevel ω n ≃+* RatRLevel ω m :=
  (ratRLevelRingEquiv ω n).trans (ratRLevelRingEquiv ω m).symm
theorem ratRLevelShift_apply_le (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] {n m : ℕ} (h : n ≤ m)
    (a : RatRLevel ω n) : (ratRLevelShift ω n m a).val = (expOmega ω)^[m - n] a.val := by
  have ha : (expOmega ω)^[n] ((ratRLevelRingEquiv ω n a : ℚ) : ℝ) = a.val :=
    congrArg RatRLevel.val ((ratRLevelRingEquiv ω n).symm_apply_apply a)
  change (expOmega ω)^[m] ((ratRLevelRingEquiv ω n a : ℚ) : ℝ) = _
  rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel h]
theorem ratRLevelShift_apply_ge (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] {n m : ℕ} (h : m < n)
    (a : RatRLevel ω n) : (ratRLevelShift ω n m a).val = (logOmega ω)^[n - m] a.val := by
  let q : ℝ := (ratRLevelRingEquiv ω n a : ℚ)
  have ha : (expOmega ω)^[n] q = a.val :=
    congrArg RatRLevel.val ((ratRLevelRingEquiv ω n).symm_apply_apply a)
  change (expOmega ω)^[m] q = _; rw [← ha, congrArg (fun k ↦ (expOmega ω)^[k] q)
    (Nat.sub_add_cancel h.le).symm, Function.iterate_add_apply,
    iterate_logOmega_iterate_expOmega Fact.out Fact.out]
/-- Object type of the groupoid of real-embedded rational fields `{(ℚ_n, •_n, •_{n+1})}`. -/
@[ext] structure QRatRealGroupoid (ω : ℝ) where
  /-- Exponential level index `n ∈ ℕ`. -/ level : ℕ
/-- Morphism in `QRatRealGroupoid ω`, a field isomorphism between level fields. -/
@[ext] structure QRatRealHom (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)]
    (X Y : QRatRealGroupoid ω) where
  /-- Underlying field isomorphism. -/ map : RatRLevel ω X.level ≃+* RatRLevel ω Y.level
noncomputable instance instGroupoidQRatRealGroupoid (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    CategoryTheory.Groupoid (QRatRealGroupoid ω) where
  Hom X Y := QRatRealHom ω X Y
  id _ := ⟨RingEquiv.refl _⟩; comp f g := ⟨f.map.trans g.map⟩; inv f := ⟨f.map.symm⟩
  id_comp _ := QRatRealHom.ext (RingEquiv.ext fun _ ↦ rfl)
  comp_id _ := QRatRealHom.ext (RingEquiv.ext fun _ ↦ rfl)
  assoc _ _ _ := QRatRealHom.ext (RingEquiv.ext fun _ ↦ rfl)
  inv_comp f := QRatRealHom.ext (RingEquiv.ext fun a ↦ f.map.apply_symm_apply a)
  comp_inv f := QRatRealHom.ext (RingEquiv.ext fun a ↦ f.map.symm_apply_apply a)
theorem qRatRealHom_eq {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {X Y : QRatRealGroupoid ω}
    (f g : X ⟶ Y) : f = g :=
  QRatRealHom.ext <| RingEquiv.ext fun a ↦ by
    have ha : a = ((ratRLevelRingEquiv ω X.level a : ℚ) : RatRLevel ω X.level) :=
      (ratRLevelRingEquiv ω X.level).injective (by simp)
    change f.map a = g.map a; rw [ha, map_ratCast f.map, map_ratCast g.map]
/-- Morphism `exp_ω^m : n ⟶ n + m` in `QRatRealGroupoid ω`. -/
noncomputable def qRatRealHomExp (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n m : ℕ) :
    (⟨n⟩ : QRatRealGroupoid ω) ⟶ ⟨n + m⟩ := ⟨ratRLevelShift ω n (n + m)⟩
/-- Morphism `log_ω^m : n + m ⟶ n` in `QRatRealGroupoid ω`. -/
noncomputable def qRatRealHomLog (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n m : ℕ) :
    (⟨n + m⟩ : QRatRealGroupoid ω) ⟶ ⟨n⟩ := ⟨ratRLevelShift ω (n + m) n⟩
theorem qRatRealHomExp_apply (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n m : ℕ)
    (a : RatRLevel ω n) : ((qRatRealHomExp ω n m).map a).val = (expOmega ω)^[m] a.val :=
  (ratRLevelShift_apply_le ω (Nat.le_add_right n m) a).trans (by rw [Nat.add_sub_cancel_left])
theorem qRatRealHomLog_apply (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n m : ℕ)
    (a : RatRLevel ω (n + m)) : ((qRatRealHomLog ω n m).map a).val = (logOmega ω)^[m] a.val := by
  rcases m with _ | m
  · exact (ratRLevelShift_apply_le ω le_rfl a).trans (by simp)
  · exact (ratRLevelShift_apply_ge ω (Nat.lt_add_of_pos_right (Nat.succ_pos m)) a).trans
      (by rw [Nat.add_sub_cancel_left])
/-- Functor `QBoxGroupoid w₀ ⥤ QRatRealGroupoid (w₀ : ℝ)` mediated on objects by `psiBoxEquiv`. -/
@[expose] noncomputable def psiBoxFunctor (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    QBoxGroupoid w₀ ⥤ QRatRealGroupoid (w₀ : ℝ) where
  obj X := ⟨X.level⟩; map_id _ := qRatRealHom_eq _ _; map_comp _ _ := qRatRealHom_eq _ _
  map {X Y} f := ⟨((psiBoxEquiv w₀ X.level).symm.trans f.map).trans (psiBoxEquiv w₀ Y.level)⟩
/-- Inverse functor `QRatRealGroupoid (w₀ : ℝ) ⥤ QBoxGroupoid w₀`. -/
@[expose] noncomputable def psiBoxInvFunctor (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    QRatRealGroupoid (w₀ : ℝ) ⥤ QBoxGroupoid w₀ where
  obj X := ⟨X.level⟩; map_id _ := qBoxHom_eq _ _; map_comp _ _ := qBoxHom_eq _ _
  map {X Y} g := ⟨((psiBoxEquiv w₀ X.level).trans g.map).trans (psiBoxEquiv w₀ Y.level).symm⟩
theorem psiBoxFunctor_comp_inv (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    psiBoxFunctor w₀ ⋙ psiBoxInvFunctor w₀ = CategoryTheory.Functor.id _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ qBoxHom_eq _ _
theorem psiBoxInvFunctor_comp_functor (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    psiBoxInvFunctor w₀ ⋙ psiBoxFunctor w₀ = CategoryTheory.Functor.id _ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ qRatRealHom_eq _ _
theorem psiBoxFunctor_map_qBoxHomE (w₀ n m : ℕ) [Fact (2 ≤ w₀)] :
    (psiBoxFunctor w₀).map (qBoxHomE w₀ n m) = qRatRealHomExp (w₀ : ℝ) n m := qRatRealHom_eq _ _
theorem psiBoxFunctor_map_qBoxHomL (w₀ n m : ℕ) [Fact (2 ≤ w₀)] :
    (psiBoxFunctor w₀).map (qBoxHomL w₀ n m) = qRatRealHomLog (w₀ : ℝ) n m := qRatRealHom_eq _ _
/-- Equivalence of groupoid categories `QBoxGroupoid w₀ ≌ QRatRealGroupoid (w₀ : ℝ)`. -/
noncomputable def qBoxGroupoidEquiv (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    QBoxGroupoid w₀ ≌ QRatRealGroupoid (w₀ : ℝ) where
  functor := psiBoxFunctor w₀; inverse := psiBoxInvFunctor w₀
  unitIso := NatIso.ofComponents (fun _ ↦ .refl _) fun _ ↦ qBoxHom_eq _ _
  counitIso := NatIso.ofComponents (fun _ ↦ .refl _) fun _ ↦ qRatRealHom_eq _ _
  functor_unitIso_comp _ := qRatRealHom_eq _ _
end GroupoidCategory

/-! ### Section 6: Euler Infinite Power Tower (`9-embedding.tex` L140–151, `eq:inftower`) -/

section InfinitePowerTower
/-- Finite power tower sequence `x ↦ exp_x^n(x)` (`eq:inftower`). -/
noncomputable def infPowerTowerSeq (x : ℝ) (n : ℕ) : ℝ := (expOmega x)^[n] x
@[simp] theorem infPowerTowerSeq_zero (x : ℝ) : infPowerTowerSeq x 0 = x := by rfl
@[simp] theorem infPowerTowerSeq_succ (x : ℝ) (n : ℕ) :
    infPowerTowerSeq x (n + 1) = expOmega x (infPowerTowerSeq x n) :=
  Function.iterate_succ_apply' (expOmega x) n x
/-- Infinite power tower `h(x) = lim_{n → ∞} exp_x^n(x)` (`eq:inftower`). -/
noncomputable def infPowerTower (x : ℝ) : ℝ := Filter.limUnder Filter.atTop (infPowerTowerSeq x)
theorem exp_neg_exp_one_eq :
    Real.exp (-Real.exp 1) = Real.exp (realInvAdd 1 0 (Real.exp 1)) := by rfl
theorem exp_exp_neg_one_eq :
    Real.exp (Real.exp (-1)) = Real.exp (realInvMul 1 0 (Real.exp 1)) := by
  rw [realInvMul_zero_level, Real.exp_neg]
private theorem continuous_expOmega (x : ℝ) : Continuous (expOmega x) :=
  Real.continuous_exp.comp (continuous_id.mul continuous_const)
private theorem tendsto_infPowerTowerSeq_ge_one {x : ℝ}
    (hx1 : 1 ≤ x) (hx2 : x < Real.exp (Real.exp (-1))) :
    Filter.Tendsto (infPowerTowerSeq x) Filter.atTop (𝓝 (infPowerTower x)) ∧
      expOmega x (infPowerTower x) = infPowerTower x := by
  rcases eq_or_lt_of_le hx1 with rfl | h1x
  · have hc : infPowerTowerSeq 1 = fun _ ↦ 1 := funext fun n ↦ by
      induction n with | zero => rfl | succ _ ih => simp [infPowerTowerSeq_succ, ih, expOmega_def]
    have ht : Filter.Tendsto (infPowerTowerSeq 1) Filter.atTop (𝓝 1) := hc ▸ tendsto_const_nhds
    have hlim : infPowerTower 1 = 1 := ht.limUnder_eq
    exact ⟨hlim.symm ▸ ht, by simp [hlim, expOmega_def]⟩
  · have hmono : Monotone (infPowerTowerSeq x) := monotone_nat_of_le_succ fun n ↦ by
      induction n with
      | zero => simpa [infPowerTowerSeq, expOmega_one (lt_trans zero_lt_one h1x)] using
          (expOmega_strictMono h1x).monotone h1x.le
      | succ _ ih =>
        simpa only [infPowerTowerSeq_succ] using (expOmega_strictMono h1x).monotone ih
    have hmul_lt : Real.exp 1 * Real.log x < 1 := by
      have hlog : Real.log x < Real.exp (-1) := by
        rwa [← Real.exp_lt_exp, Real.exp_log (lt_trans zero_lt_one h1x)]
      simpa [← Real.exp_add] using mul_lt_mul_of_pos_left hlog (Real.exp_pos 1)
    have hbdd : ∀ n, infPowerTowerSeq x n ≤ Real.exp 1 := fun n ↦ by
      induction n with
      | zero => exact (lt_trans hx2 (by rw [Real.exp_lt_exp, Real.exp_lt_one_iff]; linarith)).le
      | succ _ ih =>
        rw [infPowerTowerSeq_succ]
        exact (lt_of_le_of_lt ((expOmega_strictMono h1x).monotone ih)
          (by rw [expOmega_def, Real.exp_lt_exp]; exact hmul_lt)).le
    have ht := tendsto_atTop_ciSup hmono ⟨Real.exp 1, Set.forall_mem_range.mpr hbdd⟩
    have hlim : infPowerTower x = ⨆ n, infPowerTowerSeq x n := ht.limUnder_eq
    rw [← hlim] at ht
    have ht2 := ht.comp (Filter.tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, infPowerTowerSeq_succ] at ht2
    exact ⟨ht, tendsto_nhds_unique ((continuous_expOmega x).continuousAt.tendsto.comp ht) ht2⟩
private noncomputable def eulerAuxPhi (s : ℝ) : ℝ :=
  Real.log (s / Real.sinh s) + s * Real.cosh s / Real.sinh s
private theorem eulerAuxPhi_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt eulerAuxPhi
      ((Real.sinh s ^ 2 - s ^ 2 * (Real.cosh s ^ 2 - Real.sinh s ^ 2)) /
        (s * Real.sinh s ^ 2)) s := by
  have hsh := (Real.sinh_pos_iff.mpr hs).ne'
  refine ((((hasDerivAt_id s).div (Real.hasDerivAt_sinh s) hsh).log
    (div_ne_zero hs.ne' hsh)).add (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).div
      (Real.hasDerivAt_sinh s) hsh)).congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, id_eq]; field_simp; ring
private theorem eulerAuxPhi_pos_gt_one {t : ℝ} (ht : 0 < t) : 1 < eulerAuxPhi t := by
  have hsinh_gt : ∀ {s : ℝ}, 0 < s → s < Real.sinh s := fun {s} hs ↦ by
    have h := Real.sinh_lt_self_iff.mpr (neg_lt_zero.mpr hs); rw [Real.sinh_neg] at h; linarith
  have hderiv : ∀ s ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv eulerAuxPhi s := fun s hs ↦ by
    rw [interior_Ioi] at hs; change 0 < s at hs
    rw [(eulerAuxPhi_hasDerivAt hs).deriv, Real.cosh_sq_sub_sinh_sq, mul_one]
    exact div_pos (sub_pos.mpr (sq_lt_sq' (by linarith [hsinh_gt hs]) (hsinh_gt hs)))
      (mul_pos hs (sq_pos_of_pos (Real.sinh_pos_iff.mpr hs)))
  have hstrict := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hs ↦ (eulerAuxPhi_hasDerivAt hs).continuousAt.continuousWithinAt) hderiv
  have ht_inv : Filter.Tendsto (fun s : ℝ ↦ s / Real.sinh s) (𝓝[>] 0) (𝓝 1) := by
    have hslope : Filter.Tendsto (fun s : ℝ ↦ Real.sinh s / s) (𝓝[≠] 0) (𝓝 1) := by
      have h : Filter.Tendsto (fun s ↦ slope Real.sinh 0 s) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Real.cosh_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
      simpa [slope_def_field, Real.sinh_zero] using h
    simpa only [inv_div, inv_one] using (hslope.inv₀ one_ne_zero).mono_left
      (nhdsWithin_mono 0 fun _ (h : _ ∈ Set.Ioi 0) ↦ ne_of_gt h)
  have ht_phi : Filter.Tendsto eulerAuxPhi (𝓝[>] 0) (𝓝 1) := by
    change Filter.Tendsto (fun s ↦ Real.log (s / Real.sinh s) + s * Real.cosh s / Real.sinh s)
      (𝓝[>] 0) (𝓝 1)
    simpa [div_mul_eq_mul_div, Real.log_one, Real.cosh_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp ht_inv).add (ht_inv.mul
        ((Real.continuous_cosh.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))))
  have ht2 : 0 < t / 2 := half_pos ht
  exact lt_of_le_of_lt (le_of_tendsto ht_phi (by
    filter_upwards [Ioo_mem_nhdsGT ht2] with u hu; exact (hstrict hu.1 ht2 hu.2).le))
    (hstrict ht2 ht (half_lt_self ht))
private theorem tendsto_infPowerTowerSeq_lt_one {x : ℝ}
    (hx1 : Real.exp (-Real.exp 1) < x) (hx2 : x < 1) :
    Filter.Tendsto (infPowerTowerSeq x) Filter.atTop (𝓝 (infPowerTower x)) ∧
      expOmega x (infPowerTower x) = infPowerTower x := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx1
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx2
  have hanti : StrictAnti (expOmega x) := expOmega_strictAnti hx0 hx2
  have h01 : ∀ n, infPowerTowerSeq x n ∈ Set.Ioo 0 1 := fun n ↦ by
    induction n with | zero => exact ⟨hx0, hx2⟩ | succ _ ih =>
      rw [infPowerTowerSeq_succ, expOmega_def]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ih.1 hlog_neg)⟩
  have hstep : ∀ {y : ℝ}, y < 1 → x < expOmega x y := fun hy ↦ by
    rw [expOmega_def, ← Real.exp_log hx0, Real.exp_lt_exp]
    simpa using mul_lt_mul_of_neg_right hy hlog_neg
  let evenS : ℕ → ℝ := fun k ↦ infPowerTowerSeq x (2 * k)
  let oddS : ℕ → ℝ := fun k ↦ infPowerTowerSeq x (2 * k + 1)
  have heven_step : ∀ k, evenS k < evenS (k + 1) := fun k ↦ by
    induction k with | zero => exact hstep (h01 1).2 | succ _ ih =>
      simp only [evenS, Nat.mul_add, infPowerTowerSeq_succ] at ih ⊢; exact hanti (hanti ih)
  have hodd_step : ∀ k, oddS (k + 1) < oddS k := fun k ↦ by
    dsimp only [oddS]
    rw [infPowerTowerSeq_succ, infPowerTowerSeq_succ]; exact hanti (heven_step k)
  have heven_lt_odd : ∀ k, evenS k < oddS k := fun k ↦ by
    induction k with | zero => exact hstep hx2 | succ _ ih =>
      simp only [evenS, oddS, Nat.mul_add, infPowerTowerSeq_succ] at ih ⊢; exact hanti (hanti ih)
  have heb : BddAbove (Set.range evenS) := ⟨1, Set.forall_mem_range.mpr fun k ↦ (h01 _).2.le⟩
  have hob : BddBelow (Set.range oddS) := ⟨0, Set.forall_mem_range.mpr fun k ↦ (h01 _).1.le⟩
  let α : ℝ := ⨆ k, evenS k; let β : ℝ := ⨅ k, oddS k
  have htE : Filter.Tendsto evenS Filter.atTop (𝓝 α) :=
    tendsto_atTop_ciSup (strictMono_nat_of_lt_succ heven_step).monotone heb
  have htO : Filter.Tendsto oddS Filter.atTop (𝓝 β) :=
    tendsto_atTop_ciInf (strictAnti_nat_of_succ_lt hodd_step).antitone hob
  have hα_pos : 0 < α := lt_of_lt_of_le (h01 0).1 (le_ciSup heb 0)
  have hα_le_β : α ≤ β :=
    le_of_tendsto_of_tendsto htE htO (Filter.Eventually.of_forall fun k ↦ (heven_lt_odd k).le)
  have hβ_eq : expOmega x α = β := tendsto_nhds_unique (by
    simpa [evenS, Function.comp_def, ← infPowerTowerSeq_succ] using
      (continuous_expOmega x).continuousAt.tendsto.comp htE) htO
  have hodd_succ : expOmega x ∘ oddS = fun k ↦ evenS (k + 1) := funext fun k ↦ by
    dsimp only [Function.comp_apply, oddS, evenS]; rw [← infPowerTowerSeq_succ, Nat.mul_add]
  have hcomp := (continuous_expOmega x).continuousAt.tendsto.comp htO
  rw [hodd_succ] at hcomp
  have hα_eq : expOmega x β = α :=
    tendsto_nhds_unique hcomp (htE.comp (Filter.tendsto_add_atTop_nat 1))
  have hα_eq_β : α = β := by
    by_contra hne
    have hα_lt_β : α < β := lt_of_le_of_ne hα_le_β hne
    have hβ_pos : 0 < β := lt_trans hα_pos hα_lt_β
    set c : ℝ := -Real.log x
    have hc_pos : 0 < c := neg_pos.mpr hlog_neg
    have hc_lt_e : c < Real.exp 1 := by
      have h := Real.log_lt_log (Real.exp_pos _) hx1; rw [Real.log_exp] at h; linarith
    have hlogα : Real.log α = -c * β := by rw [← hα_eq, expOmega_def, Real.log_exp]; ring
    have hlogβ : Real.log β = -c * α := by rw [← hβ_eq, expOmega_def, Real.log_exp]; ring
    set t : ℝ := (Real.log β - Real.log α) / 2; set u : ℝ := (Real.log α + Real.log β) / 2
    have ht_pos : 0 < t := div_pos (sub_pos.mpr (Real.log_lt_log hα_pos hα_lt_β)) two_pos
    have hβ_exp : β = Real.exp u * Real.exp t := by
      rw [← Real.exp_add, (by dsimp only [u, t]; ring : u + t = Real.log β), Real.exp_log hβ_pos]
    have hα_exp : α = Real.exp u * Real.exp (-t) := by
      rw [← Real.exp_add, ← sub_eq_add_neg, (by dsimp only [u, t]; ring : u - t = Real.log α),
        Real.exp_log hα_pos]
    have hsh_ne : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht_pos).ne'
    have h2t : 2 * t = 2 * (c * Real.exp u) * Real.sinh t := by
      conv_lhs => dsimp only [t]; rw [hlogα, hlogβ, hβ_exp, hα_exp]
      rw [Real.sinh_eq]; ring
    have hcexp_u : c * Real.exp u = t / Real.sinh t := by field_simp; linarith
    have hu_eq : u = -(t * Real.cosh t / Real.sinh t) := by
      have h2u : 2 * u = -2 * (c * Real.exp u) * Real.cosh t := by
        conv_lhs => dsimp only [u]; rw [hlogα, hlogβ, hβ_exp, hα_exp]
        rw [Real.cosh_eq]; ring
      rw [hcexp_u] at h2u; field_simp at h2u ⊢; linarith
    have hphi : eulerAuxPhi t = Real.log c := by
      have hl := congrArg Real.log hcexp_u
      rw [Real.log_mul hc_pos.ne' (Real.exp_pos u).ne', Real.log_exp, hu_eq] at hl
      rw [eulerAuxPhi, ← hl]; ring
    have hlc : Real.log c < 1 := by simpa [Real.log_exp] using Real.log_lt_log hc_pos hc_lt_e
    linarith [eulerAuxPhi_pos_gt_one ht_pos]
  rw [← hα_eq_β] at htO
  have ht_all : Filter.Tendsto (infPowerTowerSeq x) Filter.atTop (𝓝 α) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htE ε hε
      let ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htO ε hε
      ⟨2 * max N₁ N₂, fun n hn ↦ let ⟨k, hk⟩ := Nat.even_or_odd' n
        hk.elim (fun h ↦ h ▸ hN₁ k (by omega)) (fun h ↦ h ▸ hN₂ k (by omega))⟩
  have hlim : infPowerTower x = α := ht_all.limUnder_eq
  exact ⟨by rwa [hlim], by rw [hlim, hβ_eq, ← hα_eq_β]⟩
/-- Euler's infinite power tower convergence theorem (`9-embedding.tex` L142–146,
`eq:inftower`). -/
theorem tendsto_infPowerTowerSeq {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.exp (-Real.exp 1)) (Real.exp (Real.exp (-1)))) :
    Filter.Tendsto (infPowerTowerSeq x) Filter.atTop (𝓝 (infPowerTower x)) ∧
      expOmega x (infPowerTower x) = infPowerTower x :=
  (le_or_gt 1 x).elim (fun h ↦ tendsto_infPowerTowerSeq_ge_one h hx.2)
    (fun h ↦ tendsto_infPowerTowerSeq_lt_one hx.1 h)
/-- Fixed-point property at `x = ω` (`9-embedding.tex` L150): `h(ω) = lim_{n → ∞} 0_n`. -/
theorem infPowerTower_eq_lim_iterate_zero {ω : ℝ}
    (hω : ω ∈ Set.Ioo (Real.exp (-Real.exp 1)) (Real.exp (Real.exp (-1)))) :
    Filter.Tendsto (fun n ↦ (expOmega ω)^[n] 0) Filter.atTop (𝓝 (infPowerTower ω)) ∧
      infPowerTower ω = Filter.limUnder Filter.atTop (fun n ↦ (expOmega ω)^[n] 0) ∧
      expOmega ω (infPowerTower ω) = infPowerTower ω := by
  obtain ⟨ht, hfix⟩ := tendsto_infPowerTowerSeq hω
  have hshift : (fun n ↦ (expOmega ω)^[n + 2] 0) = infPowerTowerSeq ω := funext fun n ↦ by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
      expOmega_zero, expOmega_one (lt_trans (Real.exp_pos _) hω.1)]; rfl
  have ht_zero : Filter.Tendsto (fun n ↦ (expOmega ω)^[n] 0) Filter.atTop (𝓝 (infPowerTower ω)) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mp (hshift ▸ ht)
  exact ⟨ht_zero, ht_zero.limUnder_eq.symm, hfix⟩
/-- Non-vacuity witness `5 / 4 ∈ (e^{-e}, e^{1/e})` with `1 < 5 / 4` for Euler's infinite power
tower convergence interval (`eq:inftower`, `9-embedding.tex` L146). -/
theorem infPowerTower_rational_witness :
    (5 / 4 : ℝ) ∈ Set.Ioo (Real.exp (-Real.exp 1)) (Real.exp (Real.exp (-1))) ∧
      1 < (5 / 4 : ℝ) := by
  have hlow : Real.exp (-Real.exp 1) < 5 / 4 := by
    have hexp : Real.exp (-Real.exp 1) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos 1))
    linarith
  have hhigh : (5 / 4 : ℝ) < Real.exp (Real.exp (-1)) := by
    have h1 : Real.log (5 / 4) < 1 / 4 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
        (by norm_num : (5 / 4 : ℝ) ≠ 1)]
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2)]
    have h3 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
          mul_le_mul h2 h2 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    calc (5 / 4 : ℝ) = Real.exp (Real.log (5 / 4)) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (Real.exp (-1)) := Real.exp_lt_exp.mpr (lt_of_lt_of_le h1 h3)
  exact ⟨⟨hlow, hhigh⟩, by norm_num⟩

end InfinitePowerTower
/-! ### Section 7: `ℝ_{n+1} = ℝ_n^+`, Probability Semiring, Log Semiring & Tropical Limit -/
section ProbabilityLogTropical
/-- Level-`n` strict order `a <_n b` in `ℝ_n` (`9-embedding.tex` L141, L153). -/
noncomputable def ltRealLevel (ω : ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  a ∈ realRSet ω n ∧ b ∈ realRSet ω n ∧ (logOmega ω)^[n] a < (logOmega ω)^[n] b
theorem RealLevel.lt_iff_ltRealLevel {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealLevel ω n) : a < b ↔ ltRealLevel ω n a.val b.val := by
  simp only [RealLevel.lt_iff, ofRealLevel_def, ltRealLevel, a.mem, b.mem, true_and]
theorem ltRealLevel_zero_iff (ω a b : ℝ) : ltRealLevel ω 0 a b ↔ a < b := by simp [ltRealLevel]
theorem ltRealLevel_iff_lt_of_one_lt {ω : ℝ} (hω : 1 < ω) (n : ℕ) {a b : ℝ}
    (ha : a ∈ realRSet ω n) (hb : b ∈ realRSet ω n) : ltRealLevel ω n a b ↔ a < b := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
  simp only [ltRealLevel, iterate_expOmega_mem_realRSet, true_and,
    iterate_logOmega_iterate_expOmega (lt_trans zero_lt_one hω) hω.ne']
  exact (iterate_expOmega_strictMono hω n).lt_iff_lt.symm

/-- Positive cone `ℝ_n^+ = {x ∈ ℝ_n | 0_n <_n x}` (`9-embedding.tex` L141, L153). -/
noncomputable def realRPosSet (ω : ℝ) (n : ℕ) : Set ℝ :=
  {x ∈ realRSet ω n | ltRealLevel ω n ((expOmega ω)^[n] 0) x}
/-- Equation `ℝ_{n+1} = ℝ_n^+` (`9-embedding.tex` L152–154) for all `0 < ω, ω ≠ 1`. -/
theorem realRSet_succ_eq_pos {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) :
    realRSet ω (n + 1) = realRPosSet ω n := by
  ext x; simp only [realRPosSet, Set.mem_ofPred_eq, ltRealLevel,
    iterate_expOmega_mem_realRSet, true_and, iterate_logOmega_iterate_expOmega hω0 hω1]
  exact ⟨by rintro ⟨y, rfl⟩; rw [Function.iterate_succ_apply]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
      by rw [iterate_logOmega_iterate_expOmega hω0 hω1]; exact expOmega_pos ω y⟩,
    by rintro ⟨_, ⟨z, rfl⟩, hz⟩; rw [iterate_logOmega_iterate_expOmega hω0 hω1] at hz
       exact ⟨logOmega ω z, by rw [Function.iterate_succ_apply, expOmega_logOmega hω0 hω1 hz]⟩⟩
theorem realRSet_succ_eq_lt_of_one_lt {ω : ℝ} (hω : 1 < ω) (n : ℕ) :
    realRSet ω (n + 1) = {x ∈ realRSet ω n | (expOmega ω)^[n] 0 < x} := by
  rw [realRSet_succ_eq_pos (lt_trans zero_lt_one hω) hω.ne' n]; ext x
  exact and_congr_right fun hx ↦
    ltRealLevel_iff_lt_of_one_lt hω n (iterate_expOmega_mem_realRSet ω n 0) hx
/-- Nonnegative subsemiring `ℝ_{n+1} ∪ {0_n}` (`9-embedding.tex` L156–158). -/
@[ext] structure RealNonnegLevel (ω : ℝ) (n : ℕ) where
  /-- Underlying value. -/ val : ℝ
  /-- Membership witness. -/ mem : val ∈ realRSet ω (n + 1) ∪ {(expOmega ω)^[n] 0}
theorem mem_realNonneg_iff {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≠ 1) (n : ℕ) (x : ℝ) :
    x ∈ realRSet ω (n + 1) ∪ {(expOmega ω)^[n] 0} ↔
      ∃ y : NNReal, (expOmega ω)^[n] (y : ℝ) = x := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ (eq_or_lt_of_le (NNReal.coe_nonneg y)).elim
      (fun h ↦ Or.inr (by rw [← hy, ← h, Set.mem_singleton_iff])) fun hypos ↦ Or.inl
      ⟨logOmega ω (y : ℝ), by rw [Function.iterate_succ_apply, expOmega_logOmega hω0 hω1 hypos,
        hy]⟩⟩
  rintro (⟨z, rfl⟩ | hx)
  · exact ⟨⟨expOmega ω z, (expOmega_pos ω z).le⟩, (Function.iterate_succ_apply _ n z).symm⟩
  · rw [Set.mem_singleton_iff] at hx; exact ⟨0, by simp [hx]⟩
/-- Equivalence `RealNonnegLevel ω n ≃ ℝ≥0`. -/
noncomputable def realNonnegEquivNNReal (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    RealNonnegLevel ω n ≃ NNReal where
  toFun a := ⟨(logOmega ω)^[n] a.val, by
    obtain ⟨y, hy⟩ := (mem_realNonneg_iff Fact.out Fact.out n a.val).mp a.mem
    rw [← hy, iterate_logOmega_iterate_expOmega Fact.out Fact.out]; exact y.2⟩
  invFun y := ⟨(expOmega ω)^[n] (y : ℝ), (mem_realNonneg_iff Fact.out Fact.out n _).mpr ⟨y, rfl⟩⟩
  left_inv a := RealNonnegLevel.ext <| iterate_expOmega_iterate_logOmega_eq_self Fact.out Fact.out
    (let ⟨y, hy⟩ := (mem_realNonneg_iff Fact.out Fact.out n a.val).mp a.mem; ⟨(y : ℝ), hy⟩)
  right_inv y := NNReal.coe_injective (iterate_logOmega_iterate_expOmega Fact.out Fact.out n _)
noncomputable instance instCommSemiringRealNonnegLevel
    (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    CommSemiring (RealNonnegLevel ω n) := (realNonnegEquivNNReal ω n).commSemiring
/-- Probability semiring isomorphism `(ℝ_{n+1} ∪ {0_n}, •_n, •_{n+1}) ≃+* ℝ≥0`. -/
noncomputable def realNonnegLevelEquivNNReal (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] (n : ℕ) :
    RealNonnegLevel ω n ≃+* NNReal := Equiv.ringEquiv (realNonnegEquivNNReal ω n)
@[simp] theorem RealNonnegLevel.zero_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} :
    ((0 : RealNonnegLevel ω n).val) = (expOmega ω)^[n] 0 := by
  rw [← map_zero (realNonnegLevelEquivNNReal ω n).symm]; rfl
@[simp] theorem RealNonnegLevel.one_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ} :
    ((1 : RealNonnegLevel ω n).val) = (expOmega ω)^[n] 1 := by
  rw [← map_one (realNonnegLevelEquivNNReal ω n).symm]; rfl
@[simp] theorem RealNonnegLevel.add_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealNonnegLevel ω n) : (a + b).val = bullet ω n a.val b.val :=
  ringEquiv_add_val RealNonnegLevel.val (realNonnegLevelEquivNNReal ω n) NNReal.toReal
    NNReal.coe_add (fun _ ↦ rfl) a b
@[simp] theorem RealNonnegLevel.mul_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] {n : ℕ}
    (a b : RealNonnegLevel ω n) : (a * b).val = bullet ω (n + 1) a.val b.val :=
  ringEquiv_mul_val RealNonnegLevel.val (realNonnegLevelEquivNNReal ω n) NNReal.toReal
    NNReal.coe_mul (fun _ ↦ rfl) a b
theorem realNonnegLevelZeroEquivNNReal_coe (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)]
    (a : RealNonnegLevel ω 0) :
    ((realNonnegLevelEquivNNReal ω 0 a : NNReal) : ℝ) = a.val := by rfl
/-- Log-semiring addition `a •_{-1} b = log_ω(exp_ω(a) + exp_ω(b))` (`eq:harris`). -/
noncomputable def addMinusOne (ω a b : ℝ) : ℝ :=
  logOmega ω (bullet ω 0 (expOmega ω a) (expOmega ω b))
theorem addMinusOne_def (ω a b : ℝ) :
    addMinusOne ω a b = logOmega ω (expOmega ω a + expOmega ω b) := by rfl
/-- Carrier of the base-`ω` log semiring (`9-embedding.tex` L160–164) on `WithBot ℝ`. -/
@[ext] structure LogSemiringElem (ω : ℝ) where
  /-- Value in `ℝ ∪ {-∞}` (`⊥` represents `0_{-1} = log_ω(0_0)`). -/ val : WithBot ℝ
/-- Equivalence `LogSemiringElem ω ≃ ℝ≥0` via `⊥ ↔ 0` and `x ↔ exp_ω(x)`. -/
noncomputable def logSemiringEquiv (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    LogSemiringElem ω ≃ NNReal where
  toFun a := match a.val with | ⊥ => 0 | (x : ℝ) => ⟨expOmega ω x, (expOmega_pos ω x).le⟩
  invFun y := if y = 0 then ⟨⊥⟩ else ⟨↑(logOmega ω (y : ℝ))⟩
  left_inv a := by
    rcases a with ⟨va⟩; cases va with
    | bot => simp
    | coe x =>
      have hne : (⟨expOmega ω x, (expOmega_pos ω x).le⟩ : NNReal) ≠ 0 :=
        fun h ↦ (expOmega_pos ω x).ne' (congrArg NNReal.toReal h)
      dsimp only; split_ifs with h
      · exact absurd h hne
      · change LogSemiringElem.mk ↑(logOmega ω (expOmega ω x)) = _
        rw [logOmega_expOmega Fact.out Fact.out]
  right_inv y := by
    by_cases hy : y = 0
    · subst hy; simp
    · apply NNReal.coe_injective; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact expOmega_logOmega Fact.out Fact.out
        (lt_of_le_of_ne y.2 fun h ↦ hy (NNReal.coe_injective h.symm))
noncomputable instance instCommSemiringLogSemiringElem (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    CommSemiring (LogSemiringElem ω) := (logSemiringEquiv ω).commSemiring
/-- Log-semiring isomorphism `(LogSemiringElem ω) ≃+* ℝ≥0` (`9-embedding.tex` L160–164). -/
noncomputable def logSemiringEquivNNReal (ω : ℝ) [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    LogSemiringElem ω ≃+* NNReal := Equiv.ringEquiv (logSemiringEquiv ω)
@[simp] theorem LogSemiringElem.zero_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    ((0 : LogSemiringElem ω).val) = ⊥ :=
  congrArg LogSemiringElem.val <| (logSemiringEquivNNReal ω).injective (by rw [map_zero]; rfl)
@[simp] theorem LogSemiringElem.one_val {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] :
    ((1 : LogSemiringElem ω).val) = (0 : ℝ) :=
  congrArg LogSemiringElem.val <| (logSemiringEquivNNReal ω).injective <| NNReal.coe_injective (by
    rw [map_one]; change (1 : ℝ) = expOmega ω 0; simp)
@[simp] theorem LogSemiringElem.add_coe {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] (a b : ℝ) :
    (⟨(a : WithBot ℝ)⟩ + ⟨(b : WithBot ℝ)⟩ : LogSemiringElem ω) = ⟨↑(addMinusOne ω a b)⟩ :=
  (logSemiringEquivNNReal ω).injective <| NNReal.coe_injective <| by
    rw [map_add]; change expOmega ω a + expOmega ω b = expOmega ω (addMinusOne ω a b)
    rw [addMinusOne_def,
      expOmega_logOmega Fact.out Fact.out (add_pos (expOmega_pos ω a) (expOmega_pos ω b))]
@[simp] theorem LogSemiringElem.mul_coe {ω : ℝ} [Fact (0 < ω)] [Fact (ω ≠ 1)] (a b : ℝ) :
    (⟨(a : WithBot ℝ)⟩ * ⟨(b : WithBot ℝ)⟩ : LogSemiringElem ω) = ⟨↑(a + b)⟩ :=
  (logSemiringEquivNNReal ω).injective <| NNReal.coe_injective <| by
    rw [map_mul]; change expOmega ω a * expOmega ω b = expOmega ω (a + b)
    exact (expOmega_add ω a b).symm
/-- Tropical limit theorem (`ω → +∞`, `9-embedding.tex` L165):
`lim_{ω → +∞} (a •_{-1} b) = max a b` for all `a, b : ℝ`. -/
theorem tendsto_addMinusOne_atTop (a b : ℝ) :
    Filter.Tendsto (fun ω ↦ addMinusOne ω a b) Filter.atTop (𝓝 (max a b)) := by
  set m : ℝ := max a b; set d : ℝ := min a b
  have hsum : ∀ ω : ℝ, expOmega ω a + expOmega ω b = expOmega ω m + expOmega ω d := fun ω ↦ by
    rcases le_total a b with h | h <;> simp [m, d, h, add_comm]
  have h_le : ∀ᶠ ω in Filter.atTop, m ≤ addMinusOne ω a b ∧
      addMinusOne ω a b ≤ m + Real.log 2 / Real.log ω := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with ω hω
    have hlogω := Real.log_pos hω; have hexp_pos := expOmega_pos ω (d - m)
    have hexp_le : expOmega ω (d - m) ≤ 1 := by
      rw [expOmega_def, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr min_le_max) hlogω.le
    have h1 := Real.log_nonneg (by linarith : 1 ≤ 1 + expOmega ω (d - m))
    have h2 := Real.log_le_log (by linarith) (by linarith : 1 + expOmega ω (d - m) ≤ 2)
    have hrw : addMinusOne ω a b = m + Real.log (1 + expOmega ω (d - m)) / Real.log ω := by
      rw [addMinusOne_def, hsum ω,
        (by rw [mul_add, mul_one, ← expOmega_add, add_sub_cancel] :
          expOmega ω m + expOmega ω d = expOmega ω m * (1 + expOmega ω (d - m))),
        logOmega_def, Real.log_mul (expOmega_ne_zero ω m) (by linarith), expOmega_def,
        Real.log_exp, add_div, mul_div_cancel_right₀ m hlogω.ne']
    rw [hrw]
    exact ⟨by linarith [div_nonneg h1 hlogω.le],
      by linarith [div_le_div_of_nonneg_right h2 hlogω.le]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
    (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2)
private theorem minTropical_toDual_add (a b : ℝ) :
    (MinTropical.trop (↑(OrderDual.toDual a) : WithTop ℝᵒᵈ) +
        MinTropical.trop (↑(OrderDual.toDual b) : WithTop ℝᵒᵈ)) =
      MinTropical.trop (↑(OrderDual.toDual (max a b)) : WithTop ℝᵒᵈ) :=
  MinTropical.untrop_injective <| by
    simp only [MinTropical.untrop_add, MinTropical.untrop_trop, ← WithTop.coe_min]; rfl
private theorem minTropical_toDual_mul (a b : ℝ) :
    (MinTropical.trop (↑(OrderDual.toDual a) : WithTop ℝᵒᵈ) *
        MinTropical.trop (↑(OrderDual.toDual b) : WithTop ℝᵒᵈ)) =
      MinTropical.trop (↑(OrderDual.toDual (a + b)) : WithTop ℝᵒᵈ) :=
  MinTropical.untrop_injective <| by
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add]; rfl
/-- Tropical limit of log-semiring addition in Mathlib's `MinTropical (WithTop ℝᵒᵈ)`. -/
theorem tendsto_addMinusOne_atTop_minTropical (a b : ℝ) :
    Filter.Tendsto (fun ω ↦ addMinusOne ω a b) Filter.atTop (𝓝 (max a b)) ∧
      MinTropical.trop (↑(OrderDual.toDual
        (Filter.limUnder Filter.atTop (fun ω ↦ addMinusOne ω a b))) : WithTop ℝᵒᵈ) =
        MinTropical.trop (↑(OrderDual.toDual a) : WithTop ℝᵒᵈ) +
          MinTropical.trop (↑(OrderDual.toDual b) : WithTop ℝᵒᵈ) ∧
      MinTropical.trop (↑(OrderDual.toDual (a + b)) : WithTop ℝᵒᵈ) =
        MinTropical.trop (↑(OrderDual.toDual a) : WithTop ℝᵒᵈ) *
          MinTropical.trop (↑(OrderDual.toDual b) : WithTop ℝᵒᵈ) :=
  have ht := tendsto_addMinusOne_atTop a b
  ⟨ht, by rw [ht.limUnder_eq, minTropical_toDual_add], (minTropical_toDual_mul a b).symm⟩
private theorem maxTropical_add (a b : ℝ) :
    (MaxTropical.trop ((a : ℝ) : WithBot ℝ) + MaxTropical.trop ((b : ℝ) : WithBot ℝ)) =
      MaxTropical.trop ((max a b : ℝ) : WithBot ℝ) :=
  MaxTropical.untrop_injective <| by
    simp only [MaxTropical.untrop_add, MaxTropical.untrop_trop, ← WithBot.coe_max]
private theorem maxTropical_mul (a b : ℝ) :
    (MaxTropical.trop ((a : ℝ) : WithBot ℝ) * MaxTropical.trop ((b : ℝ) : WithBot ℝ)) =
      MaxTropical.trop ((a + b : ℝ) : WithBot ℝ) :=
  MaxTropical.untrop_injective <| by
    simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add]
/-- Max-tropical limit of log-semiring addition in Mathlib's `MaxTropical (WithBot ℝ)`
(`9-embedding.tex` L165). -/
theorem tendsto_addMinusOne_atTop_maxTropical (a b : ℝ) :
    Filter.Tendsto (fun ω ↦ addMinusOne ω a b) Filter.atTop (𝓝 (max a b)) ∧
      MaxTropical.trop ((Filter.limUnder Filter.atTop (fun ω ↦ addMinusOne ω a b) : ℝ) :
          WithBot ℝ) =
        MaxTropical.trop ((a : ℝ) : WithBot ℝ) + MaxTropical.trop ((b : ℝ) : WithBot ℝ) ∧
      MaxTropical.trop (((a + b : ℝ) : WithBot ℝ)) =
        MaxTropical.trop ((a : ℝ) : WithBot ℝ) * MaxTropical.trop ((b : ℝ) : WithBot ℝ) :=
  have ht := tendsto_addMinusOne_atTop a b
  ⟨ht, by rw [ht.limUnder_eq, maxTropical_add], (maxTropical_mul a b).symm⟩
end ProbabilityLogTropical
end Papers.arxiv_2012_04093
