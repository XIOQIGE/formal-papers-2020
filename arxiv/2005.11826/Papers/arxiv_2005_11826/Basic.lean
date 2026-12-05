module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.Basic
public import PaperLib.Analysis.HyperellipticPeriod.PeriodMatrix
public import PaperLib.Analysis.Matrix.SiegelSubharmonic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperelliptic Families, Unnormalized Period Kernels, and Elementary Integrals

This module sets up the canonical hyperelliptic curve families, the unnormalized period-matrix
Bergman kernel formula, and the elementary real and complex integrals used across the nodal and
cuspidal degeneration analyses of Robert Xin Dong, *Boundary asymptotics of the relative Bergman
kernel metric for curves* (`arXiv:2005.11826v3`).

## Main declarations

- **Outer roots and degenerating hyperelliptic families**:
  `IsOuterRoots`, `IsCuspOuterRoots`, `outerRootsTwo`, `outerPoly`,
  `nodalRoots`, `nodalNormRoots`, `evalPoly_nodalRoots`, `evalPoly_nodalNormRoots`,
  `isOrderedModuli_nodalRoots`, `isOrderedModuli_nodalNormRoots`,
  `cuspIRoots`, `cuspIShiftedRoots`, `cuspNormRoots`, `evalPoly_cuspIRoots`,
  `evalPoly_cuspIShiftedRoots`, `isOrderedModuli_cuspIShiftedRoots`,
  `exists_cuspIShiftedRoots_ordered`, `bergmanKernelX_cuspIRoots_eq_shifted`,
  `evalPoly_cuspNormRoots`, `isOrderedModuli_cuspNormRoots`,
  `cuspIIRoots`, `evalPoly_cuspIIRoots`, `isOrderedModuli_cuspIIRoots`.
- **Unnormalized period-matrix Bergman kernel formula**:
  `paperBergmanKernelZ`, `paperBergmanKernelZ_pos`, `paperBergmanKernelZ_eq_shifted`,
  `paperBergmanKernelZ_genusOne_eq`, `paperBergmanKernelZ_genusTwo_eq`.
- **Elementary asymptotic integrals, Beta constants, and binomial Taylor bounds**:
  `integral_inv_mul_sqrt_sub_eq`, `abs_sqrt_mul_integral_inv_mul_sqrt_sub_log_le`,
  `tendsto_sqrt_div_log_mul_integral_inv_mul_sqrt_sub`,
  `integral_inv_rpow_add_one_mul_sqrt_sub_eq`, `integral_inv_sq_mul_sqrt_sub_eq`,
  `tendsto_sqrt_mul_integral_inv_rpow_add_one_mul_sqrt_sub`,
  `tendsto_sqrt_mul_integral_inv_sq_mul_sqrt_sub`,
  `tendsto_sqrt_mul_integral_inv_pow_mul_sqrt_sub`,
  `integral_inv_sqrt_mul_one_sub`, `integral_sqrt_div_one_sub`, `integral_sqrt_inv_sub_one`,
  `cuspIIBeta`, `cuspIIBeta_zero`, `cuspIIBeta_succ`, `cuspIIBeta_one`, `cuspIIBeta_pos`,
  `cuspIConstC5`, `cuspIConstC4`, `intervalIntegrable_cuspI_moment`,
  `intervalIntegrable_cuspIConstC5`, `intervalIntegrable_cuspIConstC4`,
  `cuspIConstC5_pos`, `cuspIConstC4_pos`, `norm_cpow_neg_half_sub_one_le`,
  `norm_cpow_neg_half_sub_linear_le`, `norm_cpow_half_sub_one_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2005.11826v3`):
- Eqs. `(1.3)`, `(1.4)`, `(1.5)`, `(3.1)`, `(5.1)`, `(7.1)`: canonical root tuples and
  ordered-modulus lemmas.
- Section 2 (eqs. `(2.2)` through `(2.9)`): `paperBergmanKernelZ`.
- Section 3 (eqs. `(3.3)`, `(3.4)`, `(3.5)`), Section 5 (`c_4`, `c_5`), and
  Section 7 (`c_7`, Cusp II Beta integrals): elementary real integrals and complex binomial bounds.

## Formalization notes

None in the definitions and elementary identities established in this module.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Real

namespace Papers.arxiv_2005_11826

/-! ### 1. Outer roots and canonical hyperelliptic families -/

section HyperellipticFamilies

/-- Standing assumption for the `2g - 2` outer branch points `a` in the nodal family:
`1 < ‖a 0‖ < ‖a 1‖ < … < ‖a (2g - 3)‖`. -/
def IsOuterRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Prop :=
  (∀ k : Fin (2 * g - 2), 1 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖)

theorem isOuterRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    IsOuterRoots a = ((∀ k : Fin (2 * g - 2), 1 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖)) := rfl

@[simp, grind =]
theorem isOuterRoots_iff {g : ℕ} {a : Fin (2 * g - 2) → ℂ} :
    IsOuterRoots a ↔ (∀ k : Fin (2 * g - 2), 1 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖) := Iff.rfl

/-- Standing assumption for the `2g - 2` outer branch points `a` in the cuspidal families:
`0 < ‖a 0‖ < ‖a 1‖ < … < ‖a (2g - 3)‖`. -/
def IsCuspOuterRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Prop :=
  (∀ k : Fin (2 * g - 2), 0 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖)

theorem isCuspOuterRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    IsCuspOuterRoots a =
      ((∀ k : Fin (2 * g - 2), 0 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖)) := rfl

@[simp, grind =]
theorem isCuspOuterRoots_iff {g : ℕ} {a : Fin (2 * g - 2) → ℂ} :
    IsCuspOuterRoots a ↔
      (∀ k : Fin (2 * g - 2), 0 < ‖a k‖) ∧ StrictMono (fun k ↦ ‖a k‖) := Iff.rfl

/-- Every nodal outer-root tuple satisfies the cuspidal outer-root condition. -/
theorem IsOuterRoots.toCuspOuterRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    IsCuspOuterRoots a :=
  ⟨fun k ↦ zero_lt_one.trans (ha.1 k), ha.2⟩

/-- Every outer root in a cuspidal outer-root tuple is nonzero. -/
theorem IsCuspOuterRoots.ne_zero {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    (k : Fin (2 * g - 2)) : a k ≠ 0 :=
  norm_pos_iff.mp (ha.1 k)

/-- Cuspidal outer-root tuples have pairwise distinct entries. -/
theorem IsCuspOuterRoots.injective {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Function.Injective a := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (congrArg norm hij) (ha.2 hlt).ne
  · exact heq
  · exact absurd (congrArg norm hij) (ha.2 hgt).ne'

/-- Every outer root in a nodal outer-root tuple is nonzero. -/
theorem IsOuterRoots.ne_zero {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a)
    (k : Fin (2 * g - 2)) : a k ≠ 0 :=
  ha.toCuspOuterRoots.ne_zero k

/-- Nodal outer-root tuples have pairwise distinct entries. -/
theorem IsOuterRoots.injective {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    Function.Injective a :=
  ha.toCuspOuterRoots.injective

/-- Genus-two outer-root tuple `![a, b]` corresponding to `P(x) = (x - a)(x - b)`. -/
def outerRootsTwo (a b : ℂ) : Fin (2 * 2 - 2) → ℂ := ![a, b]

theorem outerRootsTwo_def (a b : ℂ) : outerRootsTwo a b = ![a, b] := rfl

@[simp, grind =] theorem outerRootsTwo_zero (a b : ℂ) : outerRootsTwo a b 0 = a := rfl

@[simp, grind =] theorem outerRootsTwo_one (a b : ℂ) : outerRootsTwo a b 1 = b := rfl

/-- `outerRootsTwo a b` satisfies `IsOuterRoots` whenever `1 < ‖a‖ < ‖b‖`. -/
theorem isOuterRoots_outerRootsTwo {a b : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    IsOuterRoots (outerRootsTwo a b) := by
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases k
    · exact ha
    · exact ha.trans hab
  · fin_cases i <;> fin_cases j <;> simp_all

/-- `outerRootsTwo a b` satisfies `IsCuspOuterRoots` whenever `0 < ‖a‖ < ‖b‖`. -/
theorem isCuspOuterRoots_outerRootsTwo {a b : ℂ} (ha : 0 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    IsCuspOuterRoots (outerRootsTwo a b) := by
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases k
    · exact ha
    · exact ha.trans hab
  · fin_cases i <;> fin_cases j <;> simp_all

/-- The degree-`(2g - 2)` outer polynomial `P(x) = ∏ k, (x - a k)`. -/
def outerPoly {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) : ℂ :=
  ∏ k : Fin (2 * g - 2), (x - a k)

theorem outerPoly_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    outerPoly a x = ∏ k : Fin (2 * g - 2), (x - a k) := rfl

/-- Evaluation of `outerPoly a` at `0`: since `2 * g - 2` is even, `P(0) = ∏ k, a k`. -/
theorem outerPoly_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    outerPoly a 0 = ∏ k : Fin (2 * g - 2), a k := by
  rw [outerPoly_def]
  have hneg : ∏ k : Fin (2 * g - 2), (0 - a k) =
      (-1 : ℂ) ^ (2 * g - 2) * ∏ k : Fin (2 * g - 2), a k := by
    simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have heven : (-1 : ℂ) ^ (2 * g - 2) = 1 := by
    rw [show 2 * g - 2 = 2 * (g - 1) by omega, pow_mul]; norm_num
  rw [hneg, heven, one_mul]

/-- For a cuspidal (or nodal) outer-root tuple, `P(0) ≠ 0`. -/
theorem outerPoly_zero_ne_zero {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    outerPoly a 0 ≠ 0 := by
  rw [outerPoly_zero]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ ha.ne_zero k

/-- In genus two, `outerPoly (outerRootsTwo a b) x = (x - a) * (x - b)`. -/
theorem outerPoly_two (a b x : ℂ) :
    outerPoly (outerRootsTwo a b) x = (x - a) * (x - b) := by
  simp [outerPoly_def, Fin.prod_univ_two]

/-- In genus two, `outerPoly (outerRootsTwo a b) 0 = a * b`. -/
theorem outerPoly_two_zero (a b : ℂ) : outerPoly (outerRootsTwo a b) 0 = a * b := by
  rw [outerPoly_two]; ring

/-- Vanishing characterization of `outerPoly`. -/
theorem outerPoly_eq_zero_iff {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    outerPoly a x = 0 ↔ ∃ k : Fin (2 * g - 2), x = a k := by
  simp [outerPoly_def, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Nonvanishing characterization of `outerPoly`. -/
theorem outerPoly_ne_zero_iff {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    outerPoly a x ≠ 0 ↔ ∀ k : Fin (2 * g - 2), x ≠ a k := by
  rw [ne_eq, outerPoly_eq_zero_iff]; push Not; rfl

/-- Continuity of `outerPoly a`. -/
theorem continuous_outerPoly {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Continuous (outerPoly a) :=
  continuous_finsetProd _ fun _ _ ↦ continuous_id.sub continuous_const

/-- Complex differentiability of `outerPoly a`. -/
theorem differentiable_outerPoly {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    Differentiable ℂ (outerPoly a) :=
  Differentiable.fun_finsetProd fun _ _ ↦ differentiable_id.sub (differentiable_const _)

/-- Prepend three inner branch points `r₀, r₁, r₂` before `a : Fin (2 * g - 2) → ℂ`. -/
def prependThree {g : ℕ} (r₀ r₁ r₂ : ℂ) (a : Fin (2 * g - 2) → ℂ) : Fin (2 * g + 1) → ℂ := fun k ↦
  if h0 : k.val = 0 then r₀
  else if h1 : k.val = 1 then r₁
  else if h2 : k.val = 2 then r₂
  else a ⟨k.val - 3, by omega⟩

/-- Prepend one inner branch point `r₀` before `a : Fin (2 * g - 2) → ℂ`. -/
def prependOne {g : ℕ} (r₀ : ℂ) (a : Fin (2 * g - 2) → ℂ) : Fin (2 * (g - 1) + 1) → ℂ := fun k ↦
  if h0 : k.val = 0 then r₀ else a ⟨k.val - 1, by omega⟩

private lemma evalPoly_prependThree {g : ℕ} (hg : 1 ≤ g) (r₀ r₁ r₂ : ℂ)
    (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    Hyperelliptic.evalPoly 1 (prependThree r₀ r₁ r₂ a) x =
      (x - r₀) * (x - r₁) * (x - r₂) * outerPoly a x := by
  rw [Hyperelliptic.evalPoly_def, one_mul]
  have huniv : (Finset.univ : Finset (Fin (2 * g + 1))) =
      insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
        (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ 3 ≤ k.val))) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff, true_and,
      true_iff]
    omega
  rw [huniv, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp)]
  have htail : (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * g + 1) ↦ 3 ≤ k.val),
      (x - prependThree r₀ r₁ r₂ a k)) = outerPoly a x := by
    rw [outerPoly_def]
    refine Finset.prod_bij (fun k hk ↦ ⟨k.val - 3, by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u hu v hv h ↦ Fin.ext <| by
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
      (fun j _ ↦ ⟨⟨j.val + 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have h0 : k.val ≠ 0 := by omega
        have h1 : k.val ≠ 1 := by omega
        have h2 : k.val ≠ 2 := by omega
        simp [prependThree, h0, h1, h2])
  rw [htail]
  simp only [prependThree, ↓reduceDIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  ring

private lemma isOrderedModuli_prependThree {g : ℕ} {r₀ r₁ r₂ : ℂ} {a : Fin (2 * g - 2) → ℂ}
    (h01 : ‖r₀‖ < ‖r₁‖) (h12 : ‖r₁‖ < ‖r₂‖) (h2a : ∀ k : Fin (2 * g - 2), ‖r₂‖ < ‖a k‖)
    (ha : StrictMono (fun k ↦ ‖a k‖)) :
    Hyperelliptic.IsOrderedModuli (prependThree r₀ r₁ r₂ a) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · rcases eq_or_ne j.val 1 with hj1 | hj1
    · simp [prependThree, hi0, hj1, h01]
    · rcases eq_or_ne j.val 2 with hj2 | hj2
      · simp [prependThree, hi0, hj2, h01.trans h12]
      · have hj0 : j.val ≠ 0 := by omega
        simp [prependThree, hi0, hj0, hj1, hj2, (h01.trans h12).trans (h2a _)]
  · rcases eq_or_ne i.val 1 with hi1 | hi1
    · rcases eq_or_ne j.val 2 with hj2 | hj2
      · simp [prependThree, hi1, hj2, h12]
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        simp [prependThree, hi1, hj0, hj1, hj2, h12.trans (h2a _)]
    · have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ 1 := by omega
      have hj2 : j.val ≠ 2 := by omega
      rcases eq_or_ne i.val 2 with hi2 | hi2
      · simp [prependThree, hi2, hj0, hj1, hj2, h2a _]
      · simp only [prependThree, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceDIte]
        exact ha (show (⟨i.val - 3, by omega⟩ : Fin (2 * g - 2)) < ⟨j.val - 3, by omega⟩ from
          by change i.val - 3 < j.val - 3; omega)

private lemma evalPoly_prependOne {g : ℕ} (r₀ : ℂ) (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    Hyperelliptic.evalPoly 1 (prependOne r₀ a) x = (x - r₀) * outerPoly a x := by
  rw [Hyperelliptic.evalPoly_def, one_mul]
  have huniv : (Finset.univ : Finset (Fin (2 * (g - 1) + 1))) =
      insert 0 (Finset.univ.filter fun k : Fin (2 * (g - 1) + 1) ↦ 1 ≤ k.val) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff, Fin.val_zero,
      true_and, true_iff]
    omega
  rw [huniv, Finset.prod_insert (by simp)]
  congr 1
  rw [outerPoly_def]
  refine Finset.prod_bij (fun k hk ↦ ⟨k.val - 1, by
      have := (Finset.mem_filter.mp hk).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u hu v hv h ↦ Fin.ext <| by
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
    (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext rfl⟩)
    (fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      have h0 : k.val ≠ 0 := by omega
      simp [prependOne, h0])

private lemma isOrderedModuli_prependOne {g : ℕ} {r₀ : ℂ} {a : Fin (2 * g - 2) → ℂ}
    (h0a : ∀ k : Fin (2 * g - 2), ‖r₀‖ < ‖a k‖) (ha : StrictMono (fun k ↦ ‖a k‖)) :
    Hyperelliptic.IsOrderedModuli (prependOne r₀ a) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  simp only [prependOne]
  split_ifs with hi0 hj0 hj0'
  all_goals try omega
  · exact h0a _
  · exact ha (show (⟨i.val - 1, by omega⟩ : Fin (2 * g - 2)) < ⟨j.val - 1, by omega⟩ from
      by change i.val - 1 < j.val - 1; omega)

/-- Branch-point tuple `(0, λ, 1, a_0, …, a_{2g-3})` for the non-separating nodal family
`y² = x(x - λ)(x - 1) P(x)`. -/
def nodalRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) : Fin (2 * g + 1) → ℂ :=
  prependThree 0 lam 1 a

theorem nodalRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    nodalRoots a lam = prependThree 0 lam 1 a := rfl

@[simp, grind =] theorem nodalRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    nodalRoots a lam 0 = 0 := rfl

@[simp, grind =] theorem nodalRoots_one {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    nodalRoots a lam ⟨1, by omega⟩ = lam := rfl

@[simp, grind =] theorem nodalRoots_two {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    nodalRoots a lam ⟨2, by omega⟩ = 1 := rfl

@[simp, grind =] theorem nodalRoots_add_three {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (k : Fin (2 * g - 2)) : nodalRoots a lam ⟨k.val + 3, by omega⟩ = a k := by
  simp [nodalRoots, prependThree]

/-- Polynomial evaluation identity for the nodal family:
`evalPoly 1 (nodalRoots a lam) x = x * (x - lam) * (x - 1) * outerPoly a x`. -/
theorem evalPoly_nodalRoots {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam x : ℂ) :
    Hyperelliptic.evalPoly 1 (nodalRoots a lam) x =
      x * (x - lam) * (x - 1) * outerPoly a x := by
  simpa [nodalRoots_def] using evalPoly_prependThree hg 0 lam 1 a x

/-- Ordered-modulus property of `nodalRoots a lam` for `IsOuterRoots a` and `0 < ‖lam‖ < 1`. -/
theorem isOrderedModuli_nodalRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {lam : ℂ}
    (ha : IsOuterRoots a) (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    Hyperelliptic.IsOrderedModuli (nodalRoots a lam) :=
  isOrderedModuli_prependThree (by simpa using hlam0) (by simpa using hlam1)
    (fun k ↦ by simpa using ha.1 k) ha.2

/-- Branch-point tuple `(1, a_0, …, a_{2g-3})` for the nodal normalization
`Y : y² = (x - 1) P(x)`. -/
def nodalNormRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Fin (2 * (g - 1) + 1) → ℂ :=
  prependOne 1 a

theorem nodalNormRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    nodalNormRoots a = prependOne 1 a := rfl

@[simp, grind =] theorem nodalNormRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    nodalNormRoots a 0 = 1 := rfl

@[simp, grind =] theorem nodalNormRoots_succ {g : ℕ} (a : Fin (2 * g - 2) → ℂ)
    (k : Fin (2 * g - 2)) : nodalNormRoots a ⟨k.val + 1, by omega⟩ = a k := by
  simp [nodalNormRoots, prependOne]

/-- Polynomial evaluation identity for the nodal normalization:
`evalPoly 1 (nodalNormRoots a) x = (x - 1) * outerPoly a x`. -/
theorem evalPoly_nodalNormRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    Hyperelliptic.evalPoly 1 (nodalNormRoots a) x = (x - 1) * outerPoly a x :=
  evalPoly_prependOne 1 a x

/-- Ordered-modulus property of `nodalNormRoots a` for `IsOuterRoots a`. -/
theorem isOrderedModuli_nodalNormRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    Hyperelliptic.IsOrderedModuli (nodalNormRoots a) :=
  isOrderedModuli_prependOne (fun k ↦ by simpa using ha.1 k) ha.2

/-- Unshifted branch-point tuple `(-s, 0, s, a_0, …, a_{2g-3})` for the Cusp I family
`y² = x(x² - s²) P(x)` (where `s² = λ`). -/
def cuspIRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Fin (2 * g + 1) → ℂ :=
  prependThree (-s) 0 s a

theorem cuspIRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a s = prependThree (-s) 0 s a := rfl

@[simp, grind =] theorem cuspIRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a s 0 = -s := rfl

@[simp, grind =] theorem cuspIRoots_one {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a s ⟨1, by omega⟩ = 0 := rfl

@[simp, grind =] theorem cuspIRoots_two {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a s ⟨2, by omega⟩ = s := rfl

@[simp, grind =] theorem cuspIRoots_add_three {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ)
    (k : Fin (2 * g - 2)) : cuspIRoots a s ⟨k.val + 3, by omega⟩ = a k := by
  simp [cuspIRoots, prependThree]

/-- Polynomial evaluation identity for the unshifted Cusp I family:
`evalPoly 1 (cuspIRoots a s) x = x * (x ^ 2 - s ^ 2) * outerPoly a x`. -/
theorem evalPoly_cuspIRoots {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s x : ℂ) :
    Hyperelliptic.evalPoly 1 (cuspIRoots a s) x = x * (x ^ 2 - s ^ 2) * outerPoly a x := by
  rw [cuspIRoots_def, evalPoly_prependThree hg]; ring

/-- Translated branch-point tuple `(0, s, 2s, a_0 + s, …, a_{2g-3} + s)` for the Cusp I family,
obtaining strictly increasing moduli for small `s ≠ 0` by translating `x ↦ x + s`. -/
def cuspIShiftedRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Fin (2 * g + 1) → ℂ :=
  fun k ↦ cuspIRoots a s k + s

theorem cuspIShiftedRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (k : Fin (2 * g + 1)) :
    cuspIShiftedRoots a s k = cuspIRoots a s k + s := rfl

@[simp, grind =] theorem cuspIShiftedRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIShiftedRoots a s 0 = 0 := by simp [cuspIShiftedRoots_def]

@[simp, grind =] theorem cuspIShiftedRoots_one {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (s : ℂ) : cuspIShiftedRoots a s ⟨1, by omega⟩ = s := by
  simp [cuspIShiftedRoots_def, cuspIRoots_one hg]

@[simp, grind =] theorem cuspIShiftedRoots_two {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (s : ℂ) : cuspIShiftedRoots a s ⟨2, by omega⟩ = 2 * s := by
  simp [cuspIShiftedRoots_def, cuspIRoots_two hg, two_mul]

@[simp, grind =] theorem cuspIShiftedRoots_add_three {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ)
    (k : Fin (2 * g - 2)) : cuspIShiftedRoots a s ⟨k.val + 3, by omega⟩ = a k + s := by
  simp [cuspIShiftedRoots_def]

/-- Polynomial evaluation identity for the shifted Cusp I family:
`evalPoly 1 (cuspIShiftedRoots a s) (x + s) = x * (x ^ 2 - s ^ 2) * outerPoly a x`. -/
theorem evalPoly_cuspIShiftedRoots {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s x : ℂ) :
    Hyperelliptic.evalPoly 1 (cuspIShiftedRoots a s) (x + s) =
      x * (x ^ 2 - s ^ 2) * outerPoly a x := by
  have hshift : Hyperelliptic.evalPoly 1 (cuspIShiftedRoots a s) (x + s) =
      Hyperelliptic.evalPoly 1 (cuspIRoots a s) x := by
    have h := Hyperelliptic.evalPoly_shift 1 (cuspIRoots a s) (-s) x
    rw [show (fun k ↦ cuspIRoots a s k - (-s)) = cuspIShiftedRoots a s from
      funext fun k ↦ by simp [cuspIShiftedRoots_def], sub_neg_eq_add] at h
    exact h
  rw [hshift, evalPoly_cuspIRoots hg]

/-- Ordered-modulus property of `cuspIShiftedRoots a s` for sufficiently small `s ≠ 0` satisfying
`3 * ‖s‖ < ‖a k‖` and `2 * ‖s‖ < ‖a k‖ - ‖a j‖` for all `j < k`. -/
theorem isOrderedModuli_cuspIShiftedRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hs0 : 0 < ‖s‖) (hsa : ∀ k : Fin (2 * g - 2), 3 * ‖s‖ < ‖a k‖)
    (hgap : ∀ ⦃j k : Fin (2 * g - 2)⦄, j < k → 2 * ‖s‖ < ‖a k‖ - ‖a j‖) :
    Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) := by
  have heq : cuspIShiftedRoots a s = prependThree 0 s (2 * s) (fun k ↦ a k + s) := by
    ext k
    simp only [cuspIShiftedRoots, cuspIRoots, prependThree]
    split_ifs <;> ring
  rw [heq]
  refine isOrderedModuli_prependThree (by simpa using hs0) ?_ ?_ ?_
  · rw [norm_mul, Complex.norm_ofNat]; linarith
  · intro k
    rw [norm_mul, Complex.norm_ofNat]
    have htri := norm_sub_norm_le (a k) (-s)
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith [hsa k]
  · intro j k hjk
    have h1 : ‖a j + s‖ ≤ ‖a j‖ + ‖s‖ := norm_add_le _ _
    have h2 : ‖a k‖ - ‖s‖ ≤ ‖a k + s‖ := by
      simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (a k) (-s)
    linarith [hgap hjk]

/-- Ordered-modulus property of `cuspIShiftedRoots a s` for `2 ≤ g`, using only `3 * ‖s‖ < ‖a 0‖`
and pairwise modulus gaps. -/
theorem isOrderedModuli_cuspIShiftedRoots_of_first {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} {s : ℂ} (ha : IsCuspOuterRoots a) (hs0 : 0 < ‖s‖)
    (hs_first : 3 * ‖s‖ < ‖a ⟨0, by omega⟩‖)
    (hgap : ∀ ⦃j k : Fin (2 * g - 2)⦄, j < k → 2 * ‖s‖ < ‖a k‖ - ‖a j‖) :
    Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) :=
  isOrderedModuli_cuspIShiftedRoots hs0
    (fun k ↦ hs_first.trans_le (ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from
      Nat.zero_le k.val))) hgap

/-- For any cuspidal outer-root tuple `a`, there exists `δ > 0` such that `cuspIShiftedRoots a s`
has strictly ordered moduli for all `0 < ‖s‖ < δ`. -/
theorem exists_cuspIShiftedRoots_ordered {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∃ δ > 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) := by
  let S : Finset (Fin (2 * g - 2)) := Finset.univ
  let P : Finset (Fin (2 * g - 2) × Fin (2 * g - 2)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have h1 : ∃ δ₁ > 0, ∀ k : Fin (2 * g - 2), 3 * δ₁ ≤ ‖a k‖ := by
    by_cases hS : S.Nonempty
    · obtain ⟨k₀, _, hmin⟩ := S.exists_min_image (fun k ↦ ‖a k‖) hS
      exact ⟨‖a k₀‖ / 3, div_pos (ha.1 k₀) (by norm_num), fun k ↦ by
        linarith [hmin k (Finset.mem_univ k)]⟩
    · exact ⟨1, one_pos, fun k ↦ absurd ⟨k, Finset.mem_univ k⟩ hS⟩
  have h2 : ∃ δ₂ > 0, ∀ ⦃j k : Fin (2 * g - 2)⦄, j < k → 2 * δ₂ ≤ ‖a k‖ - ‖a j‖ := by
    by_cases hP : P.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image (fun p ↦ ‖a p.2‖ - ‖a p.1‖) hP
      have hpos : 0 < ‖a p₀.2‖ - ‖a p₀.1‖ := sub_pos.mpr (ha.2 (Finset.mem_filter.mp hp₀).2)
      exact ⟨(‖a p₀.2‖ - ‖a p₀.1‖) / 2, div_pos hpos two_pos, fun j k hjk ↦ by
        linarith [hmin (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩)]⟩
    · exact ⟨1, one_pos, fun j k hjk ↦
        absurd ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩ hP⟩
  obtain ⟨δ₁, hδ₁, hle₁⟩ := h1
  obtain ⟨δ₂, hδ₂, hle₂⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs0 hsδ ↦ isOrderedModuli_cuspIShiftedRoots hs0
    (fun k ↦ by linarith [hle₁ k, lt_of_lt_of_le hsδ (min_le_left δ₁ δ₂)])
    (fun j k hjk ↦ by linarith [hle₂ hjk, lt_of_lt_of_le hsδ (min_le_right δ₁ δ₂)])⟩

/-- If `cuspIShiftedRoots a s` has ordered moduli, then `cuspIRoots a s` is injective. -/
theorem cuspIRoots_injective_of_shifted {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hord : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s)) :
    Function.Injective (cuspIRoots a s) := fun i j hij ↦
  hord.injective (by simp [cuspIShiftedRoots_def, hij])

/-- Exact translation invariance linking the genuine Bergman kernel of the unshifted Cusp I curve
to that of the ordered-modulus shifted Cusp I curve. -/
theorem bergmanKernelX_cuspIRoots_eq_shifted {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hinj : Function.Injective (cuspIRoots a s)) (x : ℂ) :
    Hyperelliptic.bergmanKernelX 1 (cuspIRoots a s) x =
      Hyperelliptic.bergmanKernelX 1 (cuspIShiftedRoots a s) (x + s) := by
  have h := Hyperelliptic.bergmanKernelX_shift (c := 1) (r := cuspIRoots a s)
    one_ne_zero hinj (-s) x
  rw [show (fun k ↦ cuspIRoots a s k - (-s)) = cuspIShiftedRoots a s from
    funext fun k ↦ by simp [cuspIShiftedRoots_def], sub_neg_eq_add] at h
  exact h.symm

/-- Branch-point tuple `(0, a_0, …, a_{2g-3})` for the cuspidal normalization
`Y : y² = x P(x)`. -/
def cuspNormRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) : Fin (2 * (g - 1) + 1) → ℂ :=
  prependOne 0 a

theorem cuspNormRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspNormRoots a = prependOne 0 a := rfl

@[simp, grind =] theorem cuspNormRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) :
    cuspNormRoots a 0 = 0 := rfl

@[simp, grind =] theorem cuspNormRoots_succ {g : ℕ} (a : Fin (2 * g - 2) → ℂ)
    (k : Fin (2 * g - 2)) : cuspNormRoots a ⟨k.val + 1, by omega⟩ = a k := by
  simp [cuspNormRoots, prependOne]

/-- Polynomial evaluation identity for the cuspidal normalization:
`evalPoly 1 (cuspNormRoots a) x = x * outerPoly a x`. -/
theorem evalPoly_cuspNormRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (x : ℂ) :
    Hyperelliptic.evalPoly 1 (cuspNormRoots a) x = x * outerPoly a x := by
  simpa [cuspNormRoots_def] using evalPoly_prependOne 0 a x

/-- Ordered-modulus property of `cuspNormRoots a` for `IsCuspOuterRoots a`. -/
theorem isOrderedModuli_cuspNormRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Hyperelliptic.IsOrderedModuli (cuspNormRoots a) :=
  isOrderedModuli_prependOne (fun k ↦ by simpa using ha.1 k) ha.2

/-- Branch-point tuple `(0, λ², λ, a_0, …, a_{2g-3})` for the Cusp II family
`y² = x(x - λ)(x - λ²) P(x)`. -/
def cuspIIRoots {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) : Fin (2 * g + 1) → ℂ :=
  prependThree 0 (lam ^ 2) lam a

theorem cuspIIRoots_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    cuspIIRoots a lam = prependThree 0 (lam ^ 2) lam a := rfl

@[simp, grind =] theorem cuspIIRoots_zero {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    cuspIIRoots a lam 0 = 0 := rfl

@[simp, grind =] theorem cuspIIRoots_one {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) : cuspIIRoots a lam ⟨1, by omega⟩ = lam ^ 2 := rfl

@[simp, grind =] theorem cuspIIRoots_two {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) : cuspIIRoots a lam ⟨2, by omega⟩ = lam := rfl

@[simp, grind =] theorem cuspIIRoots_add_three {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (k : Fin (2 * g - 2)) : cuspIIRoots a lam ⟨k.val + 3, by omega⟩ = a k := by
  simp [cuspIIRoots, prependThree]

/-- Polynomial evaluation identity for the Cusp II family:
`evalPoly 1 (cuspIIRoots a lam) x = x * (x - lam) * (x - lam ^ 2) * outerPoly a x`. -/
theorem evalPoly_cuspIIRoots {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam x : ℂ) :
    Hyperelliptic.evalPoly 1 (cuspIIRoots a lam) x =
      x * (x - lam) * (x - lam ^ 2) * outerPoly a x := by
  rw [cuspIIRoots_def, evalPoly_prependThree hg]; ring

/-- Ordered-modulus property of `cuspIIRoots a lam` when `0 < ‖lam‖ < 1` and `‖lam‖ < ‖a k‖`
for all `k`. -/
theorem isOrderedModuli_cuspIIRoots {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {lam : ℂ}
    (ha : IsCuspOuterRoots a) (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (hlama : ∀ k : Fin (2 * g - 2), ‖lam‖ < ‖a k‖) :
    Hyperelliptic.IsOrderedModuli (cuspIIRoots a lam) :=
  isOrderedModuli_prependThree (by simp [sq_pos_of_pos hlam0])
    (by rw [norm_pow]; nlinarith) hlama ha.2

/-- Ordered-modulus property of `cuspIIRoots a lam` for `2 ≤ g`, using only `‖lam‖ < ‖a 0‖`. -/
theorem isOrderedModuli_cuspIIRoots_of_first {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} {lam : ℂ} (ha : IsCuspOuterRoots a)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hlam_first : ‖lam‖ < ‖a ⟨0, by omega⟩‖) :
    Hyperelliptic.IsOrderedModuli (cuspIIRoots a lam) :=
  isOrderedModuli_cuspIIRoots ha hlam0 hlam1
    (fun k ↦ hlam_first.trans_le (ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from
      Nat.zero_le k.val)))

end HyperellipticFamilies

/-! ### 2. Unnormalized period quadratic form vs genuine Bergman kernel -/

noncomputable section

section PaperBergmanKernel

/-- The paper's unnormalized period-matrix Bergman kernel density in the local coordinate
`z = √x`: `4 ‖z‖² Re(m(z²)ᴴ (Im Z)⁻¹ m(z²)) / ‖f(z²)‖`, matching Section 2 eqs. `(2.1)`–`(2.8)`
of `arXiv:2005.11826v3`. By contrast, the genuine Bergman kernel `Hyperelliptic.bergmanKernelZ`
evaluates the Siegel quadratic form on the normalized vector `(periodA c r)⁻¹ *ᵥ m(z²)`. -/
def paperBergmanKernelZ {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm Z (Hyperelliptic.monomialVec g (z ^ 2)) / ‖f (z ^ 2)‖

theorem paperBergmanKernelZ_def {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (f : ℂ → ℂ) (z : ℂ) :
    paperBergmanKernelZ Z f z =
      4 * ‖z‖ ^ 2 * Matrix.siegelQuadForm Z (Hyperelliptic.monomialVec g (z ^ 2)) /
        ‖f (z ^ 2)‖ := rfl

/-- Nonnegativity of `paperBergmanKernelZ` for `Z` in the Siegel upper half-space. -/
theorem paperBergmanKernelZ_nonneg {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z.IsSiegelUpperHalf) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ paperBergmanKernelZ Z f z :=
  div_nonneg (mul_nonneg (by positivity) (Matrix.siegelQuadForm_nonneg hZ _)) (norm_nonneg _)

/-- Strict positivity of `paperBergmanKernelZ` for `1 ≤ g`, `Z` in the Siegel upper half-space,
`z ≠ 0`, and `f (z ^ 2) ≠ 0`. -/
theorem paperBergmanKernelZ_pos {g : ℕ} (hg : 1 ≤ g) {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z.IsSiegelUpperHalf) {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : f (z ^ 2) ≠ 0) :
    0 < paperBergmanKernelZ Z f z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  exact div_pos (mul_pos (by positivity)
    (Matrix.siegelQuadForm_pos hZ (Hyperelliptic.monomialVec_ne_zero hg (z ^ 2))))
    (norm_pos_iff.mpr hf)

/-- Shifted-exponent form of `paperBergmanKernelZ` matching eqs. `(2.1)`, `(2.3)`, `(2.5)`,
`(2.7)`, and `(2.8)` for `z ≠ 0`. -/
theorem paperBergmanKernelZ_eq_shifted {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    paperBergmanKernelZ Z f z =
      4 * Matrix.siegelQuadForm Z (fun i : Fin g ↦ (z ^ 2) ^ (i.val + 1)) /
        (‖z‖ ^ 2 * ‖f (z ^ 2)‖) := by
  have hsmul : (fun i : Fin g ↦ (z ^ 2) ^ (i.val + 1)) =
      (z ^ 2) • Hyperelliptic.monomialVec g (z ^ 2) := by
    ext i; simp [Hyperelliptic.monomialVec_apply, pow_succ']
  have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [paperBergmanKernelZ_def, hsmul, Matrix.siegelQuadForm_smul, norm_pow]
  field_simp [hzn]

/-- Explicit genus-one evaluation of `paperBergmanKernelZ`, matching eqs. `(3.8)` and `(5.4)`. -/
theorem paperBergmanKernelZ_genusOne_eq (Z : Matrix (Fin 1) (Fin 1) ℂ) (f : ℂ → ℂ) (z : ℂ) :
    paperBergmanKernelZ Z f z = 4 * ‖z‖ ^ 2 * ((Z 0 0).im)⁻¹ / ‖f (z ^ 2)‖ := by
  rw [paperBergmanKernelZ_def, Matrix.siegelQuadForm_eq_sum]
  simp only [Fin.sum_univ_one, Hyperelliptic.monomialVec_apply, Fin.val_zero, pow_zero, map_one,
    mul_one, Complex.one_re]
  congr 2
  by_cases h0 : (Z 0 0).im = 0
  · have hmat : Z.map Complex.im = 0 := by ext i j; fin_cases i; fin_cases j; exact h0
    rw [hmat, Matrix.inv_zero, h0, _root_.inv_zero]; rfl
  · have hmul : (Z.map Complex.im) * (Matrix.of fun _ _ : Fin 1 ↦ ((Z 0 0).im)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ h0]
    rw [Matrix.inv_eq_right_inv hmul]; rfl

/-- Explicit genus-two evaluation of `paperBergmanKernelZ` for symmetric `Im Z`, matching
eqs. `(2.2)`, `(2.4)`, and `(2.6)`. -/
theorem paperBergmanKernelZ_genusTwo_eq {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : (Z.map Complex.im).IsSymm) (f : ℂ → ℂ) (z : ℂ) :
    paperBergmanKernelZ Z f z =
      4 * ‖z‖ ^ 2 * ((Z.map Complex.im)⁻¹ 0 0 +
        2 * (Z.map Complex.im)⁻¹ 0 1 * (z ^ 2).re +
        (Z.map Complex.im)⁻¹ 1 1 * ‖z‖ ^ 4) / ‖f (z ^ 2)‖ := by
  have hinv_symm : (Z.map Complex.im)⁻¹ 1 0 = (Z.map Complex.im)⁻¹ 0 1 := by
    have h := Matrix.transpose_nonsing_inv (Z.map Complex.im)
    rw [hZ.eq] at h; exact congrFun (congrFun h 0) 1
  have hnorm4 : (conj (z ^ 2) * z ^ 2).re = ‖z‖ ^ 4 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_pow]; ring
  rw [paperBergmanKernelZ_def, Matrix.siegelQuadForm_eq_sum]
  simp only [Fin.sum_univ_two, Hyperelliptic.monomialVec_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, map_one, one_mul, mul_one, Complex.one_re, hinv_symm, hnorm4,
    Complex.conj_re]
  ring

end PaperBergmanKernel

/-! ### 3. Elementary integrals, Beta/elliptic constants, and binomial Taylor bounds -/

section ElementaryIntegrals

private lemma ae_Ioo_of_uIoc {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂volume.restrict (Ι a b), x ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hIoc
  exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hx⟩

private lemma hasDerivAt_sqrt_sub {c x : ℝ} (h : 0 < c - x) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (c - u)) (-(1 / (2 * Real.sqrt (c - x)))) x := by
  have hsub : HasDerivAt (fun u : ℝ ↦ c - u) (-1) x := by
    simpa using (hasDerivAt_const x c).fun_sub (hasDerivAt_id x)
  exact ((Real.hasDerivAt_sqrt h.ne').comp x hsub).congr_deriv (by ring)

/-- Integrability of `s ↦ 1 / (s ^ α * √(t - s))` on `[1, t]` for every `α : ℝ` and `t > 1`. -/
theorem intervalIntegrable_inv_rpow_mul_sqrt_sub (α : ℝ) {t : ℝ} (ht : 1 < t) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / (s ^ α * Real.sqrt (t - s))) volume 1 t := by
  have hbase : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 1 t := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 (t - 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_sub_cancel, sub_zero] using (h0.comp_sub_left t).symm
  have hsqrt : IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (t - s)) volume 1 t := by
    refine hbase.congr_ae ?_
    filter_upwards [ae_Ioo_of_uIoc ht.le] with s hs
    rw [Real.rpow_neg (sub_pos.mpr hs.2).le, ← Real.sqrt_eq_rpow, one_div]
  have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ α)⁻¹) (uIcc 1 t) := by
    rw [Set.uIcc_of_le ht.le]
    refine ContinuousOn.inv₀ (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (by linarith [hs.1])) fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [hs.1]) α).ne'
  exact (hsqrt.continuousOn_mul hcont).congr fun _ _ ↦ by ring

/-- **Exact evaluation of eq. `(3.3)`**: for real `t > 1`,
`∫ s in 1..t, 1 / (s * √(t - s)) = (2 / √t) * log (√t + √(t - 1))`. -/
theorem integral_inv_mul_sqrt_sub_eq {t : ℝ} (ht : 1 < t) :
    (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) =
      (2 / Real.sqrt t) * Real.log (Real.sqrt t + Real.sqrt (t - 1)) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  let F : ℝ → ℝ := fun s ↦
    -(2 / Real.sqrt t) * Real.log ((Real.sqrt t + Real.sqrt (t - s)) / Real.sqrt s)
  have hcont : ContinuousOn F (Icc 1 t) := by
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun s hs ↦ ?_)
    · refine (continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub continuousOn_id))).div
        Real.continuous_sqrt.continuousOn fun s hs ↦ (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
    · exact (div_pos (add_pos_of_pos_of_nonneg hst (Real.sqrt_nonneg _))
        (Real.sqrt_pos.mpr (by linarith [hs.1]))).ne'
  have hderiv : ∀ s ∈ Ioo (1 : ℝ) t, HasDerivAt F (1 / (s * Real.sqrt (t - s))) s := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hsts : 0 < Real.sqrt (t - s) := Real.sqrt_pos.mpr hts
    have hnum_pos : 0 < Real.sqrt t + Real.sqrt (t - s) := add_pos hst hsts
    have hd_num : HasDerivAt (fun u : ℝ ↦ Real.sqrt t + Real.sqrt (t - u))
        (-(1 / (2 * Real.sqrt (t - s)))) s := by
      simpa using (hasDerivAt_const s (Real.sqrt t)).fun_add (hasDerivAt_sqrt_sub hts)
    have hd_quot := hd_num.fun_div (Real.hasDerivAt_sqrt hs0.ne') hss.ne'
    refine ((hd_quot.log (div_pos hnum_pos hss).ne').const_mul (-(2 / Real.sqrt t))).congr_deriv ?_
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hsq_ts : Real.sqrt (t - s) ^ 2 = t - s := Real.sq_sqrt hts.le
    field_simp [hst.ne', hss.ne', hsts.ne', hnum_pos.ne']
    calc -(s * (-Real.sqrt s ^ 2 - Real.sqrt (t - s) * (Real.sqrt t + Real.sqrt (t - s))))
        = s * (Real.sqrt s ^ 2 + Real.sqrt (t - s) ^ 2 + Real.sqrt (t - s) * Real.sqrt t) := by
            ring
      _ = s * (Real.sqrt t ^ 2 + Real.sqrt (t - s) * Real.sqrt t) := by
            rw [hsq_s, hsq_ts, hsq_t]; ring
      _ = Real.sqrt t * Real.sqrt s ^ 2 * (Real.sqrt t + Real.sqrt (t - s)) := by
            rw [hsq_s]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / (s * Real.sqrt (t - s))) volume 1 t := by
    simpa [Real.rpow_one] using intervalIntegrable_inv_rpow_mul_sqrt_sub 1 ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont hderiv hint]
  simp only [F, sub_self, Real.sqrt_zero, add_zero, div_self hst.ne', Real.log_one, mul_zero,
    Real.sqrt_one, div_one]
  ring

/-- Quantitative `O(1 / t)` error bound for eq. `(3.3)`: for every `t > 1`,
`|√t * ∫ s in 1..t, 1 / (s * √(t - s)) - (log t + 2 * log 2)| ≤ 2 / t`. -/
theorem abs_sqrt_mul_integral_inv_mul_sqrt_sub_log_le {t : ℝ} (ht : 1 < t) :
    |Real.sqrt t * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) -
        (Real.log t + 2 * Real.log 2)| ≤ 2 / t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hcancel : Real.sqrt t * ((2 / Real.sqrt t) * Real.log (Real.sqrt t + Real.sqrt (t - 1))) =
      2 * Real.log (Real.sqrt t + Real.sqrt (t - 1)) := by field_simp [hst.ne']
  rw [integral_inv_mul_sqrt_sub_eq ht, hcancel]
  set r : ℝ := Real.sqrt (1 - t⁻¹)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht))
  have hr_sq : r ^ 2 = 1 - t⁻¹ := Real.sq_sqrt (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ht).le)
  have hr_lt : r < 1 := by nlinarith [inv_pos.mpr ht0]
  have hfac : Real.sqrt t + Real.sqrt (t - 1) = Real.sqrt t * 2 * ((1 + r) / 2) := by
    have htm1 : Real.sqrt (t - 1) = Real.sqrt t * r := by
      rw [← Real.sqrt_mul ht0.le]; congr 1; field_simp [ht0.ne']
    rw [htm1]; ring
  set u : ℝ := (1 + r) / 2
  have hu_half : 1 / 2 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_lt : u < 1 := by dsimp [u]; linarith
  have hlog_eq : 2 * Real.log (Real.sqrt t + Real.sqrt (t - 1)) - (Real.log t + 2 * Real.log 2) =
      2 * Real.log u := by
    rw [hfac, Real.log_mul (mul_pos hst two_pos).ne' hu_pos.ne',
      Real.log_mul hst.ne' two_ne_zero, Real.log_sqrt ht0.le]; ring
  rw [hlog_eq, abs_mul, abs_of_pos two_pos, abs_of_neg (Real.log_neg hu_pos hu_lt), ← Real.log_inv]
  have h1mu : 1 - u ≤ 1 / (2 * t) := by
    have hdiff : (1 - r) * (1 + r) = t⁻¹ := by nlinarith
    have h1mr : 1 - r ≤ t⁻¹ := by nlinarith
    dsimp [u]; rw [one_div, mul_inv]; linarith
  have hlog_le : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
  have huinv_sub : u⁻¹ - 1 ≤ 1 / t := by
    rw [show u⁻¹ - 1 = (1 - u) / u by field_simp [hu_pos.ne'], div_le_iff₀ hu_pos]
    have : (1 / t) * (1 / 2) = 1 / (2 * t) := by ring
    nlinarith [div_pos one_pos ht0]
  calc 2 * Real.log u⁻¹ ≤ 2 * (1 / t) := by linarith
    _ = 2 / t := by ring

/-- Leading asymptotic of eq. `(3.3)`:
`(√t / log t) * ∫ s in 1..t, 1 / (s * √(t - s)) → 1` as `t → +∞`. -/
theorem tendsto_sqrt_div_log_mul_integral_inv_mul_sqrt_sub :
    Tendsto (fun t : ℝ ↦
      (Real.sqrt t / Real.log t) * ∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h2 : Tendsto (fun t : ℝ ↦ 2 * Real.log 2 / Real.log t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h1.const_mul (2 * Real.log 2)
  have h3 : Tendsto (fun t : ℝ ↦ (2 / t) / Real.log t) atTop (𝓝 0) := by
    have htinv : Tendsto (fun t : ℝ ↦ 2 / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using htinv.mul h1
  have hrem : Tendsto (fun t : ℝ ↦
      (Real.sqrt t / Real.log t) * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) - 1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (2 * Real.log 2 + 2 / t) / Real.log t) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hbound := abs_sqrt_mul_integral_inv_mul_sqrt_sub_log_le ht
      have heq : (Real.sqrt t / Real.log t) *
            (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) - 1 =
          (Real.sqrt t * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) -
            (Real.log t + 2 * Real.log 2) + 2 * Real.log 2) / Real.log t := by
        field_simp [hlog_pos.ne']; ring
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hlog_pos]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      calc |Real.sqrt t * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) -
              (Real.log t + 2 * Real.log 2) + 2 * Real.log 2|
          ≤ |Real.sqrt t * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) -
              (Real.log t + 2 * Real.log 2)| + |2 * Real.log 2| := abs_add_le _ _
        _ ≤ 2 / t + 2 * Real.log 2 := by
            rw [abs_of_pos (mul_pos two_pos (Real.log_pos one_lt_two))]; linarith
        _ = 2 * Real.log 2 + 2 / t := by ring
    · have hadd := h2.add h3
      rw [add_zero] at hadd
      exact hadd.congr fun t ↦ by ring
  simpa using hrem.add_const (1 : ℝ)

/-- **Integration-by-parts recurrence of eq. `(3.5)`**: for `0 < α` and `1 < t`,
`∫ s in 1..t, 1 / (s ^ (α + 1) * √(t - s)) = √(t - 1) / (α * t) + ((2α - 1) / (2α * t)) * ...`. -/
theorem integral_inv_rpow_add_one_mul_sqrt_sub_eq {α t : ℝ} (hα : 0 < α) (ht : 1 < t) :
    (∫ s in (1 : ℝ)..t, 1 / (s ^ (α + 1) * Real.sqrt (t - s))) =
      Real.sqrt (t - 1) / (α * t) +
        ((2 * α - 1) / (2 * α * t)) * ∫ s in (1 : ℝ)..t, 1 / (s ^ α * Real.sqrt (t - s)) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  let G : ℝ → ℝ := fun s ↦ -(Real.sqrt (t - s) / (α * t * s ^ α))
  let g : ℝ → ℝ := fun s ↦
    1 / (s ^ (α + 1) * Real.sqrt (t - s)) -
      ((2 * α - 1) / (2 * α * t)) * (1 / (s ^ α * Real.sqrt (t - s)))
  have hcont : ContinuousOn G (Icc 1 t) := by
    refine ContinuousOn.neg <| (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
        Or.inl (by linarith [hs.1]))) fun s hs ↦
      (mul_pos (mul_pos hα ht0) (Real.rpow_pos_of_pos (by linarith [hs.1]) α)).ne'
  have hderiv : ∀ s ∈ Ioo (1 : ℝ) t, HasDerivAt G (g s) s := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsts : 0 < Real.sqrt (t - s) := Real.sqrt_pos.mpr hts
    have hsa : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
    have hd_den : HasDerivAt (fun u : ℝ ↦ α * t * u ^ α) (α * t * (α * s ^ (α - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).const_mul (α * t)
    refine ((hasDerivAt_sqrt_sub hts).fun_div hd_den
        (mul_pos (mul_pos hα ht0) hsa).ne').fun_neg.congr_deriv ?_
    have hrpow1 : s ^ (α + 1) = s ^ α * s := by rw [Real.rpow_add hs0, Real.rpow_one]
    have hrpowm1 : s ^ (α - 1) * s = s ^ α := by
      rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
    have hsq_ts : Real.sqrt (t - s) ^ 2 = t - s := Real.sq_sqrt hts.le
    dsimp only [g]; rw [hrpow1]
    field_simp [hα.ne', ht0.ne', hs0.ne', hsa.ne', hsts.ne']
    have hsub1 : s * (2 * Real.sqrt (t - s) ^ 2 * α * s ^ (α - 1)) =
        2 * (t - s) * α * s ^ α := by
      rw [hsq_ts]
      calc s * (2 * (t - s) * α * s ^ (α - 1)) = 2 * (t - s) * α * (s ^ (α - 1) * s) := by ring
        _ = 2 * (t - s) * α * s ^ α := by rw [hrpowm1]
    linarith [hsub1]
  have hint1 := intervalIntegrable_inv_rpow_mul_sqrt_sub (α + 1) ht
  have hint2 := intervalIntegrable_inv_rpow_mul_sqrt_sub α ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont hderiv
    (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  simp only [G, sub_self, Real.sqrt_zero, zero_div, neg_zero, Real.one_rpow, mul_one, zero_sub,
    neg_neg] at hftc
  linarith

/-- **Integration-by-parts identity of eq. `(3.4)`**: special case `α = 1`. -/
theorem integral_inv_sq_mul_sqrt_sub_eq {t : ℝ} (ht : 1 < t) :
    (∫ s in (1 : ℝ)..t, 1 / (s ^ 2 * Real.sqrt (t - s))) =
      Real.sqrt (t - 1) / t +
        (1 / (2 * t)) * ∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s)) := by
  have h := integral_inv_rpow_add_one_mul_sqrt_sub_eq (α := 1) one_pos ht
  have h1 : (∫ s in (1 : ℝ)..t, 1 / (s ^ ((1 : ℝ) + 1) * Real.sqrt (t - s))) =
      ∫ s in (1 : ℝ)..t, 1 / (s ^ 2 * Real.sqrt (t - s)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by norm_num
  have h2 : (∫ s in (1 : ℝ)..t, 1 / (s ^ (1 : ℝ) * Real.sqrt (t - s))) =
      ∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [h1, h2] at h
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul, mul_one] at h
  exact h

/-- **Leading asymptotic of eq. `(3.5)`**: for any `1 ≤ α`,
`√t * ∫ s in 1..t, 1 / (s ^ (α + 1) * √(t - s)) → 1 / α` as `t → +∞`. -/
theorem tendsto_sqrt_mul_integral_inv_rpow_add_one_mul_sqrt_sub {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (fun t : ℝ ↦
      Real.sqrt t * ∫ s in (1 : ℝ)..t, 1 / (s ^ (α + 1) * Real.sqrt (t - s)))
      atTop (𝓝 (1 / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hterm1 : Tendsto (fun t : ℝ ↦ Real.sqrt t * (Real.sqrt (t - 1) / (α * t)))
      atTop (𝓝 (1 / α)) := by
    have hsub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t⁻¹) / α) atTop (𝓝 (1 / α)) := by
      simpa [Real.sqrt_one] using (Real.continuous_sqrt.tendsto (1 : ℝ) |>.comp hsub).div_const α
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have h1 : Real.sqrt (1 - t⁻¹) = Real.sqrt (t - 1) / Real.sqrt t := by
      rw [← Real.sqrt_div (sub_nonneg.mpr ht.le)]; congr 1; field_simp [ht0.ne']
    rw [h1]; have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [hst.ne', ht0.ne', hα0.ne']; nlinarith [hsq]
  have hterm2 : Tendsto (fun t : ℝ ↦
      Real.sqrt t * (((2 * α - 1) / (2 * α * t)) *
        ∫ s in (1 : ℝ)..t, 1 / (s ^ α * Real.sqrt (t - s)))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    have hupper : Tendsto (fun t : ℝ ↦
        ((2 * α - 1) / (2 * α)) * ((Real.log t + 2 * Real.log 2 + 2 / t) / t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 2 * Real.log 2 / t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * Real.log 2)
      have h2 : Tendsto (fun t : ℝ ↦ 2 / (t * t)) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul (2 : ℝ)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      have hsum : Tendsto (fun t : ℝ ↦ (Real.log t + 2 * Real.log 2 + 2 / t) / t) atTop (𝓝 0) := by
        have := (hlog_div.add h1).add h2; rw [add_zero, add_zero] at this
        exact this.congr fun t ↦ by ring
      simpa using hsum.const_mul ((2 * α - 1) / (2 * α))
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_nonneg (Real.sqrt_nonneg t) (mul_nonneg (div_nonneg (by linarith) (by positivity))
        (intervalIntegral.integral_nonneg ht.le fun s hs ↦
          div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) α)
            (Real.sqrt_nonneg _))))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hint_le : (∫ s in (1 : ℝ)..t, 1 / (s ^ α * Real.sqrt (t - s))) ≤
          ∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s)) := by
        refine intervalIntegral.integral_mono_on ht.le
          (intervalIntegrable_inv_rpow_mul_sqrt_sub α ht)
          (by simpa [Real.rpow_one] using intervalIntegrable_inv_rpow_mul_sqrt_sub 1 ht)
          fun s hs ↦ ?_
        by_cases hst_eq : Real.sqrt (t - s) = 0
        · simp [hst_eq]
        · have hsts_pos : 0 < Real.sqrt (t - s) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hst_eq)
          have hs_ge : s ≤ s ^ α := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs.1 hα
          exact one_div_le_one_div_of_le (mul_pos (by linarith [hs.1]) hsts_pos)
            (mul_le_mul_of_nonneg_right hs_ge hsts_pos.le)
      have hI1_le : Real.sqrt t * (∫ s in (1 : ℝ)..t, 1 / (s * Real.sqrt (t - s))) ≤
          Real.log t + 2 * Real.log 2 + 2 / t := by
        linarith [(abs_le.mp (abs_sqrt_mul_integral_inv_mul_sqrt_sub_log_le ht)).2]
      have hcoeff_nn : 0 ≤ (2 * α - 1) / (2 * α * t) := div_nonneg (by linarith) (by positivity)
      calc Real.sqrt t * (((2 * α - 1) / (2 * α * t)) *
              ∫ s in (1 : ℝ)..t, 1 / (s ^ α * Real.sqrt (t - s)))
          = ((2 * α - 1) / (2 * α * t)) *
              (Real.sqrt t * ∫ s in (1 : ℝ)..t, 1 / (s ^ α * Real.sqrt (t - s))) := by ring
        _ ≤ ((2 * α - 1) / (2 * α * t)) * (Real.log t + 2 * Real.log 2 + 2 / t) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hint_le hst.le).trans hI1_le) hcoeff_nn
        _ = ((2 * α - 1) / (2 * α)) * ((Real.log t + 2 * Real.log 2 + 2 / t) / t) := by ring
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [integral_inv_rpow_add_one_mul_sqrt_sub_eq hα0 ht, mul_add]

/-- Leading asymptotic of eq. `(3.4)`:
`√t * ∫ s in 1..t, 1 / (s² * √(t - s)) → 1` as `t → +∞`. -/
theorem tendsto_sqrt_mul_integral_inv_sq_mul_sqrt_sub :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * ∫ s in (1 : ℝ)..t, 1 / (s ^ 2 * Real.sqrt (t - s)))
      atTop (𝓝 1) := by
  have h := tendsto_sqrt_mul_integral_inv_rpow_add_one_mul_sqrt_sub (α := 1) le_rfl
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by norm_num

/-- Integer-exponent specialization of eq. `(3.5)`: for any `1 ≤ n`,
`√t * ∫ s in 1..t, 1 / (s ^ (n + 1) * √(t - s)) → 1 / n` as `t → +∞`. -/
theorem tendsto_sqrt_mul_integral_inv_pow_mul_sqrt_sub {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * ∫ s in (1 : ℝ)..t, 1 / (s ^ (n + 1) * Real.sqrt (t - s)))
      atTop (𝓝 (1 / (n : ℝ))) := by
  have h := tendsto_sqrt_mul_integral_inv_rpow_add_one_mul_sqrt_sub
    (α := (n : ℝ)) (by exact_mod_cast hn)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

/-- Integrability of `u ↦ 1 / √(u * (1 - u))` on `[0, 1]`. -/
theorem intervalIntegrable_inv_sqrt_mul_one_sub :
    IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sqrt (u * (1 - u))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (by simpa using h1.comp_sub_left 1 :
      IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 1 0).symm
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ 1 / Real.sqrt (u * (1 - u)))
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (u * (1 - u))) (Ioo 0 1) :=
      continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))
        fun u hu ↦ (Real.sqrt_pos.mpr (mul_pos hu.1 (sub_pos.mpr hu.2))).ne'
    rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
      rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine ((h1.add h2).const_mul (Real.sqrt 2)).mono_fun' hmeas ?_
  filter_upwards [ae_Ioo_of_uIoc zero_le_one] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), one_div,
    Real.rpow_neg hu.1.le, Real.rpow_neg (sub_nonneg.mpr hu.2.le),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hu.1.le, mul_inv]
  have hsqrt2 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
    rw [one_div, Real.sqrt_inv, inv_inv]
  have hpos1 : 0 ≤ (Real.sqrt u)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpos2 : 0 ≤ (Real.sqrt (1 - u))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  by_cases hu_half : u ≤ 1 / 2
  · have := hsqrt2 ▸ inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt (by linarith : 1 / 2 ≤ 1 - u))
    nlinarith [Real.sqrt_nonneg 2]
  · have := hsqrt2 ▸ inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt (by linarith : 1 / 2 ≤ u))
    nlinarith [Real.sqrt_nonneg 2]

/-- Euler Beta integral `∫ u in 0..1, 1 / √(u * (1 - u)) = π`. -/
theorem integral_inv_sqrt_mul_one_sub :
    (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u * (1 - u))) = Real.pi := by
  let F : ℝ → ℝ := fun u ↦ 2 * Real.arcsin (Real.sqrt u)
  have hcont : ContinuousOn F (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt).continuousOn
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1 / Real.sqrt (u * (1 - u))) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsu_lt : Real.sqrt u < 1 := by
      have : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le; nlinarith
    have hd_arcsin := Real.hasDerivAt_arcsin (x := Real.sqrt u) (by linarith) (by linarith)
    refine ((hd_arcsin.comp u (Real.hasDerivAt_sqrt hu0.ne')).const_mul 2).congr_deriv ?_
    rw [Real.sq_sqrt hu0.le, Real.sqrt_mul hu0.le]
    have h1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr hu1
    field_simp [hsu_pos.ne', h1u.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    intervalIntegrable_inv_sqrt_mul_one_sub]
  simp only [F, Real.sqrt_one, Real.arcsin_one, Real.sqrt_zero, Real.arcsin_zero, mul_zero,
    sub_zero]
  ring

private lemma sqrt_div_one_sub_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u / Real.sqrt (u * (1 - u)) = Real.sqrt (u / (1 - u)) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Real.sqrt_div hu0.le, Real.sqrt_mul hu0.le]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hs1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr hu1
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  field_simp [hsu.ne', hs1u.ne']
  exact hsq.symm

/-- Integrability of `u ↦ √(u / (1 - u))` on `[0, 1]`. -/
theorem intervalIntegrable_sqrt_div_one_sub :
    IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (u / (1 - u))) volume 0 1 := by
  have hmul : IntervalIntegrable (fun u : ℝ ↦ u / Real.sqrt (u * (1 - u))) volume 0 1 :=
    (intervalIntegrable_inv_sqrt_mul_one_sub.continuousOn_mul
      (continuousOn_id (s := uIcc (0 : ℝ) 1))).congr fun _ _ ↦ by simp [div_eq_mul_inv]
  refine hmul.congr_ae ?_
  filter_upwards [ae_Ioo_of_uIoc zero_le_one] with u hu
  exact sqrt_div_one_sub_eq hu

private lemma integral_one_sub_div_sqrt_mul_one_sub :
    (∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u))) = Real.pi / 2 := by
  have hsymm : (∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u))) =
      ∫ u in (0 : ℝ)..1, u / Real.sqrt (u * (1 - u)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ v / Real.sqrt (v * (1 - v))) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u / Real.sqrt (u * (1 - u))) volume 0 1 :=
    (intervalIntegrable_inv_sqrt_mul_one_sub.continuousOn_mul
      (continuousOn_id (s := uIcc (0 : ℝ) 1))).congr fun _ _ ↦ by simp [div_eq_mul_inv]
  have h1u_cont : ContinuousOn (fun u : ℝ ↦ 1 - u) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hint_1u : IntervalIntegrable (fun u : ℝ ↦ (1 - u) / Real.sqrt (u * (1 - u))) volume 0 1 :=
    (intervalIntegrable_inv_sqrt_mul_one_sub.continuousOn_mul h1u_cont).congr fun _ _ ↦ by
      simp [div_eq_mul_inv]
  have hsum : (∫ u in (0 : ℝ)..1, u / Real.sqrt (u * (1 - u))) +
      (∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u))) = Real.pi := by
    rw [← intervalIntegral.integral_add hint_u hint_1u, ← integral_inv_sqrt_mul_one_sub]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Euler Beta integral `∫ u in 0..1, √(u / (1 - u)) = π / 2`. -/
theorem integral_sqrt_div_one_sub :
    (∫ u in (0 : ℝ)..1, Real.sqrt (u / (1 - u))) = Real.pi / 2 := by
  have h1 : (∫ u in (0 : ℝ)..1, u / Real.sqrt (u * (1 - u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (u / (1 - u)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    exact sqrt_div_one_sub_eq ⟨hmem.1, lt_of_le_of_ne hmem.2 hu1⟩
  have hsymm : (∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u))) =
      ∫ u in (0 : ℝ)..1, u / Real.sqrt (u * (1 - u)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ v / Real.sqrt (v * (1 - v))) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← hcomp]; exact intervalIntegral.integral_congr fun _ _ ↦ by congr 2; ring
  rw [← h1, ← hsymm, integral_one_sub_div_sqrt_mul_one_sub]

/-- Euler Beta integral `∫ v in 0..1, √(v⁻¹ - 1) = π / 2`, evaluating the constant `c_7` in
Section 7 (Lemma 7.2). -/
theorem integral_sqrt_inv_sub_one :
    (∫ v in (0 : ℝ)..1, Real.sqrt (v⁻¹ - 1)) = Real.pi / 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ Real.sqrt (u / (1 - u))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← integral_sqrt_div_one_sub, ← hcomp]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv0 _
  have hv : v ≠ 0 := hv0
  congr 1; field_simp [hv]; ring

/-- The exact Cusp II Beta integral `∫ u in 0..1, u ^ n / √(1 - u)`. -/
def cuspIIBeta (n : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ n / Real.sqrt (1 - u)

theorem cuspIIBeta_def (n : ℕ) :
    cuspIIBeta n = ∫ u in (0 : ℝ)..1, u ^ n / Real.sqrt (1 - u) := rfl

/-- Integrability of the `cuspIIBeta n` integrand on `[0, 1]`. -/
theorem intervalIntegrable_cuspIIBeta (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ n / Real.sqrt (1 - u)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (by simpa using h1.comp_sub_left 1 :
      IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 1 0).symm
  have hsqrt : IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sqrt (1 - u)) volume 0 1 := by
    refine h2.congr_ae ?_
    filter_upwards [ae_Ioo_of_uIoc zero_le_one] with u hu
    rw [Real.rpow_neg (sub_nonneg.mpr hu.2.le), ← Real.sqrt_eq_rpow, one_div]
  exact (hsqrt.continuousOn_mul (continuousOn_pow n (s := uIcc (0 : ℝ) 1))).congr
    fun _ _ ↦ by ring

/-- Base case `cuspIIBeta 0 = 2`. -/
theorem cuspIIBeta_zero : cuspIIBeta 0 = 2 := by
  rw [cuspIIBeta_def]
  let F : ℝ → ℝ := fun u ↦ -2 * Real.sqrt (1 - u)
  have hcont : ContinuousOn F (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id))
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (u ^ 0 / Real.sqrt (1 - u)) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    refine ((hasDerivAt_sqrt_sub h1u).const_mul (-2)).congr_deriv ?_
    have hsq : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
    simp only [pow_zero]; field_simp [hsq.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (intervalIntegrable_cuspIIBeta 0)]
  simp [F]

/-- Integration-by-parts recurrence for the Cusp II Beta integral:
`cuspIIBeta (n + 1) = (2 * (n + 1) : ℝ) / (2 * n + 3) * cuspIIBeta n`. -/
theorem cuspIIBeta_succ (n : ℕ) :
    cuspIIBeta (n + 1) = (2 * (n + 1) : ℝ) / (2 * n + 3) * cuspIIBeta n := by
  let H : ℝ → ℝ := fun u ↦ -2 * u ^ (n + 1) * Real.sqrt (1 - u)
  let h : ℝ → ℝ := fun u ↦
    (2 * (n : ℝ) + 3) * (u ^ (n + 1) / Real.sqrt (1 - u)) -
      (2 * ((n : ℝ) + 1)) * (u ^ n / Real.sqrt (1 - u))
  have hcont : ContinuousOn H (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_pow (n + 1))).mul
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id))
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt H (h u) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hs1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
    have hd1 : HasDerivAt (fun v : ℝ ↦ -2 * v ^ (n + 1)) (-2 * ((n + 1 : ℕ) * u ^ n)) u :=
      (hasDerivAt_pow (n + 1) u).const_mul (-2)
    refine (hd1.fun_mul (hasDerivAt_sqrt_sub h1u)).congr_deriv ?_
    have hsq : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u := Real.mul_self_sqrt h1u.le
    dsimp only [h]; push_cast; field_simp [hs1u.ne']
    rw [pow_succ, show Real.sqrt (1 - u) ^ 1 = Real.sqrt (1 - u) from pow_one _]
    calc -(2 * ((n : ℝ) + 1) * u ^ n * (Real.sqrt (1 - u) * Real.sqrt (1 - u))) + u ^ n * u
        = -(2 * ((n : ℝ) + 1) * u ^ n * (1 - u)) + u ^ n * u := by rw [hsq]
      _ = u ^ n * u * (2 * (n : ℝ) + 3) - 2 * ((n : ℝ) + 1) * u ^ n := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (((intervalIntegrable_cuspIIBeta (n + 1)).const_mul _).sub
      ((intervalIntegrable_cuspIIBeta n).const_mul _))
  rw [intervalIntegral.integral_sub ((intervalIntegrable_cuspIIBeta (n + 1)).const_mul _)
      ((intervalIntegrable_cuspIIBeta n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← cuspIIBeta_def, ← cuspIIBeta_def] at hftc
  simp only [H, sub_self, Real.sqrt_zero, mul_zero, zero_pow (Nat.succ_ne_zero n),
    sub_zero] at hftc
  have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hden]; linarith

/-- Explicit value `cuspIIBeta 1 = 4 / 3`. -/
theorem cuspIIBeta_one : cuspIIBeta 1 = 4 / 3 := by
  rw [cuspIIBeta_succ 0, cuspIIBeta_zero]; norm_num

/-- Strict positivity of `cuspIIBeta n` for every `n : ℕ`. -/
theorem cuspIIBeta_pos (n : ℕ) : 0 < cuspIIBeta n := by
  induction n with
  | zero => rw [cuspIIBeta_zero]; norm_num
  | succ k ih =>
    rw [cuspIIBeta_succ k]; exact mul_pos (div_pos (by positivity) (by positivity)) ih

/-- Positive Cusp I elliptic constant `2 ∫ u in 0..1, 1 / √(u * (1 - u) * (2 - u))`
(corresponding to `-c_5` in Lemma 5.2 with the positive real square
root). -/
def cuspIConstC5 : ℝ := 2 * ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u * (1 - u) * (2 - u))

theorem cuspIConstC5_def :
    cuspIConstC5 = 2 * ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u * (1 - u) * (2 - u)) := rfl

/-- Positive Cusp I elliptic constant `2 ∫ u in 0..1, (1 - u) / √(u * (1 - u) * (2 - u))`
(corresponding to `c_4` in Section 5 with the positive real square root). -/
def cuspIConstC4 : ℝ := 2 * ∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u) * (2 - u))

theorem cuspIConstC4_def :
    cuspIConstC4 = 2 * ∫ u in (0 : ℝ)..1, (1 - u) / Real.sqrt (u * (1 - u) * (2 - u)) := rfl

/-- Integrability of all Cusp I moments `u ↦ (u - 1) ^ k / √(u * (1 - u) * (2 - u))` on `[0, 1]`. -/
theorem intervalIntegrable_cuspI_moment (k : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (u - 1) ^ k / Real.sqrt (u * (1 - u) * (2 - u)))
      volume 0 1 := by
  have hcont : ContinuousOn (fun u : ℝ ↦ (u - 1) ^ k / Real.sqrt (2 - u)) (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ((continuousOn_id.sub continuousOn_const).pow k).div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id))
      fun u hu ↦ (Real.sqrt_pos.mpr (by linarith [hu.2])).ne'
  refine (intervalIntegrable_inv_sqrt_mul_one_sub.continuousOn_mul hcont).congr_ae ?_
  filter_upwards [ae_Ioo_of_uIoc zero_le_one] with u hu
  rw [Real.sqrt_mul (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))]; ring

/-- Integrability of the `cuspIConstC5` integrand on `[0, 1]`. -/
theorem intervalIntegrable_cuspIConstC5 :
    IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sqrt (u * (1 - u) * (2 - u))) volume 0 1 := by
  simpa using intervalIntegrable_cuspI_moment 0

/-- Integrability of the `cuspIConstC4` integrand on `[0, 1]`. -/
theorem intervalIntegrable_cuspIConstC4 :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u) / Real.sqrt (u * (1 - u) * (2 - u))) volume 0 1 :=
  (intervalIntegrable_cuspI_moment 1).neg.congr fun u _ ↦ by
    change -((u - 1) ^ 1 / Real.sqrt (u * (1 - u) * (2 - u))) = _
    rw [pow_one, ← neg_div, neg_sub]

private lemma cuspI_weighted_bounds {f : ℝ → ℝ} (hf_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (hint1 : IntervalIntegrable (fun u : ℝ ↦ f u / Real.sqrt (u * (1 - u))) volume 0 1)
    (hint2 : IntervalIntegrable (fun u : ℝ ↦ f u / Real.sqrt (u * (1 - u) * (2 - u))) volume 0 1) :
    (Real.sqrt 2)⁻¹ * (∫ u in (0 : ℝ)..1, f u / Real.sqrt (u * (1 - u))) ≤
        (∫ u in (0 : ℝ)..1, f u / Real.sqrt (u * (1 - u) * (2 - u))) ∧
      (∫ u in (0 : ℝ)..1, f u / Real.sqrt (u * (1 - u) * (2 - u))) ≤
        ∫ u in (0 : ℝ)..1, f u / Real.sqrt (u * (1 - u)) := by
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hint1.const_mul _) hint2 fun u hu ↦ ?_
    by_cases h0 : u * (1 - u) = 0
    · simp [h0]
    · have hpos : 0 < u * (1 - u) :=
        lt_of_le_of_ne (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (Ne.symm h0)
      rw [Real.sqrt_mul hpos.le, div_mul_eq_div_div, div_eq_mul_inv _ (Real.sqrt (2 - u)),
        mul_comm _ ((Real.sqrt (2 - u))⁻¹)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hu.2]))
          (Real.sqrt_le_sqrt (by linarith [hu.1])))
        (div_nonneg (hf_nn u hu) (Real.sqrt_nonneg _))
  · refine intervalIntegral.integral_mono_on zero_le_one hint2 hint1 fun u hu ↦ ?_
    by_cases h0 : u * (1 - u) = 0
    · simp [h0]
    · have hpos : 0 < u * (1 - u) :=
        lt_of_le_of_ne (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (Ne.symm h0)
      exact div_le_div_of_nonneg_left (hf_nn u hu) (Real.sqrt_pos.mpr hpos)
        (Real.sqrt_le_sqrt (by nlinarith [hu.2]))

/-- Explicit two-sided bounds `√2 * π ≤ cuspIConstC5 ≤ 2 * π`. -/
theorem cuspIConstC5_bounds :
    Real.sqrt 2 * Real.pi ≤ cuspIConstC5 ∧ cuspIConstC5 ≤ 2 * Real.pi := by
  have hb := cuspI_weighted_bounds (f := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    intervalIntegrable_inv_sqrt_mul_one_sub intervalIntegrable_cuspIConstC5
  rw [integral_inv_sqrt_mul_one_sub] at hb
  have h2s : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith [hsq]
  rw [cuspIConstC5_def]
  exact ⟨by calc Real.sqrt 2 * Real.pi = 2 * ((Real.sqrt 2)⁻¹ * Real.pi) := by rw [← mul_assoc, h2s]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (by norm_num), by linarith [hb.2]⟩

/-- Strict positivity of `cuspIConstC5`. -/
theorem cuspIConstC5_pos : 0 < cuspIConstC5 :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr two_pos) Real.pi_pos) cuspIConstC5_bounds.1

/-- Explicit two-sided bounds `π / √2 ≤ cuspIConstC4 ≤ π`. -/
theorem cuspIConstC4_bounds : Real.pi / Real.sqrt 2 ≤ cuspIConstC4 ∧ cuspIConstC4 ≤ Real.pi := by
  have h1u_cont : ContinuousOn (fun u : ℝ ↦ 1 - u) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hint_1u : IntervalIntegrable (fun u : ℝ ↦ (1 - u) / Real.sqrt (u * (1 - u))) volume 0 1 :=
    (intervalIntegrable_inv_sqrt_mul_one_sub.continuousOn_mul h1u_cont).congr fun _ _ ↦ by
      simp [div_eq_mul_inv]
  have hb := cuspI_weighted_bounds (f := fun u ↦ 1 - u) (fun _ hu ↦ sub_nonneg.mpr hu.2)
    hint_1u intervalIntegrable_cuspIConstC4
  rw [integral_one_sub_div_sqrt_mul_one_sub] at hb
  rw [cuspIConstC4_def]
  exact ⟨by calc Real.pi / Real.sqrt 2 = 2 * ((Real.sqrt 2)⁻¹ * (Real.pi / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (by norm_num), by linarith [hb.2]⟩

/-- Strict positivity of `cuspIConstC4`. -/
theorem cuspIConstC4_pos : 0 < cuspIConstC4 :=
  lt_of_lt_of_le (div_pos Real.pi_pos (Real.sqrt_pos.mpr two_pos)) cuspIConstC4_bounds.1

/-! ### 4. Complex principal-branch binomial Taylor bounds -/

/-- Any point `w : ℂ` with `‖w‖ < 1` satisfies `1 - w ∈ Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]

private lemma norm_cpow_ofReal {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℝ) : ‖ζ ^ (r : ℂ)‖ = ‖ζ‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm]

private lemma hasDerivAt_one_sub_cpow {z : ℂ} (hz : ‖z‖ < 1) (c : ℂ) :
    HasDerivAt (fun u : ℂ ↦ (1 - u) ^ c) (-c * (1 - z) ^ (c - 1)) z := by
  have hsub : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
  exact (hsub.cpow_const (c := c) (one_sub_mem_slitPlane_of_norm_lt_one hz)).congr_deriv (by ring)

private lemma norm_one_sub_cpow_sub_one_le {c : ℝ} {M : ℝ} (hc_le : c ≤ 1)
    (hM : |c| * (2 : ℝ) ^ (1 - c) ≤ M) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (c : ℂ) - 1‖ ≤ M * ‖w‖ := by
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      HasDerivWithinAt (fun u : ℂ ↦ (1 - u) ^ (c : ℂ))
        (((-c : ℝ) : ℂ) * (1 - z) ^ (((c - 1 : ℝ) : ℂ))) (closedBall 0 (1 / 2)) z := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz
    refine (hasDerivAt_one_sub_cpow (by linarith) (c : ℂ)).hasDerivWithinAt.congr_deriv ?_
    simp [Complex.ofReal_sub, Complex.ofReal_neg]
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖((-c : ℝ) : ℂ) * (1 - z) ^ (((c - 1 : ℝ) : ℂ))‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz
    have h1z_ge : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have h1z_ne : (1 - z) ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_cpow_ofReal h1z_ne]
    have hrpow : ‖1 - z‖ ^ (c - 1) ≤ (2 : ℝ) ^ (1 - c) := by
      calc ‖1 - z‖ ^ (c - 1) ≤ (1 / 2 : ℝ) ^ (c - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1z_ge (by linarith)
        _ = (2 : ℝ) ^ (1 - c) := by
            rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]; ring_nf
    exact (mul_le_mul_of_nonneg_left hrpow (abs_nonneg c)).trans hM
  have hmvt := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.mpr hw)
  simpa using hmvt

/-- First-order Taylor bound for the principal branch `(1 - w) ^ (-1/2)` on `‖w‖ ≤ 1 / 2`:
`‖(1 - w) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 2 * ‖w‖`. -/
theorem norm_cpow_neg_half_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 2 * ‖w‖ := by
  have hM : |-(1 / 2 : ℝ)| * (2 : ℝ) ^ (1 - -(1 / 2 : ℝ)) ≤ 2 := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    rw [show (1 - -(1 / 2 : ℝ)) = 3 / 2 by norm_num, abs_neg, abs_of_pos (by norm_num)]
    nlinarith [Real.rpow_nonneg two_pos.le (3 / 2 : ℝ)]
  simpa [Complex.ofReal_neg, Complex.ofReal_div] using
    norm_one_sub_cpow_sub_one_le (c := -(1 / 2 : ℝ)) (M := 2) (by norm_num) hM hw

/-- Second-order Taylor bound for the principal branch `(1 - w) ^ (-1/2)` on `‖w‖ ≤ 1 / 2`:
`‖(1 - w) ^ (-(1 / 2 : ℂ)) - (1 + w / 2)‖ ≤ 5 * ‖w‖ ^ 2`. -/
theorem norm_cpow_neg_half_sub_linear_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ)) - (1 + w / 2)‖ ≤ 5 * ‖w‖ ^ 2 := by
  have hq : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖(1 - z) ^ (-(3 / 2 : ℂ)) - 1‖ ≤ 10 * ‖z‖ := fun z hz ↦ by
    have hM : |-(3 / 2 : ℝ)| * (2 : ℝ) ^ (1 - -(3 / 2 : ℝ)) ≤ 10 := by
      have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 32 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      rw [show (1 - -(3 / 2 : ℝ)) = 5 / 2 by norm_num, abs_neg, abs_of_pos (by norm_num)]
      nlinarith [Real.rpow_nonneg two_pos.le (5 / 2 : ℝ)]
    simpa [Complex.ofReal_neg, Complex.ofReal_div] using
      norm_one_sub_cpow_sub_one_le (c := -(3 / 2 : ℝ)) (M := 10) (by norm_num) hM hz
  have hhd : ∀ z ∈ closedBall (0 : ℂ) ‖w‖,
      HasDerivWithinAt (fun u : ℂ ↦ (1 - u) ^ (-(1 / 2 : ℂ)) - (1 + u / 2))
        ((1 / 2 : ℂ) * ((1 - z) ^ (-(3 / 2 : ℂ)) - 1)) (closedBall 0 ‖w‖) z := by
    intro z hz
    have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall_zero_iff] using hz
    have hd1 := hasDerivAt_one_sub_cpow (by linarith : ‖z‖ < 1) (-(1 / 2 : ℂ))
    have hd2 : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) + u / 2) (1 / 2) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id z).div_const 2)
    refine (hd1.fun_sub hd2).hasDerivWithinAt.congr_deriv ?_
    ring_nf
  have hhb : ∀ z ∈ closedBall (0 : ℂ) ‖w‖,
      ‖(1 / 2 : ℂ) * ((1 - z) ^ (-(3 / 2 : ℂ)) - 1)‖ ≤ 5 * ‖w‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall_zero_iff] using hz
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [hq z (hzn.trans hw)]
  have hmvt := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    hhd hhb (mem_closedBall_self (norm_nonneg w)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [sq, mul_assoc] using hmvt

/-- First-order Taylor bound for the principal square root `(1 - w) ^ (1/2)` on `‖w‖ ≤ 1 / 2`:
`‖(1 - w) ^ (1 / 2 : ℂ) - 1‖ ≤ ‖w‖`. -/
theorem norm_cpow_half_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) ^ (1 / 2 : ℂ) - 1‖ ≤ ‖w‖ := by
  have hM : |(1 / 2 : ℝ)| * (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ 1 := by
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, abs_of_pos (by norm_num)]
    nlinarith [Real.rpow_nonneg two_pos.le (1 / 2 : ℝ)]
  simpa [Complex.ofReal_div] using
    norm_one_sub_cpow_sub_one_le (c := (1 / 2 : ℝ)) (M := 1) (by norm_num) hM hw

end ElementaryIntegrals

end

end Papers.arxiv_2005_11826
