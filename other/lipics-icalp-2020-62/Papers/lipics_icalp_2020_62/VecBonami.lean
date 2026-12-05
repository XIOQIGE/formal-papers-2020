module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.lipics_icalp_2020_62.Fourier
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Vector-Valued Multilinear Polynomials and Bonami Hypercontractivity

This module develops vector-valued multilinear polynomials `vecPolyEval c Z` indexed by
multi-indices `x : ι → A` over a finite alphabet `A` with distinguished `0 : A`, where each
coordinate `i : ι` carries an independent random vector `Z i : {a : A // a ≠ 0} → ℝ` with mean
`0`, identity covariance, and fourth-moment bound `E[(∑_a Z_{i,a} b_a)^4] ≤ R (∑_a b_a^2)^2`
(`HasVecMoments`, without requiring vanishing third moments).

## Main definitions

* `Papers.lipics_icalp_2020_62.vecMonom` and `Papers.lipics_icalp_2020_62.vecPolyEval`:
  vector-valued multilinear monomials and polynomial evaluation.
* `Papers.lipics_icalp_2020_62.vecExpectCoeff`, `Papers.lipics_icalp_2020_62.vecDerivCoeff`,
  `Papers.lipics_icalp_2020_62.vecInfluence`: coordinate splitting `E_t P`, `D_{t,a} P`, and
  influence `Inf_t[P]`.
* `Papers.lipics_icalp_2020_62.HasVecMoments`: shared moment interface satisfied by both
  discrete orthonormal basis embeddings (`discLaw`) and standard Gaussian vectors (`gaussLaw`).

## Main results

* `Papers.lipics_icalp_2020_62.hasVecMoments_discLaw` and
  `Papers.lipics_icalp_2020_62.hasVecMoments_gaussLaw`: discrete and Gaussian instances.
* `Papers.lipics_icalp_2020_62.integral_vecPolyEval_sq`: `E[P(Z)^2] = ∑ x, c x ^ 2`.
* `Papers.lipics_icalp_2020_62.integral_vecPolyEval_pow_four_le`: vector-valued Bonami Lemma
  `E[P(Z)^4] ≤ (max 16 (3 * R)) ^ k * (∑ x, c x ^ 2) ^ 2` for degree-`≤ k` polynomials.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_62

/-! ### Vector-valued multilinear polynomials and coordinate splitting -/

/-- Multilinear monomial `∏_{i : x i ≠ 0} Z i ⟨x i, _⟩` for `x : ι → A` and
`Z : ι → ({a : A // a ≠ 0} → ℝ)`. -/
def vecMonom {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    (x : ι → A) (Z : ι → ({a : A // a ≠ 0} → ℝ)) : ℝ :=
  ∏ i : ι, if hx : x i = 0 then 1 else Z i ⟨x i, hx⟩

theorem vecMonom_eq_prod {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    (x : ι → A) (Z : ι → ({a : A // a ≠ 0} → ℝ)) :
    vecMonom x Z = ∏ i : ι, if hx : x i = 0 then 1 else Z i ⟨x i, hx⟩ := by
  rw [vecMonom]

/-- Evaluation `P(Z) = ∑ x, c x * vecMonom x Z` of a vector-valued multilinear polynomial. -/
def vecPolyEval {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Zero A]
    (c : (ι → A) → ℝ) (Z : ι → ({a : A // a ≠ 0} → ℝ)) : ℝ :=
  ∑ x : ι → A, c x * vecMonom x Z

theorem vecPolyEval_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Zero A] (c : (ι → A) → ℝ) (Z : ι → ({a : A // a ≠ 0} → ℝ)) :
    vecPolyEval c Z = ∑ x : ι → A, c x * vecMonom x Z := by
  rw [vecPolyEval]

/-- Influence `∑_{x : x i ≠ 0} c x ^ 2` of coordinate `i` on a multilinear polynomial `c`. -/
def vecInfluence {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Zero A]
    (c : (ι → A) → ℝ) (i : ι) : ℝ :=
  ∑ x : ι → A with x i ≠ 0, c x ^ 2

theorem vecInfluence_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Zero A] (c : (ι → A) → ℝ) (i : ι) :
    vecInfluence c i = ∑ x : ι → A with x i ≠ 0, c x ^ 2 := by
  rw [vecInfluence]

/-- Coefficients of `E_t P`: terms with `x t = 0`. -/
def vecExpectCoeff {ι A : Type*} [DecidableEq A] [Zero A]
    (c : (ι → A) → ℝ) (t : ι) (x : ι → A) : ℝ :=
  if x t = 0 then c x else 0

/-- Coefficients of `D_{t, a} P`: coefficient at `x` (with `x t = 0`) is `c (update x t a.1)`. -/
def vecDerivCoeff {ι A : Type*} [DecidableEq ι] [DecidableEq A] [Zero A]
    (c : (ι → A) → ℝ) (t : ι) (a : {a : A // a ≠ 0}) (x : ι → A) : ℝ :=
  if x t = 0 then c (Function.update x t a.1) else 0

theorem vecInfluence_nonneg {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (c : (ι → A) → ℝ) (i : ι) :
    0 ≤ vecInfluence c i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_vecMonom {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A] (x : ι → A) :
    Continuous (vecMonom x) := by
  classical
  have haux : ∀ s : Finset ι,
      Continuous (fun Z : ι → ({a : A // a ≠ 0} → ℝ) =>
        ∏ i ∈ s, if h : x i = 0 then (1 : ℝ) else Z i ⟨x i, h⟩) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.prod_empty]; exact continuous_const
    · intro i s hi ih
      simp_rw [Finset.prod_insert hi]
      refine Continuous.mul ?_ ih
      by_cases hx : x i = 0
      · simp only [hx, dite_true]; exact continuous_const
      · simp only [hx, dite_false]
        exact (continuous_apply (⟨x i, hx⟩ : {a : A // a ≠ 0})).comp (continuous_apply i)
  exact haux Finset.univ

theorem continuous_vecPolyEval {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (c : (ι → A) → ℝ) :
    Continuous (vecPolyEval c) := by
  classical
  have haux : ∀ s : Finset (ι → A),
      Continuous (fun Z : ι → ({a : A // a ≠ 0} → ℝ) => ∑ x ∈ s, c x * vecMonom x Z) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]; exact continuous_const
    · intro x s hx ih
      simp_rw [Finset.sum_insert hx]
      exact (continuous_const.mul (continuous_vecMonom x)).add ih
  exact haux Finset.univ

/-- Splitting a sum over `x : ι → A` by the value of `x t`. -/
theorem sum_pi_eq_zero_add_ne_zero {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (t : ι) (g : (ι → A) → ℝ) :
    ∑ x : ι → A, g x =
      (∑ x : ι → A with x t = 0, g x) +
      ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A with x t = 0, g (Function.update x t a.1) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → A))
    (fun x => x t = 0) g).symm
  rw [h1]
  congr 1
  have h2 : ∑ x : ι → A with x t ≠ 0, g x =
      ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A with x t = a.1, g x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨⟨x t, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (Subtype.ext (h1.symm.trans h2))
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_bij (fun x _ => Function.update x t a.1) ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx10 : x₁ t = 0 := (Finset.mem_filter.mp hx₁).2
    have hx20 : x₂ t = 0 := (Finset.mem_filter.mp hx₂).2
    ext j
    by_cases hj : j = t
    · subst hj; rw [hx10, hx20]
    · have := congrFun heq j
      simpa [Function.update_of_ne hj] using this
  · intro y hy
    have hya : y t = a.1 := (Finset.mem_filter.mp hy).2
    refine ⟨Function.update y t 0, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
    · ext j
      by_cases hj : j = t
      · subst hj; simp [hya]
      · simp [Function.update_of_ne hj]
  · intro _ _; rfl

/-- Updating coordinate `t` of a polynomial `P(Z)` yields `E_t P(Z) + ∑_a w a * D_{t,a} P(Z)`. -/
theorem vecPolyEval_update {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (c : (ι → A) → ℝ) (t : ι) (Z : ι → ({a : A // a ≠ 0} → ℝ)) (w : {a : A // a ≠ 0} → ℝ) :
    vecPolyEval c (Function.update Z t w) =
      vecPolyEval (vecExpectCoeff c t) Z +
        ∑ a : {a : A // a ≠ 0}, w a * vecPolyEval (vecDerivCoeff c t a) Z := by
  have hmon0 {x : ι → A} (hx : x t = 0) :
      vecMonom x (Function.update Z t w) = vecMonom x Z := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hit : i = t
    · subst hit; simp [hx]
    · by_cases hxi : x i = 0 <;> simp [hxi, Function.update_of_ne hit]
  have hmonA {x : ι → A} (hx : x t = 0) (a : {a : A // a ≠ 0}) :
      vecMonom (Function.update x t a.1) (Function.update Z t w) = w a * vecMonom x Z := by
    simp only [vecMonom]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
      ← Finset.mul_prod_erase (s := Finset.univ)
        (fun i => if hi : x i = 0 then 1 else Z i ⟨x i, hi⟩) (Finset.mem_univ t)]
    have hL : (if h : Function.update x t a.1 t = 0 then (1 : ℝ)
        else Function.update Z t w t ⟨Function.update x t a.1 t, h⟩) = w a := by
      simp only [Function.update_self, a.2, dite_false]
    have hR : (if h : x t = 0 then (1 : ℝ) else Z t ⟨x t, h⟩) = 1 := by simp [hx]
    rw [hL, hR, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := Finset.ne_of_mem_erase hi
    simp only [Function.update_of_ne hit]
  rw [vecPolyEval, sum_pi_eq_zero_add_ne_zero t]
  congr 1
  · rw [vecPolyEval, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x t = 0
    · simp only [eq_true hx, ite_true, vecExpectCoeff, hmon0 hx]
    · simp [hx, vecExpectCoeff]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [vecPolyEval, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x t = 0
    · simp only [eq_true hx, ite_true, vecDerivCoeff, hmonA hx a]
      ring
    · simp [hx, vecDerivCoeff]

theorem sum_vecDerivCoeff_sq {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (c : (ι → A) → ℝ) (t : ι) :
    ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 = vecInfluence c t := by
  have h0 := sum_pi_eq_zero_add_ne_zero t (fun x => c x ^ 2)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → A))
    (fun x => x t = 0) (fun x => c x ^ 2)).symm
  have hRHS : ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 =
      ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A with x t = 0, c (Function.update x t a.1) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x t = 0 <;> simp [vecDerivCoeff, hx]
  rw [hRHS, vecInfluence]
  linarith

theorem sum_sq_eq_expect_add_deriv {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (c : (ι → A) → ℝ) (t : ι) :
    ∑ x : ι → A, c x ^ 2 =
      (∑ x : ι → A, vecExpectCoeff c t x ^ 2) +
        ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 := by
  rw [sum_vecDerivCoeff_sq, vecInfluence]
  have hE : ∑ x : ι → A, vecExpectCoeff c t x ^ 2 = ∑ x : ι → A with x t = 0, c x ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x t = 0 <;> simp [vecExpectCoeff, hx]
  rw [hE]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι → A => x t = 0)
    (fun x => c x ^ 2)).symm

theorem vecExpectCoeff_eq_zero_of_not_subset {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] [Zero A] {c : (ι → A) → ℝ} {t : ι} {T : Finset ι}
    (hc : ∀ x, ¬tupleSupp x ⊆ insert t T → c x = 0) (x : ι → A) (hx : ¬tupleSupp x ⊆ T) :
    vecExpectCoeff c t x = 0 := by
  by_cases hxt : x t = 0
  · simp only [vecExpectCoeff, eq_true hxt, ite_true]
    refine hc x fun hsub => hx fun i hi => ?_
    have hmem := hsub hi
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | hiT
    · exact absurd hxt (mem_tupleSupp.mp hi)
    · exact hiT
  · simp [vecExpectCoeff, hxt]

theorem vecDerivCoeff_eq_zero_of_not_subset {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] [Zero A] {c : (ι → A) → ℝ} {t : ι} {T : Finset ι}
    (hc : ∀ x, ¬tupleSupp x ⊆ insert t T → c x = 0) (a : {a : A // a ≠ 0})
    (x : ι → A) (hx : ¬tupleSupp x ⊆ T) :
    vecDerivCoeff c t a x = 0 := by
  by_cases hxt : x t = 0
  · simp only [vecDerivCoeff, eq_true hxt, ite_true]
    refine hc (Function.update x t a.1) fun hsub => hx fun i hi => ?_
    have hit : i ≠ t := fun h => (mem_tupleSupp.mp hi) (h ▸ hxt)
    have hmem : i ∈ tupleSupp (Function.update x t a.1) := by
      rw [mem_tupleSupp, Function.update_of_ne hit]
      exact mem_tupleSupp.mp hi
    have hins := hsub hmem
    rw [Finset.mem_insert] at hins
    exact hins.resolve_left hit
  · simp [vecDerivCoeff, hxt]

theorem vecExpectCoeff_eq_zero_of_deg_lt {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    {c : (ι → A) → ℝ} {k : ℕ} (hc : ∀ x, k < tupleDeg x → c x = 0) (t : ι) (x : ι → A)
    (hx : k < tupleDeg x) : vecExpectCoeff c t x = 0 := by
  simp [vecExpectCoeff, hc x hx]

theorem vecDerivCoeff_eq_zero_of_deg_lt {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] [Zero A] {c : (ι → A) → ℝ} {k : ℕ}
    (hc : ∀ x, k + 1 < tupleDeg x → c x = 0) (t : ι) (a : {a : A // a ≠ 0})
    (x : ι → A) (hx : k < tupleDeg x) : vecDerivCoeff c t a x = 0 := by
  by_cases hxt : x t = 0
  · simp only [vecDerivCoeff, eq_true hxt, ite_true]
    have hsupp : tupleSupp (Function.update x t a.1) = insert t (tupleSupp x) := by
      ext i
      simp only [mem_tupleSupp, Finset.mem_insert]
      by_cases hit : i = t
      · subst hit; simp [a.2]
      · simp [hit]
    have hnot : t ∉ tupleSupp x := by simp [mem_tupleSupp, hxt]
    refine hc _ ?_
    rw [tupleDeg_eq_card_tupleSupp, hsupp, Finset.card_insert_of_notMem hnot,
      ← tupleDeg_eq_card_tupleSupp]
    exact Nat.succ_lt_succ hx
  · simp [vecDerivCoeff, hxt]

theorem vecDerivCoeff_eq_zero_of_deg_zero {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] [Zero A] {c : (ι → A) → ℝ} (hc : ∀ x, 0 < tupleDeg x → c x = 0)
    (t : ι) (a : {a : A // a ≠ 0}) (x : ι → A) : vecDerivCoeff c t a x = 0 := by
  by_cases hxt : x t = 0
  · simp only [vecDerivCoeff, eq_true hxt, ite_true]
    refine hc _ ?_
    have hmem : t ∈ tupleSupp (Function.update x t a.1) := by
      simp [mem_tupleSupp, a.2]
    rw [tupleDeg_eq_card_tupleSupp]
    exact Finset.card_pos.mpr ⟨t, hmem⟩
  · simp [vecDerivCoeff, hxt]

theorem vecPolyEval_of_supp_empty {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] {c : (ι → A) → ℝ}
    (hc : ∀ x, ¬tupleSupp x ⊆ ∅ → c x = 0) (Z : ι → ({a : A // a ≠ 0} → ℝ)) :
    vecPolyEval c Z = c 0 := by
  rw [vecPolyEval, Finset.sum_eq_single (0 : ι → A)]
  · simp [vecMonom]
  · intro x _ hx0
    have hne : ¬tupleSupp x ⊆ ∅ := by
      intro hsub
      apply hx0
      ext i
      by_contra hxi
      have := hsub (mem_tupleSupp.mpr hxi)
      simp at this
    rw [hc x hne, zero_mul]
  · simp

/-! ### Moment interface `HasVecMoments`, discrete law, and Gaussian law -/

/-- Moment conditions for a random vector `Z : A₀ → ℝ` on a probability space:
`L⁴`-integrable coordinates, mean `0`, orthonormal covariance `E[Z_a Z_b] = δ_{a,b}`, and
fourth-moment bound `E[(∑ a, Z a * b a)^4] ≤ R * (∑ a, b a ^ 2)^2`. -/
structure HasVecMoments (A₀ : Type*) [Fintype A₀] [DecidableEq A₀]
    (R : ℝ) (μ : Measure (A₀ → ℝ)) : Prop where
  /-- Each coordinate lies in `L⁴(μ)`. -/
  memLp_four : ∀ a : A₀, MemLp (fun z : A₀ → ℝ => z a) 4 μ
  /-- Each coordinate has mean `0`. -/
  integral_coord : ∀ a : A₀, ∫ z, z a ∂μ = 0
  /-- Coordinates are orthonormal: `E[Z_a Z_b] = δ_{a,b}`. -/
  integral_mul : ∀ a b : A₀, ∫ z, z a * z b ∂μ = if a = b then 1 else 0
  /-- Directional fourth-moment hypercontractivity bound. -/
  integral_dot_pow_four_le : ∀ b : A₀ → ℝ,
    ∫ z, (∑ a : A₀, z a * b a) ^ 4 ∂μ ≤ R * (∑ a : A₀, b a ^ 2) ^ 2

/-- Discrete law of the non-constant basis vector `y ↦ (a ↦ B.α a.1 y)` on `{a : A // a ≠ 0} → ℝ`,
expressed as a uniform average of Dirac measures. -/
noncomputable def discLaw {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) : Measure ({a : A // a ≠ 0} → ℝ) :=
  ((Fintype.card A : ℝ≥0∞)⁻¹) •
    ∑ y : A, Measure.dirac (fun a : {a : A // a ≠ 0} => B.α a.1 y)

/-- Standard product Gaussian law on `A₀ → ℝ`. -/
noncomputable def gaussLaw (A₀ : Type*) [Fintype A₀] : Measure (A₀ → ℝ) :=
  Measure.pi fun _ : A₀ => gaussianReal 0 1

theorem gaussLaw_eq_pi (A₀ : Type*) [Fintype A₀] :
    gaussLaw A₀ = Measure.pi fun _ : A₀ => gaussianReal 0 1 := by
  rw [gaussLaw]

/-- Discrete basis embedding `(ι → A) → (ι → ({a : A // a ≠ 0} → ℝ))`. -/
def discEmbed {ι A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (y : ι → A) : ι → ({a : A // a ≠ 0} → ℝ) :=
  fun i a => B.α a.1 (y i)

theorem vecMonom_discEmbed {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) (x y : ι → A) :
    vecMonom x (discEmbed B y) = prodBasis B x y := by
  rw [vecMonom, prodBasis_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hx : x i = 0
  · simp [hx, B.α_zero]
  · simp [hx, discEmbed]

theorem vecPolyEval_discEmbed_fourier {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    (f : (ι → A) → ℝ) (y : ι → A) :
    vecPolyEval (fourierCoeff B f) (discEmbed B y) = f y := by
  rw [vecPolyEval]
  simp_rw [vecMonom_discEmbed]
  exact (fourier_expansion B f y).symm

private theorem finsetSum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (m : β → Measure α) (t : Set α) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem integrable_finsetSum_measure {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (m : β → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simp
  · intro a s ha ih hfs
    rw [Finset.sum_insert ha]
    exact (hfs a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => hfs i (Finset.mem_insert_of_mem hi))

private theorem integral_finsetSum_measure {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (m : β → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _
    simp
  · intro a s ha ih hfs
    have ha_int : Integrable f (m a) := hfs a (Finset.mem_insert_self a s)
    have hs_int : Integrable f (∑ i ∈ s, m i) :=
      integrable_finsetSum_measure s m fun i hi => hfs i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure ha_int hs_int,
      ih fun i hi => hfs i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

instance instIsProbabilityMeasureDiscLaw {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) : IsProbabilityMeasure (discLaw B) := by
  constructor
  have hne : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [discLaw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finsetSum_measure_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel hne htop

instance instIsProbabilityMeasureGaussLaw (A₀ : Type*) [Fintype A₀] :
    IsProbabilityMeasure (gaussLaw A₀) := by
  unfold gaussLaw; infer_instance

theorem integral_discLaw {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) {h : ({a : A // a ≠ 0} → ℝ) → ℝ} (hh : Measurable h) :
    ∫ z, h z ∂discLaw B = expectFin fun y : A => h fun a => B.α a.1 y := by
  rw [discLaw, integral_smul_measure, integral_finsetSum_measure _ _
    (fun y _ => integrable_dirac (by simp))]
  simp only [integral_dirac' _ _ hh.stronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, expectFin_eq_sum_div, div_eq_inv_mul]

/-- The product measure `Measure.pi (fun _ => discLaw B)` equals the uniform average of Dirac
measures at `discEmbed B y`. -/
theorem pi_discLaw_eq_smul_sum_dirac {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A) :
    Measure.pi (fun _ : ι => discLaw B) =
      ((Fintype.card (ι → A) : ℝ≥0∞)⁻¹) •
        ∑ y : ι → A, Measure.dirac (discEmbed B y) := by
  refine Measure.pi_eq (μ := fun _ : ι => discLaw B) fun s hs => ?_
  have hdirac (y : ι → A) : Measure.dirac (discEmbed B y) (Set.univ.pi s) =
      ∏ i : ι, Measure.dirac (fun a : {a : A // a ≠ 0} => B.α a.1 (y i)) (s i) := by
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hmem : discEmbed B y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Measure.dirac_apply' _ (hs i),
        Set.indicator_of_mem (show (fun a : {a : A // a ≠ 0} => B.α a.1 (y i)) ∈ s i from
          hmem i trivial), Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem]
      have hex : ∃ i : ι, (fun a : {a : A // a ≠ 0} => B.α a.1 (y i)) ∉ s i := by
        by_contra hall
        push Not at hall
        exact hmem fun i _ => hall i
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finsetSum_measure_apply, hdirac,
    discLaw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]
  rw [Fintype.prod_sum]

/-- Integrating over `Measure.pi (fun _ => discLaw B)` equals `expectFin` composed with
`discEmbed B`. -/
theorem integral_pi_discLaw {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {h : (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ} (hh : Measurable h) :
    ∫ Z, h Z ∂Measure.pi (fun _ : ι => discLaw B) =
      expectFin fun y : ι → A => h (discEmbed B y) := by
  rw [pi_discLaw_eq_smul_sum_dirac B, integral_smul_measure, integral_finsetSum_measure _ _
    (fun y _ => integrable_dirac (by simp))]
  simp only [integral_dirac' _ _ hh.stronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, expectFin_eq_sum_div, div_eq_inv_mul]

/-- The discrete orthonormal basis embedding `discLaw B` satisfies `HasVecMoments` with
`R = max 9 (Fintype.card A : ℝ)`. -/
theorem hasVecMoments_discLaw {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    (B : OrthonormalBasisFin A) :
    HasVecMoments {a : A // a ≠ 0} (max 9 (Fintype.card A : ℝ)) (discLaw B) where
  memLp_four a := by
    let S : Finset ℝ := Finset.univ.image fun y : A => |B.α a.1 y|
    let M : ℝ := S.max' (Finset.Nonempty.image ⟨0, Finset.mem_univ 0⟩ _)
    have hmeas : AEStronglyMeasurable (fun z : {a : A // a ≠ 0} → ℝ => z a) (discLaw B) :=
      (continuous_apply a).aestronglyMeasurable
    refine MemLp.of_bound hmeas M ?_
    rw [ae_iff, discLaw]
    have hset : MeasurableSet {z : {a : A // a ≠ 0} → ℝ | ¬‖z a‖ ≤ M} :=
      (measurableSet_le (continuous_apply a).norm.measurable measurable_const).compl
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finsetSum_measure_apply,
      Measure.dirac_apply' _ hset]
    have hzero : ∑ y : A, Set.indicator {z : {a : A // a ≠ 0} → ℝ | ¬‖z a‖ ≤ M}
        (1 : ({a : A // a ≠ 0} → ℝ) → ℝ≥0∞) (fun a : {a : A // a ≠ 0} => B.α a.1 y) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs]
      exact Finset.le_max' S |B.α a.1 y| (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
    rw [hzero, mul_zero]
  integral_coord a := by
    rw [integral_discLaw B (continuous_apply a).measurable]
    exact B.expect_eq_zero a.2
  integral_mul a b := by
    rw [integral_discLaw B (h := fun z => z a * z b)
      ((continuous_apply a).mul (continuous_apply b)).measurable]
    rw [← innerFin_eq_expectFin]
    rw [B.orthonormal a.1 b.1]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.1 ≠ b.1 := fun h' => h (Subtype.ext h')
      simp [h, hne]
  integral_dot_pow_four_le b := by
    rw [integral_discLaw B (by fun_prop)]
    have hsq_le (y : A) :
        (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2 ≤
          (Fintype.card A : ℝ) * ∑ a : {a : A // a ≠ 0}, b a ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {a : A // a ≠ 0})
        (fun a => B.α a.1 y) b
      have hsum_le : ∑ a : {a : A // a ≠ 0}, B.α a.1 y ^ 2 ≤ (Fintype.card A : ℝ) := by
        rw [← B.sum_sq_eq_card y]
        have hsub : ∑ a : {a : A // a ≠ 0}, B.α a.1 y ^ 2 =
            ∑ a : A with a ≠ 0, B.α a y ^ 2 :=
          (Finset.sum_subtype (Finset.univ.filter fun a : A => a ≠ 0) (fun a => by simp)
            (fun a => B.α a y ^ 2)).symm
        rw [hsub]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right hsum_le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h4_le (y : A) : (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 4 ≤
        (Fintype.card A : ℝ) * (∑ a : {a : A // a ≠ 0}, b a ^ 2) *
          (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2 := by
      have hpow : (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 4 =
          (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2 *
            (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2 := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (hsq_le y) (sq_nonneg _)
    have hE2 : expectFin (fun y : A => (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2) =
        ∑ a : {a : A // a ≠ 0}, b a ^ 2 := by
      have hexp : ∀ y : A, (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2 =
          ∑ a : {a : A // a ≠ 0}, ∑ c : {a : A // a ≠ 0},
            (b a * b c) * (B.α a.1 y * B.α c.1 y) := fun y => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hexp, expectFin_eq_sum_div, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ c : {a : A // a ≠ 0},
          (∑ y : A, b a * b c * (B.α a.1 y * B.α c.1 y) / (Fintype.card A : ℝ)) =
            b a * b c * innerFin (B.α a.1) (B.α c.1) := fun c => by
        simp only [innerFin_eq_expectFin, expectFin_eq_sum_div, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hterm, B.orthonormal]
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro c _ hca
        have hne : a.1 ≠ c.1 := fun h => hca (Subtype.ext h.symm)
        simp [hne]
      · simp
    calc expectFin (fun y : A => (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 4)
        ≤ expectFin (fun y : A => (Fintype.card A : ℝ) * (∑ a : {a : A // a ≠ 0}, b a ^ 2) *
            (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2) := expectFin_mono h4_le
      _ = (Fintype.card A : ℝ) * (∑ a : {a : A // a ≠ 0}, b a ^ 2) *
            expectFin (fun y : A => (∑ a : {a : A // a ≠ 0}, B.α a.1 y * b a) ^ 2) :=
          expectFin_const_mul _ _
      _ = (Fintype.card A : ℝ) * (∑ a : {a : A // a ≠ 0}, b a ^ 2) ^ 2 := by
          rw [hE2]; ring
      _ ≤ max 9 (Fintype.card A : ℝ) * (∑ a : {a : A // a ≠ 0}, b a ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The standard product Gaussian law `gaussLaw A₀` satisfies `HasVecMoments` for any `9 ≤ R`. -/
theorem hasVecMoments_gaussLaw {A₀ : Type*} [Fintype A₀] [DecidableEq A₀]
    {R : ℝ} (hR : 9 ≤ R) : HasVecMoments A₀ R (gaussLaw A₀) where
  memLp_four a := by
    have hmp : MeasurePreserving (Function.eval a) (gaussLaw A₀) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : A₀ => gaussianReal 0 1) a
    exact (by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4 :
      MemLp id 4 (gaussianReal 0 1)).comp_measurePreserving hmp
  integral_coord a := by
    have hmp : MeasurePreserving (Function.eval a) (gaussLaw A₀) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : A₀ => gaussianReal 0 1) a
    have h := integral_map hmp.measurable.aemeasurable (f := id)
      (by rw [hmp.map_eq]; exact continuous_id.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm.trans integral_id_gaussianReal
  integral_mul a b := by
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      have hmp : MeasurePreserving (Function.eval a) (gaussLaw A₀) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : A₀ => gaussianReal 0 1) a
      have h := integral_map hmp.measurable.aemeasurable (f := fun x : ℝ => x ^ 2)
        (by rw [hmp.map_eq]; exact (continuous_pow 2).aestronglyMeasurable)
      rw [hmp.map_eq] at h
      have hsq : (fun z : A₀ → ℝ => z a * z a) = fun z => (z a) ^ 2 := funext fun z => by ring
      rw [hsq]
      exact h.symm.trans integral_sq_gaussianReal
    · simp only [hab, ite_false]
      have hprod : ∫ z : A₀ → ℝ, (∏ i : A₀, if i = a ∨ i = b then z i else 1) ∂gaussLaw A₀ =
          ∏ i : A₀, ∫ x : ℝ, (if i = a ∨ i = b then x else 1) ∂gaussianReal 0 1 :=
        integral_fintype_prod_eq_prod (fun i x => if i = a ∨ i = b then x else 1)
      have hfun : (fun z : A₀ → ℝ => z a * z b) =
          fun z => ∏ i : A₀, if i = a ∨ i = b then z i else 1 := by
        funext z
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
        simp only [true_or, or_true, ite_true]
        have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
            (if i = a ∨ i = b then z i else 1) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have h1 : i ≠ b := Finset.ne_of_mem_erase hi
          have h2 : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [h1, h2]
        rw [hrest, mul_one]
      rw [hfun, hprod]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp [integral_id_gaussianReal]
  integral_dot_pow_four_le b := by
    let c : Finset A₀ → ℝ := fun S => ∑ a : A₀, if S = {a} then b a else 0
    have hc : ∀ S : Finset A₀, 1 < S.card → c S = 0 := by
      intro S hS
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : S ≠ {a} := by
        intro h; rw [h, Finset.card_singleton] at hS; omega
      simp [hne]
    have heval (z : A₀ → ℝ) : multilinearEval c z = ∑ a : A₀, z a * b a := by
      rw [multilinearEval_def]
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single {a}]
      · simp [mul_comm]
      · intro S _ hS; simp [hS]
      · simp
    have hsq : ∑ S : Finset A₀, c S ^ 2 = ∑ a : A₀, b a ^ 2 := by
      have h1 (S : Finset A₀) : c S ^ 2 = ∑ a : A₀, if S = {a} then b a ^ 2 else 0 := by
        by_cases h : ∃ a : A₀, S = {a}
        · obtain ⟨a, rfl⟩ := h
          have hca : c {a} = b a := by
            simp only [c]
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ hne
              have : ({a} : Finset A₀) ≠ {a'} := fun h => hne (Finset.singleton_injective h).symm
              simp [this]
            · simp
          rw [hca, Finset.sum_eq_single a]
          · simp
          · intro a' _ hne
            have : ({a} : Finset A₀) ≠ {a'} := fun h => hne (Finset.singleton_injective h).symm
            simp [this]
          · simp
        · push Not at h
          have hc0 : c S = 0 := Finset.sum_eq_zero fun a _ => by simp [h a]
          rw [hc0, zero_pow two_ne_zero]
          exact (Finset.sum_eq_zero fun a _ => by simp [h a]).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by simp
    have hbon := integral_multilinearEval_pow_four_le (fun _ : A₀ => gaussianReal 0 1)
      (fun _ => hasInvarianceMoments_gaussianReal) (k := 1) hc
    simp_rw [heval] at hbon
    rw [hsq, pow_one] at hbon
    exact hbon.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))

/-! ### `L⁴` integrability, `L²` identity, and Vector-Valued Bonami Lemma -/

theorem memLp_vecPolyEval {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (μ : ι → Measure ({a : A // a ≠ 0} → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (μ i))
    (c : (ι → A) → ℝ) :
    MemLp (vecPolyEval c) 4 (Measure.pi μ) := by
  unfold vecPolyEval
  refine memLp_finsetSum (μ := Measure.pi μ) (p := 4) _ fun x _ => MemLp.const_mul ?_ (c x)
  have h4 : ((4 : ℕ) : ℝ≥0∞) = (4 : ℝ≥0∞) := by norm_num
  rw [← h4]
  refine (integrable_norm_rpow_iff (continuous_vecMonom x).aestronglyMeasurable
    (by norm_num) (by simp)).1 ?_
  have hint : Integrable (fun Z : ι → ({a : A // a ≠ 0} → ℝ) =>
      ∏ i ∈ (Finset.univ : Finset ι), (if hx : x i = 0 then (1 : ℝ) else |Z i ⟨x i, hx⟩| ^ 4))
      (Measure.pi μ) := by
    refine Integrable.finset_prod_pi (μ := μ) Finset.univ
      (f := fun i z => if hx : x i = 0 then (1 : ℝ) else |z ⟨x i, hx⟩| ^ 4) fun i _ => ?_
    by_cases hx : x i = 0
    · simp [hx]
    · simp only [hx, dite_false]
      simpa [Real.norm_eq_abs] using (hμ i ⟨x i, hx⟩).integrable_norm_pow (by norm_num)
  refine hint.congr (ae_of_all _ fun Z => ?_)
  simp only [vecMonom, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, Finset.abs_prod]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hx : x i = 0 <;> simp [hx]

theorem integrable_vecPolyEval_pow {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    (μ : ι → Measure ({a : A // a ≠ 0} → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (μ i))
    (c : (ι → A) → ℝ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun Z => vecPolyEval c Z ^ j) (Measure.pi μ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have habs : Integrable (fun Z => |vecPolyEval c Z| ^ j) (Measure.pi μ) := by
    simpa [Real.norm_eq_abs] using
      ((memLp_vecPolyEval μ hμ c).mono_exponent (p := (j : ℝ≥0∞))
        (by exact_mod_cast hj)).integrable_norm_pow hj0.ne'
  exact habs.mono' ((continuous_vecPolyEval c).pow j).aestronglyMeasurable
    (ae_of_all _ fun Z => by simp)

/-- One-coordinate second moment of `u + ∑_a z a * b a`. -/
theorem integral_add_dot_sq {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] {R : ℝ}
    {μ : Measure (A₀ → ℝ)} [IsProbabilityMeasure μ] (hμ : HasVecMoments A₀ R μ)
    (u : ℝ) (b : A₀ → ℝ) :
    ∫ z, (u + ∑ a : A₀, z a * b a) ^ 2 ∂μ = u ^ 2 + ∑ a : A₀, b a ^ 2 := by
  have hi (a : A₀) : Integrable (fun z : A₀ → ℝ => z a) μ :=
    (hμ.memLp_four a).integrable (by norm_num)
  have hi_mul (a c : A₀) : Integrable (fun z : A₀ → ℝ => z a * z c) μ := by
    have h2 (d : A₀) : Integrable (fun z : A₀ → ℝ => z d ^ 2) μ := by
      have habs : Integrable (fun z : A₀ → ℝ => |z d| ^ 2) μ := by
        simpa [Real.norm_eq_abs] using
          ((hμ.memLp_four d).mono_exponent (p := (2 : ℝ≥0∞)) (by norm_num)).integrable_norm_pow
            two_ne_zero
      exact habs.mono' ((continuous_apply d).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => by simp)
    refine (((h2 a).add (h2 c)).div_const 2).mono'
      ((continuous_apply a).mul (continuous_apply c)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (z a - z c), sq_nonneg (z a + z c)]
  have hexp (z : A₀ → ℝ) : (u + ∑ a : A₀, z a * b a) ^ 2 =
      u ^ 2 + (∑ a : A₀, (2 * u * b a) * z a) +
        ∑ a : A₀, ∑ c : A₀, (b a * b c) * (z a * z c) := by
    have h1 : (∑ a : A₀, z a * b a) ^ 2 =
        ∑ a : A₀, ∑ c : A₀, (b a * b c) * (z a * z c) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have h2 : 2 * u * ∑ a : A₀, z a * b a = ∑ a : A₀, (2 * u * b a) * z a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith [add_sq u (∑ a : A₀, z a * b a)]
  have hint1 : Integrable (fun z : A₀ → ℝ => ∑ a : A₀, (2 * u * b a) * z a) μ :=
    integrable_finsetSum _ fun a _ => (hi a).const_mul _
  have hint2 : Integrable (fun z : A₀ → ℝ => ∑ a : A₀, ∑ c : A₀, (b a * b c) * (z a * z c)) μ :=
    integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun c _ => (hi_mul a c).const_mul _
  have hsum1 : ∫ z, (∑ a : A₀, (2 * u * b a) * z a) ∂μ = 0 := by
    rw [integral_finsetSum _ fun a _ => (hi a).const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, hμ.integral_coord a, mul_zero]
  have hsum2 : ∫ z, (∑ a : A₀, ∑ c : A₀, (b a * b c) * (z a * z c)) ∂μ = ∑ a : A₀, b a ^ 2 := by
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun c _ => (hi_mul a c).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun c _ => (hi_mul a c).const_mul _]
    rw [Finset.sum_eq_single a]
    · rw [integral_const_mul, hμ.integral_mul a a]
      simp [sq]
    · intro c _ hca
      rw [integral_const_mul, hμ.integral_mul a c]
      simp [Ne.symm hca]
    · simp
  have hint12 : Integrable (fun z : A₀ → ℝ => u ^ 2 + ∑ a : A₀, (2 * u * b a) * z a) μ :=
    (integrable_const (u ^ 2)).add hint1
  simp_rw [hexp]
  rw [integral_add hint12 hint2, integral_add (integrable_const (u ^ 2)) hint1,
    integral_const, probReal_univ, one_smul, hsum1, hsum2, add_zero]

/-- One-coordinate fourth-moment bound without third-moment vanishing:
`E[(u + ∑_a z a * b a)^4] ≤ u^4 + 8 u^2 (∑ b a ^ 2) + 3 R (∑ b a ^ 2)^2`. -/
theorem integral_add_dot_pow_four_le {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] {R : ℝ}
    {μ : Measure (A₀ → ℝ)} [IsProbabilityMeasure μ] (hμ : HasVecMoments A₀ R μ)
    (u : ℝ) (b : A₀ → ℝ) :
    ∫ z, (u + ∑ a : A₀, z a * b a) ^ 4 ∂μ ≤
      u ^ 4 + 8 * u ^ 2 * (∑ a : A₀, b a ^ 2) + 3 * R * (∑ a : A₀, b a ^ 2) ^ 2 := by
  let Y : (A₀ → ℝ) → ℝ := fun z => ∑ a : A₀, z a * b a
  have hY_memLp : MemLp Y 4 μ :=
    memLp_finsetSum _ fun a _ => (hμ.memLp_four a).mul_const (b a)
  have hY1 : Integrable Y μ := hY_memLp.integrable (by norm_num)
  have hY2 : Integrable (fun z => Y z ^ 2) μ := by
    have habs : Integrable (fun z => |Y z| ^ 2) μ := by
      simpa [Real.norm_eq_abs] using
        (hY_memLp.mono_exponent (p := (2 : ℝ≥0∞)) (by norm_num)).integrable_norm_pow two_ne_zero
    exact habs.mono' (by fun_prop : Continuous fun z => Y z ^ 2).aestronglyMeasurable
      (ae_of_all _ fun z => by simp)
  have hY4 : Integrable (fun z => Y z ^ 4) μ := by
    have habs : Integrable (fun z => |Y z| ^ 4) μ := by
      simpa [Real.norm_eq_abs] using hY_memLp.integrable_norm_pow (by norm_num)
    exact habs.mono' (by fun_prop : Continuous fun z => Y z ^ 4).aestronglyMeasurable
      (ae_of_all _ fun z => by simp)
  have huY4 : Integrable (fun z => (u + Y z) ^ 4) μ := by
    have hm : MemLp (fun z => u + Y z) 4 μ := (memLp_const u).add hY_memLp
    have habs : Integrable (fun z => |u + Y z| ^ 4) μ := by
      simpa [Real.norm_eq_abs] using hm.integrable_norm_pow (by norm_num)
    exact habs.mono' (by fun_prop : Continuous fun z => (u + Y z) ^ 4).aestronglyMeasurable
      (ae_of_all _ fun z => by simp)
  have hpt (z : A₀ → ℝ) :
      (u + Y z) ^ 4 ≤ u ^ 4 + 4 * u ^ 3 * Y z + 8 * u ^ 2 * Y z ^ 2 + 3 * Y z ^ 4 := by
    have hsq : 0 ≤ (u * Y z - Y z ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have hEY1 : ∫ z, Y z ∂μ = 0 := by
    rw [integral_finsetSum _ fun a _ => ((hμ.memLp_four a).integrable (by norm_num)).mul_const _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_mul_const, hμ.integral_coord a, zero_mul]
  have hEY2 : ∫ z, Y z ^ 2 ∂μ = ∑ a : A₀, b a ^ 2 := by
    have := integral_add_dot_sq hμ 0 b
    simpa [Y] using this
  have hEY4 : ∫ z, Y z ^ 4 ∂μ ≤ R * (∑ a : A₀, b a ^ 2) ^ 2 := hμ.integral_dot_pow_four_le b
  have hR_int : Integrable (fun z => u ^ 4 + 4 * u ^ 3 * Y z + 8 * u ^ 2 * Y z ^ 2 + 3 * Y z ^ 4)
      μ :=
    (((integrable_const _).add (hY1.const_mul _)).add (hY2.const_mul _)).add (hY4.const_mul _)
  have hmono := integral_mono huY4 hR_int hpt
  have hrhs : ∫ z, (u ^ 4 + 4 * u ^ 3 * Y z + 8 * u ^ 2 * Y z ^ 2 + 3 * Y z ^ 4) ∂μ =
      u ^ 4 + 8 * u ^ 2 * (∑ a : A₀, b a ^ 2) + 3 * ∫ z, Y z ^ 4 ∂μ := by
    have h12 : Integrable (fun z => u ^ 4 + 4 * u ^ 3 * Y z) μ :=
      (integrable_const _).add (hY1.const_mul _)
    have h123 : Integrable (fun z => u ^ 4 + 4 * u ^ 3 * Y z + 8 * u ^ 2 * Y z ^ 2) μ :=
      h12.add (hY2.const_mul _)
    rw [integral_add h123 (hY4.const_mul 3), integral_add h12 (hY2.const_mul _),
      integral_add (integrable_const _) (hY1.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_const_mul, hEY1, hEY2]
    ring
  rw [hrhs] at hmono
  linarith

/-- **`L²` Parseval identity** for vector-valued multilinear polynomials:
`E[P(Z)^2] = ∑ x, c x ^ 2`. -/
theorem integral_vecPolyEval_sq {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] {R : ℝ}
    (μ : ι → Measure ({a : A // a ≠ 0} → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasVecMoments {a : A // a ≠ 0} R (μ i)) (c : (ι → A) → ℝ) :
    ∫ Z, vecPolyEval c Z ^ 2 ∂Measure.pi μ = ∑ x : ι → A, c x ^ 2 := by
  suffices aux : ∀ (T : Finset ι) (c : (ι → A) → ℝ),
      (∀ x, ¬tupleSupp x ⊆ T → c x = 0) →
      ∫ Z, vecPolyEval c Z ^ 2 ∂Measure.pi μ = ∑ x : ι → A, c x ^ 2 from
    aux Finset.univ c fun _ h => absurd (Finset.subset_univ _) h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro c hc
    simp_rw [vecPolyEval_of_supp_empty hc]
    rw [integral_const, probReal_univ, one_smul]
    symm
    refine Finset.sum_eq_single (0 : ι → A) (fun x _ hx0 => ?_) (by simp)
    have hne : ¬tupleSupp x ⊆ ∅ := by
      intro hsub; apply hx0; ext i; by_contra hxi
      have := hsub (mem_tupleSupp.mpr hxi); simp at this
    rw [hc x hne]; simp
  | insert t T ht ih =>
    intro c hc
    have h4 : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (μ i) :=
      fun i a => (hμ i).memLp_four a
    rw [← integral_integral_update μ (integrable_vecPolyEval_pow μ h4 c (j := 2) (by norm_num)) t]
    simp_rw [vecPolyEval_update c t, integral_add_dot_sq (hμ t)]
    have hE2 := integrable_vecPolyEval_pow μ h4 (vecExpectCoeff c t) (j := 2) (by norm_num)
    have hD2 (a : {a : A // a ≠ 0}) :=
      integrable_vecPolyEval_pow μ h4 (vecDerivCoeff c t a) (j := 2) (by norm_num)
    rw [integral_add hE2 (integrable_finsetSum _ fun a _ => hD2 a),
      integral_finsetSum _ fun a _ => hD2 a,
      ih _ (vecExpectCoeff_eq_zero_of_not_subset hc)]
    have hDs : ∑ a : {a : A // a ≠ 0},
        ∫ Z, vecPolyEval (vecDerivCoeff c t a) Z ^ 2 ∂Measure.pi μ =
        ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 :=
      Finset.sum_congr rfl fun a _ => ih _ (vecDerivCoeff_eq_zero_of_not_subset hc a)
    rw [hDs, ← sum_sq_eq_expect_add_deriv c t]

private theorem vec_bonami_step_le {R C a₂ b₂ X Y Z : ℝ} {k : ℕ}
    (hC16 : 16 ≤ C) (hCR : 3 * R ≤ C) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hX : X ≤ C ^ (k + 1) * a₂ ^ 2)
    (hYk : Y ≤ C ^ k * b₂ ^ 2) (hCS : Z ^ 2 ≤ X * Y) :
    X + 8 * Z + 3 * R * Y ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  have hCk : 0 ≤ C ^ k := pow_nonneg hC0 k
  have hZ4 : 4 * Z ≤ C ^ (k + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (4 * Z) ^ 2 = 16 * Z ^ 2 := by ring
      _ ≤ 16 * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by
          gcongr; exact hCS.trans (by gcongr)
      _ ≤ C * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by gcongr
      _ = (C ^ (k + 1) * a₂ * b₂) ^ 2 := by ring
  have hRY : 3 * R * Y ≤ C ^ (k + 1) * b₂ ^ 2 := by
    calc 3 * R * Y ≤ C * Y := mul_le_mul_of_nonneg_right hCR hY
      _ ≤ C * (C ^ k * b₂ ^ 2) := mul_le_mul_of_nonneg_left hYk hC0
      _ = C ^ (k + 1) * b₂ ^ 2 := by ring
  calc X + 8 * Z + 3 * R * Y
      ≤ C ^ (k + 1) * a₂ ^ 2 + 2 * (C ^ (k + 1) * a₂ * b₂) + C ^ (k + 1) * b₂ ^ 2 := by linarith
    _ = C ^ (k + 1) * (a₂ + b₂) ^ 2 := by ring

/-- **Vector-Valued Bonami Lemma**: if each coordinate `Z i : A₀ → ℝ` satisfies `HasVecMoments R`
and `P` has degree at most `k`, then `E[P(Z)^4] ≤ (max 16 (3 * R)) ^ k * (∑ x, c x ^ 2) ^ 2`. -/
theorem integral_vecPolyEval_pow_four_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] {R : ℝ}
    (μ : ι → Measure ({a : A // a ≠ 0} → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasVecMoments {a : A // a ≠ 0} R (μ i))
    {k : ℕ} {c : (ι → A) → ℝ} (hc : ∀ x, k < tupleDeg x → c x = 0) :
    ∫ Z, vecPolyEval c Z ^ 4 ∂Measure.pi μ ≤
      (max 16 (3 * R)) ^ k * (∑ x : ι → A, c x ^ 2) ^ 2 := by
  set C := max 16 (3 * R)
  have hC16 : 16 ≤ C := le_max_left _ _
  have hCR : 3 * R ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  suffices aux : ∀ (T : Finset ι) (k : ℕ) (c : (ι → A) → ℝ),
      (∀ x, ¬tupleSupp x ⊆ T → c x = 0) → (∀ x, k < tupleDeg x → c x = 0) →
      ∫ Z, vecPolyEval c Z ^ 4 ∂Measure.pi μ ≤ C ^ k * (∑ x : ι → A, c x ^ 2) ^ 2 from
    aux Finset.univ k c (fun _ h => absurd (Finset.subset_univ _) h) hc
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro k c hcT _
    simp_rw [vecPolyEval_of_supp_empty hcT]
    rw [integral_const, probReal_univ, one_smul]
    have hsum : ∑ x : ι → A, c x ^ 2 = c 0 ^ 2 := by
      refine Finset.sum_eq_single (0 : ι → A) (fun x _ hx0 => ?_) (by simp)
      have hne : ¬tupleSupp x ⊆ ∅ := by
        intro hsub; apply hx0; ext i; by_contra hxi
        have := hsub (mem_tupleSupp.mpr hxi); simp at this
      rw [hcT x hne]; simp
    rw [hsum]
    have h1C : (1 : ℝ) ≤ C ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c 0 ^ 2)]
  | insert t T ht ih =>
    intro k c hcT hck
    have h4 : ∀ i a, MemLp (fun z : {a : A // a ≠ 0} → ℝ => z a) 4 (μ i) :=
      fun i a => (hμ i).memLp_four a
    set P := Measure.pi μ
    set E := vecPolyEval (vecExpectCoeff c t)
    set D : {a : A // a ≠ 0} → (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ :=
      fun a => vecPolyEval (vecDerivCoeff c t a)
    set S : (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ := fun Z => ∑ a : {a : A // a ≠ 0}, D a Z ^ 2
    have hE4 : Integrable (fun Z => E Z ^ 4) P := integrable_vecPolyEval_pow μ h4 _ le_rfl
    have hD4 (a : {a : A // a ≠ 0}) : Integrable (fun Z => D a Z ^ 4) P :=
      integrable_vecPolyEval_pow μ h4 _ le_rfl
    have hprod2 (f g : (ι → ({a : A // a ≠ 0} → ℝ)) → ℝ)
        (hf : Continuous f) (hg : Continuous g)
        (hf4 : Integrable (fun Z => f Z ^ 4) P) (hg4 : Integrable (fun Z => g Z ^ 4) P) :
        Integrable (fun Z => f Z ^ 2 * g Z ^ 2) P := by
      refine ((hf4.add hg4).div_const 2).mono' ((hf.pow 2).mul (hg.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      nlinarith [sq_nonneg (f Z ^ 2 - g Z ^ 2)]
    have hES : Integrable (fun Z => E Z ^ 2 * S Z) P := by
      have hrew : (fun Z => E Z ^ 2 * S Z) = fun Z => ∑ a, E Z ^ 2 * D a Z ^ 2 :=
        funext fun Z => Finset.mul_sum _ _ _
      rw [hrew]
      exact integrable_finsetSum _ fun a _ =>
        hprod2 E (D a) (continuous_vecPolyEval _) (continuous_vecPolyEval _) hE4 (hD4 a)
    have hS2 : Integrable (fun Z => S Z ^ 2) P := by
      have hrew : (fun Z => S Z ^ 2) = fun Z => ∑ a, ∑ b, D a Z ^ 2 * D b Z ^ 2 :=
        funext fun Z => by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hrew]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        hprod2 (D a) (D b) (continuous_vecPolyEval _) (continuous_vecPolyEval _) (hD4 a) (hD4 b)
    have hstep1 : ∫ Z, vecPolyEval c Z ^ 4 ∂P ≤
        (∫ Z, E Z ^ 4 ∂P) + 8 * (∫ Z, E Z ^ 2 * S Z ∂P) + 3 * R * (∫ Z, S Z ^ 2 ∂P) := by
      rw [← integral_integral_update μ (integrable_vecPolyEval_pow μ h4 c le_rfl) t]
      have houter : Integrable (fun Z => ∫ w, vecPolyEval c (Function.update Z t w) ^ 4 ∂μ t) P :=
        integrable_integral_update_measure μ t (μ t)
          (by simpa using integrable_vecPolyEval_pow μ h4 c le_rfl)
      have h12 : Integrable (fun Z => E Z ^ 4 + 8 * (E Z ^ 2 * S Z)) P :=
        hE4.add (hES.const_mul 8)
      have hrhs_int : Integrable (fun Z => E Z ^ 4 + 8 * (E Z ^ 2 * S Z) + 3 * R * S Z ^ 2) P :=
        h12.add (hS2.const_mul (3 * R))
      have hle := integral_mono houter hrhs_int fun Z => by
        simp_rw [vecPolyEval_update c t]
        have h1 := integral_add_dot_pow_four_le (hμ t) (E Z) (fun a => D a Z)
        simpa only [S, mul_assoc] using h1
      have hsplit : ∫ Z, (E Z ^ 4 + 8 * (E Z ^ 2 * S Z) + 3 * R * S Z ^ 2) ∂P =
          (∫ Z, E Z ^ 4 ∂P) + 8 * (∫ Z, E Z ^ 2 * S Z ∂P) + 3 * R * (∫ Z, S Z ^ 2 ∂P) := by
        rw [integral_add h12 (hS2.const_mul (3 * R)),
          integral_add hE4 (hES.const_mul 8), integral_const_mul, integral_const_mul]
      rwa [hsplit] at hle
    have hX := ih k _ (vecExpectCoeff_eq_zero_of_not_subset hcT)
      (vecExpectCoeff_eq_zero_of_deg_lt hck t)
    rcases k with _ | k
    · have hD0 (a : {a : A // a ≠ 0}) (Z : ι → ({a : A // a ≠ 0} → ℝ)) : D a Z = 0 := by
        simp only [D, vecPolyEval]
        exact Finset.sum_eq_zero fun x _ => by
          rw [vecDerivCoeff_eq_zero_of_deg_zero hck t a x, zero_mul]
      have hS0 : ∀ Z, S Z = 0 := fun Z => Finset.sum_eq_zero fun a _ => by simp [hD0 a Z]
      have hDsum0 : ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => by
          rw [vecDerivCoeff_eq_zero_of_deg_zero hck t a x]; simp
      rw [sum_sq_eq_expect_add_deriv c t, hDsum0, add_zero]
      simp_rw [hS0] at hstep1
      simp only [mul_zero, zero_pow two_ne_zero, integral_zero, add_zero] at hstep1
      simpa using hstep1.trans hX
    · set a₂ := ∑ x : ι → A, vecExpectCoeff c t x ^ 2
      set b₂ := ∑ a : {a : A // a ≠ 0}, ∑ x : ι → A, vecDerivCoeff c t a x ^ 2
      have hY_le : ∫ Z, S Z ^ 2 ∂P ≤ C ^ k * b₂ ^ 2 := by
        have hrew : (fun Z => S Z ^ 2) = fun Z => ∑ a, ∑ b, D a Z ^ 2 * D b Z ^ 2 :=
          funext fun Z => by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        rw [hrew, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          hprod2 (D a) (D b) (continuous_vecPolyEval _) (continuous_vecPolyEval _) (hD4 a) (hD4 b)]
        have hpair (a b : {a : A // a ≠ 0}) :
            ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P ≤
              C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
                (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) := by
          have hcs := sq_integral_mul_le (P := P) (f := fun Z => D a Z ^ 2)
            (g := fun Z => D b Z ^ 2) (by simpa only [← pow_mul] using hD4 a)
            (by simpa only [← pow_mul] using hD4 b)
            (hprod2 (D a) (D b) (continuous_vecPolyEval _) (continuous_vecPolyEval _)
              (hD4 a) (hD4 b))
          simp only [← pow_mul] at hcs
          have hDa := ih k _ (vecDerivCoeff_eq_zero_of_not_subset hcT a)
            (vecDerivCoeff_eq_zero_of_deg_lt hck t a)
          have hDb := ih k _ (vecDerivCoeff_eq_zero_of_not_subset hcT b)
            (vecDerivCoeff_eq_zero_of_deg_lt hck t b)
          have hnn1 : 0 ≤ ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P :=
            integral_nonneg fun _ => by positivity
          have hnn2 : 0 ≤ C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
              (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) := by
            have := Finset.sum_nonneg (s := Finset.univ)
              fun x (_ : x ∈ Finset.univ) => sq_nonneg (vecDerivCoeff c t a x)
            have := Finset.sum_nonneg (s := Finset.univ)
              fun x (_ : x ∈ Finset.univ) => sq_nonneg (vecDerivCoeff c t b x)
            positivity
          refine (pow_le_pow_iff_left₀ hnn1 hnn2 two_ne_zero).1 ?_
          calc (∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P) ^ 2
              ≤ (∫ Z, D a Z ^ 4 ∂P) * ∫ Z, D b Z ^ 4 ∂P := hcs
            _ ≤ (C ^ k * (∑ x, vecDerivCoeff c t a x ^ 2) ^ 2) *
                  (C ^ k * (∑ x, vecDerivCoeff c t b x ^ 2) ^ 2) :=
                mul_le_mul hDa hDb (integral_nonneg fun _ => by positivity) (by positivity)
            _ = (C ^ k * (∑ x, vecDerivCoeff c t a x ^ 2) *
                  (∑ x, vecDerivCoeff c t b x ^ 2)) ^ 2 := by ring
        calc ∑ a : {a : A // a ≠ 0}, ∫ Z, (∑ b, D a Z ^ 2 * D b Z ^ 2) ∂P
            = ∑ a : {a : A // a ≠ 0}, ∑ b : {a : A // a ≠ 0}, ∫ Z, D a Z ^ 2 * D b Z ^ 2 ∂P :=
              Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ =>
                hprod2 (D a) (D b) (continuous_vecPolyEval _) (continuous_vecPolyEval _)
                  (hD4 a) (hD4 b)
          _ ≤ ∑ a : {a : A // a ≠ 0}, ∑ b : {a : A // a ≠ 0},
                C ^ k * (∑ x : ι → A, vecDerivCoeff c t a x ^ 2) *
                  (∑ x : ι → A, vecDerivCoeff c t b x ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
          _ = C ^ k * b₂ ^ 2 := by
              symm
              have h1 : C ^ k * b₂ =
                  ∑ a : {a : A // a ≠ 0}, C ^ k * ∑ x : ι → A, vecDerivCoeff c t a x ^ 2 :=
                Finset.mul_sum _ _ _
              rw [sq, ← mul_assoc, h1, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      have hCS := sq_integral_mul_le (P := P) (f := fun Z => E Z ^ 2) (g := S)
        (by simpa only [← pow_mul] using hE4) hS2 hES
      simp only [← pow_mul] at hCS
      rw [sum_sq_eq_expect_add_deriv c t]
      exact hstep1.trans (vec_bonami_step_le hC16 hCR
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        hX hY_le hCS)

end Papers.lipics_icalp_2020_62
