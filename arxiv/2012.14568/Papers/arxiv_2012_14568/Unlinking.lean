module

public import Papers.arxiv_2012_14568.CovariancePositivity

import Mathlib.Probability.Moments.Covariance

/-!
# Unlinking Theorems for Symmetric Quasi-Convex Polynomials

This module establishes the main theorems of He-Jing Hong and Ze-Chun Hu,
*Unlinking Theorem for Symmetric Quasi-convex Polynomials*
(`arXiv:2012.14568`, `main.tex`).

## Main declarations

- `ProbabilityTheory.concordantOrder_eq_zero_of_cov_eq_zero`: vanishing covariance of two even
  quasi-convex polynomials vanishing at `0` forces their concordant order to be `0`.
- `ProbabilityTheory.unlinking_of_cov_eq_zero` and
  `ProbabilityTheory.unlinking_randomVector_of_cov_eq_zero`: unlinking from zero covariance under
  standard Gaussian law (`U(0) = V(0) = 0`).
- `ProbabilityTheory.unlinking_of_cov_eq_zero_of_even_quasiconvex`: extension removing the
  normalization assumption `U(0) = V(0) = 0`.
- `ProbabilityTheory.unlinking_of_indepFun_stdGaussian`,
  `ProbabilityTheory.unlinking_of_indepFun_hasLaw`, and
  `ProbabilityTheory.uConjectureAt_of_even_quasiconvex`: the main unlinking theorem for
  independent, symmetric, quasi-convex polynomials under the standard Gaussian measure.

## Source correspondence

- `main.tex`:
  - Theorem 2.6 (lines 318–328):
    `ProbabilityTheory.unlinking_of_cov_eq_zero`,
    `ProbabilityTheory.unlinking_randomVector_of_cov_eq_zero`.
  - Remark 2.7 (lines 452–458):
    `ProbabilityTheory.unlinking_of_cov_eq_zero_of_even_quasiconvex`.
  - Theorem 1.1 (lines 112–114):
    `ProbabilityTheory.unlinking_of_indepFun_stdGaussian`,
    `ProbabilityTheory.unlinking_of_indepFun_hasLaw`,
    `ProbabilityTheory.uConjectureAt_of_even_quasiconvex`.

## Formalization notes

Theorem 2.6, Remark 2.7, and Theorem 1.1 are all true as stated. The proof of Theorem 2.6 in
`CovariancePositivity` bypasses the false conditional-expectation quasi-convexity claim in
`main.tex` lines 366 and 416–418 (documented in `ErrataCounterexample`).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial ProbabilityTheory

namespace Papers.«arxiv_2012_14568»

open MvPolynomial

namespace ProbabilityTheory

/-- If `U, V : MvPolynomial (Fin n) ℝ` are even quasi-convex polynomials vanishing at `0` and
`cov[U(X), V(X); P] = 0` for a standard Gaussian vector `X`, then `concordantOrder U V = 0`. -/
theorem concordantOrder_eq_zero_of_cov_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U))
    (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hcov : cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] = 0)
    (hU0 : evalEuclidean U 0 = 0) (hV0 : evalEuclidean V 0 = 0) :
    concordantOrder U V = 0 := by
  by_contra hr
  have hr_pos : 0 < concordantOrder U V := Nat.pos_of_ne_zero hr
  have hpos := covariance_evalEuclidean_pos_of_concordantOrder_pos hU_even hV_even hU_qc hV_qc
    hU0 hV0 hr_pos hX
  linarith

/-- If `X` has standard Gaussian law on `ℝⁿ`, and `U, V` are symmetric (even), quasi-convex
polynomials with `U(0) = V(0) = 0` and `Cov(U(X), V(X)) = 0`, then `U` and `V` are unlinked. -/
theorem unlinking_of_cov_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U))
    (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hcov : cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] = 0)
    (hU0 : evalEuclidean U 0 = 0) (hV0 : evalEuclidean V 0 = 0) :
    AreUnlinked (evalEuclidean U) (evalEuclidean V) :=
  areUnlinked_of_concordantOrder_eq_zero hU_qc hU0 hV_qc hV0
    (concordantOrder_eq_zero_of_cov_eq_zero hX hU_even hV_even hU_qc hV_qc hcov hU0 hV0)

/-- Random-vector component form of `ProbabilityTheory.unlinking_of_cov_eq_zero`: there exist an
orthogonal transformation `L` and a split `k ≤ n` such that `U(X)` depends only on the first `k`
components of `Y = L ∘ X` and `V(X)` depends only on the remaining `n - k` components. -/
theorem unlinking_randomVector_of_cov_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U))
    (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hcov : cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] = 0)
    (hU0 : evalEuclidean U 0 = 0) (hV0 : evalEuclidean V 0 = 0) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≤ n),
      (∃ φ : (Fin k → ℝ) → ℝ,
        ∀ ω, evalEuclidean U (X ω) =
          φ (fun i ↦ (L (X ω)) ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) ∧
      (∃ ψ : (Fin (n - k) → ℝ) → ℝ,
        ∀ ω, evalEuclidean V (X ω) =
          ψ (fun j ↦ (L (X ω)) ⟨k + j.1, by omega⟩)) := by
  have hunl := unlinking_of_cov_eq_zero hX hU_even hV_even hU_qc hV_qc hcov hU0 hV0
  rw [areUnlinked_def] at hunl
  obtain ⟨L₀, k, hk, ⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := hunl
  refine ⟨L₀.symm, k, hk, ⟨φ, fun ω ↦ ?_⟩, ⟨ψ, fun ω ↦ ?_⟩⟩
  · simpa using hφ (L₀.symm (X ω))
  · simpa using hψ (L₀.symm (X ω))

/-- Unlinking from zero covariance for arbitrary symmetric, quasi-convex polynomials without the
normalization `U(0) = V(0) = 0`. -/
theorem unlinking_of_cov_eq_zero_of_even_quasiconvex {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U))
    (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hcov : cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] = 0) :
    AreUnlinked (evalEuclidean U) (evalEuclidean V) := by
  let U' : MvPolynomial (Fin n) ℝ := U - C (evalEuclidean U 0)
  let V' : MvPolynomial (Fin n) ℝ := V - C (evalEuclidean V 0)
  have hU'_val : ∀ x, evalEuclidean U' x = evalEuclidean U x - evalEuclidean U 0 := fun x ↦ by
    simp [U']
  have hV'_val : ∀ x, evalEuclidean V' x = evalEuclidean V x - evalEuclidean V 0 := fun x ↦ by
    simp [V']
  have hU'_even : Function.Even (evalEuclidean U') := fun x ↦ by
    rw [hU'_val, hU'_val, hU_even x]
  have hV'_even : Function.Even (evalEuclidean V') := fun x ↦ by
    rw [hV'_val, hV'_val, hV_even x]
  have hU'_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U') := by
    rw [quasiconvexOn_univ_iff_Icc] at hU_qc ⊢
    intro α hα x y
    rw [hU'_val, hU'_val, hU'_val, max_sub_sub_right, sub_le_sub_iff_right]
    exact hU_qc α hα x y
  have hV'_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V') := by
    rw [quasiconvexOn_univ_iff_Icc] at hV_qc ⊢
    intro α hα x y
    rw [hV'_val, hV'_val, hV'_val, max_sub_sub_right, sub_le_sub_iff_right]
    exact hV_qc α hα x y
  have hU'0 : evalEuclidean U' 0 = 0 := by rw [hU'_val, sub_self]
  have hV'0 : evalEuclidean V' 0 = 0 := by rw [hV'_val, sub_self]
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hU_int : Integrable (fun ω ↦ evalEuclidean U (X ω)) P :=
    integrable_evalEuclidean_comp_of_hasLaw hX U
  have hV_int : Integrable (fun ω ↦ evalEuclidean V (X ω)) P :=
    integrable_evalEuclidean_comp_of_hasLaw hX V
  have hcov' : cov[evalEuclidean U' ∘ X, evalEuclidean V' ∘ X; P] = 0 := by
    have h1 : evalEuclidean U' ∘ X = fun ω ↦ evalEuclidean U (X ω) - evalEuclidean U 0 :=
      funext fun ω ↦ hU'_val (X ω)
    have h2 : evalEuclidean V' ∘ X = fun ω ↦ evalEuclidean V (X ω) - evalEuclidean V 0 :=
      funext fun ω ↦ hV'_val (X ω)
    rw [h1, h2, covariance_sub_const_left hU_int, covariance_sub_const_right hV_int]
    exact hcov
  have hunl := unlinking_of_cov_eq_zero hX hU'_even hV'_even hU'_qc hV'_qc hcov' hU'0 hV'0
  have hadd := hunl.add_const (evalEuclidean U 0) (evalEuclidean V 0)
  have heqU : (fun x ↦ evalEuclidean U' x + evalEuclidean U 0) = evalEuclidean U :=
    funext fun x ↦ by rw [hU'_val, sub_add_cancel]
  have heqV : (fun x ↦ evalEuclidean V' x + evalEuclidean V 0) = evalEuclidean V :=
    funext fun x ↦ by rw [hV'_val, sub_add_cancel]
  rwa [heqU, heqV] at hadd

/-- **Unlinking Theorem for Symmetric Quasi-Convex Polynomials**: two symmetric (even),
quasi-convex polynomials `f, g : MvPolynomial (Fin n) ℝ` that are independent under a standard
Gaussian random vector `X` are unlinked. -/
theorem unlinking_of_indepFun_hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {f g : MvPolynomial (Fin n) ℝ}
    (hf_even : Function.Even (evalEuclidean f))
    (hg_even : Function.Even (evalEuclidean g))
    (hf_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean f))
    (hg_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean g))
    (hindep : IndepFun (evalEuclidean f ∘ X) (evalEuclidean g ∘ X) P) :
    AreUnlinked (evalEuclidean f) (evalEuclidean g) :=
  unlinking_of_cov_eq_zero_of_even_quasiconvex hX hf_even hg_even hf_qc hg_qc
    (hindep.covariance_eq_zero (memLp_two_evalEuclidean_comp_of_hasLaw hX f)
      (memLp_two_evalEuclidean_comp_of_hasLaw hX g))

/-- **Unlinking Theorem for Symmetric Quasi-Convex Polynomials** (standard Gaussian measure form):
if `f, g : MvPolynomial (Fin n) ℝ` are symmetric (even), quasi-convex polynomials that are
independent with respect to `stdGaussian (EuclideanSpace ℝ (Fin n))`, then `f` and `g` are
unlinked. -/
theorem unlinking_of_indepFun_stdGaussian {n : ℕ} {f g : MvPolynomial (Fin n) ℝ}
    (hf_even : Function.Even (evalEuclidean f))
    (hg_even : Function.Even (evalEuclidean g))
    (hf_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean f))
    (hg_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean g))
    (hindep : IndepFun (evalEuclidean f) (evalEuclidean g)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    AreUnlinked (evalEuclidean f) (evalEuclidean g) :=
  unlinking_of_indepFun_hasLaw (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
    hf_even hg_even hf_qc hg_qc hindep

/-- Restricted form of the U-conjecture for symmetric quasi-convex polynomials in every dimension
`n : ℕ`. -/
theorem uConjectureAt_of_even_quasiconvex (n : ℕ) :
    ∀ f g : MvPolynomial (Fin n) ℝ,
      Function.Even (evalEuclidean f) → Function.Even (evalEuclidean g) →
      QuasiconvexOn ℝ Set.univ (evalEuclidean f) → QuasiconvexOn ℝ Set.univ (evalEuclidean g) →
      IndepFun (evalEuclidean f) (evalEuclidean g) (stdGaussian (EuclideanSpace ℝ (Fin n))) →
      AreUnlinked (evalEuclidean f) (evalEuclidean g) :=
  fun _ _ hf_even hg_even hf_qc hg_qc hindep ↦
    unlinking_of_indepFun_stdGaussian hf_even hg_even hf_qc hg_qc hindep

end ProbabilityTheory

end Papers.«arxiv_2012_14568»
