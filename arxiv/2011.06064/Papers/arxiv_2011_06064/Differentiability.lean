module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, Tobias Glasmachers, "Non-local
   Optimization: Imposing Structure on Optimization Problems by Relaxation", arXiv:2011.06064,
   https://arxiv.org/abs/2011.06064. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Papers.arxiv_2011_06064.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.Filter.CountableInter
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Differentiability and Score Identities for Stochastic Relaxations

This module formalizes Section 4 (*Imposing Differentiability*) of Nils Müller and Tobias
Glasmachers, *Non-local Optimization: Imposing Structure on Optimization Problems by Relaxation*
(`arXiv:2011.06064v1`), under standard Lean axioms.

We develop coordinate partial derivatives on `EuclideanSpace ℝ (Fin n)`, gradient preservation for
translation families of probability measures, pullback differentiability and Lipschitz-gradient
bounds via measure densities without differentiability of the underlying objective or candidate
space, and the log-likelihood score gradient identity on open parameter domains.

## Main declarations

* `Papers.«arxiv-2011.06064».coordPartialDeriv` and
  `Papers.«arxiv-2011.06064».HasCoordPartialDerivAt`: coordinate partial derivatives along the
  standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`, together with gradient projections and
  continuous-partial-derivatives total differentiability (`ContDiffOn ℝ 1`).
* `Papers.«arxiv-2011.06064».HasLocalPartialDerivDomination` and
  `Papers.«arxiv-2011.06064».HasParamLocalPartialDerivDomination`: local coordinate-derivative
  domination at a single measure versus around every parameter `θ₀`.
* `Papers.«arxiv-2011.06064».gradient_stochasticRelaxation_of_originDomination` and
  `Papers.«arxiv-2011.06064».gradient_stochasticRelaxation_eq_integral_gradient`: local gradient
  interchange on `Metric.ball 0 ε` under literal `P 0`-domination and global gradient interchange,
  `C¹` regularity, Lipschitz-gradient preservation, and uniform-continuity preservation under
  parameter-local domination.
* `Papers.«arxiv-2011.06064».exists_originDomination_not_differentiableAt_stochasticRelaxation`:
  one-dimensional `C^∞` bounded-objective witness demonstrating that `P 0`-domination on a
  neighborhood of the origin alone does not imply differentiability at every parameter `θ`.
* `Papers.«arxiv-2011.06064».hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density`,
  `Papers.«arxiv-2011.06064».contDiffOn_stochasticRelaxation_comp_of_density`, and
  `Papers.«arxiv-2011.06064».lipschitzOnWith_gradient_stochasticRelaxation_comp_of_density`:
  partial differentiability, continuous differentiability, and Lipschitz gradient bounds for
  pullback relaxations `t ↦ stochasticRelaxation P f (γ t)` admitting dominated densities.
* `Papers.«arxiv-2011.06064».gradient_stochasticRelaxation_eq_integral_score` and
  `Papers.«arxiv-2011.06064».lipschitzOnWith_gradient_stochasticRelaxation_and_eq_integral_score`:
  the log-likelihood score identity `∇ E_θ(f) = ∫ f(x) ∇_θ \log k_θ(x) dP_θ(x)` and Lipschitz
  gradient bound on open subsets of `EuclideanSpace ℝ (Fin n)` without assuming `k_θ(x) > 0`.

## Source correspondence

* Section 4, Theorem 4.1 (*Preserving Differentiability*, `writing/theory.tex`, lines 348–416) and
  Remark 4.1 (lines 359–361): `HasLocalPartialDerivDomination`,
  `hasLocalPartialDerivDomination_iff_sSup_le`, `HasParamLocalPartialDerivDomination`,
  `gradient_stochasticRelaxation_of_originDomination`,
  `gradient_stochasticRelaxation_eq_integral_gradient`,
  `contDiff_stochasticRelaxation_of_paramDomination`,
  `continuous_gradient_stochasticRelaxation`, `lipschitzWith_gradient_stochasticRelaxation`,
  `hasParamLocalPartialDerivDomination_of_lipschitzWith_gradient`,
  `uniformContinuous_gradient_stochasticRelaxation`,
  `hasParamLocalPartialDerivDomination_isotropicGaussian_rastrigin`, and
  `exists_originDomination_not_differentiableAt_stochasticRelaxation`.
* Section 4, Theorem 4.2 (`\label{theorem:diff}`, `writing/theory.tex`, lines 420–521):
  `hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density`,
  `coordPartialDeriv_stochasticRelaxation_comp_of_density`,
  `contDiffOn_stochasticRelaxation_comp_of_density`,
  `norm_gradient_stochasticRelaxation_comp_sub_le_of_density`, and
  `lipschitzOnWith_gradient_stochasticRelaxation_comp_of_density`.
* Section 4, Corollary 2 (`\label{cor:diff}`, `writing/theory.tex`, lines 529–563):
  `gradient_stochasticRelaxation_eq_integral_score` and
  `lipschitzOnWith_gradient_stochasticRelaxation_and_eq_integral_score`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Gradient ContDiff

namespace Papers.arxiv_2011_06064

/-! ### Coordinate Partial Derivatives on Euclidean Space -/

section CoordPartialDeriv

/-- The `r`-th coordinate partial derivative of `F : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, defined
as the directional derivative along the standard basis vector `EuclideanSpace.single r 1`. -/
noncomputable def coordPartialDeriv {n : ℕ} (r : Fin n)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lineDeriv ℝ F x (EuclideanSpace.single r 1)

/-- Explicit directional-derivative representation of `coordPartialDeriv`. -/
theorem coordPartialDeriv_def {n : ℕ} (r : Fin n)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv r F x = lineDeriv ℝ F x (EuclideanSpace.single r 1) := by
  rfl

/-- Predicate stating that `F : EuclideanSpace ℝ (Fin n) → ℝ` has `r`-th coordinate partial
derivative `d` at `x`. -/
def HasCoordPartialDerivAt {n : ℕ} (r : Fin n)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasLineDerivAt ℝ F d x (EuclideanSpace.single r 1)

/-- Explicit unfolding of `HasCoordPartialDerivAt`. -/
theorem hasCoordPartialDerivAt_def {n : ℕ} (r : Fin n)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasCoordPartialDerivAt r F d x = HasLineDerivAt ℝ F d x (EuclideanSpace.single r 1) := by
  rfl

/-- One-dimensional `HasDerivAt` characterization of `HasCoordPartialDerivAt`. -/
@[simp, grind =]
theorem hasCoordPartialDerivAt_iff_hasDerivAt {n : ℕ} {r : Fin n}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    HasCoordPartialDerivAt r F d x ↔
      HasDerivAt (fun s : ℝ ↦ F (x + s • EuclideanSpace.single r 1)) d 0 := by
  rfl

/-- Uniqueness of the `r`-th coordinate partial derivative at a point. -/
theorem HasCoordPartialDerivAt.unique {n : ℕ} {r : Fin n}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {d₁ d₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasCoordPartialDerivAt r F d₁ x) (h₂ : HasCoordPartialDerivAt r F d₂ x) :
    d₁ = d₂ :=
  HasLineDerivAt.unique h₁ h₂

/-- Extracting `coordPartialDeriv` from `HasCoordPartialDerivAt`. -/
theorem HasCoordPartialDerivAt.coordPartialDeriv {n : ℕ} {r : Fin n}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasCoordPartialDerivAt r F d x) :
    coordPartialDeriv r F x = d :=
  HasLineDerivAt.lineDeriv h

/-- If `F` has gradient `g` at `x`, then its `r`-th coordinate partial derivative at `x` is
`g r`. -/
theorem hasCoordPartialDerivAt_of_hasGradientAt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (h : HasGradientAt F g x) (r : Fin n) :
    HasCoordPartialDerivAt r F (g r) x := by
  have hline := h.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single r (1 : ℝ))
  have happly : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
      (EuclideanSpace.single r (1 : ℝ)) = g r := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rwa [happly] at hline

/-- If `F` is Fréchet differentiable at `x`, then `F` has `r`-th coordinate partial derivative
`coordPartialDeriv r F x` at `x`. -/
theorem DifferentiableAt.hasCoordPartialDerivAt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : DifferentiableAt ℝ F x) (r : Fin n) :
    HasCoordPartialDerivAt r F (coordPartialDeriv r F x) x :=
  (h.lineDifferentiableAt (v := EuclideanSpace.single r 1)).hasLineDerivAt

/-- If `F` is Fréchet differentiable at `x`, then `F` has `r`-th coordinate partial derivative
`(gradient F x) r` at `x`. -/
theorem DifferentiableAt.hasCoordPartialDerivAt_gradient {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : DifferentiableAt ℝ F x) (r : Fin n) :
    HasCoordPartialDerivAt r F ((gradient F x) r) x :=
  hasCoordPartialDerivAt_of_hasGradientAt h.hasGradientAt r

/-- At any point of Fréchet differentiability, `coordPartialDeriv r F x` coincides with the `r`-th
coordinate of `gradient F x`. -/
theorem DifferentiableAt.coordPartialDeriv_eq_gradient {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : DifferentiableAt ℝ F x) (r : Fin n) :
    coordPartialDeriv r F x = (gradient F x) r :=
  HasCoordPartialDerivAt.coordPartialDeriv
    (DifferentiableAt.hasCoordPartialDerivAt_gradient h r)

/-- Every `C¹` function on `EuclideanSpace ℝ (Fin n)` has continuous coordinate partial
derivatives. -/
theorem continuous_coordPartialDeriv_of_contDiff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 1 F) (r : Fin n) :
    Continuous (coordPartialDeriv r F) := by
  have heq : coordPartialDeriv r F = fun x ↦
      fderiv ℝ F x (EuclideanSpace.single r 1) := by
    ext x
    exact ((hF.differentiable one_ne_zero) x).lineDeriv_eq_fderiv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private noncomputable def prefixVec {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | k + 1 =>
      if hk : k < n then
        prefixVec h k + (h ⟨k, hk⟩) • EuclideanSpace.single ⟨k, hk⟩ 1
      else
        prefixVec h k

private theorem prefixVec_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    (prefixVec h k) i = if (i : ℕ) < k then h i else 0 := by
  induction k with
  | zero => simp [prefixVec]
  | succ k ih =>
      simp only [prefixVec]
      split_ifs with hk hlt hlt'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt0 | heq
        · have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ by subst h'; exact Nat.lt_irrefl k hlt0
          simp [ih, hlt0, hne]
        · have hi : i = ⟨k, hk⟩ := Fin.ext heq
          subst hi
          simp [ih]
      · have hge : ¬ (i : ℕ) < k := fun hlt0 ↦ hlt (Nat.lt_succ_of_lt hlt0)
        have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ by subst h'; exact hlt (Nat.lt_succ_self k)
        simp [ih, hge, hne]
      · simp [ih, i.isLt.trans_le (Nat.not_lt.mp hk)]
      · have hge : ¬ (i : ℕ) < k := fun hlt0 ↦ hlt' (Nat.lt_succ_of_lt hlt0)
        simp [ih, hge]

private theorem prefixVec_self {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) :
    prefixVec h n = h := by
  ext i; simp [prefixVec_apply, i.isLt]

private theorem norm_prefixVec_add_single_le {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : k < n) {u : ℝ} (hu : |u| ≤ |h ⟨k, hk⟩|) :
    ‖prefixVec h k + u • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)‖ ≤ ‖h‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, prefixVec_apply, PiLp.single_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simpa using sq_le_sq.mpr hu
  · simp only [hi, ↓reduceIte, mul_zero, add_zero]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (h i)

private theorem norm_vec_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ r : Fin n, |v r| := by
  have hv : v = ∑ r : Fin n, (v r) • EuclideanSpace.single r (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖v‖ = ‖∑ r : Fin n, (v r) • EuclideanSpace.single r (1 : ℝ)‖ := congrArg norm hv
    _ ≤ ∑ r : Fin n, ‖(v r) • EuclideanSpace.single r (1 : ℝ)‖ := norm_sum_le Finset.univ _
    _ = ∑ r : Fin n, |v r| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

private theorem abs_coord_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    |v r| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v r

private theorem hasDerivAt_shift {G : ℝ → ℝ} {d u₀ : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ G (u₀ + s)) d 0) :
    HasDerivAt G d u₀ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - u₀) 1 u₀ := by
    simpa using (hasDerivAt_id u₀).sub_const u₀
  have hcomp : HasDerivAt ((fun s : ℝ ↦ G (u₀ + s)) ∘ fun x : ℝ ↦ x - u₀) (d * 1) u₀ :=
    HasDerivAt.comp u₀ (by simpa [sub_self] using h) hsub
  rw [mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp)

private theorem coord_increment_eq_mul_of_ball {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {t : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hball : Metric.ball t δ ⊆ U)
    (hpart : ∀ s ∈ U, ∀ r : Fin n, HasCoordPartialDerivAt r F (d r s) s)
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ < δ) {k : ℕ} (hk : k < n) :
    ∃ p : EuclideanSpace ℝ (Fin n), dist p t ≤ ‖h‖ ∧
      F (t + prefixVec h (k + 1)) - F (t + prefixVec h k) =
        d ⟨k, hk⟩ p * h ⟨k, hk⟩ := by
  let r : Fin n := ⟨k, hk⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
  let pOf : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ t + (prefixVec h k + u • e)
  have hp_dist : ∀ u : ℝ, |u| ≤ |h r| → dist (pOf u) t ≤ ‖h‖ := fun u hu ↦ by
    simpa [pOf, dist_eq_norm] using norm_prefixVec_add_single_le h hk hu
  have hp_mem : ∀ u : ℝ, |u| ≤ |h r| → pOf u ∈ U := fun u hu ↦
    hball (Metric.mem_ball.mpr ((hp_dist u hu).trans_lt hh))
  have hstep : prefixVec h (k + 1) = prefixVec h k + (h r) • e := by simp [prefixVec, hk, r, e]
  let φ : ℝ → ℝ := fun u ↦ F (pOf u)
  have hφ_deriv : ∀ u : ℝ, |u| ≤ |h r| → HasDerivAt φ (d r (pOf u)) u := by
    intro u hu
    refine hasDerivAt_shift (G := φ) ?_
    simpa [φ, pOf, e, add_assoc, add_smul] using
      hasCoordPartialDerivAt_iff_hasDerivAt.mp (hpart (pOf u) (hp_mem u hu) r)
  rcases lt_trichotomy (h r) 0 with hneg | hzero | hpos
  · have habs_Icc : ∀ u ∈ Set.Icc (h r) 0, |u| ≤ |h r| := fun u hu ↦
      abs_le.mpr ⟨by linarith [hu.1, abs_of_neg hneg], by linarith [hu.2, abs_of_neg hneg]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun u ↦ d r (pOf u)) hneg
      (fun u hu ↦ (hφ_deriv u (habs_Icc u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hφ_deriv u (habs_Icc u ⟨hu.1.le, hu.2.le⟩))
    refine ⟨pOf c, hp_dist c (habs_Icc c ⟨hc.1.le, hc.2.le⟩), ?_⟩
    have hne : h r ≠ 0 := hneg.ne
    have hcalc : φ (h r) - φ 0 = d r (pOf c) * h r := by
      rw [hslope]; field_simp; ring
    simpa [φ, pOf, hstep, add_assoc] using hcalc
  · refine ⟨pOf 0, hp_dist 0 (by simp), ?_⟩
    change F (t + prefixVec h (k + 1)) - F (t + prefixVec h k) = d r (pOf 0) * h r
    simp [hstep, hzero]
  · have habs_Icc : ∀ u ∈ Set.Icc 0 (h r), |u| ≤ |h r| := fun u hu ↦
      abs_le.mpr ⟨by linarith [hu.1, abs_of_pos hpos], by linarith [hu.2, abs_of_pos hpos]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun u ↦ d r (pOf u)) hpos
      (fun u hu ↦ (hφ_deriv u (habs_Icc u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hφ_deriv u (habs_Icc u ⟨hu.1.le, hu.2.le⟩))
    refine ⟨pOf c, hp_dist c (habs_Icc c ⟨hc.1.le, hc.2.le⟩), ?_⟩
    have hne : h r ≠ 0 := hpos.ne'
    have hcalc : φ (h r) - φ 0 = d r (pOf c) * h r := by
      rw [hslope, sub_zero, div_mul_cancel₀ _ hne]
    simpa [φ, pOf, hstep, add_assoc] using hcalc

/-- If all coordinate partial derivatives of `F` exist on an open set `U` and are continuous on
`U`, then `F` has gradient `WithLp.toLp 2 (fun r ↦ d r t)` at every `t ∈ U`. -/
theorem hasGradientAt_of_continuousOn_coordPartialDeriv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hpart : ∀ t ∈ U, ∀ r : Fin n, HasCoordPartialDerivAt r F (d r t) t)
    (hcont : ∀ r : Fin n, ContinuousOn (d r) U) {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ U) :
    HasGradientAt F (WithLp.toLp 2 fun r ↦ d r t) t := by
  let g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦ d r t
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hcont_at : ∀ r : Fin n, ∀ᶠ y in 𝓝 t, |d r y - d r t| ≤ ε / ((n : ℝ) + 1) := fun r ↦
    (Metric.tendsto_nhds.mp ((hcont r t ht).continuousAt (hU.mem_nhds ht)).tendsto _
      (div_pos hε (by positivity))).mono fun y hy ↦ (Real.dist_eq _ _ ▸ hy.le)
  have hall : ∀ᶠ y in 𝓝 t, y ∈ Metric.ball t δ₀ ∧
      ∀ r : Fin n, |d r y - d r t| ≤ ε / ((n : ℝ) + 1) :=
    Filter.inter_mem (Metric.ball_mem_nhds t hδ₀) (Filter.eventually_all.mpr hcont_at)
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ₁, hδ₁, fun t' ht' ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin n) := t' - t
  have hh_lt_δ₁ : ‖h‖ < δ₁ := by simpa [h, dist_eq_norm] using Metric.mem_ball.mp ht'
  have hh_lt_δ₀ : ‖h‖ < δ₀ := by
    simpa [h, dist_eq_norm] using Metric.mem_ball.mp (hδ₁_prop t' ht').1
  have htel : F (t + h) - F t =
      ∑ r : Fin n, (F (t + prefixVec h ((r : ℕ) + 1)) - F (t + prefixVec h (r : ℕ))) := by
    have hrange := Finset.sum_range_sub (fun k ↦ F (t + prefixVec h k)) n
    rw [prefixVec_self, show prefixVec h 0 = 0 from rfl, add_zero] at hrange
    rw [← hrange, ← Fin.sum_univ_eq_sum_range]
  have hinner : inner ℝ g h = ∑ r : Fin n, d r t * h r := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, g, mul_comm]
  choose p hp_dist hp_eq using fun r : Fin n ↦
    coord_increment_eq_mul_of_ball hball hpart hh_lt_δ₀ r.isLt
  have hdiff_eq : F t' - F t - inner ℝ g (t' - t) =
      ∑ r : Fin n, (d r (p r) - d r t) * h r := by
    change F t' - F t - inner ℝ g h = _
    rw [show t' = t + h by simp [h], htel, hinner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpeq := hp_eq r
    rw [Fin.eta r r.isLt] at hpeq
    rw [hpeq]
    ring
  rw [hdiff_eq, Real.norm_eq_abs]
  calc
    |∑ r : Fin n, (d r (p r) - d r t) * h r|
        ≤ ∑ r : Fin n, |d r (p r) - d r t| * |h r| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ _r : Fin n, (ε / ((n : ℝ) + 1)) * ‖h‖ := Finset.sum_le_sum fun r _ ↦
      mul_le_mul ((hδ₁_prop (p r) (Metric.mem_ball.mpr ((hp_dist r).trans_lt hh_lt_δ₁))).2 r)
        (abs_coord_le_norm h r) (abs_nonneg _) (div_nonneg hε.le (by positivity))
    _ = ((n : ℝ) * (ε / ((n : ℝ) + 1))) * ‖h‖ := by simp [Finset.sum_const, mul_assoc]
    _ ≤ ε * ‖t' - t‖ := mul_le_mul_of_nonneg_right
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith) (norm_nonneg _)

/-- Classical finite-dimensional total differentiability: if all coordinate partial derivatives of
`F` exist on an open set `U` and are continuous on `U`, then `F` is `C¹` on `U` and its gradient on
`U` has coordinates `d r t`. -/
theorem contDiffOn_one_of_continuousOn_coordPartialDeriv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hpart : ∀ t ∈ U, ∀ r : Fin n, HasCoordPartialDerivAt r F (d r t) t)
    (hcont : ∀ r : Fin n, ContinuousOn (d r) U) :
    ContDiffOn ℝ 1 F U ∧ ∀ t ∈ U, ∀ r : Fin n, (gradient F t) r = d r t := by
  have hgrad : ∀ t ∈ U, HasGradientAt F (WithLp.toLp 2 fun r ↦ d r t) t :=
    fun t ht ↦ hasGradientAt_of_continuousOn_coordPartialDeriv hU hpart hcont ht
  refine ⟨?_, fun t ht r ↦ by rw [(hgrad t ht).gradient]⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun t ht ↦ (hgrad t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  have hcont_grad : ContinuousOn (fun t ↦ WithLp.toLp 2 fun r ↦ d r t) U := by
    have hsum : (fun t ↦ WithLp.toLp 2 fun r ↦ d r t) =
        fun t ↦ ∑ r : Fin n, (d r t) • EuclideanSpace.single r (1 : ℝ) := by
      ext t i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact continuousOn_finsetSum Finset.univ fun r _ ↦ (hcont r).smul continuousOn_const
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
    hcont_grad).congr fun t ht ↦ by
      rw [← toDual_gradient, (hgrad t ht).gradient]; rfl

end CoordPartialDeriv

/-! ### Gradient Preservation Under Translation Families and Origin-Domination Counterexample -/

section TranslationDifferentiability

/-- Local coordinate-derivative domination of `f` at radius `ε` with respect to a measure `μ`: for
each coordinate `r`, `|coordPartialDeriv r f y|` on `Metric.ball x ε` is bounded by a `μ`-integrable
function `b x`. -/
def HasLocalPartialDerivDomination {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : Prop :=
  ∀ r : Fin n, ∃ b : EuclideanSpace ℝ (Fin n) → ℝ,
    Integrable b μ ∧ ∀ x, ∀ y ∈ Metric.ball x ε, |coordPartialDeriv r f y| ≤ b x

/-- Explicit unfolding of `HasLocalPartialDerivDomination`. -/
theorem hasLocalPartialDerivDomination_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    HasLocalPartialDerivDomination μ f ε =
      ∀ r : Fin n, ∃ b : EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable b μ ∧ ∀ x, ∀ y ∈ Metric.ball x ε, |coordPartialDeriv r f y| ≤ b x := by
  rfl

/-- For `0 < ε` and `C¹` `f`, `HasLocalPartialDerivDomination μ f ε` is equivalent to the existence
of a `μ`-integrable upper bound on `x ↦ sSup ((fun y ↦ |coordPartialDeriv r f y|) '' ball x ε)`. -/
theorem hasLocalPartialDerivDomination_iff_sSup_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : ContDiff ℝ 1 f) :
    HasLocalPartialDerivDomination μ f ε ↔
      ∀ r : Fin n, ∃ b : EuclideanSpace ℝ (Fin n) → ℝ, Integrable b μ ∧
        ∀ x, sSup ((fun y ↦ |coordPartialDeriv r f y|) '' Metric.ball x ε) ≤ b x := by
  refine forall_congr' fun r ↦ exists_congr fun b ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hne : ((fun y ↦ |coordPartialDeriv r f y|) '' Metric.ball x ε).Nonempty :=
    ⟨|coordPartialDeriv r f x|, ⟨x, Metric.mem_ball_self hε, rfl⟩⟩
  have hcont : Continuous fun y ↦ |coordPartialDeriv r f y| :=
    continuous_abs.comp (continuous_coordPartialDeriv_of_contDiff hf r)
  have hbdd : BddAbove ((fun y ↦ |coordPartialDeriv r f y|) '' Metric.ball x ε) :=
    ((isCompact_closedBall x ε).bddAbove_image hcont.continuousOn).mono
      (Set.image_mono Metric.ball_subset_closedBall)
  rw [csSup_le_iff hbdd hne, Set.forall_mem_image]

/-- Parameter-local coordinate-derivative domination: around every parameter `θ₀`, there exists a
radius `ε > 0` such that `f` satisfies `HasLocalPartialDerivDomination (P θ₀) f ε`. -/
def HasParamLocalPartialDerivDomination {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ θ₀ : EuclideanSpace ℝ (Fin n), ∃ ε > 0, HasLocalPartialDerivDomination (P θ₀) f ε

/-- Explicit unfolding of `HasParamLocalPartialDerivDomination`. -/
theorem hasParamLocalPartialDerivDomination_def {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasParamLocalPartialDerivDomination P f =
      ∀ θ₀ : EuclideanSpace ℝ (Fin n), ∃ ε > 0, HasLocalPartialDerivDomination (P θ₀) f ε := by
  rfl

/-- Local Leibniz gradient interchange around an arbitrary base parameter `θ₀`: under
`HasLocalPartialDerivDomination (P θ₀) f ε`, for every `θ ∈ Metric.ball θ₀ ε`, `gradient f` is
`P θ`-integrable and `stochasticRelaxation P f` has gradient `∫ x, gradient f x ∂(P θ)` at `θ`. -/
theorem hasGradientAt_stochasticRelaxation_of_localDomination {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ θ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f)
    (hdom : HasLocalPartialDerivDomination (P θ₀) f ε) (hθ : θ ∈ Metric.ball θ₀ ε) :
    Integrable (gradient f) (P θ) ∧
      HasGradientAt (stochasticRelaxation P f) (∫ x, gradient f x ∂(P θ)) θ := by
  choose b hb_int hb_le using hdom
  have hb0 : ∀ r : Fin n, Integrable (fun x ↦ b r (x + θ₀)) (P 0) :=
    fun r ↦ (integrable_of_isTranslationFamily_iff hP).mp (hb_int r)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ r : Fin n, b r (x + θ₀)
  have hbound_int : Integrable bound (P 0) := integrable_finsetSum Finset.univ fun r _ ↦ hb0 r
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable one_ne_zero) y
  have hcont_grad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hgrad_le : ∀ x, ∀ θ' ∈ Metric.ball θ₀ ε, ‖gradient f (x + θ')‖ ≤ bound x := by
    intro x θ' hθ'
    have hy_in : x + θ' ∈ Metric.ball (x + θ₀) ε := by
      rw [Metric.mem_ball, dist_add_left]; exact Metric.mem_ball.mp hθ'
    refine (norm_vec_le_sum_abs (gradient f (x + θ'))).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [← DifferentiableAt.coordPartialDeriv_eq_gradient (hf_diff (x + θ')) r]
    exact hb_le r (x + θ₀) (x + θ') hy_in
  have hint_grad0 : Integrable (fun x ↦ gradient f (x + θ)) (P 0) :=
    hbound_int.mono' (hcont_grad.comp (continuous_add_const θ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hgrad_le x θ hθ)
  have hint_grad : Integrable (gradient f) (P θ) :=
    (integrable_of_isTranslationFamily_iff hP).mpr hint_grad0
  have hfderiv : HasFDerivAt (fun θ' ↦ ∫ x, f (x + θ') ∂(P 0))
      (∫ x, fderiv ℝ f (x + θ) ∂(P 0)) θ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun θ' x ↦ f (x + θ')) (F' := fun θ' x ↦ fderiv ℝ f (x + θ'))
      (s := Metric.ball θ₀ ε) (bound := bound) (Metric.isOpen_ball.mem_nhds hθ) ?_ ?_ ?_ ?_
      hbound_int ?_
    · exact Filter.Eventually.of_forall fun θ' ↦
        (hf.continuous.comp (continuous_add_const θ')).aestronglyMeasurable
    · exact (integrable_of_isTranslationFamily_iff hP).mp (hSR.integrable θ)
    · exact ((hf.continuous_fderiv one_ne_zero).comp (continuous_add_const θ)).aestronglyMeasurable
    · refine ae_of_all _ fun x θ' hθ' ↦ ?_
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      exact hgrad_le x θ' hθ'
    · exact ae_of_all _ fun x θ' _ ↦
        (hasFDerivAt_comp_add_left x).mpr (hf_diff (x + θ')).hasFDerivAt
  have hrel_eq : stochasticRelaxation P f = fun θ' ↦ ∫ x, f (x + θ') ∂(P 0) := by
    ext θ'; exact stochasticRelaxation_of_isTranslationFamily hP f θ'
  rw [← hrel_eq] at hfderiv
  have hint_dual : ∫ x, fderiv ℝ f (x + θ) ∂(P 0) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∫ x, gradient f x ∂(P θ)) := by
    have hfun : (fun x ↦ fderiv ℝ f (x + θ)) = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry
          (gradient f (x + θ)) := by
      ext x v; simp
    rw [hfun, LinearIsometry.integral_comp_comm]
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∫ x, gradient f (x + θ) ∂(P 0)) = _
    rw [integral_of_isTranslationFamily hP (gradient f) θ]
  rw [hint_dual, ← hasGradientAt_iff_hasFDerivAt] at hfderiv
  exact ⟨hint_grad, hfderiv⟩

/-- Local differentiation of a translation-family relaxation on `Metric.ball 0 ε` under literal
`P 0` coordinate-derivative domination. -/
theorem gradient_stochasticRelaxation_of_originDomination {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f)
    (hdom : HasLocalPartialDerivDomination (P 0) f ε)
    (hθ : θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) :
    DifferentiableAt ℝ (stochasticRelaxation P f) θ ∧
      Integrable (gradient f) (P θ) ∧
      gradient (stochasticRelaxation P f) θ = ∫ x, gradient f x ∂(P θ) := by
  obtain ⟨hint, hgrad⟩ :=
    hasGradientAt_stochasticRelaxation_of_localDomination hSR hP hf hdom hθ
  exact ⟨hgrad.differentiableAt, hint, hgrad.gradient⟩

private theorem continuousOn_integral_gradient_ball {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hP : IsTranslationFamily P) (hf : ContDiff ℝ 1 f)
    (hdom : HasLocalPartialDerivDomination (P θ₀) f ε) :
    ContinuousOn (fun θ ↦ ∫ x, gradient f (x + θ) ∂(P 0)) (Metric.ball θ₀ ε) := by
  choose b hb_int hb_le using hdom
  have hb0 : ∀ r : Fin n, Integrable (fun x ↦ b r (x + θ₀)) (P 0) :=
    fun r ↦ (integrable_of_isTranslationFamily_iff hP).mp (hb_int r)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ r : Fin n, b r (x + θ₀)
  have hbound_int : Integrable bound (P 0) := integrable_finsetSum Finset.univ fun r _ ↦ hb0 r
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable one_ne_zero) y
  have hcont_grad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  refine MeasureTheory.continuousOn_of_dominated
    (F := fun θ x ↦ gradient f (x + θ)) (bound := bound)
    (fun θ _ ↦ (hcont_grad.comp (continuous_add_const θ)).aestronglyMeasurable) ?_ hbound_int
    (ae_of_all _ fun x ↦ (hcont_grad.comp (continuous_const_add x)).continuousOn)
  intro θ hθ
  refine ae_of_all _ fun x ↦ ?_
  have hy_in : x + θ ∈ Metric.ball (x + θ₀) ε := by
    rw [Metric.mem_ball, dist_add_left]; exact Metric.mem_ball.mp hθ
  refine (norm_vec_le_sum_abs (gradient f (x + θ))).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [← DifferentiableAt.coordPartialDeriv_eq_gradient (hf_diff (x + θ)) r]
  exact hb_le r (x + θ₀) (x + θ) hy_in

/-- Under literal `P 0` coordinate-derivative domination at radius `ε`, `stochasticRelaxation`
is continuously differentiable (`C¹`) on `Metric.ball 0 ε`. -/
theorem contDiffOn_stochasticRelaxation_of_originDomination {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f)
    (hdom : HasLocalPartialDerivDomination (P 0) f ε) :
    ContDiffOn ℝ 1 (stochasticRelaxation P f) (Metric.ball 0 ε) := by
  have hdiff_ball := fun (θ : EuclideanSpace ℝ (Fin n)) (hθ : θ ∈ Metric.ball 0 ε) ↦
    gradient_stochasticRelaxation_of_originDomination hSR hP hf hdom hθ
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun θ hθ ↦ (hdiff_ball θ hθ).1.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
    (continuousOn_integral_gradient_ball hP hf hdom)).congr fun θ hθ ↦ by
      rw [← toDual_gradient, (hdiff_ball θ hθ).2.2,
        integral_of_isTranslationFamily hP (gradient f) θ]; rfl

/-- Global gradient preservation for translation-family relaxations under parameter-local
coordinate-derivative domination: at every parameter `θ`, `stochasticRelaxation P f` is
differentiable, `gradient f` is `P θ`-integrable, and
`gradient (stochasticRelaxation P f) θ = ∫ x, gradient f x ∂(P θ)`. -/
theorem gradient_stochasticRelaxation_eq_integral_gradient {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hdom : HasParamLocalPartialDerivDomination P f)
    (θ : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (stochasticRelaxation P f) θ ∧
      Integrable (gradient f) (P θ) ∧
      gradient (stochasticRelaxation P f) θ = ∫ x, gradient f x ∂(P θ) := by
  obtain ⟨ε, hε, hdom_θ⟩ := hdom θ
  obtain ⟨hint, hgrad⟩ := hasGradientAt_stochasticRelaxation_of_localDomination hSR hP hf
    hdom_θ (Metric.mem_ball_self hε)
  exact ⟨hgrad.differentiableAt, hint, hgrad.gradient⟩

/-- Under parameter-local coordinate-derivative domination, `stochasticRelaxation P f` is globally
`C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_stochasticRelaxation_of_paramDomination {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hdom : HasParamLocalPartialDerivDomination P f) :
    ContDiff ℝ 1 (stochasticRelaxation P f) := by
  rw [← contDiffOn_univ, show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
  refine ⟨fun θ _ ↦ (gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom
    θ).1.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero, continuousOn_univ, continuous_iff_continuousAt]
  intro θ₀
  obtain ⟨ε, hε, hdom₀⟩ := hdom θ₀
  have heq : fderiv ℝ (stochasticRelaxation P f) =
      fun θ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∫ x, gradient f (x + θ) ∂(P 0)) := by
    ext θ v
    rw [← toDual_gradient,
      (gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom θ).2.2,
      integral_of_isTranslationFamily hP (gradient f) θ]
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
    (continuousOn_integral_gradient_ball hP hf hdom₀)).continuousAt (Metric.ball_mem_nhds θ₀ hε)

/-- Continuity of `gradient (stochasticRelaxation P f)` under parameter-local domination. -/
theorem continuous_gradient_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hdom : HasParamLocalPartialDerivDomination P f) :
    Continuous (gradient (stochasticRelaxation P f)) := by
  have hc1 := contDiff_stochasticRelaxation_of_paramDomination hSR hP hf hdom
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hc1.continuous_fderiv one_ne_zero)

/-- Lipschitzness of `gradient f` with constant `L` transfers with the same Lipschitz constant `L`
to `gradient (stochasticRelaxation P f)`. -/
theorem lipschitzWith_gradient_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hdom : HasParamLocalPartialDerivDomination P f)
    (hlip : LipschitzWith L (gradient f)) :
    LipschitzWith L (gradient (stochasticRelaxation P f)) := by
  have := hSR.isProbabilityMeasure 0
  refine LipschitzWith.of_dist_le_mul fun θ' θ ↦ ?_
  have hθ' := gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom θ'
  have hθ := gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom θ
  have hint' : Integrable (fun x ↦ gradient f (x + θ')) (P 0) :=
    (integrable_of_isTranslationFamily_iff hP).mp hθ'.2.1
  have hint : Integrable (fun x ↦ gradient f (x + θ)) (P 0) :=
    (integrable_of_isTranslationFamily_iff hP).mp hθ.2.1
  rw [dist_eq_norm, hθ'.2.2, hθ.2.2,
    integral_of_isTranslationFamily hP (gradient f) θ',
    integral_of_isTranslationFamily hP (gradient f) θ,
    ← integral_sub hint' hint]
  calc
    ‖∫ x, (gradient f (x + θ') - gradient f (x + θ)) ∂(P 0)‖
        ≤ ∫ x, ‖gradient f (x + θ') - gradient f (x + θ)‖ ∂(P 0) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), (L : ℝ) * dist θ' θ ∂(P 0) := by
        refine integral_mono (hint'.sub hint).norm (integrable_const _) fun x ↦ ?_
        simpa [dist_eq_norm] using hlip.dist_le_mul (x + θ') (x + θ)
    _ = (L : ℝ) * dist θ' θ := by simp

/-- If `gradient f` is `L`-Lipschitz and `P 0`-integrable, then
`HasParamLocalPartialDerivDomination` holds automatically for any translation family of probability
measures. -/
theorem hasParamLocalPartialDerivDomination_of_lipschitzWith_gradient {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith L (gradient f))
    (hint0 : Integrable (gradient f) (P 0)) :
    HasParamLocalPartialDerivDomination P f := by
  have := hSR.isProbabilityMeasure 0
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable one_ne_zero) y
  intro θ₀
  have := hSR.isProbabilityMeasure θ₀
  have hint_θ₀ : Integrable (gradient f) (P θ₀) := by
    rw [integrable_of_isTranslationFamily_iff hP]
    refine (Integrable.add hint0.norm (integrable_const ((L : ℝ) * ‖θ₀‖))).mono'
      (hlip.continuous.comp (continuous_add_const θ₀)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖gradient f (x + θ₀)‖ ≤ ‖gradient f x‖ + (L : ℝ) * ‖θ₀‖
    have hdist : ‖gradient f (x + θ₀) - gradient f x‖ ≤ (L : ℝ) * ‖θ₀‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (x + θ₀) x
    have htri := norm_add_le (gradient f x) (gradient f (x + θ₀) - gradient f x)
    rw [add_sub_cancel] at htri
    linarith
  refine ⟨1, zero_lt_one, fun r ↦ ⟨fun x ↦ ‖gradient f x‖ + (L : ℝ),
    hint_θ₀.norm.add (integrable_const _), fun x y hy ↦ ?_⟩⟩
  rw [DifferentiableAt.coordPartialDeriv_eq_gradient (hf_diff y) r]
  have hy_lt : dist y x < 1 := Metric.mem_ball.mp hy
  have hd0 : ‖gradient f y - gradient f x‖ ≤ (L : ℝ) * dist y x := by
    simpa [dist_eq_norm] using hlip.dist_le_mul y x
  have hdist : ‖gradient f y - gradient f x‖ ≤ (L : ℝ) * 1 :=
    hd0.trans (mul_le_mul_of_nonneg_left hy_lt.le L.coe_nonneg)
  have htri := norm_add_le (gradient f x) (gradient f y - gradient f x)
  rw [add_sub_cancel] at htri
  linarith [abs_coord_le_norm (gradient f y) r]

/-- Convenience specialization: if `gradient f` is `L`-Lipschitz and `P 0`-integrable, then
`gradient (stochasticRelaxation P f)` is `L`-Lipschitz without a separate domination assumption. -/
theorem lipschitzWith_gradient_stochasticRelaxation_of_integrable_origin {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith L (gradient f))
    (hint0 : Integrable (gradient f) (P 0)) :
    LipschitzWith L (gradient (stochasticRelaxation P f)) :=
  lipschitzWith_gradient_stochasticRelaxation hSR hP hf
    (hasParamLocalPartialDerivDomination_of_lipschitzWith_gradient hSR hP hf hlip hint0) hlip

/-- Uniform continuity of `gradient f` transfers to `gradient (stochasticRelaxation P f)` under
parameter-local coordinate-derivative domination. -/
theorem uniformContinuous_gradient_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSR : IsStochasticRelaxation P f) (hP : IsTranslationFamily P)
    (hf : ContDiff ℝ 1 f) (hdom : HasParamLocalPartialDerivDomination P f)
    (hunif : UniformContinuous (gradient f)) :
    UniformContinuous (gradient (stochasticRelaxation P f)) := by
  have := hSR.isProbabilityMeasure 0
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {θ' θ} hdist ↦ ?_⟩
  have hθ' := gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom θ'
  have hθ := gradient_stochasticRelaxation_eq_integral_gradient hSR hP hf hdom θ
  have hint' : Integrable (fun x ↦ gradient f (x + θ')) (P 0) :=
    (integrable_of_isTranslationFamily_iff hP).mp hθ'.2.1
  have hint : Integrable (fun x ↦ gradient f (x + θ)) (P 0) :=
    (integrable_of_isTranslationFamily_iff hP).mp hθ.2.1
  rw [dist_eq_norm, hθ'.2.2, hθ.2.2,
    integral_of_isTranslationFamily hP (gradient f) θ',
    integral_of_isTranslationFamily hP (gradient f) θ,
    ← integral_sub hint' hint]
  have hle : ‖∫ x, (gradient f (x + θ') - gradient f (x + θ)) ∂(P 0)‖ ≤ ε / 2 := by
    calc
      ‖∫ x, (gradient f (x + θ') - gradient f (x + θ)) ∂(P 0)‖
          ≤ ∫ x, ‖gradient f (x + θ') - gradient f (x + θ)‖ ∂(P 0) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), ε / 2 ∂(P 0) := by
          refine integral_mono (hint'.sub hint).norm (integrable_const _) fun x ↦ ?_
          have hx : dist (x + θ') (x + θ) < δ := by simpa [dist_eq_norm] using hdist
          rw [← dist_eq_norm]
          exact (hδ_unif hx).le
      _ = ε / 2 := by simp
  linarith

/-- Non-vacuity witness on the benchmark carrier: for every dimension `n`, amplitude/frequency
vectors `a, ξ : Fin n → ℝ`, and scale `σ : ℝ`, the isotropic Gaussian translation family and the
Rastrigin objective satisfy `HasParamLocalPartialDerivDomination`. -/
theorem hasParamLocalPartialDerivDomination_isotropicGaussian_rastrigin {n : ℕ}
    (a ξ : Fin n → ℝ) (σ : ℝ) :
    HasParamLocalPartialDerivDomination (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) := by
  intro θ₀
  have := isGaussian_isotropicGaussian θ₀ σ
  refine ⟨1, zero_lt_one, fun r ↦ ⟨fun x ↦ 2 * ‖x‖ + (2 + |a r * ξ r|), ?_, fun x y hy ↦ ?_⟩⟩
  · exact (((IsGaussian.memLp_two_id (μ := isotropicGaussian θ₀ σ)).integrable
      one_le_two).norm.const_mul 2).add (integrable_const _)
  · have hfun : (fun s : ℝ ↦ rastrigin a ξ (y + s • EuclideanSpace.single r (1 : ℝ))) =
        fun s : ℝ ↦ ((y r + s) ^ 2 - a r * Real.cos (ξ r * (y r + s))) +
          ((Finset.univ.erase r).sum (fun j ↦ (y j) ^ 2) -
            (Finset.univ.erase r).sum (fun j ↦ a j * Real.cos (ξ j * y j))) := by
      ext s
      rw [rastrigin_def, EuclideanSpace.norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ (fun j ↦ a j * _) (Finset.mem_univ r)]
      have hs1 : (Finset.univ.erase r).sum
          (fun j ↦ ‖(y + s • EuclideanSpace.single r (1 : ℝ)) j‖ ^ 2) =
          (Finset.univ.erase r).sum (fun j ↦ (y j) ^ 2) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [Finset.ne_of_mem_erase hj, Real.norm_eq_abs, sq_abs]
      have hs2 : (Finset.univ.erase r).sum
          (fun j ↦ a j * Real.cos (ξ j * (y + s • EuclideanSpace.single r (1 : ℝ)) j)) =
          (Finset.univ.erase r).sum (fun j ↦ a j * Real.cos (ξ j * y j)) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hs1, hs2]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hpow : HasDerivAt (fun s : ℝ ↦ (y r + s) ^ 2) (2 * (y r + 0) ^ (2 - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (y r)).fun_pow 2
    have hlin : HasDerivAt (fun s : ℝ ↦ ξ r * (y r + s)) (ξ r * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (y r)).const_mul (ξ r)
    have hcos : HasDerivAt (fun s : ℝ ↦ a r * Real.cos (ξ r * (y r + s)))
        (a r * (-Real.sin (ξ r * (y r + 0)) * (ξ r * 1))) 0 :=
      hlin.cos.const_mul (a r)
    have hderiv : HasDerivAt (fun s : ℝ ↦ rastrigin a ξ (y + s • EuclideanSpace.single r 1))
        (2 * y r + a r * ξ r * Real.sin (ξ r * y r)) 0 := by
      rw [hfun]
      convert (hpow.sub hcos).add_const _ using 1
      simp only [add_zero]
      ring
    rw [HasCoordPartialDerivAt.coordPartialDeriv (hasCoordPartialDerivAt_iff_hasDerivAt.mpr hderiv)]
    have hlt : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le x (y - x); rw [add_sub_cancel] at htri
    have hyr := abs_coord_le_norm y r
    have hsin : |a r * ξ r * Real.sin (ξ r * y r)| ≤ |a r * ξ r| :=
      (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have habs2 : |2 * y r| = 2 * |y r| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith [abs_add_le (2 * y r) (a r * ξ r * Real.sin (ξ r * y r))]

/-! #### Discrepancy Counterexample for Origin-Only Domination -/

private noncomputable def counterWeight (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))
private noncomputable def counterPoint (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (10 * ((k : ℝ) + 1))
private noncomputable def counterBaseMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum fun k : ℕ ↦ counterWeight k • Measure.dirac (counterPoint k)
private noncomputable def counterStep (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ (k + 1)
private noncomputable def counterCenter (k : ℕ) : ℝ := 10 * ((k : ℝ) + 1) + 2 + counterStep k

private noncomputable def counterBump (k : ℕ) : ContDiffBump (counterCenter k) where
  rIn := (1 / 8 : ℝ) * counterStep k
  rOut := (1 / 4 : ℝ) * counterStep k
  rIn_pos := by unfold counterStep; positivity
  rIn_lt_rOut := by linarith [show 0 < counterStep k by unfold counterStep; positivity]

private noncomputable def counterRealObj (t : ℝ) : ℝ := ∑' k : ℕ, counterBump k t
private noncomputable def counterObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := counterRealObj (x 0)

private theorem counterBump_support_bounds {k : ℕ} {t : ℝ} (ht : counterBump k t ≠ 0) :
    10 * ((k : ℝ) + 1) + 2 < t ∧ t < 10 * ((k : ℝ) + 1) + 3 := by
  have hmem : t ∈ Function.support (counterBump k) := ht
  rw [(counterBump k).support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have habs := abs_lt.mp hmem
  have hstep_pos : 0 < counterStep k := by unfold counterStep; positivity
  have hstep_le : counterStep k ≤ 1 / 4 := by
    unfold counterStep
    simpa using pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le k))
  change -((1 / 4 : ℝ) * counterStep k) < t - counterCenter k ∧
    t - counterCenter k < (1 / 4 : ℝ) * counterStep k at habs
  rw [counterCenter] at habs; constructor <;> linarith

private theorem counterBump_unique_on_unit_ball {t₀ t₁ t₂ : ℝ} {k₁ k₂ : ℕ}
    (ht₁ : t₁ ∈ Metric.ball t₀ 1) (ht₂ : t₂ ∈ Metric.ball t₀ 1)
    (hk₁ : counterBump k₁ t₁ ≠ 0) (hk₂ : counterBump k₂ t₂ ≠ 0) :
    k₁ = k₂ := by
  by_contra hne
  have hb₁ := counterBump_support_bounds hk₁; have hb₂ := counterBump_support_bounds hk₂
  have hd₁ := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht₁ : |t₁ - t₀| < 1)
  have hd₂ := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht₂ : |t₂ - t₀| < 1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private theorem contDiff_counterRealObj_and_bounds :
    ContDiff ℝ ∞ counterRealObj ∧ ∀ t : ℝ, 0 ≤ counterRealObj t ∧ counterRealObj t ≤ 1 := by
  have hlocal : ∀ t₀ : ℝ, (∃ k₀ : ℕ, ∀ t ∈ Metric.ball t₀ 1, counterRealObj t = counterBump k₀ t) ∨
      (∀ t ∈ Metric.ball t₀ 1, counterRealObj t = 0) := fun t₀ ↦ by
    by_cases hex : ∃ k₀ : ℕ, ∃ t₁ ∈ Metric.ball t₀ 1, counterBump k₀ t₁ ≠ 0
    · obtain ⟨k₀, t₁, ht₁, hk₀⟩ := hex
      refine Or.inl ⟨k₀, fun t ht ↦ tsum_eq_single k₀ fun k hk ↦ ?_⟩
      by_contra hne; exact hk (counterBump_unique_on_unit_ball ht ht₁ hne hk₀)
    · push Not at hex; exact Or.inr fun t ht ↦ by simp [counterRealObj, hex _ t ht]
  refine ⟨contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · rcases hlocal t₀ with ⟨k₀, hk₀⟩ | hzero
    · exact ((counterBump k₀).contDiffAt (n := (⊤ : ℕ∞))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) hk₀)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) hzero)
  · rcases hlocal t₀ with ⟨k₀, hk₀⟩ | hzero
    · rw [hk₀ t₀ (Metric.mem_ball_self zero_lt_one)]
      exact ⟨(counterBump k₀).nonneg, (counterBump k₀).le_one⟩
    · rw [hzero t₀ (Metric.mem_ball_self zero_lt_one)]; exact ⟨le_rfl, zero_le_one⟩

private theorem isProbabilityMeasure_counterBaseMeasure :
    IsProbabilityMeasure counterBaseMeasure := by
  refine ⟨?_⟩
  rw [counterBaseMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ) using 1
    · ext k; ring
    · norm_num
  change ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable, hgeom.tsum_eq,
    ENNReal.ofReal_one]

/-- One-dimensional smooth bounded-objective witness: there exist a discrete translation family `P`
of probability measures on `EuclideanSpace ℝ (Fin 1)` and a smooth (`C^∞`) bounded objective `f`
satisfying `IsStochasticRelaxation P f`, `IsTranslationFamily P`, and
`HasLocalPartialDerivDomination (P 0) f 1`, for which `stochasticRelaxation P f` is not
differentiable at `EuclideanSpace.single 0 2`. -/
theorem exists_originDomination_not_differentiableAt_stochasticRelaxation :
    ∃ (P : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsStochasticRelaxation P f ∧
      IsTranslationFamily P ∧
      ContDiff ℝ ∞ f ∧
      ContDiff ℝ 1 f ∧
      (∃ ε > 0, HasLocalPartialDerivDomination (P 0) f ε) ∧
      ∃ θ : EuclideanSpace ℝ (Fin 1), ¬ DifferentiableAt ℝ (stochasticRelaxation P f) θ := by
  let P : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) :=
    translatedMeasure counterBaseMeasure
  have := isProbabilityMeasure_counterBaseMeasure
  obtain ⟨hf_real_smooth, hf_real_bounds⟩ := contDiff_counterRealObj_and_bounds
  have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_smooth : ContDiff ℝ ∞ counterObj := hf_real_smooth.comp hproj
  have hf_c1 : ContDiff ℝ 1 counterObj := hf_smooth.of_le (by simp)
  have hSR : IsStochasticRelaxation P counterObj := by
    rw [isStochasticRelaxation_iff]
    refine ⟨fun θ ↦ inferInstance, fun θ ↦ ?_⟩
    refine Integrable.of_bound hf_smooth.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, counterObj, abs_of_nonneg (hf_real_bounds (x 0)).1]
    exact (hf_real_bounds (x 0)).2
  have hP : IsTranslationFamily P := isTranslationFamily_translatedMeasure counterBaseMeasure
  have hc_ne_top : ∀ k : ℕ, counterWeight k ≠ ⊤ := fun k ↦ ENNReal.ofReal_ne_top
  have hreal_zero : ∀ (m : ℕ) (t : ℝ), 10 * ((m : ℝ) + 1) - 1 < t →
      t ≤ 10 * ((m : ℝ) + 1) + 2 → counterRealObj t = 0 := by
    intro m t hlo hhi
    have hterm0 : ∀ j : ℕ, counterBump j t = 0 := fun j ↦ by
      by_contra hne
      have hb := counterBump_support_bounds hne
      rcases lt_or_ge j m with hlt | hge
      · have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
        linarith
    simp [counterRealObj, hterm0]
  have hvanish_ball : ∀ (m : ℕ), ∀ y ∈ Metric.ball (counterPoint m) 1, counterObj y = 0 := by
    intro m y hy
    have hnorm : ‖y - counterPoint m‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hdist : |y 0 - 10 * ((m : ℝ) + 1)| < 1 := by
      simpa [counterPoint] using (abs_coord_le_norm (y - counterPoint m) 0).trans_lt hnorm
    have habs := abs_lt.mp hdist
    exact hreal_zero m (y 0) (by linarith) (by linarith)
  have hdom : HasLocalPartialDerivDomination (P 0) counterObj 1 := by
    rw [show P 0 = counterBaseMeasure from translatedMeasure_zero counterBaseMeasure]
    intro r
    classical
    let b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      if ∃ m : ℕ, x = counterPoint m then 0
      else sSup ((fun y ↦ |coordPartialDeriv r counterObj y|) '' Metric.ball x 1)
    have hcont_part : Continuous fun y ↦ |coordPartialDeriv r counterObj y| :=
      continuous_abs.comp (continuous_coordPartialDeriv_of_contDiff hf_c1 r)
    refine ⟨b, integrable_sum_dirac hc_ne_top (by simp [b]), fun x y hy ↦ ?_⟩
    dsimp only [b]; split_ifs with hx
    · rcases hx with ⟨m, rfl⟩
      have hd : HasDerivAt (fun s : ℝ ↦ counterObj (y + s • EuclideanSpace.single r 1)) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        have hc : Continuous fun s : ℝ ↦ y + s • EuclideanSpace.single r 1 := by fun_prop
        have hnhds : ∀ᶠ s : ℝ in 𝓝 0,
            y + s • EuclideanSpace.single r 1 ∈ Metric.ball (counterPoint m) 1 :=
          hc.continuousAt.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hy)
        exact Filter.eventually_of_mem hnhds fun s hs ↦ hvanish_ball m _ hs
      rw [HasCoordPartialDerivAt.coordPartialDeriv (hasCoordPartialDerivAt_iff_hasDerivAt.mpr hd),
        abs_zero]
    · exact le_csSup (((isCompact_closedBall x 1).bddAbove_image hcont_part.continuousOn).mono
        (Set.image_mono Metric.ball_subset_closedBall)) ⟨y, hy, rfl⟩
  let θ₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hnot_diff : ¬ DifferentiableAt ℝ (stochasticRelaxation P counterObj) θ₂ := by
    intro hdiff
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hslope := hasLineDerivAt_iff_tendsto_slope_zero.mp
      (hdiff.lineDifferentiableAt (v := e₀)).hasLineDerivAt
    have hstep_pos : ∀ m : ℕ, 0 < counterStep m := fun m ↦ by unfold counterStep; positivity
    have hseq := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within counterStep
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun m ↦ (hstep_pos m).ne'))
    have hE_θ₂ : stochasticRelaxation P counterObj θ₂ = 0 := by
      rw [stochasticRelaxation_of_isTranslationFamily hP counterObj θ₂,
        show P 0 = counterBaseMeasure from translatedMeasure_zero counterBaseMeasure]
      unfold counterBaseMeasure; rw [integral_sum_dirac hc_ne_top]
      have hval : ∀ k : ℕ, counterObj (counterPoint k + θ₂) = 0 := fun k ↦ by
        have hcoord : (counterPoint k + θ₂) 0 = 10 * ((k : ℝ) + 1) + 2 := by
          simp [counterPoint, θ₂]
        exact hreal_zero k _ (by linarith) (by linarith)
      simp [hval]
    have hE_shift_ge : ∀ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤
        stochasticRelaxation P counterObj (θ₂ + counterStep m • e₀) := by
      intro m
      rw [stochasticRelaxation_of_isTranslationFamily hP counterObj (θ₂ + counterStep m • e₀),
        show P 0 = counterBaseMeasure from translatedMeasure_zero counterBaseMeasure]
      unfold counterBaseMeasure
      rw [integral_sum_dirac hc_ne_top]
      have hgeom_sum : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
        simpa [pow_succ'] using
          (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
            (1 / 2 : ℝ)
      have hsumm : Summable fun k : ℕ ↦
          (counterWeight k).toReal • counterObj (counterPoint k + (θ₂ + counterStep m • e₀)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
          (hf_real_bounds _).1) (fun k ↦ ?_) hgeom_sum
        have hto : (counterWeight k).toReal = (1 / 2 : ℝ) ^ (k + 1) :=
          ENNReal.toReal_ofReal (by positivity)
        rw [hto, smul_eq_mul]
        exact mul_le_of_le_one_right (by positivity) (hf_real_bounds _).2
      have hterm_le := Summable.le_tsum hsumm m fun k _ ↦
        mul_nonneg ENNReal.toReal_nonneg (hf_real_bounds _).1
      have hto_m : (counterWeight m).toReal = (1 / 2 : ℝ) ^ (m + 1) :=
        ENNReal.toReal_ofReal (by positivity)
      have hcoord_m : (counterPoint m + (θ₂ + counterStep m • e₀)) 0 = counterCenter m := by
        simp [counterPoint, θ₂, e₀, counterCenter]; ring
      have hobj_eq_one : counterObj (counterPoint m + (θ₂ + counterStep m • e₀)) = 1 := by
        change ∑' j : ℕ, counterBump j ((counterPoint m + (θ₂ + counterStep m • e₀)) 0) = 1
        rw [hcoord_m, tsum_eq_single m fun j hj ↦ by
          by_contra hne
          exact hj (counterBump_unique_on_unit_ball (Metric.mem_ball_self zero_lt_one)
            (Metric.mem_ball_self zero_lt_one) hne
            ((counterBump m).pos_of_mem_ball (Metric.mem_ball_self (counterBump m).rOut_pos)).ne')]
        exact (counterBump m).one_of_mem_closedBall
          (Metric.mem_closedBall_self (counterBump m).rIn_pos.le)
      simpa [hto_m, hobj_eq_one] using hterm_le
    have hquot_ge : ∀ m : ℕ, (2 : ℝ) ^ (m + 1) ≤
        (counterStep m)⁻¹ •
          (stochasticRelaxation P counterObj (θ₂ + counterStep m • e₀) -
            stochasticRelaxation P counterObj θ₂) := by
      intro m
      rw [hE_θ₂, sub_zero, smul_eq_mul]
      have hcalc : (counterStep m)⁻¹ * (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by
        unfold counterStep; rw [← inv_pow]; norm_num; rw [← mul_pow]; norm_num
      exact hcalc ▸ mul_le_mul_of_nonneg_left (hE_shift_ge m) (inv_nonneg.mpr (hstep_pos m).le)
    let L : ℝ := lineDeriv ℝ (stochasticRelaxation P counterObj) θ₂ e₀
    have hev_lt : ∀ᶠ m : ℕ in atTop,
        (counterStep m)⁻¹ •
          (stochasticRelaxation P counterObj (θ₂ + counterStep m • e₀) -
            stochasticRelaxation P counterObj θ₂) < L + 1 :=
      hseq.eventually (Iio_mem_nhds (by linarith))
    have hev_gt : ∀ᶠ m : ℕ in atTop, L + 1 < (2 : ℝ) ^ (m + 1) :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_add_atTop_nat 1)).eventually_gt_atTop (L + 1)
    obtain ⟨m, hm_lt, hm_gt⟩ := (hev_lt.and hev_gt).exists
    linarith [hquot_ge m]
  exact ⟨P, counterObj, hSR, hP, hf_smooth, hf_c1, ⟨1, zero_lt_one, hdom⟩, θ₂, hnot_diff⟩

end TranslationDifferentiability

/-! ### Pullback Differentiability via Dominated Measure Densities -/

section PullbackDensityDifferentiability

variable {Ω Θ : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Pullback partial differentiability via dominated densities: if `P (γ t)` admits density
`k (γ t)` with respect to `μ` on an open set `U` and `x ↦ f x * dk r t x` is uniformly dominated by
a `μ`-integrable function `g x`, then `x ↦ f x * dk r t x` is `μ`-integrable (without any separate
measurability hypothesis on `f` or `dk`) and `t ↦ stochasticRelaxation P f (γ t)` has `r`-th
coordinate partial derivative `∫ x, f x * dk r t x ∂μ` on `U`. -/
theorem hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density
    {P : Θ → Measure Ω} {f : Ω → ℝ} (hSR : IsStochasticRelaxation P f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : EuclideanSpace ℝ (Fin n) → Θ} {μ : Measure Ω} {k : Θ → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ t ∈ U, HasMeasureDensity (P (γ t)) μ (k (γ t)))
    (hdk : ∀ t ∈ U, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k (γ s) x) (dk r t x) t)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ t ∈ U, ∀ x : Ω, |f x * dk r t x| ≤ g x)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ U) (r : Fin n) :
    Integrable (fun x ↦ f x * dk r t x) μ ∧
      HasCoordPartialDerivAt r (fun s ↦ stochasticRelaxation P f (γ s))
        (∫ x, f x * dk r t x ∂μ) t := by
  obtain ⟨g, hg_int, hg_le⟩ := hdom r
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU t ht
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
  have hin_U : ∀ u ∈ Metric.ball (0 : ℝ) δ, t + u • e ∈ U := by
    intro u hu
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      PiLp.norm_single, norm_one, mul_one]
    simpa [Metric.mem_ball, Real.dist_eq] using hu
  let F : ℝ → Ω → ℝ := fun u x ↦ f x * k (γ (t + u • e)) x
  let F' : ℝ → Ω → ℝ := fun u x ↦ f x * dk r (t + u • e) x
  have hF_int_ball : ∀ u ∈ Metric.ball (0 : ℝ) δ, Integrable (F u) μ := fun u hu ↦
    (hk (t + u • e) (hin_U u hu)).integrable_mul (hSR.integrable (γ (t + u • e)))
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    let step : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let dq : ℕ → Ω → ℝ := fun m x ↦
      if step m < δ then (step m)⁻¹ * (F (step m) x - F 0 x) else 0
    have hdq_meas : ∀ m : ℕ, AEStronglyMeasurable (dq m) μ := fun m ↦ by
      by_cases hm : step m < δ
      · have hpos : 0 < step m := by unfold step; positivity
        have hu_mem : step m ∈ Metric.ball (0 : ℝ) δ := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using hm
        refine (((hF_int_ball (step m) hu_mem).sub
          (hF_int_ball 0 (Metric.mem_ball_self hδ))).const_mul (step m)⁻¹).aestronglyMeasurable
          |>.congr (ae_of_all μ fun x ↦ by simp [dq, hm])
      · exact aestronglyMeasurable_zero.congr (ae_of_all μ fun x ↦ by simp [dq, hm])
    have hstep_tendsto : Tendsto step atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hstep_nhdsNE : Tendsto step atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within step hstep_tendsto
        (Filter.Eventually.of_forall fun m ↦ (show 0 < step m by unfold step; positivity).ne')
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas (ae_of_all μ fun x ↦ ?_)
    have hd0 : HasDerivAt (fun u : ℝ ↦ F u x) (F' 0 x) 0 := by
      simpa [F, F'] using
        (hasCoordPartialDerivAt_iff_hasDerivAt.mp (hdk t ht x r)).const_mul (f x)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd0).comp hstep_nhdsNE).congr' ?_
    refine (hstep_tendsto.eventually (Iio_mem_nhds hδ)).mono fun m hm ↦ ?_
    change (step m)⁻¹ • (F (0 + step m) x - F 0 x) = dq m x
    simp [dq, hm, smul_eq_mul]
  have hdom_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball (0 : ℝ) δ) (bound := g) (Metric.ball_mem_nhds 0 hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun u hu ↦
      (hF_int_ball u hu).aestronglyMeasurable)
    (hF_int_ball 0 (Metric.mem_ball_self hδ)) hF'_meas
    (ae_of_all μ fun x u hu ↦ by rw [Real.norm_eq_abs]; exact hg_le (t + u • e) (hin_U u hu) x)
    hg_int (ae_of_all μ fun x u hu ↦ hasDerivAt_shift (G := fun s ↦ F s x) (by
      simpa [F, F', e, add_assoc, add_smul] using
        (hasCoordPartialDerivAt_iff_hasDerivAt.mp
          (hdk (t + u • e) (hin_U u hu) x r)).const_mul (f x)))
  rw [show F' 0 = fun x ↦ f x * dk r t x by ext x; simp [F']] at hdom_deriv
  exact ⟨hdom_deriv.1, hasCoordPartialDerivAt_iff_hasDerivAt.mpr
    (hdom_deriv.2.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds (0 : ℝ) hδ) fun u hu ↦
        (hk (t + u • e) (hin_U u hu)).stochasticRelaxation_eq_integral_mul f))⟩

/-- Coordinate-derivative formula for `t ↦ stochasticRelaxation P f (γ t)` on `U` under dominated
density partial derivatives. -/
theorem coordPartialDeriv_stochasticRelaxation_comp_of_density
    {P : Θ → Measure Ω} {f : Ω → ℝ} (hSR : IsStochasticRelaxation P f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : EuclideanSpace ℝ (Fin n) → Θ} {μ : Measure Ω} {k : Θ → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ t ∈ U, HasMeasureDensity (P (γ t)) μ (k (γ t)))
    (hdk : ∀ t ∈ U, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k (γ s) x) (dk r t x) t)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ t ∈ U, ∀ x : Ω, |f x * dk r t x| ≤ g x)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ U) (r : Fin n) :
    coordPartialDeriv r (fun s ↦ stochasticRelaxation P f (γ s)) t =
      ∫ x, f x * dk r t x ∂μ := by
  exact HasCoordPartialDerivAt.coordPartialDeriv
    (hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density hSR hU hk hdk hdom ht r).2

/-- Continuous differentiability and gradient interchange for pullback relaxations: if in addition
`t ↦ dk r t x` is continuous on `U` for every `r` and `x`, then
`t ↦ stochasticRelaxation P f (γ t)` is `C¹` on `U`, `s ↦ k (γ s) x` is `C¹` on `U` for every `x`,
and at every `t ∈ U` the gradient of the pullback relaxation equals the Bochner integral
`∫ x, f x • gradient (fun s ↦ k (γ s) x) t ∂μ`. -/
theorem contDiffOn_stochasticRelaxation_comp_of_density
    {P : Θ → Measure Ω} {f : Ω → ℝ} (hSR : IsStochasticRelaxation P f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : EuclideanSpace ℝ (Fin n) → Θ} {μ : Measure Ω} {k : Θ → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ t ∈ U, HasMeasureDensity (P (γ t)) μ (k (γ t)))
    (hdk : ∀ t ∈ U, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k (γ s) x) (dk r t x) t)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ t ∈ U, ∀ x : Ω, |f x * dk r t x| ≤ g x)
    (hcont : ∀ r : Fin n, ∀ x : Ω, ContinuousOn (fun t ↦ dk r t x) U) :
    ContDiffOn ℝ 1 (fun s ↦ stochasticRelaxation P f (γ s)) U ∧
      (∀ x : Ω, ContDiffOn ℝ 1 (fun s ↦ k (γ s) x) U) ∧
      (∀ t ∈ U, ∀ r : Fin n,
        (gradient (fun s ↦ stochasticRelaxation P f (γ s)) t) r = ∫ x, f x * dk r t x ∂μ) ∧
      (∀ t ∈ U, Integrable (fun x ↦ f x • gradient (fun s ↦ k (γ s) x) t) μ ∧
        gradient (fun s ↦ stochasticRelaxation P f (γ s)) t =
          ∫ x, f x • gradient (fun s ↦ k (γ s) x) t ∂μ) := by
  have hk_c1 : ∀ x : Ω, ContDiffOn ℝ 1 (fun s ↦ k (γ s) x) U ∧
      ∀ t ∈ U, ∀ r : Fin n, (gradient (fun s ↦ k (γ s) x) t) r = dk r t x :=
    fun x ↦ contDiffOn_one_of_continuousOn_coordPartialDeriv hU
      (fun t ht r ↦ hdk t ht x r) (fun r ↦ hcont r x)
  have hpart_all := fun (t : EuclideanSpace ℝ (Fin n)) (ht : t ∈ U) r ↦
    hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density hSR hU hk hdk hdom ht r
  let dInt : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun r t ↦ ∫ x, f x * dk r t x ∂μ
  have hcont_rel : ∀ r : Fin n, ContinuousOn (dInt r) U := by
    intro r
    obtain ⟨g, hg_int, hg_le⟩ := hdom r
    refine MeasureTheory.continuousOn_of_dominated
      (F := fun t x ↦ f x * dk r t x) (bound := g) ?_ ?_ hg_int ?_
    · exact fun t ht ↦ (hpart_all t ht r).1.aestronglyMeasurable
    · exact fun t ht ↦ ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_le t ht x
    · exact ae_of_all μ fun x ↦ continuousOn_const.mul (hcont r x)
  obtain ⟨hc1_rel, hcoord_rel⟩ :=
    contDiffOn_one_of_continuousOn_coordPartialDeriv hU (fun t ht r ↦ (hpart_all t ht r).2)
      hcont_rel
  refine ⟨hc1_rel, fun x ↦ (hk_c1 x).1, hcoord_rel, fun t ht ↦ ?_⟩
  have hvec_eq : (fun x : Ω ↦ f x • gradient (fun s ↦ k (γ s) x) t) =
      fun x : Ω ↦ ∑ r : Fin n, (f x * dk r t x) • EuclideanSpace.single r (1 : ℝ) := by
    ext x r
    simp [Finset.sum_apply, Pi.single_apply, (hk_c1 x).2 t ht r]
  have hint_vec : Integrable (fun x ↦ f x • gradient (fun s ↦ k (γ s) x) t) μ := by
    rw [hvec_eq]
    exact integrable_finsetSum Finset.univ fun r _ ↦
      (hpart_all t ht r).1.smul_const (EuclideanSpace.single r (1 : ℝ))
  refine ⟨hint_vec, ?_⟩
  ext r
  rw [hcoord_rel t ht r]
  have hproj_int := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) r) hint_vec
  simpa [(hk_c1 _).2 t ht r] using hproj_int

private theorem continuousOn_of_pointwise_lip {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hlip : ∀ t' ∈ U, ∀ t ∈ U, |φ t' - φ t| ≤ L * ‖t' - t‖) :
    ContinuousOn φ U := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / (|L| + 1), div_pos hε (by positivity), fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc
    |φ t' - φ t| ≤ L * ‖t' - t‖ := hlip t' ht' t ht
    _ ≤ (|L| + 1) * ‖t' - t‖ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (norm_nonneg _)
    _ < (|L| + 1) * (ε / (|L| + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Explicit norm Lipschitz estimate on pullback relaxation gradients: if the density partial
derivatives satisfy `|dk r t' x - dk r t x| ≤ L r x * ‖t' - t‖` on `U` with `x ↦ f x * L r x`
`μ`-integrable, then for all `t', t ∈ U`,
`‖gradient (stochasticRelaxation P f ∘ γ) t' - gradient (stochasticRelaxation P f ∘ γ) t‖` is
bounded by `(∑ r, ∫ x, |f x| * L r x ∂μ) * ‖t' - t‖`. -/
theorem norm_gradient_stochasticRelaxation_comp_sub_le_of_density
    {P : Θ → Measure Ω} {f : Ω → ℝ} (hSR : IsStochasticRelaxation P f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : EuclideanSpace ℝ (Fin n) → Θ} {μ : Measure Ω} {k : Θ → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ} {L : Fin n → Ω → ℝ}
    (hk : ∀ t ∈ U, HasMeasureDensity (P (γ t)) μ (k (γ t)))
    (hdk : ∀ t ∈ U, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k (γ s) x) (dk r t x) t)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ t ∈ U, ∀ x : Ω, |f x * dk r t x| ≤ g x)
    (hL_int : ∀ r : Fin n, Integrable (fun x ↦ f x * L r x) μ)
    (hL_lip : ∀ r : Fin n, ∀ x : Ω, ∀ t' ∈ U, ∀ t ∈ U, |dk r t' x - dk r t x| ≤ L r x * ‖t' - t‖)
    {t' t : EuclideanSpace ℝ (Fin n)} (ht' : t' ∈ U) (ht : t ∈ U) :
    ‖gradient (fun s ↦ stochasticRelaxation P f (γ s)) t' -
        gradient (fun s ↦ stochasticRelaxation P f (γ s)) t‖ ≤
      (∑ r : Fin n, ∫ x, |f x| * L r x ∂μ) * ‖t' - t‖ := by
  rcases eq_or_ne t' t with rfl | hne
  · simp
  · have hpos : 0 < ‖t' - t‖ := norm_sub_pos_iff.mpr hne
    have hL_nonneg : ∀ r : Fin n, ∀ x : Ω, 0 ≤ L r x := fun r x ↦
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hL_lip r x t' ht' t ht)) hpos
    have hL_abs_int : ∀ r : Fin n, Integrable (fun x ↦ |f x| * L r x) μ := by
      intro r
      have heq : (fun x ↦ |f x| * L r x) = fun x ↦ ‖f x * L r x‖ := by
        ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_nonneg r x)]
      exact heq ▸ (hL_int r).norm
    have hc1 := contDiffOn_stochasticRelaxation_comp_of_density hSR hU hk hdk hdom
      fun r x ↦ continuousOn_of_pointwise_lip (hL_lip r x)
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      gradient fun s ↦ stochasticRelaxation P f (γ s)
    calc
      ‖G t' - G t‖ ≤ ∑ r : Fin n, |(G t' - G t) r| := norm_vec_le_sum_abs (G t' - G t)
      _ ≤ ∑ r : Fin n, (∫ x, |f x| * L r x ∂μ) * ‖t' - t‖ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hint' :=
            (hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density hSR hU hk hdk hdom ht' r).1
          have hint :=
            (hasCoordPartialDerivAt_stochasticRelaxation_comp_of_density hSR hU hk hdk hdom ht r).1
          change |(G t') r - (G t) r| ≤ _
          rw [hc1.2.2.1 t' ht' r, hc1.2.2.1 t ht r, ← integral_sub hint' hint,
            ← integral_mul_const]
          refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
          refine integral_mono (hint'.sub hint).norm ((hL_abs_int r).mul_const ‖t' - t‖) fun x ↦ ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hL_lip r x t' ht' t ht) (abs_nonneg _)
      _ = (∑ r : Fin n, ∫ x, |f x| * L r x ∂μ) * ‖t' - t‖ := by rw [Finset.sum_mul]

/-- `LipschitzOnWith` bound for pullback relaxation gradients: under the assumptions of
`norm_gradient_stochasticRelaxation_comp_sub_le_of_density`, the gradient of
`s ↦ stochasticRelaxation P f (γ s)` is Lipschitz on `U` with constant
`Real.toNNReal (∑ r, ∫ x, |f x| * L r x ∂μ)`. -/
theorem lipschitzOnWith_gradient_stochasticRelaxation_comp_of_density
    {P : Θ → Measure Ω} {f : Ω → ℝ} (hSR : IsStochasticRelaxation P f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : EuclideanSpace ℝ (Fin n) → Θ} {μ : Measure Ω} {k : Θ → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ} {L : Fin n → Ω → ℝ}
    (hk : ∀ t ∈ U, HasMeasureDensity (P (γ t)) μ (k (γ t)))
    (hdk : ∀ t ∈ U, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k (γ s) x) (dk r t x) t)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ t ∈ U, ∀ x : Ω, |f x * dk r t x| ≤ g x)
    (hL_int : ∀ r : Fin n, Integrable (fun x ↦ f x * L r x) μ)
    (hL_lip : ∀ r : Fin n, ∀ x : Ω, ∀ t' ∈ U, ∀ t ∈ U,
      |dk r t' x - dk r t x| ≤ L r x * ‖t' - t‖) :
    LipschitzOnWith (Real.toNNReal (∑ r : Fin n, ∫ x, |f x| * L r x ∂μ))
      (gradient fun s ↦ stochasticRelaxation P f (γ s)) U := by
  refine LipschitzOnWith.of_dist_le_mul fun t' ht' t ht ↦ ?_
  have hbound := norm_gradient_stochasticRelaxation_comp_sub_le_of_density
    hSR hU hk hdk hdom hL_int hL_lip ht' ht
  rw [dist_eq_norm, dist_eq_norm]
  exact hbound.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

end PullbackDensityDifferentiability

/-! ### Log-Likelihood Score Gradient Identity on Open Parameter Domains -/

section ScoreIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private theorem ae_forall_nonneg_of_hasMeasureDensity_on_open
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → Measure Ω}
    {μ : Measure Ω} {k : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ θ ∈ Θ, HasMeasureDensity (P θ) μ (k θ))
    (hcont_k : ∀ x : Ω, ContinuousOn (fun s ↦ k s x) Θ) :
    ∀ᵐ x ∂μ, ∀ s ∈ Θ, 0 ≤ k s x := by
  obtain ⟨c_sub, hc_count, hc_dense⟩ :=
    (TopologicalSpace.isSeparable_univ_iff (α := ↥Θ)).mpr inferInstance
  let D : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' c_sub
  have hD_sub : D ⊆ Θ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hae_D : ∀ᵐ x ∂μ, ∀ d ∈ D, 0 ≤ k d x :=
    (eventually_countable_ball (hc_count.image Subtype.val)).mpr
      fun d hd ↦ (hk d (hD_sub hd)).ae_nonneg
  refine hae_D.mono fun x hx s hs ↦ ?_
  let g : ↥Θ → ℝ := fun y ↦ k y.1 x
  have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp (hcont_k x)
  have hclosed : IsClosed {y : ↥Θ | 0 ≤ g y} := isClosed_le continuous_const hg_cont
  have hc_in : c_sub ⊆ {y : ↥Θ | 0 ≤ g y} := fun y hy ↦ hx y.1 ⟨y, hy, rfl⟩
  exact (hclosed.closure_subset_iff.mpr hc_in) (hc_dense (Set.mem_univ ⟨s, hs⟩))

private theorem extend_to_univ_on_open
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hΘ : IsOpen Θ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ Θ) {P : EuclideanSpace ℝ (Fin n) → Measure Ω} {f : Ω → ℝ}
    (hSR : IsStochasticRelaxation (fun θ : ↥Θ ↦ P θ.1) f)
    {μ : Measure Ω} {k : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ θ ∈ Θ, HasMeasureDensity (P θ) μ (k θ))
    (hdk : ∀ θ ∈ Θ, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k s x) (dk r θ x) θ) :
    ∃ (P' : EuclideanSpace ℝ (Fin n) → Measure Ω) (k' : EuclideanSpace ℝ (Fin n) → Ω → ℝ),
      IsStochasticRelaxation P' f ∧
      (∀ θ ∈ Θ, HasMeasureDensity (P' θ) μ (k' θ)) ∧
      (∀ θ ∈ Θ, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k' s x) (dk r θ x) θ) ∧
      Set.EqOn (stochasticRelaxation P' f) (stochasticRelaxation P f) Θ ∧
      (∀ θ ∈ Θ, gradient (stochasticRelaxation P' f) θ = gradient (stochasticRelaxation P f) θ) ∧
      (∀ θ ∈ Θ, ∀ x : Ω, gradient (fun s ↦ k' s x) θ = gradient (fun s ↦ k s x) θ) := by
  classical
  let P' : EuclideanSpace ℝ (Fin n) → Measure Ω := fun s ↦ if s ∈ Θ then P s else P θ₀
  let k' : EuclideanSpace ℝ (Fin n) → Ω → ℝ := fun s ↦ if s ∈ Θ then k s else k θ₀
  have hSR' : IsStochasticRelaxation P' f := by
    rw [isStochasticRelaxation_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩ <;> dsimp [P'] <;> split_ifs with hs
    · exact hSR.isProbabilityMeasure ⟨s, hs⟩
    · exact hSR.isProbabilityMeasure ⟨θ₀, hθ₀⟩
    · exact hSR.integrable ⟨s, hs⟩
    · exact hSR.integrable ⟨θ₀, hθ₀⟩
  have hk' : ∀ θ ∈ Θ, HasMeasureDensity (P' θ) μ (k' θ) := fun θ hθ ↦ by
    simpa [P', k', hθ] using hk θ hθ
  have hdk' : ∀ θ ∈ Θ, ∀ x : Ω, ∀ r : Fin n,
      HasCoordPartialDerivAt r (fun s ↦ k' s x) (dk r θ x) θ := by
    intro θ hθ x r
    rw [hasCoordPartialDerivAt_iff_hasDerivAt]
    refine (hasCoordPartialDerivAt_iff_hasDerivAt.mp (hdk θ hθ x r)).congr_of_eventuallyEq ?_
    have hcont_line : Continuous fun u : ℝ ↦ θ + u • EuclideanSpace.single r 1 := by fun_prop
    have hnhds : ∀ᶠ u : ℝ in 𝓝 0, θ + u • EuclideanSpace.single r 1 ∈ Θ :=
      hcont_line.continuousAt.preimage_mem_nhds (by simpa using hΘ.mem_nhds hθ)
    exact Filter.eventually_of_mem hnhds fun u (hu : θ + u • EuclideanSpace.single r 1 ∈ Θ) ↦ by
      dsimp [k']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  have hrel_eqOn : Set.EqOn (stochasticRelaxation P' f) (stochasticRelaxation P f) Θ :=
    fun s hs ↦ by
      rw [stochasticRelaxation_def, stochasticRelaxation_def]
      dsimp [P']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  refine ⟨P', k', hSR', hk', hdk', hrel_eqOn, fun θ hθ ↦ ?_, fun θ hθ x ↦ ?_⟩
  · have hev : stochasticRelaxation P' f =ᶠ[𝓝 θ] stochasticRelaxation P f :=
      Filter.eventually_of_mem (hΘ.mem_nhds hθ) hrel_eqOn
    simp [gradient, Filter.EventuallyEq.fderiv_eq hev]
  · have hev : (fun s ↦ k' s x) =ᶠ[𝓝 θ] (fun s ↦ k s x) :=
      Filter.eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ by
        dsimp [k']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    simp [gradient, Filter.EventuallyEq.fderiv_eq hev]

/-- Log-likelihood score identity on an open subset `Θ ⊆ EuclideanSpace ℝ (Fin n)` under `C¹`
dominated densities: without assuming strict positivity `k θ x > 0`, `stochasticRelaxation P f` is
`C¹` on `Θ`, `x ↦ f x • gradient (fun s ↦ Real.log (k s x)) θ` is `P θ`-integrable for every
`θ ∈ Θ`, and
`gradient (stochasticRelaxation P f) θ = ∫ x, f x • gradient (fun s ↦ Real.log (k s x)) θ ∂(P θ)`.
-/
theorem gradient_stochasticRelaxation_eq_integral_score
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hΘ : IsOpen Θ)
    {P : EuclideanSpace ℝ (Fin n) → Measure Ω} {f : Ω → ℝ}
    (hSR : IsStochasticRelaxation (fun θ : ↥Θ ↦ P θ.1) f)
    {μ : Measure Ω} {k : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hk : ∀ θ ∈ Θ, HasMeasureDensity (P θ) μ (k θ))
    (hdk : ∀ θ ∈ Θ, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k s x) (dk r θ x) θ)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ θ ∈ Θ, ∀ x : Ω, |f x * dk r θ x| ≤ g x)
    (hcont : ∀ r : Fin n, ∀ x : Ω, ContinuousOn (fun θ ↦ dk r θ x) Θ) :
    ContDiffOn ℝ 1 (stochasticRelaxation P f) Θ ∧
      ∀ θ ∈ Θ,
        Integrable (fun x ↦ f x • gradient (fun s ↦ k s x) θ) μ ∧
        Integrable (fun x ↦ f x • gradient (fun s ↦ Real.log (k s x)) θ) (P θ) ∧
        gradient (stochasticRelaxation P f) θ =
          ∫ x, f x • gradient (fun s ↦ k s x) θ ∂μ ∧
        gradient (stochasticRelaxation P f) θ =
          ∫ x, f x • gradient (fun s ↦ Real.log (k s x)) θ ∂(P θ) := by
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · simp [contDiffOn_empty]
  · obtain ⟨P', k', hSR', hk', hdk', hrel_eqOn, hgrad_rel_eq, hgrad_k_eq⟩ :=
      extend_to_univ_on_open hΘ hθ₀ hSR hk hdk
    have hc1' := contDiffOn_stochasticRelaxation_comp_of_density hSR' hΘ
      (γ := id) hk' hdk' hdom hcont
    have hk_c1 : ∀ x : Ω, ContDiffOn ℝ 1 (fun s ↦ k s x) Θ := fun x ↦
      (contDiffOn_one_of_continuousOn_coordPartialDeriv hΘ
        (fun t ht r ↦ hdk t ht x r) (fun r ↦ hcont r x)).1
    have hae_nonneg : ∀ᵐ x ∂μ, ∀ s ∈ Θ, 0 ≤ k s x :=
      ae_forall_nonneg_of_hasMeasureDensity_on_open hk fun x ↦ (hk_c1 x).continuousOn
    refine ⟨hc1'.1.congr hrel_eqOn.symm, fun θ hθ ↦ ?_⟩
    obtain ⟨hint_k', hgrad_eq_k'⟩ := hc1'.2.2.2 θ hθ
    dsimp only [id_eq] at hint_k' hgrad_eq_k'
    have hint_k : Integrable (fun x ↦ f x • gradient (fun s ↦ k s x) θ) μ :=
      hint_k'.congr (ae_of_all μ fun x ↦ by dsimp; rw [hgrad_k_eq θ hθ x])
    have hgrad_eq_μ : gradient (stochasticRelaxation P f) θ =
        ∫ x, f x • gradient (fun s ↦ k s x) θ ∂μ := by
      rw [← hgrad_rel_eq θ hθ, hgrad_eq_k']
      exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp; rw [hgrad_k_eq θ hθ x])
    have hscore_ae : (fun x ↦ k θ x • (f x • gradient (fun s ↦ Real.log (k s x)) θ)) =ᵐ[μ]
        fun x ↦ f x • gradient (fun s ↦ k s x) θ := by
      refine hae_nonneg.mono fun x hx ↦ ?_
      dsimp only
      rcases eq_or_lt_of_le (hx θ hθ) with hk0 | hkpos
      · have hmin : IsLocalMin (fun s ↦ k s x) θ :=
          Filter.eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ by simpa [← hk0] using hx s hs
        have hgrad0 : gradient (fun s ↦ k s x) θ = 0 := by simp [gradient, hmin.fderiv_eq_zero]
        simp [← hk0, hgrad0]
      · have hdiff_k : DifferentiableAt ℝ (fun s ↦ k s x) θ :=
          ((hk_c1 x).differentiableOn one_ne_zero θ hθ).differentiableAt (hΘ.mem_nhds hθ)
        have hlog_fderiv : HasFDerivAt (fun s ↦ Real.log (k s x))
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
              ((k θ x)⁻¹ • gradient (fun s ↦ k s x) θ)) θ := by
          rw [map_smul]
          exact (hdiff_k.hasGradientAt.hasFDerivAt).log hkpos.ne'
        rw [← hasGradientAt_iff_hasFDerivAt] at hlog_fderiv
        rw [hlog_fderiv.gradient, smul_smul, smul_smul,
          show k θ x * f x * (k θ x)⁻¹ = f x by field_simp [hkpos.ne']]
    refine ⟨hint_k, (hk θ hθ).integrable_iff_smul.mpr (hint_k.congr hscore_ae.symm),
      hgrad_eq_μ, ?_⟩
    rw [hgrad_eq_μ, (hk θ hθ).integral_eq_integral_smul]
    exact integral_congr_ae hscore_ae.symm

/-- Full Lipschitz and log-likelihood score corollary on an open parameter set
`Θ ⊆ EuclideanSpace ℝ (Fin n)`: under the Lipschitz density regularity assumptions with `γ = id`,
`stochasticRelaxation P f` is `C¹` on `Θ`, its gradient is Lipschitz on `Θ` with constant
`∑ r, ∫ x, |f x| * L r x ∂μ`, and at every `θ ∈ Θ` its gradient equals both
`∫ x, f x • gradient (fun s ↦ k s x) θ ∂μ` and the score expectation
`∫ x, f x • gradient (fun s ↦ Real.log (k s x)) θ ∂(P θ)`. -/
theorem lipschitzOnWith_gradient_stochasticRelaxation_and_eq_integral_score
    {Θ : Set (EuclideanSpace ℝ (Fin n))} (hΘ : IsOpen Θ)
    {P : EuclideanSpace ℝ (Fin n) → Measure Ω} {f : Ω → ℝ}
    (hSR : IsStochasticRelaxation (fun θ : ↥Θ ↦ P θ.1) f)
    {μ : Measure Ω} {k : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    {dk : Fin n → EuclideanSpace ℝ (Fin n) → Ω → ℝ} {L : Fin n → Ω → ℝ}
    (hk : ∀ θ ∈ Θ, HasMeasureDensity (P θ) μ (k θ))
    (hdk : ∀ θ ∈ Θ, ∀ x : Ω, ∀ r : Fin n, HasCoordPartialDerivAt r (fun s ↦ k s x) (dk r θ x) θ)
    (hdom : ∀ r : Fin n, ∃ g : Ω → ℝ, Integrable g μ ∧ ∀ θ ∈ Θ, ∀ x : Ω, |f x * dk r θ x| ≤ g x)
    (hL_int : ∀ r : Fin n, Integrable (fun x ↦ f x * L r x) μ)
    (hL_lip : ∀ r : Fin n, ∀ x : Ω, ∀ θ' ∈ Θ, ∀ θ ∈ Θ,
      |dk r θ' x - dk r θ x| ≤ L r x * ‖θ' - θ‖) :
    ContDiffOn ℝ 1 (stochasticRelaxation P f) Θ ∧
      LipschitzOnWith (Real.toNNReal (∑ r : Fin n, ∫ x, |f x| * L r x ∂μ))
        (gradient (stochasticRelaxation P f)) Θ ∧
      ∀ θ ∈ Θ,
        Integrable (fun x ↦ f x • gradient (fun s ↦ k s x) θ) μ ∧
        Integrable (fun x ↦ f x • gradient (fun s ↦ Real.log (k s x)) θ) (P θ) ∧
        gradient (stochasticRelaxation P f) θ =
          ∫ x, f x • gradient (fun s ↦ k s x) θ ∂μ ∧
        gradient (stochasticRelaxation P f) θ =
          ∫ x, f x • gradient (fun s ↦ Real.log (k s x)) θ ∂(P θ) := by
  have hcont : ∀ r : Fin n, ∀ x : Ω, ContinuousOn (fun θ ↦ dk r θ x) Θ :=
    fun r x ↦ continuousOn_of_pointwise_lip (hL_lip r x)
  obtain ⟨hc1, hscore⟩ :=
    gradient_stochasticRelaxation_eq_integral_score hΘ hSR hk hdk hdom hcont
  refine ⟨hc1, ?_, hscore⟩
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · exact lipschitzOnWith_empty _ _
  · obtain ⟨P', k', hSR', hk', hdk', _, hgrad_rel_eq, _⟩ :=
      extend_to_univ_on_open hΘ hθ₀ hSR hk hdk
    have hlip' := lipschitzOnWith_gradient_stochasticRelaxation_comp_of_density hSR' hΘ
      (γ := id) hk' hdk' hdom hL_int hL_lip
    refine LipschitzOnWith.of_dist_le_mul fun θ' hθ' θ hθ ↦ ?_
    rw [← hgrad_rel_eq θ' hθ', ← hgrad_rel_eq θ hθ]
    exact hlip'.dist_le_mul θ' hθ' θ hθ

end ScoreIdentity

end Papers.arxiv_2011_06064
