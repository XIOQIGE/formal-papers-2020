module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2011_10682.DiscountedMirrorDescentRates

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Strong

/-!
# Targeted Universal Adversarial Perturbation as a Strongly Monotone Zero-Sum Game

This module formalizes the targeted adversarial dataset perturbation case study from Gao and Pavel
(`arXiv:2011.10682v3`) under standard Lean axioms:

1. **Two-player strategy geometry and logistic loss**: `AdversarialSpace N`,
   `adversarialStrategySet N` (`[-1, 1] × Δ^N`), `logisticSigmoid`, convex per-sample loss
   `adversarialSampleLoss`, stacked vector `adversarialLossVec`, `uniformSimplexCenter`, and
   quadratic simplex regularizer `adversarialSimplexReg`.
2. **Minimax saddle-point game, potential-freeness, pseudo-gradient, and Jacobian**:
   `adversarialObjective`, `adversarialPayoff`, Nash/saddle and maximin/minimax equivalences,
   four-cycle potential-freeness `not_exists_isExactPotentialOn_adversarialPayoff`, closed-form
   `gamePseudogradient`, and Fréchet Jacobian `adversarialJacobian` with skew-symmetric
   off-diagonal cancellation.
3. **Strong monotonicity, global MD/DMD trajectories, and convergence rates**: exact curvature
   infimum `adversarialStrongMonoParam`, Euclidean and `(1 / 2) ‖x‖ ^ 2`-relative strong
   monotonicity, unique pure NE and DMD fixed point with `ε → 0⁺` limit, global unique MD/DMD
   trajectories, interior MD and accelerated DMD rates, unconditional global DMD convergence, and
   an illustrative synthetic ten-example linearly separable dataset instantiation
   `adversarial_tenSample_case_study`.

## Main declarations

- `AdversarialSpace`, `adversarialStrategySet`, `logisticSigmoid`, `adversarialSampleLoss`,
  `adversarialLossVec`, `uniformSimplexCenter`, `adversarialSimplexReg`.
- `adversarialObjective`, `adversarialPayoff`,
  `isNashEquilibriumOn_adversarialPayoff_iff_isSaddlePointOn`,
  `maximinValue_eq_minimaxValue_adversarialObjective`, `gamePseudogradient_adversarialPayoff_zero`,
  `gamePseudogradient_adversarialPayoff_one`, `not_exists_isExactPotentialOn_adversarialPayoff`,
  `adversarialJacobian`, `hasFDerivAt_gamePseudogradient_adversarialPayoff`.
- `adversarialStrongMonoParam`, `adversarialStrongMonoParam_pos`,
  `isStronglyMonotoneGameOn_adversarialPayoff`,
  `isRelStronglyMonotoneGameOn_adversarialPayoff_euclidean`,
  `existsUnique_isNashEquilibriumOn_adversarialPayoff`,
  `existsUnique_isDMDFixedPt_adversarialPayoff`, `existsUnique_adversarial_isMDSolution`,
  `existsUnique_adversarial_isDMDSolution`, `adversarial_md_rate_euclidean`,
  `adversarial_dmd_rate_interior`, `adversarial_dmd_rate_unconditional`,
  `adversarial_dmd_tendsto_unconditional`, `adversarial_tenSample_case_study`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Section 6, Example 3, Equation (6.1), Figure 1, Figure 2, and Figure 3.

## Formalization notes

None in this module (see `Papers.arxiv_2011_10682.MirrorDescentRates` and
`Papers.arxiv_2011_10682.DiscountedMirrorDescentRates` for non-steep projection boundary guards).
-/

public section

namespace Papers.arxiv_2011_10682

open ContinuousLinearMap Filter GameTheory Set
open scoped NNReal Topology

/-! ### Strategy Spaces, Logistic Sigmoid, and Per-Sample Convex Logistic Loss -/

/-- Two-player strategy space family (`ℝ` for player `0`, `EuclideanSpace ℝ (Fin N)` for `1`). -/
abbrev AdversarialSpace (N : ℕ) : Fin 2 → Type :=
  GameTheory.twoPlayerSpace ℝ (EuclideanSpace ℝ (Fin N))

/-- Perturbation coordinate `x 0 : ℝ` of an `AdversarialSpace N` action profile. -/
abbrev adversarialPerturb {N : ℕ} (x : ∀ j, AdversarialSpace N j) : ℝ := x 0

/-- Simplex-weight coordinate `x 1 : EuclideanSpace ℝ (Fin N)` of an action profile. -/
abbrev adversarialWeights {N : ℕ} (x : ∀ j, AdversarialSpace N j) :
    EuclideanSpace ℝ (Fin N) := x 1

/-- Product coordinate `NormedAddCommGroup` instance on `AdversarialSpace N`. -/
noncomputable scoped instance instNormedAddCommGroupAdversarialSpace (N : ℕ) (i : Fin 2) :
    NormedAddCommGroup (AdversarialSpace N i) :=
  Fin.cases (inferInstance : NormedAddCommGroup ℝ)
    (fun _ ↦ (inferInstance : NormedAddCommGroup (EuclideanSpace ℝ (Fin N)))) i

/-- Product coordinate `InnerProductSpace ℝ` instance on `AdversarialSpace N`. -/
noncomputable scoped instance instInnerProductSpaceAdversarialSpace (N : ℕ) (i : Fin 2) :
    InnerProductSpace ℝ (AdversarialSpace N i) :=
  Fin.cases (inferInstance : InnerProductSpace ℝ ℝ)
    (fun _ ↦ (inferInstance : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin N)))) i

/-- Product coordinate `CompleteSpace` instance on `AdversarialSpace N`. -/
scoped instance instCompleteSpaceAdversarialSpace (N : ℕ) (i : Fin 2) :
    CompleteSpace (AdversarialSpace N i) :=
  Fin.cases (inferInstance : CompleteSpace ℝ)
    (fun _ ↦ (inferInstance : CompleteSpace (EuclideanSpace ℝ (Fin N)))) i

/-- Product coordinate `FiniteDimensional ℝ` instance on `AdversarialSpace N`. -/
scoped instance instFiniteDimensionalAdversarialSpace (N : ℕ) (i : Fin 2) :
    FiniteDimensional ℝ (AdversarialSpace N i) :=
  Fin.cases (inferInstance : FiniteDimensional ℝ ℝ)
    (fun _ ↦ (inferInstance : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N)))) i

private noncomputable def advProj₀ (N : ℕ) : PiLp 2 (AdversarialSpace N) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ adversarialPerturb x.ofLp, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := PiLp.continuous_apply 2 (AdversarialSpace N) 0

@[simp]
private lemma advProj₀_apply (N : ℕ) (x : PiLp 2 (AdversarialSpace N)) :
    advProj₀ N x = adversarialPerturb x.ofLp := rfl

private noncomputable def advProj₁ (N : ℕ) :
    PiLp 2 (AdversarialSpace N) →L[ℝ] EuclideanSpace ℝ (Fin N) where
  toLinearMap :=
    { toFun := fun x ↦ adversarialWeights x.ofLp, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := PiLp.continuous_apply 2 (AdversarialSpace N) 1

@[simp]
private lemma advProj₁_apply (N : ℕ) (x : PiLp 2 (AdversarialSpace N)) :
    advProj₁ N x = adversarialWeights x.ofLp := rfl

private noncomputable def eucProj {N : ℕ} (n : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun w ↦ w n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n

@[simp]
private lemma eucProj_apply {N : ℕ} (n : Fin N) (w : EuclideanSpace ℝ (Fin N)) :
    eucProj n w = w n := rfl

private noncomputable def advBuildCLM (N : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] PiLp 2 (AdversarialSpace N) where
  toLinearMap :=
    { toFun := fun p ↦ WithLp.toLp 2 (GameTheory.twoPlayerProfile p.1 p.2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  cont := (PiLp.continuous_toLp 2 (AdversarialSpace N)).comp
    (continuous_pi (Fin.cases continuous_fst (fun _ ↦ continuous_snd)))

/-- Constrained strategy-set family `[-1, 1] × Δ^N` for the adversarial perturbation game. -/
def adversarialStrategySet (N : ℕ) : ∀ i : Fin 2, Set (AdversarialSpace N i) :=
  GameTheory.twoPlayerSet (Set.Icc (-1 : ℝ) 1) (euclideanSimplex (Fin N))

theorem adversarialStrategySet_def (N : ℕ) : adversarialStrategySet N =
    GameTheory.twoPlayerSet (Set.Icc (-1 : ℝ) 1) (euclideanSimplex (Fin N)) := by rfl

@[simp, grind =]
theorem adversarialStrategySet_zero (N : ℕ) :
    (adversarialStrategySet N 0 : Set ℝ) = Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem adversarialStrategySet_one (N : ℕ) :
    (adversarialStrategySet N 1 : Set (EuclideanSpace ℝ (Fin N))) =
      euclideanSimplex (Fin N) := by rfl

private lemma lipschitzWith_of_hasDerivAt_le {f f' : ℝ → ℝ} {C : ℝ≥0}
    (hd : ∀ u, HasDerivAt f (f' u) u) (hb : ∀ u, |f' u| ≤ (C : ℝ)) : LipschitzWith C f := by
  have hle : ∀ u v : ℝ, u ≤ v → |f v - f u| ≤ (C : ℝ) * (v - u) := fun u v huv ↦ by
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (C : ℝ) * s) (C : ℝ) t :=
      fun t ↦ by simpa using (hasDerivAt_id t).const_mul (C : ℝ)
    have h₁ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
      (fun t _ ↦ ((hd t).sub (hlin t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hd t).sub (hlin t)).hasDerivWithinAt)
      (fun t _ ↦ by linarith [(abs_le.mp (hb t)).2]) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have h₂ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
      (fun t _ ↦ ((hd t).neg.sub (hlin t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hd t).neg.sub (hlin t)).hasDerivWithinAt)
      (fun t _ ↦ by linarith [(abs_le.mp (hb t)).1]) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    simp only [Pi.sub_apply, Pi.neg_apply] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y x hyx

/-- Logistic sigmoid function `φ(u) = exp(u) / (1 + exp(u))`. -/
noncomputable def logisticSigmoid (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

theorem logisticSigmoid_def : logisticSigmoid = fun u ↦ Real.exp u / (1 + Real.exp u) := by rfl

@[simp, grind =]
theorem logisticSigmoid_apply (u : ℝ) : logisticSigmoid u = Real.exp u / (1 + Real.exp u) := by rfl

/-- Strict positivity `0 < logisticSigmoid u`. -/
theorem logisticSigmoid_pos (u : ℝ) : 0 < logisticSigmoid u := by
  rw [logisticSigmoid_apply]; positivity

/-- Strict upper bound `logisticSigmoid u < 1`. -/
theorem logisticSigmoid_lt_one (u : ℝ) : logisticSigmoid u < 1 := by
  rw [logisticSigmoid_apply, div_lt_one (by positivity)]; linarith

/-- Complementary identity `1 - logisticSigmoid u = 1 / (1 + exp u)`. -/
theorem one_sub_logisticSigmoid (u : ℝ) : 1 - logisticSigmoid u = 1 / (1 + Real.exp u) := by
  rw [logisticSigmoid_apply]; have h : 0 < 1 + Real.exp u := by positivity
  field_simp [h.ne']; ring

/-- Reflection symmetry `logisticSigmoid (-u) = 1 - logisticSigmoid u`. -/
theorem logisticSigmoid_neg (u : ℝ) : logisticSigmoid (-u) = 1 - logisticSigmoid u := by
  rw [logisticSigmoid_apply, one_sub_logisticSigmoid, Real.exp_neg]
  have h1 : 0 < 1 + Real.exp u := by positivity
  have h2 : 0 < 1 + (Real.exp u)⁻¹ := by positivity
  field_simp [h1.ne', h2.ne', (Real.exp_pos u).ne']; ring

/-- Exact derivative `φ'(u) = φ(u) * (1 - φ(u))` of `logisticSigmoid`. -/
theorem hasDerivAt_logisticSigmoid (u : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid u * (1 - logisticSigmoid u)) u := by
  have hpos : (1 + Real.exp u) ≠ 0 := by positivity
  rw [one_sub_logisticSigmoid, logisticSigmoid_apply]
  refine (((Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).const_add 1)
    hpos).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (logisticSigmoid_apply x).symm)).congr_deriv ?_
  field_simp [hpos]; ring

/-- Strict positivity `0 < φ(u) * (1 - φ(u))`. -/
theorem logisticSigmoid_mul_one_sub_pos (u : ℝ) :
    0 < logisticSigmoid u * (1 - logisticSigmoid u) :=
  mul_pos (logisticSigmoid_pos u) (sub_pos.mpr (logisticSigmoid_lt_one u))

/-- Sharp global bound `φ(u) * (1 - φ(u)) ≤ 1 / 4`. -/
theorem logisticSigmoid_mul_one_sub_le_quarter (u : ℝ) :
    logisticSigmoid u * (1 - logisticSigmoid u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (logisticSigmoid u - 1 / 2)]

/-- Global `(1 / 4)`-Lipschitz continuity of `logisticSigmoid` on `ℝ`. -/
theorem lipschitzWith_logisticSigmoid : LipschitzWith (1 / 4 : ℝ≥0) logisticSigmoid :=
  lipschitzWith_of_hasDerivAt_le hasDerivAt_logisticSigmoid fun u ↦ by
    rw [abs_of_pos (logisticSigmoid_mul_one_sub_pos u)]
    simpa using logisticSigmoid_mul_one_sub_le_quarter u

/-- Per-sample targeted logistic regression loss `log (1 + exp (-bHat * (w₀ + w₁ * (a + ι))))`. -/
noncomputable def adversarialSampleLoss (a bHat w₀ w₁ ι : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-bHat * (w₀ + w₁ * (a + ι))))

theorem adversarialSampleLoss_def (a bHat w₀ w₁ : ℝ) : adversarialSampleLoss a bHat w₀ w₁ =
    fun ι ↦ Real.log (1 + Real.exp (-bHat * (w₀ + w₁ * (a + ι)))) := by rfl

@[simp, grind =]
theorem adversarialSampleLoss_apply (a bHat w₀ w₁ ι : ℝ) : adversarialSampleLoss a bHat w₀ w₁ ι =
    Real.log (1 + Real.exp (-bHat * (w₀ + w₁ * (a + ι)))) := by rfl

/-- Exact derivative of `adversarialSampleLoss` with respect to perturbation `ι`. -/
theorem hasDerivAt_adversarialSampleLoss (a bHat w₀ w₁ ι : ℝ) :
    HasDerivAt (adversarialSampleLoss a bHat w₀ w₁)
      (-bHat * w₁ * logisticSigmoid (-bHat * (w₀ + w₁ * (a + ι)))) ι := by
  let lin : ℝ → ℝ := fun s ↦ -bHat * (w₀ + w₁ * (a + s))
  have hlin : HasDerivAt lin (-bHat * w₁) ι := by
    have h1 : HasDerivAt (fun s ↦ w₀ + w₁ * (a + s)) w₁ ι := by
      simpa using (((hasDerivAt_id ι).const_add a).const_mul w₁).const_add w₀
    simpa [lin, mul_comm] using h1.const_mul (-bHat)
  have hexp := (((Real.hasDerivAt_exp (lin ι)).const_add 1).log (by positivity)).congr_deriv
    (logisticSigmoid_apply _).symm
  exact ((hexp.comp ι hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (adversarialSampleLoss_apply a bHat w₀ w₁ s).symm)).congr_deriv
    (by ring)

private lemma hasDerivAt_adversarialSampleLoss_deriv (a bHat w₀ w₁ ι : ℝ) :
    HasDerivAt (fun s ↦ -bHat * w₁ * logisticSigmoid (-bHat * (w₀ + w₁ * (a + s))))
      ((bHat * w₁) ^ 2 * logisticSigmoid (-bHat * (w₀ + w₁ * (a + ι))) *
        (1 - logisticSigmoid (-bHat * (w₀ + w₁ * (a + ι))))) ι := by
  let lin : ℝ → ℝ := fun s ↦ -bHat * (w₀ + w₁ * (a + s))
  have hlin : HasDerivAt lin (-bHat * w₁) ι := by
    have h1 : HasDerivAt (fun s ↦ w₀ + w₁ * (a + s)) w₁ ι := by
      simpa using (((hasDerivAt_id ι).const_add a).const_mul w₁).const_add w₀
    simpa [lin, mul_comm] using h1.const_mul (-bHat)
  exact ((((hasDerivAt_logisticSigmoid (lin ι)).comp ι hlin).const_mul
    (-bHat * w₁)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Global convexity of `adversarialSampleLoss a bHat w₀ w₁` on `ℝ`. -/
theorem convexOn_univ_adversarialSampleLoss (a bHat w₀ w₁ : ℝ) :
    ConvexOn ℝ Set.univ (adversarialSampleLoss a bHat w₀ w₁) := by
  rw [← strongConvexOn_zero, strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    fun x _ ↦ (hasDerivAt_adversarialSampleLoss a bHat w₀ w₁ x).hasFDerivAt.hasFDerivWithinAt]
  intro x _ y _
  let g' : ℝ → ℝ := fun s ↦ -bHat * w₁ * logisticSigmoid (-bHat * (w₀ + w₁ * (a + s)))
  have hmono : Monotone g' := fun u v huv ↦ by
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
      (fun t _ ↦ (hasDerivAt_adversarialSampleLoss_deriv a bHat w₀ w₁ t).neg.continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_adversarialSampleLoss_deriv a bHat w₀ w₁ t).neg.hasDerivWithinAt)
      (fun _ _ ↦ neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _)
        (logisticSigmoid_pos _).le) (sub_pos.mpr (logisticSigmoid_lt_one _)).le))
      ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    simp only [Pi.neg_apply] at hanti; linarith
  change 0 * ‖x - y‖ ^ 2 ≤ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)) -
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' y))) (x - y)
  simp only [zero_mul, sub_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    smul_eq_mul, ← mul_sub]
  rcases le_total y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hmono hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hmono hxy))

/-- Stacked per-sample loss vector `F(x₁) ∈ EuclideanSpace ℝ (Fin N)`. -/
noncomputable def adversarialLossVec {N : ℕ} (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ adversarialSampleLoss (a n) (bHat n) w₀ w₁ x₁)

theorem adversarialLossVec_def {N : ℕ} (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) :
    adversarialLossVec a bHat w₀ w₁ x₁ =
      WithLp.toLp 2 (fun n ↦ adversarialSampleLoss (a n) (bHat n) w₀ w₁ x₁) := by rfl

@[simp, grind =]
theorem adversarialLossVec_apply {N : ℕ} (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) (n : Fin N) :
    adversarialLossVec a bHat w₀ w₁ x₁ n = adversarialSampleLoss (a n) (bHat n) w₀ w₁ x₁ := by rfl

/-- Uniform simplex barycenter `1 / N` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def uniformSimplexCenter (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ ↦ (N : ℝ)⁻¹)

theorem uniformSimplexCenter_def (N : ℕ) :
    uniformSimplexCenter N = WithLp.toLp 2 (fun _ ↦ (N : ℝ)⁻¹) := by rfl

@[simp, grind =]
theorem uniformSimplexCenter_apply (N : ℕ) (n : Fin N) :
    uniformSimplexCenter N n = (N : ℝ)⁻¹ := by rfl

/-- For positive `N`, `uniformSimplexCenter N ∈ intrinsicInterior ℝ (euclideanSimplex (Fin N))`. -/
theorem uniformSimplexCenter_mem_intrinsicInterior (N : ℕ) [NeZero N] :
    uniformSimplexCenter N ∈ intrinsicInterior ℝ (euclideanSimplex (Fin N)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [mem_intrinsicInterior_euclideanSimplex_iff]
  exact ⟨fun _ ↦ by simp [inv_pos.mpr hN], by simp [Finset.sum_const, mul_inv_cancel₀ hN.ne']⟩

/-- Quadratic simplex regularizer `(r / 2) * ‖x₂ - uniformSimplexCenter N‖ ^ 2`. -/
noncomputable def adversarialSimplexReg {N : ℕ} (r : ℝ) (x₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (r / 2) * ‖x₂ - uniformSimplexCenter N‖ ^ 2

theorem adversarialSimplexReg_def {N : ℕ} (r : ℝ) : adversarialSimplexReg (N := N) r =
    fun x₂ ↦ (r / 2) * ‖x₂ - uniformSimplexCenter N‖ ^ 2 := by rfl

@[simp, grind =]
theorem adversarialSimplexReg_apply {N : ℕ} (r : ℝ) (x₂ : EuclideanSpace ℝ (Fin N)) :
    adversarialSimplexReg r x₂ = (r / 2) * ‖x₂ - uniformSimplexCenter N‖ ^ 2 := by rfl

/-- Riesz gradient of `adversarialSimplexReg r` at `x₂`. -/
theorem hasGradientAt_adversarialSimplexReg {N : ℕ} (r : ℝ) (x₂ : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (adversarialSimplexReg r) (r • (x₂ - uniformSimplexCenter N)) x₂ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) x₂).sub_const (uniformSimplexCenter N)
  refine (((hasFDerivAt_half_norm_sq (x₂ - uniformSimplexCenter N)).comp x₂ hsub).const_smul
    r).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.smul_apply, Function.comp_apply, id_eq, smul_eq_mul]
  rw [adversarialSimplexReg_apply]; ring

/-- Convexity of `adversarialSimplexReg r` on any convex set when `0 ≤ r`. -/
theorem convexOn_adversarialSimplexReg {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC : Convex ℝ C) :
    ConvexOn ℝ C (adversarialSimplexReg r) := by
  let aff : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) :=
    AffineMap.id ℝ _ - AffineMap.const ℝ _ (uniformSimplexCenter N)
  have hconv0 : ConvexOn ℝ Set.univ (euclideanRegularizer (E := EuclideanSpace ℝ (Fin N))) :=
    (strongConvexOn_euclideanRegularizer convex_univ).convexOn (fun _ ↦ by positivity)
  refine (((hconv0.comp_affineMap aff).smul hr).subset (subset_univ C) hC).congr fun x _ ↦ ?_
  simp only [aff, Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, AffineMap.id_apply,
    AffineMap.const_apply, smul_eq_mul, euclideanRegularizer_apply, adversarialSimplexReg_apply]
  ring

/-! ### Saddle-Point Minimax Formulation, Zero-Sum Game, Pseudo-Gradient, and Jacobian -/

section SaddleGameAndJacobian

variable {N : ℕ}

/-- Saddle-point minimax objective `⟪x₂, F(x₁)⟫ - (r / 2) ‖x₂ - 1 / N‖ ^ 2`. -/
noncomputable def adversarialObjective (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  inner ℝ x₂ (adversarialLossVec a bHat w₀ w₁ x₁) - adversarialSimplexReg r x₂

theorem adversarialObjective_def (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    adversarialObjective r a bHat w₀ w₁ = fun x₁ x₂ ↦
      inner ℝ x₂ (adversarialLossVec a bHat w₀ w₁ x₁) - adversarialSimplexReg r x₂ := by rfl

@[simp, grind =]
theorem adversarialObjective_apply (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin N)) : adversarialObjective r a bHat w₀ w₁ x₁ x₂ =
      inner ℝ x₂ (adversarialLossVec a bHat w₀ w₁ x₁) - adversarialSimplexReg r x₂ := by rfl

/-- Convexity of `x₁ ↦ adversarialObjective r a bHat w₀ w₁ x₁ x₂` for nonnegative `x₂`. -/
theorem convexOn_adversarialObjective_fst (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    {x₂ : EuclideanSpace ℝ (Fin N)} (hx₂ : ∀ n, 0 ≤ x₂ n) {C : Set ℝ} (hC : Convex ℝ C) :
    ConvexOn ℝ C (fun x₁ ↦ adversarialObjective r a bHat w₀ w₁ x₁ x₂) := by
  have hsum : ConvexOn ℝ C
      (fun x₁ ↦ ∑ n : Fin N, x₂ n • adversarialSampleLoss (a n) (bHat n) w₀ w₁ x₁) := by
    refine ⟨hC, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, smul_eq_mul]
    exact Finset.sum_le_sum fun n _ ↦ by
      have hc := (convexOn_univ_adversarialSampleLoss (a n) (bHat n) w₀ w₁).2
        (mem_univ u) (mem_univ v) hα hβ hαβ
      simp only [smul_eq_mul] at hc; nlinarith [hx₂ n]
  refine (hsum.sub (concaveOn_const (adversarialSimplexReg r x₂) hC)).congr fun x₁ _ ↦ ?_
  dsimp only [Pi.sub_apply]; rw [adversarialObjective_apply, PiLp.inner_apply]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [adversarialLossVec_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]

/-- Concavity of `x₂ ↦ adversarialObjective r a bHat w₀ w₁ x₁ x₂` when `0 ≤ r`. -/
theorem concaveOn_adversarialObjective_snd {r : ℝ} (hr : 0 ≤ r) (a bHat : Fin N → ℝ)
    (w₀ w₁ x₁ : ℝ) {C : Set (EuclideanSpace ℝ (Fin N))} (hC : Convex ℝ C) :
    ConcaveOn ℝ C (adversarialObjective r a bHat w₀ w₁ x₁) :=
  (ConcaveOn.sub ⟨hC, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; exact le_rfl⟩
    (convexOn_adversarialSimplexReg hr hC)).congr fun _ _ ↦ rfl

/-- Two-player zero-sum payoff family associated to `adversarialObjective`. -/
noncomputable def adversarialPayoff (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    Fin 2 → (∀ j, AdversarialSpace N j) → ℝ :=
  GameTheory.zeroSumPayoff (adversarialObjective r a bHat w₀ w₁)

theorem adversarialPayoff_def (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    adversarialPayoff r a bHat w₀ w₁ =
      GameTheory.zeroSumPayoff (adversarialObjective r a bHat w₀ w₁) := by rfl

@[simp, grind =]
theorem adversarialPayoff_zero (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : ∀ j, AdversarialSpace N j) : adversarialPayoff r a bHat w₀ w₁ 0 x =
      -adversarialObjective r a bHat w₀ w₁ (adversarialPerturb x) (adversarialWeights x) := by rfl

@[simp, grind =]
theorem adversarialPayoff_one (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : ∀ j, AdversarialSpace N j) : adversarialPayoff r a bHat w₀ w₁ 1 x =
      adversarialObjective r a bHat w₀ w₁ (adversarialPerturb x) (adversarialWeights x) := by rfl

/-- Expanded formula `-⟪x 1, F(x 0)⟫ + (r / 2) ‖x 1 - 1 / N‖ ^ 2` for player `0`'s payoff. -/
theorem adversarialPayoff_zero_eq (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : ∀ j, AdversarialSpace N j) :
    adversarialPayoff r a bHat w₀ w₁ 0 x =
      -inner ℝ (adversarialWeights x) (adversarialLossVec a bHat w₀ w₁ (adversarialPerturb x)) +
        (r / 2) * ‖adversarialWeights x - uniformSimplexCenter N‖ ^ 2 := by
  rw [adversarialPayoff_zero, adversarialObjective_apply, adversarialSimplexReg_apply]; ring

/-- Equivalence between pure Nash equilibria of `adversarialPayoff` and saddle points of
`adversarialObjective` on `[-1, 1] × Δ^N`. -/
theorem isNashEquilibriumOn_adversarialPayoff_iff_isSaddlePointOn (r : ℝ)
    (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) (x₂ : EuclideanSpace ℝ (Fin N)) :
    IsNashEquilibriumOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁)
        (GameTheory.twoPlayerProfile x₁ x₂) ↔
      x₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ x₂ ∈ euclideanSimplex (Fin N) ∧
        IsSaddlePointOn (Set.Icc (-1 : ℝ) 1) (euclideanSimplex (Fin N))
          (adversarialObjective r a bHat w₀ w₁) x₁ x₂ := by
  rw [adversarialStrategySet_def, adversarialPayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]

/-- Cross-sensitivity entry `bHat n * w₁ * φ(-bHat n * (w₀ + w₁ * (a n + x₁)))`. -/
noncomputable def adversarialCrossTerm (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) (n : Fin N) : ℝ :=
  bHat n * w₁ * logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁)))

theorem adversarialCrossTerm_def (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) (n : Fin N) :
    adversarialCrossTerm a bHat w₀ w₁ x₁ n =
      bHat n * w₁ * logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) := by rfl

@[simp, grind =]
theorem adversarialCrossTerm_apply (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ) (n : Fin N) :
    adversarialCrossTerm a bHat w₀ w₁ x₁ n =
      bHat n * w₁ * logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) := by rfl

private noncomputable def advCurv (a bHat w₀ w₁ x₁ : ℝ) : ℝ :=
  (bHat * w₁) ^ 2 * logisticSigmoid (-bHat * (w₀ + w₁ * (a + x₁))) *
    (1 - logisticSigmoid (-bHat * (w₀ + w₁ * (a + x₁))))

/-- Top-left diagonal entry `⋆` of the Jacobian of `gamePseudogradient (adversarialPayoff ...)`. -/
noncomputable def adversarialDiagEntry (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -∑ n : Fin N, x₂ n * ((bHat n * w₁) ^ 2 * logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
    (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁)))))

theorem adversarialDiagEntry_def (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin N)) : adversarialDiagEntry a bHat w₀ w₁ x₁ x₂ =
      -∑ n : Fin N, x₂ n * ((bHat n * w₁) ^ 2 *
        logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
          (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))))) := by rfl

@[simp, grind =]
theorem adversarialDiagEntry_apply (a bHat : Fin N → ℝ) (w₀ w₁ x₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin N)) : adversarialDiagEntry a bHat w₀ w₁ x₁ x₂ =
      -∑ n : Fin N, x₂ n * ((bHat n * w₁) ^ 2 *
        logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
          (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))))) := by rfl

private lemma hasDerivAt_adversarialPayoff_zero (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : PiLp 2 (AdversarialSpace N)) :
    HasDerivAt (fun y : ℝ ↦ adversarialPayoff r a bHat w₀ w₁ 0
        (Function.update x.ofLp 0 (y : AdversarialSpace N 0)))
      (∑ n : Fin N, adversarialWeights x.ofLp n *
        adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n)
      (adversarialPerturb x.ofLp) := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (n : Fin N) _ ↦
    (hasDerivAt_adversarialSampleLoss (a n) (bHat n) w₀ w₁
      (adversarialPerturb x.ofLp)).const_mul (adversarialWeights x.ofLp n)
  refine ((hsum.neg.add_const (adversarialSimplexReg r
    (adversarialWeights x.ofLp))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · have h0 : adversarialPerturb (Function.update x.ofLp 0 (y : AdversarialSpace N 0)) = y :=
      Function.update_self 0 _ _
    have h1 : adversarialWeights (Function.update x.ofLp 0 (y : AdversarialSpace N 0)) =
        adversarialWeights x.ofLp := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
    dsimp only [Pi.neg_apply]
    rw [adversarialPayoff_zero, h0, h1, adversarialObjective_apply, PiLp.inner_apply]
    have hs : (∑ n : Fin N, adversarialSampleLoss (a n) (bHat n) w₀ w₁ y *
          adversarialWeights x.ofLp n) =
        ∑ n : Fin N, adversarialWeights x.ofLp n *
          adversarialSampleLoss (a n) (bHat n) w₀ w₁ y :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [adversarialLossVec_apply, RCLike.inner_apply, conj_trivial]; rw [hs]; ring
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [adversarialCrossTerm_apply]; ring

private lemma hasGradientAt_adversarialPayoff_one (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : PiLp 2 (AdversarialSpace N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ adversarialPayoff r a bHat w₀ w₁ 1
        (Function.update x.ofLp 1 (y : AdversarialSpace N 1)))
      (adversarialLossVec a bHat w₀ w₁ (adversarialPerturb x.ofLp) -
        r • (adversarialWeights x.ofLp - uniformSimplexCenter N))
      (adversarialWeights x.ofLp) := by
  set F := adversarialLossVec a bHat w₀ w₁ (adversarialPerturb x.ofLp)
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ inner ℝ y F)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) F) (adversarialWeights x.ofLp) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ inner ℝ y F) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) F := by
      ext y; simp [real_inner_comm]
    rw [heq]; exact (InnerProductSpace.toDual ℝ _ _).hasFDerivAt
  have hreg := (hasGradientAt_adversarialSimplexReg r (adversarialWeights x.ofLp)).hasFDerivAt
  refine (hlin.sub hreg).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  have h0 : adversarialPerturb (Function.update x.ofLp 1 (y : AdversarialSpace N 1)) =
      adversarialPerturb x.ofLp := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
  have h1 : adversarialWeights (Function.update x.ofLp 1 (y : AdversarialSpace N 1)) = y :=
    Function.update_self 1 _ _
  dsimp only [Pi.sub_apply]; rw [adversarialPayoff_one, h0, h1, adversarialObjective_apply]

/-- Coordinate `0` of `gamePseudogradient` for `adversarialPayoff`. -/
theorem gamePseudogradient_adversarialPayoff_zero (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : PiLp 2 (AdversarialSpace N)) :
    adversarialPerturb (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁) x).ofLp =
      ∑ n : Fin N, adversarialWeights x.ofLp n * bHat n * w₁ *
        logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp))) := by
  change gradient (fun y : ℝ ↦ adversarialPayoff r a bHat w₀ w₁ 0
    (Function.update x.ofLp 0 (y : AdversarialSpace N 0))) (adversarialPerturb x.ofLp) = _
  rw [(hasDerivAt_adversarialPayoff_zero r a bHat w₀ w₁ x).hasGradientAt'.gradient]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [adversarialCrossTerm_apply]; ring

/-- Coordinate `1` of `gamePseudogradient` for `adversarialPayoff`. -/
theorem gamePseudogradient_adversarialPayoff_one (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : PiLp 2 (AdversarialSpace N)) :
    adversarialWeights (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁) x).ofLp =
      adversarialLossVec a bHat w₀ w₁ (adversarialPerturb x.ofLp) -
        r • (adversarialWeights x.ofLp - uniformSimplexCenter N) :=
  (hasGradientAt_adversarialPayoff_one r a bHat w₀ w₁ x).gradient

/-- Continuous linear Jacobian operator `J_U(x)` of `gamePseudogradient (adversarialPayoff ...)`. -/
noncomputable def adversarialJacobian (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x : PiLp 2 (AdversarialSpace N)) :
    PiLp 2 (AdversarialSpace N) →L[ℝ] PiLp 2 (AdversarialSpace N) :=
  let mVec := WithLp.toLp 2 (adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp))
  let J₀ := adversarialDiagEntry a bHat w₀ w₁ (adversarialPerturb x.ofLp)
      (adversarialWeights x.ofLp) • advProj₀ N + (innerSL ℝ mVec).comp (advProj₁ N)
  let J₁ := -(ContinuousLinearMap.smulRight (advProj₀ N) mVec) - r • advProj₁ N
  (advBuildCLM N).comp (J₀.prod J₁)

/-- Coordinate `0` of `adversarialJacobian r a bHat w₀ w₁ x v`. -/
@[simp, grind =]
theorem adversarialJacobian_zero (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x v : PiLp 2 (AdversarialSpace N)) :
    adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp =
      adversarialDiagEntry a bHat w₀ w₁ (adversarialPerturb x.ofLp) (adversarialWeights x.ofLp) *
          adversarialPerturb v.ofLp +
        ∑ n : Fin N, adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n *
          adversarialWeights v.ofLp n := by
  dsimp only [adversarialJacobian, advBuildCLM, adversarialPerturb]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, twoPlayerProfile_zero,
    add_apply, smul_apply, advProj₀_apply, advProj₁_apply, smul_eq_mul,
    innerSL_apply_apply, PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Coordinate `1` of `adversarialJacobian r a bHat w₀ w₁ x v`. -/
@[simp, grind =]
theorem adversarialJacobian_one (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x v : PiLp 2 (AdversarialSpace N)) :
    adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp =
      -(adversarialPerturb v.ofLp •
          WithLp.toLp 2 (adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp))) -
        r • adversarialWeights v.ofLp := by
  dsimp only [adversarialJacobian, advBuildCLM, adversarialWeights]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, twoPlayerProfile_one,
    sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    advProj₀_apply, advProj₁_apply]

/-- Exact Fréchet derivative `HasFDerivAt` of `gamePseudogradient (adversarialPayoff ...)`
at `x`. -/
theorem hasFDerivAt_gamePseudogradient_adversarialPayoff (r : ℝ) (a bHat : Fin N → ℝ)
    (w₀ w₁ : ℝ) (x : PiLp 2 (AdversarialSpace N)) :
    HasFDerivAt (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁))
      (adversarialJacobian r a bHat w₀ w₁ x) x := by
  set mVec := WithLp.toLp 2 (adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp))
  have h0 : HasFDerivAt
      (fun z ↦ adversarialPerturb (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁) z).ofLp)
      (adversarialDiagEntry a bHat w₀ w₁ (adversarialPerturb x.ofLp)
          (adversarialWeights x.ofLp) • advProj₀ N +
        (innerSL ℝ mVec).comp (advProj₁ N)) x := by
    have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)), HasFDerivAt
        (fun z : PiLp 2 (AdversarialSpace N) ↦ adversarialWeights z.ofLp n *
          adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb z.ofLp) n)
        (adversarialWeights x.ofLp n •
            (-(advCurv (a n) (bHat n) w₀ w₁ (adversarialPerturb x.ofLp)) • advProj₀ N) +
          adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n •
            ((eucProj n).comp (advProj₁ N))) x := by
      intro n _
      have hm : HasDerivAt (fun s ↦ adversarialCrossTerm a bHat w₀ w₁ s n)
          (-(advCurv (a n) (bHat n) w₀ w₁ (adversarialPerturb x.ofLp)))
          (adversarialPerturb x.ofLp) := by
        refine (hasDerivAt_adversarialSampleLoss_deriv (a n) (bHat n) w₀ w₁
          (adversarialPerturb x.ofLp)).neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [adversarialCrossTerm_apply]; ring
      have hm_fd : HasFDerivAt (fun z : PiLp 2 (AdversarialSpace N) ↦
          adversarialCrossTerm a bHat w₀ w₁ (advProj₀ N z) n)
          (-(advCurv (a n) (bHat n) w₀ w₁ (adversarialPerturb x.ofLp)) • advProj₀ N) x := by
        simpa only [Function.comp_def] using hm.comp_hasFDerivAt x (advProj₀ N).hasFDerivAt
      have hp_fd : HasFDerivAt (fun z : PiLp 2 (AdversarialSpace N) ↦ eucProj n (advProj₁ N z))
          ((eucProj n).comp (advProj₁ N)) x := ((eucProj n).comp (advProj₁ N)).hasFDerivAt
      refine HasFDerivAt.congr_of_eventuallyEq ((hp_fd.mul hm_fd).congr_fderiv ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      ext v; simp [smul_eq_mul]
    refine ((HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · dsimp only; rw [gamePseudogradient_adversarialPayoff_zero]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [adversarialCrossTerm_apply]; ring
    · ext v; dsimp only [mVec, advCurv]
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        advProj₀_apply, advProj₁_apply, eucProj_apply, smul_eq_mul, innerSL_apply_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adversarialDiagEntry_apply, Finset.sum_add_distrib, Finset.sum_mul, neg_mul]
      congr 1
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : HasFDerivAt
      (fun z ↦ adversarialWeights (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁) z).ofLp)
      (-(ContinuousLinearMap.smulRight (advProj₀ N) mVec) - r • advProj₁ N) x := by
    let toLpN := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
    have hF_coord : ∀ n : Fin N, HasFDerivAt
        (fun z : PiLp 2 (AdversarialSpace N) ↦
          adversarialSampleLoss (a n) (bHat n) w₀ w₁ (advProj₀ N z))
        ((-adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n) • advProj₀ N) x := by
      intro n
      have hd : HasDerivAt (adversarialSampleLoss (a n) (bHat n) w₀ w₁)
          (-adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n)
          (adversarialPerturb x.ofLp) :=
        (hasDerivAt_adversarialSampleLoss (a n) (bHat n) w₀ w₁
          (adversarialPerturb x.ofLp)).congr_deriv (by rw [adversarialCrossTerm_apply]; ring)
      simpa only [Function.comp_def] using hd.comp_hasFDerivAt x (advProj₀ N).hasFDerivAt
    have hF : HasFDerivAt (fun z : PiLp 2 (AdversarialSpace N) ↦
        adversarialLossVec a bHat w₀ w₁ (adversarialPerturb z.ofLp))
        (-(ContinuousLinearMap.smulRight (advProj₀ N) mVec)) x := by
      refine ((toLpN.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hF_coord)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext v n; simp [toLpN, mVec, mul_comm]
    have hreg := ((advProj₁ N).hasFDerivAt (x := x) |>.sub_const
      (uniformSimplexCenter N)).const_smul r
    exact (hF.sub hreg).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [Pi.sub_apply, Pi.smul_apply, advProj₁_apply]
      exact gamePseudogradient_adversarialPayoff_one r a bHat w₀ w₁ z)
  exact ((advBuildCLM N).hasFDerivAt.comp x (h0.prodMk h1)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by ext i; fin_cases i <;> rfl)

/-- Skew-symmetric off-diagonal cancellation in `inner ℝ (adversarialJacobian ... x v) v`. -/
theorem inner_adversarialJacobian_self (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    (x v : PiLp 2 (AdversarialSpace N)) :
    inner ℝ (adversarialJacobian r a bHat w₀ w₁ x v) v =
      adversarialDiagEntry a bHat w₀ w₁ (adversarialPerturb x.ofLp) (adversarialWeights x.ofLp) *
        (adversarialPerturb v.ofLp) ^ 2 - r * ‖adversarialWeights v.ofLp‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ (adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp)
      (adversarialPerturb v.ofLp) +
    inner ℝ (adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp)
      (adversarialWeights v.ofLp) = _
  rw [adversarialJacobian_zero, adversarialJacobian_one, inner_sub_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.inner_apply]
  have hs : (∑ n : Fin N, adversarialWeights v.ofLp n *
        adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n) =
      ∑ n : Fin N, adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n *
        adversarialWeights v.ofLp n := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs]; ring

/-- Continuous concave game verification for `adversarialPayoff` when `N > 0` and `0 ≤ r`. -/
theorem isContinuousConcaveGameOn_adversarialPayoff [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    IsContinuousConcaveGameOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hreg1 := isMirrorRegularizerOn_negEntropyRegularizer (A := Fin N)
  have hobj_cont : Continuous fun x : PiLp 2 (AdversarialSpace N) ↦
      adversarialObjective r a bHat w₀ w₁ (advProj₀ N x) (advProj₁ N x) := by
    have hF : Continuous fun z : PiLp 2 (AdversarialSpace N) ↦
        adversarialLossVec a bHat w₀ w₁ (advProj₀ N z) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun n ↦
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_adversarialSampleLoss (a n) (bHat n) w₀ w₁ s).continuousAt).comp
          (advProj₀ N).continuous)
    have hR : Continuous fun z : PiLp 2 (AdversarialSpace N) ↦
        adversarialSimplexReg r (advProj₁ N z) := by
      simp_rw [adversarialSimplexReg_apply]
      exact continuous_const.mul ((((advProj₁ N).continuous.sub continuous_const).norm).pow 2)
    exact ((advProj₁ N).continuous.inner hF).sub hR
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun i x _ ↦ ?_,
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_gamePseudogradient_adversarialPayoff r a bHat w₀ w₁ x).continuousAt
      ).continuousOn⟩
  · rcases hi i with rfl | rfl
    · change (Set.Icc (-1 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (-1 : ℝ) 1) ∧
        Convex ℝ (Set.Icc (-1 : ℝ) 1)
      exact ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 1⟩
    · exact ⟨hreg1.nonempty, hreg1.isCompact, hreg1.convex⟩
  · rcases hi i with rfl | rfl
    · exact hobj_cont.neg.continuousOn
    · exact hobj_cont.continuousOn
  · rcases hi i with rfl | rfl
    · have hx1 := (mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hx 1)).1
      refine (convexOn_adversarialObjective_fst r a bHat w₀ w₁ hx1 (convex_Icc (-1) 1)).neg.congr
        fun y _ ↦ ?_
      have h0 : adversarialPerturb (Function.update x.ofLp 0 (y : AdversarialSpace N 0)) = y :=
        Function.update_self 0 _ _
      have h1 : adversarialWeights (Function.update x.ofLp 0 (y : AdversarialSpace N 0)) =
          adversarialWeights x.ofLp := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
      dsimp only [Pi.neg_apply]; rw [adversarialPayoff_zero, h0, h1]
    · refine (concaveOn_adversarialObjective_snd hr a bHat w₀ w₁ (adversarialPerturb x.ofLp)
        hreg1.convex).congr fun y _ ↦ ?_
      have h0 : adversarialPerturb (Function.update x.ofLp 1 (y : AdversarialSpace N 1)) =
          adversarialPerturb x.ofLp := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
      have h1 : adversarialWeights (Function.update x.ofLp 1 (y : AdversarialSpace N 1)) = y :=
        Function.update_self 1 _ _
      rw [adversarialPayoff_one, h0, h1]
  · rcases hi i with rfl | rfl
    · exact (hasDerivAt_adversarialPayoff_zero r a bHat w₀ w₁ x).differentiableAt
    · exact (hasGradientAt_adversarialPayoff_one r a bHat w₀ w₁ x).differentiableAt

/-- Pure Nash equilibrium existence for `adversarialPayoff` when `N > 0` and `0 ≤ r`. -/
theorem exists_isNashEquilibriumOn_adversarialPayoff [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    ∃ xStar : PiLp 2 (AdversarialSpace N),
      IsNashEquilibriumOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁)
        xStar.ofLp :=
  exists_isNashEquilibriumOn_of_isContinuousConcaveGameOn
    (isContinuousConcaveGameOn_adversarialPayoff hr a bHat w₀ w₁)

/-- Saddle-point minimax equality `maximinValue = minimaxValue` for `adversarialObjective`. -/
theorem maximinValue_eq_minimaxValue_adversarialObjective [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    GameTheory.maximinValue (Set.Icc (-1 : ℝ) 1) (euclideanSimplex (Fin N))
        (adversarialObjective r a bHat w₀ w₁) =
      GameTheory.minimaxValue (Set.Icc (-1 : ℝ) 1) (euclideanSimplex (Fin N))
        (adversarialObjective r a bHat w₀ w₁) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hreg1 := isMirrorRegularizerOn_negEntropyRegularizer (A := Fin N)
  obtain ⟨xStar, hxStar⟩ := exists_isNashEquilibriumOn_adversarialPayoff hr a bHat w₀ w₁
  have hprof : xStar.ofLp =
      GameTheory.twoPlayerProfile (adversarialPerturb xStar.ofLp)
        (adversarialWeights xStar.ofLp) := by ext i; fin_cases i <;> rfl
  rw [hprof, isNashEquilibriumOn_adversarialPayoff_iff_isSaddlePointOn] at hxStar
  have hcont : Continuous (Function.uncurry (adversarialObjective r a bHat w₀ w₁)) := by
    have hF : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        adversarialLossVec a bHat w₀ w₁ p.1 :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun n ↦
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_adversarialSampleLoss (a n) (bHat n) w₀ w₁ s).continuousAt).comp
          continuous_fst)
    have hR : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ adversarialSimplexReg r p.2 := by
      simp_rw [adversarialSimplexReg_apply]
      exact continuous_const.mul (((continuous_snd.sub continuous_const).norm).pow 2)
    exact (continuous_snd.inner hF).sub hR
  have hv := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_Icc hreg1.isCompact hcont.continuousOn hxStar.1 hxStar.2.1 hxStar.2.2
  linarith [hv.1, hv.2]

/-- Non-existence of an exact potential for `adversarialPayoff` on `adversarialStrategySet N`
whenever two examples have distinct loss increments across `[-1, 1]`. -/
theorem not_exists_isExactPotentialOn_adversarialPayoff (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    {i j : Fin N} (hdiff : adversarialSampleLoss (a i) (bHat i) w₀ w₁ 1 -
        adversarialSampleLoss (a i) (bHat i) w₀ w₁ (-1) ≠
      adversarialSampleLoss (a j) (bHat j) w₀ w₁ 1 -
        adversarialSampleLoss (a j) (bHat j) w₀ w₁ (-1)) :
    ¬ ∃ Φ : (∀ k, AdversarialSpace N k) → ℝ,
        IsExactPotentialOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁) Φ := by
  rintro ⟨Φ, hΦ⟩
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hsimplex : ∀ k : Fin N, EuclideanSpace.single k (1 : ℝ) ∈ euclideanSimplex (Fin N) :=
    fun k ↦ ⟨fun m ↦ by by_cases hmk : m = k <;> simp [EuclideanSpace.single, hmk],
      by simp [EuclideanSpace.single]⟩
  have hmem : ∀ (s : ℝ) (_ : s ∈ Set.Icc (-1 : ℝ) 1) (e : EuclideanSpace ℝ (Fin N))
      (_ : e ∈ euclideanSimplex (Fin N)),
      GameTheory.twoPlayerProfile s e ∈ Set.pi Set.univ (adversarialStrategySet N) :=
    fun s hs e he p _ ↦ Fin.cases hs (fun _ ↦ he) p
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hupd0 : ∀ (s t : ℝ) (e : EuclideanSpace ℝ (Fin N)),
      Function.update (GameTheory.twoPlayerProfile s e) 0 (t : AdversarialSpace N 0) =
        GameTheory.twoPlayerProfile t e := fun _ _ _ ↦ by
    ext p; fin_cases p
    · exact Function.update_self 0 _ _
    · exact Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
  have hupd1 : ∀ (s : ℝ) (e f : EuclideanSpace ℝ (Fin N)),
      Function.update (GameTheory.twoPlayerProfile s e) 1 (f : AdversarialSpace N 1) =
        GameTheory.twoPlayerProfile s f := fun _ _ _ ↦ by
    ext p; fin_cases p
    · exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    · exact Function.update_self 1 _ _
  have heval : ∀ (s : ℝ) (k : Fin N),
      inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adversarialLossVec a bHat w₀ w₁ s) =
        adversarialSampleLoss (a k) (bHat k) w₀ w₁ s := fun s k ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro m _ hmk; simp [EuclideanSpace.single, hmk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hc1 := hΦ _ (hmem (-1) hm1 ei (hsimplex i)) 0 ((1 : ℝ) : AdversarialSpace N 0) hp1
  have hc2 := hΦ _ (hmem 1 hp1 ei (hsimplex i)) 1 (ej : AdversarialSpace N 1) (hsimplex j)
  have hc3 := hΦ _ (hmem 1 hp1 ej (hsimplex j)) 0 ((-1 : ℝ) : AdversarialSpace N 0) hm1
  have hc4 := hΦ _ (hmem (-1) hm1 ej (hsimplex j)) 1 (ei : AdversarialSpace N 1) (hsimplex i)
  rw [hupd0] at hc1 hc3; rw [hupd1] at hc2 hc4
  simp only [adversarialPayoff_zero, adversarialPayoff_one, adversarialPerturb, adversarialWeights,
    twoPlayerProfile_zero, twoPlayerProfile_one, adversarialObjective_apply, ei, ej, heval]
    at hc1 hc2 hc3 hc4
  exact hdiff (by linarith)

/-- Opposite-sign target labels `bHat i > 0` and `bHat j < 0` with `w₁ ≠ 0` preclude any exact
potential on `adversarialStrategySet N`. -/
theorem not_exists_isExactPotentialOn_adversarialPayoff_of_opposite_signs (r : ℝ)
    (a bHat : Fin N → ℝ) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0) {i j : Fin N}
    (hbi : 0 < bHat i) (hbj : bHat j < 0) :
    ¬ ∃ Φ : (∀ k, AdversarialSpace N k) → ℝ,
        IsExactPotentialOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁) Φ := by
  refine not_exists_isExactPotentialOn_adversarialPayoff r a bHat w₀ w₁ (i := i) (j := j) ?_
  have hstrict : ∀ (k : Fin N), bHat k * w₁ ≠ 0 →
      (bHat k * w₁) * (adversarialSampleLoss (a k) (bHat k) w₀ w₁ 1 -
        adversarialSampleLoss (a k) (bHat k) w₀ w₁ (-1)) < 0 := fun k hkw ↦ by
    let g : ℝ → ℝ := fun s ↦ (bHat k * w₁) * adversarialSampleLoss (a k) (bHat k) w₀ w₁ s
    have hgd : ∀ s, HasDerivAt g
        (-((bHat k * w₁) ^ 2 * logisticSigmoid (-bHat k * (w₀ + w₁ * (a k + s))))) s := fun s ↦
      ((hasDerivAt_adversarialSampleLoss (a k) (bHat k) w₀ w₁ s).const_mul (bHat k * w₁))
        |>.congr_deriv (by ring)
    have hlt := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (-1 : ℝ) 1)
      (fun s _ ↦ (hgd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hgd s).hasDerivWithinAt)
      (fun _ _ ↦ neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hkw) (logisticSigmoid_pos _)))
      (by norm_num) (by norm_num) (by norm_num : (-1 : ℝ) < 1)
    dsimp only [g] at hlt; linarith
  rcases lt_or_gt_of_ne hw₁ with hw_neg | hw_pos
  · linarith [pos_of_mul_neg_right (hstrict i (mul_neg_of_pos_of_neg hbi hw_neg).ne)
        (mul_neg_of_pos_of_neg hbi hw_neg).le,
      neg_of_mul_neg_right (hstrict j (mul_pos_of_neg_of_neg hbj hw_neg).ne')
        (mul_pos_of_neg_of_neg hbj hw_neg).le]
  · linarith [neg_of_mul_neg_right (hstrict i (mul_pos hbi hw_pos).ne') (mul_pos hbi hw_pos).le,
      pos_of_mul_neg_right (hstrict j (mul_neg_of_neg_of_pos hbj hw_pos).ne)
        (mul_neg_of_neg_of_pos hbj hw_pos).le]

end SaddleGameAndJacobian

/-! ### Strong Monotonicity, Relative Strong Monotonicity, and Global MD/DMD Rates -/

section MonotonicityAndRates

variable {N : ℕ}

/-- Exact strong monotonicity modulus of `adversarialPayoff` on `[-1, 1] × Δ^N`. -/
noncomputable def adversarialStrongMonoParam (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) : ℝ :=
  sInf (insert r (⋃ n : Fin N, (fun x₁ ↦ (bHat n * w₁) ^ 2 *
    logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
      (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))))) '' Set.Icc (-1 : ℝ) 1))

theorem adversarialStrongMonoParam_def (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    adversarialStrongMonoParam r a bHat w₀ w₁ = sInf (insert r (⋃ n : Fin N,
      (fun x₁ ↦ (bHat n * w₁) ^ 2 * logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
        (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))))) '' Set.Icc (-1 : ℝ) 1)) := by
  rfl

private lemma isCompact_adversarialStrongMonoSet (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    IsCompact (insert r (⋃ n : Fin N, (fun x₁ ↦ (bHat n * w₁) ^ 2 *
      logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) *
        (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))))) '' Set.Icc (-1 : ℝ) 1)) := by
  refine (isCompact_iUnion fun n ↦ isCompact_Icc.image ?_).insert r
  have hc : Continuous fun x₁ : ℝ ↦ logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + x₁))) :=
    lipschitzWith_logisticSigmoid.continuous.comp (by fun_prop)
  exact (continuous_const.mul hc).mul (continuous_const.sub hc)

/-- Strict positivity `0 < adversarialStrongMonoParam` for `0 < r`, `w₁ ≠ 0`, `∀ n, bHat n ≠ 0`. -/
theorem adversarialStrongMonoParam_pos {r : ℝ} (hr : 0 < r) (a : Fin N → ℝ)
    {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    0 < adversarialStrongMonoParam r a bHat w₀ w₁ := by
  rw [adversarialStrongMonoParam_def]
  rcases mem_insert_iff.mp ((isCompact_adversarialStrongMonoSet r a bHat w₀ w₁).sInf_mem
    ⟨r, mem_insert _ _⟩) with heq | hU
  · rw [heq]; exact hr
  · obtain ⟨n, x₁, _, hx₁_eq⟩ := mem_iUnion.mp hU; rw [← hx₁_eq]
    nlinarith [logisticSigmoid_mul_one_sub_pos (-bHat n * (w₀ + w₁ * (a n + x₁))),
      sq_pos_of_ne_zero (mul_ne_zero (hb n) hw₁)]

/-- Uniform negative bound `adversarialDiagEntry ≤ -adversarialStrongMonoParam` on
`[-1, 1] × Δ^N`. -/
theorem adversarialDiagEntry_le_neg_strongMonoParam (r : ℝ) (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1) {x₂ : EuclideanSpace ℝ (Fin N)}
    (hx₂ : x₂ ∈ euclideanSimplex (Fin N)) :
    adversarialDiagEntry a bHat w₀ w₁ x₁ x₂ ≤ -adversarialStrongMonoParam r a bHat w₀ w₁ := by
  rw [adversarialDiagEntry_apply, adversarialStrongMonoParam_def, neg_le_neg_iff]
  obtain ⟨hnn, hsum1⟩ := mem_euclideanSimplex_iff.mp hx₂
  set S := insert r (⋃ n : Fin N, (fun s ↦ (bHat n * w₁) ^ 2 *
    logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + s))) *
      (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + s))))) '' Set.Icc (-1 : ℝ) 1)
  calc sInf S = ∑ n : Fin N, x₂ n * sInf S := by rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
        (csInf_le (isCompact_adversarialStrongMonoSet r a bHat w₀ w₁).bddBelow
          (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, x₁, hx₁, rfl⟩))) (hnn n)

/-- Euclidean strong monotonicity of `gamePseudogradient (adversarialPayoff ...)` on
`piLpStrategySet (adversarialStrategySet N)`. -/
theorem isStronglyMonotoneGameOn_adversarialPayoff [NeZero N] {r : ℝ} (hr : 0 < r)
    (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    IsStronglyMonotoneGameOn (piLpStrategySet (adversarialStrategySet N))
      (adversarialStrongMonoParam r a bHat w₀ w₁)
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) := by
  set η := adversarialStrongMonoParam r a bHat w₀ w₁
  set U := gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
  have hG := isContinuousConcaveGameOn_adversarialPayoff hr.le a bHat w₀ w₁
  have hconv := convex_piLpStrategySet fun i ↦ (hG.1 i).2.2
  refine ⟨adversarialStrongMonoParam_pos hr a hb w₀ hw₁, fun x hx y hy ↦ ?_⟩
  let z : ℝ → PiLp 2 (AdversarialSpace N) := fun s ↦ y + s • (x - y)
  let g : ℝ → ℝ := fun s ↦ inner ℝ (U (z s)) (x - y) + η * s * ‖x - y‖ ^ 2
  have hz_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s ∈ piLpStrategySet (adversarialStrategySet N) := by
    intro s hs; have hseg : z s = (1 - s) • y + s • x := by dsimp only [z]; module
    exact hseg ▸ hconv hy hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hgd : ∀ s : ℝ, HasDerivAt g
      (inner ℝ (adversarialJacobian r a bHat w₀ w₁ (z s) (x - y)) (x - y) +
        η * ‖x - y‖ ^ 2) s := fun s ↦ by
    have hz_d : HasDerivAt z (x - y) s :=
      ((((hasDerivAt_id s).smul_const (x - y)).const_add y).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul _ _)
    have hin_d : HasDerivAt (fun t ↦ inner ℝ (U (z t)) (x - y))
        (inner ℝ (adversarialJacobian r a bHat w₀ w₁ (z s) (x - y)) (x - y)) s := by
      simpa using ((hasFDerivAt_gamePseudogradient_adversarialPayoff r a bHat w₀ w₁
        (z s)).comp_hasDerivAt s hz_d).inner ℝ (hasDerivAt_const s (x - y))
    have hlin_d : HasDerivAt (fun t : ℝ ↦ η * t * ‖x - y‖ ^ 2) (η * ‖x - y‖ ^ 2) s := by
      simpa [mul_assoc] using ((hasDerivAt_id s).const_mul η).mul_const (‖x - y‖ ^ 2)
    exact hin_d.add hlin_d
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
    (fun s _ ↦ (hgd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hgd s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hzs := hz_mem s (interior_subset hs)
      have hd0 := adversarialDiagEntry_le_neg_strongMonoParam r a bHat w₀ w₁
        (mem_piLpStrategySet_iff.mp hzs 0) (mem_piLpStrategySet_iff.mp hzs 1)
      have hdr : η ≤ r := by
        dsimp only [η]; rw [adversarialStrongMonoParam_def]
        exact csInf_le (isCompact_adversarialStrongMonoSet r a bHat w₀ w₁).bddBelow
          (mem_insert _ _)
      have hnsq : ‖x - y‖ ^ 2 = (adversarialPerturb (x - y).ofLp) ^ 2 +
          ‖adversarialWeights (x - y).ofLp‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖adversarialPerturb (x - y).ofLp‖ ^ 2 + ‖adversarialWeights (x - y).ofLp‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs]
      rw [inner_adversarialJacobian_self, hnsq]
      nlinarith [sq_nonneg (adversarialPerturb (x - y).ofLp),
        sq_nonneg ‖adversarialWeights (x - y).ofLp‖])
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = inner ℝ (U y) (x - y) := by simp [g, z]
  have hg1 : g 1 = inner ℝ (U x) (x - y) + η * ‖x - y‖ ^ 2 := by simp [g, z]
  rw [hg0, hg1] at hanti; rw [inner_sub_left]; linarith

/-- Unique pure Nash equilibrium of `adversarialPayoff` on `adversarialStrategySet N`. -/
theorem existsUnique_isNashEquilibriumOn_adversarialPayoff [NeZero N] {r : ℝ} (hr : 0 < r)
    (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    ∃! xStar : PiLp 2 (AdversarialSpace N),
      IsNashEquilibriumOn (adversarialStrategySet N) (adversarialPayoff r a bHat w₀ w₁)
        xStar.ofLp :=
  existsUnique_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn
    (isContinuousConcaveGameOn_adversarialPayoff hr.le a bHat w₀ w₁)
    (isStronglyMonotoneGameOn_adversarialPayoff hr a hb w₀ hw₁).isStrictlyMonotoneGameOn

/-- Per-player `euclideanRegularizer` is a `1`-strongly convex mirror regularizer on
`adversarialStrategySet N`. -/
theorem isMirrorRegularizerOn_adversarial_euclidean [NeZero N] (p : Fin 2) :
    IsMirrorRegularizerOn (adversarialStrategySet N p) 1
      (euclideanRegularizer : AdversarialSpace N p → ℝ) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hreg1 := isMirrorRegularizerOn_negEntropyRegularizer (A := Fin N)
  rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with rfl | rfl
  · change IsMirrorRegularizerOn (Set.Icc (-1 : ℝ) 1) 1 (euclideanRegularizer : ℝ → ℝ)
    exact isMirrorRegularizerOn_euclideanRegularizer ⟨0, by norm_num⟩ isCompact_Icc
      (convex_Icc (-1) 1)
  · change IsMirrorRegularizerOn (euclideanSimplex (Fin N)) 1
      (euclideanRegularizer : EuclideanSpace ℝ (Fin N) → ℝ)
    exact isMirrorRegularizerOn_euclideanRegularizer hreg1.nonempty hreg1.isCompact hreg1.convex

/-- Relative strong monotonicity of `adversarialPayoff` wrt `(1 / 2) * ‖x‖ ^ 2`. -/
theorem isRelStronglyMonotoneGameOn_adversarialPayoff_euclidean [NeZero N] {r : ℝ} (hr : 0 < r)
    (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    IsRelStronglyMonotoneGameOn (piLpStrategySet (adversarialStrategySet N))
      (adversarialStrongMonoParam r a bHat w₀ w₁)
      (productRegularizer (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) := by
  have hsmooth : IsSmoothGradientOn (piLpStrategySet (adversarialStrategySet N)) 1
      (productRegularizer (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))) := by
    intro x _ y _
    have hg : ∀ z : PiLp 2 (AdversarialSpace N),
        gradient (productRegularizer
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))) z = z := fun z ↦ by
      rw [gradient_productRegularizer (fun p ↦ differentiableAt_euclideanRegularizer (z p))]
      ext p; simp [gradient_euclideanRegularizer]
    rw [hg x, hg y, one_mul]
  simpa only [div_one] using
    (isStronglyMonotoneGameOn_adversarialPayoff hr a hb w₀ hw₁).isRelStronglyMonotoneGameOn
      Subset.rfl (fun x _ ↦ differentiableAt_productRegularizer
        fun p ↦ differentiableAt_euclideanRegularizer (x p)) one_pos hsmooth

/-- Unique DMD fixed point existence for `adversarialPayoff` at every `0 < ε`. -/
theorem existsUnique_isDMDFixedPt_adversarialPayoff [NeZero N] {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    ∃! xBar : PiLp 2 (AdversarialSpace N),
      IsDMDFixedPt (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
        (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) xBar := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  have hrel := isRelStronglyMonotoneGameOn_adversarialPayoff_euclidean hr a hb w₀ hw₁
  obtain ⟨xBar, hxBar_mem, hfix⟩ := exists_isDMDFixedPt hϑ one_pos hε
    (isContinuousConcaveGameOn_adversarialPayoff hr.le a bHat w₀ w₁).2.2.2.2
  refine ⟨xBar, hfix, fun y hy ↦ eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn hϑ one_pos hε
    (by linarith [hrel.1]) hrel.isRelHypoMonotoneGameOn_neg
    ((isDMDFixedPt_iff.mp hy) ▸ productMirrorMap_mem hϑ hε _) hxBar_mem hy hfix
    (fun p ↦ differentiableAt_euclideanRegularizer (y p))
    (fun p ↦ differentiableAt_euclideanRegularizer (xBar p))⟩

/-- Zero-regularization limit `ε → 0⁺` of DMD fixed points to the unique pure Nash equilibrium. -/
theorem tendsto_adversarial_dmdFixedPt_nhdsGT_zero [NeZero N] {r : ℝ} (hr : 0 < r)
    (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : w₁ ≠ 0)
    {xBar : ℝ → PiLp 2 (AdversarialSpace N)}
    (hxBar : ∀ᶠ ε in 𝓝[>] 0, IsDMDFixedPt (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) (xBar ε))
    {xStar : PiLp 2 (AdversarialSpace N)}
    (hxStar : IsNashEquilibriumOn (adversarialStrategySet N)
      (adversarialPayoff r a bHat w₀ w₁) xStar.ofLp) :
    Tendsto xBar (𝓝[>] 0) (𝓝 xStar) := by
  have hG := isContinuousConcaveGameOn_adversarialPayoff hr.le a bHat w₀ w₁
  exact tendsto_isDMDFixedPt_nhdsGT_zero_of_isStrictlyMonotoneGameOn
    isMirrorRegularizerOn_adversarial_euclidean
    (fun i _ hx ↦ hG.concaveOn i hx) (fun i _ hx ↦ hG.differentiableAt i hx) hG.2.2.2.2
    (isStronglyMonotoneGameOn_adversarialPayoff hr a hb w₀ hw₁).isStrictlyMonotoneGameOn
    hxBar hxStar

/-- `LipschitzOnWith` regularity of `gamePseudogradient (adversarialPayoff ...)` on
`piLpStrategySet (adversarialStrategySet N)`. -/
theorem lipschitzOnWith_adversarialPseudogradient [NeZero N] (r : ℝ)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁))
      (piLpStrategySet (adversarialStrategySet N)) := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  have hconv := convex_piLpStrategySet fun p ↦ (hϑ p).convex
  set C₀ : ℝ := ∑ n : Fin N, (bHat n * w₁) ^ 2
  set C₁ : ℝ := ∑ n : Fin N, |bHat n * w₁|
  set B : ℝ := C₀ + 2 * C₁ + |r|
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨Real.toNNReal B, hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (hasFDerivAt_gamePseudogradient_adversarialPayoff r a bHat w₀ w₁
      x).hasFDerivWithinAt) (fun x hx ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal B hB_nn]
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun v ↦ ?_
  obtain ⟨hx1_nn, hx1_sum⟩ := mem_euclideanSimplex_iff.mp (mem_piLpStrategySet_iff.mp hx 1)
  have hv0 : |adversarialPerturb v.ofLp| ≤ ‖v‖ := by
    change ‖v.ofLp 0‖ ≤ ‖v‖; exact PiLp.norm_apply_le v 0
  have hv1 : ‖adversarialWeights v.ofLp‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hdiag : |adversarialDiagEntry a bHat w₀ w₁ (adversarialPerturb x.ofLp)
      (adversarialWeights x.ofLp)| ≤ C₀ := by
    rw [adversarialDiagEntry_apply, abs_neg]
    have hx1_le1 : ∀ n : Fin N, adversarialWeights x.ofLp n ≤ 1 := fun n ↦
      hx1_sum ▸ Finset.single_le_sum (fun k _ ↦ hx1_nn k) (Finset.mem_univ n)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    have hpos_term : 0 ≤ adversarialWeights x.ofLp n * ((bHat n * w₁) ^ 2 *
        logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp))) *
          (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp))))) :=
      mul_nonneg (hx1_nn n) (mul_nonneg (mul_nonneg (sq_nonneg _) (logisticSigmoid_pos _).le)
        (sub_pos.mpr (logisticSigmoid_lt_one _)).le)
    rw [abs_of_nonneg hpos_term, mul_assoc ((bHat n * w₁) ^ 2)]
    have hq := logisticSigmoid_mul_one_sub_le_quarter
      (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp)))
    have hq1 : (bHat n * w₁) ^ 2 *
        (logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp))) *
          (1 - logisticSigmoid (-bHat n * (w₀ + w₁ * (a n + adversarialPerturb x.ofLp))))) ≤
        (bHat n * w₁) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (hq.trans (by norm_num))
    exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _)
      (mul_nonneg (logisticSigmoid_pos _).le (sub_pos.mpr (logisticSigmoid_lt_one _)).le))
      (hx1_le1 n)).trans hq1
  have hm_le : ∀ n : Fin N,
      |adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n| ≤ |bHat n * w₁| :=
    fun n ↦ by
    rw [adversarialCrossTerm_apply, abs_mul,
      abs_of_pos (logisticSigmoid_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (logisticSigmoid_lt_one _).le
  have hm_norm : ‖WithLp.toLp 2 (adversarialCrossTerm a bHat w₀ w₁
      (adversarialPerturb x.ofLp))‖ ≤ C₁ := by
    have hsq : ‖WithLp.toLp 2 (adversarialCrossTerm a bHat w₀ w₁
        (adversarialPerturb x.ofLp))‖ ^ 2 ≤ C₁ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc (∑ n : Fin N, ‖adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n‖ ^ 2)
          ≤ ∑ n : Fin N, |bHat n * w₁| ^ 2 := Finset.sum_le_sum fun n _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_le n) 2
        _ ≤ C₁ ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun n _ ↦ abs_nonneg _
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hsum_cross : |∑ n : Fin N, adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n *
      adversarialWeights v.ofLp n| ≤ C₁ * ‖v‖ := by
    calc |∑ n : Fin N, adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n *
          adversarialWeights v.ofLp n|
        ≤ ∑ n : Fin N, |adversarialCrossTerm a bHat w₀ w₁ (adversarialPerturb x.ofLp) n *
            adversarialWeights v.ofLp n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin N, |bHat n * w₁| * ‖v‖ := Finset.sum_le_sum fun n _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hm_le n)
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (adversarialWeights v.ofLp) n).trans hv1)
            (abs_nonneg _) (abs_nonneg _)
      _ = C₁ * ‖v‖ := by rw [← Finset.sum_mul]
  have hJ0_bd : ‖adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖ ≤
      (C₀ + C₁) * ‖v‖ := by
    rw [Real.norm_eq_abs, adversarialJacobian_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hdiag hv0 (abs_nonneg _) (by positivity), hsum_cross]
  have hJ1_bd : ‖adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖ ≤
      (C₁ + |r|) * ‖v‖ := by
    rw [adversarialJacobian_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul hv0 hm_norm (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hv1 (abs_nonneg r)]
  have hnorm_le_add : ‖adversarialJacobian r a bHat w₀ w₁ x v‖ ≤
      ‖adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖ +
        ‖adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖ := by
    set a0 := ‖adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖
    set a1 := ‖adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp‖
    have hsq : ‖adversarialJacobian r a bHat w₀ w₁ x v‖ ^ 2 ≤ (a0 + a1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change a0 ^ 2 + a1 ^ 2 ≤ (a0 + a1) ^ 2
      nlinarith [norm_nonneg (adversarialPerturb (adversarialJacobian r a bHat w₀ w₁ x v).ofLp),
        norm_nonneg (adversarialWeights (adversarialJacobian r a bHat w₀ w₁ x v).ofLp)]
    exact (abs_le_of_sq_le_sq' hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
  calc ‖adversarialJacobian r a bHat w₀ w₁ x v‖
      ≤ (C₀ + C₁) * ‖v‖ + (C₁ + |r|) * ‖v‖ := hnorm_le_add.trans (add_le_add hJ0_bd hJ1_bd)
    _ = B * ‖v‖ := by dsimp only [B]; ring

/-- Global existence and uniqueness of the Mirror Descent trajectory for `adversarialPayoff`. -/
theorem existsUnique_adversarial_isMDSolution [NeZero N] (r : ℝ) {ε : ℝ} (γ : ℝ) (hε : 0 < ε)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) (z₀ : PiLp 2 (AdversarialSpace N)) :
    ∃! z : ℝ → PiLp 2 (AdversarialSpace N),
      z 0 = z₀ ∧ IsMDSolution (adversarialStrategySet N) ε γ
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
        (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  obtain ⟨K, hL⟩ := lipschitzOnWith_adversarialPseudogradient r a bHat w₀ w₁
  have hC := lipschitzWith_productMirrorMap hϑ one_pos hε
  have hF : LipschitzWith (‖γ‖₊ * (K * Real.toNNReal (ε * 1)⁻¹))
      (fun z ↦ γ • gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
        (productMirrorMap (adversarialStrategySet N) ε
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    have h1 := hL.dist_le_mul _ (productMirrorMap_mem hϑ hε x) _ (productMirrorMap_mem hϑ hε y)
    have h2 := hC.dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at h1 h2
    simpa only [NNReal.coe_mul, coe_nnNorm, mul_assoc] using mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))) (norm_nonneg γ)
  refine ⟨ODE.globalSolution _ hF z₀, ⟨ODE.globalSolution_zero _ hF z₀,
    by rw [isMDSolution_iff]; exact ODE.hasDerivAt_globalSolution _ hF z₀⟩,
    fun z ⟨hz0, hz⟩ ↦ hz0 ▸ ODE.eq_globalSolution _ hF (by rwa [isMDSolution_iff] at hz)⟩

/-- Global existence and uniqueness of the Discounted Mirror Descent trajectory for
`adversarialPayoff`. -/
theorem existsUnique_adversarial_isDMDSolution [NeZero N] (r : ℝ) {ε : ℝ} (γ : ℝ) (hε : 0 < ε)
    (a bHat : Fin N → ℝ) (w₀ w₁ : ℝ) (z₀ : PiLp 2 (AdversarialSpace N)) :
    ∃! z : ℝ → PiLp 2 (AdversarialSpace N),
      z 0 = z₀ ∧ IsDMDSolution (adversarialStrategySet N) ε γ
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
        (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  obtain ⟨K, hL⟩ := lipschitzOnWith_adversarialPseudogradient r a bHat w₀ w₁
  have hC := lipschitzWith_productMirrorMap hϑ one_pos hε
  have hU : LipschitzWith (K * Real.toNNReal (ε * 1)⁻¹)
      (fun z ↦ gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
        (productMirrorMap (adversarialStrategySet N) ε
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hL.dist_le_mul _ (productMirrorMap_mem hϑ hε x) _ (productMirrorMap_mem hϑ hε y)
    simpa only [NNReal.coe_mul, mul_assoc] using
      h1.trans (mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (NNReal.coe_nonneg _))
  have hF : LipschitzWith (‖γ‖₊ * (1 + K * Real.toNNReal (ε * 1)⁻¹))
      (fun z ↦ γ • (-z + gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
        (productMirrorMap (adversarialStrategySet N) ε
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) z))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    set gx := gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
      (productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) x)
    set gy := gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)
      (productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) y)
    have hsub : -x + gx - (-y + gy) = -(x - y) + (gx - gy) := by abel
    have hUxy : ‖gx - gy‖ ≤ ((K : ℝ) * (Real.toNNReal (ε * 1)⁻¹ : ℝ)) * ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_mul] using hU.dist_le_mul x y
    have htri : ‖-x + gx - (-y + gy)‖ ≤
        (1 + (K : ℝ) * (Real.toNNReal (ε * 1)⁻¹ : ℝ)) * ‖x - y‖ := by
      rw [hsub]
      calc ‖-(x - y) + (gx - gy)‖ ≤ ‖-(x - y)‖ + ‖gx - gy‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖gx - gy‖ := by rw [norm_neg]
        _ ≤ ‖x - y‖ + ((K : ℝ) * (Real.toNNReal (ε * 1)⁻¹ : ℝ)) * ‖x - y‖ :=
            add_le_add_right hUxy _
        _ = (1 + (K : ℝ) * (Real.toNNReal (ε * 1)⁻¹ : ℝ)) * ‖x - y‖ := by ring
    calc ‖γ‖ * ‖-x + gx - (-y + gy)‖
        ≤ ‖γ‖ * ((1 + (K : ℝ) * (Real.toNNReal (ε * 1)⁻¹ : ℝ)) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg γ)
      _ = ↑(‖γ‖₊ * (1 + K * Real.toNNReal (ε * 1)⁻¹)) * ‖x - y‖ := by
          push_cast; rw [mul_assoc]
  refine ⟨ODE.globalSolution _ hF z₀, ⟨ODE.globalSolution_zero _ hF z₀,
    by rw [isDMDSolution_iff]; exact ODE.hasDerivAt_globalSolution _ hF z₀⟩,
    fun z ⟨hz0, hz⟩ ↦ hz0 ▸ ODE.eq_globalSolution _ hF (by rwa [isDMDSolution_iff] at hz)⟩

/-- Euclidean distance convergence rate along Mirror Descent on guarded interior trajectories. -/
theorem adversarial_md_rate_euclidean [NeZero N] {r ε γ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hγ : 0 < γ) (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ≠ 0) {z : ℝ → PiLp 2 (AdversarialSpace N)}
    (hz : IsMDSolution (adversarialStrategySet N) ε γ
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z)
    {xStar zStar : PiLp 2 (AdversarialSpace N)}
    (hrest : IsMDRestPoint (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) xStar zStar)
    {t : ℝ} (ht : 0 ≤ t)
    (hx_int : ∀ s ∈ Set.Icc 0 t,
      productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z s) ∈
        intrinsicInterior ℝ (piLpStrategySet (adversarialStrategySet N))) :
    ‖xStar - productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z t)‖ ≤
      Real.sqrt (Real.exp (-(γ * adversarialStrongMonoParam r a bHat w₀ w₁ * ε⁻¹ * t)) *
        ∑ p, ‖xStar p - productMirrorMap (adversarialStrategySet N) ε
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z 0) p‖ ^ 2) := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  exact md_rate_euclidean (fun p ↦ (hϑ p).nonempty) (fun p ↦ (hϑ p).isCompact)
    (fun p ↦ (hϑ p).convex) hε hγ
    (isRelStronglyMonotoneGameOn_adversarialPayoff_euclidean hr a hb w₀ hw₁) hz hrest
    (hrest.2 ▸ productMirrorMap_mem hϑ hε zStar) ht
    fun s hs ↦ ⟨productMirrorMap_mem hϑ hε (z s), hx_int s hs⟩

/-- Accelerated exponential squared-norm rate along Discounted Mirror Descent on guarded interior
trajectories, with rate exponent strictly exceeding the MD rate exponent. -/
theorem adversarial_dmd_rate_interior [NeZero N] {r ε γ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hγ : 0 < γ) (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ≠ 0) {z : ℝ → PiLp 2 (AdversarialSpace N)}
    (hz : IsDMDSolution (adversarialStrategySet N) ε γ
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z)
    {xBar : PiLp 2 (AdversarialSpace N)}
    (hfix : IsDMDFixedPt (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) xBar)
    {t : ℝ} (ht : 0 ≤ t)
    (hx_int : ∀ s ∈ Set.Icc 0 t,
      productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z s) ∈
        intrinsicInterior ℝ (piLpStrategySet (adversarialStrategySet N))) :
    ‖xBar - productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z t)‖ ^ 2 ≤
      Real.exp (-(γ * (ε + adversarialStrongMonoParam r a bHat w₀ w₁) * ε⁻¹ * t)) *
        ‖xBar - productMirrorMap (adversarialStrategySet N) ε
          (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z 0)‖ ^ 2 ∧
      γ * adversarialStrongMonoParam r a bHat w₀ w₁ * ε⁻¹ <
        γ * (ε + adversarialStrongMonoParam r a bHat w₀ w₁) * ε⁻¹ := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  have hbd := dmd_rate_norm_sq_of_isRelStronglyMonotoneGameOn hϑ one_pos hε hγ
    (isRelStronglyMonotoneGameOn_adversarialPayoff_euclidean hr a hb w₀ hw₁) hz hfix
    ((isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε _)
    (fun p ↦ differentiableAt_euclideanRegularizer (xBar p)) ht
    (fun s hs ↦ ⟨productMirrorMap_mem hϑ hε (z s), hx_int s hs⟩)
    (fun _ _ _ ↦ differentiableAt_euclideanRegularizer _)
  rw [bregmanDivergence_productRegularizer_eq_sum
    (fun _ ↦ differentiableAt_euclideanRegularizer _)] at hbd
  simp_rw [bregmanDivergence_euclideanRegularizer, ← Finset.mul_sum, sub_zero,
    ← PiLp.sub_apply, ← PiLp.norm_sq_eq_of_L2] at hbd
  exact ⟨by linarith, by simpa only [sub_neg_eq_add] using
    dmd_rate_exponent_gt_md_rate_exponent hε hγ (adversarialStrongMonoParam r a bHat w₀ w₁)⟩

/-- Unconditional global squared-norm exponential decay along Discounted Mirror Descent for all
`t ≥ 0` and all initial states `z 0`, without interiority guards. -/
theorem adversarial_dmd_rate_unconditional [NeZero N] {r ε γ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hγ : 0 < γ) (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ≠ 0) {z : ℝ → PiLp 2 (AdversarialSpace N)}
    (hz : IsDMDSolution (adversarialStrategySet N) ε γ
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z)
    {xBar : PiLp 2 (AdversarialSpace N)}
    (hfix : IsDMDFixedPt (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xBar - productMirrorMap (adversarialStrategySet N) ε
        (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z t)‖ ^ 2 ≤
      2 * ε⁻¹ * Real.exp (-(γ * t)) * ∑ p, bregmanDivergence
        (mirrorConj (adversarialStrategySet N p) ε
          (euclideanRegularizer : AdversarialSpace N p → ℝ))
        (z 0 p) (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁) xBar p) := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  have hrel0 := (isStronglyMonotoneGameOn_adversarialPayoff hr a hb w₀ hw₁).isMerelyMonotoneGameOn
    |>.isRelHypoMonotoneGameOn_zero
      (productRegularizer (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)))
  have hbd := dmd_rate_norm_sq_of_nonneg_hypo hϑ one_pos hε hγ le_rfl hε hrel0 hz hfix
    ((isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε _)
    (fun _ x ↦ differentiableAt_euclideanRegularizer x) ht
    (fun s _ ↦ productMirrorMap_mem hϑ hε (z s))
  rwa [one_mul, show γ * (ε - 0) * ε⁻¹ * t = γ * t by field_simp [hε.ne']; ring] at hbd

/-- Unconditional global asymptotic convergence `productMirrorMap ... (z t) → xBar` along DMD. -/
theorem adversarial_dmd_tendsto_unconditional [NeZero N] {r ε γ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hγ : 0 < γ) (a : Fin N → ℝ) {bHat : Fin N → ℝ} (hb : ∀ n, bHat n ≠ 0) (w₀ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ≠ 0) {z : ℝ → PiLp 2 (AdversarialSpace N)}
    (hz : IsDMDSolution (adversarialStrategySet N) ε γ
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) z)
    {xBar : PiLp 2 (AdversarialSpace N)}
    (hfix : IsDMDFixedPt (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ))
      (gamePseudogradient (adversarialPayoff r a bHat w₀ w₁)) xBar) :
    Tendsto (fun t ↦ productMirrorMap (adversarialStrategySet N) ε
      (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)) (z t)) atTop (𝓝 xBar) := by
  have hϑ := isMirrorRegularizerOn_adversarial_euclidean (N := N)
  have hrel0 := (isStronglyMonotoneGameOn_adversarialPayoff hr a hb w₀ hw₁).isMerelyMonotoneGameOn
    |>.isRelHypoMonotoneGameOn_zero
      (productRegularizer (fun p ↦ (euclideanRegularizer : AdversarialSpace N p → ℝ)))
  exact dmd_tendsto_of_nonneg_hypo hϑ one_pos hε hγ le_rfl hε hrel0 hz hfix
    ((isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε _)
    (fun _ x ↦ differentiableAt_euclideanRegularizer x)
    (fun s _ ↦ productMirrorMap_mem hϑ hε (z s))

end MonotonicityAndRates

/-! ### Concrete Ten-Example Linearly Separable Dataset Instantiation -/

/-- Illustrative synthetic sorted ten-example scalar feature vector `a : Fin 10 → ℝ` linearly
separated by `w = (8484 / 10000, 8947 / 10000)` (representing the qualitative adversarial dataset
structure without relying on an unpublished random seed). -/
noncomputable def adversarialTenFeatures : Fin 10 → ℝ :=
  ![-18 / 5, -5 / 2, -21 / 10, -13 / 10, -11 / 10,
    -68 / 100, -62 / 100, 28 / 100, 138 / 100, 275 / 100]

/-- True binary labels `b : Fin 10 → ℝ` in `{-1, 1}` for `adversarialTenFeatures`. -/
noncomputable def adversarialTenLabels : Fin 10 → ℝ := ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1]

/-- Flipped adversarial target labels `bHat = -b : Fin 10 → ℝ` in `{1, -1}`. -/
noncomputable def adversarialTenTargets : Fin 10 → ℝ := ![1, 1, 1, 1, 1, -1, -1, -1, -1, -1]

/-- Initial dual state `z(0) = (1, uniformSimplexCenter 10)`. -/
noncomputable def adversarialTenInitDual : PiLp 2 (AdversarialSpace 10) :=
  WithLp.toLp 2 (GameTheory.twoPlayerProfile (1 : ℝ) (uniformSimplexCenter 10))

/-- Joint concrete case-study verification for `N = 10`, `r = 10`, `γ = 1`, `ε = 1 / 10`,
`w = (8484 / 10000, 8947 / 10000)`, and `z(0) = (1, 1 / 10)`: sorted linearly separable dataset,
simultaneous misclassification of examples `5` and `6` under both `-352 / 1000` and `-487 / 1000`,
strictly positive strong monotonicity modulus, potential-freeness, unique pure NE and DMD fixed
point, global MD/DMD trajectories, and unconditional DMD convergence. -/
theorem adversarial_tenSample_case_study :
    StrictMono adversarialTenFeatures ∧
      (∀ n : Fin 10, (adversarialTenLabels n = -1 ∨ adversarialTenLabels n = 1) ∧
        adversarialTenTargets n = -adversarialTenLabels n ∧
        0 < adversarialTenLabels n *
          ((8484 / 10000 : ℝ) + (8947 / 10000 : ℝ) * adversarialTenFeatures n)) ∧
      ((8484 / 10000 : ℝ) + (8947 / 10000 : ℝ) * (adversarialTenFeatures 5 - 352 / 1000) < 0 ∧
        (8484 / 10000 : ℝ) + (8947 / 10000 : ℝ) * (adversarialTenFeatures 6 - 352 / 1000) < 0 ∧
        (8484 / 10000 : ℝ) + (8947 / 10000 : ℝ) * (adversarialTenFeatures 5 - 487 / 1000) < 0 ∧
        (8484 / 10000 : ℝ) + (8947 / 10000 : ℝ) * (adversarialTenFeatures 6 - 487 / 1000) < 0) ∧
      0 < adversarialStrongMonoParam 10 adversarialTenFeatures adversarialTenTargets
        (8484 / 10000) (8947 / 10000) ∧
      (¬ ∃ Φ : (∀ k, AdversarialSpace 10 k) → ℝ,
        IsExactPotentialOn (adversarialStrategySet 10)
          (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000)) Φ) ∧
      (∃! xStar : PiLp 2 (AdversarialSpace 10),
        IsNashEquilibriumOn (adversarialStrategySet 10)
          (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000)) xStar.ofLp) ∧
      (∃! xBar : PiLp 2 (AdversarialSpace 10),
        IsDMDFixedPt (adversarialStrategySet 10) (1 / 10)
          (fun p ↦ (euclideanRegularizer : AdversarialSpace 10 p → ℝ))
          (gamePseudogradient (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000))) xBar) ∧
      (∃ zMD zDMD : ℝ → PiLp 2 (AdversarialSpace 10),
        zMD 0 = adversarialTenInitDual ∧ zDMD 0 = adversarialTenInitDual ∧
        IsMDSolution (adversarialStrategySet 10) (1 / 10) 1
          (fun p ↦ (euclideanRegularizer : AdversarialSpace 10 p → ℝ))
          (gamePseudogradient (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000))) zMD ∧
        IsDMDSolution (adversarialStrategySet 10) (1 / 10) 1
          (fun p ↦ (euclideanRegularizer : AdversarialSpace 10 p → ℝ))
          (gamePseudogradient (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000))) zDMD ∧
        ∀ xBar, IsDMDFixedPt (adversarialStrategySet 10) (1 / 10)
          (fun p ↦ (euclideanRegularizer : AdversarialSpace 10 p → ℝ))
          (gamePseudogradient (adversarialPayoff 10 adversarialTenFeatures adversarialTenTargets
            (8484 / 10000) (8947 / 10000))) xBar →
          Tendsto (fun t ↦ productMirrorMap (adversarialStrategySet 10) (1 / 10)
            (fun p ↦ (euclideanRegularizer : AdversarialSpace 10 p → ℝ)) (zDMD t))
            atTop (𝓝 xBar)) := by
  have hb_ne : ∀ n : Fin 10, adversarialTenTargets n ≠ 0 := by
    intro n; fin_cases n <;> norm_num [adversarialTenTargets]
  have hr : (0 : ℝ) < 10 := by norm_num
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hw₁ : (8947 / 10000 : ℝ) ≠ 0 := by norm_num
  obtain ⟨zMD, ⟨hzMD0, hzMD⟩, _⟩ := existsUnique_adversarial_isMDSolution 10 1 hε
    adversarialTenFeatures adversarialTenTargets (8484 / 10000) (8947 / 10000)
    adversarialTenInitDual
  obtain ⟨zDMD, ⟨hzDMD0, hzDMD⟩, _⟩ := existsUnique_adversarial_isDMDSolution 10 1 hε
    adversarialTenFeatures adversarialTenTargets (8484 / 10000) (8947 / 10000)
    adversarialTenInitDual
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> norm_num [adversarialTenFeatures],
    fun n ↦ by fin_cases n <;>
      norm_num [adversarialTenLabels, adversarialTenTargets, adversarialTenFeatures],
    by norm_num [adversarialTenFeatures],
    adversarialStrongMonoParam_pos hr adversarialTenFeatures hb_ne _ hw₁,
    not_exists_isExactPotentialOn_adversarialPayoff_of_opposite_signs 10 adversarialTenFeatures
      adversarialTenTargets (8484 / 10000) hw₁ (i := 0) (j := 5)
      (by norm_num [adversarialTenTargets]) (by norm_num [adversarialTenTargets]),
    existsUnique_isNashEquilibriumOn_adversarialPayoff hr adversarialTenFeatures hb_ne _ hw₁,
    existsUnique_isDMDFixedPt_adversarialPayoff hr hε adversarialTenFeatures hb_ne _ hw₁,
    zMD, zDMD, hzMD0, hzDMD0, hzMD, hzDMD,
    fun _ hfix ↦ adversarial_dmd_tendsto_unconditional hr hε one_pos adversarialTenFeatures
      hb_ne _ hw₁ hzDMD hfix⟩

end Papers.arxiv_2011_10682

end
