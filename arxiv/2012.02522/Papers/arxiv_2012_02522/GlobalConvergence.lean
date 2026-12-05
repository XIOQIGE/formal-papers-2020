module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02522.DescentRecurrence

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Global Convergence and Strong Iterate Convergence for ISQA

Global objective-value convergence rates, subproblem decrease bounds, and strong iterate
convergence in arbitrary real Hilbert spaces for inexact successive quadratic approximation
(`arXiv:2012.02522v5`), proved under standard Lean axioms.

## Main declarations

- `thm_rate_step_lower_bound`, `objGap_antitone`, `mem_levelSet_of_isqa`: uniform backtracking
  step-size lower bound, objective monotonicity, and level-set invariance for ISQA.
- `quadApproxMinVal_le_sharpness`, `thm_rate_part1`, `thm_rate_part2`, `thm_rate_part3`:
  sharpness subproblem bound and objective-gap convergence rates across `θ ∈ (1/2, 1]`,
  `θ = 1/2`, and `θ ∈ [0, 1/2)`.
- `lemma_p`: upper bounds on subproblem suboptimality and optimal decrease without convexity of `f`.
- `thm_iterate`: strong convergence of ISQA iterates to a minimizer in any real Hilbert space for
  sharpness exponent `θ ∈ (1/4, 1]`.

## Source correspondence

Anchored to `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`):
-  (`vmmanifold-arxiv.tex:1244–1299`), :
  `thm_rate_step_lower_bound`, `thm_rate_part1`, `thm_rate_part2`, `thm_rate_part3`.
-  (`vmmanifold-arxiv.tex:2446–2464`): `lemma_p`.
-  (`vmmanifold-arxiv.tex:1221–1232`), : `thm_iterate`.

## Source notes

Statement repairs for `arXiv:2012.02522v5`:
1. In  part 3 (, `vmmanifold-arxiv.tex:1283–1296`), the
   printed inequality drops the descent constant `c = (1 - η) γ ζ² / (2 M)`, divides by
   `δ_{t₀}` on the left, and states the unanchored bound at `t = t₀` where the sum vanishes;
   `thm_rate_part3` proves the sharp anchored bound for `t ≥ t₀` and unanchored bound with `c`
   for `t > t₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Section 2: ISQA Descent, Backtracking Step Lower Bound, and Sharpness Rates -/

section ISQARate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {H : ℕ → E →L[ℝ] E} {x p : ℕ → E} {α : ℕ → ℝ}
  {L m M_H γ β η ζ ξ θ : ℝ}

omit [CompleteSpace E] in
private lemma isqa_one_step_objGap (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hβ0 : 0 < β)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) (t : ℕ) :
    objGap f ψ (x (t + 1)) - objGap f ψ (x t) ≤
      α t * γ * (1 - η) * quadApproxMinVal grad ψ (H t) (x t) := by
  have harm := (hbt t).satisfiesArmijo.compositeObj_le hψ; rw [← hstep t] at harm
  have hmul := mul_le_mul_of_nonneg_left (hinex t).quadApproxReal_le
    (mul_nonneg hγ0.le ((hbt t).pos hβ0).le)
  rw [objGap_apply, objGap_apply]; linarith

/-- Uniform positive lower bound `min 1 (β * m / L) ≤ α t` for ISQA backtracking step sizes. -/
theorem thm_rate_step_lower_bound (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L)
    (hψ : IsGammaZero ψ) (hm : 0 < m) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t)) :
    0 < min 1 (β * m / L) ∧ ∀ t, min 1 (β * m / L) ≤ α t := by
  refine ⟨lt_min zero_lt_one (by positivity), fun t ↦ ?_⟩
  have hmem := satisfiesMultiplicativeInexact_iff.mp (hinex t)
  have hQ_np : quadApproxReal grad ψ (H t) (x t) (p t) ≤ 0 :=
    (hinex t).quadApproxReal_le.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (quadApproxMinVal_nonpos (grad := grad) hψ (hH t) hmem.1))
  exact isBacktrackingStep_ge hf_smooth hL hψ (hH t) hγ1.le hβ0 hβ1 hmem.1 hmem.2.1 hQ_np (hbt t)

/-- The optimality gap `t ↦ objGap f ψ (x t)` is antitone along an ISQA sequence. -/
theorem objGap_antitone (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hβ0 : 0 < β) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) :
    Antitone (fun t ↦ objGap f ψ (x t)) := antitone_nat_of_succ_le fun t ↦ by
  have h1 := isqa_one_step_objGap hψ hγ0 hβ0 hinex hbt hstep t
  have hQ_np := quadApproxMinVal_nonpos (grad := grad) hψ (hH t)
    (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1
  have hα_pos : 0 < α t := (hbt t).pos hβ0; have h1η : 0 < 1 - η := by linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ α t * γ * (1 - η) by positivity) hQ_np]

/-- Sublevel-set invariance along an ISQA sequence starting inside `levelSet f ψ ξ`. -/
theorem mem_levelSet_of_isqa (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hβ0 : 0 < β) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) (hx0 : x 0 ∈ levelSet f ψ ξ) :
    ∀ t, x t ∈ levelSet f ψ ξ := fun t ↦
  mem_levelSet_iff.mpr ⟨(satisfiesMultiplicativeInexact_iff.mp (hinex t)).1,
    (objGap_antitone hψ hγ0 hβ0 hη1 hH hinex hbt hstep (Nat.zero_le t)).trans
      (mem_levelSet_iff.mp hx0).2⟩

/-- Sharpness-based upper bound on the quadratic subproblem optimal value `Q_{H₀}*(z)` on
`levelSet f ψ ξ`. -/
theorem quadApproxMinVal_le_sharpness (hΩ : (solutionSet f ψ).Nonempty)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsGammaZero ψ) {H₀ : E →L[ℝ] E} {m₀ M₀ : ℝ}
    (hH₀ : MonotoneOperator.IsMetricOperator H₀ m₀ M₀) (hM₀ : 0 ≤ M₀)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) {z : E} (hz : z ∈ levelSet f ψ ξ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    quadApproxMinVal grad ψ H₀ z ≤
      -lam * objGap f ψ z + lam ^ 2 * M₀ * (objGap f ψ z) ^ (2 * θ) / (2 * ζ ^ 2) := by
  rcases satisfiesSharpness_iff.mp hsharp with ⟨hζ, _, hbound⟩
  have hz_top : ψ z ≠ ⊤ := (mem_levelSet_iff.mp hz).1
  have hQ := quadApproxMinVal_le_infDist_upper (grad := grad) hf_conv hf_smooth.hasFDerivAt
    hψ hH₀ hΩ hz_top hlam
  have hsh := hbound z hz
  have hdist_sq : Metric.infDist z (solutionSet f ψ) ^ 2 ≤ (objGap f ψ z) ^ (2 * θ) / ζ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hζ)]
    have h1 : 0 ≤ ζ * Metric.infDist z (solutionSet f ψ) := mul_nonneg hζ.le Metric.infDist_nonneg
    have h2 : 0 ≤ (objGap f ψ z) ^ θ := Real.rpow_nonneg (objGap_nonneg hψ hΩ hz_top) θ
    have hrpow : ((objGap f ψ z) ^ θ) ^ 2 = (objGap f ψ z) ^ (2 * θ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (objGap_nonneg hψ hΩ hz_top), mul_comm]
    nlinarith [show (ζ * Metric.infDist z (solutionSet f ψ)) ^ 2 =
      Metric.infDist z (solutionSet f ψ) ^ 2 * ζ ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hdist_sq (show 0 ≤ (lam ^ 2 / 2) * M₀ by positivity)
  have heq : (lam ^ 2 / 2) * M₀ * ((objGap f ψ z) ^ (2 * θ) / ζ ^ 2) =
      lam ^ 2 * M₀ * (objGap f ψ z) ^ (2 * θ) / (2 * ζ ^ 2) := by ring
  linarith

private lemma isqa_improve_of_sharp (hΩ : (solutionSet f ψ).Nonempty)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f grad)
    (hψ : IsGammaZero ψ) (hγ0 : 0 < γ) (hβ0 : 0 < β) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H) (hM : 0 ≤ M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hlev : ∀ t, x t ∈ levelSet f ψ ξ)
    (t : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    objGap f ψ (x (t + 1)) - objGap f ψ (x t) ≤ α t * γ * (1 - η) *
      (-lam * objGap f ψ (x t) + lam ^ 2 * M_H * (objGap f ψ (x t)) ^ (2 * θ) / (2 * ζ ^ 2)) := by
  have hα : 0 < α t := (hbt t).pos hβ0; have h1η : 0 < 1 - η := by linarith
  exact (isqa_one_step_objGap hψ hγ0 hβ0 hinex hbt hstep t).trans <| mul_le_mul_of_nonneg_left
    (quadApproxMinVal_le_sharpness hΩ hf_conv hf_smooth hψ (hH t) hM hsharp (hlev t) hlam)
    (by positivity)

/-- Two-phase linear convergence rate of ISQA when the sharpness exponent satisfies
`θ ∈ (1/2, 1]` and `x 0 ∈ levelSet f ψ ξ`. -/
theorem thm_rate_part1 (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hψ : IsGammaZero ψ)
    (hm : 0 < m) (hmM : m ≤ M_H) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (_hη0 : 0 ≤ η) (hη1 : η < 1) (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hx0 : x 0 ∈ levelSet f ψ ξ)
    (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    (∀ t, (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) < objGap f ψ (x t) →
      objGap f ψ (x (t + 1)) ≤
        objGap f ψ (x t) * (1 - (1 - η) * α t * γ * ζ ^ 2 * ξ ^ (1 - 2 * θ) / (2 * M_H))) ∧
    ∃ t₀ : ℕ, objGap f ψ (x t₀) ≤ (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) ∧
      (∀ j < t₀, (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) < objGap f ψ (x j)) ∧
      ∀ t ≥ t₀, objGap f ψ (x (t + 1)) ≤ objGap f ψ (x t) * (1 - (1 - η) * α t * γ / 2) := by
  have hM : 0 < M_H := hm.trans_le hmM
  have ⟨hαBar_pos, hα_ge⟩ :=
    thm_rate_step_lower_bound hf_smooth hL hψ hm hγ1 hβ0 hβ1 hη1 hH hinex hbt
  have hlev := mem_levelSet_of_isqa hψ hγ0 hβ0 hη1 hH hinex hbt hstep hx0
  exact abstract_rate_gt_half (satisfiesSharpness_iff.mp hsharp).1
    (satisfiesSharpness_iff.mp hsharp).2.1 hM hγ0 hη1 hαBar_pos hθ
    (fun t ↦ objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1)
    (fun _ ↦ le_rfl) (objGap_antitone hψ hγ0 hβ0 hη1 hH hinex hbt hstep)
    (fun t ↦ (mem_levelSet_iff.mp (hlev t)).2) hα_ge
    (fun t _ hlam ↦ isqa_improve_of_sharp hΩ hf_conv hf_smooth hψ hγ0 hβ0 hη1 hH hM.le
      hinex hbt hstep hsharp hlev t hlam)

/-- Global Q-linear convergence rate of ISQA when the sharpness exponent is `θ = 1/2` and
`x 0 ∈ levelSet f ψ ξ`. -/
theorem thm_rate_part2 (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hψ : IsGammaZero ψ)
    (hγ0 : 0 < γ) (hβ0 : 0 < β) (hη1 : η < 1)
    (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t)
    (hsharp : SatisfiesSharpness f ψ ζ ξ (1 / 2)) (hx0 : x 0 ∈ levelSet f ψ ξ) :
    (∀ t, objGap f ψ (x (t + 1)) ≤ objGap f ψ (x t) * (1 - (1 - η) * α t * γ *
      (if ζ ^ 2 ≤ ‖H t‖ then ζ ^ 2 / (2 * ‖H t‖) else 1 - ‖H t‖ / (2 * ζ ^ 2)))) ∧
    (∀ t, 0 < objGap f ψ (x t) → objGap f ψ (x (t + 1)) / objGap f ψ (x t) ≤
      1 - (1 - η) * α t * γ *
        (if ζ ^ 2 ≤ ‖H t‖ then ζ ^ 2 / (2 * ‖H t‖) else 1 - ‖H t‖ / (2 * ζ ^ 2))) := by
  have hlev := mem_levelSet_of_isqa hψ hγ0 hβ0 hη1 hH hinex hbt hstep hx0
  exact abstract_rate_eq_half (satisfiesSharpness_iff.mp hsharp).1 hγ0 hη1
    (fun t ↦ objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1)
    (fun t ↦ ((hbt t).pos hβ0).le) (fun t ↦ norm_nonneg (H t)) fun t lam hlam ↦ by
      have hα : 0 < α t := (hbt t).pos hβ0; have h1η : 0 < 1 - η := by linarith
      have hQ : quadApproxMinVal grad ψ (H t) (x t) ≤
          -lam * objGap f ψ (x t) + lam ^ 2 * ‖H t‖ * objGap f ψ (x t) / (2 * ζ ^ 2) := by
        simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using quadApproxMinVal_le_sharpness hΩ
          hf_conv hf_smooth hψ (isMetricOperator_opNorm (hH t)) (norm_nonneg (H t)) hsharp
          (hlev t) hlam
      exact (isqa_one_step_objGap hψ hγ0 hβ0 hinex hbt hstep t).trans
        (mul_le_mul_of_nonneg_left hQ (by positivity))

/-- Two-phase linear-then-sublinear convergence rate of ISQA when the sharpness exponent
satisfies `θ ∈ [0, 1/2)` and `x 0 ∈ levelSet f ψ ξ`, giving both the anchored bound for `t ≥ t₀`
and the unanchored bound with the sharp descent factor for `t > t₀`. -/
theorem thm_rate_part3 (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hψ : IsGammaZero ψ)
    (hm : 0 < m) (hmM : m ≤ M_H) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (_hη0 : 0 ≤ η) (hη1 : η < 1) (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hx0 : x 0 ∈ levelSet f ψ ξ)
    (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∀ t, (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) < objGap f ψ (x t) →
      objGap f ψ (x (t + 1)) ≤ objGap f ψ (x t) * (1 - (1 - η) * α t * γ / 2)) ∧
    ∃ t₀ : ℕ, objGap f ψ (x t₀) ≤ (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) ∧
      (∀ j < t₀, (ζ ^ 2 / M_H) ^ (1 / (2 * θ - 1)) < objGap f ψ (x j)) ∧
      (∀ t ≥ t₀, objGap f ψ (x t) ≤ objGap f ψ (x t₀) *
        (1 + (1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) *
          (objGap f ψ (x t₀)) ^ (1 - 2 * θ) * ∑ i ∈ Finset.Ico t₀ t, α i) ^
          (-(1 / (1 - 2 * θ)))) ∧
      ∀ t > t₀,
        objGap f ψ (x t) ≤ ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) *
          ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / (1 - 2 * θ))) ∧
        ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) *
          ∑ i ∈ Finset.Ico t₀ t, α i) ^ (-(1 / (1 - 2 * θ))) ≤
        ((1 - 2 * θ) * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) *
          ((t - t₀ : ℕ) : ℝ) * min 1 (β * m / L)) ^ (-(1 / (1 - 2 * θ))) := by
  have hM : 0 < M_H := hm.trans_le hmM
  have ⟨hαBar_pos, hα_ge⟩ :=
    thm_rate_step_lower_bound hf_smooth hL hψ hm hγ1 hβ0 hβ1 hη1 hH hinex hbt
  have hlev := mem_levelSet_of_isqa hψ hγ0 hβ0 hη1 hH hinex hbt hstep hx0
  exact abstract_rate_lt_half (satisfiesSharpness_iff.mp hsharp).1 hM hγ0 hη1 hαBar_pos hθ
    (fun t ↦ objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1)
    (fun _ ↦ le_rfl) (objGap_antitone hψ hγ0 hβ0 hη1 hH hinex hbt hstep) hα_ge
    (fun t _ hlam ↦ isqa_improve_of_sharp hΩ hf_conv hf_smooth hψ hγ0 hβ0 hη1 hH hM.le
      hinex hbt hstep hsharp hlev t hlam)

end ISQARate

/-! ### Section 3: Subproblem Model Bounds and Strong Global Iterate Convergence -/

section GlobalIterate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {H : ℕ → E →L[ℝ] E} {x p : ℕ → E} {α : ℕ → ℝ}
  {L m M_H γ β η ζ ξ θ : ℝ}

/-- Bounds relating the quadratic subproblem gap `Q_H(p^t; x^t) - Q_H*(x^t)` and optimal decrease
`-Q_H*(x^t)` to the optimality gap `objGap f ψ (x t)`, requiring no convexity assumption on `f`. -/
theorem lemma_p (hΩ : (solutionSet f ψ).Nonempty)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hψ : IsGammaZero ψ)
    (hm : 0 < m) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) :
    ∀ t : ℕ,
      quadApproxReal grad ψ (H t) (x t) (p t) - quadApproxMinVal grad ψ (H t) (x t) ≤
        η * objGap f ψ (x t) / (γ * min 1 (β * m / L) * (1 - η)) ∧
      -quadApproxMinVal grad ψ (H t) (x t) ≤
        objGap f ψ (x t) / (γ * min 1 (β * m / L) * (1 - η)) := by
  have ⟨hαBar_pos, hα_ge⟩ :=
    thm_rate_step_lower_bound hf_smooth hL hψ hm hγ1 hβ0 hβ1 hη1 hH hinex hbt
  set αBar := min 1 (β * m / L); have h1η : 0 < 1 - η := by linarith
  have hden_pos : 0 < γ * αBar * (1 - η) := by positivity
  intro t
  set Qhat := quadApproxReal grad ψ (H t) (x t) (p t)
  set Qstar := quadApproxMinVal grad ψ (H t) (x t)
  have hmem := satisfiesMultiplicativeInexact_iff.mp (hinex t)
  have hmem1 := satisfiesMultiplicativeInexact_iff.mp (hinex (t + 1))
  have hQ_le : Qhat ≤ (1 - η) * Qstar := (hinex t).quadApproxReal_le
  have hQhat_np : Qhat ≤ 0 := hQ_le.trans (mul_nonpos_of_nonneg_of_nonpos h1η.le
    (quadApproxMinVal_nonpos (grad := grad) hψ (hH t) hmem.1))
  have harm := (hbt t).satisfiesArmijo.compositeObj_le hψ; rw [← hstep t] at harm
  have hgap_next_nn : 0 ≤ objGap f ψ (x (t + 1)) := objGap_nonneg hψ hΩ hmem1.1
  have hdesc : -γ * α t * Qhat ≤ objGap f ψ (x t) := by
    rw [objGap_apply] at hgap_next_nn ⊢; linarith
  have hαt_ge : γ * αBar * (-Qhat) ≤ objGap f ψ (x t) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_ge t) hγ0.le)
      (show 0 ≤ -Qhat by linarith); linarith
  refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (le_div_iff₀ hden_pos).mpr ?_⟩
  · have h1 : (1 - η) * (Qhat - Qstar) ≤ η * (-Qhat) := by
      have := mul_le_mul_of_nonneg_left hmem.2.2 h1η.le
      have := mul_le_mul_of_nonneg_left (show -(1 - η) * Qstar ≤ -Qhat by linarith) hη0; linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ * αBar by positivity)
    have := mul_le_mul_of_nonneg_left hαt_ge hη0; linarith
  · have := mul_le_mul_of_nonneg_left (show (1 - η) * (-Qstar) ≤ -Qhat by linarith)
      (show 0 ≤ γ * αBar by positivity); linarith

private lemma isqa_step_norm_le_sqrt_objGap (hΩ : (solutionSet f ψ).Nonempty)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hψ : IsGammaZero ψ)
    (hm : 0 < m) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ‖x (t + 1) - x t‖ ≤ C * Real.sqrt (objGap f ψ (x t)) := by
  set αBar := min 1 (β * m / L); have hαBar : 0 < αBar := lt_min zero_lt_one (by positivity)
  have h1η : 0 < 1 - η := by linarith
  set D := γ * αBar * (1 - η); have hD : 0 < D := by positivity
  set C := Real.sqrt (2 / m) * (Real.sqrt (η / D) + Real.sqrt (1 / D))
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  obtain ⟨hdiff_le, hneg_le⟩ :=
    lemma_p hΩ hf_smooth hL hψ hm hγ0 hγ1 hβ0 hβ1 hη0 hη1 hH hinex hbt hstep t
  have hα_pos : 0 < α t := (hbt t).pos hβ0; have hα_le1 : α t ≤ 1 := (hbt t).le_one hβ0.le hβ1.le
  have hnorm_step : ‖x (t + 1) - x t‖ ≤ ‖p t‖ := by
    rw [hstep t, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
    nlinarith [norm_nonneg (p t)]
  set pStar := quadApproxMinimizer grad ψ (H t) (x t)
  have htri : ‖p t‖ ≤ ‖p t - pStar‖ + ‖pStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (p t - pStar) pStar
  have hmem := satisfiesMultiplicativeInexact_iff.mp (hinex t)
  have hsq1 : Real.sqrt (quadApproxReal grad ψ (H t) (x t) (p t) -
      quadApproxMinVal grad ψ (H t) (x t)) ≤ Real.sqrt (η / D) * Real.sqrt (objGap f ψ (x t)) := by
    rw [← Real.sqrt_mul (div_nonneg hη0 hD.le)]
    exact Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div]; exact hdiff_le)
  have hsq2 : Real.sqrt (-quadApproxMinVal grad ψ (H t) (x t)) ≤
      Real.sqrt (1 / D) * Real.sqrt (objGap f ψ (x t)) := by
    rw [← Real.sqrt_mul (div_nonneg zero_le_one hD.le), one_div_mul_eq_div]
    exact Real.sqrt_le_sqrt hneg_le
  have h1 := (norm_sub_quadApproxMinimizer_le (grad := grad) hψ (hH t) hmem.2.1).trans
    (mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (2 / m)))
  have h2 := (norm_quadApproxMinimizer_le_sqrt (grad := grad) hψ (hH t) hmem.1).trans
    (mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg (2 / m)))
  linarith [hnorm_step.trans htri]

omit [CompleteSpace E] in
private lemma mem_solutionSet_of_tendsto_objGap_zero (hΩ : (solutionSet f ψ).Nonempty)
    (hf_cont : Continuous f) (hψ : IsGammaZero ψ) {xStar : E}
    (hx_dom : ∀ t, ψ (x t) ≠ ⊤) (hx_tendsto : Tendsto x atTop (𝓝 xStar))
    (hgap_tendsto : Tendsto (fun t ↦ objGap f ψ (x t)) atTop (𝓝 0)) :
    xStar ∈ solutionSet f ψ := by
  obtain ⟨xOpt, hxOpt⟩ := hΩ
  have hxOpt_top : ψ xOpt ≠ ⊤ := ne_top_of_mem_solutionSet hψ hxOpt
  set FStar := compositeMinVal f ψ
  have hFStar_eq : TauCeti.erealCompositeObj f ψ xOpt = (FStar : EReal) := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xOpt) hxOpt_top,
      ← compositeMinVal_eq_of_mem_solutionSet hψ hxOpt]
  have hle_FStar : TauCeti.erealCompositeObj f ψ xStar ≤ (FStar : EReal) := by
    by_contra hlt; push Not at hlt; rw [TauCeti.erealCompositeObj_def] at hlt
    obtain ⟨ε, hε, hψ_gt⟩ : ∃ ε : ℝ, 0 < ε ∧ ((FStar - f xStar + 2 * ε : ℝ) : EReal) < ψ xStar := by
      rcases eq_or_ne (ψ xStar) ⊤ with htop | htop
      · exact ⟨1, zero_lt_one, by rw [htop]; exact EReal.coe_lt_top _⟩
      · set s := (ψ xStar).toReal
        have hcoe : ψ xStar = (s : EReal) := (EReal.coe_toReal htop (hψ.ne_bot xStar)).symm
        rw [hcoe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
        refine ⟨(f xStar + s - FStar) / 3, by linarith, ?_⟩
        rw [hcoe, EReal.coe_lt_coe_iff]; linarith
    have hev1 := hx_tendsto.eventually (hψ.lowerSemicontinuous xStar _ hψ_gt)
    have hev2 := (hf_cont.continuousAt.tendsto.comp hx_tendsto).eventually
      (Ioi_mem_nhds (by linarith : f xStar - ε < f xStar))
    have hev3 := hgap_tendsto.eventually (Iio_mem_nhds hε)
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
    have hψ_lt : FStar - f xStar + 2 * ε < (ψ (x t)).toReal := EReal.coe_lt_coe_iff.mp <| by
      rwa [EReal.coe_toReal (hx_dom t) (hψ.ne_bot (x t))]
    rw [objGap_apply, TauCeti.compositeObj_def] at ht3
    linarith [show f xStar - ε < f (x t) from ht2]
  rw [mem_solutionSet_iff]; intro y _
  exact hle_FStar.trans (hFStar_eq ▸ (mem_solutionSet_iff.mp hxOpt) (mem_univ y))

/-- Strong convergence of ISQA iterates to a solution `xStar ∈ solutionSet f ψ` in any real
Hilbert space, starting from any point in `dom(ψ)`, under local sharpness with exponent
`θ ∈ (1/4, 1]`. -/
theorem thm_iterate (hΩ : (solutionSet f ψ).Nonempty) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (hψ : IsGammaZero ψ)
    (hm : 0 < m) (hmM : m ≤ M_H) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hH : ∀ t, MonotoneOperator.IsMetricOperator (H t) m M_H)
    (hinex : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H t) (x t) (p t) η)
    (hbt : ∀ t, IsBacktrackingStep f ψ grad (H t) γ β (x t) (p t) (α t))
    (hstep : ∀ t, x (t + 1) = x t + α t • p t)
    (hsharp : SatisfiesSharpness f ψ ζ ξ θ) (hθ_gt : 1 / 4 < θ) (hθ_le : θ ≤ 1) :
    ∃ xStar ∈ solutionSet f ψ, Tendsto x atTop (𝓝 xStar) := by
  have hM : 0 < M_H := hm.trans_le hmM; have h1η : 0 < 1 - η := by linarith
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_smooth.hasFDerivAt z).continuousAt
  rcases satisfiesSharpness_iff.mp hsharp with ⟨hζ, hξ, _⟩
  set ξ₀ := max (objGap f ψ (x 0)) 1
  have hξ₀_pos : 0 < ξ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx0_lev0 : x 0 ∈ levelSet f ψ ξ₀ :=
    mem_levelSet_iff.mpr ⟨(satisfiesMultiplicativeInexact_iff.mp (hinex 0)).1, le_max_left _ _⟩
  set B := ξ ^ θ + ξ ^ (θ - 1) * ξ₀
  have hB_pos : 0 < B :=
    add_pos (Real.rpow_pos_of_pos hξ θ) (mul_pos (Real.rpow_pos_of_pos hξ (θ - 1)) hξ₀_pos)
  have hsharp0 : SatisfiesSharpness f ψ (ζ / B) ξ₀ 0 :=
    satisfiesSharpness_iff.mpr ⟨div_pos hζ hB_pos, hξ₀_pos, fun z hz ↦ by
      rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hB_pos]
      exact infDist_solutionSet_le_add_of_sharpness hf_cont hf_conv hψ hΩ hsharp (by linarith) hz⟩
  have hgap_tendsto : Tendsto (fun t ↦ objGap f ψ (x t)) atTop (𝓝 0) := by
    obtain ⟨_, t₀, _, _, _, hrate0⟩ := thm_rate_part3 hΩ hf_conv hf_smooth hL hψ hm hmM
      hγ0 hγ1 hβ0 hβ1 hη0 hη1 hH hinex hbt hstep hsharp0 hx0_lev0 ⟨le_rfl, by norm_num⟩
    set K₀ := (1 - 2 * (0 : ℝ)) * ((1 - η) * γ * (ζ / B) ^ 2 / (2 * M_H)) * min 1 (β * m / L)
    have hαBar_pos : 0 < min 1 (β * m / L) := lt_min zero_lt_one (by positivity)
    have hK₀_pos : 0 < K₀ := by positivity
    have htend_inv : Tendsto (fun t : ℕ ↦ (K₀ * ((t - t₀ : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat t₀)).const_mul_atTop hK₀_pos)
    refine squeeze_zero' (Eventually.of_forall fun t ↦
      objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1) ?_ htend_inv
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have hle := (hrate0 t ht).1.trans (hrate0 t ht).2
    have hre : (1 - 2 * (0 : ℝ)) * ((1 - η) * γ * (ζ / B) ^ 2 / (2 * M_H)) *
        ((t - t₀ : ℕ) : ℝ) * min 1 (β * m / L) = K₀ * ((t - t₀ : ℕ) : ℝ) := by dsimp only [K₀]; ring
    rwa [hre, show -(1 / (1 - 2 * (0 : ℝ))) = (-1 : ℝ) by norm_num, Real.rpow_neg_one] at hle
  obtain ⟨T₁, hT₁⟩ := (hgap_tendsto.eventually (Iio_mem_nhds hξ)).exists
  set x' : ℕ → E := fun t ↦ x (t + T₁); set p' : ℕ → E := fun t ↦ p (t + T₁)
  set H' : ℕ → E →L[ℝ] E := fun t ↦ H (t + T₁); set α' : ℕ → ℝ := fun t ↦ α (t + T₁)
  have hH' : ∀ t, MonotoneOperator.IsMetricOperator (H' t) m M_H := fun t ↦ hH (t + T₁)
  have hinex' : ∀ t, SatisfiesMultiplicativeInexact grad ψ (H' t) (x' t) (p' t) η :=
    fun t ↦ hinex (t + T₁)
  have hbt' : ∀ t, IsBacktrackingStep f ψ grad (H' t) γ β (x' t) (p' t) (α' t) :=
    fun t ↦ hbt (t + T₁)
  have hstep' : ∀ t, x' (t + 1) = x' t + α' t • p' t := fun t ↦ by
    simpa [x', p', α', Nat.add_right_comm] using hstep (t + T₁)
  have hx'0 : x' 0 ∈ levelSet f ψ ξ := mem_levelSet_iff.mpr
    ⟨by simpa [x'] using (satisfiesMultiplicativeInexact_iff.mp (hinex T₁)).1,
     by simpa [x'] using hT₁.le⟩
  have ⟨hαBar_pos, hα'_ge⟩ :=
    thm_rate_step_lower_bound hf_smooth hL hψ hm hγ1 hβ0 hβ1 hη1 hH' hinex' hbt'
  set αBar := min 1 (β * m / L)
  have hprod_le_one : (1 - η) * αBar * γ ≤ 1 := by
    have h1 := mul_le_mul (by linarith : 1 - η ≤ 1) (min_le_left 1 (β * m / L)) hαBar_pos.le
      zero_le_one
    linarith [mul_le_mul (by linarith : (1 - η) * αBar ≤ 1) hγ1.le hγ0.le zero_le_one]
  have hsum_sqrt : Summable (fun t ↦ Real.sqrt (objGap f ψ (x' t))) := by
    have hgeom_summable : ∀ (t₀ : ℕ) (ρ : ℝ), 0 < ρ → ρ < 1 →
        (∀ t ≥ t₀, objGap f ψ (x' (t + 1)) ≤ (1 - ρ) * objGap f ψ (x' t)) →
        Summable (fun t ↦ Real.sqrt (objGap f ψ (x' t))) := fun t₀ ρ hρ0 hρ1 hrec ↦ by
      rw [← summable_nat_add_iff t₀]; have h1ρ0 : 0 < 1 - ρ := by linarith
      have hsq_lt : Real.sqrt (1 - ρ) < 1 :=
        (Real.sqrt_lt_sqrt h1ρ0.le (by linarith)).trans_eq Real.sqrt_one
      have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((1 - ρ) ^ k) = (Real.sqrt (1 - ρ)) ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg h1ρ0.le n), ih, pow_succ]
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsq_lt).mul_left
          (Real.sqrt (objGap f ψ (x' t₀))))
      have hpow_le : objGap f ψ (x' (k + t₀)) ≤ (1 - ρ) ^ k * objGap f ψ (x' t₀) := by
        simpa [Nat.add_sub_cancel] using Optimization.linear_descent_le_pow
          (fun j _ ↦ objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex' j)).1)
          (fun j hj ↦ by linarith [hrec j hj]) (Nat.le_add_left t₀ k)
      exact (Real.sqrt_le_sqrt hpow_le).trans_eq
        (by rw [Real.sqrt_mul (pow_nonneg h1ρ0.le k), hsqrt_pow k, mul_comm])
    rcases lt_trichotomy θ (1 / 2) with hθ_lt | rfl | hθ_gt'
    · obtain ⟨_, t₀, _, _, _, hrate⟩ := thm_rate_part3 hΩ hf_conv hf_smooth hL hψ hm hmM
        hγ0 hγ1 hβ0 hβ1 hη0 hη1 hH' hinex' hbt' hstep' hsharp hx'0 ⟨by linarith, hθ_lt⟩
      set q := 1 - 2 * θ; have hq0 : 0 < q := by dsimp only [q]; linarith
      have hp_gt1 : 1 < 1 / (2 * q) :=
        (one_lt_div (by positivity)).mpr (by dsimp only [q]; linarith)
      set K := q * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) * αBar; have hK_pos : 0 < K := by positivity
      rw [← summable_nat_add_iff (t₀ + 1)]
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp_gt1)).mul_left
          (Real.sqrt (K ^ (-(1 / q)))))
      have hle := (hrate (k + (t₀ + 1)) (by omega)).1.trans (hrate (k + (t₀ + 1)) (by omega)).2
      rw [show k + (t₀ + 1) - t₀ = k + 1 by omega] at hle
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [show q * ((1 - η) * γ * ζ ^ 2 / (2 * M_H)) * ((k + 1 : ℕ) : ℝ) * αBar =
          K * ((k + 1 : ℕ) : ℝ) by dsimp only [K]; ring,
        Real.mul_rpow hK_pos.le hk1_pos.le] at hle
      refine (Real.sqrt_le_sqrt hle).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg hK_pos.le _)]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk1_pos.le,
        show -(1 / q) * (1 / 2 : ℝ) = -(1 / (2 * q)) by field_simp [hq0.ne'],
        Real.rpow_neg hk1_pos.le]
    · have hrate := (thm_rate_part2 hΩ hf_conv hf_smooth hψ hγ0 hβ0 hη1 hH' hinex' hbt' hstep'
        hsharp hx'0).1
      set cMin := min (1 / 2 : ℝ) (ζ ^ 2 / (2 * M_H))
      have hcMin_pos : 0 < cMin := lt_min (by norm_num) (by positivity)
      have hcMin_le : cMin ≤ 1 / 2 := min_le_left _ _
      set ρ := (1 - η) * αBar * γ * cMin
      refine hgeom_summable 0 ρ (by positivity) (by nlinarith) fun t _ ↦ ?_
      have hHt_le : ‖H' t‖ ≤ M_H := norm_le_of_isMetricOperator (hH' t) hM.le
      have hc_ge : cMin ≤ if ζ ^ 2 ≤ ‖H' t‖ then ζ ^ 2 / (2 * ‖H' t‖)
          else 1 - ‖H' t‖ / (2 * ζ ^ 2) := by
        by_cases hle : ζ ^ 2 ≤ ‖H' t‖
        · simp only [hle, ↓reduceIte]
          have hHpos : 0 < ‖H' t‖ := (sq_pos_of_pos hζ).trans_le hle
          exact (min_le_right _ _).trans
            (div_le_div_of_nonneg_left (sq_nonneg ζ) (by positivity) (by linarith))
        · simp only [hle, ↓reduceIte]
          have hlt : ‖H' t‖ / (2 * ζ ^ 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact hcMin_le.trans (by linarith)
      have hα_pos : 0 < α' t := (hbt' t).pos hβ0
      have hρ_le : ρ ≤ (1 - η) * α' t * γ *
          (if ζ ^ 2 ≤ ‖H' t‖ then ζ ^ 2 / (2 * ‖H' t‖) else 1 - ‖H' t‖ / (2 * ζ ^ 2)) :=
        (show (1 - η) * αBar * γ * cMin ≤ (1 - η) * α' t * γ * cMin by gcongr; exact hα'_ge t)
          |>.trans (mul_le_mul_of_nonneg_left hc_ge (by positivity))
      have hgap_nn := objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex' t)).1
      nlinarith [hrate t]
    · obtain ⟨_, t₀, _, _, hrate⟩ := thm_rate_part1 hΩ hf_conv hf_smooth hL hψ hm hmM
        hγ0 hγ1 hβ0 hβ1 hη0 hη1 hH' hinex' hbt' hstep' hsharp hx'0 ⟨hθ_gt', hθ_le⟩
      set ρ := (1 - η) * αBar * γ / 2
      refine hgeom_summable t₀ ρ (by positivity) (by dsimp only [ρ]; linarith) fun t ht ↦ ?_
      have hρ_le : ρ ≤ (1 - η) * α' t * γ / 2 := by dsimp only [ρ]; gcongr; exact hα'_ge t
      have hgap_nn := objGap_nonneg hψ hΩ (satisfiesMultiplicativeInexact_iff.mp (hinex' t)).1
      nlinarith [hrate t ht]
  obtain ⟨C_step, hC_nn, hstep_bd⟩ := isqa_step_norm_le_sqrt_objGap hΩ hf_smooth hL hψ hm
    hγ0 hγ1 hβ0 hβ1 hη0 hη1 hH' hinex' hbt' hstep'
  have hsum_dist : Summable (fun t ↦ dist (x' t) (x' (t + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun t ↦ by rw [dist_comm, dist_eq_norm]; exact hstep_bd t) (hsum_sqrt.mul_left C_step)
  obtain ⟨xStar, hx'_tendsto⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat T₁).mp hx'_tendsto
  exact ⟨xStar, mem_solutionSet_of_tendsto_objGap_zero hΩ hf_cont hψ
    (fun t ↦ (satisfiesMultiplicativeInexact_iff.mp (hinex t)).1) hx_tendsto hgap_tendsto,
    hx_tendsto⟩

end GlobalIterate

end Papers.arxiv_2012_02522
