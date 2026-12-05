module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2012_11653.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# First- and Second-Order Optimality Conditions and Reduced Cost Derivatives

Formalization of the optimality and derivative characterization results in Section 1.2 of
Banholzer, Keil, Mechelli, Ohlberger,
Schindler, and Volkwein (`arXiv:2012.11653v1`), covering the adjoint representation of the reduced
cost gradient (Proposition 1.5 and Remark 1.6), first-order necessary optimality conditions
(Proposition 1.3), action and matrix representation of the reduced cost Hessian (Proposition 1.7),
closedness of the bilateral-box radial and critical cones, second-order sufficient optimality
conditions via quadratic growth on the critical cone (Proposition 1.8), and small-residual
positivity (Remark 1.9), under standard Lean axioms.

## Main declarations

- **Reduced cost gradient and first-order optimality**: `reducedGradFDeriv`,
  `reducedGradFDeriv_apply`, `reducedGradVec`, `reducedGradVec_apply`, `inner_reducedGradVec`,
  `hasFDerivAt_reducedCost`, `hasGradientAt_reducedCost` (Proposition 1.5),
  `reducedGradVec_eq_lagrangian_partial` (Remark 1.6), `first_order_optimality_conditions`
  (Proposition 1.3).
- **Reduced cost Hessian**: `reducedHessianCoordFDeriv`, `reducedHessianCoordFDeriv_apply`,
  `reducedHessianCLM`, `reducedHessianCLM_apply`, `reducedHessianCLM_apply_general`,
  `reducedHessianMatrix`, `reducedHessianMatrix_def`, `reducedHessianMatrix_apply`,
  `hasFDerivAt_reducedGradVec` (Proposition 1.7), `hessianMatrix_reducedCost_eq`.
- **Critical cone, second-order sufficient optimality, and small residual**:
  `mem_radialCone_trBox_iff_coord`, `isClosed_radialCone_trBox`, `criticalCone`,
  `criticalCone_def`, `mem_criticalCone_iff`, `isClosed_criticalCone`,
  `exists_quadratic_growth_of_second_order`, `strictLocalMinOn_of_second_order` (Proposition 1.8),
  `reducedGaussNewtonCoordFDeriv`, `reducedGaussNewtonCLM`, `reducedResidualHessianCoordFDeriv`,
  `reducedResidualHessianCLM`, `reducedGaussNewtonCLM_add_residualHessianCLM_eq`,
  `norm_dualSol_le_of_partialUCost`, `norm_reducedResidualHessianCLM_le`,
  `pos_on_criticalCone_of_small_residual`, `strictLocalMinOn_of_small_residual` (Remark 1.9).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Real

namespace Papers.arxiv_2012_11653

/-! ### Reduced Gradient (Proposition 1.5, Remark 1.6) and First-Order Optimality (Proposition 1.3)
-/

section ReducedGradientAndFirstOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Linear functional form of the reduced cost derivative at `μ` (Proposition 1.5):
`ν ↦ dΘ(ν) + dj(ν)(u_μ) + dk(ν)(u_μ, u_μ) + dl(ν)(p_μ) - da(ν)(u_μ, p_μ)`. -/
noncomputable def reducedGradFDeriv {P : ℕ}
    (u p : V)
    (dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin P)) :=
  dΘ + (ContinuousLinearMap.apply ℝ ℝ u).comp dj +
    (ContinuousLinearMap.apply ℝ ℝ u).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp dk) +
    (ContinuousLinearMap.apply ℝ ℝ p).comp dl -
    (ContinuousLinearMap.apply ℝ ℝ p).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp da)

omit [CompleteSpace V] in
/-- Evaluation of `reducedGradFDeriv` on a parameter direction `ν`. -/
@[simp, grind =]
theorem reducedGradFDeriv_apply {P : ℕ} (u p : V)
    (dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) :
    reducedGradFDeriv u p dΘ dj dl dk da ν =
      dΘ ν + dj ν u + dk ν u u + dl ν p - da ν u p := by rfl

omit [CompleteSpace V] in
/-- Riesz gradient vector `∇_μ Ĵ(μ) ∈ EuclideanSpace ℝ (Fin P)` of the reduced cost functional
(Proposition 1.5). -/
noncomputable def reducedGradVec {P : ℕ}
    (u p : V)
    (dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :
    EuclideanSpace ℝ (Fin P) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
    (reducedGradFDeriv u p dΘ dj dl dk da)

omit [CompleteSpace V] in
/-- Coordinate evaluation of `reducedGradVec` along `e_i = EuclideanSpace.single i 1`. -/
@[simp]
theorem reducedGradVec_apply {P : ℕ} (u p : V)
    (dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) (i : Fin P) :
    (reducedGradVec u p dΘ dj dl dk da) i =
      dΘ (EuclideanSpace.single i 1) + dj (EuclideanSpace.single i 1) u +
        dk (EuclideanSpace.single i 1) u u + dl (EuclideanSpace.single i 1) p -
        da (EuclideanSpace.single i 1) u p := by
  have h1 : (reducedGradVec u p dΘ dj dl dk da) i =
      ⟪reducedGradVec u p dΘ dj dl dk da, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, reducedGradVec, InnerProductSpace.toDual_symm_apply, reducedGradFDeriv_apply]

omit [CompleteSpace V] in
/-- Inner product of `reducedGradVec` with any parameter direction `ν`. -/
theorem inner_reducedGradVec {P : ℕ} (u p : V)
    (dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) :
    ⟪reducedGradVec u p dΘ dj dl dk da, ν⟫_ℝ =
      dΘ ν + dj ν u + dk ν u u + dl ν p - da ν u p := by
  rw [reducedGradVec, InnerProductSpace.toDual_symm_apply, reducedGradFDeriv_apply]

/-- Fréchet derivative of `reducedCost` via the adjoint state `p_μ` (Proposition 1.5 core). -/
theorem hasFDerivAt_reducedCost {P : ℕ}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ v w : V, k μ v w = k μ w v)
    (hΘ : HasFDerivAt Θ dΘ μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (reducedCost Θ j k a l)
      (reducedGradFDeriv (primalSol a l μ) (dualSol a j k l μ) dΘ dj dl dk da) μ := by
  let u₀ := primalSol a l μ
  let p₀ := dualSol a j k l μ
  let du := primalSens a l da dl μ
  have hu : HasFDerivAt (primalSol a l) du μ := hasFDerivAt_primalSol hCoerc ha hl
  have hju := hj.clm_apply hu
  have hku1 := hk.clm_apply hu
  have hkuu := hku1.clm_apply hu
  refine (((hΘ.add hju).add hkuu).congr_of_eventuallyEq
    (Eventually.of_forall fun ν ↦ by simp [reducedCost_apply])).congr_fderiv ?_
  ext ν
  change (dΘ ν + (j μ (du ν) + dj ν u₀)) + (k μ u₀ (du ν) + (k μ (du ν) u₀ + dk ν u₀ u₀)) =
    dΘ ν + dj ν u₀ + dk ν u₀ u₀ + dl ν p₀ - da ν u₀ p₀
  have hAdj := dualSol_adjoint_eq j k l hCoerc (du ν)
  have hSens := primalSens_eq l da dl hCoerc ν p₀
  have hSym : k μ u₀ (du ν) = k μ (du ν) u₀ := hk_symm u₀ (du ν)
  dsimp only [u₀, p₀, du] at hSym ⊢
  linarith

/-- Proposition 1.5: gradient representation of `reducedCost`:
`∇_μ Ĵ(μ) = ∇_μ Θ(μ) + ∇_μ j_μ(u_μ) + ∇_μ k_μ(u_μ, u_μ) + ∇_μ r_μ^pr(u_μ)[p_μ]`. -/
theorem hasGradientAt_reducedCost {P : ℕ}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ v w : V, k μ v w = k μ w v)
    (hΘ : HasFDerivAt Θ dΘ μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasGradientAt (reducedCost Θ j k a l)
      (reducedGradVec (primalSol a l μ) (dualSol a j k l μ) dΘ dj dl dk da) μ := by
  rw [hasGradientAt_iff_hasFDerivAt, reducedGradVec, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_reducedCost hCoerc hk_symm hΘ hj hk ha hl

omit [CompleteSpace V] in
/-- Remark 1.6 (`paper_2.tex:413–416`): `∇_μ Ĵ(μ)` coincides with the partial gradient
`∇_μ L(u_μ, μ, p_μ)` of the Lagrangian holding `(u_μ, p_μ)` fixed. -/
theorem reducedGradVec_eq_lagrangian_partial {P : ℕ}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hΘ : HasFDerivAt Θ dΘ μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ)
    (u p : V) :
    HasGradientAt (fun ν ↦ lagrangian Θ j k a l u ν p)
      (reducedGradVec u p dΘ dj dl dk da) μ := by
  rw [hasGradientAt_iff_hasFDerivAt, reducedGradVec, LinearIsometryEquiv.apply_symm_apply]
  have hju : HasFDerivAt (fun ν ↦ j ν u) ((ContinuousLinearMap.apply ℝ ℝ u).comp dj) μ :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp μ hj
  have hku : HasFDerivAt (fun ν ↦ k ν u u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp dk)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).hasFDerivAt.comp μ hk)
  have hlp : HasFDerivAt (fun ν ↦ l ν p) ((ContinuousLinearMap.apply ℝ ℝ p).comp dl) μ :=
    (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp μ hl
  have haup : HasFDerivAt (fun ν ↦ a ν u p)
      ((ContinuousLinearMap.apply ℝ ℝ p).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp da)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).hasFDerivAt.comp μ ha)
  refine ((((hΘ.add hju).add hku).add (hlp.sub haup)).congr_of_eventuallyEq
    (Eventually.of_forall fun ν ↦ by simp [lagrangian_apply, quadCost_apply])).congr_fderiv ?_
  ext ν
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, reducedGradFDeriv_apply]
  ring

private lemma fderiv_nonneg_on_trBox {P : ℕ} {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    {f : EuclideanSpace ℝ (Fin P) → ℝ} {D : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    (hBar : μBar ∈ trBox μa μb) (hMin : IsLocalMinOn f (trBox μa μb) μBar)
    (hf : HasFDerivAt f D μBar) {ν : EuclideanSpace ℝ (Fin P)} (hν : ν ∈ trBox μa μb) :
    0 ≤ D (ν - μBar) := by
  by_contra hNeg
  push Not at hNeg
  let v := ν - μBar
  have hMinBall : ∀ᶠ y in 𝓝 μBar, y ∈ trBox μa μb → f μBar ≤ f y := by
    rwa [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hMin
  obtain ⟨r₁, hr₁, hBall₁⟩ := Metric.eventually_nhds_iff.mp hMinBall
  let ε : ℝ := (-D v) / (2 * (‖v‖ + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have ho := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf) hε
  obtain ⟨r₂, hr₂, hBall₂⟩ := Metric.eventually_nhds_iff.mp ho
  let t : ℝ := min (1 / 2) (min (r₁ / (2 * (‖v‖ + 1))) (r₂ / (2 * (‖v‖ + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num)
    (lt_min (div_pos hr₁ (by positivity)) (div_pos hr₂ (by positivity)))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_norm : ‖t • v‖ < min r₁ r₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    refine lt_min ?_ ?_
    · have ht1 : t ≤ r₁ / (2 * (‖v‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      calc t * ‖v‖ ≤ (r₁ / (2 * (‖v‖ + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)
        _ < (r₁ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hr₁ (by positivity))
        _ = r₁ := div_mul_cancel₀ r₁ (by positivity)
    · have ht2 : t ≤ r₂ / (2 * (‖v‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc t * ‖v‖ ≤ (r₂ / (2 * (‖v‖ + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ht2 (norm_nonneg v)
        _ < (r₂ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hr₂ (by positivity))
        _ = r₂ := div_mul_cancel₀ r₂ (by positivity)
  have hMem : μBar + t • v ∈ trBox μa μb := by
    have hEq : μBar + t • v = (1 - t) • μBar + t • ν := by
      dsimp [v]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hEq]
    exact (convex_trBox μa μb) hBar hν (by linarith) ht_pos.le (by ring)
  have hLo : f μBar ≤ f (μBar + t • v) := hBall₁ (y := μBar + t • v) (by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le ht_norm (min_le_left _ _)) hMem
  have hUp := hBall₂ (y := t • v) (by
    rw [dist_zero_right]
    exact lt_of_lt_of_le ht_norm (min_le_right _ _))
  rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, map_smul,
    smul_eq_mul] at hUp
  have hUp2 : f (μBar + t • v) - f μBar ≤ t * D v + ε * (t * ‖v‖) := by
    linarith [(abs_le.mp hUp).2]
  have hEpsBound : ε * (t * ‖v‖) < -(t * D v) / 2 := by
    have h1 : ‖v‖ < ‖v‖ + 1 := by linarith
    have h2 : ε * ‖v‖ < (-D v) / 2 := by
      dsimp [ε]
      calc (-D v) / (2 * (‖v‖ + 1)) * ‖v‖
          < (-D v) / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_left h1 (div_pos (by linarith) (by positivity))
        _ = (-D v) / 2 := by
            have hne : ‖v‖ + 1 ≠ 0 := by positivity
            field_simp [hne]
    have h3 := mul_lt_mul_of_pos_left h2 ht_pos
    linarith
  linarith [mul_neg_of_pos_of_neg ht_pos hNeg]

/-- Proposition 1.3 (`\label{prop:first_order_opt_cond}`, Equations 1.3a–1.3c): if `(uBar, μBar)`
is a local minimizer of `(P)` on `{(u, μ) | μ ∈ trBox μa μb ∧ ∀ v, a μ u v = l μ v}`, then there
exists a unique Lagrange multiplier `pBar ∈ V` (`pBar = dualSol a j k l μBar`) satisfying the
state equation (1.3a), adjoint equation (1.3b), and variational inequality (1.3c). -/
theorem first_order_optimality_conditions {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {uBar : V} {μBar : EuclideanSpace ℝ (Fin P)}
    (hFeas : μBar ∈ trBox μa μb ∧ ∀ v : V, a μBar uBar v = l μBar v)
    (hLocMin : IsLocalMinOn
      (fun pair : V × EuclideanSpace ℝ (Fin P) ↦ quadCost Θ j k pair.1 pair.2)
      {pair | pair.2 ∈ trBox μa μb ∧ ∀ v : V, a pair.2 pair.1 v = l pair.2 v} (uBar, μBar))
    (hCoerc : IsCoercive (a μBar)) (hk_symm : ∀ v w : V, k μBar v w = k μBar w v)
    (hΘ : HasFDerivAt Θ dΘ μBar) (hj : HasFDerivAt j dj μBar)
    (hk : HasFDerivAt k dk μBar) (ha : HasFDerivAt a da μBar) (hl : HasFDerivAt l dl μBar) :
    (∀ v : V, primalResidual a l μBar uBar v = 0) ∧
      (∃! pBar : V, ∀ v : V, partialUCost j k uBar μBar v - a μBar v pBar = 0) ∧
      ∀ ν ∈ trBox μa μb,
        0 ≤ ⟪reducedGradVec uBar (dualSol a j k l μBar) dΘ dj dl dk da, ν - μBar⟫_ℝ := by
  have huBar : uBar = primalSol a l μBar := eq_primalSol_of_state_eq hCoerc hFeas.2
  refine ⟨fun v ↦ by rw [primalResidual_apply, hFeas.2 v, sub_self], ?_, ?_⟩
  · refine ⟨dualSol a j k l μBar, fun v ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialUCost_apply_of_symm j hk_symm uBar v, huBar, dualSol_adjoint_eq j k l hCoerc v,
        sub_self]
    · refine eq_dualSol_of_adjoint_eq hCoerc fun q ↦ ?_
      have hq := hp q
      rw [partialUCost_apply_of_symm j hk_symm uBar q, huBar] at hq
      linarith
  · have hSolDiff : HasFDerivAt (primalSol a l) (primalSens a l da dl μBar) μBar :=
      hasFDerivAt_primalSol hCoerc ha hl
    have hMapCont : ContinuousAt (fun μ ↦ (primalSol a l μ, μ)) μBar :=
      hSolDiff.continuousAt.prodMk continuousAt_id
    obtain ⟨c, hc, hBall⟩ := exists_coercive_ball hCoerc
    have ha_near : ∀ᶠ μ in 𝓝 μBar, IsCoercive (a μ) := by
      filter_upwards [Metric.tendsto_nhds.mp ha.continuousAt (c / 2) (half_pos hc)] with μ hμ
      rw [dist_eq_norm] at hμ
      exact (hBall (a μ) hμ.le).2
    have hRedMin : IsLocalMinOn (reducedCost Θ j k a l) (trBox μa μb) μBar := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hLocMin ⊢
      have hTarget : (primalSol a l μBar, μBar) = (uBar, μBar) := Prod.ext huBar.symm rfl
      have hPull : ∀ᶠ μ in 𝓝 μBar, (primalSol a l μ, μ) ∈ {pair : V × EuclideanSpace ℝ (Fin P) |
          pair.2 ∈ trBox μa μb ∧ ∀ v : V, a pair.2 pair.1 v = l pair.2 v} →
          quadCost Θ j k (primalSol a l μBar) μBar ≤ quadCost Θ j k (primalSol a l μ) μ := by
        rw [← hTarget] at hLocMin
        exact hMapCont.eventually hLocMin
      filter_upwards [hPull, ha_near] with μ hμ hCμ hMem
      simpa only [reducedCost_apply, quadCost_apply] using hμ ⟨hMem, primalSol_state_eq l hCμ⟩
    intro ν hν
    have hGrad := hasFDerivAt_reducedCost hCoerc hk_symm hΘ hj hk ha hl
    rw [huBar, inner_reducedGradVec, ← reducedGradFDeriv_apply]
    exact fderiv_nonneg_on_trBox hFeas.1 hRedMin hGrad hν

end ReducedGradientAndFirstOrder

/-! ### Reduced Hessian (Proposition 1.7) -/

section ReducedHessian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- `i`-th coordinate linear functional of the reduced Hessian operator `Ĥ_μ(μ)`
(Proposition 1.7). -/
noncomputable def reducedHessianCoordFDeriv {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) : StrongDual ℝ (EuclideanSpace ℝ (Fin P)) :=
  let ei := EuclideanSpace.single i (1 : ℝ)
  (dj ei).comp du + (2 : ℝ) • ((dk ei).flip u).comp du + (dl ei).comp dp -
    (da ei u).comp dp - ((da ei).flip p).comp du +
    ((ContinuousLinearMap.apply ℝ ℝ ei).comp d2Θ +
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).comp d2j) +
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp
          ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).comp d2k)) +
      (ContinuousLinearMap.apply ℝ ℝ p).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).comp d2l) -
      (ContinuousLinearMap.apply ℝ ℝ p).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp
          ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).comp d2a)))

omit [CompleteSpace V] in
/-- Evaluation of `reducedHessianCoordFDeriv` on a direction `ν`, matching the quadratic formula in
Proposition 1.7 (`paper_2.tex:433–436`). -/
@[simp, grind =]
theorem reducedHessianCoordFDeriv_apply {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) (ν : EuclideanSpace ℝ (Fin P)) :
    reducedHessianCoordFDeriv u p du dp dj dl dk da d2Θ d2j d2l d2k d2a i ν =
      let ei := EuclideanSpace.single i (1 : ℝ)
      dj ei (du ν) + 2 * dk ei (du ν) u + dl ei (dp ν) - da ei u (dp ν) - da ei (du ν) p +
        (d2Θ ν ei + d2j ν ei u + d2k ν ei u u + d2l ν ei p - d2a ν ei u p) := by rfl

omit [CompleteSpace V] in
/-- Reduced Hessian operator `Ĥ_μ(μ) : ℝ^P →L[ℝ] ℝ^P` (Proposition 1.7). -/
noncomputable def reducedHessianCLM {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) :
    EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      reducedHessianCoordFDeriv u p du dp dj dl dk da d2Θ d2j d2l d2k d2a i)

omit [CompleteSpace V] in
/-- Coordinate evaluation of `reducedHessianCLM` in direction `ν` (Proposition 1.7 quadratic form).
-/
@[simp]
theorem reducedHessianCLM_apply {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    (reducedHessianCLM u p du dp dj dl dk da d2Θ d2j d2l d2k d2a ν) i =
      let ei := EuclideanSpace.single i (1 : ℝ)
      dj ei (du ν) + 2 * dk ei (du ν) u + dl ei (dp ν) - da ei u (dp ν) - da ei (du ν) p +
        (d2Θ ν ei + d2j ν ei u + d2k ν ei u u + d2l ν ei p - d2a ν ei u p) := by rfl

omit [CompleteSpace V] in
/-- Equivalence of the general `∂_u J` / `r_μ^pr` formula (`paper_2.tex:425–428`) and the
simplified quadratic formula (`paper_2.tex:433–436`) for `reducedHessianCLM`. -/
theorem reducedHessianCLM_apply_general {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    (reducedHessianCLM u p du dp dj dl dk da d2Θ d2j d2l d2k d2a ν) i =
      let ei := EuclideanSpace.single i (1 : ℝ)
      (dj ei (du ν) + 2 * dk ei (du ν) u) + (dl ei (dp ν) - da ei u (dp ν)) - da ei (du ν) p +
        ((d2Θ ν ei + d2j ν ei u + d2k ν ei u u) + (d2l ν ei p - d2a ν ei u p)) := by
  rw [reducedHessianCLM_apply]
  dsimp only
  ring

omit [CompleteSpace V] in
/-- Matrix representation `Ĥ_μ(μ) ∈ ℝ^{P × P}` of `reducedHessianCLM`
(entry `(i, l)` is `(Ĥ_μ(μ) · e_l)_i`, matching Appendix A lines 2223–2225). -/
noncomputable def reducedHessianMatrix {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i l ↦
    (reducedHessianCLM u p du dp dj dl dk da d2Θ d2j d2l d2k d2a (EuclideanSpace.single l 1)) i

omit [CompleteSpace V] in
/-- Definitional unfolding of `reducedHessianMatrix`. -/
theorem reducedHessianMatrix_def {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) :
    reducedHessianMatrix u p du dp dj dl dk da d2Θ d2j d2l d2k d2a =
      Matrix.of fun i l ↦
        (reducedHessianCLM u p du dp dj dl dk da d2Θ d2j d2l d2k d2a
          (EuclideanSpace.single l 1)) i := by rfl

omit [CompleteSpace V] in
/-- Entry `(i, l)` of `reducedHessianMatrix`. -/
@[simp, grind =]
theorem reducedHessianMatrix_apply {P : ℕ}
    (u p : V) (du dp : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i l : Fin P) :
    reducedHessianMatrix u p du dp dj dl dk da d2Θ d2j d2l d2k d2a i l =
      let ei := EuclideanSpace.single i (1 : ℝ)
      let el := EuclideanSpace.single l (1 : ℝ)
      dj ei (du el) + 2 * dk ei (du el) u + dl ei (dp el) - da ei u (dp el) - da ei (du el) p +
        (d2Θ el ei + d2j el ei u + d2k el ei u u + d2l el ei p - d2a el ei u p) := by rfl

omit [CompleteSpace V] in
private lemma dk_symm_of_eventually_symm {P : ℕ}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hk_symm : ∀ᶠ ν in 𝓝 μ, ∀ v w, k ν v w = k ν w v) (hk : HasFDerivAt k dk μ)
    (ξ : EuclideanSpace ℝ (Fin P)) (v w : V) :
    dk ξ v w = dk ξ w v := by
  have h1 : HasFDerivAt (fun ν ↦ k ν v w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) v).comp dk)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) v).hasFDerivAt.comp μ hk)
  have h2 : HasFDerivAt (fun ν ↦ k ν w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) w).comp dk)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) w).hasFDerivAt.comp μ hk)
  have hEqEv : (fun ν ↦ k ν v w) =ᶠ[𝓝 μ] (fun ν ↦ k ν w v) := hk_symm.mono fun _ h ↦ h v w
  exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq hEqEv.symm).unique h2) ξ

private lemma hasFDerivAt_reducedGradVec_of_eventually_symm {P : ℕ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ᶠ ν in 𝓝 μ, ∀ v w, k ν v w = k ν w v)
    (hj : HasFDerivAt j (dj μ) μ) (hk : HasFDerivAt k (dk μ) μ)
    (ha : HasFDerivAt a (da μ) μ) (hl : HasFDerivAt l (dl μ) μ)
    (hdΘ : HasFDerivAt dΘ d2Θ μ) (hdj : HasFDerivAt dj d2j μ)
    (hdk : HasFDerivAt dk d2k μ) (hda : HasFDerivAt da d2a μ) (hdl : HasFDerivAt dl d2l μ) :
    HasFDerivAt
      (fun ν ↦ reducedGradVec (primalSol a l ν) (dualSol a j k l ν)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν))
      (reducedHessianCLM (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l (da μ) (dl μ) μ)
        (dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ)
        (dj μ) (dl μ) (dk μ) (da μ) d2Θ d2j d2l d2k d2a) μ := by
  let u₀ := primalSol a l μ
  let p₀ := dualSol a j k l μ
  let du := primalSens a l (da μ) (dl μ) μ
  let dp := dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ
  have hu : HasFDerivAt (primalSol a l) du μ := hasFDerivAt_primalSol hCoerc ha hl
  have hp : HasFDerivAt (dualSol a j k l) dp μ := hasFDerivAt_dualSol hCoerc ha hj hk hl
  have hCoords : ∀ i : Fin P, HasFDerivAt
      (fun ν ↦ (reducedGradVec (primalSol a l ν) (dualSol a j k l ν)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν)) i)
      (reducedHessianCoordFDeriv u₀ p₀ du dp (dj μ) (dl μ) (dk μ) (da μ)
        d2Θ d2j d2l d2k d2a i) μ := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp μ hdΘ
    have hdj_ei := (ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).hasFDerivAt.comp μ hdj
    have h2 := hdj_ei.clm_apply hu
    have hdk_ei := (ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).hasFDerivAt.comp μ hdk
    have h3a := hdk_ei.clm_apply hu
    have h3 := h3a.clm_apply hu
    have hdl_ei := (ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).hasFDerivAt.comp μ hdl
    have h4 := hdl_ei.clm_apply hp
    have hda_ei := (ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).hasFDerivAt.comp μ hda
    have h5a := hda_ei.clm_apply hu
    have h5 := h5a.clm_apply hp
    refine (((((h1.add h2).add h3).add h4).sub h5).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [ei, reducedGradVec_apply])).congr_fderiv ?_
    ext ν
    have hSymDk := dk_symm_of_eventually_symm hk_symm hk ei u₀ (du ν)
    change (((d2Θ ν ei + (dj μ ei (du ν) + d2j ν ei u₀)) +
        (dk μ ei u₀ (du ν) + (dk μ ei (du ν) u₀ + d2k ν ei u₀ u₀))) +
        (dl μ ei (dp ν) + d2l ν ei p₀)) -
        (da μ ei u₀ (dp ν) + (da μ ei (du ν) p₀ + d2a ν ei u₀ p₀)) =
      dj μ ei (du ν) + 2 * dk μ ei (du ν) u₀ + dl μ ei (dp ν) -
        da μ ei u₀ (dp ν) - da μ ei (du ν) p₀ +
        (d2Θ ν ei + d2j ν ei u₀ + d2k ν ei u₀ u₀ + d2l ν ei p₀ - d2a ν ei u₀ p₀)
    linarith
  have hPi := hasFDerivAt_pi.mpr hCoords
  exact (((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp μ hPi)

/-- Proposition 1.7: Fréchet derivative of the reduced gradient map
`μ ↦ reducedGradVec (primalSol a l μ) (dualSol a j k l μ) (dΘ μ) (dj μ) (dl μ) (dk μ) (da μ)`
equals `reducedHessianCLM`. -/
theorem hasFDerivAt_reducedGradVec {P : ℕ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hCoerc : IsCoercive (a μ)) (hk_symm : ∀ ν v w, k ν v w = k ν w v)
    (hj : HasFDerivAt j (dj μ) μ) (hk : HasFDerivAt k (dk μ) μ)
    (ha : HasFDerivAt a (da μ) μ) (hl : HasFDerivAt l (dl μ) μ)
    (hdΘ : HasFDerivAt dΘ d2Θ μ) (hdj : HasFDerivAt dj d2j μ)
    (hdk : HasFDerivAt dk d2k μ) (hda : HasFDerivAt da d2a μ) (hdl : HasFDerivAt dl d2l μ) :
    HasFDerivAt
      (fun ν ↦ reducedGradVec (primalSol a l ν) (dualSol a j k l ν)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν))
      (reducedHessianCLM (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l (da μ) (dl μ) μ)
        (dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ)
        (dj μ) (dl μ) (dk μ) (da μ) d2Θ d2j d2l d2k d2a) μ :=
  hasFDerivAt_reducedGradVec_of_eventually_symm hCoerc (Eventually.of_forall hk_symm)
    hj hk ha hl hdΘ hdj hdk hda hdl

/-- Identification of `Optimization.hessianMatrix` of `reducedCost` with `reducedHessianMatrix`
when `reducedCost` is $C^2$ at `μ`. -/
theorem hessianMatrix_reducedCost_eq {P : ℕ}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)}
    {μ : EuclideanSpace ℝ (Fin P)}
    (hC2 : ContDiffAt ℝ 2 (reducedCost Θ j k a l) μ)
    (hNear : ∀ᶠ ν in 𝓝 μ,
      IsCoercive (a ν) ∧ (∀ v w : V, k ν v w = k ν w v) ∧
        HasFDerivAt Θ (dΘ ν) ν ∧ HasFDerivAt j (dj ν) ν ∧
        HasFDerivAt k (dk ν) ν ∧ HasFDerivAt a (da ν) ν ∧ HasFDerivAt l (dl ν) ν)
    (hdΘ : HasFDerivAt dΘ d2Θ μ) (hdj : HasFDerivAt dj d2j μ)
    (hdk : HasFDerivAt dk d2k μ) (hda : HasFDerivAt da d2a μ) (hdl : HasFDerivAt dl d2l μ) :
    Optimization.hessianMatrix (reducedCost Θ j k a l) μ =
      reducedHessianMatrix (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l (da μ) (dl μ) μ)
        (dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ)
        (dj μ) (dl μ) (dk μ) (da μ) d2Θ d2j d2l d2k d2a := by
  rcases hNear.self_of_nhds with ⟨hCoerc, _, _, hj, hk, ha, hl⟩
  have hk_symm_near : ∀ᶠ ν in 𝓝 μ, ∀ v w : V, k ν v w = k ν w v :=
    hNear.mono fun _ h ↦ h.2.1
  have hGradEq : (∇ (reducedCost Θ j k a l)) =ᶠ[𝓝 μ]
      fun ν ↦ reducedGradVec (primalSol a l ν) (dualSol a j k l ν)
        (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν) := by
    filter_upwards [hNear] with ν ⟨hCν, hksν, hΘν, hjν, hkν, haν, hlν⟩
    exact (hasGradientAt_reducedCost hCν hksν hΘν hjν hkν haν hlν).gradient
  have hHessFD := hasFDerivAt_reducedGradVec_of_eventually_symm hCoerc hk_symm_near
    hj hk ha hl hdΘ hdj hdk hda hdl
  have hGradFD := hHessFD.congr_of_eventuallyEq hGradEq
  have hDiffFderiv : DifferentiableAt ℝ (fderiv ℝ (reducedCost Θ j k a l)) μ :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hSymH : (Optimization.hessianMatrix (reducedCost Θ j k a l) μ).IsSymm :=
    Optimization.hessianMatrix_isSymm hC2
  ext i l
  rw [← hSymH.apply i l, Optimization.hessianMatrix_eq_fderiv_gradient hDiffFderiv l i,
    hGradFD.fderiv]
  rfl

end ReducedHessian

/-! ### Critical Cone, Second-Order Sufficient Optimality (Prop 1.8), and Small Residual (Rem 1.9)
-/

section SecondOrderOptimality

/-- Exact coordinatewise sign characterization of `Optimization.radialCone (trBox μa μb) μBar`
at `μBar ∈ trBox μa μb`. -/
theorem mem_radialCone_trBox_iff_coord {P : ℕ} {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    (hBar : μBar ∈ trBox μa μb) (ν : EuclideanSpace ℝ (Fin P)) :
    ν ∈ Optimization.radialCone (trBox μa μb) μBar ↔
      ∀ i : Fin P, (μBar i = μa i → 0 ≤ ν i) ∧ (μBar i = μb i → ν i ≤ 0) := by
  constructor
  · rintro ⟨_, c, hc, μ, hμ, rfl⟩ i
    have hμi := mem_trBox_iff.mp hμ i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact ⟨fun ha ↦ mul_nonneg hc (by linarith [hμi.1]),
      fun hb ↦ mul_nonpos_of_nonneg_of_nonpos hc (by linarith [hμi.2])⟩
  · intro hSign
    let thresh : Fin P → ℝ := fun i ↦
      if 0 < ν i then ν i / (μb i - μBar i)
      else if ν i < 0 then (-ν i) / (μBar i - μa i)
      else 0
    let c : ℝ := 1 + ∑ i : Fin P, max 0 (thresh i)
    have hc_pos : 0 < c := by
      have hsum : 0 ≤ ∑ i : Fin P, max 0 (thresh i) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
      dsimp [c]; linarith
    refine ⟨hBar, c, hc_pos.le, μBar + c⁻¹ • ν, ?_, ?_⟩
    · rw [mem_trBox_iff]
      intro i
      have hBari := mem_trBox_iff.mp hBar i
      have hc_ge : thresh i ≤ c := by
        have hmem : max 0 (thresh i) ≤ ∑ j : Fin P, max 0 (thresh j) :=
          Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)
        have hle := le_max_right 0 (thresh i)
        dsimp [c]; linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases lt_trichotomy (ν i) 0 with hneg | hzero | hpos
      · have hne_a : μBar i ≠ μa i := fun ha ↦ not_lt.mpr ((hSign i).1 ha) hneg
        have hgap : 0 < μBar i - μa i := sub_pos.mpr (lt_of_le_of_ne hBari.1 hne_a.symm)
        have hth : thresh i = (-ν i) / (μBar i - μa i) := by
          dsimp [thresh]
          rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]
        rw [hth, div_le_iff₀ hgap] at hc_ge
        have hcinv : 0 < c⁻¹ := inv_pos.mpr hc_pos
        have hstep : μa i - μBar i ≤ c⁻¹ * ν i := by
          have h1 : -ν i ≤ c * (μBar i - μa i) := by linarith
          have h2 : c⁻¹ * (-ν i) ≤ c⁻¹ * (c * (μBar i - μa i)) :=
            mul_le_mul_of_nonneg_left h1 hcinv.le
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
          linarith
        have hneg_step : c⁻¹ * ν i < 0 := mul_neg_of_pos_of_neg hcinv hneg
        exact ⟨by linarith, by linarith [hBari.2]⟩
      · rw [hzero, mul_zero, add_zero]
        exact hBari
      · have hne_b : μBar i ≠ μb i := fun hb ↦ not_lt.mpr ((hSign i).2 hb) hpos
        have hgap : 0 < μb i - μBar i := sub_pos.mpr (lt_of_le_of_ne hBari.2 hne_b)
        have hth : thresh i = ν i / (μb i - μBar i) := by
          dsimp [thresh]; rw [ite_eq_left hpos]
        rw [hth, div_le_iff₀ hgap] at hc_ge
        have hstep : c⁻¹ * ν i ≤ μb i - μBar i := by
          have h2 : c⁻¹ * (ν i) ≤ c⁻¹ * (c * (μb i - μBar i)) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hc_pos).le
          rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
        have hpos_step : 0 < c⁻¹ * ν i := mul_pos (inv_pos.mpr hc_pos) hpos
        exact ⟨by linarith [hBari.1], by linarith⟩
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- Closedness of `Optimization.radialCone (trBox μa μb) μBar` whenever `μBar ∈ trBox μa μb`. -/
theorem isClosed_radialCone_trBox {P : ℕ} {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    (hBar : μBar ∈ trBox μa μb) : IsClosed (Optimization.radialCone (trBox μa μb) μBar) := by
  have hEq : Optimization.radialCone (trBox μa μb) μBar =
      ⋂ i : Fin P, ({ν : EuclideanSpace ℝ (Fin P) | μBar i = μa i → 0 ≤ ν i} ∩
        {ν : EuclideanSpace ℝ (Fin P) | μBar i = μb i → ν i ≤ 0}) := by
    ext ν
    simp [mem_radialCone_trBox_iff_coord hBar]
  rw [hEq]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · by_cases ha : μBar i = μa i
    · have hSet : {x : EuclideanSpace ℝ (Fin P) | μBar i = μa i → 0 ≤ x i} =
          {x : EuclideanSpace ℝ (Fin P) | 0 ≤ x i} := by ext x; simp [ha]
      rw [hSet]
      exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin P ↦ ℝ) i)
    · have hSet : {x : EuclideanSpace ℝ (Fin P) | μBar i = μa i → 0 ≤ x i} = Set.univ := by
        ext x; simp [ha]
      rw [hSet]
      exact isClosed_univ
  · by_cases hb : μBar i = μb i
    · have hSet : {x : EuclideanSpace ℝ (Fin P) | μBar i = μb i → x i ≤ 0} =
          {x : EuclideanSpace ℝ (Fin P) | x i ≤ 0} := by ext x; simp [hb]
      rw [hSet]
      exact isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin P ↦ ℝ) i) continuous_const
    · have hSet : {x : EuclideanSpace ℝ (Fin P) | μBar i = μb i → x i ≤ 0} = Set.univ := by
        ext x; simp [hb]
      rw [hSet]
      exact isClosed_univ

/-- Critical cone `C(μBar)` at `μBar` (`paper_2.tex:449`):
`Optimization.radialCone (trBox μa μb) μBar ∩ {ν | ⟪gradJ, ν⟫_ℝ = 0}`. -/
noncomputable def criticalCone {P : ℕ} (μa μb gradJ μBar : EuclideanSpace ℝ (Fin P)) :
    Set (EuclideanSpace ℝ (Fin P)) :=
  Optimization.radialCone (trBox μa μb) μBar ∩ {ν | ⟪gradJ, ν⟫_ℝ = 0}

/-- Definitional unfolding of `criticalCone`. -/
theorem criticalCone_def {P : ℕ} (μa μb gradJ μBar : EuclideanSpace ℝ (Fin P)) :
    criticalCone μa μb gradJ μBar =
      Optimization.radialCone (trBox μa μb) μBar ∩ {ν | ⟪gradJ, ν⟫_ℝ = 0} := by rfl

/-- Membership characterization for `criticalCone`. -/
@[simp, grind =]
theorem mem_criticalCone_iff {P : ℕ} {μa μb gradJ μBar ν : EuclideanSpace ℝ (Fin P)} :
    ν ∈ criticalCone μa μb gradJ μBar ↔
      ν ∈ Optimization.radialCone (trBox μa μb) μBar ∧ ⟪gradJ, ν⟫_ℝ = 0 := by rfl

/-- Closedness of `criticalCone μa μb gradJ μBar` for `μBar ∈ trBox μa μb`. -/
theorem isClosed_criticalCone {P : ℕ} {μa μb gradJ μBar : EuclideanSpace ℝ (Fin P)}
    (hBar : μBar ∈ trBox μa μb) : IsClosed (criticalCone μa μb gradJ μBar) := by
  rw [criticalCone_def]
  exact (isClosed_radialCone_trBox hBar).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

private lemma peano_taylor_grad {P : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → ℝ}
    {g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {H : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)}
    {x : EuclideanSpace ℝ (Fin P)}
    (hg : ∀ᶠ z in 𝓝 x, HasGradientAt f (g z) z)
    (hH : HasFDerivAt g H x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      |f y - f x - ⟪g x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪y - x, H (y - x)⟫_ℝ| ≤
        ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hg
  have ho := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hH) hε
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.mp ho
  filter_upwards [Metric.ball_mem_nhds x (lt_min hr₁ hr₂)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let v := y - x
  have hv1 : ‖v‖ < r₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hv2 : ‖v‖ < r₂ := lt_of_lt_of_le hy (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - f x - t * ⟪g x, v⟫_ℝ - (t ^ 2 / 2) * ⟪v, H v⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • v) - g x - t • H v, v⟫_ℝ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hpt : dist (x + t • v) x < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv1
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      have hsm : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
      exact hsm.const_add x
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪g (x + t • v), v⟫_ℝ t := by
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (g (x + t • v))) (x + t • v) :=
        hasGradientAt_iff_hasFDerivAt.mp (hb₁ hpt)
      have hc := hfd.comp_hasDerivAt t hline
      exact hc.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, v⟫_ℝ) ⟪g x, v⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪g x, v⟫_ℝ
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hquad : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪v, H v⟫_ℝ) (t * ⟪v, H v⟫_ℝ) t :=
      hsq.mul_const ⟪v, H v⟫_ℝ
    refine (((hf_t.sub_const (f x)).sub hlin).sub hquad).congr_deriv ?_
    dsimp only [φ']
    rw [inner_sub_left (g (x + t • v) - g x) (t • H v) v,
      inner_sub_left (g (x + t • v)) (g x) v, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm v (H v)]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = f y - f x - ⟪g x, v⟫_ℝ - (1 / 2 : ℝ) * ⟪v, H v⟫_ℝ := by
    dsimp [φ, v]; simp
  rw [sub_zero, div_one, hφ1] at hslope
  rw [← hslope]
  have hcv_norm : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  have hbd := hb₂ (y := c • v) (by rw [dist_zero_right]; exact lt_of_le_of_lt hcv_norm hv2)
  rw [map_smul] at hbd
  calc |φ' c|
      = |⟪g (x + c • v) - g x - c • H v, v⟫_ℝ| := rfl
    _ ≤ ‖g (x + c • v) - g x - c • H v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv_norm hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

/-- Quadratic growth on `trBox μa μb` under the second-order sufficient optimality conditions of
Proposition 1.8. -/
theorem exists_quadratic_growth_of_second_order {P : ℕ}
    {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    {Jhat : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {H : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)}
    (hBar : μBar ∈ trBox μa μb)
    (hGrad : ∀ᶠ z in 𝓝 μBar, HasGradientAt Jhat (gradJ z) z)
    (hHess : HasFDerivAt gradJ H μBar)
    (hFOC : ∀ μ ∈ trBox μa μb, 0 ≤ ⟪gradJ μBar, μ - μBar⟫_ℝ)
    (hPos : ∀ ν ∈ criticalCone μa μb (gradJ μBar) μBar, ν ≠ 0 → 0 < ⟪ν, H ν⟫_ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ μ in 𝓝 μBar, μ ∈ trBox μa μb →
      Jhat μBar + γ * ‖μ - μBar‖ ^ 2 ≤ Jhat μ := by
  by_contra hNot
  push Not at hNot
  have hSeq : ∀ n : ℕ, ∃ y : EuclideanSpace ℝ (Fin P),
      ‖y - μBar‖ < 1 / (n + 1 : ℝ) ∧ y ∈ trBox μa μb ∧
        Jhat y < Jhat μBar + (1 / (n + 1 : ℝ)) * ‖y - μBar‖ ^ 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    obtain ⟨y, ⟨hyMem, hyLt⟩, hyBall⟩ :=
      ((hNot _ hp).and_eventually (Metric.ball_mem_nhds μBar hp)).exists
    rw [dist_eq_norm] at hyBall
    exact ⟨y, hyBall, hyMem, hyLt⟩
  choose y hyDist hyMem hyLt using hSeq
  have hyNe : ∀ n : ℕ, y n ≠ μBar := fun n hEq ↦ by
    have h := hyLt n
    rw [hEq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact lt_irrefl _ h
  let t : ℕ → ℝ := fun n ↦ ‖y n - μBar‖
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ norm_sub_pos_iff.mpr (hyNe n)
  let w : ℕ → EuclideanSpace ℝ (Fin P) := fun n ↦ (t n)⁻¹ • (y n - μBar)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 := fun n ↦ by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos n)),
      inv_mul_cancel₀ (ht_pos n).ne']
  have hw_rad : ∀ n : ℕ, w n ∈ Optimization.radialCone (trBox μa μb) μBar := fun n ↦
    ⟨hBar, (t n)⁻¹, (inv_pos.mpr (ht_pos n)).le, y n, hyMem n, rfl⟩
  let K : Set (EuclideanSpace ℝ (Fin P)) :=
    Metric.sphere 0 1 ∩ Optimization.radialCone (trBox μa μb) μBar
  have hK_compact : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin P)) 1).inter_right (isClosed_radialCone_trBox hBar)
  have hw_K : ∀ n : ℕ, w n ∈ K := fun n ↦
    ⟨by rw [Metric.mem_sphere, dist_zero_right, hw_norm n], hw_rad n⟩
  obtain ⟨wLim, hwLimK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hw_K
  have hwLim_norm : ‖wLim‖ = 1 := by
    have h := hwLimK.1; rwa [Metric.mem_sphere, dist_zero_right] at h
  have hwLim_ne : wLim ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwLim_norm; norm_num at hwLim_norm
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (ht_pos n).le) fun n ↦ (hyDist n).le
  have hy_lim : Tendsto y atTop (𝓝 μBar) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht_zero ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos n)] at hn
    rwa [dist_eq_norm]
  -- Step 1: show `⟪gradJ μBar, wLim⟫_ℝ = 0`, so `wLim ∈ criticalCone`.
  have hGradBar : HasGradientAt Jhat (gradJ μBar) μBar := hGrad.self_of_nhds
  have hSlopeLim : Tendsto (fun k ↦ (Jhat (y (φ k)) - Jhat μBar) / t (φ k))
      atTop (𝓝 ⟪gradJ μBar, wLim⟫_ℝ) := by
    have hRem : Tendsto (fun k ↦
        (Jhat (y (φ k)) - Jhat μBar - ⟪gradJ μBar, y (φ k) - μBar⟫_ℝ) / t (φ k))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ho := (hy_lim.comp hφ_mono.tendsto_atTop).eventually
        (Asymptotics.isLittleO_iff.mp hGradBar.hasFDerivAt.isLittleO (half_pos hε))
      obtain ⟨N, hN⟩ := eventually_atTop.mp ho
      refine ⟨N, fun k hk ↦ ?_⟩
      have htk := ht_pos (φ k)
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos htk, div_lt_iff₀ htk]
      have h := hN k hk
      rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (half_lt_self hε) htk)
    have hLinLim : Tendsto (fun k ↦ ⟪gradJ μBar, w (φ k)⟫_ℝ) atTop (𝓝 ⟪gradJ μBar, wLim⟫_ℝ) :=
      (continuous_const.inner continuous_id).tendsto wLim |>.comp hφ_lim
    simpa only [zero_add] using (hRem.add hLinLim).congr fun k ↦ by
      have hne := (ht_pos (φ k)).ne'
      dsimp only [Function.comp_apply, w]
      rw [inner_smul_right]
      field_simp [hne]
      ring
  have hSlopeUpper : Tendsto (fun k ↦ (1 / (φ k + 1 : ℝ)) * t (φ k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul
        (ht_zero.comp hφ_mono.tendsto_atTop)
  have hSlopeLe : ∀ k, (Jhat (y (φ k)) - Jhat μBar) / t (φ k) ≤
      (1 / (φ k + 1 : ℝ)) * t (φ k) := fun k ↦ by
    rw [div_le_iff₀ (ht_pos (φ k))]
    have h := hyLt (φ k)
    dsimp [t] at *
    linarith [show (1 / (φ k + 1 : ℝ)) * ‖y (φ k) - μBar‖ * ‖y (φ k) - μBar‖ =
      (1 / (φ k + 1 : ℝ)) * ‖y (φ k) - μBar‖ ^ 2 by ring]
  have hInnerLe : ⟪gradJ μBar, wLim⟫_ℝ ≤ 0 :=
    le_of_tendsto_of_tendsto hSlopeLim hSlopeUpper (Eventually.of_forall hSlopeLe)
  have hInnerGe : 0 ≤ ⟪gradJ μBar, wLim⟫_ℝ := by
    rcases hwLimK.2 with ⟨_, c₁, hc₁, μ, hμ, rfl⟩
    rw [inner_smul_right]
    exact mul_nonneg hc₁ (hFOC μ hμ)
  have hInnerZero : ⟪gradJ μBar, wLim⟫_ℝ = 0 := le_antisymm hInnerLe hInnerGe
  have hwLim_crit : wLim ∈ criticalCone μa μb (gradJ μBar) μBar :=
    ⟨hwLimK.2, hInnerZero⟩
  -- Step 2: contradict `0 < ⟪wLim, H wLim⟫_ℝ` via second-order Peano Taylor bound.
  have hCurvPos : 0 < ⟪wLim, H wLim⟫_ℝ := hPos wLim hwLim_crit hwLim_ne
  let ε : ℝ := ⟪wLim, H wLim⟫_ℝ / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hTaylorEv := (hy_lim.comp hφ_mono.tendsto_atTop).eventually
    (peano_taylor_grad hGrad hHess hε)
  have hQuadLim : Tendsto
      (fun k ↦ (1 / 2 : ℝ) * ⟪w (φ k), H (w (φ k))⟫_ℝ - ε)
      atTop (𝓝 ((1 / 2 : ℝ) * ⟪wLim, H wLim⟫_ℝ - ε)) :=
    ((continuous_const.mul (continuous_id.inner H.continuous)).sub continuous_const).tendsto wLim
      |>.comp hφ_lim
  have hInvZero : Tendsto (fun k ↦ 1 / (φ k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hQuadLe : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * ⟪w (φ k), H (w (φ k))⟫_ℝ - ε ≤ 1 / (φ k + 1 : ℝ) := by
    filter_upwards [hTaylorEv] with k hk
    dsimp only [Function.comp_apply] at hk
    have htk := ht_pos (φ k)
    have htk2 : 0 < t (φ k) ^ 2 := sq_pos_of_pos htk
    have hFOC_k : 0 ≤ ⟪gradJ μBar, y (φ k) - μBar⟫_ℝ := hFOC (y (φ k)) (hyMem (φ k))
    have hLo := (abs_le.mp hk).1
    have hUpper := hyLt (φ k)
    have hScale : ⟪y (φ k) - μBar, H (y (φ k) - μBar)⟫_ℝ =
        t (φ k) ^ 2 * ⟪w (φ k), H (w (φ k))⟫_ℝ := by
      have hyw : y (φ k) - μBar = t (φ k) • w (φ k) := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ htk.ne', one_smul]
      conv_lhs => rw [hyw]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    dsimp [t] at htk2 hScale
    have hComb : ((1 / 2 : ℝ) * ⟪w (φ k), H (w (φ k))⟫_ℝ - ε) * ‖y (φ k) - μBar‖ ^ 2 ≤
        (1 / (φ k + 1 : ℝ)) * ‖y (φ k) - μBar‖ ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hComb htk2
  have hLimLe : (1 / 2 : ℝ) * ⟪wLim, H wLim⟫_ℝ - ε ≤ 0 :=
    le_of_tendsto_of_tendsto hQuadLim hInvZero hQuadLe
  dsimp [ε] at hLimLe
  linarith

/-- Proposition 1.8: if `μBar ∈ trBox μa μb` satisfies the
first-order necessary optimality variational inequality and the reduced Hessian `H` is positive
definite on `criticalCone μa μb (gradJ μBar) μBar \ {0}`, then `μBar` is a strict local minimizer
of `Jhat` on `trBox μa μb` (`Optimization.IsStrictLocalMinOn`). -/
theorem strictLocalMinOn_of_second_order {P : ℕ}
    {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    {Jhat : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {H : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)}
    (hBar : μBar ∈ trBox μa μb)
    (hGrad : ∀ᶠ z in 𝓝 μBar, HasGradientAt Jhat (gradJ z) z)
    (hHess : HasFDerivAt gradJ H μBar)
    (hFOC : ∀ μ ∈ trBox μa μb, 0 ≤ ⟪gradJ μBar, μ - μBar⟫_ℝ)
    (hPos : ∀ ν ∈ criticalCone μa μb (gradJ μBar) μBar, ν ≠ 0 → 0 < ⟪ν, H ν⟫_ℝ) :
    Optimization.IsStrictLocalMinOn Jhat (trBox μa μb) μBar := by
  obtain ⟨γ, hγ, hGrow⟩ := exists_quadratic_growth_of_second_order hBar hGrad hHess hFOC hPos
  exact Optimization.isStrictLocalMinOn_of_quadratic_growth hBar hγ hGrow

section SmallResidualOptimality

/-- `i`-th coordinate linear functional of the Gauss–Newton part `H_GN` of the reduced Hessian
(Remark 1.9, `\cite[Section 3.3]{Vol2001}`). -/
noncomputable def reducedGaussNewtonCoordFDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u : V) (k_μ : V →L[ℝ] V →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) : StrongDual ℝ (EuclideanSpace ℝ (Fin P)) :=
  let ei := EuclideanSpace.single i (1 : ℝ)
  (dj ei).comp du + (2 : ℝ) • ((dk ei).flip u).comp du +
    (ContinuousLinearMap.apply ℝ ℝ (du ei)).comp dj +
    (2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ u).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) (du ei)).comp dk)) +
    (2 : ℝ) • (k_μ (du ei)).comp du +
    ((ContinuousLinearMap.apply ℝ ℝ ei).comp d2Θ +
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).comp d2j) +
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp
          ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).comp d2k)))

/-- Evaluation of `reducedGaussNewtonCoordFDeriv` on a direction `ν`. -/
@[simp, grind =]
theorem reducedGaussNewtonCoordFDeriv_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u : V) (k_μ : V →L[ℝ] V →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) (ν : EuclideanSpace ℝ (Fin P)) :
    reducedGaussNewtonCoordFDeriv u k_μ du dj dk d2Θ d2j d2k i ν =
      let ei := EuclideanSpace.single i (1 : ℝ)
      dj ei (du ν) + 2 * dk ei (du ν) u + dj ν (du ei) + 2 * dk ν (du ei) u +
        2 * k_μ (du ei) (du ν) + (d2Θ ν ei + d2j ν ei u + d2k ν ei u u) := by rfl

/-- Gauss–Newton part `H_GN : ℝ^P →L[ℝ] ℝ^P` of the reduced Hessian (independent of the adjoint
state `p`, Remark 1.9). -/
noncomputable def reducedGaussNewtonCLM {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u : V) (k_μ : V →L[ℝ] V →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) :
    EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      reducedGaussNewtonCoordFDeriv u k_μ du dj dk d2Θ d2j d2k i)

/-- Coordinate evaluation of `reducedGaussNewtonCLM` in direction `ν`. -/
@[simp]
theorem reducedGaussNewtonCLM_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u : V) (k_μ : V →L[ℝ] V →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (dj : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    (reducedGaussNewtonCLM u k_μ du dj dk d2Θ d2j d2k ν) i =
      let ei := EuclideanSpace.single i (1 : ℝ)
      dj ei (du ν) + 2 * dk ei (du ν) u + dj ν (du ei) + 2 * dk ν (du ei) u +
        2 * k_μ (du ei) (du ν) + (d2Θ ν ei + d2j ν ei u + d2k ν ei u u) := by rfl

/-- `i`-th coordinate linear functional of the adjoint-residual Hessian operator `H_res`
(Remark 1.9, linear in the adjoint state `p`). -/
noncomputable def reducedResidualHessianCoordFDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u p : V)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) : StrongDual ℝ (EuclideanSpace ℝ (Fin P)) :=
  let ei := EuclideanSpace.single i (1 : ℝ);
  -(((da ei).flip p).comp du) -
    (ContinuousLinearMap.apply ℝ ℝ p).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) (du ei)).comp da) +
    (ContinuousLinearMap.apply ℝ ℝ p).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) ei).comp d2l) -
    (ContinuousLinearMap.apply ℝ ℝ p).comp
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ V) u).comp
        ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] ℝ) ei).comp d2a))

/-- Evaluation of `reducedResidualHessianCoordFDeriv` on a direction `ν`. -/
@[simp, grind =]
theorem reducedResidualHessianCoordFDeriv_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u p : V)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (i : Fin P) (ν : EuclideanSpace ℝ (Fin P)) :
    reducedResidualHessianCoordFDeriv u p du da d2l d2a i ν =
      let ei := EuclideanSpace.single i (1 : ℝ);
      -da ei (du ν) p - da ν (du ei) p + d2l ν ei p - d2a ν ei u p := by rfl

/-- Adjoint-residual part `H_res : ℝ^P →L[ℝ] ℝ^P` of the reduced Hessian (Remark 1.9). -/
noncomputable def reducedResidualHessianCLM {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u p : V)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) :
    EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin P ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦
      reducedResidualHessianCoordFDeriv u p du da d2l d2a i)

/-- Coordinate evaluation of `reducedResidualHessianCLM` in direction `ν`. -/
@[simp]
theorem reducedResidualHessianCLM_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u p : V)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    (ν : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    (reducedResidualHessianCLM u p du da d2l d2a ν) i =
      let ei := EuclideanSpace.single i (1 : ℝ);
      -da ei (du ν) p - da ν (du ei) p + d2l ν ei p - d2a ν ei u p := by rfl

/-- Exact algebraic decomposition `Ĥ_μ = H_GN + H_res` of the reduced Hessian (Remark 1.9),
eliminating the dual sensitivity `dp` via `primalSens_eq` and `dualSens_eq`. -/
theorem reducedGaussNewtonCLM_add_residualHessianCLM_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {P : ℕ}
    {a k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    (da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ))
    {μ : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μ)) :
    reducedGaussNewtonCLM (primalSol a l μ) (k μ) (primalSens a l da dl μ)
        dj dk d2Θ d2j d2k +
      reducedResidualHessianCLM (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l da dl μ) da d2l d2a =
      reducedHessianCLM (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l da dl μ) (dualSens a j k l da dk dj dl μ)
        dj dl dk da d2Θ d2j d2l d2k d2a := by
  ext ν i
  rw [add_apply, PiLp.add_apply, reducedGaussNewtonCLM_apply,
    reducedResidualHessianCLM_apply, reducedHessianCLM_apply]
  have h1 := primalSens_eq l da dl hCoerc (EuclideanSpace.single i 1)
    (dualSens a j k l da dk dj dl μ ν)
  have h2 := dualSens_eq j k l da dk dj dl hCoerc ν
    (primalSens a l da dl μ (EuclideanSpace.single i 1))
  dsimp only
  linarith

/-- Lax–Milgram stability bound on the adjoint state norm in terms of the state-partial cost
residual: `‖p_μ‖ ≤ c₀⁻¹ * ‖∂_u J(u_μ, μ)‖`. -/
theorem norm_dualSol_le_of_partialUCost {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {P : ℕ}
    {a k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hCoerc : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a μ v v)
    (hk_symm : ∀ v w : V, k μ v w = k μ w v) :
    ‖dualSol a j k l μ‖ ≤ c₀⁻¹ * ‖partialUCost j k (primalSol a l μ) μ‖ := by
  let p := dualSol a j k l μ
  have hCoerc' : IsCoercive (a μ) := ⟨c₀, hc₀, fun v ↦ by simpa [sq, mul_assoc] using hCoerc v⟩
  by_cases hp0 : ‖p‖ = 0
  · rw [show ‖dualSol a j k l μ‖ = 0 from hp0]
    exact mul_nonneg (inv_nonneg.mpr hc₀.le) (norm_nonneg _)
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    have hAdj := dualSol_adjoint_eq j k l hCoerc' p
    have hPar := partialUCost_apply_of_symm j hk_symm (primalSol a l μ) p
    have hLow : c₀ * ‖p‖ ^ 2 ≤ a μ p p := hCoerc p
    have hUp : a μ p p ≤ ‖partialUCost j k (primalSol a l μ) μ‖ * ‖p‖ := by
      have h1 : partialUCost j k (primalSol a l μ) μ p ≤
          ‖partialUCost j k (primalSol a l μ) μ‖ * ‖p‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((partialUCost j k (primalSol a l μ) μ).le_opNorm p))
      dsimp only [p] at hAdj h1 ⊢
      linarith
    have hMul : (c₀ * ‖p‖) * ‖p‖ ≤ ‖partialUCost j k (primalSol a l μ) μ‖ * ‖p‖ := by
      calc (c₀ * ‖p‖) * ‖p‖ = c₀ * ‖p‖ ^ 2 := by ring
        _ ≤ a μ p p := hLow
        _ ≤ ‖partialUCost j k (primalSol a l μ) μ‖ * ‖p‖ := hUp
    have hDiv := le_of_mul_le_mul_right hMul hp_pos
    calc ‖p‖ = c₀⁻¹ * (c₀ * ‖p‖) := by field_simp [hc₀.ne']
      _ ≤ c₀⁻¹ * ‖partialUCost j k (primalSol a l μ) μ‖ :=
          mul_le_mul_of_nonneg_left hDiv (inv_nonneg.mpr hc₀.le)

/-- Operator-norm bound on `reducedResidualHessianCLM` linear in `‖p‖`. -/
theorem norm_reducedResidualHessianCLM_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : ℕ} (u p : V)
    (du : EuclideanSpace ℝ (Fin P) →L[ℝ] V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) :
    let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :=
      inferInstance
    let _ : NormedAddCommGroup
        (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V) :=
      inferInstance
    let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
        (V →L[ℝ] V →L[ℝ] ℝ)) := inferInstance
    ‖reducedResidualHessianCLM u p du da d2l d2a‖ ≤
      Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖u‖) * ‖p‖ := by
  intro _ _ _ _
  let M : ℝ := (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖u‖) * ‖p‖
  have hM_nn : 0 ≤ M := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ν ↦ ?_
  have hCoord : ∀ i : Fin P, |(reducedResidualHessianCLM u p du da d2l d2a ν) i| ≤ M * ‖ν‖ := by
    intro i
    let ei : EuclideanSpace ℝ (Fin P) := EuclideanSpace.single i (1 : ℝ)
    have hei : ‖ei‖ = 1 := by simp [ei]
    rw [reducedResidualHessianCLM_apply]
    dsimp only
    have t1 : |da ei (du ν) p| ≤ ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ := by
      have hb : ‖da ei (du ν) p‖ ≤ ‖da ei (du ν)‖ * ‖p‖ := (da ei (du ν)).le_opNorm p
      have hc : ‖da ei (du ν)‖ ≤ ‖da ei‖ * ‖du ν‖ := (da ei).le_opNorm (du ν)
      have hd : ‖da ei‖ ≤ ‖da‖ * ‖ei‖ := da.le_opNorm ei
      have he : ‖du ν‖ ≤ ‖du‖ * ‖ν‖ := du.le_opNorm ν
      rw [Real.norm_eq_abs] at hb
      rw [hei, mul_one] at hd
      calc |da ei (du ν) p| ≤ ‖da ei (du ν)‖ * ‖p‖ := hb
        _ ≤ (‖da‖ * (‖du‖ * ‖ν‖)) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul hd he (norm_nonneg _) (norm_nonneg _)))
              (norm_nonneg p)
        _ = ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ := by ring
    have t2 : |da ν (du ei) p| ≤ ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ := by
      have hb : ‖da ν (du ei) p‖ ≤ ‖da ν (du ei)‖ * ‖p‖ := (da ν (du ei)).le_opNorm p
      have hc : ‖da ν (du ei)‖ ≤ ‖da ν‖ * ‖du ei‖ := (da ν).le_opNorm (du ei)
      have hd : ‖da ν‖ ≤ ‖da‖ * ‖ν‖ := da.le_opNorm ν
      have he : ‖du ei‖ ≤ ‖du‖ := by simpa [hei] using du.le_opNorm ei
      rw [Real.norm_eq_abs] at hb
      calc |da ν (du ei) p| ≤ ‖da ν (du ei)‖ * ‖p‖ := hb
        _ ≤ ((‖da‖ * ‖ν‖) * ‖du‖) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul hd he (norm_nonneg _) (by positivity)))
              (norm_nonneg p)
        _ = ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ := by ring
    have t3 : |d2l ν ei p| ≤ ‖d2l‖ * ‖p‖ * ‖ν‖ := by
      have hb : ‖d2l ν ei p‖ ≤ ‖d2l ν ei‖ * ‖p‖ := (d2l ν ei).le_opNorm p
      have hc : ‖d2l ν ei‖ ≤ ‖d2l ν‖ * ‖ei‖ := (d2l ν).le_opNorm ei
      have hd : ‖d2l ν‖ ≤ ‖d2l‖ * ‖ν‖ := d2l.le_opNorm ν
      rw [Real.norm_eq_abs] at hb
      rw [hei, mul_one] at hc
      calc |d2l ν ei p| ≤ ‖d2l ν ei‖ * ‖p‖ := hb
        _ ≤ (‖d2l‖ * ‖ν‖) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (hc.trans hd) (norm_nonneg p)
        _ = ‖d2l‖ * ‖p‖ * ‖ν‖ := by ring
    have t4 : |d2a ν ei u p| ≤ ‖d2a‖ * ‖u‖ * ‖p‖ * ‖ν‖ := by
      have hb : ‖d2a ν ei u p‖ ≤ ‖d2a ν ei u‖ * ‖p‖ := (d2a ν ei u).le_opNorm p
      have hc : ‖d2a ν ei u‖ ≤ ‖d2a ν ei‖ * ‖u‖ := (d2a ν ei).le_opNorm u
      have hd : ‖d2a ν ei‖ ≤ ‖d2a ν‖ * ‖ei‖ := (d2a ν).le_opNorm ei
      have he : ‖d2a ν‖ ≤ ‖d2a‖ * ‖ν‖ := d2a.le_opNorm ν
      rw [Real.norm_eq_abs] at hb
      rw [hei, mul_one] at hd
      calc |d2a ν ei u p| ≤ ‖d2a ν ei u‖ * ‖p‖ := hb
        _ ≤ ((‖d2a‖ * ‖ν‖) * ‖u‖) * ‖p‖ :=
            mul_le_mul_of_nonneg_right
              (hc.trans (mul_le_mul_of_nonneg_right (hd.trans he) (norm_nonneg u)))
              (norm_nonneg p)
        _ = ‖d2a‖ * ‖u‖ * ‖p‖ * ‖ν‖ := by ring
    have hTri : |-da ei (du ν) p - da ν (du ei) p + d2l ν ei p - d2a ν ei u p| ≤
        |da ei (du ν) p| + |da ν (du ei) p| + |d2l ν ei p| + |d2a ν ei u p| := by
      calc |-da ei (du ν) p - da ν (du ei) p + d2l ν ei p - d2a ν ei u p|
          ≤ |-da ei (du ν) p - da ν (du ei) p + d2l ν ei p| + |d2a ν ei u p| := abs_sub _ _
        _ ≤ (|-da ei (du ν) p - da ν (du ei) p| + |d2l ν ei p|) + |d2a ν ei u p| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|-da ei (du ν) p| + |da ν (du ei) p|) + |d2l ν ei p|) + |d2a ν ei u p| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ = |da ei (du ν) p| + |da ν (du ei) p| + |d2l ν ei p| + |d2a ν ei u p| := by
            rw [abs_neg]
    calc |-da ei (du ν) p - da ν (du ei) p + d2l ν ei p - d2a ν ei u p|
        ≤ |da ei (du ν) p| + |da ν (du ei) p| + |d2l ν ei p| + |d2a ν ei u p| := hTri
      _ ≤ ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ + ‖da‖ * ‖du‖ * ‖p‖ * ‖ν‖ +
            ‖d2l‖ * ‖p‖ * ‖ν‖ + ‖d2a‖ * ‖u‖ * ‖p‖ * ‖ν‖ :=
          add_le_add (add_le_add (add_le_add t1 t2) t3) t4
      _ = M * ‖ν‖ := by dsimp [M]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hSum : ∑ i : Fin P, (reducedResidualHessianCLM u p du da d2l d2a ν i) ^ 2 ≤
      ∑ _ : Fin P, (M * ‖ν‖) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i) 2
  have hSq : (Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖u‖) * ‖p‖ * ‖ν‖) ^ 2 =
      (P : ℝ) * (M * ‖ν‖) ^ 2 := by
    rw [mul_assoc (Real.sqrt P), mul_assoc (Real.sqrt P), ← show M =
      (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖u‖) * ‖p‖ from rfl,
      ← mul_assoc (Real.sqrt P), mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
    ring
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hSq] using hSum

/-- Remark 1.9 (`paper_2.tex:456–458`, small-residual positivity): when the Gauss–Newton operator
`reducedGaussNewtonCLM` is coercive with constant `γ` on `criticalCone`, and the proved
Lax–Milgram residual bound
`Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) * c₀⁻¹ * ‖partialUCost j k uBar μBar‖`
is strictly less than `γ`, the full reduced Hessian `reducedHessianCLM` is positive definite on
`criticalCone \ {0}`. -/
theorem pos_on_criticalCone_of_small_residual {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {P : ℕ}
    (μa μb μBar : EuclideanSpace ℝ (Fin P))
    {a k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {dΘ : StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)}
    {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hCoerc : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a μBar v v)
    (hk_symm : ∀ v w : V, k μBar v w = k μBar w v)
    (hGN : ∀ ν ∈ criticalCone μa μb (reducedGradVec (primalSol a l μBar) (dualSol a j k l μBar)
        dΘ dj dl dk da) μBar,
      γ * ‖ν‖ ^ 2 ≤ ⟪ν, reducedGaussNewtonCLM (primalSol a l μBar) (k μBar)
        (primalSens a l da dl μBar) dj dk d2Θ d2j d2k ν⟫_ℝ)
    (hSmall :
      let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :=
        inferInstance
      let _ : NormedAddCommGroup
          (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V) :=
        inferInstance
      let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
          (V →L[ℝ] V →L[ℝ] ℝ)) := inferInstance
      (Real.sqrt P * (2 * ‖da‖ * ‖primalSens a l da dl μBar‖ + ‖d2l‖ +
        ‖d2a‖ * ‖primalSol a l μBar‖) * c₀⁻¹) *
        ‖partialUCost j k (primalSol a l μBar) μBar‖ < γ) :
    ∀ ν ∈ criticalCone μa μb (reducedGradVec (primalSol a l μBar) (dualSol a j k l μBar)
        dΘ dj dl dk da) μBar,
      ν ≠ 0 →
      0 < ⟪ν, reducedHessianCLM (primalSol a l μBar) (dualSol a j k l μBar)
        (primalSens a l da dl μBar) (dualSens a j k l da dk dj dl μBar)
        dj dl dk da d2Θ d2j d2l d2k d2a ν⟫_ℝ := by
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :=
    inferInstance
  let _ : NormedAddCommGroup
      (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V) :=
    inferInstance
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)) := inferInstance
  have hCoerc' : IsCoercive (a μBar) := ⟨c₀, hc₀, fun v ↦ by simpa [sq, mul_assoc] using hCoerc v⟩
  let uBar := primalSol a l μBar
  let pBar := dualSol a j k l μBar
  let du := primalSens a l da dl μBar
  let H_GN := reducedGaussNewtonCLM uBar (k μBar) du dj dk d2Θ d2j d2k
  let H_res := reducedResidualHessianCLM uBar pBar du da d2l d2a
  have hSplit := reducedGaussNewtonCLM_add_residualHessianCLM_eq (j := j) (k := k) (l := l)
    da dk dj dl d2Θ d2j d2l d2k d2a hCoerc'
  have hp_bd : ‖pBar‖ ≤ c₀⁻¹ * ‖partialUCost j k uBar μBar‖ :=
    norm_dualSol_le_of_partialUCost j l hc₀ hCoerc hk_symm
  have hRes_bd : ‖H_res‖ ≤ Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) * ‖pBar‖ :=
    norm_reducedResidualHessianCLM_le uBar pBar du da d2l d2a
  have hRes_lt : ‖H_res‖ < γ := by
    have hCoef_nn : 0 ≤ Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) := by
      positivity
    calc ‖H_res‖ ≤ Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) * ‖pBar‖ := hRes_bd
      _ ≤ Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) *
            (c₀⁻¹ * ‖partialUCost j k uBar μBar‖) :=
          mul_le_mul_of_nonneg_left hp_bd hCoef_nn
      _ = (Real.sqrt P * (2 * ‖da‖ * ‖du‖ + ‖d2l‖ + ‖d2a‖ * ‖uBar‖) * c₀⁻¹) *
            ‖partialUCost j k uBar μBar‖ := by ring
      _ < γ := hSmall
  intro ν hν hν_ne
  rw [← hSplit, add_apply, inner_add_right]
  have hν_pos : 0 < ‖ν‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hν_ne)
  have hResQuad : |⟪ν, H_res ν⟫_ℝ| ≤ ‖H_res‖ * ‖ν‖ ^ 2 := by
    calc |⟪ν, H_res ν⟫_ℝ| ≤ ‖ν‖ * ‖H_res ν‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ν‖ * (‖H_res‖ * ‖ν‖) := mul_le_mul_of_nonneg_left (H_res.le_opNorm ν) (norm_nonneg ν)
      _ = ‖H_res‖ * ‖ν‖ ^ 2 := by ring
  have hGap : 0 < (γ - ‖H_res‖) * ‖ν‖ ^ 2 := mul_pos (sub_pos.mpr hRes_lt) hν_pos
  linarith [hGN ν hν, (abs_le.mp hResQuad).1]

/-- Remark 1.9 (`paper_2.tex:456–458`): under the first-order necessary condition at `μBar`,
Gauss–Newton coercivity on the critical cone, and small state-partial residual
`‖partialUCost j k uBar μBar‖`, `μBar` is a strict local minimizer of `reducedCost Θ j k a l`
on `trBox μa μb`. -/
theorem strictLocalMinOn_of_small_residual {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {P : ℕ}
    {μa μb μBar : EuclideanSpace ℝ (Fin P)}
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {dΘ : EuclideanSpace ℝ (Fin P) → StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {dj dl : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {dk da : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {d2Θ : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin P))}
    {d2j d2l : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {d2k d2a : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
      (V →L[ℝ] V →L[ℝ] ℝ)}
    {c₀ γ : ℝ} (hBar : μBar ∈ trBox μa μb)
    (hc₀ : 0 < c₀) (hCoerc : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a μBar v v)
    (hNear : ∀ᶠ ν in 𝓝 μBar,
      (∀ v w : V, k ν v w = k ν w v) ∧
        HasFDerivAt Θ (dΘ ν) ν ∧ HasFDerivAt j (dj ν) ν ∧
        HasFDerivAt k (dk ν) ν ∧ HasFDerivAt a (da ν) ν ∧ HasFDerivAt l (dl ν) ν)
    (hdΘ : HasFDerivAt dΘ d2Θ μBar) (hdj : HasFDerivAt dj d2j μBar)
    (hdk : HasFDerivAt dk d2k μBar) (hda : HasFDerivAt da d2a μBar) (hdl : HasFDerivAt dl d2l μBar)
    (hFOC : ∀ μ ∈ trBox μa μb, 0 ≤ ⟪reducedGradVec (primalSol a l μBar) (dualSol a j k l μBar)
      (dΘ μBar) (dj μBar) (dl μBar) (dk μBar) (da μBar), μ - μBar⟫_ℝ)
    (hGN : ∀ ν ∈ criticalCone μa μb (reducedGradVec (primalSol a l μBar) (dualSol a j k l μBar)
        (dΘ μBar) (dj μBar) (dl μBar) (dk μBar) (da μBar)) μBar,
      γ * ‖ν‖ ^ 2 ≤ ⟪ν, reducedGaussNewtonCLM (primalSol a l μBar) (k μBar)
        (primalSens a l (da μBar) (dl μBar) μBar) (dj μBar) (dk μBar) d2Θ d2j d2k ν⟫_ℝ)
    (hSmall :
      let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)) :=
        inferInstance
      let _ : NormedAddCommGroup
          (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V) :=
        inferInstance
      let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P) →L[ℝ]
          (V →L[ℝ] V →L[ℝ] ℝ)) := inferInstance
      (Real.sqrt P * (2 * ‖da μBar‖ * ‖primalSens a l (da μBar) (dl μBar) μBar‖ + ‖d2l‖ +
        ‖d2a‖ * ‖primalSol a l μBar‖) * c₀⁻¹) *
        ‖partialUCost j k (primalSol a l μBar) μBar‖ < γ) :
    Optimization.IsStrictLocalMinOn (reducedCost Θ j k a l) (trBox μa μb) μBar := by
  have hCoerc' : IsCoercive (a μBar) := ⟨c₀, hc₀, fun v ↦ by simpa [sq, mul_assoc] using hCoerc v⟩
  rcases hNear.self_of_nhds with ⟨hk_symm_bar, _, hj, hk, ha, hl⟩
  obtain ⟨c, hc, hBall⟩ := exists_coercive_ball hCoerc'
  have ha_near : ∀ᶠ ν in 𝓝 μBar, IsCoercive (a ν) := by
    filter_upwards [Metric.tendsto_nhds.mp ha.continuousAt (c / 2) (half_pos hc)] with ν hν
    rw [dist_eq_norm] at hν
    exact (hBall (a ν) hν.le).2
  have hk_symm_near : ∀ᶠ ν in 𝓝 μBar, ∀ v w : V, k ν v w = k ν w v :=
    hNear.mono fun _ h ↦ h.1
  let gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := fun ν ↦
    reducedGradVec (primalSol a l ν) (dualSol a j k l ν) (dΘ ν) (dj ν) (dl ν) (dk ν) (da ν)
  have hGrad : ∀ᶠ z in 𝓝 μBar, HasGradientAt (reducedCost Θ j k a l) (gradJ z) z := by
    filter_upwards [ha_near, hNear] with z hCz ⟨hksz, hΘz, hjz, hkz, haz, hlz⟩
    exact hasGradientAt_reducedCost hCz hksz hΘz hjz hkz haz hlz
  have hHess := hasFDerivAt_reducedGradVec_of_eventually_symm hCoerc' hk_symm_near
    hj hk ha hl hdΘ hdj hdk hda hdl
  have hPos := pos_on_criticalCone_of_small_residual μa μb μBar (dΘ := dΘ μBar)
    hc₀ hCoerc hk_symm_bar hGN hSmall
  exact strictLocalMinOn_of_second_order hBar hGrad hHess hFOC hPos

end SmallResidualOptimality

end SecondOrderOptimality

end Papers.arxiv_2012_11653
