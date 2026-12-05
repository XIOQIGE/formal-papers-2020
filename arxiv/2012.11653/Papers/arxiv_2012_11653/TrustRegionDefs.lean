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

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Adaptive Projected Newton Trust-Region Definitions and Loop Invariants

Formalization of the bilateral parameter box, Euclidean box projection, projected-ray monotonicity
(Lemma 3.3), Kelley projected-gradient inequality (Lemma 3.5), projected Newton
$\varepsilon$-active-set operator $\mathcal{R}_r^{(k)}(\mu)$, approximated generalized Cauchy (AGC)
point (Definition 3.1), optional enrichment flag, Algorithm 1 step semantics, uniform gradient
boundedness (Corollary 3.2), and loop invariants (Lemmas 3.4 and 3.7) from Section 3 of
Banholzer, Keil, Mechelli, Ohlberger, Schindler, and Volkwein (`arXiv:2012.11653v1`), under
standard Lean axioms.

## Main declarations

- **Parameter box and projection**: `trBox`, `trBox_def`, `mem_trBox_iff`, `trBox_eq_euclideanBox`,
  `nonempty_trBox_iff`, `isClosed_trBox`, `convex_trBox`, `isCompact_trBox`, `boxProj`,
  `boxProj_def`, `boxProj_apply`, `boxProj_eq_max_min`, `boxProj_mem`, `boxProj_eq_self_of_mem`,
  `inner_sub_boxProj_le_zero`, `boxProj_eq_metricProj`, `lipschitzWith_one_boxProj`,
  `norm_boxProj_sub_le`, `continuous_boxProj`, `norm_sub_boxProj_eq_zero_iff`.
- **Projected-ray monotonicity and Kelley descent**: `abs_sub_boxProj_smul_ge`,
  `norm_sub_boxProj_smul_ge`, `norm_sub_boxProj_smul_sq_le`, `norm_sub_boxProj_pow_smul_sq_le`.
- **Projected Newton active-set operator and trust-region conditions**: `epsActiveSet`,
  `epsActiveSet_def`, `mem_epsActiveSet_iff`, `projNewtonMatrix`, `projNewtonMatrix_def`,
  `projNewtonMatrix_apply`, `isSymm_projNewtonMatrix`, `posDef_projNewtonMatrix`,
  `trialStepPoint`, `trialStepPoint_def`, `SatisfiesArmijo`, `satisfiesArmijo_iff`,
  `trErrorRatio`, `trErrorRatio_def`, `SatisfiesArmijoAndTR`, `satisfiesArmijoAndTR_iff`,
  `focResidual`, `focResidual_def`, `SatisfiesSubproblemStop`, `satisfiesSubproblemStop_iff`,
  `agcIndex`, `agcIndex_spec`, `agcIndex_le`, `agcPoint`, `agcPoint_def`, `actualPredictedRatio`,
  `actualPredictedRatio_def`, `SkipEnrichmentFlag`, `skipEnrichmentFlag_iff`,
  `skipEnrichmentFlag_iff_div`.
- **Algorithm 1 semantics and loop invariants**: `IsExactModelAt`, `EnrichmentOrReuse`,
  `IsTRRBAcceptedStep`, `IsTRRBRun`, `IsTRRBRun.mem_trBox`,
  `IsTRRBRun.exists_ref_gradJr_eq_gradJh`, `IsTRRBRun.finite_termination_foc`,
  `bound_grad_of_trrbRun`, `bound_grad_lip_only_counterexample`, `both_rb_errors_smaller`,
  `both_rb_errors_smaller_div`, `easdc_fulfilled`.

## Source correspondence

Anchored to Section 3.1–3.2 of
`paper_2.tex` (`arXiv:2012.11653v1`):

- Bilateral box `\Params` and projection `\Proj_\Params` (lines 239, 771–779): `trBox`, `boxProj`,
  `boxProj_eq_metricProj`, `lipschitzWith_one_boxProj`.
- Projected Newton `\varepsilon`-active set `\mathcal{A}^\varepsilon(\mu)` and operator
  `\mathcal{R}^{(k)}_r(\mu)` (lines 785–802): `epsActiveSet`, `projNewtonMatrix`,
  `isSymm_projNewtonMatrix`, `posDef_projNewtonMatrix`, `trialStepPoint`
  (Equation 3.3, `\eqref{eq:General_Opt_Step_point}`).
- Armijo `(3.4a)` (`\eqref{Armijo}`), TR radius `(3.4b)` (`\eqref{TR_radius_condition}`),
  subproblem termination `(3.5)` (`\eqref{Termination_crit_subproblem}`), Definition 3.1,
  actual-to-predicted ratio `(3.6)` (`\eqref{TR_act_decrease}`), FOC residual
  `(3.7)` (`\eqref{eq:FOC_def}`), and skip-enrichment `(3.8)`
  (`\eqref{eq:skip_enrichment_condition}`): `SatisfiesArmijo`, `trErrorRatio`,
  `SatisfiesArmijoAndTR`, `SatisfiesSubproblemStop`, `agcIndex`, `agcPoint`,
  `actualPredictedRatio`, `focResidual`, `SkipEnrichmentFlag`.
- Algorithm 1 (`\label{Alg:TR-RBmethod}`, lines 868–924): `IsTRRBAcceptedStep`, `IsTRRBRun`,
  `IsTRRBRun.finite_termination_foc`.
- Corollary 3.2 (`\label{cor:bound_grad}`, lines 958–964): `bound_grad_of_trrbRun` and
  `bound_grad_lip_only_counterexample`.
- Lemma 3.3 (`\label{lemma:PropertyOfPParams}`, lines 966–1000): `abs_sub_boxProj_smul_ge`
  (`(3.11)`, `\eqref{eq:PropertyOfPParams:Componentwise}`), `norm_sub_boxProj_smul_ge`
  (`(3.10)`, `\eqref{eq:PropertyOfPParams}`).
- Lemma 3.4 (`\label{lemma:BothRBErrorsSmaller2}`, lines 1002–1057): `both_rb_errors_smaller`
  (`(3.12)`, `\eqref{eq:BothRBErrorsSmaller2}`), `both_rb_errors_smaller_div`.
- Lemma 3.5 (`\label{lemma:kelley}`, lines 1060–1066): `norm_sub_boxProj_pow_smul_sq_le`.
- Lemma 3.7 (`\label{lemma:EASDCFulfilled}`, lines 1128–1148): `easdc_fulfilled`
  (`(3.9)`, `\eqref{Suff_decrease_condition}`).

## Formalization Notes

- Corollary 3.2 states that uniform Lipschitz continuity of
  $\nabla_\mu \hat{\mathcal{J}}_r^{(k)}$ on $\mathcal{P}$ (Assumption VI) alone implies a uniform
  bound $\|\nabla_\mu \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)})\|_2 \le C$. For general surrogate
  sequences (cf. Remark 3.9(2)), uniform Lipschitz seminorms are invariant under $k$-dependent
  affine shifts (`bound_grad_lip_only_counterexample`); for Algorithm 1 iterates (`IsTRRBRun`),
  uniform boundedness holds (`bound_grad_of_trrbRun`) because every surrogate gradient agrees with
  the continuous full-order gradient $\nabla_\mu \hat{\mathcal{J}}_h$ at its most recent enrichment
  parameter in the compact box $\mathcal{P}$.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2012_11653

/-! ### Parameter Box and Euclidean Projection -/

section ParameterBoxAndProjection

/-- Bilateral box constraint set `{μ : EuclideanSpace ℝ (Fin P) | ∀ i, μa i ≤ μ i ∧ μ i ≤ μb i}`
in parameter space `EuclideanSpace ℝ (Fin P)`. -/
def trBox {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) : Set (EuclideanSpace ℝ (Fin P)) :=
  {μ | ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i}

/-- Definitional unfolding of `trBox`. -/
theorem trBox_def {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) :
    trBox μa μb = {μ : EuclideanSpace ℝ (Fin P) | ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i} := by rfl

/-- Coordinatewise membership characterization for `trBox`. -/
@[simp, grind =]
theorem mem_trBox_iff {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)} :
    μ ∈ trBox μa μb ↔ ∀ i : Fin P, μa i ≤ μ i ∧ μ i ≤ μb i := by rfl

/-- `trBox μa μb` coincides with `Optimization.euclideanBox μa.ofLp μb.ofLp`. -/
theorem trBox_eq_euclideanBox {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) :
    trBox μa μb = Optimization.euclideanBox μa.ofLp μb.ofLp := by rfl

/-- `trBox μa μb` is nonempty iff `μa i ≤ μb i` for every coordinate `i`. -/
theorem nonempty_trBox_iff {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)} :
    (trBox μa μb).Nonempty ↔ ∀ i : Fin P, μa i ≤ μb i := by
  simpa only [trBox_eq_euclideanBox] using Optimization.nonempty_euclideanBox_iff

/-- Every bilateral parameter box `trBox μa μb` is closed. -/
theorem isClosed_trBox {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) :
    IsClosed (trBox μa μb) :=
  Optimization.isClosed_euclideanBox μa.ofLp μb.ofLp

/-- Every bilateral parameter box `trBox μa μb` is convex. -/
theorem convex_trBox {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) :
    Convex ℝ (trBox μa μb) :=
  Optimization.convex_euclideanBox μa.ofLp μb.ofLp

/-- Every bilateral parameter box `trBox μa μb` is compact. -/
theorem isCompact_trBox {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) :
    IsCompact (trBox μa μb) :=
  Optimization.isCompact_euclideanBox μa.ofLp μb.ofLp

/-- Coordinatewise projection operator onto the bilateral parameter box `trBox μa μb`. -/
noncomputable def boxProj {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) :=
  WithLp.toLp 2 fun i ↦
    if μ i ≤ μa i then μa i else if μb i ≤ μ i then μb i else μ i

/-- Definitional unfolding of `boxProj`. -/
theorem boxProj_def {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) :
    boxProj μa μb μ = WithLp.toLp 2 fun i ↦
      if μ i ≤ μa i then μa i else if μb i ≤ μ i then μb i else μ i := by rfl

/-- Coordinate evaluation of `boxProj`. -/
@[simp, grind =]
theorem boxProj_apply {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    boxProj μa μb μ i =
      if μ i ≤ μa i then μa i else if μb i ≤ μ i then μb i else μ i := by rfl

/-- Under `μa i ≤ μb i`, the coordinate formula of `boxProj` equals `max (μa i) (min (μb i) (μ i))`.
-/
theorem boxProj_eq_max_min {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (μ : EuclideanSpace ℝ (Fin P)) (i : Fin P) :
    boxProj μa μb μ i = max (μa i) (min (μb i) (μ i)) := by
  have hi := hBox i
  rw [boxProj_apply]
  split_ifs with h1 h2
  · have hm : min (μb i) (μ i) = μ i := min_eq_right (h1.trans hi)
    rw [hm, max_eq_left h1]
  · have hm : min (μb i) (μ i) = μb i := min_eq_left h2
    rw [hm, max_eq_right hi]
  · have hlt : μ i < μb i := lt_of_not_ge h2
    have hm : min (μb i) (μ i) = μ i := min_eq_right hlt.le
    rw [hm, max_eq_right (lt_of_not_ge h1).le]

/-- Whenever `∀ i, μa i ≤ μb i`, `boxProj μa μb μ` belongs to `trBox μa μb`. -/
theorem boxProj_mem {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (μ : EuclideanSpace ℝ (Fin P)) :
    boxProj μa μb μ ∈ trBox μa μb := by
  rw [mem_trBox_iff]
  intro i
  rw [boxProj_eq_max_min hBox μ i]
  exact ⟨le_max_left _ _, max_le (hBox i) (min_le_left _ _)⟩

/-- Every element of `trBox μa μb` is fixed by `boxProj μa μb`. -/
@[simp]
theorem boxProj_eq_self_of_mem {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)}
    (hμ : μ ∈ trBox μa μb) : boxProj μa μb μ = μ := by
  ext i
  have hi := mem_trBox_iff.mp hμ i
  rw [boxProj_apply]
  split_ifs with h1 h2
  · exact (le_antisymm h1 hi.1).symm
  · exact (le_antisymm hi.2 h2).symm
  · rfl

/-- Variational inequality characterizing `boxProj` as the Euclidean metric projection onto
`trBox μa μb`. -/
theorem inner_sub_boxProj_le_zero {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (μ : EuclideanSpace ℝ (Fin P)) {ν : EuclideanSpace ℝ (Fin P)} (hν : ν ∈ trBox μa μb) :
    ⟪μ - boxProj μa μb μ, ν - boxProj μa μb μ⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [PiLp.sub_apply, boxProj_apply, RCLike.inner_apply, conj_trivial]
  have hνi := mem_trBox_iff.mp hν i
  split_ifs with h1 h2
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hνi.1) (sub_nonpos.mpr h1)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hνi.2) (sub_nonneg.mpr h2)
  · simp

/-- Identification of `boxProj μa μb` with `Optimization.metricProj (trBox μa μb)`. -/
theorem boxProj_eq_metricProj {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (μ : EuclideanSpace ℝ (Fin P)) :
    boxProj μa μb μ = Optimization.metricProj (trBox μa μb) μ :=
  (Optimization.eq_metricProj_iff (nonempty_trBox_iff.mpr hBox) (isClosed_trBox μa μb)
    (convex_trBox μa μb)).mpr ⟨boxProj_mem hBox μ, fun _ hν ↦ inner_sub_boxProj_le_zero μ hν⟩

/-- Global `1`-Lipschitz continuity of `boxProj μa μb` when `∀ i, μa i ≤ μb i`. -/
theorem lipschitzWith_one_boxProj {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) :
    LipschitzWith 1 (boxProj μa μb) := by
  simpa only [show boxProj μa μb = Optimization.metricProj (trBox μa μb) from
    funext (boxProj_eq_metricProj hBox)] using
    Optimization.lipschitzWith_one_metricProj (trBox μa μb)

/-- Norm non-expansiveness of `boxProj μa μb` under `∀ i, μa i ≤ μb i`. -/
theorem norm_boxProj_sub_le {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (μ ν : EuclideanSpace ℝ (Fin P)) :
    ‖boxProj μa μb μ - boxProj μa μb ν‖ ≤ ‖μ - ν‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (lipschitzWith_one_boxProj hBox).dist_le_mul μ ν

/-- Continuity of `boxProj μa μb` when `∀ i, μa i ≤ μb i`. -/
theorem continuous_boxProj {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) : Continuous (boxProj μa μb) :=
  (lipschitzWith_one_boxProj hBox).continuous

/-- Variational-inequality characterization of zero projected-gradient residual. -/
theorem norm_sub_boxProj_eq_zero_iff {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) {μ : EuclideanSpace ℝ (Fin P)} (hμ : μ ∈ trBox μa μb)
    (g : EuclideanSpace ℝ (Fin P)) :
    ‖μ - boxProj μa μb (μ - g)‖ = 0 ↔ ∀ ν ∈ trBox μa μb, 0 ≤ ⟪g, ν - μ⟫_ℝ := by
  constructor
  · intro h0 ν hν
    have hEq : boxProj μa μb (μ - g) = μ := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have hvi := inner_sub_boxProj_le_zero (μ - g) hν
    rw [hEq, sub_sub_cancel_left, inner_neg_left] at hvi
    linarith
  · intro hvi
    have hEq : μ = Optimization.metricProj (trBox μa μb) (μ - g) :=
      (Optimization.eq_metricProj_iff (nonempty_trBox_iff.mpr hBox) (isClosed_trBox μa μb)
        (convex_trBox μa μb)).mpr ⟨hμ, fun ν hν ↦ by
          rw [sub_sub_cancel_left, inner_neg_left]; linarith [hvi ν hν]⟩
    rw [← boxProj_eq_metricProj hBox (μ - g)] at hEq
    rw [← hEq, sub_self, norm_zero]

end ParameterBoxAndProjection

/-! ### Projected-Ray Monotonicity and Kelley Descent -/

section RayMonotonicityAndKelley

/-- Componentwise projected-ray monotonicity: for `μ ∈ trBox μa μb`, `t ∈ [0, 1]`, and any
coordinate `i`, `t * |μ i - boxProj μa μb (μ - d) i| ≤ |μ i - boxProj μa μb (μ - t • d) i|`. -/
theorem abs_sub_boxProj_smul_ge {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (hμ : μ ∈ trBox μa μb) (d : EuclideanSpace ℝ (Fin P))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin P) :
    t * |μ i - boxProj μa μb (μ - d) i| ≤ |μ i - boxProj μa μb (μ - t • d) i| := by
  have hμi := mem_trBox_iff.mp hμ i
  have hbi := hBox i
  simp only [boxProj_eq_max_min hBox, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have ht_le : t ≤ 1 := ht.2
    by_cases hlow : μ i - t * d i ≤ μa i
    · have hmin1 : min (μb i) (μ i - t * d i) = μ i - t * d i :=
        min_eq_right (hlow.trans hbi)
      have hmax1 : max (μa i) (μ i - t * d i) = μa i := max_eq_left hlow
      have hd_pos : 0 ≤ d i := by nlinarith
      have hlow_d : μ i - d i ≤ μa i := by nlinarith
      have hmax2 : max (μa i) (min (μb i) (μ i - d i)) = μa i := by
        rw [min_eq_right (hlow_d.trans hbi), max_eq_left hlow_d]
      rw [hmin1, hmax1, hmax2]
      exact mul_le_of_le_one_left (abs_nonneg _) ht_le
    · by_cases hhigh : μb i ≤ μ i - t * d i
      · have hmin1 : min (μb i) (μ i - t * d i) = μb i := min_eq_left hhigh
        have hmax1 : max (μa i) (μb i) = μb i := max_eq_right hbi
        have hd_neg : d i ≤ 0 := by nlinarith
        have hhigh_d : μb i ≤ μ i - d i := by nlinarith
        have hmax2 : max (μa i) (min (μb i) (μ i - d i)) = μb i := by
          rw [min_eq_left hhigh_d, max_eq_right hbi]
        rw [hmin1, hmax1, hmax2]
        exact mul_le_of_le_one_left (abs_nonneg _) ht_le
      · have hlow' : μa i < μ i - t * d i := lt_of_not_ge hlow
        have hhigh' : μ i - t * d i < μb i := lt_of_not_ge hhigh
        have hlhs : max (μa i) (min (μb i) (μ i - t * d i)) = μ i - t * d i := by
          rw [min_eq_right hhigh'.le, max_eq_right hlow'.le]
        rw [hlhs, show μ i - (μ i - t * d i) = t * d i by ring, abs_mul, abs_of_pos ht_pos]
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        by_cases hd_low : μ i - d i ≤ μa i
        · have hmax2 : max (μa i) (min (μb i) (μ i - d i)) = μa i := by
            rw [min_eq_right (hd_low.trans hbi), max_eq_left hd_low]
          rw [hmax2, abs_of_nonneg (sub_nonneg.mpr hμi.1), abs_of_nonneg (by linarith : 0 ≤ d i)]
          linarith
        · by_cases hd_high : μb i ≤ μ i - d i
          · have hmax2 : max (μa i) (min (μb i) (μ i - d i)) = μb i := by
              rw [min_eq_left hd_high, max_eq_right hbi]
            rw [hmax2, abs_of_nonpos (sub_nonpos.mpr hμi.2),
              abs_of_nonpos (by linarith : d i ≤ 0)]
            linarith
          · have hmax2 : max (μa i) (min (μb i) (μ i - d i)) = μ i - d i := by
              rw [min_eq_right (lt_of_not_ge hd_high).le,
                max_eq_right (lt_of_not_ge hd_low).le]
            rw [hmax2, show μ i - (μ i - d i) = d i by ring]

/-- Projected-ray scaling inequality in `ℓ²`: for `μ ∈ trBox μa μb` and `t ∈ [0, 1]`,
`t * ‖μ - boxProj μa μb (μ - d)‖ ≤ ‖μ - boxProj μa μb (μ - t • d)‖`. -/
theorem norm_sub_boxProj_smul_ge {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (hμ : μ ∈ trBox μa μb) (d : EuclideanSpace ℝ (Fin P))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * ‖μ - boxProj μa μb (μ - d)‖ ≤ ‖μ - boxProj μa μb (μ - t • d)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomp := abs_sub_boxProj_smul_ge hBox hμ d ht i
  have hsq : (t * |μ i - boxProj μa μb (μ - d) i|) ^ 2 ≤
      |μ i - boxProj μa μb (μ - t • d) i| ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ht.1 (abs_nonneg _)) hcomp 2
  simpa only [mul_pow, sq_abs, PiLp.sub_apply] using hsq

/-- General nonnegative-step projected-gradient inner-product bound (Kelley): for any `0 ≤ α`
and `μ ∈ trBox μa μb`,
`‖μ - boxProj μa μb (μ - α • g)‖ ^ 2 ≤ α * ⟪g, μ - boxProj μa μb (μ - α • g)⟫_ℝ`. -/
theorem norm_sub_boxProj_smul_sq_le {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (hμ : μ ∈ trBox μa μb) (g : EuclideanSpace ℝ (Fin P))
    {α : ℝ} (hα : 0 ≤ α) :
    ‖μ - boxProj μa μb (μ - α • g)‖ ^ 2 ≤ α * ⟪g, μ - boxProj μa μb (μ - α • g)⟫_ℝ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [boxProj_eq_self_of_mem hμ]
  · have hdesc := Optimization.inner_neg_smul_metricProj_le (isClosed_trBox μa μb)
      (convex_trBox μa μb) hμ g hpos
    rw [← boxProj_eq_metricProj hBox (μ - α • g)] at hdesc
    have hneg : ⟪g, μ - boxProj μa μb (μ - α • g)⟫_ℝ =
        -⟪g, boxProj μa μb (μ - α • g) - μ⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    have hnorm : ‖μ - boxProj μa μb (μ - α • g)‖ = ‖boxProj μa μb (μ - α • g) - μ‖ :=
      norm_sub_rev _ _
    rw [hneg, hnorm]
    calc ‖boxProj μa μb (μ - α • g) - μ‖ ^ 2
        = α * ((1 / α) * ‖boxProj μa μb (μ - α • g) - μ‖ ^ 2) := by
          field_simp [hpos.ne']
      _ ≤ α * (-⟪g, boxProj μa μb (μ - α • g) - μ⟫_ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos.le; linarith

/-- Kelley's projected-gradient inequality along geometric backtracking steps `κ ^ j` for
`κ ∈ (0, 1)`. -/
theorem norm_sub_boxProj_pow_smul_sq_le {P : ℕ} {μa μb μ : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i) (hμ : μ ∈ trBox μa μb) (g : EuclideanSpace ℝ (Fin P))
    (j : ℕ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖μ - boxProj μa μb (μ - (κ ^ j) • g)‖ ^ 2 ≤
      (κ ^ j) * ⟪g, μ - boxProj μa μb (μ - (κ ^ j) • g)⟫_ℝ :=
  norm_sub_boxProj_smul_sq_le hBox hμ g (pow_nonneg hκ.1.le j)

end RayMonotonicityAndKelley

/-! ### Projected Newton Active Set, Trust-Region Conditions, and AGC Point -/

section ProjectedNewtonAndTrustRegionDefs

/-- The `ε`-active coordinate set `𝒜^ε(μ)` for bilateral bounds `μa ≤ μ ≤ μb`. -/
noncomputable def epsActiveSet {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) : Finset (Fin P) :=
  Finset.univ.filter fun i ↦ μb i - μ i ≤ ε ∨ μ i - μa i ≤ ε

/-- Definitional unfolding of `epsActiveSet`. -/
theorem epsActiveSet_def {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) :
    epsActiveSet μa μb ε μ =
      Finset.univ.filter fun i ↦ μb i - μ i ≤ ε ∨ μ i - μa i ≤ ε := by rfl

/-- Membership characterization for `epsActiveSet`. -/
@[simp, grind =]
theorem mem_epsActiveSet_iff {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)} {ε : ℝ}
    {μ : EuclideanSpace ℝ (Fin P)} {i : Fin P} :
    i ∈ epsActiveSet μa μb ε μ ↔ μb i - μ i ≤ ε ∨ μ i - μa i ≤ ε := by
  simp [epsActiveSet]

/-- Reduced active-set projected Newton matrix `R(μ)`: sets rows and columns in
`epsActiveSet μa μb ε μ` to the identity and keeps `H` on the inactive principal block. -/
noncomputable def projNewtonMatrix {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    (H : Matrix (Fin P) (Fin P) ℝ) (μ : EuclideanSpace ℝ (Fin P)) :
    Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i j ↦
    if i ∈ epsActiveSet μa μb ε μ ∨ j ∈ epsActiveSet μa μb ε μ then
      if i = j then 1 else 0
    else H i j

/-- Definitional unfolding of `projNewtonMatrix`. -/
theorem projNewtonMatrix_def {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    (H : Matrix (Fin P) (Fin P) ℝ) (μ : EuclideanSpace ℝ (Fin P)) :
    projNewtonMatrix μa μb ε H μ = Matrix.of fun i j ↦
      if i ∈ epsActiveSet μa μb ε μ ∨ j ∈ epsActiveSet μa μb ε μ then
        if i = j then 1 else 0
      else H i j := by rfl

/-- Entry evaluation for `projNewtonMatrix`. -/
@[simp, grind =]
theorem projNewtonMatrix_apply {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    (H : Matrix (Fin P) (Fin P) ℝ) (μ : EuclideanSpace ℝ (Fin P)) (i j : Fin P) :
    projNewtonMatrix μa μb ε H μ i j =
      if i ∈ epsActiveSet μa μb ε μ ∨ j ∈ epsActiveSet μa μb ε μ then
        if i = j then 1 else 0
      else H i j := by rfl

/-- Symmetry of `H` is preserved by the projected Newton active-set modification
`projNewtonMatrix`. -/
theorem isSymm_projNewtonMatrix {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    {H : Matrix (Fin P) (Fin P) ℝ} (hH : H.IsSymm) (μ : EuclideanSpace ℝ (Fin P)) :
    (projNewtonMatrix μa μb ε H μ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, projNewtonMatrix_apply]
  by_cases hA : j ∈ epsActiveSet μa μb ε μ ∨ i ∈ epsActiveSet μa μb ε μ
  · rw [ite_eq_left hA, ite_eq_left hA.symm]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · rw [ite_eq_right hA, ite_eq_right (mt Or.symm hA)]
    exact hH.apply i j

/-- Positive definiteness of `H` is preserved by the projected Newton active-set modification
`projNewtonMatrix`. -/
theorem posDef_projNewtonMatrix {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P)) (ε : ℝ)
    {H : Matrix (Fin P) (Fin P) ℝ} (hH : H.PosDef) (μ : EuclideanSpace ℝ (Fin P)) :
    (projNewtonMatrix μa μb ε H μ).PosDef := by
  classical
  have hsym : (projNewtonMatrix μa μb ε H μ).IsSymm :=
    isSymm_projNewtonMatrix μa μb ε hH.isHermitian.isSymm μ
  have hherm : (projNewtonMatrix μa μb ε H μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  let A := epsActiveSet μa μb ε μ
  let vI : Fin P → ℝ := fun i ↦ if i ∈ A then 0 else v i
  have hquad : star v ⬝ᵥ (projNewtonMatrix μa μb ε H μ *ᵥ v) =
      (∑ i ∈ A, v i ^ 2) + star vI ⬝ᵥ (H *ᵥ vI) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsplit : ∀ i : Fin P,
        (∑ j : Fin P, v i * (projNewtonMatrix μa μb ε H μ i j * v j)) =
          (if i ∈ A then v i ^ 2 else 0) +
            ∑ j : Fin P, vI i * (H i j * vI j) := by
      intro i
      by_cases hi : i ∈ A
      · have hL : (∑ j : Fin P, v i * (projNewtonMatrix μa μb ε H μ i j * v j)) = v i ^ 2 := by
          refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
          · rw [projNewtonMatrix_apply, ite_eq_left (Or.inl hi), ite_eq_right hj.symm,
              zero_mul, mul_zero]
          · rw [projNewtonMatrix_apply, ite_eq_left (Or.inl hi), ite_eq_left rfl, one_mul, pow_two]
        have hR : (∑ j : Fin P, vI i * (H i j * vI j)) = 0 := by simp [vI, hi]
        rw [hL, hR, ite_eq_left hi, add_zero]
      · have hR : (∑ j : Fin P, v i * (projNewtonMatrix μa μb ε H μ i j * v j)) =
            ∑ j : Fin P, vI i * (H i j * vI j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ A
          · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
            dsimp [vI]
            rw [projNewtonMatrix_apply, ite_eq_left (Or.inr hj), ite_eq_right hij,
              ite_eq_right hi, ite_eq_left hj]
            ring
          · dsimp [vI]
            rw [projNewtonMatrix_apply, ite_eq_right (not_or.mpr ⟨hi, hj⟩),
              ite_eq_right hi, ite_eq_right hj]
        rw [hR, ite_eq_right hi, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hquad]
  have hA_nonneg : 0 ≤ ∑ i ∈ A, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hvI : vI = 0
  · have hA_pos : 0 < ∑ i ∈ A, v i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin P, v i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      have hi₀A : i₀ ∈ A := by
        by_contra hnA
        have h0 : vI i₀ = 0 := congr_fun hvI i₀
        dsimp [vI] at h0
        rw [ite_eq_right hnA] at h0
        exact hi₀ h0
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, hi₀A, sq_pos_iff.mpr hi₀⟩
    have hI0 : star vI ⬝ᵥ (H *ᵥ vI) = 0 := by simp [hvI]
    linarith
  · have hI_pos : 0 < star vI ⬝ᵥ (H *ᵥ vI) := hH.dotProduct_mulVec_pos hvI
    linarith

/-- Trial point along projected step `d` with geometric backtracking factor `κ ^ j`. -/
noncomputable def trialStepPoint {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) (κ : ℝ)
    (d : EuclideanSpace ℝ (Fin P)) (j : ℕ) : EuclideanSpace ℝ (Fin P) :=
  boxProj μa μb (μ + (κ ^ j) • d)

/-- Definitional unfolding of `trialStepPoint`. -/
theorem trialStepPoint_def {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) (κ : ℝ)
    (d : EuclideanSpace ℝ (Fin P)) (j : ℕ) :
    trialStepPoint μa μb μ κ d j = boxProj μa μb (μ + (κ ^ j) • d) := by rfl

/-- Evaluation of `trialStepPoint`. -/
@[simp]
theorem trialStepPoint_apply {P : ℕ} (μa μb μ : EuclideanSpace ℝ (Fin P)) (κ : ℝ)
    (d : EuclideanSpace ℝ (Fin P)) (j : ℕ) (i : Fin P) :
    trialStepPoint μa μb μ κ d j i = boxProj μa μb (μ + (κ ^ j) • d) i := by rfl

/-- Armijo-type sufficient decrease condition for the model `Jred` at trial point `μTrial`. -/
def SatisfiesArmijo {P : ℕ} (Jred : EuclideanSpace ℝ (Fin P) → ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) (κArm κ : ℝ)
    (μTrial : EuclideanSpace ℝ (Fin P)) (j : ℕ) : Prop :=
  Jred μTrial - Jred μ ≤ -(κArm / (κ ^ j)) * ‖μTrial - μ‖ ^ 2

/-- Characterization of `SatisfiesArmijo`. -/
@[simp, grind =]
theorem satisfiesArmijo_iff {P : ℕ} {Jred : EuclideanSpace ℝ (Fin P) → ℝ}
    {μ : EuclideanSpace ℝ (Fin P)} {κArm κ : ℝ}
    {μTrial : EuclideanSpace ℝ (Fin P)} {j : ℕ} :
    SatisfiesArmijo Jred μ κArm κ μTrial j ↔
      Jred μTrial - Jred μ ≤ -(κArm / (κ ^ j)) * ‖μTrial - μ‖ ^ 2 := by rfl

/-- Relative trust-region model error indicator `q(μ) := ΔJ(μ) / Jred(μ)`. -/
noncomputable def trErrorRatio {P : ℕ} (ΔJ Jred : EuclideanSpace ℝ (Fin P) → ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  ΔJ μ / Jred μ

/-- Definitional unfolding of `trErrorRatio`. -/
theorem trErrorRatio_def {P : ℕ} (ΔJ Jred : EuclideanSpace ℝ (Fin P) → ℝ) :
    trErrorRatio ΔJ Jred = fun μ ↦ ΔJ μ / Jred μ := by rfl

/-- Evaluation of `trErrorRatio`. -/
@[simp, grind =]
theorem trErrorRatio_apply {P : ℕ} (ΔJ Jred : EuclideanSpace ℝ (Fin P) → ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) :
    trErrorRatio ΔJ Jred μ = ΔJ μ / Jred μ := by rfl

/-- Combined Armijo and trust-region radius feasibility condition at backtracking index `j`. -/
def SatisfiesArmijoAndTR {P : ℕ} (Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ)
    (μa μb μ : EuclideanSpace ℝ (Fin P)) (κArm κ δ : ℝ)
    (d : EuclideanSpace ℝ (Fin P)) (j : ℕ) : Prop :=
  let μTrial := trialStepPoint μa μb μ κ d j
  SatisfiesArmijo Jred μ κArm κ μTrial j ∧ trErrorRatio ΔJ Jred μTrial ≤ δ

/-- Characterization of `SatisfiesArmijoAndTR`. -/
@[simp, grind =]
theorem satisfiesArmijoAndTR_iff {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    {d : EuclideanSpace ℝ (Fin P)} {j : ℕ} :
    SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ d j ↔
      SatisfiesArmijo Jred μ κArm κ (trialStepPoint μa μb μ κ d j) j ∧
        trErrorRatio ΔJ Jred (trialStepPoint μa μb μ κ d j) ≤ δ := by rfl

/-- Projected-gradient first-order criticality residual
`‖μ - boxProj μa μb (μ - gradJ μ)‖`. -/
noncomputable def focResidual {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P))
    (gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  ‖μ - boxProj μa μb (μ - gradJ μ)‖

/-- Definitional unfolding of `focResidual`. -/
theorem focResidual_def {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P))
    (gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) :
    focResidual μa μb gradJ = fun μ ↦ ‖μ - boxProj μa μb (μ - gradJ μ)‖ := by rfl

/-- Evaluation of `focResidual`. -/
@[simp, grind =]
theorem focResidual_apply {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P))
    (gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ : EuclideanSpace ℝ (Fin P)) :
    focResidual μa μb gradJ μ = ‖μ - boxProj μa μb (μ - gradJ μ)‖ := by rfl

/-- Nonnegativity of `focResidual`. -/
theorem focResidual_nonneg {P : ℕ} (μa μb : EuclideanSpace ℝ (Fin P))
    (gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ : EuclideanSpace ℝ (Fin P)) : 0 ≤ focResidual μa μb gradJ μ := by
  rw [focResidual_apply]; exact norm_nonneg _

/-- Subproblem stopping criterion: either the reduced first-order criticality residual is at most
`τSub`, or the iterate reaches the trust-region boundary band `β₂ * δ ≤ q(μ) ≤ δ`. -/
def SatisfiesSubproblemStop {P : ℕ} (Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb μ : EuclideanSpace ℝ (Fin P)) (τSub β₂ δ : ℝ) : Prop :=
  focResidual μa μb gradJr μ ≤ τSub ∨
    (β₂ * δ ≤ trErrorRatio ΔJ Jred μ ∧ trErrorRatio ΔJ Jred μ ≤ δ)

/-- Characterization of `SatisfiesSubproblemStop`. -/
@[simp, grind =]
theorem satisfiesSubproblemStop_iff {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {τSub β₂ δ : ℝ} :
    SatisfiesSubproblemStop Jred ΔJ gradJr μa μb μ τSub β₂ δ ↔
      focResidual μa μb gradJr μ ≤ τSub ∨
        (β₂ * δ ≤ trErrorRatio ΔJ Jred μ ∧ trErrorRatio ΔJ Jred μ ≤ δ) := by rfl

/-- Smallest backtracking index `j_c` satisfying the Armijo and trust-region feasibility
conditions along the projected steepest-descent direction `-gradJr μ`. -/
noncomputable def agcIndex {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j) : ℕ :=
  @Nat.find (fun j ↦ SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j)
    (Classical.decPred _) hEx

/-- Specification of `agcIndex`: satisfies `SatisfiesArmijoAndTR` along `-gradJr μ`. -/
theorem agcIndex_spec {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j) :
    SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) (agcIndex hEx) :=
  @Nat.find_spec (fun j ↦ SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j)
    (Classical.decPred _) hEx

/-- Minimality of `agcIndex`: any `j` satisfying `SatisfiesArmijoAndTR` bounds `agcIndex hEx ≤ j`.
-/
theorem agcIndex_le {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j)
    {j : ℕ} (hj : SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j) :
    agcIndex hEx ≤ j :=
  @Nat.find_min' (fun j ↦ SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j)
    (Classical.decPred _) hEx j hj

/-- Approximated generalized Cauchy (AGC) point `μ_AGC` at backtracking index `agcIndex hEx`. -/
noncomputable def agcPoint {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j) :
    EuclideanSpace ℝ (Fin P) :=
  trialStepPoint μa μb μ κ (-gradJr μ) (agcIndex hEx)

/-- Definitional unfolding of `agcPoint`. -/
theorem agcPoint_def {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μ : EuclideanSpace ℝ (Fin P)} {κArm κ δ : ℝ}
    (hEx : ∃ j : ℕ, SatisfiesArmijoAndTR Jred ΔJ μa μb μ κArm κ δ (-gradJr μ) j) :
    agcPoint hEx = trialStepPoint μa μb μ κ (-gradJr μ) (agcIndex hEx) := by rfl

/-- Actual-to-predicted reduction ratio `ϱ := (Jh μ - Jh μNext) / (Jred μ - Jred μNext)`. -/
noncomputable def actualPredictedRatio {P : ℕ} (Jh Jred : EuclideanSpace ℝ (Fin P) → ℝ)
    (μ μNext : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (Jh μ - Jh μNext) / (Jred μ - Jred μNext)

/-- Definitional unfolding of `actualPredictedRatio`. -/
theorem actualPredictedRatio_def {P : ℕ} (Jh Jred : EuclideanSpace ℝ (Fin P) → ℝ)
    (μ μNext : EuclideanSpace ℝ (Fin P)) :
    actualPredictedRatio Jh Jred μ μNext = (Jh μ - Jh μNext) / (Jred μ - Jred μNext) := by rfl

/-- Zero-guarded skip-enrichment criterion: combines trust-region trustworthiness
`q(μNext) ≤ β₃ * δNext`, relative criticality residual control
`|g_h(μNext) - g_r(μNext)| ≤ τg * g_r(μNext)`, and relative gradient error control
`‖∇ Jh(μNext) - ∇ Jr(μNext)‖ ≤ min τGrad (β₃ * δNext) * ‖∇ Jh(μNext)‖`. -/
def SkipEnrichmentFlag {P : ℕ} (Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb μNext : EuclideanSpace ℝ (Fin P)) (β₃ δNext τg τGrad : ℝ) : Prop :=
  trErrorRatio ΔJ Jred μNext ≤ β₃ * δNext ∧
    |focResidual μa μb gradJh μNext - focResidual μa μb gradJr μNext| ≤
      τg * focResidual μa μb gradJr μNext ∧
    ‖gradJh μNext - gradJr μNext‖ ≤ min τGrad (β₃ * δNext) * ‖gradJh μNext‖

/-- Characterization of `SkipEnrichmentFlag`. -/
@[simp, grind =]
theorem skipEnrichmentFlag_iff {P : ℕ} {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μNext : EuclideanSpace ℝ (Fin P)} {β₃ δNext τg τGrad : ℝ} :
    SkipEnrichmentFlag Jred ΔJ gradJh gradJr μa μb μNext β₃ δNext τg τGrad ↔
      trErrorRatio ΔJ Jred μNext ≤ β₃ * δNext ∧
        |focResidual μa μb gradJh μNext - focResidual μa μb gradJr μNext| ≤
          τg * focResidual μa μb gradJr μNext ∧
        ‖gradJh μNext - gradJr μNext‖ ≤ min τGrad (β₃ * δNext) * ‖gradJh μNext‖ := by rfl

/-- Equivalence between `SkipEnrichmentFlag` and its quotient form when the denominators
`focResidual ... gradJr μNext` and `‖gradJh μNext‖` are strictly positive. -/
theorem skipEnrichmentFlag_iff_div {P : ℕ} (Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb μNext : EuclideanSpace ℝ (Fin P)) (β₃ δNext τg τGrad : ℝ)
    (hgPos : 0 < focResidual μa μb gradJr μNext) (hgradPos : 0 < ‖gradJh μNext‖) :
    SkipEnrichmentFlag Jred ΔJ gradJh gradJr μa μb μNext β₃ δNext τg τGrad ↔
      trErrorRatio ΔJ Jred μNext ≤ β₃ * δNext ∧
        |focResidual μa μb gradJh μNext - focResidual μa μb gradJr μNext| /
          focResidual μa μb gradJr μNext ≤ τg ∧
        ‖gradJh μNext - gradJr μNext‖ / ‖gradJh μNext‖ ≤ min τGrad (β₃ * δNext) := by
  rw [skipEnrichmentFlag_iff, div_le_iff₀ hgPos, div_le_iff₀ hgradPos]

end ProjectedNewtonAndTrustRegionDefs

/-! ### Algorithm 1 Step Relation, Corollary 3.2, Lemma 3.4, and Lemma 3.7 -/

section AlgorithmAndInvariants

/-- Exactness of the surrogate triple `(Jred, ΔJ, gradJr)` relative to `(Jh, gradJh)` at `μ`. -/
def IsExactModelAt {P : ℕ} (Jh : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ : EuclideanSpace ℝ (Fin P)) : Prop :=
  ΔJ μ = 0 ∧ Jred μ = Jh μ ∧ gradJr μ = gradJh μ

/-- Characterization of `IsExactModelAt`. -/
@[simp, grind =]
theorem isExactModelAt_iff {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : EuclideanSpace ℝ (Fin P)} :
    IsExactModelAt Jh gradJh Jred ΔJ gradJr μ ↔
      ΔJ μ = 0 ∧ Jred μ = Jh μ ∧ gradJr μ = gradJh μ := by rfl

/-- Consequences of `IsExactModelAt` for `trErrorRatio` and `focResidual`. -/
theorem isExactModelAt_errors_zero {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred ΔJ : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    (μa μb : EuclideanSpace ℝ (Fin P)) {μ : EuclideanSpace ℝ (Fin P)}
    (hex : IsExactModelAt Jh gradJh Jred ΔJ gradJr μ) :
    trErrorRatio ΔJ Jred μ = 0 ∧
      focResidual μa μb gradJr μ = focResidual μa μb gradJh μ := by
  rcases isExactModelAt_iff.mp hex with ⟨hΔ, _, hg⟩
  exact ⟨by simp [hΔ], by simp [hg]⟩

/-- Model transition between outer iterates: either the surrogate model is kept unchanged (skipping
enrichment when `SkipEnrichmentFlag` holds) or updated so it is exact at `μNext`. -/
def EnrichmentOrReuse {P : ℕ} (Jh : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (Jred0 ΔJ0 : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr0 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (Jred1 ΔJ1 : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr1 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb μNext : EuclideanSpace ℝ (Fin P)) (β₃ δNext τg τGrad : ℝ) : Prop :=
  (SkipEnrichmentFlag Jred0 ΔJ0 gradJh gradJr0 μa μb μNext β₃ δNext τg τGrad ∧
      Jred1 = Jred0 ∧ ΔJ1 = ΔJ0 ∧ gradJr1 = gradJr0) ∨
    IsExactModelAt Jh gradJh Jred1 ΔJ1 gradJr1 μNext

/-- Characterization of `EnrichmentOrReuse`. -/
@[simp, grind =]
theorem enrichmentOrReuse_iff {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred0 ΔJ0 : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr0 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {Jred1 ΔJ1 : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr1 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb μNext : EuclideanSpace ℝ (Fin P)} {β₃ δNext τg τGrad : ℝ} :
    EnrichmentOrReuse Jh gradJh Jred0 ΔJ0 gradJr0 Jred1 ΔJ1 gradJr1 μa μb μNext β₃ δNext τg τGrad ↔
      (SkipEnrichmentFlag Jred0 ΔJ0 gradJh gradJr0 μa μb μNext β₃ δNext τg τGrad ∧
          Jred1 = Jred0 ∧ ΔJ1 = ΔJ0 ∧ gradJr1 = gradJr0) ∨
        IsExactModelAt Jh gradJh Jred1 ΔJ1 gradJr1 μNext := by rfl

/-- Single accepted outer step of Algorithm 1 (`TR-RBmethod`), capturing the three acceptance
branches: sufficient error-aware condition (optional enrichment), exact computation without update,
and exact computation with update. -/
structure IsTRRBAcceptedStep {P : ℕ} (Jh : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb : EuclideanSpace ℝ (Fin P)) (κArm κ β₁ β₃ ηRho τg τGrad : ℝ)
    (Jred0 ΔJ0 : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr0 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (Jred1 ΔJ1 : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr1 : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ μNext : EuclideanSpace ℝ (Fin P)) (δ δNext : ℝ) : Prop where
  /-- Feasibility of the accepted iterate in `trBox μa μb`. -/
  next_mem : μNext ∈ trBox μa μb
  /-- Nonnegativity of the objective error bound `ΔJ0 μNext`. -/
  err_nonneg : 0 ≤ ΔJ0 μNext
  /-- Certified upper bound on `|Jh μNext - Jred0 μNext|`. -/
  err_bound : |Jh μNext - Jred0 μNext| ≤ ΔJ0 μNext
  /-- Existence of a feasible AGC backtracking step from `μ`. -/
  ex_agc : ∃ j : ℕ, SatisfiesArmijoAndTR Jred0 ΔJ0 μa μb μ κArm κ δ (-gradJr0 μ) j
  /-- Disjunction of the three outer acceptance branches in Algorithm 1. -/
  branch :
    (Jred0 μNext + ΔJ0 μNext < Jred0 (agcPoint ex_agc) ∧
        (δNext = β₁⁻¹ * δ ∨ δNext = δ) ∧
        EnrichmentOrReuse Jh gradJh Jred0 ΔJ0 gradJr0 Jred1 ΔJ1 gradJr1
          μa μb μNext β₃ δNext τg τGrad) ∨
      (SkipEnrichmentFlag Jred0 ΔJ0 gradJh gradJr0 μa μb μNext β₃ δNext τg τGrad ∧
        ηRho ≤ actualPredictedRatio Jh Jred0 μ μNext ∧
        δNext = β₁⁻¹ * δ ∧
        Jred0 μNext ≤ Jred0 (agcPoint ex_agc) ∧
        Jred1 = Jred0 ∧ ΔJ1 = ΔJ0 ∧ gradJr1 = gradJr0) ∨
      (Jh μNext ≤ Jred0 (agcPoint ex_agc) ∧
        (δNext = β₁⁻¹ * δ ∨ δNext = δ) ∧
        IsExactModelAt Jh gradJh Jred1 ΔJ1 gradJr1 μNext)

/-- A run of Algorithm 1 generating iterates `μ k`, radii `δ k`, and surrogate models
`(Jred k, ΔJ k, gradJr k)`. -/
structure IsTRRBRun {P : ℕ} (Jh : EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μa μb : EuclideanSpace ℝ (Fin P)) (κArm κ β₁ β₃ ηRho τg τGrad : ℝ)
    (Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ)
    (gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (μ : ℕ → EuclideanSpace ℝ (Fin P)) (δ : ℕ → ℝ) : Prop where
  /-- Initial parameter lies in `trBox μa μb`. -/
  init_mem : μ 0 ∈ trBox μa μb
  /-- Initial surrogate model is constructed to be exact at `μ 0`. -/
  init_exact : IsExactModelAt Jh gradJh (Jred 0) (ΔJ 0) (gradJr 0) (μ 0)
  /-- Every outer step `k ↦ k + 1` satisfies `IsTRRBAcceptedStep`. -/
  step : ∀ k : ℕ, IsTRRBAcceptedStep Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad
    (Jred k) (ΔJ k) (gradJr k) (Jred (k + 1)) (ΔJ (k + 1)) (gradJr (k + 1))
    (μ k) (μ (k + 1)) (δ k) (δ (k + 1))

/-- Every iterate `μ k` of an Algorithm 1 run stays inside `trBox μa μb`. -/
theorem IsTRRBRun.mem_trBox {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (k : ℕ) : μ k ∈ trBox μa μb := by
  cases k with
  | zero => exact hRun.init_mem
  | succ k => exact (hRun.step k).next_mem

/-- At every iteration `k` of an Algorithm 1 run, the surrogate gradient `gradJr k` agrees with the
FOM gradient `gradJh` at some point `ν ∈ trBox μa μb` (the most recent enrichment snapshot). -/
theorem IsTRRBRun.exists_ref_gradJr_eq_gradJh {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ) :
    ∀ k : ℕ, ∃ ν ∈ trBox μa μb, gradJr k ν = gradJh ν := by
  intro k
  induction k with
  | zero => exact ⟨μ 0, hRun.init_mem, (isExactModelAt_iff.mp hRun.init_exact).2.2⟩
  | succ k ih =>
    rcases (hRun.step k).branch with h1 | h2 | h3
    · rcases h1.2.2 with ⟨_, _, _, hgrad⟩ | hex
      · rcases ih with ⟨ν, hν, heq⟩
        exact ⟨ν, hν, hgrad ▸ heq⟩
      · exact ⟨μ (k + 1), (hRun.step k).next_mem, (isExactModelAt_iff.mp hex).2.2⟩
    · rcases ih with ⟨ν, hν, heq⟩
      exact ⟨ν, hν, h2.2.2.2.2.2.2 ▸ heq⟩
    · exact ⟨μ (k + 1), (hRun.step k).next_mem, (isExactModelAt_iff.mp h3.2.2).2.2⟩

/-- Outer-loop termination guarantee: if `focResidual μa μb gradJh (μ (k + 1)) ≤ τFOC` at an
accepted step `k`, then `μ (k + 1)` is a `τFOC`-first-order critical point in `trBox μa μb`. -/
theorem IsTRRBRun.finite_termination_foc {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    {k : ℕ} {τFOC : ℝ} (hstop : focResidual μa μb gradJh (μ (k + 1)) ≤ τFOC) :
    μ (k + 1) ∈ trBox μa μb ∧ focResidual μa μb gradJh (μ (k + 1)) ≤ τFOC :=
  ⟨hRun.mem_trBox (k + 1), hstop⟩

/-- Uniform gradient bound for Algorithm 1 runs (Corollary 3.2): when `gradJh` is continuous on
`trBox μa μb` and `gradJr k` is uniformly `CL`-Lipschitz on `trBox μa μb`, there exists `C > 0`
such that `‖gradJr k (μ k)‖ ≤ C` for all `k`. -/
theorem bound_grad_of_trrbRun {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hCont : ContinuousOn gradJh (trBox μa μb))
    {CL : ℝ} (hLip : ∀ k : ℕ, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
      ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖gradJr k (μ k)‖ ≤ C := by
  have hne : (trBox μa μb).Nonempty := ⟨μ 0, hRun.init_mem⟩
  have hcomp : IsCompact (trBox μa μb) := isCompact_trBox μa μb
  obtain ⟨xMax, _, hxMax⟩ := hcomp.exists_isMaxOn hne hCont.norm
  let Mh : ℝ := ‖gradJh xMax‖
  let D : ℝ := Metric.diam (trBox μa μb)
  refine ⟨Mh + max CL 0 * D + 1, by
    have : 0 ≤ Mh := norm_nonneg _
    have : 0 ≤ max CL 0 * D := mul_nonneg (le_max_right _ _) Metric.diam_nonneg
    linarith, fun k ↦ ?_⟩
  obtain ⟨ν, hν, hEq⟩ := hRun.exists_ref_gradJr_eq_gradJh k
  have hμk : μ k ∈ trBox μa μb := hRun.mem_trBox k
  have h1 : ‖gradJr k (μ k)‖ ≤ ‖gradJr k (μ k) - gradJr k ν‖ + ‖gradJr k ν‖ := by
    simpa only [sub_add_cancel] using norm_add_le (gradJr k (μ k) - gradJr k ν) (gradJr k ν)
  have h2 : ‖gradJr k (μ k) - gradJr k ν‖ ≤ CL * ‖μ k - ν‖ := hLip k (μ k) hμk ν hν
  have hdist : ‖μ k - ν‖ ≤ D := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hcomp.isBounded hμk hν
  have h3 : CL * ‖μ k - ν‖ ≤ max CL 0 * D := by
    calc CL * ‖μ k - ν‖ ≤ max CL 0 * ‖μ k - ν‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max CL 0 * D := mul_le_mul_of_nonneg_left hdist (le_max_right _ _)
  have h4 : ‖gradJr k ν‖ ≤ Mh := by
    rw [hEq]
    exact hxMax hν
  linarith

/-- Counterexample showing that Assumption VI alone (uniform Lipschitz continuity of `gradJr k` on
`trBox μa μb` with smooth strictly positive quadratic functionals `Jred k`) does not bound
`‖gradJr k (μ k)‖` without Algorithm 1's snapshot-anchoring invariant. -/
theorem bound_grad_lip_only_counterexample :
    ∃ (μa μb : EuclideanSpace ℝ (Fin 1))
      (Jred : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradJr : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (μ : ℕ → EuclideanSpace ℝ (Fin 1)) (CL : ℝ),
      (∀ i, μa i ≤ μb i) ∧
      0 < CL ∧
      (∀ k, μ k ∈ trBox μa μb) ∧
      (∀ k, ∀ x ∈ trBox μa μb, 0 < Jred k x) ∧
      (∀ k z, HasGradientAt (Jred k) (gradJr k z) z) ∧
      (∀ k, ∀ x ∈ trBox μa μb, ∀ y ∈ trBox μa μb,
        ‖gradJr k x - gradJr k y‖ ≤ CL * ‖x - y‖) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖gradJr k (μ k)‖ ≤ C := by
  let μa : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(0 : ℝ)]
  let μb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  let Jred : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + ((k : ℝ) + 1) * (x 0) + 1
  let gradJr : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun k x ↦ WithLp.toLp 2 ![x 0 + ((k : ℝ) + 1)]
  let μ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(0 : ℝ)]
  refine ⟨μa, μb, Jred, gradJr, μ, 1, ?_, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num [μa, μb]
  · intro k; rw [mem_trBox_iff]; intro i; fin_cases i; norm_num [μa, μb, μ]
  · intro k x hx
    have hx0 := (mem_trBox_iff.mp hx 0).1
    have hx0' : 0 ≤ x 0 := by simpa [μa] using hx0
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hmul : 0 ≤ ((k : ℝ) + 1) * x 0 := mul_nonneg hk hx0'
    have hsq : 0 ≤ (1 / 2 : ℝ) * (x 0) ^ 2 := by positivity
    dsimp [Jred]; linarith
  · intro k z
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    have hPoly : ∀ w : EuclideanSpace ℝ (Fin 1),
        Jred k w - Jred k z -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (gradJr k z)) (w - z) =
          (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
      intro w
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Jred, gradJr, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero]
      ring
    have hLim : Tendsto (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w - z‖)
        (𝓝 z) (𝓝 ((1 / 2 : ℝ) * ‖z - z‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
    rw [sub_self, norm_zero, mul_zero] at hLim
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hLim ε hε] with w hw
    rw [hPoly w, Real.norm_of_nonneg (by positivity)]
    by_cases hwz : w = z
    · simp [hwz, hε]
    · have hpos : 0 < ‖w - z‖ := norm_sub_pos_iff.mpr hwz
      have hEq : ‖w - z‖⁻¹ * ((1 / 2 : ℝ) * ‖w - z‖ ^ 2) = (1 / 2 : ℝ) * ‖w - z‖ := by
        field_simp [hpos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hEq]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw
      exact hw
  · intro k x _ y _
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [gradJr, PiLp.sub_apply, Matrix.cons_val_zero]
    ring_nf; exact le_rfl
  · rintro ⟨C, _, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hNorm : ‖gradJr N (μ N)‖ = (N : ℝ) + 1 := by
      have hsq : ‖gradJr N (μ N)‖ ^ 2 = ((N : ℝ) + 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp only [gradJr, μ, Matrix.cons_val_zero]
        ring
      have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      nlinarith [norm_nonneg (gradJr N (μ N))]
    have hBound := hC N
    rw [hNorm] at hBound
    linarith

/-- Induction invariant of Algorithm 1 (Lemma 3.4): at every outer iteration `k`, the trust-region
indicator satisfies `q^{(k)}(μ^{(k)}) ≤ β₃ * δ^{(k)}` and the first-order residual error satisfies
`|g_h(μ^{(k)}) - g_r^{(k)}(μ^{(k)})| ≤ τg * g_r^{(k)}(μ^{(k)})`. -/
theorem both_rb_errors_smaller {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : 0 ≤ β₃) (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) (k : ℕ) :
    trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k ∧
      |focResidual μa μb gradJh (μ k) - focResidual μa μb (gradJr k) (μ k)| ≤
        τg * focResidual μa μb (gradJr k) (μ k) := by
  have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ n := by
    intro n
    induction n with
    | zero => exact hδ0
    | succ n ihn =>
      have hInv : 0 ≤ β₁⁻¹ * δ n := mul_nonneg (inv_nonneg.mpr hβ₁) ihn
      rcases (hRun.step n).branch with h1 | h2 | h3
      · rcases h1.2.1 with hEq | hEq <;> rw [hEq] <;> assumption
      · rw [h2.2.2.1]; exact hInv
      · rcases h3.2.1 with hEq | hEq <;> rw [hEq] <;> assumption
  cases k with
  | zero =>
    obtain ⟨hq, hg⟩ := isExactModelAt_errors_zero μa μb hRun.init_exact
    rw [hq, hg, sub_self, abs_zero]
    exact ⟨mul_nonneg hβ₃ hδ0, mul_nonneg hτg (focResidual_nonneg _ _ _ _)⟩
  | succ k =>
    rcases (hRun.step k).branch with h1 | h2 | h3
    · rcases h1.2.2 with ⟨hSkip, hJ, hΔ, hgrad⟩ | hex
      · rw [hJ, hΔ, hgrad]
        exact ⟨hSkip.1, hSkip.2.1⟩
      · obtain ⟨hq, hg⟩ := isExactModelAt_errors_zero μa μb hex
        rw [hq, hg, sub_self, abs_zero]
        exact ⟨mul_nonneg hβ₃ (hδ_nonneg (k + 1)), mul_nonneg hτg (focResidual_nonneg _ _ _ _)⟩
    · rcases h2 with ⟨hSkip, _, _, _, hJ, hΔ, hgrad⟩
      rw [hJ, hΔ, hgrad]
      exact ⟨hSkip.1, hSkip.2.1⟩
    · obtain ⟨hq, hg⟩ := isExactModelAt_errors_zero μa μb h3.2.2
      rw [hq, hg, sub_self, abs_zero]
      exact ⟨mul_nonneg hβ₃ (hδ_nonneg (k + 1)), mul_nonneg hτg (focResidual_nonneg _ _ _ _)⟩

/-- Quotient-form specialization of `both_rb_errors_smaller` when the reduced residual is positive.
-/
theorem both_rb_errors_smaller_div {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (hβ₁ : 0 ≤ β₁) (hβ₃ : 0 ≤ β₃) (hδ0 : 0 ≤ δ 0) (hτg : 0 ≤ τg) {k : ℕ}
    (hgPos : 0 < focResidual μa μb (gradJr k) (μ k)) :
    trErrorRatio (ΔJ k) (Jred k) (μ k) ≤ β₃ * δ k ∧
      |focResidual μa μb gradJh (μ k) - focResidual μa μb (gradJr k) (μ k)| /
        focResidual μa μb (gradJr k) (μ k) ≤ τg := by
  have h := both_rb_errors_smaller hRun hβ₁ hβ₃ hδ0 hτg k
  exact ⟨h.1, (div_le_iff₀ hgPos).mpr h.2⟩

/-- Error-aware sufficient decrease condition (EASDC, Lemma 3.7): every accepted outer step of
Algorithm 1 satisfies `Jred (k + 1) (μ (k + 1)) ≤ Jred k (agcPoint ex_agc)`. -/
theorem easdc_fulfilled {P : ℕ} {Jh : EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJh : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μa μb : EuclideanSpace ℝ (Fin P)} {κArm κ β₁ β₃ ηRho τg τGrad : ℝ}
    {Jred ΔJ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ}
    {gradJr : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {μ : ℕ → EuclideanSpace ℝ (Fin P)} {δ : ℕ → ℝ}
    (hRun : IsTRRBRun Jh gradJh μa μb κArm κ β₁ β₃ ηRho τg τGrad Jred ΔJ gradJr μ δ)
    (k : ℕ) :
    Jred (k + 1) (μ (k + 1)) ≤ Jred k (agcPoint (hRun.step k).ex_agc) := by
  rcases (hRun.step k).branch with h1 | h2 | h3
  · rcases h1.2.2 with ⟨_, hJ, _, _⟩ | hex
    · rw [congrFun hJ (μ (k + 1))]
      linarith [(hRun.step k).err_nonneg, h1.1]
    · rw [(isExactModelAt_iff.mp hex).2.1]
      have hUp := (abs_sub_le_iff.mp (hRun.step k).err_bound).1
      linarith [h1.1]
  · rcases h2 with ⟨_, _, _, hLe, hJ, _, _⟩
    rw [congrFun hJ (μ (k + 1))]
    exact hLe
  · rw [(isExactModelAt_iff.mp h3.2.2).2.1]
    exact h3.1

end AlgorithmAndInvariants

end Papers.arxiv_2012_11653
