module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Exact Hypothesis Bundles and Remark 3.1 Feasibility

Exact hypothesis bundles for literal Theorem 3.1 (`\label{gconv}`) and literal Theorem 4.1
(`\label{gconR}`), together with Remark 3.1 (`\label{rem:3.1}`) parameter feasibility, for
`arXiv:2012.11502v1` (`Majorized-spADM-minmax-Dec22.tex`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SatisfiesTheorem31Hyps`, `satisfiesTheorem31Hyps_def`, `satisfiesTheorem31Hyps_iff`.
* `SatisfiesTheorem41Hyps`, `satisfiesTheorem41Hyps_def`, `satisfiesTheorem41Hyps_iff`.
* `exists_sigma_literal_eq_par_and_hatsigma` (Remark 3.1 `\label{rem:3.1}` joint feasibility of
  `\label{cond-2}`, `\label{eq:par}`, and `\label{eq:hatsigma}`).

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{gconv}`, `\label{K-cc}`, `\label{assu-K}`, `\label{ass-o}`, `\label{cond-2}`,
  `\label{eq:par}`, `\label{eq:hatsigma}`: `SatisfiesTheorem31Hyps`, `satisfiesTheorem31Hyps_def`,
  `satisfiesTheorem31Hyps_iff`.
* `\label{gconR}`, `\label{eq:para}`, `\label{eq:hatsigmaa}`, `\label{ass-MSR}`:
  `SatisfiesTheorem41Hyps`, `satisfiesTheorem41Hyps_def`, `satisfiesTheorem41Hyps_iff`.
* `\label{rem:3.1}`, `\label{cond-2}`, `\label{eq:par}`, `\label{eq:hatsigma}`:
  `exists_sigma_literal_eq_par_and_hatsigma`.

## Formalization notes

* `SatisfiesTheorem31Hyps` and `SatisfiesTheorem41Hyps` capture the exact standing and local
  hypotheses of literal Theorems 3.1 and 4.1 without adding tight-majorization assumptions, and
  `exists_sigma_literal_eq_par_and_hatsigma` verifies that `\label{cond-2}`, `\label{eq:par}`, and
  `\label{eq:hatsigma}` are jointly satisfiable for any `Sf ≻ 0`, `Sg ≻ 0`, `S ≻ 0`, `T ≻ 0`,
  and `η₀ > 0` on nontrivial finite-dimensional real inner product spaces; explicit refutations of
  literal Theorems 3.1 and 4.1 live in `Papers/arxiv-2012.11502/TheoremRefutations.lean`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Exact Hypothesis Bundles for Theorems 3.1 and 4.1 -/

section HypothesisBundles

/-- Exact conjunction of standing and local hypotheses in literal Theorem 3.1 (`\label{gconv}`),
comprising Section 1 (`InGamma0 f`, `InGamma0 g`), Assumptions `\label{K-cc}`, `\label{assu-K}`,
`\label{ass-o}`, initialization `z0 ∈ effDomProd f g`, `\label{cond-2}`, `\label{eq:par}`, and
`\label{eq:hatsigma}`. -/
@[expose] def SatisfiesTheorem31Hyps {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → EReal) (g : Y → EReal) (O : Set (WithLp 2 (X × Y)))
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (η₀ σ : ℝ) (z0 : WithLp 2 (X × Y)) : Prop :=
  VariationalAnalysis.InGamma0 f ∧
  VariationalAnalysis.InGamma0 g ∧
  IsMajorizedConvexConcaveOn f g O K Sf Sg ∧
  HasLipschitzFDerivOn f g O K η₀ ∧
  (saddlePointSet f g K).Nonempty ∧
  z0 ∈ effDomProd f g ∧
  IsSemiProximalPair Sf Sg S T ∧
  0 < σ ∧
  σ < 1 / 2 ∧
  σ < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
    (Real.sqrt 2 * majorizedLipConst Sf Sg η₀) ∧
  IsPosDefOp (MonotoneOperator.prodMetricOp S T -
    ((majorizedLipConst Sf Sg η₀ + 2) * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
  IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
    (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
  ContDiff ℝ (⊤ : WithTop ℕ∞) K ∧
  IsPosDefOp Sf ∧
  IsPosDefOp Sg ∧
  IsPosDefOp S ∧
  IsPosDefOp T

/-- Definitional equality expanding `SatisfiesTheorem31Hyps`. -/
theorem satisfiesTheorem31Hyps_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → EReal) (g : Y → EReal) (O : Set (WithLp 2 (X × Y)))
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (η₀ σ : ℝ) (z0 : WithLp 2 (X × Y)) :
    SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 =
      (VariationalAnalysis.InGamma0 f ∧
       VariationalAnalysis.InGamma0 g ∧
       IsMajorizedConvexConcaveOn f g O K Sf Sg ∧
       HasLipschitzFDerivOn f g O K η₀ ∧
       (saddlePointSet f g K).Nonempty ∧
       z0 ∈ effDomProd f g ∧
       IsSemiProximalPair Sf Sg S T ∧
       0 < σ ∧
       σ < 1 / 2 ∧
       σ < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
         (Real.sqrt 2 * majorizedLipConst Sf Sg η₀) ∧
       IsPosDefOp (MonotoneOperator.prodMetricOp S T -
         ((majorizedLipConst Sf Sg η₀ + 2) * σ) •
           ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
       IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
         (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
       ContDiff ℝ (⊤ : WithTop ℕ∞) K ∧
       IsPosDefOp Sf ∧
       IsPosDefOp Sg ∧
       IsPosDefOp S ∧
       IsPosDefOp T) := rfl

@[grind =] theorem satisfiesTheorem31Hyps_iff {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} {z0 : WithLp 2 (X × Y)} :
    SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ↔
      VariationalAnalysis.InGamma0 f ∧
      VariationalAnalysis.InGamma0 g ∧
      IsMajorizedConvexConcaveOn f g O K Sf Sg ∧
      HasLipschitzFDerivOn f g O K η₀ ∧
      (saddlePointSet f g K).Nonempty ∧
      z0 ∈ effDomProd f g ∧
      IsSemiProximalPair Sf Sg S T ∧
      0 < σ ∧
      σ < 1 / 2 ∧
      σ < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
        (Real.sqrt 2 * majorizedLipConst Sf Sg η₀) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp S T -
        ((majorizedLipConst Sf Sg η₀ + 2) * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
        (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) K ∧
      IsPosDefOp Sf ∧
      IsPosDefOp Sg ∧
      IsPosDefOp S ∧
      IsPosDefOp T := Iff.rfl

/-- Exact conjunction of standing and local hypotheses in literal Theorem 4.1 (`\label{gconR}`),
extending `SatisfiesTheorem31Hyps` with local metric subregularity (`\label{ass-MSR}`) at every
saddle point `zStar ∈ saddlePointSet f g K`. -/
@[expose] def SatisfiesTheorem41Hyps {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (O : Set (WithLp 2 (X × Y)))
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (η₀ σ : ℝ) (z0 : WithLp 2 (X × Y)) : Prop :=
  SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ∧
  ∀ zStar ∈ saddlePointSet f g K, IsLocallyMetricallySubregularAt f g K zStar

/-- Definitional equality expanding `SatisfiesTheorem41Hyps`. -/
theorem satisfiesTheorem41Hyps_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X → EReal) (g : Y → EReal) (O : Set (WithLp 2 (X × Y)))
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (η₀ σ : ℝ) (z0 : WithLp 2 (X × Y)) :
    SatisfiesTheorem41Hyps f g O K Sf Sg S T η₀ σ z0 =
      (SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ∧
        ∀ zStar ∈ saddlePointSet f g K, IsLocallyMetricallySubregularAt f g K zStar) := rfl

@[grind =] theorem satisfiesTheorem41Hyps_iff {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} {z0 : WithLp 2 (X × Y)} :
    SatisfiesTheorem41Hyps f g O K Sf Sg S T η₀ σ z0 ↔
      SatisfiesTheorem31Hyps f g O K Sf Sg S T η₀ σ z0 ∧
      ∀ zStar ∈ saddlePointSet f g K, IsLocallyMetricallySubregularAt f g K zStar := Iff.rfl

end HypothesisBundles

/-! ### Remark 3.1 (`\label{rem:3.1}`) Literal Parameter Feasibility -/

section Remark31Feasibility

private lemma isPosDefOp_sub_smul_id_of_lt_rayleighMin {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {M : Z →L[ℝ] Z} (hM_sym : M.toLinearMap.IsSymmetric) {c : ℝ}
    (hc : c < rayleighMin M) :
    IsPosDefOp (M - c • ContinuousLinearMap.id ℝ Z) := by
  refine ⟨hM_sym.sub (fun _ _ ↦ by simp [real_inner_smul_left, real_inner_smul_right]),
    fun z hz ↦ ?_⟩
  have hray := rayleighMin_mul_norm_sq_le M z
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsub : ⟪(M - c • ContinuousLinearMap.id ℝ Z) z, z⟫_ℝ = opQuadForm M z - c * ‖z‖ ^ 2 := by
    rw [← opQuadForm_apply, opQuadForm_sub_left, opQuadForm_smul_left, opQuadForm_id]
  rw [hsub]
  nlinarith

/-- Feasibility of the literal parameter conditions `\label{eq:par}` and `\label{eq:hatsigma}`
(Remark 3.1, `\label{rem:3.1}`): for any `Sf ≻ 0`, `Sg ≻ 0`, `S ≻ 0`, `T ≻ 0`, and `η₀ > 0` on
nontrivial finite-dimensional Hilbert spaces, there exists `σ₀ > 0` such that every `0 < σ < σ₀`
simultaneously satisfies `\label{cond-2}`, `\label{eq:par}`, and `\label{eq:hatsigma}`. -/
theorem exists_sigma_literal_eq_par_and_hatsigma {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial (WithLp 2 (X × Y))]
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hSf : IsPosDefOp Sf) (hSg : IsPosDefOp Sg) (hS : IsPosDefOp S) (hT : IsPosDefOp T)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ σ₀ > 0, ∀ {σ : ℝ}, 0 < σ → σ < σ₀ →
      IsSemiProximalPair Sf Sg S T ∧
      0 < σ ∧
      σ < 1 / 2 ∧
      σ < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
        (Real.sqrt 2 * majorizedLipConst Sf Sg η₀) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp S T -
        ((majorizedLipConst Sf Sg η₀ + 2) * σ) •
          ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
        (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) := by
  have hSigma : IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg) := hSf.prodMetricOp hSg
  have hTheta : IsPosDefOp (MonotoneOperator.prodMetricOp S T) := hS.prodMetricOp hT
  have hThetaSigma : IsPosDefOp (MonotoneOperator.prodMetricOp S T +
      MonotoneOperator.prodMetricOp Sf Sg) :=
    hTheta.add_of_isPositive_right hSigma.isPositive
  have hlam_Sigma : 0 < rayleighMin (MonotoneOperator.prodMetricOp Sf Sg) := hSigma.rayleighMin_pos
  have hlam_Theta : 0 < rayleighMin (MonotoneOperator.prodMetricOp S T) := hTheta.rayleighMin_pos
  have hlam_ThetaSigma :
      0 < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) :=
    hThetaSigma.rayleighMin_pos
  set C : ℝ := majorizedLipConst Sf Sg η₀
  have hC : 0 < C := add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg _) hη₀
  set b₁ : ℝ := 1 / 4
  set b₂ : ℝ :=
    rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
      (Real.sqrt 2 * C)
  set b₃ : ℝ := rayleighMin (MonotoneOperator.prodMetricOp S T) / (C + 2)
  set b₄ : ℝ := rayleighMin (MonotoneOperator.prodMetricOp Sf Sg) / (12 * η₀)
  have hb₁ : 0 < b₁ := by positivity
  have hb₂ : 0 < b₂ := div_pos hlam_ThetaSigma (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC)
  have hb₃ : 0 < b₃ := div_pos hlam_Theta (by linarith)
  have hb₄ : 0 < b₄ := div_pos hlam_Sigma (by positivity)
  refine ⟨min (min b₁ b₂) (min b₃ b₄), lt_min (lt_min hb₁ hb₂) (lt_min hb₃ hb₄),
    fun {σ} hσ hlt ↦ ?_⟩
  have hσ_b₁ : σ < b₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ_b₂ : σ < b₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσ_b₃ : σ < b₃ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_b₄ : σ < b₄ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨hS.isPositive, hT.isPositive, hS.add_of_isPositive_left hSf.isPositive,
      hT.add_of_isPositive_left hSg.isPositive⟩,
    hσ, by dsimp only [b₁] at hσ_b₁; linarith, hσ_b₂, ?_, ?_⟩
  · refine isPosDefOp_sub_smul_id_of_lt_rayleighMin hTheta.isSymmetric ?_
    dsimp only [b₃] at hσ_b₃
    rw [mul_comm]
    exact (lt_div_iff₀ (show 0 < C + 2 by linarith)).mp hσ_b₃
  · refine isPosDefOp_sub_smul_id_of_lt_rayleighMin hSigma.isSymmetric ?_
    have hdenom : (1 / 2 : ℝ) < 1 - 2 * σ := by dsimp only [b₁] at hσ_b₁; linarith
    dsimp only [b₄] at hσ_b₄
    have h12 : 12 * η₀ * σ < rayleighMin (MonotoneOperator.prodMetricOp Sf Sg) :=
      (lt_div_iff₀' (by positivity)).mp hσ_b₄
    have hdiv : 6 * η₀ * σ / (1 - 2 * σ) < 12 * η₀ * σ := by
      rw [div_lt_iff₀ (by linarith)]
      have hpos : 0 < 6 * η₀ * σ := by positivity
      nlinarith
    exact hdiv.trans h12

end Remark31Feasibility

end Papers.arxiv_2012_11502

end
