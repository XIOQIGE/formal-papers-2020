module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geovani Rizk, Igor Colin, Albert Thomas,
   Moez Draief, "Refined bounds for randomized experimental design", arXiv:2012.15726,
   https://arxiv.org/abs/2012.15726. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15726.MatrixLemmas
public import PaperLib.Statistics.OptimalDesign.Basic
public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Probability.HasLaw

/-!
# Optimal Experimental Design Criteria, Perturbation Bounds, and Ridge Regression

Formalizes the optimal experimental design framework, Kiefer–Wolfowitz characterization,
matrix inverse perturbation inequalities, sampling covariance variance bounds, and ridge
regression closed-form optimality from Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`):

1. **Optimal design criteria and information matrices**: `designInfoMatrix` (`M(μ)`),
   `eOptimality` (`f_E(Σ_D⁻¹) = ‖Σ_D⁻¹‖`), `gOptimality` (`f_G(Σ_D⁻¹) = max_k x_kᵀ Σ_D⁻¹ x_k`),
   sample-size optimal objective values `eOptimalSampleValue` (`f_{E,n}^*`) and
   `gOptimalSampleValue` (`f_{G,n}^*`), and relaxed design optimality predicates
   `IsEOptimalDesign` and `IsGOptimalDesign`.
2. **Kiefer–Wolfowitz equivalence link**: equivalence `isGOptimalDesign_iff_isLocallyDOptimal`
   between relaxed G-optimality and local D-optimality, yielding
   `gOptimalSampleValue_eq_card_div` (`f_{G,n}^* = d / n`).
3. **Perturbation inequalities for `f_E(S_n⁻¹)` and `f_G(S_n⁻¹)`**: resolvent identity
   `inv_sub_inv_eq`, spectral norm inverse bound `norm_inv_le_of_lambdaMin_ge` under
   `λ_min(S) ≥ (1 - ε) λ_min(M)`, and G-optimality perturbation bound
   `gOptimality_inv_le_of_inv_sub`.
4. **Sampling covariance matrix and variance norm bound**: `designSampleCov` (`V`), positive
   semidefiniteness `designSampleCov_posSemidef`, pairwise-difference variance bound
   `norm_designSampleCov_le_half_sigmaSq` (`‖V‖ ≤ σ² / 2 ≤ σ²`), and coupling to i.i.d.
   samples drawn from `μ.toMeasure`.
5. **Ridge regression closed-form identity and global optimality**: `ridgeDesignMatrix`
   (`A_t(λ) = X_tᵀ X_t + λ I`), `ridgeEstimator` (`A_t(λ)⁻¹ X_tᵀ r_t`), and global quadratic
   optimality `isMinOn_ridgeObjective_ridgeEstimator_half`.

## Source correspondence

* `preliminaries.tex`:
  - `sec:experimental-design`: `designInfoMatrix`, `eOptimality`, `gOptimality`,
    `IsEOptimalDesign`, `IsGOptimalDesign`, `isMinOn_ridgeObjective_zero_ols`.
* `convergence.tex`:
  - `sec:convergence-analysis`: `eOptimalSampleValue`, `gOptimalSampleValue`,
    `inv_sub_inv_eq`, `norm_inv_le_of_lambdaMin_ge`, `gOptimality_inv_le_of_inv_sub`,
    `designSampleCov`, `norm_designSampleCov_le_half_sigmaSq`.
* `concentration.tex`:
  - Proof of `thm:big-result` (`concentration.tex:406-429`):
    `isGOptimalDesign_iff_isLocallyDOptimal`, `gOptimalSampleValue_eq_card_div`,
    `eOptimalSampleValue_eq_norm_inv_div`.
* `linear-bandits.tex`:
  - `sec:mab-linear` (`linear-bandits.tex:26-34`): `ridgeDesignMatrix`, `ridgeEstimator`,
    `ridgeDesignMatrix_mulVec_ridgeEstimator`, `isMinOn_ridgeObjective_ridgeEstimator_half`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2012_15726

/-! ### 1. Optimal Design Criteria and Information Matrices -/

section DesignCriteria

variable {κ ι : Type*}

/-- The design information matrix `M(μ) = ∑_{k ∈ supp(μ)} μ_k x_k x_kᵀ` associated to a discrete
probability distribution `μ` over indexed design vectors `x : κ → ι → ℝ`. -/
def designInfoMatrix (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) : Matrix ι ι ℝ :=
  ProbabilityTheory.infoMatrix x μ

theorem designInfoMatrix_def (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    designInfoMatrix x μ = ProbabilityTheory.infoMatrix x μ := by
  unfold designInfoMatrix; rfl

theorem designInfoMatrix_eq_infoMatrix (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    designInfoMatrix x μ = ProbabilityTheory.infoMatrix x μ := by
  unfold designInfoMatrix; rfl

@[simp]
theorem designInfoMatrix_apply (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ)
    (i j : ι) :
    designInfoMatrix x μ i j = ProbabilityTheory.infoMatrix x μ i j := by
  unfold designInfoMatrix; rfl

theorem designInfoMatrix_eq_univ_sum [Fintype κ] (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) :
    designInfoMatrix x μ = ∑ k : κ, μ k • ProbabilityTheory.elemInfoMatrix (x k) :=
  ProbabilityTheory.infoMatrix_eq_sum_of_support_subset x μ (Finset.subset_univ _)

theorem designInfoMatrix_posSemidef [Finite ι] (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) :
    (designInfoMatrix x μ).PosSemidef :=
  ProbabilityTheory.infoMatrix_posSemidef x μ

theorem designInfoMatrix_isHermitian (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    (designInfoMatrix x μ).IsHermitian :=
  ProbabilityTheory.infoMatrix_isHermitian x μ

/-- The E-optimality criterion `f_E(SInv) = ‖SInv‖` (spectral norm of the inverse information
matrix, `preliminaries.tex:28`). -/
def eOptimality [Fintype ι] [DecidableEq ι] (SInv : Matrix ι ι ℝ) : ℝ := ‖SInv‖

theorem eOptimality_def [Fintype ι] [DecidableEq ι] (SInv : Matrix ι ι ℝ) :
    eOptimality SInv = ‖SInv‖ := by
  unfold eOptimality; rfl

@[simp]
theorem eOptimality_eq_norm [Fintype ι] [DecidableEq ι] (SInv : Matrix ι ι ℝ) :
    eOptimality SInv = ‖SInv‖ := by
  unfold eOptimality; rfl

theorem eOptimality_nonneg [Fintype ι] [DecidableEq ι] (SInv : Matrix ι ι ℝ) :
    0 ≤ eOptimality SInv := norm_nonneg SInv

/-- The G-optimality criterion `f_G(SInv) = max_{k ∈ κ} x_kᵀ SInv x_k` (worst-case predicted
variance over the finite experiment set, `preliminaries.tex:30`). -/
def gOptimality [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ) (SInv : Matrix ι ι ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ x k ⬝ᵥ (SInv *ᵥ x k))

@[simp]
theorem gOptimality_def [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ)
    (SInv : Matrix ι ι ℝ) :
    gOptimality x SInv =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ x k ⬝ᵥ (SInv *ᵥ x k)) := by
  unfold gOptimality; rfl

theorem quadForm_le_gOptimality [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ)
    (SInv : Matrix ι ι ℝ) (k : κ) :
    x k ⬝ᵥ (SInv *ᵥ x k) ≤ gOptimality x SInv :=
  Finset.le_sup' (fun j ↦ x j ⬝ᵥ (SInv *ᵥ x j)) (Finset.mem_univ k)

theorem gOptimality_le_iff [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ)
    (SInv : Matrix ι ι ℝ) (r : ℝ) :
    gOptimality x SInv ≤ r ↔ ∀ k : κ, x k ⬝ᵥ (SInv *ᵥ x k) ≤ r := by
  simp only [gOptimality_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem exists_eq_gOptimality [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ)
    (SInv : Matrix ι ι ℝ) :
    ∃ k : κ, x k ⬝ᵥ (SInv *ᵥ x k) = gOptimality x SInv := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ x j ⬝ᵥ (SInv *ᵥ x j))
  exact ⟨k, hk.symm⟩

theorem gOptimality_nonneg_of_posSemidef [Fintype κ] [Nonempty κ] [Fintype ι] (x : κ → ι → ℝ)
    {SInv : Matrix ι ι ℝ} (hS : SInv.PosSemidef) :
    0 ≤ gOptimality x SInv := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have h0 : 0 ≤ x k₀ ⬝ᵥ (SInv *ᵥ x k₀) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (x k₀)
  exact h0.trans (quadForm_le_gOptimality x SInv k₀)

private lemma posDef_smul_inv_eq [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hMM]

theorem eOptimality_smul_inv [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) :
    eOptimality ((c • M)⁻¹) = eOptimality M⁻¹ / c := by
  rw [eOptimality_eq_norm, eOptimality_eq_norm, posDef_smul_inv_eq hM hc, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]

theorem gOptimality_smul_inv [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    gOptimality x ((c • M)⁻¹) = gOptimality x M⁻¹ / c := by
  rw [posDef_smul_inv_eq hM hc]
  refine le_antisymm ?_ ?_
  · rw [gOptimality_le_iff]
    intro k
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (quadForm_le_gOptimality x M⁻¹ k) hc.le
  · rw [div_le_iff₀ hc, gOptimality_le_iff]
    intro k
    have hk := quadForm_le_gOptimality x (c⁻¹ • M⁻¹) k
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hk
    have hmul := mul_le_mul_of_nonneg_right hk hc.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hc.ne'] at hmul

/-- Sample-size E-optimal objective value `f_{E,n}^* = f_E((n M(μ_E^*))⁻¹)` (`convergence.tex:55`).
-/
def eOptimalSampleValue [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  eOptimality (((n : ℝ) • M)⁻¹)

theorem eOptimalSampleValue_def [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (n : ℕ) :
    eOptimalSampleValue M n = eOptimality (((n : ℝ) • M)⁻¹) := by
  unfold eOptimalSampleValue; rfl

theorem eOptimalSampleValue_eq_norm_inv_div [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) (hpos : (designInfoMatrix x μ).PosDef)
    {n : ℕ} (hn : 0 < n) :
    eOptimalSampleValue (designInfoMatrix x μ) n = ‖(designInfoMatrix x μ)⁻¹‖ / (n : ℝ) := by
  rw [eOptimalSampleValue_def, eOptimality_smul_inv hpos (Nat.cast_pos.mpr hn),
    eOptimality_eq_norm]

/-- Sample-size G-optimal objective value `f_{G,n}^* = f_G((n M(μ_G^*))⁻¹)` (`convergence.tex:4`).
-/
def gOptimalSampleValue [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (M : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  gOptimality x (((n : ℝ) • M)⁻¹)

theorem gOptimalSampleValue_def [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (x : κ → ι → ℝ) (M : Matrix ι ι ℝ) (n : ℕ) :
    gOptimalSampleValue x M n = gOptimality x (((n : ℝ) • M)⁻¹) := by
  unfold gOptimalSampleValue; rfl

/-- A discrete design `μ_star` is relaxed E-optimal for `x : κ → ι → ℝ` if `M(μ_star) ≻ 0` and
`μ_star` minimizes `f_E(M(μ)⁻¹)` over all designs `μ` with `M(μ) ≻ 0` (`preliminaries.tex:28,33`).
-/
def IsEOptimalDesign [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (μ_star : ProbabilityTheory.DiscreteDesign κ) : Prop :=
  (designInfoMatrix x μ_star).PosDef ∧
    ∀ μ : ProbabilityTheory.DiscreteDesign κ, (designInfoMatrix x μ).PosDef →
      eOptimality (designInfoMatrix x μ_star)⁻¹ ≤ eOptimality (designInfoMatrix x μ)⁻¹

theorem isEOptimalDesign_def [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (μ_star : ProbabilityTheory.DiscreteDesign κ) :
    IsEOptimalDesign x μ_star ↔
      (designInfoMatrix x μ_star).PosDef ∧
        ∀ μ : ProbabilityTheory.DiscreteDesign κ, (designInfoMatrix x μ).PosDef →
          eOptimality (designInfoMatrix x μ_star)⁻¹ ≤ eOptimality (designInfoMatrix x μ)⁻¹ :=
  Iff.rfl

/-- A discrete design `μ_star` is relaxed G-optimal for `x : κ → ι → ℝ` if `M(μ_star) ≻ 0` and
`μ_star` minimizes `f_G(M(μ)⁻¹)` over all designs `μ` with `M(μ) ≻ 0` (`preliminaries.tex:30,33`).
-/
def IsGOptimalDesign [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (μ_star : ProbabilityTheory.DiscreteDesign κ) : Prop :=
  (designInfoMatrix x μ_star).PosDef ∧
    ∀ μ : ProbabilityTheory.DiscreteDesign κ, (designInfoMatrix x μ).PosDef →
      gOptimality x (designInfoMatrix x μ_star)⁻¹ ≤ gOptimality x (designInfoMatrix x μ)⁻¹

theorem isGOptimalDesign_def [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (x : κ → ι → ℝ)
    (μ_star : ProbabilityTheory.DiscreteDesign κ) :
    IsGOptimalDesign x μ_star ↔
      (designInfoMatrix x μ_star).PosDef ∧
        ∀ μ : ProbabilityTheory.DiscreteDesign κ, (designInfoMatrix x μ).PosDef →
          gOptimality x (designInfoMatrix x μ_star)⁻¹ ≤ gOptimality x (designInfoMatrix x μ)⁻¹ :=
  Iff.rfl

end DesignCriteria

/-! ### 2. Kiefer–Wolfowitz Equivalence Link -/

section KieferWolfowitzLink

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]

/-- Universal lower bound `d ≤ f_G(M(μ)⁻¹)` for any discrete design `μ` with `M(μ) ≻ 0`. -/
theorem card_le_gOptimality_inv_infoMatrix (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) (hpos : (designInfoMatrix x μ).PosDef) :
    (Fintype.card ι : ℝ) ≤ gOptimality x (designInfoMatrix x μ)⁻¹ := by
  have hsum := ProbabilityTheory.sum_quadForm_inv_infoMatrix_eq_card x μ hpos
  have hle : ∑ k ∈ μ.support, μ k * (x k ⬝ᵥ ((ProbabilityTheory.infoMatrix x μ)⁻¹ *ᵥ x k)) ≤
      ∑ k ∈ μ.support, μ k * gOptimality x (designInfoMatrix x μ)⁻¹ :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (quadForm_le_gOptimality x (designInfoMatrix x μ)⁻¹ k)
        (μ.apply_nonneg k)
  rw [hsum, ← Finset.sum_mul, μ.sum_support_eq_one, one_mul] at hle
  exact hle

/-- **Kiefer–Wolfowitz Equivalence for Finite Designs** (`preliminaries.tex:38`,
`concentration.tex:429`): for a discrete design `μ_star` with `M(μ_star) ≻ 0`, `μ_star` is
relaxed G-optimal if and only if it is locally D-optimal. -/
theorem isGOptimalDesign_iff_isLocallyDOptimal (x : κ → ι → ℝ)
    {μ_star : ProbabilityTheory.DiscreteDesign κ} (hpos : (designInfoMatrix x μ_star).PosDef) :
    IsGOptimalDesign x μ_star ↔ PaperLib.ProbabilityTheory.IsLocallyDOptimal x μ_star := by
  rw [PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card x hpos,
    ← gOptimality_le_iff]
  constructor
  · intro hG
    let _ : TopologicalSpace κ := ⊥
    have _ : DiscreteTopology κ := ⟨rfl⟩
    have hspan : Submodule.span ℝ (Set.range x) = ⊤ := by
      have hsupp := (ProbabilityTheory.infoMatrix_posDef_iff_span_eq_top x μ_star).mp hpos
      exact eq_top_iff.mpr (hsupp ▸ Submodule.span_mono (Set.image_subset_range _ _))
    obtain ⟨μ_D, hμ_D⟩ :=
      PaperLib.ProbabilityTheory.exists_isLocallyDOptimal_of_compact x
        continuous_of_discreteTopology hspan
    have hD_le : gOptimality x (designInfoMatrix x μ_D)⁻¹ ≤ Fintype.card ι :=
      (gOptimality_le_iff x _ _).mpr
        ((PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card x hμ_D.1).mp hμ_D)
    exact (hG.2 μ_D hμ_D.1).trans hD_le
  · intro hle
    exact ⟨hpos, fun μ hμ ↦ hle.trans (card_le_gOptimality_inv_infoMatrix x μ hμ)⟩

/-- At a G-optimal design `μ_star`, `f_G(M(μ_star)⁻¹) = d`. -/
theorem gOptimality_inv_eq_card_of_isGOptimalDesign (x : κ → ι → ℝ)
    {μ_star : ProbabilityTheory.DiscreteDesign κ} (hopt : IsGOptimalDesign x μ_star) :
    gOptimality x (designInfoMatrix x μ_star)⁻¹ = Fintype.card ι := by
  have hD := (isGOptimalDesign_iff_isLocallyDOptimal x hopt.1).mp hopt
  have hle := (gOptimality_le_iff x (designInfoMatrix x μ_star)⁻¹ (Fintype.card ι)).mpr
    ((PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card x hopt.1).mp hD)
  exact le_antisymm hle (card_le_gOptimality_inv_infoMatrix x μ_star hopt.1)

/-- Sample-size G-optimal objective value identity (`concentration.tex:429`): for `0 < n` and a
G-optimal design `μ_star`, `f_{G,n}^* = d / n`. -/
theorem gOptimalSampleValue_eq_card_div (x : κ → ι → ℝ)
    {μ_star : ProbabilityTheory.DiscreteDesign κ} (hopt : IsGOptimalDesign x μ_star)
    {n : ℕ} (hn : 0 < n) :
    gOptimalSampleValue x (designInfoMatrix x μ_star) n = (Fintype.card ι : ℝ) / (n : ℝ) := by
  rw [gOptimalSampleValue_def, gOptimality_smul_inv x hopt.1 (Nat.cast_pos.mpr hn),
    gOptimality_inv_eq_card_of_isGOptimalDesign x hopt]

end KieferWolfowitzLink

/-! ### 3. Perturbation Inequalities for E- and G-Optimality -/

section Perturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resolvent identity `S⁻¹ - M⁻¹ = S⁻¹ (M - S) M⁻¹` for invertible matrices `S, M`
(`convergence.tex:25`). -/
lemma inv_sub_inv_eq {S M : Matrix ι ι ℝ} (hS : IsUnit S) (hM : IsUnit M) :
    S⁻¹ - M⁻¹ = S⁻¹ * (M - S) * M⁻¹ := by
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  calc
    S⁻¹ - M⁻¹ = S⁻¹ * (M * M⁻¹) - (S⁻¹ * S) * M⁻¹ := by
      rw [hMM, hSS, Matrix.mul_one, Matrix.one_mul]
    _ = S⁻¹ * M * M⁻¹ - S⁻¹ * S * M⁻¹ := by rw [Matrix.mul_assoc S⁻¹ M M⁻¹]
    _ = (S⁻¹ * M - S⁻¹ * S) * M⁻¹ := by rw [Matrix.sub_mul]
    _ = S⁻¹ * (M - S) * M⁻¹ := by rw [← Matrix.mul_sub]

lemma inv_sub_inv_eq_of_posDef {S M : Matrix ι ι ℝ} (hS : S.PosDef) (hM : M.PosDef) :
    S⁻¹ - M⁻¹ = S⁻¹ * (M - S) * M⁻¹ :=
  inv_sub_inv_eq
    ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS.det_pos.ne'))
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))

lemma norm_inv_sub_inv_le {S M : Matrix ι ι ℝ} (hS : S.PosDef) (hM : M.PosDef) :
    ‖S⁻¹ - M⁻¹‖ ≤ ‖S⁻¹‖ * ‖S - M‖ * ‖M⁻¹‖ := by
  rw [inv_sub_inv_eq_of_posDef hS hM]
  calc
    ‖S⁻¹ * (M - S) * M⁻¹‖ ≤ ‖S⁻¹ * (M - S)‖ * ‖M⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖S⁻¹‖ * ‖M - S‖ * ‖M⁻¹‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖S⁻¹‖ * ‖S - M‖ * ‖M⁻¹‖ := by rw [norm_sub_rev]

omit [DecidableEq ι] in
/-- Squared Euclidean (`ℓ₂`) norm of `WithLp.toLp 2 v` equals `v ⬝ᵥ v`. -/
theorem norm_toLp_sq_eq_dotProduct (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h1 := real_inner_self_eq_norm_sq vE
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  exact h1.symm

/-- Quadratic-form bound `|vᵀ A v| ≤ ‖A‖ ‖v‖₂²` in the `L2` operator norm. -/
theorem abs_dotProduct_mulVec_le (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ (A *ᵥ v) = ⟪vE, Matrix.toEuclideanCLM (𝕜 := ℝ) A vE⟫_ℝ := by
    rw [Matrix.toEuclideanCLM_apply]
    simp [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm_clm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = ‖A‖ := rfl
  rw [hinner]
  calc
    |⟪vE, Matrix.toEuclideanCLM (𝕜 := ℝ) A vE⟫_ℝ|
      ≤ ‖vE‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A vE‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖vE‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖vE‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ vE) (norm_nonneg _)
    _ = ‖A‖ * ‖vE‖ ^ 2 := by rw [hnorm_clm]; ring

/-- For a positive-definite real matrix `A` on a nonempty index type, `‖A⁻¹‖ = (λ_min(A))⁻¹`. -/
theorem norm_inv_eq_inv_lambdaMin [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = (A.lambdaMin)⁻¹ := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  obtain ⟨i₀, hi₀⟩ := hA.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hlam_pos : 0 < A.lambdaMin := hi₀ ▸ hA.eigenvalues_pos i₀
  have hlam_le_A : A.lambdaMin • (1 : Matrix ι ι ℝ) ≤ A :=
    (hA_symm.le_lambdaMin_iff_smul_one_le A.lambdaMin).mp le_rfl
  have hAinv_le : A⁻¹ ≤ (A.lambdaMin)⁻¹ • (1 : Matrix ι ι ℝ) := by
    have hinv := (Matrix.PosDef.one.smul hlam_pos).inv_le_inv hlam_le_A
    rwa [posDef_smul_inv_eq Matrix.PosDef.one hlam_pos, inv_one] at hinv
  have hAinv_pos : A⁻¹.PosDef := hA.inv
  have hAinv_symm : A⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hAinv_pos.isHermitian
  have hnorm_pos : 0 < ‖A⁻¹‖ := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have heig_pos : 0 < hAinv_pos.isHermitian.eigenvalues j₀ := hAinv_pos.eigenvalues_pos j₀
    rw [hAinv_pos.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    exact lt_of_lt_of_le (lt_of_lt_of_le heig_pos (le_abs_self _))
      (norm_le_pi_norm hAinv_pos.isHermitian.eigenvalues j₀)
  refine le_antisymm ?_ ?_
  · rw [← hAinv_pos.posSemidef.lambdaMax_eq_norm]
    exact (hAinv_symm.lambdaMax_le_iff_le_smul_one (A.lambdaMin)⁻¹).mpr hAinv_le
  · have hbound : A⁻¹ ≤ ‖A⁻¹‖ • (1 : Matrix ι ι ℝ) :=
      (hAinv_symm.lambdaMax_le_iff_le_smul_one ‖A⁻¹‖).mp hAinv_pos.posSemidef.lambdaMax_eq_norm.le
    have hinv2 := hAinv_pos.inv_le_inv hbound
    have hAinv_inv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))
    rw [hAinv_inv, posDef_smul_inv_eq Matrix.PosDef.one hnorm_pos, inv_one] at hinv2
    have hle_lam : ‖A⁻¹‖⁻¹ ≤ A.lambdaMin :=
      (hA_symm.le_lambdaMin_iff_smul_one_le (‖A⁻¹‖⁻¹)).mpr hinv2
    exact (inv_le_comm₀ hnorm_pos hlam_pos).mp hle_lam

/-- Operator-norm inverse bound under minimum-eigenvalue lower bound (`concentration.tex:407`):
if `S, M ≻ 0`, `0 ≤ ε < 1`, and `(1 - ε) λ_min(M) ≤ λ_min(S)`, then
`‖S⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ε)`. -/
lemma norm_inv_le_of_lambdaMin_ge {S M : Matrix ι ι ℝ} (hS : S.PosDef) (hM : M.PosDef)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlam : (1 - ε) * M.lambdaMin ≤ S.lambdaMin) :
    ‖S⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ε) := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    have h0 : S⁻¹ = 0 := Subsingleton.elim _ _
    have h1 : M⁻¹ = 0 := Subsingleton.elim _ _
    simp [h0, h1]
  | inr hNonempty =>
    obtain ⟨i₀, hi₀⟩ := hM.isHermitian.exists_eigenvalues_eq_lambdaMin
    have hM_pos : 0 < M.lambdaMin := hi₀ ▸ hM.eigenvalues_pos i₀
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hprod_pos : 0 < (1 - ε) * M.lambdaMin := mul_pos h1ε_pos hM_pos
    rw [norm_inv_eq_inv_lambdaMin hS, norm_inv_eq_inv_lambdaMin hM]
    calc
      (S.lambdaMin)⁻¹ ≤ ((1 - ε) * M.lambdaMin)⁻¹ := inv_anti₀ hprod_pos hlam
      _ = (M.lambdaMin)⁻¹ / (1 - ε) := by
        rw [mul_inv, mul_comm, ← div_eq_mul_inv]

lemma eOptimality_inv_le_of_lambdaMin_ge {S M : Matrix ι ι ℝ} (hS : S.PosDef) (hM : M.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlam : (1 - ε) * M.lambdaMin ≤ S.lambdaMin) :
    eOptimality S⁻¹ ≤ eOptimality M⁻¹ / (1 - ε) :=
  norm_inv_le_of_lambdaMin_ge hS hM hε0 hε1 hlam

/-- G-optimality perturbation inequality (`convergence.tex:18-22`): if every design vector satisfies
`‖x_k‖₂² ≤ L` and `‖S⁻¹ - M⁻¹‖ ≤ Δ`, then `f_G(S⁻¹) ≤ f_G(M⁻¹) + L Δ`. -/
lemma gOptimality_inv_le_of_inv_sub {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ι → ℝ)
    {S M : Matrix ι ι ℝ} (_hS : S.PosDef) (_hM : M.PosDef) {L Δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) (hΔ : ‖S⁻¹ - M⁻¹‖ ≤ Δ) :
    gOptimality x S⁻¹ ≤ gOptimality x M⁻¹ + L * Δ := by
  rw [gOptimality_le_iff]
  intro k
  have hsplit : x k ⬝ᵥ (S⁻¹ *ᵥ x k) =
      x k ⬝ᵥ ((S⁻¹ - M⁻¹) *ᵥ x k) + x k ⬝ᵥ (M⁻¹ *ᵥ x k) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_add_cancel]
  have hdiff : x k ⬝ᵥ ((S⁻¹ - M⁻¹) *ᵥ x k) ≤ L * Δ := by
    calc
      x k ⬝ᵥ ((S⁻¹ - M⁻¹) *ᵥ x k) ≤ |x k ⬝ᵥ ((S⁻¹ - M⁻¹) *ᵥ x k)| := le_abs_self _
      _ ≤ ‖S⁻¹ - M⁻¹‖ * ‖WithLp.toLp 2 (x k)‖ ^ 2 := abs_dotProduct_mulVec_le (S⁻¹ - M⁻¹) (x k)
      _ ≤ Δ * L :=
        mul_le_mul hΔ (hx k) (sq_nonneg _) (le_trans (norm_nonneg _) hΔ)
      _ = L * Δ := mul_comm _ _
  linarith [quadForm_le_gOptimality x M⁻¹ k]

/-- Relative G-optimality sample bound (`concentration.tex:413-429`): for a G-optimal design
`μ_star` and `0 < n`, if `‖S_n⁻¹ - (n M(μ_star))⁻¹‖ ≤ Δ`, then
`f_G(S_n⁻¹) ≤ (1 + (L / d) n Δ) f_{G,n}^*`. -/
theorem gOptimality_sample_inv_le_of_isGOptimalDesign {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {n : ℕ} (hn : 0 < n) {S_n : Matrix ι ι ℝ}
    (hSn : S_n.PosDef) {L Δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hΔ : ‖S_n⁻¹ - ((n : ℝ) • designInfoMatrix x μ_star)⁻¹‖ ≤ Δ) :
    gOptimality x S_n⁻¹ ≤
      (1 + (L / (Fintype.card ι : ℝ)) * (n : ℝ) * Δ) *
        gOptimalSampleValue x (designInfoMatrix x μ_star) n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_n : ((n : ℝ) • designInfoMatrix x μ_star).PosDef := hopt.1.smul hn_pos
  have hpert := gOptimality_inv_le_of_inv_sub x hSn hM_n hx hΔ
  rw [← gOptimalSampleValue_def] at hpert
  rw [gOptimalSampleValue_eq_card_div x hopt hn] at hpert ⊢
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    have hd0 : (Fintype.card ι : ℝ) = 0 := by simp
    have h0 : gOptimality x S_n⁻¹ = 0 := by
      refine le_antisymm ?_ (gOptimality_nonneg_of_posSemidef x hSn.inv.posSemidef)
      rw [gOptimality_le_iff]
      intro k
      simp [dotProduct]
    rw [hd0, h0, zero_div, mul_zero]
  | inr hNonempty =>
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have halg : (1 + (L / (Fintype.card ι : ℝ)) * (n : ℝ) * Δ) * ((Fintype.card ι : ℝ) / (n : ℝ)) =
        (Fintype.card ι : ℝ) / (n : ℝ) + L * Δ := by
      field_simp [hd_ne, hn_pos.ne']
    linarith

end Perturbation

/-! ### 4. Sampling Covariance Matrix and Variance Norm Bound -/

section SamplingCovariance

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Sampling matrix covariance `V = ∑_{k ∈ κ} μ_k (x_k x_kᵀ)² - M(μ)²` (`convergence.tex:111`). -/
def designSampleCov (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) : Matrix ι ι ℝ :=
  (∑ k : κ, μ k • (ProbabilityTheory.elemInfoMatrix (x k)) ^ 2) - (designInfoMatrix x μ) ^ 2

theorem designSampleCov_def (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    designSampleCov x μ =
      (∑ k : κ, μ k • (ProbabilityTheory.elemInfoMatrix (x k)) ^ 2) -
        (designInfoMatrix x μ) ^ 2 := by
  unfold designSampleCov; rfl

/-- Centered form `V = ∑_{k ∈ κ} μ_k (x_k x_kᵀ - M(μ))²`. -/
theorem designSampleCov_eq_sum_sub_sq (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    designSampleCov x μ =
      ∑ k : κ, μ k • (ProbabilityTheory.elemInfoMatrix (x k) - designInfoMatrix x μ) ^ 2 := by
  set A : κ → Matrix ι ι ℝ := fun k ↦ ProbabilityTheory.elemInfoMatrix (x k)
  set M : Matrix ι ι ℝ := designInfoMatrix x μ
  have hsum_μ : ∑ k : κ, μ k = 1 := by
    rw [← μ.sum_support_eq_one]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, not_not] at hk
      exact hk).symm
  have hsum_A : ∑ k : κ, μ k • A k = M := (designInfoMatrix_eq_univ_sum x μ).symm
  have hexp : ∀ k : κ,
      μ k • (A k - M) ^ 2 =
        μ k • A k ^ 2 - (μ k • A k) * M - M * (μ k • A k) + μ k • M ^ 2 := fun k ↦ by
    have hsq : (A k - M) ^ 2 = A k ^ 2 - A k * M - M * A k + M ^ 2 := by
      simp only [sq, sub_mul, mul_sub]; abel
    rw [hsq, smul_add, smul_sub, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  have hrhs : ∑ k : κ, μ k • (A k - M) ^ 2 =
      (∑ k : κ, μ k • A k ^ 2) - M * M - M * M + M ^ 2 := by
    calc
      ∑ k : κ, μ k • (A k - M) ^ 2
        = ∑ k : κ, (μ k • A k ^ 2 - (μ k • A k) * M - M * (μ k • A k) + μ k • M ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ hexp k
      _ = (∑ k : κ, μ k • A k ^ 2) - (∑ k : κ, (μ k • A k) * M) -
            (∑ k : κ, M * (μ k • A k)) + ∑ k : κ, μ k • M ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = (∑ k : κ, μ k • A k ^ 2) - M * M - M * M + M ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_smul, hsum_μ, one_smul, hsum_A]
  rw [hrhs, designSampleCov_def]
  have hM2 : M ^ 2 = M * M := sq M
  change (∑ k : κ, μ k • A k ^ 2) - M ^ 2 = (∑ k : κ, μ k • A k ^ 2) - M * M - M * M + M ^ 2
  rw [hM2]
  abel

/-- Positive semidefiniteness `V ⪰ 0` of the sampling covariance matrix. -/
lemma designSampleCov_posSemidef (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    (designSampleCov x μ).PosSemidef := by
  rw [designSampleCov_eq_sum_sub_sq]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  set B : Matrix ι ι ℝ := ProbabilityTheory.elemInfoMatrix (x k) - designInfoMatrix x μ
  have hB_herm : B.IsHermitian :=
    (ProbabilityTheory.elemInfoMatrix_isHermitian (x k)).sub (designInfoMatrix_isHermitian x μ)
  have hB2_psd : (B ^ 2).PosSemidef := by
    rw [sq]
    nth_rw 1 [← hB_herm.eq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  exact hB2_psd.smul (μ.apply_nonneg k)

theorem designSampleCov_isSymm (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ) :
    (designSampleCov x μ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (designSampleCov_posSemidef x μ).isHermitian

omit [Fintype κ] in
/-- If `‖v‖₂² ≤ L`, then `0 ⪯ v vᵀ ⪯ L I`. -/
theorem elemInfoMatrix_le_smul_one {v : ι → ℝ} {L : ℝ} (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ L) :
    ProbabilityTheory.elemInfoMatrix v ≤ L • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hsymm : (L • (1 : Matrix ι ι ℝ) - ProbabilityTheory.elemInfoMatrix v).IsSymm :=
    (Matrix.isSymm_one.smul L).sub
      (Matrix.isHermitian_iff_isSymm.mp (ProbabilityTheory.elemInfoMatrix_isHermitian v))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun w ↦ ?_
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
    smul_eq_mul, ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec, sub_nonneg]
  let wE : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hwv : w ⬝ᵥ v = ⟪wE, vE⟫_ℝ := by
    simp [wE, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hww : w ⬝ᵥ w = ‖wE‖ ^ 2 := (norm_toLp_sq_eq_dotProduct w).symm
  rw [hwv, hww]
  calc
    ⟪wE, vE⟫_ℝ ^ 2 ≤ (‖wE‖ * ‖vE‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm wE vE) 2
    _ = ‖wE‖ ^ 2 * ‖vE‖ ^ 2 := by ring
    _ ≤ ‖wE‖ ^ 2 * L := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = L * ‖wE‖ ^ 2 := mul_comm _ _

omit [Fintype κ] in
theorem norm_elemInfoMatrix_le {v : ι → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ L) :
    ‖ProbabilityTheory.elemInfoMatrix v‖ ≤ L := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    have h0 : ProbabilityTheory.elemInfoMatrix v = 0 := Subsingleton.elim _ _
    simpa [h0] using hL0
  | inr hNonempty =>
    have hpsd := ProbabilityTheory.elemInfoMatrix_posSemidef v
    have hsymm : (ProbabilityTheory.elemInfoMatrix v).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
    rw [← hpsd.lambdaMax_eq_norm]
    exact (hsymm.lambdaMax_le_iff_le_smul_one L).mpr (elemInfoMatrix_le_smul_one hv)

omit [Fintype κ] in
private lemma norm_sub_le_of_loewner_bounds {A B : Matrix ι ι ℝ} {L : ℝ}
    (hA0 : (0 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    (hB0 : (0 : Matrix ι ι ℝ) ≤ B) (hBL : B ≤ L • (1 : Matrix ι ι ℝ))
    (hL0 : 0 ≤ L) (hAB_symm : (A - B).IsSymm) :
    ‖A - B‖ ≤ L := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    have h0 : A - B = 0 := Subsingleton.elim _ _
    simpa [h0] using hL0
  | inr hNonempty =>
    rw [hAB_symm.norm_le_iff_lambdaMax_le]
    refine ⟨?_, ?_⟩
    · rw [hAB_symm.lambdaMax_le_iff_le_smul_one]
      calc
        A - B ≤ A - 0 := sub_le_sub_left hB0 A
        _ = A := sub_zero A
        _ ≤ L • (1 : Matrix ι ι ℝ) := hAL
    · rw [hAB_symm.neg.lambdaMax_le_iff_le_smul_one, neg_sub]
      calc
        B - A ≤ B - 0 := sub_le_sub_left hA0 B
        _ = B := sub_zero B
        _ ≤ L • (1 : Matrix ι ι ℝ) := hBL

private lemma designSampleCov_two_smul_eq_double_sum (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) :
    (2 : ℝ) • designSampleCov x μ =
      ∑ j : κ, ∑ k : κ,
        (μ j * μ k) • (ProbabilityTheory.elemInfoMatrix (x j) -
          ProbabilityTheory.elemInfoMatrix (x k)) ^ 2 := by
  set A : κ → Matrix ι ι ℝ := fun k ↦ ProbabilityTheory.elemInfoMatrix (x k)
  set M : Matrix ι ι ℝ := designInfoMatrix x μ
  have hsum_μ : ∑ k : κ, μ k = 1 := by
    rw [← μ.sum_support_eq_one]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, not_not] at hk
      exact hk).symm
  have hsum_A : ∑ k : κ, μ k • A k = M := (designInfoMatrix_eq_univ_sum x μ).symm
  have hexp : ∀ j k : κ,
      (μ j * μ k) • (A j - A k) ^ 2 =
        μ k • (μ j • A j ^ 2) - (μ j • A j) * (μ k • A k) -
          (μ k • A k) * (μ j • A j) + μ j • (μ k • A k ^ 2) := fun j k ↦ by
    have hsq : (A j - A k) ^ 2 = A j ^ 2 - A j * A k - A k * A j + A k ^ 2 := by
      simp only [sq, sub_mul, mul_sub]; abel
    rw [hsq, smul_add, smul_sub, smul_sub]
    congr 1
    · congr 1
      · congr 1
        · rw [smul_smul, mul_comm]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    · rw [smul_smul]
  have h1 : ∑ j : κ, ∑ k : κ, μ k • (μ j • A j ^ 2) = ∑ j : κ, μ j • A j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, hsum_μ, one_smul]
  have h2 : ∑ j : κ, ∑ k : κ, (μ j • A j) * (μ k • A k) = M * M := by
    calc
      ∑ j : κ, ∑ k : κ, (μ j • A j) * (μ k • A k)
        = ∑ j : κ, (μ j • A j) * (∑ k : κ, μ k • A k) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ j : κ, μ j • A j) * (∑ k : κ, μ k • A k) := (Finset.sum_mul _ _ _).symm
      _ = M * M := by rw [hsum_A]
  have h3 : ∑ j : κ, ∑ k : κ, (μ k • A k) * (μ j • A j) = M * M := by
    rw [Finset.sum_comm]; exact h2
  have h4 : ∑ j : κ, ∑ k : κ, μ j • (μ k • A k ^ 2) = ∑ k : κ, μ k • A k ^ 2 := by
    rw [Finset.sum_comm]; exact h1
  have hrhs : ∑ j : κ, ∑ k : κ, (μ j * μ k) • (A j - A k) ^ 2 =
      (∑ j : κ, μ j • A j ^ 2) - M * M - M * M + ∑ k : κ, μ k • A k ^ 2 := by
    calc
      ∑ j : κ, ∑ k : κ, (μ j * μ k) • (A j - A k) ^ 2
        = ∑ j : κ, ∑ k : κ, (μ k • (μ j • A j ^ 2) - (μ j • A j) * (μ k • A k) -
            (μ k • A k) * (μ j • A j) + μ j • (μ k • A k ^ 2)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hexp j k
      _ = (∑ j : κ, ∑ k : κ, μ k • (μ j • A j ^ 2)) -
            (∑ j : κ, ∑ k : κ, (μ j • A j) * (μ k • A k)) -
            (∑ j : κ, ∑ k : κ, (μ k • A k) * (μ j • A j)) +
            ∑ j : κ, ∑ k : κ, μ j • (μ k • A k ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ j : κ, μ j • A j ^ 2) - M * M - M * M + ∑ k : κ, μ k • A k ^ 2 := by
          rw [h1, h2, h3, h4]
  rw [hrhs, designSampleCov_def, two_smul]
  have hM2 : M ^ 2 = M * M := sq M
  change ((∑ k : κ, μ k • A k ^ 2) - M ^ 2) + ((∑ k : κ, μ k • A k ^ 2) - M ^ 2) =
    (∑ j : κ, μ j • A j ^ 2) - M * M - M * M + ∑ k : κ, μ k • A k ^ 2
  rw [hM2]
  abel

/-- **Sampling covariance norm bound (`convergence.tex:63`)**: if `‖x_k‖₂² ≤ L` for every `k`,
then `‖V‖ ≤ (L² ∑_k μ_k (1 - μ_k)) / 2`. -/
theorem norm_designSampleCov_le_half_sigmaSq (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {L : ℝ} (hL0 : 0 ≤ L)
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) :
    ‖designSampleCov x μ‖ ≤ (L ^ 2 * ∑ k : κ, μ k * (1 - μ k)) / 2 := by
  classical
  set A : κ → Matrix ι ι ℝ := fun k ↦ ProbabilityTheory.elemInfoMatrix (x k)
  have h2V : ‖(2 : ℝ) • designSampleCov x μ‖ = 2 * ‖designSampleCov x μ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_norm : ‖(2 : ℝ) • designSampleCov x μ‖ ≤
      L ^ 2 * ∑ k : κ, μ k * (1 - μ k) := by
    rw [designSampleCov_two_smul_eq_double_sum]
    calc
      ‖∑ j : κ, ∑ k : κ, (μ j * μ k) • (A j - A k) ^ 2‖
        ≤ ∑ j : κ, ‖∑ k : κ, (μ j * μ k) • (A j - A k) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ j : κ, ∑ k : κ, ‖(μ j * μ k) • (A j - A k) ^ 2‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
      _ ≤ ∑ j : κ, ∑ k : κ, (if j = k then 0 else (μ j * μ k) * L ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [hjk, ↓reduceIte, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (μ.apply_nonneg j) (μ.apply_nonneg k))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (μ.apply_nonneg j) (μ.apply_nonneg k))
          have hAj0 : (0 : Matrix ι ι ℝ) ≤ A j :=
            Matrix.le_iff.mpr (by simpa using ProbabilityTheory.elemInfoMatrix_posSemidef (x j))
          have hAk0 : (0 : Matrix ι ι ℝ) ≤ A k :=
            Matrix.le_iff.mpr (by simpa using ProbabilityTheory.elemInfoMatrix_posSemidef (x k))
          have hsymm : (A j - A k).IsSymm :=
            (Matrix.isHermitian_iff_isSymm.mp
              (ProbabilityTheory.elemInfoMatrix_isHermitian (x j))).sub
              (Matrix.isHermitian_iff_isSymm.mp
                (ProbabilityTheory.elemInfoMatrix_isHermitian (x k)))
          have hdiff_le : ‖A j - A k‖ ≤ L :=
            norm_sub_le_of_loewner_bounds hAj0 (elemInfoMatrix_le_smul_one (hx j))
              hAk0 (elemInfoMatrix_le_smul_one (hx k)) hL0 hsymm
          calc
            ‖(A j - A k) ^ 2‖ = ‖(A j - A k) * (A j - A k)‖ := by rw [sq]
            _ ≤ ‖A j - A k‖ * ‖A j - A k‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ L * L := mul_le_mul hdiff_le hdiff_le (norm_nonneg _) hL0
            _ = L ^ 2 := (sq L).symm
      _ = L ^ 2 * ∑ k : κ, μ k * (1 - μ k) := by
        have hsum_μ : ∑ j : κ, μ j = 1 := by
          rw [← μ.sum_support_eq_one]
          exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, not_not] at hj
            exact hj).symm
        rw [Finset.sum_comm]
        have hinner : ∀ k : κ,
            (∑ j : κ, if j = k then (0 : ℝ) else (μ j * μ k) * L ^ 2) =
              L ^ 2 * (μ k * (1 - μ k)) := fun k ↦ by
          have h1 : (∑ j : κ, if j = k then (0 : ℝ) else μ j) = 1 - μ k := by
            have hsplit : ∑ j : κ, μ j =
                (∑ j : κ, if j = k then μ j else 0) +
                  ∑ j : κ, if j = k then 0 else μ j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjk : j = k <;> simp [hjk]
            have hsing : (∑ j : κ, if j = k then μ j else 0) = μ k := by
              simp
            linarith
          calc
            (∑ j : κ, if j = k then (0 : ℝ) else (μ j * μ k) * L ^ 2)
              = ∑ j : κ, (if j = k then (0 : ℝ) else μ j) * (μ k * L ^ 2) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hjk : j = k
                  · simp [hjk]
                  · simp [hjk, mul_assoc]
            _ = (∑ j : κ, if j = k then (0 : ℝ) else μ j) * (μ k * L ^ 2) :=
                (Finset.sum_mul _ _ _).symm
            _ = (1 - μ k) * (μ k * L ^ 2) := by rw [h1]
            _ = L ^ 2 * (μ k * (1 - μ k)) := by ring
        simp_rw [hinner, ← Finset.mul_sum]
  linarith

/-- Variance norm bound `‖V‖ ≤ σ² = L² ∑_k μ_k (1 - μ_k)` (`convergence.tex:63`). -/
theorem norm_designSampleCov_le_sigmaSq (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {L : ℝ} (hL0 : 0 ≤ L)
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) :
    ‖designSampleCov x μ‖ ≤ L ^ 2 * ∑ k : κ, μ k * (1 - μ k) := by
  have hnonneg : 0 ≤ L ^ 2 * ∑ k : κ, μ k * (1 - μ k) :=
    mul_nonneg (sq_nonneg L)
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (μ.apply_nonneg k) (sub_nonneg.mpr (μ.apply_le_one k)))
  exact (norm_designSampleCov_le_half_sigmaSq x μ hL0 hx).trans (half_le_self hnonneg)

/-- Trace variance bound `Tr(V) ≤ L² ∑_k μ_k (1 - μ_k)` (`convergence.tex:63`). -/
theorem trace_designSampleCov_le_sigmaSq (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {L : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) :
    (designSampleCov x μ).trace ≤ L ^ 2 * ∑ k : κ, μ k * (1 - μ k) := by
  classical
  set A : κ → Matrix ι ι ℝ := fun k ↦ ProbabilityTheory.elemInfoMatrix (x k)
  have htr_elem_sq : ∀ j : κ, (A j ^ 2).trace ≤ L ^ 2 := fun j ↦ by
    have htr_eq : (A j ^ 2).trace = (x j ⬝ᵥ x j) ^ 2 := by
      have h1 : A j ^ 2 = (x j ⬝ᵥ x j) • A j := by
        ext r c
        simp only [sq, Matrix.mul_apply, A, ProbabilityTheory.elemInfoMatrix_apply,
          Matrix.smul_apply, smul_eq_mul, dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      have htrA : (A j).trace = x j ⬝ᵥ x j := by
        simp [Matrix.trace, Matrix.diag, A, ProbabilityTheory.elemInfoMatrix_apply, dotProduct]
      rw [h1, Matrix.trace_smul, htrA, smul_eq_mul, sq]
    rw [htr_eq, ← norm_toLp_sq_eq_dotProduct]
    exact mul_self_le_mul_self (sq_nonneg _) (hx j) |> fun h ↦ by simpa only [sq] using h
  have htr_diff_sq : ∀ j k : κ, ((A j - A k) ^ 2).trace ≤ 2 * L ^ 2 := fun j k ↦ by
    have h1 : (A j - A k) ^ 2 = A j ^ 2 + A k ^ 2 - A j * A k - A k * A j := by
      simp only [sq, sub_mul, mul_sub]; abel
    have hnn : 0 ≤ (A j * A k).trace ∧ 0 ≤ (A k * A j).trace := by
      have htr_prod : ∀ u v : ι → ℝ,
          (ProbabilityTheory.elemInfoMatrix u * ProbabilityTheory.elemInfoMatrix v).trace =
            (u ⬝ᵥ v) ^ 2 := fun u v ↦ by
        rw [ProbabilityTheory.trace_mul_elemInfoMatrix,
          ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec, dotProduct_comm]
      exact ⟨by rw [htr_prod]; exact sq_nonneg _, by rw [htr_prod]; exact sq_nonneg _⟩
    rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
    linarith [htr_elem_sq j, htr_elem_sq k, hnn.1, hnn.2]
  have h2tr : 2 * (designSampleCov x μ).trace = ((2 : ℝ) • designSampleCov x μ).trace := by
    rw [Matrix.trace_smul, smul_eq_mul]
  have hbound : ((2 : ℝ) • designSampleCov x μ).trace ≤
      2 * (L ^ 2 * ∑ k : κ, μ k * (1 - μ k)) := by
    rw [designSampleCov_two_smul_eq_double_sum, Matrix.trace_sum]
    calc
      ∑ j : κ, (∑ k : κ, (μ j * μ k) • (A j - A k) ^ 2).trace
        = ∑ j : κ, ∑ k : κ, (μ j * μ k) * ((A j - A k) ^ 2).trace :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.trace_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.trace_smul, smul_eq_mul]
      _ ≤ ∑ j : κ, ∑ k : κ, (if j = k then 0 else (μ j * μ k) * (2 * L ^ 2)) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [hjk, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (htr_diff_sq j k)
            (mul_nonneg (μ.apply_nonneg j) (μ.apply_nonneg k))
      _ = 2 * (L ^ 2 * ∑ k : κ, μ k * (1 - μ k)) := by
        have hsum_μ : ∑ j : κ, μ j = 1 := by
          rw [← μ.sum_support_eq_one]
          exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, not_not] at hj
            exact hj).symm
        rw [Finset.sum_comm]
        have hinner : ∀ k : κ,
            (∑ j : κ, if j = k then (0 : ℝ) else (μ j * μ k) * (2 * L ^ 2)) =
              (2 * L ^ 2) * (μ k * (1 - μ k)) := fun k ↦ by
          have h1 : (∑ j : κ, if j = k then (0 : ℝ) else μ j) = 1 - μ k := by
            have hsplit : ∑ j : κ, μ j =
                (∑ j : κ, if j = k then μ j else 0) +
                  ∑ j : κ, if j = k then 0 else μ j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjk : j = k <;> simp [hjk]
            have hsing : (∑ j : κ, if j = k then μ j else 0) = μ k := by simp
            linarith
          calc
            (∑ j : κ, if j = k then (0 : ℝ) else (μ j * μ k) * (2 * L ^ 2))
              = ∑ j : κ, (if j = k then (0 : ℝ) else μ j) * (μ k * (2 * L ^ 2)) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hjk : j = k
                  · simp [hjk]
                  · simp [hjk, mul_assoc]
            _ = (∑ j : κ, if j = k then (0 : ℝ) else μ j) * (μ k * (2 * L ^ 2)) :=
                (Finset.sum_mul _ _ _).symm
            _ = (1 - μ k) * (μ k * (2 * L ^ 2)) := by rw [h1]
            _ = (2 * L ^ 2) * (μ k * (1 - μ k)) := by ring
        simp_rw [hinner, ← Finset.mul_sum]
        ring
  linarith

omit [Fintype κ] in
/-- Loewner box `0 ⪯ M(μ) ⪯ L I` when `‖x_k‖₂² ≤ L`. -/
theorem designInfoMatrix_le_smul_one (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {L : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) :
    designInfoMatrix x μ ≤ L • (1 : Matrix ι ι ℝ) := by
  rw [designInfoMatrix_eq_infoMatrix, ProbabilityTheory.infoMatrix_def]
  have h1 : (∑ k ∈ μ.support, μ k • ProbabilityTheory.elemInfoMatrix (x k)) ≤
      ∑ k ∈ μ.support, μ k • (L • (1 : Matrix ι ι ℝ)) := by
    rw [Matrix.le_iff]
    have hdiff : (∑ k ∈ μ.support, μ k • (L • (1 : Matrix ι ι ℝ))) -
        (∑ k ∈ μ.support, μ k • ProbabilityTheory.elemInfoMatrix (x k)) =
        ∑ k ∈ μ.support,
          μ k • (L • (1 : Matrix ι ι ℝ) - ProbabilityTheory.elemInfoMatrix (x k)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hdiff]
    exact Matrix.posSemidef_sum μ.support fun k _ ↦
      (Matrix.le_iff.mp (elemInfoMatrix_le_smul_one (hx k))).smul (μ.apply_nonneg k)
  have h2 : (∑ k ∈ μ.support, μ k • (L • (1 : Matrix ι ι ℝ))) = L • (1 : Matrix ι ι ℝ) := by
    rw [← Finset.sum_smul, μ.sum_support_eq_one, one_smul]
  exact h2 ▸ h1

section RandomSampleLink

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {μP : Measure Ω}

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem aemeasurable_elemInfoMatrix_comp [Finite κ] (x : κ → ι → ℝ) {I : Ω → κ}
    (hI_meas : AEMeasurable I μP) :
    AEMeasurable (fun ω ↦ ProbabilityTheory.elemInfoMatrix (x (I ω))) μP :=
  (measurable_of_finite (fun k ↦ ProbabilityTheory.elemInfoMatrix (x k))).comp_aemeasurable hI_meas

omit [Fintype κ] in
/-- Expectation of a rank-one sample `X(ω) = x_{I(ω)} x_{I(ω)}ᵀ` with `I ~ μ` equals `M(μ)`. -/
theorem integral_elemInfoMatrix_comp [Finite κ] (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {I : Ω → κ}
    (hI : ProbabilityTheory.HasLaw I μ.toMeasure μP) :
    ∫ ω, ProbabilityTheory.elemInfoMatrix (x (I ω)) ∂μP = designInfoMatrix x μ := by
  let g : κ → Matrix ι ι ℝ := fun k ↦ ProbabilityTheory.elemInfoMatrix (x k)
  have hmeas : Measurable g := measurable_of_finite g
  change ∫ ω, (g ∘ I) ω ∂μP = designInfoMatrix x μ
  rw [hI.integral_comp hmeas.aestronglyMeasurable, μ.integral_toMeasure,
    designInfoMatrix_eq_infoMatrix, ProbabilityTheory.infoMatrix_def]

/-- Second centered moment `𝔼[(X - M(μ))²]` of `X(ω) = x_{I(ω)} x_{I(ω)}ᵀ` with `I ~ μ` equals
`designSampleCov x μ`. -/
theorem integral_elemInfoMatrix_sub_sq_comp (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {I : Ω → κ}
    (hI : ProbabilityTheory.HasLaw I μ.toMeasure μP) :
    ∫ ω, (ProbabilityTheory.elemInfoMatrix (x (I ω)) - designInfoMatrix x μ) ^ 2 ∂μP =
      designSampleCov x μ := by
  let g : κ → Matrix ι ι ℝ := fun k ↦
    (ProbabilityTheory.elemInfoMatrix (x k) - designInfoMatrix x μ) ^ 2
  have hmeas : Measurable g := measurable_of_finite g
  change ∫ ω, (g ∘ I) ω ∂μP = designSampleCov x μ
  rw [hI.integral_comp hmeas.aestronglyMeasurable, μ.integral_toMeasure,
    designSampleCov_eq_sum_sub_sq]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
    have hk0 : μ k = 0 := by
      rw [ProbabilityTheory.DiscreteDesign.mem_support_iff, not_not] at hk
      exact hk
    simp [g, hk0]

omit [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- Pointwise operator-norm bound `‖x_{I(ω)} x_{I(ω)}ᵀ - M(μ)‖ ≤ L` everywhere when
`‖x_k‖₂² ≤ L` (`0 ≤ L`). -/
theorem norm_elemInfoMatrix_sub_designInfoMatrix_le (x : κ → ι → ℝ)
    (μ : ProbabilityTheory.DiscreteDesign κ) {L : ℝ} (hL0 : 0 ≤ L)
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) (I : Ω → κ) (ω : Ω) :
    ‖ProbabilityTheory.elemInfoMatrix (x (I ω)) - designInfoMatrix x μ‖ ≤ L := by
  have hX0 : (0 : Matrix ι ι ℝ) ≤ ProbabilityTheory.elemInfoMatrix (x (I ω)) :=
    Matrix.le_iff.mpr (by simpa using ProbabilityTheory.elemInfoMatrix_posSemidef (x (I ω)))
  have hM0 : (0 : Matrix ι ι ℝ) ≤ designInfoMatrix x μ :=
    Matrix.le_iff.mpr (by simpa using designInfoMatrix_posSemidef x μ)
  have hsymm : (ProbabilityTheory.elemInfoMatrix (x (I ω)) - designInfoMatrix x μ).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp
      (ProbabilityTheory.elemInfoMatrix_isHermitian (x (I ω)))).sub
      (Matrix.isHermitian_iff_isSymm.mp (designInfoMatrix_isHermitian x μ))
  exact norm_sub_le_of_loewner_bounds hX0 (elemInfoMatrix_le_smul_one (hx (I ω)))
    hM0 (designInfoMatrix_le_smul_one x μ hx) hL0 hsymm

end RandomSampleLink

end SamplingCovariance

/-! ### 5. Ridge Regression Closed-Form Identity and Optimality -/

section RidgeRegression

variable {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]

/-- Ridge normal matrix `A_t(λ) = X_tᵀ X_t + λ I_d` (`linear-bandits.tex:34`). -/
def ridgeDesignMatrix (x : τ → ι → ℝ) (lam : ℝ) : Matrix ι ι ℝ :=
  let X : Matrix τ ι ℝ := Matrix.of fun s i ↦ x s i
  Xᵀ * X + lam • (1 : Matrix ι ι ℝ)

omit [Fintype ι] in
theorem ridgeDesignMatrix_def (x : τ → ι → ℝ) (lam : ℝ) :
    ridgeDesignMatrix x lam =
      (Matrix.of fun s i ↦ x s i)ᵀ * (Matrix.of fun s i ↦ x s i) +
        lam • (1 : Matrix ι ι ℝ) := by
  unfold ridgeDesignMatrix; rfl

omit [Fintype ι] in
theorem ridgeDesignMatrix_eq_sum_add (x : τ → ι → ℝ) (lam : ℝ) :
    ridgeDesignMatrix x lam =
      (∑ s : τ, ProbabilityTheory.elemInfoMatrix (x s)) + lam • (1 : Matrix ι ι ℝ) := by
  rw [ridgeDesignMatrix_def]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, ProbabilityTheory.elemInfoMatrix_apply]

omit [Fintype ι] in
theorem ridgeDesignMatrix_posDef [Finite ι] (x : τ → ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeDesignMatrix x lam).PosDef := by
  rw [ridgeDesignMatrix_eq_sum_add, add_comm]
  have hpsd : (∑ s : τ, ProbabilityTheory.elemInfoMatrix (x s)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun s _ ↦ ProbabilityTheory.elemInfoMatrix_posSemidef (x s)
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef hpsd

/-- Closed-form ridge estimator `θ_hat(λ) = A_t(λ)⁻¹ X_tᵀ r_t` (`linear-bandits.tex:32`). -/
def ridgeEstimator (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ) : ι → ℝ :=
  (ridgeDesignMatrix x lam)⁻¹ *ᵥ ((Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r)

theorem ridgeEstimator_def (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ) :
    ridgeEstimator x r lam =
      (ridgeDesignMatrix x lam)⁻¹ *ᵥ ((Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r) := by
  unfold ridgeEstimator; rfl

theorem ridgeEstimator_eq_closed_form (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ) :
    ridgeEstimator x r lam =
      ((Matrix.of fun s i ↦ x s i)ᵀ * (Matrix.of fun s i ↦ x s i) +
        lam • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ ((Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r) := by
  unfold ridgeEstimator ridgeDesignMatrix; rfl

/-- Normal equation `(X_tᵀ X_t + λ I_d) θ_hat(λ) = X_tᵀ r_t` whenever `A_t(λ) ≻ 0`. -/
theorem ridgeDesignMatrix_mulVec_ridgeEstimator_of_posDef (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ)
    (hpos : (ridgeDesignMatrix x lam).PosDef) :
    ridgeDesignMatrix x lam *ᵥ ridgeEstimator x r lam =
      (Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r := by
  rw [ridgeEstimator_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mulVec]

theorem ridgeDesignMatrix_mulVec_ridgeEstimator (x : τ → ι → ℝ) (r : τ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ridgeDesignMatrix x lam *ᵥ ridgeEstimator x r lam =
      (Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r :=
  ridgeDesignMatrix_mulVec_ridgeEstimator_of_posDef x r lam (ridgeDesignMatrix_posDef x hlam)

/-- Ridge objective `J_λ(θ) = ∑_{s ∈ τ} (θᵀ x_s - r_s)² + (λ / 2) ‖θ‖₂²`
(`linear-bandits.tex:28`). -/
def ridgeObjective (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ) (θ : ι → ℝ) : ℝ :=
  (∑ s : τ, (θ ⬝ᵥ x s - r s) ^ 2) + (lam / 2) * (θ ⬝ᵥ θ)

omit [DecidableEq ι] in
theorem ridgeObjective_def (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ) (θ : ι → ℝ) :
    ridgeObjective x r lam θ =
      (∑ s : τ, (θ ⬝ᵥ x s - r s) ^ 2) + (lam / 2) * (θ ⬝ᵥ θ) := by
  unfold ridgeObjective; rfl

/-- Exact quadratic completion-of-squares identity around any normal-equation solution `θ_hat`
satisfying `ridgeDesignMatrix x (lam / 2) *ᵥ θ_hat = X_tᵀ *ᵥ r`. -/
theorem ridgeObjective_sub_eq_of_normal (x : τ → ι → ℝ) (r : τ → ℝ) (lam : ℝ)
    {θ_hat : ι → ℝ}
    (hnorm : ridgeDesignMatrix x (lam / 2) *ᵥ θ_hat = (Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r)
    (θ : ι → ℝ) :
    ridgeObjective x r lam θ - ridgeObjective x r lam θ_hat =
      (∑ s : τ, ((θ - θ_hat) ⬝ᵥ x s) ^ 2) + (lam / 2) * ((θ - θ_hat) ⬝ᵥ (θ - θ_hat)) := by
  let δ : ι → ℝ := θ - θ_hat
  have hθ_eq : θ = θ_hat + δ := (add_sub_cancel θ_hat θ).symm
  have hgrad_zero :
      (∑ s : τ, (θ_hat ⬝ᵥ x s - r s) * (δ ⬝ᵥ x s)) + (lam / 2) * (θ_hat ⬝ᵥ δ) = 0 := by
    have h1 : (∑ s : τ, (θ_hat ⬝ᵥ x s) * (δ ⬝ᵥ x s)) + (lam / 2) * (θ_hat ⬝ᵥ δ) =
        δ ⬝ᵥ (ridgeDesignMatrix x (lam / 2) *ᵥ θ_hat) := by
      rw [ridgeDesignMatrix_eq_sum_add, Matrix.add_mulVec, dotProduct_add,
        Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul, dotProduct_comm δ θ_hat]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ProbabilityTheory.elemInfoMatrix_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (x s) θ_hat, dotProduct_comm δ (x s), mul_comm]
    have h2 : ∑ s : τ, r s * (δ ⬝ᵥ x s) =
        δ ⬝ᵥ ((Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hsub : (∑ s : τ, (θ_hat ⬝ᵥ x s - r s) * (δ ⬝ᵥ x s)) =
        (∑ s : τ, (θ_hat ⬝ᵥ x s) * (δ ⬝ᵥ x s)) - ∑ s : τ, r s * (δ ⬝ᵥ x s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ sub_mul _ _ _
    rw [hsub, sub_add_eq_add_sub, h1, h2, hnorm, sub_self]
  have hsum_diff :
      (∑ s : τ, (θ ⬝ᵥ x s - r s) ^ 2) - (∑ s : τ, (θ_hat ⬝ᵥ x s - r s) ^ 2) =
        2 * (∑ s : τ, (θ_hat ⬝ᵥ x s - r s) * (δ ⬝ᵥ x s)) + ∑ s : τ, (δ ⬝ᵥ x s) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hθ_eq, add_dotProduct]
    ring
  have hnorm_diff :
      (lam / 2) * (θ ⬝ᵥ θ) - (lam / 2) * (θ_hat ⬝ᵥ θ_hat) =
        2 * ((lam / 2) * (θ_hat ⬝ᵥ δ)) + (lam / 2) * (δ ⬝ᵥ δ) := by
    rw [hθ_eq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm δ θ_hat]
    ring
  rw [ridgeObjective_def, ridgeObjective_def]
  linarith

/-- Global quadratic optimality (`linear-bandits.tex:28-34`): for `0 < lam`, `θ_hat(lam / 2)`
minimizes `θ ↦ ∑ s, (θ ⬝ᵥ x s - r s)^2 + (lam / 2) * ‖θ‖₂²` over all `θ : ι → ℝ`. -/
theorem isMinOn_ridgeObjective_ridgeEstimator_half (x : τ → ι → ℝ) (r : τ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    IsMinOn (ridgeObjective x r lam) Set.univ (ridgeEstimator x r (lam / 2)) := by
  intro θ _
  change ridgeObjective x r lam (ridgeEstimator x r (lam / 2)) ≤ ridgeObjective x r lam θ
  have hnorm := ridgeDesignMatrix_mulVec_ridgeEstimator x r (half_pos hlam)
  have hdiff := ridgeObjective_sub_eq_of_normal x r lam hnorm θ
  have hnn : 0 ≤ (∑ s : τ, ((θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ x s) ^ 2) +
      (lam / 2) * ((θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ (θ - ridgeEstimator x r (lam / 2))) := by
    refine add_nonneg (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
      (mul_nonneg (half_pos hlam).le ?_)
    rw [← norm_toLp_sq_eq_dotProduct]
    exact sq_nonneg _
  linarith

/-- Uniqueness of the global ridge minimizer when `0 < lam`. -/
theorem eq_ridgeEstimator_half_of_ridgeObjective_le (x : τ → ι → ℝ) (r : τ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {θ : ι → ℝ}
    (hle : ridgeObjective x r lam θ ≤ ridgeObjective x r lam (ridgeEstimator x r (lam / 2))) :
    θ = ridgeEstimator x r (lam / 2) := by
  have hnorm := ridgeDesignMatrix_mulVec_ridgeEstimator x r (half_pos hlam)
  have hdiff := ridgeObjective_sub_eq_of_normal x r lam hnorm θ
  have hsum_nn : 0 ≤ ∑ s : τ, ((θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ x s) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  have hdot_nn : 0 ≤ (θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ (θ - ridgeEstimator x r (lam / 2)) := by
    rw [← norm_toLp_sq_eq_dotProduct]; exact sq_nonneg _
  have hdot_le : (lam / 2) *
      ((θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ (θ - ridgeEstimator x r (lam / 2))) ≤ 0 := by
    linarith
  have hdot_zero : (θ - ridgeEstimator x r (lam / 2)) ⬝ᵥ (θ - ridgeEstimator x r (lam / 2)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hdot_le (half_pos hlam)) hdot_nn
  rw [← norm_toLp_sq_eq_dotProduct, sq_eq_zero_iff, norm_eq_zero] at hdot_zero
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hdot_zero)

/-- Global quadratic optimality (`linear-bandits.tex:28-34`): for `0 < lam`, `θ_hat(lam / 2)`
minimizes `θ ↦ ∑ s, (θ ⬝ᵥ x s - r s)^2 + (lam / 2) * ‖θ‖₂²` over all `θ : ι → ℝ`. -/
theorem ridgeEstimator_isMinOn (x : τ → ι → ℝ) (r : τ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (ridgeObjective x r lam) Set.univ (ridgeEstimator x r (lam / 2)) :=
  isMinOn_ridgeObjective_ridgeEstimator_half x r hlam

/-- Global quadratic optimality for `θ_hat(lam)` on the rescaled objective
`θ ↦ ∑ s, (θ ⬝ᵥ x s - r s)^2 + lam * ‖θ‖₂²` (`linear-bandits.tex:28-34`). -/
theorem ridgeEstimator_isMinOn_two_mul (x : τ → ι → ℝ) (r : τ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (ridgeObjective x r (2 * lam)) Set.univ (ridgeEstimator x r lam) := by
  have h2 : 0 < 2 * lam := by linarith
  have hdiv : 2 * lam / 2 = lam := by ring
  simpa only [hdiv] using ridgeEstimator_isMinOn x r h2

/-- Ordinary least squares (OLS) closed-form global optimality (`preliminaries.tex:15`, `λ = 0`):
when `Xᵀ X` is positive definite, `θ_hat = (Xᵀ X)⁻¹ Xᵀ r` minimizes `θ ↦ ∑ s, (θ ⬝ᵥ x s - r s)²`. -/
theorem isMinOn_ridgeObjective_zero_ols (x : τ → ι → ℝ) (r : τ → ℝ)
    (hpos : (ridgeDesignMatrix x 0).PosDef) :
    IsMinOn (ridgeObjective x r 0) Set.univ (ridgeEstimator x r 0) := by
  intro θ _
  change ridgeObjective x r 0 (ridgeEstimator x r 0) ≤ ridgeObjective x r 0 θ
  have hnorm : ridgeDesignMatrix x (0 / 2) *ᵥ ridgeEstimator x r 0 =
      (Matrix.of fun s i ↦ x s i)ᵀ *ᵥ r := by
    rw [zero_div]
    exact ridgeDesignMatrix_mulVec_ridgeEstimator_of_posDef x r 0 hpos
  have hdiff := ridgeObjective_sub_eq_of_normal x r 0 hnorm θ
  rw [zero_div, zero_mul, add_zero] at hdiff
  have hnn : 0 ≤ ∑ s : τ, ((θ - ridgeEstimator x r 0) ⬝ᵥ x s) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  linarith

end RidgeRegression

end Papers.arxiv_2012_15726
