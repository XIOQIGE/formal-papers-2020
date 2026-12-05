module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Sparse Linear Model: $\ell_1$/$\ell_\infty$ Geometry, RE Condition, and Fixed-Point Bounds

Foundational geometry and local Rademacher fixed-point bounds for the sparse linear regression
application of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`), proved under standard Lean
axioms:

- $\ell_1$-seminorm `l1Seminorm`, $\ell_\infty$-norm `linfNorm`, coercivity, continuity, and
  duality `dualNorm (l1Seminorm p) = linfNorm`.
- Inverse square-root $\ell_1$-operator norm `invSqrtL1OpNorm`, maximal diagonal entry `maxDiag`,
  support `suppFinset`, coordinate projection `coordProj`, and the restricted eigenvalue condition
  `HasRestrictedEigenvalue`.
- Local Rademacher fixed-point upper bound (`localRadFixedPoint_l1_le`) via Bellec (2019)
  Proposition 1, together with a positive lower bound and nonemptiness of `subdiffLowerSet`
  (`subdiffLowerSet_l1_nonempty_and_pos`).
- Step 5 subdifferential lower and upper bounds (`l1_subdiffLower_ge_half`, `l1_subdiffUpper_le`)
  under the restricted eigenvalue condition.

## Main declarations

- `Papers.arxiv_2012_00807.l1Seminorm`, `Papers.arxiv_2012_00807.linfNorm`,
  `Papers.arxiv_2012_00807.dualNorm_l1Seminorm`, `Papers.arxiv_2012_00807.l1Seminorm_coercive`,
  `Papers.arxiv_2012_00807.continuous_l1Seminorm`.
- `Papers.arxiv_2012_00807.invSqrtL1OpNorm`,
  `Papers.arxiv_2012_00807.invSqrtL1OpNorm_eq_max_col`,
  `Papers.arxiv_2012_00807.invSqrtL1OpNorm_pos`, `Papers.arxiv_2012_00807.linfNorm_invSqrt_le`.
- `Papers.arxiv_2012_00807.maxDiag`, `Papers.arxiv_2012_00807.suppFinset`,
  `Papers.arxiv_2012_00807.coordProj`, `Papers.arxiv_2012_00807.HasRestrictedEigenvalue`.
- `Papers.arxiv_2012_00807.integrable_rademacher_l1`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_l1_nonempty`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_l1_le`,
  `Papers.arxiv_2012_00807.subdiffLowerSet_l1_nonempty_and_pos`.
- `Papers.arxiv_2012_00807.l1_subdiffLower_ge_half`,
  `Papers.arxiv_2012_00807.l1_subdiffUpper_le`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 3.1 (`lines 446–458`): $\ell_1$ norm, restricted eigenvalue condition.
- Section 5.4 (`lines 897–914`, `935–975`): Steps 1–3 and Step 5 subdifferential bounds.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. The $\ell_1$-Seminorm, $\ell_\infty$-Norm, and Duality -/
section L1LinfDuality

/-- The $\ell_1$-seminorm `‖h‖₁ = ∑ j, |h j|` on `EuclideanSpace ℝ (Fin p)`. -/
def l1Seminorm (p : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) where
  toFun h := ∑ j : Fin p, |h j|
  map_zero' := by simp
  add_le' h₁ h₂ := by
    calc ∑ j : Fin p, |(h₁ + h₂) j|
        = ∑ j : Fin p, |h₁ j + h₂ j| := rfl
      _ ≤ ∑ j : Fin p, (|h₁ j| + |h₂ j|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le (h₁ j) (h₂ j)
      _ = ∑ j : Fin p, |h₁ j| + ∑ j : Fin p, |h₂ j| := Finset.sum_add_distrib
  neg' h := by simp
  smul' c h := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, ← Finset.mul_sum]

@[simp]
lemma l1Seminorm_apply {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p h = ∑ j : Fin p, |h j| := by rfl

/-- Coercivity of the $\ell_1$-seminorm: `‖h‖₂ ≤ ‖h‖₁`. -/
lemma l1Seminorm_coercive {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    ‖h‖ ≤ l1Seminorm p h := by
  have hsq : ‖h‖ ^ 2 ≤ (l1Seminorm p h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, l1Seminorm_apply, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq]
    have hle : |h j| ≤ ∑ k : Fin p, |h k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (h k)) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg (h j))
  exact le_of_sq_le_sq hsq (apply_nonneg (l1Seminorm p) h)

/-- Cauchy–Schwarz upper bound `‖h‖₁ ≤ √p * ‖h‖₂`. -/
lemma l1Seminorm_le_sqrt_mul_norm {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p h ≤ Real.sqrt p * ‖h‖ := by
  rw [l1Seminorm_apply]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |h j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have hnorm : Real.sqrt (∑ j : Fin p, (h j) ^ 2) = ‖h‖ := by
    rw [← Real.sqrt_sq (norm_nonneg h), EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rwa [hnorm] at hcs

/-- Continuity of the $\ell_1$-seminorm on `EuclideanSpace ℝ (Fin p)`. -/
lemma continuous_l1Seminorm (p : ℕ) : Continuous (l1Seminorm p) := by
  have heq : (l1Seminorm p : EuclideanSpace ℝ (Fin p) → ℝ) = fun h ↦ ∑ j : Fin p, |h j| := rfl
  rw [heq]
  have hterm : ∀ j : Fin p, Continuous (fun h : EuclideanSpace ℝ (Fin p) ↦ |h j|) := fun j ↦
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j)
  fun_prop

lemma l1Seminorm_single {p : ℕ} (j : Fin p) (c : ℝ) :
    l1Seminorm p (EuclideanSpace.single j c) = |c| := by
  rw [l1Seminorm_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hk; simp [EuclideanSpace.single, hk]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- The $\ell_\infty$-norm `‖h‖_∞ = max_j |h j|` on `EuclideanSpace ℝ (Fin p)`. -/
def linfNorm {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if hp : 0 < p then
    Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ |h j|)
  else 0

lemma linfNorm_def {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    linfNorm h =
      if hp : 0 < p then
        Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ |h j|)
      else 0 := by rfl

lemma linfNorm_eq_sup' {p : ℕ} (hp : 0 < p) (h : EuclideanSpace ℝ (Fin p)) :
    linfNorm h = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ |h j|) := by
  simp [linfNorm_def, hp]

lemma linfNorm_eq_zero_of_not_pos {p : ℕ} (hp : ¬ 0 < p) (h : EuclideanSpace ℝ (Fin p)) :
    linfNorm h = 0 := by
  simp [linfNorm_def, hp]

@[simp]
lemma linfNorm_nonneg {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) : 0 ≤ linfNorm h := by
  rw [linfNorm_def]
  split_ifs with hp
  · exact (abs_nonneg (h ⟨0, hp⟩)).trans
      (Finset.le_sup' (f := fun j : Fin p ↦ |h j|) (Finset.mem_univ ⟨0, hp⟩))
  · exact le_rfl

@[simp]
lemma linfNorm_zero {p : ℕ} : linfNorm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  rw [linfNorm_def]
  split_ifs with hp
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp) ?_
    exact (abs_nonneg _).trans
      (Finset.le_sup' (f := fun j : Fin p ↦ |(0 : EuclideanSpace ℝ (Fin p)) j|)
        (Finset.mem_univ ⟨0, hp⟩))
  · rfl

@[simp]
lemma linfNorm_neg {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) : linfNorm (-h) = linfNorm h := by
  simp only [linfNorm_def, PiLp.neg_apply, abs_neg]

lemma abs_apply_le_linfNorm {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    |h j| ≤ linfNorm h := by
  have hp : 0 < p := Fin.pos j
  rw [linfNorm_eq_sup' hp]
  exact Finset.le_sup' (f := fun k : Fin p ↦ |h k|) (Finset.mem_univ j)

lemma linfNorm_le_iff {p : ℕ} {h : EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M) :
    linfNorm h ≤ M ↔ ∀ j : Fin p, |h j| ≤ M := by
  constructor
  · intro hle j; exact (abs_apply_le_linfNorm h j).trans hle
  · intro hall
    rw [linfNorm_def]
    split_ifs with hp
    · exact Finset.sup'_le _ _ fun j _ ↦ hall j
    · exact hM

lemma linfNorm_smul {p : ℕ} (c : ℝ) (h : EuclideanSpace ℝ (Fin p)) :
    linfNorm (c • h) = |c| * linfNorm h := by
  apply le_antisymm
  · rw [linfNorm_le_iff (mul_nonneg (abs_nonneg c) (linfNorm_nonneg h))]
    intro j
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm h j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, linfNorm_le_iff (div_nonneg (linfNorm_nonneg _) hpos.le)]
      intro j
      rw [le_div_iff₀' hpos, ← abs_mul]
      exact abs_apply_le_linfNorm (c • h) j

lemma linfNorm_add_le {p : ℕ} (h₁ h₂ : EuclideanSpace ℝ (Fin p)) :
    linfNorm (h₁ + h₂) ≤ linfNorm h₁ + linfNorm h₂ := by
  rw [linfNorm_le_iff (add_nonneg (linfNorm_nonneg h₁) (linfNorm_nonneg h₂))]
  intro j
  exact (abs_add_le (h₁ j) (h₂ j)).trans
    (add_le_add (abs_apply_le_linfNorm h₁ j) (abs_apply_le_linfNorm h₂ j))

private lemma continuous_finset_sup'_aux {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  revert hs hf
  induction s using Finset.induction_on with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | @insert a s' _ ih =>
    intro hs hf
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun x ↦ (insert a s').sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s'.sup' hs' (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert hs' _]
      exact (hf a (Finset.mem_insert_self a s')).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the $\ell_\infty$-norm on `EuclideanSpace ℝ (Fin p)`. -/
lemma continuous_linfNorm (p : ℕ) : Continuous (linfNorm (p := p)) := by
  by_cases hp : 0 < p
  · have heq : (linfNorm (p := p)) = fun h ↦
        Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ |h j|) :=
      funext fun h ↦ linfNorm_eq_sup' hp h
    rw [heq]
    exact continuous_finset_sup'_aux Finset.univ ⟨⟨0, hp⟩, Finset.mem_univ _⟩ _
      fun j _ ↦ continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j)
  · have heq : (linfNorm (p := p)) = fun _ ↦ (0 : ℝ) :=
      funext fun h ↦ linfNorm_eq_zero_of_not_pos hp h
    rw [heq]; exact continuous_const

/-- Hölder inequality `|⟪g, h⟫| ≤ ‖g‖_∞ ‖h‖₁`. -/
lemma abs_inner_le_linfNorm_mul_l1Seminorm {p : ℕ} (g h : EuclideanSpace ℝ (Fin p)) :
    |⟪g, h⟫_ℝ| ≤ linfNorm g * l1Seminorm p h := by
  rw [PiLp.inner_apply, l1Seminorm_apply, Finset.mul_sum]
  calc |∑ j : Fin p, ⟪g j, h j⟫_ℝ|
      ≤ ∑ j : Fin p, |⟪g j, h j⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin p, |g j| * |h j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
    _ ≤ ∑ j : Fin p, linfNorm g * |h j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_linfNorm g j) (abs_nonneg (h j))

/-- Duality of $\ell_1$ and $\ell_\infty$: `dualNorm (l1Seminorm p) g = linfNorm g`. -/
theorem dualNorm_l1Seminorm {p : ℕ} (g : EuclideanSpace ℝ (Fin p)) :
    dualNorm (l1Seminorm p) g = linfNorm g := by
  apply le_antisymm
  · refine dualNorm_le_of_forall_le fun x hx ↦ ?_
    calc ⟪g, x⟫_ℝ ≤ |⟪g, x⟫_ℝ| := le_abs_self _
      _ ≤ linfNorm g * l1Seminorm p x := abs_inner_le_linfNorm_mul_l1Seminorm g x
      _ ≤ linfNorm g * 1 := mul_le_mul_of_nonneg_left hx (linfNorm_nonneg g)
      _ = linfNorm g := mul_one _
  · by_cases hp : 0 < p
    · have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' hne (fun j : Fin p ↦ |g j|)
      have hlinf_eq : linfNorm g = |g j₀| := (linfNorm_eq_sup' hp g).trans hj₀
      let s : ℝ := if 0 ≤ g j₀ then 1 else -1
      let x : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j₀ s
      have hx1 : l1Seminorm p x ≤ 1 := by
        rw [l1Seminorm_single]; dsimp [s]; split_ifs <;> norm_num
      have hinner : ⟪g, x⟫_ℝ = |g j₀| := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j₀]
        · have hxj₀ : x j₀ = s := by simp [x, EuclideanSpace.single]
          simp only [RCLike.inner_apply, conj_trivial, hxj₀, s]
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · push Not at h; rw [abs_of_neg h]; ring
        · intro k _ hk; simp [x, EuclideanSpace.single, hk]
        · intro hj; exact (hj (Finset.mem_univ j₀)).elim
      have hbdd : BddAbove {t : ℝ | ∃ y : EuclideanSpace ℝ (Fin p),
          l1Seminorm p y ≤ 1 ∧ t = ⟪g, y⟫_ℝ} :=
        dualNorm_bddAbove_of_coercive ⟨1, one_pos, fun y ↦ by simpa using l1Seminorm_coercive y⟩ g
      rw [hlinf_eq, ← hinner]
      exact le_dualNorm_of_le_one hbdd hx1
    · rw [linfNorm_eq_zero_of_not_pos hp]
      exact dualNorm_nonneg (l1Seminorm p) g

end L1LinfDuality

/-! ### 2. Covariance Square Root Inverse, $\ell_1$-Operator Norm, Support, and RE Condition -/
section CovarianceAndRE

/-- For positive definite `S`, `CFC.sqrt S` is invertible in the matrix ring. -/
lemma isUnit_cfcSqrt_of_posDef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) :=
  (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit

lemma cfcSqrt_mul_inv {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_cfcSqrt_of_posDef hS))

lemma cfcSqrt_inv_mul {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_cfcSqrt_of_posDef hS))

/-- `(CFC.sqrt S)⁻¹` induces a self-adjoint Euclidean linear map. -/
lemma cfcSqrt_inv_toEuclideanLin_adjoint {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt S)⁻¹.toEuclideanLin.adjoint = (CFC.sqrt S)⁻¹.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  have hH : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  calc ((CFC.sqrt S)⁻¹)ᴴ = ((CFC.sqrt S)⁻¹)ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
    _ = ((CFC.sqrt S)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv (CFC.sqrt S)
    _ = (CFC.sqrt S)⁻¹ := by rw [hT]

lemma cfcSqrt_toEuclideanLin_inv_apply {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) :
    (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin x) = x := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    cfcSqrt_mul_inv hS, Matrix.one_mulVec]

lemma cfcSqrt_inv_toEuclideanLin_apply {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) :
    (CFC.sqrt S)⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin x) = x := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    cfcSqrt_inv_mul hS, Matrix.one_mulVec]

lemma cfcSqrt_toEuclideanLin_injective {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    Function.Injective (CFC.sqrt S).toEuclideanLin := by
  intro x y hxy
  have h := congr_arg (CFC.sqrt S)⁻¹.toEuclideanLin hxy
  rwa [cfcSqrt_inv_toEuclideanLin_apply hS, cfcSqrt_inv_toEuclideanLin_apply hS] at h

/-- The $\ell_1 \to \ell_1$ operator norm `sup_{‖b‖₁ = 1} ‖S^{-1/2} b‖₁`. -/
def invSqrtL1OpNorm {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ b : EuclideanSpace ℝ (Fin p),
    l1Seminorm p b = 1 ∧ t = l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin b)}

lemma invSqrtL1OpNorm_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    invSqrtL1OpNorm S =
      sSup {t : ℝ | ∃ b : EuclideanSpace ℝ (Fin p),
        l1Seminorm p b = 1 ∧ t = l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin b)} := by rfl

/-- Characterization of `invSqrtL1OpNorm S` as the maximum $\ell_1$-norm of the columns of
`(CFC.sqrt S)⁻¹`. -/
theorem invSqrtL1OpNorm_eq_max_col {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ) :
    invSqrtL1OpNorm S =
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        (fun j : Fin p ↦
          l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1))) := by
  set M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    (fun j : Fin p ↦ l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)))
  set A : Set ℝ := {t : ℝ | ∃ b : EuclideanSpace ℝ (Fin p),
    l1Seminorm p b = 1 ∧ t = l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin b)}
  have hsingle1 : ∀ j : Fin p, l1Seminorm p (EuclideanSpace.single j (1 : ℝ)) = 1 := fun j ↦ by
    rw [l1Seminorm_single, abs_one]
  have hA_ne : A.Nonempty := ⟨_, EuclideanSpace.single ⟨0, hp⟩ 1, hsingle1 ⟨0, hp⟩, rfl⟩
  have hA_ub : ∀ t ∈ A, t ≤ M := by
    rintro _ ⟨b, hb1, rfl⟩
    have hexp : b = ∑ j : Fin p, b j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hlin : (CFC.sqrt S)⁻¹.toEuclideanLin b =
        ∑ j : Fin p, b j • (CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [hexp]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [hlin]
    let f : Fin p → EuclideanSpace ℝ (Fin p) :=
      fun j ↦ b j • (CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)
    have hsum_le : l1Seminorm p (∑ j : Fin p, f j) ≤ ∑ j : Fin p, l1Seminorm p (f j) := by
      simp_rw [l1Seminorm_apply]
      calc ∑ k : Fin p, |(∑ j : Fin p, f j) k|
          = ∑ k : Fin p, |∑ j : Fin p, f j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [WithLp.ofLp_sum, Finset.sum_apply]
        _ ≤ ∑ k : Fin p, ∑ j : Fin p, |f j k| :=
            Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin p, ∑ k : Fin p, |f j k| := Finset.sum_comm
    calc l1Seminorm p
          (∑ j : Fin p, b j • (CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1))
        ≤ ∑ j : Fin p, l1Seminorm p
            (b j • (CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)) := hsum_le
      _ = ∑ j : Fin p, |b j| *
            l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin p, |b j| * M :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun k : Fin p ↦
                l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single k 1)))
                (Finset.mem_univ j))
              (abs_nonneg (b j))
      _ = (∑ j : Fin p, |b j|) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [← l1Seminorm_apply, hb1, one_mul]
  rw [invSqrtL1OpNorm_def]
  refine le_antisymm (csSup_le hA_ne hA_ub) ?_
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  exact le_csSup ⟨M, hA_ub⟩ ⟨EuclideanSpace.single j 1, hsingle1 j, rfl⟩

/-- Positivity of `invSqrtL1OpNorm S` for `p > 0` and positive definite `S`. -/
lemma invSqrtL1OpNorm_pos {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    0 < invSqrtL1OpNorm S := by
  rw [invSqrtL1OpNorm_eq_max_col hp S]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun j : Fin p ↦
    l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)))
    (Finset.mem_univ ⟨0, hp⟩))
  refine (norm_pos_iff.mpr ?_).trans_le (l1Seminorm_coercive _)
  intro h0
  have h1 := congrArg (CFC.sqrt S).toEuclideanLin h0
  rw [cfcSqrt_toEuclideanLin_inv_apply hS, map_zero] at h1
  exact one_ne_zero (α := ℝ)
    (by simpa [EuclideanSpace.single] using congrFun (congrArg WithLp.ofLp h1) ⟨0, hp⟩)

/-- `‖S^{-1/2} x‖_∞ ≤ (sup_{‖b‖₁ = 1} ‖S^{-1/2} b‖₁) * ‖x‖_∞` for positive definite `S`. -/
theorem linfNorm_invSqrt_le {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) :
    linfNorm ((CFC.sqrt S)⁻¹.toEuclideanLin x) ≤ invSqrtL1OpNorm S * linfNorm x := by
  rw [linfNorm_le_iff (mul_nonneg (invSqrtL1OpNorm_pos hp hS).le (linfNorm_nonneg x))]
  intro j
  have hcoord : ((CFC.sqrt S)⁻¹.toEuclideanLin x) j =
      ⟪(CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1), x⟫_ℝ := by
    have h1 : ((CFC.sqrt S)⁻¹.toEuclideanLin x) j =
        ⟪EuclideanSpace.single j (1 : ℝ), (CFC.sqrt S)⁻¹.toEuclideanLin x⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro k _ hk; simp [EuclideanSpace.single, hk]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, ← LinearMap.adjoint_inner_left, cfcSqrt_inv_toEuclideanLin_adjoint S]
  rw [hcoord, real_inner_comm]
  calc |⟪x, (CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ|
      ≤ linfNorm x * l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single j 1)) :=
        abs_inner_le_linfNorm_mul_l1Seminorm x _
    _ ≤ linfNorm x * invSqrtL1OpNorm S := by
        rw [invSqrtL1OpNorm_eq_max_col hp S]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun k : Fin p ↦
            l1Seminorm p ((CFC.sqrt S)⁻¹.toEuclideanLin (EuclideanSpace.single k 1)))
            (Finset.mem_univ j))
          (linfNorm_nonneg x)
    _ = invSqrtL1OpNorm S * linfNorm x := mul_comm _ _

/-- Maximal diagonal entry `max_j S j j` for `p > 0`. -/
def maxDiag {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ S j j)

lemma maxDiag_def {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ) :
    maxDiag hp S = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j ↦ S j j) := by rfl

lemma le_maxDiag {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    S j j ≤ maxDiag hp S := by
  rw [maxDiag_def]; exact Finset.le_sup' (f := fun k : Fin p ↦ S k k) (Finset.mem_univ j)

lemma maxDiag_pos {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    0 < maxDiag hp S :=
  hS.diag_pos.trans_le (le_maxDiag hp S ⟨0, hp⟩)

/-- Coordinate support `supp(h) = {j ∈ Fin p | h j ≠ 0}`. -/
def suppFinset {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ h j ≠ 0

@[simp]
lemma mem_suppFinset_iff {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    j ∈ suppFinset h ↔ h j ≠ 0 := by
  simp [suppFinset]

/-- Coordinate projection `(P_I h)_j = h_j 1_{j ∈ I}`. -/
def coordProj {p : ℕ} (I : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if j ∈ I then h j else 0

@[simp]
lemma coordProj_apply {p : ℕ} (I : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    coordProj I h j = if j ∈ I then h j else 0 := by rfl

lemma l1Seminorm_coordProj_eq {p : ℕ} (I : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p (coordProj I h) = ∑ j ∈ I, |h j| := by
  rw [l1Seminorm_apply]
  have hrew : (∑ j : Fin p, |coordProj I h j|) = ∑ j : Fin p, if j ∈ I then |h j| else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coordProj_apply]; split_ifs <;> simp
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]

lemma l1Seminorm_coordProj_add_compl {p : ℕ} (I : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p (coordProj I h) + l1Seminorm p (coordProj Iᶜ h) = l1Seminorm p h := by
  rw [l1Seminorm_coordProj_eq, l1Seminorm_coordProj_eq, l1Seminorm_apply]
  exact Finset.sum_add_sum_compl I fun j ↦ |h j|

lemma l1Seminorm_coordProj_le_sqrt_card_mul_norm {p : ℕ} (I : Finset (Fin p))
    (h : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p (coordProj I h) ≤ Real.sqrt I.card * ‖coordProj I h‖ := by
  rw [l1Seminorm_coordProj_eq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ ↦ (1 : ℝ)) (fun j ↦ |h j|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnorm : Real.sqrt (∑ j ∈ I, (h j) ^ 2) = ‖coordProj I h‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (coordProj I h)), EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, coordProj_apply]
    have hrew : (∑ j : Fin p, (if j ∈ I then h j else 0) ^ 2) =
        ∑ j : Fin p, if j ∈ I then (h j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]
  rwa [hnorm] at hcs

/-- Restricted eigenvalue condition (`L1Interpolation.tex`, lines 454–457):
`ψ * ‖P_I h‖₂ ≤ ‖S^{1/2} h‖₂` for all `h` with `‖P_{Iᶜ} h‖₁ ≤ 3 ‖P_I h‖₁`. -/
def HasRestrictedEigenvalue {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (I : Finset (Fin p)) (ψ : ℝ) : Prop :=
  ∀ h : EuclideanSpace ℝ (Fin p),
    l1Seminorm p (coordProj Iᶜ h) ≤ 3 * l1Seminorm p (coordProj I h) →
    ψ * ‖coordProj I h‖ ≤ ‖(CFC.sqrt S).toEuclideanLin h‖

@[simp]
lemma hasRestrictedEigenvalue_iff {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (I : Finset (Fin p)) (ψ : ℝ) :
    HasRestrictedEigenvalue S I ψ ↔
      ∀ h : EuclideanSpace ℝ (Fin p),
        l1Seminorm p (coordProj Iᶜ h) ≤ 3 * l1Seminorm p (coordProj I h) →
        ψ * ‖coordProj I h‖ ≤ ‖(CFC.sqrt S).toEuclideanLin h‖ := Iff.rfl

end CovarianceAndRE

/-! ### 3. Local Rademacher Fixed-Point Bounds for the $\ell_1$-Norm -/
section LocalRademacherL1

lemma predNormSq_multivariateGaussian_zero {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) :
    predNormSq (multivariateGaussian 0 S) h = ‖(CFC.sqrt S).toEuclideanLin h‖ ^ 2 := by
  rw [predNormSq_def, integral_inner_sq_multivariateGaussian_zero]

lemma predNorm_multivariateGaussian_zero {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) :
    predNorm (multivariateGaussian 0 S) h = ‖(CFC.sqrt S).toEuclideanLin h‖ := by
  rw [predNorm_def, predNormSq_multivariateGaussian_zero, Real.sqrt_sq (norm_nonneg _)]

private lemma localRadSet_l1_isBounded {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) :
    Bornology.IsBounded (localRadSet (l1Seminorm p) (multivariateGaussian 0 S) s) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
  refine ⟨1, fun h hh ↦ ?_⟩
  rw [mem_localRadSet_iff] at hh
  simpa [Metric.mem_closedBall, dist_zero_right] using (l1Seminorm_coercive h).trans hh.1

/-- Integrability of the Rademacher supremum over `localRadSet (l1Seminorm p)` under i.i.d.
`multivariateGaussian 0 S` covariates. -/
theorem integrable_rademacher_l1 {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) ''
          localRadSet (l1Seminorm p) (multivariateGaussian 0 S) s))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  let P := Measure.pi fun _ : Fin n ↦ μ
  let B := localRadSet (l1Seminorm p) μ s
  have hB_ne : B.Nonempty := ⟨0, zero_mem_localRadSet hs.le⟩
  have hB_bdd : Bornology.IsBounded B := localRadSet_l1_isBounded S s
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ, sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B)) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    have hterm (ε : Fin n → ℤˣ) :
        Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B)) := by
      have hsum_cont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          ∑ i, ((ε i : ℤ) : ℝ) • x i) := by fun_prop
      refine ((continuous_sSup_inner hB_ne hB_bdd).comp hsum_cont).congr fun x ↦ ?_
      simp only [Function.comp_apply]; congr 1; ext r; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by simp only [sum_inner, real_inner_smul_left]⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, by simp only [sum_inner, real_inner_smul_left]⟩
    fun_prop
  have hnorm_std : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) 1 (by simp)).integrable
      le_rfl).norm
  have hnorm_int_μ : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖) μ := by
    rw [show μ = (stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) from
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]
    rw [integrable_map_measure continuous_norm.aestronglyMeasurable (by fun_prop)]
    have hg_int : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * ‖g‖)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := hnorm_std.const_mul _
    refine hg_int.mono' (by fun_prop) (.of_forall fun g ↦ ?_)
    simpa [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) g
  have hdom : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, ‖x i‖) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
        hnorm_int_μ
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hpt (ε : Fin n → ℤˣ) :
      0 ≤ sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B) ∧
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B) ≤ ∑ i : Fin n, ‖x i‖ := by
    have hbdd : BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B) := by
      refine ⟨∑ i : Fin n, ‖x i‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      rw [mem_localRadSet_iff] at hh
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |((ε i : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
      calc ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ
          ≤ |((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ| := le_abs_self _
        _ = |⟪x i, h⟫_ℝ| := by rw [abs_mul, habs, one_mul]
        _ ≤ ‖x i‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x i‖ * 1 := mul_le_mul_of_nonneg_left ((l1Seminorm_coercive h).trans hh.1)
            (norm_nonneg _)
        _ = ‖x i‖ := mul_one _
    refine ⟨le_csSup hbdd ⟨0, zero_mem_localRadSet hs.le, by simp⟩,
      csSup_le (hB_ne.image _) ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    rw [mem_localRadSet_iff] at hh
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |((ε i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
    calc ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ
        ≤ |((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ| := le_abs_self _
      _ = |⟪x i, h⟫_ℝ| := by rw [abs_mul, habs, one_mul]
      _ ≤ ‖x i‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x i‖ * 1 := mul_le_mul_of_nonneg_left ((l1Seminorm_coercive h).trans hh.1)
          (norm_nonneg _)
      _ = ‖x i‖ := mul_one _
  have hge0 : 0 ≤ 𝔼 ε : Fin n → ℤˣ,
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B) := by
    have := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ℤˣ)))
      (f := fun _ ↦ (0 : ℝ))
      (g := fun ε ↦ sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B))
      fun ε _ ↦ (hpt ε).1
    simpa using this
  have hle_sum : 𝔼 ε : Fin n → ℤˣ,
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B) ≤ ∑ i : Fin n, ‖x i‖ := by
    have := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ℤˣ)))
      (f := fun ε ↦ sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' B))
      (g := fun _ ↦ ∑ i : Fin n, ‖x i‖)
      fun ε _ ↦ (hpt ε).2
    simpa using this
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact ⟨by linarith, hle_sum⟩

/-- Unconditional nonemptiness of the fixed-point defining set for `l1Seminorm p` and
`multivariateGaussian 0 S` whenever `0 < n`, `S.PosSemidef`, and `0 < γ`. -/
theorem localRadFixedPoint_l1_nonempty {n p : ℕ} (hn : 0 < n) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    ({r : ℝ | 0 < r ∧
      localRadComplexity (l1Seminorm p) (multivariateGaussian 0 S) n r ≤
        γ * (n : ℝ) * r}).Nonempty := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let M : ℝ := ‖L‖ * ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
  have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg L) (integral_nonneg fun _ ↦ norm_nonneg _)
  let r : ℝ := (M + 1) / (γ * Real.sqrt n)
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, ?_⟩
  let B := localRadSet (l1Seminorm p) (multivariateGaussian 0 S) r
  have hB_ne : B.Nonempty := ⟨0, zero_mem_localRadSet hr_pos.le⟩
  have hB_bdd : Bornology.IsBounded B := localRadSet_l1_isBounded S r
  rw [localRadComplexity_def,
    integral_expect_rademacher_sup_multivariateGaussian hn hS hB_ne hB_bdd]
  have hint_lhs : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
      sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have heq : (fun g : EuclideanSpace ℝ (Fin p) ↦
        sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)) =
        fun g ↦ sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' (L '' B)) := by
      funext g; congr 1; ext t; simp [L]
    rw [heq]
    exact integrable_sSup_inner_stdGaussian (hB_ne.image L) (L.lipschitzWith.isBounded_image hB_bdd)
  have hint_rhs : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖L‖ * ‖g‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    (((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) 1 (by simp)).integrable
      le_rfl).norm).const_mul ‖L‖
  have hpt (g : EuclideanSpace ℝ (Fin p)) :
      sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B) ≤ ‖L‖ * ‖g‖ := by
    refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [mem_localRadSet_iff] at hh
    calc ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ
        ≤ ‖g‖ * ‖(CFC.sqrt S).toEuclideanLin h‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖L‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L h) (norm_nonneg g)
      _ ≤ ‖g‖ * (‖L‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((l1Seminorm_coercive h).trans hh.1) (norm_nonneg L))
            (norm_nonneg g)
      _ = ‖L‖ * ‖g‖ := by ring
  have hmono : ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤ M := by
    calc ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
        ≤ ∫ g, ‖L‖ * ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = M := integral_const_mul _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc Real.sqrt n * ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      ≤ Real.sqrt n * M := mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * (M + 1) := by linarith [Real.sqrt_nonneg (n : ℝ)]
    _ = γ * (n : ℝ) * r := by
        dsimp [r]
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hγ.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        nlinarith [hsq]

/-- Step 3 (`L1Interpolation.tex`, lines 900–913): Bellec upper bound on the local Rademacher
fixed point `r*(γ)` for the $\ell_1$-norm under `multivariateGaussian 0 S`. -/
theorem localRadFixedPoint_l1_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hpn : (384 * Real.exp 1) / γ ^ 2 ≤ (p : ℝ) / (n : ℝ))
    (hpn_e : Real.exp 1 ≤ (p : ℝ) / (n : ℝ)) :
    localRadFixedPoint (l1Seminorm p) (multivariateGaussian 0 S) n γ ≤
      (Real.sqrt (48 * maxDiag hp S) / γ) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmax_pos : 0 < maxDiag hp S := maxDiag_pos hp hS
  have hlog_ge1 : 1 ≤ Real.log ((p : ℝ) / (n : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hpn_e
  have hlog_pos : 0 < Real.log ((p : ℝ) / (n : ℝ)) := lt_of_lt_of_le zero_lt_one hlog_ge1
  set r₀ : ℝ :=
    (Real.sqrt (48 * maxDiag hp S) / γ) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  refine localRadFixedPoint_le_of_le hr₀_pos ?_
  let B := localRadSet (l1Seminorm p) (multivariateGaussian 0 S) r₀
  have hB_ne : B.Nonempty := ⟨0, zero_mem_localRadSet hr₀_pos.le⟩
  have hB_bdd : Bornology.IsBounded B := localRadSet_l1_isBounded S r₀
  rw [localRadComplexity_def,
    integral_expect_rademacher_sup_multivariateGaussian hn hS.posSemidef hB_ne hB_bdd]
  have hB_eq : B = {h : EuclideanSpace ℝ (Fin p) |
      (∑ j : Fin p, |h j| ≤ 1) ∧ ‖(CFC.sqrt S).toEuclideanLin h‖ ≤ r₀} := by
    ext h; simp [B, mem_localRadSet_iff, l1Seminorm_apply, predNorm_multivariateGaussian_zero]
  rw [hB_eq]
  have hbellec := integral_sSup_inner_sqrt_l1Ball_le_bellec hp hS.posSemidef hmax_pos
    (le_maxDiag hp S) hr₀_pos
  have hr₀_sq : r₀ ^ 2 =
      (48 * maxDiag hp S / γ ^ 2) * (Real.log ((p : ℝ) / (n : ℝ)) / (n : ℝ)) := by
    dsimp [r₀]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have harg : 8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S =
      (384 * Real.exp 1 / γ ^ 2) * ((p : ℝ) / (n : ℝ)) * Real.log ((p : ℝ) / (n : ℝ)) := by
    rw [hr₀_sq]; field_simp [hmax_pos.ne', hγ.ne', hn_pos.ne']; ring
  have harg_le : 8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S ≤ ((p : ℝ) / (n : ℝ)) ^ 3 := by
    rw [harg]
    have hlog_le_pn : Real.log ((p : ℝ) / (n : ℝ)) ≤ (p : ℝ) / (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (div_pos hp_pos hn_pos)).trans (by linarith)
    calc (384 * Real.exp 1 / γ ^ 2) * ((p : ℝ) / (n : ℝ)) * Real.log ((p : ℝ) / (n : ℝ))
        ≤ ((p : ℝ) / (n : ℝ)) * ((p : ℝ) / (n : ℝ)) * ((p : ℝ) / (n : ℝ)) := by
          gcongr
      _ = ((p : ℝ) / (n : ℝ)) ^ 3 := by ring
  have hlog_arg_le : Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S) ≤
      3 * Real.log ((p : ℝ) / (n : ℝ)) := by
    have hpos_arg : 0 < 8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S := by positivity
    calc Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S)
        ≤ Real.log (((p : ℝ) / (n : ℝ)) ^ 3) := Real.log_le_log hpos_arg harg_le
      _ = 3 * Real.log ((p : ℝ) / (n : ℝ)) := by rw [Real.log_pow]; norm_num
  have hmax_le : max (Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S)) 1 ≤
      3 * Real.log ((p : ℝ) / (n : ℝ)) :=
    max_le hlog_arg_le (by linarith)
  have hrad_le : 4 * Real.sqrt (maxDiag hp S *
        max (Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S)) 1) ≤
      Real.sqrt (48 * maxDiag hp S) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ))) := by
    calc 4 * Real.sqrt (maxDiag hp S *
          max (Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S)) 1)
        ≤ 4 * Real.sqrt (maxDiag hp S * (3 * Real.log ((p : ℝ) / (n : ℝ)))) := by gcongr
      _ = Real.sqrt (4 ^ 2) * Real.sqrt (3 * maxDiag hp S * Real.log ((p : ℝ) / (n : ℝ))) := by
          rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; ring_nf
      _ = Real.sqrt (4 ^ 2 * (3 * maxDiag hp S * Real.log ((p : ℝ) / (n : ℝ)))) :=
          (Real.sqrt_mul (sq_nonneg 4) _).symm
      _ = Real.sqrt (48 * maxDiag hp S * Real.log ((p : ℝ) / (n : ℝ))) := by
          congr 1; ring
      _ = Real.sqrt (48 * maxDiag hp S) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ))) :=
          Real.sqrt_mul (by positivity) _
  calc Real.sqrt n * ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) ''
          {h | (∑ j, |h j| ≤ 1) ∧ ‖(CFC.sqrt S).toEuclideanLin h‖ ≤ r₀})
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      ≤ Real.sqrt n * (4 * Real.sqrt (maxDiag hp S *
          max (Real.log (8 * Real.exp 1 * (p : ℝ) * r₀ ^ 2 / maxDiag hp S)) 1)) :=
        mul_le_mul_of_nonneg_left hbellec (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * (Real.sqrt (48 * maxDiag hp S) * Real.sqrt (Real.log ((p : ℝ) / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hrad_le (Real.sqrt_nonneg _)
    _ = γ * (n : ℝ) * r₀ := by
        dsimp [r₀]
        rw [Real.sqrt_div hlog_pos.le]
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hγ.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        nlinarith [hsq]

private lemma sqrt_div_two_le_integral_norm_stdGaussian {p : ℕ} (hp : 0 < p) :
    Real.sqrt ((p : ℝ) / 2) ≤
      ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have hch := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin p))
  rw [finrank_euclideanSpace_fin] at hch
  have hmap : ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∫ r : ℝ, r ∂((stdGaussian (EuclideanSpace ℝ (Fin p))).map norm) :=
    (integral_map continuous_norm.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmap, hch]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  simpa using TauCeti.Probability.mul_sqrt_div_two_le_integral_id_chiMeasure hp1 zero_le_one

/-- Whenever `2 * γ ^ 2 * n < p` (`0 < n`, `0 < p`, `S.PosDef`, `0 < γ`), the local Rademacher
fixed point `r*(γ)` is strictly positive and `subdiffLowerSet` is nonempty (without any lower
bound on the minimal eigenvalue of `S`). -/
theorem subdiffLowerSet_l1_nonempty_and_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hγp : 2 * γ ^ 2 * (n : ℝ) < (p : ℝ)) :
    0 < localRadFixedPoint (l1Seminorm p) (multivariateGaussian 0 S) n γ ∧
      (subdiffLowerSet (l1Seminorm p) (multivariateGaussian 0 S)
        (localRadFixedPoint (l1Seminorm p) (multivariateGaussian 0 S) n γ)).Nonempty := by
  let K : Set (EuclideanSpace ℝ (Fin p)) := {h | l1Seminorm p h = 1}
  have hK_ne : K.Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by
      change l1Seminorm p (EuclideanSpace.single ⟨0, hp⟩ 1) = 1
      rw [l1Seminorm_single, abs_one]⟩
  have hK_closed : IsClosed K := isClosed_eq (continuous_l1Seminorm p) continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
    refine ⟨1, fun h hh ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using (l1Seminorm_coercive h).trans hh.le
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hf_cont : Continuous (fun h : EuclideanSpace ℝ (Fin p) ↦ ‖(CFC.sqrt S).toEuclideanLin h‖) :=
    continuous_norm.comp (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional
  obtain ⟨hMin, hhMin_K, hhMin_min⟩ := hK_cpt.exists_isMinOn hK_ne hf_cont.continuousOn
  set m : ℝ := ‖(CFC.sqrt S).toEuclideanLin hMin‖
  have hm_pos : 0 < m := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hh0 : hMin = 0 := cfcSqrt_toEuclideanLin_injective hS (by rwa [map_zero])
    have h1 : l1Seminorm p hMin = 1 := hhMin_K
    rw [hh0, map_zero] at h1
    norm_num at h1
  have hm_le : m ≤ localRadFixedPoint (l1Seminorm p) (multivariateGaussian 0 S) n γ := by
    refine le_localRadFixedPoint_of_forall_lt
      (localRadFixedPoint_l1_nonempty hn hS.posSemidef hγ) fun s hs_pos hs_lt ↦ ?_
    let B := localRadSet (l1Seminorm p) (multivariateGaussian 0 S) s
    have hB_ne : B.Nonempty := ⟨0, zero_mem_localRadSet hs_pos.le⟩
    have hB_bdd : Bornology.IsBounded B := localRadSet_l1_isBounded S s
    rw [localRadComplexity_def,
      integral_expect_rademacher_sup_multivariateGaussian hn hS.posSemidef hB_ne hB_bdd]
    have hpt (g : EuclideanSpace ℝ (Fin p)) :
        s * ‖g‖ ≤ sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B) := by
      let v : EuclideanSpace ℝ (Fin p) := if g = 0 then 0 else (s / ‖g‖) • g
      have hv_norm : ‖v‖ ≤ s := by
        dsimp [v]; split_ifs with hg
        · simpa using hs_pos.le
        · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos.le hg_pos.le),
            div_mul_cancel₀ _ hg_pos.ne']
      let h : EuclideanSpace ℝ (Fin p) := (CFC.sqrt S)⁻¹.toEuclideanLin v
      have hh_sqrt : (CFC.sqrt S).toEuclideanLin h = v :=
        cfcSqrt_toEuclideanLin_inv_apply hS v
      have hh_l1 : l1Seminorm p h ≤ 1 := by
        rcases eq_or_lt_of_le (apply_nonneg (l1Seminorm p) h) with h0 | hpos
        · linarith
        · let u : EuclideanSpace ℝ (Fin p) := (l1Seminorm p h)⁻¹ • h
          have hu_K : u ∈ K := by
            change l1Seminorm p ((l1Seminorm p h)⁻¹ • h) = 1
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hpos.ne']
          have hu_min : m ≤ ‖(CFC.sqrt S).toEuclideanLin u‖ := hhMin_min hu_K
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hh_sqrt] at hu_min
          have hmul : m * l1Seminorm p h ≤ ‖v‖ := by
            have := mul_le_mul_of_nonneg_right hu_min hpos.le
            rwa [mul_comm (l1Seminorm p h)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
          have hlt : m * l1Seminorm p h < m * 1 := by linarith
          exact (lt_of_mul_lt_mul_left hlt hm_pos.le).le
      have hh_B : h ∈ B := by
        rw [mem_localRadSet_iff, predNorm_multivariateGaussian_zero, hh_sqrt]
        exact ⟨hh_l1, hv_norm⟩
      have hinner : ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ = s * ‖g‖ := by
        rw [hh_sqrt]; dsimp [v]; split_ifs with hg
        · simp [hg]
        · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            div_mul_cancel₀ _ hg_pos.ne']
      have hbdd : BddAbove ((fun u ↦ ⟪g, (CFC.sqrt S).toEuclideanLin u⟫_ℝ) '' B) := by
        let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
        refine ⟨‖g‖ * ‖L‖, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_localRadSet_iff] at hu
        calc ⟪g, (CFC.sqrt S).toEuclideanLin u⟫_ℝ
            ≤ ‖g‖ * ‖(CFC.sqrt S).toEuclideanLin u‖ := real_inner_le_norm _ _
          _ ≤ ‖g‖ * (‖L‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L u) (norm_nonneg g)
          _ ≤ ‖g‖ * (‖L‖ * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((l1Seminorm_coercive u).trans hu.1) (norm_nonneg L))
                (norm_nonneg g)
          _ = ‖g‖ * ‖L‖ := by ring
      rw [← hinner]
      exact le_csSup hbdd ⟨h, hh_B, rfl⟩
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hint_rhs : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
        sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B))
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      have heq : (fun g : EuclideanSpace ℝ (Fin p) ↦
          sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)) =
          fun g ↦ sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' (L '' B)) := by
        funext g; congr 1; ext t; simp [L]
      rw [heq]
      exact integrable_sSup_inner_stdGaussian (hB_ne.image L)
        (L.lipschitzWith.isBounded_image hB_bdd)
    have hint_lhs : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ s * ‖g‖)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) 1 (by simp)).integrable
        le_rfl).norm).const_mul s
    have hint_le : s * Real.sqrt ((p : ℝ) / 2) ≤
        ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      calc s * Real.sqrt ((p : ℝ) / 2)
          ≤ s * ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
            mul_le_mul_of_nonneg_left (sqrt_div_two_le_integral_norm_stdGaussian hp) hs_pos.le
        _ = ∫ g : EuclideanSpace ℝ (Fin p), s * ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
            integral_mono hint_lhs hint_rhs hpt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hγ_lt : γ * Real.sqrt n < Real.sqrt ((p : ℝ) / 2) := by
      have hsq : (γ * Real.sqrt n) ^ 2 < (p : ℝ) / 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith
      rw [Real.lt_sqrt (by positivity)]; exact hsq
    calc γ * (n : ℝ) * s
        = Real.sqrt n * (s * (γ * Real.sqrt n)) := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          calc γ * (n : ℝ) * s = γ * (Real.sqrt n * Real.sqrt n) * s := by rw [hsq]
            _ = Real.sqrt n * (s * (γ * Real.sqrt n)) := by ring
      _ < Real.sqrt n * (s * Real.sqrt ((p : ℝ) / 2)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hγ_lt hs_pos) (Real.sqrt_pos.mpr hn_pos)
      _ ≤ Real.sqrt n * ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
          mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
  refine ⟨lt_of_lt_of_le hm_pos hm_le, ⟨hMin, ?_⟩⟩
  rw [mem_subdiffLowerSet_iff, predNorm_multivariateGaussian_zero]
  exact ⟨hm_le, hhMin_K⟩

end LocalRademacherL1

/-! ### 4. Step 5 — Subdifferential Lower and Upper Bounds under Restricted Eigenvalues -/
section SubdifferentialBounds

private lemma signVec_mem_normSubdiff_l1 {p : ℕ} (hStar : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin p))
    (hinf : ∀ j : Fin p, |g j| ≤ 1)
    (hsupp : ∀ j ∈ suppFinset hStar, g j = if 0 ≤ hStar j then 1 else -1) :
    g ∈ normSubdiff (l1Seminorm p) hStar := by
  rw [mem_normSubdiff_iff, dualNorm_l1Seminorm]
  refine ⟨(linfNorm_le_iff zero_le_one).mpr hinf, ?_⟩
  rw [PiLp.inner_apply, l1Seminorm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases hj : j ∈ suppFinset hStar
  · rw [hsupp j hj]
    split_ifs with hnn
    · rw [mul_one, abs_of_nonneg hnn]
    · push Not at hnn; rw [abs_of_neg hnn]; ring
  · rw [mem_suppFinset_iff, not_not] at hj
    simp [hj]

/-- Step 5 (`L1Interpolation.tex`, lines 935–955): lower bound `1 / 2 ≤ Δ(r, h*)` for the
$\ell_1$-norm under the restricted eigenvalue condition. -/
theorem l1_subdiffLower_ge_half {p s : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {hStar : EuclideanSpace ℝ (Fin p)} {r ψ : ℝ}
    (hψ : 0 < ψ) (hRE : HasRestrictedEigenvalue S (suppFinset hStar) ψ)
    (hs : (suppFinset hStar).card ≤ s)
    (hne : (subdiffLowerSet (l1Seminorm p) (multivariateGaussian 0 S) r).Nonempty)
    (h2sr : 2 * Real.sqrt s * r / ψ ≤ 1 / 2) :
    1 / 2 ≤ subdiffLower (l1Seminorm p) (multivariateGaussian 0 S) r hStar := by
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ l1Seminorm p x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
  refine le_subdiffLower_of_forall_exists hne
    (fun g _ ↦ dualNorm_bddAbove_of_coercive hcoerc g) fun h hh ↦ ?_
  rw [mem_subdiffLowerSet_iff, predNorm_multivariateGaussian_zero] at hh
  set I : Finset (Fin p) := suppFinset hStar
  let g : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦
    if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else (if 0 ≤ h j then 1 else -1)
  have hg_mem : g ∈ normSubdiff (l1Seminorm p) hStar := by
    refine signVec_mem_normSubdiff_l1 hStar g (fun j ↦ ?_) (fun j hj ↦ ?_)
    · change |if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else
        (if 0 ≤ h j then 1 else -1)| ≤ 1
      split_ifs <;> norm_num
    · have hj' : j ∈ I := hj
      change (if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else
        (if 0 ≤ h j then 1 else -1)) = _
      simp [hj']
  refine ⟨g, hg_mem, ?_⟩
  have hinner_ge : l1Seminorm p (coordProj Iᶜ h) - l1Seminorm p (coordProj I h) ≤ ⟪g, h⟫_ℝ := by
    rw [PiLp.inner_apply, l1Seminorm_coordProj_eq, l1Seminorm_coordProj_eq,
      ← Finset.sum_add_sum_compl I (fun j ↦ ⟪g j, h j⟫_ℝ)]
    have h1 : -∑ j ∈ I, |h j| ≤ ∑ j ∈ I, ⟪g j, h j⟫_ℝ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hgj : g j = if 0 ≤ hStar j then 1 else -1 := by
        change (if j ∈ I then _ else _) = _; simp [hj]
      rw [RCLike.inner_apply, conj_trivial, hgj]
      split_ifs <;> linarith [neg_abs_le (h j), le_abs_self (h j)]
    have h2 : ∑ j ∈ Iᶜ, ⟪g j, h j⟫_ℝ = ∑ j ∈ Iᶜ, |h j| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ∉ I := Finset.mem_compl.mp hj
      have hgj : g j = if 0 ≤ h j then 1 else -1 := by
        change (if j ∈ I then _ else _) = _; simp [hj']
      rw [RCLike.inner_apply, conj_trivial, hgj]
      split_ifs with hnn
      · rw [mul_one, abs_of_nonneg hnn]
      · push Not at hnn; rw [abs_of_neg hnn]; ring
    linarith
  have hsplit : l1Seminorm p (coordProj I h) + l1Seminorm p (coordProj Iᶜ h) = 1 := by
    rw [l1Seminorm_coordProj_add_compl, hh.2]
  by_cases hcone : 3 * l1Seminorm p (coordProj I h) ≤ l1Seminorm p (coordProj Iᶜ h)
  · linarith
  · push Not at hcone
    have hre_h := (hasRestrictedEigenvalue_iff ..).mp hRE h hcone.le
    have hnorm_I : ‖coordProj I h‖ ≤ r / ψ := (le_div_iff₀' hψ).mpr (hre_h.trans hh.1)
    have hcard_le : Real.sqrt I.card ≤ Real.sqrt s :=
      Real.sqrt_le_sqrt (by exact_mod_cast hs)
    have hl1_I : l1Seminorm p (coordProj I h) ≤ Real.sqrt s * r / ψ := by
      calc l1Seminorm p (coordProj I h)
          ≤ Real.sqrt I.card * ‖coordProj I h‖ := l1Seminorm_coordProj_le_sqrt_card_mul_norm I h
        _ ≤ Real.sqrt s * (r / ψ) :=
            mul_le_mul hcard_le hnorm_I (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt s * r / ψ := (mul_div_assoc _ _ _).symm
    have h2mul : 2 * (Real.sqrt s * r / ψ) = 2 * Real.sqrt s * r / ψ := by ring
    linarith

/-- Step 5 (`L1Interpolation.tex`, lines 959–975): upper bound `Δ̄(r, h*) ≤ √s * r / ψ` for the
$\ell_1$-norm under the restricted eigenvalue condition. -/
theorem l1_subdiffUpper_le {p s : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {hStar : EuclideanSpace ℝ (Fin p)} {r ψ : ℝ}
    (hr : 0 ≤ r) (hψ : 0 < ψ) (hRE : HasRestrictedEigenvalue S (suppFinset hStar) ψ)
    (hs : (suppFinset hStar).card ≤ s) :
    subdiffUpper (l1Seminorm p) (multivariateGaussian 0 S) r hStar ≤
      Real.sqrt s * r / ψ := by
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ l1Seminorm p x :=
    ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact l1Seminorm_coercive x⟩
  refine subdiffUpper_le_of_forall_exists (by positivity)
    (fun g _ ↦ dualNorm_bddAbove_of_coercive hcoerc g) fun h hh ↦ ?_
  rw [mem_subdiffUpperSet_iff, predNorm_multivariateGaussian_zero] at hh
  set I : Finset (Fin p) := suppFinset hStar
  let g : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦
    if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else (if 0 ≤ h j then -1 else 1)
  have hg_mem : g ∈ normSubdiff (l1Seminorm p) hStar := by
    refine signVec_mem_normSubdiff_l1 hStar g (fun j ↦ ?_) (fun j hj ↦ ?_)
    · change |if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else
        (if 0 ≤ h j then -1 else 1)| ≤ 1
      split_ifs <;> norm_num
    · have hj' : j ∈ I := hj
      change (if j ∈ I then (if 0 ≤ hStar j then 1 else -1) else
        (if 0 ≤ h j then -1 else 1)) = _
      simp [hj']
  refine ⟨g, hg_mem, ?_⟩
  have hinner_le : ⟪g, h⟫_ℝ ≤ l1Seminorm p (coordProj I h) - l1Seminorm p (coordProj Iᶜ h) := by
    rw [PiLp.inner_apply, l1Seminorm_coordProj_eq, l1Seminorm_coordProj_eq,
      ← Finset.sum_add_sum_compl I (fun j ↦ ⟪g j, h j⟫_ℝ)]
    have h1 : ∑ j ∈ I, ⟪g j, h j⟫_ℝ ≤ ∑ j ∈ I, |h j| := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hgj : g j = if 0 ≤ hStar j then 1 else -1 := by
        change (if j ∈ I then _ else _) = _; simp [hj]
      rw [RCLike.inner_apply, conj_trivial, hgj]
      split_ifs <;> linarith [neg_abs_le (h j), le_abs_self (h j)]
    have h2 : ∑ j ∈ Iᶜ, ⟪g j, h j⟫_ℝ = -∑ j ∈ Iᶜ, |h j| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ∉ I := Finset.mem_compl.mp hj
      have hgj : g j = if 0 ≤ h j then -1 else 1 := by
        change (if j ∈ I then _ else _) = _; simp [hj']
      rw [RCLike.inner_apply, conj_trivial, hgj]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]; ring
      · push Not at hnn; rw [abs_of_neg hnn]; ring
    linarith
  by_cases hcone : 3 * l1Seminorm p (coordProj I h) ≤ l1Seminorm p (coordProj Iᶜ h)
  · have hnn1 : 0 ≤ l1Seminorm p (coordProj I h) := apply_nonneg _ _
    have hnn2 : 0 ≤ Real.sqrt s * r / ψ := by positivity
    linarith
  · push Not at hcone
    have hre_h := (hasRestrictedEigenvalue_iff ..).mp hRE h hcone.le
    have hnorm_I : ‖coordProj I h‖ ≤ r / ψ := (le_div_iff₀' hψ).mpr (hre_h.trans hh.1.le)
    have hcard_le : Real.sqrt I.card ≤ Real.sqrt s :=
      Real.sqrt_le_sqrt (by exact_mod_cast hs)
    have hl1_I : l1Seminorm p (coordProj I h) ≤ Real.sqrt s * r / ψ := by
      calc l1Seminorm p (coordProj I h)
          ≤ Real.sqrt I.card * ‖coordProj I h‖ := l1Seminorm_coordProj_le_sqrt_card_mul_norm I h
        _ ≤ Real.sqrt s * (r / ψ) :=
            mul_le_mul hcard_le hnorm_I (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt s * r / ψ := (mul_div_assoc _ _ _).symm
    have hnn_c : 0 ≤ l1Seminorm p (coordProj Iᶜ h) := apply_nonneg _ _
    linarith

end SubdifferentialBounds

end Papers.arxiv_2012_00807
