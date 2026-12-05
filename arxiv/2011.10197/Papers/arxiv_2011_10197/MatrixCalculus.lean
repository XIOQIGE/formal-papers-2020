module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Xiaoming Chen, Derrick Wing
   Kwan Ng, Caijun Zhong, Zhaoyang Zhang, "Cooperative Activity Detection: Sourced and Unsourced
   Massive Random Access Paradigms", arXiv:2011.10197 (v1), https://arxiv.org/abs/2011.10197v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Statistics.Robust.ScatterMEstimator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2011_10197.SystemModel

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Cooperative Activity Detection: Matrix Calculus, Gradients, and Step-Size Bounds

Formalizes the rank-one Sherman-Morrison and matrix determinant updates, the maximum-likelihood
cost gradient and leave-one-out coordinate derivative, Lipschitz continuity of the gradient on
the nonnegative orthant, adaptive step-size bounds, and associated source discrepancies for
*Cooperative Activity Detection: Sourced and Unsourced Massive Random Access Paradigms*
(`arXiv:2011.10197v1`).

## Main declarations

- `Papers.arxiv_2011_10197.modelCov_det_rankOne`: rank-one determinant update for `modelCov`
  (via `Matrix.det_one_add_mul_comm`).
- `Papers.arxiv_2011_10197.modelCov_inv_rankOne`,
  `Papers.arxiv_2011_10197.modelCov_rankOne_denom_pos`: rank-one Sherman-Morrison inverse update
  and strict denominator positivity.
- `Papers.arxiv_2011_10197.modelCov_rankOne_step`: single-coordinate covariance update.
- `Papers.arxiv_2011_10197.mlCostGrad`, `Papers.arxiv_2011_10197.mlCostPartialLoo`,
  `Papers.arxiv_2011_10197.mlCostGrad_apply_eq_mlCostPartialLoo`: gradient of `mlCost` and
  its leave-one-out closed form.
- `Papers.arxiv_2011_10197.hasDerivAt_mlCost_coord`,
  `Papers.arxiv_2011_10197.hasGradientAt_mlCost`: coordinate derivative and full gradient of
  `mlCost`.
- `Papers.arxiv_2011_10197.mlCostGrad_lipschitzOn_nonneg`: Lipschitz continuity of `mlCostGrad`
  on `{γ | ∀ n, 0 ≤ γ n}`.
- `Papers.arxiv_2011_10197.adaptiveStepSize`,
  `Papers.arxiv_2011_10197.adaptiveStepSize_nonneg`,
  `Papers.arxiv_2011_10197.adaptiveStepSize_le_inv_eps`,
  `Papers.arxiv_2011_10197.inv_add_le_adaptiveStepSize`,
  `Papers.arxiv_2011_10197.seo_unbounded_at_const_grad`: adaptive step size, sharp two-sided
  bounds under Lipschitz gradients, and unregularized denominator vanishing.
- `Papers.arxiv_2011_10197.eqr_neg_likelihood_ne_mlCost`: $1 \times 1$ witness separating
  `-gaussianLikelihood` from `mlCost`.

## Source correspondence

- `modelCov_inv_rankOne`, `modelCov_rankOne_denom_pos`:  (`Final.tex:193-195`).
- `modelCov_det_rankOne` (and Mathlib `Matrix.det_one_add_mul_comm` for `Final.tex:200` footnote):
   (`Final.tex:202`).
- `mlCostGrad`, `mlCostPartialLoo`, `mlCostGrad_apply_eq_mlCostPartialLoo`,
  `hasDerivAt_mlCost_coord`, `hasGradientAt_mlCost`:  (`Final.tex:206-208`).
- `adaptiveStepSize`, `adaptiveStepSize_nonneg`, `adaptiveStepSize_le_inv_eps`,
  `inv_add_le_adaptiveStepSize`, `seo_unbounded_at_const_grad`: , ,
   (`Final.tex:230-237, 639-641`).
- `modelCov_rankOne_step`:  (`Final.tex:249, 283`).
- `mlCostGrad_lipschitzOn_nonneg`: smoothness of `f` (`Final.tex:375`).
- `eqr_neg_likelihood_ne_mlCost`:  (`Final.tex:100`).

## Formalization notes

- Equation  (`Final.tex:100`) writes $f(\boldsymbol{\gamma}_b) =
  -P(\mathbf{Y}_b|\boldsymbol{\gamma}_b)$; `eqr_neg_likelihood_ne_mlCost` exhibits an explicit
  $1 \times 1$ witness showing `-gaussianLikelihood` differs from `mlCost`.
- Equation  (`Final.tex:230`) has a zero denominator whenever consecutive
  gradients coincide (`gradCurr = gradPrev`) with `gCurr ≠ gPrev`, making the unregularized step
  size unbounded as formalized in `seo_unbounded_at_const_grad`; additionally, the prose on
  `Final.tex:232` omits the exponent $2$ on the squared norm present in
  (`Final.tex:235`), and the sharp two-sided bounds on  under Lipschitz gradients
  are non-strict (`inv_add_le_adaptiveStepSize` and `adaptiveStepSize_le_inv_eps`).
-/

public section

namespace Papers.arxiv_2011_10197

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal

section RankOneUpdates

/-- Rank-one determinant identity for `modelCov` relative to `modelCovLoo`. -/
theorem modelCov_det_rankOne {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (n : ιN) (hγ : ∀ k, k ≠ n → 0 ≤ γ k) :
    (modelCov S σ γ).det =
      (1 + (γ n : ℂ) * (star (fun l ↦ S l n) ⬝ᵥ
        (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n))) *
        (modelCovLoo S σ γ n).det := by
  let s : ιL → ℂ := fun l ↦ S l n
  let SigmaN : Matrix ιL ιL ℂ := modelCovLoo S σ γ n
  have hSigmaN : IsUnit SigmaN := (modelCovLoo_posDef S hσ n hγ).isUnit
  have hsmul : (γ n : ℂ) • Matrix.vecMulVec s (star s) =
      Matrix.vecMulVec ((γ n : ℂ) • s) (star s) := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [modelCov_eq_loo_add_rankOne S σ γ n, hsmul, Matrix.det_add_vecMulVec hSigmaN]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- Rank-one Sherman-Morrison inverse update for `modelCov` relative to `modelCovLoo`. -/
theorem modelCov_inv_rankOne {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ k, 0 ≤ γ k) (n : ιN) :
    (modelCov S σ γ)⁻¹ =
      (modelCovLoo S σ γ n)⁻¹ -
        ((γ n : ℂ) / (1 + (γ n : ℂ) *
          (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n)))) •
          Matrix.vecMulVec ((modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n))
            (star (fun l ↦ S l n) ᵥ* (modelCovLoo S σ γ n)⁻¹) := by
  let s : ιL → ℂ := fun l ↦ S l n
  let SigmaN : Matrix ιL ιL ℂ := modelCovLoo S σ γ n
  have hSigmaN : IsUnit SigmaN := (modelCovLoo_posDef S hσ n fun k _ ↦ hγ k).isUnit
  have hSigma : IsUnit (SigmaN + (γ n : ℂ) • Matrix.vecMulVec s (star s)) := by
    rw [← modelCov_eq_loo_add_rankOne S σ γ n]
    exact (modelCov_posDef S hσ hγ).isUnit
  have hd : 1 + (γ n : ℂ) * (star s ⬝ᵥ SigmaN⁻¹ *ᵥ s) ≠ 0 :=
    (Matrix.sherman_morrison_isUnit_add_smul_iff hSigmaN (γ n : ℂ) s (star s)).mp hSigma
  rw [modelCov_eq_loo_add_rankOne S σ γ n]
  exact Matrix.sherman_morrison_inv_add_smul_vecMulVec hSigmaN (γ n : ℂ) hd

/-- Strict positivity and zero imaginary part of the Sherman-Morrison scalar denominator
$1 + \gamma_n \mathbf{s}_n^H \boldsymbol{\Sigma}_{n}^{-1} \mathbf{s}_n$. -/
theorem modelCov_rankOne_denom_pos {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ k, 0 ≤ γ k) (n : ιN) :
    0 < 1 + γ n * (star (fun l ↦ S l n) ⬝ᵥ
        (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n)).re ∧
      (star (fun l ↦ S l n) ⬝ᵥ
        (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n)).im = 0 := by
  let s : ιL → ℂ := fun l ↦ S l n
  have hpd : (modelCovLoo S σ γ n)⁻¹.PosDef :=
    (modelCovLoo_posDef S hσ n fun k _ ↦ hγ k).inv
  have hnonneg : 0 ≤ (star s ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ s).re :=
    hpd.posSemidef.re_dotProduct_nonneg s
  have him : (star s ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ s).im = 0 :=
    hpd.isHermitian.im_star_dotProduct_mulVec_self s
  exact ⟨by linarith [mul_nonneg (hγ n) hnonneg], him⟩

private theorem diag_mul_conjTranspose_eq_sum {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (w : ιN → ℝ) :
    S * Matrix.diagonal (fun n ↦ (w n : ℂ)) * Sᴴ =
      ∑ n : ιN, (w n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Rank-one covariance update under changing a single coordinate `n` of `γ` to `γ'`. -/
theorem modelCov_rankOne_step {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) (n : ιN) (γ' : ℝ) :
    modelCov S σ (WithLp.toLp 2 (Function.update γ n γ')) =
      modelCov S σ γ +
        ((γ' - γ n : ℝ) : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) := by
  rw [modelCov_def, modelCov_def]
  simp only [diag_mul_conjTranspose_eq_sum]
  rw [add_right_comm]
  refine congrArg (· + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)) ?_
  let H : ιN → Matrix ιL ιL ℂ := fun k ↦
    Matrix.vecMulVec (fun l ↦ S l k) (star (fun l ↦ S l k))
  let t : ιN → Matrix ιL ιL ℂ := fun k ↦ (γ k : ℂ) • H k
  have hL :
      (∑ k : ιN,
          ((WithLp.toLp 2 (Function.update γ.ofLp n γ') : EuclideanSpace ℝ ιN) k : ℂ) • H k) =
        (γ' : ℂ) • H n + ∑ k ∈ Finset.univ.erase n, t k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      simp [t, hkn]
  have hR : ∑ k : ιN, t k = (γ n : ℂ) • H n + ∑ k ∈ Finset.univ.erase n, t k :=
    (Finset.add_sum_erase Finset.univ t (Finset.mem_univ n)).symm
  change (∑ k : ιN,
      ((WithLp.toLp 2 (Function.update γ.ofLp n γ') : EuclideanSpace ℝ ιN) k : ℂ) • H k) = _
  rw [hL, hR, add_right_comm]
  congr 1
  rw [Complex.ofReal_sub, sub_smul, add_sub_cancel]

end RankOneUpdates

section GradientAndPartials

/-- Gradient of the local ML objective `mlCost S σ SigmaHat` at `γ` in `EuclideanSpace ℝ ιN`. -/
noncomputable def mlCostGrad {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (γ : EuclideanSpace ℝ ιN) : EuclideanSpace ℝ ιN :=
  WithLp.toLp 2 fun n ↦
    (star (fun l ↦ S l n) ⬝ᵥ (modelCov S σ γ)⁻¹ *ᵥ (fun l ↦ S l n)).re -
      (star (fun l ↦ S l n) ⬝ᵥ
        ((modelCov S σ γ)⁻¹ * SigmaHat * (modelCov S σ γ)⁻¹) *ᵥ (fun l ↦ S l n)).re

theorem mlCostGrad_def {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ) (γ : EuclideanSpace ℝ ιN) :
    mlCostGrad S σ SigmaHat γ = WithLp.toLp 2 fun n ↦
      (star (fun l ↦ S l n) ⬝ᵥ (modelCov S σ γ)⁻¹ *ᵥ (fun l ↦ S l n)).re -
        (star (fun l ↦ S l n) ⬝ᵥ
          ((modelCov S σ γ)⁻¹ * SigmaHat * (modelCov S σ γ)⁻¹) *ᵥ (fun l ↦ S l n)).re := by
  rfl

@[simp]
theorem mlCostGrad_apply {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (γ : EuclideanSpace ℝ ιN) (n : ιN) :
    mlCostGrad S σ SigmaHat γ n =
      (star (fun l ↦ S l n) ⬝ᵥ (modelCov S σ γ)⁻¹ *ᵥ (fun l ↦ S l n)).re -
        (star (fun l ↦ S l n) ⬝ᵥ
          ((modelCov S σ γ)⁻¹ * SigmaHat * (modelCov S σ γ)⁻¹) *ᵥ
            (fun l ↦ S l n)).re := by
  rfl

/-- Leave-one-out coordinate partial derivative expression for `mlCost`. -/
noncomputable def mlCostPartialLoo {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (γ : EuclideanSpace ℝ ιN) (n : ιN) : ℝ :=
  (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n)).re /
      (1 + γ n * (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ
        (fun l ↦ S l n)).re) -
    (star (fun l ↦ S l n) ⬝ᵥ
        ((modelCovLoo S σ γ n)⁻¹ * SigmaHat * (modelCovLoo S σ γ n)⁻¹) *ᵥ
        (fun l ↦ S l n)).re /
      (1 + γ n * (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ
        (fun l ↦ S l n)).re) ^ 2

theorem mlCostPartialLoo_def {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (γ : EuclideanSpace ℝ ιN) (n : ιN) :
    mlCostPartialLoo S σ SigmaHat γ n =
      (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ (fun l ↦ S l n)).re /
          (1 + γ n * (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ
            (fun l ↦ S l n)).re) -
        (star (fun l ↦ S l n) ⬝ᵥ
            ((modelCovLoo S σ γ n)⁻¹ * SigmaHat * (modelCovLoo S σ γ n)⁻¹) *ᵥ
            (fun l ↦ S l n)).re /
          (1 + γ n * (star (fun l ↦ S l n) ⬝ᵥ (modelCovLoo S σ γ n)⁻¹ *ᵥ
            (fun l ↦ S l n)).re) ^ 2 := by
  rfl

private theorem vecMul_vecMulVec {ι : Type*} [Fintype ι] (v a b : ι → ℂ) :
    v ᵥ* Matrix.vecMulVec a b = (v ⬝ᵥ a) • b := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Equality between the `n`-th coordinate of `mlCostGrad` and `mlCostPartialLoo`. -/
theorem mlCostGrad_apply_eq_mlCostPartialLoo {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (SigmaHat : Matrix ιL ιL ℂ)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ k, 0 ≤ γ k) (n : ιN) :
    mlCostGrad S σ SigmaHat γ n = mlCostPartialLoo S σ SigmaHat γ n := by
  let s : ιL → ℂ := fun l ↦ S l n
  let Sigma : Matrix ιL ιL ℂ := modelCov S σ γ
  let SigmaN : Matrix ιL ιL ℂ := modelCovLoo S σ γ n
  let q : ℂ := star s ⬝ᵥ SigmaN⁻¹ *ᵥ s
  let d : ℝ := 1 + γ n * q.re
  obtain ⟨hd_pos, hq_im⟩ := modelCov_rankOne_denom_pos S hσ hγ n
  change 0 < d at hd_pos
  change q.im = 0 at hq_im
  have hq_real : q = (q.re : ℂ) := Complex.ext rfl (by simp [hq_im])
  have hd_eq : 1 + (γ n : ℂ) * q = (d : ℂ) := by
    rw [hq_real]
    push_cast [d]
    rfl
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hcoeff : 1 - (γ n : ℂ) / (d : ℂ) * q = (d : ℂ)⁻¹ := by
    have h1 : 1 - (γ n : ℂ) / (d : ℂ) * q = (1 + (γ n : ℂ) * q - (γ n : ℂ) * q) / (d : ℂ) := by
      rw [hd_eq]
      field_simp [hd_ne]
    rw [h1, add_sub_cancel_right, one_div]
  have hmulVec : Sigma⁻¹ *ᵥ s = (d : ℂ)⁻¹ • (SigmaN⁻¹ *ᵥ s) := by
    calc Sigma⁻¹ *ᵥ s
        = (SigmaN⁻¹ - ((γ n : ℂ) / (1 + (γ n : ℂ) * q)) •
            Matrix.vecMulVec (SigmaN⁻¹ *ᵥ s) (star s ᵥ* SigmaN⁻¹)) *ᵥ s := by
          rw [modelCov_inv_rankOne S hσ hγ n]
      _ = SigmaN⁻¹ *ᵥ s -
            ((γ n : ℂ) / (d : ℂ)) •
              (Matrix.vecMulVec (SigmaN⁻¹ *ᵥ s) (star s ᵥ* SigmaN⁻¹) *ᵥ s) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hd_eq]
      _ = SigmaN⁻¹ *ᵥ s - ((γ n : ℂ) / (d : ℂ)) • (q • (SigmaN⁻¹ *ᵥ s)) := by
          rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← Matrix.dotProduct_mulVec]
      _ = (1 - (γ n : ℂ) / (d : ℂ) * q) • (SigmaN⁻¹ *ᵥ s) := by
          rw [smul_smul]
          symm
          rw [sub_smul, one_smul]
      _ = (d : ℂ)⁻¹ • (SigmaN⁻¹ *ᵥ s) := by rw [hcoeff]
  have hvecMul : star s ᵥ* Sigma⁻¹ = (d : ℂ)⁻¹ • (star s ᵥ* SigmaN⁻¹) := by
    calc star s ᵥ* Sigma⁻¹
        = star s ᵥ* (SigmaN⁻¹ - ((γ n : ℂ) / (1 + (γ n : ℂ) * q)) •
            Matrix.vecMulVec (SigmaN⁻¹ *ᵥ s) (star s ᵥ* SigmaN⁻¹)) := by
          rw [modelCov_inv_rankOne S hσ hγ n]
      _ = star s ᵥ* SigmaN⁻¹ -
            ((γ n : ℂ) / (d : ℂ)) •
              (star s ᵥ* Matrix.vecMulVec (SigmaN⁻¹ *ᵥ s) (star s ᵥ* SigmaN⁻¹)) := by
          rw [Matrix.vecMul_sub, Matrix.vecMul_smul, hd_eq]
      _ = star s ᵥ* SigmaN⁻¹ - ((γ n : ℂ) / (d : ℂ)) • (q • (star s ᵥ* SigmaN⁻¹)) := by
          rw [vecMul_vecMulVec]
      _ = (1 - (γ n : ℂ) / (d : ℂ) * q) • (star s ᵥ* SigmaN⁻¹) := by
          rw [smul_smul]
          symm
          rw [sub_smul, one_smul]
      _ = (d : ℂ)⁻¹ • (star s ᵥ* SigmaN⁻¹) := by rw [hcoeff]
  have hterm1 : (star s ⬝ᵥ Sigma⁻¹ *ᵥ s).re = q.re / d := by
    rw [hmulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      div_eq_inv_mul]
  have hterm2 : (star s ⬝ᵥ (Sigma⁻¹ * SigmaHat * Sigma⁻¹) *ᵥ s).re =
      (star s ⬝ᵥ (SigmaN⁻¹ * SigmaHat * SigmaN⁻¹) *ᵥ s).re / d ^ 2 := by
    have hquad1 : star s ⬝ᵥ (Sigma⁻¹ * SigmaHat * Sigma⁻¹) *ᵥ s =
        (star s ᵥ* Sigma⁻¹) ⬝ᵥ (SigmaHat *ᵥ (Sigma⁻¹ *ᵥ s)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
    have hquad2 : star s ⬝ᵥ (SigmaN⁻¹ * SigmaHat * SigmaN⁻¹) *ᵥ s =
        (star s ᵥ* SigmaN⁻¹) ⬝ᵥ (SigmaHat *ᵥ (SigmaN⁻¹ *ᵥ s)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
    rw [hquad1, hvecMul, hmulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hquad2, ← sq, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, inv_pow, div_eq_inv_mul]
  rw [mlCostGrad_apply, mlCostPartialLoo_def]
  change (star s ⬝ᵥ Sigma⁻¹ *ᵥ s).re - (star s ⬝ᵥ (Sigma⁻¹ * SigmaHat * Sigma⁻¹) *ᵥ s).re =
    q.re / d - (star s ⬝ᵥ (SigmaN⁻¹ * SigmaHat * SigmaN⁻¹) *ᵥ s).re / d ^ 2
  rw [hterm1, hterm2]

private theorem re_trace_mul_vecMulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (s : ι → ℂ) :
    (M * Matrix.vecMulVec s (star s)).trace.re = (star s ⬝ᵥ M *ᵥ s).re := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

section MatrixCalculusOperator

open scoped Matrix.Norms.Operator

private noncomputable def traceMulReLM {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (SigmaHat : Matrix ιL ιL ℂ) : Matrix ιL ιL ℂ →ₗ[ℝ] ℝ where
  toFun M := (M * SigmaHat).trace.re
  map_add' M N := by simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' r M := by simp [Matrix.trace_smul]

private noncomputable def traceMulReCLM {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (SigmaHat : Matrix ιL ιL ℂ) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Matrix ιL ιL ℂ) (F := ℝ)
    (traceMulReLM SigmaHat) ((Fintype.card ιL : ℝ) * ‖SigmaHat‖) fun M ↦ by
    change ‖(M * SigmaHat).trace.re‖ ≤ _
    calc ‖(M * SigmaHat).trace.re‖ ≤ ‖(M * SigmaHat).trace‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : ιL, (M * SigmaHat) i i‖ := rfl
      _ ≤ ∑ i : ιL, ‖(M * SigmaHat) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ιL, ‖M * SigmaHat‖ :=
          Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm (M * SigmaHat) i i
      _ = (Fintype.card ιL : ℝ) * ‖M * SigmaHat‖ := by simp
      _ ≤ (Fintype.card ιL : ℝ) * (‖M‖ * ‖SigmaHat‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le M SigmaHat) (Nat.cast_nonneg _)
      _ = ((Fintype.card ιL : ℝ) * ‖SigmaHat‖) * ‖M‖ := by ring

@[simp]
private theorem traceMulReCLM_apply {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (SigmaHat M : Matrix ιL ιL ℂ) :
    traceMulReCLM SigmaHat M = (M * SigmaHat).trace.re := by
  rfl

/-- Coordinate derivative of `mlCost` along a single entry `γ n` at `γ ≥ 0`. -/
theorem hasDerivAt_mlCost_coord {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (SigmaHat : Matrix ιL ιL ℂ)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ k, 0 ≤ γ k) (n : ιN) :
    HasDerivAt
      (fun t : ℝ ↦ mlCost S σ SigmaHat (WithLp.toLp 2 (Function.update γ n t)))
      (mlCostPartialLoo S σ SigmaHat γ n) (γ n) := by
  let s : ιL → ℂ := fun l ↦ S l n
  let H : Matrix ιL ιL ℂ := Matrix.vecMulVec s (star s)
  let Sigma₀ : Matrix ιL ιL ℂ := modelCov S σ γ
  have hSigma₀ : Sigma₀.PosDef := modelCov_posDef S hσ hγ
  have hshift : HasDerivAt (fun t : ℝ ↦ t - γ n) 1 (γ n) := by
    simpa using (hasDerivAt_id (γ n)).sub_const (γ n)
  have hd_log := (Matrix.hasDerivAt_log_det_re_add_smul hSigma₀ H).comp_of_eq
    (γ n) hshift (sub_self (γ n)).symm
  have hd_inv := ((traceMulReCLM SigmaHat).hasFDerivAt.comp_hasDerivAt 0
    (Matrix.hasDerivAt_inv_add_smul hSigma₀ H)).comp_of_eq (γ n) hshift (sub_self (γ n)).symm
  have hd_sum := hd_log.add hd_inv
  have hfun :
      (fun t : ℝ ↦ mlCost S σ SigmaHat (WithLp.toLp 2 (Function.update γ n t))) =
        ((fun t : ℝ ↦ Real.log (Sigma₀ + (t : ℂ) • H).det.re) ∘ fun t : ℝ ↦ t - γ n) +
          ((⇑(traceMulReCLM SigmaHat) ∘ fun t : ℝ ↦ (Sigma₀ + (t : ℂ) • H)⁻¹) ∘
            fun t : ℝ ↦ t - γ n) := by
    funext t
    simp only [Pi.add_apply, Function.comp_apply, traceMulReCLM_apply]
    rw [mlCost_def, modelCov_rankOne_step]
  have hderiv :
      (Sigma₀⁻¹ * H).trace.re * 1 + (traceMulReCLM SigmaHat) (-Sigma₀⁻¹ * H * Sigma₀⁻¹) * 1 =
        mlCostPartialLoo S σ SigmaHat γ n := by
    have htr1 : (Sigma₀⁻¹ * H).trace.re = (star s ⬝ᵥ Sigma₀⁻¹ *ᵥ s).re :=
      re_trace_mul_vecMulVec Sigma₀⁻¹ s
    have htr2 : ((-Sigma₀⁻¹ * H * Sigma₀⁻¹) * SigmaHat).trace.re =
        -(star s ⬝ᵥ (Sigma₀⁻¹ * SigmaHat * Sigma₀⁻¹) *ᵥ s).re := by
      have hcyc : ((-Sigma₀⁻¹ * H * Sigma₀⁻¹) * SigmaHat).trace =
          -((Sigma₀⁻¹ * SigmaHat * Sigma₀⁻¹) * H).trace := by
        rw [neg_mul, neg_mul, neg_mul, Matrix.trace_neg, Matrix.mul_assoc Sigma₀⁻¹ H Sigma₀⁻¹,
          Matrix.mul_assoc Sigma₀⁻¹ (H * Sigma₀⁻¹) SigmaHat,
          Matrix.trace_mul_comm Sigma₀⁻¹ (H * Sigma₀⁻¹ * SigmaHat),
          Matrix.mul_assoc H Sigma₀⁻¹ SigmaHat, Matrix.mul_assoc,
          Matrix.trace_mul_comm H (Sigma₀⁻¹ * SigmaHat * Sigma₀⁻¹)]
      rw [hcyc, Complex.neg_re, re_trace_mul_vecMulVec]
    rw [traceMulReCLM_apply, mul_one, mul_one, htr1, htr2, ← sub_eq_add_neg, ← mlCostGrad_apply,
      mlCostGrad_apply_eq_mlCostPartialLoo S hσ SigmaHat hγ n]
  rw [hfun, ← hderiv]
  exact hd_sum

private noncomputable def modelCovLM {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) :
    EuclideanSpace ℝ ιN →ₗ[ℝ] Matrix ιL ιL ℂ where
  toFun v := S * Matrix.diagonal (fun n ↦ (v n : ℂ)) * Sᴴ
  map_add' u v := by
    simp only [PiLp.add_apply, Complex.ofReal_add]
    have hd : Matrix.diagonal (fun n ↦ (u n : ℂ) + (v n : ℂ)) =
        Matrix.diagonal (fun n ↦ (u n : ℂ)) + Matrix.diagonal (fun n ↦ (v n : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul]
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
    have hd : Matrix.diagonal (fun n ↦ (r : ℂ) * (v n : ℂ)) =
        (r : ℂ) • Matrix.diagonal (fun n ↦ (v n : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp [Complex.real_smul]

private noncomputable def modelCovLin {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := EuclideanSpace ℝ ιN) (F := Matrix ιL ιL ℂ)
    (modelCovLM S)
    (∑ n : ιN, ‖Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖) fun v ↦ by
      have hsum := diag_mul_conjTranspose_eq_sum S (fun n ↦ v n)
      change ‖S * Matrix.diagonal (fun n ↦ (v n : ℂ)) * Sᴴ‖ ≤ _
      calc ‖S * Matrix.diagonal (fun n ↦ (v n : ℂ)) * Sᴴ‖
          = ‖∑ n : ιN, (v n : ℂ) •
              Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖ := by rw [hsum]
        _ ≤ ∑ n : ιN, ‖(v n : ℂ) •
              Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖ := norm_sum_le _ _
        _ = ∑ n : ιN, |v n| *
              ‖Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ n : ιN, ‖v‖ *
              ‖Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖ := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v n
        _ = (∑ n : ιN, ‖Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))‖) * ‖v‖ := by
            rw [← Finset.mul_sum, mul_comm]

private theorem modelCovLin_apply_eq_sum {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) (v : EuclideanSpace ℝ ιN) :
    modelCovLin S v =
      ∑ n : ιN, (v n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) :=
  diag_mul_conjTranspose_eq_sum S v

/-- Full Fréchet gradient of `mlCost S σ SigmaHat` at any nonnegative `γ`. -/
theorem hasGradientAt_mlCost {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (SigmaHat : Matrix ιL ιL ℂ)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    HasGradientAt (mlCost S σ SigmaHat) (mlCostGrad S σ SigmaHat γ) γ := by
  let Sigma : Matrix ιL ιL ℂ := modelCov S σ γ
  have hSigma : Sigma.PosDef := modelCov_posDef S hσ hγ
  have hSigma_det_ne : Sigma.det ≠ 0 := fun h ↦
    hSigma.det_re_pos.ne' (by rw [h, Complex.zero_re])
  have hcov : HasFDerivAt (modelCov S σ) (modelCovLin S) γ := by
    have hfun : modelCov S σ =
        fun x ↦ modelCovLin S x + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ) := by
      funext x
      rw [modelCov_def]
      rfl
    rw [hfun]
    exact (modelCovLin S).hasFDerivAt.add_const _
  have hd_det := (Complex.reCLM.hasFDerivAt.comp Sigma
    ((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hSigma_det_ne)).restrictScalars ℝ)).comp
      γ hcov
  have hd_log := hd_det.log hSigma.det_re_pos.ne'
  obtain ⟨u, hu⟩ := hSigma.isUnit
  have hu_inv : (↑u⁻¹ : Matrix ιL ιL ℂ) = Sigma⁻¹ := by
    rw [← Ring.inverse_unit u, hu, ← Matrix.nonsing_inv_eq_ringInverse]
  have hd_inv_pt := (traceMulReCLM SigmaHat).hasFDerivAt.comp (u : Matrix ιL ιL ℂ)
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd_inv_pt
  have hd_inv_raw := HasFDerivAt.comp γ hd_inv_pt hcov
  have hinv_fun :
      ((⇑(traceMulReCLM SigmaHat) ∘ Ring.inverse) ∘ modelCov S σ) =
        fun x ↦ ((modelCov S σ x)⁻¹ * SigmaHat).trace.re := by
    funext x
    simp [traceMulReCLM_apply, Matrix.nonsing_inv_eq_ringInverse]
  rw [hinv_fun] at hd_inv_raw
  have hd_total := hd_log.add hd_inv_raw
  have hml : mlCost S σ SigmaHat =
      (fun x ↦ Real.log (modelCov S σ x).det.re) +
        (fun x ↦ ((modelCov S σ x)⁻¹ * SigmaHat).trace.re) := by
    funext x
    exact mlCost_def S σ SigmaHat x
  rw [hml, hasGradientAt_iff_hasFDerivAt]
  refine hd_total.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hSigmam_im : Sigma.det.im = 0 := by
    rw [hSigma.isHermitian.det_eq_prod_eigenvalues]
    simp [← Complex.ofReal_prod]
  have hSigma_det_real : Sigma.det = (Sigma.det.re : ℂ) := Complex.ext rfl (by simp [hSigmam_im])
  have hD1 : ((modelCov S σ γ).det.re⁻¹ *
      (Sigma.det * (Sigma⁻¹ * modelCovLin S v).trace).re) =
      (Sigma⁻¹ * modelCovLin S v).trace.re := by
    change Sigma.det.re⁻¹ * (Sigma.det * (Sigma⁻¹ * modelCovLin S v).trace).re = _
    have hD1_re : (Sigma.det * (Sigma⁻¹ * modelCovLin S v).trace).re =
        Sigma.det.re * (Sigma⁻¹ * modelCovLin S v).trace.re := by
      conv_lhs => rw [hSigma_det_real, Complex.re_ofReal_mul]
    rw [hD1_re, ← mul_assoc, inv_mul_cancel₀ hSigma.det_re_pos.ne', one_mul]
  have hD2 : (-(Sigma⁻¹ * modelCovLin S v * Sigma⁻¹) * SigmaHat).trace.re =
      -(Sigma⁻¹ * SigmaHat * Sigma⁻¹ * modelCovLin S v).trace.re := by
    have hcyc : (-(Sigma⁻¹ * modelCovLin S v * Sigma⁻¹) * SigmaHat).trace =
        -((Sigma⁻¹ * SigmaHat * Sigma⁻¹) * modelCovLin S v).trace := by
      rw [neg_mul, Matrix.trace_neg,
        Matrix.mul_assoc Sigma⁻¹ (modelCovLin S v) Sigma⁻¹,
        Matrix.mul_assoc Sigma⁻¹ (modelCovLin S v * Sigma⁻¹) SigmaHat,
        Matrix.trace_mul_comm Sigma⁻¹ (modelCovLin S v * Sigma⁻¹ * SigmaHat),
        Matrix.mul_assoc (modelCovLin S v) Sigma⁻¹ SigmaHat, Matrix.mul_assoc,
        Matrix.trace_mul_comm (modelCovLin S v) (Sigma⁻¹ * SigmaHat * Sigma⁻¹)]
    rw [hcyc, Complex.neg_re]
  have hsum_eval : (Sigma⁻¹ * modelCovLin S v).trace.re -
      (Sigma⁻¹ * SigmaHat * Sigma⁻¹ * modelCovLin S v).trace.re =
      ∑ n : ιN, mlCostGrad S σ SigmaHat γ n * v n := by
    rw [modelCovLin_apply_eq_sum, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_trace_mul_vecMulVec,
      re_trace_mul_vecMulVec, mlCostGrad_apply]
    ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_eq_mul,
    Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mulLeftRight_apply, traceMulReCLM_apply, hu_inv]
  change (modelCov S σ γ).det.re⁻¹ * (Sigma.det * (Sigma⁻¹ * modelCovLin S v).trace).re +
      (-(Sigma⁻¹ * modelCovLin S v * Sigma⁻¹) * SigmaHat).trace.re = _
  rw [hD1, hD2, ← sub_eq_add_neg, hsum_eval, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

end MatrixCalculusOperator

end GradientAndPartials

section LipschitzAndStepSize

section LipschitzProof

open scoped Matrix.Norms.L2Operator

private theorem minEigenvalue_ofReal_smul_one {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    [Nonempty ιL] (c : ℝ) :
    have hc : ((c : ℂ) • (1 : Matrix ιL ιL ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    hc.minEigenvalue = c := by
  intro hc
  obtain ⟨i, hi⟩ := hc.isLeast_range_eigenvalues_minEigenvalue.1
  have hv := hc.mulVec_eigenvectorBasis i
  have hmul : ((c : ℂ) • (1 : Matrix ιL ιL ℂ)) *ᵥ (hc.eigenvectorBasis i).ofLp =
      (c : ℂ) • (hc.eigenvectorBasis i).ofLp := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hne : (hc.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hc.eigenvectorBasis.norm_eq_one i
    rw [show hc.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul' : (c : ℂ) • (hc.eigenvectorBasis i).ofLp =
      (hc.eigenvalues i : ℂ) • (hc.eigenvectorBasis i).ofLp := by
    rw [← hmul]
    simpa [RCLike.real_smul_eq_coe_smul] using hv
  have hce : (c : ℂ) = (hc.eigenvalues i : ℂ) := smul_left_injective ℂ hne hmul'
  rw [← hi]
  exact_mod_cast hce.symm

private theorem modelCov_inv_l2_opNorm_le {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] [Nonempty ιL]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    ‖(modelCov S σ γ)⁻¹‖ ≤ (σ ^ 2)⁻¹ := by
  let G : Matrix ιL ιL ℂ := S * Matrix.diagonal (fun n ↦ (γ n : ℂ)) * Sᴴ
  let B : Matrix ιL ιL ℂ := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)
  have hD : (Matrix.diagonal (fun n ↦ (γ n : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun n ↦ RCLike.ofReal_nonneg.mpr (hγ n)
  have hG_psd : G.PosSemidef := hD.mul_mul_conjTranspose_same S
  have hG : G.IsHermitian := hG_psd.isHermitian
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hG_nonneg : 0 ≤ hG.minEigenvalue :=
    hG.posSemidef_iff_minEigenvalue_nonneg.mp hG_psd
  have hB_eig : hB.minEigenvalue = σ ^ 2 := minEigenvalue_ofReal_smul_one (σ ^ 2)
  have hpd : (modelCov S σ γ).PosDef := modelCov_posDef S hσ hγ
  have hadd : G + B = modelCov S σ γ := (modelCov_def S σ γ).symm
  have hmin : σ ^ 2 ≤ hpd.isHermitian.minEigenvalue := by
    have hle := hG.le_minEigenvalue_add hB
    rw [hB_eig, (hG.add hB).minEigenvalue_congr hadd hpd.isHermitian] at hle
    linarith
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
  exact inv_anti₀ (sq_pos_of_ne_zero hσ) hmin

private theorem norm_star_dotProduct_mulVec_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (M : Matrix ιL ιL ℂ) (s : ιL → ℂ) :
    ‖star s ⬝ᵥ M *ᵥ s‖ ≤ ‖M‖ * ∑ l : ιL, ‖s l‖ ^ 2 := by
  let v : EuclideanSpace ℂ ιL := WithLp.toLp 2 s
  have hinner : star s ⬝ᵥ M *ᵥ s = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) M v⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp only [v, Matrix.toEuclideanCLM_toLp, PiLp.toLp_apply, RCLike.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm]
    rfl
  have hnorm_sq : ‖v‖ ^ 2 = ∑ l : ιL, ‖s l‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  calc ‖star s ⬝ᵥ M *ᵥ s‖
      = ‖⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) M v⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ := norm_inner_le_norm v _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM (n := ιL) (𝕜 := ℂ) M]
        exact mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm v)
          (norm_nonneg v)
    _ = ‖M‖ * ∑ l : ιL, ‖s l‖ ^ 2 := by rw [← hnorm_sq]; ring

private theorem l2_norm_le_sum_abs {ιN : Type*} [Fintype ιN] (z : EuclideanSpace ℝ ιN) :
    ‖z‖ ≤ ∑ n : ιN, |z n| := by
  have hsq : ∑ n : ιN, |z n| ^ 2 ≤ (∑ n : ιN, |z n|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun m _ ↦ abs_nonneg (z m))
      (Finset.mem_univ n)) (abs_nonneg (z n))
  have hnorm_sq : ‖z‖ ^ 2 = ∑ n : ιN, |z n| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [← hnorm_sq] at hsq
  exact (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun n _ ↦ abs_nonneg (z n))).mp hsq

/-- Lipschitz continuity of `mlCostGrad S σ SigmaHat` on the nonnegative orthant when `σ ≠ 0`. -/
theorem mlCostGrad_lipschitzOn_nonneg {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (SigmaHat : Matrix ιL ιL ℂ) :
    ∃ L_f : ℝ≥0,
      LipschitzOnWith L_f (mlCostGrad S σ SigmaHat) {γ : EuclideanSpace ℝ ιN | ∀ n, 0 ≤ γ n} := by
  by_cases hL : IsEmpty ιL
  · refine ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun γ₁ _ γ₂ _ ↦ ?_⟩
    have hzero : mlCostGrad S σ SigmaHat γ₁ = mlCostGrad S σ SigmaHat γ₂ := by
      ext n
      simp [mlCostGrad_apply, dotProduct]
    simp [hzero]
  have : Nonempty ιL := not_isEmpty_iff.mp hL
  let H : ιN → Matrix ιL ιL ℂ := fun n ↦
    Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))
  let KS : ℝ := ∑ n : ιN, ‖H n‖
  let C : ℝ := (σ ^ 2)⁻¹
  let Ssq : ℝ := ∑ n : ιN, ∑ l : ιL, ‖S l n‖ ^ 2
  let M : ℝ := (C ^ 2 * KS + 2 * C ^ 3 * ‖SigmaHat‖ * KS) * Ssq
  have hC_nonneg : 0 ≤ C := inv_nonneg.mpr (sq_nonneg σ)
  have hKS_nonneg : 0 ≤ KS := Finset.sum_nonneg fun n _ ↦ norm_nonneg (H n)
  have hSsq_nonneg : 0 ≤ Ssq :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hM_nonneg : 0 ≤ M := mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg C) hKS_nonneg)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC_nonneg 3))
      (norm_nonneg SigmaHat)) hKS_nonneg)) hSsq_nonneg
  refine ⟨⟨M, hM_nonneg⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_⟩
  let Sigma₁ := modelCov S σ γ₁
  let Sigma₂ := modelCov S σ γ₂
  have hSigma₁_inv : ‖Sigma₁⁻¹‖ ≤ C := modelCov_inv_l2_opNorm_le S hσ hγ₁
  have hSigma₂_inv : ‖Sigma₂⁻¹‖ ≤ C := modelCov_inv_l2_opNorm_le S hσ hγ₂
  have hdiff_cov : ‖Sigma₂ - Sigma₁‖ ≤ KS * ‖γ₁ - γ₂‖ := by
    have hsub : Sigma₂ - Sigma₁ = ∑ n : ιN, ((γ₂ n - γ₁ n : ℝ) : ℂ) • H n := by
      simp only [Sigma₂, Sigma₁, modelCov_def, diag_mul_conjTranspose_eq_sum]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_sub, sub_smul]
    calc ‖Sigma₂ - Sigma₁‖
        = ‖∑ n : ιN, ((γ₂ n - γ₁ n : ℝ) : ℂ) • H n‖ := by rw [hsub]
      _ ≤ ∑ n : ιN, ‖((γ₂ n - γ₁ n : ℝ) : ℂ) • H n‖ := norm_sum_le _ _
      _ = ∑ n : ιN, |γ₁ n - γ₂ n| * ‖H n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ∑ n : ιN, ‖γ₁ - γ₂‖ * ‖H n‖ := by
          refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ₁ - γ₂) n
      _ = KS * ‖γ₁ - γ₂‖ := by rw [← Finset.mul_sum, mul_comm]
  have hdiff_inv : ‖Sigma₁⁻¹ - Sigma₂⁻¹‖ ≤ C ^ 2 * KS * ‖γ₁ - γ₂‖ := by
    have hle := Matrix.l2_opNorm_inv_sub_inv_le (modelCov_posDef S hσ hγ₂).isUnit
      (modelCov_posDef S hσ hγ₁).isUnit
    calc ‖Sigma₁⁻¹ - Sigma₂⁻¹‖
        ≤ ‖Sigma₁⁻¹‖ * ‖Sigma₂ - Sigma₁‖ * ‖Sigma₂⁻¹‖ := hle
      _ ≤ C * (KS * ‖γ₁ - γ₂‖) * C := by gcongr
      _ = C ^ 2 * KS * ‖γ₁ - γ₂‖ := by ring
  have hdiff_quad : ‖Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹‖ ≤
      2 * C ^ 3 * ‖SigmaHat‖ * KS * ‖γ₁ - γ₂‖ := by
    have htel : Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹ =
        (Sigma₁⁻¹ - Sigma₂⁻¹) * SigmaHat * Sigma₁⁻¹ +
          Sigma₂⁻¹ * SigmaHat * (Sigma₁⁻¹ - Sigma₂⁻¹) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    calc ‖Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹‖
        = ‖(Sigma₁⁻¹ - Sigma₂⁻¹) * SigmaHat * Sigma₁⁻¹ +
            Sigma₂⁻¹ * SigmaHat * (Sigma₁⁻¹ - Sigma₂⁻¹)‖ := by rw [htel]
      _ ≤ ‖(Sigma₁⁻¹ - Sigma₂⁻¹) * SigmaHat * Sigma₁⁻¹‖ +
            ‖Sigma₂⁻¹ * SigmaHat * (Sigma₁⁻¹ - Sigma₂⁻¹)‖ := norm_add_le _ _
      _ ≤ ‖Sigma₁⁻¹ - Sigma₂⁻¹‖ * ‖SigmaHat‖ * ‖Sigma₁⁻¹‖ +
            ‖Sigma₂⁻¹‖ * ‖SigmaHat‖ * ‖Sigma₁⁻¹ - Sigma₂⁻¹‖ := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
      _ ≤ (C ^ 2 * KS * ‖γ₁ - γ₂‖) * ‖SigmaHat‖ * C +
            C * ‖SigmaHat‖ * (C ^ 2 * KS * ‖γ₁ - γ₂‖) := by gcongr
      _ = 2 * C ^ 3 * ‖SigmaHat‖ * KS * ‖γ₁ - γ₂‖ := by ring
  have hcoord : ∀ n : ιN,
      |(mlCostGrad S σ SigmaHat γ₁ - mlCostGrad S σ SigmaHat γ₂) n| ≤
        (C ^ 2 * KS + 2 * C ^ 3 * ‖SigmaHat‖ * KS) * (∑ l : ιL, ‖S l n‖ ^ 2) * ‖γ₁ - γ₂‖ := by
    intro n
    let s : ιL → ℂ := fun l ↦ S l n
    have hsplit : (mlCostGrad S σ SigmaHat γ₁ - mlCostGrad S σ SigmaHat γ₂) n =
        (star s ⬝ᵥ (Sigma₁⁻¹ - Sigma₂⁻¹) *ᵥ s).re -
          (star s ⬝ᵥ (Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ -
            Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹) *ᵥ s).re := by
      simp only [PiLp.sub_apply, mlCostGrad_apply, Matrix.sub_mulVec, dotProduct_sub,
        Complex.sub_re]
      dsimp only [Sigma₁, Sigma₂, s]
      ring
    rw [hsplit]
    have h1 : |(star s ⬝ᵥ (Sigma₁⁻¹ - Sigma₂⁻¹) *ᵥ s).re| ≤
        ‖Sigma₁⁻¹ - Sigma₂⁻¹‖ * ∑ l : ιL, ‖S l n‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le (Sigma₁⁻¹ - Sigma₂⁻¹) s)
    have h2 : |(star s ⬝ᵥ (Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ -
          Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹) *ᵥ s).re| ≤
        ‖Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹‖ *
          ∑ l : ιL, ‖S l n‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans
        (norm_star_dotProduct_mulVec_le
          (Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹) s)
    calc |(star s ⬝ᵥ (Sigma₁⁻¹ - Sigma₂⁻¹) *ᵥ s).re -
            (star s ⬝ᵥ (Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ -
              Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹) *ᵥ s).re|
        ≤ |(star s ⬝ᵥ (Sigma₁⁻¹ - Sigma₂⁻¹) *ᵥ s).re| +
            |(star s ⬝ᵥ (Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ -
              Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹) *ᵥ s).re| := abs_sub _ _
      _ ≤ ‖Sigma₁⁻¹ - Sigma₂⁻¹‖ * (∑ l : ιL, ‖S l n‖ ^ 2) +
            ‖Sigma₁⁻¹ * SigmaHat * Sigma₁⁻¹ - Sigma₂⁻¹ * SigmaHat * Sigma₂⁻¹‖ *
              (∑ l : ιL, ‖S l n‖ ^ 2) := add_le_add h1 h2
      _ ≤ (C ^ 2 * KS * ‖γ₁ - γ₂‖) * (∑ l : ιL, ‖S l n‖ ^ 2) +
            (2 * C ^ 3 * ‖SigmaHat‖ * KS * ‖γ₁ - γ₂‖) * (∑ l : ιL, ‖S l n‖ ^ 2) := by
          gcongr
      _ = (C ^ 2 * KS + 2 * C ^ 3 * ‖SigmaHat‖ * KS) * (∑ l : ιL, ‖S l n‖ ^ 2) *
            ‖γ₁ - γ₂‖ := by ring
  calc dist (mlCostGrad S σ SigmaHat γ₁) (mlCostGrad S σ SigmaHat γ₂)
      = ‖mlCostGrad S σ SigmaHat γ₁ - mlCostGrad S σ SigmaHat γ₂‖ := dist_eq_norm _ _
    _ ≤ ∑ n : ιN, |(mlCostGrad S σ SigmaHat γ₁ - mlCostGrad S σ SigmaHat γ₂) n| :=
        l2_norm_le_sum_abs _
    _ ≤ ∑ n : ιN,
          (C ^ 2 * KS + 2 * C ^ 3 * ‖SigmaHat‖ * KS) * (∑ l : ιL, ‖S l n‖ ^ 2) * ‖γ₁ - γ₂‖ :=
        Finset.sum_le_sum fun n _ ↦ hcoord n
    _ = M * dist γ₁ γ₂ := by rw [← Finset.sum_mul, ← Finset.mul_sum, dist_eq_norm]

end LipschitzProof

/-- Adaptive Barzilai-Borwein-type step size $\eta_b^t$ with safeguarding parameter $\epsilon$. -/
noncomputable def adaptiveStepSize {ιN : Type*} [Fintype ιN]
    (gPrev gCurr gradPrev gradCurr : EuclideanSpace ℝ ιN) (ε : ℝ) : ℝ :=
  ‖gCurr - gPrev‖ ^ 2 /
    (|⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2)

theorem adaptiveStepSize_def {ιN : Type*} [Fintype ιN]
    (gPrev gCurr gradPrev gradCurr : EuclideanSpace ℝ ιN) (ε : ℝ) :
    adaptiveStepSize gPrev gCurr gradPrev gradCurr ε =
      ‖gCurr - gPrev‖ ^ 2 /
        (|⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2) := by rfl

theorem adaptiveStepSize_nonneg {ιN : Type*} [Fintype ιN]
    (gPrev gCurr gradPrev gradCurr : EuclideanSpace ℝ ιN) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ adaptiveStepSize gPrev gCurr gradPrev gradCurr ε := by
  rw [adaptiveStepSize_def]
  exact div_nonneg (sq_nonneg _)
    (add_nonneg (abs_nonneg _) (mul_nonneg hε (sq_nonneg _)))

theorem adaptiveStepSize_le_inv_eps {ιN : Type*} [Fintype ιN]
    (gPrev gCurr gradPrev gradCurr : EuclideanSpace ℝ ιN) {ε : ℝ} (hε : 0 < ε) :
    adaptiveStepSize gPrev gCurr gradPrev gradCurr ε ≤ ε⁻¹ := by
  rw [adaptiveStepSize_def]
  by_cases heq : gCurr = gPrev
  · rw [heq, sub_self, norm_zero, sq, mul_zero, zero_div]
    exact inv_nonneg.mpr hε.le
  · have hnorm_ne : ‖gCurr - gPrev‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
    have hpos : 0 < ‖gCurr - gPrev‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq))
    have hden_pos : 0 < ε * ‖gCurr - gPrev‖ ^ 2 := mul_pos hε hpos
    have hden_le : ε * ‖gCurr - gPrev‖ ^ 2 ≤
        |⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2 :=
      le_add_of_nonneg_left (abs_nonneg _)
    calc ‖gCurr - gPrev‖ ^ 2 /
          (|⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2)
        ≤ ‖gCurr - gPrev‖ ^ 2 / (ε * ‖gCurr - gPrev‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      _ = ε⁻¹ := by field_simp [hnorm_ne]

/-- Sharp lower bound `(L_f + ε)⁻¹ ≤ adaptiveStepSize` under Lipschitz gradient differences
(, , `Final.tex:235, 640`). -/
theorem inv_add_le_adaptiveStepSize {ιN : Type*} [Fintype ιN]
    {gPrev gCurr gradPrev gradCurr : EuclideanSpace ℝ ιN} (hne : gCurr ≠ gPrev)
    {L_f ε : ℝ} (hL : 0 ≤ L_f) (hε : 0 < ε)
    (hlip : ‖gradCurr - gradPrev‖ ≤ L_f * ‖gCurr - gPrev‖) :
    (L_f + ε)⁻¹ ≤ adaptiveStepSize gPrev gCurr gradPrev gradCurr ε := by
  rw [adaptiveStepSize_def]
  have hnorm_pos : 0 < ‖gCurr - gPrev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_ne : ‖gCurr - gPrev‖ ≠ 0 := hnorm_pos.ne'
  have hsq_pos : 0 < ‖gCurr - gPrev‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hden_pos : 0 < |⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos hε hsq_pos)
  have hcs : |⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| ≤ L_f * ‖gCurr - gPrev‖ ^ 2 := by
    calc |⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ|
        ≤ ‖gCurr - gPrev‖ * ‖gradCurr - gradPrev‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gCurr - gPrev‖ * (L_f * ‖gCurr - gPrev‖) :=
          mul_le_mul_of_nonneg_left hlip hnorm_pos.le
      _ = L_f * ‖gCurr - gPrev‖ ^ 2 := by ring
  have hden_le : |⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2 ≤
      (L_f + ε) * ‖gCurr - gPrev‖ ^ 2 := by linarith
  calc (L_f + ε)⁻¹
      = ‖gCurr - gPrev‖ ^ 2 / ((L_f + ε) * ‖gCurr - gPrev‖ ^ 2) := by
          field_simp [hnorm_ne, (add_pos_of_nonneg_of_pos hL hε).ne']
    _ ≤ ‖gCurr - gPrev‖ ^ 2 /
          (|⟪gCurr - gPrev, gradCurr - gradPrev⟫_ℝ| + ε * ‖gCurr - gPrev‖ ^ 2) :=
          div_le_div_of_nonneg_left hsq_pos.le hden_pos hden_le

/-- Discrepancy witness for the unregularized Barzilai-Borwein step size: whenever consecutive
gradients coincide (`gradCurr = gradPrev`) and `gCurr ≠ gPrev`, the unregularized denominator
vanishes while `adaptiveStepSize` equals `ε⁻¹`, growing without bound as `ε → 0⁺`. -/
theorem seo_unbounded_at_const_grad {ιN : Type*} [Fintype ιN]
    {gPrev gCurr grad : EuclideanSpace ℝ ιN} (hne : gCurr ≠ gPrev) :
    0 < ‖gCurr - gPrev‖ ^ 2 ∧
      ⟪gCurr - gPrev, grad - grad⟫_ℝ = 0 ∧
      (∀ ε : ℝ, 0 < ε → adaptiveStepSize gPrev gCurr grad grad ε = ε⁻¹) ∧
      (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ B < adaptiveStepSize gPrev gCurr grad grad ε) := by
  have hnorm_ne : ‖gCurr - gPrev‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hpos : 0 < ‖gCurr - gPrev‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hinner : ⟪gCurr - gPrev, grad - grad⟫_ℝ = 0 := by rw [sub_self, inner_zero_right]
  have hval : ∀ ε : ℝ, 0 < ε → adaptiveStepSize gPrev gCurr grad grad ε = ε⁻¹ := fun ε hε ↦ by
    rw [adaptiveStepSize_def, hinner, abs_zero, zero_add]
    field_simp [hnorm_ne, hε.ne']
  refine ⟨hpos, hinner, hval, fun B ↦ ?_⟩
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨1, one_pos, by rw [hval 1 one_pos]; linarith⟩
  · refine ⟨(2 * B)⁻¹, inv_pos.mpr (by linarith), ?_⟩
    rw [hval _ (inv_pos.mpr (by linarith)), inv_inv]
    linarith

/-- Non-degenerate `1 × 1` witness refuting the literal equality `-P(Y|γ) = f(γ)` written in
the paper's local ML cost display. -/
theorem eqr_neg_likelihood_ne_mlCost :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := 1
    let γ : EuclideanSpace ℝ (Fin 1) := 0;
    -gaussianLikelihood S 1 Y γ ≠ mlCost S 1 (sampleCov Y) γ := by
  intro S Y γ
  have hcov : modelCov S 1 γ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    simp [S, γ, modelCov_def]
  have hsample : sampleCov Y = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Y]
  have hml : mlCost S 1 (sampleCov Y) γ = 1 := by
    rw [mlCost_def, hcov, hsample, Matrix.det_one, inv_one, Matrix.mul_one, Matrix.trace_one]
    simp
  have hlik_pos : 0 < gaussianLikelihood S 1 Y γ := by
    rw [gaussianLikelihood_def, hcov]
    simp only [Fintype.card_fin, pow_one, Matrix.det_one, Complex.one_re, mul_one,
      inv_one, Matrix.one_mul]
    exact mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)
  linarith

end LipschitzAndStepSize

end Papers.arxiv_2011_10197

end
