module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2006_08037.GaussianProcess

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-!
# Matrix Inverse Derivatives and Augmented GP Posterior Gradients

This module formalizes the matrix inverse differentiation formulas and the gradients of the
one-step augmented Gaussian process (GP) posterior horizon mean $\mu_{n+1}(\mathbf{x}_q, T \mid
(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}), y_{\mathrm{next}})$ from Renganathan, Larson,
and Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, Sections 2–3 and Supplementary Material):

1. **Matrix inverse derivative (`hasFDerivAt_matrix_inv_entry`, `hasDerivAt_matrix_inv_entry`)**:
   Fréchet and scalar derivatives of entrywise matrix inversion $x \mapsto (A(x)^{-1})_{i, j}$ at
   any invertible matrix $A(x_0)$, yielding $-(A(x_0)^{-1} A'(x_0) A(x_0)^{-1})_{i, j}$.
2. **Augmented covariance objects (`augCrossCovVec`, `augNoisyCovMatrix`)**:
   Augmented cross-covariance vector $\mathbf{k}_{n+1}$ and noisy covariance matrix
   $\mathbf{K}_{n+1}$ under `Fin.snoc` point augmentation.
3. **Repaired matrix-inverse posterior mean gradient
   (`hasFDerivAt_augmentedHorizonMean_matrix`, `hasDerivAt_augmentedHorizonMean_matrix`)**:
   Exact derivative of $\mathbf{k}_{n+1}(x)^\top \mathbf{K}_{n+1}(x)^{-1} \mathbf{y}_{n+1}$,
   correcting the missing $\mathbf{y}_{n+1}$ factor and reversed sign in Eq. (10) and
   Supplementary Eq. (23) of the source preprint.
4. **Schur-complement posterior mean gradients
   (`hasFDerivAt_augmentedHorizonMean_schur`, `hasDerivAt_augmentedHorizonMean_schur`,
   `hasFDerivAt_augmentedHorizonMean_prod`)**:
   Derivatives of $\mu_{n+1}(\mathbf{x}_q, T \mid (x, t_{\mathrm{next}}), y_{\mathrm{next}})$ in
   $x$ and jointly in $(x, y_{\mathrm{next}})$ via the rank-one Schur update.

## Main declarations

* `Papers.arxiv_2006_08037.hasFDerivAt_matrix_inv_entry`,
  `Papers.arxiv_2006_08037.hasDerivAt_matrix_inv_entry`.
* `Papers.arxiv_2006_08037.augCrossCovVec`, `Papers.arxiv_2006_08037.augNoisyCovMatrix`.
* `Papers.arxiv_2006_08037.hasFDerivAt_augmentedHorizonMean_matrix`,
  `Papers.arxiv_2006_08037.hasDerivAt_augmentedHorizonMean_matrix`.
* `Papers.arxiv_2006_08037.hasFDerivAt_augmentedHorizonMean_schur`,
  `Papers.arxiv_2006_08037.hasDerivAt_augmentedHorizonMean_schur`,
  `Papers.arxiv_2006_08037.hasFDerivAt_augmentedHorizonMean_prod`.

## Source correspondence

* Section 2 (`neurips_2020.tex`, `\label{e:2LEY-grad}`) and Supplementary Material
  (`\label{e:2LEY-grad}`): matrix-inverse derivative of $g^*(\mathbf{x}_{j+1}, T)$ via the
  matrix inverse differentiation identity.

## Formalization notes

* In `neurips_2020.tex` (Section 2, Eq. 10, `\label{e:2LEY-grad}`, and Supplementary Material,
  Eq. 23), the expansion of $\nabla g^*(\mathbf{x}_{j+1}, T)$ omits the observation vector factor
  $\mathbf{y}_{j+1}$ (resp. $\mathbf{y}_{n+1}$) on both terms and writes $+$ instead of $-$ on
  the matrix-inverse derivative term; `hasFDerivAt_augmentedHorizonMean_matrix` and
  `hasDerivAt_augmentedHorizonMean_matrix` prove the corrected formula.
-/

public section

namespace Papers.arxiv_2006_08037

open Set
open scoped Matrix Topology

/-! ### Matrix inverse derivative -/

section MatrixInverseDerivative

private lemma tendsto_finset_sum_real {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → E → ℝ} {g : E → E} {l : Filter E}
    (hf : ∀ i ∈ s, f i =o[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_matrix_det {E m : Type*}
    [TopologicalSpace E] [Fintype m] [DecidableEq m]
    {A : E → Matrix m m ℝ} {x₀ : E}
    (hA : ∀ i j, ContinuousAt (fun x ↦ A x i j) x₀) :
    ContinuousAt (fun x ↦ (A x).det) x₀ := by
  simp_rw [Matrix.det_apply, ContinuousAt]
  exact tendsto_finset_sum_real Finset.univ fun σ _ ↦
    (tendsto_finset_prod_real Finset.univ fun i _ ↦ hA (σ i) i).const_smul _

private lemma continuousAt_matrix_inv_entry {E m : Type*}
    [TopologicalSpace E] [Fintype m] [DecidableEq m]
    {A : E → Matrix m m ℝ} {x₀ : E}
    (hdet : (A x₀).det ≠ 0)
    (hA : ∀ i j, ContinuousAt (fun x ↦ A x i j) x₀) (i j : m) :
    ContinuousAt (fun x ↦ (A x)⁻¹ i j) x₀ := by
  have hdet_cont : ContinuousAt (fun x ↦ (A x).det) x₀ := continuousAt_matrix_det hA
  have hadj_cont : ContinuousAt (fun x ↦ (A x).adjugate i j) x₀ := by
    simp only [Matrix.adjugate_apply]
    refine continuousAt_matrix_det fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact continuousAt_const
    · simp only [Matrix.updateRow_ne hr]
      exact hA r s
  have hinv_eq : (fun x ↦ (A x)⁻¹ i j) = fun x ↦ (A x).det⁻¹ * (A x).adjugate i j := by
    ext x
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_cont.inv₀ hdet).mul hadj_cont

private lemma matrix_inv_sub_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M M₀ : Matrix m m ℝ} (hM : IsUnit M.det) (hM₀ : IsUnit M₀.det) :
    M⁻¹ - M₀⁻¹ = -(M⁻¹ * (M - M₀) * M₀⁻¹) := by
  calc
    M⁻¹ - M₀⁻¹ = M⁻¹ * (M₀ * M₀⁻¹) - (M⁻¹ * M) * M₀⁻¹ := by
      rw [Matrix.mul_nonsing_inv M₀ hM₀, Matrix.mul_one, Matrix.nonsing_inv_mul M hM,
        Matrix.one_mul]
    _ = -(M⁻¹ * (M - M₀) * M₀⁻¹) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel

/-- Fréchet derivative of each matrix entry $x \mapsto (A(x)^{-1})_{i, j}$ at an invertible
matrix $A(x_0)$:
$$D_x \bigl(A(x)^{-1}\bigr)_{i, j}\big|_{x = x_0} =
-\sum_{r, s} (A(x_0)^{-1})_{i, r} (A(x_0)^{-1})_{s, j}\, D_x A_{r, s}\big|_{x = x_0}.$$ -/
theorem hasFDerivAt_matrix_inv_entry {E m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [DecidableEq m]
    {A : E → Matrix m m ℝ} {A' : m → m → E →L[ℝ] ℝ} {x₀ : E}
    (hA_inv : IsUnit (A x₀).det)
    (hA_deriv : ∀ i j, HasFDerivAt (fun x ↦ A x i j) (A' i j) x₀)
    (i j : m) :
    HasFDerivAt (fun x ↦ (A x)⁻¹ i j)
      (-∑ r : m, ∑ s : m, ((A x₀)⁻¹ i r * (A x₀)⁻¹ s j) • A' r s) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hA_cont : ∀ r s, ContinuousAt (fun x ↦ A x r s) x₀ :=
    fun r s ↦ (hA_deriv r s).continuousAt
  have hdet_cont : ContinuousAt (fun x ↦ (A x).det) x₀ := continuousAt_matrix_det hA_cont
  have hinv_cont : ∀ r s, ContinuousAt (fun x ↦ (A x)⁻¹ r s) x₀ :=
    fun r s ↦ continuousAt_matrix_inv_entry hA_inv.ne_zero hA_cont r s
  have hshift : ContinuousAt (fun h : E ↦ x₀ + h) 0 :=
    continuousAt_const.add continuousAt_id
  have hunit_ev : ∀ᶠ h in 𝓝 (0 : E), IsUnit (A (x₀ + h)).det := by
    have h0 : ContinuousAt (fun h : E ↦ (A (x₀ + h)).det) 0 :=
      hdet_cont.comp_of_eq hshift (add_zero x₀)
    exact (h0.eventually_ne (by simpa only [add_zero] using hA_inv.ne_zero)).mono
      fun _ hh ↦ hh.isUnit
  have hdiff_ev : (fun h : E ↦ (A (x₀ + h))⁻¹ i j - (A x₀)⁻¹ i j -
      (-∑ r : m, ∑ s : m, ((A x₀)⁻¹ i r * (A x₀)⁻¹ s j) • A' r s) h) =ᶠ[𝓝 0]
      fun h : E ↦
        (-∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r *
          (A (x₀ + h) r s - A x₀ r s - A' r s h) * (A x₀)⁻¹ s j) -
        ∑ r : m, ∑ s : m, ((A (x₀ + h))⁻¹ i r - (A x₀)⁻¹ i r) *
          A' r s h * (A x₀)⁻¹ s j := by
    filter_upwards [hunit_ev] with h hh
    have hmat := congrArg (fun M : Matrix m m ℝ ↦ M i j) (matrix_inv_sub_eq hh hA_inv)
    simp_rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul,
      ← Finset.sum_neg_distrib] at hmat
    rw [Finset.sum_comm] at hmat
    simp only [sum_apply, neg_apply, smul_apply, smul_eq_mul]
    have h1 : (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r *
        (A (x₀ + h) r s - A x₀ r s - A' r s h) * (A x₀)⁻¹ s j) =
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A (x₀ + h) r s * (A x₀)⁻¹ s j) -
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A x₀ r s * (A x₀)⁻¹ s j) -
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A' r s h * (A x₀)⁻¹ s j) := by
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h2 : (∑ r : m, ∑ s : m, -((A (x₀ + h))⁻¹ i r *
        (A (x₀ + h) r s - A x₀ r s) * (A x₀)⁻¹ s j)) =
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A x₀ r s * (A x₀)⁻¹ s j) -
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A (x₀ + h) r s * (A x₀)⁻¹ s j) := by
      simp only [mul_sub, sub_mul, neg_sub, Finset.sum_sub_distrib]
    have h3 : (∑ r : m, ∑ s : m, ((A (x₀ + h))⁻¹ i r - (A x₀)⁻¹ i r) *
        A' r s h * (A x₀)⁻¹ s j) =
        (∑ r : m, ∑ s : m, (A (x₀ + h))⁻¹ i r * A' r s h * (A x₀)⁻¹ s j) -
        (∑ r : m, ∑ s : m, (A x₀)⁻¹ i r * A' r s h * (A x₀)⁻¹ s j) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have h4 : (∑ r : m, ∑ s : m, (A x₀)⁻¹ i r * (A x₀)⁻¹ s j * A' r s h) =
        ∑ r : m, ∑ s : m, (A x₀)⁻¹ i r * A' r s h * (A x₀)⁻¹ s j :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmat, h1, h2, h3, h4]
    ring
  rw [Asymptotics.isLittleO_congr hdiff_ev Filter.EventuallyEq.rfl]
  refine Asymptotics.IsLittleO.sub ?_ ?_
  · rw [← Asymptotics.isLittleO_neg_left]
    simp_rw [neg_neg]
    refine isLittleO_finset_sum Finset.univ fun r _ ↦
      isLittleO_finset_sum Finset.univ fun s _ ↦ ?_
    have h1 : (fun h : E ↦ (A (x₀ + h))⁻¹ i r) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      have h0 : ContinuousAt (fun h : E ↦ (A (x₀ + h))⁻¹ i r) 0 :=
        (hinv_cont i r).comp_of_eq hshift (add_zero x₀)
      exact (h0.norm.isBigO_one ℝ).of_norm_left
    have h2 : (fun h : E ↦ A (x₀ + h) r s - A x₀ r s - A' r s h) =o[𝓝 0] (fun h ↦ ‖h‖) :=
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hA_deriv r s)).norm_right
    have h3 : (fun _ : E ↦ (A x₀)⁻¹ s j) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_const _ one_ne_zero _
    have hprod := (h1.mul_isLittleO h2).mul_isBigO h3
    simp only [mul_one, one_mul] at hprod
    exact hprod.of_norm_right
  · refine isLittleO_finset_sum Finset.univ fun r _ ↦
      isLittleO_finset_sum Finset.univ fun s _ ↦ ?_
    have h1 : (fun h : E ↦ (A (x₀ + h))⁻¹ i r - (A x₀)⁻¹ i r) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      have h0 : ContinuousAt (fun h : E ↦ (A (x₀ + h))⁻¹ i r) 0 :=
        (hinv_cont i r).comp_of_eq hshift (add_zero x₀)
      rw [Asymptotics.isLittleO_one_iff]
      simpa [ContinuousAt] using h0.sub_const ((A x₀)⁻¹ i r)
    have h2 : (fun h : E ↦ A' r s h) =O[𝓝 0] (fun h ↦ ‖h‖) :=
      ((A' r s).isBigO_id (𝓝 0)).norm_right
    have h3 : (fun _ : E ↦ (A x₀)⁻¹ s j) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_const _ one_ne_zero _
    have hprod := (h1.mul_isBigO h2).mul_isBigO h3
    simp only [one_mul, mul_one] at hprod
    exact hprod.of_norm_right

/-- Scalar derivative of each matrix entry $x \mapsto (A(x)^{-1})_{i, j}$ at an invertible matrix
$A(x_0)$:
$$\frac{\mathrm{d}}{\mathrm{d}x} \bigl(A(x)^{-1}\bigr)_{i, j}\Big|_{x = x_0} =
-\bigl(A(x_0)^{-1} A'(x_0) A(x_0)^{-1}\bigr)_{i, j}.$$ -/
theorem hasDerivAt_matrix_inv_entry {m : Type*} [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix m m ℝ} {A' : Matrix m m ℝ} {x₀ : ℝ}
    (hA_inv : IsUnit (A x₀).det)
    (hA_deriv : ∀ i j, HasDerivAt (fun x ↦ A x i j) (A' i j) x₀)
    (i j : m) :
    HasDerivAt (fun x ↦ (A x)⁻¹ i j) (-((A x₀)⁻¹ * A' * (A x₀)⁻¹) i j) x₀ := by
  have hfderiv := hasFDerivAt_matrix_inv_entry hA_inv
    (fun r s ↦ (hA_deriv r s).hasFDerivAt) i j
  refine hfderiv.hasDerivAt.congr_deriv ?_
  simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

end MatrixInverseDerivative

/-! ### Augmented GP covariance objects and posterior mean gradients -/

section AugmentedGPGradients

/-- Augmented cross-covariance vector
$\mathbf{k}_{n+1}(\mathbf{x}_q, T) = \mathbf{k}_{n+1}((\mathbf{x}_q, T))$ on
`Fin.snoc pts (xNext, tNext)`. -/
@[expose] def augCrossCovVec {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (xNext : X) (tNext : T) (xq : X) (T_hor : T) :
    Fin (n + 1) → ℝ :=
  crossCovVec k (Fin.snoc pts (xNext, tNext)) xq T_hor

/-- Unfolding equation for `Papers.arxiv_2006_08037.augCrossCovVec`. -/
lemma augCrossCovVec_def {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (xNext : X) (tNext : T) (xq : X) (T_hor : T) :
    augCrossCovVec k pts xNext tNext xq T_hor =
      crossCovVec k (Fin.snoc pts (xNext, tNext)) xq T_hor := rfl

/-- Entrywise evaluation of `Papers.arxiv_2006_08037.augCrossCovVec`. -/
@[simp, grind =]
lemma augCrossCovVec_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ) {n : ℕ}
    (pts : Fin n → X × T) (xNext : X) (tNext : T) (xq : X) (T_hor : T)
    (i : Fin (n + 1)) :
    augCrossCovVec k pts xNext tNext xq T_hor i =
      k (xq, T_hor) ((Fin.snoc pts (xNext, tNext) : Fin (n + 1) → X × T) i) := rfl

/-- Augmented noisy covariance matrix
$\mathbf{K}_{n+1}(\mathbf{x}_{\mathrm{next}}) = \mathbf{K}_{n+1}$ on
`Fin.snoc pts (xNext, tNext)`. -/
@[expose] def augNoisyCovMatrix {X T : Type*} (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ)
    {n : ℕ} (pts : Fin n → X × T) (xNext : X) (tNext : T) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  noisyCovMatrix k noiseVar (Fin.snoc pts (xNext, tNext))

/-- Unfolding equation for `Papers.arxiv_2006_08037.augNoisyCovMatrix`. -/
lemma augNoisyCovMatrix_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (xNext : X) (tNext : T) :
    augNoisyCovMatrix k noiseVar pts xNext tNext =
      noisyCovMatrix k noiseVar (Fin.snoc pts (xNext, tNext)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2006_08037.augNoisyCovMatrix`. -/
@[simp, grind =]
lemma augNoisyCovMatrix_apply {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (xNext : X) (tNext : T)
    (i j : Fin (n + 1)) :
    augNoisyCovMatrix k noiseVar pts xNext tNext i j =
      k ((Fin.snoc pts (xNext, tNext) : Fin (n + 1) → X × T) i)
          ((Fin.snoc pts (xNext, tNext) : Fin (n + 1) → X × T) j) +
        noiseVar * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := rfl

private lemma sum_four_rearrange {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) (hM : M.IsSymm) (u v : m → ℝ) (B : m → m → ℝ) :
    (∑ i : m, ∑ j : m, u i * v j * ∑ r : m, ∑ s : m, M i r * M s j * B r s) =
      ∑ r : m, ∑ s : m, (M *ᵥ u) r * (M *ᵥ v) s * B r s := by
  let F : (m × m) → (m × m) → ℝ :=
    fun p q ↦ u p.1 * v p.2 * (M p.1 q.1 * M q.2 p.2 * B q.1 q.2)
  have hlhs : (∑ i : m, ∑ j : m, u i * v j * ∑ r : m, ∑ s : m, M i r * M s j * B r s) =
      ∑ p : m × m, ∑ q : m × m, F p q := by
    have h0 : ∀ i j : m, (u i * v j * ∑ r : m, ∑ s : m, M i r * M s j * B r s) =
        ∑ q : m × m, F (i, j) q := fun i j ↦ by
      simp_rw [Finset.mul_sum]
      exact (Fintype.sum_prod_type (fun q : m × m ↦ F (i, j) q)).symm
    simp_rw [h0]
    exact (Fintype.sum_prod_type (fun p : m × m ↦ ∑ q : m × m, F p q)).symm
  have hrhs : (∑ r : m, ∑ s : m, (M *ᵥ u) r * (M *ᵥ v) s * B r s) =
      ∑ q : m × m, ∑ p : m × m, F p q := by
    have h0 : ∀ r s : m, ((M *ᵥ u) r * (M *ᵥ v) s * B r s) =
        ∑ p : m × m, F p (r, s) := fun r s ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Fintype.sum_prod_type (fun p : m × m ↦
        M r p.1 * u p.1 * (M s p.2 * v p.2) * B r s)).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [F]
      rw [hM.apply p.1 r]
      ring
    simp_rw [h0]
    exact (Fintype.sum_prod_type (fun q : m × m ↦ ∑ p : m × m, F p q)).symm
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma dotProduct_mulVec_mulVec_eq_sum {m : Type*} [Fintype m]
    {M B : Matrix m m ℝ} (hM : M.IsSymm) (u v : m → ℝ) :
    dotProduct u (M *ᵥ (B *ᵥ (M *ᵥ v))) =
      ∑ r : m, ∑ s : m, (M *ᵥ u) r * (M *ᵥ v) s * B r s := by
  rw [← sum_four_rearrange M hM u v B]
  have h1 : ∀ x : m, (∑ r : m, M x r * ∑ s : m, B r s * ∑ y : m, M s y * v y) =
      ∑ y : m, v y * ∑ r : m, ∑ s : m, M x r * M s y * B r s := fun x ↦ by
    simp_rw [Finset.mul_sum]
    rw [(Fintype.sum_prod_type (fun p : m × m ↦
      ∑ y : m, M x p.1 * (B p.1 p.2 * (M p.2 y * v y)))).symm]
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Repaired matrix-inverse Fréchet derivative of the augmented horizon GP posterior mean
$x \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid (x, t_{\mathrm{next}}), y_{\mathrm{next}})$ at $x_0$:
$$D_x \bigl(\mathbf{k}_{n+1}(x)^\top \mathbf{K}_{n+1}(x)^{-1} \mathbf{y}_{n+1}\bigr)
\big|_{x = x_0} = \langle \dot{\mathbf{k}}_{n+1}, \mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}\rangle
- \langle \mathbf{k}_{n+1}, \mathbf{K}_{n+1}^{-1} \dot{\mathbf{K}}_{n+1}
\mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}\rangle.$$ -/
theorem hasFDerivAt_augmentedHorizonMean_matrix {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) {x₀ : E} (yNext : ℝ) (xq : E)
    (hK1 : (augNoisyCovMatrix k noiseVar pts x₀ tNext).PosDef)
    {kVec' : Fin (n + 1) → E →L[ℝ] ℝ}
    (hkVec : ∀ i, HasFDerivAt
      (fun x ↦ augCrossCovVec k pts x tNext xq T_hor i) (kVec' i) x₀)
    {KMat' : Fin (n + 1) → Fin (n + 1) → E →L[ℝ] ℝ}
    (hKMat : ∀ i j, HasFDerivAt
      (fun x ↦ augNoisyCovMatrix k noiseVar pts x tNext i j) (KMat' i j) x₀) :
    HasFDerivAt
      (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor)
      ((∑ i : Fin (n + 1),
          ((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ Fin.snoc obs yNext) i •
            kVec' i) -
        ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          (((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ
              augCrossCovVec k pts x₀ tNext xq T_hor) r *
            ((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ Fin.snoc obs yNext) s) •
            KMat' r s)
      x₀ := by
  set K₀ := augNoisyCovMatrix k noiseVar pts x₀ tNext
  set k₀ := augCrossCovVec k pts x₀ tNext xq T_hor
  set yVec : Fin (n + 1) → ℝ := Fin.snoc obs yNext
  have hK₀_inv : IsUnit K₀.det := hK1.det_pos.ne'.isUnit
  have hK₀_symm : K₀.IsSymm := isSymm_noisyCovMatrix hk noiseVar (Fin.snoc pts (x₀, tNext))
  have hinv_entry : ∀ i j : Fin (n + 1),
      HasFDerivAt (fun x ↦ (augNoisyCovMatrix k noiseVar pts x tNext)⁻¹ i j)
        (-∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          (K₀⁻¹ i r * K₀⁻¹ s j) • KMat' r s) x₀ :=
    fun i j ↦ hasFDerivAt_matrix_inv_entry hK₀_inv hKMat i j
  have hfun : (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor) =
      fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        augCrossCovVec k pts x tNext xq T_hor i *
          ((augNoisyCovMatrix k noiseVar pts x tNext)⁻¹ i j * yVec j) := by
    ext x
    rw [gpPosteriorMean_eq_dotProduct_inv_mulVec hk]
    simp only [dotProduct, Matrix.mulVec, augCrossCovVec_def, augNoisyCovMatrix_def, yVec,
      Finset.mul_sum]
  rw [hfun]
  have hterm : ∀ i j : Fin (n + 1),
      HasFDerivAt
        (fun x ↦ augCrossCovVec k pts x tNext xq T_hor i *
          ((augNoisyCovMatrix k noiseVar pts x tNext)⁻¹ i j * yVec j))
        ((K₀⁻¹ i j * yVec j) • kVec' i +
          (k₀ i * yVec j) • (-∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
            (K₀⁻¹ i r * K₀⁻¹ s j) • KMat' r s))
        x₀ := by
    intro i j
    have hmul := (hkVec i).mul ((hinv_entry i j).mul_const (yVec j))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, neg_apply, sum_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        augCrossCovVec k pts x tNext xq T_hor i *
          ((augNoisyCovMatrix k noiseVar pts x tNext)⁻¹ i j * yVec j))
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ((K₀⁻¹ i j * yVec j) • kVec' i +
          (k₀ i * yVec j) • (-∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
            (K₀⁻¹ i r * K₀⁻¹ s j) • KMat' r s)))
      x₀ := by
    convert HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦
      HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦ hterm i j using 1
    ext x
    simp
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    rfl
  · simp only [mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact sum_four_rearrange K₀⁻¹ hK₀_symm.inv k₀ yVec (fun r s ↦ KMat' r s v)

/-- Repaired scalar derivative of the augmented horizon GP posterior mean
$x \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid (x, t_{\mathrm{next}}), y_{\mathrm{next}})$ at $x_0$:
$$\frac{\mathrm{d}}{\mathrm{d}x}
\bigl(\mathbf{k}_{n+1}(x)^\top \mathbf{K}_{n+1}(x)^{-1} \mathbf{y}_{n+1}\bigr)
\Big|_{x = x_0} = \langle \dot{\mathbf{k}}_{n+1}, \mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}\rangle
- \langle \mathbf{k}_{n+1}, \mathbf{K}_{n+1}^{-1} \dot{\mathbf{K}}_{n+1}
\mathbf{K}_{n+1}^{-1} \mathbf{y}_{n+1}\rangle.$$ -/
theorem hasDerivAt_augmentedHorizonMean_matrix {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) {x₀ : ℝ} (yNext : ℝ) (xq : ℝ)
    (hK1 : (augNoisyCovMatrix k noiseVar pts x₀ tNext).PosDef)
    {kVec' : Fin (n + 1) → ℝ}
    (hkVec : ∀ i, HasDerivAt
      (fun x ↦ augCrossCovVec k pts x tNext xq T_hor i) (kVec' i) x₀)
    {KMat' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hKMat : ∀ i j, HasDerivAt
      (fun x ↦ augNoisyCovMatrix k noiseVar pts x tNext i j) (KMat' i j) x₀) :
    HasDerivAt
      (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor)
      (dotProduct kVec'
          ((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ Fin.snoc obs yNext) -
        dotProduct (augCrossCovVec k pts x₀ tNext xq T_hor)
          ((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ
            (KMat' *ᵥ
              ((augNoisyCovMatrix k noiseVar pts x₀ tNext)⁻¹ *ᵥ Fin.snoc obs yNext))))
      x₀ := by
  set K₀ := augNoisyCovMatrix k noiseVar pts x₀ tNext
  set k₀ := augCrossCovVec k pts x₀ tNext xq T_hor
  set yVec : Fin (n + 1) → ℝ := Fin.snoc obs yNext
  have hK₀_symm : K₀.IsSymm := isSymm_noisyCovMatrix hk noiseVar (Fin.snoc pts (x₀, tNext))
  have hfderiv := hasFDerivAt_augmentedHorizonMean_matrix hk noiseVar pts obs tNext T_hor
    yNext xq hK1 (fun i ↦ (hkVec i).hasFDerivAt) (fun i j ↦ (hKMat i j).hasFDerivAt)
  refine hfderiv.hasDerivAt.congr_deriv ?_
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  congr 1
  · simp [dotProduct, mul_comm, K₀, yVec]
  · have hquad := dotProduct_mulVec_mulVec_eq_sum hK₀_symm.inv k₀ yVec (B := KMat')
    simpa only [one_mul] using hquad.symm

private lemma hasFDerivAt_scalarDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) (hg₀ : g x₀ ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((g x₀)⁻¹ • f' - (f x₀ / g x₀ ^ 2) • g') x₀ := by
  have hdiv : (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ := by
    ext x
    exact div_eq_mul_inv (f x) (g x)
  rw [hdiv]
  have hinv := (hasDerivAt_inv hg₀).hasFDerivAt.comp x₀ hg
  refine (hf.mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- Schur-complement Fréchet derivative of the augmented horizon GP posterior mean
$x \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid (x, t_{\mathrm{next}}), y_{\mathrm{next}})$ at $x_0$,
derived from `gpPosteriorMean_snoc_eq`. -/
theorem hasFDerivAt_augmentedHorizonMean_schur {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {x₀ : E} (yNext : ℝ) (xq : E)
    (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {c' s2' μ' : E →L[ℝ] ℝ}
    (hc' : HasFDerivAt (fun x ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)) c' x₀)
    (hs2' : HasFDerivAt (fun x ↦ gpObsVar k noiseVar pts x tNext) s2' x₀)
    (hμ' : HasFDerivAt (fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext) μ' x₀) :
    HasFDerivAt
      (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor)
      (((yNext - gpPosteriorMean k noiseVar pts obs x₀ tNext) /
          gpObsVar k noiseVar pts x₀ tNext ^ 2) •
          (gpObsVar k noiseVar pts x₀ tNext • c' -
            gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) • s2') -
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) • μ')
      x₀ := by
  have hs_ev : ∀ᶠ x in 𝓝 x₀, 0 < gpObsVar k noiseVar pts x tNext :=
    hs2'.continuousAt.eventually (Ioi_mem_nhds hs₀)
  have heq : (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor) =ᶠ[𝓝 x₀]
      fun x ↦ gpPosteriorMean k noiseVar pts obs xq T_hor +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
          gpObsVar k noiseVar pts x tNext) *
          (yNext - gpPosteriorMean k noiseVar pts obs x tNext) := by
    filter_upwards [hs_ev] with x hx
    exact gpPosteriorMean_snoc_eq hk hK obs hx xq T_hor yNext
  have hdiv := hasFDerivAt_scalarDiv hc' hs2' hs₀.ne'
  have hdiff_y : HasFDerivAt
      (fun x ↦ yNext - gpPosteriorMean k noiseVar pts obs x tNext) (-μ') x₀ :=
    ((hasFDerivAt_const (E := E) yNext x₀).sub hμ').congr_fderiv
      (by ext v; simp)
  have hfull := (hasFDerivAt_const (gpPosteriorMean k noiseVar pts obs xq T_hor) x₀).add
    (hdiv.mul hdiff_y)
  refine (hfull.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v
  simp only [zero_add, add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  have hs_ne : gpObsVar k noiseVar pts x₀ tNext ≠ 0 := hs₀.ne'
  field_simp
  ring

/-- Schur-complement scalar derivative of the augmented horizon GP posterior mean
$x \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid (x, t_{\mathrm{next}}), y_{\mathrm{next}})$ at $x_0$. -/
theorem hasDerivAt_augmentedHorizonMean_schur {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {x₀ : ℝ} (yNext : ℝ) (xq : ℝ)
    (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {c' s2' μ' : ℝ}
    (hc' : HasDerivAt (fun x ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)) c' x₀)
    (hs2' : HasDerivAt (fun x ↦ gpObsVar k noiseVar pts x tNext) s2' x₀)
    (hμ' : HasDerivAt (fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext) μ' x₀) :
    HasDerivAt
      (fun x ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (x, tNext))
        (Fin.snoc obs yNext) xq T_hor)
      (((c' * gpObsVar k noiseVar pts x₀ tNext -
          gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) * s2') /
          gpObsVar k noiseVar pts x₀ tNext ^ 2) *
          (yNext - gpPosteriorMean k noiseVar pts obs x₀ tNext) -
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) * μ')
      x₀ := by
  have hfderiv := hasFDerivAt_augmentedHorizonMean_schur hk noiseVar pts hK obs tNext T_hor
    yNext xq hs₀ hc'.hasFDerivAt hs2'.hasFDerivAt hμ'.hasFDerivAt
  refine hfderiv.hasDerivAt.congr_deriv ?_
  simp only [sub_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Joint Fréchet derivative of the augmented horizon GP posterior mean
$(x_{\mathrm{next}}, y_{\mathrm{next}}) \mapsto \mu_{n+1}(\mathbf{x}_q, T \mid
(x_{\mathrm{next}}, t_{\mathrm{next}}), y_{\mathrm{next}})$ at $(x_0, y_0)$. -/
theorem hasFDerivAt_augmentedHorizonMean_prod {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {x₀ : E} {y₀ : ℝ} (xq : E)
    (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {c' s2' μ' : E →L[ℝ] ℝ}
    (hc' : HasFDerivAt (fun x ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)) c' x₀)
    (hs2' : HasFDerivAt (fun x ↦ gpObsVar k noiseVar pts x tNext) s2' x₀)
    (hμ' : HasFDerivAt (fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext) μ' x₀) :
    HasFDerivAt
      (fun p : E × ℝ ↦ gpPosteriorMean k noiseVar (Fin.snoc pts (p.1, tNext))
        (Fin.snoc obs p.2) xq T_hor)
      ((((y₀ - gpPosteriorMean k noiseVar pts obs x₀ tNext) /
            gpObsVar k noiseVar pts x₀ tNext ^ 2) •
            (gpObsVar k noiseVar pts x₀ tNext • c' -
              gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) • s2') -
          (gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) /
            gpObsVar k noiseVar pts x₀ tNext) • μ').comp
          (ContinuousLinearMap.fst ℝ E ℝ) +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) • ContinuousLinearMap.snd ℝ E ℝ)
      (x₀, y₀) := by
  have hs_ev : ∀ᶠ p : E × ℝ in 𝓝 (x₀, y₀), 0 < gpObsVar k noiseVar pts p.1 tNext :=
    (hs2'.continuousAt.comp (continuousAt_fst (p := (x₀, y₀)))).eventually (Ioi_mem_nhds hs₀)
  have heq : (fun p : E × ℝ ↦
      gpPosteriorMean k noiseVar (Fin.snoc pts (p.1, tNext))
        (Fin.snoc obs p.2) xq T_hor) =ᶠ[𝓝 (x₀, y₀)]
      fun p : E × ℝ ↦ gpPosteriorMean k noiseVar pts obs xq T_hor +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (p.1, tNext) /
          gpObsVar k noiseVar pts p.1 tNext) *
          (p.2 - gpPosteriorMean k noiseVar pts obs p.1 tNext) := by
    filter_upwards [hs_ev] with p hp
    exact gpPosteriorMean_snoc_eq hk hK obs hp xq T_hor p.2
  have hc_prod := hc'.comp (x₀, y₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ))
  have hs2_prod := hs2'.comp (x₀, y₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ))
  have hμ_prod := hμ'.comp (x₀, y₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ))
  have hdiv := hasFDerivAt_scalarDiv hc_prod hs2_prod hs₀.ne'
  have hdiff_y : HasFDerivAt
      (fun p : E × ℝ ↦ p.2 - gpPosteriorMean k noiseVar pts obs p.1 tNext)
      (ContinuousLinearMap.snd ℝ E ℝ - μ'.comp (ContinuousLinearMap.fst ℝ E ℝ))
      (x₀, y₀) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ)).sub hμ_prod
  have hfull := (hasFDerivAt_const (gpPosteriorMean k noiseVar pts obs xq T_hor) (x₀, y₀)).add
    (hdiv.mul hdiff_y)
  refine (hfull.congr_of_eventuallyEq heq).congr_fderiv ?_
  have hs_ne : gpObsVar k noiseVar pts x₀ tNext ≠ 0 := hs₀.ne'
  ext v
  · simp only [zero_add, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [zero_add, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, map_zero, smul_eq_mul]
    ring

end AugmentedGPGradients

end Papers.arxiv_2006_08037
