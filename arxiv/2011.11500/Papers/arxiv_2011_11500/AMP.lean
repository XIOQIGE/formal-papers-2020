module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planted $k$-Densest Sub-Hypergraph: AMP Thresholds, Iterative Equations, and Cavity Messages

This module formalizes the Approximate Message Passing (AMP) threshold functions, iterative AMP
equations, and cavity belief-propagation message identities of Luca Corinzia, Paolo Penna,
Wojciech Szpankowski, and Joachim M. Buhmann, *Statistical and computational thresholds for the
planted $k$-densest sub-hypergraph problem* (`arXiv:2011.11500v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2011_11500.gibbsPartitionZ`, `Papers.arxiv_2011_11500.gibbsPosteriorWeight`,
  `Papers.arxiv_2011_11500.ampThresholdMulti`,
  `Papers.arxiv_2011_11500.bernoulliFactorThreshold`,
  `Papers.arxiv_2011_11500.bernoulliGibbs_expectation_eq`,
  `Papers.arxiv_2011_11500.multivarThresholdAtLambda`,
  `Papers.arxiv_2011_11500.existsUnique_lambda_sum_multivarThreshold_eq`,
  `Papers.arxiv_2011_11500.ampThresholdNormalized`: Gibbs posterior distribution, multidimensional
  AMP threshold, Bernoulli factorized expectation identity, and unique Lagrange-multiplier
  normalization.
* `Papers.arxiv_2011_11500.ampRescaledTensor`, `Papers.arxiv_2011_11500.IsLessOneAMP`,
  `Papers.arxiv_2011_11500.IsVanishingAMP`, `Papers.arxiv_2011_11500.ampStep`,
  `Papers.arxiv_2011_11500.bpMessageX`, `Papers.arxiv_2011_11500.bpMessageA`,
  `Papers.arxiv_2011_11500.ampFullMessageX`, `Papers.arxiv_2011_11500.ampFullMessageA`:
  AMP iteration, rescaled tensor assumptions, cavity BP messages, and exact leave-one-factor
  message difference identities.

## Source correspondence

* `sections/amp.tex`:
  * Lines 15--22, Eq. (11): `gibbsPartitionZ`,
    `gibbsPosteriorWeight`, `ampThresholdMulti`, `sum_ampThresholdMulti_eq`.
  * Eq. (12): `vecMul`, `tensorPowTwo`, `diagJacobianX`, `ampOnsagerB`,
    `ampStep`.
  * Line 38: `bernoulliFactorThreshold`, `bernoulliGibbs_expectation_eq`.
  * Eq. (13): `multivarThresholdAtLambda`,
    `existsUnique_lambda_sum_multivarThreshold_eq`, `ampThresholdNormalizedShift`,
    `ampThresholdNormalized`, `sum_ampThresholdNormalized_eq`.
* `appendix/appendix_amp.tex`:
  * Assumption 1, Assumption 2: `ampRescaledTensor`, `IsLessOneAMP`,
    `IsVanishingAMP`.
  * Lines 19--22, Eq. (34), Eq. (35),
    Eq. (36), Eq. (37): `bpMessageX`, `bpMessageA`,
    `ampFullMessageX`, `ampFullMessageA`, `ampFullMessageX_sub_bpMessageX`,
    `ampFullMessageA_sub_bpMessageA`, `abs_ampFullMessageA_sub_bpMessageA_le`.

## Source notation notes

* `sections/amp.tex:16` places `/ 2` outside `\exp(...)` instead of on the quadratic term
  `-((y \circ y) \cdot a) / 2`, and lines 38 and 43 omit a closing parenthesis in `\exp(...)`.
* `sections/amp.tex:28` writes `\langle b^{(t)}, \hat{x}^{(t-1)} \rangle` for the coordinatewise
  Onsager subtraction `b^{(t)} \circ \hat{x}^{(t-1)}` (matching the cavity expansion in
  `appendix_amp.tex:58` once the dropped `\hat{x}_i^{(t-1)}` factor is restored), and line 31
  evaluates `J_x f` at `(a^{(t)}, \hat{x}^{(t)})` rather than `(a^{(t)}, x^{(t)})` (contrasting
  with line 32 and `appendix_amp.tex:49`).
* `appendix/appendix_amp.tex:28,37` use residual `h` for `d`, and lines 49--52 omit `^` on
  `\hat{x}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter Set
open scoped Topology Papers.arxiv_2011_11500

/-! ### 1. AMP Threshold Functions and Gibbs Distribution (`sections/amp.tex:15-46`) -/

/-- Unnormalized Gibbs partition function $Z(\mathbf{a}, \mathbf{x})$ over $\mathcal{C}_{p,k}$
(`sections/amp.tex:16`, after cancelling the constant uniform prior factor $\binom{p}{k}^{-1}$ and
moving `/ 2` inside the quadratic term to match line 38 and line 43). -/
def gibbsPartitionZ {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) : ℝ :=
  ∑ y : Solution p k, Real.exp (∑ i : Fin p, x i * solutionIndicator y i -
    (∑ i : Fin p, solutionIndicator y i * solutionIndicator y i * a i) / 2)

theorem gibbsPartitionZ_def {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) :
    gibbsPartitionZ k a x = ∑ y : Solution p k, Real.exp (∑ i : Fin p, x i * solutionIndicator y i
      - (∑ i : Fin p, solutionIndicator y i * solutionIndicator y i * a i) / 2) := by
  rfl

/-- Positivity of `gibbsPartitionZ k a x` whenever `k ≤ p` (so $\mathcal{C}_{p,k}$ is nonempty). -/
theorem gibbsPartitionZ_pos {p k : ℕ} (hkp : k ≤ p) (a x : Fin p → ℝ) :
    0 < gibbsPartitionZ k a x := by
  rw [gibbsPartitionZ_def]
  have : Nonempty (Solution p k) := nonempty_solution_of_le hkp
  exact Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs posterior weight $g(\mathbf{y} \mid \mathbf{a}, \mathbf{x})$ on `Solution p k`
(`sections/amp.tex:16`). -/
def gibbsPosteriorWeight {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (y : Solution p k) : ℝ :=
  Real.exp (∑ i : Fin p, x i * solutionIndicator y i -
    (∑ i : Fin p, solutionIndicator y i * solutionIndicator y i * a i) / 2) /
    gibbsPartitionZ k a x

theorem gibbsPosteriorWeight_def {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) :
    gibbsPosteriorWeight k a x = fun y ↦ Real.exp (∑ i : Fin p, x i * solutionIndicator y i -
      (∑ i : Fin p, solutionIndicator y i * solutionIndicator y i * a i) / 2) /
      gibbsPartitionZ k a x := by
  rfl

@[simp, grind =]
theorem gibbsPosteriorWeight_apply {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (y : Solution p k) :
    gibbsPosteriorWeight k a x y = Real.exp (∑ i : Fin p, x i * solutionIndicator y i -
      (∑ i : Fin p, solutionIndicator y i * solutionIndicator y i * a i) / 2) /
      gibbsPartitionZ k a x := by
  rfl

/-- Every Gibbs posterior weight is nonnegative. -/
theorem gibbsPosteriorWeight_nonneg {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (y : Solution p k) :
    0 ≤ gibbsPosteriorWeight k a x y := by
  rw [gibbsPosteriorWeight_apply]
  by_cases h : k ≤ p
  · exact div_nonneg (Real.exp_pos _).le (gibbsPartitionZ_pos h a x).le
  · have h_empty : IsEmpty (Solution p k) :=
      ⟨fun y ↦ h (by simpa [Solution.card_nodes] using Finset.card_le_univ y.nodes)⟩
    exact False.elim (h_empty.false y)

/-- Gibbs posterior weights sum to `1` over `Solution p k` whenever `k ≤ p`. -/
theorem sum_gibbsPosteriorWeight_eq_one {p k : ℕ} (hkp : k ≤ p) (a x : Fin p → ℝ) :
    (∑ y : Solution p k, gibbsPosteriorWeight k a x y) = 1 := by
  simp_rw [gibbsPosteriorWeight_apply, ← Finset.sum_div, ← gibbsPartitionZ_def]
  exact div_self (gibbsPartitionZ_pos hkp a x).ne'

/-- Multidimensional AMP threshold function $f(\mathbf{a}, \mathbf{x}) =
\mathbb{E}_{g(\cdot \mid \mathbf{a}, \mathbf{x})}[\mathbf{y}]$
(Eq. (11)). -/
def ampThresholdMulti {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) : ℝ :=
  ∑ y : Solution p k, gibbsPosteriorWeight k a x y * solutionIndicator y i

theorem ampThresholdMulti_def {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) :
    ampThresholdMulti k a x = fun i ↦
      ∑ y : Solution p k, gibbsPosteriorWeight k a x y * solutionIndicator y i := by
  rfl

@[simp, grind =]
theorem ampThresholdMulti_apply {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) :
    ampThresholdMulti k a x i =
      ∑ y : Solution p k, gibbsPosteriorWeight k a x y * solutionIndicator y i := by
  rfl

/-- Every coordinate of `ampThresholdMulti` is nonnegative. -/
theorem ampThresholdMulti_nonneg {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) :
    0 ≤ ampThresholdMulti k a x i := by
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg (gibbsPosteriorWeight_nonneg k a x y) ?_
  by_cases hi : i ∈ y.nodes <;> simp [solutionIndicator_apply, hi]

/-- Every coordinate of `ampThresholdMulti` is at most `1`. -/
theorem ampThresholdMulti_le_one {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) :
    ampThresholdMulti k a x i ≤ 1 := by
  by_cases hkp : k ≤ p
  · calc ampThresholdMulti k a x i
        ≤ ∑ y : Solution p k, gibbsPosteriorWeight k a x y * 1 := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
            (gibbsPosteriorWeight_nonneg k a x y)
          by_cases hi : i ∈ y.nodes <;> simp [solutionIndicator_apply, hi]
      _ = 1 := by simpa using sum_gibbsPosteriorWeight_eq_one hkp a x
  · have h_empty : IsEmpty (Solution p k) :=
      ⟨fun y ↦ hkp (by simpa [Solution.card_nodes] using Finset.card_le_univ y.nodes)⟩
    simp [ampThresholdMulti_apply, Finset.univ_eq_empty]

/-- Exact sum conservation $\sum_{i=1}^p f(\mathbf{a}, \mathbf{x})_i = k$ whenever `k ≤ p`
(Eq. (11)). -/
theorem sum_ampThresholdMulti_eq {p k : ℕ} (hkp : k ≤ p) (a x : Fin p → ℝ) :
    (∑ i : Fin p, ampThresholdMulti k a x i) = (k : ℝ) := by
  simp_rw [ampThresholdMulti_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Solution p k,
      (∑ i : Fin p, gibbsPosteriorWeight k a x y * solutionIndicator y i) =
        gibbsPosteriorWeight k a x y * (k : ℝ) := fun y ↦ by
    rw [← Finset.mul_sum, sum_solutionIndicator]
  simp_rw [hinner, ← Finset.sum_mul, sum_gibbsPosteriorWeight_eq_one hkp a x, one_mul]

/-- Factorized Bernoulli($\delta$) scalar threshold function
$f_i(a_i, x_i) = \frac{1}{1 + \exp(-x_i + a_i / 2 + \log(1/\delta - 1))}$
(`sections/amp.tex:38`). -/
def bernoulliFactorThreshold (δ a x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x + a / 2 + Real.log (1 / δ - 1)))

theorem bernoulliFactorThreshold_def (δ a x : ℝ) :
    bernoulliFactorThreshold δ a x =
      1 / (1 + Real.exp (-x + a / 2 + Real.log (1 / δ - 1))) := by
  rfl

/-- `bernoulliFactorThreshold` lies strictly inside `(0, 1)`. -/
theorem bernoulliFactorThreshold_pos (δ a x : ℝ) : 0 < bernoulliFactorThreshold δ a x := by
  rw [bernoulliFactorThreshold_def]
  exact div_pos one_pos (by linarith [Real.exp_pos (-x + a / 2 + Real.log (1 / δ - 1))])

/-- `bernoulliFactorThreshold` is strictly less than `1`. -/
theorem bernoulliFactorThreshold_lt_one (δ a x : ℝ) : bernoulliFactorThreshold δ a x < 1 := by
  rw [bernoulliFactorThreshold_def, div_lt_one] <;>
    linarith [Real.exp_pos (-x + a / 2 + Real.log (1 / δ - 1))]

/-- Product Bernoulli($\delta$) prior mass $\prod_{j=1}^p \delta^{y_j}(1-\delta)^{1-y_j}$ on
`Fin p → Bool`. -/
def productBernoulliPrior {p : ℕ} (δ : ℝ) (y : Fin p → Bool) : ℝ :=
  ∏ j : Fin p, if y j then δ else 1 - δ

theorem productBernoulliPrior_def {p : ℕ} (δ : ℝ) (y : Fin p → Bool) :
    productBernoulliPrior δ y = ∏ j : Fin p, if y j then δ else 1 - δ := by
  rfl

/-- `productBernoulliPrior δ` has total mass `1` on `Fin p → Bool`. -/
theorem sum_productBernoulliPrior_eq_one (p : ℕ) (δ : ℝ) :
    (∑ y : Fin p → Bool, productBernoulliPrior δ y) = 1 := by
  simp_rw [productBernoulliPrior_def]
  rw [← Fintype.prod_sum (fun (_ : Fin p) (b : Bool) ↦ if b then δ else 1 - δ)]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private def bernoulliFactorTerm (δ a x : ℝ) (b : Bool) : ℝ :=
  (if b then δ else 1 - δ) *
    Real.exp (x * (if b then (1 : ℝ) else 0) -
      (if b then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0) * a / 2)

private lemma bernoulliFactorTerm_false (δ a x : ℝ) :
    bernoulliFactorTerm δ a x false = 1 - δ := by simp [bernoulliFactorTerm]

private lemma bernoulliFactorTerm_true (δ a x : ℝ) :
    bernoulliFactorTerm δ a x true = δ * Real.exp (x - a / 2) := by simp [bernoulliFactorTerm]

/-- Partition function for the Gibbs distribution under a product Bernoulli($\delta$) prior. -/
def bernoulliGibbsPartitionZ {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) : ℝ :=
  ∑ y : Fin p → Bool, productBernoulliPrior δ y *
    Real.exp (∑ j : Fin p, x j * (if y j then (1 : ℝ) else 0) -
      (∑ j : Fin p, (if y j then (1 : ℝ) else 0) * (if y j then (1 : ℝ) else 0) * a j) / 2)

private lemma bernoulliGibbsUnnorm_eq_prod {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) (y : Fin p → Bool) :
    productBernoulliPrior δ y * Real.exp (∑ j : Fin p, x j * (if y j then (1 : ℝ) else 0) -
        (∑ j : Fin p, (if y j then (1 : ℝ) else 0) * (if y j then (1 : ℝ) else 0) * a j) / 2) =
      ∏ j : Fin p, bernoulliFactorTerm δ (a j) (x j) (y j) := by
  rw [productBernoulliPrior_def, Finset.sum_div, ← Finset.sum_sub_distrib, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  rfl

private lemma bernoulliGibbsPartitionZ_eq_prod {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) :
    bernoulliGibbsPartitionZ δ a x = ∏ j : Fin p,
      (bernoulliFactorTerm δ (a j) (x j) false + bernoulliFactorTerm δ (a j) (x j) true) := by
  rw [bernoulliGibbsPartitionZ]
  simp_rw [bernoulliGibbsUnnorm_eq_prod]
  rw [← Fintype.prod_sum (fun j b ↦ bernoulliFactorTerm δ (a j) (x j) b)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.sum_bool, add_comm]

/-- Positivity of `bernoulliGibbsPartitionZ` when `0 < δ < 1`. -/
theorem bernoulliGibbsPartitionZ_pos {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a x : Fin p → ℝ) : 0 < bernoulliGibbsPartitionZ δ a x := by
  rw [bernoulliGibbsPartitionZ_eq_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [bernoulliFactorTerm_false, bernoulliFactorTerm_true]
  linarith [mul_pos hδ0 (Real.exp_pos (x j - a j / 2)), sub_pos.mpr hδ1]

/-- Gibbs posterior weight under the product Bernoulli($\delta$) prior on `Fin p → Bool`. -/
def bernoulliGibbsWeight {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) (y : Fin p → Bool) : ℝ :=
  productBernoulliPrior δ y *
    Real.exp (∑ j : Fin p, x j * (if y j then (1 : ℝ) else 0) -
      (∑ j : Fin p, (if y j then (1 : ℝ) else 0) * (if y j then (1 : ℝ) else 0) * a j) / 2) /
    bernoulliGibbsPartitionZ δ a x

theorem bernoulliGibbsWeight_def {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) :
    bernoulliGibbsWeight δ a x = fun y ↦ productBernoulliPrior δ y *
      Real.exp (∑ j : Fin p, x j * (if y j then (1 : ℝ) else 0) -
        (∑ j : Fin p, (if y j then (1 : ℝ) else 0) * (if y j then (1 : ℝ) else 0) * a j) / 2) /
      bernoulliGibbsPartitionZ δ a x := by
  rfl

/-- Exact expectation identity under the product Bernoulli($\delta$) prior (`sections/amp.tex:38`):
for `0 < δ < 1`, $\mathbb{E}_{g(\cdot \mid \mathbf{a}, \mathbf{x})}[y_i] =
\mathrm{bernoulliFactorThreshold}(\delta, a_i, x_i)$. -/
theorem bernoulliGibbs_expectation_eq {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a x : Fin p → ℝ) (i : Fin p) :
    (∑ y : Fin p → Bool, bernoulliGibbsWeight δ a x y * (if y i then (1 : ℝ) else 0)) =
      bernoulliFactorThreshold δ (a i) (x i) := by
  let f := fun j b ↦ bernoulliFactorTerm δ (a j) (x j) b
  let g := fun j b ↦ if j = i then (if b then f j true else 0) else f j b
  have hterm : ∀ y : Fin p → Bool,
      bernoulliGibbsWeight δ a x y * (if y i then (1 : ℝ) else 0) =
        (∏ j : Fin p, g j (y j)) / bernoulliGibbsPartitionZ δ a x := fun y ↦ by
    rw [bernoulliGibbsWeight, div_mul_eq_mul_div, bernoulliGibbsUnnorm_eq_prod]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, g j (y j) =
        ∏ j ∈ Finset.univ.erase i, f j (y j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g, f, (Finset.mem_erase.mp hj).1]
    rw [hrest]
    by_cases hyi : y i <;> simp [g, f, hyi, mul_comm]
  have hnum : (∑ y : Fin p → Bool, ∏ j : Fin p, g j (y j)) =
      f i true * ∏ j ∈ Finset.univ.erase i, (f j false + f j true) := by
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [g]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [g, (Finset.mem_erase.mp hj).1, add_comm]
  have hZprod : bernoulliGibbsPartitionZ δ a x =
      (f i false + f i true) * ∏ j ∈ Finset.univ.erase i, (f j false + f j true) := by
    rw [bernoulliGibbsPartitionZ_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (f j false + f j true) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    dsimp [f]
    rw [bernoulliFactorTerm_false, bernoulliFactorTerm_true]
    linarith [mul_pos hδ0 (Real.exp_pos (x j - a j / 2)), sub_pos.mpr hδ1]
  have hratio : (∑ y : Fin p → Bool, bernoulliGibbsWeight δ a x y *
      (if y i then (1 : ℝ) else 0)) = f i true / (f i false + f i true) := by
    simp_rw [hterm, ← Finset.sum_div, hnum, hZprod]
    exact mul_div_mul_right _ _ hrest_pos.ne'
  rw [hratio]
  dsimp [f]
  rw [bernoulliFactorTerm_false, bernoulliFactorTerm_true, bernoulliFactorThreshold_def]
  have hexp_pos : 0 < Real.exp (x i - a i / 2) := Real.exp_pos _
  have hinv_sub_pos : 0 < 1 / δ - 1 := by rw [sub_pos, lt_div_iff₀ hδ0]; linarith
  have hexp_log : Real.exp (-x i + a i / 2 + Real.log (1 / δ - 1)) =
      ((1 - δ) / δ) * (Real.exp (x i - a i / 2))⁻¹ := by
    rw [Real.exp_add, Real.exp_log hinv_sub_pos, show -x i + a i / 2 = -(x i - a i / 2) by ring,
      Real.exp_neg, show 1 / δ - 1 = (1 - δ) / δ by field_simp, mul_comm]
  rw [hexp_log]
  field_simp [hδ0.ne', hexp_pos.ne']
  ring

/-- Parametric multivariate threshold function
$f_{\lambda}(\mathbf{a}, \mathbf{x})_i = (1 + \exp(-x_i + a_i/2 + \lambda))^{-1}$
(Eq. (13)). -/
def multivarThresholdAtLambda {p : ℕ} (a x : Fin p → ℝ) (lam : ℝ) (i : Fin p) : ℝ :=
  1 / (1 + Real.exp (-x i + a i / 2 + lam))

theorem multivarThresholdAtLambda_def {p : ℕ} (a x : Fin p → ℝ) (lam : ℝ) :
    multivarThresholdAtLambda a x lam =
      fun i ↦ 1 / (1 + Real.exp (-x i + a i / 2 + lam)) := by
  rfl

@[simp, grind =]
theorem multivarThresholdAtLambda_apply {p : ℕ} (a x : Fin p → ℝ) (lam : ℝ) (i : Fin p) :
    multivarThresholdAtLambda a x lam i = 1 / (1 + Real.exp (-x i + a i / 2 + lam)) := by
  rfl

/-- `multivarThresholdAtLambda` is strictly positive in every coordinate. -/
theorem multivarThresholdAtLambda_pos {p : ℕ} (a x : Fin p → ℝ) (lam : ℝ) (i : Fin p) :
    0 < multivarThresholdAtLambda a x lam i := by
  rw [multivarThresholdAtLambda_apply]
  exact div_pos one_pos (by linarith [Real.exp_pos (-x i + a i / 2 + lam)])

/-- `multivarThresholdAtLambda` is strictly less than `1` in every coordinate. -/
theorem multivarThresholdAtLambda_lt_one {p : ℕ} (a x : Fin p → ℝ) (lam : ℝ) (i : Fin p) :
    multivarThresholdAtLambda a x lam i < 1 := by
  rw [multivarThresholdAtLambda_apply, div_lt_one] <;>
    linarith [Real.exp_pos (-x i + a i / 2 + lam)]

/-- Exact identity connecting `bernoulliFactorThreshold` and `multivarThresholdAtLambda` at
$\lambda = \log(1/\delta - 1)$. -/
theorem bernoulliFactorThreshold_eq_multivarThresholdAtLambda {p : ℕ} (δ : ℝ)
    (a x : Fin p → ℝ) (i : Fin p) :
    bernoulliFactorThreshold δ (a i) (x i) =
      multivarThresholdAtLambda a x (Real.log (1 / δ - 1)) i := by
  rfl

/-- Existence and uniqueness of the scalar Lagrange multiplier $\lambda$ satisfying
$\sum_{i=1}^p (1 + \exp(-x_i + a_i/2 + \lambda))^{-1} = k$ whenever $0 < k < p$
(Eq. (13)). -/
theorem existsUnique_lambda_sum_multivarThreshold_eq {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (a x : Fin p → ℝ) :
    ∃! lam : ℝ, (∑ i : Fin p, multivarThresholdAtLambda a x lam i) = (k : ℝ) := by
  let φ : ℝ → ℝ := fun lam ↦ ∑ i : Fin p, multivarThresholdAtLambda a x lam i
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (lt_trans hk hkp)
  have hcont : Continuous φ := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    simp only [multivarThresholdAtLambda_apply]
    exact continuous_const.div
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.add continuous_id)))
      (fun lam ↦ by linarith [Real.exp_pos (-x i + a i / 2 + lam)])
  have hanti : StrictAnti φ := fun l₁ l₂ hl ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      simp only [multivarThresholdAtLambda_apply, one_div]
      have hexp : Real.exp (-x i + a i / 2 + l₁) < Real.exp (-x i + a i / 2 + l₂) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have hlim_top : Tendsto φ atTop (𝓝 0) := by
    have hterm : ∀ i : Fin p,
        Tendsto (fun lam ↦ multivarThresholdAtLambda a x lam i) atTop (𝓝 0) := fun i ↦ by
      simp only [multivarThresholdAtLambda_apply]
      exact tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop
          (Real.tendsto_exp_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)))
    simpa [φ] using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  have hlim_bot : Tendsto φ atBot (𝓝 (p : ℝ)) := by
    have hterm : ∀ i : Fin p,
        Tendsto (fun lam ↦ multivarThresholdAtLambda a x lam i) atBot (𝓝 1) := fun i ↦ by
      simp only [multivarThresholdAtLambda_apply]
      have hexp : Tendsto (fun lam ↦ Real.exp (-x i + a i / 2 + lam)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot tendsto_id)
      have hden : Tendsto (fun lam ↦ 1 + Real.exp (-x i + a i / 2 + lam)) atBot (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hexp
      simpa [one_div] using hden.inv₀ (by norm_num)
    simpa [φ] using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  obtain ⟨M₁, hM₁⟩ := (hlim_top.eventually (gt_mem_nhds (Nat.cast_pos.mpr hk))).exists
  obtain ⟨M₂, hM₂⟩ := (hlim_bot.eventually (lt_mem_nhds (Nat.cast_lt.mpr hkp))).exists
  have hmem : (k : ℝ) ∈ Set.Icc (φ (max M₁ M₂)) (φ (min M₁ M₂)) :=
    ⟨(hanti.antitone (le_max_left _ _)).trans hM₁.le,
     hM₂.le.trans (hanti.antitone (min_le_right _ _))⟩
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc' min_le_max hcont.continuousOn hmem
  exact ⟨lam, hlam, fun lam' hlam' ↦ hanti.injective (hlam'.trans hlam.symm)⟩

/-- Unique scalar threshold shift $\lambda(\mathbf{a}, \mathbf{x})$ enforcing
$\sum_i f_\lambda(\mathbf{a}, \mathbf{x})_i = k$ when $0 < k < p$
(Eq. (13)). -/
def ampThresholdNormalizedShift {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) : ℝ :=
  if h : 0 < k ∧ k < p then (existsUnique_lambda_sum_multivarThreshold_eq h.1 h.2 a x).choose
  else 0

/-- Normalized vectorial AMP threshold function $f(\mathbf{a}, \mathbf{x})_i =
(1 + \exp(-x_i + a_i/2 + \lambda(\mathbf{a}, \mathbf{x})))^{-1}$
(Eq. (13)). -/
def ampThresholdNormalized {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) : ℝ :=
  multivarThresholdAtLambda a x (ampThresholdNormalizedShift k a x) i

theorem ampThresholdNormalized_def {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) :
    ampThresholdNormalized k a x =
      fun i ↦ multivarThresholdAtLambda a x (ampThresholdNormalizedShift k a x) i := by
  rfl

@[simp, grind =]
theorem ampThresholdNormalized_apply {p : ℕ} (k : ℕ) (a x : Fin p → ℝ) (i : Fin p) :
    ampThresholdNormalized k a x i =
      multivarThresholdAtLambda a x (ampThresholdNormalizedShift k a x) i := by
  rfl

/-- Sum normalization $\sum_{i=1}^p \mathrm{ampThresholdNormalized}(k, \mathbf{a}, \mathbf{x})_i
= k$ whenever $0 < k < p$ (Eq. (13)). -/
theorem sum_ampThresholdNormalized_eq {p k : ℕ} (hk : 0 < k) (hkp : k < p) (a x : Fin p → ℝ) :
    (∑ i : Fin p, ampThresholdNormalized k a x i) = (k : ℝ) := by
  simp only [ampThresholdNormalized_apply, ampThresholdNormalizedShift, hk, hkp, and_self,
    ↓reduceDIte]
  exact (existsUnique_lambda_sum_multivarThreshold_eq hk hkp a x).choose_spec.1

/-- Uniqueness of the shift: any `lam` summing to `k` equals `ampThresholdNormalizedShift k a x`. -/
theorem eq_ampThresholdNormalizedShift_of_sum_eq {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (a x : Fin p → ℝ) {lam : ℝ}
    (hsum : (∑ i : Fin p, multivarThresholdAtLambda a x lam i) = (k : ℝ)) :
    lam = ampThresholdNormalizedShift k a x := by
  simp only [ampThresholdNormalizedShift, hk, hkp, and_self, ↓reduceDIte]
  exact (existsUnique_lambda_sum_multivarThreshold_eq hk hkp a x).choose_spec.2 lam hsum

/-- Joint satisfiability witness for `existsUnique_lambda_sum_multivarThreshold_eq` at
$p = 2, k = 1, \mathbf{a} = \mathbf{x} = \mathbf{0}$. -/
theorem ampThresholdNormalizedShift_zero_witness :
    ampThresholdNormalizedShift (p := 2) 1 0 0 = 0 := by
  symm
  refine eq_ampThresholdNormalizedShift_of_sum_eq (p := 2) (k := 1) one_pos (by norm_num) 0 0 ?_
  simp [multivarThresholdAtLambda_apply]; norm_num

/-! ### 2. AMP Iterative Equations and Cavity Expansion (`appendix/appendix_amp.tex:1-66`) -/

/-- Rescaled observation tensor $\mathbf{S} = \beta \sqrt{\binom{p-1}{d-1}} \mathbf{Y}$ on
`ObsVec p d` (`appendix/appendix_amp.tex:2`). -/
def ampRescaledTensor (p d : ℕ) (β : ℝ) (Y : ObsVec p d) : ObsVec p d :=
  fun e ↦ (β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ)) * Y e

theorem ampRescaledTensor_def (p d : ℕ) (β : ℝ) (Y : ObsVec p d) :
    ampRescaledTensor p d β Y =
      fun e ↦ (β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ)) * Y e := by
  rfl

@[simp, grind =]
theorem ampRescaledTensor_apply (p d : ℕ) (β : ℝ) (Y : ObsVec p d) (e : Hyperedge p d) :
    ampRescaledTensor p d β Y e =
      (β * Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ)) * Y e := by
  rfl

/-- Bounded-entry AMP assumption $S_e \le 1$ across all hyperedges (Assumption 1). -/
def IsLessOneAMP (p d : ℕ) (β : ℝ) (Y : ObsVec p d) : Prop :=
  ∀ e : Hyperedge p d, ampRescaledTensor p d β Y e ≤ 1

theorem isLessOneAMP_def (p d : ℕ) (β : ℝ) (Y : ObsVec p d) :
    IsLessOneAMP p d β Y ↔ ∀ e : Hyperedge p d, ampRescaledTensor p d β Y e ≤ 1 := by
  rfl

/-- Vanishing-entry AMP assumption $S_e \in o(1)$ uniformly across all hyperedges
(Assumption 2). -/
def IsVanishingAMP (d : ℕ → ℕ) (β : ℕ → ℝ) (Y : ∀ p, ObsVec p (d p)) : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, ∀ e : Hyperedge p (d p),
    |ampRescaledTensor p (d p) (β p) (Y p) e| ≤ ε

theorem isVanishingAMP_def (d : ℕ → ℕ) (β : ℕ → ℝ) (Y : ∀ p, ObsVec p (d p)) :
    IsVanishingAMP d β Y ↔ ∀ ε > 0, ∀ᶠ p in atTop, ∀ e : Hyperedge p (d p),
      |ampRescaledTensor p (d p) (β p) (Y p) e| ≤ ε := by
  rfl

/-- `IsVanishingAMP` implies `IsLessOneAMP` eventually in `p`. -/
theorem IsVanishingAMP.eventually_isLessOneAMP {d : ℕ → ℕ} {β : ℕ → ℝ}
    {Y : ∀ p, ObsVec p (d p)} (h : IsVanishingAMP d β Y) :
    ∀ᶠ p in atTop, IsLessOneAMP p (d p) (β p) (Y p) :=
  (h 1 one_pos).mono fun _ hp e ↦ (le_abs_self _).trans (hp e)

/-- Elementwise (Hadamard) vector product `u ∘ v` on `Fin p → ℝ` (`sections/amp.tex:13`). -/
def vecMul {p : ℕ} (u v : Fin p → ℝ) : Fin p → ℝ := fun i ↦ u i * v i

theorem vecMul_def {p : ℕ} (u v : Fin p → ℝ) : vecMul u v = fun i ↦ u i * v i := by
  rfl

@[simp, grind =]
theorem vecMul_apply {p : ℕ} (u v : Fin p → ℝ) (i : Fin p) : vecMul u v i = u i * v i := by
  rfl

/-- Elementwise square $\mathbf{U}^{\circ 2}$ of an order-$d$ tensor
(Eq. (12)). -/
def tensorPowTwo {p d : ℕ} (U : (Fin d → Fin p) → ℝ) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ (U idx) ^ 2

theorem tensorPowTwo_def {p d : ℕ} (U : (Fin d → Fin p) → ℝ) :
    tensorPowTwo U = fun idx ↦ (U idx) ^ 2 := by
  rfl

@[simp, grind =]
theorem tensorPowTwo_apply {p d : ℕ} (U : (Fin d → Fin p) → ℝ) (idx : Fin d → Fin p) :
    tensorPowTwo U idx = (U idx) ^ 2 := by
  rfl

/-- Symmetric distinct-index tensor embedding of `Y : ObsVec p d` into `(Fin d → Fin p) → ℝ`,
supporting `appendix/appendix_amp.tex` and `appendix/appendix_tensor_pca.tex`. -/
def embedSymObsTensor {p d : ℕ} (Y : ObsVec p d) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ if h : Function.Injective idx then
    Y (Hyperedge.mkOfCard (Finset.univ.image idx) (by
      rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]))
  else 0

theorem embedSymObsTensor_def {p d : ℕ} (Y : ObsVec p d) :
    embedSymObsTensor Y = fun idx ↦ if h : Function.Injective idx then
      Y (Hyperedge.mkOfCard (Finset.univ.image idx) (by
        rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]))
    else 0 := by
  rfl

/-- `embedSymObsTensor Y` is invariant under arbitrary coordinate permutations. -/
theorem embedSymObsTensor_comp_perm {p d : ℕ} (Y : ObsVec p d) (π : Equiv.Perm (Fin d))
    (idx : Fin d → Fin p) :
    embedSymObsTensor Y (idx ∘ π) = embedSymObsTensor Y idx := by
  by_cases h : Function.Injective idx
  · have hcomp : Function.Injective (idx ∘ π) := h.comp π.injective
    simp only [embedSymObsTensor, h, hcomp, ↓reduceDIte]
    congr 1; ext a
    simp only [Hyperedge.verts_mkOfCard, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
  · have hcomp : ¬ Function.Injective (idx ∘ π) := fun h' ↦ h fun a b hab ↦
      π.symm.injective (h' (show (idx ∘ π) (π.symm a) = (idx ∘ π) (π.symm b) by simpa using hab))
    simp [embedSymObsTensor, h, hcomp]

/-- `embedSymObsTensor Y` agrees with `embedObsTensor Y` on strictly increasing tuples. -/
theorem embedSymObsTensor_of_strictMono {p d : ℕ} (Y : ObsVec p d) (idx : Fin d → Fin p)
    (h : IsStrictlyIncreasingTuple idx) :
    embedSymObsTensor Y idx = embedObsTensor Y idx := by
  rw [embedObsTensor_of_strictMono Y idx h]
  simp only [embedSymObsTensor, h.injective, ↓reduceDIte]
  congr 1; ext a
  simp only [Hyperedge.verts_mkOfCard, strictlyIncreasingTupleEquivHyperedge_apply_verts,
    Finset.mem_image, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]

/-- Diagonal entries $\partial_{x_i} f(\mathbf{a}, \mathbf{x})_i$ of the Jacobian of a threshold
function (Eq. (12)). -/
def diagJacobianX {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (a x : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ deriv (fun u ↦ f a (Function.update x i u) i) (x i)

theorem diagJacobianX_def {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (a x : Fin p → ℝ) :
    diagJacobianX f a x = fun i ↦ deriv (fun u ↦ f a (Function.update x i u) i) (x i) := by
  rfl

@[simp, grind =]
theorem diagJacobianX_apply {p : ℕ} (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (a x : Fin p → ℝ) (i : Fin p) :
    diagJacobianX f a x i = deriv (fun u ↦ f a (Function.update x i u) i) (x i) := by
  rfl

/-- Exact derivative identity $\partial_{x_i} f_i(a_i, x_i) = f_i(a_i, x_i)(1 - f_i(a_i, x_i))$
for the Bernoulli factorized threshold `bernoulliFactorThreshold`. -/
theorem diagJacobianX_bernoulli {p : ℕ} (δ : ℝ) (a x : Fin p → ℝ) (i : Fin p) :
    diagJacobianX (fun a' x' j ↦ bernoulliFactorThreshold δ (a' j) (x' j)) a x i =
      bernoulliFactorThreshold δ (a i) (x i) *
        (1 - bernoulliFactorThreshold δ (a i) (x i)) := by
  let c : ℝ := a i / 2 + Real.log (1 / δ - 1)
  rw [diagJacobianX_apply]
  have hfun : (fun u ↦ bernoulliFactorThreshold δ (a i) (Function.update x i u i)) =
      fun u ↦ (1 + Real.exp (-u + c))⁻¹ := by
    funext u; simp [bernoulliFactorThreshold_def, c, add_assoc]
  change deriv (fun u ↦ bernoulliFactorThreshold δ (a i) (Function.update x i u i)) (x i) = _
  rw [hfun]
  have hexp_deriv : HasDerivAt (fun u ↦ 1 + Real.exp (-u + c)) (-Real.exp (-x i + c)) (x i) := by
    have hinner : HasDerivAt (fun u ↦ -u + c) (-1) (x i) := by
      simpa using (hasDerivAt_id (x i)).neg.add_const c
    simpa using hinner.exp.const_add 1
  have hpos : 1 + Real.exp (-x i + c) ≠ 0 := by linarith [Real.exp_pos (-x i + c)]
  have hinv := hexp_deriv.inv hpos
  have hderiv_eq : deriv (fun u ↦ (1 + Real.exp (-u + c))⁻¹) (x i) =
      -(-Real.exp (-x i + c)) / (1 + Real.exp (-x i + c)) ^ 2 :=
    hinv.deriv
  rw [hderiv_eq, bernoulliFactorThreshold_def]
  dsimp only [c]
  rw [add_assoc]
  field_simp [hpos]
  ring

/-- Onsager coefficient vector $\mathbf{b}^{(t)} = \beta^2 (d - 1) \langle \mathbf{Y}^{\circ 2},
\boldsymbol{\sigma}^{(t)} \otimes (\hat{\mathbf{x}}^{(t)} \circ \hat{\mathbf{x}}^{(t-1)})^{\otimes
(d-2)} \rangle$ (Eq. (12)). For $d < 2$ the $(d-1)$ factor vanishes so
$\mathbf{b}^{(t)} = 0$. -/
def ampOnsagerB {p : ℕ} : (d : ℕ) → ℝ → ((Fin d → Fin p) → ℝ) → (Fin p → ℝ) → (Fin p → ℝ) →
    (Fin p → ℝ) → (Fin p → ℝ)
  | 0, _, _, _, _, _ => 0
  | 1, _, _, _, _, _ => 0
  | m + 2, β, Y, σ, xHat, xHatPrev => fun i ↦
      β ^ 2 * ((m + 1 : ℕ) : ℝ) *
        tensorContract (d₁ := 1) (d₂ := 1 + m)
          (fun idx ↦ tensorPowTwo Y (idx ∘ Fin.cast (by omega)))
          (tensorOuterProd (d₁ := 1) (d₂ := m)
            (fun u ↦ σ (u 0)) (tensorOuterPow (vecMul xHat xHatPrev) m))
          (fun _ ↦ i)

/-- Output bundle of a single step of the iterative AMP procedure (Eq. (12)). -/
structure AMPStepOutput (p : ℕ) where
  /-- Onsager coefficient vector $\mathbf{b}^{(t)}$. -/
  b : Fin p → ℝ
  /-- Linear message mean vector $\mathbf{x}^{(t)}$. -/
  x : Fin p → ℝ
  /-- Precision / inverse-variance message vector $\mathbf{a}^{(t)}$. -/
  a : Fin p → ℝ
  /-- Diagonal sensitivity vector $\boldsymbol{\sigma}^{(t+1)}$. -/
  σNext : Fin p → ℝ
  /-- Updated estimate $\hat{\mathbf{x}}^{(t+1)}$. -/
  xHatNext : Fin p → ℝ

/-- Single iteration of the AMP algorithm (Eq. (12)). Uses the coordinatewise
Onsager subtraction `vecMul b xHatPrev` (repairing the scalar inner-product notation
`\langle b^{(t)}, \hat{x}^{(t-1)} \rangle` in `sections/amp.tex:28`) and evaluates `J_x f` at
`(a, x)` (matching `appendix_amp.tex:49` rather than `(a, xHat)` in `sections/amp.tex:31`). -/
def ampStep {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (σ xHat xHatPrev : Fin p → ℝ) : AMPStepOutput p :=
  let b := ampOnsagerB d β Y σ xHat xHatPrev
  let x := fun i ↦ β * tensorMap Y xHat i - vecMul b xHatPrev i
  let a := fun i ↦ β ^ 2 * tensorMap (tensorPowTwo Y) (vecMul xHat xHat) i
  { b := b, x := x, a := a, σNext := diagJacobianX f a x, xHatNext := f a x }

@[simp, grind =]
theorem ampStep_b {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)) (σ xHat xHatPrev : Fin p → ℝ) :
    (ampStep β Y f σ xHat xHatPrev).b = ampOnsagerB d β Y σ xHat xHatPrev := by
  rfl

@[simp, grind =]
theorem ampStep_x {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)) (σ xHat xHatPrev : Fin p → ℝ) :
    (ampStep β Y f σ xHat xHatPrev).x = fun i ↦
      β * tensorMap Y xHat i - vecMul (ampOnsagerB d β Y σ xHat xHatPrev) xHatPrev i := by
  rfl

@[simp, grind =]
theorem ampStep_a {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)) (σ xHat xHatPrev : Fin p → ℝ) :
    (ampStep β Y f σ xHat xHatPrev).a =
      fun i ↦ β ^ 2 * tensorMap (tensorPowTwo Y) (vecMul xHat xHat) i := by
  rfl

@[simp, grind =]
theorem ampStep_σNext {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)) (σ xHat xHatPrev : Fin p → ℝ) :
    (ampStep β Y f σ xHat xHatPrev).σNext =
      diagJacobianX f (ampStep β Y f σ xHat xHatPrev).a
        (ampStep β Y f σ xHat xHatPrev).x := by
  rfl

@[simp, grind =]
theorem ampStep_xHatNext {p d : ℕ} (β : ℝ) (Y : (Fin d → Fin p) → ℝ)
    (f : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)) (σ xHat xHatPrev : Fin p → ℝ) :
    (ampStep β Y f σ xHat xHatPrev).xHatNext =
      f (ampStep β Y f σ xHat xHatPrev).a (ampStep β Y f σ xHat xHatPrev).x := by
  rfl

/-- Hyperedges in `Hyperedge p d` containing vertex `i`. -/
def incidentEdges (p d : ℕ) (i : Fin p) : Finset (Hyperedge p d) :=
  Finset.univ.filter fun e ↦ i ∈ e.verts

theorem incidentEdges_def (p d : ℕ) (i : Fin p) :
    incidentEdges p d i = Finset.univ.filter fun e ↦ i ∈ e.verts := by
  rfl

@[simp, grind =]
theorem mem_incidentEdges_iff {p d : ℕ} {i : Fin p} {e : Hyperedge p d} :
    e ∈ incidentEdges p d i ↔ i ∈ e.verts := by simp [incidentEdges]

/-- Each vertex `i : Fin p` belongs to exactly $\binom{p-1}{d-1}$ hyperedges when `1 ≤ d`. -/
theorem card_incidentEdges {p d : ℕ} (hd : 1 ≤ d) (i : Fin p) :
    (incidentEdges p d i).card = Nat.choose (p - 1) (d - 1) := by
  have hbij : (incidentEdges p d i).card = ((Finset.univ.erase i).powersetCard (d - 1)).card := by
    refine Finset.card_bij (fun e _ ↦ e.verts.erase i) ?_ ?_ ?_
    · intro e he
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem (mem_incidentEdges_iff.mp he), e.card_verts]
    · intro e₁ he₁ e₂ he₂ heq
      apply Hyperedge.ext
      rw [← Finset.insert_erase (mem_incidentEdges_iff.mp he₁),
        ← Finset.insert_erase (mem_incidentEdges_iff.mp he₂), heq]
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
      have hi_not_s : i ∉ s := fun hi ↦ (Finset.mem_erase.mp (hs_sub hi)).1 rfl
      refine ⟨Hyperedge.mkOfCard (insert i s)
        (by rw [Finset.card_insert_of_notMem hi_not_s, hs_card]; omega),
        by simp [mem_incidentEdges_iff], by simp [Finset.erase_insert hi_not_s]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Factor-omitted cavity BP message $x_{i \to e}^{(t)}$ (`appendix/appendix_amp.tex:19-20`). -/
def bpMessageX {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) (e : Hyperedge p d) : ℝ :=
  (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ *
    ∑ e' ∈ (incidentEdges p d i).erase e, S e' * ∏ j ∈ e'.verts.erase i, xHatCav j e'

theorem bpMessageX_def {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) (e : Hyperedge p d) :
    bpMessageX S xHatCav i e = (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ *
      ∑ e' ∈ (incidentEdges p d i).erase e, S e' * ∏ j ∈ e'.verts.erase i, xHatCav j e' := by
  rfl

/-- Factor-omitted cavity BP precision message $A_{i \to e}^{(t)}$
(`appendix/appendix_amp.tex:21-22`). -/
def bpMessageA {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) (e : Hyperedge p d) : ℝ :=
  (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
    ∑ e' ∈ (incidentEdges p d i).erase e, (S e') ^ 2 * ∏ j ∈ e'.verts.erase i, (xHatCav j e') ^ 2

theorem bpMessageA_def {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) (e : Hyperedge p d) :
    bpMessageA S xHatCav i e = (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
      ∑ e' ∈ (incidentEdges p d i).erase e,
        (S e') ^ 2 * ∏ j ∈ e'.verts.erase i, (xHatCav j e') ^ 2 := by
  rfl

/-- Full (factor-included) node message $x_i^{(t)}$ (Eq. (34)). -/
def ampFullMessageX {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) : ℝ :=
  (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ *
    ∑ e' ∈ incidentEdges p d i, S e' * ∏ j ∈ e'.verts.erase i, xHatCav j e'

theorem ampFullMessageX_def {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) :
    ampFullMessageX S xHatCav i = (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ *
      ∑ e' ∈ incidentEdges p d i, S e' * ∏ j ∈ e'.verts.erase i, xHatCav j e' := by
  rfl

/-- Full (factor-included) precision message $A_i^{(t)}$ (Eq. (35)). -/
def ampFullMessageA {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) : ℝ :=
  (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
    ∑ e' ∈ incidentEdges p d i, (S e') ^ 2 * ∏ j ∈ e'.verts.erase i, (xHatCav j e') ^ 2

theorem ampFullMessageA_def {p d : ℕ} (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ)
    (i : Fin p) :
    ampFullMessageA S xHatCav i = (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
      ∑ e' ∈ incidentEdges p d i, (S e') ^ 2 * ∏ j ∈ e'.verts.erase i, (xHatCav j e') ^ 2 := by
  rfl

/-- Exact leave-one-factor difference identity $x_i^{(t)} - x_{i \to e}^{(t)}$
(Eq. (36)). -/
theorem ampFullMessageX_sub_bpMessageX {p d : ℕ} (S : ObsVec p d)
    (xHatCav : Fin p → Hyperedge p d → ℝ) {i : Fin p} {e : Hyperedge p d} (hi : i ∈ e.verts) :
    ampFullMessageX S xHatCav i - bpMessageX S xHatCav i e =
      (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ *
        (S e * ∏ j ∈ e.verts.erase i, xHatCav j e) := by
  rw [ampFullMessageX_def, bpMessageX_def, ← mul_sub]
  congr 1; rw [← Finset.add_sum_erase _ _ (mem_incidentEdges_iff.mpr hi)]; ring

/-- Exact leave-one-factor difference identity $A_i^{(t)} - A_{i \to e}^{(t)}$
(Eq. (37)). -/
theorem ampFullMessageA_sub_bpMessageA {p d : ℕ} (S : ObsVec p d)
    (xHatCav : Fin p → Hyperedge p d → ℝ) {i : Fin p} {e : Hyperedge p d} (hi : i ∈ e.verts) :
    ampFullMessageA S xHatCav i - bpMessageA S xHatCav i e =
      (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ *
        ((S e) ^ 2 * ∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2) := by
  rw [ampFullMessageA_def, bpMessageA_def, ← mul_sub]
  congr 1; rw [← Finset.add_sum_erase _ _ (mem_incidentEdges_iff.mpr hi)]; ring

/-- Under $|S_e| \le 1$ and $|\hat{x}_{j \to e}| \le 1$ (with `1 ≤ d ≤ p`), the leave-one-factor
error magnitude in $A_i^{(t)}$ is at most that in $x_i^{(t)}$ (`appendix/appendix_amp.tex:44`). -/
theorem abs_ampFullMessageA_sub_bpMessageA_le {p d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p)
    (S : ObsVec p d) (xHatCav : Fin p → Hyperedge p d → ℝ) {i : Fin p} {e : Hyperedge p d}
    (hi : i ∈ e.verts) (hS : |S e| ≤ 1) (hx : ∀ j ∈ e.verts.erase i, |xHatCav j e| ≤ 1) :
    |ampFullMessageA S xHatCav i - bpMessageA S xHatCav i e| ≤
      |ampFullMessageX S xHatCav i - bpMessageX S xHatCav i e| := by
  rw [ampFullMessageA_sub_bpMessageA S xHatCav hi, ampFullMessageX_sub_bpMessageX S xHatCav hi]
  have hC_pos : (1 : ℝ) ≤ (Nat.choose (p - 1) (d - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ p - 1)
  have hsqrt_le : Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ) ≤
      (Nat.choose (p - 1) (d - 1) : ℝ) :=
    (Real.sqrt_le_sqrt (le_self_pow₀ hC_pos (by norm_num))).trans_eq (Real.sqrt_sq (by linarith))
  have hinv_le : (Nat.choose (p - 1) (d - 1) : ℝ)⁻¹ ≤
      (Real.sqrt (Nat.choose (p - 1) (d - 1) : ℝ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
  have hS_sq : |(S e) ^ 2| ≤ |S e| := by
    rw [abs_pow, sq]
    exact mul_le_of_le_one_left (by positivity) hS
  have hprod_le : |∏ j ∈ e.verts.erase i, (xHatCav j e) ^ 2| ≤
      |∏ j ∈ e.verts.erase i, xHatCav j e| := by
    rw [Finset.abs_prod, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ by
      rw [abs_pow, sq]; exact mul_le_of_le_one_left (abs_nonneg _) (hx j hj)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul hinv_le (mul_le_mul hS_sq hprod_le (abs_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity)

end Papers.arxiv_2011_11500

end
