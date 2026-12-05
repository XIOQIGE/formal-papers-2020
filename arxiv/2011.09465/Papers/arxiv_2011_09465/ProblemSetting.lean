module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Fukushima, Kenji Yamanishi,
   "Detecting Hierarchical Changes in Latent Variable Models", arXiv:2011.09465 (v1),
   https://arxiv.org/abs/2011.09465. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Problem Setting, Prefix Code-Lengths, and MDL Change Statistics

This module formalizes Section 2 and Section 3.1 of Shintaro Fukushima and Kenji Yamanishi,
*Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), in Lean with
standard axioms:

1. **Section 2 (`2_Problem_Setting.tex`)**:
   - Factorized latent variable models `LatentVariableModel` with conditional observation
     distributions $f(x \mid z; \theta_1, M)$, latent marginal distributions $f(z; \theta_2, M)$,
     joint distributions $f(x, z; \theta, M) = f(x \mid z; \theta_1, M) f(z; \theta_2, M)$, and
     maximum likelihood estimators $\hat{\theta}_1(x, z)$ and $\hat{\theta}_2(z)$.
   - Sliding-window data stream slices $x_{t-h+1}^t$, $x_{t+1}^{t+h}$, and $x_{t-h+1}^{t+h}$
     (`windowLeft`, `windowRight`, `windowFull`) and $n$-step independent product likelihoods
     (`LatentVariableModel.iidCondDist`, `LatentVariableModel.iidLatentDist`) together with their
     negative log-likelihood sum identities.

2. **Section 3.1 (`3_Information_Theoretic_Methods_for_Change_Detection.tex`)**:
   - Prefix code-length functions and Kraft's inequality in natural units (`IsKraftCodeLength`,
     $\sum_w e^{-L(w)} \le 1$) and binary units (`IsBinaryKraftCodeLength`,
     $\sum_w 2^{-L(w)} \le 1$), their scaling equivalence (`isKraftCodeLength_mul_log_two_iff`),
     and uniform code-length construction (`isKraftCodeLength_const_log_card`).
   - General MDL change statistics (`minSingleTotalLen`, `minPairTotalLen`, `mdlChangeStat`)
     measuring the per-sample compression gain of splitting a window of size $2h$ at time $t$.
   - Joint normalized maximum likelihood (NML) code-length
     (`LatentVariableModel.nmlJointComplexity`, `LatentVariableModel.nmlJointCodeLength`,
     `LatentVariableModel.nmlJointDist`).

## Main declarations

- `Papers.arxiv_2011_09465.LatentVariableModel`: factorized latent variable model carrier.
- `Papers.arxiv_2011_09465.LatentVariableModel.jointDist`: factorized joint distribution
  $f(x, z; \theta, M) = f(x \mid z; \theta_1, M) f(z; \theta_2, M)$.
- `Papers.arxiv_2011_09465.windowLeft`, `Papers.arxiv_2011_09465.windowRight`,
  `Papers.arxiv_2011_09465.windowFull`: sliding window slices around time $t$.
- `Papers.arxiv_2011_09465.IsKraftCodeLength`,
  `Papers.arxiv_2011_09465.IsBinaryKraftCodeLength`: prefix code-length predicates satisfying
  Kraft's inequality.
- `Papers.arxiv_2011_09465.minSingleTotalLen`, `Papers.arxiv_2011_09465.minPairTotalLen`,
  `Papers.arxiv_2011_09465.mdlChangeStat`: general MDL change statistic $\Phi_t$.
- `Papers.arxiv_2011_09465.LatentVariableModel.nmlJointComplexity`,
  `Papers.arxiv_2011_09465.LatentVariableModel.nmlJointCodeLength`,
  `Papers.arxiv_2011_09465.LatentVariableModel.nmlJointDist`: joint NML complexity, code-length,
  and normalized distribution.

## Source correspondence

- `2_Problem_Setting.tex`:
  Equations `(1)`--`(2)` (`eq:probability_density_function_latent_variable_model`,
  `eq:probability_density_function_latent_variable_model_decomposed`).
- `3_Information_Theoretic_Methods_for_Change_Detection.tex`:
  Definition 3.1 (`eq:def_SDNML`), Kraft's inequality, and Equation (`eq:NML`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

/-! ### Section 2: Factorized Latent Variable Models and Windowed Streams -/

section LatentVariableModel

/-- A factorized latent variable model over a finite observation domain $X$, a finite latent domain
$Z$, a discrete model class $M$, and model-indexed parameter spaces $\Theta_1(m)$ and $\Theta_2(m)$.
For each model $m \in M$, $f(x \mid z; \theta_1, m)$ (`condDist`) is a probability distribution on
$X$, $f(z; \theta_2, m)$ (`latentDist`) is a probability distribution on $Z$, and
$\hat{\theta}_1(x, z)$ (`mleCond`) and $\hat{\theta}_2(z)$ (`mleLatent`) are pointwise maximum
likelihood estimators with strictly positive maximum likelihood. -/
structure LatentVariableModel (X Z : Type*) [Fintype X] [Fintype Z]
    (M : Type*) (Θ₁ Θ₂ : M → Type*) where
  /-- Conditional observation distribution $f(x \mid z; \theta_1, m)$. -/
  condDist : ∀ (m : M), Θ₁ m → Z → X → ℝ
  /-- Marginal latent distribution $f(z; \theta_2, m)$. -/
  latentDist : ∀ (m : M), Θ₂ m → Z → ℝ
  /-- Conditional distribution validity on $X$. -/
  isProbDist_condDist : ∀ (m : M) (θ₁ : Θ₁ m) (z : Z),
    ProbabilityTheory.IsProbDist (condDist m θ₁ z)
  /-- Latent distribution validity on $Z$. -/
  isProbDist_latentDist : ∀ (m : M) (θ₂ : Θ₂ m),
    ProbabilityTheory.IsProbDist (latentDist m θ₂)
  /-- Maximum likelihood estimator $\hat{\theta}_1(x, z)$ of the conditional parameter. -/
  mleCond : ∀ (m : M), X → Z → Θ₁ m
  /-- Maximum likelihood estimator $\hat{\theta}_2(z)$ of the latent parameter. -/
  mleLatent : ∀ (m : M), Z → Θ₂ m
  /-- Maximum likelihood optimality of $\hat{\theta}_1(x, z)$. -/
  le_mleCond : ∀ (m : M) (x : X) (z : Z) (θ₁ : Θ₁ m),
    condDist m θ₁ z x ≤ condDist m (mleCond m x z) z x
  /-- Maximum likelihood optimality of $\hat{\theta}_2(z)$. -/
  le_mleLatent : ∀ (m : M) (z : Z) (θ₂ : Θ₂ m),
    latentDist m θ₂ z ≤ latentDist m (mleLatent m z) z
  /-- Strict positivity $f(x \mid z; \hat{\theta}_1(x, z), m) > 0$ of conditional MLE likelihood. -/
  mleCond_pos : ∀ (m : M) (x : X) (z : Z), 0 < condDist m (mleCond m x z) z x
  /-- Strict positivity $f(z; \hat{\theta}_2(z), m) > 0$ of latent MLE likelihood. -/
  mleLatent_pos : ∀ (m : M) (z : Z), 0 < latentDist m (mleLatent m z) z

variable {X Z : Type*} [Fintype X] [Fintype Z] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Every conditional probability $f(x \mid z; \theta_1, m)$ is nonnegative. -/
lemma LatentVariableModel.condDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Z) (x : X) : 0 ≤ L.condDist m θ₁ z x :=
  (L.isProbDist_condDist m θ₁ z).nonneg x

/-- Every conditional probability $f(x \mid z; \theta_1, m)$ is at most $1$. -/
lemma LatentVariableModel.condDist_le_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Z) (x : X) : L.condDist m θ₁ z x ≤ 1 :=
  (L.isProbDist_condDist m θ₁ z).le_one x

/-- The conditional distribution $f(\cdot \mid z; \theta_1, m)$ sums to $1$ over $X$. -/
@[simp]
lemma LatentVariableModel.sum_condDist_eq_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Z) : ∑ x : X, L.condDist m θ₁ z x = 1 :=
  (L.isProbDist_condDist m θ₁ z).sum_eq_one

/-- Every latent probability $f(z; \theta_2, m)$ is nonnegative. -/
lemma LatentVariableModel.latentDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) (z : Z) : 0 ≤ L.latentDist m θ₂ z :=
  (L.isProbDist_latentDist m θ₂).nonneg z

/-- Every latent probability $f(z; \theta_2, m)$ is at most $1$. -/
lemma LatentVariableModel.latentDist_le_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) (z : Z) : L.latentDist m θ₂ z ≤ 1 :=
  (L.isProbDist_latentDist m θ₂).le_one z

/-- The latent distribution $f(\cdot; \theta_2, m)$ sums to $1$ over $Z$. -/
@[simp]
lemma LatentVariableModel.sum_latentDist_eq_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) : ∑ z : Z, L.latentDist m θ₂ z = 1 :=
  (L.isProbDist_latentDist m θ₂).sum_eq_one

/-- The conditional maximum likelihood $f(x \mid z; \hat{\theta}_1(x, z), m)$ is nonnegative. -/
lemma LatentVariableModel.mleCond_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) : 0 ≤ L.condDist m (L.mleCond m x z) z x :=
  le_of_lt (L.mleCond_pos m x z)

/-- The conditional maximum likelihood $f(x \mid z; \hat{\theta}_1(x, z), m)$ is nonzero. -/
lemma LatentVariableModel.mleCond_ne_zero (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (x : X) (z : Z) : L.condDist m (L.mleCond m x z) z x ≠ 0 :=
  ne_of_gt (L.mleCond_pos m x z)

/-- The latent maximum likelihood $f(z; \hat{\theta}_2(z), m)$ is nonnegative. -/
lemma LatentVariableModel.mleLatent_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : 0 ≤ L.latentDist m (L.mleLatent m z) z :=
  le_of_lt (L.mleLatent_pos m z)

/-- The latent maximum likelihood $f(z; \hat{\theta}_2(z), m)$ is nonzero. -/
lemma LatentVariableModel.mleLatent_ne_zero (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (z : Z) : L.latentDist m (L.mleLatent m z) z ≠ 0 :=
  ne_of_gt (L.mleLatent_pos m z)

/-- Factorized joint probability distribution
$f(x, z; \theta, m) = f(x \mid z; \theta_1, m) f(z; \theta_2, m)$ on $X \times Z$. -/
def LatentVariableModel.jointDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (xz : X × Z) : ℝ :=
  L.condDist m θ₁ xz.2 xz.1 * L.latentDist m θ₂ xz.2

/-- Unfolding formula for `LatentVariableModel.jointDist`. -/
lemma LatentVariableModel.jointDist_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) :
    L.jointDist m θ₁ θ₂ = fun xz : X × Z ↦ L.condDist m θ₁ xz.2 xz.1 * L.latentDist m θ₂ xz.2 :=
  rfl

/-- Pointwise evaluation of `LatentVariableModel.jointDist`. -/
@[simp, grind =]
lemma LatentVariableModel.jointDist_apply (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (xz : X × Z) :
    L.jointDist m θ₁ θ₂ xz = L.condDist m θ₁ xz.2 xz.1 * L.latentDist m θ₂ xz.2 := rfl

/-- Pointwise evaluation of `LatentVariableModel.jointDist` on $(x, z)$. -/
@[simp, grind =]
lemma LatentVariableModel.jointDist_mk (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (x : X) (z : Z) :
    L.jointDist m θ₁ θ₂ (x, z) = L.condDist m θ₁ z x * L.latentDist m θ₂ z := rfl

/-- Every coordinate of the factorized joint distribution is nonnegative. -/
lemma LatentVariableModel.jointDist_nonneg (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (xz : X × Z) : 0 ≤ L.jointDist m θ₁ θ₂ xz :=
  mul_nonneg (L.condDist_nonneg m θ₁ xz.2 xz.1) (L.latentDist_nonneg m θ₂ xz.2)

/-- Marginalizing $f(x, z; \theta, m)$ over $x \in X$ recovers $f(z; \theta_2, m)$. -/
lemma LatentVariableModel.sum_jointDist_fst_eq_latentDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (z : Z) :
    ∑ x : X, L.jointDist m θ₁ θ₂ (x, z) = L.latentDist m θ₂ z := by
  simp only [jointDist_mk, ← Finset.sum_mul, L.sum_condDist_eq_one, one_mul]

/-- The factorized joint distribution $f(x, z; \theta, m)$ sums to $1$ over $X \times Z$. -/
lemma LatentVariableModel.sum_jointDist_eq_one (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) : ∑ xz : X × Z, L.jointDist m θ₁ θ₂ xz = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [L.sum_jointDist_fst_eq_latentDist, L.sum_latentDist_eq_one]

/-- For every $m, \theta_1, \theta_2$, `L.jointDist m θ₁ θ₂` is a probability distribution on
$X \times Z$. -/
lemma LatentVariableModel.isProbDist_jointDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) : ProbabilityTheory.IsProbDist (L.jointDist m θ₁ θ₂) :=
  ⟨L.jointDist_nonneg m θ₁ θ₂, L.sum_jointDist_eq_one m θ₁ θ₂⟩

/-- Pointwise upper bound on the joint distribution by the product of the conditional and latent
maximum likelihoods. -/
lemma LatentVariableModel.jointDist_le_mle_mul_mle (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (x : X) (z : Z) :
    L.jointDist m θ₁ θ₂ (x, z) ≤
      L.condDist m (L.mleCond m x z) z x * L.latentDist m (L.mleLatent m z) z :=
  mul_le_mul (L.le_mleCond m x z θ₁) (L.le_mleLatent m z θ₂)
    (L.latentDist_nonneg m θ₂ z) (L.mleCond_nonneg m x z)

end LatentVariableModel

section WindowStreamsAndIID

variable {α X Z : Type*} [Fintype X] [Fintype Z] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Left half-window slice $\bm{s}_{(t)}^- = s_{t-h+1}^t$ of length $h$ centered at time $t$. -/
def windowLeft (s : ℕ → α) (t h : ℕ) (i : Fin h) : α := s (t - h + 1 + i.1)

/-- Unfolding formula for `windowLeft`. -/
lemma windowLeft_def (s : ℕ → α) (t h : ℕ) :
    windowLeft s t h = fun i : Fin h ↦ s (t - h + 1 + i.1) := rfl

/-- Pointwise evaluation of `windowLeft`. -/
@[simp, grind =]
lemma windowLeft_apply (s : ℕ → α) (t h : ℕ) (i : Fin h) :
    windowLeft s t h i = s (t - h + 1 + i.1) := rfl

/-- Right half-window slice $\bm{s}_{(t)}^+ = s_{t+1}^{t+h}$ of length $h$ centered at time $t$. -/
def windowRight (s : ℕ → α) (t h : ℕ) (i : Fin h) : α := s (t + 1 + i.1)

/-- Unfolding formula for `windowRight`. -/
lemma windowRight_def (s : ℕ → α) (t h : ℕ) :
    windowRight s t h = fun i : Fin h ↦ s (t + 1 + i.1) := rfl

/-- Pointwise evaluation of `windowRight`. -/
@[simp, grind =]
lemma windowRight_apply (s : ℕ → α) (t h : ℕ) (i : Fin h) :
    windowRight s t h i = s (t + 1 + i.1) := rfl

/-- Full window slice $\bm{s}_{(t)} = (\bm{s}_{(t)}^-, \bm{s}_{(t)}^+)$ of total length $2h$
centered at time $t$. -/
def windowFull (s : ℕ → α) (t h : ℕ) : (Fin h → α) × (Fin h → α) :=
  (windowLeft s t h, windowRight s t h)

/-- Unfolding formula for `windowFull`. -/
lemma windowFull_def (s : ℕ → α) (t h : ℕ) :
    windowFull s t h = (windowLeft s t h, windowRight s t h) := rfl

/-- First projection of `windowFull`. -/
@[simp, grind =]
lemma windowFull_fst (s : ℕ → α) (t h : ℕ) : (windowFull s t h).1 = windowLeft s t h := rfl

/-- Second projection of `windowFull`. -/
@[simp, grind =]
lemma windowFull_snd (s : ℕ → α) (t h : ℕ) : (windowFull s t h).2 = windowRight s t h := rfl

/-- Independent product conditional likelihood
$f(\bm{x} \mid \bm{z}; \theta_1, m) = \prod_{i \in \iota} f(x_i \mid z_i; \theta_1, m)$. -/
def LatentVariableModel.iidCondDist {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) (x : ι → X) : ℝ :=
  ∏ i : ι, L.condDist m θ₁ (z i) (x i)

/-- Unfolding formula for `LatentVariableModel.iidCondDist`. -/
lemma LatentVariableModel.iidCondDist_def {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) :
    L.iidCondDist m θ₁ z = fun x : ι → X ↦ ∏ i : ι, L.condDist m θ₁ (z i) (x i) := rfl

/-- Pointwise evaluation of `LatentVariableModel.iidCondDist`. -/
@[simp, grind =]
lemma LatentVariableModel.iidCondDist_apply {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) (x : ι → X) :
    L.iidCondDist m θ₁ z x = ∏ i : ι, L.condDist m θ₁ (z i) (x i) := rfl

/-- The independent product conditional likelihood is nonnegative. -/
lemma LatentVariableModel.iidCondDist_nonneg {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) (x : ι → X) :
    0 ≤ L.iidCondDist m θ₁ z x :=
  Finset.prod_nonneg fun i _ ↦ L.condDist_nonneg m θ₁ (z i) (x i)

/-- The independent product conditional likelihood sums to $1$ over $\iota \to X$. -/
lemma LatentVariableModel.sum_iidCondDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) :
    ∑ x : ι → X, L.iidCondDist m θ₁ z x = 1 := by
  simp only [iidCondDist_apply, ← Fintype.prod_sum, L.sum_condDist_eq_one, Finset.prod_const_one]

/-- The independent product conditional likelihood is a probability distribution on
$\iota \to X$. -/
lemma LatentVariableModel.isProbDist_iidCondDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) :
    ProbabilityTheory.IsProbDist (L.iidCondDist m θ₁ z) :=
  ⟨L.iidCondDist_nonneg m θ₁ z, L.sum_iidCondDist_eq_one m θ₁ z⟩

/-- Independent product latent likelihood
$f(\bm{z}; \theta_2, m) = \prod_{i \in \iota} f(z_i; \theta_2, m)$. -/
def LatentVariableModel.iidLatentDist {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : ι → Z) : ℝ :=
  ∏ i : ι, L.latentDist m θ₂ (z i)

/-- Unfolding formula for `LatentVariableModel.iidLatentDist`. -/
lemma LatentVariableModel.iidLatentDist_def {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) :
    L.iidLatentDist m θ₂ = fun z : ι → Z ↦ ∏ i : ι, L.latentDist m θ₂ (z i) := rfl

/-- Pointwise evaluation of `LatentVariableModel.iidLatentDist`. -/
@[simp, grind =]
lemma LatentVariableModel.iidLatentDist_apply {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : ι → Z) :
    L.iidLatentDist m θ₂ z = ∏ i : ι, L.latentDist m θ₂ (z i) := rfl

/-- The independent product latent likelihood is nonnegative. -/
lemma LatentVariableModel.iidLatentDist_nonneg {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : ι → Z) :
    0 ≤ L.iidLatentDist m θ₂ z :=
  Finset.prod_nonneg fun i _ ↦ L.latentDist_nonneg m θ₂ (z i)

/-- The independent product latent likelihood sums to $1$ over $\iota \to Z$. -/
lemma LatentVariableModel.sum_iidLatentDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) :
    ∑ z : ι → Z, L.iidLatentDist m θ₂ z = 1 := by
  simp only [iidLatentDist_apply, ← Fintype.prod_sum, L.sum_latentDist_eq_one,
    Finset.prod_const_one]

/-- The independent product latent likelihood is a probability distribution on $\iota \to Z$. -/
lemma LatentVariableModel.isProbDist_iidLatentDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) :
    ProbabilityTheory.IsProbDist (L.iidLatentDist (ι := ι) m θ₂) :=
  ⟨L.iidLatentDist_nonneg (ι := ι) m θ₂, L.sum_iidLatentDist_eq_one (ι := ι) m θ₂⟩

/-- When each single-step conditional probability $f(x_i \mid z_i; \theta_1, m)$ is positive, the
window negative log-likelihood $-\log f(\bm{x} \mid \bm{z}; \theta_1, m)$ equals
$\sum_i -\log f(x_i \mid z_i; \theta_1, m)$. -/
lemma LatentVariableModel.neg_log_iidCondDist {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : ι → Z) (x : ι → X)
    (hpos : ∀ i : ι, 0 < L.condDist m θ₁ (z i) (x i)) :
    -Real.log (L.iidCondDist m θ₁ z x) =
      ∑ i : ι, -Real.log (L.condDist m θ₁ (z i) (x i)) := by
  rw [iidCondDist_apply, Real.log_prod (fun i _ ↦ ne_of_gt (hpos i)), Finset.sum_neg_distrib]

/-- When each single-step latent probability $f(z_i; \theta_2, m)$ is positive, the window negative
log-likelihood $-\log f(\bm{z}; \theta_2, m)$ equals $\sum_i -\log f(z_i; \theta_2, m)$. -/
lemma LatentVariableModel.neg_log_iidLatentDist {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (z : ι → Z)
    (hpos : ∀ i : ι, 0 < L.latentDist m θ₂ (z i)) :
    -Real.log (L.iidLatentDist m θ₂ z) =
      ∑ i : ι, -Real.log (L.latentDist m θ₂ (z i)) := by
  rw [iidLatentDist_apply, Real.log_prod (fun i _ ↦ ne_of_gt (hpos i)), Finset.sum_neg_distrib]

/-- Maximizing the window conditional likelihood $\prod_i f(x_i \mid z_i; \theta_1, m)$ is
equivalent to minimizing $\sum_i -\log f(x_i \mid z_i; \theta_1, m)$ on positive likelihoods. -/
lemma LatentVariableModel.iidCondDist_le_iff_sum_neg_log_le {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₁ θ₁' : Θ₁ m) (z : ι → Z) (x : ι → X)
    (hpos : ∀ i : ι, 0 < L.condDist m θ₁ (z i) (x i))
    (hpos' : ∀ i : ι, 0 < L.condDist m θ₁' (z i) (x i)) :
    L.iidCondDist m θ₁ z x ≤ L.iidCondDist m θ₁' z x ↔
      ∑ i : ι, -Real.log (L.condDist m θ₁' (z i) (x i)) ≤
        ∑ i : ι, -Real.log (L.condDist m θ₁ (z i) (x i)) := by
  rw [← L.neg_log_iidCondDist m θ₁ z x hpos, ← L.neg_log_iidCondDist m θ₁' z x hpos',
    neg_le_neg_iff]
  exact (Real.log_le_log_iff
    (by rw [iidCondDist_apply]; exact Finset.prod_pos fun i _ ↦ hpos i)
    (by rw [iidCondDist_apply]; exact Finset.prod_pos fun i _ ↦ hpos' i)).symm

/-- Maximizing the window latent likelihood $\prod_i f(z_i; \theta_2, m)$ is equivalent to
minimizing $\sum_i -\log f(z_i; \theta_2, m)$ on positive likelihoods. -/
lemma LatentVariableModel.iidLatentDist_le_iff_sum_neg_log_le {ι : Type*} [Fintype ι]
    (L : LatentVariableModel X Z M Θ₁ Θ₂) (m : M) (θ₂ θ₂' : Θ₂ m) (z : ι → Z)
    (hpos : ∀ i : ι, 0 < L.latentDist m θ₂ (z i))
    (hpos' : ∀ i : ι, 0 < L.latentDist m θ₂' (z i)) :
    L.iidLatentDist m θ₂ z ≤ L.iidLatentDist m θ₂' z ↔
      ∑ i : ι, -Real.log (L.latentDist m θ₂' (z i)) ≤
        ∑ i : ι, -Real.log (L.latentDist m θ₂ (z i)) := by
  rw [← L.neg_log_iidLatentDist m θ₂ z hpos, ← L.neg_log_iidLatentDist m θ₂' z hpos',
    neg_le_neg_iff]
  exact (Real.log_le_log_iff
    (by rw [iidLatentDist_apply]; exact Finset.prod_pos fun i _ ↦ hpos i)
    (by rw [iidLatentDist_apply]; exact Finset.prod_pos fun i _ ↦ hpos' i)).symm

end WindowStreamsAndIID

/-! ### Section 3.1: Prefix Code-Lengths, Kraft's Inequality, MDL Change Statistics, and NML -/

section KraftAndMDL

/-- A function `codeLen : W → ℝ` on a finite alphabet $W$ is a prefix code-length function in
natural units (nats) if every codeword length is nonnegative and Kraft's inequality
$\sum_{w \in W} e^{-L(w)} \le 1$ holds. -/
def IsKraftCodeLength {W : Type*} [Fintype W] (codeLen : W → ℝ) : Prop :=
  (∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, Real.exp (-codeLen w) ≤ 1

/-- Unfolding formula for `IsKraftCodeLength`. -/
lemma isKraftCodeLength_def {W : Type*} [Fintype W] (codeLen : W → ℝ) :
    IsKraftCodeLength codeLen =
      ((∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, Real.exp (-codeLen w) ≤ 1) := rfl

/-- Characterization of `IsKraftCodeLength`. -/
@[simp, grind =]
lemma isKraftCodeLength_iff {W : Type*} [Fintype W] {codeLen : W → ℝ} :
    IsKraftCodeLength codeLen ↔
      (∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, Real.exp (-codeLen w) ≤ 1 := Iff.rfl

/-- Every code-length of a Kraft code-length function is nonnegative. -/
lemma IsKraftCodeLength.nonneg {W : Type*} [Fintype W] {codeLen : W → ℝ}
    (hL : IsKraftCodeLength codeLen) (w : W) : 0 ≤ codeLen w := hL.1 w

/-- The exponential weights $e^{-L(w)}$ of a Kraft code-length function sum to at most $1$. -/
lemma IsKraftCodeLength.sum_exp_neg_le_one {W : Type*} [Fintype W] {codeLen : W → ℝ}
    (hL : IsKraftCodeLength codeLen) : ∑ w : W, Real.exp (-codeLen w) ≤ 1 := hL.2

/-- Every individual exponential weight $e^{-L(w)}$ of a Kraft code-length function is at most
$1$. -/
lemma IsKraftCodeLength.exp_neg_le_one {W : Type*} [Fintype W] {codeLen : W → ℝ}
    (hL : IsKraftCodeLength codeLen) (w : W) : Real.exp (-codeLen w) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact hL.nonneg w

/-- A function `codeLen : W → ℝ` on a finite alphabet $W$ is a binary prefix code-length function
(in bits) if every codeword length is nonnegative and binary Kraft's inequality
$\sum_{w \in W} 2^{-L(w)} \le 1$ holds. -/
def IsBinaryKraftCodeLength {W : Type*} [Fintype W] (codeLen : W → ℝ) : Prop :=
  (∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, (2 : ℝ) ^ (-codeLen w) ≤ 1

/-- Unfolding formula for `IsBinaryKraftCodeLength`. -/
lemma isBinaryKraftCodeLength_def {W : Type*} [Fintype W] (codeLen : W → ℝ) :
    IsBinaryKraftCodeLength codeLen =
      ((∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, (2 : ℝ) ^ (-codeLen w) ≤ 1) := rfl

/-- Characterization of `IsBinaryKraftCodeLength`. -/
@[simp, grind =]
lemma isBinaryKraftCodeLength_iff {W : Type*} [Fintype W] {codeLen : W → ℝ} :
    IsBinaryKraftCodeLength codeLen ↔
      (∀ w : W, 0 ≤ codeLen w) ∧ ∑ w : W, (2 : ℝ) ^ (-codeLen w) ≤ 1 := Iff.rfl

/-- Every code-length of a binary Kraft code-length function is nonnegative. -/
lemma IsBinaryKraftCodeLength.nonneg {W : Type*} [Fintype W] {codeLen : W → ℝ}
    (hL : IsBinaryKraftCodeLength codeLen) (w : W) : 0 ≤ codeLen w := hL.1 w

/-- The base-$2$ weights $2^{-L(w)}$ of a binary Kraft code-length function sum to at most $1$. -/
lemma IsBinaryKraftCodeLength.sum_rpow_neg_le_one {W : Type*} [Fintype W] {codeLen : W → ℝ}
    (hL : IsBinaryKraftCodeLength codeLen) : ∑ w : W, (2 : ℝ) ^ (-codeLen w) ≤ 1 := hL.2

/-- Scaling a binary code-length function `codeLen` by $\log 2$ converts binary Kraft's inequality
$\sum_w 2^{-L(w)} \le 1$ into natural-unit Kraft's inequality $\sum_w e^{-(\log 2) L(w)} \le 1$. -/
lemma isKraftCodeLength_mul_log_two_iff {W : Type*} [Fintype W] (codeLen : W → ℝ) :
    IsKraftCodeLength (fun w ↦ Real.log 2 * codeLen w) ↔ IsBinaryKraftCodeLength codeLen := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : ∀ w : W, Real.exp (-(Real.log 2 * codeLen w)) = (2 : ℝ) ^ (-codeLen w) := by
    intro w
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_neg]
  simp only [isKraftCodeLength_iff, isBinaryKraftCodeLength_iff,
    mul_nonneg_iff_of_pos_left hlog2, hexp]

/-- Every strictly positive probability distribution $p$ on a finite alphabet $W$ defines a valid
Kraft code-length function $L(w) = -\log p(w)$ with $\sum_{w \in W} e^{-L(w)} = 1$. -/
lemma isKraftCodeLength_of_isProbDist {W : Type*} [Fintype W] {p : W → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hpos : ∀ w : W, 0 < p w) :
    IsKraftCodeLength (fun w ↦ -Real.log (p w)) := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · rw [neg_nonneg]
    exact Real.log_nonpos (le_of_lt (hpos w)) (hp.le_one w)
  · have hsum : (∑ w : W, Real.exp (- -Real.log (p w))) = 1 := by
      simp_rw [neg_neg, Real.exp_log (hpos _)]
      exact hp.sum_eq_one
    exact le_of_eq hsum

/-- On any nonempty finite alphabet $W$, the uniform code-length $L(w) = \log |W|$ satisfies
`IsKraftCodeLength` with $\sum_{w \in W} e^{-L(w)} = 1$. -/
lemma isKraftCodeLength_const_log_card (W : Type*) [Fintype W] [Nonempty W] :
    IsKraftCodeLength (fun _ : W ↦ Real.log (Fintype.card W)) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < (Fintype.card W : ℝ) := by linarith
  refine ⟨fun _ ↦ Real.log_nonneg hcard, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_neg, Real.exp_log hpos]
  rw [mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Minimum single-model total code-length
$\min_{M \in \mathcal{M}} \{L(\bm{x}, \bm{z}; M) + L(M)\}$ over a nonempty finite model class. -/
noncomputable def minSingleTotalLen {X Z M : Type*} [Fintype M] [Nonempty M]
    (relLen : X → Z → M → ℝ) (modelLen : M → ℝ) (x : X) (z : Z) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun m : M ↦ relLen x z m + modelLen m)

/-- Unfolding formula for `minSingleTotalLen`. -/
lemma minSingleTotalLen_def {X Z M : Type*} [Fintype M] [Nonempty M]
    (relLen : X → Z → M → ℝ) (modelLen : M → ℝ) (x : X) (z : Z) :
    minSingleTotalLen relLen modelLen x z =
      Finset.univ.inf' Finset.univ_nonempty (fun m : M ↦ relLen x z m + modelLen m) := rfl

/-- The minimum single-model total code-length is at most $L(x, z; m) + L(m)$ for any $m \in M$. -/
lemma minSingleTotalLen_le {X Z M : Type*} [Fintype M] [Nonempty M]
    (relLen : X → Z → M → ℝ) (modelLen : M → ℝ) (x : X) (z : Z) (m : M) :
    minSingleTotalLen relLen modelLen x z ≤ relLen x z m + modelLen m :=
  Finset.inf'_le _ (Finset.mem_univ m)

/-- Universal lower-bound characterization of `minSingleTotalLen`. -/
lemma le_minSingleTotalLen_iff {X Z M : Type*} [Fintype M] [Nonempty M]
    (relLen : X → Z → M → ℝ) (modelLen : M → ℝ) (x : X) (z : Z) (c : ℝ) :
    c ≤ minSingleTotalLen relLen modelLen x z ↔ ∀ m : M, c ≤ relLen x z m + modelLen m := by
  rw [minSingleTotalLen_def, Finset.le_inf'_iff]
  simp

/-- There exists a model $\hat{m} \in M$ attaining `minSingleTotalLen`. -/
lemma exists_eq_minSingleTotalLen {X Z M : Type*} [Fintype M] [Nonempty M]
    (relLen : X → Z → M → ℝ) (modelLen : M → ℝ) (x : X) (z : Z) :
    ∃ m : M, relLen x z m + modelLen m = minSingleTotalLen relLen modelLen x z := by
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : M ↦ relLen x z m + modelLen m)
  exact ⟨m, hm.symm⟩

/-- Minimum split-window model-pair total code-length
$\min_{M_1, M_2} \{L(\bm{x}^-, \bm{z}^-; M_1) + L(\bm{x}^+, \bm{z}^+; M_2) + L(M_1, M_2)\}$. -/
noncomputable def minPairTotalLen {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (relLenHalf : Xh → Zh → M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun m : M × M ↦ relLenHalf xMinus zMinus m.1 + relLenHalf xPlus zPlus m.2 + pairLen m.1 m.2)

/-- Unfolding formula for `minPairTotalLen`. -/
lemma minPairTotalLen_def {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (relLenHalf : Xh → Zh → M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus =
      Finset.univ.inf' Finset.univ_nonempty
        (fun m : M × M ↦
          relLenHalf xMinus zMinus m.1 + relLenHalf xPlus zPlus m.2 + pairLen m.1 m.2) := rfl

/-- The minimum split-window total code-length is at most the objective at any $(m_1, m_2)$. -/
lemma minPairTotalLen_le {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (relLenHalf : Xh → Zh → M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) (m₁ m₂ : M) :
    minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus ≤
      relLenHalf xMinus zMinus m₁ + relLenHalf xPlus zPlus m₂ + pairLen m₁ m₂ :=
  Finset.inf'_le _ (Finset.mem_univ (m₁, m₂))

/-- Universal lower-bound characterization of `minPairTotalLen`. -/
lemma le_minPairTotalLen_iff {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (relLenHalf : Xh → Zh → M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) (c : ℝ) :
    c ≤ minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus ↔
      ∀ m₁ m₂ : M,
        c ≤ relLenHalf xMinus zMinus m₁ + relLenHalf xPlus zPlus m₂ + pairLen m₁ m₂ := by
  rw [minPairTotalLen_def, Finset.le_inf'_iff]
  simp

/-- There exists a model pair $(\hat{m}_1, \hat{m}_2) \in M \times M$ attaining
`minPairTotalLen`. -/
lemma exists_eq_minPairTotalLen {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (relLenHalf : Xh → Zh → M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    ∃ m₁ m₂ : M,
      relLenHalf xMinus zMinus m₁ + relLenHalf xPlus zPlus m₂ + pairLen m₁ m₂ =
        minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus := by
  obtain ⟨⟨m₁, m₂⟩, _, hm⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun m : M × M ↦
        relLenHalf xMinus zMinus m.1 + relLenHalf xPlus zPlus m.2 + pairLen m.1 m.2)
  exact ⟨m₁, m₂, hm.symm⟩

/-- General MDL change statistic $\Phi_t$ for half-window size $h \in \mathbb{N}$. -/
noncomputable def mdlChangeStat {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (h : ℕ) (relLen : (Xh × Xh) → (Zh × Zh) → M → ℝ) (relLenHalf : Xh → Zh → M → ℝ)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  (1 / (2 * (h : ℝ))) * minSingleTotalLen relLen modelLen (xMinus, xPlus) (zMinus, zPlus) -
    (1 / (2 * (h : ℝ))) * minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus

/-- Unfolding formula for `mdlChangeStat`. -/
lemma mdlChangeStat_def {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (h : ℕ) (relLen : (Xh × Xh) → (Zh × Zh) → M → ℝ) (relLenHalf : Xh → Zh → M → ℝ)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    mdlChangeStat h relLen relLenHalf modelLen pairLen xMinus xPlus zMinus zPlus =
      (1 / (2 * (h : ℝ))) * minSingleTotalLen relLen modelLen (xMinus, xPlus) (zMinus, zPlus) -
        (1 / (2 * (h : ℝ))) * minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus := rfl

/-- Factored difference representation of `mdlChangeStat`. -/
lemma mdlChangeStat_eq_mul_sub {Xh Zh M : Type*} [Fintype M] [Nonempty M]
    (h : ℕ) (relLen : (Xh × Xh) → (Zh × Zh) → M → ℝ) (relLenHalf : Xh → Zh → M → ℝ)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    mdlChangeStat h relLen relLenHalf modelLen pairLen xMinus xPlus zMinus zPlus =
      (1 / (2 * (h : ℝ))) *
        (minSingleTotalLen relLen modelLen (xMinus, xPlus) (zMinus, zPlus) -
          minPairTotalLen relLenHalf pairLen xMinus xPlus zMinus zPlus) := by
  rw [mdlChangeStat_def, mul_sub]

variable {X Z : Type*} [Fintype X] [Fintype Z] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Joint NML normalization sum (parametric complexity)
$\sum_{(x', z') \in X \times Z} f(x', z'; \hat{\theta}(x', z'), m)$ for a joint MLE `mleJoint`. -/
def LatentVariableModel.nmlJointComplexity (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) : ℝ :=
  ∑ xz : X × Z, L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz

/-- Unfolding formula for `LatentVariableModel.nmlJointComplexity`. -/
lemma LatentVariableModel.nmlJointComplexity_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) :
    L.nmlJointComplexity mleJoint m =
      ∑ xz : X × Z, L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz := rfl

/-- Joint normalized maximum likelihood (NML) code-length. -/
noncomputable def LatentVariableModel.nmlJointCodeLength (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) (xz : X × Z) : ℝ :=
  -Real.log (L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz) +
    Real.log (L.nmlJointComplexity mleJoint m)

/-- Unfolding formula for `LatentVariableModel.nmlJointCodeLength`. -/
lemma LatentVariableModel.nmlJointCodeLength_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) (xz : X × Z) :
    L.nmlJointCodeLength mleJoint m xz =
      -Real.log (L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz) +
        Real.log (L.nmlJointComplexity mleJoint m) := rfl

/-- Normalized joint NML probability distribution. -/
noncomputable def LatentVariableModel.nmlJointDist (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) (xz : X × Z) : ℝ :=
  L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz / L.nmlJointComplexity mleJoint m

/-- Unfolding formula for `LatentVariableModel.nmlJointDist`. -/
lemma LatentVariableModel.nmlJointDist_def (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m) (m : M) :
    L.nmlJointDist mleJoint m =
      fun xz : X × Z ↦
        L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz /
          L.nmlJointComplexity mleJoint m := rfl

/-- When `mleJoint` dominates every parameter pair $(\theta_1, \theta_2)$ on nonempty domains $X$
and $Z$, the joint NML complexity is at least $1$. -/
lemma LatentVariableModel.one_le_nmlJointComplexity [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m)
    (hmle : ∀ (m : M) (xz : X × Z) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m),
      L.jointDist m θ₁ θ₂ xz ≤ L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz)
    (m : M) : 1 ≤ L.nmlJointComplexity mleJoint m := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have h1 : (1 : ℝ) = ∑ xz : X × Z, L.jointDist m (L.mleCond m x₀ z₀) (L.mleLatent m z₀) xz :=
    (L.sum_jointDist_eq_one m _ _).symm
  rw [h1, nmlJointComplexity_def]
  exact Finset.sum_le_sum fun xz _ ↦ hmle m xz _ _

/-- When `mleJoint` dominates every parameter pair on nonempty domains $X$ and $Z$, the joint NML
distribution `L.nmlJointDist mleJoint m` is a probability distribution on $X \times Z$. -/
lemma LatentVariableModel.isProbDist_nmlJointDist [Nonempty X] [Nonempty Z]
    (L : LatentVariableModel X Z M Θ₁ Θ₂)
    (mleJoint : ∀ (m : M), X × Z → Θ₁ m × Θ₂ m)
    (hmle : ∀ (m : M) (xz : X × Z) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m),
      L.jointDist m θ₁ θ₂ xz ≤ L.jointDist m (mleJoint m xz).1 (mleJoint m xz).2 xz)
    (m : M) : ProbabilityTheory.IsProbDist (L.nmlJointDist mleJoint m) := by
  have hC : 0 < L.nmlJointComplexity mleJoint m :=
    lt_of_lt_of_le zero_lt_one (L.one_le_nmlJointComplexity mleJoint hmle m)
  refine ⟨fun xz ↦ div_nonneg (L.jointDist_nonneg m _ _ xz) (le_of_lt hC), ?_⟩
  simp only [nmlJointDist, ← Finset.sum_div]
  exact div_self (ne_of_gt hC)

end KraftAndMDL

end Papers.arxiv_2011_09465
