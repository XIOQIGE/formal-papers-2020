module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.MeanInequalities

/-!
# Cosine-Similarity Kernel Pseudo-Metrics, Uncertainty Sets, and Rejection Sampling

This module formalizes Section IV.B of Srinivasan and Takeishi (`arXiv:2006.03795v1`):

1. **Cosine-similarity kernel pseudo-metric and feature-map kernels**:
   `Papers.arxiv_2006_03795.kernelPseudoMetric` and
   `Papers.arxiv_2006_03795.featureKernel`, together with nonnegativity, upper bound by $1$,
   symmetry, self-vanishing, collinearity characterization of the zero set, nonzero-scalar
   scale invariance, a concrete proportional-vector degeneracy witness, and the triangle
   inequality proved via the orthogonal rank-$1$ projector $P_u = u u^{\mathsf{T}} / \|u\|_2^2$
   and Minkowski's inequality on $\iota \times \iota$.
2. **Kernel-metric uncertainty sets**:
   `Papers.arxiv_2006_03795.uncertaintySet`, center membership, radius monotonicity, full-space
   saturation at $r \ge 1$, emptiness for $r < 0$, symmetry, and triangle-inequality containment.
3. **Kernel likelihoods, distance densities, and von Neumann rejection sampling**:
   `Papers.arxiv_2006_03795.kernelLikelihood`, the Beta distance density
   `Papers.arxiv_2006_03795.betaDistanceDensity` on $[0, 1]$ (including the $\alpha = 1$
   specialization $\beta(1 - d)^{\beta - 1}$ and monotonicity for $\beta \ge 1$), the truncated
   exponential distance density `Papers.arxiv_2006_03795.truncExpDistanceDensity` on $[0, 1]$,
   and exactness of von Neumann rejection sampling bridged to
   `ProbabilityTheory.IsRejectionEnvelope` and
   `ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure`.

## Main declarations

* `Papers.arxiv_2006_03795.kernelPseudoMetric`, `Papers.arxiv_2006_03795.featureKernel`,
  `Papers.arxiv_2006_03795.unitRankOneProj`.
* `Papers.arxiv_2006_03795.kernelPseudoMetric_nonneg`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_le_one`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_symm`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_self`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_eq_zero_iff`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_scale_invariant`,
  `Papers.arxiv_2006_03795.kernelPseudoMetric_triangle`.
* `Papers.arxiv_2006_03795.uncertaintySet`,
  `Papers.arxiv_2006_03795.mem_uncertaintySet_self`,
  `Papers.arxiv_2006_03795.uncertaintySet_mono`,
  `Papers.arxiv_2006_03795.uncertaintySet_eq_univ_of_one_le`,
  `Papers.arxiv_2006_03795.uncertaintySet_eq_empty_of_lt_zero`.
* `Papers.arxiv_2006_03795.kernelLikelihood`,
  `Papers.arxiv_2006_03795.betaDistanceDensity`,
  `Papers.arxiv_2006_03795.betaDistanceDensity_one`,
  `Papers.arxiv_2006_03795.betaDistanceDensity_one_antitone`,
  `Papers.arxiv_2006_03795.truncExpDistanceDensity`,
  `Papers.arxiv_2006_03795.rejectionAcceptedLaw_kernelLikelihood_eq_rejectionTargetMeasure`,
  `Papers.arxiv_2006_03795.rejectionAcceptedLaw_cond_beta_featureKernel_eq`,
  `Papers.arxiv_2006_03795.rejectionAcceptedLaw_cond_truncExp_featureKernel_eq`.

## Source correspondence

* `root.tex` (`arXiv:2006.03795v1`, Section IV.B, lines 267–290):
  * Unnumbered display (line 271): `Papers.arxiv_2006_03795.kernelPseudoMetric`,
    `Papers.arxiv_2006_03795.featureKernel`, and the pseudo-metric theorems.
  * Eq. (7) (line 281): `Papers.arxiv_2006_03795.kernelLikelihood`.
  * Line 283: `Papers.arxiv_2006_03795.betaDistanceDensity` and
    `Papers.arxiv_2006_03795.truncExpDistanceDensity`.
  * Line 284: `Papers.arxiv_2006_03795.uncertaintySet`.
  * Line 286: `Papers.arxiv_2006_03795.mem_normRejectionAcceptEvent_kernelLikelihood_iff`,
    `Papers.arxiv_2006_03795.rejectionAcceptedLaw_kernelLikelihood_eq_rejectionTargetMeasure`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2006_03795

section KernelPseudoMetric

/-- Cosine-similarity kernel pseudo-metric
$d_k(x, y) = \sqrt{1 - \frac{k(x, y)^2}{k(x, x)\,k(y, y)}}$ induced by a real-valued kernel
$k : \alpha \to \alpha \to \mathbb{R}$. -/
noncomputable def kernelPseudoMetric {α : Type*} (k : α → α → ℝ) (x y : α) : ℝ :=
  Real.sqrt (1 - (k x y) ^ 2 / (k x x * k y y))

/-- Definitional unfolding of `Papers.arxiv_2006_03795.kernelPseudoMetric`. -/
theorem kernelPseudoMetric_def {α : Type*} (k : α → α → ℝ) (x y : α) :
    kernelPseudoMetric k x y = Real.sqrt (1 - (k x y) ^ 2 / (k x x * k y y)) := rfl

/-- Finite-dimensional feature-map kernel $k_\Phi(x, y) = \sum_{i \in \iota} \Phi(x)_i \Phi(y)_i$
induced by a feature map $\Phi : \alpha \to \iota \to \mathbb{R}$. -/
def featureKernel {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x y : α) : ℝ :=
  ∑ i : ι, Φ x i * Φ y i

/-- Definitional evaluation of `Papers.arxiv_2006_03795.featureKernel`. -/
@[simp, grind =]
theorem featureKernel_apply {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x y : α) :
    featureKernel Φ x y = ∑ i : ι, Φ x i * Φ y i := rfl

/-- Symmetry $k_\Phi(x, y) = k_\Phi(y, x)$ of the feature-map kernel. -/
theorem featureKernel_symm {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x y : α) :
    featureKernel Φ x y = featureKernel Φ y x := by
  simp only [featureKernel_apply, mul_comm]

/-- Self-kernel formula $k_\Phi(x, x) = \sum_{i \in \iota} \Phi(x)_i^2$. -/
theorem featureKernel_self_eq_sum_sq {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x : α) :
    featureKernel Φ x x = ∑ i : ι, Φ x i ^ 2 := by
  simp only [featureKernel_apply, sq]

/-- Nonnegativity $0 \le k_\Phi(x, x)$ of the self-kernel. -/
theorem featureKernel_self_nonneg {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x : α) :
    0 ≤ featureKernel Φ x x := by
  rw [featureKernel_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Strict positivity $0 < k_\Phi(x, x)$ whenever $\Phi(x) \ne 0$. -/
theorem featureKernel_self_pos {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {x : α}
    (hx : Φ x ≠ 0) : 0 < featureKernel Φ x x := by
  rw [featureKernel_self_eq_sum_sq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm ?_)
  intro hzero
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hzero
  apply hx
  ext i
  exact sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))

private lemma sum_sq_sub_smul_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) (t : ℝ) :
    ∑ i : ι, (v i - t * u i) ^ 2 =
      (∑ i : ι, v i ^ 2) - 2 * t * (∑ i : ι, u i * v i) + t ^ 2 * (∑ i : ι, u i ^ 2) := by
  have hterm : ∀ i : ι, (v i - t * u i) ^ 2 = v i ^ 2 - 2 * t * (u i * v i) + t ^ 2 * u i ^ 2 :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Cauchy–Schwarz inequality $k_\Phi(x, y)^2 \le k_\Phi(x, x)\,k_\Phi(y, y)$ for the
feature-map kernel. -/
theorem featureKernel_sq_le {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x y : α) :
    (featureKernel Φ x y) ^ 2 ≤ featureKernel Φ x x * featureKernel Φ y y := by
  by_cases hx : Φ x = 0
  · simp [featureKernel_apply, hx]
  · have hpos : 0 < featureKernel Φ x x := featureKernel_self_pos hx
    set t : ℝ := featureKernel Φ x y / featureKernel Φ x x
    have hnonneg : 0 ≤ ∑ i : ι, (Φ y i - t * Φ x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [sum_sq_sub_smul_eq, ← featureKernel_self_eq_sum_sq, ← featureKernel_self_eq_sum_sq,
      ← featureKernel_apply] at hnonneg
    have hident :
        featureKernel Φ y y - 2 * t * featureKernel Φ x y + t ^ 2 * featureKernel Φ x x =
          featureKernel Φ y y - (featureKernel Φ x y) ^ 2 / featureKernel Φ x x := by
      dsimp [t]
      field_simp [hpos.ne']
      ring
    rw [hident, sub_nonneg, div_le_iff₀ hpos] at hnonneg
    simpa only [mul_comm] using hnonneg

/-- Equality in Cauchy–Schwarz $k_\Phi(x, y)^2 = k_\Phi(x, x)\,k_\Phi(y, y)$ holds if and only
if $\Phi(y) = c \cdot \Phi(x)$ for some $c \in \mathbb{R}$, provided $\Phi(x) \ne 0$. -/
theorem featureKernel_sq_eq_iff {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {x y : α}
    (hx : Φ x ≠ 0) :
    (featureKernel Φ x y) ^ 2 = featureKernel Φ x x * featureKernel Φ y y ↔
      ∃ c : ℝ, Φ y = c • Φ x := by
  have hpos : 0 < featureKernel Φ x x := featureKernel_self_pos hx
  constructor
  · intro heq
    set t : ℝ := featureKernel Φ x y / featureKernel Φ x x
    have hsum : ∑ i : ι, (Φ y i - t * Φ x i) ^ 2 = 0 := by
      rw [sum_sq_sub_smul_eq, ← featureKernel_self_eq_sum_sq, ← featureKernel_self_eq_sum_sq,
        ← featureKernel_apply]
      have hident :
          featureKernel Φ y y - 2 * t * featureKernel Φ x y + t ^ 2 * featureKernel Φ x x =
            featureKernel Φ y y - (featureKernel Φ x y) ^ 2 / featureKernel Φ x x := by
        dsimp [t]
        field_simp [hpos.ne']
        ring
      rw [hident, heq, mul_div_cancel_left₀ _ hpos.ne', sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum
    refine ⟨t, ?_⟩
    ext i
    have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
    simpa [Pi.smul_apply, smul_eq_mul] using hi
  · rintro ⟨c, hc⟩
    have hxy : featureKernel Φ x y = c * featureKernel Φ x x := by
      simp only [featureKernel_apply, hc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hyy : featureKernel Φ y y = c ^ 2 * featureKernel Φ x x := by
      simp only [featureKernel_apply, hc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hxy, hyy]
    ring

/-- Nonnegativity $0 \le d_k(x, y)$ of the cosine-similarity kernel pseudo-metric. -/
theorem kernelPseudoMetric_nonneg {α : Type*} (k : α → α → ℝ) (x y : α) :
    0 ≤ kernelPseudoMetric k x y := Real.sqrt_nonneg _

/-- Upper bound $d_{k_\Phi}(x, y) \le 1$ for the feature-map kernel whenever $\Phi(x) \ne 0$ and
$\Phi(y) \ne 0$. -/
theorem kernelPseudoMetric_le_one {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {x y : α}
    (hx : Φ x ≠ 0) (hy : Φ y ≠ 0) :
    kernelPseudoMetric (featureKernel Φ) x y ≤ 1 := by
  have hden : 0 ≤ featureKernel Φ x x * featureKernel Φ y y :=
    mul_nonneg (featureKernel_self_pos hx).le (featureKernel_self_pos hy).le
  have hquot : 0 ≤ (featureKernel Φ x y) ^ 2 / (featureKernel Φ x x * featureKernel Φ y y) :=
    div_nonneg (sq_nonneg _) hden
  rw [kernelPseudoMetric_def]
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one

/-- Symmetry $d_k(x, y) = d_k(y, x)$ for any symmetric kernel $k$. -/
theorem kernelPseudoMetric_symm_of_symm {α : Type*} {k : α → α → ℝ}
    (hk : ∀ a b, k a b = k b a) (x y : α) :
    kernelPseudoMetric k x y = kernelPseudoMetric k y x := by
  simp only [kernelPseudoMetric_def, hk x y, mul_comm (k x x) (k y y)]

/-- Symmetry $d_{k_\Phi}(x, y) = d_{k_\Phi}(y, x)$ for the feature-map kernel. -/
theorem kernelPseudoMetric_symm {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (x y : α) :
    kernelPseudoMetric (featureKernel Φ) x y = kernelPseudoMetric (featureKernel Φ) y x :=
  kernelPseudoMetric_symm_of_symm (featureKernel_symm Φ) x y

/-- Self-vanishing $d_{k_\Phi}(x, x) = 0$ whenever $\Phi(x) \ne 0$. -/
theorem kernelPseudoMetric_self {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {x : α}
    (hx : Φ x ≠ 0) :
    kernelPseudoMetric (featureKernel Φ) x x = 0 := by
  have hpos : 0 < featureKernel Φ x x := featureKernel_self_pos hx
  rw [kernelPseudoMetric_def, ← sq, div_self (pow_ne_zero 2 hpos.ne'), sub_self, Real.sqrt_zero]

/-- Zero-distance characterization $d_{k_\Phi}(x, y) = 0 \iff \exists c \in \mathbb{R},\,
\Phi(y) = c \cdot \Phi(x)$ for nonzero feature vectors $\Phi(x) \ne 0$ and $\Phi(y) \ne 0$. -/
theorem kernelPseudoMetric_eq_zero_iff {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {x y : α}
    (hx : Φ x ≠ 0) (hy : Φ y ≠ 0) :
    kernelPseudoMetric (featureKernel Φ) x y = 0 ↔ ∃ c : ℝ, Φ y = c • Φ x := by
  have hden : 0 < featureKernel Φ x x * featureKernel Φ y y :=
    mul_pos (featureKernel_self_pos hx) (featureKernel_self_pos hy)
  have hsub :
      0 ≤ 1 - (featureKernel Φ x y) ^ 2 / (featureKernel Φ x x * featureKernel Φ y y) := by
    rw [sub_nonneg, div_le_one hden]
    exact featureKernel_sq_le Φ x y
  rw [kernelPseudoMetric_def, Real.sqrt_eq_zero hsub, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq hden.ne', featureKernel_sq_eq_iff hx]

/-- Nonzero-scalar scale invariance of $d_{k_\Phi}(x, y)$: replacing $\Phi(x)$ by $a \cdot \Phi(x)$
and $\Phi(y)$ by $b \cdot \Phi(y)$ with $a \ne 0$ and $b \ne 0$ leaves the cosine-similarity
kernel pseudo-metric unchanged. -/
theorem kernelPseudoMetric_scale_invariant {α ι : Type*} [Fintype ι]
    (Φ Ψ : α → ι → ℝ) (x y : α) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : Ψ x = a • Φ x) (hy : Ψ y = b • Φ y) :
    kernelPseudoMetric (featureKernel Ψ) x y = kernelPseudoMetric (featureKernel Φ) x y := by
  have hxy : featureKernel Ψ x y = a * b * featureKernel Φ x y := by
    simp only [featureKernel_apply, hx, hy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hxx : featureKernel Ψ x x = a ^ 2 * featureKernel Φ x x := by
    simp only [featureKernel_apply, hx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hyy : featureKernel Ψ y y = b ^ 2 * featureKernel Φ y y := by
    simp only [featureKernel_apply, hy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [kernelPseudoMetric_def, kernelPseudoMetric_def, hxy, hxx, hyy]
  congr 2
  have hnum : (a * b * featureKernel Φ x y) ^ 2 = (a ^ 2 * b ^ 2) * (featureKernel Φ x y) ^ 2 := by
    ring
  have hden :
      (a ^ 2 * featureKernel Φ x x) * (b ^ 2 * featureKernel Φ y y) =
        (a ^ 2 * b ^ 2) * (featureKernel Φ x x * featureKernel Φ y y) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))]

/-- Concrete witness showing $d_{k_\Phi}$ is a genuine pseudo-metric rather than a metric:
distinct proportional nonzero vectors $\Phi(\mathrm{false}) = (1)$ and $\Phi(\mathrm{true}) = (2)$
have $d_{k_\Phi}(\mathrm{false}, \mathrm{true}) = 0$. -/
theorem exists_ne_kernelPseudoMetric_eq_zero :
    ∃ (Φ : Bool → Fin 1 → ℝ),
      Φ false ≠ 0 ∧ Φ true ≠ 0 ∧ Φ false ≠ Φ true ∧
        kernelPseudoMetric (featureKernel Φ) false true = 0 := by
  let Φ : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 2 else 1
  have hfalse : Φ false ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [Φ] at h0
  have htrue : Φ true ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [Φ] at h0
  have hne : Φ false ≠ Φ true := by
    intro h
    have h0 := congr_fun h 0
    simp [Φ] at h0
  have hprop : Φ true = (2 : ℝ) • Φ false := by
    ext i
    simp [Φ]
  refine ⟨Φ, hfalse, htrue, hne, ?_⟩
  exact (kernelPseudoMetric_eq_zero_iff hfalse htrue).mpr ⟨2, hprop⟩

/-- Entries $(P_u)_{i,j} = \frac{u_i u_j}{\sum_{l \in \iota} u_l^2}$ of the orthogonal rank-$1$
projector onto $\mathrm{span}\{u\}$ for $u : \iota \to \mathbb{R}$. -/
noncomputable def unitRankOneProj {ι : Type*} [Fintype ι] (u : ι → ℝ) (i j : ι) : ℝ :=
  (u i * u j) / (∑ l : ι, u l ^ 2)

/-- Definitional evaluation of `Papers.arxiv_2006_03795.unitRankOneProj`. -/
@[simp, grind =]
theorem unitRankOneProj_apply {ι : Type*} [Fintype ι] (u : ι → ℝ) (i j : ι) :
    unitRankOneProj u i j = (u i * u j) / (∑ l : ι, u l ^ 2) := rfl

private lemma sum_sq_unitRankOneProj {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : ∑ l : ι, u l ^ 2 ≠ 0) :
    ∑ i : ι, ∑ j : ι, (unitRankOneProj u i j) ^ 2 = 1 := by
  have hterm : ∀ i j : ι,
      (unitRankOneProj u i j) ^ 2 = (u i ^ 2 * u j ^ 2) / (∑ l : ι, u l ^ 2) ^ 2 := by
    intro i j
    rw [unitRankOneProj_apply, div_pow]
    congr 1
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  exact div_self (pow_ne_zero 2 hu)

private lemma sum_mul_unitRankOneProj {ι : Type*} [Fintype ι] {u v : ι → ℝ} :
    ∑ i : ι, ∑ j : ι, unitRankOneProj u i j * unitRankOneProj v i j =
      (∑ i : ι, u i * v i) ^ 2 / ((∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2)) := by
  have hterm : ∀ i j : ι,
      unitRankOneProj u i j * unitRankOneProj v i j =
        ((u i * v i) * (u j * v j)) / ((∑ l : ι, u l ^ 2) * (∑ l : ι, v l ^ 2)) := by
    intro i j
    simp only [unitRankOneProj_apply, div_mul_div_comm]
    congr 1
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]

/-- Frobenius-norm squared identity for the difference of two rank-$1$ orthogonal projectors:
$\sum_{i, j} (P_u(i, j) - P_v(i, j))^2 =
2\left(1 - \frac{(\sum_i u_i v_i)^2}{(\sum_i u_i^2)(\sum_i v_i^2)}\right)$
for nonzero vectors $u, v : \iota \to \mathbb{R}$. -/
theorem sum_sq_sub_unitRankOneProj {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∑ l : ι, u l ^ 2 ≠ 0) (hv : ∑ l : ι, v l ^ 2 ≠ 0) :
    ∑ i : ι, ∑ j : ι, (unitRankOneProj u i j - unitRankOneProj v i j) ^ 2 =
      2 * (1 - (∑ i : ι, u i * v i) ^ 2 / ((∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2))) := by
  have hexp : ∀ i j : ι,
      (unitRankOneProj u i j - unitRankOneProj v i j) ^ 2 =
        (unitRankOneProj u i j) ^ 2 - 2 * (unitRankOneProj u i j * unitRankOneProj v i j) +
          (unitRankOneProj v i j) ^ 2 := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sq_unitRankOneProj hu, sum_sq_unitRankOneProj hv, sum_mul_unitRankOneProj]
  ring

private lemma frobenius_unitRankOneProj_eq_sqrt_two_mul {α ι : Type*} [Fintype ι]
    {Φ : α → ι → ℝ} {x y : α} (hx : Φ x ≠ 0) (hy : Φ y ≠ 0) :
    (∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
        |unitRankOneProj (Φ x) p.1 p.2 - unitRankOneProj (Φ y) p.1 p.2| ^ (2 : ℝ)) ^
      (1 / (2 : ℝ)) =
      Real.sqrt 2 * kernelPseudoMetric (featureKernel Φ) x y := by
  have hsum_eq :
      (∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
        |unitRankOneProj (Φ x) p.1 p.2 - unitRankOneProj (Φ y) p.1 p.2| ^ (2 : ℝ)) =
      2 * (1 - (featureKernel Φ x y) ^ 2 / (featureKernel Φ x x * featureKernel Φ y y)) := by
    rw [Finset.sum_product]
    have hrpow : ∀ i j : ι,
        |unitRankOneProj (Φ x) i j - unitRankOneProj (Φ y) i j| ^ (2 : ℝ) =
          (unitRankOneProj (Φ x) i j - unitRankOneProj (Φ y) i j) ^ 2 := by
      intro i j
      rw [Real.rpow_two, sq_abs]
    simp_rw [hrpow]
    have hnx : ∑ l : ι, Φ x l ^ 2 ≠ 0 := by
      rw [← featureKernel_self_eq_sum_sq]
      exact (featureKernel_self_pos hx).ne'
    have hny : ∑ l : ι, Φ y l ^ 2 ≠ 0 := by
      rw [← featureKernel_self_eq_sum_sq]
      exact (featureKernel_self_pos hy).ne'
    rw [sum_sq_sub_unitRankOneProj hnx hny, featureKernel_self_eq_sum_sq,
      featureKernel_self_eq_sum_sq, featureKernel_apply]
  rw [hsum_eq, ← Real.sqrt_eq_rpow, kernelPseudoMetric_def, Real.sqrt_mul (by norm_num)]

/-- Triangle inequality $d_{k_\Phi}(x, z) \le d_{k_\Phi}(x, y) + d_{k_\Phi}(y, z)$ for the
cosine-similarity kernel pseudo-metric induced by a finite-dimensional feature map $\Phi$,
for all $x, y, z$ with $\Phi(x) \ne 0$, $\Phi(y) \ne 0$, and $\Phi(z) \ne 0$. -/
theorem kernelPseudoMetric_triangle {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) {x y z : α}
    (hx : Φ x ≠ 0) (hy : Φ y ≠ 0) (hz : Φ z ≠ 0) :
    kernelPseudoMetric (featureKernel Φ) x z ≤
      kernelPseudoMetric (featureKernel Φ) x y + kernelPseudoMetric (featureKernel Φ) y z := by
  let S : Finset (ι × ι) := Finset.univ ×ˢ Finset.univ
  let f : ι × ι → ℝ := fun p ↦ unitRankOneProj (Φ x) p.1 p.2 - unitRankOneProj (Φ y) p.1 p.2
  let g : ι × ι → ℝ := fun p ↦ unitRankOneProj (Φ y) p.1 p.2 - unitRankOneProj (Φ z) p.1 p.2
  have hfg : ∀ p : ι × ι,
      f p + g p = unitRankOneProj (Φ x) p.1 p.2 - unitRankOneProj (Φ z) p.1 p.2 := fun p ↦ by
    simp [f, g]
  have hmink := Real.Lp_add_le S (f := f) (g := g) (p := 2) (by norm_num)
  simp_rw [hfg] at hmink
  have hxz := frobenius_unitRankOneProj_eq_sqrt_two_mul hx hz
  have hxy := frobenius_unitRankOneProj_eq_sqrt_two_mul hx hy
  have hyz := frobenius_unitRankOneProj_eq_sqrt_two_mul hy hz
  change
      (∑ p ∈ S, |unitRankOneProj (Φ x) p.1 p.2 - unitRankOneProj (Φ z) p.1 p.2| ^ (2 : ℝ)) ^
        (1 / (2 : ℝ)) =
        Real.sqrt 2 * kernelPseudoMetric (featureKernel Φ) x z at hxz
  change (∑ p ∈ S, |f p| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt 2 * kernelPseudoMetric (featureKernel Φ) x y at hxy
  change (∑ p ∈ S, |g p| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt 2 * kernelPseudoMetric (featureKernel Φ) y z at hyz
  rw [hxz, hxy, hyz, ← mul_add] at hmink
  exact le_of_mul_le_mul_left hmink (Real.sqrt_pos.mpr (by norm_num))

end KernelPseudoMetric

section UncertaintySets

/-- Kernel-metric uncertainty set $\Delta = \{K \mid d_k(K, K_0) \le r\}$ of radius $r$ centered
at a nominal operator $K_0$. -/
def uncertaintySet {α : Type*} (k : α → α → ℝ) (K₀ : α) (r : ℝ) : Set α :=
  {K | kernelPseudoMetric k K K₀ ≤ r}

/-- Membership characterization for `Papers.arxiv_2006_03795.uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet {α : Type*} {k : α → α → ℝ} {K₀ K : α} {r : ℝ} :
    K ∈ uncertaintySet k K₀ r ↔ kernelPseudoMetric k K K₀ ≤ r := Iff.rfl

/-- Center containment $K_0 \in \Delta(k_\Phi, K_0, r)$ whenever $\Phi(K_0) \ne 0$ and $0 \le r$. -/
theorem mem_uncertaintySet_self {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {K₀ : α}
    (hK₀ : Φ K₀ ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    K₀ ∈ uncertaintySet (featureKernel Φ) K₀ r := by
  rw [mem_uncertaintySet, kernelPseudoMetric_self hK₀]
  exact hr

/-- Radius monotonicity $\Delta(k, K_0, r_1) \subseteq \Delta(k, K_0, r_2)$ for $r_1 \le r_2$. -/
theorem uncertaintySet_mono {α : Type*} (k : α → α → ℝ) (K₀ : α) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    uncertaintySet k K₀ r₁ ⊆ uncertaintySet k K₀ r₂ :=
  fun _ hK ↦ le_trans hK hr

/-- Full-space saturation $\Delta(k_\Phi, K_0, r) = \mathrm{univ}$ for $r \ge 1$ when $\Phi$ is
everywhere nonzero. -/
theorem uncertaintySet_eq_univ_of_one_le {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ}
    (hΦ : ∀ K, Φ K ≠ 0) (K₀ : α) {r : ℝ} (hr : 1 ≤ r) :
    uncertaintySet (featureKernel Φ) K₀ r = univ := by
  ext K
  simp only [mem_uncertaintySet, mem_univ, iff_true]
  exact (kernelPseudoMetric_le_one (hΦ K) (hΦ K₀)).trans hr

/-- Emptiness $\Delta(k, K_0, r) = \emptyset$ whenever $r < 0$. -/
theorem uncertaintySet_eq_empty_of_lt_zero {α : Type*} (k : α → α → ℝ) (K₀ : α) {r : ℝ}
    (hr : r < 0) :
    uncertaintySet k K₀ r = ∅ := by
  ext K
  simp only [mem_uncertaintySet, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hr (kernelPseudoMetric_nonneg k K K₀)

/-- Symmetry $K \in \Delta(k_\Phi, K_0, r) \iff K_0 \in \Delta(k_\Phi, K, r)$ for the feature-map
kernel. -/
theorem uncertaintySet_symm {α ι : Type*} [Fintype ι] (Φ : α → ι → ℝ) (K₀ K : α) (r : ℝ) :
    K ∈ uncertaintySet (featureKernel Φ) K₀ r ↔ K₀ ∈ uncertaintySet (featureKernel Φ) K r := by
  simp only [mem_uncertaintySet, kernelPseudoMetric_symm]

/-- Triangle-inequality containment for uncertainty sets under the feature-map kernel. -/
theorem mem_uncertaintySet_trans {α ι : Type*} [Fintype ι] {Φ : α → ι → ℝ} {K₀ K₁ K₂ : α}
    (hK₀ : Φ K₀ ≠ 0) (hK₁ : Φ K₁ ≠ 0) (hK₂ : Φ K₂ ≠ 0) {r₁ r₂ : ℝ}
    (h₁ : K₁ ∈ uncertaintySet (featureKernel Φ) K₀ r₁)
    (h₂ : K₂ ∈ uncertaintySet (featureKernel Φ) K₁ r₂) :
    K₂ ∈ uncertaintySet (featureKernel Φ) K₀ (r₁ + r₂) := by
  rw [mem_uncertaintySet] at h₁ h₂ ⊢
  exact (kernelPseudoMetric_triangle Φ hK₂ hK₁ hK₀).trans (add_comm r₂ r₁ ▸ add_le_add h₂ h₁)

end UncertaintySets

section LikelihoodAndDensities

/-- Kernel-metric likelihood $\mathcal{L}(K \mid K_0) = p_D(d_k(K, K_0))$ induced by a distance
density $p_D : \mathbb{R} \to \mathbb{R}$ and kernel pseudo-metric $d_k$. -/
noncomputable def kernelLikelihood {α : Type*} (p_D : ℝ → ℝ) (k : α → α → ℝ) (K₀ K : α) : ℝ :=
  p_D (kernelPseudoMetric k K K₀)

/-- Definitional evaluation of `Papers.arxiv_2006_03795.kernelLikelihood`. -/
@[simp, grind =]
theorem kernelLikelihood_apply {α : Type*} (p_D : ℝ → ℝ) (k : α → α → ℝ) (K₀ K : α) :
    kernelLikelihood p_D k K₀ K = p_D (kernelPseudoMetric k K K₀) := rfl

/-- Measurability of $K \mapsto d_k(K, K_0)$ when $K \mapsto k(K, K_0)$ and $K \mapsto k(K, K)$
are measurable. -/
theorem measurable_kernelPseudoMetric {α : Type*} [MeasurableSpace α] {k : α → α → ℝ} (K₀ : α)
    (hk₁ : Measurable fun K ↦ k K K₀) (hk₂ : Measurable fun K ↦ k K K) :
    Measurable fun K ↦ kernelPseudoMetric k K K₀ :=
  Real.continuous_sqrt.measurable.comp
    (measurable_const.sub ((hk₁.pow_const 2).div (hk₂.mul measurable_const)))

/-- Measurability of $K \mapsto d_{k_\Phi}(K, K_0)$ when $\Phi$ is measurable. -/
theorem measurable_kernelPseudoMetric_featureKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {Φ : α → ι → ℝ} (hΦ : Measurable Φ) (K₀ : α) :
    Measurable fun K ↦ kernelPseudoMetric (featureKernel Φ) K K₀ := by
  refine measurable_kernelPseudoMetric K₀ ?_ ?_
  · simp only [featureKernel_apply]
    fun_prop
  · simp only [featureKernel_apply]
    fun_prop

/-- Measurability of the kernel likelihood $K \mapsto \mathcal{L}(K \mid K_0)$ when $p_D$ and
$K \mapsto d_k(K, K_0)$ are measurable. -/
theorem measurable_kernelLikelihood {α : Type*} [MeasurableSpace α] {p_D : ℝ → ℝ}
    {k : α → α → ℝ} {K₀ : α} (hp : Measurable p_D)
    (hd : Measurable fun K ↦ kernelPseudoMetric k K K₀) :
    Measurable (kernelLikelihood p_D k K₀) :=
  hp.comp hd

/-- Beta distance density
$p_D(d) = \frac{1}{\mathrm{B}(\alpha, \beta)} d^{\alpha - 1}(1 - d)^{\beta - 1}
\mathbf{1}_{[0, 1]}(d)$ supported on $[0, 1]$. -/
noncomputable def betaDistanceDensity (α β d : ℝ) : ℝ :=
  if d ∈ Icc (0 : ℝ) 1 then
    (1 / ProbabilityTheory.beta α β) * d ^ (α - 1) * (1 - d) ^ (β - 1)
  else
    0

/-- Off-support vanishing $p_D(d) = 0$ for $d \notin [0, 1]$ of
`Papers.arxiv_2006_03795.betaDistanceDensity`. -/
theorem betaDistanceDensity_eq_zero_of_notMem {α β d : ℝ} (hd : d ∉ Icc (0 : ℝ) 1) :
    betaDistanceDensity α β d = 0 := by
  rw [betaDistanceDensity, ite_eq_right hd]

/-- On-support formula for `Papers.arxiv_2006_03795.betaDistanceDensity` on $[0, 1]$. -/
theorem betaDistanceDensity_of_mem {α β d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    betaDistanceDensity α β d =
      (1 / ProbabilityTheory.beta α β) * d ^ (α - 1) * (1 - d) ^ (β - 1) := by
  rw [betaDistanceDensity, ite_eq_left hd]

/-- Nonnegativity $0 \le \mathrm{betaDistanceDensity}\,\alpha\,\beta\,d$ everywhere on
$\mathbb{R}$ when $\alpha > 0$ and $\beta > 0$. -/
theorem betaDistanceDensity_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (d : ℝ) :
    0 ≤ betaDistanceDensity α β d := by
  rw [betaDistanceDensity]
  split_ifs with hd
  · refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg hd.1 _))
      (Real.rpow_nonneg (sub_nonneg.mpr hd.2) _)
    exact one_div_nonneg.mpr (ProbabilityTheory.beta_pos hα hβ).le
  · exact le_rfl

/-- Measurability of `Papers.arxiv_2006_03795.betaDistanceDensity`. -/
@[fun_prop]
theorem measurable_betaDistanceDensity (α β : ℝ) : Measurable (betaDistanceDensity α β) := by
  unfold betaDistanceDensity
  exact Measurable.ite measurableSet_Icc (by fun_prop) (by fun_prop)

/-- Agreement of `Papers.arxiv_2006_03795.betaDistanceDensity` with Mathlib's
`ProbabilityTheory.betaPDFReal` Lebesgue almost everywhere on $\mathbb{R}$. -/
theorem betaDistanceDensity_eq_betaPDFReal_ae (α β : ℝ) :
    betaDistanceDensity α β =ᵐ[volume] ProbabilityTheory.betaPDFReal α β := by
  have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
    (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun d hd ↦ ?_) hnull
  simp only [mem_ofPred_eq, betaDistanceDensity, ProbabilityTheory.betaPDFReal, mem_Icc] at hd
  simp only [mem_insert_iff, mem_singleton_iff]
  by_contra hne
  push Not at hne
  by_cases hd0 : d ≤ 0
  · have hlt : d < 0 := lt_of_le_of_ne hd0 hne.1
    simp [hlt.not_ge, hlt.not_gt] at hd
  · push Not at hd0
    by_cases hd1 : 1 ≤ d
    · have hgt : 1 < d := lt_of_le_of_ne hd1 (Ne.symm hne.2)
      simp [hgt.not_ge, hgt.not_gt] at hd
    · push Not at hd1
      simp [hd0.le, hd1.le, hd0, hd1] at hd

/-- Total Lebesgue integral $\int_{\mathbb{R}} \mathrm{betaDistanceDensity}\,\alpha\,\beta\,d\,
\mathrm{d}d = 1$ for $\alpha > 0$ and $\beta > 0$. -/
theorem integral_betaDistanceDensity_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ d : ℝ, betaDistanceDensity α β d = 1 := by
  have hlint : ∫⁻ d : ℝ, ENNReal.ofReal (betaDistanceDensity α β d) = 1 := by
    have hae : (fun d : ℝ ↦ ENNReal.ofReal (betaDistanceDensity α β d)) =ᵐ[volume]
        ProbabilityTheory.betaPDF α β :=
      (betaDistanceDensity_eq_betaPDFReal_ae α β).mono fun d hd ↦ by
        dsimp only
        rw [ProbabilityTheory.betaPDF, hd]
    rw [lintegral_congr_ae hae, ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (betaDistanceDensity_nonneg hα hβ))
    (measurable_betaDistanceDensity α β).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Beta function identity $\mathrm{B}(1, \beta) = 1 / \beta$ for $\beta > 0$. -/
theorem beta_one_right {β : ℝ} (hβ : 0 < β) : ProbabilityTheory.beta 1 β = 1 / β := by
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul, add_comm 1 β, Real.Gamma_add_one hβ.ne']
  field_simp [hβ.ne', hGβ]

/-- Specialization $\alpha = 1$ of `Papers.arxiv_2006_03795.betaDistanceDensity`:
$\mathrm{betaDistanceDensity}\,1\,\beta\,d = \beta (1 - d)^{\beta - 1}$ for all
$d \in [0, 1]$ and $\beta > 0$. -/
theorem betaDistanceDensity_one {β : ℝ} (hβ : 0 < β) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    betaDistanceDensity 1 β d = β * (1 - d) ^ (β - 1) := by
  rw [betaDistanceDensity_of_mem hd, beta_one_right hβ, one_div_one_div, sub_self, Real.rpow_zero,
    mul_one]

/-- Value at $d = 0$ for $\alpha = 1$: $\mathrm{betaDistanceDensity}\,1\,\beta\,0 = \beta$. -/
theorem betaDistanceDensity_one_zero {β : ℝ} (hβ : 0 < β) :
    betaDistanceDensity 1 β 0 = β := by
  rw [betaDistanceDensity_one hβ ⟨le_rfl, zero_le_one⟩, sub_zero, Real.one_rpow, mul_one]

/-- Monotonicity (antitonicity) of $d \mapsto \mathrm{betaDistanceDensity}\,1\,\beta\,d$ on
$[0, 1]$ whenever $\beta \ge 1$. -/
theorem betaDistanceDensity_one_antitone {β : ℝ} (hβ : 1 ≤ β) :
    AntitoneOn (betaDistanceDensity 1 β) (Icc (0 : ℝ) 1) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  intro d₁ hd₁ d₂ hd₂ hle
  rw [betaDistanceDensity_one hβpos hd₁, betaDistanceDensity_one hβpos hd₂]
  refine mul_le_mul_of_nonneg_left ?_ hβpos.le
  exact Real.rpow_le_rpow (sub_nonneg.mpr hd₂.2) (sub_le_sub_left hle 1) (sub_nonneg.mpr hβ)

/-- Global upper bound $\mathrm{betaDistanceDensity}\,1\,\beta\,d \le \beta$ for all
$d \in \mathbb{R}$ when $\beta \ge 1$. -/
theorem betaDistanceDensity_one_le {β : ℝ} (hβ : 1 ≤ β) (d : ℝ) :
    betaDistanceDensity 1 β d ≤ β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  by_cases hd : d ∈ Icc (0 : ℝ) 1
  · calc betaDistanceDensity 1 β d
        ≤ betaDistanceDensity 1 β 0 :=
          betaDistanceDensity_one_antitone hβ ⟨le_rfl, zero_le_one⟩ hd hd.1
      _ = β := betaDistanceDensity_one_zero hβpos
  · rw [betaDistanceDensity_eq_zero_of_notMem hd]
    exact hβpos.le

/-- Envelope validity of $M = \beta$ for `Papers.arxiv_2006_03795.betaDistanceDensity 1 β` on
$[0, 1]$ (and on $\mathbb{R}$) whenever $\beta \ge 1$. -/
theorem isRejectionEnvelope_betaDistanceDensity_one {β : ℝ} (hβ : 1 ≤ β) :
    ProbabilityTheory.IsRejectionEnvelope univ (betaDistanceDensity 1 β) β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  refine ⟨hβpos, fun d _ ↦ ?_⟩
  rw [abs_of_nonneg (betaDistanceDensity_nonneg zero_lt_one hβpos d)]
  exact betaDistanceDensity_one_le hβ d

/-- Truncated exponential distance density on $[0, 1]$ with rate $r > 0$, vanishing outside
$[0, 1]$: $p_D(d) = \frac{r}{1 - e^{-r}} e^{-r d} \mathbf{1}_{[0, 1]}(d)$. -/
noncomputable def truncExpDistanceDensity (r d : ℝ) : ℝ :=
  if d ∈ Icc (0 : ℝ) 1 then
    (r / (1 - Real.exp (-r))) * Real.exp (-r * d)
  else
    0

/-- Off-support vanishing $p_D(d) = 0$ for $d \notin [0, 1]$ of
`Papers.arxiv_2006_03795.truncExpDistanceDensity`. -/
theorem truncExpDistanceDensity_eq_zero_of_notMem {r d : ℝ} (hd : d ∉ Icc (0 : ℝ) 1) :
    truncExpDistanceDensity r d = 0 := by
  rw [truncExpDistanceDensity, ite_eq_right hd]

/-- On-support formula for `Papers.arxiv_2006_03795.truncExpDistanceDensity` on $[0, 1]$. -/
theorem truncExpDistanceDensity_of_mem {r d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    truncExpDistanceDensity r d = (r / (1 - Real.exp (-r))) * Real.exp (-r * d) := by
  rw [truncExpDistanceDensity, ite_eq_left hd]

private lemma one_sub_exp_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))

/-- Nonnegativity $0 \le \mathrm{truncExpDistanceDensity}\,r\,d$ everywhere on $\mathbb{R}$
when $r > 0$. -/
theorem truncExpDistanceDensity_nonneg {r : ℝ} (hr : 0 < r) (d : ℝ) :
    0 ≤ truncExpDistanceDensity r d := by
  rw [truncExpDistanceDensity]
  split_ifs with hd
  · exact mul_nonneg (div_nonneg hr.le (one_sub_exp_neg_pos hr).le) (Real.exp_nonneg _)
  · exact le_rfl

/-- Measurability of `Papers.arxiv_2006_03795.truncExpDistanceDensity`. -/
@[fun_prop]
theorem measurable_truncExpDistanceDensity (r : ℝ) : Measurable (truncExpDistanceDensity r) := by
  unfold truncExpDistanceDensity
  exact Measurable.ite measurableSet_Icc (by fun_prop) (by fun_prop)

/-- Monotonicity (antitonicity) of $d \mapsto \mathrm{truncExpDistanceDensity}\,r\,d$ on
$[0, 1]$ for $r > 0$. -/
theorem truncExpDistanceDensity_antitone {r : ℝ} (hr : 0 < r) :
    AntitoneOn (truncExpDistanceDensity r) (Icc (0 : ℝ) 1) := by
  intro d₁ hd₁ d₂ hd₂ hle
  rw [truncExpDistanceDensity_of_mem hd₁, truncExpDistanceDensity_of_mem hd₂]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (div_nonneg hr.le (one_sub_exp_neg_pos hr).le)
  nlinarith

/-- Global upper bound $\mathrm{truncExpDistanceDensity}\,r\,d \le \frac{r}{1 - e^{-r}}$ for
all $d \in \mathbb{R}$ when $r > 0$. -/
theorem truncExpDistanceDensity_le {r : ℝ} (hr : 0 < r) (d : ℝ) :
    truncExpDistanceDensity r d ≤ r / (1 - Real.exp (-r)) := by
  by_cases hd : d ∈ Icc (0 : ℝ) 1
  · calc truncExpDistanceDensity r d
        ≤ truncExpDistanceDensity r 0 :=
          truncExpDistanceDensity_antitone hr ⟨le_rfl, zero_le_one⟩ hd hd.1
      _ = r / (1 - Real.exp (-r)) := by
          rw [truncExpDistanceDensity_of_mem ⟨le_rfl, zero_le_one⟩, mul_zero, Real.exp_zero,
            mul_one]
  · rw [truncExpDistanceDensity_eq_zero_of_notMem hd]
    exact div_nonneg hr.le (one_sub_exp_neg_pos hr).le

/-- Total Lebesgue integral $\int_{\mathbb{R}} \mathrm{truncExpDistanceDensity}\,r\,d\,
\mathrm{d}d = 1$ for $r > 0$. -/
theorem integral_truncExpDistanceDensity_eq_one {r : ℝ} (hr : 0 < r) :
    ∫ d : ℝ, truncExpDistanceDensity r d = 1 := by
  have hc_ne : 1 - Real.exp (-r) ≠ 0 := (one_sub_exp_neg_pos hr).ne'
  have hsupp : truncExpDistanceDensity r =
      (Icc (0 : ℝ) 1).indicator fun d ↦ (r / (1 - Real.exp (-r))) * Real.exp (-r * d) := by
    ext d
    by_cases hd : d ∈ Icc (0 : ℝ) 1
    · rw [truncExpDistanceDensity_of_mem hd, indicator_of_mem hd]
    · rw [truncExpDistanceDensity_eq_zero_of_notMem hd, indicator_of_notMem hd]
  rw [hsupp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun d ↦ -(1 / (1 - Real.exp (-r))) * Real.exp (-r * d)
  have hderiv : ∀ d ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((r / (1 - Real.exp (-r))) * Real.exp (-r * d)) d := by
    intro d _
    have h1 : HasDerivAt (fun x : ℝ ↦ -r * x) (-r) d := by
      simpa using (hasDerivAt_id d).const_mul (-r)
    convert (h1.exp.const_mul (-(1 / (1 - Real.exp (-r))))) using 1
    field_simp [hc_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
    (by fun_prop) 0 1)]
  dsimp [F]
  rw [mul_zero, Real.exp_zero, mul_one]
  field_simp [hc_ne]
  ring

/-- Envelope validity of $M = \frac{r}{1 - e^{-r}}$ for
`Papers.arxiv_2006_03795.truncExpDistanceDensity r` whenever $r > 0$. -/
theorem isRejectionEnvelope_truncExpDistanceDensity {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.IsRejectionEnvelope univ (truncExpDistanceDensity r)
      (r / (1 - Real.exp (-r))) := by
  refine ⟨div_pos hr (one_sub_exp_neg_pos hr), fun d _ ↦ ?_⟩
  rw [abs_of_nonneg (truncExpDistanceDensity_nonneg hr d)]
  exact truncExpDistanceDensity_le hr d

end LikelihoodAndDensities

section RejectionSampling

/-- Pointwise envelope transfer from a distance density $p_D$ on $[0, 1]$ to the kernel
likelihood $\mathcal{L}(K \mid K_0) = p_D(d_k(K, K_0))$ on any domain $\Omega$ where
$d_k(K, K_0) \in [0, 1]$. -/
theorem isRejectionEnvelope_kernelLikelihood {α : Type*} {p_D : ℝ → ℝ} {k : α → α → ℝ}
    {K₀ : α} {Ω : Set α} {M : ℝ} (hp : ProbabilityTheory.IsRejectionEnvelope (Icc (0 : ℝ) 1) p_D M)
    (hd : ∀ K ∈ Ω, kernelPseudoMetric k K K₀ ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsRejectionEnvelope Ω (kernelLikelihood p_D k K₀) M :=
  ⟨hp.1, fun K hK ↦ hp.2 (kernelPseudoMetric k K K₀) (hd K hK)⟩

/-- Normalized acceptance-event equivalence for the paper's threshold condition
$u \le c\,\mathcal{L}(K \mid K_0)$ with $c > 0$ and envelope $M = c^{-1}$:
$(K, u) \in \mathcal{A}_{\mathrm{norm}}(\mathcal{L}(\cdot \mid K_0), c^{-1}) \iff
0 \le u \le 1 \text{ and } u \le c\,\mathcal{L}(K \mid K_0)$ whenever
$\mathcal{L}(K \mid K_0) \ge 0$. -/
theorem mem_normRejectionAcceptEvent_kernelLikelihood_iff {α : Type*} {p_D : ℝ → ℝ}
    {k : α → α → ℝ} {K₀ K : α} {c u : ℝ} (hc : 0 < c)
    (hL : 0 ≤ kernelLikelihood p_D k K₀ K) :
    (K, u) ∈ ProbabilityTheory.normRejectionAcceptEvent (kernelLikelihood p_D k K₀) c⁻¹ ↔
      0 ≤ u ∧ u ≤ 1 ∧ u ≤ c * kernelLikelihood p_D k K₀ K := by
  rw [ProbabilityTheory.mem_normRejectionAcceptEvent, abs_of_nonneg hL, inv_mul_le_iff₀ hc]

/-- Strict versus non-strict acceptance slice equivalence under $\mathrm{Unif}(0, 1)$:
$\mathrm{Unif}(0, 1)(\{u \mid 0 \le u \le 1 \text{ and } u < c\,\mathcal{L}(K \mid K_0)\}) =
\mathrm{Unif}(0, 1)(\{u \mid (K, u) \in \mathcal{A}_{\mathrm{norm}}(\mathcal{L}(\cdot \mid K_0),
c^{-1})\})$ for $c > 0$ and $\mathcal{L}(K \mid K_0) \ge 0$. -/
theorem uniformMeasure_strict_accept_eq_normRejectionAcceptEvent_slice {α : Type*}
    {p_D : ℝ → ℝ} {k : α → α → ℝ} {K₀ K : α} {c : ℝ} (hc : 0 < c)
    (hL0 : 0 ≤ kernelLikelihood p_D k K₀ K) :
    TauCeti.Probability.uniformMeasure 0 1
        {u : ℝ | 0 ≤ u ∧ u ≤ 1 ∧ u < c * kernelLikelihood p_D k K₀ K} =
      TauCeti.Probability.uniformMeasure 0 1
        {u : ℝ | (K, u) ∈
          ProbabilityTheory.normRejectionAcceptEvent (kernelLikelihood p_D k K₀) c⁻¹} := by
  let S_lt : Set ℝ := {u : ℝ | 0 ≤ u ∧ u ≤ 1 ∧ u < c * kernelLikelihood p_D k K₀ K}
  let S_le : Set ℝ :=
    {u : ℝ | (K, u) ∈ ProbabilityTheory.normRejectionAcceptEvent (kernelLikelihood p_D k K₀) c⁻¹}
  have hsub : S_lt ⊆ S_le := by
    intro u hu
    rw [mem_ofPred_eq, mem_normRejectionAcceptEvent_kernelLikelihood_iff hc hL0]
    exact ⟨hu.1, hu.2.1, hu.2.2.le⟩
  have hdiff : S_le \ S_lt ⊆ {c * kernelLikelihood p_D k K₀ K} := by
    intro u ⟨hu_le, hu_not_lt⟩
    rw [mem_ofPred_eq, mem_normRejectionAcceptEvent_kernelLikelihood_iff hc hL0] at hu_le
    rw [mem_ofPred_eq] at hu_not_lt
    rw [mem_singleton_iff]
    by_contra hne
    exact hu_not_lt ⟨hu_le.1, hu_le.2.1, lt_of_le_of_ne hu_le.2.2 hne⟩
  have hnull : TauCeti.Probability.uniformMeasure 0 1 (S_le \ S_lt) = 0 :=
    measure_mono_null hdiff (ProbabilityTheory.uniformMeasure_singleton 0 1 _)
  have hunion_eq :
      TauCeti.Probability.uniformMeasure 0 1 (S_lt ∪ (S_le \ S_lt)) =
        TauCeti.Probability.uniformMeasure 0 1 S_lt :=
    le_antisymm ((measure_union_le S_lt (S_le \ S_lt)).trans (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  rw [← hunion_eq, Set.union_sdiff_cancel hsub]

/-- Von Neumann rejection sampling exactness for the kernel likelihood
$\mathcal{L}(\cdot \mid K_0)$: for any proposal measure $\nu$, measurable distance density
$p_D$, measurable pseudo-metric $K \mapsto d_k(K, K_0)$, and $\nu$-almost-everywhere envelope
$M$, the accepted sample law equals the normalized target measure
$\pi_{\nu, |\mathcal{L}(\cdot \mid K_0)|}$. -/
theorem rejectionAcceptedLaw_kernelLikelihood_eq_rejectionTargetMeasure {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {p_D : ℝ → ℝ} {k : α → α → ℝ} {K₀ : α} {M : ℝ}
    (hp : Measurable p_D) (hd : Measurable fun K ↦ kernelPseudoMetric k K K₀)
    (hEnv : ProbabilityTheory.IsAERejectionEnvelope ν (kernelLikelihood p_D k K₀) M) :
    ProbabilityTheory.rejectionAcceptedLaw ν (kernelLikelihood p_D k K₀) M =
      ProbabilityTheory.rejectionTargetMeasure ν (kernelLikelihood p_D k K₀) :=
  ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure
    (measurable_kernelLikelihood hp hd) hEnv

/-- Von Neumann rejection sampling exactness under a uniform domain proposal
$\mu[\cdot \mid \Omega]$: when $0 < \mu(\Omega) < \infty$, $M$ is an envelope for $p_D$ on
$[0, 1]$, and $d_k(K, K_0) \in [0, 1]$ for all $K \in \Omega$, the accepted sample law equals
the normalized target measure on $\mu|_{\Omega}$. -/
theorem rejectionAcceptedLaw_cond_kernelLikelihood_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} {p_D : ℝ → ℝ} {k : α → α → ℝ} {K₀ : α} {M : ℝ}
    (hΩ : MeasurableSet Ω) (hp : Measurable p_D)
    (hd_meas : Measurable fun K ↦ kernelPseudoMetric k K K₀)
    (hpos : 0 < μ Ω) (htop : μ Ω ≠ ⊤)
    (hEnv : ProbabilityTheory.IsRejectionEnvelope (Icc (0 : ℝ) 1) p_D M)
    (hd_range : ∀ K ∈ Ω, kernelPseudoMetric k K K₀ ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.rejectionAcceptedLaw (μ[|Ω]) (kernelLikelihood p_D k K₀) M =
      ProbabilityTheory.rejectionTargetMeasure (μ.restrict Ω) (kernelLikelihood p_D k K₀) :=
  ProbabilityTheory.rejectionAcceptedLaw_cond_eq_rejectionTargetMeasure_restrict
    hΩ (measurable_kernelLikelihood hp hd_meas) hpos htop
    (isRejectionEnvelope_kernelLikelihood hEnv hd_range)

/-- End-to-end rejection sampling exactness for the feature-map kernel $k_\Phi$ with the
$\mathrm{Beta}(1, \beta)$ ($\beta \ge 1$) distance density and envelope $M = \beta$ under a
uniform proposal $\mu[\cdot \mid \Omega]$ on nonzero feature vectors. -/
theorem rejectionAcceptedLaw_cond_beta_featureKernel_eq {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {μ : Measure α} {Ω : Set α} {Φ : α → ι → ℝ} (hΦ : Measurable Φ)
    {K₀ : α} (hK₀ : Φ K₀ ≠ 0) (hΩ_ne : ∀ K ∈ Ω, Φ K ≠ 0) (hΩ : MeasurableSet Ω)
    (hpos : 0 < μ Ω) (htop : μ Ω ≠ ⊤) {β : ℝ} (hβ : 1 ≤ β) :
    ProbabilityTheory.rejectionAcceptedLaw (μ[|Ω])
        (kernelLikelihood (betaDistanceDensity 1 β) (featureKernel Φ) K₀) β =
      ProbabilityTheory.rejectionTargetMeasure (μ.restrict Ω)
        (kernelLikelihood (betaDistanceDensity 1 β) (featureKernel Φ) K₀) :=
  rejectionAcceptedLaw_cond_kernelLikelihood_eq hΩ (measurable_betaDistanceDensity 1 β)
    (measurable_kernelPseudoMetric_featureKernel hΦ K₀) hpos htop
    ((isRejectionEnvelope_betaDistanceDensity_one hβ).mono (subset_univ _) le_rfl)
    (fun K hK ↦ ⟨kernelPseudoMetric_nonneg _ K K₀, kernelPseudoMetric_le_one (hΩ_ne K hK) hK₀⟩)

/-- End-to-end rejection sampling exactness for the feature-map kernel $k_\Phi$ with the
truncated exponential distance density ($r > 0$) and envelope $M = r / (1 - e^{-r})$ under a
uniform proposal $\mu[\cdot \mid \Omega]$ on nonzero feature vectors. -/
theorem rejectionAcceptedLaw_cond_truncExp_featureKernel_eq {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {μ : Measure α} {Ω : Set α} {Φ : α → ι → ℝ} (hΦ : Measurable Φ)
    {K₀ : α} (hK₀ : Φ K₀ ≠ 0) (hΩ_ne : ∀ K ∈ Ω, Φ K ≠ 0) (hΩ : MeasurableSet Ω)
    (hpos : 0 < μ Ω) (htop : μ Ω ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.rejectionAcceptedLaw (μ[|Ω])
        (kernelLikelihood (truncExpDistanceDensity r) (featureKernel Φ) K₀)
        (r / (1 - Real.exp (-r))) =
      ProbabilityTheory.rejectionTargetMeasure (μ.restrict Ω)
        (kernelLikelihood (truncExpDistanceDensity r) (featureKernel Φ) K₀) :=
  rejectionAcceptedLaw_cond_kernelLikelihood_eq hΩ (measurable_truncExpDistanceDensity r)
    (measurable_kernelPseudoMetric_featureKernel hΦ K₀) hpos htop
    ((isRejectionEnvelope_truncExpDistanceDensity hr).mono (subset_univ _) le_rfl)
    (fun K hK ↦ ⟨kernelPseudoMetric_nonneg _ K K₀, kernelPseudoMetric_le_one (hΩ_ne K hK) hK₀⟩)

end RejectionSampling

end Papers.arxiv_2006_03795
