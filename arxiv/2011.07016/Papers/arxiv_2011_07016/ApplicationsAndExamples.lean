module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riad Akrour, Asma Atamna, Jan Peters,
   "Convex Optimization with an Interpolation-based Projection and its Application to Deep
   Learning", arXiv:2011.07016 (v1), https://arxiv.org/abs/2011.07016v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2011_07016.SubgradientExtensions

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Deep Learning Applications: Reinforcement Learning KL Projection and Dynamics Shape Constraints

This module formalizes Section 5.2 and Section 5.3 (Figure 4,
) of Riad Akrour, Asma Atamna, and Jan Peters, *Convex Optimization with an
Interpolation-based Projection and its Application to Deep Learning* (`arXiv:2011.07016v1`).

## Main declarations

* `Papers.arxiv_2011_07016.rlPosVarDomain`,
  `Papers.arxiv_2011_07016.rlBatchKLConstraint`,
  `Papers.arxiv_2011_07016.rlBatchKLConstraint_eq_sum`,
  `Papers.arxiv_2011_07016.rlBatchKLConstraint_anchor`,
  `Papers.arxiv_2011_07016.convexOn_rlBatchKLConstraint`, and
  `Papers.arxiv_2011_07016.interpProj_rlBatchKLConstraint_mem_and_le`:
  Diagonal Gaussian KL-divergence mini-batch constraint using `InformationTheory.klDiv` on
  `Measure.pi fun j ↦ gaussianReal ...`, joint convexity in $(\mu(s_1),\dots,\mu(s_K),\Sigma)$,
  and interpolation projection feasibility on `rlPosVarDomain`.
* `Papers.arxiv_2011_07016.linearFeatureMean`,
  `Papers.arxiv_2011_07016.linearFeatureMean_interp_eq`,
  `Papers.arxiv_2011_07016.linearFeatureBatchConstraint`,
  `Papers.arxiv_2011_07016.interpWeight_linearFeatureParam_eq`,
  `Papers.arxiv_2011_07016.interpProj_linearFeatureParam_eq`,
  `Papers.arxiv_2011_07016.convexOn_linearFeatureParam`, and
  `Papers.arxiv_2011_07016.convexOn_linearFeatureParam_rlKL`:
  Linear-in-features policy interpolation and parameter-space convexity preservation.
* `Papers.arxiv_2011_07016.stringShapeConstraint`,
  `Papers.arxiv_2011_07016.centroidAnchor`,
  `Papers.arxiv_2011_07016.interpProj_stringShapeConstraint_dist_le`,
  `Papers.arxiv_2011_07016.chainEdges`, `Papers.arxiv_2011_07016.chainedTriEdges`, and
  `Papers.arxiv_2011_07016.starEdges`:
  Rigid-body string-length shape constraint, centroid anchor, projection distance guarantee, and the
  three 7-body configurations from Figure 4 (`6`, `9`, and `12` edges).

## Source correspondence

* `arXiv:2011.07016v1`, Section 5.2: `rlBatchKLConstraint`,
  `convexOn_rlBatchKLConstraint`, `interpProj_rlBatchKLConstraint_mem_and_le`,
  `linearFeatureMean`, `linearFeatureMean_interp_eq`, `interpProj_linearFeatureParam_eq`,
  `convexOn_linearFeatureParam_rlKL`.
* `arXiv:2011.07016v1`, Section 5.3 and Figure 4: `stringShapeConstraint`,
  `centroidAnchor`, `interpProj_stringShapeConstraint_dist_le`, `chainEdges`, `chainedTriEdges`,
  `starEdges`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Topology BigOperators
open Set Filter InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2011_07016

/-! ### Section 5.2: Reinforcement Learning Diagonal Gaussian KL Projection -/

/-- The positive-variance domain `rlPosVarDomain K d_a` for mini-batch means
`μ : Fin K → Fin d_a → ℝ` and positive diagonal variances `cov : Fin d_a → ℝ`. -/
def rlPosVarDomain (K d_a : ℕ) : Set ((Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)) :=
  {p | ∀ j : Fin d_a, 0 < p.2 j}

/-- Definitional unfolding of `rlPosVarDomain`. -/
theorem rlPosVarDomain_def (K d_a : ℕ) :
    rlPosVarDomain K d_a = {p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ) | ∀ j, 0 < p.2 j} := by
  rfl

/-- Pointwise membership characterization for `rlPosVarDomain`. -/
@[simp, grind =]
theorem mem_rlPosVarDomain_iff {K d_a : ℕ} (p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)) :
    p ∈ rlPosVarDomain K d_a ↔ ∀ j : Fin d_a, 0 < p.2 j := by rfl

/-- `rlPosVarDomain K d_a` is convex in `(Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)`. -/
theorem convex_rlPosVarDomain (K d_a : ℕ) : Convex ℝ (rlPosVarDomain K d_a) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab j
  simp only [mem_rlPosVarDomain_iff] at hp₁ hp₂
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hp₂ j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp₁ j))
      (mul_nonneg hb (hp₂ j).le)

/-- The empirical mini-batch KL-divergence constraint
$h(\mu(s_1), \dots, \mu(s_K), \Sigma) =
\frac{1}{K}\sum_{k=0}^{K-1} D_{\mathrm{KL}}(\mathcal{N}(\mu_k, \Sigma) \Vert
\mathcal{N}(\mu_{q,k}, \Sigma_q)) - \varepsilon$
for diagonal Gaussian policies on $\mathbb{R}^{d_a}$. -/
noncomputable def rlBatchKLConstraint {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) (cov_q : Fin d_a → ℝ) (ε : ℝ)
    (p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)) : ℝ :=
  ((K : ℝ)⁻¹ * ∑ k : Fin K,
    (InformationTheory.klDiv
      (Measure.pi fun j : Fin d_a ↦
        ProbabilityTheory.gaussianReal (p.1 k j) (Real.toNNReal (p.2 j)))
      (Measure.pi fun j : Fin d_a ↦
        ProbabilityTheory.gaussianReal (μ_q k j) (Real.toNNReal (cov_q j)))).toReal) - ε

/-- Definitional unfolding of `rlBatchKLConstraint`. -/
theorem rlBatchKLConstraint_def {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) (cov_q : Fin d_a → ℝ) (ε : ℝ)
    (p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)) :
    rlBatchKLConstraint μ_q cov_q ε p =
      ((K : ℝ)⁻¹ * ∑ k : Fin K,
        (InformationTheory.klDiv
          (Measure.pi fun j : Fin d_a ↦
            ProbabilityTheory.gaussianReal (p.1 k j) (Real.toNNReal (p.2 j)))
          (Measure.pi fun j : Fin d_a ↦
            ProbabilityTheory.gaussianReal (μ_q k j) (Real.toNNReal (cov_q j)))).toReal) - ε := by
  rfl

/-- Closed-form diagonal Gaussian expansion of `rlBatchKLConstraint` whenever `p.2` and `cov_q`
have strictly positive entries. -/
theorem rlBatchKLConstraint_eq_sum {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) (cov_q : Fin d_a → ℝ) (ε : ℝ)
    {p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)}
    (hp : p ∈ rlPosVarDomain K d_a) (hcov_q : ∀ j, 0 < cov_q j) :
    rlBatchKLConstraint μ_q cov_q ε p =
      ((K : ℝ)⁻¹ * ∑ k : Fin K, 2⁻¹ * ∑ j : Fin d_a,
        (Real.log (cov_q j / p.2 j) + (p.2 j + (p.1 k j - μ_q k j) ^ 2) / cov_q j - 1)) -
        ε := by
  have hp_nn : ∀ j, Real.toNNReal (p.2 j) ≠ 0 := fun j ↦
    (Real.toNNReal_pos.mpr (hp j)).ne'
  have hq_nn : ∀ j, Real.toNNReal (cov_q j) ≠ 0 := fun j ↦
    (Real.toNNReal_pos.mpr (hcov_q j)).ne'
  rw [rlBatchKLConstraint_def]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [InformationTheory.toReal_klDiv_pi_gaussianReal (p.1 k) (μ_q k) hp_nn hq_nn]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.coe_toNNReal _ (hp j).le, Real.coe_toNNReal _ (hcov_q j).le]

/-- Evaluating `rlBatchKLConstraint` at the reference policy `(μ_q, cov_q)` gives `-ε` when
`0 < cov_q j` for all `j`. -/
theorem rlBatchKLConstraint_anchor {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) {cov_q : Fin d_a → ℝ} (hcov_q : ∀ j, 0 < cov_q j) (ε : ℝ) :
    rlBatchKLConstraint μ_q cov_q ε (μ_q, cov_q) = -ε := by
  rw [rlBatchKLConstraint_eq_sum μ_q cov_q ε ((mem_rlPosVarDomain_iff _).mpr hcov_q) hcov_q]
  have hterm : ∀ k : Fin K,
      ∑ j : Fin d_a,
        (Real.log (cov_q j / cov_q j) +
          (cov_q j + (μ_q k j - μ_q k j) ^ 2) / cov_q j - 1) = 0 := fun k ↦
    Finset.sum_eq_zero fun j _ ↦ by
      have hne : cov_q j ≠ 0 := (hcov_q j).ne'
      simp [div_self hne]
  simp_rw [hterm]
  simp

/-- Joint convexity of the diagonal Gaussian mini-batch KL constraint on `rlPosVarDomain K d_a`. -/
theorem convexOn_rlBatchKLConstraint {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) {cov_q : Fin d_a → ℝ} (hcov_q : ∀ j, 0 < cov_q j) (ε : ℝ) :
    ConvexOn ℝ (rlPosVarDomain K d_a) (rlBatchKLConstraint μ_q cov_q ε) := by
  refine ⟨convex_rlPosVarDomain K d_a, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  let p := a • p₁ + b • p₂
  have hp : p ∈ rlPosVarDomain K d_a := convex_rlPosVarDomain K d_a hp₁ hp₂ ha hb hab
  rw [rlBatchKLConstraint_eq_sum μ_q cov_q ε hp hcov_q,
    rlBatchKLConstraint_eq_sum μ_q cov_q ε hp₁ hcov_q,
    rlBatchKLConstraint_eq_sum μ_q cov_q ε hp₂ hcov_q]
  simp only [smul_eq_mul]
  have hsum_term : ∀ k : Fin K,
      ∑ j : Fin d_a,
        (Real.log (cov_q j / p.2 j) + (p.2 j + (p.1 k j - μ_q k j) ^ 2) / cov_q j - 1) ≤
      a * ∑ j : Fin d_a,
        (Real.log (cov_q j / p₁.2 j) +
          (p₁.2 j + (p₁.1 k j - μ_q k j) ^ 2) / cov_q j - 1) +
      b * ∑ j : Fin d_a,
        (Real.log (cov_q j / p₂.2 j) +
          (p₂.2 j + (p₂.1 k j - μ_q k j) ^ 2) / cov_q j - 1) := fun k ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hq_pos : 0 < cov_q j := hcov_q j
    have hp1_pos : 0 < p₁.2 j := hp₁ j
    have hp2_pos : 0 < p₂.2 j := hp₂ j
    have hp_pos : 0 < p.2 j := hp j
    have hlog_p : Real.log (cov_q j / p.2 j) = Real.log (cov_q j) - Real.log (p.2 j) :=
      Real.log_div hq_pos.ne' hp_pos.ne'
    have hlog_1 : Real.log (cov_q j / p₁.2 j) = Real.log (cov_q j) - Real.log (p₁.2 j) :=
      Real.log_div hq_pos.ne' hp1_pos.ne'
    have hlog_2 : Real.log (cov_q j / p₂.2 j) = Real.log (cov_q j) - Real.log (p₂.2 j) :=
      Real.log_div hq_pos.ne' hp2_pos.ne'
    have hlog_cvx : a * Real.log (p₁.2 j) + b * Real.log (p₂.2 j) ≤ Real.log (p.2 j) := by
      simpa [p, smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 hp1_pos hp2_pos ha hb hab
    have hlog_le : Real.log (cov_q j / p.2 j) ≤
        a * Real.log (cov_q j / p₁.2 j) + b * Real.log (cov_q j / p₂.2 j) := by
      rw [hlog_p, hlog_1, hlog_2]
      have hconst : (a + b) * Real.log (cov_q j) = Real.log (cov_q j) := by rw [hab, one_mul]
      linarith
    have hvar_eq : p.2 j / cov_q j = a * (p₁.2 j / cov_q j) + b * (p₂.2 j / cov_q j) := by
      change (a * p₁.2 j + b * p₂.2 j) / cov_q j = _
      ring
    have hmean_diff : p.1 k j - μ_q k j =
        a * (p₁.1 k j - μ_q k j) + b * (p₂.1 k j - μ_q k j) := by
      change a * p₁.1 k j + b * p₂.1 k j - μ_q k j = _
      calc a * p₁.1 k j + b * p₂.1 k j - μ_q k j
          = a * p₁.1 k j + b * p₂.1 k j - (a + b) * μ_q k j := by rw [hab, one_mul]
        _ = a * (p₁.1 k j - μ_q k j) + b * (p₂.1 k j - μ_q k j) := by ring
    have hsq_le : (p.1 k j - μ_q k j) ^ 2 ≤
        a * (p₁.1 k j - μ_q k j) ^ 2 + b * (p₂.1 k j - μ_q k j) ^ 2 := by
      rw [hmean_diff]
      have hdiff : a * (p₁.1 k j - μ_q k j) ^ 2 + b * (p₂.1 k j - μ_q k j) ^ 2 -
          (a * (p₁.1 k j - μ_q k j) + b * (p₂.1 k j - μ_q k j)) ^ 2 =
            a * b * ((p₁.1 k j - μ_q k j) - (p₂.1 k j - μ_q k j)) ^ 2 := by
        calc a * (p₁.1 k j - μ_q k j) ^ 2 + b * (p₂.1 k j - μ_q k j) ^ 2 -
              (a * (p₁.1 k j - μ_q k j) + b * (p₂.1 k j - μ_q k j)) ^ 2
            = (a + b) * (a * (p₁.1 k j - μ_q k j) ^ 2 + b * (p₂.1 k j - μ_q k j) ^ 2) -
                (a * (p₁.1 k j - μ_q k j) + b * (p₂.1 k j - μ_q k j)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * ((p₁.1 k j - μ_q k j) - (p₂.1 k j - μ_q k j)) ^ 2 := by ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((p₁.1 k j - μ_q k j) -
        (p₂.1 k j - μ_q k j)))]
    have hsq_div : (p.1 k j - μ_q k j) ^ 2 / cov_q j ≤
        a * ((p₁.1 k j - μ_q k j) ^ 2 / cov_q j) + b * ((p₂.1 k j - μ_q k j) ^ 2 / cov_q j) := by
      have := div_le_div_of_nonneg_right hsq_le hq_pos.le
      linarith [show (a * (p₁.1 k j - μ_q k j) ^ 2 + b * (p₂.1 k j - μ_q k j) ^ 2) / cov_q j =
          a * ((p₁.1 k j - μ_q k j) ^ 2 / cov_q j) +
            b * ((p₂.1 k j - μ_q k j) ^ 2 / cov_q j) by ring]
    have hdiv_add : ∀ x y : ℝ, (x + y) / cov_q j = x / cov_q j + y / cov_q j := fun x y ↦
      add_div x y (cov_q j)
    rw [hdiv_add, hdiv_add, hdiv_add]
    have h1 : (1 : ℝ) = a * 1 + b * 1 := by linarith
    linarith
  have hk_half : ∀ k : Fin K,
      2⁻¹ * ∑ j : Fin d_a, (Real.log (cov_q j / p.2 j) +
        (p.2 j + (p.1 k j - μ_q k j) ^ 2) / cov_q j - 1) ≤
      a * (2⁻¹ * ∑ j : Fin d_a, (Real.log (cov_q j / p₁.2 j) +
        (p₁.2 j + (p₁.1 k j - μ_q k j) ^ 2) / cov_q j - 1)) +
      b * (2⁻¹ * ∑ j : Fin d_a, (Real.log (cov_q j / p₂.2 j) +
        (p₂.2 j + (p₂.1 k j - μ_q k j) ^ 2) / cov_q j - 1)) := fun k ↦ by
    linarith [mul_le_mul_of_nonneg_left (hsum_term k) (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hsum_k :
      ∑ k : Fin K, 2⁻¹ * ∑ j : Fin d_a,
        (Real.log (cov_q j / p.2 j) + (p.2 j + (p.1 k j - μ_q k j) ^ 2) / cov_q j - 1) ≤
      a * ∑ k : Fin K, 2⁻¹ * ∑ j : Fin d_a,
        (Real.log (cov_q j / p₁.2 j) +
          (p₁.2 j + (p₁.1 k j - μ_q k j) ^ 2) / cov_q j - 1) +
      b * ∑ k : Fin K, 2⁻¹ * ∑ j : Fin d_a,
        (Real.log (cov_q j / p₂.2 j) +
          (p₂.2 j + (p₂.1 k j - μ_q k j) ^ 2) / cov_q j - 1) := by
    calc ∑ k : Fin K, 2⁻¹ * ∑ j : Fin d_a,
          (Real.log (cov_q j / p.2 j) + (p.2 j + (p.1 k j - μ_q k j) ^ 2) / cov_q j - 1)
        ≤ ∑ k : Fin K,
          (a * (2⁻¹ * ∑ j : Fin d_a, (Real.log (cov_q j / p₁.2 j) +
            (p₁.2 j + (p₁.1 k j - μ_q k j) ^ 2) / cov_q j - 1)) +
           b * (2⁻¹ * ∑ j : Fin d_a, (Real.log (cov_q j / p₂.2 j) +
            (p₂.2 j + (p₂.1 k j - μ_q k j) ^ 2) / cov_q j - 1))) :=
          Finset.sum_le_sum fun k _ ↦ hk_half k
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have houter := mul_le_mul_of_nonneg_left hsum_k (by positivity : (0 : ℝ) ≤ (K : ℝ)⁻¹)
  have hε : ε = a * ε + b * ε := by
    calc ε = (a + b) * ε := by rw [hab, one_mul]
      _ = a * ε + b * ε := by ring
  linarith

/-- Applying `interpProj` to `rlBatchKLConstraint` on `rlPosVarDomain K d_a` preserves positive
variances and guarantees satisfaction of the $\varepsilon$-KL constraint. -/
theorem interpProj_rlBatchKLConstraint_mem_and_le {K d_a : ℕ}
    (μ_q : Fin K → Fin d_a → ℝ) {cov_q : Fin d_a → ℝ} (hcov_q : ∀ j, 0 < cov_q j)
    {ε : ℝ} (hε : 0 < ε) {p : (Fin K → Fin d_a → ℝ) × (Fin d_a → ℝ)}
    (hp : p ∈ rlPosVarDomain K d_a) :
    let h := rlBatchKLConstraint μ_q cov_q ε
    let p_proj := interpProj h (μ_q, cov_q) p
    p_proj ∈ rlPosVarDomain K d_a ∧ h p_proj ≤ 0 := by
  have hanchor : rlBatchKLConstraint μ_q cov_q ε (μ_q, cov_q) < 0 := by
    rw [rlBatchKLConstraint_anchor μ_q hcov_q ε]; linarith
  have hcov_mem : (μ_q, cov_q) ∈ rlPosVarDomain K d_a :=
    (mem_rlPosVarDomain_iff _).mpr hcov_q
  exact ⟨interpProj_mem_of_convex (convex_rlPosVarDomain K d_a) hcov_mem hp hanchor,
    interpProj_apply_le_zero_of_convexOn (convexOn_rlBatchKLConstraint μ_q hcov_q ε)
      hcov_mem hp hanchor⟩

/-- The linear-in-features Gaussian policy mean function $\mu_M(s) = M(\phi(s))$. -/
def linearFeatureMean {S E_feat E_act : Type*} [AddCommGroup E_feat] [Module ℝ E_feat]
    [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (M : E_feat →ₗ[ℝ] E_act) (s : S) : E_act := M (φ s)

/-- Definitional unfolding of `linearFeatureMean`. -/
theorem linearFeatureMean_def {S E_feat E_act : Type*} [AddCommGroup E_feat] [Module ℝ E_feat]
    [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (M : E_feat →ₗ[ℝ] E_act) (s : S) :
    linearFeatureMean φ M s = M (φ s) := by rfl

/-- Interpolating policy parameter $M_\eta = \eta M + (1 - \eta) M_q$ yields the exact same action
means as interpolating output means $\eta \mu_M(s) + (1 - \eta) \mu_{M_q}(s)$. -/
theorem linearFeatureMean_interp_eq {S E_feat E_act : Type*}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (M M_q : E_feat →ₗ[ℝ] E_act) (η : ℝ) (s : S) :
    linearFeatureMean φ (η • M + (1 - η) • M_q) s =
      η • linearFeatureMean φ M s + (1 - η) • linearFeatureMean φ M_q s := by
  simp [linearFeatureMean]

/-- The parameter-space mini-batch constraint
$h_{\mathrm{param}}(M, \Sigma) = h_{\mathrm{states}}((\mu_M(s_1), \dots, \mu_M(s_K)), \Sigma)$. -/
def linearFeatureBatchConstraint {S E_feat E_act E_cov : Type*} {K : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (batch : Fin K → S) (h_states : (Fin K → E_act) × E_cov → ℝ)
    (p : (E_feat →ₗ[ℝ] E_act) × E_cov) : ℝ :=
  h_states (fun k ↦ linearFeatureMean φ p.1 (batch k), p.2)

/-- Definitional unfolding of `linearFeatureBatchConstraint`. -/
theorem linearFeatureBatchConstraint_def {S E_feat E_act E_cov : Type*} {K : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (batch : Fin K → S) (h_states : (Fin K → E_act) × E_cov → ℝ)
    (p : (E_feat →ₗ[ℝ] E_act) × E_cov) :
    linearFeatureBatchConstraint φ batch h_states p =
      h_states (fun k ↦ linearFeatureMean φ p.1 (batch k), p.2) := by rfl

/-- The parameter-space interpolation weight equals the output-space interpolation weight. -/
theorem interpWeight_linearFeatureParam_eq {S E_feat E_act E_cov : Type*} {K : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    (φ : S → E_feat) (batch : Fin K → S) (h_states : (Fin K → E_act) × E_cov → ℝ)
    (M_q M : E_feat →ₗ[ℝ] E_act) (cov_q cov : E_cov) :
    interpWeight (linearFeatureBatchConstraint φ batch h_states) (M_q, cov_q) (M, cov) =
      interpWeight h_states (fun k ↦ linearFeatureMean φ M_q (batch k), cov_q)
        (fun k ↦ linearFeatureMean φ M (batch k), cov) := by
  simp only [interpWeight_def, linearFeatureBatchConstraint]

/-- Performing `interpProj` in parameter space `(M, cov)` induces the exact same projected batch
means and covariance as `interpProj` in output space. -/
theorem interpProj_linearFeatureParam_eq {S E_feat E_act E_cov : Type*} {K : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    [AddCommGroup E_cov] [Module ℝ E_cov] (φ : S → E_feat) (batch : Fin K → S)
    (h_states : (Fin K → E_act) × E_cov → ℝ) (M_q M : E_feat →ₗ[ℝ] E_act) (cov_q cov : E_cov) :
    let p_proj := interpProj (linearFeatureBatchConstraint φ batch h_states) (M_q, cov_q) (M, cov)
    ((fun k ↦ linearFeatureMean φ p_proj.1 (batch k)), p_proj.2) =
      interpProj h_states (fun k ↦ linearFeatureMean φ M_q (batch k), cov_q)
        (fun k ↦ linearFeatureMean φ M (batch k), cov) := by
  dsimp only; rw [interpProj_eq_effInterpWeight, interpProj_eq_effInterpWeight]
  have hη : effInterpWeight (linearFeatureBatchConstraint φ batch h_states) (M_q, cov_q) (M, cov) =
      effInterpWeight h_states (fun k ↦ linearFeatureMean φ M_q (batch k), cov_q)
        (fun k ↦ linearFeatureMean φ M (batch k), cov) := by
    simp only [effInterpWeight_def, interpWeight_linearFeatureParam_eq,
      linearFeatureBatchConstraint]
  rw [hη]; ext k <;> simp [linearFeatureMean]

/-- Pullback of joint convexity on any convex domain `D` from action-mean/covariance space to
parameter space `(M, cov)`. -/
theorem convexOn_linearFeatureParam {S E_feat E_act E_cov : Type*} {K : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] [AddCommGroup E_act] [Module ℝ E_act]
    [AddCommGroup E_cov] [Module ℝ E_cov] (φ : S → E_feat) (batch : Fin K → S)
    {D : Set ((Fin K → E_act) × E_cov)} {h_states : (Fin K → E_act) × E_cov → ℝ}
    (hconv : ConvexOn ℝ D h_states) :
    ConvexOn ℝ {p : (E_feat →ₗ[ℝ] E_act) × E_cov |
      (fun k ↦ linearFeatureMean φ p.1 (batch k), p.2) ∈ D}
      (linearFeatureBatchConstraint φ batch h_states) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · have hpair : (fun k ↦ linearFeatureMean φ (a • p₁ + b • p₂).1 (batch k),
        (a • p₁ + b • p₂).2) =
        a • (fun k ↦ linearFeatureMean φ p₁.1 (batch k), p₁.2) +
          b • (fun k ↦ linearFeatureMean φ p₂.1 (batch k), p₂.2) := by
      ext k <;> simp [linearFeatureMean]
    simpa only [mem_ofPred_eq, hpair] using hconv.1 hp₁ hp₂ ha hb hab
  · exact hconv.2 hp₁ hp₂ ha hb hab

/-- Joint convexity of the parameter-space diagonal Gaussian KL constraint `(M, Σ)` on positive
diagonal variances `∀ j, 0 < cov j`. -/
theorem convexOn_linearFeatureParam_rlKL {S E_feat : Type*} {K d_a : ℕ}
    [AddCommGroup E_feat] [Module ℝ E_feat] (φ : S → E_feat) (batch : Fin K → S)
    (M_q : E_feat →ₗ[ℝ] (Fin d_a → ℝ)) {cov_q : Fin d_a → ℝ} (hcov_q : ∀ j, 0 < cov_q j)
    (ε : ℝ) :
    ConvexOn ℝ {p : (E_feat →ₗ[ℝ] (Fin d_a → ℝ)) × (Fin d_a → ℝ) | ∀ j, 0 < p.2 j}
      (linearFeatureBatchConstraint φ batch
        (rlBatchKLConstraint (fun k ↦ linearFeatureMean φ M_q (batch k)) cov_q ε)) := by
  have heq : {p : (E_feat →ₗ[ℝ] (Fin d_a → ℝ)) × (Fin d_a → ℝ) | ∀ j, 0 < p.2 j} =
      {p : (E_feat →ₗ[ℝ] (Fin d_a → ℝ)) × (Fin d_a → ℝ) |
        (fun k ↦ linearFeatureMean φ p.1 (batch k), p.2) ∈ rlPosVarDomain K d_a} := by
    ext p; simp [rlPosVarDomain_def]
  rw [heq]
  exact convexOn_linearFeatureParam φ batch (convexOn_rlBatchKLConstraint _ hcov_q ε)

/-! ### Section 5.3: Supervised Dynamics Prediction with String-Length Shape Constraints -/

/-- The string-length shape constraint $h(y) = \max_{(i, j) \in S} (\|y_i - y_j\| - l)$ for a
configuration $y : \mathrm{Fin}\ N \to E$ of $N$ rigid bodies linked by string edges $S$. -/
noncomputable def stringShapeConstraint {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) (l : ℝ) (y : Fin N → E) : ℝ :=
  maxConstraint S hS (fun e z ↦ ‖z e.1 - z e.2‖ - l) y

/-- Definitional unfolding of `stringShapeConstraint`. -/
theorem stringShapeConstraint_def {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) (l : ℝ) (y : Fin N → E) :
    stringShapeConstraint S hS l y = S.sup' hS (fun e ↦ ‖y e.1 - y e.2‖ - l) := by
  rw [stringShapeConstraint, maxConstraint_def]

/-- `stringShapeConstraint S hS l y ≤ 0` holds iff $\|y_i - y_j\| \le l$ for all $(i, j) \in S$. -/
theorem stringShapeConstraint_le_zero_iff {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {S : Finset (Fin N × Fin N)} {hS : S.Nonempty} {l : ℝ} (y : Fin N → E) :
    stringShapeConstraint S hS l y ≤ 0 ↔ ∀ e ∈ S, ‖y e.1 - y e.2‖ ≤ l := by
  rw [stringShapeConstraint_def, Finset.sup'_le_iff]; simp

/-- `stringShapeConstraint S hS l` is convex on $\mathrm{Fin}\ N \to E$. -/
theorem convexOn_stringShapeConstraint {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) (l : ℝ) :
    ConvexOn ℝ Set.univ (stringShapeConstraint S hS l : (Fin N → E) → ℝ) := by
  refine convexOn_maxConstraint (fun e _ ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdecomp : (a • y₁ e.1 + b • y₂ e.1) - (a • y₁ e.2 + b • y₂ e.2) =
      a • (y₁ e.1 - y₁ e.2) + b • (y₂ e.1 - y₂ e.2) := by module
  have hnorm : ‖(a • y₁ e.1 + b • y₂ e.1) - (a • y₁ e.2 + b • y₂ e.2)‖ ≤
      a * ‖y₁ e.1 - y₁ e.2‖ + b * ‖y₂ e.1 - y₂ e.2‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb])
  have hl : (a + b) * l = l := by rw [hab, one_mul]
  linarith

/-- The centroid anchor configuration $c_t$ placing all $N$ rigid bodies at the average position
$\frac{1}{N}\sum_{i=0}^{N-1} y_{t, i}$. -/
noncomputable def centroidAnchor {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y_prev : Fin N → E) : Fin N → E := fun _ ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, y_prev i

/-- Definitional unfolding of `centroidAnchor`. -/
theorem centroidAnchor_def {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y_prev : Fin N → E) :
    centroidAnchor y_prev = fun _ ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, y_prev i := by rfl

/-- At `centroidAnchor y_prev`, `stringShapeConstraint` evaluates to `-l`. -/
@[simp, grind =]
theorem stringShapeConstraint_centroidAnchor {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) (l : ℝ) (y_prev : Fin N → E) :
    stringShapeConstraint S hS l (centroidAnchor y_prev) = -l := by
  rw [stringShapeConstraint_def, centroidAnchor_def]; simp

/-- For $l > 0$, `centroidAnchor y_prev` strictly satisfies the string shape constraint. -/
theorem stringShapeConstraint_centroidAnchor_lt_zero {N : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) {l : ℝ} (hl : 0 < l) (y_prev : Fin N → E) :
    stringShapeConstraint S hS l (centroidAnchor y_prev) < 0 := by
  rw [stringShapeConstraint_centroidAnchor]; linarith

/-- Applying `interpProj` with `stringShapeConstraint S hS l` and `centroidAnchor y_prev`
guarantees $\|g(y)_i - g(y)_j\| \le l$ for all $(i, j) \in S$. -/
theorem interpProj_stringShapeConstraint_dist_le {N : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (Fin N × Fin N)) (hS : S.Nonempty) {l : ℝ} (hl : 0 < l)
    (y_prev y : Fin N → E) {e : Fin N × Fin N} (he : e ∈ S) :
    ‖interpProj (stringShapeConstraint S hS l) (centroidAnchor y_prev) y e.1 -
      interpProj (stringShapeConstraint S hS l) (centroidAnchor y_prev) y e.2‖ ≤ l := by
  have hle : stringShapeConstraint S hS l
      (interpProj (stringShapeConstraint S hS l) (centroidAnchor y_prev) y) ≤ 0 :=
    interpProj_apply_le_zero (convexOn_stringShapeConstraint S hS l)
      (stringShapeConstraint_centroidAnchor_lt_zero S hS hl y_prev) y
  exact (stringShapeConstraint_le_zero_iff _).mp hle e he

/-- The 7-body chain configuration (`6` strings). -/
def chainEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)}

/-- The 7-body chained-triangles configuration (`9` strings). -/
def chainedTriEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, 2), (2, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6)}

/-- The 7-body wheel/star configuration (`12` strings). -/
def starEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
   (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)}

/-- The chain configuration has exactly `6` distinct strings. -/
theorem chainEdges_card : chainEdges.card = 6 := by decide

/-- The chained-triangles configuration has exactly `9` distinct strings. -/
theorem chainedTriEdges_card : chainedTriEdges.card = 9 := by decide

/-- The star configuration has exactly `12` distinct strings. -/
theorem starEdges_card : starEdges.card = 12 := by decide

end Papers.arxiv_2011_07016
