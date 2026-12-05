module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.EigenvalueIsolation
public import Papers.arxiv_2009_11353.SpectralConcentration

import all Papers.arxiv_2009_11353.Defs

/-!
# Weak and Strong Consistency of Higher-Order Spectral Clustering

Formalizes Section 4 (`section:consistency_hosc`) of `arXiv:2009.11353`:

* `thm_almost_recovery_sgbm_log`: logarithmic misclassification bound for Algorithm 1
  (`hoscAlg`): there exists `K > 0` such that `(2 * k) * clusteringLoss ≤ K * log (2 * k)` with
  probability tending to `1` as `k → ∞`.
* `thm_almost_recovery_sgbm` (Theorem 2, `thm:almost_recovery_sgbm`): weak consistency (almost
  exact recovery) of HOSC (`IsWeaklyConsistent`).
* `thm_exact_recovery_sgbm` (Theorem 4, `thm:exact_recovery_sgbm`): strong consistency (exact
  recovery) of HOSC with Local Improvement (`IsStronglyConsistent`), covering both the assortative
  (`μ_out < μ_in`) and disassortative (`μ_in < μ_out`) regimes.

## Main declarations

* `Papers.arxiv_2009_11353.thm_almost_recovery_sgbm_log`: logarithmic misclassification rate of
  HOSC on SGBM.
* `Papers.arxiv_2009_11353.thm_almost_recovery_sgbm`: Theorem 2 establishing weak consistency
  of Algorithm 1 (`hoscAlg`).
* `Papers.arxiv_2009_11353.thm_exact_recovery_sgbm`: Theorem 4 establishing strong consistency
  of Algorithm 2 (`hoscLocalImprovementAlg`).

## Source correspondence

* Section 4.1, Theorem 2 (`thm:almost_recovery_sgbm`,
  `hosc_main_text_modified_after_reviews.tex:455-653`): `thm_almost_recovery_sgbm_log`,
  `thm_almost_recovery_sgbm`.
* Section 4.2, Theorem 4 (`thm:exact_recovery_sgbm`,
  `hosc_main_text_modified_after_reviews.tex:685-721`): `thm_exact_recovery_sgbm`.

## Formalization notes

* The non-degeneracy assumption `μ_in ≠ μ_out` from Proposition 1 is carried into
  Theorems 2 and 4 (`hne : edgeDensity FIn ≠ edgeDensity FOut`).
* In Theorem 2, Hoeffding's inequality (`hoeffding_sum_mem_Icc`) replaces the missing factor of 2
  in Eq. (14) (`eq:chernoff-ineq`, witnessed by `erratum_chernoff_bernoulli_counterexample`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-! ### Private `rfl` bridges to `Defs.lean` -/

private theorem clusteringLoss_def_priv {n : ℕ} (σ σHat : Fin n → Fin 2) :
    clusteringLoss σ σHat =
      if n = 0 then 0 else
        ((min
          ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ σHat i).card)
          ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - σHat i).card) : ℕ) : ℝ) /
            (n : ℝ) := by
  rfl

private theorem isWeaklyConsistent_iff_priv (d : ℕ) (FIn FOut : Torus d → ℝ)
    (est : ∀ k : ℕ, Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → (Fin (2 * k) → Fin 2)) :
    IsWeaklyConsistent d FIn FOut est ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k : ℕ ↦
          (sgbmMeasure d k).real {ω : SGBMSpace d k |
            ε < clusteringLoss ω.1.1 (est k (sgbmAdjMatrix FIn FOut ω))})
          atTop (𝓝 0) := by
  rfl

private theorem isStronglyConsistent_iff_priv (d : ℕ) (FIn FOut : Torus d → ℝ)
    (est : ∀ k : ℕ, Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → (Fin (2 * k) → Fin 2)) :
    IsStronglyConsistent d FIn FOut est ↔
      Tendsto (fun k : ℕ ↦
        (sgbmMeasure d k).real {ω : SGBMSpace d k |
          0 < clusteringLoss ω.1.1 (est k (sgbmAdjMatrix FIn FOut ω))})
        atTop (𝓝 0) := by
  rfl

private theorem hoscAlg_def_priv {n : ℕ} (μIn μOut : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    hoscAlg μIn μOut A =
      if hn : 0 < n then
        if hA : A.IsHermitian then
          let iStar := idealEigenvalueIndex hn A hA μIn μOut
          let vTilde := hA.eigenvectorBasis iStar
          fun i ↦ if 0 < vTilde.ofLp i then 0 else 1
        else fun _ ↦ 0
      else fun _ ↦ 0 := by
  rfl

private theorem hoscLocalImprovementAlg_def_priv {n : ℕ} (μIn μOut : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    hoscLocalImprovementAlg μIn μOut A =
      let σTilde := hoscAlg μIn μOut A
      fun i ↦
        let deg0 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j
        let deg1 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j
        if deg1 < deg0 then 0 else 1 := by
  rfl

/-! ### Deterministic Misclassification Bound for Algorithm 1 -/

private lemma fin2_cases_inv (a b : Fin 2) :
    (a = 0 ∨ a = 1) ∧ (1 - (1 - b) = b) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_ne_one_sub_iff (a b : Fin 2) :
    a ≠ 1 - b ↔ 1 - a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma hoscAlg_clusteringLoss_le {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : Fin n → Fin 2)
    {μIn μOut ε M : ℝ} (hε : 0 < ε) (hM_le : M ≤ ε * (n : ℝ))
    (hIso : IsIdealEigenvalueIsolated A hA μIn μOut ε)
    (hRho : |Matrix.rayleighQuotient A (idealClusterVec σ).ofLp -
      ((μIn - μOut) / 2) * (n : ℝ)| ≤ M)
    (hRes : ‖Matrix.toEuclideanLin A (idealClusterVec σ) -
      Matrix.rayleighQuotient A (idealClusterVec σ).ofLp • idealClusterVec σ‖ ≤ M) :
    (n : ℝ) * clusteringLoss σ (hoscAlg μIn μOut A) ≤ 2 * M ^ 2 / (ε ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set v : EuclideanSpace ℝ (Fin n) := idealClusterVec σ
  have hv_norm : ‖v‖ = 1 := idealClusterVec_norm_eq_one hn σ
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  set iStar : Fin n := idealEigenvalueIndex hn A hA μIn μOut
  set vTilde : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis iStar
  have hvTilde_norm : ‖vTilde‖ = 1 := hA.eigenvectorBasis.orthonormal.1 iStar
  have hsep : ∀ j : Fin n, j ≠ iStar →
      ε * (n : ℝ) ≤ |hA.eigenvalues j - Matrix.rayleighQuotient A v.ofLp| := by
    intro j hj
    have htarg := hIso.sep_target hn hj
    have htri := abs_sub_le (hA.eigenvalues j) (Matrix.rayleighQuotient A v.ofLp)
      (((μIn - μOut) / 2) * (n : ℝ))
    linarith
  have hkp := kahan_parlett_sin_sq_le hA hv_ne iStar (mul_pos hε hn_pos) hsep
  rw [hv_norm, div_one, one_mul] at hkp
  have hdiv_le :
      ‖Matrix.toEuclideanLin A v - Matrix.rayleighQuotient A v.ofLp • v‖ / (ε * (n : ℝ)) ≤
        M / (ε * (n : ℝ)) :=
    div_le_div_of_nonneg_right hRes (mul_pos hε hn_pos).le
  have hkp_le : 1 - (inner ℝ v vTilde) ^ 2 ≤ (M / (ε * (n : ℝ))) ^ 2 := by
    have hsq_le :
        (‖Matrix.toEuclideanLin A v - Matrix.rayleighQuotient A v.ofLp • v‖ /
            (ε * (n : ℝ))) ^ 2 ≤ (M / (ε * (n : ℝ))) ^ 2 := by
      have h0 : 0 ≤ ‖Matrix.toEuclideanLin A v -
          Matrix.rayleighQuotient A v.ofLp • v‖ / (ε * (n : ℝ)) :=
        div_nonneg (norm_nonneg _) (mul_pos hε hn_pos).le
      nlinarith
    exact hkp.trans hsq_le
  obtain ⟨s, hs, halign⟩ := unit_vec_sign_aligned_norm_sq_le hv_norm hvTilde_norm
  have hnorm_le : ‖v - s • vTilde‖ ^ 2 ≤ 2 * (M / (ε * (n : ℝ))) ^ 2 :=
    halign.trans (by linarith)
  have hσHat : ∀ i : Fin n,
      hoscAlg μIn μOut A i = if 0 < vTilde.ofLp i then 0 else 1 := fun i ↦ by
    rw [hoscAlg_def_priv, dite_eq_left hn, dite_eq_left hA]
  have hinv_sq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hloss_le_of_card : ∀ (S : Finset (Fin n)),
      (∀ i ∈ S, 1 / (n : ℝ) ≤ ‖(v - s • vTilde).ofLp i‖ ^ 2) →
      (S.card : ℝ) ≤ 2 * M ^ 2 / (ε ^ 2 * (n : ℝ)) := by
    intro S hS
    have hsum_le : (S.card : ℝ) * (1 / (n : ℝ)) ≤ ‖v - s • vTilde‖ ^ 2 := by
      calc (S.card : ℝ) * (1 / (n : ℝ))
          = ∑ _i ∈ S, 1 / (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ‖(v - s • vTilde).ofLp i‖ ^ 2 := Finset.sum_le_sum hS
        _ ≤ ∑ i : Fin n, ‖(v - s • vTilde).ofLp i‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
        _ = ‖v - s • vTilde‖ ^ 2 := (EuclideanSpace.norm_sq_eq (v - s • vTilde)).symm
    have hmul : (S.card : ℝ) ≤ (n : ℝ) * ‖v - s • vTilde‖ ^ 2 := by
      calc (S.card : ℝ) = (n : ℝ) * ((S.card : ℝ) * (1 / (n : ℝ))) := by
            field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * ‖v - s • vTilde‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_le hn_pos.le
    calc (S.card : ℝ)
        ≤ (n : ℝ) * (2 * (M / (ε * (n : ℝ))) ^ 2) :=
          hmul.trans (mul_le_mul_of_nonneg_left hnorm_le hn_pos.le)
      _ = 2 * M ^ 2 / (ε ^ 2 * (n : ℝ)) := by
          field_simp [hn_pos.ne', hε.ne']
  have hloss_eq : (n : ℝ) * clusteringLoss σ (hoscAlg μIn μOut A) =
      ((min ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ hoscAlg μIn μOut A i).card)
        ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - hoscAlg μIn μOut A i).card) : ℕ) : ℝ) := by
    rw [clusteringLoss_def_priv, ite_eq_right hn.ne', mul_div_cancel₀ _ hn_pos.ne']
  rw [hloss_eq]
  rcases hs with rfl | rfl
  · let S := Finset.univ.filter fun i : Fin n ↦ σ i ≠ hoscAlg μIn μOut A i
    have hmin : ((min S.card
        ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - hoscAlg μIn μOut A i).card) : ℕ) : ℝ) ≤
        (S.card : ℝ) := by
      exact_mod_cast min_le_left _ _
    refine hmin.trans (hloss_le_of_card S fun i hi ↦ ?_)
    have hne_i : σ i ≠ hoscAlg μIn μOut A i := (Finset.mem_filter.mp hi).2
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul, Real.norm_eq_abs, sq_abs,
      ← hinv_sq]
    have hv_i : v.ofLp i = (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) :=
      idealClusterVec_apply σ i
    rcases (fin2_cases_inv (σ i) (σ i)).1 with hσ | hσ
    · have hnot : ¬ 0 < vTilde.ofLp i := by
        intro hpos
        apply hne_i
        rw [hσ, hσHat i, ite_eq_left hpos]
      have hge : 1 / Real.sqrt (n : ℝ) ≤ v.ofLp i - vTilde.ofLp i := by
        rw [hv_i, hσ, ite_eq_left rfl]
        linarith [not_lt.mp hnot]
      nlinarith [div_pos one_pos hsqrt_pos]
    · have hpos : 0 < vTilde.ofLp i := by
        by_contra hnot
        apply hne_i
        rw [hσ, hσHat i, ite_eq_right hnot]
      have hle : v.ofLp i - vTilde.ofLp i ≤ -(1 / Real.sqrt (n : ℝ)) := by
        rw [hv_i, hσ, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neg_div]
        linarith
      nlinarith [div_pos one_pos hsqrt_pos]
  · let S := Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - hoscAlg μIn μOut A i
    have hmin : ((min ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ hoscAlg μIn μOut A i).card)
        S.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast min_le_right _ _
    refine hmin.trans (hloss_le_of_card S fun i hi ↦ ?_)
    have hne_i : σ i ≠ 1 - hoscAlg μIn μOut A i := (Finset.mem_filter.mp hi).2
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_one_mul, sub_neg_eq_add,
      Real.norm_eq_abs, sq_abs, ← hinv_sq]
    have hv_i : v.ofLp i = (if σ i = 0 then (1 : ℝ) else -1) / Real.sqrt (n : ℝ) :=
      idealClusterVec_apply σ i
    rcases (fin2_cases_inv (σ i) (σ i)).1 with hσ | hσ
    · have hpos : 0 < vTilde.ofLp i := by
        by_contra hnot
        apply hne_i
        rw [hσ, hσHat i, ite_eq_right hnot]
        decide
      have hge : 1 / Real.sqrt (n : ℝ) ≤ v.ofLp i + vTilde.ofLp i := by
        rw [hv_i, hσ, ite_eq_left rfl]
        linarith
      nlinarith [div_pos one_pos hsqrt_pos]
    · have hnot : ¬ 0 < vTilde.ofLp i := by
        intro hpos
        apply hne_i
        rw [hσ, hσHat i, ite_eq_left hpos]
        decide
      have hle : v.ofLp i + vTilde.ofLp i ≤ -(1 / Real.sqrt (n : ℝ)) := by
        rw [hv_i, hσ, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neg_div]
        linarith [not_lt.mp hnot]
      nlinarith [div_pos one_pos hsqrt_pos]

/-! ### Asymptotic Helpers for `log n / n → 0` -/

private lemma tendsto_two_mul_natCast_atTop :
    Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩)

private lemma mul_sqrt_log_le_linear_ev (M c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      M * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) ≤
        c * ((2 * k : ℕ) : ℝ) := by
  have hlog_div : Tendsto (fun n : ℝ ↦ Real.log n / n) atTop (𝓝 0) := by
    simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htend :
      Tendsto (fun k : ℕ ↦ M ^ 2 * (Real.log ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hlog_div.comp tendsto_two_mul_natCast_atTop).const_mul (M ^ 2)
  have hlog_ge0 : ∀ᶠ k : ℕ in atTop, 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_two_mul_natCast_atTop).eventually
      (eventually_ge_atTop 0)
  filter_upwards [htend.eventually (eventually_le_nhds (sq_pos_of_pos hc)),
    eventually_ge_atTop 1, hlog_ge0] with k hk hk1 hlog0
  have hnpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hnpos] at hk
  have hsq :
      (M * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))) ^ 2 ≤
        (c * ((2 * k : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hnpos.le hlog0), mul_pow]
    calc M ^ 2 * (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))
        = (M ^ 2 * Real.log ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) := by ring
      _ ≤ (c ^ 2 * ((2 * k : ℕ) : ℝ)) * ((2 * k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hk hnpos.le
      _ = c ^ 2 * ((2 * k : ℕ) : ℝ) ^ 2 := by ring
  nlinarith [sq_nonneg (M * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) -
    c * ((2 * k : ℕ) : ℝ)), hsq, mul_pos hc hnpos]

/-! ### Theorem 2: Weak Consistency and `O(log n)` Misclassification Rate -/

/-- Logarithmic misclassification bound for Algorithm 1 (`hoscAlg`): under Conditions (9)–(10) and
`μ_in ≠ μ_out`, there exists `K > 0` such that `(2 * k) * clusteringLoss σ (hoscAlg A) ≤ K log(2k)`
with probability tending to `1` as `k → ∞`. -/
theorem thm_almost_recovery_sgbm_log {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun k : ℕ ↦
        (sgbmMeasure d k).real {ω : SGBMSpace d k |
          K * Real.log ((2 * k : ℕ) : ℝ) <
            ((2 * k : ℕ) : ℝ) *
              clusteringLoss ω.1.1
                (hoscAlg (edgeDensity FIn) (edgeDensity FOut) (sgbmAdjMatrix FIn FOut ω))})
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, hIsoProb⟩ := tendsto_prob_eigenvalue_isolation hIn hOut hSum hDiff hne
  obtain ⟨C, hC, hResProb⟩ := sgbm_idealClusterVec_residual_bound hIn hOut
  set K : ℝ := 2 * C ^ 2 / ε ^ 2
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  let badLog : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
    K * Real.log ((2 * k : ℕ) : ℝ) <
      ((2 * k : ℕ) : ℝ) *
        clusteringLoss ω.1.1
          (hoscAlg (edgeDensity FIn) (edgeDensity FOut) (sgbmAdjMatrix FIn FOut ω))}
  let badIso : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
    ¬ IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut ω)
      (sgbmAdjMatrix_isHermitian FIn FOut ω) (edgeDensity FIn) (edgeDensity FOut) ε}
  let badRes : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
    ¬ (|Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp -
          ((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ)| ≤
        C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) ∧
      ‖Matrix.toEuclideanLin (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1) -
          Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp •
            idealClusterVec ω.1.1‖ ≤
        C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)))}
  have hsum_tend : Tendsto (fun k : ℕ ↦
      (sgbmMeasure d k).real (badIso k) + 4 / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ ↦ (4 : ℝ) / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_two_mul_natCast_atTop
    simpa only [add_zero] using hIsoProb.add h4
  have hlog_ge0 : ∀ᶠ k : ℕ in atTop, 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_two_mul_natCast_atTop).eventually
      (eventually_ge_atTop 0)
  have hbound_ev : ∀ᶠ k : ℕ in atTop,
      (sgbmMeasure d k).real (badLog k) ≤
        (sgbmMeasure d k).real (badIso k) + 4 / ((2 * k : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hResProb, hlog_ge0,
      mul_sqrt_log_le_linear_ev C ε hε] with k hk1 hResk hlog0 hM_le
    have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    have hsub : badLog k ⊆ badIso k ∪ badRes k := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hIso_ω : IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut ω)
          (sgbmAdjMatrix_isHermitian FIn FOut ω) (edgeDensity FIn) (edgeDensity FOut) ε :=
        not_not.mp hnot.1
      have hRes_ω :
          |Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp -
            ((edgeDensity FIn - edgeDensity FOut) / 2) * ((2 * k : ℕ) : ℝ)| ≤
          C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) ∧
        ‖Matrix.toEuclideanLin (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1) -
            Matrix.rayleighQuotient (sgbmAdjMatrix FIn FOut ω) (idealClusterVec ω.1.1).ofLp •
              idealClusterVec ω.1.1‖ ≤
          C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) :=
        not_not.mp hnot.2
      let M : ℝ := C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))
      have hM_sq : 2 * M ^ 2 / (ε ^ 2 * ((2 * k : ℕ) : ℝ)) = K * Real.log ((2 * k : ℕ) : ℝ) := by
        dsimp only [M, K]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog0)]
        field_simp [hn_pos.ne', hε.ne']
      have hle := hoscAlg_clusteringLoss_le (by omega : 0 < 2 * k)
        (sgbmAdjMatrix_isHermitian FIn FOut ω) ω.1.1 hε hM_le hIso_ω hRes_ω.1 hRes_ω.2
      rw [hM_sq] at hle
      have hgt : K * Real.log ((2 * k : ℕ) : ℝ) <
          ((2 * k : ℕ) : ℝ) * clusteringLoss ω.1.1
            (hoscAlg (edgeDensity FIn) (edgeDensity FOut) (sgbmAdjMatrix FIn FOut ω)) := hω
      linarith
    calc (sgbmMeasure d k).real (badLog k)
        ≤ (sgbmMeasure d k).real (badIso k ∪ badRes k) := measureReal_mono hsub
      _ ≤ (sgbmMeasure d k).real (badIso k) + (sgbmMeasure d k).real (badRes k) :=
          measureReal_union_le _ _
      _ ≤ (sgbmMeasure d k).real (badIso k) + 4 / ((2 * k : ℕ) : ℝ) :=
          add_le_add le_rfl hResk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

/-- Theorem 2 (`thm:almost_recovery_sgbm`): under the Fourier isolation conditions (9)–(10) and
`μ_in ≠ μ_out`, Algorithm 1 (`hoscAlg`) is weakly consistent (`IsWeaklyConsistent`). -/
theorem thm_almost_recovery_sgbm {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    IsWeaklyConsistent d FIn FOut
      (fun _ ↦ hoscAlg (edgeDensity FIn) (edgeDensity FOut)) := by
  rw [isWeaklyConsistent_iff_priv]
  intro ε hε
  obtain ⟨K, hK, hlog_tend⟩ := thm_almost_recovery_sgbm_log hIn hOut hSum hDiff hne
  have hlog_div : Tendsto (fun n : ℝ ↦ Real.log n / n) atTop (𝓝 0) := by
    simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htend_scaled :
      Tendsto (fun k : ℕ ↦ K * (Real.log ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hlog_div.comp tendsto_two_mul_natCast_atTop).const_mul K
  have hmono_ev : ∀ᶠ k : ℕ in atTop,
      (sgbmMeasure d k).real {ω : SGBMSpace d k |
        ε < clusteringLoss ω.1.1
          (hoscAlg (edgeDensity FIn) (edgeDensity FOut) (sgbmAdjMatrix FIn FOut ω))} ≤
      (sgbmMeasure d k).real {ω : SGBMSpace d k |
        K * Real.log ((2 * k : ℕ) : ℝ) <
          ((2 * k : ℕ) : ℝ) * clusteringLoss ω.1.1
            (hoscAlg (edgeDensity FIn) (edgeDensity FOut) (sgbmAdjMatrix FIn FOut ω))} := by
    filter_upwards [eventually_ge_atTop 1,
      htend_scaled.eventually (eventually_le_nhds hε)] with k hk1 hdiv
    have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hn_pos] at hdiv
    refine measureReal_mono fun ω hω ↦ ?_
    change ε < clusteringLoss ω.1.1 _ at hω
    change K * Real.log ((2 * k : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) * clusteringLoss ω.1.1 _
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hmono_ev

/-! ### Deterministic Local Improvement Exactness and Theorem 4 -/

private lemma abs_sum_filter_sub_le {n : ℕ} (P Q : Fin n → Prop)
    [DecidablePred P] [DecidablePred Q] {w : Fin n → ℝ} (hw : ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ 1) :
    |∑ j ∈ Finset.univ.filter P, w j - ∑ j ∈ Finset.univ.filter Q, w j| ≤
      ((Finset.univ.filter fun j : Fin n ↦ ¬ (P j ↔ Q j)).card : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.univ.filter P, w j - ∑ j ∈ Finset.univ.filter Q, w j =
        ∑ j : Fin n, ((if P j then w j else 0) - (if Q j then w j else 0)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [hsum]
  calc |∑ j : Fin n, ((if P j then w j else 0) - (if Q j then w j else 0))|
      ≤ ∑ j : Fin n, |(if P j then w j else 0) - (if Q j then w j else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (if ¬ (P j ↔ Q j) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hP : P j <;> by_cases hQ : Q j <;> simp [hP, hQ, abs_of_nonneg (hw j).1, (hw j).2]
    _ = ((Finset.univ.filter fun j : Fin n ↦ ¬ (P j ↔ Q j)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma local_improvement_eq_of_aligned_degDiff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA01 : ∀ i j : Fin n, 0 ≤ A i j ∧ A i j ≤ 1)
    {σ σTilde : Fin n → Fin 2} {M : ℝ}
    (hM : ((Finset.univ.filter fun j : Fin n ↦ σ j ≠ σTilde j).card : ℝ) ≤ M) :
    ((∀ i : Fin n, 2 * M < sameCommDeg A σ i - diffCommDeg A σ i) →
      ∀ i : Fin n,
        (let deg0 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j
         let deg1 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j
         if deg1 < deg0 then (0 : Fin 2) else 1) = σ i) ∧
    ((∀ i : Fin n, 2 * M < diffCommDeg A σ i - sameCommDeg A σ i) →
      ∀ i : Fin n,
        (let deg0 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j
         let deg1 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j
         if deg1 < deg0 then (0 : Fin 2) else 1) = 1 - σ i) := by
  have hdev : ∀ i : Fin n,
      (σ i = 0 →
        |((∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j) -
            (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j)) -
          (sameCommDeg A σ i - diffCommDeg A σ i)| ≤ 2 * M) ∧
      (σ i = 1 →
        |((∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j) -
            (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j)) -
          (sameCommDeg A σ i - diffCommDeg A σ i)| ≤ 2 * M) := by
    intro i
    have hcard_le : ∀ (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ j : Fin n, σ j = σTilde j → (P j ↔ Q j)) →
        ((Finset.univ.filter fun j : Fin n ↦ ¬ (P j ↔ Q j)).card : ℝ) ≤ M := by
      intro P Q _ _ himp
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hM
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, fun heq ↦ hj.2 (himp j heq)⟩
    refine ⟨fun hσ0 ↦ ?_, fun hσ1 ↦ ?_⟩
    · have h0 : |∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j -
          sameCommDeg A σ i| ≤ M := by
        rw [sameCommDeg_def]
        refine (abs_sum_filter_sub_le _ _ (fun j ↦ hA01 i j)).trans (hcard_le _ _ fun j hj ↦ ?_)
        rw [hσ0, hj]
      have h1 : |∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j -
          diffCommDeg A σ i| ≤ M := by
        rw [diffCommDeg_def]
        refine (abs_sum_filter_sub_le _ _ (fun j ↦ hA01 i j)).trans (hcard_le _ _ fun j hj ↦ ?_)
        rw [hσ0, ← hj]
        rcases (fin2_cases_inv (σ j) (σ j)).1 with hσj | hσj
        · refine ⟨fun h ↦ absurd h.2 (by rw [hσj]; decide),
            fun h ↦ absurd h (by rw [hσj]; decide)⟩
        · refine ⟨fun h ↦ by rw [h.2]; decide, fun _ ↦ ⟨fun hji ↦ ?_, hσj⟩⟩
          rw [hji, hσ0] at hσj; exact absurd hσj (by decide)
      have h0' := abs_le.mp h0
      have h1' := abs_le.mp h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h0 : |∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j -
          sameCommDeg A σ i| ≤ M := by
        rw [sameCommDeg_def]
        refine (abs_sum_filter_sub_le _ _ (fun j ↦ hA01 i j)).trans (hcard_le _ _ fun j hj ↦ ?_)
        rw [hσ1, hj]
      have h1 : |∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j -
          diffCommDeg A σ i| ≤ M := by
        rw [diffCommDeg_def]
        refine (abs_sum_filter_sub_le _ _ (fun j ↦ hA01 i j)).trans (hcard_le _ _ fun j hj ↦ ?_)
        rw [hσ1, ← hj]
        rcases (fin2_cases_inv (σ j) (σ j)).1 with hσj | hσj
        · refine ⟨fun h ↦ by rw [h.2]; decide, fun _ ↦ ⟨fun hji ↦ ?_, hσj⟩⟩
          rw [hji, hσ1] at hσj; exact absurd hσj (by decide)
        · refine ⟨fun h ↦ absurd h.2 (by rw [hσj]; decide),
            fun h ↦ absurd h (by rw [hσj]; decide)⟩
      have h0' := abs_le.mp h0
      have h1' := abs_le.mp h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun hgap i ↦ ?_, fun hgap i ↦ ?_⟩
  · rcases (fin2_cases_inv (σ i) (σ i)).1 with hσ | hσ
    · have hsub := (abs_le.mp ((hdev i).1 hσ)).1
      have hlt : ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j := by
        linarith [hgap i]
      simp [hlt, hσ]
    · have hsub := (abs_le.mp ((hdev i).2 hσ)).1
      have hlt : ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j := by
        linarith [hgap i]
      have hnot : ¬ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j := not_lt.mpr hlt.le
      simp [hnot, hσ]
  · rcases (fin2_cases_inv (σ i) (σ i)).1 with hσ | hσ
    · have hsub := (abs_le.mp ((hdev i).1 hσ)).2
      have hlt : ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j := by
        linarith [hgap i]
      have hnot : ¬ ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j := not_lt.mpr hlt.le
      simp [hnot, hσ]
    · have hsub := (abs_le.mp ((hdev i).2 hσ)).2
      have hlt : ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j <
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j := by
        linarith [hgap i]
      simp [hlt, hσ]

private lemma sameCommDeg_one_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) : sameCommDeg A (fun j ↦ 1 - σ j) i = sameCommDeg A σ i := by
  rw [sameCommDeg_def, sameCommDeg_def]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _
  rcases (fin2_cases_inv (σ j) (σ j)).1 with h1 | h1 <;>
    rcases (fin2_cases_inv (σ i) (σ i)).1 with h2 | h2 <;> simp [h1, h2]

private lemma diffCommDeg_one_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin 2)
    (i : Fin n) : diffCommDeg A (fun j ↦ 1 - σ j) i = diffCommDeg A σ i := by
  rw [diffCommDeg_def, diffCommDeg_def]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (fin2_cases_inv (σ j) (σ j)).1 with h1 | h1 <;>
    rcases (fin2_cases_inv (σ i) (σ i)).1 with h2 | h2 <;> simp [h1, h2]

private lemma clusteringLoss_eq_zero_of_eq {n : ℕ} {σ σHat : Fin n → Fin 2}
    (h : (∀ i, σHat i = σ i) ∨ (∀ i, σHat i = 1 - σ i)) :
    clusteringLoss σ σHat = 0 := by
  rw [clusteringLoss_def_priv]
  split_ifs with hn
  · rfl
  · rcases h with h0 | h1
    · have hcard : (Finset.univ.filter fun i : Fin n ↦ σ i ≠ σHat i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        simp [h0 i]
      rw [hcard, Nat.zero_min, Nat.cast_zero, zero_div]
    · have hcard : (Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - σHat i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hi := h1 i
        rcases (fin2_cases_inv (σ i) (σ i)).1 with hσ | hσ <;> simp [hi, hσ]
      rw [hcard, Nat.min_zero, Nat.cast_zero, zero_div]

private lemma hoscLocalImprovementAlg_loss_zero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA01 : ∀ i j : Fin n, 0 ≤ A i j ∧ A i j ≤ 1)
    {σ : Fin n → Fin 2} {μIn μOut M : ℝ}
    (hLoss : (n : ℝ) * clusteringLoss σ (hoscAlg μIn μOut A) ≤ M)
    (hDeg : (∀ i : Fin n, 2 * M < sameCommDeg A σ i - diffCommDeg A σ i) ∨
      (∀ i : Fin n, 2 * M < diffCommDeg A σ i - sameCommDeg A σ i)) :
    clusteringLoss σ (hoscLocalImprovementAlg μIn μOut A) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hloss_min :
      (min ((Finset.univ.filter fun j : Fin n ↦ σ j ≠ hoscAlg μIn μOut A j).card)
        ((Finset.univ.filter fun j : Fin n ↦ σ j ≠ 1 - hoscAlg μIn μOut A j).card) : ℝ) ≤ M := by
    rwa [clusteringLoss_def_priv, ite_eq_right hn.ne', mul_div_cancel₀ _ hn_pos.ne',
      Nat.cast_min] at hLoss
  rcases min_le_iff.mp hloss_min with h0 | h1
  · have hpair := local_improvement_eq_of_aligned_degDiff hA01 (by exact_mod_cast h0)
    apply clusteringLoss_eq_zero_of_eq
    rcases hDeg with hpos | hneg
    · refine Or.inl fun i ↦ ?_
      rw [hoscLocalImprovementAlg_def_priv]
      exact hpair.1 hpos i
    · refine Or.inr fun i ↦ ?_
      rw [hoscLocalImprovementAlg_def_priv]
      exact hpair.2 hneg i
  · let σ' : Fin n → Fin 2 := fun j ↦ 1 - σ j
    have hcard' : ((Finset.univ.filter fun j : Fin n ↦ σ' j ≠ hoscAlg μIn μOut A j).card : ℝ) ≤
        M := by
      have hset : (Finset.univ.filter fun j : Fin n ↦ σ' j ≠ hoscAlg μIn μOut A j) =
          Finset.univ.filter fun j : Fin n ↦ σ j ≠ 1 - hoscAlg μIn μOut A j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ']
        exact (fin2_ne_one_sub_iff (σ j) (hoscAlg μIn μOut A j)).symm
      rw [hset]
      exact_mod_cast h1
    have hpair := local_improvement_eq_of_aligned_degDiff hA01 hcard'
    apply clusteringLoss_eq_zero_of_eq
    rcases hDeg with hpos | hneg
    · have hpos' : ∀ i : Fin n, 2 * M < sameCommDeg A σ' i - diffCommDeg A σ' i := by
        intro i; rw [sameCommDeg_one_sub, diffCommDeg_one_sub]; exact hpos i
      refine Or.inr fun i ↦ ?_
      rw [hoscLocalImprovementAlg_def_priv]
      exact hpair.1 hpos' i
    · have hneg' : ∀ i : Fin n, 2 * M < diffCommDeg A σ' i - sameCommDeg A σ' i := by
        intro i; rw [sameCommDeg_one_sub, diffCommDeg_one_sub]; exact hneg i
      refine Or.inl fun i ↦ ?_
      rw [hoscLocalImprovementAlg_def_priv]
      exact (hpair.2 hneg' i).trans (fin2_cases_inv (σ i) (σ i)).2

/-- Theorem 4 (`thm:exact_recovery_sgbm`): under the Fourier isolation conditions (9)–(10) and
`μ_in ≠ μ_out`, Algorithm 2 (`hoscLocalImprovementAlg`) is strongly consistent
(`IsStronglyConsistent`), achieving exact recovery with probability tending to `1` in both the
assortative (`μ_out < μ_in`) and disassortative (`μ_in < μ_out`) regimes. -/
theorem thm_exact_recovery_sgbm {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    IsStronglyConsistent d FIn FOut
      (fun _ ↦ hoscLocalImprovementAlg (edgeDensity FIn) (edgeDensity FOut)) := by
  rw [isStronglyConsistent_iff_priv]
  obtain ⟨K, hK, hlog_tend⟩ := thm_almost_recovery_sgbm_log hIn hOut hSum hDiff hne
  set μIn := edgeDensity FIn
  set μOut := edgeDensity FOut
  have hμOut_pos : 0 < μOut := by
    have hnonneg : 0 ≤ μOut := integral_nonneg fun x ↦ (hOut.2.1 x).1
    have hne0 : μOut ≠ 0 := by
      intro h0
      have hs0 := hSum 0
      rw [← edgeDensity_eq_fourier_zero FIn, ← edgeDensity_eq_fourier_zero FOut] at hs0
      apply hs0
      change μIn + μOut = μIn - μOut
      rw [h0, add_zero, sub_zero]
    exact lt_of_le_of_ne hnonneg hne0.symm
  have hμIn_nonneg : 0 ≤ μIn := integral_nonneg fun x ↦ (hIn.2.1 x).1
  have hμSum_pos : 0 < μIn + μOut := by linarith
  have hlog_div : Tendsto (fun n : ℝ ↦ Real.log n / n) atTop (𝓝 0) := by
    simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htend_scaled :
      Tendsto (fun k : ℕ ↦ (2 * K) ^ 2 * (Real.log ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hlog_div.comp tendsto_two_mul_natCast_atTop).const_mul ((2 * K) ^ 2)
  have hlog_ge1 : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_two_mul_natCast_atTop).eventually
      (eventually_ge_atTop 1)
  have hcmp_ev : ∀ᶠ k : ℕ in atTop,
      2 * (K * Real.log ((2 * k : ℕ) : ℝ)) <
        Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hlog_ge1,
      htend_scaled.eventually (eventually_lt_nhds (mul_pos two_pos hμSum_pos))]
      with k hk1 hlog1 hdiv
    have hn_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((2 * k : ℕ) : ℝ) := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hn_pos] at hdiv
    rw [Real.lt_sqrt (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hdiv hlog_pos
    linarith [show (2 * (K * Real.log ((2 * k : ℕ) : ℝ))) ^ 2 =
        ((2 * K) ^ 2 * Real.log ((2 * k : ℕ) : ℝ)) * Real.log ((2 * k : ℕ) : ℝ) by ring,
      show 2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ) =
        2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ) by ring]
  let badExact : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
    0 < clusteringLoss ω.1.1
      (hoscLocalImprovementAlg μIn μOut (sgbmAdjMatrix FIn FOut ω))}
  let badLog : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
    K * Real.log ((2 * k : ℕ) : ℝ) <
      ((2 * k : ℕ) : ℝ) *
        clusteringLoss ω.1.1 (hoscAlg μIn μOut (sgbmAdjMatrix FIn FOut ω))}
  have hA01 : ∀ (k : ℕ) (ω : SGBMSpace d k) (i j : Fin (2 * k)),
      0 ≤ sgbmAdjMatrix FIn FOut ω i j ∧ sgbmAdjMatrix FIn FOut ω i j ≤ 1 := by
    intro k ω i j
    rcases sgbmAdjMatrix_mem_zero_one FIn FOut ω i j with h0 | h1
    · simp [h0]
    · simp [h1]
  rcases lt_or_gt_of_ne hne with hdis | hass
  · have hdeg := sgbm_neighbor_count_concentration_disassortative hIn hOut hdis
    let badDeg : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
      ∃ i : Fin (2 * k),
        diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
            Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))}
    have hsum_tend : Tendsto (fun k : ℕ ↦
        (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_two_mul_natCast_atTop
      simpa only [add_zero] using hlog_tend.add h1
    have hbound_ev : ∀ᶠ k : ℕ in atTop,
        (sgbmMeasure d k).real (badExact k) ≤
          (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hdeg, hcmp_ev] with k hk1 hdegk hcmp
      have hsub : badExact k ⊆ badLog k ∪ badDeg k := by
        intro ω hω
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hloss_le : ((2 * k : ℕ) : ℝ) * clusteringLoss ω.1.1
            (hoscAlg μIn μOut (sgbmAdjMatrix FIn FOut ω)) ≤ K * Real.log ((2 * k : ℕ) : ℝ) :=
          not_lt.mp hnot.1
        have hdeg_ge : ∀ i : Fin (2 * k),
            2 * (K * Real.log ((2 * k : ℕ) : ℝ)) <
              diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i := by
          intro i
          have hi : Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) *
              Real.log ((2 * k : ℕ) : ℝ)) ≤
              diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i := by
            by_contra hlt
            exact hnot.2 ⟨i, not_le.mp hlt⟩
          exact hcmp.trans_le hi
        have hzero := hoscLocalImprovementAlg_loss_zero (by omega : 0 < 2 * k) (hA01 k ω)
          hloss_le (Or.inr hdeg_ge)
        change 0 < clusteringLoss ω.1.1 _ at hω
        linarith
      calc (sgbmMeasure d k).real (badExact k)
          ≤ (sgbmMeasure d k).real (badLog k ∪ badDeg k) := measureReal_mono hsub
        _ ≤ (sgbmMeasure d k).real (badLog k) + (sgbmMeasure d k).real (badDeg k) :=
            measureReal_union_le _ _
        _ ≤ (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ) :=
            add_le_add le_rfl hdegk
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev
  · have hdeg := sgbm_neighbor_count_concentration hIn hOut hass
    let badDeg : ∀ k : ℕ, Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
      ∃ i : Fin (2 * k),
        sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
          diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i <
            Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ))}
    have hsum_tend : Tendsto (fun k : ℕ ↦
        (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_two_mul_natCast_atTop
      simpa only [add_zero] using hlog_tend.add h1
    have hbound_ev : ∀ᶠ k : ℕ in atTop,
        (sgbmMeasure d k).real (badExact k) ≤
          (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hdeg, hcmp_ev] with k hk1 hdegk hcmp
      have hsub : badExact k ⊆ badLog k ∪ badDeg k := by
        intro ω hω
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hloss_le : ((2 * k : ℕ) : ℝ) * clusteringLoss ω.1.1
            (hoscAlg μIn μOut (sgbmAdjMatrix FIn FOut ω)) ≤ K * Real.log ((2 * k : ℕ) : ℝ) :=
          not_lt.mp hnot.1
        have hdeg_ge : ∀ i : Fin (2 * k),
            2 * (K * Real.log ((2 * k : ℕ) : ℝ)) <
              sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i := by
          intro i
          have hi : Real.sqrt (2 * (μIn + μOut) * ((2 * k : ℕ) : ℝ) *
              Real.log ((2 * k : ℕ) : ℝ)) ≤
              sameCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i -
                diffCommDeg (sgbmAdjMatrix FIn FOut ω) ω.1.1 i := by
            by_contra hlt
            exact hnot.2 ⟨i, not_le.mp hlt⟩
          exact hcmp.trans_le hi
        have hzero := hoscLocalImprovementAlg_loss_zero (by omega : 0 < 2 * k) (hA01 k ω)
          hloss_le (Or.inl hdeg_ge)
        change 0 < clusteringLoss ω.1.1 _ at hω
        linarith
      calc (sgbmMeasure d k).real (badExact k)
          ≤ (sgbmMeasure d k).real (badLog k ∪ badDeg k) := measureReal_mono hsub
        _ ≤ (sgbmMeasure d k).real (badLog k) + (sgbmMeasure d k).real (badDeg k) :=
            measureReal_union_le _ _
        _ ≤ (sgbmMeasure d k).real (badLog k) + 1 / ((2 * k : ℕ) : ℝ) :=
            add_le_add le_rfl hdegk
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

end Papers.arxiv_2009_11353
