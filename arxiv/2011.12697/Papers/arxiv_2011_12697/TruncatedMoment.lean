module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepskiĭ-type
   stopping rule for the covariance estimation of multi-dimensional Lévy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.Concentration
public import Papers.arxiv_2011_12697.UniformCharFun
public import Papers.arxiv_2011_12697.NeumannLemma
public import Papers.arxiv_2011_12697.TruncatedCharFun

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Uniform Truncated Characteristic Moment Bounds (`\label{unk}`, Section 2.1)

Uniform `2q`-th (`1 ≤ q`) and quadratic (`q = 1`) moment bounds for the truncated inverse
empirical characteristic function on both diagonal (`𝒜`) and anti-diagonal (`𝒜̃`) sets for
Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance estimation of
multi-dimensional Lévy processes* (`arXiv:2011.12697`):

* `lemma_unk_diag_pow`, `lemma_unk_diag` (Bochner `⨆ r : ℚ` and outer-measure `⨆ U : ℝ` forms).
* `lemma_unk_antiDiag_pow`, `lemma_unk_antiDiag` (anti-diagonal reflections).

## Source correspondence

* `EstimationAdaptiveLep.tex`: Section 2.1, Lemma `\label{unk}` (`L357-364`, `L1368-1386`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

private lemma truncatedInvCharFun_ratio_le_on_event {κ δ t₀ q : ℝ} (hκ : 0 < κ) (ht₀ : 0 < t₀)
    (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) {xvec : Fin n → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {U : ℝ}
    (hclose : ‖empiricalCharFun2D xvec (diagVec U) - φ (diagVec U)‖ ≤
      t₀ * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) :
    ‖truncatedInvCharFun κ δ xvec (diagVec U) - (φ (diagVec U))⁻¹‖ ^ (2 * q) *
        (((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
            ‖φ (diagVec U)‖ ^ 4) ⊓
          (‖φ (diagVec U)‖ ^ (-2 : ℤ))) ^ q)⁻¹ ≤
      (max 1 (2 * t₀ / κ) + 2) ^ (2 * q) * (max 1 (2 * t₀ / κ) + 1) ^ (2 * q) *
        (max 1 (κ / 2)) ^ (2 * q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hw_pos : 0 < logWeight δ U := logWeight_pos δ U
  by_cases hn1 : n = 1
  · subst hn1
    exact (show _ = (0 : ℝ) by simp [Real.log_one, Real.zero_rpow hq_pos.ne']).trans_le
      (by positivity)
  by_cases hφ0 : φ (diagVec U) = 0
  · exact (show _ = (0 : ℝ) by simp [hφ0, Real.zero_rpow hq_pos.ne']).trans_le (by positivity)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ n))
  let M : ℝ := max 1 (2 * t₀ / κ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_le : t₀ ≤ M * (κ / 2) := by
    have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * t₀ / κ)) (half_pos hκ).le
    rwa [show (2 * t₀ / κ) * (κ / 2) = t₀ by field_simp [hκ.ne']] at this
  have hD_le := truncatedInvCharFun_sub_norm_le_of_close_all_mul hκ.le hM_pos hn hφ0
    (hclose.trans <| by
      rw [diagVec_apply, thr_eq_of_n_ge_one κ δ hn U]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le (Real.sqrt_nonneg _))
        (inv_nonneg.mpr hw_pos.le)).trans_eq (by ring))
  rw [diagVec_apply, thr_eq_of_n_ge_one κ δ hn U] at hD_le
  have hφ_pos : 0 < ‖φ (diagVec U)‖ := norm_pos_iff.mpr hφ0
  have hS₁_pos : 0 < Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ / ‖φ (diagVec U)‖ ^ 4 :=
    by rw [zpow_neg, zpow_two]; positivity
  let C₁ : ℝ := (M + 2) * (M + 1) * max 1 (κ / 2)
  have hC₁_pos : 0 < C₁ := by positivity
  have h1 : ‖truncatedInvCharFun κ δ xvec (diagVec U) - (φ (diagVec U))⁻¹‖ ≤
      C₁ * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ / ‖φ (diagVec U)‖ ^ 2 :=
    (hD_le.trans (min_le_left _ _)).trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.sqrt_nonneg _)) (inv_nonneg.mpr hw_pos.le))
        (by positivity)).trans_eq (by dsimp only [C₁]; ring)) (sq_nonneg _))
  have h2 : ‖truncatedInvCharFun κ δ xvec (diagVec U) - (φ (diagVec U))⁻¹‖ ≤
      C₁ * ‖(φ (diagVec U))⁻¹‖ :=
    (hD_le.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right
      (by have hM1 : (1 : ℝ) ≤ (M + 1) * max 1 (κ / 2) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (le_max_left _ _)
          dsimp only [C₁]; nlinarith) (norm_nonneg _))
  have h_pow_q := Real.rpow_le_rpow (sq_nonneg _) ((sq_sub_norm_le_min_of_bounds (δ := δ)
    hn h1 h2 rfl).trans_eq (mul_min_of_nonneg _ _ (sq_nonneg C₁)).symm) hq_pos.le
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
    Real.mul_rpow (sq_nonneg C₁) (lt_min hS₁_pos (by positivity)).le, ← Real.rpow_natCast C₁ 2,
    ← Real.rpow_mul hC₁_pos.le,
    ← mul_inv_le_iff₀ (Real.rpow_pos_of_pos (lt_min hS₁_pos (by positivity)) _)] at h_pow_q
  refine h_pow_q.trans_eq ?_; dsimp only [C₁, M]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  push_cast; ring

private lemma truncatedInvCharFun_ratio_le_worst_case {κ δ q : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) (xvec : Fin n → EuclideanSpace ℝ (Fin 2))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀] (U : ℝ) :
    ‖truncatedInvCharFun κ δ xvec (diagVec U) - (charFun μ₀ (diagVec U))⁻¹‖ ^ (2 * q) *
        (((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
            ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
          (‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) ^ q)⁻¹ ≤
      (2 : ℝ) ^ (4 * q) * ((2 / κ) ^ (2 * q) + 1) * (n : ℝ) ^ (2 * q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hn1 : n = 1
  · subst hn1; exact (show _ = (0 : ℝ) by simp [Real.log_one, Real.zero_rpow hq_pos.ne']
      ).trans_le (by positivity)
  by_cases hφ0 : charFun μ₀ (diagVec U) = 0
  · exact (show _ = (0 : ℝ) by simp [hφ0, Real.zero_rpow hq_pos.ne']).trans_le (by positivity)
  have hn2 : 2 ≤ n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_ge_half : 1 / 2 ≤ Real.log n := by
    have h := Real.log_lt_log (Real.exp_pos 1)
      (show Real.exp 1 < (2 : ℝ) ^ 2 by linarith [Real.exp_one_lt_d9])
    rw [Real.log_exp, Real.log_pow] at h; push_cast at h
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hn_div_log : (n : ℝ) / Real.log n ≤ 2 * (n : ℝ) := by rw [div_le_iff₀ hlog_pos]; nlinarith
  have h_n_div_log_ge1 : 1 ≤ (n : ℝ) / Real.log n :=
    (one_le_div hlog_pos).mpr ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
  set φ₀ : ℂ := charFun μ₀ (diagVec U)
  have hφ_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ0
  have hφ_le1 : ‖φ₀‖ ≤ 1 := norm_charFun_le_one _
  have hw_pos : 0 < logWeight δ U := logWeight_pos δ U
  have hw_le1 : logWeight δ U ≤ 1 := logWeight_le_one hδ.le U
  set thr : ℝ := thresholdKappa κ δ n U * (Real.sqrt n)⁻¹
  have hthr_eq : thr = (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ :=
    thr_eq_of_n_ge_one κ δ hn U
  have hthr_pos : 0 < thr := by rw [hthr_eq]; positivity
  have h_norm_t := norm_truncatedInvCharFun_le_thr_inv xvec (diagVec U)
    (by simpa [diagVec_apply] using hthr_pos)
  rw [diagVec_apply] at h_norm_t
  have hD_le : ‖truncatedInvCharFun κ δ xvec (diagVec U) - φ₀⁻¹‖ ≤ 2 * max thr⁻¹ ‖φ₀‖⁻¹ :=
    (norm_sub_le _ _).trans <| by
      rw [norm_inv]; linarith [h_norm_t, le_max_left thr⁻¹ ‖φ₀‖⁻¹, le_max_right thr⁻¹ ‖φ₀‖⁻¹]
  have hD_pow : ‖truncatedInvCharFun κ δ xvec (diagVec U) - φ₀⁻¹‖ ^ (2 * q) ≤
      (2 : ℝ) ^ (2 * q) * (thr ^ (-(2 * q)) + ‖φ₀‖ ^ (-(2 * q))) := by
    have hmax : (max thr⁻¹ ‖φ₀‖⁻¹) ^ (2 * q) ≤ thr ^ (-(2 * q)) + ‖φ₀‖ ^ (-(2 * q)) := by
      rcases max_cases thr⁻¹ ‖φ₀‖⁻¹ with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        rw [hm, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] <;>
        linarith [Real.rpow_nonneg hthr_pos.le (-(2 * q)), Real.rpow_nonneg hφ_pos.le (-(2 * q))]
    exact ((Real.rpow_le_rpow (norm_nonneg _) hD_le (by positivity)).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))).trans (mul_le_mul_of_nonneg_left hmax
        (by positivity))
  let S₁ : ℝ := Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ / ‖φ₀‖ ^ 4
  let S₂ : ℝ := ‖φ₀‖ ^ (-2 : ℤ)
  have h_low_S : ‖φ₀‖ ^ (-2 : ℤ) * (Real.log n / n) ≤ S₁ ⊓ S₂ := by
    refine le_min ?_ (mul_le_of_le_one_right (by positivity)
      ((div_le_one hn_pos).mpr ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))))
    have hw_ge1 : (1 : ℝ) ≤ (logWeight δ U) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, ← sq]
      exact (one_le_inv₀ (sq_pos_of_pos hw_pos)).mpr (pow_le_one₀ hw_pos.le hw_le1)
    have hφ_le_sq : ‖φ₀‖ ^ 4 ≤ ‖φ₀‖ ^ 2 := by
      nlinarith [sq_nonneg ‖φ₀‖, pow_le_one₀ hφ_pos.le hφ_le1 (n := 2)]
    dsimp only [S₁]
    rw [show ‖φ₀‖ ^ (-2 : ℤ) * (Real.log n / n) = Real.log n * 1 * (n : ℝ)⁻¹ * (‖φ₀‖ ^ 2)⁻¹ by
        rw [zpow_neg, zpow_two, ← sq]; ring, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge1 hlog_pos.le)
      (by positivity)) ((inv_le_inv₀ (by positivity) (by positivity)).mpr hφ_le_sq)
      (by positivity) (by positivity)
  have h_inv_S : ((S₁ ⊓ S₂) ^ q)⁻¹ ≤ ‖φ₀‖ ^ (2 * q) * ((n : ℝ) / Real.log n) ^ q := by
    have hlow_pos : 0 < ‖φ₀‖ ^ (-2 : ℤ) * (Real.log n / n) := by positivity
    refine ((inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hlow_pos h_low_S) q)
      (Real.rpow_pos_of_pos hlow_pos q)).mpr
      (Real.rpow_le_rpow hlow_pos.le h_low_S hq_pos.le)).trans_eq ?_
    rw [← Real.rpow_neg hlow_pos.le, Real.mul_rpow (by positivity) (by positivity),
      show ‖φ₀‖ ^ (-2 : ℤ) = ‖φ₀‖ ^ (-2 : ℝ) by norm_cast, ← Real.rpow_mul hφ_pos.le,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      show (-2 : ℝ) * -q = 2 * q by ring]
  have h_thr_le : thr ^ (-(2 * q)) ≤ (2 / κ) ^ (2 * q) * ((n : ℝ) / Real.log n) ^ q := by
    have h_inv : thr⁻¹ = (2 / κ) * Real.sqrt ((n : ℝ) / Real.log n) * logWeight δ U := by
      rw [hthr_eq, Real.sqrt_div hlog_pos.le, Real.sqrt_div hn_pos.le]
      field_simp [hκ.ne', hlog_pos.ne', hw_pos.ne', hn_pos.ne']
    rw [Real.rpow_neg hthr_pos.le, ← Real.inv_rpow hthr_pos.le, h_inv,
      Real.mul_rpow (by positivity) hw_pos.le, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 * q) = q by ring]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hw_pos.le hw_le1 (by positivity))
  have h_sum_mul : (thr ^ (-(2 * q)) + ‖φ₀‖ ^ (-(2 * q))) * ‖φ₀‖ ^ (2 * q) ≤
      ((2 / κ) ^ (2 * q) + 1) * ((n : ℝ) / Real.log n) ^ q := by
    rw [add_mul, ← Real.rpow_add hφ_pos, neg_add_cancel, Real.rpow_zero]
    exact (add_le_add ((mul_le_mul h_thr_le (Real.rpow_le_one (norm_nonneg _) hφ_le1
      (by positivity : 0 ≤ 2 * q)) (by positivity) (by positivity)).trans_eq (mul_one _))
      (Real.one_le_rpow h_n_div_log_ge1 hq_pos.le)).trans_eq (by ring)
  calc ‖truncatedInvCharFun κ δ xvec (diagVec U) - φ₀⁻¹‖ ^ (2 * q) * ((S₁ ⊓ S₂) ^ q)⁻¹
      ≤ (2 : ℝ) ^ (2 * q) * (thr ^ (-(2 * q)) + ‖φ₀‖ ^ (-(2 * q))) *
          (‖φ₀‖ ^ (2 * q) * ((n : ℝ) / Real.log n) ^ q) :=
        mul_le_mul hD_pow h_inv_S (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (2 * q) * ((thr ^ (-(2 * q)) + ‖φ₀‖ ^ (-(2 * q))) * ‖φ₀‖ ^ (2 * q)) *
          ((n : ℝ) / Real.log n) ^ q := by ring
    _ ≤ (2 : ℝ) ^ (2 * q) * (((2 / κ) ^ (2 * q) + 1) * ((n : ℝ) / Real.log n) ^ q) *
          ((n : ℝ) / Real.log n) ^ q := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_sum_mul (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (2 * q) * ((2 / κ) ^ (2 * q) + 1) * ((n : ℝ) / Real.log n) ^ (2 * q) := by
        rw [mul_assoc, mul_assoc _ (((n : ℝ) / Real.log n) ^ q),
          ← Real.rpow_add (by positivity), show q + q = 2 * q by ring]; ring
    _ ≤ (2 : ℝ) ^ (4 * q) * ((2 / κ) ^ (2 * q) + 1) * (n : ℝ) ^ (2 * q) := by
        refine (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hn_div_log
          (by positivity)).trans_eq (Real.mul_rpow (by norm_num) hn_pos.le)) (by positivity)
          ).trans_eq ?_
        rw [← mul_assoc, mul_right_comm ((2 : ℝ) ^ (2 * q)),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 2 * q + 2 * q = 4 * q by ring]

/-- Repaired Lemma `\label{unk}` (`L357-364`) for general powers `2 * q` (`1 ≤ q`) on the
diagonal `𝒜`: proved in BOTH the measurable Bochner `⨆ r : ℚ` expectation bound AND the
outer-measure/lintegral `⨆ U : ℝ` bound, using `t₀ = √(32 * (2 * q)) + 1` in
`lemma_uniform_diag` so `ℙ(ℰ(t₀)ᶜ) ≤ C₀ n^{-2q}` cancels the uniform `O((n / log n)^{2q})`
worst-case bound. -/
theorem lemma_unk_diag_pow {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ κ q : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hq : 1 ≤ q) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        (∫ ω, (⨆ r : ℚ,
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec r) -
                (charFun μ₀ (diagVec r))⁻¹‖ ^ (2 * q) *
              (((Real.log n * (logWeight δ r) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (diagVec r)‖ ^ 4) ⊓
                (‖charFun μ₀ (diagVec r)‖ ^ (-2 : ℤ))) ^ q)⁻¹) ∂μ ≤ C) ∧
        (∫⁻ ω, (⨆ U : ℝ, ENNReal.ofReal
            (‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
                (charFun μ₀ (diagVec U))⁻¹‖ ^ (2 * q) *
              (((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
                (‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) ^ q)⁻¹)) ∂μ ≤
            ENNReal.ofReal C) := by
  let β : ℝ := 1
  let t₀ : ℝ := Real.sqrt (32 * (2 * q)) + β
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀, β]; positivity
  obtain ⟨C₀, hC₀_pos, h_unif⟩ := lemma_uniform_diag hγ hInt hδ zero_lt_one (show β < t₀ by
    have := Real.sqrt_pos.mpr (by linarith : 0 < 32 * (2 * q)); dsimp [t₀]; linarith)
  have h_exp_eq : (t₀ - β) ^ 2 / 32 = 2 * q := by
    dsimp only [t₀]; rw [add_sub_cancel_right, Real.sq_sqrt (by linarith)]; ring
  let C_good : ℝ := (max 1 (2 * t₀ / κ) + 2) ^ (2 * q) * (max 1 (2 * t₀ / κ) + 1) ^ (2 * q) *
    (max 1 (κ / 2)) ^ (2 * q)
  let C_bad : ℝ := (2 : ℝ) ^ (4 * q) * ((2 / κ) ^ (2 * q) + 1)
  let C : ℝ := C_good + C_bad * C₀
  have hCg_pos : 0 < C_good := by dsimp only [C_good]; positivity
  have hCb_pos : 0 < C_bad := by dsimp only [C_bad]; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ratio : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ := fun xvec U ↦
    ‖truncatedInvCharFun κ δ xvec (diagVec U) - (charFun μ₀ (diagVec U))⁻¹‖ ^ (2 * q) *
      (((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
          ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓ (‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) ^ q)⁻¹
  have hratio_bad : ∀ xvec U, ratio xvec U ≤ C_bad * (n : ℝ) ^ (2 * q) :=
    fun xvec U ↦ truncatedInvCharFun_ratio_le_worst_case hδ hκ hq hn xvec μ₀ U
  have hratio_good : ∀ xvec U,
      (∀ V : ℝ, ‖empiricalCharFun2D xvec (diagVec V) - charFun μ₀ (diagVec V)‖ ≤
        t₀ * Real.sqrt (Real.log n / n) * (logWeight δ V)⁻¹) → ratio xvec U ≤ C_good :=
    fun xvec U hfav ↦ truncatedInvCharFun_ratio_le_on_event hκ ht₀_pos hq hn (hfav U)
  let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Φ : Ω → Fin n → EuclideanSpace ℝ (Fin 2) := fun ω k ↦ Y k ω
  have hΦ_aem : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable
  have hmap : μ.map Φ = πμ₀ := pi_map_iid hY_indep hY_law
  let W_rat : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦ ⨆ r : ℚ, ratio xvec r
  have hW_meas : Measurable W_rat := Measurable.iSup fun r ↦
    ((((measurable_truncatedInvCharFun_at κ δ (diagVec r)).sub
      measurable_const).norm).pow_const (2 * q)).mul measurable_const
  have hW_int : Integrable W_rat πμ₀ := Integrable.of_bound hW_meas.aestronglyMeasurable
    (C_bad * (n : ℝ) ^ (2 * q)) (ae_of_all _ fun xvec ↦ by
      rw [Real.norm_of_nonneg (iSup_nonneg fun r ↦ by dsimp only [ratio]; positivity)]
      exact ciSup_le fun r ↦ hratio_bad xvec r)
  let E_π : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    favorableEventDiag (4 * t₀) δ (charFun μ₀) (fun (j : Fin n) xvec ↦ xvec j)
  have hE_π_meas : MeasurableSet E_π :=
    measurableSet_favorableEventDiag (4 * t₀) δ continuous_charFun fun j ↦ measurable_pi_apply j
  have hE_π_tail : πμ₀.real E_πᶜ ≤ C₀ * (n : ℝ) ^ (-(2 * q)) := by
    have hsub : E_πᶜ ⊆ {xvec | ∃ U : ℝ, t₀ * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
        ‖empiricalCharFun2D xvec (diagVec U) - charFun μ₀ (diagVec U)‖} := by
      rintro xvec hx; rw [Set.mem_compl_iff, mem_favorableEventDiag_iff, not_forall] at hx
      obtain ⟨U, hU⟩ := hx
      exact ⟨U, le_of_not_ge (by simpa [show (4 * t₀ / 4 : ℝ) = t₀ by ring] using hU)⟩
    have h_ev := h_unif hn (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable))
      (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ μ₀) j).map_eq⟩)
    rw [h_exp_eq] at h_ev; exact (measureReal_mono hsub).trans h_ev
  have h_C_eq : C_good + C₀ * (n : ℝ) ^ (-(2 * q)) * (C_bad * (n : ℝ) ^ (2 * q)) = C := by
    have h_np : (n : ℝ) ^ (-(2 * q)) * (n : ℝ) ^ (2 * q) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    dsimp only [C]
    rw [show C_good + C₀ * (n : ℝ) ^ (-(2 * q)) * (C_bad * (n : ℝ) ^ (2 * q)) =
      C_good + C_bad * C₀ * ((n : ℝ) ^ (-(2 * q)) * (n : ℝ) ^ (2 * q)) by ring, h_np, mul_one]
  refine ⟨?_, ?_⟩
  · change ∫ ω, W_rat (Φ ω) ∂μ ≤ C
    rw [← integral_map hΦ_aem hW_meas.aestronglyMeasurable, hmap]
    have hW_pt : ∀ xvec, W_rat xvec ≤
        C_good + E_πᶜ.indicator (fun _ ↦ C_bad * (n : ℝ) ^ (2 * q)) xvec := fun xvec ↦ by
      by_cases hx : xvec ∈ E_π
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
        exact ciSup_le fun r ↦ hratio_good xvec r fun V ↦ by
          simpa [show (4 * t₀ / 4 : ℝ) = t₀ by ring] using (mem_favorableEventDiag_iff.mp hx) V
      · rw [Set.indicator_of_mem (show xvec ∈ E_πᶜ from hx)]
        linarith [ciSup_le fun r : ℚ ↦ hratio_bad xvec r]
    have h_ind_int : Integrable (E_πᶜ.indicator fun _ ↦ C_bad * (n : ℝ) ^ (2 * q)) πμ₀ :=
      (integrable_const _).indicator hE_π_meas.compl
    refine (integral_mono hW_int ((integrable_const C_good).add h_ind_int) hW_pt).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (integrable_const C_good) h_ind_int, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hE_π_meas.compl, smul_eq_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE_π_tail (by positivity))).trans_eq h_C_eq
  · let E_Ω : Set Ω := favorableEventDiag (4 * t₀) δ (charFun μ₀) Y
    have hE_Ω_tail : μ.real E_Ωᶜ ≤ C₀ * (n : ℝ) ^ (-(2 * q)) := by
      have hsub : E_Ωᶜ = Φ ⁻¹' E_πᶜ := by
        ext ω
        simp only [E_Ω, E_π, Φ, Set.mem_compl_iff, Set.mem_preimage, mem_favorableEventDiag_iff]
      rw [hsub, Measure.real, ← Measure.map_apply_of_aemeasurable hΦ_aem hE_π_meas.compl, hmap]
      exact hE_π_tail
    have h_pt_lin : ∀ ω, (⨆ U : ℝ, ENNReal.ofReal (ratio (Φ ω) U)) ≤ ENNReal.ofReal C_good +
        E_Ωᶜ.indicator (fun _ ↦ ENNReal.ofReal (C_bad * (n : ℝ) ^ (2 * q))) ω := fun ω ↦ by
      by_cases hω : ω ∈ E_Ω
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
        exact iSup_le fun U ↦ ENNReal.ofReal_le_ofReal (hratio_good (Φ ω) U fun V ↦ by
          simpa [show (4 * t₀ / 4 : ℝ) = t₀ by ring] using (mem_favorableEventDiag_iff.mp hω) V)
      · rw [Set.indicator_of_mem hω]
        exact (iSup_le fun U ↦ ENNReal.ofReal_le_ofReal (hratio_bad (Φ ω) U)).trans le_add_self
    refine (lintegral_mono h_pt_lin).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add le_rfl ((lintegral_indicator_const_le E_Ωᶜ _).trans
      (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_toReal (measure_ne_top μ E_Ωᶜ)) ▸
        ENNReal.ofReal_le_ofReal hE_Ω_tail) bot_le))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hCg_pos.le (by positivity)]
    congr 1; linarith [h_C_eq]

/-- Repaired Lemma `\label{unk}` (`L357-362`) on the diagonal `𝒜` (`q = 1`): proved in both
Bochner `⨆ r : ℚ` and `lintegral` `⨆ U : ℝ` forms. -/
theorem lemma_unk_diag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        (∫ ω, (⨆ r : ℚ,
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec r) -
                (charFun μ₀ (diagVec r))⁻¹‖ ^ 2 *
              ((Real.log n * (logWeight δ r) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (diagVec r)‖ ^ 4) ⊓
                (‖charFun μ₀ (diagVec r)‖ ^ (-2 : ℤ)))⁻¹) ∂μ ≤ C) ∧
        (∫⁻ ω, (⨆ U : ℝ, ENNReal.ofReal
            (‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
                (charFun μ₀ (diagVec U))⁻¹‖ ^ 2 *
              ((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
                (‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ)))⁻¹)) ∂μ ≤
            ENNReal.ofReal C) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_unk_diag_pow hγ hInt hδ hκ (q := 1) le_rfl
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  have hrpow : ∀ x y : ℝ, x ^ (2 * (1 : ℝ)) * (y ^ (1 : ℝ))⁻¹ = x ^ 2 * y⁻¹ := fun x y ↦ by
    rw [mul_one, Real.rpow_two, Real.rpow_one]
  simpa only [hrpow] using hbd hn hY_indep hY_law

private def flipSecondTcf (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, -x 1]

private lemma flipSecondTcf_measurable : Measurable flipSecondTcf :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable

private lemma norm_flipSecondTcf (x : EuclideanSpace ℝ (Fin 2)) : ‖flipSecondTcf x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flipSecondTcf]

private lemma inner_diagVec_flipSecondTcf (U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagVec U, flipSecondTcf x⟫ = ⟪antiDiagVec U, x⟫ := by
  rw [inner_diagVec, inner_antiDiagVec]; simp [flipSecondTcf, sub_eq_add_neg]

/-- Anti-diagonal counterpart of `lemma_unk_diag_pow` for `1 ≤ q`. -/
theorem lemma_unk_antiDiag_pow {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ κ q : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hq : 1 ≤ q) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        (∫ ω, (⨆ r : ℚ,
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec r) -
                (charFun μ₀ (antiDiagVec r))⁻¹‖ ^ (2 * q) *
              (((Real.log n * (logWeight δ r) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (antiDiagVec r)‖ ^ 4) ⊓
                (‖charFun μ₀ (antiDiagVec r)‖ ^ (-2 : ℤ))) ^ q)⁻¹) ∂μ ≤ C) ∧
        (∫⁻ ω, (⨆ U : ℝ, ENNReal.ofReal
            (‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U) -
                (charFun μ₀ (antiDiagVec U))⁻¹‖ ^ (2 * q) *
              (((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (antiDiagVec U)‖ ^ 4) ⊓
                (‖charFun μ₀ (antiDiagVec U)‖ ^ (-2 : ℤ))) ^ q)⁻¹)) ∂μ ≤
            ENNReal.ofReal C) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map flipSecondTcf
  have hInt_ν : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) ν₀ :=
    (integrable_map_measure
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable)
      flipSecondTcf_measurable.aemeasurable).mpr
      (hInt.congr (ae_of_all _ fun x ↦ by simp [Function.comp_apply, norm_flipSecondTcf]))
  obtain ⟨C, hC_pos, hbd⟩ := lemma_unk_diag_pow hγ hInt_ν hδ hκ hq
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ flipSecondTcf (Y j ω)
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun _ ↦ flipSecondTcf) fun _ ↦ flipSecondTcf_measurable
  have hZ_law : ∀ j, HasLaw (Z j) ν₀ μ := fun j ↦
    ⟨flipSecondTcf_measurable.comp_aemeasurable (hY_law j).aemeasurable, by
      change Measure.map (flipSecondTcf ∘ Y j) μ = μ₀.map flipSecondTcf
      rw [← AEMeasurable.map_map_of_aemeasurable flipSecondTcf_measurable.aemeasurable
        (hY_law j).aemeasurable, (hY_law j).map_eq]⟩
  have hcf : ∀ U : ℝ, charFun ν₀ (diagVec U) = charFun μ₀ (antiDiagVec U) := fun U ↦ by
    rw [charFun_apply, integral_map flipSecondTcf_measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec U⟫ : ℂ) * Complex.I)).aestronglyMeasurable, charFun_apply]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [real_inner_comm, inner_diagVec_flipSecondTcf, real_inner_comm])
  have h_emp : ∀ ω U, empiricalCharFun2D (fun k ↦ Z k ω) (diagVec U) =
      empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) := fun ω U ↦ by
    rw [empiricalCharFun2D_def, empiricalCharFun2D_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Z]; rw [inner_diagVec_flipSecondTcf]
  have h_trunc : ∀ ω U, truncatedInvCharFun κ δ (fun k ↦ Z k ω) (diagVec U) =
      truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U) := fun ω U ↦ by
    rw [truncatedInvCharFun_def, truncatedInvCharFun_def, diagVec_apply, antiDiagVec_apply_zero,
      h_emp ω U]
  simpa only [h_trunc, hcf] using hbd hn hZ_indep hZ_law

/-- Anti-diagonal counterpart of `lemma_unk_diag` (`q = 1`). -/
theorem lemma_unk_antiDiag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        (∫ ω, (⨆ r : ℚ,
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec r) -
                (charFun μ₀ (antiDiagVec r))⁻¹‖ ^ 2 *
              ((Real.log n * (logWeight δ r) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (antiDiagVec r)‖ ^ 4) ⊓
                (‖charFun μ₀ (antiDiagVec r)‖ ^ (-2 : ℤ)))⁻¹) ∂μ ≤ C) ∧
        (∫⁻ ω, (⨆ U : ℝ, ENNReal.ofReal
            (‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U) -
                (charFun μ₀ (antiDiagVec U))⁻¹‖ ^ 2 *
              ((Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                  ‖charFun μ₀ (antiDiagVec U)‖ ^ 4) ⊓
                (‖charFun μ₀ (antiDiagVec U)‖ ^ (-2 : ℤ)))⁻¹)) ∂μ ≤
            ENNReal.ofReal C) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_unk_antiDiag_pow hγ hInt hδ hκ (q := 1) le_rfl
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦ ?_⟩
  have hrpow : ∀ x y : ℝ, x ^ (2 * (1 : ℝ)) * (y ^ (1 : ℝ))⁻¹ = x ^ 2 * y⁻¹ := fun x y ↦ by
    rw [mul_one, Real.rpow_two, Real.rpow_one]
  simpa only [hrpow] using hbd hn hY_indep hY_law

end Papers.arxiv_2011_12697
