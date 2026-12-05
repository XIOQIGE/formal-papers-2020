module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amna Ajaib, Amjad Hussain, "Weighted CBMO
   estimates for the commutators of matrix Hausdorff operator on Heisenberg group",
   arXiv:2002.06785v1 (https://arxiv.org/abs/2002.06785v1). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_06785.Theorem2

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module proves joint intended-domain non-vacuity witnesses on $\mathbb{H}^1$ ($n = 1$,
$Q = 4$) verifying that all parameter, weight, Herz-space, and matrix-kernel hypotheses of
Theorem 3.1 and Theorem 3.2 of Amna Ajaib and Amjad Hussain (`arXiv:2002.06785v1`) are
simultaneously satisfied on genuine non-trivial objects, including:
1. `nonvacuity_witness_theorem_1_1`: Non-constant power weight
   $w(x) = |x|_h^{-1/4} \in A_1(\mathbb{H}^1)$ with finite critical reverse-Hölder index.
2. `nonvacuity_witness_theorem_1_1_unweighted_endpoint`: Endpoint $q_2 = 1$ with unweighted $w = 1$
   ($r_w = \infty$).
3. `nonvacuity_witness_theorem_1_2`: Power weight $v(x) = |x|_h^\beta$ with
   $\beta = 5 > Q(q - 1) = 4$ ($q = 2$), witnessing the full $\beta > -n$ range of Theorem 3.2.

## Main declarations

- `Papers.arxiv_2002_06785.nonvacuity_witness_theorem_1_1`: Joint non-vacuity witness for
  Theorem 3.1.
- `Papers.arxiv_2002_06785.nonvacuity_witness_theorem_1_1_unweighted_endpoint`: Unweighted and
  $q_2 = 1$ endpoint non-vacuity witness for Theorem 3.1.
- `Papers.arxiv_2002_06785.nonvacuity_witness_theorem_1_2`: Joint non-vacuity witness for
  Theorem 3.2, including $\beta > Q(q - 1)$.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`), Section 3, Theorem 3.1 (`main.tex:251`–`278`) and
  Theorem 3.2 (`main.tex:280`–`299`).
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

section NonVacuityWitnesses

private lemma isReverseHolder_powerWeight_unit {n : ℕ} {α r : ℝ}
    (hα_nonpos : α ≤ 0) (hr : 1 < r) (hrα : -homDim n < r * α) :
    IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r
      (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ α)) := by
  set Q := homDim n
  have hQ : 0 < Q := homDim_pos n
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hα_low : -Q < α := by nlinarith
  let w : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ α)
  have hw_meas : Measurable w :=
    Measurable.ennreal_ofReal ((measurable_koranyiNorm n).pow_const α)
  let c₁ : ℝ := Q * (unitKoranyiBallVol n).toReal / (Q + r * α)
  let c₂ : ℝ := (3 : ℝ) ^ (-Q) * (unitKoranyiBallVol n).toReal
  have hu_pos : 0 < (unitKoranyiBallVol n).toReal :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  have hQrα : 0 < Q + r * α := by
    dsimp [Q]
    linarith
  have hQα : 0 < Q + α := by linarith
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    positivity
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    positivity
  let C_rh : ℝ := (3 : ℝ) ^ Q * ((c₁ ^ (1 / r) * (unitKoranyiBallVol n).toReal) /
    (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r)) + (Q / (Q + α)) + 1)
  have hC_rh : 0 < C_rh := by
    dsimp [C_rh]
    positivity
  have hw_pos_top : ∀ᵐ x : HeisenbergGroupN n ∂volume, 0 < w x ∧ w x < ∞ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))] with x hx
    have hx_pos : 0 < koranyiNorm x := by
      rw [← HeisenbergGroupN.dist_one_right]
      exact dist_pos.mpr hx
    exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx_pos _), ENNReal.ofReal_lt_top⟩
  refine ⟨hw_meas.aemeasurable, hw_pos_top, ⟨C_rh.toNNReal, fun x₀ R hR ↦ ?_⟩⟩
  have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (volume_ball_pos x₀ hR).ne'
  have hBt : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  have havg_eq : (∫⁻ z in Metric.ball x₀ R, w z / volume (Metric.ball x₀ R)) =
      (∫⁻ z in Metric.ball x₀ R, w z) / volume (Metric.ball x₀ R) := by
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ hw_meas
  rw [setLAverage_eq, setLAverage_eq]
  change ((∫⁻ z in Metric.ball x₀ R, w z ^ r) / volume (Metric.ball x₀ R)) ^ (1 / r) ≤
    (C_rh.toNNReal : ℝ≥0∞) * ((∫⁻ z in Metric.ball x₀ R, w z) / volume (Metric.ball x₀ R))
  rw [← havg_eq]
  by_cases hnear : koranyiNorm x₀ ≤ 2 * R
  · have hsub : Metric.ball x₀ R ⊆ Metric.ball (1 : HeisenbergGroupN n) (3 * R) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      rw [HeisenbergGroupN.dist_one_right]
      have hdist : koranyiNorm (x₀⁻¹ * z) < R := hz
      calc koranyiNorm z = koranyiNorm (x₀ * (x₀⁻¹ * z)) := by group
        _ ≤ koranyiNorm x₀ + koranyiNorm (x₀⁻¹ * z) := koranyiNorm_mul_le x₀ (x₀⁻¹ * z)
        _ < 2 * R + R := add_lt_add_of_le_of_lt hnear hdist
        _ = 3 * R := by ring
    have hnum : ∫⁻ z in Metric.ball x₀ R, w z ^ r ≤
        ENNReal.ofReal (c₁ * (3 * R) ^ (Q + r * α)) := by
      have hrw : ∀ z, w z ^ r = ENNReal.ofReal (koranyiNorm z ^ (r * α)) := fun z ↦ by
        dsimp [w]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg z) α) hr_pos.le,
          ← Real.rpow_mul (koranyiNorm_nonneg z), mul_comm α r]
      simp_rw [hrw]
      have h1 := weightedSetMeasure_powerWeight_ball (n := n) (β := r * α) (R := 3 * R)
        hrα (by positivity)
      rw [weightedSetMeasure_def] at h1
      exact (lintegral_mono_set hsub).trans_eq h1
    have hden_ge : ENNReal.ofReal (c₂ * (3 * R) ^ (Q + α)) ≤
        ∫⁻ z in Metric.ball x₀ R, w z := by
      have hpt : ∀ᵐ z ∂volume, z ∈ Metric.ball x₀ R → ENNReal.ofReal ((3 * R) ^ α) ≤ w z := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))]
          with z hz1 hz
        have hmem := hsub hz
        rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right] at hmem
        have hz_pos : 0 < koranyiNorm z := by
          rw [← HeisenbergGroupN.dist_one_right]
          exact dist_pos.mpr hz1
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hz_pos hmem.le hα_nonpos)
      calc ENNReal.ofReal (c₂ * (3 * R) ^ (Q + α))
        _ = ENNReal.ofReal ((3 * R) ^ α) * volume (Metric.ball x₀ R) := by
            rw [volume_ball_eq_rpow x₀ hR,
              (ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne).symm,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h3R : (3 * R) ^ (Q + α) = (3 : ℝ) ^ Q * (3 * R) ^ α * R ^ Q := by
              rw [Real.rpow_add (by positivity),
                Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le]
              ring
            have h3_cancel : (3 : ℝ) ^ (-Q) * (3 : ℝ) ^ Q = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero]
            dsimp [c₂, Q] at h3R h3_cancel ⊢
            rw [h3R]
            calc (3 : ℝ) ^ (-homDim n) * (unitKoranyiBallVol n).toReal *
                  ((3 : ℝ) ^ homDim n * (3 * R) ^ α * R ^ homDim n)
              _ = ((3 : ℝ) ^ (-homDim n) * (3 : ℝ) ^ homDim n) *
                    ((3 * R) ^ α * ((unitKoranyiBallVol n).toReal * R ^ homDim n)) := by ring
              _ = (3 * R) ^ α * ((unitKoranyiBallVol n).toReal * R ^ homDim n) := by
                  rw [h3_cancel, one_mul]
        _ = ∫⁻ _ in Metric.ball x₀ R, ENNReal.ofReal ((3 * R) ^ α) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in Metric.ball x₀ R, w z := setLIntegral_mono_ae' measurableSet_ball hpt
    rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    calc (∫⁻ z in Metric.ball x₀ R, w z ^ r) ^ (1 / r) / volume (Metric.ball x₀ R) ^ (1 / r)
      _ ≤ ENNReal.ofReal (c₁ * (3 * R) ^ (Q + r * α)) ^ (1 / r) /
            volume (Metric.ball x₀ R) ^ (1 / r) :=
          ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hnum (by positivity)) _
      _ ≤ (C_rh.toNNReal : ℝ≥0∞) *
            (ENNReal.ofReal (c₂ * (3 * R) ^ (Q + α)) / volume (Metric.ball x₀ R)) := by
          rw [volume_ball_eq_rpow x₀ hR,
            (ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne).symm,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) (by positivity),
            ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_rh hC_rh.le]
          have hvol_pos : ENNReal.ofReal ((unitKoranyiBallVol n).toReal ^ (1 / r)) *
              ENNReal.ofReal ((R ^ Q) ^ (1 / r)) ≠ 0 :=
            mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hvol_top : ENNReal.ofReal ((unitKoranyiBallVol n).toReal ^ (1 / r)) *
              ENNReal.ofReal ((R ^ Q) ^ (1 / r)) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
          rw [ENNReal.div_le_iff_le_mul (.inl hvol_pos) (.inl hvol_top)]
          calc ENNReal.ofReal ((c₁ * (3 * R) ^ (Q + r * α)) ^ (1 / r))
            _ ≤ ((ENNReal.ofReal C_rh * ENNReal.ofReal (c₂ * (3 * R) ^ (Q + α))) /
                  (ENNReal.ofReal (unitKoranyiBallVol n).toReal * ENNReal.ofReal (R ^ Q))) *
                  (ENNReal.ofReal ((unitKoranyiBallVol n).toReal ^ (1 / r)) *
                    ENNReal.ofReal ((R ^ Q) ^ (1 / r))) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hu_pos.le,
                  ← ENNReal.ofReal_div_of_pos (mul_pos hu_pos (Real.rpow_pos_of_pos hR _)),
                  ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by positivity))]
                refine ENNReal.ofReal_le_ofReal ?_
                have h_lhs : (c₁ * (3 * R) ^ (Q + r * α)) ^ (1 / r) =
                    c₁ ^ (1 / r) * (3 : ℝ) ^ (Q / r + α) * R ^ (Q / r + α) := by
                  rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg (by positivity) _),
                    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le,
                    Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
                      (Real.rpow_nonneg hR.le _),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul hR.le]
                  have he : (Q + r * α) * (1 / r) = Q / r + α := by
                    field_simp [hr_pos.ne']
                  rw [he]
                  ring
                have h_rhs : C_rh * (c₂ * (3 * R) ^ (Q + α)) /
                    ((unitKoranyiBallVol n).toReal * R ^ Q) *
                    ((unitKoranyiBallVol n).toReal ^ (1 / r) * (R ^ Q) ^ (1 / r)) =
                    (((c₁ ^ (1 / r) * (unitKoranyiBallVol n).toReal) /
                        (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r)) +
                        Q / (Q + α) + 1) *
                      (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r) /
                        (unitKoranyiBallVol n).toReal)) *
                      (3 : ℝ) ^ (Q + Q + α) * R ^ (Q / r + α) := by
                  dsimp [C_rh]
                  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3),
                    Real.rpow_add (by norm_num : (0 : ℝ) < 3),
                    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le,
                    Real.rpow_add (by positivity),
                    Real.rpow_add hR, ← Real.rpow_mul hR.le]
                  have hR_eq : R ^ (Q * (1 / r)) = R ^ (Q / r) := by
                    congr 1
                    ring
                  rw [hR_eq, Real.rpow_add hR]
                  have hRQ : R ^ Q ≠ 0 := (Real.rpow_pos_of_pos hR Q).ne'
                  field_simp [hu_pos.ne', hRQ]
                rw [h_lhs, h_rhs]
                have h3_le : (3 : ℝ) ^ (Q / r + α) ≤ (3 : ℝ) ^ (Q + Q + α) := by
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_
                  have : Q / r ≤ Q := div_le_self hQ.le hr.le
                  linarith
                have hratio_ge : c₁ ^ (1 / r) ≤
                    ((c₁ ^ (1 / r) * (unitKoranyiBallVol n).toReal) /
                        (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r)) +
                        Q / (Q + α) + 1) *
                      (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r) /
                        (unitKoranyiBallVol n).toReal) := by
                  have h1 : ((c₁ ^ (1 / r) * (unitKoranyiBallVol n).toReal) /
                      (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r))) *
                      (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r) /
                        (unitKoranyiBallVol n).toReal) = c₁ ^ (1 / r) := by
                    rw [div_mul_div_cancel₀
                        (mul_ne_zero hc₂.ne' (Real.rpow_pos_of_pos hu_pos (1 / r)).ne'),
                      mul_div_cancel_right₀ _ hu_pos.ne']
                  have h2 : 0 ≤ (Q / (Q + α) + 1) *
                      (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r) /
                        (unitKoranyiBallVol n).toReal) := by positivity
                  nlinarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hratio_ge h3_le (by positivity) (by positivity)) (by positivity)
            _ = _ := by rw [mul_div_assoc]
      _ ≤ (C_rh.toNNReal : ℝ≥0∞) *
            (∫⁻ z in Metric.ball x₀ R, w z / volume (Metric.ball x₀ R)) := by
          rw [havg_eq]
          exact mul_le_mul_right (ENNReal.div_le_div_right hden_ge _) _
  · push Not at hnear
    have hpt_hi : ∀ z ∈ Metric.ball x₀ R, w z ^ r ≤
        ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r) := by
      intro z hz
      have hrev := abs_koranyiNorm_sub_le z x₀
      have hdist : koranyiNorm (x₀⁻¹ * z) < R := hz
      have h1 : koranyiNorm x₀ - koranyiNorm z < R := (le_abs_self _).trans_lt
        ((abs_sub_comm _ _).trans_lt (hrev.trans_lt hdist))
      dsimp [w]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg z) α) hr_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.rpow_nonneg (koranyiNorm_nonneg _) _)
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα_nonpos) hr_pos.le)
    have hpt_lo : ∀ z ∈ Metric.ball x₀ R,
        ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) ≤ w z := by
      intro z hz
      have hrev := abs_koranyiNorm_sub_le z x₀
      have hdist : koranyiNorm (x₀⁻¹ * z) < R := hz
      have h1 : koranyiNorm z - koranyiNorm x₀ < R := (le_abs_self _).trans_lt
        (hrev.trans_lt hdist)
      have hz_pos : 0 < koranyiNorm z := by
        have : koranyiNorm x₀ - koranyiNorm z < R := (le_abs_self _).trans_lt
          ((abs_sub_comm _ _).trans_lt (hrev.trans_lt hdist))
        linarith
      dsimp [w]
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by linarith)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) hα_nonpos)
    have hnum_far : (∫⁻ z in Metric.ball x₀ R, w z ^ r) / volume (Metric.ball x₀ R) ≤
        ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r) := by
      calc (∫⁻ z in Metric.ball x₀ R, w z ^ r) / volume (Metric.ball x₀ R)
        _ ≤ (∫⁻ _ in Metric.ball x₀ R, ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r)) /
              volume (Metric.ball x₀ R) :=
            ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt_hi) _
        _ = (ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r) * volume (Metric.ball x₀ R)) /
              volume (Metric.ball x₀ R) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r) :=
            ENNReal.mul_div_cancel_right hB0 hBt
    have hden_far : ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) ≤
        ∫⁻ z in Metric.ball x₀ R, w z / volume (Metric.ball x₀ R) := by
      rw [havg_eq, ENNReal.le_div_iff_mul_le (.inl hB0) (.inl hBt)]
      calc ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) * volume (Metric.ball x₀ R)
        _ = ∫⁻ _ in Metric.ball x₀ R, ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in Metric.ball x₀ R, w z := setLIntegral_mono' measurableSet_ball hpt_lo
    calc ((∫⁻ z in Metric.ball x₀ R, w z ^ r) / volume (Metric.ball x₀ R)) ^ (1 / r)
      _ ≤ ENNReal.ofReal (((koranyiNorm x₀ / 2) ^ α) ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hnum_far (by positivity)
      _ = ENNReal.ofReal ((koranyiNorm x₀ / 2) ^ α) := by
          have hnn_base : 0 ≤ (koranyiNorm x₀ / 2) ^ α := Real.rpow_nonneg (by linarith) α
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn_base r) (by positivity),
            ← Real.rpow_mul hnn_base, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ (C_rh.toNNReal : ℝ≥0∞) *
            ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_rh hC_rh.le,
            ← ENNReal.ofReal_mul hC_rh.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3Qα : 1 ≤ (3 : ℝ) ^ (Q + α) :=
            Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by linarith)
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3) Q α] at h3Qα
          have hCrh_ge_3Q : (3 : ℝ) ^ Q ≤ C_rh := by
            dsimp [C_rh]
            have hpos1 : 0 ≤ (c₁ ^ (1 / r) * (unitKoranyiBallVol n).toReal) /
                (c₂ * (unitKoranyiBallVol n).toReal ^ (1 / r)) + Q / (Q + α) := by positivity
            have h3Q_pos : 0 < (3 : ℝ) ^ Q := Real.rpow_pos_of_pos (by norm_num) Q
            nlinarith
          have h3_ge1 : 1 ≤ C_rh * (3 : ℝ) ^ α :=
            h3Qα.trans (mul_le_mul_of_nonneg_right hCrh_ge_3Q
              (Real.rpow_nonneg (by norm_num) _))
          have hnn : 0 ≤ (koranyiNorm x₀ / 2) ^ α := Real.rpow_nonneg (by linarith) _
          nlinarith
      _ ≤ (C_rh.toNNReal : ℝ≥0∞) *
            (∫⁻ z in Metric.ball x₀ R, w z / volume (Metric.ball x₀ R)) :=
          mul_le_mul_right hden_far _

/-- Parabolic dilation matrix $\mathrm{diag}(r, r, r^2)$ on $\mathbb{H}^1$. -/
def dilMat1 (r : ℝ) : Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ :=
  Matrix.diagonal ![r, r, r ^ 2]

private lemma matrixAct_dilMat1 (r : ℝ) (x : HeisenbergGroupN 1) :
    matrixAct (dilMat1 r) x = dilation r x := by
  apply (coords (n := 1)).injective
  ext i
  fin_cases i
  · have h0 : (dilMat1 r *ᵥ coords x) 0 = r * coords x 0 := by
      simp [dilMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (dilMat1 r *ᵥ coords x) 0 = (dilation r x).x 0
    rw [h0, dilation_x, PiLp.smul_apply, smul_eq_mul]
    rfl
  · have h1 : (dilMat1 r *ᵥ coords x) 1 = r * coords x 1 := by
      simp [dilMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (dilMat1 r *ᵥ coords x) 1 = (dilation r x).y 0
    rw [h1, dilation_y, PiLp.smul_apply, smul_eq_mul]
    rfl
  · have h2 : (dilMat1 r *ᵥ coords x) 2 = r ^ 2 * coords x 2 := by
      simp [dilMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (dilMat1 r *ᵥ coords x) 2 = (dilation r x).τ
    rw [h2, dilation_τ]
    rfl

private lemma matrixKoranyiNorm_dilMat1 {r : ℝ} (hr : 0 < r) :
    matrixKoranyiNorm (dilMat1 r) = r := by
  rw [matrixKoranyiNorm_def]
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : HeisenbergGroupN 1)
  have hx₀_pos : 0 < koranyiNorm x₀ := by
    rw [← HeisenbergGroupN.dist_one_right]
    exact dist_pos.mpr hx₀
  have hmem0 : r ∈ (fun x ↦ koranyiNorm (matrixAct (dilMat1 r) x) / koranyiNorm x) ''
      {x : HeisenbergGroupN 1 | x ≠ 1} := by
    refine ⟨x₀, hx₀, ?_⟩
    dsimp only
    rw [matrixAct_dilMat1, koranyiNorm_dilation, abs_of_pos hr, mul_div_cancel_right₀ _ hx₀_pos.ne']
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨r, hmem0⟩
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx_pos : 0 < koranyiNorm x := by
      rw [← HeisenbergGroupN.dist_one_right]
      exact dist_pos.mpr hx
    rw [matrixAct_dilMat1, koranyiNorm_dilation, abs_of_pos hr, mul_div_cancel_right₀ _ hx_pos.ne']
  · intro c hc
    exact ⟨r, hmem0, hc⟩

private lemma hasFiniteMatrixKoranyiNorm_dilMat1 {r : ℝ} (hr : 0 < r) :
    HasFiniteMatrixKoranyiNorm (dilMat1 r) := by
  rw [hasFiniteMatrixKoranyiNorm_def]
  refine ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hx_pos : 0 < koranyiNorm x := by
    rw [← HeisenbergGroupN.dist_one_right]
    exact dist_pos.mpr hx
  rw [matrixAct_dilMat1, koranyiNorm_dilation, abs_of_pos hr, mul_div_cancel_right₀ _ hx_pos.ne']

private lemma det_dilMat1 (r : ℝ) : (dilMat1 r).det = r ^ 4 := by
  simp [dilMat1, Matrix.det_diagonal, Fin.prod_univ_three]
  ring

private lemma dilMat1_inv {r : ℝ} (hr : r ≠ 0) : (dilMat1 r)⁻¹ = dilMat1 r⁻¹ := by
  apply inv_eq_right_inv
  dsimp [dilMat1]
  rw [Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin 3 ↦ ![r, r, r ^ 2] i * ![r⁻¹, r⁻¹, r⁻¹ ^ 2] i) = 1 := by
    ext i
    fin_cases i
    · exact mul_inv_cancel₀ hr
    · exact mul_inv_cancel₀ hr
    · dsimp
      rw [inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hr)
  rw [hdiag]
  exact Matrix.diagonal_one

private lemma volume_dyadicAnnulus_one_zero_pos_lt_top :
    0 < volume (dyadicAnnulus 1 0) ∧ volume (dyadicAnnulus 1 0) < ⊤ := by
  have hsub : dyadicBall 1 (0 - 1) ⊆ dyadicBall 1 0 := by
    intro x hx
    rw [mem_dyadicBall_iff] at hx ⊢
    exact hx.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
  have hvol_eq : volume (dyadicAnnulus 1 0) =
      ENNReal.ofReal ((15 / 16 : ℝ) * (unitKoranyiBallVol 1).toReal) := by
    rw [dyadicAnnulus_def, measure_sdiff hsub (measurableSet_dyadicBall 1 _).nullMeasurableSet
      (volume_ball_lt_top 1 _).ne, volume_dyadicBall, volume_dyadicBall]
    conv_lhs => rw [← ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top 1).ne]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  have hu_pos : 0 < (unitKoranyiBallVol 1).toReal :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos 1).ne' (unitKoranyiBallVol_lt_top 1).ne
  rw [hvol_eq]
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

private lemma weightedHerzENNReal_indicator_annulus0 (α₁ p q₁ : ℝ) (hp : 0 < p) (hq₁ : 0 < q₁)
    {w : HeisenbergGroupN 1 → ℝ≥0∞}
    (hw0_pos : 0 < weightedSetMeasure w (dyadicBall 1 0))
    (hw0_top : weightedSetMeasure w (dyadicBall 1 0) < ⊤)
    (hwE0_pos : 0 < weightedSetMeasure w (dyadicAnnulus 1 0))
    (hwE0_top : weightedSetMeasure w (dyadicAnnulus 1 0) < ⊤) :
    0 < weightedHerzENNReal α₁ p q₁ w ((dyadicAnnulus 1 0).indicator 1) ∧
      weightedHerzENNReal α₁ p q₁ w ((dyadicAnnulus 1 0).indicator 1) < ⊤ := by
  let f : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
  rw [weightedHerzENNReal_def]
  have hterm_zero : ∀ k : ℤ, k ≠ 0 →
      weightedSetMeasure w (dyadicBall 1 k) ^ (α₁ * p / homDim 1) *
        weightedLpENNReal q₁ w (dyadicAnnulus 1 k) f ^ p = 0 := by
    intro k hk
    have hlp : weightedLpENNReal q₁ w (dyadicAnnulus 1 k) f = 0 := by
      rw [weightedLpENNReal_def]
      have hzero : ∫⁻ x in dyadicAnnulus 1 k, ENNReal.ofReal |f x| ^ q₁ * w x = 0 := by
        refine le_antisymm ?_ bot_le
        calc ∫⁻ x in dyadicAnnulus 1 k, ENNReal.ofReal |f x| ^ q₁ * w x
          _ ≤ ∫⁻ _ in dyadicAnnulus 1 k, (0 : ℝ≥0∞) := by
              refine setLIntegral_mono' (measurableSet_dyadicAnnulus 1 k) fun x hx ↦ ?_
              have hx0 : x ∉ dyadicAnnulus 1 0 := by
                rw [mem_dyadicAnnulus_iff] at hx ⊢
                intro h0
                simp only [zero_sub, zpow_zero] at h0
                rcases lt_trichotomy k 0 with hlt | rfl | hgt
                · have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : ℤ) :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  linarith [hx.2, h0.1]
                · exact hk rfl
                · have : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ (k - 1) :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  simp only [zpow_zero] at this
                  linarith [hx.1, h0.2]
              simp [f, Set.indicator_of_notMem hx0, ENNReal.zero_rpow_of_pos hq₁]
          _ = 0 := lintegral_zero
      rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq₁)]
    rw [hlp, ENNReal.zero_rpow_of_pos hp, mul_zero]
  rw [tsum_eq_single (0 : ℤ) hterm_zero]
  have hlp0 : weightedLpENNReal q₁ w (dyadicAnnulus 1 0) f =
      weightedSetMeasure w (dyadicAnnulus 1 0) ^ (1 / q₁) := by
    rw [weightedLpENNReal_def, weightedSetMeasure_def]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_dyadicAnnulus 1 0) fun x hx ↦ ?_
    simp [f, Set.indicator_of_mem hx]
  rw [hlp0]
  have hbase_pos : 0 < weightedSetMeasure w (dyadicBall 1 0) ^ (α₁ * p / homDim 1) *
      (weightedSetMeasure w (dyadicAnnulus 1 0) ^ (1 / q₁)) ^ p :=
    ENNReal.mul_pos (ENNReal.rpow_pos hw0_pos hw0_top.ne).ne'
      (ENNReal.rpow_pos (ENNReal.rpow_pos hwE0_pos hwE0_top.ne)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hwE0_top.ne)).ne'
  have hbase_top : weightedSetMeasure w (dyadicBall 1 0) ^ (α₁ * p / homDim 1) *
      (weightedSetMeasure w (dyadicAnnulus 1 0) ^ (1 / q₁)) ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg' hw0_pos hw0_top.ne)
      (ENNReal.rpow_ne_top_of_nonneg hp.le
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hwE0_top.ne))
  exact ⟨ENNReal.rpow_pos hbase_pos hbase_top,
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hbase_top⟩

private lemma kernelT1Case1_dilMat1_two_pos_lt_top (q q₁ α₁ δ : ℝ) :
    let Φ : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    let A : HeisenbergGroupN 1 → Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ :=
      fun _ ↦ dilMat1 2
    0 < ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) ∧
      (∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y)) < ⊤ := by
  intro Φ A
  have hQ1 : homDim 1 = 4 := rfl
  obtain ⟨hE0_pos, hE0_top⟩ := volume_dyadicAnnulus_one_zero_pos_lt_top
  have hnormA : matrixKoranyiNorm (dilMat1 2) = 2 := matrixKoranyiNorm_dilMat1 zero_lt_two
  have hinvA : (dilMat1 2)⁻¹ = dilMat1 (2⁻¹) := dilMat1_inv two_ne_zero
  have hdetAinv : |(dilMat1 2)⁻¹.det| = (2⁻¹) ^ 4 := by
    rw [hinvA, det_dilMat1, abs_of_pos (by positivity)]
  let c_ker : ℝ := ((2⁻¹) ^ 4) ^ (1 / q₁) *
    (2 : ℝ) ^ (homDim 1 / q₁ - (α₁ + homDim 1 / q₁) * (δ - 1) / δ) *
    Real.log (2 * 2) * (1 + ((2⁻¹) ^ 4) ^ (1 / q) * (2 : ℝ) ^ (homDim 1 / q))
  have hc_ker : 0 < c_ker := by
    have hlog4 : 0 < Real.log (2 * 2) := Real.log_pos (by norm_num)
    dsimp [c_ker]
    positivity
  have hsupp : ∀ y : HeisenbergGroupN 1, y ∉ dyadicAnnulus 1 0 →
      ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) = 0 := fun y hy ↦ by
    rw [kernelT1Case1_def]
    dsimp only [Φ]
    simp [Set.indicator_of_notMem hy]
  have hker_eq : ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) =
      ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) := by
    rw [← lintegral_indicator (measurableSet_dyadicAnnulus 1 0)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ dyadicAnnulus 1 0
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hsupp y hy]
  rw [hker_eq]
  have hval_on : ∀ y ∈ dyadicAnnulus 1 0,
      kernelT1Case1 Φ A q q₁ α₁ δ y = c_ker / koranyiNorm y ^ homDim 1 := fun y hy ↦ by
    rw [kernelT1Case1_def]
    dsimp only [Φ, A, c_ker]
    rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one, one_div, hnormA, hdetAinv,
      ite_eq_right_iff.mpr (by norm_num : (2 : ℝ) < 1 → _)]
    ring
  have hlo : ENNReal.ofReal (c_ker / 16) * volume (dyadicAnnulus 1 0) ≤
      ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) fun y hy ↦ ?_
    rw [hval_on y hy, hQ1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_dyadicAnnulus_iff] at hy
    simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hy
    have hy_pos : 0 < koranyiNorm y := by linarith [hy.1]
    have hpow_le : koranyiNorm y ^ (4 : ℝ) ≤ 16 := by
      calc koranyiNorm y ^ (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow hy_pos.le (by linarith [hy.2]) (by norm_num)
        _ = 16 := by norm_num
    exact div_le_div_of_nonneg_left hc_ker.le (by positivity) hpow_le
  have hhi : ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) ≤
      ENNReal.ofReal (c_ker * 16) * volume (dyadicAnnulus 1 0) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) fun y hy ↦ ?_
    rw [hval_on y hy, hQ1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_dyadicAnnulus_iff] at hy
    simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hy
    have hpow_ge : (1 / 16 : ℝ) ≤ koranyiNorm y ^ (4 : ℝ) := by
      calc (1 / 16 : ℝ) = ((2 : ℝ)⁻¹) ^ (4 : ℝ) := by norm_num
        _ ≤ koranyiNorm y ^ (4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hy.1 (by norm_num)
    calc c_ker / koranyiNorm y ^ (4 : ℝ)
      _ ≤ c_ker / (1 / 16) := div_le_div_of_nonneg_left hc_ker.le (by positivity) hpow_ge
      _ = c_ker * 16 := by ring
  exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    hE0_pos.ne') hlo, hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE0_top)⟩

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 3.1** (`main.tex:251`–`278`): Exhibits
concrete parameters and non-trivial data on $\mathbb{H}^1$ ($n = 1$, $Q = 4$) satisfying every
hypothesis of Theorem 3.1(i) (`theorem_1_1_part_one`) and Theorem 3.1 (`theorem_1_1`), with
strictly positive and finite weighted Herz norm
$\|f\|_{\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^1; w)}$ and kernel integral $K_1$. -/
theorem nonvacuity_witness_theorem_1_1 :
    let p : ℝ := 2
    let q : ℝ := 4
    let q₁ : ℝ := 2
    let q₂ : ℝ := 11 / 10
    let s : ℝ := 4 / 3
    let α₁ : ℝ := -1
    let α₂ : ℝ := -29 / 11
    let δ : ℝ := 2
    let w : HeisenbergGroupN 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ (-1 / 4 : ℝ))
    let Φ : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    let A : HeisenbergGroupN 1 → Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ := fun _ ↦ dilMat1 2
    let f : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    (1 ≤ p) ∧ (1 < q) ∧ (1 ≤ q₁) ∧ (1 ≤ q₂) ∧ (q₂ < s) ∧
    (1 / s = 1 / q₁ + 1 / q) ∧ (α₁ < 0) ∧
    (α₁ / homDim 1 + 1 / q₁ = α₂ / homDim 1 + 1 / q₂) ∧
    IsMuckenhouptOne volume w ∧
    (ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w) ∧
    (0 ≤ 1 / q₁ + α₁ / homDim 1) ∧
    (1 < δ) ∧ (ENNReal.ofReal δ < criticalReverseHolderIndex w) ∧
    (0 < weightedHerzENNReal α₁ p q₁ w f ∧ weightedHerzENNReal α₁ p q₁ w f < ⊤) ∧
    (0 < ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) ∧
      (∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y)) < ⊤) := by
  intro p q q₁ q₂ s α₁ α₂ δ w Φ A f
  have hQ1 : homDim 1 = 4 := rfl
  have hu_pos : 0 < (unitKoranyiBallVol 1).toReal :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos 1).ne' (unitKoranyiBallVol_lt_top 1).ne
  have hαw_lo : -homDim 1 < (-1 / 4 : ℝ) := by
    rw [hQ1]
    norm_num
  have hw_A1 : IsMuckenhouptOne volume w :=
    isMuckenhouptOne_powerWeight hαw_lo (by norm_num)
  have h15_lo : -homDim 1 < (15 : ℝ) * (-1 / 4 : ℝ) := by
    rw [hQ1]
    norm_num
  have hrh_lo : ENNReal.ofReal 15 ≤ criticalReverseHolderIndex w := by
    rw [criticalReverseHolderIndex_def]
    have hrh15 : IsReverseHolder volume (15 : ℝ) w :=
      isReverseHolder_powerWeight_unit (by norm_num) (by norm_num) h15_lo
    exact le_sSup ⟨15, by norm_num, rfl, hrh15⟩
  have hδ_lt_15 : ENNReal.ofReal δ < ENNReal.ofReal 15 := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    dsimp [δ]
    norm_num
  have hδ_lt_rh : ENNReal.ofReal δ < criticalReverseHolderIndex w :=
    lt_of_lt_of_le hδ_lt_15 hrh_lo
  have hs_lt_15 : ENNReal.ofReal (s / (s - q₂)) < ENNReal.ofReal 15 := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    dsimp [s, q₂]
    norm_num
  have hs_rh : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w :=
    lt_of_lt_of_le hs_lt_15 hrh_lo
  obtain ⟨hE0_pos, _⟩ := volume_dyadicAnnulus_one_zero_pos_lt_top
  have hw0_pos_top : 0 < weightedSetMeasure w (dyadicBall 1 0) ∧
      weightedSetMeasure w (dyadicBall 1 0) < ⊤ := by
    dsimp [w]
    rw [weightedSetMeasure_powerWeight_dyadicBall hαw_lo 0]
    have hpos_c : 0 < homDim 1 * (unitKoranyiBallVol 1).toReal / (homDim 1 + -1 / 4) *
        ((2 : ℝ) ^ (0 : ℤ)) ^ (homDim 1 + -1 / 4) := by
      rw [hQ1]
      positivity
    exact ⟨ENNReal.ofReal_pos.mpr hpos_c, ENNReal.ofReal_lt_top⟩
  have hwE0_pos_top : 0 < weightedSetMeasure w (dyadicAnnulus 1 0) ∧
      weightedSetMeasure w (dyadicAnnulus 1 0) < ⊤ := by
    refine ⟨?_, (lintegral_mono_set (dyadicAnnulus_subset_dyadicBall 1 0)).trans_lt
      (by simpa [weightedSetMeasure_def] using hw0_pos_top.2)⟩
    have hpt : ∀ x ∈ dyadicAnnulus 1 0, ENNReal.ofReal ((2 : ℝ) ^ (-1 / 4 : ℝ)) ≤ w x := by
      intro x hx
      rw [mem_dyadicAnnulus_iff] at hx
      simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hx
      dsimp [w]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (by linarith [hx.1]) (hx.2.le.trans (by norm_num)) (by norm_num))
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal ((2 : ℝ) ^ (-1 / 4 : ℝ)) * volume (dyadicAnnulus 1 0) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hE0_pos.ne'
      _ = ∫⁻ _ in dyadicAnnulus 1 0, ENNReal.ofReal ((2 : ℝ) ^ (-1 / 4 : ℝ)) :=
          (setLIntegral_const _ _).symm
      _ ≤ weightedSetMeasure w (dyadicAnnulus 1 0) := by
          rw [weightedSetMeasure_def]
          exact setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) hpt
  have hherz := weightedHerzENNReal_indicator_annulus0 α₁ p q₁ (by norm_num)
    (by norm_num) hw0_pos_top.1 hw0_pos_top.2 hwE0_pos_top.1 hwE0_pos_top.2
  have hker := kernelT1Case1_dilMat1_two_pos_lt_top q q₁ α₁ δ
  have hp1 : 1 ≤ p := by
    dsimp [p]
    norm_num
  have hq1 : 1 < q := by
    dsimp [q]
    norm_num
  have hq₁1 : 1 ≤ q₁ := by
    dsimp [q₁]
    norm_num
  have hq₂1 : 1 ≤ q₂ := by
    dsimp [q₂]
    norm_num
  have hq₂s : q₂ < s := by
    dsimp [q₂, s]
    norm_num
  have hs_rel : 1 / s = 1 / q₁ + 1 / q := by
    dsimp [s, q₁, q]
    norm_num
  have hα₁_lt : α₁ < 0 := by
    dsimp [α₁]
    norm_num
  have hα_rel : α₁ / homDim 1 + 1 / q₁ = α₂ / homDim 1 + 1 / q₂ := by
    dsimp [α₁, α₂, q₁, q₂]
    rw [hQ1]
    norm_num
  have hbr : 0 ≤ 1 / q₁ + α₁ / homDim 1 := by
    dsimp [q₁, α₁]
    rw [hQ1]
    norm_num
  have hδ1 : 1 < δ := by
    dsimp [δ]
    norm_num
  exact ⟨hp1, hq1, hq₁1, hq₂1, hq₂s, hs_rel, hα₁_lt, hα_rel, hw_A1, hs_rh, hbr, hδ1,
    hδ_lt_rh, hherz, hker⟩

/-- **Unweighted and $q_2 = 1$ Endpoint Witness for Theorem 3.1** (`main.tex:251`–`278`): Exhibits
concrete parameters on $\mathbb{H}^1$ ($n = 1$, $Q = 4$) with constant weight $w = 1$
($r_w = \infty$) and endpoint exponent $q_2 = 1$, satisfying every hypothesis of `theorem_1_1`. -/
theorem nonvacuity_witness_theorem_1_1_unweighted_endpoint :
    let p : ℝ := 2
    let q : ℝ := 4
    let q₁ : ℝ := 2
    let q₂ : ℝ := 1
    let s : ℝ := 4 / 3
    let α₁ : ℝ := -1
    let α₂ : ℝ := -3
    let δ : ℝ := 2
    let w : HeisenbergGroupN 1 → ℝ≥0∞ := 1
    let Φ : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    let A : HeisenbergGroupN 1 → Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ := fun _ ↦ dilMat1 2
    let f : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    (1 ≤ p) ∧ (1 < q) ∧ (1 ≤ q₁) ∧ (1 ≤ q₂) ∧ (q₂ < s) ∧
    (1 / s = 1 / q₁ + 1 / q) ∧ (α₁ < 0) ∧
    (α₁ / homDim 1 + 1 / q₁ = α₂ / homDim 1 + 1 / q₂) ∧
    IsMuckenhouptOne volume w ∧
    (criticalReverseHolderIndex w = ⊤) ∧
    (ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w) ∧
    (0 ≤ 1 / q₁ + α₁ / homDim 1) ∧
    (1 < δ) ∧ (ENNReal.ofReal δ < criticalReverseHolderIndex w) ∧
    (0 < weightedHerzENNReal α₁ p q₁ w f ∧ weightedHerzENNReal α₁ p q₁ w f < ⊤) ∧
    (0 < ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y) ∧
      (∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT1Case1 Φ A q q₁ α₁ δ y)) < ⊤) := by
  intro p q q₁ q₂ s α₁ α₂ δ w Φ A f
  have hQ1 : homDim 1 = 4 := rfl
  have h0_lo : -homDim 1 < (0 : ℝ) := by
    rw [hQ1]
    norm_num
  have hw_eq : w = fun x : HeisenbergGroupN 1 ↦ ENNReal.ofReal (koranyiNorm x ^ (0 : ℝ)) := by
    ext x
    simp [w]
  have hw_A1 : IsMuckenhouptOne volume w := by
    rw [hw_eq]
    exact isMuckenhouptOne_powerWeight h0_lo le_rfl
  have hrw_top : criticalReverseHolderIndex w = ⊤ := criticalReverseHolderIndex_one 1
  have hs_rh : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w := by
    rw [hrw_top]
    exact ENNReal.ofReal_lt_top
  have hδ_lt_rh : ENNReal.ofReal δ < criticalReverseHolderIndex w := by
    rw [hrw_top]
    exact ENNReal.ofReal_lt_top
  have hw0_pos_top : 0 < weightedSetMeasure w (dyadicBall 1 0) ∧
      weightedSetMeasure w (dyadicBall 1 0) < ⊤ := by
    dsimp [w]
    simp only [weightedSetMeasure_def, Pi.one_apply, setLIntegral_one, dyadicBall_def, zpow_zero]
    exact ⟨volume_ball_pos 1 zero_lt_one, volume_ball_lt_top 1 1⟩
  have hwE0_pos_top : 0 < weightedSetMeasure w (dyadicAnnulus 1 0) ∧
      weightedSetMeasure w (dyadicAnnulus 1 0) < ⊤ := by
    dsimp [w]
    simp only [weightedSetMeasure_def, Pi.one_apply, setLIntegral_one]
    exact volume_dyadicAnnulus_one_zero_pos_lt_top
  have hherz := weightedHerzENNReal_indicator_annulus0 α₁ p q₁ (by norm_num)
    (by norm_num) hw0_pos_top.1 hw0_pos_top.2 hwE0_pos_top.1 hwE0_pos_top.2
  have hker := kernelT1Case1_dilMat1_two_pos_lt_top q q₁ α₁ δ
  have hp1 : 1 ≤ p := by
    dsimp [p]
    norm_num
  have hq1 : 1 < q := by
    dsimp [q]
    norm_num
  have hq₁1 : 1 ≤ q₁ := by
    dsimp [q₁]
    norm_num
  have hq₂1 : 1 ≤ q₂ := by
    dsimp [q₂]
    norm_num
  have hq₂s : q₂ < s := by
    dsimp [q₂, s]
    norm_num
  have hs_rel : 1 / s = 1 / q₁ + 1 / q := by
    dsimp [s, q₁, q]
    norm_num
  have hα₁_lt : α₁ < 0 := by
    dsimp [α₁]
    norm_num
  have hα_rel : α₁ / homDim 1 + 1 / q₁ = α₂ / homDim 1 + 1 / q₂ := by
    dsimp [α₁, α₂, q₁, q₂]
    rw [hQ1]
    norm_num
  have hbr : 0 ≤ 1 / q₁ + α₁ / homDim 1 := by
    dsimp [q₁, α₁]
    rw [hQ1]
    norm_num
  have hδ1 : 1 < δ := by
    dsimp [δ]
    norm_num
  exact ⟨hp1, hq1, hq₁1, hq₂1, hq₂s, hs_rel, hα₁_lt, hα_rel, hw_A1, hrw_top, hs_rh, hbr, hδ1,
    hδ_lt_rh, hherz, hker⟩

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 3.2** (`main.tex:280`–`299`): Exhibits
concrete parameters and non-trivial data on $\mathbb{H}^1$ ($n = 1$, $Q = 4$) with
$\beta = 5 > Q(q - 1) = 4$ ($q = 2$) satisfying every hypothesis of Theorem 3.2 (`theorem_1_2`),
with strictly positive and finite weighted Herz norm
$\|f\|_{\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^1; v)}$ and kernel integral $K_3$. -/
theorem nonvacuity_witness_theorem_1_2 :
    let p : ℝ := 2
    let q : ℝ := 2
    let q₁ : ℝ := 4
    let q₂ : ℝ := 4 / 3
    let α₁ : ℝ := 2
    let α₂ : ℝ := 0
    let β : ℝ := 5
    let v : HeisenbergGroupN 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)
    let Φ : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    let A : HeisenbergGroupN 1 → Matrix (Fin (2 * 1 + 1)) (Fin (2 * 1 + 1)) ℝ := fun _ ↦ dilMat1 2
    let f : HeisenbergGroupN 1 → ℝ := (dyadicAnnulus 1 0).indicator 1
    (1 ≤ p) ∧ (1 < q) ∧ (1 < q₁) ∧ (1 < q₂) ∧
    (1 / q₂ = 1 / q + 1 / q₁) ∧
    (-(1 : ℝ) < β) ∧ (homDim 1 * (q - 1) < β) ∧
    (1 / q + α₂ / homDim 1 = α₁ / homDim 1) ∧
    (0 < weightedHerzENNReal α₁ p q₁ v f ∧ weightedHerzENNReal α₁ p q₁ v f < ⊤) ∧
    (0 < ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) ∧
      (∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) < ⊤) := by
  intro p q q₁ q₂ α₁ α₂ β v Φ A f
  have hQ1 : homDim 1 = 4 := rfl
  obtain ⟨hE0_pos, hE0_top⟩ := volume_dyadicAnnulus_one_zero_pos_lt_top
  have hβ_Q : -homDim 1 < β := by
    dsimp [β]
    rw [hQ1]
    norm_num
  have hv0_pos_top : 0 < weightedSetMeasure v (dyadicBall 1 0) ∧
      weightedSetMeasure v (dyadicBall 1 0) < ⊤ := by
    dsimp [v]
    rw [weightedSetMeasure_powerWeight_dyadicBall hβ_Q 0]
    have hu_pos : 0 < (unitKoranyiBallVol 1).toReal :=
      ENNReal.toReal_pos (unitKoranyiBallVol_pos 1).ne' (unitKoranyiBallVol_lt_top 1).ne
    have hpos_c : 0 < homDim 1 * (unitKoranyiBallVol 1).toReal / (homDim 1 + β) *
        ((2 : ℝ) ^ (0 : ℤ)) ^ (homDim 1 + β) := by
      dsimp [β]
      rw [hQ1]
      positivity
    exact ⟨ENNReal.ofReal_pos.mpr hpos_c, ENNReal.ofReal_lt_top⟩
  have hvE0_pos_top : 0 < weightedSetMeasure v (dyadicAnnulus 1 0) ∧
      weightedSetMeasure v (dyadicAnnulus 1 0) < ⊤ := by
    refine ⟨?_, (lintegral_mono_set (dyadicAnnulus_subset_dyadicBall 1 0)).trans_lt
      (by simpa [weightedSetMeasure_def] using hv0_pos_top.2)⟩
    have hpt : ∀ x ∈ dyadicAnnulus 1 0, ENNReal.ofReal (1 / 32) ≤ v x := by
      intro x hx
      rw [mem_dyadicAnnulus_iff] at hx
      simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hx
      dsimp [v, β]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 / 32 : ℝ) = ((2 : ℝ)⁻¹) ^ (5 : ℝ) := by norm_num
        _ ≤ koranyiNorm x ^ (5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hx.1 (by norm_num)
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal (1 / 32) * volume (dyadicAnnulus 1 0) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hE0_pos.ne'
      _ = ∫⁻ _ in dyadicAnnulus 1 0, ENNReal.ofReal (1 / 32) := (setLIntegral_const _ _).symm
      _ ≤ weightedSetMeasure v (dyadicAnnulus 1 0) := by
          rw [weightedSetMeasure_def]
          exact setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) hpt
  have hherz := weightedHerzENNReal_indicator_annulus0 α₁ p q₁ (by norm_num)
    (by norm_num) hv0_pos_top.1 hv0_pos_top.2 hvE0_pos_top.1 hvE0_pos_top.2
  have hker : 0 < ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) ∧
      (∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) < ⊤ := by
    have hnormA : matrixKoranyiNorm (dilMat1 2) = 2 := matrixKoranyiNorm_dilMat1 zero_lt_two
    have hinvA : (dilMat1 2)⁻¹ = dilMat1 (2⁻¹) := dilMat1_inv two_ne_zero
    have hnormAinv : matrixKoranyiNorm (dilMat1 2)⁻¹ = 2⁻¹ := by
      rw [hinvA]
      exact matrixKoranyiNorm_dilMat1 (by norm_num)
    have hdetAinv : |(dilMat1 2)⁻¹.det| = (2⁻¹) ^ 4 := by
      rw [hinvA, det_dilMat1, abs_of_pos (by positivity)]
    let c_ker : ℝ := ((2⁻¹) ^ 4) ^ (1 / q₁) * Real.log (2 * 2) *
      matrixBoundG (dilMat1 2)⁻¹ (β / q₁) *
      (1 + ((2⁻¹) ^ 4) ^ (1 / q) * matrixBoundG (dilMat1 2)⁻¹ (β / q) *
        (2 : ℝ) ^ ((homDim 1 + β) / q)) *
      matrixBoundG (dilMat1 2)⁻¹ (α₁ * (homDim 1 + β) / homDim 1)
    have hc_ker : 0 < c_ker := by
      have hlog4 : 0 < Real.log (2 * 2) := Real.log_pos (by norm_num)
      have he1 : 0 < β / q₁ := by
        dsimp [β, q₁]
        norm_num
      have hG1 : 0 < matrixBoundG (dilMat1 2)⁻¹ (β / q₁) := by
        rw [matrixBoundG_of_pos _ he1, hnormAinv]
        positivity
      have he2 : 0 < β / q := by
        dsimp [β, q]
        norm_num
      have hG2 : 0 < matrixBoundG (dilMat1 2)⁻¹ (β / q) := by
        rw [matrixBoundG_of_pos _ he2, hnormAinv]
        positivity
      have he3 : 0 < α₁ * (homDim 1 + β) / homDim 1 := by
        dsimp [α₁, β]
        rw [hQ1]
        norm_num
      have hG3 : 0 < matrixBoundG (dilMat1 2)⁻¹ (α₁ * (homDim 1 + β) / homDim 1) := by
        rw [matrixBoundG_of_pos _ he3, hnormAinv]
        positivity
      dsimp [c_ker]
      positivity
    have hsupp : ∀ y : HeisenbergGroupN 1, y ∉ dyadicAnnulus 1 0 →
        ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) = 0 := fun y hy ↦ by
      rw [kernelT2_def, thetaT2_def]
      dsimp only [Φ]
      simp [Set.indicator_of_notMem hy]
    have hker_eq : ∫⁻ y : HeisenbergGroupN 1, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) =
        ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) := by
      rw [← lintegral_indicator (measurableSet_dyadicAnnulus 1 0)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ dyadicAnnulus 1 0
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hsupp y hy]
    rw [hker_eq]
    have hα₁_ne0 : α₁ ≠ 0 := by
      dsimp [α₁]
      norm_num
    have hval_on : ∀ y ∈ dyadicAnnulus 1 0,
        kernelT2 Φ A q q₁ α₁ β y = c_ker / koranyiNorm y ^ homDim 1 := fun y hy ↦ by
      rw [kernelT2_def, thetaT2_def]
      dsimp only [Φ, A, c_ker]
      rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one, one_div, hnormA, hdetAinv,
        ite_eq_right_iff.mpr (by norm_num : (2 : ℝ) < 1 → _),
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα₁_ne0]
      ring
    have hlo : ENNReal.ofReal (c_ker / 16) * volume (dyadicAnnulus 1 0) ≤
        ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) fun y hy ↦ ?_
      rw [hval_on y hy, hQ1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_dyadicAnnulus_iff] at hy
      simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hy
      have hy_pos : 0 < koranyiNorm y := by linarith [hy.1]
      have hpow_le : koranyiNorm y ^ (4 : ℝ) ≤ 16 := by
        calc koranyiNorm y ^ (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow hy_pos.le (by linarith [hy.2]) (by norm_num)
          _ = 16 := by norm_num
      exact div_le_div_of_nonneg_left hc_ker.le (by positivity) hpow_le
    have hhi : ∫⁻ y in dyadicAnnulus 1 0, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) ≤
        ENNReal.ofReal (c_ker * 16) * volume (dyadicAnnulus 1 0) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_dyadicAnnulus 1 0) fun y hy ↦ ?_
      rw [hval_on y hy, hQ1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_dyadicAnnulus_iff] at hy
      simp only [zero_sub, _root_.zpow_neg_one, zpow_zero] at hy
      have hpow_ge : (1 / 16 : ℝ) ≤ koranyiNorm y ^ (4 : ℝ) := by
        calc (1 / 16 : ℝ) = ((2 : ℝ)⁻¹) ^ (4 : ℝ) := by norm_num
          _ ≤ koranyiNorm y ^ (4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hy.1 (by norm_num)
      calc c_ker / koranyiNorm y ^ (4 : ℝ)
        _ ≤ c_ker / (1 / 16) := div_le_div_of_nonneg_left hc_ker.le (by positivity) hpow_ge
        _ = c_ker * 16 := by ring
    exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      hE0_pos.ne') hlo, hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE0_top)⟩
  have hp1 : 1 ≤ p := by
    dsimp [p]
    norm_num
  have hq1 : 1 < q := by
    dsimp [q]
    norm_num
  have hq₁1 : 1 < q₁ := by
    dsimp [q₁]
    norm_num
  have hq₂1 : 1 < q₂ := by
    dsimp [q₂]
    norm_num
  have hq_rel : 1 / q₂ = 1 / q + 1 / q₁ := by
    dsimp [q₂, q, q₁]
    norm_num
  have hβ_lo : -(1 : ℝ) < β := by
    dsimp [β]
    norm_num
  have hβ_gt_Qq : homDim 1 * (q - 1) < β := by
    dsimp [β, q]
    rw [hQ1]
    norm_num
  have hα_rel : 1 / q + α₂ / homDim 1 = α₁ / homDim 1 := by
    dsimp [q, α₂, α₁]
    rw [hQ1]
    norm_num
  exact ⟨hp1, hq1, hq₁1, hq₂1, hq_rel, hβ_lo, hβ_gt_Qq, hα_rel, hherz, hker⟩

end NonVacuityWitnesses

end Papers.arxiv_2002_06785
