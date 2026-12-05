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

public import Papers.arxiv_2002_06785.MatricesAndBalls

/-!
# Muckenhoupt Weight Inequalities, CBMO Dyadic Oscillations, and Minkowski Inequalities

This module establishes the weighted inequalities and function-space lemmas needed for
Theorems 3.1 and 3.2 of Amna Ajaib and Amjad Hussain, *Weighted CBMO estimates for the commutators
of matrix Hausdorff operator on Heisenberg group* (`arXiv:2002.06785v1`, 2020):

1. **Proposition 2.3**: Two-sided subset-measure bounds and dyadic-ball ratios for Muckenhoupt
   $A_p \cap RH_r(\mathbb{H}^n)$ weights ($p \ge 1$, $r > 1$).
2. **Proposition 2.4**: Unweighted ball-average domination by weighted $L^p$ ball averages for
   $A_p(\mathbb{H}^n)$ weights ($1 \le p < \infty$).
3. **Critical Reverse Hölder index extraction**: From $s > q_2 r_w / (r_w - 1)$, extracting
   $1 < r < r_w$ with $s = q_2 r / (r - 1)$ and `IsReverseHolder volume r w`.
4. **CBMO dyadic ball-average oscillation bounds**: Telescoping bounds on
   $|b_{B(0, R)} - b_{B(0, \lambda R)}|$ in terms of $\|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)}$ and
   $\log(2/\lambda)$ (for $0 < \lambda < 1$) or $\log(2\lambda)$ (for $\lambda \ge 1$).
5. **Minkowski's integral and $\ell^p(\mathbb{Z})$ inequalities** in $\mathbb{R}_{\ge 0}^\infty$.

## Main declarations

- `Papers.arxiv_2002_06785.proposition_P1`, `Papers.arxiv_2002_06785.proposition_P1_one`,
  `Papers.arxiv_2002_06785.proposition_P2`,
  `Papers.arxiv_2002_06785.proposition_P2_one_lintegral`.
- `Papers.arxiv_2002_06785.exists_reverseHolder_exponent`,
  `Papers.arxiv_2002_06785.criticalReverseHolderIndex_one`.
- `Papers.arxiv_2002_06785.cbmo_dyadic_step_le`,
  `Papers.arxiv_2002_06785.cbmo_ballAverage_sub_of_lt_one`,
  `Papers.arxiv_2002_06785.cbmo_ballAverage_sub_of_ge_one`,
  `Papers.arxiv_2002_06785.cbmo_powerWeight_dyadic_step_le`,
  `Papers.arxiv_2002_06785.cbmo_powerWeight_ballAverage_sub_of_lt_one`,
  `Papers.arxiv_2002_06785.cbmo_powerWeight_ballAverage_sub_of_ge_one`.
- `Papers.arxiv_2002_06785.lintegral_lintegral_rpow_le`,
  `Papers.arxiv_2002_06785.tsum_lintegral_rpow_le`,
  `Papers.arxiv_2002_06785.tsum_add_rpow_le`.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`):
  - Section 2, Propositions 2.3–2.4 (`main.tex:178`–`187`): `proposition_P1`,
    `proposition_P1_one`, `proposition_P2`, `proposition_P2_one_lintegral`.
  - Section 3 (`main.tex:308`–`648`): `exists_reverseHolder_exponent`,
    `criticalReverseHolderIndex_one`, `cbmo_dyadic_step_le`,
    `cbmo_ballAverage_sub_of_lt_one`, `cbmo_ballAverage_sub_of_ge_one`,
    `cbmo_powerWeight_dyadic_step_le`, `cbmo_powerWeight_ballAverage_sub_of_lt_one`,
    `cbmo_powerWeight_ballAverage_sub_of_ge_one`, `lintegral_lintegral_rpow_le`,
    `tsum_lintegral_rpow_le`, `tsum_add_rpow_le`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 1. Propositions 2.3 and 2.4 for Muckenhoupt Weights on $\mathbb{H}^n$ -/

section MuckenhouptPropositions

/-- Helper: weighted measure of an open ball is positive for any $A_1(\mathbb{H}^n)$ weight. -/
theorem IsMuckenhouptOne.weightedSetMeasure_ball_pos {n : ℕ}
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (x₀ : HeisenbergGroupN n) {R : ℝ} (hR : 0 < R) :
    0 < weightedSetMeasure w (Metric.ball x₀ R) := by
  rw [weightedSetMeasure_eq_withDensity w measurableSet_ball]
  exact withDensity_ball_pos hw.1 (hw.2.1.mono fun _ h ↦ h.1) (volume_ball_pos x₀ hR)

/-- Helper: weighted measure of an open ball is finite for any $A_1(\mathbb{H}^n)$ weight. -/
theorem IsMuckenhouptOne.weightedSetMeasure_ball_lt_top {n : ℕ}
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w)
    (x₀ : HeisenbergGroupN n) {R : ℝ} (hR : 0 < R) :
    weightedSetMeasure w (Metric.ball x₀ R) < ⊤ := by
  rw [weightedSetMeasure_eq_withDensity w measurableSet_ball]
  exact (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hR
    (volume_ball_lt_top x₀ R)

/-- Helper: weighted measure of an open ball is positive and finite for any $A_p(\mathbb{H}^n)$
weight ($1 < p$). -/
theorem IsMuckenhouptWeight.weightedSetMeasure_ball_pos_lt_top {n : ℕ} {p : ℝ} (hp : 1 < p)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume p w)
    (x₀ : HeisenbergGroupN n) {R : ℝ} (hR : 0 < R) :
    0 < weightedSetMeasure w (Metric.ball x₀ R) ∧
      weightedSetMeasure w (Metric.ball x₀ R) < ⊤ := by
  rw [weightedSetMeasure_eq_withDensity w measurableSet_ball]
  exact ⟨hw.withDensity_ball_pos (volume_ball_pos x₀ hR),
    hw.withDensity_ball_lt_top hp hR (volume_ball_lt_top x₀ R)⟩

/-- **Proposition 2.3** (`main.tex:178`–`183`), $p > 1$: For $w \in A_p \cap RH_r(\mathbb{H}^n)$
($1 < p$, $1 < r$), every open ball $B = B(x_0, R)$ ($R > 0$) and measurable $E \subseteq B$
satisfy $C_1 (|E|/|B|)^p \le w(E)/w(B) \le C_2 (|E|/|B|)^{(r-1)/r}$. -/
theorem proposition_P1 {n : ℕ} {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw_Ap : IsMuckenhouptWeight volume p w)
    {C_RH : ℝ≥0} (hw_RH : IsReverseHolderWith volume r C_RH w) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (x₀ : HeisenbergGroupN n) {R : ℝ} (_ : 0 < R) {E : Set (HeisenbergGroupN n)}
        (_ : MeasurableSet E) (_ : E ⊆ Metric.ball x₀ R),
        ENNReal.ofReal C₁ * (volume E / volume (Metric.ball x₀ R)) ^ p ≤
          weightedSetMeasure w E / weightedSetMeasure w (Metric.ball x₀ R) ∧
        weightedSetMeasure w E / weightedSetMeasure w (Metric.ball x₀ R) ≤
          ENNReal.ofReal C₂ * (volume E / volume (Metric.ball x₀ R)) ^ ((r - 1) / r) := by
  have hAp_lt : muckenhouptConst volume p w < ∞ := hw_Ap.2.2
  let K : ℝ := max 1 (muckenhouptConst volume p w).toReal
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAp_le : muckenhouptConst volume p w ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hAp_lt.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let C₂ : ℝ := max 1 (C_RH : ℝ)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K⁻¹, C₂, inv_pos.mpr hK_pos, hC₂_pos, ?_⟩
  intro x₀ R hR E hEm hEB
  have hB_pos : 0 < volume (Metric.ball x₀ R) := volume_ball_pos x₀ hR
  have hB_top : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  obtain ⟨hwB_pos, hwB_top⟩ :=
    IsMuckenhouptWeight.weightedSetMeasure_ball_pos_lt_top hp hw_Ap x₀ hR
  rw [weightedSetMeasure_eq_withDensity w measurableSet_ball] at hwB_pos hwB_top ⊢
  rw [weightedSetMeasure_eq_withDensity w hEm]
  constructor
  · have hconc := hw_Ap.rpow_div_measure_mul_withDensity_ball_le hp hR hB_pos hB_top hEm hEB
    rw [ENNReal.ofReal_inv_of_pos hK_pos,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.mul_le_mul_iff_left hwB_pos.ne' hwB_top.ne]
    calc (volume E / volume (Metric.ball x₀ R)) ^ p * (volume.withDensity w) (Metric.ball x₀ R)
      _ ≤ muckenhouptConst volume p w * (volume.withDensity w) E := hconc
      _ ≤ ENNReal.ofReal K * (volume.withDensity w) E := mul_le_mul_left hAp_le _
      _ = (ENNReal.ofReal K *
            ((volume.withDensity w) E / (volume.withDensity w) (Metric.ball x₀ R))) *
            (volume.withDensity w) (Metric.ball x₀ R) := by
          rw [mul_assoc, ENNReal.div_mul_cancel hwB_pos.ne' hwB_top.ne]
  · have hrh := hw_RH.withDensity_div_le hr hw_Ap.1 hR hB_pos hB_top hEm hEB
    have hr_exp : 1 - 1 / r = (r - 1) / r := by field_simp [(zero_lt_one.trans hr).ne']
    rw [hr_exp] at hrh
    refine hrh.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Proposition 2.3** (`main.tex:178`–`183`), $p = 1$: For $w \in A_1 \cap RH_r(\mathbb{H}^n)$
($r > 1$), every open ball $B = B(x_0, R)$ ($R > 0$) and measurable $E \subseteq B$ satisfy
$C_1 (|E|/|B|) \le w(E)/w(B) \le C_2 (|E|/|B|)^{(r-1)/r}$. -/
theorem proposition_P1_one {n : ℕ} {r : ℝ} (hr : 1 < r)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw_A1 : IsMuckenhouptOne volume w)
    {C_RH : ℝ≥0} (hw_RH : IsReverseHolderWith volume r C_RH w) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (x₀ : HeisenbergGroupN n) {R : ℝ} (_ : 0 < R) {E : Set (HeisenbergGroupN n)}
        (_ : MeasurableSet E) (_ : E ⊆ Metric.ball x₀ R),
        ENNReal.ofReal C₁ * (volume E / volume (Metric.ball x₀ R)) ≤
          weightedSetMeasure w E / weightedSetMeasure w (Metric.ball x₀ R) ∧
        weightedSetMeasure w E / weightedSetMeasure w (Metric.ball x₀ R) ≤
          ENNReal.ofReal C₂ * (volume E / volume (Metric.ball x₀ R)) ^ ((r - 1) / r) := by
  obtain ⟨C_A1, hA1⟩ := hw_A1.2.2
  let K : ℝ := max 1 (C_A1 : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₂ : ℝ := max 1 (C_RH : ℝ)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K⁻¹, C₂, inv_pos.mpr hK_pos, hC₂_pos, ?_⟩
  intro x₀ R hR E hEm hEB
  have hB_pos : 0 < volume (Metric.ball x₀ R) := volume_ball_pos x₀ hR
  have hB_top : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  have hwB_pos := IsMuckenhouptOne.weightedSetMeasure_ball_pos hw_A1 x₀ hR
  have hwB_top := IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw_A1 x₀ hR
  constructor
  · simp only [ENNReal.div_eq_inv_mul]
    rw [ENNReal.ofReal_inv_of_pos hK_pos,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_top,
      ← ENNReal.mul_le_mul_iff_left hwB_pos.ne' hwB_top.ne]
    have hae : ∀ᵐ y ∂(volume.restrict E),
        weightedSetMeasure w (Metric.ball x₀ R) ≤
          ENNReal.ofReal K * volume (Metric.ball x₀ R) * w y := by
      filter_upwards [ae_restrict_of_ae hA1, ae_restrict_mem hEm] with y hy hyE
      have hyB : y ∈ Metric.ball x₀ R := hEB hyE
      have havg : (⨍⁻ z in Metric.ball x₀ R, w z) ≤ (C_A1 : ℝ≥0∞) * w y := by
        refine le_trans ?_ hy
        rw [TauCeti.uncenteredMaximalFunction_def]
        exact le_iSup₂_of_le x₀ R (le_iSup (fun _ : y ∈ Metric.ball x₀ R ↦ _) hyB)
      rw [setLAverage_eq, ENNReal.div_le_iff hB_pos.ne' hB_top] at havg
      calc weightedSetMeasure w (Metric.ball x₀ R)
        _ ≤ (C_A1 : ℝ≥0∞) * w y * volume (Metric.ball x₀ R) := havg
        _ ≤ ENNReal.ofReal K * volume (Metric.ball x₀ R) * w y := by
            rw [mul_right_comm, ← ENNReal.ofReal_coe_nnreal]
            gcongr
            exact le_max_right 1 (C_A1 : ℝ)
    calc ((volume (Metric.ball x₀ R))⁻¹ * volume E) * volume (Metric.ball x₀ R) *
          weightedSetMeasure w (Metric.ball x₀ R)
      _ = ((volume (Metric.ball x₀ R))⁻¹ * volume (Metric.ball x₀ R)) *
            (weightedSetMeasure w (Metric.ball x₀ R) * volume E) := by ring
      _ = weightedSetMeasure w (Metric.ball x₀ R) * volume E := by
          rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]
      _ = ∫⁻ _ in E, weightedSetMeasure w (Metric.ball x₀ R) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in E, ENNReal.ofReal K * volume (Metric.ball x₀ R) * w y := lintegral_mono_ae hae
      _ = ENNReal.ofReal K * volume (Metric.ball x₀ R) * weightedSetMeasure w E := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top),
            weightedSetMeasure_def]
      _ = (ENNReal.ofReal K * ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
            weightedSetMeasure w E)) * volume (Metric.ball x₀ R) *
            weightedSetMeasure w (Metric.ball x₀ R) := by
          have hinv : (weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
              weightedSetMeasure w (Metric.ball x₀ R) = 1 :=
            ENNReal.inv_mul_cancel hwB_pos.ne' hwB_top.ne
          calc ENNReal.ofReal K * volume (Metric.ball x₀ R) * weightedSetMeasure w E
            _ = 1 * (ENNReal.ofReal K * volume (Metric.ball x₀ R) * weightedSetMeasure w E) := by
                ring
            _ = ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
                  weightedSetMeasure w (Metric.ball x₀ R)) *
                  (ENNReal.ofReal K * volume (Metric.ball x₀ R) * weightedSetMeasure w E) := by
                rw [hinv]
            _ = _ := by ring
  · rw [weightedSetMeasure_eq_withDensity w hEm,
      weightedSetMeasure_eq_withDensity w measurableSet_ball]
    have hrh := hw_RH.withDensity_div_le hr hw_A1.1 hR hB_pos hB_top hEm hEB
    have hr_exp : 1 - 1 / r = (r - 1) / r := by field_simp [(zero_lt_one.trans hr).ne']
    rw [hr_exp] at hrh
    refine hrh.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Proposition 2.4** (`main.tex:184`–`187`), $p > 1$ (Lebesgue `lintegral` form):
For $w \in A_p(\mathbb{H}^n)$ ($1 < p < \infty$), every ball $B = B(x_0, R)$ ($R > 0$) and
measurable $f : \mathbb{H}^n \to \mathbb{R}$ satisfy
$\frac{1}{|B|} \int_B |f(x)|\,dx \le C \left(\frac{1}{w(B)} \int_B |f(x)|^p w(x)\,dx\right)^{1/p}$.
-/
theorem proposition_P2_lintegral {n : ℕ} {p : ℝ} (hp : 1 < p)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume p w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : HeisenbergGroupN n) {R : ℝ} (_ : 0 < R)
      {f : HeisenbergGroupN n → ℝ} (_ : Measurable f),
      (volume (Metric.ball x₀ R))⁻¹ * ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |f x| ≤
        ENNReal.ofReal C *
          ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
            ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hAp_lt : muckenhouptConst volume p w < ∞ := hw.2.2
  let K : ℝ := max 1 (muckenhouptConst volume p w).toReal
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAp_le : muckenhouptConst volume p w ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hAp_lt.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK_pos _, ?_⟩
  intro x₀ R hR f hf
  have hB_pos : 0 < volume (Metric.ball x₀ R) := volume_ball_pos x₀ hR
  have hB_top : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  obtain ⟨hwB_pos, hwB_top⟩ :=
    IsMuckenhouptWeight.weightedSetMeasure_ball_pos_lt_top hp hw x₀ hR
  let B := Metric.ball x₀ R
  let g₁ : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x| * w x ^ (1 / p)
  let g₂ : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / p))
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hsplit : ∫⁻ x in B, ENNReal.ofReal |f x| = ∫⁻ x in B, g₁ x * g₂ x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw.2.1] with x ⟨hx0, hxt⟩
    dsimp [g₁, g₂]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ hx0.ne' hxt.ne, add_neg_cancel, ENNReal.rpow_zero,
      mul_one]
  have hg₁_meas : AEMeasurable g₁ (volume.restrict B) :=
    (Measurable.ennreal_ofReal hf.norm).aemeasurable.mul (hw.1.restrict.pow_const _)
  have hg₂_meas : AEMeasurable g₂ (volume.restrict B) := hw.1.restrict.pow_const _
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq hg₁_meas hg₂_meas
  have hg₁_pow : ∀ x, g₁ x ^ p = ENNReal.ofReal |f x| ^ p * w x := fun x ↦ by
    dsimp [g₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hg₂_pow : ∀ x, g₂ x ^ (p / (p - 1)) = w x ^ (-(1 / (p - 1))) := fun x ↦ by
    dsimp [g₂]
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp [hp_pos.ne', hp1.ne']
  have hAp_ball := mul_rpow_setLAverage_le_muckenhouptConst volume p w x₀ hR
  rw [setLAverage_eq, setLAverage_eq] at hAp_ball
  have hdual_bound : (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) ≤
      ENNReal.ofReal (K ^ (1 / p)) * volume B * weightedSetMeasure w B ^ (-(1 / p)) := by
    have h1 : (weightedSetMeasure w B / volume B) *
        ((∫⁻ x in B, w x ^ (-(1 / (p - 1)))) / volume B) ^ (p - 1) ≤ ENNReal.ofReal K :=
      hAp_ball.trans hAp_le
    rw [ENNReal.div_rpow_of_nonneg _ _ hp1.le] at h1
    have h2 : ((∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1)) ≤
        ENNReal.ofReal K * volume B ^ p * (weightedSetMeasure w B)⁻¹ := by
      have hB_pow : volume B * volume B ^ (p - 1) = volume B ^ p := by
        have h := (ENNReal.rpow_add (x := volume B) 1 (p - 1) hB_pos.ne' hB_top).symm
        rwa [ENNReal.rpow_one, add_sub_cancel] at h
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul] at h1
      have hmul := mul_le_mul_left h1 (volume B ^ p * (weightedSetMeasure w B)⁻¹)
      calc (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1)
        _ = ((volume B)⁻¹ * weightedSetMeasure w B *
              ((volume B ^ (p - 1))⁻¹ * (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1))) *
              (volume B ^ p * (weightedSetMeasure w B)⁻¹) := by
            have hinv1 : (volume B)⁻¹ * (volume B ^ (p - 1))⁻¹ * volume B ^ p = 1 := by
              rw [← ENNReal.mul_inv (.inl hB_pos.ne') (.inl hB_top), hB_pow,
                ENNReal.inv_mul_cancel (ENNReal.rpow_pos hB_pos hB_top).ne'
                  (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hB_top)]
            have hinv2 : weightedSetMeasure w B * (weightedSetMeasure w B)⁻¹ = 1 :=
              ENNReal.mul_inv_cancel hwB_pos.ne' hwB_top.ne
            calc (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1)
              _ = 1 * 1 * (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1) := by ring
              _ = ((volume B)⁻¹ * (volume B ^ (p - 1))⁻¹ * volume B ^ p) *
                    (weightedSetMeasure w B * (weightedSetMeasure w B)⁻¹) *
                    (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1) := by rw [hinv1, hinv2]
              _ = _ := by ring
        _ ≤ ENNReal.ofReal K * (volume B ^ p * (weightedSetMeasure w B)⁻¹) := hmul
        _ = ENNReal.ofReal K * volume B ^ p * (weightedSetMeasure w B)⁻¹ := by ring
    calc (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)
      _ = ((∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ (p - 1)) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          ring
      _ ≤ (ENNReal.ofReal K * volume B ^ p * (weightedSetMeasure w B)⁻¹) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h2 (by positivity)
      _ = ENNReal.ofReal (K ^ (1 / p)) * volume B * weightedSetMeasure w B ^ (-(1 / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg hK_pos.le (by positivity),
            ENNReal.rpow_neg, ENNReal.inv_rpow]
  calc (volume B)⁻¹ * ∫⁻ x in B, ENNReal.ofReal |f x|
    _ = (volume B)⁻¹ * ∫⁻ x in B, g₁ x * g₂ x := by rw [hsplit]
    _ ≤ (volume B)⁻¹ * ((∫⁻ x in B, g₁ x ^ p) ^ (1 / p) *
          (∫⁻ x in B, g₂ x ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) :=
        mul_le_mul_right hhold _
    _ = (volume B)⁻¹ * ((∫⁻ x in B, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) *
          (∫⁻ x in B, w x ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)) := by
        simp_rw [hg₁_pow, hg₂_pow, one_div_div]
    _ ≤ (volume B)⁻¹ * ((∫⁻ x in B, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) *
          (ENNReal.ofReal (K ^ (1 / p)) * volume B * weightedSetMeasure w B ^ (-(1 / p)))) := by
        gcongr
    _ = ((volume B)⁻¹ * volume B) * ENNReal.ofReal (K ^ (1 / p)) *
          ((weightedSetMeasure w B)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        ring
    _ = ENNReal.ofReal (K ^ (1 / p)) *
          ((weightedSetMeasure w B)⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) := by
        rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]

/-- **Proposition 2.4** (`main.tex:184`–`187`), $p = 1$ (Lebesgue `lintegral` form):
For $w \in A_1(\mathbb{H}^n)$, every ball $B = B(x_0, R)$ ($R > 0$) and measurable
$f : \mathbb{H}^n \to \mathbb{R}$ satisfy
$\frac{1}{|B|} \int_B |f(x)|\,dx \le C \frac{1}{w(B)} \int_B |f(x)| w(x)\,dx$. -/
theorem proposition_P2_one_lintegral {n : ℕ}
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptOne volume w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : HeisenbergGroupN n) {R : ℝ} (_ : 0 < R)
      {f : HeisenbergGroupN n → ℝ} (_ : Measurable f),
      (volume (Metric.ball x₀ R))⁻¹ * ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |f x| ≤
        ENNReal.ofReal C *
          ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
            ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |f x| * w x) := by
  obtain ⟨C_A1, hA1⟩ := hw.2.2
  let K : ℝ := max 1 (C_A1 : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro x₀ R hR f _
  have hB_pos : 0 < volume (Metric.ball x₀ R) := volume_ball_pos x₀ hR
  have hB_top : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  have hwB_pos := IsMuckenhouptOne.weightedSetMeasure_ball_pos hw x₀ hR
  have hwB_top := IsMuckenhouptOne.weightedSetMeasure_ball_lt_top hw x₀ hR
  let B := Metric.ball x₀ R
  have hae : ∀ᵐ x ∂(volume.restrict B),
      ENNReal.ofReal |f x| * weightedSetMeasure w B ≤
        ENNReal.ofReal K * volume B * (ENNReal.ofReal |f x| * w x) := by
    filter_upwards [ae_restrict_of_ae hA1, ae_restrict_mem measurableSet_ball] with x hx hxB
    have havg : (⨍⁻ z in Metric.ball x₀ R, w z) ≤ (C_A1 : ℝ≥0∞) * w x := by
      refine le_trans ?_ hx
      rw [TauCeti.uncenteredMaximalFunction_def]
      exact le_iSup₂_of_le x₀ R (le_iSup (fun _ : x ∈ Metric.ball x₀ R ↦ _) hxB)
    rw [setLAverage_eq, ENNReal.div_le_iff hB_pos.ne' hB_top] at havg
    calc ENNReal.ofReal |f x| * weightedSetMeasure w B
      _ ≤ ENNReal.ofReal |f x| * ((C_A1 : ℝ≥0∞) * w x * volume B) := mul_le_mul_right havg _
      _ ≤ ENNReal.ofReal K * volume B * (ENNReal.ofReal |f x| * w x) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          calc ENNReal.ofReal |f x| * (ENNReal.ofReal (C_A1 : ℝ) * w x * volume B)
            _ = ENNReal.ofReal (C_A1 : ℝ) * volume B * (ENNReal.ofReal |f x| * w x) := by ring
            _ ≤ ENNReal.ofReal K * volume B * (ENNReal.ofReal |f x| * w x) := by
                gcongr
                exact le_max_right 1 (C_A1 : ℝ)
  have hint_le : (∫⁻ x in B, ENNReal.ofReal |f x|) * weightedSetMeasure w B ≤
      ENNReal.ofReal K * volume B * ∫⁻ x in B, ENNReal.ofReal |f x| * w x := by
    rw [← lintegral_mul_const' _ _ hwB_top.ne,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top)]
    exact lintegral_mono_ae hae
  rw [← ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_top,
    ← ENNReal.mul_le_mul_iff_left hwB_pos.ne' hwB_top.ne]
  calc ((volume B)⁻¹ * ∫⁻ x in B, ENNReal.ofReal |f x|) * volume B * weightedSetMeasure w B
    _ = ((volume B)⁻¹ * volume B) *
          ((∫⁻ x in B, ENNReal.ofReal |f x|) * weightedSetMeasure w B) := by ring
    _ = (∫⁻ x in B, ENNReal.ofReal |f x|) * weightedSetMeasure w B := by
        rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]
    _ ≤ ENNReal.ofReal K * volume B * ∫⁻ x in B, ENNReal.ofReal |f x| * w x := hint_le
    _ = ENNReal.ofReal K * ((weightedSetMeasure w B)⁻¹ *
          ∫⁻ x in B, ENNReal.ofReal |f x| * w x) * volume B * weightedSetMeasure w B := by
        have hinv : (weightedSetMeasure w B)⁻¹ * weightedSetMeasure w B = 1 :=
          ENNReal.inv_mul_cancel hwB_pos.ne' hwB_top.ne
        calc ENNReal.ofReal K * volume B * ∫⁻ x in B, ENNReal.ofReal |f x| * w x
          _ = 1 * (ENNReal.ofReal K * volume B * ∫⁻ x in B, ENNReal.ofReal |f x| * w x) := by ring
          _ = ((weightedSetMeasure w B)⁻¹ * weightedSetMeasure w B) *
                (ENNReal.ofReal K * volume B * ∫⁻ x in B, ENNReal.ofReal |f x| * w x) := by
              rw [hinv]
          _ = _ := by ring

/-- **Proposition 2.4** (`main.tex:184`–`187`), Bochner integral form: For $w \in A_p(\mathbb{H}^n)$
($1 < p < \infty$), any locally integrable $f$ and open ball $B = B(x_0, R)$ satisfy
$\frac{1}{|B|} \int_B |f(x)|\,dx \le C \left(\frac{1}{w(B)} \int_B |f(x)|^p w(x)\,dx\right)^{1/p}$.
-/
theorem proposition_P2 {n : ℕ} {p : ℝ} (hp : 1 < p)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume p w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : HeisenbergGroupN n) {R : ℝ} (_ : 0 < R)
      {f : HeisenbergGroupN n → ℝ} (_ : Measurable f)
      (_ : IntegrableOn f (Metric.ball x₀ R)),
      ENNReal.ofReal ((volume (Metric.ball x₀ R)).toReal⁻¹ * ∫ x in Metric.ball x₀ R, |f x|) ≤
        ENNReal.ofReal C *
          ((weightedSetMeasure w (Metric.ball x₀ R))⁻¹ *
            ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal |f x| ^ p * w x) ^ (1 / p) := by
  obtain ⟨C, hC, hP2⟩ := proposition_P2_lintegral hp hw
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR f hf hf_int
  have hB_top : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
  have hB_pos : 0 < volume (Metric.ball x₀ R) := volume_ball_pos x₀ hR
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB_pos.ne' hB_top),
    ENNReal.ofReal_toReal hB_top,
    ofReal_integral_eq_lintegral_ofReal hf_int.abs (.of_forall fun _ ↦ abs_nonneg _)]
  exact hP2 x₀ hR hf

end MuckenhouptPropositions

/-! ### 2. Critical Reverse Hölder Exponent Extraction -/

section ReverseHolderIndex

/-- The constant unweighted Lebesgue weight $w = 1$ satisfies $w \in RH_r(\mathbb{H}^n)$ for all
$r > 1$, so its critical reverse Hölder index is $r_w = \infty$. -/
theorem criticalReverseHolderIndex_one (n : ℕ) :
    criticalReverseHolderIndex (1 : HeisenbergGroupN n → ℝ≥0∞) = ⊤ := by
  rw [criticalReverseHolderIndex_def, eq_top_iff]
  refine le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top tendsto_const_nhds fun m ↦ ?_
  let r₀ : ℝ := (m : ℝ) + 2
  have hr₀ : 1 < r₀ := by
    dsimp [r₀]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrh : IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r₀
      (1 : HeisenbergGroupN n → ℝ≥0∞) := by
    refine ⟨measurable_const.aemeasurable, .of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩,
      ⟨1, fun x₀ R hR ↦ ?_⟩⟩
    have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (volume_ball_pos x₀ hR).ne'
    have hBt : volume (Metric.ball x₀ R) ≠ ⊤ := (volume_ball_lt_top x₀ R).ne
    simp [setLAverage_eq, ENNReal.div_self hB0 hBt]
  have hmem : ENNReal.ofReal r₀ ≤
      sSup {r : ℝ≥0∞ | ∃ r₀ : ℝ, 1 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
        IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r₀ 1} :=
    le_sSup ⟨r₀, hr₀, rfl, hrh⟩
  have hle : (m : ℝ≥0∞) ≤ ENNReal.ofReal r₀ := by
    rw [← ENNReal.ofReal_natCast]
    have hm_le : (m : ℝ) ≤ r₀ := by
      dsimp [r₀]
      linarith
    exact ENNReal.ofReal_le_ofReal hm_le
  exact hle.trans hmem

/-- Given $w$ and $1 \le q_2 < s$ with $\mathrm{ofReal}(s / (s - q_2)) < r_w$ (faithfully encoding
$s > q_2 r_w / (r_w - 1)$ across both finite $1 < r_w < \infty$ and $r_w = \infty$), extract a
finite exponent $1 < r < r_w$ such that $s = q_2 r / (r - 1)$ and
`IsReverseHolderWith volume r C_RH w`. -/
theorem exists_reverseHolder_exponent {n : ℕ} {q₂ s : ℝ} (hq₂ : 1 ≤ q₂) (hs : q₂ < s)
    {w : HeisenbergGroupN n → ℝ≥0∞}
    (hs_gt : ENNReal.ofReal (s / (s - q₂)) < criticalReverseHolderIndex w) :
    ∃ (r : ℝ) (C_RH : ℝ≥0), 1 < r ∧ ENNReal.ofReal r < criticalReverseHolderIndex w ∧
      s = q₂ * (r / (r - 1)) ∧ IsReverseHolderWith volume r C_RH w := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hsq₂ : 0 < s - q₂ := sub_pos.mpr hs
  let r : ℝ := s / (s - q₂)
  have hr : 1 < r := (one_lt_div hsq₂).mpr (by linarith)
  have hs_eq : s = q₂ * (r / (r - 1)) := by
    dsimp [r]
    field_simp [hsq₂.ne', hq₂_pos.ne']
    ring
  have hr_lt_rw : ENNReal.ofReal r < criticalReverseHolderIndex w := hs_gt
  have h1_lt_r : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr
  have hrw_gt : 1 < criticalReverseHolderIndex w := h1_lt_r.trans hr_lt_rw
  let S : Set ℝ≥0∞ := {u : ℝ≥0∞ | ∃ (r₀ : ℝ), 1 < r₀ ∧ u = ENNReal.ofReal r₀ ∧
    IsReverseHolder volume r₀ w}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : criticalReverseHolderIndex w = 0 := by
      rw [criticalReverseHolderIndex_def]
      change sSup S = 0
      rw [hemp, csSup_empty]
      rfl
    rw [h0] at hrw_gt
    exact not_lt_of_ge zero_le_one hrw_gt
  obtain ⟨u, ⟨r₀, hr₀, rfl, hRH₀⟩, hr_lt_r₀⟩ :=
    exists_lt_of_lt_csSup hS_ne hr_lt_rw
  have hr_le_r₀ : r ≤ r₀ :=
    (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₀)).mp hr_lt_r₀ |>.le
  obtain ⟨_, _, C_RH, hC_RH⟩ := hRH₀.anti_exponent (zero_lt_one.trans hr) hr_le_r₀
  exact ⟨r, C_RH, hr, hr_lt_rw, hs_eq, hC_RH⟩

end ReverseHolderIndex

/-! ### 3. CBMO Dyadic Ball-Average Oscillation Bounds -/

section CBMOOscillation

/-- Single-step oscillation bound: for $w \in A_q(\mathbb{H}^n)$ ($1 < q < \infty$) and
$0 < R_1 \le R_2 \le 2 R_1$, the centered ball averages of $b$ satisfy
$|b_{B(1, R_1)} - b_{B(1, R_2)}| \le C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)}$. -/
theorem cbmo_dyadic_step_le {n : ℕ} {q : ℝ} (hq : 1 < q)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume q w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R₁ R₂ : ℝ}, 0 < R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
      ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂| ≤
        ENNReal.ofReal C * weightedCBMOENNReal q w b := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₂, hC₂, hP2⟩ := proposition_P2 hq hw
  have hAp_lt : muckenhouptConst volume q w < ∞ := hw.2.2
  let K : ℝ := max 1 (muckenhouptConst volume q w).toReal
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAp_le : muckenhouptConst volume q w ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hAp_lt.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let Q : ℝ := homDim n
  have hQ : 0 < Q := homDim_pos n
  let C : ℝ := C₂ * (K * (2 : ℝ) ^ (Q * q)) ^ (1 / q)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b hb hb_loc R₁ R₂ hR₁ hR₁₂ hR₂₁
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  let B₁ := Metric.ball (1 : HeisenbergGroupN n) R₁
  let B₂ := Metric.ball (1 : HeisenbergGroupN n) R₂
  have hB₁_sub : B₁ ⊆ B₂ := Metric.ball_subset_ball hR₁₂
  have hB₁_pos : 0 < volume B₁ := volume_ball_pos 1 hR₁
  have hB₁_top : volume B₁ ≠ ⊤ := (volume_ball_lt_top 1 R₁).ne
  have hB₂_pos : 0 < volume B₂ := volume_ball_pos 1 hR₂
  have hB₂_top : volume B₂ ≠ ⊤ := (volume_ball_lt_top 1 R₂).ne
  obtain ⟨hwB₁_pos, hwB₁_top⟩ :=
    IsMuckenhouptWeight.weightedSetMeasure_ball_pos_lt_top hq hw 1 hR₁
  obtain ⟨hwB₂_pos, hwB₂_top⟩ :=
    IsMuckenhouptWeight.weightedSetMeasure_ball_pos_lt_top hq hw 1 hR₂
  have hint_diff : IntegrableOn (fun x ↦ b x - ballAverage b R₂) B₁ :=
    (hb_loc R₁ hR₁).sub (integrableOn_const (hs := hB₁_top))
  have havg_diff : |ballAverage b R₁ - ballAverage b R₂| ≤
      (volume B₁).toReal⁻¹ * ∫ x in B₁, |b x - ballAverage b R₂| := by
    have hsub_int : ∫ x in B₁, (b x - ballAverage b R₂) =
        (∫ x in B₁, b x) - (volume B₁).toReal * ballAverage b R₂ := by
      rw [integral_sub (hb_loc R₁ hR₁) (integrableOn_const (hs := hB₁_top)),
        setIntegral_const, Measure.real, smul_eq_mul]
    have hdiff_eq : ballAverage b R₁ - ballAverage b R₂ =
        (volume B₁).toReal⁻¹ * ∫ x in B₁, (b x - ballAverage b R₂) := by
      rw [hsub_int, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ (ENNReal.toReal_pos hB₁_pos.ne' hB₁_top).ne', one_mul]
      simp [ballAverage_def, setAverage_eq, Measure.real, smul_eq_mul, B₁]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    gcongr
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ b x - ballAverage b R₂)
  have hP2_step := hP2 1 hR₁ (hb.sub measurable_const) hint_diff
  have hdoub : weightedSetMeasure w B₂ / weightedSetMeasure w B₁ ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ (Q * q)) := by
    have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hq hR₂ hB₂_pos hB₂_top
      measurableSet_ball hB₁_sub
    rw [← weightedSetMeasure_eq_withDensity w measurableSet_ball,
      ← weightedSetMeasure_eq_withDensity w measurableSet_ball] at hconc
    have hvol_ratio : (volume B₂ / volume B₁) ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ (Q * q)) := by
      rw [volume_ball_eq_rpow 1 hR₂, volume_ball_eq_rpow 1 hR₁,
        ENNReal.mul_div_mul_left _ _
          (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hR₁ _)]
      change ENNReal.ofReal (R₂ ^ Q / R₁ ^ Q) ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ (Q * q))
      rw [← Real.div_rpow (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
        ← Real.rpow_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_le : R₂ / R₁ ≤ 2 := (div_le_iff₀ hR₁).mpr hR₂₁
      exact Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    rw [ENNReal.div_le_iff_le_mul (.inl hwB₁_pos.ne') (.inl hwB₁_top.ne)]
    have h1 : weightedSetMeasure w B₂ ≤
        muckenhouptConst volume q w * (volume B₂ / volume B₁) ^ q * weightedSetMeasure w B₁ := by
      have hmul := mul_le_mul_right hconc ((volume B₂ / volume B₁) ^ q)
      have hinv_prod : (volume B₁ / volume B₂) ^ q * (volume B₂ / volume B₁) ^ q = 1 := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        have hdiv1 : (volume B₁ / volume B₂) * (volume B₂ / volume B₁) = 1 := by
          calc (volume B₁ / volume B₂) * (volume B₂ / volume B₁)
            _ = (volume B₁ * (volume B₁)⁻¹) * (volume B₂ * (volume B₂)⁻¹) := by
                simp only [ENNReal.div_eq_inv_mul]
                ring
            _ = 1 * 1 := by
                rw [ENNReal.mul_inv_cancel hB₁_pos.ne' hB₁_top,
                  ENNReal.mul_inv_cancel hB₂_pos.ne' hB₂_top]
            _ = 1 := mul_one 1
        rw [hdiv1, ENNReal.one_rpow]
      calc weightedSetMeasure w B₂
        _ = 1 * weightedSetMeasure w B₂ := (one_mul _).symm
        _ = ((volume B₂ / volume B₁) ^ q * (volume B₁ / volume B₂) ^ q) *
              weightedSetMeasure w B₂ := by
            rw [mul_comm ((volume B₂ / volume B₁) ^ q), hinv_prod]
        _ = (volume B₂ / volume B₁) ^ q *
              ((volume B₁ / volume B₂) ^ q * weightedSetMeasure w B₂) := mul_assoc _ _ _
        _ ≤ (volume B₂ / volume B₁) ^ q * (muckenhouptConst volume q w * weightedSetMeasure w B₁) :=
            mul_le_mul_right hconc _
        _ = muckenhouptConst volume q w * (volume B₂ / volume B₁) ^ q *
              weightedSetMeasure w B₁ := by ring
    refine h1.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_mul hK_pos.le]
    exact mul_le_mul hAp_le hvol_ratio zero_le zero_le
  have hcbmo_R₂ : ((weightedSetMeasure w B₂)⁻¹ *
      ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x) ^ (1 / q) ≤
      weightedCBMOENNReal q w b := by
    rw [weightedCBMOENNReal_def]
    exact le_iSup₂_of_le R₂ hR₂ le_rfl
  have hle_inner : (weightedSetMeasure w B₁)⁻¹ *
      ∫⁻ x in B₁, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x ≤
      (weightedSetMeasure w B₂ / weightedSetMeasure w B₁) *
        ((weightedSetMeasure w B₂)⁻¹ *
          ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x) := by
    calc (weightedSetMeasure w B₁)⁻¹ *
          ∫⁻ x in B₁, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x
      _ ≤ (weightedSetMeasure w B₁)⁻¹ *
            ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x :=
          mul_le_mul_right (lintegral_mono_set hB₁_sub) _
      _ = (weightedSetMeasure w B₁)⁻¹ *
            (weightedSetMeasure w B₂ * (weightedSetMeasure w B₂)⁻¹) *
            ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x := by
          rw [ENNReal.mul_inv_cancel hwB₂_pos.ne' hwB₂_top.ne, mul_one]
      _ = (weightedSetMeasure w B₂ / weightedSetMeasure w B₁) *
            ((weightedSetMeasure w B₂)⁻¹ *
              ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x) := by
          simp only [ENNReal.div_eq_inv_mul]
          ring
  calc ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂|
    _ ≤ ENNReal.ofReal ((volume B₁).toReal⁻¹ * ∫ x in B₁, |b x - ballAverage b R₂|) :=
        ENNReal.ofReal_le_ofReal havg_diff
    _ ≤ ENNReal.ofReal C₂ *
          ((weightedSetMeasure w B₁)⁻¹ *
            ∫⁻ x in B₁, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x) ^ (1 / q) :=
        hP2_step
    _ ≤ ENNReal.ofReal C₂ *
          ((weightedSetMeasure w B₂ / weightedSetMeasure w B₁) *
            ((weightedSetMeasure w B₂)⁻¹ *
              ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x)) ^ (1 / q) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hle_inner (by positivity)) _
    _ ≤ ENNReal.ofReal C₂ *
          (ENNReal.ofReal (K * (2 : ℝ) ^ (Q * q)) *
            ((weightedSetMeasure w B₂)⁻¹ *
              ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x)) ^ (1 / q) := by
        gcongr
    _ = ENNReal.ofReal C *
          ((weightedSetMeasure w B₂)⁻¹ *
            ∫⁻ x in B₂, ENNReal.ofReal |b x - ballAverage b R₂| ^ q * w x) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← mul_assoc, ← ENNReal.ofReal_mul hC₂.le]
    _ ≤ ENNReal.ofReal C * weightedCBMOENNReal q w b := by gcongr

private lemma ballAverage_sub_of_step_ge_one {n : ℕ} {q C₀ : ℝ} (hC₀ : 0 < C₀)
    {w : HeisenbergGroupN n → ℝ≥0∞}
    (hstep : ∀ {b : HeisenbergGroupN n → ℝ}, Measurable b →
      (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R)) →
      ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
      ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂| ≤
        ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 1 ≤ lam →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C * weightedCBMOENNReal q w b * ENNReal.ofReal (Real.log (2 * lam)) := by
  refine ⟨C₀ / Real.log 2, div_pos hC₀ (Real.log_pos one_lt_two), ?_⟩
  intro b hb hb_loc R lam hR hlam1
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  let L : ℝ := Real.logb 2 lam
  have hL_nn : 0 ≤ L := Real.logb_nonneg one_lt_two hlam1
  let j : ℕ := Nat.floor L
  have hj_le : (j : ℝ) ≤ L := Nat.floor_le hL_nn
  have hL_lt : L < (j : ℝ) + 1 := Nat.lt_floor_add_one L
  have hpow_lo : (2 : ℝ) ^ (j : ℤ) ≤ lam := by
    have h1 : lam = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hlam).symm
    rw [h1, zpow_natCast, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hj_le
  have hpow_hi : lam ≤ (2 : ℝ) ^ ((j : ℤ) + 1) := by
    have h1 : lam = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hlam).symm
    rw [h1, ← Real.rpow_intCast, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hL_lt.le
  have hchain : ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
      ((j : ℝ≥0∞) + 1) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := by
    have hsum_bound : ∀ m : ℕ, m ≤ j →
        ENNReal.ofReal |ballAverage b R - ballAverage b ((2 : ℝ) ^ (m : ℤ) * R)| ≤
          (m : ℝ≥0∞) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ j := Nat.le_of_succ_le hm
        have htri : |ballAverage b R - ballAverage b ((2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) * R)| ≤
            |ballAverage b R - ballAverage b ((2 : ℝ) ^ (m : ℤ) * R)| +
              |ballAverage b ((2 : ℝ) ^ (m : ℤ) * R) -
                ballAverage b ((2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) * R)| :=
          abs_sub_le _ _ _
        have hstep_m := hstep hb hb_loc
          (R₁ := (2 : ℝ) ^ (m : ℤ) * R)
          (R₂ := (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) * R)
          (by positivity)
          (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hR.le)
          (by
            rw [Nat.cast_succ, zpow_add₀ (by norm_num), zpow_one]
            linarith [show (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) * R by positivity])
        calc ENNReal.ofReal |ballAverage b R - ballAverage b ((2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) * R)|
          _ ≤ ENNReal.ofReal |ballAverage b R - ballAverage b ((2 : ℝ) ^ (m : ℤ) * R)| +
                ENNReal.ofReal |ballAverage b ((2 : ℝ) ^ (m : ℤ) * R) -
                  ballAverage b ((2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) * R)| :=
              (ENNReal.ofReal_le_ofReal htri).trans ENNReal.ofReal_add_le
          _ ≤ (m : ℝ≥0∞) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) +
                ENNReal.ofReal C₀ * weightedCBMOENNReal q w b := add_le_add (ih hm') hstep_m
          _ = ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := by
              push_cast
              ring
    have hlast := hstep hb hb_loc
      (R₁ := (2 : ℝ) ^ (j : ℤ) * R)
      (R₂ := lam * R)
      (by positivity)
      (mul_le_mul_of_nonneg_right hpow_lo hR.le)
      (by
        have h2j : (2 : ℝ) ^ ((j : ℤ) + 1) = 2 * (2 : ℝ) ^ (j : ℤ) := by
          rw [zpow_add₀ (by norm_num), zpow_one]
          ring
        nlinarith [mul_le_mul_of_nonneg_right hpow_hi hR.le])
    have htri_all : |ballAverage b R - ballAverage b (lam * R)| ≤
        |ballAverage b R - ballAverage b ((2 : ℝ) ^ (j : ℤ) * R)| +
          |ballAverage b ((2 : ℝ) ^ (j : ℤ) * R) - ballAverage b (lam * R)| :=
      abs_sub_le _ _ _
    calc ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)|
      _ ≤ ENNReal.ofReal |ballAverage b R - ballAverage b ((2 : ℝ) ^ (j : ℤ) * R)| +
            ENNReal.ofReal |ballAverage b ((2 : ℝ) ^ (j : ℤ) * R) - ballAverage b (lam * R)| :=
          (ENNReal.ofReal_le_ofReal htri_all).trans ENNReal.ofReal_add_le
      _ ≤ (j : ℝ≥0∞) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) +
            ENNReal.ofReal C₀ * weightedCBMOENNReal q w b := add_le_add (hsum_bound j le_rfl) hlast
      _ = ((j : ℝ≥0∞) + 1) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := by ring
  have hj1_log : ((j : ℝ≥0∞) + 1) ≤ ENNReal.ofReal (Real.log (2 * lam) / Real.log 2) := by
    have hj_real : (j : ℝ) + 1 ≤ Real.log (2 * lam) / Real.log 2 := by
      have hlog_eq : L + 1 = Real.log (2 * lam) / Real.log 2 := by
        dsimp [L]
        rw [Real.logb, Real.log_mul two_ne_zero hlam.ne']
        field_simp [(Real.log_pos one_lt_two).ne']
        ring
      linarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_le_ofReal hj_real
  calc ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)|
    _ ≤ ((j : ℝ≥0∞) + 1) * (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := hchain
    _ ≤ ENNReal.ofReal (Real.log (2 * lam) / Real.log 2) *
          (ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) := mul_le_mul_left hj1_log _
    _ = ENNReal.ofReal (C₀ * (Real.log (2 * lam) / Real.log 2)) *
          weightedCBMOENNReal q w b := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul hC₀.le]
    _ = ENNReal.ofReal (C₀ / Real.log 2) * weightedCBMOENNReal q w b *
          ENNReal.ofReal (Real.log (2 * lam)) := by
        have hlog_nn : 0 ≤ Real.log (2 * lam) := Real.log_nonneg (by linarith)
        rw [mul_right_comm,
          ← ENNReal.ofReal_mul (div_nonneg hC₀.le (Real.log_pos one_lt_two).le)]
        congr 2
        rw [div_mul_eq_mul_div, mul_div_assoc']

private lemma ballAverage_sub_of_step_lt_one {n : ℕ} {q C₀ : ℝ} (hC₀ : 0 < C₀)
    {w : HeisenbergGroupN n → ℝ≥0∞}
    (hstep : ∀ {b : HeisenbergGroupN n → ℝ}, Measurable b →
      (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R)) →
      ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
      ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂| ≤
        ENNReal.ofReal C₀ * weightedCBMOENNReal q w b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 0 < lam → lam < 1 →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C * weightedCBMOENNReal q w b * ENNReal.ofReal (Real.log (2 / lam)) := by
  obtain ⟨C, hC, hge⟩ := ballAverage_sub_of_step_ge_one hC₀ hstep
  refine ⟨C, hC, ?_⟩
  intro b hb hb_loc R lam hR hlam hlam1
  have h := hge hb hb_loc (R := lam * R) (lam := lam⁻¹) (mul_pos hlam hR)
    ((one_le_inv₀ hlam).mpr hlam1.le)
  have hmul : lam⁻¹ * (lam * R) = R := inv_mul_cancel_left₀ hlam.ne' R
  have h2 : 2 * lam⁻¹ = 2 / lam := (div_eq_mul_inv 2 lam).symm
  rwa [hmul, abs_sub_comm, h2] at h

/-- Telescoping dyadic chain bound for $0 < \lambda < 1$:
$|b_{B(1, R)} - b_{B(1, \lambda R)}| \le
C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)} \log(2 / \lambda)$. -/
theorem cbmo_ballAverage_sub_of_lt_one {n : ℕ} {q : ℝ} (hq : 1 < q)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume q w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 0 < lam → lam < 1 →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C * weightedCBMOENNReal q w b * ENNReal.ofReal (Real.log (2 / lam)) := by
  obtain ⟨C₀, hC₀, hstep⟩ := cbmo_dyadic_step_le hq hw
  exact ballAverage_sub_of_step_lt_one hC₀ hstep

/-- Telescoping dyadic chain bound for $1 \le \lambda$:
$|b_{B(1, R)} - b_{B(1, \lambda R)}| \le C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)} \log(2 \lambda)$. -/
theorem cbmo_ballAverage_sub_of_ge_one {n : ℕ} {q : ℝ} (hq : 1 < q)
    {w : HeisenbergGroupN n → ℝ≥0∞} (hw : IsMuckenhouptWeight volume q w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 1 ≤ lam →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C * weightedCBMOENNReal q w b * ENNReal.ofReal (Real.log (2 * lam)) := by
  obtain ⟨C₀, hC₀, hstep⟩ := cbmo_dyadic_step_le hq hw
  exact ballAverage_sub_of_step_ge_one hC₀ hstep

private lemma cbmo_powerWeight_annulus_step_le {n : ℕ} {q β : ℝ} (hq : 1 < q)
    (hβ : -homDim n < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R S : ℝ}, 0 < R → R < S → S ≤ 4 * R →
      ENNReal.ofReal |ballAverage b R - ballAverage b S| ≤
        ENNReal.ofReal C *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq_pos).mpr hq)
  let Q : ℝ := homDim n
  have hQ : 0 < Q := homDim_pos n
  have hQβ : 0 < Q + β := by linarith
  let c_β : ℝ := min 1 ((4 : ℝ) ^ β)
  have hc_β : 0 < c_β := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) β)
  let C : ℝ := c_β ^ (-(1 / q)) * ((4 : ℝ) ^ Q) ^ (1 - 1 / q) *
    ((Q / (Q + β)) * (4 : ℝ) ^ (Q + β)) ^ (1 / q)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b hb hb_loc R S hR hRS hS4R
  have hS : 0 < S := hR.trans hRS
  let v : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)
  let B_R := Metric.ball (1 : HeisenbergGroupN n) R
  let B_S := Metric.ball (1 : HeisenbergGroupN n) S
  let A := B_S \ B_R
  have hBR_sub : B_R ⊆ B_S := Metric.ball_subset_ball hRS.le
  have hA_sub : A ⊆ B_S := Set.sdiff_subset
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hBR_pos : 0 < volume B_R := volume_ball_pos 1 hR
  have hBR_top : volume B_R ≠ ⊤ := (volume_ball_lt_top 1 R).ne
  have hBS_pos : 0 < volume B_S := volume_ball_pos 1 hS
  have hBS_top : volume B_S ≠ ⊤ := (volume_ball_lt_top 1 S).ne
  let g : HeisenbergGroupN n → ℝ := fun x ↦ b x - ballAverage b S
  have hg_meas : Measurable g := hb.sub measurable_const
  have hg_int_S : IntegrableOn g B_S :=
    (hb_loc S hS).sub (integrableOn_const (hs := hBS_top))
  have hg_int_R : IntegrableOn g B_R := hg_int_S.mono_set hBR_sub
  have hg_int_A : IntegrableOn g A := hg_int_S.mono_set hA_sub
  have hint_S_zero : ∫ x in B_S, g x = 0 := by
    rw [integral_sub (hb_loc S hS) (integrableOn_const (hs := hBS_top)),
      setIntegral_const, Measure.real, smul_eq_mul, ballAverage_def, setAverage_eq,
      Measure.real, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos hBS_pos.ne' hBS_top).ne', one_mul, sub_self]
  have hunion : B_R ∪ A = B_S := Set.union_sdiff_cancel hBR_sub
  have hdisj : Disjoint B_R A := disjoint_sdiff_self_right
  have hint_sum : (∫ x in B_R, g x) + ∫ x in A, g x = 0 := by
    rw [← setIntegral_union hdisj hA_meas hg_int_R hg_int_A, hunion, hint_S_zero]
  have hint_R_eq : ∫ x in B_R, g x = -∫ x in A, g x := eq_neg_of_add_eq_zero_left hint_sum
  have hdiff_eq : ballAverage b R - ballAverage b S =
      (volume B_R).toReal⁻¹ * ∫ x in B_R, g x := by
    rw [integral_sub (hb_loc R hR) (integrableOn_const (hs := hBR_top)),
      setIntegral_const, Measure.real, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (ENNReal.toReal_pos hBR_pos.ne' hBR_top).ne', one_mul]
    simp [ballAverage_def, setAverage_eq, Measure.real, smul_eq_mul, B_R]
  have havg_le_A : |ballAverage b R - ballAverage b S| ≤
      (volume B_R).toReal⁻¹ * ∫ x in A, |g x| := by
    rw [hdiff_eq, hint_R_eq, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    gcongr
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
  have hg_abs_int : Integrable (fun x ↦ |g x|) (volume.restrict A) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hg_int_A.norm
  have havg_enn : ENNReal.ofReal |ballAverage b R - ballAverage b S| ≤
      (volume B_R)⁻¹ * ∫⁻ x in A, ENNReal.ofReal |g x| := by
    refine (ENNReal.ofReal_le_ofReal havg_le_A).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hBR_pos.ne' hBR_top),
      ENNReal.ofReal_toReal hBR_top,
      ofReal_integral_eq_lintegral_ofReal hg_abs_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  have hv_ann_le : ∀ x ∈ A,
      ENNReal.ofReal |g x| ≤
        ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) * (ENNReal.ofReal |g x| * v x ^ (1 / q)) := by
    intro x hx
    have hxS : koranyiNorm x < S := by
      have hmem := hx.1
      rwa [Metric.mem_ball, HeisenbergGroupN.dist_one_right] at hmem
    have hxR : R ≤ koranyiNorm x := by
      have hmem := hx.2
      rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right, not_lt] at hmem
      exact hmem
    have hx_pos : 0 < koranyiNorm x := hR.trans_le hxR
    have hx4R : koranyiNorm x ≤ 4 * R := hxS.le.trans hS4R
    have hv_lo : c_β * R ^ β ≤ koranyiNorm x ^ β := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · calc c_β * R ^ β
          _ ≤ 1 * R ^ β := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = R ^ β := one_mul _
          _ ≤ koranyiNorm x ^ β := Real.rpow_le_rpow hR.le hxR hβ0
      · calc c_β * R ^ β
          _ ≤ (4 : ℝ) ^ β * R ^ β :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (4 * R) ^ β := (Real.mul_rpow (by norm_num) hR.le).symm
          _ ≤ koranyiNorm x ^ β := Real.rpow_le_rpow_of_nonpos hx_pos hx4R hβ0.le
    have h1_le : 1 ≤ (c_β * R ^ β) ^ (-(1 / q)) * (koranyiNorm x ^ β) ^ (1 / q) := by
      have hcR_pos : 0 < c_β * R ^ β := mul_pos hc_β (Real.rpow_pos_of_pos hR β)
      calc (1 : ℝ)
        _ = (c_β * R ^ β) ^ (-(1 / q)) * (c_β * R ^ β) ^ (1 / q) := by
            rw [← Real.rpow_add hcR_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (c_β * R ^ β) ^ (-(1 / q)) * (koranyiNorm x ^ β) ^ (1 / q) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hcR_pos.le hv_lo (by positivity)) (by positivity)
    have hvx_rpow : v x ^ (1 / q) = ENNReal.ofReal ((koranyiNorm x ^ β) ^ (1 / q)) := by
      dsimp [v]
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos β)]
    calc ENNReal.ofReal |g x|
      _ = ENNReal.ofReal |g x| * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal |g x| *
            ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q)) * (koranyiNorm x ^ β) ^ (1 / q)) :=
          mul_le_mul_right (by simpa using ENNReal.ofReal_le_ofReal h1_le) _
      _ = ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            (ENNReal.ofReal |g x| * v x ^ (1 / q)) := by
          rw [ENNReal.ofReal_mul (by positivity), ← hvx_rpow]
          ring
  let p' : ℝ := q / (q - 1)
  have hq1_sub : 0 < q - 1 := sub_pos.mpr hq
  have hqp : q.HolderConjugate p' :=
    (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  have hp'_inv : 1 / p' = 1 - 1 / q := by
    dsimp [p']
    field_simp [hq_pos.ne', hq1_sub.ne']
  have hkor_meas : Measurable (koranyiNorm (n := n)) :=
    ((continuous_id.dist continuous_const).congr fun η ↦
      HeisenbergGroupN.dist_one_right η).measurable
  have hv_meas : Measurable v :=
    Measurable.ennreal_ofReal (hkor_meas.pow_const β)
  have hhold : ∫⁻ x in B_S, ENNReal.ofReal |g x| * v x ^ (1 / q) ≤
      (∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x) ^ (1 / q) *
        volume B_S ^ (1 - 1 / q) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_S) hqp
      (f := fun x ↦ ENNReal.ofReal |g x| * v x ^ (1 / q))
      (g := fun _ ↦ 1)
      ((Measurable.ennreal_ofReal (continuous_abs.measurable.comp hg_meas)).mul
        (hv_meas.pow_const _)).aemeasurable
      aemeasurable_const
    have hrhs1 : ∫⁻ x in B_S, (ENNReal.ofReal |g x| * v x ^ (1 / q)) ^ q =
        ∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x := by
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one, hp'_inv] at hh
    rwa [hrhs1] at hh
  let u₀ : ℝ := (unitKoranyiBallVol n).toReal
  have hu₀_pos : 0 < u₀ :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  have hvBS_eq : weightedSetMeasure v B_S =
      ENNReal.ofReal ((Q * u₀ / (Q + β)) * S ^ (Q + β)) :=
    weightedSetMeasure_powerWeight_ball hβ hS
  have hvBS_pos : 0 < weightedSetMeasure v B_S := by
    rw [hvBS_eq]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hvBS_top : weightedSetMeasure v B_S ≠ ⊤ := by
    rw [hvBS_eq]
    exact ENNReal.ofReal_ne_top
  have hcbmo_S : (∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x) ^ (1 / q) ≤
      weightedSetMeasure v B_S ^ (1 / q) * weightedCBMOENNReal q v b := by
    have hsup : ((weightedSetMeasure v B_S)⁻¹ *
        ∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x) ^ (1 / q) ≤
        weightedCBMOENNReal q v b := by
      rw [weightedCBMOENNReal_def]
      exact le_iSup₂_of_le S hS le_rfl
    calc (∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x) ^ (1 / q)
      _ = weightedSetMeasure v B_S ^ (1 / q) *
            ((weightedSetMeasure v B_S)⁻¹ *
              ∫⁻ x in B_S, ENNReal.ofReal |g x| ^ q * v x) ^ (1 / q) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
            ENNReal.mul_inv_cancel hvBS_pos.ne' hvBS_top, one_mul]
      _ ≤ weightedSetMeasure v B_S ^ (1 / q) * weightedCBMOENNReal q v b :=
          mul_le_mul_right hsup _
  have hvol_BR_inv : (volume B_R)⁻¹ = ENNReal.ofReal ((u₀ * R ^ Q)⁻¹) := by
    have hBR_eq : volume B_R = ENNReal.ofReal (u₀ * R ^ Q) := by
      rw [volume_ball_eq_rpow 1 hR, ← ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rw [hBR_eq, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hvol_BS_pow : volume B_S ^ (1 - 1 / q) ≤
      ENNReal.ofReal ((u₀ * (4 * R) ^ Q) ^ (1 - 1 / q)) := by
    have hBS_eq : volume B_S = ENNReal.ofReal (u₀ * S ^ Q) := by
      rw [volume_ball_eq_rpow 1 hS, ← ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rw [hBS_eq, ENNReal.ofReal_rpow_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq1_pos.le)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS.le hS4R hQ.le) hu₀_pos.le
  have hvBS_pow : weightedSetMeasure v B_S ^ (1 / q) ≤
      ENNReal.ofReal (((Q * u₀ / (Q + β)) * (4 * R) ^ (Q + β)) ^ (1 / q)) := by
    rw [hvBS_eq, ENNReal.ofReal_rpow_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS.le hS4R hQβ.le) (by positivity)
  have hconst_eq : (u₀ * R ^ Q)⁻¹ *
      ((c_β * R ^ β) ^ (-(1 / q)) *
        (((Q * u₀ / (Q + β)) * (4 * R) ^ (Q + β)) ^ (1 / q) *
          (u₀ * (4 * R) ^ Q) ^ (1 - 1 / q))) = C := by
    have hp1 : (u₀ * R ^ Q)⁻¹ = u₀⁻¹ * R ^ (-Q) := by
      rw [mul_inv, Real.rpow_neg hR.le]
    have hp2 : (c_β * R ^ β) ^ (-(1 / q)) =
        c_β ^ (-(1 / q)) * R ^ (-(β / q)) := by
      rw [Real.mul_rpow hc_β.le (Real.rpow_nonneg hR.le β), ← Real.rpow_mul hR.le]
      congr 2
      ring
    have hp3 : ((Q * u₀ / (Q + β)) * (4 * R) ^ (Q + β)) ^ (1 / q) =
        u₀ ^ (1 / q) * ((Q / (Q + β)) * (4 : ℝ) ^ (Q + β)) ^ (1 / q) *
          R ^ ((Q + β) / q) := by
      have hsplit : (Q * u₀ / (Q + β)) * (4 * R) ^ (Q + β) =
          u₀ * ((Q / (Q + β)) * (4 : ℝ) ^ (Q + β)) * R ^ (Q + β) := by
        rw [Real.mul_rpow (by norm_num) hR.le]
        ring
      rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hu₀_pos.le (by positivity), ← Real.rpow_mul hR.le]
      congr 2
      ring
    have hp4 : (u₀ * (4 * R) ^ Q) ^ (1 - 1 / q) =
        u₀ ^ (1 - 1 / q) * ((4 : ℝ) ^ Q) ^ (1 - 1 / q) * R ^ (Q * (1 - 1 / q)) := by
      have hsplit : u₀ * (4 * R) ^ Q = u₀ * (4 : ℝ) ^ Q * R ^ Q := by
        rw [Real.mul_rpow (by norm_num) hR.le]
        ring
      rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hu₀_pos.le (by positivity), ← Real.rpow_mul hR.le]
    have hu_cancel : u₀⁻¹ * (u₀ ^ (1 / q) * u₀ ^ (1 - 1 / q)) = 1 := by
      rw [← Real.rpow_add hu₀_pos, add_sub_cancel, Real.rpow_one, inv_mul_cancel₀ hu₀_pos.ne']
    have hR_cancel : R ^ (-Q) * (R ^ (-(β / q)) *
        (R ^ ((Q + β) / q) * R ^ (Q * (1 - 1 / q)))) = 1 := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
      have hexp : -Q + (-(β / q) + ((Q + β) / q + Q * (1 - 1 / q))) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hp1, hp2, hp3, hp4]
    dsimp [C]
    calc u₀⁻¹ * R ^ (-Q) *
          (c_β ^ (-(1 / q)) * R ^ (-(β / q)) *
            (u₀ ^ (1 / q) * (Q / (Q + β) * 4 ^ (Q + β)) ^ (1 / q) * R ^ ((Q + β) / q) *
              (u₀ ^ (1 - 1 / q) * (4 ^ Q) ^ (1 - 1 / q) * R ^ (Q * (1 - 1 / q)))))
      _ = (u₀⁻¹ * (u₀ ^ (1 / q) * u₀ ^ (1 - 1 / q))) *
            (R ^ (-Q) * (R ^ (-(β / q)) *
              (R ^ ((Q + β) / q) * R ^ (Q * (1 - 1 / q))))) *
            (c_β ^ (-(1 / q)) * (4 ^ Q) ^ (1 - 1 / q) *
              (Q / (Q + β) * 4 ^ (Q + β)) ^ (1 / q)) := by ring
      _ = c_β ^ (-(1 / q)) * (4 ^ Q) ^ (1 - 1 / q) *
            (Q / (Q + β) * 4 ^ (Q + β)) ^ (1 / q) := by
          rw [hu_cancel, hR_cancel, one_mul, one_mul]
  have hint_A_le : ∫⁻ x in A, ENNReal.ofReal |g x| ≤
      ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
        ∫⁻ x in B_S, ENNReal.ofReal |g x| * v x ^ (1 / q) := by
    calc ∫⁻ x in A, ENNReal.ofReal |g x|
      _ ≤ ∫⁻ x in A,
            ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
              (ENNReal.ofReal |g x| * v x ^ (1 / q)) :=
          setLIntegral_mono' hA_meas hv_ann_le
      _ = ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            ∫⁻ x in A, ENNReal.ofReal |g x| * v x ^ (1 / q) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            ∫⁻ x in B_S, ENNReal.ofReal |g x| * v x ^ (1 / q) :=
          mul_le_mul_right (lintegral_mono_set hA_sub) _
  calc ENNReal.ofReal |ballAverage b R - ballAverage b S|
    _ ≤ (volume B_R)⁻¹ * ∫⁻ x in A, ENNReal.ofReal |g x| := havg_enn
    _ ≤ (volume B_R)⁻¹ *
          (ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            ((weightedSetMeasure v B_S ^ (1 / q) * weightedCBMOENNReal q v b) *
              volume B_S ^ (1 - 1 / q))) :=
        mul_le_mul_right
          (hint_A_le.trans (mul_le_mul_right
            (hhold.trans (mul_le_mul_left hcbmo_S _)) _)) _
    _ = ((volume B_R)⁻¹ *
          (ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            (weightedSetMeasure v B_S ^ (1 / q) * volume B_S ^ (1 - 1 / q)))) *
          weightedCBMOENNReal q v b := by ring
    _ ≤ (ENNReal.ofReal ((u₀ * R ^ Q)⁻¹) *
          (ENNReal.ofReal ((c_β * R ^ β) ^ (-(1 / q))) *
            (ENNReal.ofReal (((Q * u₀ / (Q + β)) * (4 * R) ^ (Q + β)) ^ (1 / q)) *
              ENNReal.ofReal ((u₀ * (4 * R) ^ Q) ^ (1 - 1 / q))))) *
          weightedCBMOENNReal q v b := by
        rw [hvol_BR_inv]
        gcongr
    _ = ENNReal.ofReal C * weightedCBMOENNReal q v b := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hconst_eq]

/-- Single-step oscillation bound for power weights $v(x) = |x|_h^\beta$ with $\beta > -Q$
($1 < q < \infty$, with **no** upper bound on $\beta$): for $0 < R_1 \le R_2 \le 2 R_1$ and
$b \in L^1_{\mathrm{loc}}(\mathbb{H}^n)$,
$|b_{B(1, R_1)} - b_{B(1, R_2)}| \le C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; v)}$. -/
theorem cbmo_powerWeight_dyadic_step_le {n : ℕ} {q β : ℝ} (hq : 1 < q)
    (hβ : -homDim n < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R₁ R₂ : ℝ}, 0 < R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
      ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂| ≤
        ENNReal.ofReal C *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b := by
  obtain ⟨C₁, hC₁, hann⟩ := cbmo_powerWeight_annulus_step_le (n := n) hq hβ
  refine ⟨2 * C₁, mul_pos zero_lt_two hC₁, ?_⟩
  intro b hb hb_loc R₁ R₂ hR₁ hR₁₂ hR₂₁
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  let S : ℝ := 2 * R₂
  have hR₁S : R₁ < S := by
    dsimp [S]
    linarith
  have hS4R₁ : S ≤ 4 * R₁ := by
    dsimp [S]
    linarith
  have hR₂S : R₂ < S := by
    dsimp [S]
    linarith
  have hS4R₂ : S ≤ 4 * R₂ := by
    dsimp [S]
    linarith
  have h1 := hann hb hb_loc (R := R₁) (S := S) hR₁ hR₁S hS4R₁
  have h2 := hann hb hb_loc (R := R₂) (S := S) hR₂ hR₂S hS4R₂
  have htri : |ballAverage b R₁ - ballAverage b R₂| ≤
      |ballAverage b R₁ - ballAverage b S| + |ballAverage b R₂ - ballAverage b S| := by
    rw [abs_sub_comm (ballAverage b R₂) (ballAverage b S)]
    exact abs_sub_le _ _ _
  calc ENNReal.ofReal |ballAverage b R₁ - ballAverage b R₂|
    _ ≤ ENNReal.ofReal |ballAverage b R₁ - ballAverage b S| +
          ENNReal.ofReal |ballAverage b R₂ - ballAverage b S| :=
        (ENNReal.ofReal_le_ofReal htri).trans ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal C₁ *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b +
        ENNReal.ofReal C₁ *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * C₁) *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b := by
        rw [← add_mul, ← ENNReal.ofReal_add hC₁.le hC₁.le]
        ring_nf

/-- Telescoping dyadic chain bound for power weights $v(x) = |x|_h^\beta$ ($\beta > -Q$,
$0 < \lambda < 1$): $|b_{B(1, R)} - b_{B(1, \lambda R)}| \le
C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; v)} \log(2 / \lambda)$. -/
theorem cbmo_powerWeight_ballAverage_sub_of_lt_one {n : ℕ} {q β : ℝ} (hq : 1 < q)
    (hβ : -homDim n < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 0 < lam → lam < 1 →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b *
            ENNReal.ofReal (Real.log (2 / lam)) := by
  obtain ⟨C₀, hC₀, hstep⟩ := cbmo_powerWeight_dyadic_step_le (n := n) hq hβ
  exact ballAverage_sub_of_step_lt_one hC₀ hstep

/-- Telescoping dyadic chain bound for power weights $v(x) = |x|_h^\beta$ ($\beta > -Q$,
$1 \le \lambda$): $|b_{B(1, R)} - b_{B(1, \lambda R)}| \le
C \|b\|_{C\dot{M}O^q(\mathbb{H}^n; v)} \log(2 \lambda)$. -/
theorem cbmo_powerWeight_ballAverage_sub_of_ge_one {n : ℕ} {q β : ℝ} (hq : 1 < q)
    (hβ : -homDim n < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : HeisenbergGroupN n → ℝ} (_ : Measurable b)
      (_ : ∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R))
      {R lam : ℝ}, 0 < R → 1 ≤ lam →
      ENNReal.ofReal |ballAverage b R - ballAverage b (lam * R)| ≤
        ENNReal.ofReal C *
          weightedCBMOENNReal q (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b *
            ENNReal.ofReal (Real.log (2 * lam)) := by
  obtain ⟨C₀, hC₀, hstep⟩ := cbmo_powerWeight_dyadic_step_le (n := n) hq hβ
  exact ballAverage_sub_of_step_ge_one hC₀ hstep

end CBMOOscillation

/-! ### 4. Minkowski's Integral and $\ell^p(\mathbb{Z})$ Inequalities in $\mathbb{R}_{\ge 0}^\infty$
-/

section MinkowskiInequalities

private lemma lintegral_lintegral_rpow_le_of_lintegral_lt_top
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {q : ℝ} (hq : 1 < q) {F : α × β → ℝ≥0∞} (hF : Measurable F)
    (hfin : (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ q ∂μ) < ⊤) :
    (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let I : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, F (x, y) ∂ν
  have hI_meas : Measurable I := hF.lintegral_prod_right'
  let J : ℝ≥0∞ := ∫⁻ x, I x ^ q ∂μ
  rcases eq_or_ne J 0 with hJ0 | hJ0
  · dsimp [I, J] at hJ0
    rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hJ_top : J ≠ ⊤ := hfin.ne
  have hqp : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  have hdual_int : ∫⁻ x, I x ^ ((q - 1) * (q / (q - 1))) ∂μ = J := by
    congr 1
    ext x
    congr 1
    field_simp [hq1.ne']
  have hfub : J = ∫⁻ y, (∫⁻ x, F (x, y) * I x ^ (q - 1) ∂μ) ∂ν := by
    have h1 : J = ∫⁻ x, (∫⁻ y, F (x, y) * I x ^ (q - 1) ∂ν) ∂μ := by
      dsimp [J]
      congr 1
      ext x
      have hmul_c : (∫⁻ y, F (x, y) * I x ^ (q - 1) ∂ν) =
          (∫⁻ y, F (x, y) ∂ν) * I x ^ (q - 1) :=
        lintegral_mul_const _ (hF.comp (measurable_const.prodMk measurable_id))
      rw [hmul_c]
      change I x ^ q = I x * I x ^ (q - 1)
      rcases eq_or_ne (I x) 0 with hx0 | hx0
      · simp [hx0, ENNReal.zero_rpow_of_pos hq1, ENNReal.zero_rpow_of_pos hq_pos]
      · rcases eq_or_ne (I x) ⊤ with hxt | hxt
        · simp [hxt, ENNReal.top_rpow_of_pos hq1, ENNReal.top_rpow_of_pos hq_pos]
        · have h := (ENNReal.rpow_add (x := I x) 1 (q - 1) hx0 hxt).symm
          rw [ENNReal.rpow_one, add_sub_cancel] at h
          exact h.symm
    rw [h1]
    exact lintegral_lintegral_swap
      (hF.mul (hI_meas.comp measurable_fst |>.pow_const _)).aemeasurable
  have hle_rhs : J ≤
      (∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) * J ^ ((q - 1) / q) := by
    calc J
      _ = ∫⁻ y, (∫⁻ x, F (x, y) * I x ^ (q - 1) ∂μ) ∂ν := hfub
      _ ≤ ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) *
            (∫⁻ x, (I x ^ (q - 1)) ^ (q / (q - 1)) ∂μ) ^ (1 / (q / (q - 1))) ∂ν := by
          refine lintegral_mono fun y ↦ ?_
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqp
            (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
            (hI_meas.pow_const _).aemeasurable
      _ = ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) * J ^ ((q - 1) / q) ∂ν := by
          congr 1
          ext y
          have hpow : (∫⁻ x, (I x ^ (q - 1)) ^ (q / (q - 1)) ∂μ) = J := by
            rw [← hdual_int]
            congr 1
            ext x
            rw [← ENNReal.rpow_mul]
          rw [hpow, one_div_div]
      _ = (∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) * J ^ ((q - 1) / q) :=
          lintegral_mul_const _ ((hF.pow_const q).lintegral_prod_left'.pow_const _)
  have hJ_split : J ^ (1 / q) * J ^ ((q - 1) / q) = J := by
    rw [← ENNReal.rpow_add _ _ hJ0 hJ_top, ← add_div, add_sub_cancel, div_self hq_pos.ne',
      ENNReal.rpow_one]
  have hJp_pos : J ^ ((q - 1) / q) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_top).ne'
  have hJp_top : J ^ ((q - 1) / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_top
  rw [← ENNReal.mul_le_mul_iff_left hJp_pos hJp_top, hJ_split]
  exact hle_rhs

/-- **Minkowski's integral inequality** in $\mathbb{R}_{\ge 0}^\infty$ for $1 \le q < \infty$ on
$\sigma$-finite measure spaces:
$\left(\int^- x, \left(\int^- y, F(x, y)\,d\nu(y)\right)^q d\mu(x)\right)^{1/q} \le
\int^- y, \left(\int^- x, F(x, y)^q\,d\mu(x)\right)^{1/q} d\nu(y)$. -/
theorem lintegral_lintegral_rpow_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : 1 ≤ q) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap (f := fun x y ↦ F (x, y)) hF.aemeasurable).le
  · have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    let A : ℕ → Set α := spanningSets μ
    let B : ℕ → Set β := spanningSets ν
    let Fn : ℕ → α × β → ℝ≥0∞ := fun n p ↦
      (A n ×ˢ B n).indicator (fun p ↦ min (F p) (n : ℝ≥0∞)) p
    have hFn_meas : ∀ n, Measurable (Fn n) := fun n ↦
      (hF.min measurable_const).indicator
        ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
    have hFn_mono : Monotone Fn := by
      intro m n hmn p
      dsimp [Fn]
      have hsub : A m ×ˢ B m ⊆ A n ×ˢ B n :=
        Set.prod_mono (monotone_spanningSets μ hmn) (monotone_spanningSets ν hmn)
      by_cases hp : p ∈ A m ×ˢ B m
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp)]
        exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
      · rw [Set.indicator_of_notMem hp]
        exact zero_le
    have hFn_sup : ∀ p, (⨆ n, Fn n p) = F p := by
      intro p
      apply le_antisymm
      · exact iSup_le fun n ↦ (Set.indicator_le_self _ _ p).trans (min_le_left _ _)
      · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ Set.mem_univ p.1)
        obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ Set.mem_univ p.2)
        let N := max n₁ n₂
        have hpN : p.1 ∈ spanningSets μ N ∧ p.2 ∈ spanningSets ν N :=
          ⟨monotone_spanningSets μ (le_max_left _ _) hn₁,
           monotone_spanningSets ν (le_max_right _ _) hn₂⟩
        rcases eq_or_ne (F p) ⊤ with htop | hfin
        · rw [htop]
          refine le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top tendsto_const_nhds
            fun k ↦ ?_
          have hpk : p ∈ A (N + k) ×ˢ B (N + k) :=
            ⟨monotone_spanningSets μ (Nat.le_add_right _ _) hpN.1,
             monotone_spanningSets ν (Nat.le_add_right _ _) hpN.2⟩
          calc (k : ℝ≥0∞) ≤ ((N + k : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_add_left _ _)
            _ = Fn (N + k) p := by simp [Fn, hpk, htop]
            _ ≤ ⨆ n, Fn n p := le_iSup (fun n ↦ Fn n p) (N + k)
        · obtain ⟨M, hM⟩ := exists_nat_ge (F p).toReal
          let K := max N M
          have hpK : p ∈ A K ×ˢ B K := by
            have h1 : p.1 ∈ spanningSets μ K := monotone_spanningSets μ (le_max_left _ _) hpN.1
            have h2 : p.2 ∈ spanningSets ν K := monotone_spanningSets ν (le_max_left _ _) hpN.2
            exact ⟨h1, h2⟩
          have hFK : F p ≤ (K : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (hM.trans (Nat.cast_le.mpr (le_max_right _ _)))
          have hind : (A K ×ˢ B K).indicator (fun q ↦ min (F q) (K : ℝ≥0∞)) p =
              min (F p) (K : ℝ≥0∞) := Set.indicator_of_mem hpK _
          calc F p = min (F p) (K : ℝ≥0∞) := (min_eq_left hFK).symm
            _ = Fn K p := hind.symm
            _ ≤ ⨆ n, Fn n p := le_iSup (fun n ↦ Fn n p) K
    have hFn_fin : ∀ n, (∫⁻ x, (∫⁻ y, Fn n (x, y) ∂ν) ^ q ∂μ) < ⊤ := by
      intro n
      have hbound : ∀ x, (∫⁻ y, Fn n (x, y) ∂ν) ^ q ≤
          (A n).indicator (fun _ ↦ ((n : ℝ≥0∞) * ν (B n)) ^ q) x := by
        intro x
        by_cases hx : x ∈ A n
        · rw [Set.indicator_of_mem hx]
          refine ENNReal.rpow_le_rpow ?_ hq_pos.le
          have hy_le : ∀ y, Fn n (x, y) ≤ (B n).indicator (fun _ ↦ (n : ℝ≥0∞)) y := by
            intro y
            by_cases hy : y ∈ B n
            · simp [Fn, hx, hy]
            · simp [Fn, hy]
          calc ∫⁻ y, Fn n (x, y) ∂ν
            _ ≤ ∫⁻ y, (B n).indicator (fun _ ↦ (n : ℝ≥0∞)) y ∂ν := lintegral_mono hy_le
            _ = (n : ℝ≥0∞) * ν (B n) := lintegral_indicator_const (measurableSet_spanningSets ν n) _
        · simp [Fn, hx, ENNReal.zero_rpow_of_pos hq_pos]
      calc ∫⁻ x, (∫⁻ y, Fn n (x, y) ∂ν) ^ q ∂μ
        _ ≤ ∫⁻ x, (A n).indicator (fun _ ↦ ((n : ℝ≥0∞) * ν (B n)) ^ q) x ∂μ :=
            lintegral_mono hbound
        _ = ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) :=
            lintegral_indicator_const (measurableSet_spanningSets μ n) _
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hq_pos.le
              (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top ν n)).ne)
            (measure_spanningSets_lt_top μ n)
    have hiSup_rpow : ∀ (a : ℕ → ℝ≥0∞) {r : ℝ}, 0 < r → (⨆ n, a n) ^ r = ⨆ n, a n ^ r := by
      intro a r hr
      apply le_antisymm
      · have h1 : (⨆ n, a n) ≤ (⨆ m, a m ^ r) ^ (1 / r) := by
          refine iSup_le fun n ↦ ?_
          calc a n = (a n ^ r) ^ (1 / r) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
            _ ≤ (⨆ m, a m ^ r) ^ (1 / r) :=
                ENNReal.rpow_le_rpow (le_iSup (fun m ↦ a m ^ r) n) (by positivity)
        calc (⨆ n, a n) ^ r ≤ ((⨆ m, a m ^ r) ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow h1 hr.le
          _ = ⨆ m, a m ^ r := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      · exact iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup a n) hr.le
    have hI_sup : ∀ x, (∫⁻ y, F (x, y) ∂ν) = ⨆ n, ∫⁻ y, Fn n (x, y) ∂ν := by
      intro x
      simp_rw [← hFn_sup]
      exact lintegral_iSup (fun n ↦ (hFn_meas n).comp (measurable_const.prodMk measurable_id))
        (fun m n hmn y ↦ hFn_mono hmn (x, y))
    have hIq_sup : (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ q ∂μ) =
        ⨆ n, ∫⁻ x, (∫⁻ y, Fn n (x, y) ∂ν) ^ q ∂μ := by
      simp_rw [hI_sup, hiSup_rpow _ hq_pos]
      exact lintegral_iSup
        (fun n ↦ ((hFn_meas n).lintegral_prod_right').pow_const q)
        (fun m n hmn x ↦ ENNReal.rpow_le_rpow
          (lintegral_mono fun y ↦ hFn_mono hmn (x, y)) hq_pos.le)
    rw [hIq_sup, hiSup_rpow _ (by positivity)]
    refine iSup_le fun n ↦ ?_
    calc (∫⁻ x, (∫⁻ y, Fn n (x, y) ∂ν) ^ q ∂μ) ^ (1 / q)
      _ ≤ ∫⁻ y, (∫⁻ x, Fn n (x, y) ^ q ∂μ) ^ (1 / q) ∂ν :=
          lintegral_lintegral_rpow_le_of_lintegral_lt_top hq_gt (hFn_meas n) (hFn_fin n)
      _ ≤ ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
          refine lintegral_mono fun y ↦
            ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
          exact ENNReal.rpow_le_rpow
            ((Set.indicator_le_self _ _ (x, y)).trans (min_le_left _ _)) hq_pos.le

/-- Minkowski's inequality for $\ell^p(\mathbb{Z})$ coupled with a $\sigma$-finite integral
($1 \le p < \infty$):
$\left(\sum_{k \in \mathbb{Z}} \left(\int^- y, F(k, y)\,d\nu(y)\right)^p\right)^{1/p} \le
\int^- y, \left(\sum_{k \in \mathbb{Z}} F(k, y)^p\right)^{1/p} d\nu(y)$. -/
theorem tsum_lintegral_rpow_le
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν]
    {p : ℝ} (hp : 1 ≤ p) {F : ℤ → β → ℝ≥0∞} (hF : ∀ k : ℤ, Measurable (F k)) :
    (∑' k : ℤ, (∫⁻ y, F k y ∂ν) ^ p) ^ (1 / p) ≤
      ∫⁻ y, (∑' k : ℤ, F k y ^ p) ^ (1 / p) ∂ν := by
  have hF_prod : Measurable (fun q : ℤ × β ↦ F q.1 q.2) :=
    measurable_from_prod_countable_right hF
  have h1 := lintegral_lintegral_rpow_le (μ := (Measure.count : Measure ℤ)) (ν := ν) hp hF_prod
  simpa only [lintegral_count] using h1

/-- Minkowski's triangle inequality in $\ell^p(\mathbb{Z})$ ($1 \le p < \infty$) in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem tsum_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, (a k + b k) ^ p) ^ (1 / p) ≤
      (∑' k : ℤ, a k ^ p) ^ (1 / p) + (∑' k : ℤ, b k ^ p) ^ (1 / p) := by
  let F : ℤ → Bool → ℝ≥0∞ := fun k c ↦ bif c then a k else b k
  have hF : ∀ k : ℤ, Measurable (F k) := fun _ ↦ measurable_of_countable _
  have h := tsum_lintegral_rpow_le (ν := (Measure.count : Measure Bool)) hp hF
  simp only [lintegral_count, tsum_fintype, Fintype.sum_bool, F, Bool.cond_true,
    Bool.cond_false] at h
  exact h

end MinkowskiInequalities

end Papers.arxiv_2002_06785
