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

public import Papers.arxiv_2002_06785.Theorem1

/-!
# Power-Weight Inner Estimates for Matrix Hausdorff Commutators (Theorem 3.2)

This module proves the dyadic annulus inner $L^{q_2}(E_k; v)$ commutator estimate supporting
Theorem 3.2 of Amna Ajaib and Amjad Hussain, *Weighted CBMO estimates for the commutators of
matrix Hausdorff operator on Heisenberg group* (`arXiv:2002.06785v1`, 2020), for power weights
$v(x) = |x|_h^\beta$ with $\beta > -n$, $1/q_2 = 1/q + 1/q_1$, and $1/q + \alpha_2/Q = \alpha_1/Q$.

## Main declarations

- `Papers.arxiv_2002_06785.inner_commutator_bound_powerWeight`: Power-weight inner
  $L^{q_2}(E_k; v)$ commutator estimate under $\beta > -n$.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`), Section 3, Theorem 3.2 (`main.tex:280`–`299`) and
  Eqs. (3.15)–(3.21) (`main.tex:566`–`648`).
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 1. Matrix Annulus Covering and Power-Weight Inner Bound (`main.tex:566`–`648`) -/

section PowerWeightHelpers

/-- Power weight $v(x) = \|x\|_h^\beta$ on $\mathbb{H}^n$. -/
def powWeight {n : ℕ} (β : ℝ) (x : HeisenbergGroupN n) : ℝ≥0∞ :=
  ENNReal.ofReal (koranyiNorm x ^ β)

/-- Definitional unfolding of `powWeight`. -/
theorem powWeight_def {n : ℕ} (β : ℝ) (x : HeisenbergGroupN n) :
    powWeight β x = ENNReal.ofReal (koranyiNorm x ^ β) := rfl

lemma matrixBoundG_nonneg {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (e : ℝ) :
    0 ≤ matrixBoundG M e := by
  rw [matrixBoundG_def]
  split_ifs
  · exact Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _
  · exact Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _

lemma measurable_koranyiNorm (n : ℕ) : Measurable (koranyiNorm (n := n)) :=
  ((continuous_id.dist continuous_const).congr fun η ↦ HeisenbergGroupN.dist_one_right η).measurable

private lemma measurable_powWeight (n : ℕ) (β : ℝ) : Measurable (powWeight (n := n) β) :=
  Measurable.ennreal_ofReal ((measurable_koranyiNorm n).pow_const β)

private lemma weightedSetMeasure_powWeight_ball_pos {n : ℕ} {β R : ℝ}
    (hβ : -homDim n < β) (hR : 0 < R) :
    0 < weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R) := by
  change 0 < weightedSetMeasure (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) _
  rw [weightedSetMeasure_powerWeight_ball hβ hR]
  have hu := ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  have hQ := homDim_pos n
  have hQβ : 0 < homDim n + β := by linarith
  exact ENNReal.ofReal_pos.mpr (by positivity)

lemma measurable_matrix_inv_entries {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    ∀ i j, Measurable (fun y ↦ (A y)⁻¹ i j) := by
  have hdet_of : ∀ (B : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ),
      (∀ i j, Measurable (fun y ↦ B y i j)) → Measurable (fun y ↦ (B y).det) := fun B hB ↦ by
    simp only [Matrix.det_apply]
    exact Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun r _ ↦ hB (σ r) r).const_smul _
  intro i j
  have hinv_eq : (fun y ↦ (A y)⁻¹ i j) =
      (fun y ↦ (A y).det)⁻¹ *
        fun y ↦ ∑ σ : Equiv.Perm (Fin (2 * n + 1)), Equiv.Perm.sign σ •
          ∏ r : Fin (2 * n + 1), (A y).updateRow j (Pi.single i 1) (σ r) r := by
    ext y
    simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply, Matrix.det_apply]
  rw [hinv_eq]
  refine (hdet_of A hA).inv.mul (Finset.measurable_sum _ fun σ _ ↦ ?_)
  refine (Finset.measurable_prod _ fun r _ ↦ ?_).const_smul _
  by_cases hr : σ r = j
  · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
    exact hA (σ r) r

lemma measurable_matrixBoundG_inv_comp {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) (e : ℝ) :
    Measurable (fun y ↦ matrixBoundG (A y)⁻¹ e) := by
  have hinvA := measurable_matrix_inv_entries hA
  have hinv2 := measurable_matrix_inv_entries hinvA
  simp_rw [matrixBoundG_def]
  split_ifs
  · exact (measurable_matrixKoranyiNorm_comp hinvA).pow_const e
  · exact (measurable_matrixKoranyiNorm_comp hinv2).pow_const (-e)

lemma measurable_thetaT2 {n : ℕ} {Φ : HeisenbergGroupN n → ℝ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (q q₁ β : ℝ) (hΦ : Measurable Φ) (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    Measurable (thetaT2 Φ A q q₁ β) := by
  have hnA_meas : Measurable (fun y ↦ matrixKoranyiNorm (A y)) :=
    measurable_matrixKoranyiNorm_comp hA
  have hdet_meas : Measurable (fun y ↦ |(A y)⁻¹.det|) :=
    measurable_abs_det_inv_comp hA
  change Measurable fun y ↦ thetaT2 Φ A q q₁ β y
  simp_rw [thetaT2_def]
  have hlog_meas : Measurable (fun y ↦ if matrixKoranyiNorm (A y) < 1 then
      Real.log (2 / matrixKoranyiNorm (A y)) else Real.log (2 * matrixKoranyiNorm (A y))) := by
    refine Measurable.ite (measurableSet_lt hnA_meas (measurable_const (a := (1 : ℝ)))) ?_ ?_
    · exact ((measurable_const (a := (2 : ℝ))).div hnA_meas).log
    · exact ((measurable_const (a := (2 : ℝ))).mul hnA_meas).log
  exact ((((hΦ.norm.div ((measurable_koranyiNorm n).pow_const _)).mul
    (hdet_meas.pow_const _)).mul hlog_meas).mul (measurable_matrixBoundG_inv_comp hA (β / q₁))).mul
    ((measurable_const (a := (1 : ℝ))).add (((hdet_meas.pow_const _).mul
      (measurable_matrixBoundG_inv_comp hA (β / q))).mul (hnA_meas.pow_const _)))

/-- Lower dyadic annulus index $l = \lfloor \log_2 \|M^{-1}\|^{-1} \rfloor$ in Eq. (3.20). -/
def matLowerIdx {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) : ℤ :=
  Int.floor (Real.logb 2 (matrixKoranyiNorm M⁻¹)⁻¹)

/-- Dyadic annulus span $m = (\lfloor \log_2 \|M\| \rfloor - l)_+$ in Eq. (3.20). -/
def matNumAnnuli {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) : ℕ :=
  (Int.floor (Real.logb 2 (matrixKoranyiNorm M)) - matLowerIdx M).toNat

/-- Upper dyadic annulus index $l + m + 1$ in Eq. (3.20). -/
def matUpperIdx {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) : ℤ :=
  matLowerIdx M + (matNumAnnuli M : ℤ) + 1

/-- Definitional unfolding of `matUpperIdx`. -/
theorem matUpperIdx_def {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    matUpperIdx M = matLowerIdx M + (matNumAnnuli M : ℤ) + 1 := rfl

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable fun x ↦ by
    have heq : (Int.floor : ℝ → ℤ) ⁻¹' {Int.floor x} =
        Set.Ico (Int.floor x : ℝ) ((Int.floor x : ℝ) + 1) := by
      ext y
      exact Int.floor_eq_iff
    rw [heq]
    exact measurableSet_Ico

lemma measurable_matIdx_bounds {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    Measurable (fun y : HeisenbergGroupN n ↦ matLowerIdx (A y)) ∧
      Measurable (fun y : HeisenbergGroupN n ↦ matUpperIdx (A y)) := by
  have hinvA := measurable_matrix_inv_entries hA
  have hnA_meas : Measurable (fun y ↦ matrixKoranyiNorm (A y)) :=
    measurable_matrixKoranyiNorm_comp hA
  have hl_meas : Measurable (fun y : HeisenbergGroupN n ↦ matLowerIdx (A y)) :=
    measurable_floor_real.comp
      (((measurable_matrixKoranyiNorm_comp hinvA).inv.log).div measurable_const)
  have hu_meas : Measurable (fun y : HeisenbergGroupN n ↦ matUpperIdx (A y)) := by
    have hm_meas : Measurable (fun y : HeisenbergGroupN n ↦ matNumAnnuli (A y)) :=
      measurable_from_top.comp
        ((measurable_floor_real.comp (hnA_meas.log.div measurable_const)).sub hl_meas)
    exact (hl_meas.add (measurable_from_top.comp hm_meas)).add measurable_const
  exact ⟨hl_meas, hu_meas⟩

private def sumIccOfInt (f_idx : ℤ → ℝ≥0∞) (p : ℤ × ℤ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Icc p.1 p.2, f_idx j

lemma measurable_sum_Icc_of_int {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) (f_idx : ℤ → ℝ≥0∞) :
    Measurable (fun y : HeisenbergGroupN n ↦
      ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)), f_idx j) := by
  obtain ⟨hl_meas, hu_meas⟩ := measurable_matIdx_bounds hA
  have hg : Measurable (sumIccOfInt f_idx) :=
    fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  exact hg.comp (hl_meas.prodMk hu_meas)

lemma inv_matrixKoranyiNorm_le_matrixKoranyiNorm {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (hM_fin : HasFiniteMatrixKoranyiNorm M) (hMinv_fin : HasFiniteMatrixKoranyiNorm M⁻¹) :
    (matrixKoranyiNorm M⁻¹)⁻¹ ≤ matrixKoranyiNorm M := by
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  have hMinv_pos : 0 < matrixKoranyiNorm M⁻¹ :=
    matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : HeisenbergGroupN n)
  have hz₀_pos : 0 < koranyiNorm z₀ := by
    rw [← HeisenbergGroupN.dist_one_right]
    exact dist_pos.mpr hz₀
  let z₁ : HeisenbergGroupN n := dilation (koranyiNorm z₀)⁻¹ z₀
  have hz₁_norm : koranyiNorm z₁ = 1 := by
    dsimp [z₁]
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hz₀_pos), inv_mul_cancel₀ hz₀_pos.ne']
  calc (matrixKoranyiNorm M⁻¹)⁻¹
    _ = (matrixKoranyiNorm M⁻¹)⁻¹ * koranyiNorm z₁ := by rw [hz₁_norm, mul_one]
    _ ≤ koranyiNorm (matrixAct M z₁) :=
        inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct hM hMinv_fin hMinv_pos z₁
    _ ≤ matrixKoranyiNorm M * koranyiNorm z₁ := koranyiNorm_matrixAct_le hM_fin z₁
    _ = matrixKoranyiNorm M := by rw [hz₁_norm, mul_one]

lemma matIndices_bounds {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (hM_fin : HasFiniteMatrixKoranyiNorm M) (hMinv_fin : HasFiniteMatrixKoranyiNorm M⁻¹) :
    (2 : ℝ) ^ matLowerIdx M ≤ (matrixKoranyiNorm M⁻¹)⁻¹ ∧
    (matrixKoranyiNorm M⁻¹)⁻¹ < (2 : ℝ) ^ (matLowerIdx M + 1) ∧
    (2 : ℝ) ^ (matLowerIdx M + (matNumAnnuli M : ℤ)) ≤ matrixKoranyiNorm M ∧
    matrixKoranyiNorm M < (2 : ℝ) ^ matUpperIdx M := by
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  have hM_pos : 0 < matrixKoranyiNorm M := matrixKoranyiNorm_pos_of_det_ne_zero hM hM_fin
  have hMinv_pos : 0 < matrixKoranyiNorm M⁻¹ :=
    matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
  have hinv_le := inv_matrixKoranyiNorm_le_matrixKoranyiNorm hM hM_fin hMinv_fin
  have hlog_le : Real.logb 2 (matrixKoranyiNorm M⁻¹)⁻¹ ≤ Real.logb 2 (matrixKoranyiNorm M) :=
    (Real.logb_le_logb one_lt_two (inv_pos.mpr hMinv_pos) hM_pos).mpr hinv_le
  have hidx_sum : matLowerIdx M + (matNumAnnuli M : ℤ) =
      Int.floor (Real.logb 2 (matrixKoranyiNorm M)) := by
    dsimp [matNumAnnuli, matLowerIdx]
    have hnn : 0 ≤ Int.floor (Real.logb 2 (matrixKoranyiNorm M)) -
        Int.floor (Real.logb 2 (matrixKoranyiNorm M⁻¹)⁻¹) :=
      sub_nonneg.mpr (Int.floor_mono hlog_le)
    rw [Int.toNat_of_nonneg hnn]
    ring
  have hlog1 : (2 : ℝ) ^ Real.logb 2 (matrixKoranyiNorm M⁻¹)⁻¹ = (matrixKoranyiNorm M⁻¹)⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hMinv_pos)
  have hlog2 : (2 : ℝ) ^ Real.logb 2 (matrixKoranyiNorm M) = matrixKoranyiNorm M :=
    Real.rpow_logb (by norm_num) (by norm_num) hM_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlog1, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
  · rw [← hlog1, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
  · rw [hidx_sum]
    conv_rhs => rw [← hlog2]
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
  · dsimp [matUpperIdx]
    rw [hidx_sum]
    conv_lhs => rw [← hlog2]
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)

private lemma matrixAct_dyadicAnnulus_subset {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (hM_fin : HasFiniteMatrixKoranyiNorm M) (hMinv_fin : HasFiniteMatrixKoranyiNorm M⁻¹)
    (k : ℤ) :
    matrixAct M '' dyadicAnnulus n k ⊆
      ⋃ j ∈ Finset.Icc (matLowerIdx M) (matUpperIdx M), dyadicAnnulus n (k + j) := by
  obtain ⟨hl_le, _, _, hu_gt⟩ := matIndices_bounds hM hM_fin hMinv_fin
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  have hMinv_pos : 0 < matrixKoranyiNorm M⁻¹ :=
    matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
  rintro z ⟨x, hx, rfl⟩
  rw [mem_dyadicAnnulus_iff] at hx
  have hnorm_lo : (2 : ℝ) ^ (matLowerIdx M + k - 1) ≤ koranyiNorm (matrixAct M x) := by
    calc (2 : ℝ) ^ (matLowerIdx M + k - 1)
      _ = (2 : ℝ) ^ matLowerIdx M * (2 : ℝ) ^ (k - 1) := by
          rw [← zpow_add₀ two_ne_zero]
          congr 1
          ring
      _ ≤ (matrixKoranyiNorm M⁻¹)⁻¹ * koranyiNorm x :=
          mul_le_mul hl_le hx.1 (zpow_nonneg zero_le_two _)
            (inv_nonneg.mpr (matrixKoranyiNorm_nonneg _))
      _ ≤ koranyiNorm (matrixAct M x) :=
          inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct hM hMinv_fin hMinv_pos x
  have hnorm_hi : koranyiNorm (matrixAct M x) < (2 : ℝ) ^ (k + matUpperIdx M) := by
    calc koranyiNorm (matrixAct M x)
      _ ≤ matrixKoranyiNorm M * koranyiNorm x := koranyiNorm_matrixAct_le hM_fin x
      _ ≤ (2 : ℝ) ^ matUpperIdx M * koranyiNorm x :=
          mul_le_mul_of_nonneg_right hu_gt.le (koranyiNorm_nonneg x)
      _ < (2 : ℝ) ^ matUpperIdx M * (2 : ℝ) ^ k :=
          mul_lt_mul_of_pos_left hx.2 (zpow_pos zero_lt_two _)
      _ = (2 : ℝ) ^ (k + matUpperIdx M) := by
          rw [← zpow_add₀ two_ne_zero]
          congr 1
          ring
  have hnorm_pos : 0 < koranyiNorm (matrixAct M x) :=
    lt_of_lt_of_le (zpow_pos zero_lt_two _) hnorm_lo
  let d : ℤ := Int.floor (Real.logb 2 (koranyiNorm (matrixAct M x)))
  have hlog : (2 : ℝ) ^ Real.logb 2 (koranyiNorm (matrixAct M x)) =
      koranyiNorm (matrixAct M x) :=
    Real.rpow_logb (by norm_num) (by norm_num) hnorm_pos
  have hd_le : (2 : ℝ) ^ d ≤ koranyiNorm (matrixAct M x) := by
    rw [← hlog, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
  have hd_lt : koranyiNorm (matrixAct M x) < (2 : ℝ) ^ (d + 1) := by
    rw [← hlog, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
  have hd_lo : matLowerIdx M + k - 1 ≤ d := by
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (matLowerIdx M + k - 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith
  have hd_hi : d < k + matUpperIdx M := by
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ (k + matUpperIdx M) ≤ (2 : ℝ) ^ d :=
      zpow_le_zpow_right₀ one_le_two hge
    linarith
  rw [Set.mem_iUnion]
  refine ⟨d + 1 - k, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [mem_dyadicAnnulus_iff]
  have hidx : k + (d + 1 - k) = d + 1 := by ring
  rw [hidx, add_sub_cancel_right]
  exact ⟨hd_le, hd_lt⟩

private lemma weightedLpENNReal_mul_le_holder {n : ℕ} {q q₁ q₂ β : ℝ}
    (hq : 1 < q) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hq_sum : 1 / q₂ = 1 / q + 1 / q₁)
    (S : Set (HeisenbergGroupN n)) (u₁ u₂ : HeisenbergGroupN n → ℝ)
    (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) :
    weightedLpENNReal q₂ (powWeight β) S (fun x ↦ u₁ x * u₂ x) ≤
      weightedLpENNReal q (powWeight β) S u₁ * weightedLpENNReal q₁ (powWeight β) S u₂ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂
  have hv_meas : Measurable (powWeight (n := n) β) := measurable_powWeight n β
  have hconj : (q / q₂).HolderConjugate (q₁ / q₂) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq₂_pos).mpr ?_, ?_⟩
    · have : 1 / q₂ > 1 / q := by
        rw [hq_sum]
        linarith [one_div_pos.mpr hq₁_pos]
      exact (one_div_lt_one_div hq_pos hq₂_pos).mp this
    · field_simp [hq_pos.ne', hq₁_pos.ne', hq₂_pos.ne']
      have hmul := congrArg (fun t ↦ t * (q * q₁ * q₂)) hq_sum
      field_simp [hq_pos.ne', hq₁_pos.ne', hq₂_pos.ne'] at hmul
      linarith
  rw [weightedLpENNReal_def, weightedLpENNReal_def, weightedLpENNReal_def]
  let νS : Measure (HeisenbergGroupN n) := (volume.restrict S).withDensity (powWeight β)
  have hrew_νS_p : ∀ (h : HeisenbergGroupN n → ℝ) (hh : Measurable h) (p : ℝ),
      ∫⁻ x in S, ENNReal.ofReal |h x| ^ p * powWeight β x =
        ∫⁻ x, ENNReal.ofReal |h x| ^ p ∂νS := fun h hh p ↦ by
    dsimp [νS]
    have hm_hp : Measurable (fun x ↦ ENNReal.ofReal |h x| ^ p) :=
      (Measurable.ennreal_ofReal (by simpa [Real.norm_eq_abs] using hh.norm)).pow_const p
    rw [lintegral_withDensity_eq_lintegral_mul _ hv_meas hm_hp]
    exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq νS hconj
    ((Measurable.ennreal_ofReal hu₁.norm).pow_const q₂).aemeasurable
    ((Measurable.ennreal_ofReal hu₂.norm).pow_const q₂).aemeasurable
  simp only [Real.norm_eq_abs] at hhold
  have hpow_q : ∀ x, (ENNReal.ofReal |u₁ x| ^ q₂) ^ (q / q₂) =
      ENNReal.ofReal |u₁ x| ^ q := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₂_pos.ne']
  have hpow_q1 : ∀ x, (ENNReal.ofReal |u₂ x| ^ q₂) ^ (q₁ / q₂) =
      ENNReal.ofReal |u₂ x| ^ q₁ := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₂_pos.ne']
  simp_rw [hpow_q, hpow_q1] at hhold
  rw [hrew_νS_p (fun x ↦ u₁ x * u₂ x) (hu₁.mul hu₂) q₂,
    hrew_νS_p u₁ hu₁ q, hrew_νS_p u₂ hu₂ q₁]
  have hprod_eq : ∀ x, ENNReal.ofReal |u₁ x * u₂ x| ^ q₂ =
      ENNReal.ofReal |u₁ x| ^ q₂ * ENNReal.ofReal |u₂ x| ^ q₂ := fun x ↦ by
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le]
  simp_rw [hprod_eq]
  calc (∫⁻ x, ENNReal.ofReal |u₁ x| ^ q₂ * ENNReal.ofReal |u₂ x| ^ q₂ ∂νS) ^ (1 / q₂)
    _ ≤ ((∫⁻ x, ENNReal.ofReal |u₁ x| ^ q ∂νS) ^ (1 / (q / q₂)) *
          (∫⁻ x, ENNReal.ofReal |u₂ x| ^ q₁ ∂νS) ^ (1 / (q₁ / q₂))) ^ (1 / q₂) :=
        ENNReal.rpow_le_rpow hhold (by positivity)
    _ = (∫⁻ x, ENNReal.ofReal |u₁ x| ^ q ∂νS) ^ (1 / q) *
          (∫⁻ x, ENNReal.ofReal |u₂ x| ^ q₁ ∂νS) ^ (1 / q₁) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have he1 : 1 / (q / q₂) * (1 / q₂) = 1 / q := by
          field_simp [hq_pos.ne', hq₂_pos.ne']
        have he2 : 1 / (q₁ / q₂) * (1 / q₂) = 1 / q₁ := by
          field_simp [hq₁_pos.ne', hq₂_pos.ne']
        rw [he1, he2]

private lemma weightedLpENNReal_cbmo_ball_le {n : ℕ} {q β R : ℝ}
    (hq : 1 < q) (hβ_Q : -homDim n < β) (hR : 0 < R) (b : HeisenbergGroupN n → ℝ) :
    weightedLpENNReal q (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R)
      (fun x ↦ b x - ballAverage b R) ≤
    weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R) ^ (1 / q) *
      weightedCBMOENNReal q (powWeight β) b := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hvR_pos := weightedSetMeasure_powWeight_ball_pos hβ_Q hR
  have hvR_top : weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R) < ⊤ := by
    change weightedSetMeasure (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) _ < ⊤
    rw [weightedSetMeasure_powerWeight_ball hβ_Q hR]
    exact ENNReal.ofReal_lt_top
  rw [weightedLpENNReal_def]
  have hsup : ((weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R))⁻¹ *
        ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R, ENNReal.ofReal |b x - ballAverage b R| ^ q *
          powWeight β x) ^ (1 / q) ≤
      weightedCBMOENNReal q (powWeight β) b := by
    rw [weightedCBMOENNReal_def]
    exact le_iSup_of_le R (le_iSup_of_le hR le_rfl)
  calc (∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R, ENNReal.ofReal |b x - ballAverage b R| ^ q *
        powWeight β x) ^ (1 / q)
    _ = weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R) ^ (1 / q) *
          ((weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R))⁻¹ *
            ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R,
              ENNReal.ofReal |b x - ballAverage b R| ^ q * powWeight β x) ^ (1 / q) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
          ENNReal.mul_inv_cancel hvR_pos.ne' hvR_top.ne, one_mul]
    _ ≤ weightedSetMeasure (powWeight β) (Metric.ball (1 : HeisenbergGroupN n) R) ^ (1 / q) *
          weightedCBMOENNReal q (powWeight β) b :=
        mul_le_mul_right hsup _

private lemma lintegral_rpow_add3_le' {α : Type*} [MeasurableSpace α] (μ : Measure α) {s : ℝ}
    (hs : 1 ≤ s) {a b c : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, (a x + b x + c x) ^ s ∂μ) ^ (1 / s) ≤
      ENNReal.ofReal 3 *
        ((∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
          (∫⁻ x, c x ^ s ∂μ) ^ (1 / s)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hs1 : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by positivity)
  have hpt : ∀ x, (a x + b x + c x) ^ s ≤
      ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) := by
    intro x
    let m : ℝ≥0∞ := max (max (a x) (b x)) (c x)
    have ha_m : a x ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb_m : b x ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc_m : c x ≤ m := le_max_right _ _
    have hsum : a x + b x + c x ≤ ENNReal.ofReal 3 * m := by
      have h3 : ENNReal.ofReal 3 = (1 : ℝ≥0∞) + 1 + 1 := by norm_num
      rw [h3, add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add ha_m hb_m) hc_m
    have hm_pow : m ^ s ≤ a x ^ s + b x ^ s + c x ^ s := by
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ t ^ s) := fun _ _ h ↦ ENNReal.rpow_le_rpow h hs_pos.le
      dsimp [m]
      rw [hmono.map_max, hmono.map_max]
      exact max_le
        (max_le (le_add_right (le_add_right le_rfl)) (le_add_right (le_add_left le_rfl)))
        (le_add_left le_rfl)
    calc (a x + b x + c x) ^ s
      _ ≤ (ENNReal.ofReal 3 * m) ^ s := ENNReal.rpow_le_rpow hsum hs_pos.le
      _ = ENNReal.ofReal 3 ^ s * m ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
      _ ≤ ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) := mul_le_mul_right hm_pow _
  calc (∫⁻ x, (a x + b x + c x) ^ s ∂μ) ^ (1 / s)
    _ ≤ (∫⁻ x, ENNReal.ofReal 3 ^ s * (a x ^ s + b x ^ s + c x ^ s) ∂μ) ^ (1 / s) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = (ENNReal.ofReal 3 ^ s *
          ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ))) ^ (1 / s) := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hs_pos.le ENNReal.ofReal_ne_top)]
        congr 2
        have hadd1 : (∫⁻ x, a x ^ s + b x ^ s + c x ^ s ∂μ) =
            (∫⁻ x, a x ^ s + b x ^ s ∂μ) + ∫⁻ x, c x ^ s ∂μ :=
          lintegral_add_left' ((ha.pow_const s).add (hb.pow_const s)) _
        rw [hadd1, lintegral_add_left' (ha.pow_const s) _]
    _ = ENNReal.ofReal 3 *
          ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal 3 *
          ((∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
            (∫⁻ x, c x ^ s ∂μ) ^ (1 / s)) := by
        have hsub : ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s) ≤
            (∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
              (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) := by
          calc ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ) + (∫⁻ x, c x ^ s ∂μ)) ^ (1 / s)
            _ ≤ ((∫⁻ x, a x ^ s ∂μ) + (∫⁻ x, b x ^ s ∂μ)) ^ (1 / s) +
                  (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) :=
                ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hs1
            _ ≤ (∫⁻ x, a x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, b x ^ s ∂μ) ^ (1 / s) +
                  (∫⁻ x, c x ^ s ∂μ) ^ (1 / s) :=
                add_le_add_left (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hs1) _
        exact mul_le_mul_right hsub _

lemma inner_commutator_bound_powerWeight {n : ℕ} {q q₁ q₂ β : ℝ}
    (hq : 1 < q) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hq_sum : 1 / q₂ = 1 / q + 1 / q₁)
    (hβ_low : -(n : ℝ) < β) :
    ∃ C_in2 : ℝ, 0 < C_in2 ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ},
        Measurable Φ →
        (∀ i j, Measurable (fun y ↦ A y i j)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)⁻¹) →
        Measurable b →
        (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
        Measurable f →
        ∀ k : ℤ,
          weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
              (matrixHausdorffCommutator Φ A b f) ≤
            ENNReal.ofReal C_in2 *
              weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              ∫⁻ y : HeisenbergGroupN n,
                ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
                  ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
                    weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂
  have hQ_pos : 0 < homDim n := homDim_pos n
  have hβ_Q : -homDim n < β := by
    have hnQ : (n : ℝ) ≤ homDim n := by
      rw [homDim_eq]
      linarith
    linarith
  have hQβ_pos : 0 < homDim n + β := by linarith
  have hv_meas : Measurable (powWeight (n := n) β) := measurable_powWeight n β
  have hconj : (q / q₂).HolderConjugate (q₁ / q₂) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq₂_pos).mpr ?_, ?_⟩
    · have hlt : 1 / q₂ > 1 / q := by
        rw [hq_sum]
        linarith [one_div_pos.mpr hq₁_pos]
      exact (one_div_lt_one_div hq_pos hq₂_pos).mp hlt
    · field_simp [hq_pos.ne', hq₁_pos.ne', hq₂_pos.ne']
      have hmul := congrArg (fun t ↦ t * (q * q₁ * q₂)) hq_sum
      field_simp [hq_pos.ne', hq₁_pos.ne', hq₂_pos.ne'] at hmul
      linarith
  obtain ⟨C_cbmo1, hC_cbmo1, hcbmo_lt⟩ := cbmo_powerWeight_ballAverage_sub_of_lt_one hq hβ_Q
  obtain ⟨C_cbmo2, hC_cbmo2, hcbmo_ge⟩ := cbmo_powerWeight_ballAverage_sub_of_ge_one hq hβ_Q
  let C_cbmo : ℝ := max C_cbmo1 C_cbmo2
  have hC_cbmo : 0 < C_cbmo := lt_max_of_lt_left hC_cbmo1
  let C_in2 : ℝ := 3 * (Real.log 2)⁻¹ * (1 + C_cbmo)
  have hC_in2 : 0 < C_in2 := by
    dsimp [C_in2]
    positivity
  refine ⟨C_in2, hC_in2, ?_⟩
  intro Φ A b f hΦ hA hA_det hA_fin hAinv_fin hb hb_loc hf k
  let E_k : Set (HeisenbergGroupN n) := dyadicAnnulus n k
  let B_k : Set (HeisenbergGroupN n) := dyadicBall n k
  have hvBk_eq : weightedSetMeasure (powWeight β) B_k =
      ENNReal.ofReal ((homDim n * (unitKoranyiBallVol n).toReal / (homDim n + β)) *
        ((2 : ℝ) ^ k) ^ (homDim n + β)) :=
    weightedSetMeasure_powerWeight_dyadicBall hβ_Q k
  have hvBk_top : weightedSetMeasure (powWeight β) B_k < ⊤ := by
    rw [hvBk_eq]
    exact ENNReal.ofReal_lt_top
  -- Minkowski inequality on `E_k` with measure `(volume.withDensity (powWeight β)).restrict E_k`
  let μ_k : Measure (HeisenbergGroupN n) := (volume.withDensity (powWeight β)).restrict E_k
  have hfin_μk : IsFiniteMeasure μ_k := ⟨by
    dsimp [μ_k]
    rw [Measure.restrict_apply_univ, withDensity_apply _ (measurableSet_dyadicAnnulus n k)]
    exact (lintegral_mono_set (dyadicAnnulus_subset_dyadicBall n k)).trans_lt
      (by simpa [weightedSetMeasure_def] using hvBk_top)⟩
  let K_ker : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal |Φ y / koranyiNorm y ^ homDim n *
      (b x - b (matrixAct (A y) x)) * f (matrixAct (A y) x)|
  have hK_meas : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦ K_ker p.1 p.2) := by
    have hact : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦
        matrixAct (A p.2) p.1) := by
      simp_rw [matrixAct_def]
      refine HeisenbergGroupN.coords.symm.measurable.comp ?_
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
      · exact (hA i j).comp measurable_snd
      · exact ((continuous_apply j).comp HeisenbergGroupN.coords.continuous).measurable.comp
          measurable_fst
    have hnorm_y : Measurable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦ koranyiNorm p.2) :=
      (measurable_koranyiNorm n).comp measurable_snd
    refine Measurable.ennreal_ofReal ?_
    have hm0 := ((((hΦ.comp measurable_snd).div (hnorm_y.pow_const (homDim n))).mul
      ((hb.comp measurable_fst).sub (hb.comp hact))).mul (hf.comp hact)).norm
    simpa only [Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.div_apply] using hm0
  have hmink : weightedLpENNReal q₂ (powWeight β) E_k (matrixHausdorffCommutator Φ A b f) ≤
      ∫⁻ y : HeisenbergGroupN n, weightedLpENNReal q₂ (powWeight β) E_k (fun x ↦
        (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct (A y) x)) *
          f (matrixAct (A y) x)) := by
    rw [weightedLpENNReal_def]
    have hpt_int : ∀ x, ENNReal.ofReal |matrixHausdorffCommutator Φ A b f x| ^ q₂ *
        powWeight β x ≤ (∫⁻ y, K_ker x y) ^ q₂ * powWeight β x := fun x ↦ by
      refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hq₂_pos.le) _
      rw [matrixHausdorffCommutator_def, ← Real.eNorm_eq_ofReal_abs]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun y ↦ Real.eNorm_eq_ofReal_abs _)
    have hrew_μk : ∀ (g : HeisenbergGroupN n → ℝ≥0∞) (hg : Measurable g),
        ∫⁻ x, g x ∂μ_k = ∫⁻ x in E_k, g x * powWeight β x := fun g hg ↦ by
      dsimp [μ_k]
      rw [restrict_withDensity (measurableSet_dyadicAnnulus n k),
        lintegral_withDensity_eq_lintegral_mul _ hv_meas hg]
      exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
    have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
      ⟨⟨⟨fun m : ℕ ↦ Metric.ball (1 : HeisenbergGroupN n) ((m : ℝ) + 1), fun _ ↦ trivial,
        fun _ ↦ volume_ball_lt_top 1 _, Set.iUnion_eq_univ_iff.mpr fun x ↦
          ⟨Nat.floor (koranyiNorm x), by simp [Nat.lt_floor_add_one]⟩⟩⟩⟩
    calc (∫⁻ x in E_k, ENNReal.ofReal |matrixHausdorffCommutator Φ A b f x| ^ q₂ *
          powWeight β x) ^ (1 / q₂)
      _ ≤ (∫⁻ x in E_k, (∫⁻ y, K_ker x y) ^ q₂ * powWeight β x) ^ (1 / q₂) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt_int) (by positivity)
      _ = (∫⁻ x, (∫⁻ y, K_ker x y) ^ q₂ ∂μ_k) ^ (1 / q₂) := by
          rw [hrew_μk _ (hK_meas.lintegral_prod_right'.pow_const q₂)]
      _ ≤ ∫⁻ y, (∫⁻ x, K_ker x y ^ q₂ ∂μ_k) ^ (1 / q₂) :=
          lintegral_lintegral_rpow_le hq₂.le hK_meas
      _ = _ := by
          congr 1
          ext y
          rw [weightedLpENNReal_def,
            hrew_μk (fun x ↦ K_ker x y ^ q₂)
              ((hK_meas.comp (measurable_id.prodMk measurable_const)).pow_const q₂)]
  -- Pointwise bound for each `y : HeisenbergGroupN n` (`J₁ + J₂ + J₃`)
  have hpt_y : ∀ y : HeisenbergGroupN n,
      weightedLpENNReal q₂ (powWeight β) E_k (fun x ↦
        (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct (A y) x)) *
          f (matrixAct (A y) x)) ≤
      ENNReal.ofReal C_in2 *
        weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
        weightedCBMOENNReal q (powWeight β) b *
        (ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
          ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
            weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f) := by
    intro y
    by_cases hΦy : Φ y = 0
    · rw [weightedLpENNReal_def, hΦy]
      simp [hq₂_pos]
    · have hM_det : (A y).det ≠ 0 := hA_det y hΦy
      have hM_fin : HasFiniteMatrixKoranyiNorm (A y) := hA_fin y hΦy
      have hMinv_fin : HasFiniteMatrixKoranyiNorm (A y)⁻¹ := hAinv_fin y hΦy
      have hMinv_det : (A y)⁻¹.det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact inv_ne_zero hM_det
      have hnA_pos : 0 < matrixKoranyiNorm (A y) :=
        matrixKoranyiNorm_pos_of_det_ne_zero hM_det hM_fin
      let M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := A y
      let lam : ℝ := matrixKoranyiNorm M
      let R_k : ℝ := (2 : ℝ) ^ k
      have hRk_pos : 0 < R_k := zpow_pos zero_lt_two k
      let lamBk : Set (HeisenbergGroupN n) := Metric.ball (1 : HeisenbergGroupN n) (lam * R_k)
      have hlamRk_pos : 0 < lam * R_k := mul_pos hnA_pos hRk_pos
      have hvlamBk_eq : weightedSetMeasure (powWeight β) lamBk =
          ENNReal.ofReal (lam ^ (homDim n + β)) * weightedSetMeasure (powWeight β) B_k := by
        change weightedSetMeasure (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ β)) lamBk = _
        rw [weightedSetMeasure_powerWeight_ball hβ_Q hlamRk_pos, hvBk_eq,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hnA_pos.le _)]
        congr 1
        dsimp [R_k]
        rw [Real.mul_rpow hnA_pos.le hRk_pos.le]
        ring
      have hMEk_sub_lamBk : matrixAct M '' E_k ⊆ lamBk := by
        rintro z ⟨x, hx, rfl⟩
        rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right]
        rw [mem_dyadicAnnulus_iff] at hx
        exact (koranyiNorm_matrixAct_le hM_fin x).trans_lt
          (mul_lt_mul_of_pos_left hx.2 hnA_pos)
      -- Change of variables with weight `v(x)` using Proposition 2.8
      have hcov_v : ∀ (h : HeisenbergGroupN n → ℝ) (p : ℝ), 0 < p →
          ∫⁻ x in E_k, ENNReal.ofReal |h (matrixAct M x)| ^ p * powWeight β x ≤
            ENNReal.ofReal (|M⁻¹.det| * matrixBoundG M⁻¹ (β / p) ^ p) *
              ∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |h z| ^ p * powWeight β z := by
        intro h p hp_pos
        have hMinv_inv_eq : (M⁻¹)⁻¹ = M :=
          Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
        have hv_pt : ∀ z : HeisenbergGroupN n,
            powWeight β (matrixAct M⁻¹ z) ≤
              ENNReal.ofReal (matrixBoundG M⁻¹ (β / p) ^ p) * powWeight β z := fun z ↦ by
          have hMinv_inv_fin : HasFiniteMatrixKoranyiNorm (M⁻¹)⁻¹ := by
            rw [hMinv_inv_eq]
            exact hM_fin
          have hp11 := powerWeight_matrixAct_le hMinv_det hMinv_fin hMinv_inv_fin (β := β) z
          have hG_pow : matrixBoundG M⁻¹ (β / p) ^ p = matrixBoundG M⁻¹ β := by
            by_cases hβ0 : 0 < β
            · rw [matrixBoundG_of_pos M⁻¹ (div_pos hβ0 hp_pos),
                matrixBoundG_of_pos M⁻¹ hβ0, ← Real.rpow_mul (matrixKoranyiNorm_nonneg _),
                div_mul_cancel₀ _ hp_pos.ne']
            · push Not at hβ0
              rw [matrixBoundG_of_nonpos M⁻¹ (div_nonpos_of_nonpos_of_nonneg hβ0 hp_pos.le),
                matrixBoundG_of_nonpos M⁻¹ hβ0, ← Real.rpow_mul (matrixKoranyiNorm_nonneg _),
                neg_div', div_mul_cancel₀ _ hp_pos.ne']
          rw [← hG_pow] at hp11
          have hG_pow_nn : 0 ≤ matrixBoundG M⁻¹ (β / p) ^ p := by
            rw [hG_pow]
            exact matrixBoundG_nonneg M⁻¹ β
          dsimp [powWeight]
          rw [← ENNReal.ofReal_mul hG_pow_nn]
          exact ENNReal.ofReal_le_ofReal hp11
        have hemb_M : MeasurableEmbedding (matrixAct M) :=
          (Homeomorph.mk
            ⟨matrixAct M, matrixAct M⁻¹, matrixAct_inv_mul hM_det, matrixAct_mul_inv hM_det⟩
            (continuous_matrixAct M) (continuous_matrixAct M⁻¹)).measurableEmbedding
        have hMEk_meas : MeasurableSet (matrixAct M '' E_k) :=
          hemb_M.measurableSet_image.mpr (measurableSet_dyadicAnnulus n k)
        calc ∫⁻ x in E_k, ENNReal.ofReal |h (matrixAct M x)| ^ p * powWeight β x
          _ = ∫⁻ x in E_k, ENNReal.ofReal |h (matrixAct M x)| ^ p *
                powWeight β (matrixAct M⁻¹ (matrixAct M x)) :=
              lintegral_congr fun x ↦ by rw [matrixAct_inv_mul hM_det]
          _ = ENNReal.ofReal |M⁻¹.det| *
                ∫⁻ z in matrixAct M '' E_k,
                  ENNReal.ofReal |h z| ^ p * powWeight β (matrixAct M⁻¹ z) := by
              rw [← lintegral_indicator (measurableSet_dyadicAnnulus n k),
                ← lintegral_indicator hMEk_meas, ← lintegral_comp_matrixAct hM_det]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ E_k
              · have hMx : matrixAct M x ∈ matrixAct M '' E_k := ⟨x, hx, rfl⟩
                rw [Set.indicator_of_mem hx, Set.indicator_of_mem hMx]
              · have hMx : matrixAct M x ∉ matrixAct M '' E_k := by
                  rintro ⟨x', hx', hxx'⟩
                  apply hx
                  have : x' = x := by
                    calc x' = matrixAct M⁻¹ (matrixAct M x') := (matrixAct_inv_mul hM_det x').symm
                      _ = matrixAct M⁻¹ (matrixAct M x) := by rw [hxx']
                      _ = x := matrixAct_inv_mul hM_det x
                  rwa [← this]
                rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hMx]
          _ ≤ ENNReal.ofReal |M⁻¹.det| *
                ∫⁻ z in matrixAct M '' E_k,
                  ENNReal.ofReal (matrixBoundG M⁻¹ (β / p) ^ p) *
                    (ENNReal.ofReal |h z| ^ p * powWeight β z) :=
              mul_le_mul_right (lintegral_mono fun z ↦
                (mul_le_mul_right (hv_pt z) _).trans_eq (by ring)) _
          _ = ENNReal.ofReal (|M⁻¹.det| * matrixBoundG M⁻¹ (β / p) ^ p) *
                ∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |h z| ^ p * powWeight β z := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                ← ENNReal.ofReal_mul (abs_nonneg _)]
      -- Annulus cover bound (Eq. (3.20))
      have hf_ann_sum : weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f ≤
          ∑ j ∈ Finset.Icc (matLowerIdx M) (matUpperIdx M),
            weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f := by
        rw [weightedLpENNReal_def]
        have hbiUnion : ∀ (S : Finset ℤ),
            (∫⁻ z in ⋃ j ∈ S, dyadicAnnulus n (k + j),
              ENNReal.ofReal |f z| ^ q₁ * powWeight β z) ≤
              ∑ j ∈ S, ∫⁻ z in dyadicAnnulus n (k + j),
                ENNReal.ofReal |f z| ^ q₁ * powWeight β z := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert j S hj ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
            exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
        have hset_le : ∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |f z| ^ q₁ * powWeight β z ≤
            ∑ j ∈ Finset.Icc (matLowerIdx M) (matUpperIdx M),
              ∫⁻ z in dyadicAnnulus n (k + j), ENNReal.ofReal |f z| ^ q₁ * powWeight β z :=
          (lintegral_mono_set (matrixAct_dyadicAnnulus_subset hM_det hM_fin hMinv_fin k)).trans
            (hbiUnion _)
        have hfin_rpow : ∀ (S : Finset ℤ) (a : ℤ → ℝ≥0∞),
            (∑ j ∈ S, a j) ^ (1 / q₁) ≤ ∑ j ∈ S, a j ^ (1 / q₁) := by
          intro S a
          induction S using Finset.induction_on with
          | empty => simp [hq₁_pos]
          | insert j S hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj]
            exact (ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
              (div_le_one_of_le₀ hq₁.le (by positivity))).trans (add_le_add_right ih _)
        calc (∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |f z| ^ q₁ * powWeight β z) ^ (1 / q₁)
          _ ≤ (∑ j ∈ Finset.Icc (matLowerIdx M) (matUpperIdx M),
                ∫⁻ z in dyadicAnnulus n (k + j),
                  ENNReal.ofReal |f z| ^ q₁ * powWeight β z) ^ (1 / q₁) :=
              ENNReal.rpow_le_rpow hset_le (by positivity)
          _ ≤ ∑ j ∈ Finset.Icc (matLowerIdx M) (matUpperIdx M),
                (∫⁻ z in dyadicAnnulus n (k + j),
                  ENNReal.ofReal |f z| ^ q₁ * powWeight β z) ^ (1 / q₁) := hfin_rpow _ _
          _ = _ := by simp only [weightedLpENNReal_def]
      -- Split `b x - b (M x)` into `J₁ + J₂ + J₃`
      let cy : ℝ := |Φ y / koranyiNorm y ^ homDim n|
      let g₁ : HeisenbergGroupN n → ℝ := fun x ↦
        (b x - ballAverage b R_k) * f (matrixAct M x)
      let g₂ : HeisenbergGroupN n → ℝ := fun x ↦
        (b (matrixAct M x) - ballAverage b (lam * R_k)) * f (matrixAct M x)
      let g₃ : HeisenbergGroupN n → ℝ := fun x ↦
        (ballAverage b R_k - ballAverage b (lam * R_k)) * f (matrixAct M x)
      have hg₁_meas : Measurable g₁ :=
        (hb.sub measurable_const).mul (hf.comp (continuous_matrixAct M).measurable)
      have hg₂_meas : Measurable g₂ :=
        ((hb.comp (continuous_matrixAct M).measurable).sub measurable_const).mul
          (hf.comp (continuous_matrixAct M).measurable)
      have hsplit3 : weightedLpENNReal q₂ (powWeight β) E_k (fun x ↦
          (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) * f (matrixAct M x)) ≤
          ENNReal.ofReal 3 * ENNReal.ofReal cy *
            (weightedLpENNReal q₂ (powWeight β) E_k g₁ +
             weightedLpENNReal q₂ (powWeight β) E_k g₂ +
             weightedLpENNReal q₂ (powWeight β) E_k g₃) := by
        rw [weightedLpENNReal_def]
        have habs : ∀ x, |(Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) *
            f (matrixAct M x)| ≤ cy * (|g₁ x| + |g₂ x| + |g₃ x|) := by
          intro x
          have htri : |b x - b (matrixAct M x)| ≤
              |b x - ballAverage b R_k| + |b (matrixAct M x) - ballAverage b (lam * R_k)| +
                |ballAverage b R_k - ballAverage b (lam * R_k)| := by
            have h1 := abs_sub_le (b x) (ballAverage b R_k) (b (matrixAct M x))
            have h2 := abs_sub_le (b (matrixAct M x)) (ballAverage b (lam * R_k))
              (ballAverage b R_k)
            rw [abs_sub_comm (ballAverage b R_k) (b (matrixAct M x))] at h1
            rw [abs_sub_comm (ballAverage b (lam * R_k)) (ballAverage b R_k)] at h2
            linarith
          calc |(Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct M x)) * f (matrixAct M x)|
            _ = cy * (|b x - b (matrixAct M x)| * |f (matrixAct M x)|) := by
                rw [abs_mul, abs_mul, mul_assoc]
            _ ≤ cy * ((|b x - ballAverage b R_k| +
                  |b (matrixAct M x) - ballAverage b (lam * R_k)| +
                  |ballAverage b R_k - ballAverage b (lam * R_k)|) * |f (matrixAct M x)|) := by
                gcongr
            _ = cy * (|g₁ x| + |g₂ x| + |g₃ x|) := by
                dsimp [g₁, g₂, g₃]
                simp only [abs_mul]
                ring
        have hrew_gi : ∀ (h : HeisenbergGroupN n → ℝ),
            (∫⁻ x in E_k, (ENNReal.ofReal |h x| * powWeight β x ^ (1 / q₂)) ^ q₂) ^ (1 / q₂) =
              weightedLpENNReal q₂ (powWeight β) E_k h := fun h ↦ by
          rw [weightedLpENNReal_def]
          congr 1
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq₂_pos.ne', ENNReal.rpow_one]
        calc (∫⁻ x in E_k, ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
              (b x - b (matrixAct M x)) * f (matrixAct M x)| ^ q₂ * powWeight β x) ^ (1 / q₂)
          _ ≤ (∫⁻ x in E_k, ENNReal.ofReal cy ^ q₂ *
                ((ENNReal.ofReal |g₁ x| * powWeight β x ^ (1 / q₂)) +
                 (ENNReal.ofReal |g₂ x| * powWeight β x ^ (1 / q₂)) +
                 (ENNReal.ofReal |g₃ x| * powWeight β x ^ (1 / q₂))) ^ q₂) ^ (1 / q₂) := by
              refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
              calc ENNReal.ofReal |(Φ y / koranyiNorm y ^ homDim n) *
                    (b x - b (matrixAct M x)) * f (matrixAct M x)| ^ q₂ * powWeight β x
                _ ≤ (ENNReal.ofReal cy * (ENNReal.ofReal |g₁ x| + ENNReal.ofReal |g₂ x| +
                      ENNReal.ofReal |g₃ x|)) ^ q₂ * powWeight β x := by
                    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hq₂_pos.le) _
                    refine (ENNReal.ofReal_le_ofReal (habs x)).trans_eq ?_
                    rw [ENNReal.ofReal_mul (abs_nonneg _),
                      ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
                      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
                _ = ENNReal.ofReal cy ^ q₂ *
                      ((ENNReal.ofReal |g₁ x| * powWeight β x ^ (1 / q₂)) +
                       (ENNReal.ofReal |g₂ x| * powWeight β x ^ (1 / q₂)) +
                       (ENNReal.ofReal |g₃ x| * powWeight β x ^ (1 / q₂))) ^ q₂ := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, ← add_mul, ← add_mul,
                      ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le, ← ENNReal.rpow_mul,
                      one_div_mul_cancel hq₂_pos.ne', ENNReal.rpow_one]
                    ring
          _ = ENNReal.ofReal cy *
                (∫⁻ x in E_k, ((ENNReal.ofReal |g₁ x| * powWeight β x ^ (1 / q₂)) +
                  (ENNReal.ofReal |g₂ x| * powWeight β x ^ (1 / q₂)) +
                  (ENNReal.ofReal |g₃ x| * powWeight β x ^ (1 / q₂))) ^ q₂) ^ (1 / q₂) := by
              rw [lintegral_const_mul' _ _
                    (ENNReal.rpow_ne_top_of_nonneg hq₂_pos.le ENNReal.ofReal_ne_top),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hq₂_pos.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal cy * (ENNReal.ofReal 3 *
                (weightedLpENNReal q₂ (powWeight β) E_k g₁ +
                 weightedLpENNReal q₂ (powWeight β) E_k g₂ +
                 weightedLpENNReal q₂ (powWeight β) E_k g₃)) := by
              refine mul_le_mul_right ?_ _
              refine (lintegral_rpow_add3_le' (volume.restrict E_k) hq₂.le
                ((Measurable.ennreal_ofReal hg₁_meas.norm).mul
                  (hv_meas.pow_const _)).aemeasurable
                ((Measurable.ennreal_ofReal hg₂_meas.norm).mul
                  (hv_meas.pow_const _)).aemeasurable).trans_eq ?_
              simp only [Real.norm_eq_abs, Pi.mul_apply, hrew_gi]
          _ = ENNReal.ofReal 3 * ENNReal.ofReal cy *
                (weightedLpENNReal q₂ (powWeight β) E_k g₁ +
                 weightedLpENNReal q₂ (powWeight β) E_k g₂ +
                 weightedLpENNReal q₂ (powWeight β) E_k g₃) := by ring
      have hcov_Lp : ∀ (h : HeisenbergGroupN n → ℝ) (p : ℝ), 0 < p →
          weightedLpENNReal p (powWeight β) E_k (fun x ↦ h (matrixAct M x)) ≤
            ENNReal.ofReal (|M⁻¹.det| ^ (1 / p) * matrixBoundG M⁻¹ (β / p)) *
              weightedLpENNReal p (powWeight β) (matrixAct M '' E_k) h := by
        intro h p hp_p
        rw [weightedLpENNReal_def, weightedLpENNReal_def]
        have hG_nn_p : 0 ≤ matrixBoundG M⁻¹ (β / p) := matrixBoundG_nonneg M⁻¹ (β / p)
        have hG_cancel : ENNReal.ofReal (matrixBoundG M⁻¹ (β / p) ^ p) ^ (1 / p) =
            ENNReal.ofReal (matrixBoundG M⁻¹ (β / p)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (x := matrixBoundG M⁻¹ (β / p)) hG_nn_p hp_p.le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_p.ne', ENNReal.rpow_one]
        calc (∫⁻ x in E_k, ENNReal.ofReal |h (matrixAct M x)| ^ p * powWeight β x) ^ (1 / p)
          _ ≤ (ENNReal.ofReal (|M⁻¹.det| * matrixBoundG M⁻¹ (β / p) ^ p) *
                ∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |h z| ^ p * powWeight β z) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (hcov_v h p hp_p) (by positivity)
          _ = ENNReal.ofReal (|M⁻¹.det| ^ (1 / p) * matrixBoundG M⁻¹ (β / p)) *
                (∫⁻ z in matrixAct M '' E_k,
                  ENNReal.ofReal |h z| ^ p * powWeight β z) ^ (1 / p) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.ofReal_mul (abs_nonneg _),
                ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
                hG_cancel]
      -- Bound for `g₁` (`J₁`)
      have hJ1 : weightedLpENNReal q₂ (powWeight β) E_k g₁ ≤
          ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * matrixBoundG (A y)⁻¹ (β / q₁)) *
            weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
            weightedCBMOENNReal q (powWeight β) b *
            weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
        have h1 := weightedLpENNReal_mul_le_holder (β := β) hq hq₁ hq₂ hq_sum E_k
          (fun x ↦ b x - ballAverage b R_k) (fun x ↦ f (matrixAct M x))
          (hb.sub measurable_const) (hf.comp (continuous_matrixAct M).measurable)
        have hb_Ek : weightedLpENNReal q (powWeight β) E_k (fun x ↦ b x - ballAverage b R_k) ≤
            weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b := by
          have hsub_le : weightedLpENNReal q (powWeight β) E_k (fun x ↦ b x - ballAverage b R_k) ≤
              weightedLpENNReal q (powWeight β) B_k (fun x ↦ b x - ballAverage b R_k) := by
            rw [weightedLpENNReal_def, weightedLpENNReal_def]
            exact ENNReal.rpow_le_rpow (lintegral_mono_set (dyadicAnnulus_subset_dyadicBall n k))
              (by positivity)
          exact hsub_le.trans (weightedLpENNReal_cbmo_ball_le hq hβ_Q hRk_pos b)
        calc weightedLpENNReal q₂ (powWeight β) E_k g₁
          _ ≤ weightedLpENNReal q (powWeight β) E_k (fun x ↦ b x - ballAverage b R_k) *
                weightedLpENNReal q₁ (powWeight β) E_k (fun x ↦ f (matrixAct M x)) := h1
          _ ≤ (weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                weightedCBMOENNReal q (powWeight β) b) *
              (ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * matrixBoundG M⁻¹ (β / q₁)) *
                weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f) :=
              mul_le_mul' hb_Ek (hcov_Lp f q₁ hq₁_pos)
          _ = _ := by
            dsimp [M]
            ring
      -- Bound for `g₂` (`J₂`)
      have hG_split : matrixBoundG M⁻¹ (β / q₂) ≤
          matrixBoundG M⁻¹ (β / q) * matrixBoundG M⁻¹ (β / q₁) := by
        have hβ_div : β / q₂ = β / q + β / q₁ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
          congr 1
          simpa [one_div] using hq_sum
        have hMinv_inv_det : (M⁻¹)⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
          exact inv_ne_zero hMinv_det
        have hMinv_inv_fin : HasFiniteMatrixKoranyiNorm (M⁻¹)⁻¹ := by
          rw [Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)]
          exact hM_fin
        by_cases hβ0 : 0 < β
        · rw [matrixBoundG_of_pos M⁻¹ (div_pos hβ0 hq₂_pos),
            matrixBoundG_of_pos M⁻¹ (div_pos hβ0 hq_pos),
            matrixBoundG_of_pos M⁻¹ (div_pos hβ0 hq₁_pos),
            ← Real.rpow_add (matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin),
            hβ_div]
        · push Not at hβ0
          rw [matrixBoundG_of_nonpos M⁻¹ (div_nonpos_of_nonpos_of_nonneg hβ0 hq₂_pos.le),
            matrixBoundG_of_nonpos M⁻¹ (div_nonpos_of_nonpos_of_nonneg hβ0 hq_pos.le),
            matrixBoundG_of_nonpos M⁻¹ (div_nonpos_of_nonpos_of_nonneg hβ0 hq₁_pos.le),
            ← Real.rpow_add (matrixKoranyiNorm_pos_of_det_ne_zero hMinv_inv_det hMinv_inv_fin)]
          refine le_of_eq ?_
          congr 1
          linarith [hβ_div]
      have hdet_split : |M⁻¹.det| ^ (1 / q₂) = |M⁻¹.det| ^ (1 / q₁) * |M⁻¹.det| ^ (1 / q) := by
        have hq_exp : 1 / q₁ + 1 / q = 1 / q₂ := by linarith [hq_sum]
        rw [← Real.rpow_add (abs_pos.mpr hMinv_det), hq_exp]
      have hJ2 : weightedLpENNReal q₂ (powWeight β) E_k g₂ ≤
          ENNReal.ofReal (|(A y)⁻¹.det| ^ (1 / q₁) * matrixBoundG (A y)⁻¹ (β / q₁) *
            (|(A y)⁻¹.det| ^ (1 / q) * matrixBoundG (A y)⁻¹ (β / q) *
              matrixKoranyiNorm (A y) ^ ((homDim n + β) / q))) *
            weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
            weightedCBMOENNReal q (powWeight β) b *
            weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
        have hcov2 := hcov_Lp (fun z ↦ (b z - ballAverage b (lam * R_k)) * f z) q₂ hq₂_pos
        have hhold2 := weightedLpENNReal_mul_le_holder (β := β) hq hq₁ hq₂ hq_sum
          (matrixAct M '' E_k)
          (fun z ↦ b z - ballAverage b (lam * R_k)) f (hb.sub measurable_const) hf
        have hb_lamBk : weightedLpENNReal q (powWeight β) (matrixAct M '' E_k)
              (fun z ↦ b z - ballAverage b (lam * R_k)) ≤
            ENNReal.ofReal (lam ^ ((homDim n + β) / q)) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b := by
          have hsub_le : weightedLpENNReal q (powWeight β) (matrixAct M '' E_k)
                (fun z ↦ b z - ballAverage b (lam * R_k)) ≤
              weightedLpENNReal q (powWeight β) lamBk
                (fun z ↦ b z - ballAverage b (lam * R_k)) := by
            rw [weightedLpENNReal_def, weightedLpENNReal_def]
            exact ENNReal.rpow_le_rpow (lintegral_mono_set hMEk_sub_lamBk) (by positivity)
          refine hsub_le.trans ((weightedLpENNReal_cbmo_ball_le hq hβ_Q hlamRk_pos b).trans_eq ?_)
          rw [hvlamBk_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (x := lam ^ (homDim n + β))
              (Real.rpow_nonneg hnA_pos.le _) (by positivity),
            ← Real.rpow_mul hnA_pos.le, mul_one_div]
        have hcoeff2 : ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
            ENNReal.ofReal (lam ^ ((homDim n + β) / q)) ≤
            ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₁) * matrixBoundG M⁻¹ (β / q₁) *
              (|M⁻¹.det| ^ (1 / q) * matrixBoundG M⁻¹ (β / q) *
                lam ^ ((homDim n + β) / q))) := by
          have hG_nn_q2 : 0 ≤ matrixBoundG M⁻¹ (β / q₂) := matrixBoundG_nonneg M⁻¹ (β / q₂)
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hdet_split]
          calc |M⁻¹.det| ^ (1 / q₁) * |M⁻¹.det| ^ (1 / q) * matrixBoundG M⁻¹ (β / q₂) *
                lam ^ ((homDim n + β) / q)
            _ ≤ |M⁻¹.det| ^ (1 / q₁) * |M⁻¹.det| ^ (1 / q) *
                  (matrixBoundG M⁻¹ (β / q) * matrixBoundG M⁻¹ (β / q₁)) *
                  lam ^ ((homDim n + β) / q) := by gcongr
            _ = _ := by ring
        calc weightedLpENNReal q₂ (powWeight β) E_k g₂
          _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
                (weightedLpENNReal q (powWeight β) (matrixAct M '' E_k)
                  (fun z ↦ b z - ballAverage b (lam * R_k)) *
                weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f) :=
              hcov2.trans (mul_le_mul_right hhold2 _)
          _ ≤ ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
                ((ENNReal.ofReal (lam ^ ((homDim n + β) / q)) *
                  weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                  weightedCBMOENNReal q (powWeight β) b) *
                weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f) :=
              mul_le_mul_right (mul_le_mul_left hb_lamBk _) _
          _ = (ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
                ENNReal.ofReal (lam ^ ((homDim n + β) / q))) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by ring
          _ ≤ _ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hcoeff2 _) _) _
      -- Bound for `g₃` (`J₃`)
      let logF : ℝ := if lam < 1 then Real.log (2 / lam) else Real.log (2 * lam)
      have hlogF_pos : 0 < logF := by
        dsimp [logF]
        split_ifs with hlt
        · exact Real.log_pos ((one_lt_div hnA_pos).mpr (by linarith))
        · exact Real.log_pos (by linarith)
      have hcbmo_diff : ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| ≤
          ENNReal.ofReal C_cbmo * weightedCBMOENNReal q (powWeight β) b * ENNReal.ofReal logF := by
        dsimp [logF, C_cbmo]
        split_ifs with hlt
        · refine (hcbmo_lt hb hb_loc hRk_pos hnA_pos hlt).trans ?_
          exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _
        · push Not at hlt
          refine (hcbmo_ge hb hb_loc hRk_pos hlt).trans ?_
          exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _
      have hJ3 : weightedLpENNReal q₂ (powWeight β) E_k g₃ ≤
          ENNReal.ofReal (C_cbmo * logF * (|(A y)⁻¹.det| ^ (1 / q₁) *
            matrixBoundG (A y)⁻¹ (β / q₁) * (|(A y)⁻¹.det| ^ (1 / q) *
              matrixBoundG (A y)⁻¹ (β / q) *
              matrixKoranyiNorm (A y) ^ ((homDim n + β) / q)))) *
            weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
            weightedCBMOENNReal q (powWeight β) b *
            weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
        have hpull : weightedLpENNReal q₂ (powWeight β) E_k g₃ =
            ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| *
              weightedLpENNReal q₂ (powWeight β) E_k (fun x ↦ f (matrixAct M x)) := by
          rw [weightedLpENNReal_def, weightedLpENNReal_def]
          have hrew : ∀ x, ENNReal.ofReal |g₃ x| ^ q₂ * powWeight β x =
              ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| ^ q₂ *
                (ENNReal.ofReal |f (matrixAct M x)| ^ q₂ * powWeight β x) := fun x ↦ by
            dsimp [g₃]
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ hq₂_pos.le]
            ring
          simp_rw [hrew]
          rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hq₂_pos.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hq₂_pos.ne', ENNReal.rpow_one]
        have hf_cov3 := hcov_Lp f q₂ hq₂_pos
        have hf_hold3 : weightedLpENNReal q₂ (powWeight β) (matrixAct M '' E_k) f ≤
            ENNReal.ofReal (lam ^ ((homDim n + β) / q)) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
          have h1 := weightedLpENNReal_mul_le_holder (β := β) hq hq₁ hq₂ hq_sum (matrixAct M '' E_k)
            (fun _ ↦ (1 : ℝ)) f measurable_const hf
          have h1_eq : (fun z ↦ (1 : ℝ) * f z) = f := funext fun _ ↦ one_mul _
          rw [h1_eq] at h1
          have hone_le : weightedLpENNReal q (powWeight β) (matrixAct M '' E_k) (fun _ ↦ 1) ≤
              ENNReal.ofReal (lam ^ ((homDim n + β) / q)) *
                weightedSetMeasure (powWeight β) B_k ^ (1 / q) := by
            rw [weightedLpENNReal_def]
            have h1_int : ∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |(1 : ℝ)| ^ q * powWeight β z ≤
                weightedSetMeasure (powWeight β) lamBk := by
              simp only [abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
              exact lintegral_mono_set hMEk_sub_lamBk
            calc (∫⁻ z in matrixAct M '' E_k, ENNReal.ofReal |(1 : ℝ)| ^ q * powWeight β z) ^
                  (1 / q)
              _ ≤ weightedSetMeasure (powWeight β) lamBk ^ (1 / q) :=
                  ENNReal.rpow_le_rpow h1_int (by positivity)
              _ = _ := by
                  rw [hvlamBk_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                    ENNReal.ofReal_rpow_of_nonneg (x := lam ^ (homDim n + β))
                      (Real.rpow_nonneg hnA_pos.le _) (by positivity),
                    ← Real.rpow_mul hnA_pos.le, mul_one_div]
          exact h1.trans (mul_le_mul_left hone_le _)
        have hcoeff3 : ENNReal.ofReal C_cbmo * ENNReal.ofReal logF *
            (ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
              ENNReal.ofReal (lam ^ ((homDim n + β) / q))) ≤
            ENNReal.ofReal (C_cbmo * logF * (|M⁻¹.det| ^ (1 / q₁) * matrixBoundG M⁻¹ (β / q₁) *
              (|M⁻¹.det| ^ (1 / q) * matrixBoundG M⁻¹ (β / q) *
                lam ^ ((homDim n + β) / q)))) := by
          have h_m1 : 0 ≤ |M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂) :=
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (matrixBoundG_nonneg _ _)
          rw [← ENNReal.ofReal_mul hC_cbmo.le, ← ENNReal.ofReal_mul h_m1,
            ← ENNReal.ofReal_mul (mul_nonneg hC_cbmo.le hlogF_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hdet_split]
          calc C_cbmo * logF * (|M⁻¹.det| ^ (1 / q₁) * |M⁻¹.det| ^ (1 / q) *
                matrixBoundG M⁻¹ (β / q₂) * lam ^ ((homDim n + β) / q))
            _ ≤ C_cbmo * logF * (|M⁻¹.det| ^ (1 / q₁) * |M⁻¹.det| ^ (1 / q) *
                  (matrixBoundG M⁻¹ (β / q) * matrixBoundG M⁻¹ (β / q₁)) *
                  lam ^ ((homDim n + β) / q)) := by gcongr
            _ = _ := by ring
        calc weightedLpENNReal q₂ (powWeight β) E_k g₃
          _ = ENNReal.ofReal |ballAverage b R_k - ballAverage b (lam * R_k)| *
                weightedLpENNReal q₂ (powWeight β) E_k (fun x ↦ f (matrixAct M x)) := hpull
          _ ≤ (ENNReal.ofReal C_cbmo * weightedCBMOENNReal q (powWeight β) b *
                ENNReal.ofReal logF) *
                (ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
                  (ENNReal.ofReal (lam ^ ((homDim n + β) / q)) *
                    weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                    weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f)) :=
              mul_le_mul' hcbmo_diff (hf_cov3.trans (mul_le_mul_right hf_hold3 _))
          _ = (ENNReal.ofReal C_cbmo * ENNReal.ofReal logF *
                (ENNReal.ofReal (|M⁻¹.det| ^ (1 / q₂) * matrixBoundG M⁻¹ (β / q₂)) *
                  ENNReal.ofReal (lam ^ ((homDim n + β) / q)))) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by ring
          _ ≤ _ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hcoeff3 _) _) _
      -- Combine `J₁ + J₂ + J₃` and match `thetaT2`
      have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * logF := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [inv_mul_eq_div, one_le_div hlog2_pos]
        dsimp [logF]
        split_ifs with hlt
        · exact Real.log_le_log zero_lt_two ((le_div_iff₀ hnA_pos).mpr (by linarith))
        · exact Real.log_le_log zero_lt_two (by linarith)
      let A_term : ℝ := |(A y)⁻¹.det| ^ (1 / q₁) * matrixBoundG (A y)⁻¹ (β / q₁)
      let B_term : ℝ := |(A y)⁻¹.det| ^ (1 / q) * matrixBoundG (A y)⁻¹ (β / q) *
        matrixKoranyiNorm (A y) ^ ((homDim n + β) / q)
      have hsum_le : ENNReal.ofReal 3 * ENNReal.ofReal cy *
          (weightedLpENNReal q₂ (powWeight β) E_k g₁ +
           weightedLpENNReal q₂ (powWeight β) E_k g₂ +
           weightedLpENNReal q₂ (powWeight β) E_k g₃) ≤
          ENNReal.ofReal C_in2 *
            weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
            weightedCBMOENNReal q (powWeight β) b *
            (ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
              ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
                weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f) := by
        have h123 : weightedLpENNReal q₂ (powWeight β) E_k g₁ +
            weightedLpENNReal q₂ (powWeight β) E_k g₂ +
            weightedLpENNReal q₂ (powWeight β) E_k g₃ ≤
            ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + C_cbmo) * logF * A_term * (1 + B_term)) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
          have hsum_coeff : ENNReal.ofReal A_term + ENNReal.ofReal (A_term * B_term) +
              ENNReal.ofReal (C_cbmo * logF * (A_term * B_term)) ≤
              ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + C_cbmo) * logF * A_term * (1 + B_term)) := by
            have hA_nn : 0 ≤ A_term :=
              mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (matrixBoundG_nonneg _ _)
            have hB_nn : 0 ≤ B_term :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (matrixBoundG_nonneg _ _))
                (Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _)
            rw [← ENNReal.ofReal_add hA_nn (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : A_term + A_term * B_term = A_term * (1 + B_term) := by ring
            have h2 : C_cbmo * logF * (A_term * B_term) ≤
                C_cbmo * logF * (A_term * (1 + B_term)) := by
              have : A_term * B_term ≤ A_term * (1 + B_term) := by nlinarith
              gcongr
            have h3 : A_term * (1 + B_term) ≤ (Real.log 2)⁻¹ * logF * (A_term * (1 + B_term)) := by
              have : 0 ≤ A_term * (1 + B_term) := by positivity
              nlinarith
            have h4 : C_cbmo * logF * (A_term * (1 + B_term)) ≤
                C_cbmo * ((Real.log 2)⁻¹ * logF) * (A_term * (1 + B_term)) := by
              have hlog2_le : 1 ≤ (Real.log 2)⁻¹ := by
                rw [one_le_inv₀ (Real.log_pos one_lt_two)]
                exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr
                  ((by norm_num : (2 : ℝ) ≤ 1 + 1).trans_lt (Real.add_one_lt_exp one_ne_zero)) |>.le
              have : 0 ≤ C_cbmo * logF * (A_term * (1 + B_term)) := by positivity
              nlinarith
            linarith
          calc weightedLpENNReal q₂ (powWeight β) E_k g₁ +
                weightedLpENNReal q₂ (powWeight β) E_k g₂ +
                weightedLpENNReal q₂ (powWeight β) E_k g₃
            _ ≤ (ENNReal.ofReal A_term + ENNReal.ofReal (A_term * B_term) +
                  ENNReal.ofReal (C_cbmo * logF * (A_term * B_term))) *
                weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                weightedCBMOENNReal q (powWeight β) b *
                weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
                calc _ ≤ ENNReal.ofReal A_term * weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                        weightedCBMOENNReal q (powWeight β) b *
                        weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f +
                      ENNReal.ofReal (A_term * B_term) *
                        weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                        weightedCBMOENNReal q (powWeight β) b *
                        weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f +
                      ENNReal.ofReal (C_cbmo * logF * (A_term * B_term)) *
                        weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                        weightedCBMOENNReal q (powWeight β) b *
                        weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f :=
                    add_le_add (add_le_add hJ1 hJ2) hJ3
                  _ = _ := by ring
            _ ≤ _ := mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hsum_coeff _) _) _
        have htheta_eq : ENNReal.ofReal 3 * ENNReal.ofReal cy *
            ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + C_cbmo) * logF * A_term * (1 + B_term)) =
            ENNReal.ofReal C_in2 * ENNReal.ofReal (thetaT2 Φ A q q₁ β y) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hC_in2.le]
          congr 1
          dsimp only [C_in2, cy, A_term, B_term, logF, lam, M]
          rw [thetaT2_def, abs_div, abs_of_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg y) _)]
          ring
        calc ENNReal.ofReal 3 * ENNReal.ofReal cy *
              (weightedLpENNReal q₂ (powWeight β) E_k g₁ +
               weightedLpENNReal q₂ (powWeight β) E_k g₂ +
               weightedLpENNReal q₂ (powWeight β) E_k g₃)
          _ ≤ (ENNReal.ofReal 3 * ENNReal.ofReal cy *
                ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + C_cbmo) * logF * A_term * (1 + B_term))) *
              weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              weightedLpENNReal q₁ (powWeight β) (matrixAct M '' E_k) f := by
              refine (mul_le_mul_right h123 _).trans_eq (by ring)
          _ ≤ ENNReal.ofReal C_in2 *
                weightedSetMeasure (powWeight β) B_k ^ (1 / q) *
                weightedCBMOENNReal q (powWeight β) b *
                (ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
                  ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
                    weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f) := by
              rw [htheta_eq]
              refine (mul_le_mul_right hf_ann_sum _).trans_eq ?_
              dsimp [M]
              ring
      exact hsplit3.trans hsum_le
  -- Integrate `hpt_y` over `y : HeisenbergGroupN n`
  refine hmink.trans ((lintegral_mono hpt_y).trans ?_)
  have hθ_meas := measurable_thetaT2 q q₁ β hΦ hA
  have hidx_meas := measurable_sum_Icc_of_int hA
    (fun j ↦ weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f)
  exact (lintegral_const_mul _ ((Measurable.ennreal_ofReal hθ_meas).mul hidx_meas)).le

end PowerWeightHelpers

end Papers.arxiv_2002_06785
