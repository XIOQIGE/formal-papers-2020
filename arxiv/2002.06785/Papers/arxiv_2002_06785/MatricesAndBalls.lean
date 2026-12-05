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

public import Papers.arxiv_2002_06785.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Korányi Ball Volumes, Matrix Norm Inequalities, and Power Weights on $\mathbb{H}^n$

This module formalizes the geometric, matrix-norm, and power-weight results from Section 2 of
Amna Ajaib and Amjad Hussain, *Weighted CBMO estimates for the commutators of matrix Hausdorff
operator on Heisenberg group* (`arXiv:2002.06785v1`, 2020):

1. Open and closed Korányi ball volumes $|B(x, r)| = |\overline{B}(x, r)| = \Omega_Q r^Q$ on
   `HeisenbergGroupN n`, positive and finite ball measures, and dyadic ball volume ratios.
2. Change-of-variables Jacobian formulas under the linear matrix action `matrixAct M` on
   `HeisenbergGroupN n`.
3. Two-sided determinant bounds $\|M\|^{-Q} \le |\det M^{-1}| \le \|M^{-1}\|^Q$ (Lemma 2.7,
   Eq. (2.2)), multiplicativity $G(M, \gamma(a + b)) = G(M, \gamma a) G(M, \gamma b)$ (Eq. (2.5)),
   and power-weight matrix distortion $v(Mx) \le G(M, \beta) v(x)$ (Proposition 2.8).
4. Exact power-weight ball measures $\int_{B(0, R)} |x|_h^\beta\,dx = \frac{Q \Omega_Q}{Q + \beta}
   R^{Q + \beta}$ for $\beta > -Q$, and Muckenhoupt $A_1(\mathbb{H}^n)$ and $A_p(\mathbb{H}^n)$
   membership of power weights $|x|_h^\alpha$.

## Main declarations

- `Papers.arxiv_2002_06785.volume_ball_eq_volume_closedBall`,
  `Papers.arxiv_2002_06785.volume_ball_eq`, `Papers.arxiv_2002_06785.volume_ball_pos`,
  `Papers.arxiv_2002_06785.volume_ball_lt_top`, `Papers.arxiv_2002_06785.volume_dyadicBall`,
  `Papers.arxiv_2002_06785.volume_dyadicBall_div`,
  `Papers.arxiv_2002_06785.volume_singleton_eq_zero`.
- `Papers.arxiv_2002_06785.volume_image_matrixAct`,
  `Papers.arxiv_2002_06785.lintegral_comp_matrixAct`,
  `Papers.arxiv_2002_06785.integral_comp_matrixAct`,
  `Papers.arxiv_2002_06785.measurable_matrixKoranyiNorm_comp`,
  `Papers.arxiv_2002_06785.measurable_abs_det_inv_comp`.
- `Papers.arxiv_2002_06785.koranyiNorm_matrixAct_le`,
  `Papers.arxiv_2002_06785.inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct`,
  `Papers.arxiv_2002_06785.matrixKoranyiNorm_rpow_neg_homDim_le_abs_det_inv`,
  `Papers.arxiv_2002_06785.matrixBoundG_mul`,
  `Papers.arxiv_2002_06785.powerWeight_matrixAct_le`.
- `Papers.arxiv_2002_06785.weightedSetMeasure_powerWeight_ball`,
  `Papers.arxiv_2002_06785.weightedSetMeasure_powerWeight_dyadicBall`,
  `Papers.arxiv_2002_06785.isMuckenhouptOne_powerWeight`,
  `Papers.arxiv_2002_06785.isMuckenhouptWeight_powerWeight`.
- `Papers.arxiv_2002_06785.memWeightedHerz_iff_weightedHerzENNReal_lt_top`,
  `Papers.arxiv_2002_06785.weightedHerzENNReal_one_self_equiv`,
  `Papers.arxiv_2002_06785.memWeightedHerz_one_self_iff`.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`):
  - Section 1 (`main.tex:118`–`131`): `volume_ball_eq`, `volume_ball_pos`, `volume_ball_lt_top`.
  - Section 2, Definition 2.5 (`main.tex:196`–`202`):
    `memWeightedHerz_iff_weightedHerzENNReal_lt_top`, `weightedHerzENNReal_one_self_equiv`,
    `memWeightedHerz_one_self_iff`.
  - Section 2, Lemma 2.7 (`main.tex:218`–`221`), Eq. (2.4) (`main.tex:224`–`226`),
    Eq. (2.5) (`main.tex:234`–`236`), and Proposition 2.8 (`main.tex:238`–`244`), plus
    `main.tex:173`–`175`: `matrixKoranyiNorm_rpow_neg_homDim_le_abs_det_inv`,
    `matrixBoundG_mul`, `powerWeight_matrixAct_le`, `weightedSetMeasure_powerWeight_ball`,
    `isMuckenhouptOne_powerWeight`, `isMuckenhouptWeight_powerWeight`.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 1. Open and Closed Korányi Ball Volumes on $\mathbb{H}^n$ -/

section BallVolumes

private theorem measurable_koranyiNorm (n : ℕ) :
    Measurable (koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have h1 : Measurable (fun x : HeisenbergGroupN n ↦ dist x 1) :=
    (continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable
  have heq : (fun x : HeisenbergGroupN n ↦ dist x 1) = koranyiNorm :=
    funext fun x ↦ HeisenbergGroupN.dist_one_right x
  rwa [heq] at h1

/-- On `HeisenbergGroupN n`, every open Korányi ball has the same Haar measure as the
corresponding closed Korányi ball. -/
theorem volume_ball_eq_volume_closedBall {n : ℕ} (x : HeisenbergGroupN n) (r : ℝ) :
    volume (Metric.ball x r) = volume (Metric.closedBall x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    rcases lt_or_eq_of_le hr with hlt | rfl
    · rw [Metric.closedBall_eq_empty.mpr hlt]
    · simp [measure_singleton]
  · apply le_antisymm (measure_mono Metric.ball_subset_closedBall)
    have htend : Tendsto
        (fun t : ℝ ↦ unitKoranyiBallVol n * ENNReal.ofReal (t ^ (2 * n + 2)))
        (𝓝[<] r) (𝓝 (unitKoranyiBallVol n * ENNReal.ofReal (r ^ (2 * n + 2)))) := by
      refine ENNReal.Tendsto.const_mul ?_ (.inr (unitKoranyiBallVol_lt_top n).ne)
      exact ENNReal.tendsto_ofReal ((continuous_pow (2 * n + 2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    rw [volume_closedBall_eq x hr.le]
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    calc unitKoranyiBallVol n * ENNReal.ofReal (t ^ (2 * n + 2))
      _ = volume (Metric.closedBall x t) := (volume_closedBall_eq x ht.1.le).symm
      _ ≤ volume (Metric.ball x r) :=
          measure_mono (Metric.closedBall_subset_ball ht.2)

/-- Exact open Korányi ball volume formula $|B(x, r)| = \Omega_Q r^Q$ for $r \ge 0$. -/
theorem volume_ball_eq {n : ℕ} (x : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = unitKoranyiBallVol n * ENNReal.ofReal (r ^ (2 * n + 2)) := by
  rw [volume_ball_eq_volume_closedBall, volume_closedBall_eq x hr]

theorem volume_ball_eq_rpow {n : ℕ} (x : HeisenbergGroupN n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = unitKoranyiBallVol n * ENNReal.ofReal (r ^ homDim n) := by
  rw [volume_ball_eq x hr.le, homDim_eq]
  congr 2
  have hcast : (2 * (n : ℝ) + 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, Real.rpow_natCast]

theorem volume_ball_pos {n : ℕ} (x : HeisenbergGroupN n) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball x r) := by
  rw [← HeisenbergGroupN.haarMeasure_eq_volume]
  exact Metric.isOpen_ball.measure_pos (HomogeneousGroup.haarMeasure (HeisenbergGroupN n))
    ⟨x, Metric.mem_ball_self hr⟩

theorem volume_ball_lt_top {n : ℕ} (x : HeisenbergGroupN n) (r : ℝ) :
    volume (Metric.ball x r) < ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    simp
  · rw [volume_ball_eq x hr.le]
    exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top

/-- Volume of any singleton in $\mathbb{H}^n$ is zero. -/
theorem volume_singleton_eq_zero {n : ℕ} (x₀ : HeisenbergGroupN n) :
    (volume : Measure (HeisenbergGroupN n)) {x₀} = 0 := by
  rw [← le_zero_iff]
  calc (volume : Measure (HeisenbergGroupN n)) {x₀}
    _ ≤ volume (Metric.closedBall x₀ 0) := measure_mono (by simp)
    _ = volume (Metric.ball x₀ 0) := (volume_ball_eq_volume_closedBall x₀ 0).symm
    _ = 0 := by simp [Metric.ball_zero]

theorem volume_dyadicBall (n : ℕ) (k : ℤ) :
    volume (dyadicBall n k) =
      unitKoranyiBallVol n * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 * n + 2)) :=
  volume_ball_eq (1 : HeisenbergGroupN n) (zpow_nonneg (by norm_num) k)

theorem volume_dyadicBall_div (n : ℕ) (k j : ℤ) :
    volume (dyadicBall n k) / volume (dyadicBall n (k + j)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * homDim n)) := by
  have h2 : 0 < ((2 : ℝ) ^ (k + j)) ^ (2 * n + 2) := by positivity
  have hvol1 := volume_dyadicBall n k
  have hvol2 := volume_dyadicBall n (k + j)
  have hu0 : unitKoranyiBallVol n ≠ 0 := (unitKoranyiBallVol_pos n).ne'
  have hut : unitKoranyiBallVol n ≠ ⊤ := (unitKoranyiBallVol_lt_top n).ne
  rw [hvol1, hvol2, ENNReal.mul_div_mul_left _ _ hu0 hut, ← ENNReal.ofReal_div_of_pos h2]
  congr 1
  rw [← div_pow, ← zpow_sub₀ (by norm_num), sub_add_cancel_left,
    ← Real.rpow_intCast (2 : ℝ) (-j), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  simp only [Int.cast_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, homDim_eq]

end BallVolumes

/-! ### 2. Linear Matrix Action Jacobian, Lemma 2.7 (Eq. (2.2)), Eq. (2.5),
and Proposition 2.8 -/

section MatrixLemmas

/-- `HeisenbergGroupN n` is nontrivial for every $n \in \mathbb{N}$. -/
theorem nontrivial_heisenbergGroupN (n : ℕ) : Nontrivial (HeisenbergGroupN n) := by
  refine ⟨⟨1, ⟨0, 0, 1⟩, ?_⟩⟩
  intro h
  have hτ := congrArg HeisenbergGroupN.τ h
  simp at hτ

theorem matrixKoranyiNorm_nonneg {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    0 ≤ matrixKoranyiNorm M := by
  apply Real.sSup_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact div_nonneg (koranyiNorm_nonneg _) (koranyiNorm_nonneg _)

/-- Pointwise bound $|Mx|_h \le \|M\| |x|_h$ for any matrix with finite Korányi norm. -/
theorem koranyiNorm_matrixAct_le {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hM : HasFiniteMatrixKoranyiNorm M) (x : HeisenbergGroupN n) :
    koranyiNorm (matrixAct M x) ≤ matrixKoranyiNorm M * koranyiNorm x := by
  by_cases hx : x = 1
  · subst hx
    simp
  · have hpos : 0 < koranyiNorm x :=
      lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
    have hmem : koranyiNorm (matrixAct M x) / koranyiNorm x ∈
        (fun z : HeisenbergGroupN n ↦ koranyiNorm (matrixAct M z) / koranyiNorm z) ''
          {z : HeisenbergGroupN n | z ≠ 1} := ⟨x, hx, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup hM hmem)

/-- Lower bound $\|M^{-1}\|^{-1} |x|_h \le |Mx|_h$ for invertible matrices. -/
theorem inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hM : M.det ≠ 0) (hMinv : HasFiniteMatrixKoranyiNorm M⁻¹)
    (hMinv_pos : 0 < matrixKoranyiNorm M⁻¹) (x : HeisenbergGroupN n) :
    (matrixKoranyiNorm M⁻¹)⁻¹ * koranyiNorm x ≤ koranyiNorm (matrixAct M x) := by
  have h1 : koranyiNorm x ≤ matrixKoranyiNorm M⁻¹ * koranyiNorm (matrixAct M x) := by
    simpa [matrixAct_inv_mul hM x] using koranyiNorm_matrixAct_le hMinv (matrixAct M x)
  rw [inv_mul_le_iff₀ hMinv_pos]
  exact h1

/-- An invertible matrix with finite Korányi norm has strictly positive `matrixKoranyiNorm`. -/
theorem matrixKoranyiNorm_pos_of_det_ne_zero {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hM : M.det ≠ 0) (hM_fin : HasFiniteMatrixKoranyiNorm M) :
    0 < matrixKoranyiNorm M := by
  have : Nontrivial (HeisenbergGroupN n) := nontrivial_heisenbergGroupN n
  obtain ⟨x, hx⟩ := exists_ne (1 : HeisenbergGroupN n)
  have hMx : matrixAct M x ≠ 1 := by
    intro h
    apply hx
    calc x = matrixAct M⁻¹ (matrixAct M x) := (matrixAct_inv_mul hM x).symm
      _ = matrixAct M⁻¹ 1 := by rw [h]
      _ = 1 := matrixAct_apply_one M⁻¹
  have hx_pos : 0 < koranyiNorm x :=
    lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
  have hMx_pos : 0 < koranyiNorm (matrixAct M x) :=
    lt_of_le_of_ne (koranyiNorm_nonneg _) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hMx))
  have hle := koranyiNorm_matrixAct_le hM_fin x
  by_contra hle0
  push Not at hle0
  have h0 : matrixKoranyiNorm M = 0 := le_antisymm hle0 (matrixKoranyiNorm_nonneg M)
  rw [h0, zero_mul] at hle
  linarith

/-- Image of a set $s \subseteq \mathbb{H}^n$ under `matrixAct M` has Haar volume
$|\det M| \cdot \mathrm{vol}(s)$. -/
theorem volume_image_matrixAct {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (s : Set (HeisenbergGroupN n)) :
    volume (matrixAct M '' s) = ENNReal.ofReal |M.det| * volume s := by
  have hmap : Measure.map (HeisenbergGroupN.coords (n := n)) volume =
      (volume : Measure (Fin (2 * n + 1) → ℝ)) := by
    have hs : Measure.map (HeisenbergGroupN.coords (n := n)).symm volume =
        (volume : Measure (HeisenbergGroupN n)) :=
      HeisenbergGroupN.haarMeasure_eq_volume
    rw [← hs, Measure.map_map (HeisenbergGroupN.coords (n := n)).measurable
      (HeisenbergGroupN.coords (n := n)).symm.measurable]
    simp
  have hlin := Measure.addHaar_image_linearMap (volume : Measure (Fin (2 * n + 1) → ℝ))
    (Matrix.toLin' M) (HeisenbergGroupN.coords '' s)
  rw [LinearMap.det_toLin'] at hlin
  have hvol_s : (volume : Measure (Fin (2 * n + 1) → ℝ)) (HeisenbergGroupN.coords '' s) =
      volume s := by
    rw [← hmap, (HeisenbergGroupN.coords (n := n)).measurableEmbedding.map_apply,
      Set.preimage_image_eq _ (HeisenbergGroupN.coords (n := n)).injective]
  have himg_eq : (Matrix.toLin' M) '' (HeisenbergGroupN.coords '' s) =
      HeisenbergGroupN.coords '' (matrixAct M '' s) := by
    ext u
    simp only [Set.mem_image, Matrix.toLin'_apply, matrixAct_def, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨x, hxs, HeisenbergGroupN.coords.apply_symm_apply _⟩
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨x, hxs, (HeisenbergGroupN.coords.apply_symm_apply _).symm⟩
  rw [himg_eq, hvol_s, ← hmap, (HeisenbergGroupN.coords (n := n)).measurableEmbedding.map_apply,
    Set.preimage_image_eq _ (HeisenbergGroupN.coords (n := n)).injective] at hlin
  exact hlin

/-- Pushforward of `volume` on `HeisenbergGroupN n` under `matrixAct M` ($\det M \neq 0$). -/
theorem map_matrixAct_volume {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0) :
    Measure.map (matrixAct M) (volume : Measure (HeisenbergGroupN n)) =
      ENNReal.ofReal |M⁻¹.det| • volume := by
  ext s hs
  rw [Measure.map_apply (measurable_matrixAct M) hs, smul_apply, smul_eq_mul]
  have hpre : matrixAct M ⁻¹' s = matrixAct M⁻¹ '' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨matrixAct M x, hx, matrixAct_inv_mul hM x⟩
    · rintro ⟨z, hzs, rfl⟩
      rwa [matrixAct_mul_inv hM]
  rw [hpre, volume_image_matrixAct]

/-- Change of variables in Lebesgue integrals under `matrixAct M` ($\det M \neq 0$). -/
theorem lintegral_comp_matrixAct {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (f : HeisenbergGroupN n → ℝ≥0∞) :
    ∫⁻ x : HeisenbergGroupN n, f (matrixAct M x) =
      ENNReal.ofReal |M⁻¹.det| * ∫⁻ z : HeisenbergGroupN n, f z := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq volume f
  have hu_comp_eq : (∫⁻ x, u (matrixAct M x)) =
      ENNReal.ofReal |M⁻¹.det| * ∫⁻ z, u z := by
    rw [← lintegral_map' hum.aemeasurable (measurable_matrixAct M).aemeasurable,
      map_matrixAct_volume hM, lintegral_smul_measure, smul_eq_mul]
  apply le_antisymm
  · have hinv_det : |M⁻¹.det| * |M.det| = 1 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv,
        inv_mul_cancel₀ (abs_ne_zero.mpr hM)]
    have h1 : ENNReal.ofReal |M.det| * (∫⁻ x, f (matrixAct M x)) ≤ ∫⁻ z, f z := by
      obtain ⟨v, hvm, hvle, hveq⟩ :=
        exists_measurable_le_lintegral_eq volume (fun x ↦ f (matrixAct M x))
      rw [hveq]
      have hMinv_det : M⁻¹.det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact inv_ne_zero hM
      have hv_map : (∫⁻ z, v (matrixAct M⁻¹ z)) =
          ENNReal.ofReal |M.det| * ∫⁻ x, v x := by
        have hMinv_inv : (M⁻¹)⁻¹ = M :=
          Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
        rw [← lintegral_map' hvm.aemeasurable (measurable_matrixAct M⁻¹).aemeasurable,
          map_matrixAct_volume hMinv_det, hMinv_inv, lintegral_smul_measure, smul_eq_mul]
      rw [← hv_map]
      refine lintegral_mono fun z ↦ ?_
      calc v (matrixAct M⁻¹ z) ≤ f (matrixAct M (matrixAct M⁻¹ z)) := hvle (matrixAct M⁻¹ z)
        _ = f z := by rw [matrixAct_mul_inv hM z]
    calc (∫⁻ x, f (matrixAct M x))
      _ = (ENNReal.ofReal |M⁻¹.det| * ENNReal.ofReal |M.det|) *
            ∫⁻ x, f (matrixAct M x) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _), hinv_det, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal |M⁻¹.det| *
            (ENNReal.ofReal |M.det| * ∫⁻ x, f (matrixAct M x)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal |M⁻¹.det| * ∫⁻ z, f z := mul_le_mul_right h1 _
  · calc ENNReal.ofReal |M⁻¹.det| * ∫⁻ z, f z
      _ = ENNReal.ofReal |M⁻¹.det| * ∫⁻ z, u z := by rw [hueq]
      _ = ∫⁻ x, u (matrixAct M x) := hu_comp_eq.symm
      _ ≤ ∫⁻ x, f (matrixAct M x) := lintegral_mono fun x ↦ hule (matrixAct M x)

/-- Change of variables in Bochner integrals under `matrixAct M` ($\det M \neq 0$). -/
theorem integral_comp_matrixAct {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (f : HeisenbergGroupN n → ℝ) :
    ∫ x : HeisenbergGroupN n, f (matrixAct M x) =
      |M⁻¹.det| * ∫ z : HeisenbergGroupN n, f z := by
  have hemb : MeasurableEmbedding (matrixAct M) :=
    (Homeomorph.mk
      ⟨matrixAct M, matrixAct M⁻¹, matrixAct_inv_mul hM, matrixAct_mul_inv hM⟩
      (continuous_matrixAct M) (continuous_matrixAct M⁻¹)).measurableEmbedding
  rw [← hemb.integral_map, map_matrixAct_volume hM, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- **Lemma 2.7, Eq. (2.2)** (`main.tex:218`–`221`): For an invertible $(2n + 1) \times (2n + 1)$
matrix $M$, $\|M\|^{-Q} \le |\det M^{-1}| \le \|M^{-1}\|^Q$. -/
theorem matrixKoranyiNorm_rpow_neg_homDim_le_abs_det_inv {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (hM_fin : HasFiniteMatrixKoranyiNorm M) (hMinv_fin : HasFiniteMatrixKoranyiNorm M⁻¹) :
    matrixKoranyiNorm M ^ (-homDim n) ≤ |M⁻¹.det| ∧
      |M⁻¹.det| ≤ matrixKoranyiNorm M⁻¹ ^ homDim n := by
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  have hM_pos : 0 < matrixKoranyiNorm M := matrixKoranyiNorm_pos_of_det_ne_zero hM hM_fin
  have hMinv_pos : 0 < matrixKoranyiNorm M⁻¹ :=
    matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
  have hu0 : unitKoranyiBallVol n ≠ 0 := (unitKoranyiBallVol_pos n).ne'
  have hut : unitKoranyiBallVol n ≠ ⊤ := (unitKoranyiBallVol_lt_top n).ne
  have hsub1 : matrixAct M '' Metric.ball (1 : HeisenbergGroupN n) 1 ⊆
      Metric.ball (1 : HeisenbergGroupN n) (matrixKoranyiNorm M) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right] at hx ⊢
    calc koranyiNorm (matrixAct M x) ≤ matrixKoranyiNorm M * koranyiNorm x :=
          koranyiNorm_matrixAct_le hM_fin x
      _ < matrixKoranyiNorm M * 1 := mul_lt_mul_of_pos_left hx hM_pos
      _ = matrixKoranyiNorm M := mul_one _
  have hsub2 : Metric.ball (1 : HeisenbergGroupN n) (matrixKoranyiNorm M⁻¹)⁻¹ ⊆
      matrixAct M '' Metric.ball (1 : HeisenbergGroupN n) 1 := by
    intro z hz
    rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right] at hz
    refine ⟨matrixAct M⁻¹ z, ?_, matrixAct_mul_inv hM z⟩
    rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right]
    calc koranyiNorm (matrixAct M⁻¹ z) ≤ matrixKoranyiNorm M⁻¹ * koranyiNorm z :=
          koranyiNorm_matrixAct_le hMinv_fin z
      _ < matrixKoranyiNorm M⁻¹ * (matrixKoranyiNorm M⁻¹)⁻¹ :=
          mul_lt_mul_of_pos_left hz hMinv_pos
      _ = 1 := mul_inv_cancel₀ hMinv_pos.ne'
  have hvol1 : volume (matrixAct M '' Metric.ball (1 : HeisenbergGroupN n) 1) ≤
      volume (Metric.ball (1 : HeisenbergGroupN n) (matrixKoranyiNorm M)) := measure_mono hsub1
  rw [volume_image_matrixAct, volume_ball_eq_rpow _ zero_lt_one,
    volume_ball_eq_rpow _ hM_pos, Real.one_rpow, ENNReal.ofReal_one, mul_one, mul_comm] at hvol1
  have hdet1 : |M.det| ≤ matrixKoranyiNorm M ^ homDim n := by
    have hle := (ENNReal.mul_le_mul_iff_right hu0 hut).mp hvol1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hvol2 : volume (Metric.ball (1 : HeisenbergGroupN n) (matrixKoranyiNorm M⁻¹)⁻¹) ≤
      volume (matrixAct M '' Metric.ball (1 : HeisenbergGroupN n) 1) := measure_mono hsub2
  rw [volume_image_matrixAct, volume_ball_eq_rpow _ zero_lt_one,
    volume_ball_eq_rpow _ (inv_pos.mpr hMinv_pos), Real.one_rpow, ENNReal.ofReal_one, mul_one,
    mul_comm (ENNReal.ofReal |M.det|)] at hvol2
  have hdet2 : (matrixKoranyiNorm M⁻¹)⁻¹ ^ homDim n ≤ |M.det| := by
    have hle := (ENNReal.mul_le_mul_iff_right hu0 hut).mp hvol2
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hle
  have hdet_inv : |M⁻¹.det| = |M.det|⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv]
  constructor
  · rw [hdet_inv, Real.rpow_neg hM_pos.le]
    exact inv_anti₀ (abs_pos.mpr hM) hdet1
  · rw [hdet_inv]
    have hpos_pow : 0 < (matrixKoranyiNorm M⁻¹)⁻¹ ^ homDim n := by positivity
    calc |M.det|⁻¹ ≤ ((matrixKoranyiNorm M⁻¹)⁻¹ ^ homDim n)⁻¹ := inv_anti₀ hpos_pow hdet2
      _ = matrixKoranyiNorm M⁻¹ ^ homDim n := by
          rw [← Real.inv_rpow (inv_nonneg.mpr hMinv_pos.le), inv_inv]

/-- **Eq. (2.5)** (`main.tex:234`–`236`): Multiplicativity $G(M, \gamma(a + b)) = G(M, \gamma a)
G(M, \gamma b)$ for $a, b > 0$. -/
theorem matrixBoundG_mul {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (γ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    matrixBoundG M (γ * (a + b)) = matrixBoundG M (γ * a) * matrixBoundG M (γ * b) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · have hab : γ * (a + b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ.le (by linarith)
    have ha' : γ * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ.le ha.le
    have hb' : γ * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ.le hb.le
    rw [matrixBoundG_of_nonpos M hab, matrixBoundG_of_nonpos M ha',
      matrixBoundG_of_nonpos M hb', ← Real.rpow_add_of_nonneg (matrixKoranyiNorm_nonneg M⁻¹)
        (by linarith) (by linarith)]
    congr 1
    ring
  · simp [matrixBoundG_of_nonpos]
  · have hab : 0 < γ * (a + b) := mul_pos hγ (by linarith)
    have ha' : 0 < γ * a := mul_pos hγ ha
    have hb' : 0 < γ * b := mul_pos hγ hb
    rw [matrixBoundG_of_pos M hab, matrixBoundG_of_pos M ha', matrixBoundG_of_pos M hb',
      ← Real.rpow_add_of_nonneg (matrixKoranyiNorm_nonneg M) ha'.le hb'.le]
    congr 1
    ring

/-- **Proposition 2.8** (`main.tex:238`–`244`, generalized to all $\beta \in \mathbb{R}$): For an
invertible matrix $M$ and any real exponent $\beta \in \mathbb{R}$, the power weight
$v(x) = |x|_h^\beta$ satisfies $v(Mx) \le G(M, \beta) v(x)$ for all $x \in \mathbb{H}^n$.
-/
theorem powerWeight_matrixAct_le {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ} (hM : M.det ≠ 0)
    (hM_fin : HasFiniteMatrixKoranyiNorm M) (hMinv_fin : HasFiniteMatrixKoranyiNorm M⁻¹)
    {β : ℝ} (x : HeisenbergGroupN n) :
    koranyiNorm (matrixAct M x) ^ β ≤ matrixBoundG M β * koranyiNorm x ^ β := by
  by_cases hx : x = 1
  · subst hx
    simp only [matrixAct_apply_one, koranyiNorm_one]
    rcases lt_trichotomy β 0 with hβ0 | rfl | hβ0
    · simp [Real.zero_rpow hβ0.ne]
    · simp [matrixBoundG_of_nonpos]
    · simp [Real.zero_rpow hβ0.ne']
  · have hx_pos : 0 < koranyiNorm x :=
      lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
    have hMinv_det : M⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hM
    have hMinv_pos : 0 < matrixKoranyiNorm M⁻¹ :=
      matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
    by_cases hβ_pos : 0 < β
    · rw [matrixBoundG_of_pos M hβ_pos, ← Real.mul_rpow (matrixKoranyiNorm_nonneg M) hx_pos.le]
      exact Real.rpow_le_rpow (koranyiNorm_nonneg _) (koranyiNorm_matrixAct_le hM_fin x) hβ_pos.le
    · push Not at hβ_pos
      rw [matrixBoundG_of_nonpos M hβ_pos]
      have hlow := inv_matrixKoranyiNorm_mul_le_koranyiNorm_matrixAct hM hMinv_fin hMinv_pos x
      have hlow_pos : 0 < (matrixKoranyiNorm M⁻¹)⁻¹ * koranyiNorm x := by positivity
      calc koranyiNorm (matrixAct M x) ^ β
        _ ≤ ((matrixKoranyiNorm M⁻¹)⁻¹ * koranyiNorm x) ^ β :=
            Real.rpow_le_rpow_of_nonpos hlow_pos hlow hβ_pos
        _ = (matrixKoranyiNorm M⁻¹)⁻¹ ^ β * koranyiNorm x ^ β :=
            Real.mul_rpow (inv_nonneg.mpr hMinv_pos.le) hx_pos.le
        _ = matrixKoranyiNorm M⁻¹ ^ (-β) * koranyiNorm x ^ β := by
            rw [Real.inv_rpow hMinv_pos.le, Real.rpow_neg hMinv_pos.le]

private lemma continuous_koranyiNorm_aux (n : ℕ) : Continuous (koranyiNorm (n := n)) :=
  (continuous_id.dist continuous_const).congr fun η ↦ HeisenbergGroupN.dist_one_right η

/-- Borel measurability of $y \mapsto \|A(y)\|$ for any entrywise measurable matrix function
$A : \mathbb{H}^n \to \mathrm{Mat}_{2n+1}(\mathbb{R})$. -/
theorem measurable_matrixKoranyiNorm_comp {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    Measurable (fun y ↦ matrixKoranyiNorm (A y)) := by
  have hsec : SecondCountableTopology (HeisenbergGroupN n) :=
    HeisenbergGroupN.coords.isInducing.secondCountableTopology
  let S : Set (HeisenbergGroupN n) := {x | x ≠ 1}
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  let g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ → HeisenbergGroupN n → ℝ :=
    fun M x ↦ koranyiNorm (matrixAct M x) / koranyiNorm x
  have hg_cont_x : ∀ M, ContinuousOn (g M) S := by
    intro M x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ (continuous_koranyiNorm_aux n).continuousAt ?_
    · exact ((continuous_koranyiNorm_aux n).comp (continuous_matrixAct M)).continuousAt
    · rw [ne_eq, ← HeisenbergGroupN.dist_one_right, dist_eq_zero]
      exact hx
  have hnorm_eq : ∀ M, matrixKoranyiNorm M = ⨆ x : D, g M x.1 := by
    intro M
    have hD_ne : Nonempty D := by
      have hS_ne : S.Nonempty := by
        have := nontrivial_heisenbergGroupN n
        obtain ⟨x, hx⟩ := exists_ne (1 : HeisenbergGroupN n)
        exact ⟨x, hx⟩
      obtain ⟨x₀, hx₀S⟩ := hS_ne
      obtain ⟨d, hdD, _⟩ := Metric.mem_closure_iff.mp (hD_dense hx₀S) 1 zero_lt_one
      exact ⟨⟨d, hdD⟩⟩
    by_cases hfin : HasFiniteMatrixKoranyiNorm M
    · have hbdd_D : BddAbove (Set.range fun x : D ↦ g M x.1) := by
        obtain ⟨C, hC⟩ := hfin
        refine ⟨C, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact hC ⟨x.1, hD_sub x.2, rfl⟩
      apply le_antisymm
      · rw [matrixKoranyiNorm_def]
        refine csSup_le ?_ ?_
        · obtain ⟨x⟩ := hD_ne
          exact ⟨g M x.1, x.1, hD_sub x.2, rfl⟩
        · rintro _ ⟨x, hxS, rfl⟩
          have hmem_cl : x ∈ closure D := hD_dense hxS
          have hcont_at : ContinuousWithinAt (g M) D x :=
            (hg_cont_x M x hxS).mono hD_sub
          have himg_cl : g M x ∈ closure (g M '' D) :=
            hcont_at.mem_closure_image hmem_cl
          have hsub_ic : g M '' D ⊆ Set.Iic (⨆ d : D, g M d.1) := by
            rintro _ ⟨d, hd, rfl⟩
            exact le_ciSup hbdd_D ⟨d, hd⟩
          exact (isClosed_Iic.closure_subset_iff.mpr hsub_ic) himg_cl
      · refine ciSup_le fun x ↦ ?_
        exact le_csSup hfin ⟨x.1, hD_sub x.2, rfl⟩
    · have hnot_D : ¬ BddAbove (Set.range fun x : D ↦ g M x.1) := by
        intro hbdd_D
        apply hfin
        obtain ⟨C, hC⟩ := hbdd_D
        refine ⟨C, ?_⟩
        rintro _ ⟨x, hxS, rfl⟩
        have hmem_cl : x ∈ closure D := hD_dense hxS
        have hcont_at : ContinuousWithinAt (g M) D x :=
          (hg_cont_x M x hxS).mono hD_sub
        have himg_cl : g M x ∈ closure (g M '' D) :=
          hcont_at.mem_closure_image hmem_cl
        have hsub_ic : g M '' D ⊆ Set.Iic C := by
          rintro _ ⟨d, hd, rfl⟩
          exact hC ⟨⟨d, hd⟩, rfl⟩
        exact (isClosed_Iic.closure_subset_iff.mpr hsub_ic) himg_cl
      rw [matrixKoranyiNorm_def, Real.sSup_of_not_bddAbove hfin,
        iSup, Real.sSup_of_not_bddAbove hnot_D]
  have hcount : Countable D := hD_count.to_subtype
  have hA_fun : Measurable (fun y (p : Fin (2 * n + 1) × Fin (2 * n + 1)) ↦ A y p.1 p.2) :=
    Measurable.of_eval fun p ↦ hA p.1 p.2
  have hmeas_sup : Measurable (fun y ↦ ⨆ x : D, g (A y) x.1) := by
    refine Measurable.iSup fun x ↦ ?_
    let h_cont : (Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ) → ℝ :=
      fun f ↦
        koranyiNorm (HeisenbergGroupN.coords.symm
          (fun i ↦ ∑ j : Fin (2 * n + 1), f (i, j) * HeisenbergGroupN.coords x.1 j)) /
          koranyiNorm x.1
    have hh_cont : Continuous h_cont := by
      have h1 : Continuous (fun f : Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ ↦
          fun i ↦ ∑ j : Fin (2 * n + 1), f (i, j) * HeisenbergGroupN.coords x.1 j) := by
        refine continuous_pi fun i ↦ ?_
        have hterm : ∀ j : Fin (2 * n + 1),
            Continuous (fun f : Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ ↦
              f (i, j) * HeisenbergGroupN.coords x.1 j) := fun j ↦
          (continuous_apply (i, j)).mul continuous_const
        refine Finset.univ.induction_on continuous_const fun j s hj ih ↦ ?_
        have heq_s : (fun f : Fin (2 * n + 1) × Fin (2 * n + 1) → ℝ ↦
              ∑ j' ∈ insert j s, f (i, j') * HeisenbergGroupN.coords x.1 j') =
            fun f ↦ f (i, j) * HeisenbergGroupN.coords x.1 j +
              ∑ j' ∈ s, f (i, j') * HeisenbergGroupN.coords x.1 j' := by
          ext f
          exact Finset.sum_insert hj
        rw [heq_s]
        exact (hterm j).add ih
      exact (((continuous_koranyiNorm_aux n).comp
        HeisenbergGroupN.coords.symm.continuous).comp h1).div_const _
    have heq : (fun y ↦ g (A y) x.1) = h_cont ∘
        (fun y (p : Fin (2 * n + 1) × Fin (2 * n + 1)) ↦ A y p.1 p.2) := by
      ext y
      simp only [Function.comp_apply, g, h_cont, matrixAct_def]
      rfl
    rw [heq]
    exact hh_cont.measurable.comp hA_fun
  simpa only [hnorm_eq] using hmeas_sup

/-- Borel measurability of $y \mapsto |\det(A(y)^{-1})|$ for any entrywise measurable matrix
function $A : \mathbb{H}^n \to \mathrm{Mat}_{2n+1}(\mathbb{R})$. -/
theorem measurable_abs_det_inv_comp {n : ℕ}
    {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    Measurable (fun y ↦ |(A y)⁻¹.det|) := by
  have hdet_A : Measurable (fun y ↦ (A y).det) := by
    simp_rw [Matrix.det_apply']
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul measurable_const ?_
    exact Finset.measurable_prod _ fun i _ ↦ hA (σ i) i
  have heq : (fun y ↦ (A y)⁻¹.det) = (fun y ↦ ((A y).det)⁻¹) := by
    ext y
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hmeas_inv : Measurable (fun y ↦ ((A y).det)⁻¹) := hdet_A.inv
  rw [← heq] at hmeas_inv
  exact hmeas_inv.norm

end MatrixLemmas

/-! ### 3. Power-Weight Ball Measure Formula (Eq. (2.4)) and Muckenhoupt Classes -/

section PowerWeights

private lemma lintegral_Ioc_rpow {s : ℝ} (hs : -1 < s) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t : ℝ in Ioc 0 a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ s) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hs
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 a), 0 ≤ t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
    ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hs),
    Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioi_rpow {s : ℝ} (hs : s < -1) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (-a ^ (s + 1) / (s + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ s) (Ioi a) := integrableOn_Ioi_rpow_of_lt hs ha
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi a), 0 ≤ t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_Ioi_rpow_of_lt hs ha]

private lemma volume_ball_inter_le_koranyiNorm {n : ℕ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    volume (Metric.ball (1 : HeisenbergGroupN n) R ∩ {x : HeisenbergGroupN n | t ≤ koranyiNorm x}) =
      if t < R then unitKoranyiBallVol n * ENNReal.ofReal (R ^ homDim n - t ^ homDim n) else 0 := by
  split_ifs with htR
  · have hsub : Metric.ball (1 : HeisenbergGroupN n) t ⊆ Metric.ball (1 : HeisenbergGroupN n) R :=
      Metric.ball_subset_ball htR.le
    have hdiff : Metric.ball (1 : HeisenbergGroupN n) R ∩ {x | t ≤ koranyiNorm x} =
        Metric.ball (1 : HeisenbergGroupN n) R \ Metric.ball (1 : HeisenbergGroupN n) t := by
      ext x
      simp [not_lt]
    rw [hdiff, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      (volume_ball_lt_top (1 : HeisenbergGroupN n) t).ne,
      volume_ball_eq_rpow _ hR, volume_ball_eq_rpow _ ht,
      ← ENNReal.mul_sub (fun _ _ ↦ (unitKoranyiBallVol_lt_top n).ne),
      ← ENNReal.ofReal_sub _ (by positivity)]
  · push Not at htR
    have hemp : Metric.ball (1 : HeisenbergGroupN n) R ∩
        {x : HeisenbergGroupN n | t ≤ koranyiNorm x} = ∅ := by
      ext x
      simp only [Metric.mem_ball, HeisenbergGroupN.dist_one_right, mem_inter_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx
      exact hx.trans_le htR
    rw [hemp, measure_empty]

private lemma volume_ball_inter_lt_inv_koranyiNorm {n : ℕ}
    [DecidableEq (HeisenbergGroupN n)] {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    volume (Metric.ball (1 : HeisenbergGroupN n) R ∩
        {x : HeisenbergGroupN n | t < if x = 1 then 0 else (koranyiNorm x)⁻¹}) =
      unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ homDim n) := by
  have hset : Metric.ball (1 : HeisenbergGroupN n) R ∩
      {x : HeisenbergGroupN n | t < if x = 1 then 0 else (koranyiNorm x)⁻¹} =
      Metric.ball (1 : HeisenbergGroupN n) (min R t⁻¹) \ {(1 : HeisenbergGroupN n)} := by
    ext x
    simp only [Metric.mem_ball, HeisenbergGroupN.dist_one_right, mem_inter_iff, mem_ofPred_eq,
      Set.mem_sdiff, mem_singleton_iff, lt_min_iff]
    by_cases hx : x = 1
    · subst hx
      simp [ht.not_gt]
    · simp only [hx, ite_false, not_false_eq_true, and_true, and_congr_right_iff]
      intro _
      have hpos : 0 < koranyiNorm x :=
        lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
      rw [lt_inv_comm₀ ht hpos]
  rw [hset, measure_sdiff_null (measure_singleton (1 : HeisenbergGroupN n)),
    volume_ball_eq_rpow _ (lt_min hR (inv_pos.mpr ht))]

/-- **Equation (2.4)** (`main.tex:224`–`226`): For any $\beta > -Q$ and $R > 0$, the power weight
$v(x) = |x|_h^\beta$ satisfies
$\int_{B(0, R)} |x|_h^\beta\,dx = \frac{Q \Omega_Q}{Q + \beta} R^{Q + \beta}$. -/
theorem weightedSetMeasure_powerWeight_ball {n : ℕ} {β R : ℝ}
    (hβ : -homDim n < β) (hR : 0 < R) :
    weightedSetMeasure
        (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β))
        (Metric.ball (1 : HeisenbergGroupN n) R) =
      ENNReal.ofReal ((homDim n * (unitKoranyiBallVol n).toReal / (homDim n + β)) *
        R ^ (homDim n + β)) := by
  classical
  set Q := homDim n
  have hQ : 0 < Q := homDim_pos n
  have hQβ : 0 < Q + β := by linarith
  have hu_eq : ENNReal.ofReal (unitKoranyiBallVol n).toReal = unitKoranyiBallVol n :=
    ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne
  rw [weightedSetMeasure_def]
  rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
  · set γ := -β
    have hγ : 0 < γ := neg_pos.mpr hβ_neg
    have hQγ : 0 < Q - γ := by
      dsimp [γ]
      linarith
    let g : HeisenbergGroupN n → ℝ := fun x ↦ if x = 1 then 0 else (koranyiNorm x)⁻¹
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_singleton 1) measurable_const (measurable_koranyiNorm n).inv
    have hae : (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β)) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (g x ^ γ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))] with x hx
      have hx' : x ≠ 1 := hx
      dsimp [g]
      rw [ite_eq_right fun h ↦ absurd h hx', ← Real.rpow_neg_one,
        ← Real.rpow_mul (koranyiNorm_nonneg x)]
      congr 2
      dsimp [γ]
      ring
    have hg_nonneg : ∀ᵐ x ∂(volume.restrict (Metric.ball (1 : HeisenbergGroupN n) R)), 0 ≤ g x := by
      refine Eventually.of_forall fun x ↦ ?_
      dsimp [g]
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (koranyiNorm_nonneg x)
    rw [lintegral_congr_ae (ae_restrict_of_ae hae),
      lintegral_rpow_eq_lintegral_meas_lt_mul
        (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) R))
        hg_nonneg hg_meas.aemeasurable hγ]
    have hmeas_eq : EqOn
        (fun t : ℝ ↦ (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) R)) {a | t < g a} *
          ENNReal.ofReal (t ^ (γ - 1)))
        (fun t : ℝ ↦ unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ Q) *
          ENNReal.ofReal (t ^ (γ - 1)))
        (Ioi 0) := by
      intro t ht
      dsimp only
      congr 1
      have hset_eq : {a : HeisenbergGroupN n | t < g a} = g ⁻¹' Ioi t := rfl
      rw [hset_eq, Measure.restrict_apply (hg_meas measurableSet_Ioi), inter_comm]
      exact volume_ball_inter_lt_inv_koranyiNorm hR ht
    rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_eq]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 R⁻¹ ∪ Ioi R⁻¹ :=
      (Ioc_union_Ioi_eq_Ioi (inv_pos.mpr hR).le).symm
    rw [hsplit, Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
      lintegral_add_measure]
    have hpart1 : ∫⁻ t : ℝ in Ioc 0 R⁻¹,
        unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ Q) * ENNReal.ofReal (t ^ (γ - 1)) =
        unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q) *
          ENNReal.ofReal ((R⁻¹) ^ γ / γ) := by
      have hcongr : EqOn
          (fun t : ℝ ↦ unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ Q) *
            ENNReal.ofReal (t ^ (γ - 1)))
          (fun t : ℝ ↦ (unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q)) *
            ENNReal.ofReal (t ^ (γ - 1)))
          (Ioc 0 R⁻¹) := by
        intro t ht
        dsimp only
        have hle : R ≤ t⁻¹ := (le_inv_comm₀ ht.1 hR).mp ht.2
        rw [min_eq_left hle]
      have hγ1 : γ - 1 + 1 = γ := by ring
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (unitKoranyiBallVol_lt_top n).ne
          ENNReal.ofReal_ne_top),
        lintegral_Ioc_rpow (by linarith) (inv_pos.mpr hR), hγ1]
    have hpart2 : ∫⁻ t : ℝ in Ioi R⁻¹,
        unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ Q) * ENNReal.ofReal (t ^ (γ - 1)) =
        unitKoranyiBallVol n * ENNReal.ofReal (-((R⁻¹) ^ (γ - Q)) / (γ - Q)) := by
      have hcongr : EqOn
          (fun t : ℝ ↦ unitKoranyiBallVol n * ENNReal.ofReal ((min R t⁻¹) ^ Q) *
            ENNReal.ofReal (t ^ (γ - 1)))
          (fun t : ℝ ↦ unitKoranyiBallVol n * ENNReal.ofReal (t ^ (γ - Q - 1)))
          (Ioi R⁻¹) := by
        intro t ht
        dsimp only
        have ht0 : 0 < t := (inv_pos.mpr hR).trans ht
        have hlt : t⁻¹ < R := (inv_lt_comm₀ hR ht0).mp ht
        rw [min_eq_right hlt.le, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_neg_one, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 3
        ring
      have hγQ1 : γ - Q - 1 + 1 = γ - Q := by ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_const_mul' _ _ (unitKoranyiBallVol_lt_top n).ne,
        lintegral_Ioi_rpow (by linarith) (inv_pos.mpr hR), hγQ1]
    have hnonneg2 : 0 ≤ -((R⁻¹) ^ (γ - Q)) / (γ - Q) :=
      div_nonneg_of_nonpos (Right.neg_nonpos_iff.mpr (by positivity)) (by linarith)
    rw [hpart1, hpart2, ← hu_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg ENNReal.toReal_nonneg hnonneg2),
      ← ENNReal.ofReal_mul hγ.le]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have hpow1 : R ^ Q * ((R⁻¹) ^ γ / γ) = R ^ (Q - γ) / γ := by
      rw [Real.inv_rpow hR.le, Real.rpow_sub hR]
      ring
    have hpow2 : -((R⁻¹) ^ (γ - Q)) / (γ - Q) = R ^ (Q - γ) / (Q - γ) := by
      rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, ← neg_sub Q γ, neg_div_neg_eq, neg_neg]
    have hmul_assoc1 : (unitKoranyiBallVol n).toReal * R ^ Q * ((R⁻¹) ^ γ / γ) =
        (unitKoranyiBallVol n).toReal * (R ^ (Q - γ) / γ) := by
      rw [mul_assoc, hpow1]
    have hmul_assoc2 : (unitKoranyiBallVol n).toReal * (-((R⁻¹) ^ (γ - Q)) / (γ - Q)) =
        (unitKoranyiBallVol n).toReal * (R ^ (Q - γ) / (Q - γ)) := by
      rw [hpow2]
    have hQγ_eq : Q - γ = Q + β := by
      dsimp [γ]
      ring
    rw [hmul_assoc1, hmul_assoc2, ← mul_add, ← mul_assoc, hQγ_eq]
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hQβ_ne : Q + β ≠ 0 := hQβ.ne'
    field_simp [hγ_ne, hQβ_ne]
    dsimp [γ]
    ring
  · simp only [Real.rpow_zero, ENNReal.ofReal_one, setLIntegral_one, add_zero]
    rw [volume_ball_eq_rpow _ hR, ← hu_eq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_div_cancel_left₀ _ hQ.ne', mul_comm]
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _
      (Eventually.of_forall fun _ ↦ koranyiNorm_nonneg _)
      (measurable_koranyiNorm n).aemeasurable hβ_pos]
    have hmeas_eq : EqOn
        (fun t : ℝ ↦ (volume.restrict (Metric.ball (1 : HeisenbergGroupN n) R))
          {a | t ≤ koranyiNorm a} * ENNReal.ofReal (t ^ (β - 1)))
        (fun t : ℝ ↦ (if t < R then unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q - t ^ Q) else 0) *
          ENNReal.ofReal (t ^ (β - 1)))
        (Ioi 0) := by
      intro t ht
      dsimp only
      congr 1
      have hset_eq : {a : HeisenbergGroupN n | t ≤ koranyiNorm a} =
          koranyiNorm ⁻¹' Ici t := rfl
      rw [hset_eq, Measure.restrict_apply ((measurable_koranyiNorm n) measurableSet_Ici),
        inter_comm]
      exact volume_ball_inter_le_koranyiNorm hR ht
    rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_eq]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
    rw [hsplit, Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
      lintegral_add_measure]
    have hpart2 : ∫⁻ t : ℝ in Ioi R,
        (if t < R then unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q - t ^ Q) else 0) *
          ENNReal.ofReal (t ^ (β - 1)) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun a ha ↦ ?_
      simp [not_lt.mpr (le_of_lt ha)]
    have hpart1 : ∫⁻ t : ℝ in Ioc 0 R,
        (if t < R then unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q - t ^ Q) else 0) *
          ENNReal.ofReal (t ^ (β - 1)) =
        unitKoranyiBallVol n *
          ENNReal.ofReal (R ^ (Q + β) * (1 / β - 1 / (Q + β))) := by
      have hcongr :
          (fun t : ℝ ↦
            (if t < R then unitKoranyiBallVol n * ENNReal.ofReal (R ^ Q - t ^ Q) else 0) *
            ENNReal.ofReal (t ^ (β - 1))) =ᵐ[volume.restrict (Ioc 0 R)]
            fun t ↦ unitKoranyiBallVol n *
              ENNReal.ofReal (R ^ Q * t ^ (β - 1) - t ^ (Q + β - 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.mpr (measure_singleton R)] with t ht hne
        have htR : t < R := lt_of_le_of_ne ht.2 hne
        have ht0 : 0 < t := ht.1
        rw [ite_eq_left htR, mul_assoc,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.rpow_le_rpow ht0.le htR.le hQ.le))]
        congr 2
        rw [sub_mul, ← Real.rpow_add ht0]
        congr 2
        ring
      rw [lintegral_congr_ae hcongr,
        lintegral_const_mul' _ _ (unitKoranyiBallVol_lt_top n).ne]
      congr 1
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ R ^ Q * t ^ (β - 1)) volume 0 R :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (Q + β - 1)) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 R),
          0 ≤ R ^ Q * t ^ (β - 1) - t ^ (Q + β - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        have : t ^ (Q + β - 1) = t ^ Q * t ^ (β - 1) := by
          rw [← Real.rpow_add ht0]
          congr 1
          ring
        rw [this, ← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht0.le ht.2 hQ.le)) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint1.sub hint2).1 hnonneg,
        ← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
      congr 1
      have h1 : β - 1 + 1 = β := by ring
      have h2 : Q + β - 1 + 1 = Q + β := by ring
      rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hR]
      ring
    rw [hpart1, hpart2, add_zero, ← hu_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hβ_pos.le]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have hQβ_ne : Q + β ≠ 0 := hQβ.ne'
    field_simp [hβ_ne, hQβ_ne]
    ring

theorem weightedSetMeasure_powerWeight_dyadicBall {n : ℕ} {β : ℝ} (hβ : -homDim n < β) (k : ℤ) :
    weightedSetMeasure
        (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β))
        (dyadicBall n k) =
      ENNReal.ofReal ((homDim n * (unitKoranyiBallVol n).toReal / (homDim n + β)) *
        ((2 : ℝ) ^ k) ^ (homDim n + β)) :=
  weightedSetMeasure_powerWeight_ball hβ (zpow_pos (by norm_num) k)

/-- **Section 2 (`main.tex:173`–`175`)**: For $-Q < \alpha \le 0$, the power weight
$w(x) = |x|_h^\alpha$ belongs to the Muckenhoupt class $A_1(\mathbb{H}^n)$. -/
theorem isMuckenhouptOne_powerWeight {n : ℕ} {α : ℝ}
    (hα_low : -homDim n < α) (hα_hi : α ≤ 0) :
    IsMuckenhouptOne (volume : Measure (HeisenbergGroupN n))
      (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ α)) := by
  set Q := homDim n
  have hQ : 0 < Q := homDim_pos n
  have hQα : 0 < Q + α := by linarith
  let w : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ α)
  have hw_meas : Measurable w :=
    Measurable.ennreal_ofReal ((measurable_koranyiNorm n).pow_const α)
  have hw_pos : ∀ᵐ x ∂(volume : Measure (HeisenbergGroupN n)), 0 < w x ∧ w x < ∞ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))] with x hx
    have hx_pos : 0 < koranyiNorm x :=
      lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
    exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx_pos α), ENNReal.ofReal_lt_top⟩
  let C₀ : ℝ := (3 : ℝ) ^ Q * (Q / (Q + α))
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    positivity
  refine ⟨hw_meas.aemeasurable, hw_pos, ⟨C₀.toNNReal, ?_⟩⟩
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))] with x hx
  have hx_pos : 0 < koranyiNorm x :=
      lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
  rw [TauCeti.uncenteredMaximalFunction_def, iSup_le_iff]
  intro x₀
  rw [iSup_le_iff]
  intro r
  rw [iSup_le_iff]
  intro hxB
  have hr : 0 < r := Metric.pos_of_mem_ball hxB
  have hB0 : volume (Metric.ball x₀ r) ≠ 0 := (volume_ball_pos x₀ hr).ne'
  have hBt : volume (Metric.ball x₀ r) ≠ ⊤ := (volume_ball_lt_top x₀ r).ne
  rw [setLAverage_eq, ENNReal.div_le_iff hB0 hBt]
  simp only [eNorm_eq_self]
  by_cases hnear : koranyiNorm x₀ ≤ 2 * r
  · have hsub : Metric.ball x₀ r ⊆ Metric.ball (1 : HeisenbergGroupN n) (3 * r) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      rw [HeisenbergGroupN.dist_one_right]
      calc koranyiNorm z = koranyiNorm (x₀ * (x₀⁻¹ * z)) := by group
        _ ≤ koranyiNorm x₀ + koranyiNorm (x₀⁻¹ * z) := koranyiNorm_mul_le x₀ (x₀⁻¹ * z)
        _ < 2 * r + r := add_lt_add_of_le_of_lt hnear hz
        _ = 3 * r := by ring
    have hx3r : koranyiNorm x ≤ 3 * r := by
      have hmem := hsub hxB
      rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right] at hmem
      exact hmem.le
    have hlow_w : ENNReal.ofReal ((3 * r) ^ α) ≤ w x :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx_pos hx3r hα_hi)
    have hint_le' : ∫⁻ z in Metric.ball x₀ r, w z ≤
        weightedSetMeasure w (Metric.ball (1 : HeisenbergGroupN n) (3 * r)) :=
      lintegral_mono_set hsub
    rw [weightedSetMeasure_powerWeight_ball hα_low (by positivity)] at hint_le'
    have hvolB : volume (Metric.ball x₀ r) = unitKoranyiBallVol n * ENNReal.ofReal (r ^ Q) :=
      volume_ball_eq_rpow x₀ hr
    calc ∫⁻ z in Metric.ball x₀ r, w z
      _ ≤ ENNReal.ofReal ((Q * (unitKoranyiBallVol n).toReal / (Q + α)) * (3 * r) ^ (Q + α)) :=
          hint_le'
      _ ≤ (C₀.toNNReal : ℝ≥0∞) * w x * volume (Metric.ball x₀ r) := by
          rw [hvolB, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C₀ hC₀_pos.le,
            ← ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne]
          refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hlow_w _) _)
          rw [← ENNReal.ofReal_mul hC₀_pos.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3r : (3 * r) ^ (Q + α) = 3 ^ Q * (3 * r) ^ α * r ^ Q := by
            rw [Real.rpow_add (by positivity), Real.mul_rpow zero_le_three hr.le]
            ring
          rw [h3r, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          dsimp [C₀]
          ring_nf
          exact le_rfl
  · push Not at hnear
    have hx_up : koranyiNorm x < 3 * (koranyiNorm x₀ / 2) := by
      have hrev := abs_koranyiNorm_sub_le x x₀
      have hdist : koranyiNorm (x₀⁻¹ * x) < r := hxB
      have h1 : koranyiNorm x - koranyiNorm x₀ < r := (le_abs_self _).trans_lt
        (hrev.trans_lt hdist)
      linarith
    have hw_x : ENNReal.ofReal ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) ≤ w x := by
      rw [← Real.mul_rpow zero_le_three (by linarith)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hx_pos hx_up.le hα_hi)
    have hpt : ∀ z ∈ Metric.ball x₀ r, w z ≤ ENNReal.ofReal ((koranyiNorm x₀ / 2) ^ α) := by
      intro z hz
      have hrev := abs_koranyiNorm_sub_le z x₀
      have hdist : koranyiNorm (x₀⁻¹ * z) < r := hz
      have h1 : koranyiNorm x₀ - koranyiNorm z < r := (le_abs_self _).trans_lt
        ((abs_sub_comm _ _).trans_lt (hrev.trans_lt hdist))
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα_hi)
    calc ∫⁻ z in Metric.ball x₀ r, w z
      _ ≤ ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal ((koranyiNorm x₀ / 2) ^ α) :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal ((koranyiNorm x₀ / 2) ^ α) * volume (Metric.ball x₀ r) :=
          setLIntegral_const _ _
      _ ≤ (C₀.toNNReal : ℝ≥0∞) * w x * volume (Metric.ball x₀ r) := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C₀ hC₀_pos.le]
          refine le_trans ?_ (mul_le_mul_right hw_x _)
          rw [← ENNReal.ofReal_mul hC₀_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3Q : (3 : ℝ) ^ (-α) ≤ (3 : ℝ) ^ Q :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hQQ : (1 : ℝ) ≤ Q / (Q + α) := (one_le_div hQα).mpr (by linarith)
          have h1_le : (1 : ℝ) ≤ C₀ * (3 : ℝ) ^ α := by
            calc (1 : ℝ) = (3 : ℝ) ^ (-α) * (3 : ℝ) ^ α := by
                  rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
              _ ≤ ((3 : ℝ) ^ Q * (Q / (Q + α))) * (3 : ℝ) ^ α := by
                  gcongr
                  nlinarith
              _ = C₀ * (3 : ℝ) ^ α := rfl
          have hhalf_nn : 0 ≤ (koranyiNorm x₀ / 2) ^ α := Real.rpow_nonneg (by linarith) α
          calc (koranyiNorm x₀ / 2) ^ α
            _ = 1 * (koranyiNorm x₀ / 2) ^ α := (one_mul _).symm
            _ ≤ (C₀ * (3 : ℝ) ^ α) * (koranyiNorm x₀ / 2) ^ α := by gcongr
            _ = C₀ * ((3 : ℝ) ^ α * (koranyiNorm x₀ / 2) ^ α) := mul_assoc _ _ _

/-- **Section 2 (`main.tex:173`–`175`)**: For $1 < p < \infty$ and $-Q < \alpha < Q(p - 1)$, the
power weight $w(x) = |x|_h^\alpha$ belongs to the Muckenhoupt class $A_p(\mathbb{H}^n)$. -/
theorem isMuckenhouptWeight_powerWeight {n : ℕ} {p α : ℝ} (hp : 1 < p)
    (hα_low : -homDim n < α) (hα_hi : α < homDim n * (p - 1)) :
    IsMuckenhouptWeight (volume : Measure (HeisenbergGroupN n)) p
      (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ α)) := by
  rcases le_or_gt α 0 with hα_nonpos | hα_pos
  · exact (isMuckenhouptOne_powerWeight hα_low hα_nonpos).isMuckenhouptWeight hp
  · set Q := homDim n
    have hQ : 0 < Q := homDim_pos n
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    set γ := -α / (p - 1)
    have hγ_low : -Q < γ := by
      dsimp [γ]
      rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hp1]
      exact hα_hi
    have hγ_hi : γ ≤ 0 := by
      dsimp [γ]
      rw [neg_div, Right.neg_nonpos_iff]
      positivity
    have hw_dual := isMuckenhouptOne_powerWeight hγ_low hγ_hi
    have hw_dual_Ap : IsMuckenhouptWeight (volume : Measure (HeisenbergGroupN n)) (p / (p - 1))
        (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ γ)) :=
      hw_dual.isMuckenhouptWeight ((one_lt_div hp1).mpr (by linarith))
    have hconj : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    have hdual_Ap :=
      (isMuckenhouptWeight_dual_iff hconj.symm hw_dual_Ap.1 hw_dual_Ap.2.1).mpr hw_dual_Ap
    refine hdual_Ap.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : HeisenbergGroupN n))] with x hx
    have hx_pos : 0 < koranyiNorm x :=
      lt_of_le_of_ne (koranyiNorm_nonneg x) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hx))
    have hdiv : p / (p - 1) - 1 = 1 / (p - 1) := by
      field_simp [hp1.ne']
      ring
    rw [hdiv, one_div_one_div, ENNReal.rpow_neg,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx_pos.le γ) hp1.le,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx_pos γ) (p - 1))]
    congr 1
    rw [← Real.rpow_neg (Real.rpow_nonneg hx_pos.le γ), ← Real.rpow_mul hx_pos.le]
    congr 1
    dsimp [γ]
    field_simp [hp1.ne']

end PowerWeights

/-! ### 4. Homogeneous Weighted Herz Space Properties (Definition 2.5, `main.tex:196`–`202`) -/

section HerzSpaceProperties

/-- **Definition 2.5** (`main.tex:196`–`201`): Whenever every centered dyadic ball $B_k$ has
positive finite $w$-measure ($0 < w(B_k) < \infty$) and $0 < p, q < \infty$, a Borel measurable
function $f$ belongs to the homogeneous weighted Herz space $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$
if and only if $\|f\|_{\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)} < \infty$ (finiteness of the Herz
quasi-norm automatically implies local $L^q(w)$-integrability on compact subsets of
$\mathbb{H}^n \setminus \{1\}$). -/
theorem memWeightedHerz_iff_weightedHerzENNReal_lt_top {n : ℕ} {α p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : HeisenbergGroupN n → ℝ≥0∞}
    (hw_ball : ∀ k : ℤ, 0 < weightedSetMeasure w (dyadicBall n k) ∧
      weightedSetMeasure w (dyadicBall n k) < ⊤)
    {f : HeisenbergGroupN n → ℝ} (hf : Measurable f) :
    MemWeightedHerz α p q w f ↔ weightedHerzENNReal α p q w f < ⊤ := by
  refine ⟨fun h ↦ h.2, fun hfin ↦ ⟨⟨hf, ?_⟩, hfin⟩⟩
  intro K hKU hK_comp
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [weightedLpENNReal_def, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]
    exact ENNReal.zero_lt_top
  · have hcont : ContinuousOn (koranyiNorm (n := n)) K :=
      (continuous_koranyiNorm_aux n).continuousOn
    obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_comp.exists_isMinOn hKne hcont
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK_comp.exists_isMaxOn hKne hcont
    have hmin_pos : 0 < koranyiNorm x_min := by
      have hne1 : x_min ≠ 1 := hKU hx_min_K
      rw [← HeisenbergGroupN.dist_one_right]
      exact dist_pos.mpr hne1
    have hmax_pos : 0 < koranyiNorm x_max := hmin_pos.trans_le (hx_min hx_max_K)
    let k₀ : ℤ := Int.floor (Real.logb 2 (koranyiNorm x_min))
    let k₁ : ℤ := Int.floor (Real.logb 2 (koranyiNorm x_max)) + 1
    have hK_cov : K ⊆ ⋃ k ∈ Finset.Icc (k₀ + 1) k₁, dyadicAnnulus n k := by
      intro x hxK
      have hx_lo : koranyiNorm x_min ≤ koranyiNorm x := hx_min hxK
      have hx_hi : koranyiNorm x ≤ koranyiNorm x_max := hx_max hxK
      have hx_pos : 0 < koranyiNorm x := hmin_pos.trans_le hx_lo
      let d : ℤ := Int.floor (Real.logb 2 (koranyiNorm x))
      have hlog_x : (2 : ℝ) ^ Real.logb 2 (koranyiNorm x) = koranyiNorm x :=
        Real.rpow_logb (by norm_num) (by norm_num) hx_pos
      have hd_le : (2 : ℝ) ^ d ≤ koranyiNorm x := by
        rw [← hlog_x, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
      have hd_lt : koranyiNorm x < (2 : ℝ) ^ (d + 1) := by
        rw [← hlog_x, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
      have hk₀_le_d : k₀ ≤ d :=
        Int.floor_mono ((Real.logb_le_logb one_lt_two hmin_pos hx_pos).mpr hx_lo)
      have hd_le_max : d ≤ Int.floor (Real.logb 2 (koranyiNorm x_max)) :=
        Int.floor_mono ((Real.logb_le_logb one_lt_two hx_pos hmax_pos).mpr hx_hi)
      rw [Set.mem_iUnion]
      refine ⟨d + 1, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      rw [mem_dyadicAnnulus_iff, add_sub_cancel_right]
      exact ⟨hd_le, hd_lt⟩
    have hsum_fin : (∑' k : ℤ,
        weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) *
          weightedLpENNReal q w (dyadicAnnulus n k) f ^ p) < ⊤ := by
      rw [weightedHerzENNReal_def] at hfin
      by_contra htop
      rw [not_lt_top_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hfin
      exact lt_irrefl ⊤ hfin
    have hann_lt_top : ∀ k : ℤ,
        ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ q * w x < ⊤ := by
      intro k
      have hterm_lt : weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) *
          weightedLpENNReal q w (dyadicAnnulus n k) f ^ p < ⊤ :=
        (le_tsum _ k).trans_lt hsum_fin
      obtain ⟨hwk_pos, hwk_top⟩ := hw_ball k
      have hwk_pow_pos : weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) ≠ 0 :=
        (ENNReal.rpow_pos hwk_pos hwk_top.ne).ne'
      have hlp_p_lt : weightedLpENNReal q w (dyadicAnnulus n k) f ^ p < ⊤ := by
        by_contra hlp_top
        rw [not_lt_top_iff] at hlp_top
        rw [hlp_top, ENNReal.mul_top hwk_pow_pos] at hterm_lt
        exact lt_irrefl ⊤ hterm_lt
      have hlp_lt : weightedLpENNReal q w (dyadicAnnulus n k) f < ⊤ := by
        by_contra hlp_top
        rw [not_lt_top_iff] at hlp_top
        rw [hlp_top, ENNReal.top_rpow_of_pos hp] at hlp_p_lt
        exact lt_irrefl ⊤ hlp_p_lt
      rw [weightedLpENNReal_def] at hlp_lt
      by_contra hint_top
      rw [not_lt_top_iff] at hint_top
      rw [hint_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)] at hlp_lt
      exact lt_irrefl ⊤ hlp_lt
    have hbiUnion_le : ∀ (S : Finset ℤ),
        (∫⁻ x in ⋃ k ∈ S, dyadicAnnulus n k, ENNReal.ofReal |f x| ^ q * w x) ≤
          ∑ k ∈ S, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ q * w x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    have hK_int_lt : ∫⁻ x in K, ENNReal.ofReal |f x| ^ q * w x < ⊤ := by
      refine ((lintegral_mono_set hK_cov).trans (hbiUnion_le _)).trans_lt ?_
      exact ENNReal.sum_lt_top.mpr fun k _ ↦ hann_lt_top k
    rw [weightedLpENNReal_def]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le) hK_int_lt.ne

/-- **Section 2, Remark after Definition 2.5 (`main.tex:202`)**: When $w = 1$ and $q = p$
($0 < p < \infty$, $\alpha \in \mathbb{R}$), the unweighted Herz quasi-norm
$\|f\|_{\dot{K}^{\alpha, p}_p(\mathbb{H}^n; 1)}$ is two-sided equivalent to the power-weighted
Lebesgue norm $\|f\|_{L^p(\mathbb{H}^n; |\cdot|_h^{\alpha p})}$. -/
theorem weightedHerzENNReal_one_self_equiv {n : ℕ} (α : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : HeisenbergGroupN n → ℝ,
      ENNReal.ofReal c₁ *
        weightedLpENNReal p (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ (α * p))) Set.univ f ≤
          weightedHerzENNReal α p p 1 f ∧
      weightedHerzENNReal α p p 1 f ≤
        ENNReal.ofReal c₂ *
          weightedLpENNReal p (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ (α * p))) Set.univ f := by
  let Q : ℝ := homDim n
  have hQ : 0 < Q := homDim_pos n
  let u₀ : ℝ := (unitKoranyiBallVol n).toReal
  have hu₀_pos : 0 < u₀ :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  let m_lo : ℝ := min 1 ((2 : ℝ) ^ (-(α * p)))
  let m_hi : ℝ := max 1 ((2 : ℝ) ^ (-(α * p)))
  have hm_lo : 0 < m_lo := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
  have hm_hi : 0 < m_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c₁ : ℝ := (u₀ ^ (α * p / Q) * m_hi⁻¹) ^ (1 / p)
  let c₂ : ℝ := (u₀ ^ (α * p / Q) * m_lo⁻¹) ^ (1 / p)
  refine ⟨c₁, c₂, by positivity, by positivity, ?_⟩
  intro f
  let v : HeisenbergGroupN n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (koranyiNorm x ^ (α * p))
  have hdisj : Pairwise (Disjoint on dyadicAnnulus n) := by
    intro k₁ k₂ hne
    change Disjoint (dyadicAnnulus n k₁) (dyadicAnnulus n k₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_dyadicAnnulus_iff] at hx₁ hx₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hpow : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ (k₂ - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hx₁.2, hx₂.1]
    · exact hne rfl
    · have hpow : (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ (k₁ - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [hx₂.2, hx₁.1]
  have hiUnion_eq : (⋃ k : ℤ, dyadicAnnulus n k) = {(1 : HeisenbergGroupN n)}ᶜ := by
    ext x
    simp only [Set.mem_iUnion, mem_dyadicAnnulus_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk_lo, _⟩ h1
      subst h1
      simp only [koranyiNorm_one] at hk_lo
      linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) (k - 1)]
    · intro hx1
      have hx_pos : 0 < koranyiNorm x := by
        rw [← HeisenbergGroupN.dist_one_right]
        exact dist_pos.mpr hx1
      let d : ℤ := Int.floor (Real.logb 2 (koranyiNorm x))
      have hlog : (2 : ℝ) ^ Real.logb 2 (koranyiNorm x) = koranyiNorm x :=
        Real.rpow_logb (by norm_num) (by norm_num) hx_pos
      refine ⟨d + 1, ?_, ?_⟩
      · rw [add_sub_cancel_right, ← hlog, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
      · rw [← hlog, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
  have huniv_decomp : (∫⁻ x in Set.univ, ENNReal.ofReal |f x| ^ p * v x) =
      ∑' k : ℤ, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x := by
    have huniv : (Set.univ : Set (HeisenbergGroupN n)) =
        {(1 : HeisenbergGroupN n)} ∪ {(1 : HeisenbergGroupN n)}ᶜ :=
      (Set.union_compl_self _).symm
    have hdisj_1 : Disjoint ({(1 : HeisenbergGroupN n)} : Set (HeisenbergGroupN n))
        {(1 : HeisenbergGroupN n)}ᶜ := disjoint_compl_right
    rw [huniv, lintegral_union (measurableSet_singleton 1).compl hdisj_1,
      setLIntegral_measure_zero _ _ (volume_singleton_eq_zero 1), zero_add,
      ← hiUnion_eq, lintegral_iUnion (measurableSet_dyadicAnnulus n) hdisj]
  have hBk_pow : ∀ k : ℤ,
      weightedSetMeasure 1 (dyadicBall n k) ^ (α * p / Q) =
        ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) := by
    intro k
    have h1 : weightedSetMeasure 1 (dyadicBall n k) =
        ENNReal.ofReal (u₀ * ((2 : ℝ) ^ k) ^ Q) := by
      simp only [weightedSetMeasure_def, Pi.one_apply, setLIntegral_one, dyadicBall_def]
      rw [volume_ball_eq_rpow 1 (zpow_pos (zero_lt_two : (0 : ℝ) < 2) k),
        ← ENNReal.ofReal_toReal (unitKoranyiBallVol_lt_top n).ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rw [h1, ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [Real.mul_rpow hu₀_pos.le (Real.rpow_nonneg (zpow_nonneg zero_le_two k) Q),
      ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    congr 2
    field_simp [hQ.ne']
  have hann_v_bounds : ∀ (k : ℤ), ∀ x ∈ dyadicAnnulus n k,
      ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))) ≤ v x ∧
        v x ≤ ENNReal.ofReal (m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p))) := by
    intro k x hx
    rw [mem_dyadicAnnulus_iff] at hx
    have hx_pos : 0 < koranyiNorm x := lt_of_lt_of_le (zpow_pos zero_lt_two _) hx.1
    have hkm1 : ((2 : ℝ) ^ (k - 1)) ^ (α * p) =
        (2 : ℝ) ^ (-(α * p)) * (2 : ℝ) ^ ((k : ℝ) * (α * p)) := by
      rw [← Real.rpow_intCast, Int.cast_sub, Int.cast_one, ← Real.rpow_mul zero_le_two,
        sub_one_mul, Real.rpow_sub zero_lt_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        mul_comm]
    have hk0 : ((2 : ℝ) ^ k) ^ (α * p) = (2 : ℝ) ^ ((k : ℝ) * (α * p)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
    dsimp [v]
    rcases le_or_gt 0 (α * p) with hap | hap
    · constructor
      · refine ENNReal.ofReal_le_ofReal ?_
        calc m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))
          _ ≤ (2 : ℝ) ^ (-(α * p)) * (2 : ℝ) ^ ((k : ℝ) * (α * p)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = ((2 : ℝ) ^ (k - 1)) ^ (α * p) := hkm1.symm
          _ ≤ koranyiNorm x ^ (α * p) := Real.rpow_le_rpow (by positivity) hx.1 hap
      · refine ENNReal.ofReal_le_ofReal ?_
        calc koranyiNorm x ^ (α * p)
          _ ≤ ((2 : ℝ) ^ k) ^ (α * p) := Real.rpow_le_rpow hx_pos.le hx.2.le hap
          _ = 1 * (2 : ℝ) ^ ((k : ℝ) * (α * p)) := by rw [hk0, one_mul]
          _ ≤ m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · constructor
      · refine ENNReal.ofReal_le_ofReal ?_
        calc m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))
          _ ≤ 1 * (2 : ℝ) ^ ((k : ℝ) * (α * p)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = ((2 : ℝ) ^ k) ^ (α * p) := by rw [one_mul, hk0]
          _ ≤ koranyiNorm x ^ (α * p) := Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le hap.le
      · refine ENNReal.ofReal_le_ofReal ?_
        calc koranyiNorm x ^ (α * p)
          _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (α * p) :=
              Real.rpow_le_rpow_of_nonpos (zpow_pos zero_lt_two _) hx.1 hap.le
          _ = (2 : ℝ) ^ (-(α * p)) * (2 : ℝ) ^ ((k : ℝ) * (α * p)) := hkm1
          _ ≤ m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hherz_term : ∀ k : ℤ,
      weightedSetMeasure 1 (dyadicBall n k) ^ (α * p / Q) *
        weightedLpENNReal p 1 (dyadicAnnulus n k) f ^ p =
      ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
        ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p := by
    intro k
    rw [hBk_pow k, weightedLpENNReal_def, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp
  rw [weightedHerzENNReal_def, weightedLpENNReal_def]
  change ENNReal.ofReal c₁ *
      (∫⁻ x in Set.univ, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) ≤
    (∑' k : ℤ, weightedSetMeasure 1 (dyadicBall n k) ^ (α * p / Q) *
      weightedLpENNReal p 1 (dyadicAnnulus n k) f ^ p) ^ (1 / p) ∧
    (∑' k : ℤ, weightedSetMeasure 1 (dyadicBall n k) ^ (α * p / Q) *
      weightedLpENNReal p 1 (dyadicAnnulus n k) f ^ p) ^ (1 / p) ≤
    ENNReal.ofReal c₂ *
      (∫⁻ x in Set.univ, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p)
  simp_rw [hherz_term]
  rw [huniv_decomp]
  constructor
  · have hterm_lo : ∀ k : ℤ,
        ENNReal.ofReal (u₀ ^ (α * p / Q) * m_hi⁻¹) *
          (∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ≤
        ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
          ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p := by
      intro k
      have hint_hi : ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x ≤
          ENNReal.ofReal (m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
            ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (measurableSet_dyadicAnnulus n k) fun x hx ↦ ?_
        calc ENNReal.ofReal |f x| ^ p * v x
          _ ≤ ENNReal.ofReal |f x| ^ p *
                ENNReal.ofReal (m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p))) :=
              mul_le_mul_right (hann_v_bounds k x hx).2 _
          _ = ENNReal.ofReal (m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
                ENNReal.ofReal |f x| ^ p := mul_comm _ _
      calc ENNReal.ofReal (u₀ ^ (α * p / Q) * m_hi⁻¹) *
            (∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x)
        _ ≤ ENNReal.ofReal (u₀ ^ (α * p / Q) * m_hi⁻¹) *
              (ENNReal.ofReal (m_hi * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
                ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) :=
            mul_le_mul_right hint_hi _
        _ = ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
              ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp [hm_hi.ne']
    calc ENNReal.ofReal c₁ *
          (∑' k : ℤ, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p)
      _ = (ENNReal.ofReal (u₀ ^ (α * p / Q) * m_hi⁻¹) *
            ∑' k : ℤ, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ = (∑' k : ℤ, ENNReal.ofReal (u₀ ^ (α * p / Q) * m_hi⁻¹) *
            ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (∑' k : ℤ, ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
            ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (tsum_le_tsum hterm_lo) (by positivity)
  · have hterm_hi : ∀ k : ℤ,
        ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
          (∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) ≤
        ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
          ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x := by
      intro k
      have hint_lo : ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
          (∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) ≤
          ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (measurableSet_dyadicAnnulus n k) fun x hx ↦ ?_
        calc ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))) * ENNReal.ofReal |f x| ^ p
          _ = ENNReal.ofReal |f x| ^ p *
                ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))) := mul_comm _ _
          _ ≤ ENNReal.ofReal |f x| ^ p * v x :=
              mul_le_mul_right (hann_v_bounds k x hx).1 _
      calc ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
            (∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p)
        _ = (ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
              ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p)))) *
              ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp [hm_lo.ne']
        _ = ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
              (ENNReal.ofReal (m_lo * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
                ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) :=
            mul_assoc _ _ _
        _ ≤ ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
              ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x :=
            mul_le_mul_right hint_lo _
    calc (∑' k : ℤ, ENNReal.ofReal (u₀ ^ (α * p / Q) * (2 : ℝ) ^ ((k : ℝ) * (α * p))) *
          ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p) ^ (1 / p)
      _ ≤ (∑' k : ℤ, ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
            ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (tsum_le_tsum hterm_hi) (by positivity)
      _ = (ENNReal.ofReal (u₀ ^ (α * p / Q) * m_lo⁻¹) *
            ∑' k : ℤ, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) := by
          rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal c₂ *
            (∑' k : ℤ, ∫⁻ x in dyadicAnnulus n k, ENNReal.ofReal |f x| ^ p * v x) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-- **Section 2, Remark after Definition 2.5 (`main.tex:202`)**: Set-level coincidence
$\dot{K}^{\alpha, p}_p(\mathbb{H}^n; 1) = L^p(\mathbb{H}^n; |\cdot|_h^{\alpha p})$ for
$\alpha \in \mathbb{R}$ and $0 < p < \infty$. -/
theorem memWeightedHerz_one_self_iff {n : ℕ} (α : ℝ) {p : ℝ} (hp : 0 < p)
    (f : HeisenbergGroupN n → ℝ) :
    MemWeightedHerz α p p 1 f ↔
      Measurable f ∧
        weightedLpENNReal p (fun x ↦ ENNReal.ofReal (koranyiNorm x ^ (α * p))) Set.univ f < ⊤ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := weightedHerzENNReal_one_self_equiv (n := n) α hp
  have hw1_ball : ∀ k : ℤ,
      0 < weightedSetMeasure (1 : HeisenbergGroupN n → ℝ≥0∞) (dyadicBall n k) ∧
        weightedSetMeasure (1 : HeisenbergGroupN n → ℝ≥0∞) (dyadicBall n k) < ⊤ := by
    intro k
    simp only [weightedSetMeasure_def, Pi.one_apply, setLIntegral_one, dyadicBall_def]
    exact ⟨volume_ball_pos 1 (zpow_pos (zero_lt_two : (0 : ℝ) < 2) k), volume_ball_lt_top 1 _⟩
  constructor
  · intro h
    refine ⟨h.1.1, ?_⟩
    have hlo := (heq f).1.trans_lt h.2
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne'] at hlo
    exact lt_irrefl ⊤ hlo
  · rintro ⟨hf, hfin⟩
    rw [memWeightedHerz_iff_weightedHerzENNReal_lt_top hp hp hw1_ball hf]
    exact (heq f).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

end HerzSpaceProperties

end Papers.arxiv_2002_06785
