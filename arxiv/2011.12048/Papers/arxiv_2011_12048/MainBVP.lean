module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2011_12048.Defs

import Mathlib.Analysis.PSeries
import Papers.arxiv_2011_12048.Decay
import Papers.arxiv_2011_12048.FixedPoint
import Papers.arxiv_2011_12048.LinearSturm

/-!
# Main BVP Existence Results, Effective Criteria, and Examples

This module formalizes Section 4 of Došlá–Matucci–Řehák (`arXiv:2011.12048v1`, lines 476–825):
1. Theorem 2: existence of a globally positive decaying solution of the mean
   curvature BVP Eq. (1)–(2) when the linear equation Eq. (14) admits a
   positive nonincreasing (in particular, strictly decreasing) solution on $\mathbb{Z}_m$.
2. Corollary 2: solvability for every $c \in (0, c_0]$ from a positive decreasing
   or nonincreasing solution of Eq. (14) at $c = c_0$.
3. Lemma 6 and the discrete reciprocal Euler remark (Eq. (20), Eq. (23)):
   existence of a positive strictly decreasing recessive solution of
   $\Delta((k+1)^2 \Delta x_k) + \frac{1}{4} x_{k+1} = 0$ on $\mathbb{Z}_1$, together with a
   counterexample to the unshifted substitution claim $u_k = d\,\Delta x_k$ and the two repaired
   reciprocal transformations.
4. Corollary 3, exponential and cubic effective majorant criteria, and Example 2 (Eq. (26)).

## Main declarations

* `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_nonincreasing`,
  `Papers.arxiv_2011_12048.exists_isMeanCurvBVP`: Theorem 2 for positive
  nonincreasing and strictly decreasing majorant solutions.
* `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_le_nonincreasing`,
  `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_le`: Corollary 2.
* `Papers.arxiv_2011_12048.exists_pos_strictAnti_isRecessiveSol_euler`: Lemma 6.
* `Papers.arxiv_2011_12048.erratum_reciprocal_euler_counterexample`,
  `Papers.arxiv_2011_12048.isLinearDiffSol_euler_of_fwdDiff_discrEuler`,
  `Papers.arxiv_2011_12048.isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler`: counterexample and
  repaired reciprocal identities relating Eq. (20) and Eq. (23).
* `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_euler_majorant`: Corollary 3.
* `Papers.arxiv_2011_12048.isLinearDiffSol_exp_majorant`,
  `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_exp_majorant`,
  `Papers.arxiv_2011_12048.isLinearDiffSol_cubic_majorant`,
  `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_cubic_majorant`: effective majorant criteria.
* `Papers.arxiv_2011_12048.example2A`, `Papers.arxiv_2011_12048.example2B`,
  `Papers.arxiv_2011_12048.example2F`, `Papers.arxiv_2011_12048.isAdmissibleA_example2`,
  `isAdmissibleB_example2`, `isAdmissibleF_example2`,
  `supRatio_example2`, `exists_isMeanCurvBVP_example2`:
  Example 2 (Eq. (26)).

## Source correspondence

* `main.tex`, Section 4 (lines 476–825):
  * Theorem 2 (Eq. (13)–(14), Eq. (17), lines 483–495, proof lines 586–676):
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_nonincreasing`,
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP`.
  * Corollary 2 (lines 502–504, proof line 678):
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_le_nonincreasing`,
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_le`.
  * Lemma 6 (Eq. (20)–(22), lines 707–738):
    `Papers.arxiv_2011_12048.exists_pos_strictAnti_isRecessiveSol_euler`.
  * Reciprocal Euler remark (Eq. (20), Eq. (23), lines 740–746):
    `Papers.arxiv_2011_12048.erratum_reciprocal_euler_counterexample`,
    `Papers.arxiv_2011_12048.isLinearDiffSol_euler_of_fwdDiff_discrEuler`,
    `Papers.arxiv_2011_12048.isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler`.
  * Corollary 3 (Eq. (24)–(25), lines 751–771):
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_euler_majorant`.
  * Effective criteria (lines 774–795): `Papers.arxiv_2011_12048.isLinearDiffSol_exp_majorant`,
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_exp_majorant`,
    `Papers.arxiv_2011_12048.isLinearDiffSol_cubic_majorant`,
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_of_cubic_majorant`.
  * Example 2 (Eq. (26), lines 800–824):
    `Papers.arxiv_2011_12048.example2A`, `Papers.arxiv_2011_12048.example2B`,
    `Papers.arxiv_2011_12048.example2F`, `Papers.arxiv_2011_12048.isAdmissibleA_example2`,
    `Papers.arxiv_2011_12048.isAdmissibleB_example2`,
    `Papers.arxiv_2011_12048.isAdmissibleF_example2`, `Papers.arxiv_2011_12048.supRatio_example2`,
    `Papers.arxiv_2011_12048.exists_isMeanCurvBVP_example2`.

## Formalization notes

For the reciprocal Euler remark (Section 4, lines 740–746) relating Eq. (20) and Eq. (23), see
`README.md` (`## Formalization Notes`), together with `erratum_reciprocal_euler_counterexample`,
`isLinearDiffSol_euler_of_fwdDiff_discrEuler`, and
`isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2011_12048

/-! ### 1. Helpers and Theorem 2: Existence of Solutions to the BVP -/

private lemma isAdmissibleA_mul_const {m : ℕ} {a : ℕ → ℝ} {M : ℝ}
    (ha : IsAdmissibleA m a) (hM : 0 < M) : IsAdmissibleA m (fun k ↦ M * a k) := by
  rw [isAdmissibleA_iff] at ha ⊢
  refine ⟨fun k hk ↦ mul_pos hM (ha.1 k hk), ?_⟩
  have heq : (fun j : ℕ ↦ (M * a (j + m))⁻¹) = fun j : ℕ ↦ M⁻¹ * (a (j + m))⁻¹ :=
    funext fun j ↦ by rw [mul_inv]
  rw [heq]
  exact ha.2.mul_left M⁻¹

private lemma tailInvSum_mul_const {m k : ℕ} {a : ℕ → ℝ} {M : ℝ}
    (ha : IsAdmissibleA m a) (hk : m ≤ k) :
    tailInvSum (fun j ↦ M * a j) k = M⁻¹ * tailInvSum a k := by
  rw [tailInvSum_def, tailInvSum_def]
  have heq : (fun i : ℕ ↦ (M * a (k + i))⁻¹) = fun i : ℕ ↦ M⁻¹ * (a (k + i))⁻¹ :=
    funext fun i ↦ by rw [mul_inv]
  rw [heq]
  exact (summable_inv_shift ha hk).tsum_mul_left M⁻¹

private lemma isAdmissibleB_of_le {m : ℕ} {a b r p : ℕ → ℝ} {M C : ℝ}
    (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hM : 0 < M) (hC : 0 ≤ C)
    (hr : ∀ k ≥ m, M * a k ≤ r k) (hp : ∀ k ≥ m, 0 ≤ p k ∧ p k ≤ C * b k) :
    IsAdmissibleA m r ∧ IsAdmissibleB m r p ∧
      Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1)) := by
  rw [isAdmissibleA_iff] at ha; rw [isAdmissibleB_iff] at hb
  have hr_pos : ∀ k ≥ m, 0 < r k := fun k hk ↦ (mul_pos hM (ha.1 k hk)).trans_le (hr k hk)
  have hr_inv_le : ∀ k ≥ m, (r k)⁻¹ ≤ M⁻¹ * (a k)⁻¹ := fun k hk ↦ by
    simpa only [one_div, mul_inv] using one_div_le_one_div_of_le (mul_pos hM (ha.1 k hk)) (hr k hk)
  have hr_sum : Summable (fun j : ℕ ↦ (r (j + m))⁻¹) :=
    Summable.of_nonneg_of_le (fun j ↦ inv_nonneg.mpr (hr_pos _ (by omega)).le)
      (fun j ↦ hr_inv_le _ (by omega)) (ha.2.mul_left M⁻¹)
  have hr_adm : IsAdmissibleA m r := (isAdmissibleA_iff _ _).mpr ⟨hr_pos, hr_sum⟩
  have ha_adm : IsAdmissibleA m a := (isAdmissibleA_iff _ _).mpr ha
  have htail_le : ∀ k ≥ m, tailInvSum r k ≤ M⁻¹ * tailInvSum a k := fun k hk ↦ by
    rw [← tailInvSum_mul_const ha_adm hk, tailInvSum_def, tailInvSum_def]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_inv_shift hr_adm hk)
      (summable_inv_shift (isAdmissibleA_mul_const ha_adm hM) hk)
    simpa only [mul_inv] using hr_inv_le (k + i) (by omega)
  have hp_sum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m)) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hp _ (by omega)).1 (tailInvSum_pos hr_adm (by omega)).le)
      (fun j ↦ ?_) (hb.2.mul_left (C * M⁻¹))
    have hj : m ≤ j + m := by omega
    exact (mul_le_mul (hp _ hj).2 (htail_le _ hj) (tailInvSum_pos hr_adm hj).le
      (mul_nonneg hC (hb.1 _ hj))).trans_eq (by ring)
  have hp_adm : IsAdmissibleB m r p :=
    (isAdmissibleB_iff _ _ _).mpr ⟨fun k hk ↦ (hp k hk).1, hp_sum⟩
  exact ⟨hr_adm, hp_adm, summable_mul_tailInvSum_succ hr_adm hp_adm⟩

private lemma lin_coeff_majorant_bounds {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    {u : ℕ → ℝ} (hu_bnd : ∀ k ≥ m, 0 ≤ u k ∧ u k ≤ c) :
    let M := 1 / Real.sqrt (1 + c ^ 2)
    let r_u : ℕ → ℝ := fun k ↦ a k * meanCurvWeight (fwdDiff u k)
    let p_u : ℕ → ℝ := fun k ↦ b k * tildeF F (u (k + 1))
    let r_L2 : ℕ → ℝ := fun k ↦ M * a k
    let p_L2 : ℕ → ℝ := fun k ↦ supRatio F c * b k
    IsSturmMajorant m r_u p_u r_L2 p_L2 ∧ IsAdmissibleA m r_u ∧
      Summable (fun j : ℕ ↦ p_u (j + m) * tailInvSum r_u (j + m + 1)) := by
  intro M r_u p_u r_L2 p_L2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  rw [isAdmissibleA_iff] at ha; rw [isAdmissibleB_iff] at hb
  have ha_adm : IsAdmissibleA m a := (isAdmissibleA_iff _ _).mpr ha
  have hb_adm : IsAdmissibleB m a b := (isAdmissibleB_iff _ _ _).mpr hb
  have hmaj : IsSturmMajorant m r_u p_u r_L2 p_L2 := by
    rw [isSturmMajorant_iff]; intro k hk
    have ha_pos := ha.1 k hk; have hb_nn := hb.1 k hk
    have hdiff_sq : (fwdDiff u k) ^ 2 ≤ c ^ 2 := by
      rw [fwdDiff_apply]; have h0 := hu_bnd k hk; have h1 := hu_bnd (k + 1) (by omega)
      have habs : |u (k + 1) - u k| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (u (k + 1) - u k)]
    refine ⟨mul_pos hM_pos ha_pos, ?_, mul_nonneg hb_nn (hF.tildeF_nonneg _), ?_⟩
    · simpa only [r_L2, r_u, mul_comm M (a k)] using
        mul_le_mul_of_nonneg_left (meanCurvWeight_ge_of_sq_le hdiff_sq) ha_pos.le
    · simpa only [p_u, p_L2, mul_comm (supRatio F c) (b k)] using mul_le_mul_of_nonneg_left
        (hF.tildeF_le_supRatio hc (hu_bnd (k + 1) (by omega)).1 (hu_bnd (k + 1) (by omega)).2)
        hb_nn
  have hmaj_at := (isSturmMajorant_iff _ _ _ _ _).mp hmaj
  obtain ⟨hr_adm, _, hpsum⟩ := isAdmissibleB_of_le (r := r_u) (p := p_u) ha_adm hb_adm hM_pos
    (hF.supRatio_pos hc).le (fun k hk ↦ (hmaj_at k hk).2.1)
    (fun k hk ↦ ⟨(hmaj_at k hk).2.2.1, (hmaj_at k hk).2.2.2⟩)
  exact ⟨hmaj, hr_adm, hpsum⟩

private lemma lin_eq_iff_isLinearDiffSol {m : ℕ} {a b : ℕ → ℝ} {F : ℝ → ℝ} (uu yy : ℕ → ℝ) :
    (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff uu k) * fwdDiff yy k) n =
      -(b n * tildeF F (uu (n + 1)) * yy (n + 1))) ↔
    IsLinearDiffSol m (fun k ↦ a k * meanCurvWeight (fwdDiff uu k))
      (fun k ↦ b k * tildeF F (uu (k + 1))) yy := by
  rw [isLinearDiffSol_iff]; exact forall₂_congr fun n _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma tendsto_sum_inv_r_u_iff {m : ℕ} {c : ℝ} {a : ℕ → ℝ} (ha : IsAdmissibleA m a)
    {uu yy : ℕ → ℝ} (hu_bnd : ∀ k ≥ m, 0 ≤ uu k ∧ uu k ≤ c) (hyy_pos : ∀ k ≥ m, 0 < yy k) :
    let r_u : ℕ → ℝ := fun k ↦ a k * meanCurvWeight (fwdDiff uu k)
    Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (r_u j * yy j * yy (j + 1))⁻¹) atTop atTop ↔
      Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (a j * yy j * yy (j + 1))⁻¹) atTop atTop := by
  intro r_u
  let M : ℝ := 1 / Real.sqrt (1 + c ^ 2)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  rw [isAdmissibleA_iff] at ha
  have hr_u_ge : ∀ j ≥ m, M * a j ≤ r_u j := fun j hj ↦ by
    have hdiff_sq : (fwdDiff uu j) ^ 2 ≤ c ^ 2 := by
      rw [fwdDiff_apply]; have h0 := hu_bnd j hj; have h1 := hu_bnd (j + 1) (by omega)
      have habs : |uu (j + 1) - uu j| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (uu (j + 1) - uu j)]
    simpa only [r_u, mul_comm M (a j)] using
      mul_le_mul_of_nonneg_left (meanCurvWeight_ge_of_sq_le hdiff_sq) (ha.1 j hj).le
  have hr_u_pos : ∀ j ≥ m, 0 < r_u j := fun j hj ↦
    (mul_pos hM_pos (ha.1 j hj)).trans_le (hr_u_ge j hj)
  constructor
  · intro htop
    refine tendsto_atTop_mono' atTop ?_ (htop.const_mul_atTop hM_pos)
    filter_upwards [eventually_ge_atTop m] with n _
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmj := (Finset.mem_Ico.mp hj).1
    have hden_pos := mul_pos (mul_pos (ha.1 j hmj) (hyy_pos j hmj)) (hyy_pos (j + 1) (by omega))
    have hr_den := mul_pos (mul_pos (hr_u_pos j hmj) (hyy_pos j hmj)) (hyy_pos (j + 1) (by omega))
    have hyy_mul := mul_pos (hyy_pos j hmj) (hyy_pos (j + 1) (by omega))
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hr_den hden_pos, one_mul]
    calc M * (a j * yy j * yy (j + 1)) = (M * a j) * (yy j * yy (j + 1)) := by ring
      _ ≤ r_u j * (yy j * yy (j + 1)) := mul_le_mul_of_nonneg_right (hr_u_ge j hmj) hyy_mul.le
      _ = r_u j * yy j * yy (j + 1) := by ring
  · intro htop
    refine tendsto_atTop_mono' atTop ?_ htop
    filter_upwards [eventually_ge_atTop m] with n _
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmj := (Finset.mem_Ico.mp hj).1
    have hr_le : r_u j ≤ a j :=
      (mul_le_mul_of_nonneg_left (meanCurvWeight_le_one _) (ha.1 j hmj).le).trans_eq (mul_one _)
    have hden_pos := mul_pos (mul_pos (hr_u_pos j hmj) (hyy_pos j hmj)) (hyy_pos (j + 1) (by omega))
    have hyy_mul := mul_pos (hyy_pos j hmj) (hyy_pos (j + 1) (by omega))
    have hden_le : r_u j * yy j * yy (j + 1) ≤ a j * yy j * yy (j + 1) := by
      calc r_u j * yy j * yy (j + 1) = r_u j * (yy j * yy (j + 1)) := by ring
        _ ≤ a j * (yy j * yy (j + 1)) := mul_le_mul_of_nonneg_right hr_le hyy_mul.le
        _ = a j * yy j * yy (j + 1) := by ring
    simpa only [one_div] using one_div_le_one_div_of_le hden_pos hden_le

private lemma eq_recessive_of_tendsto_zero {m : ℕ} {r p w y : ℕ → ℝ}
    (hr_adm : IsAdmissibleA m r) (hp_nn : ∀ k ≥ m, 0 ≤ p k)
    (hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1)))
    (hw_rec : IsRecessiveSol m r p w) (hw_pos : ∀ k ≥ m, 0 < w k)
    (hy_sol : IsLinearDiffSol m r p y) (hy_zero : Tendsto y atTop (𝓝 0)) :
    casoratian r w y m = 0 := by
  by_contra hW_ne
  obtain ⟨⟨d, hd_pos, hd_rat, _⟩, _, _⟩ :=
    tendsto_recessive_div_tailInvSum_pos hr_adm hp_nn hpsum hw_rec hw_pos
  have hr_pos : ∀ k ≥ m, 0 < r k := ((isAdmissibleA_iff _ _).mp hr_adm).1
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ (hr_pos k hk).ne'
  have hw_sol : IsLinearDiffSol m r p w := ((isRecessiveSol_iff _ _ _ _).mp hw_rec).1
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hd_rat.eventually (Ioo_mem_nhds (by linarith : d / 2 < d) (by linarith : d < 2 * d)))
  let K := max m K₁
  have hmK : m ≤ K := le_max_left m K₁
  let R : ℕ → ℝ := tailInvSum r
  have hR_pos : ∀ k ≥ m, 0 < R k := fun k hk ↦ tailInvSum_pos hr_adm hk
  have hw_lo : ∀ k ≥ K, (d / 2) * R k ≤ w k := fun k hk ↦
    (le_div_iff₀ (hR_pos k (hmK.trans hk))).mp (hK₁ k ((le_max_right m K₁).trans hk)).1.le
  have hw_hi : ∀ k ≥ K, w k ≤ (2 * d) * R k := fun k hk ↦
    (div_le_iff₀ (hR_pos k (hmK.trans hk))).mp (hK₁ k ((le_max_right m K₁).trans hk)).2.le
  have hsum_lo : ∀ k ≥ K, (4 * d ^ 2)⁻¹ * ((R k)⁻¹ - (R K)⁻¹) ≤
      ∑ j ∈ Finset.Ico K k, (r j * w j * w (j + 1))⁻¹ := fun k hk ↦ by
    have htel : (R k)⁻¹ - (R K)⁻¹ = ∑ j ∈ Finset.Ico K k, (r j * R j * R (j + 1))⁻¹ := by
      rw [← sum_fwdDiff_Ico (fun j ↦ (R j)⁻¹) hk]
      exact Finset.sum_congr rfl fun j hj ↦
        fwdDiff_inv_tailInvSum hr_adm (hmK.trans (Finset.mem_Ico.mp hj).1)
    rw [htel, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjK := (Finset.mem_Ico.mp hj).1; have hmj := hmK.trans hjK; have hrj := hr_pos j hmj
    have hw_prod_le : w j * w (j + 1) ≤ (4 * d ^ 2) * (R j * R (j + 1)) := by
      calc w j * w (j + 1) ≤ ((2 * d) * R j) * ((2 * d) * R (j + 1)) :=
            mul_le_mul (hw_hi j hjK) (hw_hi (j + 1) (by omega))
              (hw_pos (j + 1) (by omega)).le (mul_nonneg (by linarith) (hR_pos j hmj).le)
        _ = (4 * d ^ 2) * (R j * R (j + 1)) := by ring
    have hden_pos := mul_pos (mul_pos hrj (hw_pos j hmj)) (hw_pos (j + 1) (by omega))
    have hden_le : r j * w j * w (j + 1) ≤ (4 * d ^ 2) * (r j * R j * R (j + 1)) := by
      calc r j * w j * w (j + 1) = r j * (w j * w (j + 1)) := by ring
        _ ≤ r j * ((4 * d ^ 2) * (R j * R (j + 1))) := mul_le_mul_of_nonneg_left hw_prod_le hrj.le
        _ = (4 * d ^ 2) * (r j * R j * R (j + 1)) := by ring
    simpa only [mul_inv, one_div] using one_div_le_one_div_of_le hden_pos hden_le
  set W : ℝ := casoratian r w y m
  have hW_pos : 0 < |W| := abs_pos.mpr hW_ne
  let C : ℝ := 2 * (R K)⁻¹ + (16 * d ^ 2 / |W|) * |y K / w K|
  have hy_abs : Tendsto (fun k ↦ |y k|) atTop (𝓝 0) := by simpa only [abs_zero] using hy_zero.abs
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hy_abs.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < |W| / (32 * d))))
  obtain ⟨k, ⟨hkK, hkN₂⟩, hk_gt⟩ := (((eventually_ge_atTop K).and (eventually_ge_atTop N₂)).and
    ((tendsto_inv_tailInvSum_atTop hr_adm).eventually_gt_atTop C)).exists
  have h_contra := hN₂ k hkN₂
  have hid := sum_inv_mul_eq_div_sub hw_sol hy_sol hmK hkK fun j hj ↦ by
    have hmj := hmK.trans (Finset.mem_Ico.mp hj).1
    exact ⟨(hw_pos j hmj).ne', (hw_pos (j + 1) (by omega)).ne', hr_ne j hmj⟩
  set S_sum : ℝ := ∑ j ∈ Finset.Ico K k, (r j * w j * w (j + 1))⁻¹
  have hRK_nn : 0 ≤ (R K)⁻¹ := inv_nonneg.mpr (hR_pos K hmK).le
  have hC_term_nn : 0 ≤ (16 * d ^ 2 / |W|) * |y K / w K| := by positivity
  have hR_half : (R k)⁻¹ / 2 ≤ (R k)⁻¹ - (R K)⁻¹ := by dsimp only [C] at hk_gt; linarith
  have hlow : (8 * d ^ 2)⁻¹ * (R k)⁻¹ ≤ S_sum := by
    have h8 : (8 * d ^ 2)⁻¹ * (R k)⁻¹ = (4 * d ^ 2)⁻¹ * ((R k)⁻¹ / 2) := by
      field_simp [hd_pos.ne']; norm_num
    rw [h8]; exact (mul_le_mul_of_nonneg_left hR_half (by positivity)).trans (hsum_lo k hkK)
  have hR_inv_nn : 0 ≤ (R k)⁻¹ := inv_nonneg.mpr (hR_pos k (hmK.trans hkK)).le
  have hS_nn : 0 ≤ S_sum := (mul_nonneg (by positivity) hR_inv_nn).trans hlow
  have hmul_low : (|W| / (8 * d ^ 2)) * (R k)⁻¹ ≤ |W| * S_sum := by
    calc (|W| / (8 * d ^ 2)) * (R k)⁻¹ = |W| * ((8 * d ^ 2)⁻¹ * (R k)⁻¹) := by ring
      _ ≤ |W| * S_sum := mul_le_mul_of_nonneg_left hlow hW_pos.le
  have h_abs_div : |W| * S_sum - |y K / w K| ≤ |y k / w k| := by
    have h1 : |W * S_sum| = |y k / w k - y K / w K| := by rw [← hid]
    have h2 : |y k / w k - y K / w K| ≤ |y k / w k| + |y K / w K| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hS_nn] at h1; linarith
  have h_rk_le : |y K / w K| ≤ (|W| / (16 * d ^ 2)) * (R k)⁻¹ := by
    have h1 : (16 * d ^ 2 / |W|) * |y K / w K| ≤ (R k)⁻¹ := by dsimp only [C] at hk_gt; linarith
    calc |y K / w K| = (|W| / (16 * d ^ 2)) * ((16 * d ^ 2 / |W|) * |y K / w K|) := by
          field_simp [hW_pos.ne', hd_pos.ne']
      _ ≤ (|W| / (16 * d ^ 2)) * (R k)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_abs_ge : (|W| / (16 * d ^ 2)) * (R k)⁻¹ ≤ |y k / w k| := by
    have hsplit : (|W| / (8 * d ^ 2)) * (R k)⁻¹ =
        (|W| / (16 * d ^ 2)) * (R k)⁻¹ + (|W| / (16 * d ^ 2)) * (R k)⁻¹ := by ring
    linarith
  have hwk_pos := hw_pos k (hmK.trans hkK)
  rw [abs_div, abs_of_pos hwk_pos, le_div_iff₀ hwk_pos] at h_abs_ge
  have hcoeff_nn : 0 ≤ (|W| / (16 * d ^ 2)) * (R k)⁻¹ := by positivity
  have hmul_wk : |W| / (32 * d) ≤ ((|W| / (16 * d ^ 2)) * (R k)⁻¹) * w k := by
    calc |W| / (32 * d) = ((|W| / (16 * d ^ 2)) * (R k)⁻¹) * ((d / 2) * R k) := by
          field_simp [hd_pos.ne', (hR_pos k (hmK.trans hkK)).ne']; norm_num
      _ ≤ ((|W| / (16 * d ^ 2)) * (R k)⁻¹) * w k :=
          mul_le_mul_of_nonneg_left (hw_lo k hkK) hcoeff_nn
  linarith

private lemma isRecessiveSol_of_casoratian_eq_zero {m : ℕ} {r p w y : ℕ → ℝ}
    (hr_ne : ∀ k ≥ m, r k ≠ 0) (hw_rec : IsRecessiveSol m r p w)
    (hy_sol : IsLinearDiffSol m r p y) (hy_nt : IsNontrivialOn m y)
    (hcas : casoratian r w y m = 0) : IsRecessiveSol m r p y := by
  have hw_sol := ((isRecessiveSol_iff _ _ _ _).mp hw_rec).1
  have hw_nt := ((isRecessiveSol_iff _ _ _ _).mp hw_rec).2.1
  have hdep : ¬ IsLinIndepOn m w y := by
    rw [isLinIndepOn_iff_casoratian_ne_zero hr_ne hw_sol hy_sol]; exact not_not.mpr hcas
  rw [isLinIndepOn_iff] at hdep; push Not at hdep; rcases hdep with ⟨a, b, hcomb, hne⟩
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have ha_ne : a ≠ 0 := fun ha0 ↦ hne ha0 hb0
    rcases (isNontrivialOn_iff _ _).mp hw_nt with ⟨k, hk, hwk⟩
    have h0 := hcomb k hk; rw [hb0, zero_mul, add_zero] at h0
    exact hwk ((mul_eq_zero.mp h0).resolve_left ha_ne)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    rcases (isNontrivialOn_iff _ _).mp hy_nt with ⟨k, hk, hyk⟩
    have h0 := hcomb k hk; rw [ha0, zero_mul, zero_add] at h0
    exact hyk ((mul_eq_zero.mp h0).resolve_left hb_ne)
  let c : ℝ := -a / b
  have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha_ne) hb_ne
  have hc_eq : ∀ k ≥ m, y k = c * w k := fun k hk ↦ by
    have h0 := hcomb k hk; dsimp only [c]; field_simp [hb_ne]; linarith
  have hcw := hw_rec.const_mul hc_ne
  rw [isRecessiveSol_iff]
  refine ⟨hy_sol, hy_nt, fun y' hy' hind ↦ ?_⟩
  have hind' : IsLinIndepOn m (fun k ↦ c * w k) y' := by
    rw [isLinIndepOn_iff] at hind ⊢
    exact fun α β hlin ↦ hind α β fun k hk ↦ by rw [hc_eq k hk]; exact hlin k hk
  refine (((isRecessiveSol_iff _ _ _ _).mp hcw).2.2 y' hy' hind').congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk; rw [hc_eq k hk]

private lemma theorem2_setup_properties {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    {z : ℕ → ℝ} (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b)
    (hF : IsAdmissibleF F)
    (hz_sol : IsLinearDiffSol m (fun k ↦ a k / Real.sqrt (1 + c ^ 2))
      (fun k ↦ supRatio F c * b k) z)
    (hz_pos : ∀ k ≥ m, 0 < z k) (hz_anti : ∀ k ≥ m, fwdDiff z k ≤ 0) :
    let M := 1 / Real.sqrt (1 + c ^ 2)
    let r_L2 : ℕ → ℝ := fun k ↦ M * a k
    let p_L2 : ℕ → ℝ := fun k ↦ supRatio F c * b k
    ∃ z₁ : ℕ → ℝ, IsRecessiveSol m r_L2 p_L2 z₁ ∧ (∀ k ≥ m, 0 < z₁ k) ∧
      (∀ k ≥ m, fwdDiff z₁ k ≤ 0) ∧ Tendsto z₁ atTop (𝓝 0) ∧
      let B : ℕ → ℝ := fun k ↦ c * ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff z₁ j / z₁ j))
      (∀ k ≥ m, 0 < B k ∧ B k ≤ c) ∧ Tendsto B atTop (𝓝 0) := by
  intro M r_L2 p_L2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_lt1 : M < 1 := by
    dsimp only [M]; rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hr_L2_eq : r_L2 = fun k ↦ a k / Real.sqrt (1 + c ^ 2) := funext fun k ↦ by
    dsimp only [r_L2, M]; ring
  rw [← hr_L2_eq] at hz_sol
  obtain ⟨hr_L2_adm, hp_L2_adm, hpsum_L2⟩ := isAdmissibleB_of_le (r := r_L2) (p := p_L2)
    ha hb hM_pos (hF.supRatio_pos hc).le (fun _ _ ↦ le_rfl)
    (fun k hk ↦ ⟨mul_nonneg (hF.supRatio_pos hc).le (((isAdmissibleB_iff _ _ _).mp hb).1 k hk),
      le_rfl⟩)
  have hr_L2_pos : ∀ k ≥ m, 0 < r_L2 k := ((isAdmissibleA_iff _ _).mp hr_L2_adm).1
  have hp_L2_nn : ∀ k ≥ m, 0 ≤ p_L2 k := ((isAdmissibleB_iff _ _ _).mp hp_L2_adm).1
  obtain ⟨z₁, hz₁_rec, hz₁_pos, hz₁_anti⟩ :=
    exists_pos_antitone_isRecessiveSol hr_L2_pos hp_L2_nn hz_sol hz_pos hz_anti
  obtain ⟨_, hz₁_zero, _⟩ :=
    tendsto_recessive_div_tailInvSum_pos hr_L2_adm hp_L2_nn hpsum_L2 hz₁_rec hz₁_pos
  let B : ℕ → ℝ := fun k ↦ c * ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff z₁ j / z₁ j))
  have hfac_pos : ∀ j ≥ m, 0 < 1 + M * (fwdDiff z₁ j / z₁ j) :=
    one_add_mul_fwdDiff_div_pos hz₁_pos ⟨hM_pos, hM_lt1⟩
  have hfac_le1 : ∀ j ≥ m, 1 + M * (fwdDiff z₁ j / z₁ j) ≤ 1 := fun j hj ↦ by
    have hdiv_nonpos := div_nonpos_of_nonpos_of_nonneg (hz₁_anti j hj) (hz₁_pos j hj).le
    linarith [mul_nonpos_of_nonneg_of_nonpos hM_pos.le hdiv_nonpos]
  have hB_bnd : ∀ k ≥ m, 0 < B k ∧ B k ≤ c := fun k _ ↦ by
    dsimp only [B]
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff z₁ j / z₁ j)) :=
      Finset.prod_pos fun j hj ↦ hfac_pos j (Finset.mem_Ico.mp hj).1
    have hprod_le1 : ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff z₁ j / z₁ j)) ≤ 1 :=
      (Finset.prod_induction (fun j ↦ 1 + M * (fwdDiff z₁ j / z₁ j)) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
        (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
          ⟨mul_nonneg ha0 hb0, (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (mul_one 1)⟩)
        ⟨zero_le_one, le_rfl⟩ fun j hj ↦
          ⟨(hfac_pos j (Finset.mem_Ico.mp hj).1).le,
            hfac_le1 j (Finset.mem_Ico.mp hj).1⟩).2
    exact ⟨mul_pos hc hprod_pos, (mul_le_mul_of_nonneg_left hprod_le1 hc.le).trans_eq (mul_one c)⟩
  have hB_zero : Tendsto B atTop (𝓝 0) := by
    have hprod_zero := tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero hz₁_pos hz₁_anti hz₁_zero
      ⟨hM_pos, hM_lt1⟩
    simpa only [mul_zero] using tendsto_const_nhds.mul hprod_zero
  exact ⟨z₁, hz₁_rec, hz₁_pos, hz₁_anti, hz₁_zero, hB_bnd, hB_zero⟩

private lemma lin_bvp_solution_in_S_unique {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    {z B : ℕ → ℝ} (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b)
    (hF : IsAdmissibleF F)
    (hz_rec : IsRecessiveSol m (fun k ↦ (1 / Real.sqrt (1 + c ^ 2)) * a k)
      (fun k ↦ supRatio F c * b k) z)
    (hz_pos : ∀ k ≥ m, 0 < z k) (hz_anti : ∀ k ≥ m, fwdDiff z k ≤ 0)
    (hB_bnd : ∀ k ≥ m, 0 < B k ∧ B k ≤ c) :
    let S : Set (SeqFrom m) := {y : SeqFrom m |
      let yy := extendZeroFrom m y
      yy m = c ∧ (∀ k ≥ m, 0 < yy k) ∧ (∀ k ≥ m, fwdDiff yy k ≤ 0) ∧
        Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (a j * yy j * yy (j + 1))⁻¹) atTop atTop}
    let Ω : Set (SeqFrom m) :=
      {u : SeqFrom m | ∀ k : Set.Ici m, 0 ≤ u k ∧ u k ≤ B k.1}
    ∀ u ∈ Ω, ∃! y : SeqFrom m,
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n =
        -(b n * tildeF F (extendZeroFrom m u (n + 1)) * extendZeroFrom m y (n + 1))) ∧
      y ∈ S := by
  intro S Ω u huΩ
  let uu := extendZeroFrom m u
  have hu_bnd : ∀ k ≥ m, 0 ≤ uu k ∧ uu k ≤ c := fun k hk ↦ by
    dsimp only [uu]; rw [extendZeroFrom_of_ge u hk]
    exact ⟨(huΩ ⟨k, hk⟩).1, (huΩ ⟨k, hk⟩).2.trans (hB_bnd k hk).2⟩
  let r_u : ℕ → ℝ := fun k ↦ a k * meanCurvWeight (fwdDiff uu k)
  let p_u : ℕ → ℝ := fun k ↦ b k * tildeF F (uu (k + 1))
  obtain ⟨hmaj, _, _⟩ := lin_coeff_majorant_bounds hc ha hb hF hu_bnd
  have hno_u : IsNonoscillatoryEq m r_u p_u :=
    ((isNonoscillatoryEq_iff_exists_isNonoscillatorySol
      (fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1)).mpr
      ⟨z, ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1,
      (isNonoscillatorySol_iff _ _).mpr ⟨m, le_rfl,
        fun k hk ↦ mul_pos (hz_pos k hk) (hz_pos (k + 1) (by omega))⟩⟩).of_isSturmMajorant hmaj
  have hr_u_pos : ∀ k ≥ m, 0 < r_u k := fun k hk ↦ hmaj.pos_r hk
  have hr_u_ne : ∀ k ≥ m, r_u k ≠ 0 := fun k hk ↦ (hr_u_pos k hk).ne'
  obtain ⟨y₀, hy₀_rec, hy₀_pos, _, _, hy₀_anti_imp⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj
      ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1 hz_pos
  have hy₀_anti : ∀ k ≥ m, fwdDiff y₀ k ≤ 0 := hy₀_anti_imp hz_anti
  let s : ℝ := c / y₀ m
  have hs_pos : 0 < s := div_pos hc (hy₀_pos m le_rfl)
  let y₁ : ℕ → ℝ := fun k ↦ s * y₀ k
  have hy₁_rec : IsRecessiveSol m r_u p_u y₁ := hy₀_rec.const_mul hs_pos.ne'
  have hy₁_m : y₁ m = c := by dsimp only [y₁, s]; exact div_mul_cancel₀ _ (hy₀_pos m le_rfl).ne'
  have hy₁_pos : ∀ k ≥ m, 0 < y₁ k := fun k hk ↦ mul_pos hs_pos (hy₀_pos k hk)
  have hy₁_anti : ∀ k ≥ m, fwdDiff y₁ k ≤ 0 := fun k hk ↦ by
    dsimp only [y₁]; rw [fwdDiff_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hy₀_anti k hk)
  have hy₁_div_top :
      Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (a j * y₁ j * y₁ (j + 1))⁻¹) atTop atTop :=
    (tendsto_sum_inv_r_u_iff ha hu_bnd hy₁_pos).mp
      ((isRecessiveSol_iff_tendsto_sum_inv_atTop hr_u_pos hno_u
        ((isRecessiveSol_iff _ _ _ _).mp hy₁_rec).1).mp hy₁_rec)
  refine ⟨restrictFrom m y₁, ⟨?_, ?_⟩, fun y ⟨hy_eq, hy_S⟩ ↦ ?_⟩
  · rw [lin_eq_iff_isLinearDiffSol]
    exact (((isRecessiveSol_iff _ _ _ _).mp hy₁_rec).1).congr_on_Ici
      fun k hk ↦ (extendZeroFrom_restrictFrom_of_ge y₁ hk).symm
  · dsimp only [S]
    refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · rw [extendZeroFrom_restrictFrom_of_ge y₁ le_rfl, hy₁_m]
    · rw [extendZeroFrom_restrictFrom_of_ge y₁ hk]; exact hy₁_pos k hk
    · rw [fwdDiff_extendZeroFrom_restrictFrom_of_ge y₁ hk]; exact hy₁_anti k hk
    · refine hy₁_div_top.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n _
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmj := (Finset.mem_Ico.mp hj).1
      rw [extendZeroFrom_restrictFrom_of_ge y₁ hmj, extendZeroFrom_restrictFrom_of_ge y₁ (by omega)]
  · dsimp only [S] at hy_S; rcases hy_S with ⟨hy_m, hy_pos, _, hy_div_top⟩
    let yy := extendZeroFrom m y
    have hyy_sol : IsLinearDiffSol m r_u p_u yy := (lin_eq_iff_isLinearDiffSol uu yy).mp hy_eq
    have hyy_rec : IsRecessiveSol m r_u p_u yy :=
      (isRecessiveSol_iff_tendsto_sum_inv_atTop hr_u_pos hno_u hyy_sol).mpr
        ((tendsto_sum_inv_r_u_iff ha hu_bnd hy_pos).mpr hy_div_top)
    obtain ⟨α, _, hα_eq⟩ := hy₁_rec.eq_const_mul_of_isRecessiveSol hr_u_ne hyy_rec
    have hα1 : α = 1 := by
      have hm := hα_eq m le_rfl
      dsimp only [yy] at hm; rw [hy_m, hy₁_m] at hm
      nlinarith
    ext k; rw [restrictFrom_apply, ← extendZeroFrom_coe y k]
    have hk := hα_eq k.1 k.2; rw [hα1, one_mul] at hk; exact hk

private lemma isClosed_linear_bvp_pair {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    {Ω : Set (SeqFrom m)} (hΩ_closed : IsClosed Ω) (hF : IsAdmissibleF F) :
    IsClosed {p : SeqFrom m × SeqFrom m | p.1 ∈ Ω ∧ p.2 ∈ Ω ∧
      extendZeroFrom m p.2 m = c ∧ (∀ k ≥ m, fwdDiff (extendZeroFrom m p.2) k ≤ 0) ∧
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m p.1) k) *
        fwdDiff (extendZeroFrom m p.2) k) n =
        -(b n * tildeF F (extendZeroFrom m p.1 (n + 1)) * extendZeroFrom m p.2 (n + 1)))} := by
  have heq : {p : SeqFrom m × SeqFrom m | p.1 ∈ Ω ∧ p.2 ∈ Ω ∧
      extendZeroFrom m p.2 m = c ∧ (∀ k ≥ m, fwdDiff (extendZeroFrom m p.2) k ≤ 0) ∧
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m p.1) k) *
        fwdDiff (extendZeroFrom m p.2) k) n =
        -(b n * tildeF F (extendZeroFrom m p.1 (n + 1)) * extendZeroFrom m p.2 (n + 1)))} =
      (Prod.fst ⁻¹' Ω) ∩ (Prod.snd ⁻¹' Ω) ∩
      {p : SeqFrom m × SeqFrom m | extendZeroFrom m p.2 m = c} ∩
      (⋂ k : Set.Ici m, {p : SeqFrom m × SeqFrom m | fwdDiff (extendZeroFrom m p.2) k.1 ≤ 0}) ∩
      (⋂ n : Set.Ici m, {p : SeqFrom m × SeqFrom m |
        fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m p.1) k) *
          fwdDiff (extendZeroFrom m p.2) k) n.1 =
        -(b n.1 * tildeF F (extendZeroFrom m p.1 (n.1 + 1)) *
          extendZeroFrom m p.2 (n.1 + 1))}) := by
    ext ⟨u, y⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall, Set.mem_Ici, and_assoc]
  rw [heq]
  have hcont1 : ∀ k : ℕ, Continuous (fun p : SeqFrom m × SeqFrom m ↦ extendZeroFrom m p.1 k) :=
    fun k ↦ (continuous_apply k).comp ((continuous_extendZeroFrom m).comp continuous_fst)
  have hcont2 : ∀ k : ℕ, Continuous (fun p : SeqFrom m × SeqFrom m ↦ extendZeroFrom m p.2 k) :=
    fun k ↦ (continuous_apply k).comp ((continuous_extendZeroFrom m).comp continuous_snd)
  have hcont_fd : ∀ (f : SeqFrom m × SeqFrom m → ℕ → ℝ) (k : ℕ),
      (∀ j, Continuous (fun p ↦ f p j)) → Continuous (fun p ↦ fwdDiff (f p) k) := fun f k hf ↦ by
    have heq' : (fun p ↦ fwdDiff (f p) k) = fun p ↦ f p (k + 1) - f p k :=
      funext fun p ↦ fwdDiff_apply (f p) k
    rw [heq']; exact (hf (k + 1)).sub (hf k)
  refine (((((hΩ_closed.preimage continuous_fst).inter (hΩ_closed.preimage continuous_snd)).inter
    (isClosed_eq (hcont2 m) continuous_const)).inter
    (isClosed_iInter fun (k : Set.Ici m) ↦
      isClosed_le (hcont_fd _ k.1 hcont2) continuous_const)).inter
    (isClosed_iInter fun (n : Set.Ici m) ↦ isClosed_eq ?_ ?_))
  · refine hcont_fd _ n.1 fun k ↦ ?_
    exact (continuous_const.mul (continuous_meanCurvWeight.comp (hcont_fd _ k hcont1))).mul
      (hcont_fd _ k hcont2)
  · exact ((continuous_const.mul (hF.continuous_tildeF.comp (hcont1 (n.1 + 1)))).mul
      (hcont2 (n.1 + 1))).neg

/-- Theorem 2, nonincreasing-solution version: if `(H₁)`–`(H₃)` hold and the
linear equation Eq. (14) has a positive nonincreasing solution on `ℤ_m`, then the mean
curvature BVP Eq. (1)–(2) admits at least one solution. -/
theorem exists_isMeanCurvBVP_of_nonincreasing {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hz : ∃ z : ℕ → ℝ,
      IsLinearDiffSol m (fun k ↦ a k / Real.sqrt (1 + c ^ 2))
        (fun k ↦ supRatio F c * b k) z ∧
      (∀ k ≥ m, 0 < z k) ∧ (∀ k ≥ m, fwdDiff z k ≤ 0)) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x := by
  rcases hz with ⟨z₀, hz₀_sol, hz₀_pos, hz₀_anti⟩
  let M : ℝ := 1 / Real.sqrt (1 + c ^ 2)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_lt1 : M < 1 := by
    dsimp only [M]; rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  obtain ⟨z, hz_rec, hz_pos, hz_anti, _, hB_bnd, hB_zero⟩ :=
    theorem2_setup_properties hc ha hb hF hz₀_sol hz₀_pos hz₀_anti
  let B : ℕ → ℝ := fun k ↦ c * ∏ j ∈ Finset.Ico m k, (1 + M * (fwdDiff z j / z j))
  let Ω : Set (SeqFrom m) := {u : SeqFrom m | ∀ k : Set.Ici m, 0 ≤ u k ∧ u k ≤ B k.1}
  let S : Set (SeqFrom m) := {y : SeqFrom m |
    let yy := extendZeroFrom m y
    yy m = c ∧ (∀ k ≥ m, 0 < yy k) ∧ (∀ k ≥ m, fwdDiff yy k ≤ 0) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (a j * yy j * yy (j + 1))⁻¹) atTop atTop}
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 0, fun k ↦ ⟨le_rfl, (hB_bnd k.1 k.2).1.le⟩⟩
  have hΩ_closed : IsClosed Ω := by
    have heq : Ω = ⋂ k : Set.Ici m, {u : SeqFrom m | 0 ≤ u k ∧ u k ≤ B k.1} := by
      ext u; simp only [Ω, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun k ↦
      (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const)
  have hΩ_conv : Convex ℝ Ω := by
    intro u hu v hv s t hs ht hst k
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs (hu k).1) (mul_nonneg ht (hv k).1), ?_⟩
    calc s * u k + t * v k ≤ s * B k.1 + t * B k.1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu k).2 hs) (mul_le_mul_of_nonneg_left (hv k).2 ht)
      _ = B k.1 := by rw [← add_mul, hst, one_mul]
  have hΩ_bdd : IsEquiboundedOnCompact Ω := by
    rw [isEquiboundedOnCompact_iff_forall_coord_bounded]
    refine fun k ↦ ⟨c, fun u hu ↦ abs_le.mpr
      ⟨by linarith [(hu k).1], (hu k).2.trans (hB_bnd k.1 k.2).2⟩⟩
  let G : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun n y u ↦ -(b n * tildeF F (u (n + 1)) * y (n + 1))
  let g : ℕ → (ℕ → ℝ) → ℝ := fun n q ↦ G n q q
  have hG : ∀ n ≥ m, Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ G n p.1 p.2) := fun n _ ↦
    ((continuous_const.mul (hF.continuous_tildeF.comp ((continuous_apply (n + 1)).comp
      continuous_snd))).mul ((continuous_apply (n + 1)).comp continuous_fst)).neg
  have hu_uniq := lin_bvp_solution_in_S_unique hc ha hb hF hz_rec hz_pos hz_anti hB_bnd
  have h_rec : ∀ u y : SeqFrom m, u ∈ Ω →
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) →
      (∀ k ≥ m, 0 < extendZeroFrom m y k) →
      Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n,
        (a j * extendZeroFrom m y j * extendZeroFrom m y (j + 1))⁻¹) atTop atTop →
      IsRecessiveSol m (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k))
        (fun k ↦ b k * tildeF F (extendZeroFrom m u (k + 1))) (extendZeroFrom m y) := by
    intro u y huΩ hy_eq hy_pos hy_top
    let uu := extendZeroFrom m u; let yy := extendZeroFrom m y
    have hu_bnd : ∀ k ≥ m, 0 ≤ uu k ∧ uu k ≤ c := fun k hk ↦ by
      dsimp only [uu]; rw [extendZeroFrom_of_ge u hk]
      exact ⟨(huΩ ⟨k, hk⟩).1, (huΩ ⟨k, hk⟩).2.trans (hB_bnd k hk).2⟩
    obtain ⟨hmaj, _, _⟩ := lin_coeff_majorant_bounds hc ha hb hF hu_bnd
    have hno_u : IsNonoscillatoryEq m _ _ :=
      ((isNonoscillatoryEq_iff_exists_isNonoscillatorySol
        (fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1)).mpr
        ⟨z, ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1,
        (isNonoscillatorySol_iff _ _).mpr ⟨m, le_rfl,
          fun k hk ↦ mul_pos (hz_pos k hk) (hz_pos (k + 1) (by omega))⟩⟩).of_isSturmMajorant hmaj
    exact (isRecessiveSol_iff_tendsto_sum_inv_atTop (fun k hk ↦ hmaj.pos_r hk) hno_u
      ((lin_eq_iff_isLinearDiffSol (F := F) uu yy).mp hy_eq)).mpr
      ((tendsto_sum_inv_r_u_iff ha hu_bnd hy_pos).mpr hy_top)
  have hmaps : ∀ u ∈ Ω, ∀ y : SeqFrom m,
      ((∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
      y ∈ S) → y ∈ Ω := fun u huΩ y ⟨hy_eq, hy_m, hy_pos, hy_anti, hy_top⟩ k ↦ by
    let uu := extendZeroFrom m u; let yy := extendZeroFrom m y
    have hu_bnd : ∀ j ≥ m, 0 ≤ uu j ∧ uu j ≤ c := fun j hj ↦ by
      dsimp only [uu]; rw [extendZeroFrom_of_ge u hj]
      exact ⟨(huΩ ⟨j, hj⟩).1, (huΩ ⟨j, hj⟩).2.trans (hB_bnd j hj).2⟩
    obtain ⟨hmaj, _, _⟩ := lin_coeff_majorant_bounds hc ha hb hF hu_bnd
    have hric := mul_fwdDiff_div_le_of_isLinearDiffSol_pos hmaj (h_rec u y huΩ hy_eq hy_pos hy_top)
      ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1 hy_pos hz_pos
    have hratio_le : ∀ j ≥ m, fwdDiff yy j / yy j ≤ M * (fwdDiff z j / z j) := fun j hj ↦ by
      have ha_pos := ((isAdmissibleA_iff _ _).mp ha).1 j hj
      have hdiv_nonpos := div_nonpos_of_nonpos_of_nonneg (hy_anti j hj) (hy_pos j hj).le
      have hle : a j * meanCurvWeight (fwdDiff uu j) ≤ a j :=
        (mul_le_mul_of_nonneg_left (meanCurvWeight_le_one _) ha_pos.le).trans_eq (mul_one _)
      have h2 : a j * (fwdDiff yy j / yy j) ≤ a j * (M * (fwdDiff z j / z j)) := by
        calc a j * (fwdDiff yy j / yy j)
            ≤ (a j * meanCurvWeight (fwdDiff uu j)) * (fwdDiff yy j / yy j) :=
              mul_le_mul_of_nonpos_right hle hdiv_nonpos
          _ = (a j * meanCurvWeight (fwdDiff uu j)) * fwdDiff yy j / yy j := by ring
          _ ≤ (M * a j) * fwdDiff z j / z j := hric j hj
          _ = a j * (M * (fwdDiff z j / z j)) := by ring
      exact le_of_mul_le_mul_left h2 ha_pos
    have hy_le_B := (le_mul_prod_one_add_mul_fwdDiff_div hy_pos hz_pos ⟨hM_pos, hM_lt1⟩
      hratio_le).2 k.1 k.2
    rw [hy_m] at hy_le_B
    rw [← extendZeroFrom_coe y k]
    exact ⟨(hy_pos k.1 k.2).le, hy_le_B⟩
  have hclos : closure {y : SeqFrom m | ∃ u ∈ Ω,
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k) *
        fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
      y ∈ S} ⊆ S := by
    let C_pair : Set (SeqFrom m × SeqFrom m) := {p | p.1 ∈ Ω ∧ p.2 ∈ Ω ∧
      extendZeroFrom m p.2 m = c ∧ (∀ k ≥ m, fwdDiff (extendZeroFrom m p.2) k ≤ 0) ∧
      (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m p.1) k) *
        fwdDiff (extendZeroFrom m p.2) k) n = G n (extendZeroFrom m p.2) (extendZeroFrom m p.1))}
    have hΩ_cpt : IsCompact Ω := hΩ_bdd.isCompact_of_isClosed hΩ_closed
    have hC_cpt : IsCompact C_pair :=
      (hΩ_cpt.prod hΩ_cpt).of_isClosed_subset (isClosed_linear_bvp_pair hΩ_closed hF)
        fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have himg_sub : {y : SeqFrom m | ∃ u ∈ Ω,
        (∀ n ≥ m, fwdDiff (fun k ↦ a k * meanCurvWeight (fwdDiff (extendZeroFrom m u) k) *
          fwdDiff (extendZeroFrom m y) k) n = G n (extendZeroFrom m y) (extendZeroFrom m u)) ∧
        y ∈ S} ⊆ Prod.snd '' C_pair := by
      rintro y ⟨u, huΩ, hy_eq, hy_S⟩
      exact ⟨(u, y), ⟨huΩ, hmaps u huΩ y ⟨hy_eq, hy_S⟩, hy_S.1, hy_S.2.2.1, hy_eq⟩, rfl⟩
    intro ybar hybar
    obtain ⟨⟨ubar, ybar'⟩, ⟨hubarΩ, hybarΩ, hybar_m, hybar_anti, hybar_eq⟩, hy_eq⟩ :=
      closure_minimal himg_sub (hC_cpt.image continuous_snd).isClosed hybar
    dsimp only at hy_eq; subst hy_eq
    let uu := extendZeroFrom m ubar; let yy := extendZeroFrom m ybar'
    have huu_bnd : ∀ k ≥ m, 0 ≤ uu k ∧ uu k ≤ c := fun k hk ↦ by
      dsimp only [uu]; rw [extendZeroFrom_of_ge ubar hk]
      exact ⟨(hubarΩ ⟨k, hk⟩).1, (hubarΩ ⟨k, hk⟩).2.trans (hB_bnd k hk).2⟩
    let r_u : ℕ → ℝ := fun k ↦ a k * meanCurvWeight (fwdDiff uu k)
    let p_u : ℕ → ℝ := fun k ↦ b k * tildeF F (uu (k + 1))
    obtain ⟨hmaj_u, hr_u_adm, hpsum_u⟩ := lin_coeff_majorant_bounds hc ha hb hF huu_bnd
    have hr_u_pos : ∀ k ≥ m, 0 < r_u k := fun k hk ↦ hmaj_u.pos_r hk
    have hr_u_ne : ∀ k ≥ m, r_u k ≠ 0 := fun k hk ↦ (hr_u_pos k hk).ne'
    have hp_u_nn : ∀ k ≥ m, 0 ≤ p_u k := fun k hk ↦
      ((isSturmMajorant_iff _ _ _ _ _).mp hmaj_u k hk).2.2.1
    have hyy_sol : IsLinearDiffSol m r_u p_u yy := (lin_eq_iff_isLinearDiffSol uu yy).mp hybar_eq
    have hyy_pos : ∀ k ≥ m, 0 < yy k := fun k hk ↦ by
      have hyy_nn : 0 ≤ yy k := by
        dsimp only [yy]; rw [extendZeroFrom_of_ge ybar' hk]; exact (hybarΩ ⟨k, hk⟩).1
      rcases eq_or_lt_of_le hyy_nn with h0 | hpos
      · exfalso
        have h1_le : yy (k + 1) ≤ yy k := (fwdDiff_le_zero_iff yy k).mp (hybar_anti k hk)
        have hk1 : m ≤ k + 1 := Nat.le_succ_of_le hk
        have h1_nn : 0 ≤ yy (k + 1) := by
          dsimp only [yy]; rw [extendZeroFrom_of_ge ybar' hk1]
          exact (hybarΩ ⟨k + 1, hk1⟩).1
        have hm0 := eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at hk hr_u_ne hyy_sol h0.symm
          (by linarith) m le_rfl
        dsimp only [yy] at hm0; linarith [hybar_m]
      · exact hpos
    have hyy_zero : Tendsto yy atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop m] with k hk; exact (hyy_pos k hk).le
      · filter_upwards [eventually_ge_atTop m] with k hk
        dsimp only [yy]; rw [extendZeroFrom_of_ge ybar' hk]; exact (hybarΩ ⟨k, hk⟩).2
    obtain ⟨w, hw_rec, hw_pos⟩ := exists_pos_isRecessiveSol_of_pos_majorant hmaj_u
      ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1 hz_pos
    have hcas0 := eq_recessive_of_tendsto_zero hr_u_adm hp_u_nn hpsum_u hw_rec hw_pos hyy_sol
      hyy_zero
    have hyy_nt : IsNontrivialOn m yy := (isNontrivialOn_iff _ _).mpr ⟨m, le_rfl, by
      dsimp only [yy]; rw [hybar_m]; exact hc.ne'⟩
    have hyy_rec := isRecessiveSol_of_casoratian_eq_zero hr_u_ne hw_rec hyy_sol hyy_nt hcas0
    have hno_u : IsNonoscillatoryEq m r_u p_u :=
      (isNonoscillatoryEq_iff_exists_isNonoscillatorySol hr_u_pos).mpr
        ⟨w, ((isRecessiveSol_iff _ _ _ _).mp hw_rec).1, (isNonoscillatorySol_iff _ _).mpr
          ⟨m, le_rfl, fun k hk ↦ mul_pos (hw_pos k hk) (hw_pos (k + 1) (by omega))⟩⟩
    exact ⟨hybar_m, hyy_pos, hybar_anti, (tendsto_sum_inv_r_u_iff ha huu_bnd hyy_pos).mp
      ((isRecessiveSol_iff_tendsto_sum_inv_atTop hr_u_pos hno_u hyy_sol).mp hyy_rec)⟩
  obtain ⟨x, hxΩ, hxS, _, hx_eq⟩ := exists_nat_bvp_of_linearization continuous_meanCurvWeight
    hG (fun _ _ _ ↦ rfl) hΩ_ne hΩ_closed hΩ_conv hΩ_bdd hu_uniq hmaps hclos
  have hx_m : x m = c := by have := hxS.1; rwa [extendZeroFrom_restrictFrom_of_ge x le_rfl] at this
  have hx_pos : ∀ k ≥ m, 0 < x k := fun k hk ↦ by
    have := hxS.2.1 k hk; rwa [extendZeroFrom_restrictFrom_of_ge x hk] at this
  have hx_anti : ∀ k ≥ m, fwdDiff x k ≤ 0 := fun k hk ↦ by
    have := hxS.2.2.1 k hk; rwa [fwdDiff_extendZeroFrom_restrictFrom_of_ge x hk] at this
  have hx_zero : Tendsto x atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop m] with k hk; exact (hx_pos k hk).le
    · filter_upwards [eventually_ge_atTop m] with k hk
      simpa only [restrictFrom_apply] using (hxΩ ⟨k, hk⟩).2
  have hx_sol : IsMeanCurvEqSol m a b F x := by
    rw [isMeanCurvEqSol_iff]; intro k hk
    have h1 := hx_eq k hk; dsimp only [g, G] at h1
    have hterm : b k * tildeF F (x (k + 1)) * x (k + 1) = b k * F (x (k + 1)) := by
      rw [mul_assoc, hF.tildeF_mul_eq (hx_pos (k + 1) (by omega)).le]
    have hlhs : fwdDiff (fun j ↦ a j * meanCurvOp (fwdDiff x j)) k =
        fwdDiff (fun j ↦ a j * fwdDiff x j * meanCurvWeight (fwdDiff x j)) k := by
      simp only [fwdDiff_apply, meanCurvOp_eq_mul_meanCurvWeight]; ring
    rw [hlhs, h1, hterm]; ring
  exact ⟨x, (isMeanCurvBVP_iff m c a b F x).mpr ⟨hx_sol, hx_m, hx_pos, hx_anti, hx_zero⟩⟩

/-- Theorem 2: if `(H₁)`–`(H₃)` hold and the linear equation Eq. (14) has a
positive strictly decreasing solution on `ℤ_m`, then the mean curvature BVP
Eq. (1)–(2) admits at least one solution. -/
theorem exists_isMeanCurvBVP {m : ℕ} {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hz : ∃ z : ℕ → ℝ,
      IsLinearDiffSol m (fun k ↦ a k / Real.sqrt (1 + c ^ 2))
        (fun k ↦ supRatio F c * b k) z ∧
      (∀ k ≥ m, 0 < z k) ∧ (∀ k ≥ m, fwdDiff z k < 0)) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x :=
  let ⟨z, hz_sol, hz_pos, hz_dec⟩ := hz
  exists_isMeanCurvBVP_of_nonincreasing hc ha hb hF
    ⟨z, hz_sol, hz_pos, fun k hk ↦ (hz_dec k hk).le⟩

/-! ### 2. Corollary 2: Solvability for Smaller Boundary Values -/

/-- Corollary 2, nonincreasing-solution version: if `(H₁)`–`(H₃)` hold and
Eq. (14) has a positive nonincreasing solution on `ℤ_m` for `c = c₀ > 0`, then the BVP
Eq. (1)–(2) admits a solution for every `c ∈ (0, c₀]`. -/
theorem exists_isMeanCurvBVP_of_le_nonincreasing {m : ℕ} {c₀ : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc₀ : 0 < c₀) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hz : ∃ z : ℕ → ℝ,
      IsLinearDiffSol m (fun k ↦ a k / Real.sqrt (1 + c₀ ^ 2))
        (fun k ↦ supRatio F c₀ * b k) z ∧
      (∀ k ≥ m, 0 < z k) ∧ (∀ k ≥ m, fwdDiff z k ≤ 0)) :
    ∀ {c : ℝ}, c ∈ Set.Ioc 0 c₀ → ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x := by
  intro c hc
  rcases hz with ⟨z, hz_sol, hz_pos, hz_anti⟩
  let R : ℕ → ℝ := fun k ↦ a k / Real.sqrt (1 + c₀ ^ 2)
  let P : ℕ → ℝ := fun k ↦ supRatio F c₀ * b k
  let r : ℕ → ℝ := fun k ↦ a k / Real.sqrt (1 + c ^ 2)
  let p : ℕ → ℝ := fun k ↦ supRatio F c * b k
  have ha_pos : ∀ k ≥ m, 0 < a k := ((isAdmissibleA_iff _ _).mp ha).1
  have hb_nn : ∀ k ≥ m, 0 ≤ b k := ((isAdmissibleB_iff _ _ _).mp hb).1
  have hmaj : IsSturmMajorant m r p R P := by
    rw [isSturmMajorant_iff]
    intro k hk
    have hsqrt_le : Real.sqrt (1 + c ^ 2) ≤ Real.sqrt (1 + c₀ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hsq : c ^ 2 ≤ c₀ ^ 2 := by nlinarith [hc.1, hc.2]
      linarith
    have hR_pos : 0 < R k := div_pos (ha_pos k hk) (Real.sqrt_pos.mpr (by positivity))
    have hRr : R k ≤ r k :=
      div_le_div_of_nonneg_left (ha_pos k hk).le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    have hp_nn : 0 ≤ p k := mul_nonneg (hF.supRatio_pos hc.1).le (hb_nn k hk)
    have hpP : p k ≤ P k :=
      mul_le_mul_of_nonneg_right (hF.supRatio_mono hc.1 hc.2) (hb_nn k hk)
    exact ⟨hR_pos, hRr, hp_nn, hpP⟩
  obtain ⟨u, hu_rec, hu_pos, _, _, hu_anti_imp⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj hz_sol hz_pos
  exact exists_isMeanCurvBVP_of_nonincreasing hc.1 ha hb hF
    ⟨u, ((isRecessiveSol_iff _ _ _ _).mp hu_rec).1, hu_pos, hu_anti_imp hz_anti⟩

/-- Corollary 2: if `(H₁)`–`(H₃)` hold and Eq. (14) has a positive strictly
decreasing solution on `ℤ_m` for `c = c₀ > 0`, then Eq. (1)–(2) admits a solution
for every `c ∈ (0, c₀]`. -/
theorem exists_isMeanCurvBVP_of_le {m : ℕ} {c₀ : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc₀ : 0 < c₀) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hz : ∃ z : ℕ → ℝ,
      IsLinearDiffSol m (fun k ↦ a k / Real.sqrt (1 + c₀ ^ 2))
        (fun k ↦ supRatio F c₀ * b k) z ∧
      (∀ k ≥ m, 0 < z k) ∧ (∀ k ≥ m, fwdDiff z k < 0)) :
    ∀ {c : ℝ}, c ∈ Set.Ioc 0 c₀ → ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x :=
  let ⟨z, hz_sol, hz_pos, hz_dec⟩ := hz
  exists_isMeanCurvBVP_of_le_nonincreasing hc₀ ha hb hF
    ⟨z, hz_sol, hz_pos, fun k hk ↦ (hz_dec k hk).le⟩

/-! ### 3. Lemma 6 and Reciprocal Euler Equation -/

/-- Lemma 6: the discrete Euler-type equation
`Δ((k + 1)² Δ x_k) + (1 / 4) x_{k+1} = 0` has a positive strictly decreasing recessive solution on
`ℤ_1`. -/
theorem exists_pos_strictAnti_isRecessiveSol_euler :
    ∃ x : ℕ → ℝ,
      IsRecessiveSol 1 (fun k ↦ ((k : ℝ) + 1) ^ 2) (fun _ ↦ 1 / 4) x ∧
      (∀ k ≥ 1, 0 < x k) ∧ (∀ k ≥ 1, fwdDiff x k < 0) := by
  let y : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico 1 k, (2 * (j : ℝ) + 1) / (2 * (j : ℝ))
  let x : ℕ → ℝ := fwdDiff y
  have hy_pos : ∀ k ≥ 1, 0 < y k := fun k _ ↦ Finset.prod_pos fun j hj ↦ by
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    positivity
  have hy_succ : ∀ k ≥ 1, y (k + 1) = y k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) := fun k hk ↦ by
    dsimp only [y]; rw [Finset.prod_Ico_succ_top hk]
  have hx_eq : ∀ k ≥ 1, x k = y k / (2 * (k : ℝ)) := fun k hk ↦ by
    dsimp only [x]; rw [fwdDiff_apply, hy_succ k hk]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk
    field_simp [hk_ne]; ring
  have hx_pos : ∀ k ≥ 1, 0 < x k := fun k hk ↦ by
    rw [hx_eq k hk]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    exact div_pos (hy_pos k hk) (by linarith)
  have hx_succ : ∀ k ≥ 1, x (k + 1) = x k * ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) :=
    fun k hk ↦ by
      rw [hx_eq (k + 1) (by omega), hy_succ k hk, hx_eq k hk]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hk_ne, hk1_ne]
  have hx_dec : ∀ k ≥ 1, fwdDiff x k < 0 := fun k hk ↦ by
    rw [fwdDiff_lt_zero_iff, hx_succ k hk]
    have hlt1 : (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact (mul_lt_mul_of_pos_left hlt1 (hx_pos k hk)).trans_eq (mul_one _)
  have hx_sol_scaled :
      IsLinearDiffSol 1 (fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1))
        (fun _ ↦ 1 / 4) x := by
    rw [isLinearDiffSol_iff]; intro k hk
    have hx_diff : ∀ n : ℕ, 1 ≤ n →
        ((1 / 2 : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) * fwdDiff x n =
          -((n : ℝ) + 1) / 2 * x (n + 1) := fun n hn ↦ by
      have hsucc := hx_succ n hn; rw [fwdDiff_apply, hsucc]
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hxn_eq : x n = (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * x (n + 1) := by
        rw [hsucc]; field_simp [hn1_ne, h2n1_ne]
      rw [hxn_eq]; field_simp [hn1_ne, h2n1_ne]; ring
    rw [fwdDiff_apply, hx_diff (k + 1) (by omega), hx_diff k hk]
    have hx_diff2 := hx_succ (k + 1) (by omega)
    push_cast at hx_diff2 ⊢; rw [hx_diff2]
    have hk2_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hk2_ne]; ring
  have hmaj : IsSturmMajorant 1 (fun k ↦ ((k : ℝ) + 1) ^ 2) (fun _ ↦ 1 / 4)
      (fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) (fun _ ↦ 1 / 4) := by
    rw [isSturmMajorant_iff]; intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    exact ⟨by positivity, by nlinarith, by norm_num, le_rfl⟩
  obtain ⟨u, hu_rec, hu_pos, _, hu_dec, _⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj hx_sol_scaled hx_pos
  exact ⟨u, hu_rec, hu_pos, hu_dec hx_dec⟩

/-- Counterexample to the unshifted reciprocal claim in Section 4 (Eq. (20) vs.
Eq. (23)): for any nontrivial solution `x` of Eq. (20) with `x 1 = 1, x 2 = 0`
and any `d ≠ 0`, the sequence `u_k = d * Δ x_k` fails Eq. (23) at `k = 1`. -/
theorem erratum_reciprocal_euler_counterexample :
    ∃ x : ℕ → ℝ, IsLinearDiffSol 1 (fun k ↦ ((k : ℝ) + 1) ^ 2) (fun _ ↦ 1 / 4) x ∧
      x 1 = 1 ∧ x 2 = 0 ∧
      ∀ d : ℝ, d ≠ 0 →
        ¬ IsLinearDiffSol 1 (fun _ ↦ 1) (fun k ↦ 1 / (4 * ((k : ℝ) + 1) ^ 2))
          (fun k ↦ d * fwdDiff x k) := by
  have hr_ne : ∀ k : ℕ, 1 ≤ k → ((k : ℝ) + 1) ^ 2 ≠ 0 := fun k _ ↦ by positivity
  obtain ⟨x, hx_sol, hx1, hx2⟩ := exists_isLinearDiffSol_at (m := 1) (N := 1)
    (r := fun k ↦ ((k : ℝ) + 1) ^ 2) (p := fun _ ↦ (1 / 4 : ℝ)) hr_ne 1 0
  refine ⟨x, hx_sol, hx1, hx2, fun d hd hu_sol ↦ ?_⟩
  have hx3 : x 3 = -4 / 9 := by
    have eq1 := (isLinearDiffSol_iff _ _ _ _).mp hx_sol 1 le_rfl
    simp only [fwdDiff_apply, hx1, hx2] at eq1; norm_num at eq1; linarith
  have hx4 : x 4 = -11 / 16 := by
    have eq2 := (isLinearDiffSol_iff _ _ _ _).mp hx_sol 2 (by omega)
    simp only [fwdDiff_apply, hx2, hx3] at eq2; norm_num at eq2; linarith
  have eq_u1 := (isLinearDiffSol_iff _ _ _ _).mp hu_sol 1 le_rfl
  simp only [fwdDiff_apply, hx1, hx2, hx3, hx4] at eq_u1; norm_num at eq_u1
  have hmul : d * (-55 / 144) = 0 := by linarith
  exact hd ((mul_eq_zero.mp hmul).resolve_right (by norm_num))

/-- Repaired reciprocal identity (forward direction from Eq. (23) to Eq. (20)):
if `u` solves `Δ² u_k + (1 / (4 (k + 1)²)) u_{k+1} = 0` on `ℤ_m`, then for every `d : ℝ`,
`x_k = d * Δ u_k` solves `Δ((k + 1)² Δ x_k) + (1 / 4) x_{k+1} = 0` on `ℤ_m`. -/
theorem isLinearDiffSol_euler_of_fwdDiff_discrEuler {m : ℕ} {u : ℕ → ℝ} (d : ℝ)
    (hu : IsLinearDiffSol m (fun _ ↦ 1) (fun k ↦ 1 / (4 * ((k : ℝ) + 1) ^ 2)) u) :
    IsLinearDiffSol m (fun k ↦ ((k : ℝ) + 1) ^ 2) (fun _ ↦ 1 / 4) (fun k ↦ d * fwdDiff u k) := by
  rw [isLinearDiffSol_iff] at hu ⊢
  intro k hk
  have eqk := hu k hk; have eqk1 := hu (k + 1) (by omega)
  simp only [fwdDiff_apply, one_mul] at eqk eqk1 ⊢
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2_ne : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have he0 : ((k : ℝ) + 1) ^ 2 * (d * (u (k + 2) - u (k + 1)) - d * (u (k + 1) - u k)) =
      -(d / 4) * u (k + 1) := by
    have hdu : u (k + 2) - u (k + 1) - (u (k + 1) - u k) =
        -u (k + 1) / (4 * ((k : ℝ) + 1) ^ 2) := by field_simp [hk1_ne] at eqk ⊢; linarith
    calc ((k : ℝ) + 1) ^ 2 * (d * (u (k + 2) - u (k + 1)) - d * (u (k + 1) - u k))
        = d * ((k : ℝ) + 1) ^ 2 * (u (k + 2) - u (k + 1) - (u (k + 1) - u k)) := by ring
      _ = d * ((k : ℝ) + 1) ^ 2 * (-u (k + 1) / (4 * ((k : ℝ) + 1) ^ 2)) := by rw [hdu]
      _ = -(d / 4) * u (k + 1) := by field_simp [hk1_ne]
  have he1 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
        (d * (u (k + 3) - u (k + 2)) - d * (u (k + 2) - u (k + 1))) =
      -(d / 4) * u (k + 2) := by
    have hdu : u (k + 3) - u (k + 2) - (u (k + 2) - u (k + 1)) =
        -u (k + 2) / (4 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      field_simp [hk2_ne] at eqk1 ⊢; linarith
    calc (((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
          (d * (u (k + 3) - u (k + 2)) - d * (u (k + 2) - u (k + 1)))
        = d * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
            (u (k + 3) - u (k + 2) - (u (k + 2) - u (k + 1))) := by ring
      _ = d * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
            (-u (k + 2) / (4 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2)) := by rw [hdu]
      _ = -(d / 4) * u (k + 2) := by field_simp [hk2_ne]
  rw [show k + 1 + 1 = k + 2 from rfl, he1, he0]; ring

/-- Repaired reciprocal identity (converse direction from Eq. (20) to Eq. (23)):
if `x` solves `Δ((k + 1)² Δ x_k) + (1 / 4) x_{k+1} = 0` on `ℤ_m`, then for every `d : ℝ`, the
weighted shifted forward difference `u_k = d * k² * Δ x_{k-1}` solves
`Δ² u_k + (1 / (4 (k + 1)²)) u_{k+1} = 0` on `ℤ_{m+1}`. -/
theorem isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler {m : ℕ} {x : ℕ → ℝ} (d : ℝ)
    (hx : IsLinearDiffSol m (fun k ↦ ((k : ℝ) + 1) ^ 2) (fun _ ↦ 1 / 4) x) :
    IsLinearDiffSol (m + 1) (fun _ ↦ 1) (fun k ↦ 1 / (4 * ((k : ℝ) + 1) ^ 2))
      (fun k ↦ d * (k : ℝ) ^ 2 * fwdDiff x (k - 1)) := by
  rw [isLinearDiffSol_iff] at hx ⊢
  intro k hk
  have eq0 := hx (k - 1) (by omega); have eq1 := hx k (by omega)
  have hidx0 : k - 1 + 1 = k := by omega
  have hidx1 : k + 1 - 1 = k := by omega
  have hidx2 : k + 2 - 1 = k + 1 := by omega
  simp only [fwdDiff_apply, one_mul, hidx0, hidx1, hidx2] at eq0 eq1 ⊢
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  rw [hk_cast] at eq0
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hdiff0 : ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) - (k : ℝ) ^ 2 * (x k - x (k - 1)) =
      -(1 / 4 : ℝ) * x k := by linarith
  have hdiff1 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (x (k + 2) - x (k + 1)) -
      ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) = -(1 / 4 : ℝ) * x (k + 1) := by linarith
  have hstep : (d * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (x (k + 2) - x (k + 1)) -
        d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k)) -
      (d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) - d * (k : ℝ) ^ 2 * (x k - x (k - 1))) =
      -(d / 4) * (x (k + 1) - x k) := by linear_combination d * hdiff1 - d * hdiff0
  rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  rw [show d * ((k : ℝ) + 1 + 1) ^ 2 * (x (k + 2) - x (k + 1)) -
      d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) -
      (d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) - d * (k : ℝ) ^ 2 * (x k - x (k - 1))) =
      (d * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (x (k + 2) - x (k + 1)) -
        d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k)) -
      (d * ((k : ℝ) + 1) ^ 2 * (x (k + 1) - x k) - d * (k : ℝ) ^ 2 * (x k - x (k - 1)))
      by push_cast; ring, hstep]
  field_simp [hk1_ne]; ring

/-! ### 4. Corollary 3: Effective Euler Majorant Criterion -/

/-- Corollary 3: for `m ≥ 1`, if `(H₁)`–`(H₃)` hold and there exists `λ > 0`
such that `a_k ≥ 4 λ (k + 1)²` and `√(1 + c²) L_c b_k ≤ λ` for all `k ≥ m`, then the mean
curvature BVP Eq. (1)–(2) has at least one solution. -/
theorem exists_isMeanCurvBVP_of_euler_majorant {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hcond : ∃ lam > 0, ∀ k ≥ m,
      4 * lam * ((k : ℝ) + 1) ^ 2 ≤ a k ∧
      Real.sqrt (1 + c ^ 2) * supRatio F c * b k ≤ lam) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x := by
  rcases hcond with ⟨lam, hlam_pos, hcond⟩
  obtain ⟨z₀, hz₀_rec, hz₀_pos, hz₀_dec⟩ := exists_pos_strictAnti_isRecessiveSol_euler
  have hz₀_sol := ((isRecessiveSol_iff _ _ _ _).mp hz₀_rec).1.mono hm
  let s : ℝ := 4 * lam / Real.sqrt (1 + c ^ 2)
  have hs_pos : 0 < s := by positivity
  have hz₀_scaled :
      IsLinearDiffSol m (fun k ↦ s * ((k : ℝ) + 1) ^ 2) (fun _ ↦ s * (1 / 4 : ℝ)) z₀ :=
    hz₀_sol.scale_coeffs s
  let R : ℕ → ℝ := fun k ↦ s * ((k : ℝ) + 1) ^ 2; let P : ℕ → ℝ := fun _ ↦ s * (1 / 4 : ℝ)
  let r : ℕ → ℝ := fun k ↦ a k / Real.sqrt (1 + c ^ 2); let p : ℕ → ℝ := fun k ↦ supRatio F c * b k
  have hb_nn : ∀ k ≥ m, 0 ≤ b k := ((isAdmissibleB_iff _ _ _).mp hb).1
  have hsqrt_pos : 0 < Real.sqrt (1 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hmaj : IsSturmMajorant m r p R P := by
    rw [isSturmMajorant_iff]; intro k hk; obtain ⟨hak, hbk⟩ := hcond k hk
    have hRr : R k ≤ r k := by
      dsimp only [R, r, s]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsqrt_pos]
      exact hak
    have hpP : p k ≤ P k := by
      have hP_eq : P k = lam / Real.sqrt (1 + c ^ 2) := by dsimp only [P, s]; ring
      rw [hP_eq, le_div_iff₀ hsqrt_pos]
      calc (supRatio F c * b k) * Real.sqrt (1 + c ^ 2)
          = Real.sqrt (1 + c ^ 2) * supRatio F c * b k := by ring
        _ ≤ lam := hbk
    exact ⟨by dsimp only [R]; positivity, hRr, mul_nonneg (hF.supRatio_pos hc).le (hb_nn k hk), hpP⟩
  obtain ⟨z, hz_rec, hz_pos, _, hz_dec_imp, _⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj hz₀_scaled
      (fun k hk ↦ hz₀_pos k (hm.trans hk))
  exact exists_isMeanCurvBVP hc ha hb hF ⟨z, ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1, hz_pos,
    hz_dec_imp (fun k hk ↦ hz₀_dec k (hm.trans hk))⟩

/-! ### 5. Exponential and Cubic Effective Majorant Criteria -/

/-- The sequence `x_k = 2^{-k}` solves `Δ(λ k 2^{k+1} Δ x_k) + λ 2^{k+1} x_{k+1} = 0` for all
`k ≥ 0`. -/
theorem isLinearDiffSol_exp_majorant (lam : ℝ) :
    IsLinearDiffSol 0 (fun k ↦ lam * (k : ℝ) * 2 ^ (k + 1)) (fun k ↦ lam * 2 ^ (k + 1))
      (fun k ↦ (2 : ℝ)⁻¹ ^ k) := by
  rw [isLinearDiffSol_iff]; intro k _
  have hstep : ∀ n : ℕ,
      (lam * (n : ℝ) * 2 ^ (n + 1)) * ((2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ n) =
        -lam * (n : ℝ) := fun n ↦ by
    have hinv : (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ n) = -1 := by
      rw [pow_succ (2 : ℝ) n, pow_succ (2 : ℝ)⁻¹ n]
      have hmul : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      calc ((2 : ℝ) ^ n * 2) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ ^ n)
          = ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) * (2 * (2 : ℝ)⁻¹ - 2) := by ring
        _ = 1 * (-1) := by rw [hmul]; norm_num
        _ = -1 := by norm_num
    calc (lam * (n : ℝ) * 2 ^ (n + 1)) * ((2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ n)
        = lam * (n : ℝ) * ((2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ n)) := by ring
      _ = -lam * (n : ℝ) := by rw [hinv]; ring
  have hrhs : (lam * 2 ^ (k + 1)) * (2 : ℝ)⁻¹ ^ (k + 1) = lam := by
    have hmul : (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc (lam * 2 ^ (k + 1)) * (2 : ℝ)⁻¹ ^ (k + 1)
        = lam * ((2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) := by ring
      _ = lam := by rw [hmul, mul_one]
  rw [fwdDiff_apply, fwdDiff_apply, fwdDiff_apply, hstep (k + 1), hstep k, hrhs]
  push_cast; ring

/-- Exponential majorant criterion on `ℤ_0` (Remark, lines 776–785): if `(H₁)`–`(H₃)` hold on
`ℤ_0` and there exists `λ > 0` such that `a_k ≥ λ k 2^{k+1}` and
`√(1 + c²) L_c b_k ≤ λ 2^{k+1}` for all `k ≥ 0`, then Eq. (1)–(2) has a solution on
`ℤ_0`. -/
theorem exists_isMeanCurvBVP_of_exp_majorant {c : ℝ} {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA 0 a) (hb : IsAdmissibleB 0 a b) (hF : IsAdmissibleF F)
    (hcond : ∃ lam > 0, ∀ k : ℕ,
      lam * (k : ℝ) * 2 ^ (k + 1) ≤ a k ∧
      Real.sqrt (1 + c ^ 2) * supRatio F c * b k ≤ lam * 2 ^ (k + 1)) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP 0 c a b F x := by
  rcases hcond with ⟨lam, hlam_pos, hcond⟩
  let S_c : ℝ := Real.sqrt (1 + c ^ 2)
  have hS_pos : 0 < S_c := Real.sqrt_pos.mpr (by positivity)
  let r : ℕ → ℝ := fun k ↦ a k / S_c; let p : ℕ → ℝ := fun k ↦ supRatio F c * b k
  let R : ℕ → ℝ := fun k ↦ (lam / S_c) * (k : ℝ) * 2 ^ (k + 1)
  let P : ℕ → ℝ := fun k ↦ (lam / S_c) * 2 ^ (k + 1); let x₀ : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  have hx₀_sol : IsLinearDiffSol 1 R P x₀ :=
    (isLinearDiffSol_exp_majorant (lam / S_c)).mono (by omega : 0 ≤ 1)
  have hx₀_pos : ∀ k ≥ 1, 0 < x₀ k := fun k _ ↦ by dsimp only [x₀]; positivity
  have hx₀_dec : ∀ k ≥ 1, fwdDiff x₀ k < 0 := fun k _ ↦ by
    rw [fwdDiff_lt_zero_iff]; dsimp only [x₀]; rw [pow_succ']
    have hpos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
    linarith
  have hb_nn : ∀ k ≥ 0, 0 ≤ b k := ((isAdmissibleB_iff _ _ _).mp hb).1
  have hmaj : IsSturmMajorant 1 r p R P := by
    rw [isSturmMajorant_iff]; intro k hk; obtain ⟨hak, hbk⟩ := hcond k
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hRr : R k ≤ r k := by
      dsimp only [R, r]
      rw [show (lam / S_c) * (k : ℝ) * 2 ^ (k + 1) = (lam * (k : ℝ) * 2 ^ (k + 1)) / S_c by ring]
      exact div_le_div_of_nonneg_right hak hS_pos.le
    have hpP : p k ≤ P k := by
      have hP_eq : P k = (lam * 2 ^ (k + 1)) / S_c := by dsimp only [P]; ring
      rw [hP_eq, le_div_iff₀ hS_pos]
      calc (supRatio F c * b k) * S_c = S_c * supRatio F c * b k := by ring
        _ ≤ lam * 2 ^ (k + 1) := hbk
    exact ⟨by dsimp only [R]; positivity, hRr,
      mul_nonneg (hF.supRatio_pos hc).le (hb_nn k (Nat.zero_le k)), hpP⟩
  obtain ⟨z₁, hz₁_rec, hz₁_pos, hz₁_ric, hz₁_dec, _⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj hx₀_sol hx₀_pos
  have ha_pos : ∀ k ≥ 0, 0 < a k := ((isAdmissibleA_iff _ _).mp ha).1
  have hr_ne : ∀ k ≥ 0, r k ≠ 0 := fun k hk ↦ (div_pos (ha_pos k hk) hS_pos).ne'
  obtain ⟨z, hz_sol, hz1, hz2⟩ := exists_isLinearDiffSol_at (m := 0) (N := 1) hr_ne (z₁ 1) (z₁ 2)
  have hz_agree : ∀ k ≥ 1, z k = z₁ k :=
    eq_on_Ici_of_isLinearDiffSol_eq_at le_rfl (fun k hk ↦ hr_ne k (Nat.zero_le k))
      (hz_sol.mono (by omega : 0 ≤ 1)) ((isRecessiveSol_iff _ _ _ _).mp hz₁_rec).1 hz1 hz2
  have hz_ric1 : r 1 * fwdDiff z₁ 1 ≤ (-2 * (lam / S_c)) * z₁ 1 := by
    have hric1 := hz₁_ric 1 le_rfl
    have hval : R 1 * fwdDiff x₀ 1 / x₀ 1 = -2 * (lam / S_c) := by
      dsimp only [R, x₀]; rw [fwdDiff_apply]; norm_num; ring
    rw [hval] at hric1; exact (div_le_iff₀ (hz₁_pos 1 le_rfl)).mp hric1
  have hz_fd0 : fwdDiff z 0 ≤ 0 := by
    have eq0 := (isLinearDiffSol_iff _ _ _ _).mp hz_sol 0 le_rfl
    have hfd1 : fwdDiff z 1 = fwdDiff z₁ 1 := by rw [fwdDiff_apply, fwdDiff_apply, hz1, hz2]
    have hp0_le : p 0 ≤ 2 * (lam / S_c) := by
      have h2_eq : 2 * (lam / S_c) = (lam * 2 ^ (0 + 1)) / S_c := by ring
      rw [h2_eq, le_div_iff₀ hS_pos]
      calc p 0 * S_c = S_c * supRatio F c * b 0 := by dsimp only [p]; ring
        _ ≤ lam * 2 ^ (0 + 1) := (hcond 0).2
    have hmul_le : r 0 * fwdDiff z 0 ≤ 0 := by
      have h1 : r 0 * fwdDiff z 0 = r 1 * fwdDiff z 1 + p 0 * z 1 := by
        rw [fwdDiff_apply] at eq0; linarith
      rw [h1, hfd1, hz1]
      linarith [mul_le_mul_of_nonneg_right hp0_le (hz₁_pos 1 le_rfl).le]
    have hr0_pos : 0 < r 0 := div_pos (ha_pos 0 le_rfl) hS_pos
    by_contra hgt; push Not at hgt; exact absurd (mul_pos hr0_pos hgt) hmul_le.not_gt
  have hz_pos_all : ∀ k ≥ 0, 0 < z k := fun k _ ↦ by
    cases k with
    | zero =>
      have hle : z 1 ≤ z 0 := (fwdDiff_le_zero_iff z 0).mp hz_fd0
      rw [hz1] at hle; exact (hz₁_pos 1 le_rfl).trans_le hle
    | succ n => rw [hz_agree (n + 1) (by omega)]; exact hz₁_pos (n + 1) (by omega)
  have hz_anti_all : ∀ k ≥ 0, fwdDiff z k ≤ 0 := fun k _ ↦ by
    cases k with
    | zero => exact hz_fd0
    | succ n =>
      rw [fwdDiff_apply, hz_agree (n + 2) (by omega), hz_agree (n + 1) (by omega), ← fwdDiff_apply]
      exact (hz₁_dec hx₀_dec (n + 1) (by omega)).le
  exact exists_isMeanCurvBVP_of_nonincreasing hc ha hb hF ⟨z, hz_sol, hz_pos_all, hz_anti_all⟩

/-- The sequence `x_k = k⁻¹` solves `Δ(λ k³ Δ x_k) + λ ((k² + 3k + 1)/(k + 2)) x_{k+1} = 0` for
all `k ≥ 1`. -/
theorem isLinearDiffSol_cubic_majorant (lam : ℝ) :
    IsLinearDiffSol 1 (fun k ↦ lam * (k : ℝ) ^ 3)
      (fun k ↦ lam * (((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) + 2)))
      (fun k ↦ (k : ℝ)⁻¹) := by
  rw [isLinearDiffSol_iff]; intro k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  simp only [fwdDiff_apply]; push_cast; field_simp [hk0, hk1, hk2]; ring

/-- Cubic majorant criterion on `ℤ_m` for `m ≥ 1` (Remark, lines 786–795): if `(H₁)`–`(H₃)`
hold and there exists `λ > 0` such that `a_k ≥ λ k³` and
`√(1 + c²) L_c b_k ≤ λ (k² + 3k + 1) / (k + 2)` for all `k ≥ m`, then Eq. (1)–(2)
has at least one solution. -/
theorem exists_isMeanCurvBVP_of_cubic_majorant {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (ha : IsAdmissibleA m a) (hb : IsAdmissibleB m a b) (hF : IsAdmissibleF F)
    (hcond : ∃ lam > 0, ∀ k ≥ m,
      lam * (k : ℝ) ^ 3 ≤ a k ∧
      Real.sqrt (1 + c ^ 2) * supRatio F c * b k ≤
        lam * (((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) + 2))) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP m c a b F x := by
  rcases hcond with ⟨lam, hlam_pos, hcond⟩
  let S_c : ℝ := Real.sqrt (1 + c ^ 2)
  have hS_pos : 0 < S_c := Real.sqrt_pos.mpr (by positivity)
  let r : ℕ → ℝ := fun k ↦ a k / S_c; let p : ℕ → ℝ := fun k ↦ supRatio F c * b k
  let R : ℕ → ℝ := fun k ↦ (lam / S_c) * (k : ℝ) ^ 3
  let P : ℕ → ℝ := fun k ↦ (lam / S_c) * (((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) + 2))
  let x₀ : ℕ → ℝ := fun k ↦ (k : ℝ)⁻¹
  have hx₀_sol : IsLinearDiffSol m R P x₀ := (isLinearDiffSol_cubic_majorant (lam / S_c)).mono hm
  have hx₀_pos : ∀ k ≥ m, 0 < x₀ k := fun k hk ↦ by
    dsimp only [x₀]; have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hm.trans hk)
    exact inv_pos.mpr hk_pos
  have hx₀_dec : ∀ k ≥ m, fwdDiff x₀ k < 0 := fun k hk ↦ by
    rw [fwdDiff_lt_zero_iff]; dsimp only [x₀]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hm.trans hk)
    exact inv_strictAnti₀ hk_pos (by push_cast; linarith)
  have hb_nn : ∀ k ≥ m, 0 ≤ b k := ((isAdmissibleB_iff _ _ _).mp hb).1
  have hmaj : IsSturmMajorant m r p R P := by
    rw [isSturmMajorant_iff]; intro k hk; obtain ⟨hak, hbk⟩ := hcond k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hm.trans hk)
    have hRr : R k ≤ r k := by
      dsimp only [R, r]; rw [show (lam / S_c) * (k : ℝ) ^ 3 = (lam * (k : ℝ) ^ 3) / S_c by ring]
      exact div_le_div_of_nonneg_right hak hS_pos.le
    have hpP : p k ≤ P k := by
      have hP_eq : P k = (lam * (((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) + 2))) / S_c := by
        dsimp only [P]; ring
      rw [hP_eq, le_div_iff₀ hS_pos]
      calc (supRatio F c * b k) * S_c = S_c * supRatio F c * b k := by ring
        _ ≤ lam * (((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) + 2)) := hbk
    exact ⟨by dsimp only [R]; positivity, hRr, mul_nonneg (hF.supRatio_pos hc).le (hb_nn k hk), hpP⟩
  obtain ⟨z, hz_rec, hz_pos, _, hz_dec_imp, _⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant hmaj hx₀_sol hx₀_pos
  exact exists_isMeanCurvBVP hc ha hb hF
    ⟨z, ((isRecessiveSol_iff _ _ _ _).mp hz_rec).1, hz_pos, hz_dec_imp hx₀_dec⟩

/-! ### 6. Example 2 (Eq. (26)) -/

/-- Diffusion coefficient sequence `a_k = (k + 1)²` in Example 2. -/
def example2A (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `example2A`. -/
theorem example2A_def (k : ℕ) : example2A k = ((k : ℝ) + 1) ^ 2 := by rfl

/-- Evaluation formula for `example2A`. -/
@[simp, grind =]
theorem example2A_apply (k : ℕ) : example2A k = ((k : ℝ) + 1) ^ 2 := by rfl

/-- Weight sequence `b_k = |sin k| / (4 √2 k)` in Example 2. -/
noncomputable def example2B (k : ℕ) : ℝ :=
  |Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ))

/-- Definitional unfolding of `example2B`. -/
theorem example2B_def (k : ℕ) :
    example2B k = |Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ)) := by rfl

/-- Evaluation formula for `example2B`. -/
@[simp, grind =]
theorem example2B_apply (k : ℕ) :
    example2B k = |Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ)) := by rfl

/-- Nonlinearity `F(u) = u³` in Example 2. -/
def example2F (u : ℝ) : ℝ := u ^ 3

/-- Definitional unfolding of `example2F`. -/
theorem example2F_def (u : ℝ) : example2F u = u ^ 3 := by rfl

/-- Evaluation formula for `example2F`. -/
@[simp, grind =]
theorem example2F_apply (u : ℝ) : example2F u = u ^ 3 := by rfl

/-- Verification of `(H₁)` for `example2A` on `ℤ_1`. -/
theorem isAdmissibleA_example2 : IsAdmissibleA 1 example2A := by
  rw [isAdmissibleA_iff]
  refine ⟨fun k _ ↦ by rw [example2A_apply]; positivity, ?_⟩
  have hsum : Summable (fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
  refine ((summable_nat_add_iff 2).mpr hsum).congr fun j ↦ ?_
  rw [example2A_apply]; push_cast; ring_nf

private lemma tailInvSum_example2A_le {k : ℕ} (hk : 1 ≤ k) :
    tailInvSum example2A k ≤ (k : ℝ)⁻¹ := by
  rw [tailInvSum_def]
  refine Real.tsum_le_of_sum_range_le (fun i ↦ by rw [example2A_apply]; positivity) fun n ↦ ?_
  have hterm : ∀ i : ℕ, (example2A (k + i))⁻¹ ≤ ((k : ℝ) + i)⁻¹ - ((k : ℝ) + (i + 1))⁻¹ := by
    intro i; rw [example2A_apply]
    have hki_pos : (0 : ℝ) < (k : ℝ) + i := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      linarith
    have hki1_pos : (0 : ℝ) < (k : ℝ) + i + 1 := by linarith
    have hsub : ((k : ℝ) + i)⁻¹ - ((k : ℝ) + (i + 1))⁻¹ =
        (((k : ℝ) + i) * ((k : ℝ) + i + 1))⁻¹ := by field_simp [hki_pos.ne', hki1_pos.ne']; ring
    rw [hsub]
    have hle : ((k : ℝ) + i) * ((k : ℝ) + i + 1) ≤ (((k + i : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith
    simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hki_pos hki1_pos) hle
  calc ∑ i ∈ Finset.range n, (example2A (k + i))⁻¹
      ≤ ∑ i ∈ Finset.range n, (((k : ℝ) + i)⁻¹ - ((k : ℝ) + (i + 1))⁻¹) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (k : ℝ)⁻¹ - ((k : ℝ) + n)⁻¹ := by
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    _ ≤ (k : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (by positivity))

/-- Verification of `(H₂)` for `example2A` and `example2B` on `ℤ_1`. -/
theorem isAdmissibleB_example2 : IsAdmissibleB 1 example2A example2B := by
  rw [isAdmissibleB_iff]
  refine ⟨fun k _ ↦ by rw [example2B_apply]; positivity, ?_⟩
  have hbound : ∀ j : ℕ,
      0 ≤ example2B (j + 1) * tailInvSum example2A (j + 1) ∧
      example2B (j + 1) * tailInvSum example2A (j + 1) ≤ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun j ↦ by
    have hb_nn : 0 ≤ example2B (j + 1) := by rw [example2B_apply]; positivity
    have htail_nn : 0 ≤ tailInvSum example2A (j + 1) :=
      (tailInvSum_pos isAdmissibleA_example2 (by omega)).le
    have h4sq_ge1 : (1 : ℝ) ≤ 4 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hb_le : example2B (j + 1) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [example2B_apply]
      calc |Real.sin ((j + 1 : ℕ) : ℝ)| / (4 * Real.sqrt 2 * ((j + 1 : ℕ) : ℝ))
          ≤ 1 / (4 * Real.sqrt 2 * ((j + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ ≤ 1 / (1 * ((j + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_right h4sq_ge1 hj1_pos.le)
        _ = ((j + 1 : ℕ) : ℝ)⁻¹ := by rw [one_mul, one_div]
    refine ⟨mul_nonneg hb_nn htail_nn, ?_⟩
    calc example2B (j + 1) * tailInvSum example2A (j + 1)
        ≤ ((j + 1 : ℕ) : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul hb_le (tailInvSum_example2A_le (by omega)) htail_nn (inv_nonneg.mpr hj1_pos.le)
      _ = (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [← sq, inv_pow]
  have hsum2 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  exact Summable.of_nonneg_of_le (fun j ↦ (hbound j).1) (fun j ↦ (hbound j).2) hsum2

/-- Verification of `(H₃)` for `example2F`. -/
theorem isAdmissibleF_example2 : IsAdmissibleF example2F := by
  rw [isAdmissibleF_iff]
  have heq : example2F = fun u : ℝ ↦ u ^ 3 := funext example2F_apply
  rw [heq]
  refine ⟨continuous_pow 3, fun u hu ↦ ?_, ⟨0, ?_⟩⟩
  · have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    calc 0 < (u ^ 2) ^ 2 := pow_pos hsq 2
      _ = u ^ 3 * u := by ring
  · have hratio : (fun u : ℝ ↦ u ^ 3 / u) =ᶠ[𝓝[>] 0] fun u : ℝ ↦ u ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu_ne : u ≠ 0 := ne_of_gt hu; field_simp [hu_ne]
    have h0 : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2 : Continuous (fun u : ℝ ↦ u ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact h0.congr' hratio.symm

/-- Exact evaluation `L_c = c²` for `example2F` when `c > 0`. -/
theorem supRatio_example2 {c : ℝ} (hc : 0 < c) : supRatio example2F c = c ^ 2 := by
  rw [supRatio_def]
  apply le_antisymm
  · refine csSup_le ⟨c ^ 2, c, ⟨hc, le_rfl⟩, by
      dsimp only; rw [example2F_apply]; field_simp [hc.ne']⟩ ?_
    rintro y ⟨u, hu, rfl⟩; dsimp only; rw [example2F_apply]
    have hu_ne : u ≠ 0 := ne_of_gt hu.1
    rw [show u ^ 3 / u = u ^ 2 by field_simp [hu_ne]]; nlinarith [hu.1, hu.2]
  · refine le_csSup (isAdmissibleF_example2.bddAbove_ratio_Ioc c) ?_
    exact ⟨c, ⟨hc, le_rfl⟩, by dsimp only; rw [example2F_apply]; field_simp [hc.ne']⟩

/-- Example 2 (Eq. (26)): for every `c ∈ (0, 1]`, the mean curvature BVP with
`a_k = (k + 1)²`, `b_k = |sin k| / (4 √2 k)`, and `F(u) = u³` on `ℤ_1` admits at least one
solution. -/
theorem exists_isMeanCurvBVP_example2 {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ x : ℕ → ℝ, IsMeanCurvBVP 1 c example2A example2B example2F x := by
  refine exists_isMeanCurvBVP_of_euler_majorant le_rfl hc.1
    isAdmissibleA_example2 isAdmissibleB_example2 isAdmissibleF_example2 ?_
  refine ⟨1 / 4, by norm_num, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [example2A_apply]; ring_nf; exact le_rfl
  · rw [supRatio_example2 hc.1, example2B_apply]
    have hsqrt_le : Real.sqrt (1 + c ^ 2) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by nlinarith [hc.1, hc.2])
    have hc2_le : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hb_nn : 0 ≤ |Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ)) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc Real.sqrt (1 + c ^ 2) * c ^ 2 * (|Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ)))
        ≤ Real.sqrt 2 * 1 * (|Real.sin (k : ℝ)| / (4 * Real.sqrt 2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt_le hc2_le (by positivity) (by positivity)) hb_nn
      _ = |Real.sin (k : ℝ)| / (4 * (k : ℝ)) := by
          have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hsq2_ne]
      _ ≤ 1 / (4 * 1) :=
          div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num

end Papers.arxiv_2011_12048

end
