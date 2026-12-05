module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_12048.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear Sturm Comparison Theory and Recessive Solutions

Formalizes Section 3 of Došlá–Matucci–Řehák (`arXiv:2011.12048`, lines 311–473) for linear
self-adjoint difference equations $\Delta(r_k \Delta y_k) + p_k y_{k+1} = 0$ on $\mathbb{Z}_m$.

## Main declarations

* `Papers.arxiv_2011_12048.pos_and_mul_fwdDiff_div_ge_on_Icc`,
  `Papers.arxiv_2011_12048.pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant_at`,
  `Papers.arxiv_2011_12048.pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant`,
  `Papers.arxiv_2011_12048.pos_and_fwdDiff_div_gt_of_isLinearDiffSol`: discrete Riccati comparison.
* `Papers.arxiv_2011_12048.exists_hasGenZeroAt_Ioc_of_isSturmMajorant`,
  `Papers.arxiv_2011_12048.exists_hasGenZeroAt_Icc_of_isSturmMajorant`,
  `Papers.arxiv_2011_12048.isNonoscillatorySol_of_isSturmMajorant`,
  `Papers.arxiv_2011_12048.IsNonoscillatoryEq.of_isSturmMajorant`,
  `Papers.arxiv_2011_12048.isNonoscillatoryEq_iff_exists_isNonoscillatorySol`: finite-interval
  Sturm comparison, Sturm separation, and nonoscillation transfer.
* `Papers.arxiv_2011_12048.exists_isRecessiveSol_of_isNonoscillatoryEq`,
  `Papers.arxiv_2011_12048.isRecessiveSol_iff_tendsto_sum_inv_atTop`,
  `Papers.arxiv_2011_12048.isRecessiveSol_iff_not_summable_inv`,
  `Papers.arxiv_2011_12048.IsRecessiveSol.eventually_fwdDiff_div_lt`: recessive solution existence
  and characterizations.
* `Papers.arxiv_2011_12048.exists_hasGenZeroAt_ge_of_isRecessiveSol`,
  `Papers.arxiv_2011_12048.mul_fwdDiff_div_le_of_isLinearDiffSol_pos`,
  `Papers.arxiv_2011_12048.mul_fwdDiff_div_le_of_isRecessiveSol`,
  `Papers.arxiv_2011_12048.exists_pos_isRecessiveSol_of_pos_majorant`,
  `Papers.arxiv_2011_12048.exists_pos_isRecessiveSol_le_of_pos_majorant`,
  `Papers.arxiv_2011_12048.exists_pos_strictAnti_isRecessiveSol`,
  `Papers.arxiv_2011_12048.exists_pos_antitone_isRecessiveSol`: generalized-zero transfer, global
  positivity, Riccati dominance, and decreasing inheritance.
* `Papers.arxiv_2011_12048.lemma5_general_ne_zero`, `Papers.arxiv_2011_12048.lemma5_repaired_pos`,
  `Papers.arxiv_2011_12048.tendsto_recessive_div_tailInvSum_pos`,
  `Papers.arxiv_2011_12048.not_exists_eventually_pos_tendsto_div_tailInvSum_of_neg`,
  `Papers.arxiv_2011_12048.erratum_lemma5_neg_d_counterexample`: tail asymptotics, repaired `0 < d`
  positivity statement, and negative-`d` counterexample.

## Source correspondence

* `main.tex`, Section 3 (lines 311–473):
  lines 330–332 (`isNonoscillatoryEq_iff_exists_isNonoscillatorySol`), lines 334–340
  (`exists_isRecessiveSol_of_isNonoscillatoryEq`), characterization (i)
  (`isRecessiveSol_iff_tendsto_sum_inv_atTop`, `isRecessiveSol_iff_not_summable_inv`),
  Eq. (8) (`IsRecessiveSol.eventually_fwdDiff_div_lt`), line 360
  (`IsNonoscillatoryEq.of_isSturmMajorant`), Proposition 1
  (`pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant`, `pos_and_fwdDiff_div_gt_of_isLinearDiffSol`),
  Proposition 2 (`exists_hasGenZeroAt_ge_of_isRecessiveSol`), Lemma 3 / Eq. (10)
  (`mul_fwdDiff_div_le_of_isRecessiveSol`), line 416
  (`exists_hasGenZeroAt_Ioc_of_isSturmMajorant`, `exists_hasGenZeroAt_Icc_of_isSturmMajorant`),
  Lemma 4 (`exists_pos_isRecessiveSol_of_pos_majorant`), Theorem 1 / Eq. (11)–(12)
  (`exists_pos_isRecessiveSol_le_of_pos_majorant`), Corollary 1
  (`exists_pos_strictAnti_isRecessiveSol`, `exists_pos_antitone_isRecessiveSol`), Lemma 5
  (`lemma5_repaired_pos`, `lemma5_general_ne_zero`, `tendsto_recessive_div_tailInvSum_pos`,
  `erratum_lemma5_neg_d_counterexample`).

## Formalization notes

For Lemma 5 (Section 3, lines 452–465), the sign condition `d ≠ 0` vs. `d > 0` for eventually
positive solutions of Eq. (7) is clarified and recorded in `README.md` (`## Formalization Notes`),
with `lemma5_general_ne_zero` (`d ≠ 0`), `lemma5_repaired_pos` (`0 < d`), and
`erratum_lemma5_neg_d_counterexample` (`d = -1`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2011_12048

/-! ### Private sign-normalization, congruence, and Riccati helpers -/

private lemma hasGenZeroAt_const_mul_iff {m n : ℕ} {s : ℝ} (hs : s ≠ 0) (x : ℕ → ℝ) :
    HasGenZeroAt m (fun k ↦ s * x k) n ↔ HasGenZeroAt m x n := by
  have hs2 : 0 < s * s := mul_self_pos.mpr hs
  simp only [hasGenZeroAt_iff, mul_eq_zero, hs, false_or]
  rw [show (s * x (n - 1)) * (s * x n) < 0 ↔ x (n - 1) * x n < 0 by
    rw [show (s * x (n - 1)) * (s * x n) = (s * s) * (x (n - 1) * x n) by ring]
    exact ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun h ↦ h.2) (fun h ↦ absurd hs2 h.1.not_gt),
      mul_neg_of_pos_of_neg hs2⟩]

private lemma isNonoscillatorySol_const_mul_iff {m : ℕ} {s : ℝ} (hs : s ≠ 0) (x : ℕ → ℝ) :
    IsNonoscillatorySol m (fun k ↦ s * x k) ↔ IsNonoscillatorySol m x := by
  have hs2 : 0 < s * s := mul_self_pos.mpr hs; simp only [isNonoscillatorySol_iff]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  rw [show (s * x k) * (s * x (k + 1)) = (s * s) * (x k * x (k + 1)) by ring]
  exact ⟨fun h ↦ (mul_pos_iff.mp h).elim (fun h ↦ h.2) (fun h ↦ absurd hs2 h.1.not_gt), mul_pos hs2⟩

private lemma isRecessiveSol_congr_on_Ici {m : ℕ} {r p u₁ u₂ : ℕ → ℝ}
    (hu₁ : IsRecessiveSol m r p u₁) (hu₂ : IsLinearDiffSol m r p u₂)
    (heq : ∀ k ≥ m, u₁ k = u₂ k) : IsRecessiveSol m r p u₂ := by
  rw [isRecessiveSol_iff] at hu₁ ⊢; rcases hu₁ with ⟨_, hu₁_nt, hlim⟩
  rcases (isNontrivialOn_iff _ _).mp hu₁_nt with ⟨k, hk, huk⟩
  refine ⟨hu₂, (isNontrivialOn_iff _ _).mpr ⟨k, hk, by rw [← heq k hk]; exact huk⟩,
    fun y hy hind ↦ ?_⟩
  have hind' : IsLinIndepOn m u₁ y := by
    rw [isLinIndepOn_iff] at hind ⊢
    exact fun a b hcomb ↦ hind a b fun j hj ↦ by rw [← heq j hj]; exact hcomb j hj
  refine (hlim y hy hind').congr' ?_
  filter_upwards [eventually_ge_atTop m] with j hj; rw [heq j hj]

private lemma all_pos_or_neg_of_no_hasGenZeroAt {m N : ℕ} {x : ℕ → ℝ} (hmN : m ≤ N)
    (hno : ∀ k ≥ N, ¬ HasGenZeroAt m x k) : (∀ k ≥ N, 0 < x k) ∨ (∀ k ≥ N, x k < 0) := by
  rw [← no_hasGenZeroAt_iff_all_pos_or_all_neg N x]; intro k hk hgz; apply hno k hk
  rw [hasGenZeroAt_iff] at hgz ⊢; rcases hgz with ⟨hNk, hx0 | ⟨hNk_lt, hmul⟩⟩
  · exact ⟨hmN.trans hNk, Or.inl hx0⟩
  · exact ⟨hmN.trans hNk, Or.inr ⟨lt_of_le_of_lt hmN hNk_lt, hmul⟩⟩

private lemma exists_sign_mul_pos_on_Ici {K : ℕ} {y : ℕ → ℝ}
    (hsign : (∀ k ≥ K, 0 < y k) ∨ (∀ k ≥ K, y k < 0)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k ≥ K, 0 < s * y k :=
  hsign.elim (fun h ↦ ⟨1, Or.inl rfl, fun k hk ↦ by simpa using h k hk⟩)
    (fun h ↦ ⟨-1, Or.inr rfl, fun k hk ↦ by linarith [h k hk]⟩)

private lemma sum_inv_Ico_pos {m K n : ℕ} {r u : ℕ → ℝ} (hmK : m ≤ K) (hKn : K < n)
    (hr : ∀ k ≥ m, 0 < r k) (hu : ∀ k ≥ K, 0 < u k) :
    0 < ∑ j ∈ Finset.Ico K n, (r j * u j * u (j + 1))⁻¹ :=
  Finset.sum_pos' (fun j hj ↦ by
    have hKj := (Finset.mem_Ico.mp hj).1
    exact inv_nonneg.mpr
      (mul_pos (mul_pos (hr j (hmK.trans hKj)) (hu j hKj)) (hu (j + 1) (by omega))).le)
    ⟨K, Finset.mem_Ico.mpr ⟨le_rfl, hKn⟩, inv_pos.mpr
      (mul_pos (mul_pos (hr K hmK) (hu K le_rfl)) (hu (K + 1) (by omega)))⟩

private lemma exists_pos_recessive_indep_pair {m : ℕ} {r p u y : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hno : IsNonoscillatoryEq m r p)
    (hu : IsRecessiveSol m r p u) (hy : IsLinearDiffSol m r p y) (hind : IsLinIndepOn m u y) :
    ∃ K ≥ m, ∃ su sy : ℝ, (su = 1 ∨ su = -1) ∧ (sy = 1 ∨ sy = -1) ∧
      (∀ k ≥ K, 0 < su * u k) ∧ (∀ k ≥ K, 0 < sy * y k) ∧
      IsRecessiveSol m r p (fun k ↦ su * u k) ∧ IsLinearDiffSol m r p (fun k ↦ sy * y k) ∧
      IsLinIndepOn m (fun k ↦ su * u k) (fun k ↦ sy * y k) ∧
      0 < casoratian r (fun k ↦ su * u k) (fun k ↦ sy * y k) m := by
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ (hr k hk).ne'
  rcases (isRecessiveSol_iff _ _ _ _).mp hu with ⟨hu_sol, hu_nt, _⟩
  have hy_nt : IsNontrivialOn m y := by
    by_contra htriv; rw [isNontrivialOn_iff] at htriv; push Not at htriv
    rw [isLinIndepOn_iff] at hind; exact one_ne_zero (hind 0 1 fun k hk ↦ by simp [htriv k hk]).2
  rw [isNonoscillatoryEq_iff] at hno
  obtain ⟨K₁, hK₁m, hsu0⟩ := (hno u hu_sol hu_nt).eventually_pos_or_neg
  obtain ⟨K₂, _, hsy0⟩ := (hno y hy hy_nt).eventually_pos_or_neg
  let K := max K₁ K₂; have hKm : m ≤ K := hK₁m.trans (le_max_left K₁ K₂)
  obtain ⟨su, hsu, hsu_pos⟩ := exists_sign_mul_pos_on_Ici <| hsu0.imp
    (fun h k hk ↦ h k ((le_max_left K₁ K₂).trans hk))
    (fun h k hk ↦ h k ((le_max_left K₁ K₂).trans hk))
  obtain ⟨sy, hsy, hsy_pos⟩ := exists_sign_mul_pos_on_Ici <| hsy0.imp
    (fun h k hk ↦ h k ((le_max_right K₁ K₂).trans hk))
    (fun h k hk ↦ h k ((le_max_right K₁ K₂).trans hk))
  have hsu_ne : su ≠ 0 := by rcases hsu with rfl | rfl <;> norm_num
  have hsy_ne : sy ≠ 0 := by rcases hsy with rfl | rfl <;> norm_num
  let u' : ℕ → ℝ := fun k ↦ su * u k; let y' : ℕ → ℝ := fun k ↦ sy * y k
  have hu' := hu.const_mul hsu_ne; have hy' := hy.const_mul sy
  have hind' : IsLinIndepOn m u' y' := by
    rw [isLinIndepOn_iff] at hind ⊢; intro a b hcomb
    have hab := hind (a * su) (b * sy) fun k hk ↦ by
      have hck := hcomb k hk; dsimp only [u', y'] at hck; linarith
    exact ⟨(mul_eq_zero.mp hab.1).resolve_right hsu_ne,
      (mul_eq_zero.mp hab.2).resolve_right hsy_ne⟩
  rcases (isRecessiveSol_iff _ _ _ _).mp hu' with ⟨hu'_sol, _, hu'_lim⟩
  have hW_pos : 0 < casoratian r u' y' m := by
    have hW_ne := (isLinIndepOn_iff_casoratian_ne_zero hr_ne hu'_sol hy').mp hind'
    by_contra hle; have hW_neg : casoratian r u' y' m < 0 := lt_of_le_of_ne (not_lt.mp hle) hW_ne
    have hinc : ∀ k ≥ K, u' K / y' K ≤ u' k / y' k := fun k hkK ↦ by
      have hid := sum_inv_mul_eq_div_sub hy' hu'_sol hKm hkK fun j hj ↦ by
        have hKj := (Finset.mem_Ico.mp hj).1
        exact ⟨(hsy_pos j hKj).ne', (hsy_pos (j + 1) (by omega)).ne', hr_ne j (hKm.trans hKj)⟩
      rw [casoratian_swap] at hid
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico K k, (r j * y' j * y' (j + 1))⁻¹ := Finset.sum_nonneg
        fun j hj ↦ by
          have hKj := (Finset.mem_Ico.mp hj).1
          exact inv_nonneg.mpr (mul_pos (mul_pos (hr j (hKm.trans hKj)) (hsy_pos j hKj))
            (hsy_pos (j + 1) (by omega))).le
      nlinarith [mul_nonneg (neg_pos.mpr hW_neg).le hsum_nn]
    obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop K).and ((hu'_lim y' hy' hind').eventually
      (gt_mem_nhds (div_pos (hsu_pos K le_rfl) (hsy_pos K le_rfl))))).exists
    linarith [hinc k hk1]
  exact ⟨K, hKm, su, sy, hsu, hsy, hsu_pos, hsy_pos, hu', hy', hind', hW_pos⟩

private lemma sturm_riccati_step {m k : ℕ} {r p R P x y : ℕ → ℝ} (hk : m ≤ k)
    (hR : 0 < R k) (hRr : R k ≤ r k) (hpP : p k ≤ P k)
    (hx : IsLinearDiffSol m R P x) (hy : IsLinearDiffSol m r p y)
    (hx0 : 0 < x k) (hx1 : 0 < x (k + 1)) (hy0 : 0 < y k)
    (hw : R k * fwdDiff x k / x k ≤ r k * fwdDiff y k / y k) :
    0 < y (k + 1) ∧
      R (k + 1) * fwdDiff x (k + 1) / x (k + 1) ≤ r (k + 1) * fwdDiff y (k + 1) / y (k + 1) ∧
      (R k * fwdDiff x k / x k < r k * fwdDiff y k / y k →
        R (k + 1) * fwdDiff x (k + 1) / x (k + 1) < r (k + 1) * fwdDiff y (k + 1) / y (k + 1)) := by
  set wx := R k * fwdDiff x k / x k; set wy := r k * fwdDiff y k / y k
  have hr : 0 < r k := hR.trans_le hRr
  have hRx : R k + wx = R k * x (k + 1) / x k := by
    dsimp only [wx]; rw [fwdDiff_apply]; field_simp [hx0.ne']; ring
  have hry : r k + wy = r k * y (k + 1) / y k := by
    dsimp only [wy]; rw [fwdDiff_apply]; field_simp [hy0.ne']; ring
  have hRx_pos : 0 < R k + wx := by rw [hRx]; positivity
  have hrx_pos : 0 < r k + wx := by linarith
  have hry_pos : 0 < r k + wy := by linarith
  have hy1_pos : 0 < y (k + 1) :=
    (mul_pos_iff_of_pos_left hr).mp ((div_pos_iff_of_pos_right hy0).mp (by linarith))
  have eqx := (isLinearDiffSol_iff _ _ _ _).mp hx k hk
  have eqy := (isLinearDiffSol_iff _ _ _ _).mp hy k hk; simp only [fwdDiff_apply] at eqx eqy
  have hx_step : R (k + 1) * fwdDiff x (k + 1) / x (k + 1) = R k * wx / (R k + wx) - P k := by
    rw [fwdDiff_apply, show R (k + 1) * (x (k + 1 + 1) - x (k + 1)) =
      R k * (x (k + 1) - x k) - P k * x (k + 1) by linarith, hRx]
    dsimp only [wx]; rw [fwdDiff_apply]; field_simp [hx0.ne', hx1.ne', hR.ne']
  have hy_step : r (k + 1) * fwdDiff y (k + 1) / y (k + 1) = r k * wy / (r k + wy) - p k := by
    rw [fwdDiff_apply, show r (k + 1) * (y (k + 1 + 1) - y (k + 1)) =
      r k * (y (k + 1) - y k) - p k * y (k + 1) by linarith, hry]
    dsimp only [wy]; rw [fwdDiff_apply]; field_simp [hy0.ne', hy1_pos.ne', hr.ne']
  have hid : r k * wy / (r k + wy) - R k * wx / (R k + wx) =
      r k ^ 2 * (wy - wx) / ((r k + wy) * (r k + wx)) +
        (r k - R k) * wx ^ 2 / ((r k + wx) * (R k + wx)) := by
    field_simp [hry_pos.ne', hrx_pos.ne', hRx_pos.ne']; ring
  have hterm1 : 0 ≤ r k ^ 2 * (wy - wx) / ((r k + wy) * (r k + wx)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw)) (mul_pos hry_pos hrx_pos).le
  have hterm2 : 0 ≤ (r k - R k) * wx ^ 2 / ((r k + wx) * (R k + wx)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hRr) (sq_nonneg _)) (mul_pos hrx_pos hRx_pos).le
  refine ⟨hy1_pos, by rw [hx_step, hy_step]; linarith, fun hlt ↦ ?_⟩
  have hterm1_pos : 0 < r k ^ 2 * (wy - wx) / ((r k + wy) * (r k + wx)) :=
    div_pos (mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hlt)) (mul_pos hry_pos hrx_pos)
  rw [hx_step, hy_step]; linarith

private lemma riccati_bound_at_zero_cross {m N : ℕ} {r p R P u x : ℕ → ℝ}
    (hmN : m ≤ N) (hR : 0 < R N) (hRr : R N ≤ r N) (hpP : p N ≤ P N)
    (hu : IsLinearDiffSol m r p u) (hx : IsLinearDiffSol m R P x)
    (huN : u N ≤ 0) (huN1 : 0 < u (N + 1)) (hxN : 0 ≤ x N) (hxN1 : 0 < x (N + 1)) :
    R (N + 1) * fwdDiff x (N + 1) / x (N + 1) ≤ r (N + 1) * fwdDiff u (N + 1) / u (N + 1) ∧
      (u N < 0 ∨ 0 < x N →
        R (N + 1) * fwdDiff x (N + 1) / x (N + 1) < r (N + 1) * fwdDiff u (N + 1) / u (N + 1)) := by
  have eqx := (isLinearDiffSol_iff _ _ _ _).mp hx N hmN
  have equ := (isLinearDiffSol_iff _ _ _ _).mp hu N hmN; simp only [fwdDiff_apply] at eqx equ
  have hux : r (N + 1) * fwdDiff u (N + 1) / u (N + 1) = r N - p N + r N * (-u N) / u (N + 1) := by
    rw [fwdDiff_apply, show r (N + 1) * (u (N + 1 + 1) - u (N + 1)) =
      r N * (u (N + 1) - u N) - p N * u (N + 1) by linarith]; field_simp [huN1.ne']; ring
  have hxx : R (N + 1) * fwdDiff x (N + 1) / x (N + 1) = R N - P N - R N * x N / x (N + 1) := by
    rw [fwdDiff_apply, show R (N + 1) * (x (N + 1 + 1) - x (N + 1)) =
      R N * (x (N + 1) - x N) - P N * x (N + 1) by linarith]; field_simp [hxN1.ne']; ring
  have hr := hR.trans_le hRr
  have ht1 : 0 ≤ r N * (-u N) / u (N + 1) :=
    div_nonneg (mul_nonneg hr.le (neg_nonneg.mpr huN)) huN1.le
  have ht2 : 0 ≤ R N * x N / x (N + 1) := div_nonneg (mul_nonneg hR.le hxN) hxN1.le
  rw [hux, hxx]; refine ⟨by linarith, fun h ↦ h.elim (fun hu_neg ↦ ?_) (fun hx_pos ↦ ?_)⟩
  · linarith [div_pos (mul_pos hr (neg_pos.mpr hu_neg)) huN1]
  · linarith [div_pos (mul_pos hR hx_pos) hxN1]

private lemma normalize_crossing_pair {m k : ℕ} {r p y : ℕ → ℝ}
    (hr : ∀ j ≥ m, 0 < r j) (hm : m ≤ k) (hy : IsLinearDiffSol m r p y)
    (hy_nt : IsNontrivialOn m y) (hmul : y k * y (k + 1) ≤ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ IsLinearDiffSol m r p (fun j ↦ s * y j) ∧
      s * y k ≤ 0 ∧ 0 ≤ s * y (k + 1) ∧ ¬ (s * y k = 0 ∧ s * y (k + 1) = 0) := by
  have hr_ne : ∀ j ≥ m, r j ≠ 0 := fun j hj ↦ ne_of_gt (hr j hj)
  have hnz : ¬ (y k = 0 ∧ y (k + 1) = 0) := fun ⟨h0, h1⟩ ↦ by
    have hz := eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at hm hr_ne hy h0 h1
    rcases (isNontrivialOn_iff _ _).mp hy_nt with ⟨j, hj, hyj⟩; exact hyj (hz j hj)
  rcases lt_or_ge (y (k + 1)) 0 with h1 | h1
  · have hyk0 : 0 ≤ y k := by nlinarith
    refine ⟨-1, Or.inr rfl, hy.const_mul (-1), by linarith, by linarith, ?_⟩
    rintro ⟨e0, e1⟩; apply hnz; constructor <;> linarith
  · rcases le_or_gt (y k) 0 with h0 | h0
    · exact ⟨1, Or.inl rfl, hy.const_mul 1, by simpa using h0, by simpa using h1,
        by simpa using hnz⟩
    · have hyk1 : y (k + 1) = 0 := by nlinarith
      refine ⟨-1, Or.inr rfl, hy.const_mul (-1), by linarith, by linarith, ?_⟩
      rintro ⟨e0, e1⟩; apply hnz; constructor <;> linarith

private lemma succ_pos_of_zero_crossing_step {m k : ℕ} {r p y : ℕ → ℝ}
    (hr : ∀ j ≥ m, 0 < r j) (hm : m ≤ k) (hy : IsLinearDiffSol m r p y)
    (hy0 : y k < 0) (hy1 : y (k + 1) = 0) : 0 < y (k + 2) := by
  have equ := (isLinearDiffSol_iff _ _ _ _).mp hy k hm; simp only [fwdDiff_apply, hy1] at equ
  have hprod : 0 < r (k + 1) * y (k + 2) := by nlinarith [mul_pos (hr k hm) (neg_pos.mpr hy0)]
  exact (mul_pos_iff_of_pos_left (hr (k + 1) (by omega))).mp hprod

private lemma isLinIndepOn_of_fwdDiff_div_ne {m N : ℕ} {r p u y : ℕ → ℝ}
    (hmN : m ≤ N) (hr : ∀ k ≥ m, 0 < r k)
    (hu : IsLinearDiffSol m r p u) (hy : IsLinearDiffSol m r p y)
    (huN : u N ≠ 0) (hyN : y N ≠ 0) (hne : fwdDiff u N / u N ≠ fwdDiff y N / y N) :
    IsLinIndepOn m u y := by
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ ne_of_gt (hr k hk)
  rw [isLinIndepOn_iff_casoratian_ne_zero hr_ne hu hy,
    ← casoratian_eq_of_isLinearDiffSol hu hy N hmN, casoratian_def]
  have hid : r N * (u N * fwdDiff y N - fwdDiff u N * y N) =
      r N * u N * y N * (fwdDiff y N / y N - fwdDiff u N / u N) := by field_simp [huN, hyN]
  rw [hid]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr_ne N hmN) huN) hyN)
    (sub_ne_zero.mpr hne.symm)

/-! ### Discrete Riccati comparison (Proposition 1) -/

/-- Finite-interval discrete Riccati comparison on `[K, M]`. -/
theorem pos_and_mul_fwdDiff_div_ge_on_Icc {m K M : ℕ} {r p R P x y : ℕ → ℝ}
    (hmK : m ≤ K) (_hKM : K ≤ M) (hmaj : IsSturmMajorant m r p R P)
    (hx : IsLinearDiffSol m R P x) (hx_pos : ∀ k, K ≤ k → k ≤ M → 0 < x k)
    (hy : IsLinearDiffSol m r p y) (hyK : 0 < y K)
    (hwK : R K * fwdDiff x K / x K ≤ r K * fwdDiff y K / y K) :
    ∀ k, K ≤ k → k ≤ M → 0 < y k ∧ R k * fwdDiff x k / x k ≤ r k * fwdDiff y k / y k := by
  have hstep : ∀ d : ℕ, K + d ≤ M → 0 < y (K + d) ∧
      R (K + d) * fwdDiff x (K + d) / x (K + d) ≤ r (K + d) * fwdDiff y (K + d) / y (K + d) := by
    intro d; induction d with
    | zero => intro _; exact ⟨hyK, hwK⟩
    | succ d ih =>
      intro hd1; obtain ⟨hyd, hwd⟩ := ih (Nat.le_of_succ_le hd1)
      have hmk := hmK.trans (Nat.le_add_right K d)
      obtain ⟨hR, hRr, _, hpP⟩ := (isSturmMajorant_iff _ _ _ _ _).mp hmaj (K + d) hmk
      have hres := sturm_riccati_step hmk hR hRr hpP hx hy
        (hx_pos (K + d) (Nat.le_add_right K d) (Nat.le_of_succ_le hd1))
        (hx_pos (K + d + 1) (by omega) hd1) hyd hwd
      exact ⟨hres.1, hres.2.1⟩
  intro k hkK hkM; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkK; exact hstep d hkM

/-- Half-line discrete Riccati comparison starting at `K ≥ m`. -/
theorem pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant_at {m K : ℕ} {r p R P x y : ℕ → ℝ}
    (hmK : m ≤ K) (hmaj : IsSturmMajorant m r p R P)
    (hx : IsLinearDiffSol m R P x) (hx_pos : ∀ k ≥ K, 0 < x k)
    (hy : IsLinearDiffSol m r p y) (hyK : 0 < y K)
    (hwK : R K * fwdDiff x K / x K ≤ r K * fwdDiff y K / y K) :
    ∀ k ≥ K, 0 < y k ∧ R k * fwdDiff x k / x k ≤ r k * fwdDiff y k / y k := fun k hkK ↦
  pos_and_mul_fwdDiff_div_ge_on_Icc hmK hkK hmaj hx
    (fun j hjK _ ↦ hx_pos j hjK) hy hyK hwK k hkK le_rfl

/-- Global discrete Riccati comparison on `[m, ∞)`. -/
theorem pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant {m : ℕ} {r p R P x y : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ m, 0 < x k) (hy : IsLinearDiffSol m r p y) (hym : 0 < y m)
    (hwm : R m * fwdDiff x m / x m ≤ r m * fwdDiff y m / y m) :
    ∀ k ≥ m, 0 < y k ∧ R k * fwdDiff x k / x k ≤ r k * fwdDiff y k / y k :=
  pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant_at le_rfl hmaj hx hx_pos hy hym hwm

/-- Strict ratio comparison on `[K, ∞)` for two solutions of the same linear equation. -/
theorem pos_and_fwdDiff_div_gt_of_isLinearDiffSol_at {m K : ℕ} {r p y ybar : ℕ → ℝ}
    (hmK : m ≤ K) (hr : ∀ k ≥ m, 0 < r k) (hy : IsLinearDiffSol m r p y)
    (hy_pos : ∀ k ≥ K, 0 < y k) (hybar : IsLinearDiffSol m r p ybar)
    (hybar_K : 0 < ybar K) (hdK : fwdDiff y K / y K < fwdDiff ybar K / ybar K) :
    ∀ k ≥ K, 0 < ybar k ∧ fwdDiff y k / y k < fwdDiff ybar k / ybar k := by
  have hstep : ∀ d : ℕ,
      0 < ybar (K + d) ∧ fwdDiff y (K + d) / y (K + d) < fwdDiff ybar (K + d) / ybar (K + d) := by
    intro d; induction d with
    | zero => exact ⟨hybar_K, hdK⟩
    | succ d ih =>
      obtain ⟨hyd, hdd⟩ := ih; have hmk := hmK.trans (Nat.le_add_right K d)
      have hrk := hr (K + d) hmk
      have hmul_lt : r (K + d) * fwdDiff y (K + d) / y (K + d) <
          r (K + d) * fwdDiff ybar (K + d) / ybar (K + d) := by
        simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hdd hrk
      have hres := sturm_riccati_step hmk hrk le_rfl le_rfl hy hybar
        (hy_pos (K + d) (Nat.le_add_right K d)) (hy_pos (K + d + 1) (by omega)) hyd hmul_lt.le
      have hmul' : r (K + d + 1) * (fwdDiff y (K + d + 1) / y (K + d + 1)) <
          r (K + d + 1) * (fwdDiff ybar (K + d + 1) / ybar (K + d + 1)) := by
        simpa only [mul_div_assoc] using hres.2.2 hmul_lt
      exact ⟨hres.1, lt_of_mul_lt_mul_left hmul' (hr (K + d + 1) (by omega)).le⟩
  intro k hkK; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkK; exact hstep d

/-- Strict ratio comparison on `[m, ∞)` for two solutions of the same linear equation. -/
theorem pos_and_fwdDiff_div_gt_of_isLinearDiffSol {m : ℕ} {r p y ybar : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hy : IsLinearDiffSol m r p y)
    (hy_pos : ∀ k ≥ m, 0 < y k) (hybar : IsLinearDiffSol m r p ybar)
    (hybar_m : 0 < ybar m) (hdm : fwdDiff y m / y m < fwdDiff ybar m / ybar m) :
    ∀ k ≥ m, 0 < ybar k ∧ fwdDiff y k / y k < fwdDiff ybar k / ybar k :=
  pos_and_fwdDiff_div_gt_of_isLinearDiffSol_at le_rfl hr hy hy_pos hybar hybar_m hdm

/-! ### Finite-interval Sturm comparison -/

/-- Finite-interval discrete Sturm comparison on `(N, M]`. -/
theorem exists_hasGenZeroAt_Ioc_of_isSturmMajorant {m N M : ℕ} {r p R P u x : ℕ → ℝ}
    (hmN : m ≤ N) (hNM : N + 2 ≤ M) (hmaj : IsSturmMajorant m r p R P)
    (hu : IsLinearDiffSol m r p u) (hu_nt : IsNontrivialOn m u)
    (huN : u N * u (N + 1) ≤ 0) (huM : HasGenZeroAt m u M)
    (hx : IsLinearDiffSol m R P x) : ∃ k, N < k ∧ k ≤ M ∧ HasGenZeroAt m x k := by
  by_contra hno; push Not at hno
  have hx_ne : ∀ k, N + 1 ≤ k → k ≤ M → x k ≠ 0 := fun k hk1 hk2 hx0 ↦
    hno k hk1 hk2 ((hasGenZeroAt_iff _ _ _).mpr ⟨hmN.trans (by omega), Or.inl hx0⟩)
  have hx_mul : ∀ k, N + 1 ≤ k → k ≤ M → 0 ≤ x (k - 1) * x k := fun k hk1 hk2 ↦ by
    by_contra hlt; push Not at hlt
    exact hno k hk1 hk2
      ((hasGenZeroAt_iff _ _ _).mpr ⟨hmN.trans (by omega), Or.inr ⟨by omega, hlt⟩⟩)
  have hx_step : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * x (N + 1) →
      ∀ k, N + 1 ≤ k → k ≤ M → 0 < s * x k := fun s hs hbase k hk1 hk2 ↦ by
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1; induction d with
    | zero => exact hbase
    | succ d ih =>
      have hmul := hx_mul (N + 1 + (d + 1)) (by omega) hk2
      rw [show N + 1 + (d + 1) - 1 = N + 1 + d by omega] at hmul
      have hmul' : 0 ≤ (s * x (N + 1 + d)) * (s * x (N + 1 + (d + 1))) := by
        rw [show (s * x (N + 1 + d)) * (s * x (N + 1 + (d + 1))) =
          (s * s) * (x (N + 1 + d) * x (N + 1 + (d + 1))) by ring, hss, one_mul]; exact hmul
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hmul' (ih (by omega) (by omega)))
        (mul_ne_zero hsne (hx_ne (N + 1 + (d + 1)) (by omega) hk2)).symm
  have hx_pos_ex : ∃ x' : ℕ → ℝ, IsLinearDiffSol m R P x' ∧ 0 ≤ x' N ∧
      ∀ k, N + 1 ≤ k → k ≤ M → 0 < x' k := by
    have hmul := hx_mul (N + 1) le_rfl (by omega); rw [Nat.add_sub_cancel] at hmul
    rcases lt_or_gt_of_ne (hx_ne (N + 1) le_rfl (by omega)) with hneg | hpos
    · have hs := hx_step (-1) (Or.inr rfl) (by linarith)
      exact ⟨fun k ↦ -x k, hx.neg, by nlinarith, fun k hk1 hk2 ↦ by linarith [hs k hk1 hk2]⟩
    · exact ⟨x, hx, by nlinarith, fun k hk1 hk2 ↦ by
        simpa using hx_step 1 (Or.inl rfl) (by simpa using hpos) k hk1 hk2⟩
  obtain ⟨x', hx', hx'N, hx'_pos⟩ := hx_pos_ex
  obtain ⟨s, hs, hu', hu'N, hu'N1, hu'_nz⟩ :=
    normalize_crossing_pair (fun j hj ↦ hmaj.pos_r hj) hmN hu hu_nt huN
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let u' : ℕ → ℝ := fun j ↦ s * u j
  have hu'M : HasGenZeroAt m u' M := (hasGenZeroAt_const_mul_iff hs_ne u).mpr huM
  have hcontra : ∀ K, N + 1 ≤ K → K < M → 0 < u' K →
      R K * fwdDiff x' K / x' K ≤ r K * fwdDiff u' K / u' K → False := fun K hKN hKM huK hric ↦ by
    have hu'_all := pos_and_mul_fwdDiff_div_ge_on_Icc (hmN.trans (by omega)) hKM.le hmaj hx'
      (fun k hk1 hk2 ↦ hx'_pos k (hKN.trans hk1) hk2) hu' huK hric
    have hm1 := (hu'_all (M - 1) (by omega) (Nat.sub_le M 1)).1
    have hm0 := (hu'_all M (by omega) le_rfl).1
    rw [hasGenZeroAt_iff] at hu'M
    rcases hu'M with ⟨_, h0 | ⟨_, hmul⟩⟩ <;> [exact hm0.ne' h0; nlinarith]
  rcases eq_or_lt_of_le hu'N1 with hu'N1_0 | hu'N1_pos
  · have hu'N_neg : u' N < 0 := lt_of_le_of_ne hu'N fun h ↦ hu'_nz ⟨h, hu'N1_0.symm⟩
    have hu'N2_pos := succ_pos_of_zero_crossing_step (fun j hj ↦ hmaj.pos_r hj) hmN hu'
      hu'N_neg hu'N1_0.symm
    rcases eq_or_lt_of_le hNM with rfl | hNM_lt
    · rw [hasGenZeroAt_iff] at hu'M; rcases hu'M with ⟨_, h0 | ⟨_, hmul⟩⟩
      · exact hu'N2_pos.ne' h0
      · rw [show N + 2 - 1 = N + 1 by omega] at hmul; dsimp only [u'] at hmul
        rw [← hu'N1_0, zero_mul] at hmul; exact lt_irrefl 0 hmul
    · obtain ⟨hR1, hRr1, _, hpP1⟩ := (isSturmMajorant_iff _ _ _ _ _).mp hmaj (N + 1) (by omega)
      exact hcontra (N + 2) (by omega) hNM_lt hu'N2_pos (riccati_bound_at_zero_cross (by omega)
        hR1 hRr1 hpP1 hu' hx' (le_of_eq hu'N1_0.symm) hu'N2_pos
        (hx'_pos (N + 1) le_rfl (by omega)).le (hx'_pos (N + 2) (by omega) hNM_lt.le)).1
  · obtain ⟨hRN, hRrN, _, hpPN⟩ := (isSturmMajorant_iff _ _ _ _ _).mp hmaj N hmN
    exact hcontra (N + 1) le_rfl (by omega) hu'N1_pos (riccati_bound_at_zero_cross hmN hRN hRrN
      hpPN hu' hx' hu'N hu'N1_pos hx'N (hx'_pos (N + 1) le_rfl (by omega))).1

/-- Finite-interval discrete Sturm comparison on `[N₁, N₂]`. -/
theorem exists_hasGenZeroAt_Icc_of_isSturmMajorant {m N₁ N₂ : ℕ} {r p R P u x : ℕ → ℝ}
    (hN : N₁ < N₂) (hmaj : IsSturmMajorant m r p R P)
    (hu : IsLinearDiffSol m r p u) (hu_nt : IsNontrivialOn m u)
    (hu1 : HasGenZeroAt m u N₁) (hu2 : HasGenZeroAt m u N₂)
    (hx : IsLinearDiffSol m R P x) : ∃ k, N₁ ≤ k ∧ k ≤ N₂ ∧ HasGenZeroAt m x k := by
  rw [hasGenZeroAt_iff] at hu1; rcases hu1 with ⟨hmN1, hu1_0 | ⟨_, hmul⟩⟩
  · have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ ne_of_gt (hmaj.pos_r hk)
    have hu_succ_ne : u (N₁ + 1) ≠ 0 := fun h1 ↦ by
      have hz := eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at hmN1 hr_ne hu hu1_0 h1
      rcases (isNontrivialOn_iff _ _).mp hu_nt with ⟨k, hk, huk⟩; exact huk (hz k hk)
    have hN2_ge : N₁ + 2 ≤ N₂ := by
      by_contra hlt; have hN2_eq : N₂ = N₁ + 1 := by omega
      subst hN2_eq; rw [hasGenZeroAt_iff] at hu2; rcases hu2 with ⟨_, h0 | ⟨_, hmul2⟩⟩
      · exact hu_succ_ne h0
      · rw [Nat.add_sub_cancel, hu1_0, zero_mul] at hmul2; exact lt_irrefl 0 hmul2
    obtain ⟨k, hk1, hk2, hgz⟩ := exists_hasGenZeroAt_Ioc_of_isSturmMajorant hmN1 hN2_ge hmaj
      hu hu_nt (by rw [hu1_0, zero_mul]) hu2 hx
    exact ⟨k, hk1.le, hk2, hgz⟩
  · have heq : N₁ - 1 + 1 = N₁ := by omega
    obtain ⟨k, hk1, hk2, hgz⟩ := exists_hasGenZeroAt_Ioc_of_isSturmMajorant (by omega)
      (by omega : (N₁ - 1) + 2 ≤ N₂) hmaj hu hu_nt (by rw [heq]; exact hmul.le) hu2 hx
    exact ⟨k, by omega, hk2, hgz⟩

/-! ### Sturm separation and majorant nonoscillation transfer -/

private lemma isNonoscillatorySol_of_crossing_dom {m K : ℕ} {r p R P x y : ℕ → ℝ}
    (hmK : m ≤ K) (hR : ∀ k ≥ m, 0 < R k) (hRr : ∀ k ≥ m, R k ≤ r k)
    (hpP : ∀ k ≥ m, p k ≤ P k) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ K, 0 < x k) (hy : IsLinearDiffSol m r p y) (hy_nt : IsNontrivialOn m y) :
    IsNonoscillatorySol m y := by
  have hr : ∀ k ≥ m, 0 < r k := fun k hk ↦ (hR k hk).trans_le (hRr k hk)
  have hstep_ge : ∀ {M : ℕ}, m ≤ M → ∀ {y' : ℕ → ℝ}, IsLinearDiffSol m r p y' → 0 < y' M →
      (∀ k ≥ M, 0 < x k) → R M * fwdDiff x M / x M ≤ r M * fwdDiff y' M / y' M →
      ∀ k ≥ M, 0 < y' k := fun {M} hMm {y'} hy' hy'M hxM hwM k hkM ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkM
    have hrec : ∀ d : ℕ, 0 < y' (M + d) ∧ R (M + d) * fwdDiff x (M + d) / x (M + d) ≤
        r (M + d) * fwdDiff y' (M + d) / y' (M + d) := fun d ↦ by
      induction d with
      | zero => exact ⟨hy'M, hwM⟩
      | succ d ih =>
        obtain ⟨hyd, hwd⟩ := ih; have hmd := hMm.trans (Nat.le_add_right M d)
        have hres := sturm_riccati_step hmd (hR _ hmd) (hRr _ hmd) (hpP _ hmd) hx hy'
          (hxM (M + d) (Nat.le_add_right M d)) (hxM (M + d + 1) (by omega)) hyd hwd
        exact ⟨hres.1, hres.2.1⟩
    exact (hrec d).1
  by_contra hy_osc
  have hy_osc' := hy_osc; rw [isNonoscillatorySol_iff] at hy_osc'; push Not at hy_osc'
  obtain ⟨k₁, hk₁K, hmul⟩ := hy_osc' K hmK; have hmk₁ := hmK.trans hk₁K
  obtain ⟨s, hs, hy', hy'0, hy'1, hy'nz⟩ := normalize_crossing_pair hr hmk₁ hy hy_nt hmul
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let y' : ℕ → ℝ := fun j ↦ s * y j
  have hy'_pos_on : ∃ M ≥ m, ∀ k ≥ M, 0 < y' k := by
    rcases eq_or_lt_of_le hy'1 with hy'1_0 | hy'1_pos
    · have hy'0_neg : y' k₁ < 0 := lt_of_le_of_ne hy'0 fun h ↦ hy'nz ⟨h, hy'1_0.symm⟩
      have hy'2_pos := succ_pos_of_zero_crossing_step hr hmk₁ hy' hy'0_neg hy'1_0.symm
      exact ⟨k₁ + 2, by omega, hstep_ge (by omega) hy' hy'2_pos (fun k hk ↦ hx_pos k (by omega))
        (riccati_bound_at_zero_cross (by omega) (hR _ (by omega)) (hRr _ (by omega))
          (hpP _ (by omega)) hy' hx (le_of_eq hy'1_0.symm) hy'2_pos
          (hx_pos (k₁ + 1) (by omega)).le (hx_pos (k₁ + 2) (by omega))).1⟩
    · exact ⟨k₁ + 1, by omega, hstep_ge (by omega) hy' hy'1_pos (fun k hk ↦ hx_pos k (by omega))
        (riccati_bound_at_zero_cross hmk₁ (hR _ hmk₁) (hRr _ hmk₁) (hpP _ hmk₁)
          hy' hx hy'0 hy'1_pos (hx_pos k₁ hk₁K).le (hx_pos (k₁ + 1) (by omega))).1⟩
  obtain ⟨M, hMm, hposM⟩ := hy'_pos_on
  exact hy_osc ((isNonoscillatorySol_const_mul_iff hs_ne y).mp ((isNonoscillatorySol_iff _ _).mpr
    ⟨M, hMm, fun k hk ↦ mul_pos (hposM k hk) (hposM (k + 1) (by omega))⟩))

/-- Nonoscillation transfer for individual solutions from a Sturm majorant. -/
theorem isNonoscillatorySol_of_isSturmMajorant {m : ℕ} {r p R P x y : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hx : IsLinearDiffSol m R P x)
    (hx_no : IsNonoscillatorySol m x) (hy : IsLinearDiffSol m r p y)
    (hy_nt : IsNontrivialOn m y) : IsNonoscillatorySol m y := by
  obtain ⟨K, hKm, hsign⟩ := hx_no.eventually_pos_or_neg
  obtain ⟨sx, _, hsx_pos⟩ := exists_sign_mul_pos_on_Ici hsign
  exact isNonoscillatorySol_of_crossing_dom hKm
    (fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1)
    (fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).2.1)
    (fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).2.2.2)
    (hx.const_mul sx) hsx_pos hy hy_nt

/-- Nonoscillation transfer from a Sturm majorant equation `(R, P)` to `(r, p)`. -/
theorem IsNonoscillatoryEq.of_isSturmMajorant {m : ℕ} {r p R P : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hno : IsNonoscillatoryEq m R P) :
    IsNonoscillatoryEq m r p := by
  obtain ⟨x, hx, hxm, _⟩ := exists_isLinearDiffSol_at (p := P) (N := m)
    (fun k hk ↦ ne_of_gt ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1) 1 0
  have hx_no : IsNonoscillatorySol m x := (isNonoscillatoryEq_iff _ _ _).mp hno x hx
    ((isNontrivialOn_iff _ _).mpr ⟨m, le_rfl, by simp [hxm]⟩)
  rw [isNonoscillatoryEq_iff]
  exact fun y hy hy_nt ↦ isNonoscillatorySol_of_isSturmMajorant hmaj hx hx_no hy hy_nt

/-- Sturm separation equivalence: `(r, p)` is nonoscillatory iff it has a nonoscillatory
solution. -/
theorem isNonoscillatoryEq_iff_exists_isNonoscillatorySol {m : ℕ} {r p : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) :
    IsNonoscillatoryEq m r p ↔ ∃ y : ℕ → ℝ, IsLinearDiffSol m r p y ∧ IsNonoscillatorySol m y := by
  constructor
  · intro hno
    obtain ⟨y, hy, hym, _⟩ := exists_isLinearDiffSol_at (p := p) (N := m)
      (fun k hk ↦ ne_of_gt (hr k hk)) 1 0
    exact ⟨y, hy, (isNonoscillatoryEq_iff _ _ _).mp hno y hy
      ((isNontrivialOn_iff _ _).mpr ⟨m, le_rfl, by simp [hym]⟩)⟩
  · rintro ⟨x, hx, hx_no⟩; rw [isNonoscillatoryEq_iff]; intro y hy hy_nt
    obtain ⟨K, hKm, hsign⟩ := hx_no.eventually_pos_or_neg
    obtain ⟨sx, _, hsx_pos⟩ := exists_sign_mul_pos_on_Ici hsign
    exact isNonoscillatorySol_of_crossing_dom hKm hr (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (hx.const_mul sx) hsx_pos hy hy_nt

/-! ### Existence and characterizations of recessive solutions -/

/-- Existence of a recessive solution for any nonoscillatory linear difference equation `(r, p)`
with `0 < r k` on `[m, ∞)`. -/
theorem exists_isRecessiveSol_of_isNonoscillatoryEq {m : ℕ} {r p : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hno : IsNonoscillatoryEq m r p) :
    ∃ u : ℕ → ℝ, IsRecessiveSol m r p u := by
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ ne_of_gt (hr k hk)
  obtain ⟨z₀, hz₀, hz₀m, _⟩ := exists_isLinearDiffSol_at (p := p) (N := m) hr_ne 1 0
  obtain ⟨K, hKm, hsign⟩ := ((isNonoscillatoryEq_iff _ _ _).mp hno z₀ hz₀
    ((isNontrivialOn_iff _ _).mpr ⟨m, le_rfl, by simp [hz₀m]⟩)).eventually_pos_or_neg
  obtain ⟨sz, _, hsz_pos⟩ := exists_sign_mul_pos_on_Ici hsign
  let z₁ : ℕ → ℝ := fun k ↦ sz * z₀ k; have hz₁ := hz₀.const_mul sz
  obtain ⟨z₂, hz₂, hz₂K, hz₂K1⟩ := exists_isLinearDiffSol_at (p := p) (N := K) hr_ne 0 1
  set W₀ : ℝ := casoratian r z₁ z₂ K
  have hW₀_pos : 0 < W₀ := by
    dsimp only [W₀]; rw [casoratian_eq, hz₂K, hz₂K1]
    linarith [mul_pos (hr K hKm) (hsz_pos K le_rfl)]
  have hz₂_nonneg : ∀ k ≥ K, 0 ≤ z₂ k := fun k hkK ↦ by
    rcases eq_or_lt_of_le hkK with rfl | hk_lt
    · exact hz₂K.symm.le
    · have hid := sum_inv_mul_eq_div_sub hz₁ hz₂ hKm hkK.le fun j hj ↦ by
        have hKj := (Finset.mem_Ico.mp hj).1
        exact ⟨(hsz_pos j hKj).ne', (hsz_pos (j + 1) (by omega)).ne', hr_ne j (hKm.trans hKj)⟩
      rw [hz₂K, zero_div, sub_zero, ← casoratian_eq_of_isLinearDiffSol hz₁ hz₂ K hKm] at hid
      exact ((div_pos_iff_of_pos_right (hsz_pos k hkK)).mp
        (by rw [hid]; exact mul_pos hW₀_pos (sum_inv_Ico_pos hKm hk_lt hr hsz_pos))).le
  let yPos : ℕ → ℝ := fun k ↦ z₁ k + z₂ k; have hyPos := hz₁.add hz₂
  have hyPos_pos : ∀ k ≥ K, 0 < yPos k := fun k hk ↦ by
    dsimp only [yPos]; linarith [hsz_pos k hk, hz₂_nonneg k hk]
  have hcas_yPos_z₁ : casoratian r yPos z₁ m = -W₀ := by
    rw [show casoratian r yPos z₁ m = casoratian r z₂ z₁ m by simp only [casoratian_eq, yPos]; ring,
      casoratian_swap, ← casoratian_eq_of_isLinearDiffSol hz₁ hz₂ K hKm]
  let f : ℕ → ℝ := fun i ↦ (r (K + i) * yPos (K + i) * yPos (K + i + 1))⁻¹
  have hf_sum : Summable f := by
    refine summable_of_sum_range_le (c := W₀⁻¹) (fun i ↦ ?_) (fun n ↦ ?_)
    · dsimp only [f]
      have h1 := hr (K + i) (by omega); have h2 := hyPos_pos (K + i) (Nat.le_add_right K i)
      have h3 := hyPos_pos (K + i + 1) (by omega); positivity
    · have hsum_eq : ∑ i ∈ Finset.range n, f i =
          ∑ j ∈ Finset.Ico K (K + n), (r j * yPos j * yPos (j + 1))⁻¹ := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hid := sum_inv_mul_eq_div_sub hyPos hz₁ hKm (Nat.le_add_right K n) fun j hj ↦ by
        have hKj := (Finset.mem_Ico.mp hj).1
        exact ⟨(hyPos_pos j hKj).ne', (hyPos_pos (j + 1) (by omega)).ne', hr_ne j (hKm.trans hKj)⟩
      have hyPosK : sz * z₀ K + z₂ K = sz * z₀ K := by simp [hz₂K]
      rw [hcas_yPos_z₁, hyPosK, div_self (hsz_pos K le_rfl).ne'] at hid
      have hpos_div := div_pos (hsz_pos (K + n) (Nat.le_add_right K n))
        (hyPos_pos (K + n) (Nat.le_add_right K n))
      have hmul : W₀ * ∑ j ∈ Finset.Ico K (K + n),
          (r j * (sz * z₀ j + z₂ j) * (sz * z₀ (j + 1) + z₂ (j + 1)))⁻¹ ≤ 1 := by
        dsimp only [yPos] at hpos_div; linarith
      rw [hsum_eq, ← mul_one (W₀⁻¹), le_inv_mul_iff₀ hW₀_pos]; exact hmul
  have hsum_shift : ∀ k ≥ K, Summable (fun i ↦ (r (k + i) * yPos (k + i) * yPos (k + i + 1))⁻¹) :=
    fun k hk ↦ ((summable_nat_add_iff (k - K)).mpr hf_sum).congr fun i ↦ by
      dsimp only [f]; congr 1; rw [show K + (i + (k - K)) = k + i by omega]
  let S : ℕ → ℝ := fun k ↦ ∑' i : ℕ, (r (k + i) * yPos (k + i) * yPos (k + i + 1))⁻¹
  have hS_pos : ∀ k ≥ K, 0 < S k := fun k hk ↦ by
    have h0 : 0 < (r (k + 0) * yPos (k + 0) * yPos (k + 0 + 1))⁻¹ := by
      have h1 := hr (k + 0) (by omega); have h2 := hyPos_pos (k + 0) (by omega)
      have h3 := hyPos_pos (k + 0 + 1) (by omega); positivity
    refine h0.trans_le ((hsum_shift k hk).le_tsum 0 fun i _ ↦ ?_)
    have h1 := hr (k + i) (by omega); have h2 := hyPos_pos (k + i) (by omega)
    have h3 := hyPos_pos (k + i + 1) (by omega); positivity
  have hS_peel : ∀ k ≥ K, S k = (r k * yPos k * yPos (k + 1))⁻¹ + S (k + 1) := fun k hk ↦ by
    dsimp only [S]; rw [(hsum_shift k hk).tsum_eq_zero_add, Nat.add_zero]
    congr 1; exact tsum_congr fun i ↦ by rw [show k + (i + 1) = k + 1 + i by omega]
  let u₀ : ℕ → ℝ := fun k ↦ yPos k * S k
  have hu₀_sol : IsLinearDiffSol K r p u₀ := by
    rw [isLinearDiffSol_iff]; intro k hk
    have hdiff : ∀ j ≥ K,
        r j * fwdDiff u₀ j = r j * fwdDiff yPos j * S (j + 1) - (yPos (j + 1))⁻¹ := fun j hj ↦ by
      dsimp only [u₀]; rw [fwdDiff_apply, fwdDiff_apply, hS_peel j hj]
      field_simp [hr_ne j (hKm.trans hj), (hyPos_pos j hj).ne', (hyPos_pos (j + 1) (by omega)).ne']
      ring
    have eqy := (isLinearDiffSol_iff _ _ _ _).mp hyPos k (hKm.trans hk)
    rw [fwdDiff_apply, hdiff (k + 1) (by omega), hdiff k hk]
    have hid1 : (r (k + 1) * fwdDiff yPos (k + 1) * S (k + 1 + 1) - (yPos (k + 1 + 1))⁻¹) -
        (r k * fwdDiff yPos k * S (k + 1) - (yPos (k + 1))⁻¹) =
        (r (k + 1) * fwdDiff yPos (k + 1) - r k * fwdDiff yPos k) * S (k + 1) := by
      rw [show k + 1 + 1 = k + 2 from rfl]
      have hS2 : S (k + 2) = S (k + 1) - (r (k + 1) * yPos (k + 1) * yPos (k + 2))⁻¹ := by
        linarith [hS_peel (k + 1) (by omega)]
      rw [hS2, fwdDiff_apply]; field_simp [hr_ne (k + 1) (by omega),
        (hyPos_pos (k + 1) (by omega)).ne', (hyPos_pos (k + 2) (by omega)).ne']; ring
    rw [hid1]; simp only [fwdDiff_apply] at eqy ⊢; dsimp only [u₀]
    rw [show r (k + 1) * (yPos (k + 1 + 1) - yPos (k + 1)) - r k * (yPos (k + 1) - yPos k) =
      -p k * yPos (k + 1) by linarith]; ring
  obtain ⟨u, hu, huK, huK1⟩ := exists_isLinearDiffSol_at (p := p) (N := K) hr_ne (u₀ K) (u₀ (K + 1))
  have hu_eq : ∀ k ≥ K, u k = u₀ k := eq_on_Ici_of_isLinearDiffSol_eq_at le_rfl
    (fun k hk ↦ hr_ne k (hKm.trans hk)) (hu.mono hKm) hu₀_sol huK huK1
  have hcas_uyPos : casoratian r u yPos m = 1 := by
    rw [← casoratian_eq_of_isLinearDiffSol hu hyPos K hKm, casoratian_eq, hu_eq K le_rfl,
      hu_eq (K + 1) (by omega)]
    dsimp only [u₀]; rw [hS_peel K le_rfl]
    field_simp [hr_ne K hKm, (hyPos_pos K le_rfl).ne', (hyPos_pos (K + 1) (by omega)).ne']; ring
  have hu_div_yPos : Tendsto (fun k ↦ u k / yPos k) atTop (𝓝 0) := by
    have hS_zero : Tendsto S atTop (𝓝 0) := by
      refine ((tendsto_sum_nat_add f).comp (tendsto_sub_atTop_nat K)).congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hkK
      exact tsum_congr fun i ↦ by dsimp only [f]; rw [show K + (i + (k - K)) = k + i by omega]
    refine hS_zero.congr' ?_; filter_upwards [eventually_ge_atTop K] with k hkK
    rw [hu_eq k hkK]; dsimp only [u₀]; rw [mul_div_cancel_left₀ _ (hyPos_pos k hkK).ne']
  refine ⟨u, (isRecessiveSol_iff _ _ _ _).mpr
    ⟨hu, (isNontrivialOn_iff _ _).mpr ⟨K, hKm, ?_⟩, fun y hy hind ↦ ?_⟩⟩
  · rw [hu_eq K le_rfl]; exact (mul_pos (hyPos_pos K le_rfl) (hS_pos K le_rfl)).ne'
  · obtain ⟨c₁, c₂, hcomb⟩ := exists_linear_comb_of_casoratian_ne_zero hr_ne hu hyPos hy
      (by rw [hcas_uyPos]; exact one_ne_zero)
    have hc₂_ne : c₂ ≠ 0 := fun hc₂0 ↦ by
      rw [isLinIndepOn_iff] at hind
      exact one_ne_zero (hind (-c₁) 1 fun k hk ↦ by
        have hck := hcomb k hk; rw [hc₂0, zero_mul, add_zero] at hck; linarith).2
    have ht_den : Tendsto (fun k ↦ c₁ * (u k / yPos k) + c₂) atTop (𝓝 c₂) := by
      simpa using (tendsto_const_nhds.mul hu_div_yPos).add tendsto_const_nhds
    have ht_quot : Tendsto (fun k ↦ (u k / yPos k) / (c₁ * (u k / yPos k) + c₂)) atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hu_div_yPos.div ht_den hc₂_ne
    refine ht_quot.congr' ?_; filter_upwards [eventually_ge_atTop K] with k hkK
    have hyk_ne : sz * z₀ k + z₂ k ≠ 0 := (hyPos_pos k hkK).ne'
    rw [hcomb k (hKm.trans hkK)]; dsimp only [yPos, z₁]; field_simp [hyk_ne]

/-- Characterization `(i)` of recessive solutions via divergence of partial sums
`∑_{j=m}^{n-1} (r_j u_j u_{j+1})⁻¹ → +∞`. -/
theorem isRecessiveSol_iff_tendsto_sum_inv_atTop {m : ℕ} {r p u : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hno : IsNonoscillatoryEq m r p) (hu : IsLinearDiffSol m r p u) :
    IsRecessiveSol m r p u ↔
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico m n, (r j * u j * u (j + 1))⁻¹) atTop atTop := by
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ ne_of_gt (hr k hk)
  constructor
  · intro hrec
    obtain ⟨y, hy, hind⟩ : ∃ y : ℕ → ℝ, IsLinearDiffSol m r p y ∧ IsLinIndepOn m u y := by
      rcases (isNontrivialOn_iff _ _).mp ((isRecessiveSol_iff _ _ _ _).mp hrec).2.1 with
        ⟨k₀, hk₀m, hu_k₀⟩
      by_cases hum : u m = 0
      · have hum1 : u (m + 1) ≠ 0 := fun h1 ↦
          hu_k₀ (eq_zero_on_Ici_of_isLinearDiffSol_eq_zero_at le_rfl hr_ne hu hum h1 k₀ hk₀m)
        obtain ⟨y, hy, hym, hym1⟩ := exists_isLinearDiffSol_at (p := p) (N := m) hr_ne 1 0
        refine ⟨y, hy, (isLinIndepOn_iff_casoratian_ne_zero hr_ne hu hy).mpr ?_⟩
        rw [casoratian_eq, hum, hym, hym1]; simp [hr_ne m le_rfl, hum1]
      · obtain ⟨y, hy, hym, hym1⟩ := exists_isLinearDiffSol_at (p := p) (N := m) hr_ne 0 1
        refine ⟨y, hy, (isLinIndepOn_iff_casoratian_ne_zero hr_ne hu hy).mpr ?_⟩
        rw [casoratian_eq, hym, hym1]; simp [hr_ne m le_rfl, hum]
    obtain ⟨K, hKm, su, sy, hsu_sq, _, hsu_pos, hsy_pos, hu', hy', hind', hW_pos⟩ :=
      exists_pos_recessive_indep_pair hr hno hrec hy hind
    let u' : ℕ → ℝ := fun k ↦ su * u k; let y' : ℕ → ℝ := fun k ↦ sy * y k
    have hto0_pos : Tendsto (fun k ↦ u' k / y' k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((isRecessiveSol_iff _ _ _ _).mp hu').2.2 y' hy' hind', by
        filter_upwards [eventually_ge_atTop K] with k hk
        exact div_pos (hsu_pos k hk) (hsy_pos k hk)⟩
    have hdiv_top : Tendsto (fun k ↦ y' k / u' k) atTop atTop :=
      hto0_pos.inv_tendsto_nhdsGT_zero.congr fun k ↦ by simp only [Pi.inv_apply, inv_div]
    have htail_top :
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico K n, (r j * u' j * u' (j + 1))⁻¹) atTop atTop := by
      refine ((hdiv_top.atTop_add (tendsto_const_nhds (x := -(y' K / u' K)))).atTop_div_const
        hW_pos).congr' ?_
      filter_upwards [eventually_ge_atTop K] with n hn
      have hid := sum_inv_mul_eq_div_sub ((isRecessiveSol_iff _ _ _ _).mp hu').1 hy' hKm hn
        fun j hj ↦ by
          have hKj := (Finset.mem_Ico.mp hj).1
          exact ⟨(hsu_pos j hKj).ne', (hsu_pos (j + 1) (by omega)).ne', hr_ne j (hKm.trans hKj)⟩
      rw [show y' n / u' n + -(y' K / u' K) = y' n / u' n - y' K / u' K by ring, hid,
        mul_div_cancel_left₀ _ hW_pos.ne']
    have hsu_sq1 : su * su = 1 := by rcases hsu_sq with rfl | rfl <;> norm_num
    refine (tendsto_const_nhds (x := ∑ j ∈ Finset.Ico m K, (r j * u j * u (j + 1))⁻¹).add_atTop
      htail_top).congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    rw [← Finset.sum_Ico_consecutive _ hKm hn]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u']
    rw [show r j * (su * u j) * (su * u (j + 1)) = (su * su) * (r j * u j * u (j + 1)) by ring,
      hsu_sq1, one_mul]
  · intro htop
    have hu_nt : IsNontrivialOn m u := by
      by_contra htriv; rw [isNontrivialOn_iff] at htriv; push Not at htriv
      have h0 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico m n, (r j * u j * u (j + 1))⁻¹)
          atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ (Finset.sum_eq_zero fun j hj ↦ by
        rw [htriv j (Finset.mem_Ico.mp hj).1, mul_zero, zero_mul, inv_zero]).symm
      obtain ⟨n, hn1, hn2⟩ :=
        ((htop.eventually_gt_atTop 1).and (h0.eventually (gt_mem_nhds one_pos))).exists; linarith
    obtain ⟨u₀, hu₀⟩ := exists_isRecessiveSol_of_isNonoscillatoryEq hr hno
    rcases (isRecessiveSol_iff _ _ _ _).mp hu₀ with ⟨hu₀_sol, hu₀_nt, hu₀_lim⟩
    by_contra hnot_rec
    have hind : IsLinIndepOn m u₀ u := by
      by_contra hdep; rw [isLinIndepOn_iff] at hdep; push Not at hdep
      rcases hdep with ⟨a, b, hcomb, hne⟩
      have hb_ne : b ≠ 0 := fun hb0 ↦ by
        have ha_ne : a ≠ 0 := fun ha0 ↦ hne ha0 hb0
        rcases (isNontrivialOn_iff _ _).mp hu₀_nt with ⟨k, hk, huk⟩
        have h0 := hcomb k hk; rw [hb0, zero_mul, add_zero] at h0
        exact huk ((mul_eq_zero.mp h0).resolve_left ha_ne)
      have ha_ne : a ≠ 0 := fun ha0 ↦ by
        rcases (isNontrivialOn_iff _ _).mp hu_nt with ⟨k, hk, huk⟩
        have h0 := hcomb k hk; rw [ha0, zero_mul, zero_add] at h0
        exact huk ((mul_eq_zero.mp h0).resolve_left hb_ne)
      exact hnot_rec (isRecessiveSol_congr_on_Ici
        (hu₀.const_mul (div_ne_zero (neg_ne_zero.mpr ha_ne) hb_ne)) hu fun k hk ↦ by
          have h0 := hcomb k hk; field_simp [hb_ne]; linarith)
    have hcas_ne : casoratian r u u₀ m ≠ 0 := by
      rw [← isLinIndepOn_iff_casoratian_ne_zero hr_ne hu hu₀_sol, isLinIndepOn_iff]
      intro a b hcomb
      have hab := ((isLinIndepOn_iff _ _ _).mp hind) b a fun k hk ↦ by linarith [hcomb k hk]
      exact ⟨hab.2, hab.1⟩
    obtain ⟨K, hKm, hsign⟩ :=
      ((isNonoscillatoryEq_iff _ _ _).mp hno u hu hu_nt).eventually_pos_or_neg
    have hu_ne : ∀ k ≥ K, u k ≠ 0 :=
      hsign.elim (fun h k hk ↦ (h k hk).ne') (fun h k hk ↦ (h k hk).ne)
    have hlim_sumK : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico K n, (r j * u j * u (j + 1))⁻¹)
        atTop (𝓝 ((-u₀ K / u K) / casoratian r u u₀ m)) := by
      have hdiv : Tendsto (fun n ↦ (u₀ n / u n - u₀ K / u K) / casoratian r u u₀ m)
          atTop (𝓝 ((-u₀ K / u K) / casoratian r u u₀ m)) := by
        simpa only [zero_sub, neg_div] using ((hu₀_lim u hu hind).sub
          (tendsto_const_nhds (x := u₀ K / u K))).div_const (casoratian r u u₀ m)
      refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop K] with n hn
      have hid := sum_inv_mul_eq_div_sub hu hu₀_sol hKm hn fun j hj ↦ by
        have hKj := (Finset.mem_Ico.mp hj).1
        exact ⟨hu_ne j hKj, hu_ne (j + 1) (by omega), hr_ne j (hKm.trans hKj)⟩
      rw [hid, mul_div_cancel_left₀ _ hcas_ne]
    set L := (∑ j ∈ Finset.Ico m K, (r j * u j * u (j + 1))⁻¹) +
      (-u₀ K / u K) / casoratian r u u₀ m
    have hlim_sumM : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (r j * u j * u (j + 1))⁻¹)
        atTop (𝓝 L) := by
      refine (tendsto_const_nhds.add hlim_sumK).congr' ?_
      filter_upwards [eventually_ge_atTop K] with n hn
      exact Finset.sum_Ico_consecutive (fun j ↦ (r j * u j * u (j + 1))⁻¹) hKm hn
    obtain ⟨n, hn1, hn2⟩ := ((hlim_sumM.eventually (gt_mem_nhds (by linarith : L < L + 1))).and
      (htop.eventually_gt_atTop (L + 1))).exists; linarith

/-- Characterization `(i)` of recessive solutions in series divergence form. -/
theorem isRecessiveSol_iff_not_summable_inv {m : ℕ} {r p u : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hno : IsNonoscillatoryEq m r p) (hu : IsLinearDiffSol m r p u) :
    IsRecessiveSol m r p u ↔
      ¬ Summable (fun j : ℕ ↦ (r (j + m) * u (j + m) * u (j + m + 1))⁻¹) := by
  let f : ℕ → ℝ := fun j ↦ (r (j + m) * u (j + m) * u (j + m + 1))⁻¹
  rw [isRecessiveSol_iff_tendsto_sum_inv_atTop hr hno hu]
  by_cases hu_triv : ∀ k ≥ m, u k = 0
  · have hf0 : f = 0 := funext fun j ↦ by
      dsimp only [f]; rw [hu_triv (j + m) (Nat.le_add_left m j), mul_zero, zero_mul, inv_zero]; rfl
    constructor
    · intro htop
      have h0 : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico m n, (r j * u j * u (j + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ (Finset.sum_eq_zero fun j hj ↦ by
          rw [hu_triv j (Finset.mem_Ico.mp hj).1, mul_zero, zero_mul, inv_zero]).symm
      obtain ⟨n, hn1, hn2⟩ :=
        ((htop.eventually_gt_atTop 1).and (h0.eventually (gt_mem_nhds one_pos))).exists; linarith
    · intro hns; exfalso; apply hns; change Summable f; rw [hf0]; exact summable_zero
  · push Not at hu_triv
    obtain ⟨K, hKm, hno_u'⟩ := (isNonoscillatorySol_iff _ _).mp
      ((isNonoscillatoryEq_iff _ _ _).mp hno u hu ((isNontrivialOn_iff _ _).mpr hu_triv))
    let d₀ : ℕ := K - m; let g : ℕ → ℝ := fun i ↦ f (i + d₀)
    have hg_nn : ∀ i : ℕ, 0 ≤ g i := fun i ↦ by
      dsimp only [g, f]
      have hprod : 0 < r (i + d₀ + m) * u (i + d₀ + m) * u (i + d₀ + m + 1) := by
        rw [mul_assoc]; exact mul_pos (hr (i + d₀ + m) (by omega)) (hno_u' (i + d₀ + m) (by omega))
      exact inv_nonneg.mpr hprod.le
    have hsum_iff : Summable f ↔ Summable g := (summable_nat_add_iff d₀).symm
    have htail_eq : ∀ N : ℕ, ∑ j ∈ Finset.Ico m (K + N), (r j * u j * u (j + 1))⁻¹ =
        (∑ j ∈ Finset.Ico m K, (r j * u j * u (j + 1))⁻¹) + ∑ i ∈ Finset.range N, g i := fun N ↦ by
      rw [← Finset.sum_Ico_consecutive (fun j ↦ (r j * u j * u (j + 1))⁻¹) hKm
        (Nat.le_add_right K N)]
      congr 1; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g, f]; rw [show i + d₀ + m = K + i by omega]
    constructor
    · intro htop hsum
      set L := (∑ j ∈ Finset.Ico m K, (r j * u j * u (j + 1))⁻¹) + ∑' i, g i
      have ht_lhs : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico m (K + N), (r j * u j * u (j + 1))⁻¹)
          atTop (𝓝 L) := (tendsto_const_nhds.add (hsum_iff.mp hsum).hasSum.tendsto_sum_nat).congr
        fun N ↦ (htail_eq N).symm
      obtain ⟨N, hN1, hN2⟩ :=
        (((htop.comp (tendsto_add_atTop_nat K)).eventually_gt_atTop (L + 1)).and
          (ht_lhs.eventually (gt_mem_nhds (by linarith : L < L + 1)))).exists
      dsimp only [Function.comp_def] at hN1; rw [Nat.add_comm N K] at hN1; linarith
    · intro hns
      have hgt : ∀ C : ℝ, ∃ N : ℕ, C < ∑ i ∈ Finset.range N, g i := fun C ↦ by
        by_contra hle; push Not at hle
        exact hns (hsum_iff.mpr (summable_of_sum_range_le hg_nn hle))
      have hg_top : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, g i) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro C; obtain ⟨N, hN⟩ := hgt C
        exact ⟨N, fun n hn ↦ hN.le.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hn) fun i _ _ ↦ hg_nn i)⟩
      refine ((tendsto_const_nhds (x := ∑ j ∈ Finset.Ico m K, (r j * u j * u (j + 1))⁻¹).add_atTop
        hg_top).comp (tendsto_sub_atTop_nat K)).congr' ?_
      filter_upwards [eventually_ge_atTop K] with n hn
      dsimp only [Function.comp_def]; rw [← htail_eq (n - K), show K + (n - K) = n by omega]

/-- Characterization `(ii)` of recessive solutions: `Δ u_k / u_k < Δ y_k / y_k` eventually for
every linearly independent solution `y`. -/
theorem IsRecessiveSol.eventually_fwdDiff_div_lt {m : ℕ} {r p u y : ℕ → ℝ}
    (hr : ∀ k ≥ m, 0 < r k) (hno : IsNonoscillatoryEq m r p)
    (hu : IsRecessiveSol m r p u) (hy : IsLinearDiffSol m r p y) (hind : IsLinIndepOn m u y) :
    ∀ᶠ k in atTop, fwdDiff u k / u k < fwdDiff y k / y k := by
  obtain ⟨K, hKm, su, sy, hsu_sq, hsy_sq, hsu_pos, hsy_pos, hu', hy', _, hW_pos⟩ :=
    exists_pos_recessive_indep_pair hr hno hu hy hind
  have hsu_ne : su ≠ 0 := by rcases hsu_sq with rfl | rfl <;> norm_num
  have hsy_ne : sy ≠ 0 := by rcases hsy_sq with rfl | rfl <;> norm_num
  let u' : ℕ → ℝ := fun k ↦ su * u k; let y' : ℕ → ℝ := fun k ↦ sy * y k
  have hu'_sol := ((isRecessiveSol_iff _ _ _ _).mp hu').1
  filter_upwards [eventually_ge_atTop K] with k hkK
  have hcas_k : 0 < casoratian r u' y' k := by
    rw [casoratian_eq_of_isLinearDiffSol hu'_sol hy' k (hKm.trans hkK)]; exact hW_pos
  rw [casoratian_def] at hcas_k
  have hdiff_pos : 0 < u' k * fwdDiff y' k - fwdDiff u' k * y' k := by
    nlinarith [hr k (hKm.trans hkK)]
  have hratio_lt : fwdDiff u' k / u' k < fwdDiff y' k / y' k := by
    rw [div_lt_div_iff₀ (hsu_pos k hkK) (hsy_pos k hkK)]; linarith
  have hu_eq : fwdDiff u' k / u' k = fwdDiff u k / u k := by
    dsimp only [u']; rw [fwdDiff_const_mul]; field_simp [hsu_ne]
  have hy_eq : fwdDiff y' k / y' k = fwdDiff y k / y k := by
    dsimp only [y']; rw [fwdDiff_const_mul]; field_simp [hsy_ne]
  rwa [← hu_eq, ← hy_eq]

/-! ### Proposition 2, Lemma 3, Lemma 4, Theorem 1, and Corollary 1 -/

private lemma mul_fwdDiff_div_le_of_isRecessiveSol_on_Ici {m K : ℕ} {r p R P v x : ℕ → ℝ}
    (hmK : m ≤ K) (hmaj : IsSturmMajorant m r p R P) (hno : IsNonoscillatoryEq m r p)
    (hv : IsRecessiveSol m r p v) (hv_pos : ∀ k ≥ K, 0 < v k)
    (hx : IsLinearDiffSol m R P x) (hx_pos : ∀ k ≥ K, 0 < x k) :
    r K * fwdDiff v K / v K ≤ R K * fwdDiff x K / x K := by
  by_contra hgt; push Not at hgt
  have hr_pos : ∀ k ≥ m, 0 < r k := fun k hk ↦ hmaj.pos_r hk
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ ne_of_gt (hr_pos k hk)
  set w₀ : ℝ := R K * fwdDiff x K / x K
  obtain ⟨y, hy, hyK, hyK1⟩ :=
    exists_isLinearDiffSol_at (p := p) (N := K) hr_ne 1 (1 + w₀ / r K)
  have hyK_pos : 0 < y K := by simp [hyK]
  have hrK_pos := hr_pos K hmK
  have hy_ratio : r K * fwdDiff y K / y K = w₀ := by
    rw [fwdDiff_apply, hyK, hyK1]; field_simp [hrK_pos.ne']; ring
  have hy_pos_all : ∀ k ≥ K, 0 < y k := fun k hk ↦
    (pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant_at hmK hmaj hx hx_pos hy hyK_pos
      hy_ratio.symm.le k hk).1
  have hdiv_lt : fwdDiff y K / y K < fwdDiff v K / v K := lt_of_mul_lt_mul_left (by
    calc r K * (fwdDiff y K / y K) = r K * fwdDiff y K / y K := by ring
      _ = w₀ := hy_ratio
      _ < r K * fwdDiff v K / v K := hgt
      _ = r K * (fwdDiff v K / v K) := by ring) hrK_pos.le
  have hv_sol := ((isRecessiveSol_iff _ _ _ _).mp hv).1
  have hy_lt_all := pos_and_fwdDiff_div_gt_of_isLinearDiffSol_at hmK hr_pos hy hy_pos_all
    hv_sol (hv_pos K le_rfl) hdiv_lt
  have hind := isLinIndepOn_of_fwdDiff_div_ne hmK hr_pos hv_sol hy (hv_pos K le_rfl).ne'
    hyK_pos.ne' hdiv_lt.ne'
  obtain ⟨k, hk1, hk2⟩ :=
    ((eventually_ge_atTop K).and (hv.eventually_fwdDiff_div_lt hr_pos hno hy hind)).exists
  exact lt_asymm hk2 (hy_lt_all k hk1).2

/-- Generalized-zero transfer from a recessive minorant solution `v` with a last generalized zero
at `N` to arbitrary solutions of the Sturm majorant `(R, P)`. -/
theorem exists_hasGenZeroAt_ge_of_isRecessiveSol {m N : ℕ} {r p R P v x : ℕ → ℝ}
    (hmN : m ≤ N) (hmaj : IsSturmMajorant m r p R P)
    (hv : IsRecessiveSol m r p v) (hvN : HasGenZeroAt m v N)
    (hv_no : ∀ k > N, ¬ HasGenZeroAt m v k) (hx : IsLinearDiffSol m R P x) :
    ∃ k ≥ N, HasGenZeroAt m x k := by
  by_contra hno_x; push Not at hno_x
  obtain ⟨sx, hsx_sq, hsx_pos⟩ :=
    exists_sign_mul_pos_on_Ici (all_pos_or_neg_of_no_hasGenZeroAt hmN hno_x)
  have hsx_ne : sx ≠ 0 := by rcases hsx_sq with rfl | rfl <;> norm_num
  let x' : ℕ → ℝ := fun k ↦ sx * x k; have hx' := hx.const_mul sx
  have hno_RP : IsNonoscillatoryEq m R P :=
    (isNonoscillatoryEq_iff_exists_isNonoscillatorySol
      fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1).mpr ⟨x', hx',
      (isNonoscillatorySol_iff _ _).mpr ⟨N, hmN, fun k hk ↦
        mul_pos (hsx_pos k hk) (hsx_pos (k + 1) (by omega))⟩⟩
  have hno_rp := hno_RP.of_isSturmMajorant hmaj
  obtain ⟨sv, hsv_sq, hsv_pos⟩ := exists_sign_mul_pos_on_Ici
    (all_pos_or_neg_of_no_hasGenZeroAt (by omega : m ≤ N + 1) fun k hk ↦ hv_no k (by omega))
  have hsv_ne : sv ≠ 0 := by rcases hsv_sq with rfl | rfl <;> norm_num
  let v' : ℕ → ℝ := fun k ↦ sv * v k; have hv' := hv.const_mul hsv_ne
  have hv'_sol := ((isRecessiveSol_iff _ _ _ _).mp hv').1
  have hv'N : HasGenZeroAt m v' N := (hasGenZeroAt_const_mul_iff hsv_ne v).mpr hvN
  have hv'_no_N1 : ¬ HasGenZeroAt m v' (N + 1) :=
    fun h ↦ hv_no (N + 1) (Nat.lt_succ_self N) ((hasGenZeroAt_const_mul_iff hsv_ne v).mp h)
  rw [hasGenZeroAt_iff] at hv'N; rcases hv'N with ⟨_, hv'0 | ⟨hmN_lt, hv'_mul⟩⟩
  · obtain ⟨hRN, hRrN, _, hpPN⟩ := (isSturmMajorant_iff _ _ _ _ _).mp hmaj N hmN
    have hric := riccati_bound_at_zero_cross hmN hRN hRrN hpPN hv'_sol hx'
      (le_of_eq hv'0) (hsv_pos (N + 1) le_rfl) (hsx_pos N le_rfl).le (hsx_pos (N + 1) (by omega))
    have hle := mul_fwdDiff_div_le_of_isRecessiveSol_on_Ici (K := N + 1) (by omega) hmaj hno_rp
      hv' hsv_pos hx' (fun k hk ↦ hsx_pos k (by omega))
    linarith [hric.2 (Or.inr (hsx_pos N le_rfl))]
  · have hv'N_pos : 0 < v' N := by
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hv'_mul.ne) with hneg | hpos
      · exfalso; apply hv'_no_N1; rw [hasGenZeroAt_iff]
        refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩; rw [Nat.add_sub_cancel]
        exact mul_neg_of_neg_of_pos hneg (hsv_pos (N + 1) le_rfl)
      · exact hpos
    have hv'pred_neg : v' (N - 1) < 0 := by nlinarith
    have hx'pred_nonneg : 0 ≤ x' (N - 1) := by
      by_contra hneg; push Not at hneg
      have hgz : HasGenZeroAt m x' N := (hasGenZeroAt_iff _ _ _).mpr
        ⟨hmN, Or.inr ⟨hmN_lt, mul_neg_of_neg_of_pos hneg (hsx_pos N le_rfl)⟩⟩
      exact hno_x N le_rfl ((hasGenZeroAt_const_mul_iff hsx_ne x).mp hgz)
    have hm_pred : m ≤ N - 1 := Nat.le_sub_one_of_lt hmN_lt
    have hpred_succ : N - 1 + 1 = N := by omega
    obtain ⟨hR_pred, hRr_pred, _, hpP_pred⟩ :=
      (isSturmMajorant_iff _ _ _ _ _).mp hmaj (N - 1) hm_pred
    have hric := riccati_bound_at_zero_cross hm_pred hR_pred hRr_pred hpP_pred hv'_sol hx'
      hv'pred_neg.le (by rw [hpred_succ]; exact hv'N_pos)
      hx'pred_nonneg (by rw [hpred_succ]; exact hsx_pos N le_rfl)
    rw [hpred_succ] at hric
    have hle := mul_fwdDiff_div_le_of_isRecessiveSol_on_Ici (K := N) hmN hmaj hno_rp hv'
      (fun k hk ↦ (eq_or_lt_of_le hk).elim (fun e ↦ e ▸ hv'N_pos) (hsv_pos k)) hx' hsx_pos
    linarith [hric.2 (Or.inl hv'pred_neg)]

/-- Generalized Riccati dominance: if `u` is a positive recessive solution of `(r, p)` and `x` is
any positive solution of `(R, P)`, then `r_k Δ u_k / u_k ≤ R_k Δ x_k / x_k` on `[m, ∞)`. -/
theorem mul_fwdDiff_div_le_of_isLinearDiffSol_pos {m : ℕ} {r p R P u x : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hu : IsRecessiveSol m r p u)
    (hx : IsLinearDiffSol m R P x)
    (hu_pos : ∀ k ≥ m, 0 < u k) (hx_pos : ∀ k ≥ m, 0 < x k) :
    ∀ k ≥ m, r k * fwdDiff u k / u k ≤ R k * fwdDiff x k / x k := by
  have hno_RP : IsNonoscillatoryEq m R P :=
    (isNonoscillatoryEq_iff_exists_isNonoscillatorySol
      fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1).mpr ⟨x, hx,
      (isNonoscillatorySol_iff _ _).mpr ⟨m, le_rfl, fun k hk ↦
        mul_pos (hx_pos k hk) (hx_pos (k + 1) (by omega))⟩⟩
  exact fun k hk ↦ mul_fwdDiff_div_le_of_isRecessiveSol_on_Ici hk hmaj
    (hno_RP.of_isSturmMajorant hmaj) hu (fun j hj ↦ hu_pos j (hk.trans hj)) hx
    (fun j hj ↦ hx_pos j (hk.trans hj))

/-- Riccati dominance between positive recessive solutions of `(r, p)` and `(R, P)`. -/
theorem mul_fwdDiff_div_le_of_isRecessiveSol {m : ℕ} {r p R P u v : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hu : IsRecessiveSol m r p u)
    (hv : IsRecessiveSol m R P v)
    (hu_pos : ∀ k ≥ m, 0 < u k) (hv_pos : ∀ k ≥ m, 0 < v k) :
    ∀ k ≥ m, r k * fwdDiff u k / u k ≤ R k * fwdDiff v k / v k :=
  mul_fwdDiff_div_le_of_isLinearDiffSol_pos hmaj hu ((isRecessiveSol_iff _ _ _ _).mp hv).1
    hu_pos hv_pos

/-- Existence of a globally positive recessive solution of `(r, p)` when the Sturm majorant
`(R, P)` has a positive solution on `[m, ∞)`. -/
theorem exists_pos_isRecessiveSol_of_pos_majorant {m : ℕ} {r p R P x : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ m, 0 < x k) :
    ∃ u : ℕ → ℝ, IsRecessiveSol m r p u ∧ ∀ k ≥ m, 0 < u k := by
  have hno_RP : IsNonoscillatoryEq m R P :=
    (isNonoscillatoryEq_iff_exists_isNonoscillatorySol
      fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1).mpr ⟨x, hx,
      (isNonoscillatorySol_iff _ _).mpr ⟨m, le_rfl, fun k hk ↦
        mul_pos (hx_pos k hk) (hx_pos (k + 1) (by omega))⟩⟩
  have hno_rp := hno_RP.of_isSturmMajorant hmaj
  obtain ⟨u₀, hu₀⟩ := exists_isRecessiveSol_of_isNonoscillatoryEq (fun k hk ↦ hmaj.pos_r hk) hno_rp
  rcases (isRecessiveSol_iff _ _ _ _).mp hu₀ with ⟨hu₀_sol, hu₀_nt, _⟩
  obtain ⟨K, hKm, hsign⟩ :=
    ((isNonoscillatoryEq_iff _ _ _).mp hno_rp u₀ hu₀_sol hu₀_nt).eventually_pos_or_neg
  obtain ⟨s, hs, hu_ev_pos⟩ := exists_sign_mul_pos_on_Ici hsign
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let u : ℕ → ℝ := fun k ↦ s * u₀ k; have hu := hu₀.const_mul hs_ne
  refine ⟨u, hu, ?_⟩; by_contra hnot_pos; push Not at hnot_pos
  let S : Finset ℕ := (Finset.Ico m K).filter (fun k ↦ u k ≤ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨k₀, hmk₀, huk₀⟩ := hnot_pos
    have hk₀K : k₀ < K := by
      by_contra hge; exact absurd (hu_ev_pos k₀ (not_lt.mp hge)) (not_lt.mpr huk₀)
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmk₀, hk₀K⟩, huk₀⟩⟩
  let N : ℕ := S.max' hS_ne; have hN_mem := Finset.max'_mem S hS_ne
  have hmN : m ≤ N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hN_mem).1).1
  have huN_le : u N ≤ 0 := (Finset.mem_filter.mp hN_mem).2
  have hu_gtN_pos : ∀ k > N, 0 < u k := fun k hkN ↦ by
    by_cases hkK : K ≤ k
    · exact hu_ev_pos k hkK
    · by_contra hle; exact (Finset.le_max' S k (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hmN.trans hkN.le, not_le.mp hkK⟩, not_lt.mp hle⟩)).not_gt hkN
  have hx_no_gz := (no_hasGenZeroAt_iff_all_pos_or_all_neg m x).mpr (Or.inl hx_pos)
  rcases eq_or_lt_of_le huN_le with huN_0 | huN_neg
  · have hu_no_gtN : ∀ k > N, ¬ HasGenZeroAt m u k := fun k hkN hgz ↦ by
      rw [hasGenZeroAt_iff] at hgz; rcases hgz with ⟨_, hk0 | ⟨_, hmul⟩⟩
      · exact (hu_gtN_pos k hkN).ne' hk0
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkN) with rfl | hk_gt
        · rw [show N.succ - 1 = N by omega, huN_0, zero_mul] at hmul; exact lt_irrefl 0 hmul
        · nlinarith [hu_gtN_pos (k - 1) (by omega), hu_gtN_pos k hkN]
    obtain ⟨k, hkN, hgz⟩ := exists_hasGenZeroAt_ge_of_isRecessiveSol hmN hmaj hu
      ((hasGenZeroAt_iff _ _ _).mpr ⟨hmN, Or.inl huN_0⟩) hu_no_gtN hx
    exact hx_no_gz k (hmN.trans hkN) hgz
  · have huN1_gz : HasGenZeroAt m u (N + 1) := by
      rw [hasGenZeroAt_iff]; refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel]
      exact mul_neg_of_neg_of_pos huN_neg (hu_gtN_pos (N + 1) (Nat.lt_succ_self N))
    have hu_no_gtN1 : ∀ k > N + 1, ¬ HasGenZeroAt m u k := fun k hkN1 hgz ↦ by
      rw [hasGenZeroAt_iff] at hgz; rcases hgz with ⟨_, hk0 | ⟨_, hmul⟩⟩
      · exact (hu_gtN_pos k (by omega)).ne' hk0
      · nlinarith [hu_gtN_pos (k - 1) (by omega), hu_gtN_pos k (by omega)]
    obtain ⟨k, hkN1, hgz⟩ := exists_hasGenZeroAt_ge_of_isRecessiveSol (by omega) hmaj hu
      huN1_gz hu_no_gtN1 hx
    exact hx_no_gz k (by omega) hgz

/-- Main linear comparison theorem: if `x` is a positive solution of `(R, P)` on `[m, ∞)`, then
`(r, p)` has a positive recessive solution `u` satisfying `r_k Δ u_k / u_k ≤ R_k Δ x_k / x_k`,
inheriting strict or weak decreasingness of `x`. -/
theorem exists_pos_isRecessiveSol_le_of_pos_majorant {m : ℕ} {r p R P x : ℕ → ℝ}
    (hmaj : IsSturmMajorant m r p R P) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ m, 0 < x k) :
    ∃ u : ℕ → ℝ, IsRecessiveSol m r p u ∧ (∀ k ≥ m, 0 < u k) ∧
      (∀ k ≥ m, r k * fwdDiff u k / u k ≤ R k * fwdDiff x k / x k) ∧
      ((∀ k ≥ m, fwdDiff x k < 0) → ∀ k ≥ m, fwdDiff u k < 0) ∧
      ((∀ k ≥ m, fwdDiff x k ≤ 0) → ∀ k ≥ m, fwdDiff u k ≤ 0) := by
  obtain ⟨u, hu, hu_pos⟩ := exists_pos_isRecessiveSol_of_pos_majorant hmaj hx hx_pos
  have hR_pos : ∀ k ≥ m, 0 < R k := fun k hk ↦ ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).1
  have hP_nonneg : ∀ k ≥ m, 0 ≤ P k := fun k hk ↦
    ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).2.2.1.trans
      ((isSturmMajorant_iff _ _ _ _ _).mp hmaj k hk).2.2.2
  obtain ⟨v, hv, hv_pos⟩ :=
    exists_pos_isRecessiveSol_of_pos_majorant (IsSturmMajorant.refl hR_pos hP_nonneg) hx hx_pos
  have hv_sol := ((isRecessiveSol_iff _ _ _ _).mp hv).1
  have hv_le_x : ∀ k ≥ m, fwdDiff v k / v k ≤ fwdDiff x k / x k := fun N hmN ↦ by
    by_contra hlt; push Not at hlt
    have hv_gt := pos_and_fwdDiff_div_gt_of_isLinearDiffSol_at hmN hR_pos hx
      (fun k hk ↦ hx_pos k (hmN.trans hk)) hv_sol (hv_pos N hmN) hlt
    have hind := isLinIndepOn_of_fwdDiff_div_ne hmN hR_pos hv_sol hx
      (hv_pos N hmN).ne' (hx_pos N hmN).ne' hlt.ne'
    have hno_RP : IsNonoscillatoryEq m R P := (isNonoscillatoryEq_iff_exists_isNonoscillatorySol
      hR_pos).mpr ⟨x, hx, (isNonoscillatorySol_iff _ _).mpr
        ⟨m, le_rfl, fun k hk ↦ mul_pos (hx_pos k hk) (hx_pos (k + 1) (by omega))⟩⟩
    obtain ⟨k, hk1, hk2⟩ :=
      ((eventually_ge_atTop N).and (hv.eventually_fwdDiff_div_lt hR_pos hno_RP hx hind)).exists
    exact lt_asymm hk2 (hv_gt k hk1).2
  have hu_le_x : ∀ k ≥ m, r k * fwdDiff u k / u k ≤ R k * fwdDiff x k / x k := fun k hk ↦
    (mul_fwdDiff_div_le_of_isRecessiveSol hmaj hu hv hu_pos hv_pos k hk).trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hv_le_x k hk) (hR_pos k hk).le)
  refine ⟨u, hu, hu_pos, hu_le_x, ?_, ?_⟩
  · intro hdec k hk
    have hlhs : r k * fwdDiff u k / u k < 0 := (hu_le_x k hk).trans_lt
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hR_pos k hk) (hdec k hk)) (hx_pos k hk))
    by_contra hle; push Not at hle
    exact absurd (div_nonneg (mul_nonneg (hmaj.pos_r hk).le hle) (hu_pos k hk).le) hlhs.not_ge
  · intro hnoninc k hk
    have hlhs : r k * fwdDiff u k / u k ≤ 0 := (hu_le_x k hk).trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hR_pos k hk).le (hnoninc k hk)) (hx_pos k hk).le)
    by_contra hgt; push Not at hgt
    exact absurd (div_pos (mul_pos (hmaj.pos_r hk) hgt) (hu_pos k hk)) hlhs.not_gt

/-- A positive strictly decreasing solution of `(R, P)` yields a positive strictly decreasing
recessive solution of `(R, P)`. -/
theorem exists_pos_strictAnti_isRecessiveSol {m : ℕ} {R P x : ℕ → ℝ}
    (hR : ∀ k ≥ m, 0 < R k) (hP : ∀ k ≥ m, 0 ≤ P k) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ m, 0 < x k) (hx_dec : ∀ k ≥ m, fwdDiff x k < 0) :
    ∃ u : ℕ → ℝ, IsRecessiveSol m R P u ∧ (∀ k ≥ m, 0 < u k) ∧ ∀ k ≥ m, fwdDiff u k < 0 := by
  obtain ⟨u, hu, hu_pos, _, hdec, _⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant (IsSturmMajorant.refl hR hP) hx hx_pos
  exact ⟨u, hu, hu_pos, hdec hx_dec⟩

/-- A positive nonincreasing solution of `(R, P)` yields a positive nonincreasing recessive
solution of `(R, P)`. -/
theorem exists_pos_antitone_isRecessiveSol {m : ℕ} {R P x : ℕ → ℝ}
    (hR : ∀ k ≥ m, 0 < R k) (hP : ∀ k ≥ m, 0 ≤ P k) (hx : IsLinearDiffSol m R P x)
    (hx_pos : ∀ k ≥ m, 0 < x k) (hx_noninc : ∀ k ≥ m, fwdDiff x k ≤ 0) :
    ∃ u : ℕ → ℝ, IsRecessiveSol m R P u ∧ (∀ k ≥ m, 0 < u k) ∧ ∀ k ≥ m, fwdDiff u k ≤ 0 := by
  obtain ⟨u, hu, hu_pos, _, _, hnoninc⟩ :=
    exists_pos_isRecessiveSol_le_of_pos_majorant (IsSturmMajorant.refl hR hP) hx hx_pos
  exact ⟨u, hu, hu_pos, hnoninc hx_noninc⟩

/-! ### Asymptotics of recessive solutions and Lemma 5 erratum -/

private lemma nonneg_mul_summable_and_abs_le {a b : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : Summable a) (_hC : 0 ≤ C) (hb : ∀ i, |b i| ≤ C) :
    Summable (fun i ↦ a i * b i) ∧ |∑' i, a i * b i| ≤ (∑' i, a i) * C := by
  have hpt : ∀ i, ‖a i * b i‖ ≤ a i * C := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn i)]
    exact mul_le_mul_of_nonneg_left (hb i) (ha_nn i)
  have hbd : ‖∑' i, a i * b i‖ ≤ ∑' i, a i * C :=
    tsum_of_norm_bounded (ha_sum.mul_right C).hasSum hpt
  rw [tsum_mul_right, Real.norm_eq_abs] at hbd
  exact ⟨Summable.of_norm_bounded (ha_sum.mul_right C) hpt, hbd⟩

private lemma lemma5_tail_sol {m : ℕ} {r p : ℕ → ℝ} (hr : IsAdmissibleA m r)
    (hp : ∀ k ≥ m, 0 ≤ p k)
    (hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1))) (d : ℝ) :
    ∃ u : ℕ → ℝ, IsLinearDiffSol m r p u ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) ∧
      Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-d)) := by
  let w : ℕ → ℝ := fun k ↦ p k * tailInvSum r (k + 1)
  obtain ⟨s₀, hs₀⟩ := (((tendsto_sum_nat_add (fun j ↦ w (j + m))).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le).exists
  let N : ℕ := m + s₀; have hmN : m ≤ N := Nat.le_add_right m s₀
  have hwN_sum : Summable (fun j : ℕ ↦ w (N + j)) := ((summable_nat_add_iff s₀).mpr hpsum).congr
    fun j ↦ by dsimp only [w]; rw [show j + s₀ + m = N + j by omega]
  have hw_nn : ∀ k ≥ N, 0 ≤ w k := fun k hk ↦
    mul_nonneg (hp k (hmN.trans hk)) (tailInvSum_pos hr (by omega)).le
  let Wtail : ℕ → ℝ := fun k ↦ ∑' j : ℕ, w (N + k + j)
  have hW_sum : ∀ k : ℕ, Summable (fun j : ℕ ↦ w (N + k + j)) := fun k ↦
    ((summable_nat_add_iff k).mpr hwN_sum).congr fun j ↦ by
      rw [show N + (j + k) = N + k + j by omega]
  have hW_nn : ∀ k : ℕ, 0 ≤ Wtail k := fun k ↦ tsum_nonneg fun j ↦ hw_nn (N + k + j) (by omega)
  have hW_anti : ∀ {a b : ℕ}, a ≤ b → Wtail b ≤ Wtail a := fun {a b} hab ↦ by
    obtain ⟨d₀, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hsplit := (hW_sum a).sum_add_tsum_nat_add d₀
    have hfin : 0 ≤ ∑ j ∈ Finset.range d₀, w (N + a + j) :=
      Finset.sum_nonneg fun j _ ↦ hw_nn (N + a + j) (by omega)
    have hts : ∑' j : ℕ, w (N + a + (j + d₀)) = Wtail (a + d₀) :=
      tsum_congr fun j ↦ by rw [show N + a + (j + d₀) = N + (a + d₀) + j by omega]
    dsimp only [Wtail]; linarith
  have hW_half : ∀ k : ℕ, Wtail k ≤ 1 / 2 := fun k ↦ (hW_anti (Nat.zero_le k)).trans <| by
    have heq : (fun j : ℕ ↦ w (N + 0 + j)) = fun j : ℕ ↦ w (j + s₀ + m) :=
      funext fun j ↦ by rw [show N + 0 + j = j + s₀ + m by omega]
    dsimp only [Wtail]; rw [heq]; exact hs₀
  have hW_zero : Tendsto Wtail atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun j ↦ w (N + j))).congr fun k ↦ tsum_congr fun j ↦ by
      rw [show N + (j + k) = N + k + j by omega]
  let inner : BoundedContinuousFunction ℕ ℝ → ℕ → ℝ :=
    fun ξ s ↦ ∑' j : ℕ, w (N + s + j) * ξ (s + j + 1)
  have hinner_props : ∀ (ξ : BoundedContinuousFunction ℕ ℝ) (s : ℕ),
      Summable (fun j : ℕ ↦ w (N + s + j) * ξ (s + j + 1)) ∧ |inner ξ s| ≤ Wtail s * ‖ξ‖ :=
    fun ξ s ↦ nonneg_mul_summable_and_abs_le (fun j ↦ hw_nn (N + s + j) (by omega))
      (hW_sum s) (norm_nonneg ξ) fun j ↦ by
        simpa [Real.norm_eq_abs] using ξ.norm_coe_le_norm (s + j + 1)
  have hinner_diff : ∀ (ξ₁ ξ₂ : BoundedContinuousFunction ℕ ℝ) (s : ℕ),
      |inner ξ₁ s - inner ξ₂ s| ≤ (1 / 2) * dist ξ₁ ξ₂ := fun ξ₁ ξ₂ s ↦ by
    dsimp only [inner]; rw [← (hinner_props ξ₁ s).1.tsum_sub (hinner_props ξ₂ s).1]
    have hsub := nonneg_mul_summable_and_abs_le (fun j ↦ hw_nn (N + s + j) (by omega)) (hW_sum s)
      dist_nonneg (fun j ↦ by simpa [Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := ξ₁) (g := ξ₂) (s + j + 1))
    rw [show (fun j ↦ w (N + s + j) * ξ₁ (s + j + 1) - w (N + s + j) * ξ₂ (s + j + 1)) =
      fun j ↦ w (N + s + j) * (ξ₁ (s + j + 1) - ξ₂ (s + j + 1)) from funext fun j ↦ by ring]
    exact hsub.2.trans (mul_le_mul_of_nonneg_right (hW_half s) dist_nonneg)
  let outer : BoundedContinuousFunction ℕ ℝ → ℕ → ℝ :=
    fun ξ n ↦ ∑' i : ℕ, (r (N + n + i))⁻¹ * inner ξ (n + i)
  have hr_nn : ∀ k ≥ m, 0 < (r k)⁻¹ := fun k hk ↦
    inv_pos.mpr (((isAdmissibleA_iff _ _).mp hr).1 k hk)
  have houter_props : ∀ (ξ : BoundedContinuousFunction ℕ ℝ) (n : ℕ),
      Summable (fun i : ℕ ↦ (r (N + n + i))⁻¹ * inner ξ (n + i)) ∧
        |outer ξ n| ≤ tailInvSum r (N + n) * (Wtail n * ‖ξ‖) := fun ξ n ↦ by
    rw [tailInvSum_def]
    exact nonneg_mul_summable_and_abs_le (fun i ↦ (hr_nn (N + n + i) (by omega)).le)
      (summable_inv_shift hr (by omega)) (mul_nonneg (hW_nn n) (norm_nonneg ξ)) fun i ↦
        (hinner_props ξ (n + i)).2.trans
          (mul_le_mul_of_nonneg_right (hW_anti (Nat.le_add_right n i)) (norm_nonneg ξ))
  have houter_diff : ∀ (ξ₁ ξ₂ : BoundedContinuousFunction ℕ ℝ) (n : ℕ),
      |outer ξ₁ n - outer ξ₂ n| ≤ tailInvSum r (N + n) * ((1 / 2) * dist ξ₁ ξ₂) := fun ξ₁ ξ₂ n ↦ by
    dsimp only [outer]; rw [← (houter_props ξ₁ n).1.tsum_sub (houter_props ξ₂ n).1, tailInvSum_def]
    have hsub := nonneg_mul_summable_and_abs_le (fun i ↦ (hr_nn (N + n + i) (by omega)).le)
      (summable_inv_shift hr (by omega)) (by positivity) (fun i ↦ hinner_diff ξ₁ ξ₂ (n + i))
    rw [show (fun i ↦ (r (N + n + i))⁻¹ * inner ξ₁ (n + i) -
        (r (N + n + i))⁻¹ * inner ξ₂ (n + i)) = fun i ↦
          (r (N + n + i))⁻¹ * (inner ξ₁ (n + i) - inner ξ₂ (n + i)) from funext fun i ↦ by ring]
    exact hsub.2
  let Φfun : BoundedContinuousFunction ℕ ℝ → ℕ → ℝ :=
    fun ξ n ↦ d - (tailInvSum r (N + n))⁻¹ * outer ξ n
  have hΦ_bdd : ∀ (ξ : BoundedContinuousFunction ℕ ℝ) (n₁ n₂ : ℕ),
      dist (Φfun ξ n₁) (Φfun ξ n₂) ≤ 2 * (|d| + (1 / 2) * ‖ξ‖) := fun ξ n₁ n₂ ↦ by
    have hpt : ∀ n : ℕ, |Φfun ξ n| ≤ |d| + (1 / 2) * ‖ξ‖ := fun n ↦ by
      have ht_pos := tailInvSum_pos hr (show m ≤ N + n by omega)
      have h1 : |outer ξ n| ≤ tailInvSum r (N + n) * ((1 / 2) * ‖ξ‖) := (houter_props ξ n).2.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hW_half n) (norm_nonneg ξ)) ht_pos.le)
      have ho_le : (tailInvSum r (N + n))⁻¹ * |outer ξ n| ≤ (1 / 2) * ‖ξ‖ :=
        (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)).trans_eq
          (by field_simp [ht_pos.ne'])
      have habs : |d - (tailInvSum r (N + n))⁻¹ * outer ξ n| ≤
          |d| + (tailInvSum r (N + n))⁻¹ * |outer ξ n| := by
        simpa only [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)] using
          abs_sub d ((tailInvSum r (N + n))⁻¹ * outer ξ n)
      linarith
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hpt n₁, hpt n₂])
  let Φ : BoundedContinuousFunction ℕ ℝ → BoundedContinuousFunction ℕ ℝ := fun ξ ↦
    BoundedContinuousFunction.mkOfDiscrete (Φfun ξ) (2 * (|d| + (1 / 2) * ‖ξ‖)) (hΦ_bdd ξ)
  let Khalf : NNReal := ⟨1 / 2, by norm_num⟩
  have hΦ_contract : ContractingWith Khalf Φ := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ξ₁ ξ₂ ↦ ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun n ↦ ?_
    have ht_pos := tailInvSum_pos hr (show m ≤ N + n by omega)
    have hdiff : Φ ξ₁ n - Φ ξ₂ n = (tailInvSum r (N + n))⁻¹ * (outer ξ₂ n - outer ξ₁ n) := by
      simp only [Φ, BoundedContinuousFunction.mkOfDiscrete_apply, Φfun]; ring
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr ht_pos), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (houter_diff ξ₁ ξ₂ n) (inv_nonneg.mpr ht_pos.le)).trans_eq
      (by change _ = (1 / 2 : ℝ) * dist ξ₁ ξ₂; field_simp [ht_pos.ne'])
  let ξ : BoundedContinuousFunction ℕ ℝ := hΦ_contract.fixedPoint Φ
  have hξ_fix : ∀ n : ℕ, ξ n = d - (tailInvSum r (N + n))⁻¹ * outer ξ n := fun n ↦ by
    have hfp := DFunLike.congr_fun hΦ_contract.fixedPoint_isFixedPt n
    simp only [Φ, BoundedContinuousFunction.mkOfDiscrete_apply, Φfun] at hfp; exact hfp.symm
  let u_tail : ℕ → ℝ := fun k ↦ tailInvSum r k * ξ (k - N)
  have hu_tail_eq : ∀ n : ℕ, u_tail (N + n) = d * tailInvSum r (N + n) - outer ξ n := fun n ↦ by
    have ht_ne := (tailInvSum_pos hr (show m ≤ N + n by omega)).ne'
    dsimp only [u_tail]; rw [Nat.add_sub_cancel_left, hξ_fix n]
    rw [mul_sub, mul_comm (tailInvSum r (N + n)) d, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
  have houter_peel : ∀ n : ℕ, outer ξ n = (r (N + n))⁻¹ * inner ξ n + outer ξ (n + 1) :=
    fun n ↦ by
      dsimp only [outer]; rw [(houter_props ξ n).1.tsum_eq_zero_add, Nat.add_zero]
      congr 1; exact tsum_congr fun i ↦ by
        rw [show N + n + (i + 1) = N + (n + 1) + i by omega, show n + (i + 1) = n + 1 + i by omega]
  have hinner_peel : ∀ n : ℕ, inner ξ n = p (N + n) * u_tail (N + n + 1) + inner ξ (n + 1) :=
    fun n ↦ by
      dsimp only [inner]; rw [(hinner_props ξ n).1.tsum_eq_zero_add, Nat.add_zero]
      congr 1
      · dsimp only [w, u_tail]; rw [Nat.add_zero, show N + n + 1 - N = n + 1 by omega]; ring
      · exact tsum_congr fun j ↦ by
          rw [show N + n + (j + 1) = N + (n + 1) + j by omega,
            show n + (j + 1) + 1 = n + 1 + j + 1 by omega]
  have hr_diff : ∀ n : ℕ, r (N + n) * fwdDiff u_tail (N + n) = -d + inner ξ n := fun n ↦ by
    have ht_peel := tailInvSum_eq_add_succ hr (show m ≤ N + n by omega)
    rw [fwdDiff_apply, show N + n + 1 = N + (n + 1) by omega, hu_tail_eq (n + 1), hu_tail_eq n]
    have hdiff_eq : (d * tailInvSum r (N + (n + 1)) - outer ξ (n + 1)) -
        (d * tailInvSum r (N + n) - outer ξ n) = (r (N + n))⁻¹ * (-d + inner ξ n) := by
      rw [ht_peel, houter_peel n, show N + n + 1 = N + (n + 1) by omega]; ring
    rw [hdiff_eq]; field_simp [(((isAdmissibleA_iff _ _).mp hr).1 (N + n) (by omega)).ne']
  have hu_tail_sol : IsLinearDiffSol N r p u_tail := by
    rw [isLinearDiffSol_iff]; intro k hkN; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkN
    rw [fwdDiff_apply, show N + n + 1 = N + (n + 1) by omega, hr_diff (n + 1), hr_diff n,
      hinner_peel n, show N + (n + 1) = N + n + 1 by omega]; ring
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ (((isAdmissibleA_iff _ _).mp hr).1 k hk).ne'
  obtain ⟨u, hu_sol, huN, huN1⟩ :=
    exists_isLinearDiffSol_at (p := p) (N := N) hr_ne (u_tail N) (u_tail (N + 1))
  have hu_agree : ∀ k ≥ N, u k = u_tail k :=
    eq_on_Ici_of_isLinearDiffSol_eq_at le_rfl (fun k hk ↦ hr_ne k (hmN.trans hk))
      (hu_sol.mono hmN) hu_tail_sol huN huN1
  have ht_ratio_n : Tendsto (fun n : ℕ ↦ u (N + n) / tailInvSum r (N + n)) atTop (𝓝 d) := by
    have ht_ξ : Tendsto (fun n : ℕ ↦ ξ n) atTop (𝓝 d) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (by simpa using hW_zero.mul_const ‖ξ‖ :
        Tendsto (fun n ↦ Wtail n * ‖ξ‖) atTop (𝓝 0)) ε hε
      refine ⟨M, fun n hn ↦ ?_⟩; have ht_pos := tailInvSum_pos hr (show m ≤ N + n by omega)
      have hdist : dist (ξ n) d ≤ Wtail n * ‖ξ‖ := by
        rw [Real.dist_eq, hξ_fix n]
        calc |d - (tailInvSum r (N + n))⁻¹ * outer ξ n - d|
            = (tailInvSum r (N + n))⁻¹ * |outer ξ n| := by
              rw [show d - (tailInvSum r (N + n))⁻¹ * outer ξ n - d =
                -((tailInvSum r (N + n))⁻¹ * outer ξ n) by ring, abs_neg, abs_mul,
                abs_of_pos (inv_pos.mpr ht_pos)]
          _ ≤ (tailInvSum r (N + n))⁻¹ * (tailInvSum r (N + n) * (Wtail n * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_left (houter_props ξ n).2 (inv_nonneg.mpr ht_pos.le)
          _ = Wtail n * ‖ξ‖ := by field_simp [ht_pos.ne']
      exact hdist.trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg (hW_nn n), abs_of_nonneg (norm_nonneg ξ)] using hM n hn)
    refine ht_ξ.congr fun n ↦ ?_; rw [hu_agree (N + n) (Nat.le_add_right N n)]
    dsimp only [u_tail]; rw [Nat.add_sub_cancel_left]
    exact (mul_div_cancel_left₀ _ (tailInvSum_pos hr (show m ≤ N + n by omega)).ne').symm
  have ht_ratio : Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) :=
    ((ht_ratio_n.comp (tendsto_sub_atTop_nat N)).congr' <| by
      filter_upwards [eventually_ge_atTop N] with k hk
      dsimp only [Function.comp_def]; rw [show N + (k - N) = k by omega])
  have ht_u0 : Tendsto u atTop (𝓝 0) :=
    (by simpa using ht_ratio.mul (tendsto_tailInvSum_zero r) :
      Tendsto (fun k ↦ (u k / tailInvSum r k) * tailInvSum r k) atTop (𝓝 0)).congr' <| by
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [div_mul_cancel₀ _ (tailInvSum_pos hr (hmN.trans hk)).ne']
  have ht_rdu : Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-d)) := by
    have hinner0 : Tendsto (fun n : ℕ ↦ inner ξ n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using (hinner_props ξ n).2)
        (by simpa using hW_zero.mul_const ‖ξ‖))
    refine ((by simpa using tendsto_const_nhds.add hinner0 :
      Tendsto (fun n : ℕ ↦ -d + inner ξ n) atTop (𝓝 (-d))).comp
      (tendsto_sub_atTop_nat N)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk; dsimp only [Function.comp_def]
    rw [← hr_diff (k - N), show N + (k - N) = k by omega, fwdDiff_apply, fwdDiff_apply,
      hu_agree k hk, hu_agree (k + 1) (by omega)]
  exact ⟨u, hu_sol, ht_u0, ht_ratio, ht_rdu⟩

/-- Repaired general signed version (`d ≠ 0`) of the asymptotic lemma for recessive solutions. -/
theorem lemma5_general_ne_zero {m : ℕ} {r p : ℕ → ℝ} {d : ℝ}
    (hr : IsAdmissibleA m r) (hp : ∀ k ≥ m, 0 ≤ p k)
    (hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1))) (hd : d ≠ 0) :
    IsNonoscillatoryEq m r p ∧
      ∃ u : ℕ → ℝ, IsRecessiveSol m r p u ∧ Tendsto u atTop (𝓝 0) ∧
        Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) ∧
        Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-d)) := by
  have hr_pos : ∀ k ≥ m, 0 < r k := ((isAdmissibleA_iff _ _).mp hr).1
  obtain ⟨u, hu_sol, ht_u0, ht_ratio, ht_rdu⟩ := lemma5_tail_sol hr hp hpsum d
  have hev_sign : ∃ K ≥ m, (∀ k ≥ K, 0 < u k) ∨ (∀ k ≥ K, u k < 0) := by
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (ht_ratio.eventually (gt_mem_nhds hd_neg))
      refine ⟨max m K, le_max_left m K, Or.inr fun k hk ↦ ?_⟩
      by_contra hge; push Not at hge; exact absurd (div_nonneg hge (tailInvSum_pos hr
        ((le_max_left m K).trans hk)).le) (hK k ((le_max_right m K).trans hk)).not_ge
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (ht_ratio.eventually (lt_mem_nhds hd_pos))
      refine ⟨max m K, le_max_left m K, Or.inl fun k hk ↦ ?_⟩
      by_contra hle; push Not at hle; exact absurd (div_nonpos_of_nonpos_of_nonneg hle
        (tailInvSum_pos hr ((le_max_left m K).trans hk)).le)
        (hK k ((le_max_right m K).trans hk)).not_ge
  obtain ⟨K, hKm, hsign⟩ := hev_sign
  have hno_rp : IsNonoscillatoryEq m r p :=
    (isNonoscillatoryEq_iff_exists_isNonoscillatorySol hr_pos).mpr ⟨u, hu_sol,
      (isNonoscillatorySol_iff _ _).mpr ⟨K, hKm, fun k hk ↦ hsign.elim
        (fun h ↦ mul_pos (h k hk) (h (k + 1) (by omega)))
        (fun h ↦ mul_pos_of_neg_of_neg (h k hk) (h (k + 1) (by omega)))⟩⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (ht_ratio.abs.eventually
    (gt_mem_nhds (by linarith [abs_pos.mpr hd] : |d| < 2 * |d|)))
  let K₁ := max K M₁; have hK₁K := le_max_left K M₁; have hK₁m := hKm.trans hK₁K
  have hbdd : ∀ k ≥ K₁, |u k| ≤ (2 * |d|) * tailInvSum r k := fun k hk ↦ by
    have ht_pos := tailInvSum_pos hr (hK₁m.trans hk); refine (div_le_iff₀ ht_pos).mp ?_
    have h1 := (hM₁ k ((le_max_right K M₁).trans hk)).le; rwa [abs_div, abs_of_pos ht_pos] at h1
  have hu_rec : IsRecessiveSol m r p u := by
    rw [isRecessiveSol_iff_tendsto_sum_inv_atTop hr_pos hno_rp hu_sol]
    have htel : ∀ n ≥ K₁, (4 * d ^ 2)⁻¹ * ((tailInvSum r n)⁻¹ - (tailInvSum r K₁)⁻¹) ≤
        ∑ j ∈ Finset.Ico K₁ n, (r j * u j * u (j + 1))⁻¹ := fun n hn ↦ by
      have hsum_tel : (tailInvSum r n)⁻¹ - (tailInvSum r K₁)⁻¹ =
          ∑ j ∈ Finset.Ico K₁ n, (r j * tailInvSum r j * tailInvSum r (j + 1))⁻¹ := by
        rw [← sum_fwdDiff_Ico (fun j ↦ (tailInvSum r j)⁻¹) hn]
        exact Finset.sum_congr rfl fun j hj ↦
          fwdDiff_inv_tailInvSum hr (hK₁m.trans (Finset.mem_Ico.mp hj).1)
      rw [hsum_tel, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjK₁ := (Finset.mem_Ico.mp hj).1; have hrj := hr_pos j (hK₁m.trans hjK₁)
      have huj_mul : 0 < u j * u (j + 1) := hsign.elim
        (fun h ↦ mul_pos (h j (hK₁K.trans hjK₁)) (h (j + 1) (by omega)))
        (fun h ↦ mul_pos_of_neg_of_neg (h j (hK₁K.trans hjK₁)) (h (j + 1) (by omega)))
      have hprod_le : u j * u (j + 1) ≤ (4 * d ^ 2) * (tailInvSum r j * tailInvSum r (j + 1)) :=
        calc u j * u (j + 1) ≤ |u j| * |u (j + 1)| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ ((2 * |d|) * tailInvSum r j) * ((2 * |d|) * tailInvSum r (j + 1)) :=
              mul_le_mul (hbdd j hjK₁) (hbdd (j + 1) (by omega)) (abs_nonneg _)
                (mul_nonneg (by positivity) (tailInvSum_pos hr (hK₁m.trans hjK₁)).le)
          _ = (4 * d ^ 2) * (tailInvSum r j * tailInvSum r (j + 1)) := by
              rw [show ((2 * |d|) * tailInvSum r j) * ((2 * |d|) * tailInvSum r (j + 1)) =
                (4 * |d| ^ 2) * (tailInvSum r j * tailInvSum r (j + 1)) by ring, sq_abs]
      have hden_le : r j * u j * u (j + 1) ≤
          (4 * d ^ 2) * (r j * tailInvSum r j * tailInvSum r (j + 1)) := by
        linarith [mul_le_mul_of_nonneg_left hprod_le hrj.le]
      have hden_pos : 0 < r j * u j * u (j + 1) := by rw [mul_assoc]; exact mul_pos hrj huj_mul
      simpa only [mul_inv, one_div] using one_div_le_one_div_of_le hden_pos hden_le
    have hlow_top : Tendsto (fun n ↦ (∑ j ∈ Finset.Ico m K₁, (r j * u j * u (j + 1))⁻¹) +
        (4 * d ^ 2)⁻¹ * ((tailInvSum r n)⁻¹ - (tailInvSum r K₁)⁻¹)) atTop atTop :=
      (tendsto_const_nhds (x := ∑ j ∈ Finset.Ico m K₁, (r j * u j * u (j + 1))⁻¹)).add_atTop
        (((tendsto_inv_tailInvSum_atTop hr).atTop_add
          (tendsto_const_nhds (x := -(tailInvSum r K₁)⁻¹))).const_mul_atTop
          (inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_ne_zero hd))))
    refine tendsto_atTop_mono' atTop ?_ hlow_top
    filter_upwards [eventually_ge_atTop K₁] with n hn
    rw [← Finset.sum_Ico_consecutive _ hK₁m hn]; exact add_le_add_right (htel n hn) _
  exact ⟨hno_rp, u, hu_rec, ht_u0, ht_ratio, ht_rdu⟩

/-- Sharp repaired positive case (`0 < d`) of the asymptotic lemma for recessive solutions. -/
theorem lemma5_repaired_pos {m : ℕ} {r p : ℕ → ℝ} {d : ℝ}
    (hr : IsAdmissibleA m r) (hp : ∀ k ≥ m, 0 ≤ p k)
    (hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1))) (hd : 0 < d) :
    IsNonoscillatoryEq m r p ∧
      ∃ u : ℕ → ℝ, IsRecessiveSol m r p u ∧ (∃ N ≥ m, ∀ k ≥ N, 0 < u k ∧ fwdDiff u k ≤ 0) ∧
        Tendsto u atTop (𝓝 0) ∧ Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) ∧
        Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-d)) := by
  obtain ⟨hno, u, hu_rec, ht_u0, ht_ratio, ht_rdu⟩ := lemma5_general_ne_zero hr hp hpsum hd.ne'
  have hr_pos : ∀ k ≥ m, 0 < r k := ((isAdmissibleA_iff _ _).mp hr).1
  have hev_pos : ∀ᶠ k in atTop, 0 < u k := by
    filter_upwards [eventually_ge_atTop m, ht_ratio.eventually (lt_mem_nhds (half_lt_self hd))]
      with k hk hrat
    have hdiv_pos : 0 < u k / tailInvSum r k := (half_pos hd).trans hrat
    by_contra hle; push Not at hle
    exact absurd (div_nonpos_of_nonpos_of_nonneg hle (tailInvSum_pos hr hk).le) hdiv_pos.not_ge
  have hev_dec : ∀ᶠ k in atTop, fwdDiff u k ≤ 0 := by
    filter_upwards [eventually_ge_atTop m,
      ht_rdu.eventually (gt_mem_nhds (show -d < 0 by linarith))] with k hk hneg
    by_contra hgt; push Not at hgt; exact absurd (mul_pos (hr_pos k hk) hgt) hneg.not_gt
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop m).and (hev_pos.and hev_dec))
  exact ⟨hno, u, hu_rec, ⟨N, (hN N le_rfl).1, fun k hk ↦ (hN k hk).2⟩, ht_u0, ht_ratio, ht_rdu⟩

/-- Tail asymptotics and upper bound `u_k ≤ M * tailInvSum r k` for any positive recessive
solution under the summability hypotheses `∑ r_j⁻¹ < ∞` and `∑ p_j ∑_{i=j+1}^∞ r_i⁻¹ < ∞`. -/
theorem tendsto_recessive_div_tailInvSum_pos {m : ℕ} {r p u : ℕ → ℝ}
    (hr : IsAdmissibleA m r) (hp : ∀ k ≥ m, 0 ≤ p k)
    (hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1)))
    (hu : IsRecessiveSol m r p u) (hu_pos : ∀ k ≥ m, 0 < u k) :
    (∃ d > 0, Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) ∧
      Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-d))) ∧
    Tendsto u atTop (𝓝 0) ∧ ∃ M > 0, ∀ k ≥ m, u k ≤ M * tailInvSum r k := by
  obtain ⟨_, u₁, hu₁_rec, ⟨N, hNm, hu₁_ev⟩, ht_u₁0, ht_u₁_rat, ht_u₁_rdu⟩ :=
    lemma5_repaired_pos hr hp hpsum one_pos
  have hr_ne : ∀ k ≥ m, r k ≠ 0 := fun k hk ↦ (((isAdmissibleA_iff _ _).mp hr).1 k hk).ne'
  obtain ⟨c, _, hc_eq⟩ := hu₁_rec.eq_const_mul_of_isRecessiveSol hr_ne hu
  have hc_pos : 0 < c := by
    have h1 := hu_pos N hNm; rw [hc_eq N hNm] at h1
    by_contra hle; push Not at hle
    exact absurd (mul_nonpos_of_nonpos_of_nonneg hle (hu₁_ev N le_rfl).1.le) h1.not_ge
  have ht_rat : Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 c) :=
    (by simpa using tendsto_const_nhds.mul ht_u₁_rat :
      Tendsto (fun k ↦ c * (u₁ k / tailInvSum r k)) atTop (𝓝 c)).congr' <| by
      filter_upwards [eventually_ge_atTop m] with k hk; rw [hc_eq k hk]; ring
  have ht_rdu : Tendsto (fun k ↦ r k * fwdDiff u k) atTop (𝓝 (-c)) :=
    (by simpa using tendsto_const_nhds.mul ht_u₁_rdu :
      Tendsto (fun k ↦ c * (r k * fwdDiff u₁ k)) atTop (𝓝 (-c))).congr' <| by
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [fwdDiff_apply, fwdDiff_apply, hc_eq k hk, hc_eq (k + 1) (by omega)]; ring
  have ht_u0 : Tendsto u atTop (𝓝 0) :=
    (by simpa using tendsto_const_nhds.mul ht_u₁0 :
      Tendsto (fun k ↦ c * u₁ k) atTop (𝓝 0)).congr' <| by
      filter_upwards [eventually_ge_atTop m] with k hk; exact (hc_eq k hk).symm
  have hbdd : ∃ M > 0, ∀ k ≥ m, u k ≤ M * tailInvSum r k := by
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (ht_rat.eventually (gt_mem_nhds (by linarith : c < c + 1)))
    let K₀ := max (m + 1) (K + 1)
    let M := (Finset.Ico m K₀).sup' ⟨m, Finset.mem_Ico.mpr
      ⟨le_rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left (m + 1) (K + 1))⟩⟩
      (fun k ↦ u k / tailInvSum r k)
    refine ⟨max (c + 1) M, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun k hk ↦ ?_⟩
    refine (div_le_iff₀ (tailInvSum_pos hr hk)).mp ?_
    by_cases hkK : K₀ ≤ k
    · exact ((hK k ((Nat.le_succ K).trans ((le_max_right (m + 1) (K + 1)).trans hkK))).le).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ u j / tailInvSum r j)
        (Finset.mem_Ico.mpr ⟨hk, not_le.mp hkK⟩)).trans (le_max_right _ _)
  exact ⟨⟨c, hc_pos, ht_rat, ht_rdu⟩, ht_u0, hbdd⟩

/-- General obstruction for `d < 0`: if `r` satisfies `(H₁)` and `d < 0`, no eventually positive
sequence `u` can satisfy `u_k / ∑_{j=k}^∞ r_j⁻¹ → d`. -/
theorem not_exists_eventually_pos_tendsto_div_tailInvSum_of_neg {m : ℕ} {r : ℕ → ℝ}
    {d : ℝ} (hr : IsAdmissibleA m r) (hd : d < 0) :
    ¬ ∃ u : ℕ → ℝ, (∃ N ≥ m, ∀ k ≥ N, 0 < u k) ∧
      Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) := by
  rintro ⟨u, ⟨N, hNm, hu_pos⟩, ht⟩
  have hge : 0 ≤ d := ge_of_tendsto ht <| by
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (div_pos (hu_pos k hk) (tailInvSum_pos hr (hNm.trans hk))).le
  linarith

/-- Concrete counterexample for the `d ≠ 0` vs `0 < d` discrepancy in Lemma 5 with `m = 1`,
`r_k = 2^k`, `p_k = 2^{-k}`, and `d = -1`. -/
theorem erratum_lemma5_neg_d_counterexample :
    let m : ℕ := 1
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let p : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let d : ℝ := -1
    IsAdmissibleA m r ∧ (∀ k ≥ m, 0 < p k) ∧
      Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1)) ∧ d ≠ 0 ∧
      ¬ ∃ u : ℕ → ℝ, IsRecessiveSol m r p u ∧
        (∃ N ≥ m, ∀ k ≥ N, 0 < u k) ∧ (∃ N ≥ m, ∀ k ≥ N, fwdDiff u k ≤ 0) ∧
        Tendsto u atTop (𝓝 0) ∧ Tendsto (fun k ↦ u k / tailInvSum r k) atTop (𝓝 d) := by
  intro m r p d
  have hr_sum : Summable (fun j : ℕ ↦ (r (j + m))⁻¹) :=
    ((summable_geometric_two).mul_right (1 / 2 : ℝ)).congr fun j ↦ by
      dsimp only [r, m]; rw [pow_add, pow_one, mul_inv, ← inv_pow, one_div]
  have hr_adm : IsAdmissibleA m r :=
    (isAdmissibleA_iff _ _).mpr ⟨fun k _ ↦ by dsimp only [r]; positivity, hr_sum⟩
  have hp_pos : ∀ k ≥ m, 0 < p k := fun k _ ↦ by dsimp only [p]; positivity
  have hpsum : Summable (fun j : ℕ ↦ p (j + m) * tailInvSum r (j + m + 1)) := by
    have htail_le : ∀ k : ℕ, tailInvSum r k ≤ 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
      rw [tailInvSum_def]
      rw [show (fun i : ℕ ↦ (r (k + i))⁻¹) = fun i : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ i from
        funext fun i ↦ by dsimp only [r]; rw [pow_add, mul_inv, ← inv_pow, ← inv_pow, one_div]]
      rw [tsum_mul_left, tsum_geometric_two]; ring_nf; exact le_rfl
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp_pos (j + m) (Nat.le_add_left m j)).le
      (tailInvSum_pos hr_adm (by omega)).le) (fun j ↦ ?_)
      ((summable_geometric_two).mul_left (1 / 2 : ℝ))
    have h1 := mul_le_mul_of_nonneg_left (htail_le (j + m + 1))
      (hp_pos (j + m) (Nat.le_add_left m j)).le
    have h2 : p (j + m) * (2 * (1 / 2 : ℝ) ^ (j + m + 1)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp only [p, m]
      have hhalf : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
      have hle1 : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) := by
        rw [pow_succ']; exact (mul_le_mul_of_nonneg_left
          (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)).trans_eq (mul_one _)
      calc (1 / 2 : ℝ) ^ (j + 1) * (2 * (1 / 2 : ℝ) ^ (j + 1 + 1))
          = (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := mul_le_mul hle1 hhalf (by positivity) (by norm_num)
    exact h1.trans h2
  refine ⟨hr_adm, hp_pos, hpsum, by dsimp only [d]; norm_num, ?_⟩
  rintro ⟨u, _, hu_pos, _, _, ht⟩
  exact not_exists_eventually_pos_tendsto_div_tailInvSum_of_neg hr_adm
    (by dsimp only [d]; norm_num) ⟨u, hu_pos, ht⟩
end Papers.arxiv_2011_12048
end
