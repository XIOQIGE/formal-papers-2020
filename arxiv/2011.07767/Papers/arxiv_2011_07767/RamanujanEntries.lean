module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.BivariateAGL
public import Papers.arxiv_2011_07767.DixitMaji

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ramanujan's Entries 1, 3, 4, 5, Kluyver's Identity, and Section 1 Convergence Bounds

Formalizes Sections 1 and 4 of `arXiv:2011.07767` under standard Lean axioms, together with
explicit divergence counterexamples showing the necessity of the omitted Section 1 norm bounds.

## Main declarations

- **Section 4.1 `d → 0` limiting identity** (`d → 0` in `theorem_2_1`, `main.tex:644–648`):
  `Papers.«arxiv-2011.07767».dixit_maji_d_zero`,
  `Papers.«arxiv-2011.07767».dixit_maji_d_zero_div_q`.
- **Entry 1 (`(1.1)`)**: `Papers.«arxiv-2011.07767».entry_1_proof1` (via `dixit_maji_d_zero` and
  `qBinomial_tsum`), `Papers.«arxiv-2011.07767».entry_1_proof2` (via `theorem_2_2`), and
  `Papers.«arxiv-2011.07767».entry_1` (analytic continuation to `1 - b * q ^ k ≠ 0`, `k ≥ 1`).
- **Entries 3, 4, 5 and Kluyver (`(1.3)`–`(1.6)`)**: `Papers.«arxiv-2011.07767».entry_3`,
  `Papers.«arxiv-2011.07767».entry_4`, `Papers.«arxiv-2011.07767».kluyver_identity`, and
  `Papers.«arxiv-2011.07767».entry_5`.
- **Section 1 divergence counterexamples** (necessity of `‖a‖ < 1`, `‖b‖ < 1`, `‖a * q‖ < 1`):
  `Papers.«arxiv-2011.07767».entry_3_diverges_without_norm_bounds`,
  `Papers.«arxiv-2011.07767».entry_4_diverges_without_norm_bound`,
  `Papers.«arxiv-2011.07767».entry_5_diverges_without_norm_bound`.

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L140–180`, `L259`): Entry 1 `(1.1)`, Entry 3 `(1.3)`, Entry 4 `(1.4)`, Entry 5
  `(1.5)`, Kluyver `(1.6)`.
- Section 4 (`L643–663`, `L668–674`): `d → 0` limit of Theorem 2.1, proof of Entry 1, and
  alternate proof of Entry 1.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Private analytic and $q$-Pochhammer helpers -/

private lemma exists_pos_le_norm_qPochhammer_of_norm_le {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ w : ℂ, ‖w‖ ≤ r → ∀ t : ℕ, L ≤ ‖TauCeti.qPochhammer w q t‖ := by
  have hr_ne : ∀ k : ℕ, (r : ℂ) * (‖q‖ : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    have hn := congrArg norm hk
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg (norm_nonneg q), norm_one] at hn
    linarith [mul_le_of_le_one_right hr0 (pow_le_one₀ (n := k) (norm_nonneg q) hq.le)]
  obtain ⟨L, hLpos, hL⟩ :=
    exists_pos_le_norm_qPochhammer (by simpa using hq : ‖(‖q‖ : ℂ)‖ < 1) hr_ne
  refine ⟨L, hLpos, fun w hw t ↦ (hL t).trans ?_⟩
  simp only [TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have hqj : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hlhs : ‖(1 : ℂ) - (r : ℂ) * (‖q‖ : ℂ) ^ j‖ = 1 - r * ‖q‖ ^ j := by
    rw [show (1 : ℂ) - (r : ℂ) * (‖q‖ : ℂ) ^ j = ((1 - r * ‖q‖ ^ j : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hmul : ‖w * q ^ j‖ ≤ r * ‖q‖ ^ j := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg q) j)
  linarith [show 1 - ‖w * q ^ j‖ ≤ ‖(1 : ℂ) - w * q ^ j‖ by
    simpa using norm_sub_norm_le (1 : ℂ) (w * q ^ j)]

private lemma tendsto_qPochhammer_mul {u : ℕ → ℂ} {l : ℂ}
    (hu : Filter.Tendsto u Filter.atTop (nhds l)) (x q : ℂ) (m : ℕ) :
    Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (u k * x) q m)
      Filter.atTop (nhds (TauCeti.qPochhammer (l * x) q m)) := by
  simp only [TauCeti.qPochhammer_def]
  exact tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.sub ((hu.mul_const x).mul_const (q ^ j))

private lemma summable_pow_mul_tri_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : ℝ)
    (hA : 0 ≤ A) : Summable fun n : ℕ ↦ A ^ n * r ^ (n * (n + 1) / 2) :=
  (summable_nat_add_iff 1).mp (summable_pow_mul_tri hr0 hr1 A hA)

private lemma not_summable_of_le_norm {f : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ n : ℕ, c ≤ ‖f n‖) : ¬ Summable f := fun hs ↦ by
  have ht : Filter.Tendsto (fun n ↦ ‖f n‖) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  linarith [ge_of_tendsto ht (Filter.Eventually.of_forall hf)]

private lemma weierstrass_prod_ge {x : ℕ → ℝ} (hx0 : ∀ j : ℕ, 0 ≤ x j) (hx1 : ∀ j : ℕ, x j ≤ 1)
    (m : ℕ) : 1 - (∑ j ∈ Finset.range m, x j) ≤ ∏ j ∈ Finset.range m, (1 - x j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS0 : 0 ≤ ∑ j ∈ Finset.range m, x j := Finset.sum_nonneg fun j _ ↦ hx0 j
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hx1 m))
    nlinarith [hx0 m]

private lemma norm_one_sub_pow_succ_ge {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
  have h := norm_one_sub_mul_pow_ge (x := q) hq le_rfl n
  rw [← pow_succ'] at h; linarith

private lemma tendsto_prod_sub_mul_pow {u : ℕ → ℂ} (hu : Filter.Tendsto u Filter.atTop (nhds 0))
    (x q : ℂ) (m : ℕ) :
    Filter.Tendsto (fun k ↦ ∏ j ∈ Finset.range m, (u k - x * q ^ j))
      Filter.atTop (nhds ((-x) ^ m * q ^ (m.choose 2))) := by
  rw [← prod_neg_mul_pow x q m]
  exact tendsto_finsetProd _ fun j _ ↦ hu.sub_const _

/-! ### Section 4.1: `d → 0` Limit of Theorem 2.1 and Proofs of Entry 1 -/

/-- **Section 4.1 `d → 0` limit (`main.tex:644–648`)**: unshifted `q`-free limiting case `d → 0`
of `theorem_2_1`, valid for all `‖q‖ < 1`, `‖c * q‖ < 1`, `a ≠ 0`, `c ≠ 0`, and `b * q ^ k ≠ 1`. -/
theorem dixit_maji_d_zero {a b c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (ha0 : a ≠ 0)
    (hc0 : c ≠ 0) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * (-a * c) ^ (n + 1) *
        q ^ ((n + 1) * n / 2) /
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      (b - a) * c *
        ∑' n : ℕ, TauCeti.qPochhammer a q n * (c * q) ^ n / TauCeti.qPochhammer b q (n + 1) := by
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  obtain ⟨Lw, hLw_pos, hLw⟩ := exists_pos_le_norm_qPochhammer_of_norm_le_half hq
  set B : ℝ := 1 / (2 * (‖a‖ * ‖c‖ + 1))
  have hB_pos : 0 < B := by positivity
  have hB_le_one : B ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [norm_nonneg a, norm_nonneg c]) (by positivity)
  have hBac_le : B * ‖a‖ * ‖c‖ ≤ 1 / 2 := by
    rw [mul_assoc, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg a, norm_nonneg c]
  obtain ⟨C0, δ0, _, hδ0_pos, hprod_bd⟩ := prod_sub_pow_bound hq hB_pos hB_le_one
  set δb : ℝ := if b = 0 then 1 else ‖b‖ / (2 * (‖a‖ + 1))
  have hδb_pos : 0 < δb := by
    dsimp only [δb]; split_ifs with hb0
    exacts [one_pos, div_pos (norm_pos_iff.mpr hb0) (by positivity)]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  set δ : ℝ := min (δ0 * ‖c‖) (min (1 / (2 * (‖a‖ + 1))) (min δb 1))
  have hδ_pos : 0 < δ :=
    lt_min (mul_pos hδ0_pos hc_pos) (lt_min (by positivity) (lt_min hδb_pos one_pos))
  set u : ℕ → ℂ := posDivSeq δ
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_posDivSeq δ
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := posDivSeq_ne_zero hδ_pos
  have hu_le_δ : ∀ k : ℕ, ‖u k‖ ≤ δ := norm_posDivSeq_le hδ_pos
  have hau_le_half : ∀ k : ℕ, ‖a * u k‖ ≤ 1 / 2 := fun k ↦ by
    have h1 := (hu_le_δ k).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [norm_mul]; refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg a)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg a]
  have haub : ∀ k : ℕ, a * u k - b ≠ 0 := fun k h ↦ by
    by_cases hb0 : b = 0
    · exact mul_ne_zero ha0 (hu_ne k) (by simpa [hb0] using h)
    · have h1 : ‖a * u k‖ = ‖b‖ := congrArg norm (sub_eq_zero.mp h)
      have h2 : ‖u k‖ ≤ ‖b‖ / (2 * (‖a‖ + 1)) := by
        simpa [δb, hb0] using (hu_le_δ k).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hlt : ‖a * u k‖ ≤ ‖b‖ / 2 := by
        rw [norm_mul]; refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg a)).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg a, norm_nonneg b]
      linarith [norm_pos_iff.mpr hb0]
  set Lterm : ℕ → ℕ → ℂ := fun k n ↦
    TauCeti.qPochhammer (b / a) q (n + 1) * (∏ j ∈ Finset.range (n + 1), (u k - c * q ^ j)) *
      a ^ (n + 1) / (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
  have h21 : ∀ k : ℕ, (∑' n : ℕ, Lterm k n) = ((a - b) * (u k - c) / (a * u k - b)) *
      ∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * u k / c) q m * c ^ m /
        (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * u k) q m) *
        (a * u k * q ^ m / (1 - a * u k * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := fun k ↦ by
    have h := theorem_2_1 (a := a) (b := b) (c := c) (d := u k) hq
      ((hau_le_half k).trans_lt (by norm_num)) hcq ha0 hc0 (hu_ne k) (haub k) hb_ne
    convert h using 1; exact tsum_congr fun n ↦ by
      dsimp only [Lterm]; rw [← qPochhammer_div_mul_pow (hu_ne k) (n + 1), mul_pow]; ring
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, Lterm k n) Filter.atTop
      (nhds (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * (-a * c) ^ (n + 1) *
        q ^ ((n + 1) * n / 2) /
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))) := by
    set Eba := Real.exp (‖b / a‖ / (1 - ‖q‖))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (C0 * Eba / (Lb * Lcq)) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left _) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hp := (((tendsto_prod_sub_mul_pow hu_tend c q (n + 1)).const_mul
        (TauCeti.qPochhammer (b / a) q (n + 1))).mul_const (a ^ (n + 1))).div_const
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
      convert hp using 1; rw [Nat.choose_two_right (n + 1), Nat.add_sub_cancel,
        show (-a * c) ^ (n + 1) = a ^ (n + 1) * (-c) ^ (n + 1) by rw [← mul_pow]; ring]; ring
    · have hprod_rew : (∏ j ∈ Finset.range (n + 1), (u k - c * q ^ j)) =
          c ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (u k / c - 1 * q ^ j) := by
        rw [show c ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), c by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hc0]
      have huc : ‖u k / c‖ ≤ δ0 := by
        rw [norm_div, div_le_iff₀ hc_pos]; exact (hu_le_δ k).trans (min_le_left _ _)
      have h1 := hprod_bd huc (x := 1) (by simp) (n + 1)
      have h2 : ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ ≤ Eba :=
        QCalculus.norm_qPochhammer_le_exp _ hq _
      dsimp only [Lterm]
      rw [hprod_rew, norm_div, norm_mul _ (a ^ _), norm_mul (TauCeti.qPochhammer (b / a) _ _),
        norm_mul (c ^ _), norm_mul (TauCeti.qPochhammer b _ _), norm_pow, norm_pow]
      calc _ ≤ (Eba * (‖c‖ ^ (n + 1) * (C0 * B ^ (n + 1))) * ‖a‖ ^ (n + 1)) / (Lb * Lcq) :=
            div_le_div₀ (by positivity) (by gcongr) (mul_pos hLb_pos hLcq_pos)
              (mul_le_mul (hLb _) (hLcq _) hLcq_pos.le (norm_nonneg _))
        _ = (C0 * Eba / (Lb * Lcq)) * (B * ‖a‖ * ‖c‖) ^ (n + 1) := by rw [mul_pow, mul_pow]; ring
        _ ≤ (C0 * Eba / (Lb * Lcq)) * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
        _ = (C0 * Eba / (Lb * Lcq)) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']; ring
  set Ea := Real.exp (‖a‖ / (1 - ‖q‖))
  by_cases hb0 : b = 0
  · subst hb0
    have hrew : ∀ k : ℕ, ((a - 0) * (u k - c) / (a * u k - 0)) *
        (∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (0 * u k / c) q m *
          c ^ m / (TauCeti.qPochhammer 0 q m * TauCeti.qPochhammer (a * u k) q m) *
          (a * u k * q ^ m / (1 - a * u k * q ^ m) - 0 * q ^ m / (1 - 0 * q ^ m))) =
        ((u k - c) * a) * ∑' m : ℕ, TauCeti.qPochhammer a q m * (c * q) ^ m /
          (TauCeti.qPochhammer (a * u k) q m * (1 - a * u k * q ^ m)) := fun k ↦ by
      rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      simp only [sub_zero, zero_mul, zero_div, TauCeti.qPochhammer_zero_left, mul_one, one_mul]
      rw [mul_pow]; field_simp [ha0, hu_ne k]
    have hsum : Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℕ, TauCeti.qPochhammer a q m * (c * q) ^ m /
        (TauCeti.qPochhammer (a * u k) q m * (1 - a * u k * q ^ m))) Filter.atTop
        (nhds (∑' m : ℕ, TauCeti.qPochhammer a q m * (c * q) ^ m /
          TauCeti.qPochhammer 0 q (m + 1))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun m : ℕ ↦ (Ea / (Lw * (1 / 2))) * ‖c * q‖ ^ m)
        ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left _) (fun m ↦ ?_)
        (Filter.Eventually.of_forall fun k m ↦ ?_)
      · have h1 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (a * u k) q m) Filter.atTop
            (nhds 1) := by simpa [mul_comm] using tendsto_qPochhammer_zero hu_tend a q m
        have h2 : Filter.Tendsto (fun k ↦ 1 - a * u k * q ^ m) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub ((hu_tend.const_mul a).mul_const (q ^ m))
        simpa [TauCeti.qPochhammer_zero_left] using
          ((tendsto_const_nhds (x := TauCeti.qPochhammer a q m * (c * q) ^ m)).div
            (by simpa using h1.mul h2) one_ne_zero).congr fun k ↦ Pi.div_apply _ _ k
      · rw [norm_div, norm_mul, norm_pow, norm_mul (TauCeti.qPochhammer (a * u k) q m)]
        have h1 : ‖TauCeti.qPochhammer a q m‖ ≤ Ea := QCalculus.norm_qPochhammer_le_exp _ hq _
        have h2 : 1 / 2 ≤ ‖1 - a * u k * q ^ m‖ := by
          linarith [norm_one_sub_mul_pow_ge hq (hau_le_half k) m]
        refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity))
          (by positivity) (mul_le_mul (hLw _ (hau_le_half k) m) h2 (by norm_num)
            (norm_nonneg _))).trans_eq (by ring)
    have hpre : Filter.Tendsto (fun k ↦ (u k - c) * a) Filter.atTop (nhds ((0 - a) * c)) := by
      simpa [mul_comm] using (hu_tend.sub_const c).mul_const a
    exact tendsto_nhds_unique (hL_tend.congr h21) ((hpre.mul hsum).congr fun k ↦ (hrew k).symm)
  · obtain ⟨L1b, hL1b_pos, hL1b⟩ := exists_pos_le_norm_one_sub_mul_pow hq hb_ne
    set Ebc := Real.exp (‖b / c‖ / (1 - ‖q‖))
    have hR_sum_tend : Filter.Tendsto
        (fun k : ℕ ↦ ∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * u k / c) q m *
          c ^ m / (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * u k) q m) *
          (a * u k * q ^ m / (1 - a * u k * q ^ m) - b * q ^ m / (1 - b * q ^ m))) Filter.atTop
        (nhds (∑' m : ℕ, (-b) * (TauCeti.qPochhammer a q m * (c * q) ^ m /
          TauCeti.qPochhammer b q (m + 1)))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun m : ℕ ↦ (Ea * Ebc * (1 + ‖b‖ / L1b) / (Lb * Lw)) * ‖c * q‖ ^ m)
        ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left _) (fun m ↦ ?_)
        (Filter.Eventually.of_forall fun k m ↦ ?_)
      · have hp1 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (b * u k / c) q m) Filter.atTop
            (nhds 1) := by
          simpa [show ∀ k, u k * (b / c) = b * u k / c by intro k; ring] using
            tendsto_qPochhammer_zero hu_tend (b / c) q m
        have hp2 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (a * u k) q m) Filter.atTop
            (nhds 1) := by simpa [mul_comm] using tendsto_qPochhammer_zero hu_tend a q m
        have hnum : Filter.Tendsto (fun k ↦ a * u k * q ^ m) Filter.atTop (nhds 0) := by
          simpa using (hu_tend.const_mul a).mul_const (q ^ m)
        have hterm1 : Filter.Tendsto
            (fun k ↦ a * u k * q ^ m / (1 - a * u k * q ^ m) - b * q ^ m / (1 - b * q ^ m))
            Filter.atTop (nhds (-(b * q ^ m / (1 - b * q ^ m)))) := by
          have h0 := hnum.div (by simpa using tendsto_const_nhds.sub hnum) one_ne_zero
          simpa using (h0.congr fun k ↦ Pi.div_apply _ _ k).sub_const _
        have hbm : TauCeti.qPochhammer b q m ≠ 0 :=
          TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hb_ne j
        have hfrac : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer a q m *
            TauCeti.qPochhammer (b * u k / c) q m * c ^ m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * u k) q m)) Filter.atTop
            (nhds (TauCeti.qPochhammer a q m * c ^ m / TauCeti.qPochhammer b q m)) := by
          simpa using (((hp1.const_mul (TauCeti.qPochhammer a q m)).mul_const (c ^ m)).div
            (hp2.const_mul (TauCeti.qPochhammer b q m)) (by simpa using hbm)).congr
            fun k ↦ Pi.div_apply _ _ k
        convert hfrac.mul hterm1 using 1
        rw [TauCeti.qPochhammer_succ, mul_pow]
        field_simp [hbm, sub_ne_zero.mpr (hb_ne m).symm]
      · have hne1 := one_sub_mul_pow_ne_zero hq ((hau_le_half k).trans_lt (by norm_num)) m
        have hrew : TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * u k / c) q m * c ^ m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * u k) q m) *
            (a * u k * q ^ m / (1 - a * u k * q ^ m) - b * q ^ m / (1 - b * q ^ m)) =
            (TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * u k / c) q m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * u k) q m)) *
            ((c * q) ^ m * (a * u k / (1 - a * u k * q ^ m) - b / (1 - b * q ^ m))) := by
          rw [mul_pow]; field_simp [hne1, sub_ne_zero.mpr (hb_ne m).symm]
        have h1 : ‖TauCeti.qPochhammer a q m‖ ≤ Ea := QCalculus.norm_qPochhammer_le_exp _ hq _
        have h2 : ‖TauCeti.qPochhammer (b * u k / c) q m‖ ≤ Ebc := by
          refine norm_qPochhammer_le_exp_of_le hq ?_ m
          have hu1 : ‖u k‖ ≤ 1 := (hu_le_δ k).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          rw [show b * u k / c = (b / c) * u k by ring, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hu1
        have h1au : 1 / 2 ≤ ‖1 - a * u k * q ^ m‖ := by
          linarith [norm_one_sub_mul_pow_ge hq (hau_le_half k) m]
        have hdiff : ‖a * u k / (1 - a * u k * q ^ m) - b / (1 - b * q ^ m)‖ ≤ 1 + ‖b‖ / L1b :=
          (norm_sub_le _ _).trans (add_le_add
            (by rw [norm_div]; exact (div_le_div₀ (by norm_num) (hau_le_half k)
              (by norm_num) h1au).trans (by norm_num))
            (by rw [norm_div]; exact div_le_div₀ (norm_nonneg _) le_rfl hL1b_pos (hL1b m)))
        rw [hrew, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow]
        have hfrac_bd := div_le_div₀ (by positivity)
          (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (mul_pos hLb_pos hLw_pos)
          (mul_le_mul (hLb m) (hLw _ (hau_le_half k) m) hLw_pos.le (norm_nonneg _))
        refine (mul_le_mul hfrac_bd
          (mul_le_mul_of_nonneg_left hdiff (pow_nonneg (norm_nonneg _) _))
          (by positivity) (by positivity)).trans_eq (by ring)
    have hpref : Filter.Tendsto (fun k ↦ (a - b) * (u k - c) / (a * u k - b))
        Filter.atTop (nhds ((a - b) * (-c) / (-b))) := by
      simpa using (((hu_tend.sub_const c).const_mul (a - b)).div
        ((hu_tend.const_mul a).sub_const b)
        (by simpa using neg_ne_zero.mpr hb0)).congr fun k ↦ Pi.div_apply _ _ k
    have hlim := tendsto_nhds_unique (hL_tend.congr h21) (hpref.mul hR_sum_tend)
    rw [tsum_mul_left] at hlim
    rw [hlim, ← mul_assoc,
      show ((a - b) * (-c) / (-b)) * (-b) = (b - a) * c by field_simp [hb0]; ring]

/-- **Section 4.1 `d → 0` limit (`main.tex:645–648`)**: limiting case `d → 0` of `theorem_2_1` with
the `1 / q` prefactor. -/
theorem dixit_maji_d_zero_div_q {a b c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (ha0 : a ≠ 0)
    (hc0 : c ≠ 0) (hq0 : q ≠ 0) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * (-a * c) ^ (n + 1) *
        q ^ ((n + 1) * n / 2) /
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ((b - a) / q) *
        ∑' n : ℕ, TauCeti.qPochhammer a q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer b q (n + 1) := by
  rw [dixit_maji_d_zero hq hcq ha0 hc0 hb_ne, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; rw [pow_succ']; field_simp [hq0]

private lemma dixit_maji_d_zero_at_one {A C q : ℂ} (hq : ‖q‖ < 1) (hCq : ‖C * q‖ < 1)
    (hA0 : A ≠ 0) (hC0 : C ≠ 0) :
    (1 - C * q)⁻¹ *
        ∑' m : ℕ, TauCeti.qPochhammer (q / A) q m * (-A * C) ^ m * q ^ (m * (m + 1) / 2) /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (C * q ^ 2) q m) =
      ∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m / TauCeti.qPochhammer q q m := by
  set ρ : ℝ := (1 + ‖q‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg q]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  set u : ℕ → ℂ := oneAddDivSeq q
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 1) := tendsto_oneAddDivSeq q
  have hu_ne_A : ∀ᶠ k : ℕ in Filter.atTop, u k ≠ A := by
    by_cases hA1 : A = 1
    · exact Filter.Eventually.of_forall fun k ↦ hA1 ▸ oneAddDivSeq_ne_one hq k
    · exact hu_tend.eventually_ne (Ne.symm hA1)
  obtain ⟨Lρ, hLρ_pos, hLρ⟩ := exists_pos_le_norm_qPochhammer_of_norm_le hq hρ0 hρ1
  have hCq2 : ‖C * q ^ 2‖ < 1 := by
    rw [pow_two, ← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt hCq
  obtain ⟨Lcq2, hLcq2_pos, hLcq2⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hCq2)
  have h1Cq : 1 - C * q ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq hCq 0
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (1 - C * q)⁻¹ *
      ∑' m : ℕ, TauCeti.qPochhammer (u k * q / A) q m * (-A * C) ^ m * q ^ (m * (m + 1) / 2) /
        (TauCeti.qPochhammer (u k * q) q m * TauCeti.qPochhammer (C * q ^ 2) q m) =
      ∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m / TauCeti.qPochhammer (u k * q) q m := by
    filter_upwards [hu_ne_A] with k hkA
    have huk_ne : ∀ j : ℕ, u k * q ^ j ≠ 1 := fun j ↦ by
      rcases j with _ | j
      · simpa using oneAddDivSeq_ne_one hq k
      · intro h; have hn := congrArg norm h
        rw [pow_succ', ← mul_assoc, norm_mul, norm_pow, norm_one] at hn
        linarith [(mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (n := j) (norm_nonneg q) hq.le)).trans_lt
            ((norm_oneAddDivSeq_mul_le hq k).trans_lt hρ1)]
    have h41 := dixit_maji_d_zero hq hCq hA0 hC0 huk_ne
    have h1u : 1 - u k ≠ 0 := sub_ne_zero.mpr (oneAddDivSeq_ne_one hq k).symm
    have hL : (∑' m : ℕ, TauCeti.qPochhammer (u k / A) q (m + 1) * (-A * C) ^ (m + 1) *
        q ^ ((m + 1) * m / 2) /
        (TauCeti.qPochhammer (u k) q (m + 1) * TauCeti.qPochhammer (C * q) q (m + 1))) =
        ((u k - A) * C / (1 - u k)) * ((1 - C * q)⁻¹ * ∑' m : ℕ,
        TauCeti.qPochhammer (u k * q / A) q m * (-A * C) ^ m * q ^ (m * (m + 1) / 2) /
        (TauCeti.qPochhammer (u k * q) q m * TauCeti.qPochhammer (C * q ^ 2) q m)) := by
      rw [← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (u k / A), TauCeti.qPochhammer_succ_left (u k),
        TauCeti.qPochhammer_succ_left (C * q), pow_succ', show u k / A * q = u k * q / A by ring,
        show C * q * q = C * q ^ 2 by ring, Nat.mul_comm (m + 1) m]
      field_simp [hA0, h1u, h1Cq]; ring
    have hR : (u k - A) * C * (∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m /
        TauCeti.qPochhammer (u k) q (m + 1)) = ((u k - A) * C / (1 - u k)) *
        ∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m /
          TauCeti.qPochhammer (u k * q) q m := by
      rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (u k)]; field_simp [h1u]
    rw [hL, hR] at h41
    exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hkA) hC0) h1u) h41
  set E_u := Real.exp (1 / ‖A‖ / (1 - ‖q‖))
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℕ, TauCeti.qPochhammer (u k * q / A) q m *
      (-A * C) ^ m * q ^ (m * (m + 1) / 2) /
      (TauCeti.qPochhammer (u k * q) q m * TauCeti.qPochhammer (C * q ^ 2) q m)) Filter.atTop
      (nhds (∑' m : ℕ, TauCeti.qPochhammer (q / A) q m * (-A * C) ^ m * q ^ (m * (m + 1) / 2) /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (C * q ^ 2) q m))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℕ ↦ (E_u / (Lρ * Lcq2)) * ‖A * C‖ ^ m * ‖q‖ ^ (m * (m + 1) / 2))
      ((summable_pow_mul_tri_zero (norm_nonneg q) hq ‖A * C‖ (norm_nonneg _)).mul_left
        (E_u / (Lρ * Lcq2)) |>.congr fun m ↦ by ring)
      (fun m ↦ ?_) (Filter.Eventually.of_forall fun k m ↦ ?_)
    · have h1 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (u k * q / A) q m) Filter.atTop
          (nhds (TauCeti.qPochhammer (q / A) q m)) := by
        simpa [show ∀ k, u k * (q / A) = u k * q / A by intro k; ring] using
          tendsto_qPochhammer_mul hu_tend (q / A) q m
      have h2 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (u k * q) q m) Filter.atTop
          (nhds (TauCeti.qPochhammer q q m)) := by
        simpa using tendsto_qPochhammer_mul hu_tend q q m
      have hden_ne : TauCeti.qPochhammer q q m * TauCeti.qPochhammer (C * q ^ 2) q m ≠ 0 :=
        mul_ne_zero (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m)
          (qPochhammer_ne_zero_of_norm_lt_one hq hCq2 m)
      exact (((h1.mul_const ((-A * C) ^ m)).mul_const (q ^ (m * (m + 1) / 2))).div
        (h2.mul_const _) hden_ne).congr fun k ↦ Pi.div_apply _ _ k
    · have huA : ‖u k * q / A‖ ≤ 1 / ‖A‖ := by
        rw [norm_div]
        exact div_le_div_of_nonneg_right
          ((norm_oneAddDivSeq_mul_le hq k).trans hρ1.le) (norm_nonneg A)
      have h1 : ‖TauCeti.qPochhammer (u k * q / A) q m‖ ≤ E_u :=
        norm_qPochhammer_le_exp_of_le hq huA m
      rw [norm_div, norm_mul, norm_mul, norm_mul (TauCeti.qPochhammer (u k * q) _ _), norm_pow,
        show -A * C = -(A * C) by ring, norm_neg, norm_pow]
      refine (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
          (by positivity)) (mul_pos hLρ_pos hLcq2_pos)
        (mul_le_mul (hLρ _ (norm_oneAddDivSeq_mul_le hq k) m) (hLcq2 m) hLcq2_pos.le
          (norm_nonneg _))).trans_eq (by ring)
  set EA := Real.exp (‖A‖ / (1 - ‖q‖))
  have hR_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m /
      TauCeti.qPochhammer (u k * q) q m) Filter.atTop
      (nhds (∑' m : ℕ, TauCeti.qPochhammer A q m * (C * q) ^ m / TauCeti.qPochhammer q q m)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℕ ↦ (EA / Lρ) * ‖C * q‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg _) hCq).mul_left _) (fun m ↦ ?_)
      (Filter.Eventually.of_forall fun k m ↦ ?_)
    · have h2 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (u k * q) q m) Filter.atTop
          (nhds (TauCeti.qPochhammer q q m)) := by
        simpa using tendsto_qPochhammer_mul hu_tend q q m
      exact (tendsto_const_nhds.div h2
        (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m)).congr fun k ↦ Pi.div_apply _ _ k
    · rw [norm_div, norm_mul, norm_pow]
      have h1 : ‖TauCeti.qPochhammer A q m‖ ≤ EA := QCalculus.norm_qPochhammer_le_exp _ hq _
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) hLρ_pos
        (hLρ _ (norm_oneAddDivSeq_mul_le hq k) m)).trans_eq (by ring)
  exact tendsto_nhds_unique ((hL_tend.const_mul (1 - C * q)⁻¹).congr' hev) hR_tend

/-- **Entry 1 (`(1.1)`), first proof**: derived from `dixit_maji_d_zero` and
Cauchy's $q$-binomial theorem `qBinomial_tsum` for `‖b‖ < 1`. -/
theorem entry_1_proof1 {a b q : ℂ} (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (ha0 : a ≠ 0) :
    TauCeti.qPochhammerInf (-a * q) q / TauCeti.qPochhammerInf (b * q) q =
      ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [mul_zero, mul_zero, TauCeti.qPochhammerInf_zero_left, div_one]; symm
    rw [tsum_eq_single 0]; · simp
    · intro n hn; rcases n with _ | m; · contradiction
      · have hpos : (m + 1) * (m + 1 + 1) / 2 ≠ 0 :=
          (Nat.div_pos (by nlinarith) (by norm_num)).ne'
        simp [zero_pow hpos]
  by_cases hb0 : b = 0
  · subst hb0; simpa [TauCeti.qPochhammerInf_zero_left, TauCeti.qPochhammer_zero_left] using
      (euler_qPochhammerInf_alt (-a) hq).symm
  have h41 := dixit_maji_d_zero_at_one (A := -a * q / b) (C := b / q) hq
    (by simpa [div_mul_cancel₀ _ hq0] using hb)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha0) hq0) hb0) (div_ne_zero hb0 hq0)
  have hqb := qBinomial_tsum (-a * q / b) hq hb
  rw [show b / q * q = b by field_simp [hq0], show b / q * q ^ 2 = b * q by field_simp [hq0],
    show q / (-a * q / b) = -b / a by field_simp [ha0, hb0, hq0],
    show -(-a * q / b) * (b / q) = a by field_simp [hb0, hq0]] at h41
  rw [show -a * q / b * b = -a * q by field_simp [hb0]] at hqb
  have hR_eq : (∑' m : ℕ, TauCeti.qPochhammer (-a * q / b) q m * b ^ m /
      TauCeti.qPochhammer q q m) =
      TauCeti.qPochhammerInf (-a * q) q / TauCeti.qPochhammerInf b q := by
    rw [← hqb]; exact tsum_congr fun m ↦ by ring
  rw [hR_eq, TauCeti.qPochhammerInf_eq_mul_shift hq b] at h41
  have h1b : 1 - b ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq hb 0
  have hmul := congrArg ((1 - b) * ·) h41
  rw [← mul_assoc, mul_inv_cancel₀ h1b, one_mul, mul_div_assoc', mul_div_mul_left _ _ h1b] at hmul
  exact hmul.symm

/-- **Entry 1 (`(1.1)`), alternate proof**: derived from `theorem_2_2` (`(2.2)`) at `z = 1`,
`d = -a`, `c = b` and `qBinomial_tsum` for `‖b * q‖ < 1`. -/
theorem entry_1_proof2 {a b q : ℂ} (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1) (ha0 : a ≠ 0) :
    TauCeti.qPochhammerInf (-a * q) q / TauCeti.qPochhammerInf (b * q) q =
      ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) := by
  by_cases hb0 : b = 0
  · subst hb0; simpa [TauCeti.qPochhammerInf_zero_left, TauCeti.qPochhammer_zero_left] using
      (euler_qPochhammerInf_alt (-a) hq).symm
  have hz_ne : ∀ k : ℕ, 1 ≤ k → 1 - (1 : ℂ) * q ^ k ≠ 0 := fun k hk ↦ by
    rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
    rw [one_mul, pow_succ']; exact one_sub_mul_pow_ne_zero hq hq j
  have h22 := theorem_2_2 (c := b) (d := -a) (q := q) (z := 1) hq hbq hb0
    (neg_ne_zero.mpr ha0) hz_ne
  have hL_rew : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * TauCeti.qPochhammer (b / -a) q (n + 1) *
      (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer (1 * q) q (n + 1) * TauCeti.qPochhammer (b * q) q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q (n + 1) * a ^ (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (b * q) q (n + 1)) :=
    tsum_congr fun n ↦ by
      rw [one_mul, show b / -a = -b / a by ring,
        show (-1 : ℂ) ^ (n + 1) * TauCeti.qPochhammer (-b / a) q (n + 1) * (-a) ^ (n + 1) =
          TauCeti.qPochhammer (-b / a) q (n + 1) * ((-1 : ℂ) * (-a)) ^ (n + 1) by
          rw [mul_pow]; ring, show (-1 : ℂ) * (-a) = a by ring]
  have hR_rew : (1 * (b - -a) / b) * (∑' n : ℕ, TauCeti.qPochhammer (1 * -a * q / b) q n *
      (b * q) ^ (n + 1) / TauCeti.qPochhammer (1 * q) q (n + 1)) =
      ∑' n : ℕ, TauCeti.qPochhammer (-a / b) q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        (b * q) ^ (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; simp only [one_mul]
    rw [TauCeti.qPochhammer_succ_left (-a / b), show -a / b * q = -a * q / b by ring,
      show 1 - -a / b = (b - -a) / b by field_simp [hb0]]; ring
  rw [hL_rew, hR_rew] at h22
  have hsum_R : Summable fun n : ℕ ↦ TauCeti.qPochhammer (-b / a) q n * a ^ n *
      q ^ (n * (n + 1) / 2) / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) := by
    obtain ⟨Lq, hLq_pos, hLq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
    obtain ⟨Lbq, hLbq_pos, hLbq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hbq)
    set E := Real.exp (‖-b / a‖ / (1 - ‖q‖))
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_pow_mul_tri_zero (norm_nonneg q) hq ‖a‖ (norm_nonneg a)).mul_left
        (E / (Lq * Lbq)))).of_norm
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖TauCeti.qPochhammer (-b / a) q n‖ ≤ E := QCalculus.norm_qPochhammer_le_exp _ hq _
    refine (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
      (mul_pos hLq_pos hLbq_pos)
      (mul_le_mul (hLq n) (hLbq n) hLbq_pos.le (norm_nonneg _))).trans_eq (by ring)
  have hsum_L := QCalculus.summable_qBinomial_term (-a / b) hq hbq
  have hqbin := qBinomial_tsum (-a / b) hq hbq
  rw [show -a / b * (b * q) = -a * q by field_simp [hb0]] at hqbin
  calc TauCeti.qPochhammerInf (-a * q) q / TauCeti.qPochhammerInf (b * q) q
      = 1 + ∑' n : ℕ, TauCeti.qPochhammer (-a / b) q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          (b * q) ^ (n + 1) := by rw [← hqbin, hsum_L.tsum_eq_zero_add]; simp
    _ = 1 + ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q (n + 1) * a ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (b * q) q (n + 1)) := by rw [h22]
    _ = ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) := by
        rw [hsum_R.tsum_eq_zero_add]; simp

/-- **Entry 1 (`(1.1)`)**: full-domain analytic continuation of `entry_1_proof2` to all
`a ≠ 0` and `b` satisfying `1 - b * q ^ k ≠ 0` for `1 ≤ k`. -/
theorem entry_1 {a b q : ℂ} (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hb : ∀ k : ℕ, 1 ≤ k → 1 - b * q ^ k ≠ 0) :
    TauCeti.qPochhammerInf (-a * q) q / TauCeti.qPochhammerInf (b * q) q =
      ∑' n : ℕ, TauCeti.qPochhammer (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) := by
  by_cases hbq : ‖b * q‖ < 1
  · exact entry_1_proof2 hq hbq ha0
  have hq0 : q ≠ 0 := fun hq' ↦ by rw [hq', mul_zero, norm_zero] at hbq; exact hbq one_pos
  have hqnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set R : ℝ := ‖b‖ + 1
  set r : ℝ := min R (1 / (2 * ‖q‖))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  let f : ℕ → ℂ → ℂ := fun n w ↦ TauCeti.qPochhammer (-w / a) q n * a ^ n *
    q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (w * q ^ (n + 1)) q
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, f n w
  let G : ℂ → ℂ := fun _ ↦ TauCeti.qPochhammerInf (-a * q) q
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) (Metric.ball 0 R) := fun n ↦ by
    have hd1 : Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammer (-w / a) q n :=
      differentiable_qPochhammer q n (by fun_prop)
    have hd2 : Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammerInf (w * q ^ (n + 1)) q :=
      (TauCeti.differentiable_qPochhammerInf_left hq).comp (by fun_prop)
    exact (by fun_prop : Differentiable ℂ (f n)).differentiableOn
  set E1 := Real.exp ((R / ‖a‖) / (1 - ‖q‖))
  set E2 := (1 + R) * Real.exp (R / (1 - ‖q‖))
  set M : ℕ → ℝ := fun n ↦ (E1 * E2 / Lq) * ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2)
  have hM_sum : Summable M := ((summable_pow_mul_tri_zero (norm_nonneg q) hq ‖a‖
    (norm_nonneg a)).mul_left (E1 * E2 / Lq)).congr fun n ↦ by dsimp only [M]; ring
  have hM_bd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f n w‖ ≤ M n := fun n w hw ↦ by
    have hwR : ‖w‖ ≤ R := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
    have h1 : ‖TauCeti.qPochhammer (-w / a) q n‖ ≤ E1 :=
      norm_qPochhammer_le_exp_of_le hq (by rw [norm_div, norm_neg]; gcongr) n
    have hwqn : ‖w * q ^ (n + 1)‖ ≤ R := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hwR
    have h2 : ‖TauCeti.qPochhammerInf (w * q ^ (n + 1)) q‖ ≤ E2 :=
      (TauCeti.norm_qPochhammerInf_le hq _).trans (mul_le_mul
        ((norm_sub_le 1 _).trans (by rw [norm_one]; linarith))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hwqn) (sub_pos.mpr hq).le))
        (by positivity) (by positivity))
    dsimp only [f]; rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    refine (mul_le_mul (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
      hLq_pos (hLq n)) h2 (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 R) :=
    differentiableOn_tsum_of_dominated Metric.isOpen_ball hM_sum hf_diff hM_bd
  have hfac : ∀ w : ℂ, (∀ k : ℕ, 1 ≤ k → 1 - w * q ^ k ≠ 0) →
      F w = TauCeti.qPochhammerInf (w * q) q *
        ∑' n : ℕ, TauCeti.qPochhammer (-w / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (w * q) q n) := fun w hw ↦ by
    dsimp only [F]; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hw_ne : ∀ k < n, w * q ^ (k + 1) ≠ 1 := fun k _ h1 ↦
      hw (k + 1) (by omega) (by rw [h1, sub_self])
    have hwqn : TauCeti.qPochhammer (w * q) q n ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦ by
        rw [mul_assoc, ← pow_succ']; exact hw_ne k hk
    dsimp only [f]; rw [← qPochhammerInf_mul_div_qPochhammer hq n hw_ne]; field_simp [hwqn]
  have heq_small : ∀ w ∈ Metric.ball (0 : ℂ) r, F w = G w := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwq : ‖w * q‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖q‖ < (1 / (2 * ‖q‖)) * ‖q‖ :=
            mul_lt_mul_of_pos_right (hw.trans_le (min_le_right _ _)) hqnorm_pos
        _ = 1 / 2 := by field_simp [hqnorm_pos.ne']
        _ < 1 := by norm_num
    have hw_ne : ∀ k : ℕ, 1 ≤ k → 1 - w * q ^ k ≠ 0 := fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
      rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hwq j
    rw [hfac w hw_ne, ← entry_1_proof2 hq hwq ha0]
    dsimp only [G]; exact mul_div_cancel₀ _ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hwq)
  have heq_b := eqOn_ball_of_eqOn_small_ball hr_pos (min_le_left _ _) hF_diff
    (differentiableOn_const _) heq_small b (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hinf_b : TauCeti.qPochhammerInf (b * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      rw [mul_assoc, ← pow_succ'] at hk; exact hb (k + 1) (by omega) (by rw [hk, sub_self])
  rw [hfac b hb] at heq_b
  exact (div_eq_iff hinf_b).mpr (heq_b.symm.trans (mul_comm _ _))

/-! ### Section 1: Ramanujan's Entries 3, 4, 5 and Kluyver's Identity -/

/-- **Entry 3 (`(1.3)`)**: valid for `‖q‖ < 1`, `‖a‖ < 1`, `‖b‖ < 1`, and `a ≠ 0`. -/
theorem entry_3 {a b q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ha0 : a ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) =
      ∑' n : ℕ, (a ^ (n + 1) - b ^ (n + 1)) / (1 - q ^ (n + 1)) := by
  have h11 := theorem_1_1_second (a := a) (b := b) (c := 1) (q := q) hq ha
    (by simpa using hq) ha0 (by simpa using hb)
  simp only [one_mul, div_one, div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hb)]
    at h11
  rw [h11, tsum_eq_single 0]
  · simp
  · intro n hn; rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
    simp [TauCeti.qPochhammer_one_left_succ]

/-- **Entry 4 (`(1.4)`)**: limiting case `a → 0`, `b = a * q` of `entry_3` for `‖q‖ < 1` and
`‖a * q‖ < 1`. -/
theorem entry_4 {a q : ℂ} (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1))) =
      ∑' n : ℕ, (a * q) ^ (n + 1) / (1 - q ^ (n + 1)) := by
  obtain ⟨Laq, hLaq_pos, hLaq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq haq)
  obtain ⟨C0, δ0, _, hδ0_pos, hprod_bd⟩ :=
    prod_sub_pow_bound hq (B := 1 / 2) (by norm_num) (by norm_num)
  set δ : ℝ := min δ0 (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ0_pos (by norm_num)
  set u : ℕ → ℂ := posDivSeq δ
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_posDivSeq δ
  have hu_le : ∀ k : ℕ, ‖u k‖ ≤ 1 / 2 :=
    fun k ↦ (norm_posDivSeq_le hδ_pos k).trans (min_le_right _ _)
  have hu_le_δ0 : ∀ k : ℕ, ‖u k‖ ≤ δ0 :=
    fun k ↦ (norm_posDivSeq_le hδ_pos k).trans (min_le_left _ _)
  have h3 : ∀ k : ℕ, (∑' n : ℕ, -((∏ j ∈ Finset.range (n + 1), (u k - (a * q) * q ^ j)) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1)))) =
      ∑' n : ℕ, ((a * q) ^ (n + 1) - (u k) ^ (n + 1)) / (1 - q ^ (n + 1)) := fun k ↦ by
    have hneg := congrArg Neg.neg
      (entry_3 hq ((hu_le k).trans_lt (by norm_num)) haq (posDivSeq_ne_zero hδ_pos k))
    rw [← tsum_neg, ← tsum_neg] at hneg
    refine (tsum_congr fun n ↦ ?_).trans (hneg.trans (tsum_congr fun n ↦ by ring))
    rw [← qPochhammer_div_mul_pow (posDivSeq_ne_zero hδ_pos k) (n + 1)]
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, -((∏ j ∈ Finset.range (n + 1),
      (u k - (a * q) * q ^ j)) / ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1))))
      Filter.atTop (nhds (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (C0 / ((1 - ‖q‖) * Laq)) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left _) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hp := tendsto_prod_sub_mul_pow hu_tend (a * q) q (n + 1)
      have hlim_eq : -((-(a * q)) ^ (n + 1) * q ^ ((n + 1).choose 2)) =
          (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) := by
        rw [neg_eq_neg_one_mul (a * q), mul_pow, mul_pow, pow_succ (-1 : ℂ) n,
          ← choose_two_add_self (n + 1), pow_add]; ring
      simpa only [neg_div, hlim_eq] using
        (hp.neg.div_const ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1)))
    · rw [norm_neg, norm_div, norm_mul]
      refine (div_le_div₀ (by positivity) (hprod_bd (hu_le_δ0 k) haq.le (n + 1))
        (mul_pos (sub_pos.mpr hq) hLaq_pos)
        (mul_le_mul (norm_one_sub_pow_succ_ge hq n) (hLaq (n + 1)) hLaq_pos.le
          (norm_nonneg _))).trans_eq (by rw [pow_succ']; ring)
  have hR_tend : Filter.Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ, ((a * q) ^ (n + 1) - (u k) ^ (n + 1)) / (1 - q ^ (n + 1)))
      Filter.atTop (nhds (∑' n : ℕ, (a * q) ^ (n + 1) / (1 - q ^ (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (‖a * q‖ * ‖a * q‖ ^ n + (1 / 2 : ℝ) * (1 / 2) ^ n) / (1 - ‖q‖))
      ((((summable_geometric_of_lt_one (norm_nonneg _) haq).mul_left ‖a * q‖).add
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (1 / 2 : ℝ))).div_const (1 - ‖q‖))
      (fun n ↦ by
        simpa using ((tendsto_const_nhds (x := (a * q) ^ (n + 1))).sub
          (hu_tend.pow (n + 1))).div_const (1 - q ^ (n + 1)))
      (Filter.Eventually.of_forall fun k n ↦ by
        rw [norm_div]
        refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans ?_)
          (sub_pos.mpr hq) (norm_one_sub_pow_succ_ge hq n)
        rw [norm_pow, norm_pow, pow_succ', pow_succ']; gcongr <;> exact hu_le k)
  exact tendsto_nhds_unique (hL_tend.congr h3) hR_tend

/-- **Kluyver's identity (`(1.6)`)**: special case `a = 1` of `entry_4` for `‖q‖ < 1`. -/
theorem kluyver_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) := by
  simpa using entry_4 (a := 1) hq (by simpa using hq)

/-- **Entry 5 (`(1.5)`)**: limiting case `b → a` of `entry_3` for `‖q‖ < 1` and `‖a‖ < 1`. -/
theorem entry_5 {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    (∑' n : ℕ, a ^ (n + 1) * TauCeti.qPochhammer q q n /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer a q (n + 1))) =
      ∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) / (1 - q ^ (n + 1)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  obtain ⟨La, hLa_pos, hLa⟩ := exists_pos_le_norm_qPochhammer_of_norm_le hq (norm_nonneg a) ha
  set v : ℕ → ℂ := fun k ↦ (((k + 2 : ℝ)⁻¹ : ℝ) : ℂ)
  set w : ℕ → ℂ := fun k ↦ 1 - v k
  have hv_ne : ∀ k : ℕ, v k ≠ 0 :=
    fun k ↦ Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have hw_norm_le : ∀ k : ℕ, ‖w k‖ ≤ 1 := fun k ↦ by
    rw [show w k = ((1 - (k + 2 : ℝ)⁻¹ : ℝ) : ℂ) by dsimp only [w, v]; push_cast; rfl,
      Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))]
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 2)]
  have hw_tend : Filter.Tendsto w Filter.atTop (nhds 1) := by
    have hreal : Filter.Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [w, v, Function.comp_def] using
      tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 0).comp hreal)
  have haw_norm : ∀ k : ℕ, ‖a * w k‖ < 1 := fun k ↦ by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg a) (hw_norm_le k)).trans_lt ha
  have haw_le : ∀ k : ℕ, ‖a * w k‖ ≤ ‖a‖ := fun k ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg a) (hw_norm_le k)
  have h3 : ∀ k : ℕ, (∑' n : ℕ, TauCeti.qPochhammer (w k * q) q n * a ^ (n + 1) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * w k) q (n + 1))) =
      ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), (w k) ^ j) * a ^ (n + 1) / (1 - q ^ (n + 1)) :=
    fun k ↦ by
      have h := entry_3 hq ha (haw_norm k) ha0
      have hL : (∑' n : ℕ, TauCeti.qPochhammer (a * w k / a) q (n + 1) * a ^ (n + 1) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * w k) q (n + 1))) = v k *
          ∑' n : ℕ, TauCeti.qPochhammer (w k * q) q n * a ^ (n + 1) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * w k) q (n + 1)) := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        rw [mul_div_cancel_left₀ _ ha0, TauCeti.qPochhammer_succ_left,
          show 1 - w k = v k by dsimp only [w]; ring]; ring
      have hR : (∑' n : ℕ, (a ^ (n + 1) - (a * w k) ^ (n + 1)) / (1 - q ^ (n + 1))) = v k *
          ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), (w k) ^ j) * a ^ (n + 1) /
            (1 - q ^ (n + 1)) := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        have hg := geom_sum_mul_neg (w k) (n + 1)
        rw [show 1 - w k = v k by dsimp only [w]; ring] at hg
        rw [mul_pow, show a ^ (n + 1) - a ^ (n + 1) * (w k) ^ (n + 1) =
          a ^ (n + 1) * (1 - (w k) ^ (n + 1)) by ring, ← hg]; ring
      rw [hL, hR] at h; exact mul_left_cancel₀ (hv_ne k) h
  set Eq := Real.exp (‖q‖ / (1 - ‖q‖))
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, TauCeti.qPochhammer (w k * q) q n *
      a ^ (n + 1) / ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * w k) q (n + 1))) Filter.atTop
      (nhds (∑' n : ℕ, a ^ (n + 1) * TauCeti.qPochhammer q q n /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer a q (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (Eq * ‖a‖ / ((1 - ‖q‖) * La)) * ‖a‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left _) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have h1 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (w k * q) q n) Filter.atTop
          (nhds (TauCeti.qPochhammer q q n)) := by
        simpa using tendsto_qPochhammer_mul hw_tend q q n
      have h2 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (a * w k) q (n + 1)) Filter.atTop
          (nhds (TauCeti.qPochhammer a q (n + 1))) := by
        simpa [mul_comm] using tendsto_qPochhammer_mul hw_tend a q (n + 1)
      have hden : (1 - q ^ (n + 1)) * TauCeti.qPochhammer a q (n + 1) ≠ 0 := mul_ne_zero
        (by simpa [pow_succ'] using one_sub_mul_pow_ne_zero hq hq n)
        (qPochhammer_ne_zero_of_norm_lt_one hq ha (n + 1))
      simpa [mul_comm (TauCeti.qPochhammer q q n) (a ^ (n + 1))] using
        (((h1.mul_const (a ^ (n + 1))).div (h2.const_mul _) hden).congr
          fun k ↦ Pi.div_apply _ _ k)
    · have h1 : ‖TauCeti.qPochhammer (w k * q) q n‖ ≤ Eq := norm_qPochhammer_le_exp_of_le hq
        (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg q) (hw_norm_le k)) n
      rw [norm_div, norm_mul, norm_mul, norm_pow, pow_succ']
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_pos (sub_pos.mpr hq) hLa_pos)
        (mul_le_mul (norm_one_sub_pow_succ_ge hq n) (hLa _ (haw_le k) _)
          hLa_pos.le (norm_nonneg _))).trans_eq (by ring)
  have hR_tend : Filter.Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), (w k) ^ j) * a ^ (n + 1) /
        (1 - q ^ (n + 1)))
      Filter.atTop (nhds (∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) / (1 - q ^ (n + 1)))) := by
    have hsum_bd : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖a‖ ^ (n + 1) / (1 - ‖q‖) :=
      (((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (r := ‖a‖) 1
        (by simpa [Real.norm_of_nonneg (norm_nonneg a)] using ha))).congr fun n ↦ by
        simp [pow_one]).div_const (1 - ‖q‖)
    refine tendsto_tsum_of_dominated_convergence hsum_bd (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hs : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range (n + 1), (w k) ^ j)
          Filter.atTop (nhds (n + 1 : ℂ)) := by
        simpa using tendsto_finsetSum (Finset.range (n + 1)) fun j _ ↦ hw_tend.pow j
      exact (hs.mul_const (a ^ (n + 1))).div_const (1 - q ^ (n + 1))
    · have hsum_le : ‖∑ j ∈ Finset.range (n + 1), (w k) ^ j‖ ≤ ((n + 1 : ℕ) : ℝ) :=
        (norm_sum_le _ _).trans <| by
          simpa using Finset.sum_le_card_nsmul (Finset.range (n + 1)) (fun j ↦ ‖(w k) ^ j‖) 1
            fun j _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw_norm_le k)
      rw [norm_div, norm_mul, norm_pow]
      exact div_le_div₀ (by positivity) (by gcongr) (sub_pos.mpr hq)
        (norm_one_sub_pow_succ_ge hq n)
  exact tendsto_nhds_unique (hL_tend.congr h3) hR_tend

/-! ### Section 1 Convergence Bounds: Necessity Counterexamples -/

/-- **Convergence necessity for Entry 3 (`(1.3)`)**: without `‖a‖ < 1` and `‖b‖ < 1`, the RHS of
`entry_3` diverges and the `tsum` equality fails (`a = 1 / 2`, `b = 2`, `q = 0`). -/
theorem entry_3_diverges_without_norm_bounds :
    ∃ a b q : ℂ, ‖q‖ < 1 ∧ a ≠ 0 ∧ (∀ n : ℕ, 1 - b * q ^ n ≠ 0) ∧
      ¬ Summable (fun n : ℕ ↦ (a ^ (n + 1) - b ^ (n + 1)) / (1 - q ^ (n + 1))) ∧
      (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) ≠
        ∑' n : ℕ, (a ^ (n + 1) - b ^ (n + 1)) / (1 - q ^ (n + 1)) := by
  have hns : ¬ Summable (fun n : ℕ ↦ ((1 / 2 : ℂ) ^ (n + 1) - (2 : ℂ) ^ (n + 1)) /
      (1 - (0 : ℂ) ^ (n + 1))) := by
    refine not_summable_of_le_norm (c := 1) one_pos fun n ↦ ?_
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_one]
    have htri : ‖(2 : ℂ) ^ (n + 1)‖ - ‖(1 / 2 : ℂ) ^ (n + 1)‖ ≤
        ‖(1 / 2 : ℂ) ^ (n + 1) - (2 : ℂ) ^ (n + 1)‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le ((2 : ℂ) ^ (n + 1)) ((1 / 2 : ℂ) ^ (n + 1))
    have h1 : (2 : ℝ) ≤ ‖(2 : ℂ) ^ (n + 1)‖ := by
      rw [norm_pow, Complex.norm_ofNat]; exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    have h2 : ‖(1 / 2 : ℂ) ^ (n + 1)‖ ≤ 1 / 2 := by
      rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    linarith
  refine ⟨1 / 2, 2, 0, by norm_num, by norm_num, fun n ↦ ?_, hns, ?_⟩
  · cases n with | zero => norm_num | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  · rw [tsum_eq_zero_of_not_summable hns]
    have hterm : (fun n : ℕ ↦ TauCeti.qPochhammer ((2 : ℂ) / (1 / 2)) 0 (n + 1) *
        (1 / 2 : ℂ) ^ (n + 1) / ((1 - (0 : ℂ) ^ (n + 1)) * TauCeti.qPochhammer 2 0 (n + 1))) =
        fun n : ℕ ↦ (3 / 2 : ℂ) * (1 / 2 : ℂ) ^ n := by
      ext n; simp only [TauCeti.qPochhammer_zero_right_succ, zero_pow (Nat.succ_ne_zero n),
        sub_zero, one_mul, pow_succ']; ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num

/-- **Convergence necessity for Entry 4 (`(1.4)`)**: without `‖a * q‖ < 1`, the RHS of `entry_4`
diverges and the `tsum` equality fails (`a = 24`, `q = 1 / 16`). -/
theorem entry_4_diverges_without_norm_bound :
    ∃ a q : ℂ, ‖q‖ < 1 ∧ (∀ k : ℕ, 1 ≤ k → 1 - a * q ^ k ≠ 0) ∧
      ¬ Summable (fun n : ℕ ↦ (a * q) ^ (n + 1) / (1 - q ^ (n + 1))) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q) q (n + 1))) ≠
        ∑' n : ℕ, (a * q) ^ (n + 1) / (1 - q ^ (n + 1)) := by
  have hne_fn : ∀ k : ℕ, 1 ≤ k → 1 - (24 : ℂ) * (1 / 16 : ℂ) ^ k ≠ 0 := fun k hk ↦ by
    rw [show 1 - (24 : ℂ) * (1 / 16 : ℂ) ^ k = ((1 - 24 * (1 / 16 : ℝ) ^ k : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_ne_zero]
    rcases Nat.exists_eq_add_of_le' hk with ⟨_ | m, rfl⟩
    · norm_num
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
        (by omega : 2 ≤ m + 1 + 1)
      linarith
  have hns : ¬ Summable (fun n : ℕ ↦ ((24 : ℂ) * (1 / 16)) ^ (n + 1) /
      (1 - (1 / 16 : ℂ) ^ (n + 1))) := by
    refine not_summable_of_le_norm (c := 3 / 4) (by norm_num) fun n ↦ ?_
    rw [norm_div, norm_pow, show (24 : ℂ) * (1 / 16) = (3 / 2 : ℂ) by norm_num,
      show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    have hden_pos : 0 < ‖1 - (1 / 16 : ℂ) ^ (n + 1)‖ := by
      have h := norm_one_sub_pow_succ_ge (q := (1 / 16 : ℂ)) (by norm_num) n
      rw [show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num] at h; linarith
    have hden_le : ‖1 - (1 / 16 : ℂ) ^ (n + 1)‖ ≤ 2 := by
      have h1 : ‖(1 / 16 : ℂ) ^ (n + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by norm_num)
      linarith [norm_sub_le (1 : ℂ) ((1 / 16 : ℂ) ^ (n + 1)), norm_one (α := ℂ)]
    calc (3 / 4 : ℝ) = (3 / 2) / 2 := by norm_num
      _ ≤ _ := div_le_div₀ (by positivity) (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n))
          hden_pos hden_le
  refine ⟨24, 1 / 16, by norm_num, hne_fn, hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns]
  let f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * 24 ^ (n + 1) *
    (1 / 16 : ℂ) ^ ((n + 1) * (n + 2) / 2) /
    ((1 - (1 / 16 : ℂ) ^ (n + 1)) * TauCeti.qPochhammer (24 * (1 / 16)) (1 / 16) (n + 1))
  have hf0 : ‖f 0‖ = 16 / 5 := by
    have hval : f 0 = ((-16 / 5 : ℝ) : ℂ) := by
      dsimp only [f]; simp [TauCeti.qPochhammer_one]; norm_num
    rw [hval, Complex.norm_real]; norm_num
  have htail_bd : ∀ m : ℕ, ‖f (m + 1)‖ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hpoch : (9 / 20 : ℝ) ≤ ‖TauCeti.qPochhammer ((24 : ℂ) * (1 / 16)) (1 / 16) (m + 2)‖ := by
      rw [show (24 : ℂ) * (1 / 16) = (3 / 2 : ℂ) by norm_num, TauCeti.qPochhammer_succ_left,
        norm_mul, show ‖1 - (3 / 2 : ℂ)‖ = 1 / 2 by
          rw [show (1 - (3 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
          norm_num]
      have hrew : TauCeti.qPochhammer ((3 / 2 : ℂ) * (1 / 16)) (1 / 16) (m + 1) =
          ((∏ j ∈ Finset.range (m + 1), (1 - (3 / 32 : ℝ) * (1 / 16 : ℝ) ^ j) : ℝ) : ℂ) := by
        rw [TauCeti.qPochhammer_def]; push_cast; exact Finset.prod_congr rfl fun _ _ ↦ by norm_num
      have hx1 : ∀ j : ℕ, (3 / 32 : ℝ) * (1 / 16 : ℝ) ^ j ≤ 1 := fun j ↦
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans
          (by norm_num)
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx1 j))]
      have hw := weierstrass_prod_ge (x := fun j ↦ (3 / 32 : ℝ) * (1 / 16 : ℝ) ^ j)
        (fun _ ↦ by positivity) hx1 (m + 1)
      have hsum : ∑ j ∈ Finset.range (m + 1), (3 / 32 : ℝ) * (1 / 16 : ℝ) ^ j ≤ 1 / 10 := by
        have hg := geom_sum_mul_neg (1 / 16 : ℝ) (m + 1); rw [← Finset.mul_sum]
        nlinarith [show (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (m + 1) by positivity]
      linarith
    have h1q : (15 / 16 : ℝ) ≤ ‖1 - (1 / 16 : ℂ) ^ (m + 2)‖ := by
      have h := norm_one_sub_pow_succ_ge (q := (1 / 16 : ℂ)) (by norm_num) (m + 1)
      rw [show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num] at h; linarith
    have hexp : 3 + 2 * m ≤ (m + 2) * (m + 3) / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
    have hnum : ‖(-1 : ℂ) ^ (m + 1) * 24 ^ (m + 2) *
        (1 / 16 : ℂ) ^ ((m + 2) * (m + 3) / 2)‖ ≤ (9 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
        Complex.norm_ofNat, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
      calc (24 : ℝ) ^ (m + 2) * (1 / 16 : ℝ) ^ ((m + 2) * (m + 3) / 2)
          ≤ (24 : ℝ) ^ (m + 2) * (1 / 16 : ℝ) ^ (3 + 2 * m) := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp) (by positivity)
        _ = (9 / 64 : ℝ) * (3 / 32 : ℝ) ^ m := by
            rw [pow_add 24 m 2, pow_add (1 / 16) 3 (2 * m), pow_mul (1 / 16) 2 m,
              show (3 / 32 : ℝ) = 24 * (1 / 16) ^ 2 by norm_num, mul_pow]; ring
        _ ≤ (9 / 64 : ℝ) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
              (by norm_num)
    dsimp only [f]; rw [norm_div, norm_mul (1 - _)]
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul h1q hpoch (by norm_num) (norm_nonneg _))).trans_eq (by ring)
  have hsum_tail : Summable fun m : ℕ ↦ f (m + 1) :=
    Summable.of_norm_bounded ((summable_geometric_two).mul_left (1 / 3 : ℝ)) htail_bd
  intro heq
  rw [((summable_nat_add_iff 1).mp hsum_tail).tsum_eq_zero_add] at heq
  have hbd : ‖∑' m : ℕ, f (m + 1)‖ ≤ 2 / 3 := by
    refine (norm_tsum_le_tsum_norm hsum_tail.norm).trans <|
      (Summable.tsum_le_tsum htail_bd hsum_tail.norm
        ((summable_geometric_two).mul_left (1 / 3 : ℝ))).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith [show ‖f 0‖ ≤ 2 / 3 by rw [eq_neg_of_add_eq_zero_left heq, norm_neg]; exact hbd]

/-- **Convergence necessity for Entry 5 (`(1.5)`)**: without `‖a‖ < 1`, both sides of `entry_5`
diverge (`a = 2`, `q = 0`). -/
theorem entry_5_diverges_without_norm_bound :
    ∃ a q : ℂ, ‖q‖ < 1 ∧ (∀ n : ℕ, 1 - a * q ^ n ≠ 0) ∧
      ¬ Summable (fun n : ℕ ↦ a ^ (n + 1) * TauCeti.qPochhammer q q n /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer a q (n + 1))) ∧
      ¬ Summable (fun n : ℕ ↦ (n + 1 : ℂ) * a ^ (n + 1) / (1 - q ^ (n + 1))) := by
  refine ⟨2, 0, by norm_num, fun n ↦ ?_, ?_, ?_⟩
  · cases n with | zero => norm_num | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  · refine not_summable_of_le_norm (c := 1) one_pos fun n ↦ ?_
    simp only [TauCeti.qPochhammer_zero_left, TauCeti.qPochhammer_zero_right_succ,
      zero_pow (Nat.succ_ne_zero n), sub_zero, one_mul, mul_one, norm_div, norm_pow,
      Complex.norm_ofNat, show ‖(1 - 2 : ℂ)‖ = 1 by norm_num, div_one]
    exact one_le_pow₀ (by norm_num)
  · refine not_summable_of_le_norm (c := 1) one_pos fun n ↦ ?_
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_one, norm_mul, norm_pow,
      Complex.norm_ofNat]
    have h1 : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
      rw [show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos n
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 1)]

end Papers.arxiv_2011_07767
