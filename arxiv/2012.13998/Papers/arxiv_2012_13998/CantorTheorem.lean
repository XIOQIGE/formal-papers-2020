module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Argentieri, "Diophantine sets in
   general are Cantor sets", arXiv:2012.13998, https://arxiv.org/abs/2012.13998. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13998.ConvergentIntervals
public import Papers.arxiv_2012_13998.GapEquivalence
public import Papers.arxiv_2012_13998.Remarks

import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Proposition 1, Remark 2, Corollary 1, Lemma 10, and the Main Cantor Set Theorem

This module completes the proof of the main theorem of Argentieri (`arXiv:2012.13998`): for every
$\tau > (3 + \sqrt{17}) / 2$ and almost every $\gamma > 0$, the $(\gamma, \tau)$-Diophantine set
$D_{\gamma, \tau}$ is a Cantor set (closed, totally disconnected, and perfect) and every open
neighborhood of any $\alpha \in D_{\gamma, \tau}$ intersects $D_{\gamma, \tau}$ in a set of
positive Lebesgue measure.

## Main declarations

- `Papers.arxiv_2012_13998.proposition1_ae_pos_measure_and_accum`: Proposition 1.
- `Papers.arxiv_2012_13998.remark2_ae_tauVal_eq`: Remark 2.
- `Papers.arxiv_2012_13998.corollary1_ae_isolatedType2_eq_empty`: Corollary 1.
- `Papers.arxiv_2012_13998.lemma10_ae_eventually_exists_overlap`: Lemma 10.
- `Papers.arxiv_2012_13998.ae_isolatedPoints_diophantineSet_eq_empty`,
  `Papers.arxiv_2012_13998.main_theorem_ae_isCantorSet`: Main Theorem (Section 1, lines 593–594
  and Section 3, lines 1007–1059).
- `Papers.arxiv_2012_13998.ae_volume_diophantineSet_inter_nhds_pos`: local positive-measure
  theorem (Section 1, lines 597–598).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_13998

/-! ### Helper lemmas connecting `gammaConv` and even/odd convergent gaps -/

private lemma sub_convRat_even_gt_of_lt_gammaConv {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n : ℕ} (hev : Even n) (hlt : γ < gammaConv α τ n) :
    γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hqn_pos : (0 : ℝ) < (α.convergent n).den := Nat.cast_pos.mpr (α.convergent n).pos
  have hconv_lt : convRat α n < α := convRat_even_lt_self hirr hev
  have hnum_lt : ((α.convergent n).num : ℝ) < ((α.convergent n).den : ℝ) * α :=
    (div_lt_iff₀' hqn_pos).mp (by rw [convRat_def] at hconv_lt; exact hconv_lt)
  have hdist_le : Real.distInt (((α.convergent n).den : ℝ) * α) ≤
      |((α.convergent n).den : ℝ) * α - (α.convergent n).num| :=
    Real.distInt_le_abs_sub_int _ _
  have habs_eq : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| =
      ((α.convergent n).den : ℝ) * (α - convRat α n) := by
    rw [convRat_def, mul_sub, mul_div_cancel₀ _ hqn_pos.ne', abs_of_pos (sub_pos.mpr hnum_lt)]
  have hgamma_le : gammaConv α τ n ≤
      ((α.convergent n).den : ℝ) ^ (τ + 1) * (α - convRat α n) := by
    rw [gammaConv_def, Real.rpow_add hqn_pos, Real.rpow_one, mul_assoc, ← habs_eq]
    exact mul_le_mul_of_nonneg_left hdist_le (Real.rpow_nonneg hqn_pos.le _)
  rw [div_lt_iff₀' (Real.rpow_pos_of_pos hqn_pos _)]
  exact hlt.trans_le hgamma_le

private lemma gammaConv_one_sub_succ {α : ℝ} (hIoo : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hirr : Irrational α) (τ : ℝ) (k : ℕ) :
    gammaConv (1 - α) τ (k + 1) = gammaConv α τ k := by
  have hirr1 : Irrational (1 - α) := by
    convert hirr.neg.ratCast_add 1 using 1
    push_cast; ring
  have hden := den_convergent_one_sub_eq hIoo hirr k
  have hnum := num_convergent_one_sub_eq hIoo hirr k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0_eq : gammaConv α τ 0 = α := by
      rw [gammaConv_zero, Real.distInt_def, round_eq,
        (Int.floor_eq_iff (z := 0)).mpr
          ⟨by push_cast; linarith [hIoo.1], by push_cast; linarith [hIoo.2]⟩,
        Int.cast_zero, sub_zero, abs_of_pos hIoo.1]
    rw [gammaConv_eq_rpow_mul_abs_sub hirr1 τ (by omega), h0_eq,
      hden, hnum, Real.convergent_zero,
      (Int.floor_eq_iff (z := 0)).mpr
        ⟨by push_cast; linarith [hIoo.1], by push_cast; linarith [hIoo.2]⟩]
    simp only [Rat.den_ofNat, Rat.num_ofNat, Nat.cast_one, Int.cast_zero, Int.cast_one,
      sub_zero, Real.one_rpow, one_mul]
    rw [show (1 - α) - 1 = -α by ring, abs_neg, abs_of_pos hIoo.1]
  · rw [gammaConv_eq_rpow_mul_abs_sub hirr1 τ (by omega),
      gammaConv_eq_rpow_mul_abs_sub hirr τ hk, hden, hnum]
    congr 1
    push_cast
    rw [show ((α.convergent k).den : ℝ) * (1 - α) -
        (((α.convergent k).den : ℝ) - ((α.convergent k).num : ℝ)) =
      -(((α.convergent k).den : ℝ) * α - ((α.convergent k).num : ℝ)) by ring,
      abs_neg]

private lemma gammaConv_one_sub_even_eq_odd_of_gt_half {α : ℝ}
    (hIoo : α ∈ Ioo (1 / 2 : ℝ) 1) (hirr : Irrational α) (τ : ℝ) (k : ℕ) :
    gammaConv (1 - α) τ (2 * k) = gammaConv α τ (2 * k + 1) := by
  have hβIoo : 1 - α ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hirr1 : Irrational (1 - α) := by
    convert hirr.neg.ratCast_add 1 using 1
    push_cast; ring
  have h := (gammaConv_one_sub_succ hβIoo hirr1 τ (2 * k)).symm
  rwa [sub_sub_cancel] at h

private lemma mem_accumPoints_of_tauVal_lt_of_even_sub {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ) (hlt : tauVal α < τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n) :
    α ∈ accumPoints (diophantineSet γ τ) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hαD : α ∈ diophantineNumbers := mem_diophantineNumbers.mpr
    ⟨max 1 τ, le_max_left _ _, mem_diophantineSetTau.mpr
      ⟨γ, hγ, hα.1, fun q hq ↦ (div_le_div_of_nonneg_left hγ.le
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) (le_max_right _ _))).trans
        (hα.2 q hq)⟩⟩
  let τ' : ℝ := max 1 ((tauVal α + τ) / 2)
  have hτ'_ge1 : 1 ≤ τ' := le_max_left _ _
  have hτ'_gt : tauVal α < τ' :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hτ'_lt : τ' < τ := max_lt (by linarith) (by linarith)
  have hmem' : α ∈ diophantineSetTau τ' :=
    mem_diophantineSetTau_iff_gammaVal_pos.mpr ⟨hα.1, gammaVal_pos_of_tauVal_lt hαD hτ'_gt⟩
  obtain ⟨C, hC, hbig⟩ := (mem_diophantineSetTau_iff_den_convergent_bigO hτ'_ge1 hα.1 hirr).mp hmem'
  have htend0 : Tendsto (fun k : ℕ ↦
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ C * ((α.convergent (2 * k)).den : ℝ) ^ (τ' - τ))
        atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℕ ↦ ((α.convergent (2 * k)).den : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((Real.tendsto_den_convergent hirr).comp
          (StrictMono.tendsto_atTop fun _ _ h ↦ by omega))
      have hrpow := (tendsto_rpow_neg_atTop (by linarith : 0 < τ - τ')).comp hbase
      have heq : (fun k : ℕ ↦ C * ((α.convergent (2 * k)).den : ℝ) ^ (τ' - τ)) =
          fun k : ℕ ↦ C * ((α.convergent (2 * k)).den : ℝ) ^ (-(τ - τ')) := by
        ext k; congr 2; ring
      rw [heq]
      simpa using hrpow.const_mul C
    rw [Metric.tendsto_nhds] at hupper ⊢
    intro ε hε
    filter_upwards [hupper ε hε] with k hk
    rw [Real.dist_eq, sub_zero] at hk ⊢
    have hqn_pos : (0 : ℝ) < (α.convergent (2 * k)).den :=
      Nat.cast_pos.mpr (α.convergent (2 * k)).pos
    have hnn : 0 ≤ ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hqn_pos.le _)
    have hle : ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ ≤
        C * ((α.convergent (2 * k)).den : ℝ) ^ (τ' - τ) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hqn_pos τ)]
      calc ((α.convergent (2 * k + 1)).den : ℝ)
          ≤ C * ((α.convergent (2 * k)).den : ℝ) ^ τ' := hbig (2 * k)
        _ = C * ((α.convergent (2 * k)).den : ℝ) ^ (τ' - τ) *
              ((α.convergent (2 * k)).den : ℝ) ^ τ := by
            rw [mul_assoc, ← Real.rpow_add hqn_pos, sub_add_cancel]
    rw [abs_of_nonneg hnn]
    exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hk)
  have hlim_lt : Filter.limsup (fun k : ℕ ↦
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) atTop <
        1 / γ := by
    rw [htend0.limsup_eq]
    exact div_pos zero_lt_one hγ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (remark1_strong_gap_of_limsup_lt hτ hγ hα hlim_lt)
  refine mem_accumPoints_diophantineSet_of_strong_gap hγ hτ hα h1
    ⟨2 * N₀, fun n hn hev ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hev
  rw [← two_mul]
  exact hN₀ k (by omega)

private lemma mem_accumPoints_of_tauVal_lt_of_gt_gammaConv {γ τ α : ℝ} (hγ : 0 < γ)
    (hτ : 3 < τ) (hα : α ∈ diophantineSet γ τ) (hlt : tauVal α < τ)
    (hgt : (∀ n : ℕ, Even n → γ < gammaConv α τ n) ∨
      (∀ n : ℕ, Odd n → γ < gammaConv α τ n)) :
    α ∈ accumPoints (diophantineSet γ τ) := by
  rcases hgt with heven | hodd
  · exact mem_accumPoints_of_tauVal_lt_of_even_sub hγ hτ hα hlt
      fun n hn ↦ sub_convRat_even_gt_of_lt_gammaConv hγ hα hn (heven n hn)
  · have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
    have hβD : 1 - α ∈ diophantineSet γ τ := (mem_diophantineSet_one_sub_iff γ τ α).mpr hα
    have htau_eq : tauVal (1 - α) = tauVal α := by
      simp only [tauVal_def]; congr 1; ext t; simp only [mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      have h1 := mem_diophantineSetTau_iff_gammaVal_pos (τ := t) (α := 1 - α)
      have h2 := mem_diophantineSetTau_iff_gammaVal_pos (τ := t) (α := α)
      simp only [hβD.1, hα.1, true_and] at h1 h2
      rw [← h1, ← h2, mem_diophantineSetTau, mem_diophantineSetTau]
      simp only [mem_diophantineSet_one_sub_iff]
    rw [← one_sub_mem_accumPoints_diophantineSet_iff]
    refine mem_accumPoints_of_tauVal_lt_of_even_sub hγ hτ hβD (htau_eq ▸ hlt) fun n hev ↦ ?_
    obtain ⟨k, rfl⟩ := hev
    rw [← two_mul]
    rcases lt_trichotomy α (1 / 2 : ℝ) with hlt_half | rfl | hgt_half
    · cases k with
      | zero =>
        simp only [Nat.mul_zero]
        have h0_eq : gammaConv α τ 0 = α := by
          rw [gammaConv_zero, Real.distInt_def, round_eq,
            (Int.floor_eq_iff (z := 0)).mpr
              ⟨by push_cast; linarith [hα.1.1], by push_cast; linarith [hlt_half]⟩,
            Int.cast_zero, sub_zero, abs_of_pos hα.1.1]
        have hγ_le_α : γ ≤ α := h0_eq ▸
          (mem_diophantineSet_iff_le_gammaVal.mp hα).2.trans (gammaVal_le α τ (α.convergent 0).pos)
        have hfl0 : ⌊1 - α⌋ = 0 := (Int.floor_eq_iff (z := 0)).mpr
          ⟨by push_cast; linarith [hα.1.2], by push_cast; linarith [hα.1.1]⟩
        rw [convRat_def, Real.convergent_zero, hfl0]
        simp only [Int.cast_zero, Rat.den_ofNat, Rat.num_ofNat, Nat.cast_one,
          sub_zero, Real.one_rpow, div_one]
        linarith
      | succ j =>
        refine sub_convRat_even_gt_of_lt_gammaConv hγ hβD ⟨j + 1, by omega⟩ ?_
        have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [hidx, gammaConv_one_sub_succ ⟨hα.1.1, hlt_half⟩ hirr τ (2 * j + 1)]
        exact hodd (2 * j + 1) ⟨j, rfl⟩
    · exact False.elim (hirr.ne_rat (1 / 2 : ℚ) (by norm_num))
    · refine sub_convRat_even_gt_of_lt_gammaConv hγ hβD ⟨k, by omega⟩ ?_
      rw [gammaConv_one_sub_even_eq_odd_of_gt_half ⟨hgt_half, hα.1.2⟩ hirr τ k]
      exact hodd (2 * k + 1) ⟨k, rfl⟩

/-! ### Proposition 1 -/

/-- **Proposition 1**: for $\tau > (3 + \sqrt{17}) / 2$ and almost every
$\gamma \in (0, 1/2)$, if $\alpha \in D_{\gamma, \tau}$ satisfies
$\alpha - p_n / q_n > \gamma / q_n^{\tau + 1}$ for all even $n$ and
$p_n / q_n + \gamma / q_n^{\tau + 1} < p_{n+2} / q_{n+2} - \gamma / q_{n+2}^{\tau + 1}$
for all sufficiently large even $n$, then $\alpha \in \mathcal{A}(D_{\gamma, \tau})$ and
$\mu(D_{\gamma, \tau} \cap (p_n / q_n, p_{n+2} / q_{n+2})) > 0$ for all sufficiently large
even $n$. -/
theorem proposition1_ae_pos_measure_and_accum {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ α ∈ diophantineSet γ τ,
        (∀ n : ℕ, Even n →
          γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n) →
        (∃ N₀ : ℕ, ∀ n > N₀, Even n →
          convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
            convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1)) →
        α ∈ accumPoints (diophantineSet γ τ) ∧
          ∃ N₂ : ℕ, ∀ n > N₂, Even n →
            0 < MeasureTheory.volume (diophantineSet γ τ ∩ convInterval α n) := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  filter_upwards [ae_restrict_mem measurableSet_Ioo, lemma7_ae_gap_iff_strong_gap hτ] with
    γ hγI h7 α hα h1 ⟨N₀, hweak⟩
  obtain ⟨N₇, hN₇⟩ := eventually_atTop.mp (h7 α hα)
  have hstrong : ∃ N₁ : ℕ, ∀ n > N₁, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by
    refine ⟨max N₀ (2 * N₇), fun n hn hev ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hev
    rw [← two_mul] at hn ⊢
    exact (hN₇ k (by omega)).mp (hweak (2 * k) (by omega) ⟨k, by omega⟩)
  exact ⟨mem_accumPoints_diophantineSet_of_strong_gap hγI.1 hτ3 hα h1 hstrong,
    pos_measure_inter_convInterval_of_strong_gap hγI.1 hτ3 hα h1 hstrong⟩

/-! ### Remark 2 -/

/-- **Remark 2 (`\label{r17}`, deterministic version)**: for $\tau > 3$, $\gamma \in (0, 1/2)$,
and $\alpha \in \mathcal{I}^2_{\gamma, \tau} \cup \mathcal{I}^3_{\gamma, \tau}$, we have
$\tau(\alpha) = \tau$. -/
theorem remark2_tauVal_eq {τ γ α : ℝ} (hτ : 3 < τ) (hγI : γ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα : α ∈ isolatedType2 γ τ ∪ isolatedType3 γ τ) : tauVal α = τ := by
  have hiso : α ∈ isolatedPoints (diophantineSet γ τ) := by
    rcases hα with h2 | h3
    · exact h2.1.1
    · exact h3.1
  have hnot1 : α ∉ isolatedType1 γ τ := by
    rcases hα with h2 | h3
    · exact h2.2
    · exact fun h1 ↦ h3.2 (Or.inl h1)
  have hαD : α ∈ diophantineSet γ τ := hiso.1
  have hnot_acc : α ∉ accumPoints (diophantineSet γ τ) := by
    rw [mem_accumPoints, accPt_principal_iff_nhdsWithin]
    exact fun hacc ↦ hacc.ne hiso.2
  have hle_τ : tauVal α ≤ τ := tauVal_le_of_gammaVal_pos (by linarith)
    (mem_diophantineSetTau_iff_gammaVal_pos.mp
      (mem_diophantineSetTau.mpr ⟨γ, hγI.1, hαD⟩)).2
  by_contra hne
  have hlt_τ : tauVal α < τ := lt_of_le_of_ne hle_τ hne
  have hnot_both : ¬ ((∃ n : ℕ, Even n ∧ gammaConv α τ n = γ) ∧
      (∃ m : ℕ, Odd m ∧ gammaConv α τ m = γ)) := by
    rintro ⟨⟨n, ⟨a, ha⟩, hn⟩, ⟨m, ⟨b, hb⟩, hm⟩⟩
    exact hnot1 ⟨hiso, n, m, by omega, hn, hm⟩
  have hge_all : ∀ k : ℕ, γ ≤ gammaConv α τ k := fun k ↦
    (mem_diophantineSet_iff_le_gammaVal.mp hαD).2.trans
      (gammaVal_le α τ (α.convergent k).pos)
  have hor : (∀ n : ℕ, Even n → γ < gammaConv α τ n) ∨
      (∀ n : ℕ, Odd n → γ < gammaConv α τ n) := by
    by_cases hev : ∀ n : ℕ, Even n → γ < gammaConv α τ n
    · exact Or.inl hev
    · push Not at hev
      obtain ⟨n, hn_ev, hn_le⟩ := hev
      refine Or.inr fun m hm_odd ↦ lt_of_le_of_ne (hge_all m) fun hm_eq ↦ ?_
      exact hnot_both ⟨⟨n, hn_ev, le_antisymm hn_le (hge_all n)⟩, ⟨m, hm_odd, hm_eq.symm⟩⟩
  exact hnot_acc (mem_accumPoints_of_tauVal_lt_of_gt_gammaConv hγI.1 hτ hαD hlt_τ hor)

/-- **Remark 2**: for $\tau > (3 + \sqrt{17}) / 2$ and almost every
$\gamma \in (0, 1/2)$, every $\alpha \in \mathcal{I}^2_{\gamma, \tau} \cup
\mathcal{I}^3_{\gamma, \tau}$ satisfies $\tau(\alpha) = \tau$. -/
theorem remark2_ae_tauVal_eq {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ α ∈ isolatedType2 γ τ ∪ isolatedType3 γ τ, tauVal α = τ := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with γ hγI α hα
  exact remark2_tauVal_eq hτ3 hγI hα

/-! ### Corollary 1 -/

private lemma tauVal_eq_one_of_minimalTypeIndex_eq_zero {x : ℝ}
    (hmin : TauCeti.minimalTypeIndex x = 0) : tauVal x = 1 := by
  have hle1 : tauVal x ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ≥0 := ⟨ε, hε.le⟩
    have hε' : (0 : ℝ≥0) < ε' := Subtype.mk_lt_mk.mpr hε
    have hDT : TauCeti.DiophantineType ε' x :=
      TauCeti.diophantineType_of_minimalTypeIndex_lt (by simpa [hmin] using hε')
    have hDT' : TauCeti.DiophantineType ε x := hDT
    have hpos : 0 < gammaVal x (1 + ε) := by
      obtain ⟨γ, hγ, hxR⟩ := (mem_diophantineSetReal_iff_diophantineType (1 + ε) x).mpr
        (by simpa [add_sub_cancel_left] using hDT')
      exact hγ.trans_le (le_gammaVal_iff.mpr fun q hq ↦ by
        have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        exact (div_le_iff₀' (Real.rpow_pos_of_pos hq0 _)).mp (hxR q hq))
    exact tauVal_le_of_gammaVal_pos (by linarith) hpos
  have hge1 : 1 ≤ tauVal x := by
    refine le_csInf ⟨2, by norm_num, ?_⟩ fun _ h ↦ h.1
    have hDT : TauCeti.DiophantineType 1 x :=
      TauCeti.diophantineType_of_minimalTypeIndex_lt (by simp [hmin])
    obtain ⟨γ, hγ, hxR⟩ := (mem_diophantineSetReal_iff_diophantineType 2 x).mpr
      (by norm_num; exact hDT)
    exact hγ.trans_le (le_gammaVal_iff.mpr fun q hq ↦ by
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      exact (div_le_iff₀' (Real.rpow_pos_of_pos hq0 _)).mp (hxR q hq))
  exact le_antisymm hle1 hge1

private lemma volume_preimage_affine_null {a b : ℝ} (ha : a ≠ 0) {S : Set ℝ}
    (hS : volume S = 0) : volume ((fun γ : ℝ ↦ a * γ + b) ⁻¹' S) = 0 := by
  have heq : (fun γ : ℝ ↦ a * γ + b) ⁻¹' S =
      (fun γ : ℝ ↦ a • γ) ⁻¹' ((fun y : ℝ ↦ y + b) ⁻¹' S) := by
    ext γ; simp [smul_eq_mul]
  rw [heq, Measure.addHaar_preimage_smul volume ha, measure_preimage_add_right, hS, mul_zero]

/-- **Corollary 1**: for $\tau > (3 + \sqrt{17}) / 2$, the set of $\gamma > 0$
for which $\mathcal{I}^2_{\gamma, \tau} \neq \emptyset$ has Lebesgue measure zero. -/
theorem corollary1_ae_isolatedType2_eq_empty {τ : ℝ} (hτ : tauThreshold < τ) :
    volume {γ : ℝ | 0 < γ ∧ (isolatedType2 γ τ).Nonempty} = 0 := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  let Bad : Set ℝ := {x : ℝ | TauCeti.minimalTypeIndex x ≠ 0}
  have hBad_null : volume Bad = 0 := by
    simpa [Bad, ae_iff] using TauCeti.ae_minimalTypeIndex_eq_zero
  let Aff : ℤ × {q : ℕ // 1 ≤ q} × Bool → Set ℝ := fun ⟨p, q, sgn⟩ ↦
    let a : ℝ := if sgn then ((q.1 : ℝ) ^ (τ + 1))⁻¹ else -((q.1 : ℝ) ^ (τ + 1))⁻¹
    let b : ℝ := (p : ℝ) / (q.1 : ℝ)
    (fun γ : ℝ ↦ a * γ + b) ⁻¹' Bad
  have hAff_null : ∀ idx, volume (Aff idx) = 0 := by
    rintro ⟨p, q, sgn⟩
    have hq_pos : (0 : ℝ) < q.1 := Nat.cast_pos.mpr q.2
    have ha : (if sgn then ((q.1 : ℝ) ^ (τ + 1))⁻¹ else -((q.1 : ℝ) ^ (τ + 1))⁻¹) ≠ 0 := by
      split_ifs <;> simp [(Real.rpow_pos_of_pos hq_pos _).ne']
    exact volume_preimage_affine_null ha hBad_null
  have hsub : {γ : ℝ | 0 < γ ∧ (isolatedType2 γ τ).Nonempty} ⊆ ⋃ idx, Aff idx := by
    rintro γ ⟨hγ_pos, α, hα2⟩
    have hγ_lt_half : γ < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hemp := diophantineSet_eq_empty_of_half_le hge τ
      have hαD : α ∈ diophantineSet γ τ := hα2.1.1.1
      rw [hemp] at hαD
      exact hαD
    have htau_eq : tauVal α = τ := remark2_tauVal_eq hτ3 ⟨hγ_pos, hγ_lt_half⟩ (Or.inl hα2)
    obtain ⟨n, hn⟩ := hα2.1.2
    have hαD : α ∈ diophantineSet γ τ := hα2.1.1.1
    have hirr : Irrational α := irrational_of_mem_diophantineSet hγ_pos hαD
    have hqn_pos : (0 : ℝ) < (α.convergent n).den := Nat.cast_pos.mpr (α.convergent n).pos
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rcases lt_trichotomy α (1 / 2 : ℝ) with hlt | rfl | hgt
      · refine mem_iUnion.mpr ⟨(0, ⟨1, le_rfl⟩, true), ?_⟩
        simp only [Aff, ↓reduceIte, mem_preimage, Bad, mem_ofPred_eq, Nat.cast_one,
          Real.one_rpow, inv_one, one_mul, Int.cast_zero, zero_div, add_zero]
        have h0 : gammaConv α τ 0 = α := by
          rw [gammaConv_zero, Real.distInt_def, round_eq,
            (Int.floor_eq_iff (z := 0)).mpr
              ⟨by push_cast; linarith [hαD.1.1], by push_cast; linarith⟩,
            Int.cast_zero, sub_zero, abs_of_pos hαD.1.1]
        have hγ_eq : γ = α := h0 ▸ hn.symm
        intro hmin0
        have h1 : tauVal α = 1 :=
          hγ_eq ▸ tauVal_eq_one_of_minimalTypeIndex_eq_zero (hγ_eq.symm ▸ hmin0)
        linarith
      · exact False.elim (hirr.ne_rat (1 / 2 : ℚ) (by norm_num))
      · refine mem_iUnion.mpr ⟨(1, ⟨1, le_rfl⟩, false), ?_⟩
        simp only [Aff, Bool.false_eq_true, ↓reduceIte, mem_preimage, Bad, mem_ofPred_eq,
          Nat.cast_one, Real.one_rpow, inv_one, Int.cast_one, div_one]
        have h0 : gammaConv α τ 0 = 1 - α := by
          rw [gammaConv_zero, Real.distInt_def, round_eq,
            (Int.floor_eq_iff (z := 1)).mpr
              ⟨by push_cast; linarith, by push_cast; linarith [hαD.1.2]⟩,
            Int.cast_one, abs_of_neg (by linarith [hαD.1.2]), neg_sub]
        have hγ_eq : (-1 : ℝ) * γ + 1 = α := by linarith [h0 ▸ hn]
        intro hmin0
        have h1 : tauVal α = 1 :=
          hγ_eq ▸ tauVal_eq_one_of_minimalTypeIndex_eq_zero (hγ_eq.symm ▸ hmin0)
        linarith
    · have habs : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| =
          γ / ((α.convergent n).den : ℝ) ^ τ := by
        rw [gammaConv_eq_rpow_mul_abs_sub hirr τ hn1] at hn
        rw [eq_div_iff (Real.rpow_pos_of_pos hqn_pos τ).ne', mul_comm]
        exact hn
      have hq_tau1 : ((α.convergent n).den : ℝ) ^ (τ + 1) =
          ((α.convergent n).den : ℝ) ^ τ * ((α.convergent n).den : ℝ) := by
        rw [Real.rpow_add hqn_pos, Real.rpow_one]
      rcases abs_cases (((α.convergent n).den : ℝ) * α - (α.convergent n).num) with
        ⟨heq, hnonneg⟩ | ⟨heq, hneg⟩
      · refine mem_iUnion.mpr ⟨((α.convergent n).num,
          ⟨(α.convergent n).den, (α.convergent n).pos⟩, true), ?_⟩
        simp only [Aff, ↓reduceIte, mem_preimage, Bad, mem_ofPred_eq]
        have hα_form : (((α.convergent n).den : ℝ) ^ (τ + 1))⁻¹ * γ +
            ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) = α := by
          rw [hq_tau1]
          have h1 : ((α.convergent n).den : ℝ) * α - ((α.convergent n).num : ℝ) =
              γ / ((α.convergent n).den : ℝ) ^ τ := by linarith
          field_simp [hqn_pos.ne', (Real.rpow_pos_of_pos hqn_pos τ).ne'] at h1 ⊢
          linarith
        intro hmin0
        have h1 : tauVal α = 1 :=
          hα_form ▸ tauVal_eq_one_of_minimalTypeIndex_eq_zero (hα_form.symm ▸ hmin0)
        linarith
      · refine mem_iUnion.mpr ⟨((α.convergent n).num,
          ⟨(α.convergent n).den, (α.convergent n).pos⟩, false), ?_⟩
        simp only [Aff, Bool.false_eq_true, ↓reduceIte, mem_preimage, Bad, mem_ofPred_eq]
        have hα_form : (-(((α.convergent n).den : ℝ) ^ (τ + 1))⁻¹) * γ +
            ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) = α := by
          rw [hq_tau1]
          have h1 : -(((α.convergent n).den : ℝ) * α - ((α.convergent n).num : ℝ)) =
              γ / ((α.convergent n).den : ℝ) ^ τ := by linarith
          field_simp [hqn_pos.ne', (Real.rpow_pos_of_pos hqn_pos τ).ne'] at h1 ⊢
          linarith
        intro hmin0
        have h1 : tauVal α = 1 :=
          hα_form ▸ tauVal_eq_one_of_minimalTypeIndex_eq_zero (hα_form.symm ▸ hmin0)
        linarith
  exact measure_mono_null hsub (measure_iUnion_null hAff_null)

/-! ### Lemma 10 -/

/-- **Lemma 10**: for $\tau > 3$ and almost every $\gamma > 0$, if
$\alpha \in \mathcal{I}(D_{\gamma, \tau})$, then there exists $N \in \mathbb{N}$ such that for
every even $m > N$ there is an even $n < m$ satisfying
$$p_n / q_n + \gamma / q_n^{\tau + 1} \ge p_m / q_m - \gamma / q_m^{\tau + 1} -
2\gamma / q_m^{\tau - 1}.$$ -/
theorem lemma10_ae_eventually_exists_overlap {τ : ℝ} (hτ : 3 < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ α ∈ isolatedPoints (diophantineSet γ τ),
        ∃ N : ℕ, ∀ m > N, Even m →
          ∃ n < m, Even n ∧
            convRat α m - γ / ((α.convergent m).den : ℝ) ^ (τ + 1) -
              2 * γ / ((α.convergent m).den : ℝ) ^ (τ - 1) ≤
            convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ_pos α hiso
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ_pos hiso.1
  by_cases h1 : ∀ n : ℕ, Even n →
      γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n
  · by_contra hno
    push Not at hno
    have hfreq' : ∃ᶠ m in atTop, Even m ∧
        ∀ n < m, Even n →
          convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
            convRat α m - γ / ((α.convergent m).den : ℝ) ^ (τ + 1) -
              2 * γ / ((α.convergent m).den : ℝ) ^ (τ - 1) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hm_gt, hm_ev, hm_all⟩ := hno N
      exact ⟨m, hm_gt.le, hm_ev, hm_all⟩
    have hacc := lemma9_accum_of_infinitely_many_gaps hγ_pos hτ hiso.1 h1 hfreq'
    rw [mem_accumPoints, accPt_principal_iff_nhdsWithin] at hacc
    exact hacc.ne hiso.2
  · push Not at h1
    obtain ⟨n₀, hn₀_ev, hn₀_le⟩ := h1
    refine ⟨n₀, fun m hm_gt hm_ev ↦ ⟨n₀, hm_gt, hn₀_ev, ?_⟩⟩
    have hm_lt : convRat α m < α := convRat_even_lt_self hirr hm_ev
    have hqm_pos : (0 : ℝ) < (α.convergent m).den := Nat.cast_pos.mpr (α.convergent m).pos
    have hpos1 : 0 < γ / ((α.convergent m).den : ℝ) ^ (τ + 1) :=
      div_pos hγ_pos (Real.rpow_pos_of_pos hqm_pos _)
    have hpos2 : 0 < 2 * γ / ((α.convergent m).den : ℝ) ^ (τ - 1) :=
      div_pos (mul_pos zero_lt_two hγ_pos) (Real.rpow_pos_of_pos hqm_pos _)
    linarith

/-! ### Main Theorem and Local Positive-Measure Theorem -/

private lemma countable_strictLocalMaxValues (f : ℝ → ℝ) :
    {γ : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, f α = γ ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ α → |x - α| < δ → f x < γ}.Countable := by
  let S := {γ : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, f α = γ ∧
    ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ α → |x - α| < δ → f x < γ}
  have hex : ∀ γ : S, ∃ pq : ℚ × ℚ, ∃ α ∈ Ioo (0 : ℝ) 1,
      f α = γ.1 ∧ (pq.1 : ℝ) < α ∧ α < (pq.2 : ℝ) ∧
        ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ α → (pq.1 : ℝ) < x → x < (pq.2 : ℝ) → f x < γ.1 := by
    rintro ⟨γ, α, hαI, hαf, δ, hδ, hmax⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self α hδ)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right α hδ)
    refine ⟨(a, b), α, hαI, hαf, ha2, hb1, fun x hxI hx_ne hax hxb ↦ ?_⟩
    exact hmax x hxI hx_ne (abs_lt.mpr ⟨by linarith, by linarith⟩)
  choose g hg using hex
  have hinj : Function.Injective g := by
    rintro ⟨γ₁, h1⟩ ⟨γ₂, h2⟩ heq
    obtain ⟨α₁, hα₁I, hα₁f, ha₁, hb₁, hmax₁⟩ := hg ⟨γ₁, h1⟩
    obtain ⟨α₂, hα₂I, hα₂f, ha₂, hb₂, hmax₂⟩ := hg ⟨γ₂, h2⟩
    rw [heq] at ha₁ hb₁ hmax₁
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hα_eq : α₂ = α₁ := by
        by_contra hα_ne
        linarith [hmax₁ α₂ hα₂I hα_ne ha₂ hb₂]
      subst hα_eq
      linarith
    · have hα_eq : α₁ = α₂ := by
        by_contra hα_ne
        linarith [hmax₂ α₁ hα₁I hα_ne ha₁ hb₁]
      subst hα_eq
      linarith
  exact Set.countable_coe_iff.mp hinj.countable

private lemma countable_isolatedPoints (E : Set ℝ) : (isolatedPoints E).Countable := by
  have hex : ∀ x : isolatedPoints E, ∃ pq : ℚ × ℚ,
      (pq.1 : ℝ) < x.1 ∧ x.1 < (pq.2 : ℝ) ∧
        ∀ y ∈ E, (pq.1 : ℝ) < y → y < (pq.2 : ℝ) → y = x.1 := by
    rintro ⟨x, hxE, hxiso⟩
    obtain ⟨_, δ, hδ, hball⟩ := mem_isolatedPoints_iff_exists_ball.mp ⟨hxE, hxiso⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    refine ⟨(a, b), ha2, hb1, fun y hyE hay hyb ↦ ?_⟩
    have hyB : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hmem : y ∈ ({x} : Set ℝ) := hball ▸ ⟨hyB, hyE⟩
    exact hmem
  choose g hg using hex
  have hinj : Function.Injective g := by
    rintro ⟨x₁, h1⟩ ⟨x₂, h2⟩ heq
    obtain ⟨ha₁, hb₁, huniq₁⟩ := hg ⟨x₁, h1⟩
    obtain ⟨ha₂, hb₂, _⟩ := hg ⟨x₂, h2⟩
    rw [heq] at ha₁ hb₁ huniq₁
    ext
    exact (huniq₁ x₂ h2.1 ha₂ hb₂).symm
  exact Set.countable_coe_iff.mp hinj.countable

private lemma volume_notStrongGapFiber_eq_zero_of_lt_half {τ α : ℝ} (hτ : 3 < τ)
    (hαI : α ∈ Ioo (0 : ℝ) (1 / 2)) :
    volume {γ ∈ Ioo (0 : ℝ) (1 / 2) |
      α ∈ diophantineSet γ τ ∧ γ < gammaVal α τ ∧
      ¬ ∃ N₀ : ℕ, ∀ n > N₀, Even n →
        convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
          convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)} = 0 := by
  by_cases hαD : α ∈ diophantineSetTau τ
  · have hirr : Irrational α := irrational_of_mem_diophantineSetTau hαD
    have hα_half : α < 1 / 2 := hαI.2
    let c1Seq : ℕ → ℝ := fun r ↦ 1 / (r + 5 : ℝ)
    let c2Seq : ℕ → ℝ := fun r ↦ min (1 / 2) (gammaVal α τ) - 1 / (r + 5 : ℝ)
    have hsub_union : {γ ∈ Ioo (0 : ℝ) (1 / 2) |
        α ∈ diophantineSet γ τ ∧ γ < gammaVal α τ ∧
        ¬ ∃ N₀ : ℕ, ∀ n > N₀, Even n →
          convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
            convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
              2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)} ⊆
        ⋃ r : ℕ, {γ ∈ Ioo (c1Seq r) (c2Seq r) |
          α ∈ diophantineSet γ τ ∧ γ < gammaVal α τ ∧
          ¬ ∃ N₀ : ℕ, ∀ n > N₀, Even n →
            convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
              convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
                2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)} := by
      intro γ ⟨⟨hγ0, hγ_half⟩, hα_mem, hγ_lt, hnot_strong⟩
      have hmin : 0 < min γ (min (1 / 2) (gammaVal α τ) - γ) :=
        lt_min hγ0 (sub_pos.mpr (lt_min hγ_half hγ_lt))
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / min γ (min (1 / 2) (gammaVal α τ) - γ))
      have h1 : 1 < min γ (min (1 / 2) (gammaVal α τ) - γ) * (r : ℝ) :=
        (div_lt_iff₀' hmin).mp hr
      refine mem_iUnion.mpr ⟨r, ⟨⟨?_, ?_⟩, hα_mem, hγ_lt, hnot_strong⟩⟩
      · dsimp [c1Seq]; rw [div_lt_iff₀ (by positivity)]
        nlinarith [hγ0, show min γ (min (1 / 2) (gammaVal α τ) - γ) ≤ γ from min_le_left _ _]
      · dsimp [c2Seq]
        have hlt : 1 / (r + 5 : ℝ) < min (1 / 2) (gammaVal α τ) - γ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [sub_pos.mpr (lt_min hγ_half hγ_lt),
            show min γ (min (1 / 2) (gammaVal α τ) - γ) ≤
              min (1 / 2) (gammaVal α τ) - γ from min_le_right _ _]
        linarith
    refine measure_mono_null hsub_union (measure_iUnion_null fun r ↦ ?_)
    let F_r := {γ ∈ Ioo (c1Seq r) (c2Seq r) |
      α ∈ diophantineSet γ τ ∧ γ < gammaVal α τ ∧
      ¬ ∃ N₀ : ℕ, ∀ n > N₀, Even n →
        convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
          convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)}
    change volume F_r = 0
    by_cases hC_le : c2Seq r ≤ c1Seq r
    · have hemp : F_r = ∅ := by
        ext γ; simp only [F_r, mem_Ioo, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [hemp, measure_empty]
    · rw [not_le] at hC_le
      have hC₁0 : 0 < c1Seq r := by dsimp [c1Seq]; positivity
      have hC₂_lt : c2Seq r < 1 / 2 := by
        dsimp [c2Seq]
        have : 0 < 1 / (r + 5 : ℝ) := by positivity
        linarith [min_le_left (1 / 2 : ℝ) (gammaVal α τ)]
      have hC₂0 : 0 < c2Seq r := hC₁0.trans hC_le
      have hfin_err : ∀ᶠ k in atTop,
          3 * c2Seq r ≤ ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 3) := by
        have hb : Tendsto (fun k : ℕ ↦ ((α.convergent (2 * k + 2)).den : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp ((Real.tendsto_den_convergent hirr).comp
            (StrictMono.tendsto_atTop (fun _ _ h ↦ by omega)))
        exact ((tendsto_rpow_atTop (by linarith : 0 < τ - 3)).comp hb).eventually_ge_atTop _
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hfin_err
      have hcover : ∀ M : ℕ, F_r ⊆ ⋃ k > M,
          Ioo (gammaConv α τ (2 * k) - 2 * (c2Seq r) ^ 2 /
            ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)) (gammaConv α τ (2 * k)) := by
        intro M γ ⟨⟨hc1, hc2⟩, hα_mem, hγ_lt, hnot_strong⟩
        have hγ0 : 0 < γ := hC₁0.trans hc1
        have h1_even : ∀ n : ℕ, Even n →
            γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n := fun n hev ↦
          sub_convRat_even_gt_of_lt_gammaConv hγ0 hα_mem hev
            (hγ_lt.trans_le (gammaVal_le α τ (α.convergent n).pos))
        push Not at hnot_strong
        obtain ⟨N₁, hN₁⟩ := remark1_eventually_den_between_of_not_strong_gap
          (C₁ := c1Seq r) (C₂ := c2Seq r) hτ hC₁0 hc1 hc2 hα_mem
        obtain ⟨n, hn_gt, hev, hfail⟩ := hnot_strong (max (2 * M + 2) (max (2 * K₀ + 2) N₁))
        obtain ⟨k, rfl⟩ := hev
        rw [← two_mul] at hn_gt hfail
        have hk_gt : M < k := by omega
        have hk_K₀ : K₀ ≤ k := by omega
        have hsand := hN₁ (2 * k) (by omega) (even_two_mul k) (not_lt.mpr hfail)
        have hqn_pos : (0 : ℝ) < (α.convergent (2 * k)).den :=
          Nat.cast_pos.mpr (α.convergent (2 * k)).pos
        have hqn1_pos : (0 : ℝ) < (α.convergent (2 * k + 1)).den :=
          Nat.cast_pos.mpr (α.convergent (2 * k + 1)).pos
        have hqn2_pos : (0 : ℝ) < (α.convergent (2 * k + 2)).den :=
          Nat.cast_pos.mpr (α.convergent (2 * k + 2)).pos
        have hqn2_gt_qn1 : ((α.convergent (2 * k + 1)).den : ℝ) <
            ((α.convergent (2 * k + 2)).den : ℝ) := by
          have hrec := den_convergent_succ_succ_nat hirr (2 * k)
          have ha : 1 ≤ (partialQuotient α (2 * k + 2)).toNat := by
            have h1' : 1 ≤ partialQuotient α (2 * k + 2) :=
              (partialQuotient_succ_eq_floor hirr (2 * k + 1)).2
            omega
          have h0 : 0 < (α.convergent (2 * k)).den := (α.convergent (2 * k)).pos
          exact_mod_cast (by nlinarith : (α.convergent (2 * k + 1)).den <
            (α.convergent (2 * k + 2)).den)
        have hconv_err := self_sub_convRat_even_lt_one_div_sq hirr (even_two_mul (k + 1))
        rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hconv_err
        have hgamma_eq : gammaConv α τ (2 * k) =
            ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) * (α - convRat α (2 * k)) := by
          have hlt_num : ((α.convergent (2 * k)).num : ℝ) <
              ((α.convergent (2 * k)).den : ℝ) * α := by
            have h0 := convRat_even_lt_self hirr (even_two_mul k)
            rw [convRat_def, div_lt_iff₀ hqn_pos] at h0
            linarith
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp only [Nat.mul_zero] at hlt_num ⊢
            rw [gammaConv_zero_eq_of_mem_Ioo ⟨hαI.1, hα_half⟩ τ, convRat_def,
              Real.rpow_add hqn_pos, Real.rpow_one, mul_assoc, mul_sub,
              mul_div_cancel₀ _ hqn_pos.ne', abs_of_pos (sub_pos.mpr hlt_num)]
          · rw [gammaConv_eq_rpow_mul_abs_sub hirr τ (by omega), convRat_def,
              Real.rpow_add hqn_pos, Real.rpow_one, mul_assoc, mul_sub,
              mul_div_cancel₀ _ hqn_pos.ne', abs_of_pos (sub_pos.mpr hlt_num)]
        have htail : γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) +
            2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) ≤
            1 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
          have hqn2_ge1 : (1 : ℝ) ≤ (α.convergent (2 * k + 2)).den :=
            Nat.one_le_cast.mpr (α.convergent (2 * k + 2)).pos
          have h1' : γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) ≤
              c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) :=
            div_le_div₀ hC₂0.le hc2.le (Real.rpow_pos_of_pos hqn2_pos _)
              (Real.rpow_le_rpow_of_exponent_le hqn2_ge1 (by linarith))
          have h2' : 2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) ≤
              2 * c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hqn2_pos.le _)
          have hsplit : ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) =
              ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 3) *
                ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hqn2_pos]; congr 1; norm_num; ring
          have h3' : 3 * c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) ≤
              1 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
            rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_right (hK₀ k hk_K₀)
              (by positivity : 0 ≤ ((α.convergent (2 * k + 2)).den : ℝ) ^ 2)
            linarith
          linarith [show c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) +
            2 * c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) =
            3 * c2Seq r / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) by ring]
        have hdiff_lt : gammaConv α τ (2 * k) - γ <
            2 * (c2Seq r) ^ 2 / ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1) := by
          have h1' : α - convRat α (2 * k) - γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
              2 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
            have h2sq : 1 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 +
                1 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 =
                2 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by ring
            linarith [hfail, hconv_err, htail, h2sq]
          have h2' : gammaConv α τ (2 * k) - γ <
              2 * ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) /
                ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
            rw [hgamma_eq]
            have hmul := mul_lt_mul_of_pos_left h1'
              (Real.rpow_pos_of_pos hqn_pos (τ + 1))
            have hcancel : ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) *
                (γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1)) = γ :=
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hqn_pos (τ + 1)).ne'
            linarith [show ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) *
              (2 / ((α.convergent (2 * k + 2)).den : ℝ) ^ 2) =
              2 * ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) /
                ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 by ring]
          have h3' : 2 * ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) /
              ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 ≤
              2 * (c2Seq r) ^ 2 / ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1) := by
            have hsq1 : (((α.convergent (2 * k)).den : ℝ) ^ τ / c2Seq r) ^ 2 ≤
                ((α.convergent (2 * k + 2)).den : ℝ) ^ 2 := by
              have hlt1 : ((α.convergent (2 * k)).den : ℝ) ^ τ / c2Seq r <
                  ((α.convergent (2 * k + 2)).den : ℝ) := hsand.1.trans hqn2_gt_qn1
              nlinarith [show 0 < ((α.convergent (2 * k)).den : ℝ) ^ τ / c2Seq r by positivity]
            rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hqn_pos.le] at hsq1
            refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq1).trans_eq ?_
            have hexp1 : ((α.convergent (2 * k)).den : ℝ) ^ (τ * (2 : ℕ)) =
                ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) *
                  ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1) := by
              rw [← Real.rpow_add hqn_pos]; congr 1; norm_num; ring
            rw [hexp1]
            field_simp [(Real.rpow_pos_of_pos hqn_pos (τ + 1)).ne',
              (Real.rpow_pos_of_pos hqn_pos (τ - 1)).ne', hC₂0.ne']
          exact h2'.trans_le h3'
        refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk_gt, ?_⟩⟩
        exact ⟨by linarith, hγ_lt.trans_le (gammaVal_le α τ (α.convergent (2 * k)).pos)⟩
      let w : ℕ → ℝ := fun k ↦
        2 * (c2Seq r) ^ 2 / ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)
      have hw_sum : Summable w := by
        have hfib : Summable (fun k : ℕ ↦
            (2 * (c2Seq r) ^ 2) * ((1 / (2 : ℝ)) ^ (τ - 1)) ^ k) :=
          (summable_geometric_of_lt_one (by positivity)
            (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))).mul_left _
        refine Summable.of_nonneg_of_le (fun k ↦ by dsimp [w]; positivity) (fun k ↦ ?_) hfib
        dsimp [w]
        have hqn_ge : ((2 : ℝ) ^ k) ≤ ((α.convergent (2 * k)).den : ℝ) := by
          have h2k : 2 ^ k ≤ Nat.fib (2 * k + 1) := by
            induction k with
            | zero => simp
            | succ j ih =>
              have hf1 : Nat.fib (2 * j + 2) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) :=
                Nat.fib_add_two (n := 2 * j)
              have hf2 : Nat.fib (2 * (j + 1) + 1) =
                  Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := by
                rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
                exact Nat.fib_add_two (n := 2 * j + 1)
              have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
              have hfib0 : 0 ≤ Nat.fib (2 * j) := Nat.zero_le _
              linarith
          have hfib_le := Real.fib_succ_le_den_convergent hirr (2 * k)
          exact (by exact_mod_cast h2k : (2 : ℝ) ^ k ≤ (Nat.fib (2 * k + 1) : ℝ)).trans
            (by exact_mod_cast hfib_le)
        have hrpow_ge : ((2 : ℝ) ^ k) ^ (τ - 1) ≤
            ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1) :=
          Real.rpow_le_rpow (by positivity) hqn_ge (by linarith)
        calc 2 * (c2Seq r) ^ 2 / ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)
            ≤ 2 * (c2Seq r) ^ 2 / ((2 : ℝ) ^ k) ^ (τ - 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_ge
          _ = (2 * (c2Seq r) ^ 2) * ((1 / (2 : ℝ)) ^ (τ - 1)) ^ k := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast ((1 / (2 : ℝ)) ^ (τ - 1)) k,
                ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity),
                ← Real.rpow_neg (by positivity), div_eq_mul_inv,
                ← Real.rpow_neg (by positivity)]
              congr 2; ring
      have hvol_le : ∀ M : ℕ, volume F_r ≤
          ENNReal.ofReal ((∑' k : ℕ, w k) - ∑ k ∈ Finset.range (M + 1), w k) := by
        intro M
        refine (measure_mono (hcover M)).trans ((measure_iUnion_le _).trans ?_)
        have hterm : ∀ k : ℕ,
            volume (⋃ (_ : M < k), Ioo (gammaConv α τ (2 * k) - w k) (gammaConv α τ (2 * k))) ≤
              ENNReal.ofReal (if M < k then w k else 0) := by
          intro k
          split_ifs with hkM
          · simp only [hkM, iUnion_true, Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · simp [hkM]
        refine (tsum_le_tsum hterm).trans ?_
        have hw_if_nn : ∀ k : ℕ, 0 ≤ if M < k then w k else 0 := by
          intro k; split_ifs
          · dsimp [w]; positivity
          · exact le_rfl
        have hw_if_le : ∀ k : ℕ, (if M < k then w k else 0) ≤ w k := by
          intro k; split_ifs
          · exact le_rfl
          · dsimp [w]; positivity
        have hw_if : Summable (fun k : ℕ ↦ if M < k then w k else 0) :=
          Summable.of_nonneg_of_le hw_if_nn hw_if_le hw_sum
        rw [← ENNReal.ofReal_tsum_of_nonneg hw_if_nn hw_if]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hw_if.sum_add_tsum_nat_add (M + 1)
        have h2 := hw_sum.sum_add_tsum_nat_add (M + 1)
        have hzero : ∑ k ∈ Finset.range (M + 1), (if M < k then w k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hk; omega
        have htail_eq : ∑' k : ℕ, (if M < k + (M + 1) then w (k + (M + 1)) else 0) =
            ∑' k : ℕ, w (k + (M + 1)) :=
          tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h ↦ by omega
        linarith
      have htend : Tendsto (fun M : ℕ ↦
          ENNReal.ofReal ((∑' k : ℕ, w k) - ∑ k ∈ Finset.range (M + 1), w k)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have hpart := hw_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        simpa using (tendsto_const_nhds (x := ∑' k : ℕ, w k)).sub hpart
      exact le_antisymm
        (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hvol_le) (zero_le (a := volume F_r))
  · have hemp : {γ ∈ Ioo (0 : ℝ) (1 / 2) |
        α ∈ diophantineSet γ τ ∧ γ < gammaVal α τ ∧
        ¬ ∃ N₀ : ℕ, ∀ n > N₀, Even n →
          convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
            convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
              2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)} = ∅ := by
      ext γ
      simp only [mem_Ioo, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hγ0 hα_mem _ _
      exact hαD (mem_diophantineSetTau.mpr ⟨γ, hγ0.1, hα_mem⟩)
    rw [hemp, measure_empty]

private lemma volume_strictIsoFiber_eq_zero_of_lt_half {τ α : ℝ} (hτ : 3 < τ)
    (hαI : α ∈ Ioo (0 : ℝ) (1 / 2)) :
    volume {γ ∈ Ioo (0 : ℝ) (1 / 2) |
      α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal α τ} = 0 := by
  refine measure_mono_null ?_ (volume_notStrongGapFiber_eq_zero_of_lt_half hτ hαI)
  intro γ ⟨hγI, hiso, hγ_lt⟩
  have h1_even : ∀ n : ℕ, Even n →
      γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n := fun n hev ↦
    sub_convRat_even_gt_of_lt_gammaConv hγI.1 hiso.1 hev
      (hγ_lt.trans_le (gammaVal_le α τ (α.convergent n).pos))
  refine ⟨hγI, hiso.1, hγ_lt, fun hsg ↦ ?_⟩
  have hacc := mem_accumPoints_diophantineSet_of_strong_gap hγI.1 hτ hiso.1 h1_even hsg
  rw [mem_accumPoints, accPt_principal_iff_nhdsWithin] at hacc
  exact hacc.ne hiso.2

private lemma volume_strictIsoFiber_eq_zero {τ α : ℝ} (hτ : 3 < τ)
    (hαI : α ∈ Ioo (0 : ℝ) 1) :
    volume {γ ∈ Ioo (0 : ℝ) (1 / 2) |
      α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal α τ} = 0 := by
  rcases lt_trichotomy α (1 / 2 : ℝ) with hlt | rfl | hgt
  · exact volume_strictIsoFiber_eq_zero_of_lt_half hτ ⟨hαI.1, hlt⟩
  · have hemp : {γ ∈ Ioo (0 : ℝ) (1 / 2) |
        (1 / 2 : ℝ) ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal (1 / 2) τ} = ∅ := by
      ext γ
      simp only [mem_Ioo, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hγ0 hiso _
      have hirr := irrational_of_mem_diophantineSet hγ0.1 hiso.1
      exact hirr.ne_rat (1 / 2 : ℚ) (by norm_num)
    rw [hemp, measure_empty]
  · have hβI : 1 - α ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hαI.2], by linarith⟩
    have hgamma_eq : gammaVal (1 - α) τ = gammaVal α τ := by
      rw [gammaVal_def, gammaVal_def]; congr 2; ext q
      have heq : (q.1 : ℝ) * (1 - α) = -((q.1 : ℝ) * α) + (q.1 : ℤ) := by push_cast; ring
      rw [heq, Real.distInt_add_intCast, Real.distInt_neg]
    have hset_eq : {γ ∈ Ioo (0 : ℝ) (1 / 2) |
        α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal α τ} =
        {γ ∈ Ioo (0 : ℝ) (1 / 2) |
          1 - α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal (1 - α) τ} := by
      ext γ
      simp only [mem_Ioo, mem_ofPred_eq, hgamma_eq, mem_isolatedPoints_iff_exists_ball,
        mem_diophantineSet_one_sub_iff]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
      refine exists_congr fun δ ↦ and_congr_right fun hδ ↦ ?_
      constructor
      · intro hball
        ext y
        simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq, mem_singleton_iff]
        constructor
        · rintro ⟨hyB, hyD⟩
          rw [abs_lt] at hyB
          have h1y : 1 - y ∈ Metric.ball α δ ∩ diophantineSet γ τ :=
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩,
             (mem_diophantineSet_one_sub_iff γ τ y).mpr hyD⟩
          have heq : 1 - y = α := by
            have := (Set.ext_iff.mp hball (1 - y)).mp h1y
            simpa using this
          linarith
        · rintro hy; rw [hy]
          refine ⟨by rw [abs_sub_comm, sub_self, abs_zero]; exact hδ, ?_⟩
          have hself : α ∈ Metric.ball α δ ∩ diophantineSet γ τ :=
            (Set.ext_iff.mp hball α).mpr rfl
          exact (mem_diophantineSet_one_sub_iff γ τ α).mpr hself.2
      · intro hball
        ext y
        simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq, mem_singleton_iff]
        constructor
        · rintro ⟨hyB, hyD⟩
          rw [abs_lt] at hyB
          have h1y : 1 - y ∈ Metric.ball (1 - α) δ ∩ diophantineSet γ τ :=
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩,
             (mem_diophantineSet_one_sub_iff γ τ y).mpr hyD⟩
          have heq : 1 - y = 1 - α := by
            have := (Set.ext_iff.mp hball (1 - y)).mp h1y
            simpa using this
          linarith
        · rintro hy; rw [hy]
          refine ⟨by rw [sub_self, abs_zero]; exact hδ, ?_⟩
          have hself : 1 - α ∈ Metric.ball (1 - α) δ ∩ diophantineSet γ τ :=
            (Set.ext_iff.mp hball (1 - α)).mpr rfl
          exact (mem_diophantineSet_one_sub_iff γ τ α).mp hself.2
    rw [hset_eq]
    exact volume_strictIsoFiber_eq_zero_of_lt_half hτ hβI

/-- **Main Theorem (isolated-point vanishing)**: for $\tau > (3 + \sqrt{17}) / 2$ and almost
every $\gamma > 0$, $D_{\gamma, \tau}$ has no isolated points. -/
theorem ae_isolatedPoints_diophantineSet_eq_empty {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)), isolatedPoints (diophantineSet γ τ) = ∅ := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  let S_rat : Set ℝ := ⋃ r : ℚ, isolatedPoints (diophantineSet (r : ℝ) τ)
  have hS_cnt : S_rat.Countable :=
    Set.countable_iUnion fun r ↦ countable_isolatedPoints _
  have hmax_null : volume {γ : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, gammaVal α τ = γ ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ α → |x - α| < δ →
        gammaVal x τ < γ} = 0 :=
    (countable_strictLocalMaxValues (fun x ↦ gammaVal x τ)).measure_zero volume
  have hsub : {γ : ℝ | ¬ (γ ∈ Ioi (0 : ℝ) → isolatedPoints (diophantineSet γ τ) = ∅)} ⊆
      {γ : ℝ | ∃ α ∈ Ioo (0 : ℝ) 1, gammaVal α τ = γ ∧
        ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ α → |x - α| < δ →
          gammaVal x τ < γ} ∪
      ⋃ α ∈ S_rat, {γ ∈ Ioo (0 : ℝ) (1 / 2) |
        α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal α τ} := by
    intro γ hγ
    simp only [not_imp, mem_Ioi, ← nonempty_iff_ne_empty, mem_ofPred_eq] at hγ
    obtain ⟨hγ0, α, hiso⟩ := hγ
    have hγ_half : γ < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hemp := diophantineSet_eq_empty_of_half_le hge τ
      have hαD : α ∈ diophantineSet γ τ := hiso.1
      rw [hemp] at hαD
      exact hαD
    have hγ_le : γ ≤ gammaVal α τ := (mem_diophantineSet_iff_le_gammaVal.mp hiso.1).2
    rcases eq_or_lt_of_le hγ_le with heq | hlt
    · refine Or.inl ⟨α, hiso.1.1, heq.symm, ?_⟩
      obtain ⟨_, δ, hδ, hball⟩ := mem_isolatedPoints_iff_exists_ball.mp hiso
      refine ⟨δ, hδ, fun x hxI hx_ne hdist ↦ ?_⟩
      by_contra hge
      rw [not_lt] at hge
      have hxD : x ∈ diophantineSet γ τ :=
        mem_diophantineSet_iff_le_gammaVal.mpr ⟨hxI, hge⟩
      have hxB : x ∈ Metric.ball α δ := by
        rw [Metric.mem_ball, Real.dist_eq]; exact hdist
      have hmem : x ∈ ({α} : Set ℝ) := hball ▸ ⟨hxB, hxD⟩
      exact hx_ne hmem
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      have hα_r : α ∈ isolatedPoints (diophantineSet (r : ℝ) τ) := by
        rw [mem_isolatedPoints_iff_exists_ball] at hiso ⊢
        obtain ⟨hαD, δ, hδ, hball⟩ := hiso
        have hαDr : α ∈ diophantineSet (r : ℝ) τ :=
          mem_diophantineSet_iff_le_gammaVal.mpr ⟨hαD.1, hr2.le⟩
        refine ⟨hαDr, δ, hδ, Subset.antisymm ?_
          (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hδ, hαDr⟩)⟩
        rintro y ⟨hyB, hyDr⟩
        have hyD : y ∈ diophantineSet γ τ :=
          mem_diophantineSet_iff_le_gammaVal.mpr
            ⟨hyDr.1, hr1.le.trans (mem_diophantineSet_iff_le_gammaVal.mp hyDr).2⟩
        exact hball ▸ ⟨hyB, hyD⟩
      exact Or.inr (mem_biUnion (mem_iUnion.mpr ⟨r, hα_r⟩) ⟨⟨hγ0, hγ_half⟩, hiso, hlt⟩)
  have hS_null : volume (⋃ α ∈ S_rat, {γ ∈ Ioo (0 : ℝ) (1 / 2) |
      α ∈ isolatedPoints (diophantineSet γ τ) ∧ γ < gammaVal α τ}) = 0 := by
    rw [biUnion_eq_iUnion]
    have : Countable S_rat := hS_cnt.to_subtype
    exact measure_iUnion_null fun ⟨α, hα⟩ ↦ by
      obtain ⟨r, hr⟩ := mem_iUnion.mp hα
      exact volume_strictIsoFiber_eq_zero hτ3 hr.1.1
  exact measure_mono_null hsub (measure_union_null hmax_null hS_null)

/-- **Main Theorem (Section 1, lines 593–594 and Section 3, lines 1007–1059)**:
Let $\tau > (3 + \sqrt{17}) / 2$. Then for almost all $\gamma > 0$, $D_{\gamma, \tau}$ is a
Cantor set (closed, totally disconnected, and perfect). -/
theorem main_theorem_ae_isCantorSet {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)), IsCantorSet (diophantineSet γ τ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_isolatedPoints_diophantineSet_eq_empty hτ] with γ hγ0 hiso
  refine ⟨isClosed_diophantineSet hγ0 τ, totallyDisconnectedSpace_diophantineSet hγ0 τ, ?_⟩
  exact (perfect_iff_isolatedPoints_eq_empty (isClosed_diophantineSet hγ0 τ)).mpr hiso

/-- **Neighborhood Positive-Measure Corollary of Proposition 1**:
Under the hypotheses of Proposition 1, every open neighborhood $U$ of $\alpha$ satisfies
$\mu(D_{\gamma, \tau} \cap U) > 0$. -/
theorem volume_diophantineSet_inter_nhds_pos_of_strong_gap {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 3 < τ)
    (hα : α ∈ diophantineSet γ τ)
    (h1 : ∀ n : ℕ, Even n → γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n)
    (hgap : ∃ N₀ : ℕ, ∀ n > N₀, Even n →
      convRat α n + γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        convRat α (n + 2) - γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1))
    {U : Set ℝ} (hU : U ∈ 𝓝 α) :
    0 < MeasureTheory.volume (diophantineSet γ τ ∩ U) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨N₂, hN₂⟩ := pos_measure_inter_convInterval_of_strong_gap hγ hτ hα h1 hgap
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have htend_conv : Tendsto (fun k : ℕ ↦ convRat α (2 * k)) atTop (𝓝 α) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htend_den : Tendsto (fun k : ℕ ↦ ((α.convergent (2 * k)).den : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((Real.tendsto_den_convergent hirr).comp
        (StrictMono.tendsto_atTop fun _ _ h ↦ by omega))
    have hsq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2 ≠ 0) |>.comp htend_den)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hsq.eventually (Iio_mem_nhds hε))
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (convRat_even_lt_self hirr (even_two_mul k))),
      neg_sub]
    exact (self_sub_convRat_even_lt_one_div_sq hirr (even_two_mul k)).trans (hK k hk)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_conv.eventually (Metric.ball_mem_nhds α hδ))
  let n := 2 * (max N₂ K + 1)
  have hev : Even n := even_two_mul _
  have hsub : convInterval α n ⊆ U := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hK' := hK (max N₂ K + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at hK'
    have hx_lt_α : x < α := hx.2.trans (convRat_even_lt_self hirr (hev.add (by decide : Even 2)))
    exact ⟨by linarith [hx.1, hK'.1], by linarith⟩
  exact (hN₂ n (by omega) hev).trans_le (measure_mono (inter_subset_inter_right _ hsub))

/-- **Local Positive-Measure Theorem (Section 1, lines 597–598)**: for
$\tau > (3 + \sqrt{17}) / 2$ and almost every $\gamma > 0$, if $\alpha \in D_{\gamma, \tau}$
and $U$ is an open neighborhood of $\alpha$, then $\mu(D_{\gamma, \tau} \cap U) > 0$. -/
theorem ae_volume_diophantineSet_inter_nhds_pos {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ α ∈ diophantineSet γ τ, ∀ {U : Set ℝ}, U ∈ 𝓝 α →
        0 < MeasureTheory.volume (diophantineSet γ τ ∩ U) := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  let badSet : ℚ → ℚ → Set ℝ := fun a b ↦
    {γ ∈ Ioo (0 : ℝ) (1 / 2) |
      (diophantineSet γ τ ∩ Ioo (a : ℝ) (b : ℝ)).Nonempty ∧
      volume (diophantineSet γ τ ∩ Ioo (a : ℝ) (b : ℝ)) = 0}
  have hbad_null : ∀ a b : ℚ, volume (badSet a b) = 0 := by
    intro a b
    by_cases hab : (a : ℝ) < (b : ℝ)
    · let s := sSup (badSet a b)
      have hbdd : BddAbove (badSet a b) := ⟨1 / 2, fun γ hγ ↦ hγ.1.2.le⟩
      let Q_good : Set ℚ := {r : ℚ | ∃ γ' ∈ badSet a b, (r : ℝ) < γ'}
      have hsub_q : badSet a b ⊆
          {s} ∪ ⋃ r ∈ Q_good, {γ ∈ badSet a b | γ < (r : ℝ)} := by
        intro γ hγ
        by_cases hγs : γ = s
        · exact Or.inl hγs
        · have hlt_s : γ < s := lt_of_le_of_ne (le_csSup hbdd hγ) hγs
          obtain ⟨γ', hγ', hγγ'⟩ := (lt_csSup_iff hbdd ⟨γ, hγ⟩).mp hlt_s
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hγγ'
          exact Or.inr (mem_biUnion ⟨γ', hγ', hr2⟩ ⟨hγ, hr1⟩)
      refine measure_mono_null hsub_q (measure_union_null (measure_singleton s) ?_)
      rw [biUnion_eq_iUnion]
      have : Countable Q_good := (Set.to_countable Q_good).to_subtype
      refine measure_iUnion_null fun ⟨r, hr⟩ ↦ ?_
      obtain ⟨γ', hγ', hr_lt⟩ := hr
      obtain ⟨α, hαD', hαIab⟩ := hγ'.2.1
      have hγ'0 : 0 < γ' := hγ'.1.1
      have hγ'_le : γ' ≤ gammaVal α τ := (mem_diophantineSet_iff_le_gammaVal.mp hαD').2
      rcases lt_trichotomy α (1 / 2 : ℝ) with hα_lt | rfl | hα_gt
      · refine measure_mono_null ?_
          (volume_notStrongGapFiber_eq_zero_of_lt_half hτ3 ⟨hαD'.1.1, hα_lt⟩)
        intro γ ⟨hγ_bad, hγ_lt_r⟩
        have hγ_lt_val : γ < gammaVal α τ := hγ_lt_r.trans (hr_lt.trans_le hγ'_le)
        have hαD : α ∈ diophantineSet γ τ :=
          mem_diophantineSet_iff_le_gammaVal.mpr ⟨hαD'.1, hγ_lt_val.le⟩
        refine ⟨hγ_bad.1, hαD, hγ_lt_val, fun hsg ↦ ?_⟩
        have h1_even : ∀ n : ℕ, Even n →
            γ / ((α.convergent n).den : ℝ) ^ (τ + 1) < α - convRat α n := fun n hev ↦
          sub_convRat_even_gt_of_lt_gammaConv hγ_bad.1.1 hαD hev
            (hγ_lt_val.trans_le (gammaVal_le α τ (α.convergent n).pos))
        have hpos := volume_diophantineSet_inter_nhds_pos_of_strong_gap hγ_bad.1.1 hτ3 hαD
          h1_even hsg (Ioo_mem_nhds hαIab.1 hαIab.2)
        exact hpos.ne' hγ_bad.2.2
      · exact False.elim ((irrational_of_mem_diophantineSet hγ'0 hαD').ne_rat
          (1 / 2 : ℚ) (by norm_num))
      · have hβI : 1 - α ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hαD'.1.2], by linarith⟩
        have hgamma_eq : gammaVal (1 - α) τ = gammaVal α τ := by
          rw [gammaVal_def, gammaVal_def]; congr 2; ext q
          have heq : (q.1 : ℝ) * (1 - α) = -((q.1 : ℝ) * α) + (q.1 : ℤ) := by push_cast; ring
          rw [heq, Real.distInt_add_intCast, Real.distInt_neg]
        refine measure_mono_null ?_ (volume_notStrongGapFiber_eq_zero_of_lt_half hτ3 hβI)
        intro γ ⟨hγ_bad, hγ_lt_r⟩
        have hγ_lt_val : γ < gammaVal (1 - α) τ :=
          hgamma_eq ▸ hγ_lt_r.trans (hr_lt.trans_le hγ'_le)
        have hβD : 1 - α ∈ diophantineSet γ τ :=
          mem_diophantineSet_iff_le_gammaVal.mpr ⟨⟨hβI.1, by linarith [hβI.2]⟩, hγ_lt_val.le⟩
        refine ⟨hγ_bad.1, hβD, hγ_lt_val, fun hsg ↦ ?_⟩
        have h1_even : ∀ n : ℕ, Even n →
            γ / (((1 - α).convergent n).den : ℝ) ^ (τ + 1) < (1 - α) - convRat (1 - α) n :=
          fun n hev ↦ sub_convRat_even_gt_of_lt_gammaConv hγ_bad.1.1 hβD hev
            (hγ_lt_val.trans_le (gammaVal_le (1 - α) τ ((1 - α).convergent n).pos))
        have hvol_ref : volume (diophantineSet γ τ ∩ Ioo (1 - (b : ℝ)) (1 - (a : ℝ))) = 0 := by
          have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' (diophantineSet γ τ ∩ Ioo (a : ℝ) (b : ℝ)) =
              diophantineSet γ τ ∩ Ioo (1 - (b : ℝ)) (1 - (a : ℝ)) := by
            ext x
            simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_diophantineSet_one_sub_iff]
            exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
              fun h ↦ ⟨by linarith, by linarith⟩⟩
          have hfn : (fun x : ℝ ↦ 1 - x) = (fun y : ℝ ↦ y + 1) ∘ (fun x : ℝ ↦ (-1 : ℝ) • x) := by
            ext x; simp [sub_eq_add_neg]; ring
          rw [← hpre, hfn, Set.preimage_comp,
            Measure.addHaar_preimage_smul volume (show (-1 : ℝ) ≠ 0 by norm_num),
            measure_preimage_add_right, hγ_bad.2.2, mul_zero]
        have hpos := volume_diophantineSet_inter_nhds_pos_of_strong_gap hγ_bad.1.1 hτ3 hβD
          h1_even hsg (Ioo_mem_nhds (show 1 - (b : ℝ) < 1 - α by linarith [hαIab.2])
            (show 1 - α < 1 - (a : ℝ) by linarith [hαIab.1]))
        exact hpos.ne' hvol_ref
    · have hemp : badSet a b = ∅ := by
        ext γ
        simp only [badSet, mem_Ioo, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hne _
        rw [Ioo_eq_empty hab, inter_empty] at hne
        exact hne.ne_empty rfl
      rw [hemp, measure_empty]
  have hsub : {γ : ℝ | ¬ (γ ∈ Ioi (0 : ℝ) →
      ∀ α ∈ diophantineSet γ τ, ∀ {U : Set ℝ}, U ∈ 𝓝 α →
        0 < MeasureTheory.volume (diophantineSet γ τ ∩ U))} ⊆
      ⋃ (a : ℚ) (b : ℚ), badSet a b := by
    intro γ hγ
    simp only [not_imp, not_forall, not_lt, nonpos_iff_eq_zero, mem_Ioi, mem_ofPred_eq] at hγ
    obtain ⟨hγ0, α, hαD, U, hU, hvol0⟩ := hγ
    have hγ_half : γ < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hemp := diophantineSet_eq_empty_of_half_le hge τ
      rw [hemp] at hαD
      exact hαD
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self α hδ)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right α hδ)
    have hIab_sub : Ioo (a : ℝ) (b : ℝ) ⊆ U := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, ⟨hγ0, hγ_half⟩, ⟨α, hαD, ha2, hb1⟩, ?_⟩⟩
    exact measure_mono_null (inter_subset_inter_right _ hIab_sub) hvol0
  exact measure_mono_null hsub
    (measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ hbad_null a b)

end Papers.arxiv_2012_13998
