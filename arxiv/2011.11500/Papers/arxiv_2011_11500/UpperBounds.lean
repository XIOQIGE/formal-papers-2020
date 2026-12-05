module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import PaperLib.Probability.GaussianTail.NormalTailBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2011_11500.AsymptoticLemmas
import Papers.arxiv_2011_11500.GaussianLemmas
import Papers.arxiv_2011_11500.ZeroOverlapBounds

/-!
# Planted $k$-Densest Sub-Hypergraph: MLE Upper Bounds for Partial and Exact Recovery

This module formalizes the maximum-likelihood upper bounds for partial, linear-fraction, and
exact recovery under standard Lean axioms for Luca Corinzia, Paolo Penna, Wojciech Szpankowski,
and Joachim M. Buhmann, *Statistical and computational thresholds for the planted $k$-densest
sub-hypergraph problem* (`arXiv:2011.11500v1`).

## Main declarations

* `Papers.arxiv_2011_11500.prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow`,
  `Papers.arxiv_2011_11500.jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow`: sharp
  shell-failure upper bound $\pi^{-1/2} p^{-\varepsilon}$ (Lemma 3) valid for all
  $2 \le k$ and $0 \le k' < k$.
* `Papers.arxiv_2011_11500.achievesPartialRecovery_of_gt_gammaUBPartial`,
  `Papers.arxiv_2011_11500.exists_achievesPartialRecovery_of_gt_gammaUBPartial`: main partial
  recovery upper bound above $\gamma_{\mathrm{UB}}^{(k')}$ (Theorem 1).
* `Papers.arxiv_2011_11500.achievesExactRecovery_of_gt_gammaUBExact`,
  `Papers.arxiv_2011_11500.exists_achievesExactRecovery_of_gt_gammaUBExact`,
  `Papers.arxiv_2011_11500.achievesPartialRecovery_linear_of_gt_gammaUBLinear`,
  `Papers.arxiv_2011_11500.achievesPartialRecovery_floor_linear_of_gt_gammaUBLinear`: exact and
  linear-fraction recovery thresholds (Lemma 2).
* `Papers.arxiv_2011_11500.exists_nonvacuous_exactRecovery_witness`: concrete non-vacuity
  witness with $k_p = \lfloor \sqrt{p} \rfloor$, $d_p = 2$, $\alpha_k = 1/2$, $\gamma = 3$, and
  `canonicalMLE`.

## Source correspondence

* `appendix/postponed_proofs_reloaded.tex`:
  * Lemma 3, Eq. (16):
    `prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow`,
    `jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow`.
* `sections/information_theoretic_bounds.tex`:
  * Theorem 1: `achievesPartialRecovery_of_gt_gammaUBPartial`,
    `exists_achievesPartialRecovery_of_gt_gammaUBPartial`.
  * Lemma 2: `achievesExactRecovery_of_gt_gammaUBExact`,
    `exists_achievesExactRecovery_of_gt_gammaUBExact`,
    `achievesPartialRecovery_linear_of_gt_gammaUBLinear`,
    `achievesPartialRecovery_floor_linear_of_gt_gammaUBLinear`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2011_11500

/-! ### 1. Shell Failure Probability (Lemma 3) -/

private lemma overlapShell_event_subset_biUnion {p k d k' : ℕ} (x : Solution p k) :
    {Y : ObsVec p d | ∃ xHat ∈ overlapShell x k',
        subhypergraphScore d Y x < subhypergraphScore d Y xHat} ⊆
      ⋃ F ∈ x.nodes.powersetCard k',
        {Y : ObsVec p d | ∃ xHat ∈ fixedOverlapShell x F,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} := by
  intro Y hY
  rcases hY with ⟨xHat, hxHat, hlt⟩
  refine Set.mem_iUnion₂.mpr ⟨x.nodes ∩ xHat.nodes,
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, ?_⟩,
    ⟨xHat, mem_fixedOverlapShell_iff.mpr rfl, hlt⟩⟩
  rw [← solutionOverlap_def]
  exact mem_overlapShell_iff.mp hxHat

private lemma choose_ge_self {k k' : ℕ} (hk'1 : 1 ≤ k') (hk' : k' < k) :
    k ≤ Nat.choose k k' := by
  induction k generalizing k' with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk'1 with rfl | hk'2
    · simp
    · rcases eq_or_lt_of_le (by omega : k' ≤ n) with hk'n_eq | hk'n
      · rw [hk'n_eq, ← Nat.choose_symm (by omega : n ≤ n + 1),
          show n + 1 - n = 1 by omega, Nat.choose_one_right]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
        have ih1 := ih (by omega : 1 ≤ m) (by omega : m < n)
        have ih2 := ih (by omega : 1 ≤ m + 1) hk'n
        rw [Nat.choose_succ_succ]
        change n + 1 ≤ Nat.choose n m + Nat.choose n (m + 1)
        omega

private lemma gaussianQ_tDelta_div_sqrt_le {p k d k' N : ℕ} {ε : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) (hN : 2 ≤ N) (hε : 0 < ε) :
    let Δ : ℝ := (edgeDiffCount k d k' : ℝ) * (logRatio p N + ε)
    gaussianQ (tDelta p Δ / Real.sqrt (edgeDiffCount k d k')) ≤
      (N : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi)) := by
  intro Δ
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hD_pos : (0 : ℝ) < edgeDiffCount k d k' := by exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ logRatio p N := by
    rw [logRatio_def]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlog_pos.le
  let z : ℝ := tDelta p Δ / Real.sqrt (edgeDiffCount k d k')
  have hz_pos : 0 < z := by
    dsimp [z, Δ]
    rw [tDelta_def]
    positivity
  have hz_sq : z ^ 2 = 2 * (Real.log N + ε * Real.log p) := by
    dsimp [z]
    rw [div_pow, tDelta_def, Real.sq_sqrt (by positivity), Real.sq_sqrt hD_pos.le]
    dsimp [Δ]
    rw [logRatio_def]
    field_simp [hD_pos.ne', hlog_pos.ne']
  have hz_sq_gt : 2 * Real.log 2 < z ^ 2 := by
    have hlog2_le : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN_ge2
    have heps_log : 0 < ε * Real.log p := mul_pos hε hlog_pos
    rw [hz_sq]
    linarith
  have hz_gt : (7 / 6 : ℝ) < z := by
    have hsq_lt : (7 / 6 : ℝ) ^ 2 < z ^ 2 := by
      have h1 : (7 / 6 : ℝ) ^ 2 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact h1.trans hz_sq_gt
    rw [← Real.sqrt_sq hz_pos.le]
    exact Real.lt_sqrt_of_sq_lt hsq_lt
  have hrad_gt : (19 / 10 : ℝ) < Real.sqrt (z ^ 2 + 8 / Real.pi) := by
    have hdiv : (8 : ℝ) / (3.15 : ℝ) < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d2
    have hsq_lt : (19 / 10 : ℝ) ^ 2 < z ^ 2 + 8 / Real.pi := by
      have h1 : (19 / 10 : ℝ) ^ 2 < 2 * Real.log 2 + 8 / (3.15 : ℝ) := by
        linarith [Real.log_two_gt_d9]
      linarith
    exact Real.lt_sqrt_of_sq_lt hsq_lt
  have hden_gt : (46 / 15 : ℝ) < z + Real.sqrt (z ^ 2 + 8 / Real.pi) := by linarith
  have hmit := gaussianQ_le_mitrinovic hz_pos.le
  have hpdf : gaussianPDFReal 0 1 z =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((N : ℝ)⁻¹ * (p : ℝ) ^ (-ε)) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp_eq : Real.exp (-z ^ 2 / 2) = (N : ℝ)⁻¹ * (p : ℝ) ^ (-ε) := by
      have harg : -z ^ 2 / 2 = -Real.log N + -ε * Real.log p := by
        rw [hz_sq]
        ring
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hN_pos, Real.rpow_def_of_pos hp_pos]
      ring_nf
    rw [hexp_eq]
  have hsqrt_fac :
      2 * (Real.sqrt (2 * Real.pi))⁻¹ / (z + Real.sqrt (z ^ 2 + 8 / Real.pi)) ≤
        1 / (2 * Real.sqrt Real.pi) := by
    have hsp : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    have h4 : (4 : ℝ) < Real.sqrt 2 * (z + Real.sqrt (z ^ 2 + 8 / Real.pi)) := by
      have h4_sq : (4 : ℝ) < Real.sqrt 2 * (46 / 15 : ℝ) := by
        have hsq : (4 : ℝ) ^ 2 < 2 * (46 / 15 : ℝ) ^ 2 := by norm_num
        have hmul_sq : Real.sqrt (2 * (46 / 15 : ℝ) ^ 2) = Real.sqrt 2 * (46 / 15 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [← hmul_sq]
        exact Real.lt_sqrt_of_sq_lt hsq
      have hlt := mul_lt_mul_of_pos_left hden_gt (Real.sqrt_pos.mpr two_pos)
      exact h4_sq.trans hlt
    have hden_pos : 0 < z + Real.sqrt (z ^ 2 + 8 / Real.pi) := by positivity
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [hsp, div_le_div_iff₀ hden_pos (by positivity), mul_inv]
    calc
      2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹) * (2 * Real.sqrt Real.pi)
          = 4 / Real.sqrt 2 := by
            field_simp [h2_pos.ne', hpi_pos.ne']
            ring
      _ ≤ z + Real.sqrt (z ^ 2 + 8 / Real.pi) := by
            rw [div_le_iff₀ h2_pos]
            linarith
      _ = 1 * (z + Real.sqrt (z ^ 2 + 8 / Real.pi)) := (one_mul _).symm
  calc
    gaussianQ z
        ≤ 2 * gaussianPDFReal 0 1 z / (z + Real.sqrt (z ^ 2 + 8 / Real.pi)) := hmit
    _ = ((N : ℝ)⁻¹ * (p : ℝ) ^ (-ε)) *
          (2 * (Real.sqrt (2 * Real.pi))⁻¹ / (z + Real.sqrt (z ^ 2 + 8 / Real.pi))) := by
        rw [hpdf]
        ring
    _ ≤ ((N : ℝ)⁻¹ * (p : ℝ) ^ (-ε)) * (1 / (2 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left hsqrt_fac (by positivity)

/-- Sharp Mills-ratio shell-failure bound (Lemma 3):
when `1 ≤ d ≤ k ≤ p`, `2 ≤ k`, `k' < k`, `0 < ε`, and `gammaUBEpsilon p k d k' ε < γ`,
`P_x(∃ xHat ∈ S_{k'}(x), S(x) < S(xHat)) ≤ 1 / (Real.sqrt Real.pi * p ^ ε)`. -/
theorem prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow {p k d k' : ℕ} {ε γ : ℝ}
    (hd : 1 ≤ d) (hdk : d ≤ k) (hkp : k ≤ p) (hk2 : 2 ≤ k) (hk' : k' < k)
    (hε : 0 < ε) (hγ : gammaUBEpsilon p k d k' ε < γ) (x : Solution p k) :
    (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | ∃ xHat ∈ overlapShell x k',
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  have hp : 2 ≤ p := by omega
  rcases Nat.eq_zero_or_pos k' with rfl | hk'1
  · exact prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow hp hd hdk
      (by omega : 0 < k) hε hγ x
  · by_cases hpk : k - k' ≤ p - k
    · let β : ℝ := biasOfSNR p k d γ
      let M : ℕ := shellCountTotal p k k'
      let C : ℕ := Nat.choose k k'
      let Δ' : ℝ := (edgeDiffCount k d k' : ℝ) * (logRatio p M + ε)
      let Δ'' : ℝ := (edgeDiffCount k d k' : ℝ) * (logRatio p C + ε)
      have hC2 : 2 ≤ C := hk2.trans (choose_ge_self hk'1 hk')
      have hQ1 : 1 ≤ Nat.choose (p - k) (k - k') := Nat.choose_pos hpk
      have hM_ge_C : C ≤ M := by
        dsimp [M, C]
        rw [shellCountTotal_def]
        exact Nat.le_mul_of_pos_right _ hQ1
      have hM2 : 2 ≤ M := hC2.trans hM_ge_C
      have hC_pos : 1 ≤ C := by omega
      have hM_pos : 1 ≤ M := by omega
      have hD_pos : 0 < edgeDiffCount k d k' := edgeDiffCount_pos hd hdk hk'
      have hv : (0 : ℝ≥0) < edgeDiffCount k d k' := by exact_mod_cast hD_pos
      obtain ⟨t, ht1, ht2⟩ := exists_threshold_between_deltas hp hd hdk hk' hε hγ
      have ht_lt : tDelta p Δ' < (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ'' := by
        rw [tDelta_def, tDelta_def]
        exact ht1.trans ht2
      have h_split : ∀ F ∈ x.nodes.powersetCard k',
          (obsLaw d β x).real {Y | ∃ xHat ∈ fixedOverlapShell x F,
            subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
            (Nat.choose (p - k) (k - k') : ℝ) *
                ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) +
              (C : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi)) := by
        intro F hF
        rcases Finset.mem_powersetCard.mp hF with ⟨hFx, hFcard⟩
        have hsub : {Y : ObsVec p d | ∃ xHat ∈ fixedOverlapShell x F,
              subhypergraphScore d Y x < subhypergraphScore d Y xHat} ⊆
            {Y : ObsVec p d | ∃ xHat ∈ fixedOverlapShell x F,
              tDelta p Δ' < reducedScore d F Y xHat} ∪
            {Y : ObsVec p d |
              reducedScore d F Y x < (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ''} := by
          intro Y hY
          rcases hY with ⟨xHat, hxHat, hlt⟩
          have hred : reducedScore d F Y x < reducedScore d F Y xHat :=
            (subhypergraphScore_lt_iff_reducedScore_lt d Y hxHat).mp hlt
          rcases lt_or_ge (tDelta p Δ') (reducedScore d F Y xHat) with hgt | hle
          · exact Or.inl ⟨xHat, hxHat, hgt⟩
          · exact Or.inr (lt_of_lt_of_le hred (hle.trans ht_lt.le))
        have h1 : (obsLaw d β x).real {Y | ∃ xHat ∈ fixedOverlapShell x F,
              tDelta p Δ' < reducedScore d F Y xHat} ≤
            (Nat.choose (p - k) (k - k') : ℝ) *
              ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) := by
          have hset : {Y : ObsVec p d | ∃ xHat ∈ fixedOverlapShell x F,
                tDelta p Δ' < reducedScore d F Y xHat} =
              ⋃ xHat ∈ fixedOverlapShell x F, {Y | tDelta p Δ' < reducedScore d F Y xHat} := by
            ext Y
            simp
          rw [hset]
          have hub := measureReal_biUnion_finset_le (μ := obsLaw d β x) (fixedOverlapShell x F)
            fun xHat ↦ {Y | tDelta p Δ' < reducedScore d F Y xHat}
          refine hub.trans ?_
          have hterm : ∀ xHat ∈ fixedOverlapShell x F,
              (obsLaw d β x).real {Y | tDelta p Δ' < reducedScore d F Y xHat} ≤
                (M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi)) := by
            intro xHat hxHat
            have hlaw := hasLaw_reducedScore_of_mem_fixedOverlapShell d β hxHat
            rw [hFcard] at hlaw
            rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ tDelta p Δ' < r) measurableSet_Ioi]
            have hIoi : {r : ℝ | tDelta p Δ' < r} = Set.Ioi (0 + tDelta p Δ') := by
              ext r
              simp [Set.mem_Ioi]
            rw [hIoi, gaussianReal_real_Ioi_eq_gaussianQ 0 hv (tDelta p Δ')]
            exact gaussianQ_tDelta_div_sqrt_le hp hd hdk hk' hM2 hε
          calc
            ∑ xHat ∈ fixedOverlapShell x F,
                (obsLaw d β x).real {Y | tDelta p Δ' < reducedScore d F Y xHat}
                ≤ ∑ _xHat ∈ fixedOverlapShell x F,
                    (M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi)) :=
                  Finset.sum_le_sum hterm
            _ = ((fixedOverlapShell x F).card : ℝ) *
                  ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) := by
                simp [nsmul_eq_mul]
            _ = (Nat.choose (p - k) (k - k') : ℝ) *
                  ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) := by
                rw [card_fixedOverlapShell hFx hFcard, shellCountFixed_def]
        have h2 : (obsLaw d β x).real
              {Y | reducedScore d F Y x < (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ''} ≤
            (C : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi)) := by
          have hlaw := hasLaw_reducedScore_planted d β hFx
          rw [hFcard] at hlaw
          rw [hlaw.measureReal_eq
            (p := fun r : ℝ ↦ r < (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ'') measurableSet_Iio]
          have hIio : {r : ℝ | r < (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ''} =
              Set.Iio ((edgeDiffCount k d k' : ℝ) * β - tDelta p Δ'') := rfl
          rw [hIio, gaussianReal_real_Iio_eq_gaussianQ _ hv (tDelta p Δ'')]
          exact gaussianQ_tDelta_div_sqrt_le hp hd hdk hk' hC2 hε
        exact ((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
          (measureReal_union_le _ _)).trans (add_le_add h1 h2)
      have hbiUnion : (obsLaw d β x).real
            {Y | ∃ xHat ∈ overlapShell x k',
              subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
          ∑ F ∈ x.nodes.powersetCard k',
            (obsLaw d β x).real {Y | ∃ xHat ∈ fixedOverlapShell x F,
              subhypergraphScore d Y x < subhypergraphScore d Y xHat} :=
        (measureReal_mono (h₂ := measure_ne_top _ _)
          (overlapShell_event_subset_biUnion x)).trans (measureReal_biUnion_finset_le _ _)
      refine hbiUnion.trans ?_
      calc
        ∑ F ∈ x.nodes.powersetCard k',
            (obsLaw d β x).real {Y | ∃ xHat ∈ fixedOverlapShell x F,
              subhypergraphScore d Y x < subhypergraphScore d Y xHat}
            ≤ ∑ _F ∈ x.nodes.powersetCard k',
                ((Nat.choose (p - k) (k - k') : ℝ) *
                    ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) +
                  (C : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) :=
              Finset.sum_le_sum h_split
        _ = (C : ℝ) *
              ((Nat.choose (p - k) (k - k') : ℝ) *
                  ((M : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) +
                (C : ℝ)⁻¹ * (p : ℝ) ^ (-ε) * (1 / (2 * Real.sqrt Real.pi))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, x.card_nodes, nsmul_eq_mul]
        _ = 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
            have hC_ne : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC_pos).ne'
            have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
            have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            have hM_eq : (M : ℝ) = (C : ℝ) * (Nat.choose (p - k) (k - k') : ℝ) := by
              dsimp [M, C]
              rw [shellCountTotal_def, Nat.cast_mul]
            rw [hM_eq, Real.rpow_neg (Nat.cast_nonneg p)]
            have hp_pow_ne : ((p : ℝ) ^ ε) ≠ 0 :=
              (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) ε).ne'
            field_simp [hC_ne, hM_ne, hpi_ne, hp_pow_ne]
            ring
    · have hemp := overlapShell_eq_empty_of_lt x hk'.le (by omega)
      have hset : {Y : ObsVec p d | ∃ xHat ∈ overlapShell x k',
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} = ∅ := by
        ext Y
        simp [hemp]
      rw [hset, measureReal_empty]
      positivity

/-- Sharp Mills-ratio shell-failure bound averaged under `jointPlantedLaw`
(Lemma 3):
when `1 ≤ d ≤ k ≤ p`, `2 ≤ k`, `k' < k`, `0 < ε`, and `gammaUBEpsilon p k d k' ε < γ`,
`P(∃ xHat ∈ S_{k'}(x), S(x) < S(xHat)) ≤ 1 / (Real.sqrt Real.pi * p ^ ε)`. -/
theorem jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow {p k d k' : ℕ} {ε γ : ℝ}
    (hd : 1 ≤ d) (hdk : d ≤ k) (hkp : k ≤ p) (hk2 : 2 ≤ k) (hk' : k' < k)
    (hε : 0 < ε) (hγ : gammaUBEpsilon p k d k' ε < γ) :
    (jointPlantedLaw p k d (biasOfSNR p k d γ)).real
        {ω | ∃ xHat ∈ overlapShell ω.1 k',
          subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  rw [jointPlantedLaw_real_eq_avg hkp _ measurableSet_overlapShell_gt]
  have hchoose_pos : (0 : ℝ) < Nat.choose p k := Nat.cast_pos.mpr (Nat.choose_pos hkp)
  calc
    (∑ x : Solution p k, (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | (x, Y) ∈ {ω : Solution p k × ObsVec p d |
          ∃ xHat ∈ overlapShell ω.1 k',
            subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat}}) /
        (Nat.choose p k : ℝ)
        ≤ (∑ _x : Solution p k, 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) /
            (Nat.choose p k : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hchoose_pos.le
      exact prob_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow hd hdk hkp hk2 hk' hε hγ x
    _ = 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
      rw [Finset.sum_const, Finset.card_univ, card_solution, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hchoose_pos.ne']

/-! ### 2. Main Partial Recovery Upper Bound (Theorem 1) -/

private lemma hasRate_nonneg {q : ℕ → ℕ} {α : ℝ} (hq : HasRate q α) : 0 ≤ α := by
  have h_nonneg : ∀ᶠ p : ℕ in atTop, 0 ≤ logRatio p (q p : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with p hp
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    rw [logRatio_def]
    rcases eq_or_ne (q p) 0 with h0 | hne
    · simp [h0]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne))
        hlog_pos.le
  exact ge_of_tendsto ((hasRate_def _ _).mp hq) h_nonneg

private lemma tendsto_nat_mul_rpow_neg_zero {k' : ℕ → ℕ} {αk' εtilde : ℝ}
    (hk' : HasRate k' αk') (hk'_pos : ∀ᶠ p in atTop, 1 ≤ k' p) (hεtilde : 0 < εtilde) :
    Tendsto (fun p ↦ (k' p : ℝ) * (p : ℝ) ^ (-(αk' + εtilde))) atTop (𝓝 0) := by
  have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun p : ℕ ↦ logRatio p (k' p : ℝ) - (αk' + εtilde)) atTop
      (𝓝 (αk' - (αk' + εtilde))) :=
    ((hasRate_def _ _).mp hk').sub_const (αk' + εtilde)
  have hlim_neg : αk' - (αk' + εtilde) = -εtilde := by ring
  rw [hlim_neg] at hrate
  have hmul_atBot : Tendsto (fun p : ℕ ↦ Real.log p * (logRatio p (k' p : ℝ) - (αk' + εtilde)))
      atTop atBot :=
    hlog_atTop.atTop_mul_neg (by linarith : -εtilde < 0) hrate
  have hexp : Tendsto (fun p : ℕ ↦
      Real.exp (Real.log p * (logRatio p (k' p : ℝ) - (αk' + εtilde)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul_atBot
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hk'_pos] with p hp hk'1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  have hk'_pos_real : (0 : ℝ) < k' p := by exact_mod_cast hk'1
  have harg : Real.log p * (logRatio p (k' p : ℝ) - (αk' + εtilde)) =
      Real.log (k' p : ℝ) + -(αk' + εtilde) * Real.log p := by
    rw [logRatio_def]
    field_simp [hlog_ne]
    ring
  rw [harg, Real.exp_add, Real.exp_log hk'_pos_real, Real.rpow_def_of_pos hp_pos,
    mul_comm (-(αk' + εtilde)) (Real.log p)]

private lemma achievesPartialRecovery_of_shell_threshold
    {k d k' : ℕ → ℕ} {ε γ : ℝ} {est : ∀ p, ObsVec p (d p) → Solution p (k p)}
    (hε : 0 < ε)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ k' p ≤ k p)
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (h_unif_lt : ∀ᶠ p in atTop,
      ∀ m < k' p, k p - m ≤ p - k p → gammaUBEpsilon p (k p) (d p) m ε < γ)
    (h_upper : Tendsto (fun p ↦ (k' p : ℝ) * (p : ℝ) ^ (-ε)) atTop (𝓝 0)) :
    AchievesPartialRecovery k d k' (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  have hfail_bound : ∀ᶠ p in atTop,
      0 ≤ 1 - partialRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (k' p) (est p) ∧
        1 - partialRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (k' p) (est p) ≤
          (k' p : ℝ) * (p : ℝ) ^ (-ε) := by
    filter_upwards [eventually_ge_atTop 2, hdom, hest, h_unif_lt] with
      p hp ⟨hd, hdk, hkp, hk'k⟩ hest_p hγ_m
    have _ : Nonempty (Solution p (k p)) := nonempty_solution_of_le hkp
    refine ⟨?_, ?_⟩
    · rw [partialRecoveryProb_def]
      linarith [measureReal_le_one
        (μ := jointPlantedLaw p (k p) (d p) (biasOfSNR p (k p) (d p) γ))
        (s := {ω | k' p ≤ solutionOverlap (est p ω.2) ω.1})]
    · have hub := one_sub_partialRecoveryProb_le_sum_overlapShell hd hdk hkp
        (biasOfSNR p (k p) (d p) γ) hk'k hest_p
      have hinv_sqrt_pi : 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) ≤ (p : ℝ) ^ (-ε) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have h1_le_pi : 1 ≤ Real.sqrt Real.pi := by
          rw [Real.le_sqrt' one_pos]
          linarith [Real.pi_gt_d2]
        rw [one_div, mul_inv, mul_comm (Real.sqrt Real.pi)⁻¹, ← Real.rpow_neg hp_pos.le]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1_le_pi)
      refine hub.trans ?_
      calc
        ∑ m ∈ Finset.range (k' p),
            (jointPlantedLaw p (k p) (d p) (biasOfSNR p (k p) (d p) γ)).real
              {ω | ∃ xHat ∈ overlapShell ω.1 m,
                subhypergraphScore (d p) ω.2 ω.1 < subhypergraphScore (d p) ω.2 xHat}
            ≤ ∑ _m ∈ Finset.range (k' p), (p : ℝ) ^ (-ε) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : m < k' p := Finset.mem_range.mp hm
          by_cases hpk_m : k p - m ≤ p - k p
          · refine le_trans ?_ hinv_sqrt_pi
            rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · exact jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow
                hp hd hdk hkp (lt_of_lt_of_le hm_lt hk'k) hε (hγ_m 0 hm_lt hpk_m)
            · exact jointPlantedLaw_max_overlapShell_gt_le_inv_sqrt_pi_mul_pow
                hd hdk hkp (by omega : 2 ≤ k p) (lt_of_lt_of_le hm_lt hk'k) hε
                (hγ_m m hm_lt hpk_m)
          · have hset : {ω : Solution p (k p) × ObsVec p (d p) |
                ∃ xHat ∈ overlapShell ω.1 m,
                  subhypergraphScore (d p) ω.2 ω.1 < subhypergraphScore (d p) ω.2 xHat} = ∅ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                overlapShell_eq_empty_of_lt (k' := m) ω.1 (by omega) (by omega),
                Finset.notMem_empty, false_and, exists_false]
            rw [hset, measureReal_empty]
            positivity
        _ = (k' p : ℝ) * (p : ℝ) ^ (-ε) := by simp [nsmul_eq_mul]
  have h_fail_zero : Tendsto
      (fun p ↦ 1 - partialRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (k' p) (est p))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (hfail_bound.mono fun _ h ↦ h.1) (hfail_bound.mono fun _ h ↦ h.2)
  rw [achievesPartialRecovery_def]
  have hrec : Tendsto (fun p ↦
      1 - (1 - partialRecoveryProb (d p) (biasOfSNR p (k p) (d p) γ) (k' p) (est p)))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h_fail_zero
  rw [sub_zero] at hrec
  refine hrec.congr fun p ↦ ?_
  ring

/-- Main partial recovery upper bound (Theorem 1):
if `HasRate k αk`, `HasRate k' αk'`, `HasRate (fun p ↦ k p - k' p) αkSub`, eventually
`1 ≤ d p ≤ k p ≤ p` and `1 ≤ k' p ≤ k p`, `est p` is eventually an MLE estimator, and
`gammaUBPartial αk αkSub αk' < γ`, then `est` achieves $k'$-partial recovery at SNR $\gamma$. -/
theorem achievesPartialRecovery_of_gt_gammaUBPartial
    {k d k' : ℕ → ℕ} {αk αk' αkSub γ : ℝ} {est : ∀ p, ObsVec p (d p) → Solution p (k p)}
    (hk : HasRate k αk) (hk' : HasRate k' αk') (hkSub : HasRate (fun p ↦ k p - k' p) αkSub)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ 1 ≤ k' p ∧ k' p ≤ k p)
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ : gammaUBPartial αk αkSub αk' < γ) :
    AchievesPartialRecovery k d k' (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  have hαk'_nonneg : 0 ≤ αk' := hasRate_nonneg hk'
  let f : ℝ → ℝ := fun x ↦
    Real.sqrt (1 + αk - 2 * αkSub + αk' + x) + Real.sqrt (αk - αkSub + αk' + x)
  have hf_cont : Continuous f := by
    refine Continuous.add ?_ ?_ <;> exact Continuous.sqrt (by fun_prop)
  have hf0 : f 0 = gammaUBPartial αk αkSub αk' := by
    dsimp [f]
    rw [gammaUBPartial_def, add_zero, add_zero]
  have hnhds : f ⁻¹' Set.Iio γ ∈ 𝓝 (0 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (by rw [hf0]; exact isOpen_Iio.mem_nhds hγ)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let εtilde : ℝ := δ / 2
  have hεtilde_pos : 0 < εtilde := by positivity
  have hf_lt : f εtilde < γ := by
    refine hδ_ball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos hεtilde_pos]
    exact half_lt_self hδ_pos
  let ε : ℝ := αk' + εtilde
  have hε_pos : 0 < ε := by linarith
  have hk_lim : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hks_lim : Tendsto (fun p ↦ logRatio p ((k p - k' p : ℕ) : ℝ)) atTop (𝓝 αkSub) :=
    (hasRate_def _ _).mp hkSub
  have hinv1 : Tendsto (fun p : ℕ ↦ (1 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv2 : Tendsto (fun p : ℕ ↦ (2 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrhs_lim : Tendsto (fun p : ℕ ↦
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k p : ℝ) -
          2 * logRatio p ((k p - k' p : ℕ) : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k p : ℝ) -
          logRatio p ((k p - k' p : ℕ) : ℝ) + ε)) atTop (𝓝 (f εtilde)) := by
    have h1 : Tendsto (fun p : ℕ ↦
        (1 : ℝ) + 2 / Real.log p + logRatio p (k p : ℝ) -
          2 * logRatio p ((k p - k' p : ℕ) : ℝ) + ε) atTop
        (𝓝 (1 + αk - 2 * αkSub + αk' + εtilde)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).add hk_lim).sub
        (hks_lim.const_mul 2) |>.add_const ε
      convert h using 2
      dsimp [ε]
      ring
    have h2 : Tendsto (fun p : ℕ ↦
        1 / Real.log p + logRatio p (k p : ℝ) -
          logRatio p ((k p - k' p : ℕ) : ℝ) + ε) atTop
        (𝓝 (αk - αkSub + αk' + εtilde)) := by
      have h := ((hinv1.add hk_lim).sub hks_lim).add_const ε
      convert h using 2
      dsimp [ε]
      ring
    exact h1.sqrt.add h2.sqrt
  have h_unif_lt : ∀ᶠ p in atTop,
      ∀ m < k' p, k p - m ≤ p - k p → gammaUBEpsilon p (k p) (d p) m ε < γ := by
    filter_upwards [eventually_ge_atTop 2, hdom, hrhs_lim.eventually (gt_mem_nhds hf_lt)] with
      p hp ⟨hd, hdk, hkp, _, hk'k⟩ hrhs m hm hpk_m
    rcases lt_or_eq_of_le hk'k with hlt | heq
    · exact (gammaUBEpsilon_le_uniform_of_lt hp hd hdk hkp hlt hm hpk_m hε_pos).trans_lt hrhs
    · have hlog0 : logRatio p ((k p - k' p : ℕ) : ℝ) = 0 := by
        rw [heq, Nat.sub_self, Nat.cast_zero, logRatio_def, Real.log_zero, zero_div]
      have hub := gammaUBEpsilon_le_uniform_of_lt_exact hp hd hdk hkp (heq ▸ hm) hpk_m hε_pos
      rw [hlog0, mul_zero, sub_zero, sub_zero] at hrhs
      exact hub.trans_lt hrhs
  have hdom' : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ k' p ≤ k p :=
    hdom.mono fun _ ⟨hd, hdk, hkp, _, hk'k⟩ ↦ ⟨hd, hdk, hkp, hk'k⟩
  have h_upper : Tendsto (fun p ↦ (k' p : ℝ) * (p : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    tendsto_nat_mul_rpow_neg_zero hk' (hdom.mono fun _ h ↦ h.2.2.2.1) hεtilde_pos
  exact achievesPartialRecovery_of_shell_threshold hε_pos hdom' hest h_unif_lt h_upper

/-- Existential partial recovery upper bound (Theorem 1) instantiated by `canonicalMLE`:
assuming `∀ p, k p ≤ p` so `Solution p (k p)` is nonempty for every `p`, `canonicalMLE` is an
MLE estimator achieving $k'$-partial recovery whenever `gammaUBPartial αk αkSub αk' < γ`. -/
theorem exists_achievesPartialRecovery_of_gt_gammaUBPartial
    {k d k' : ℕ → ℕ} {αk αk' αkSub γ : ℝ}
    (hk : HasRate k αk) (hk' : HasRate k' αk') (hkSub : HasRate (fun p ↦ k p - k' p) αkSub)
    (hkp_all : ∀ p, k p ≤ p)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ 1 ≤ k' p ∧ k' p ≤ k p)
    (hγ : gammaUBPartial αk αkSub αk' < γ) :
    ∃ est : ∀ p, ObsVec p (d p) → Solution p (k p),
      (∀ p, IsMLEEstimator (d p) (est p)) ∧
        AchievesPartialRecovery k d k' (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  let est : ∀ p, ObsVec p (d p) → Solution p (k p) := fun p ↦
    let _ := nonempty_solution_of_le (hkp_all p)
    canonicalMLE p (k p) (d p)
  have hest : ∀ p, IsMLEEstimator (d p) (est p) := fun p ↦ by
    have _ := nonempty_solution_of_le (hkp_all p)
    exact isMLEEstimator_canonicalMLE p (k p) (d p)
  have hdom' : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ 1 ≤ k' p ∧ k' p ≤ k p := by
    filter_upwards [hdom] with p ⟨hd, hdk, hk'1, hk'k⟩
    exact ⟨hd, hdk, hkp_all p, hk'1, hk'k⟩
  exact ⟨est, hest, achievesPartialRecovery_of_gt_gammaUBPartial hk hk' hkSub hdom'
    (Eventually.of_forall hest) hγ⟩

/-! ### 3. Exact and Linear-Fraction Recovery (Lemma 2) -/

/-- Exact recovery upper bound (Lemma 2):
any eventual MLE estimator achieves exact recovery whenever `gammaUBExact αk < γ`. -/
theorem achievesExactRecovery_of_gt_gammaUBExact
    {k d : ℕ → ℕ} {αk γ : ℝ} {est : ∀ p, ObsVec p (d p) → Solution p (k p)}
    (hk : HasRate k αk)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p)
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ : gammaUBExact αk < γ) :
    AchievesExactRecovery k d (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  rw [achievesExactRecovery_iff_partial]
  have hαk_nonneg : 0 ≤ αk := hasRate_nonneg hk
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + 2 * αk + x) + Real.sqrt (2 * αk + x)
  have hf_cont : Continuous f := by
    refine Continuous.add ?_ ?_ <;> exact Continuous.sqrt (by fun_prop)
  have hf0 : f 0 = gammaUBExact αk := by
    dsimp [f]
    rw [gammaUBExact_def, add_zero, add_zero]
  have hnhds : f ⁻¹' Set.Iio γ ∈ 𝓝 (0 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (by rw [hf0]; exact isOpen_Iio.mem_nhds hγ)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let εtilde : ℝ := δ / 2
  have hεtilde_pos : 0 < εtilde := by positivity
  have hf_lt : f εtilde < γ := by
    refine hδ_ball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos hεtilde_pos]
    exact half_lt_self hδ_pos
  let ε : ℝ := αk + εtilde
  have hε_pos : 0 < ε := by linarith
  have hk_lim : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hinv1 : Tendsto (fun p : ℕ ↦ (1 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv2 : Tendsto (fun p : ℕ ↦ (2 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrhs_lim : Tendsto (fun p : ℕ ↦
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k p : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k p : ℝ) + ε)) atTop (𝓝 (f εtilde)) := by
    have h1 : Tendsto (fun p : ℕ ↦
        (1 : ℝ) + 2 / Real.log p + logRatio p (k p : ℝ) + ε) atTop
        (𝓝 (1 + 2 * αk + εtilde)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).add hk_lim).add_const ε
      convert h using 2
      dsimp [ε]
      ring
    have h2 : Tendsto (fun p : ℕ ↦
        1 / Real.log p + logRatio p (k p : ℝ) + ε) atTop
        (𝓝 (2 * αk + εtilde)) := by
      have h := (hinv1.add hk_lim).add_const ε
      convert h using 2
      dsimp [ε]
      ring
    exact h1.sqrt.add h2.sqrt
  have h_unif_lt : ∀ᶠ p in atTop,
      ∀ m < k p, k p - m ≤ p - k p → gammaUBEpsilon p (k p) (d p) m ε < γ := by
    filter_upwards [eventually_ge_atTop 2, hdom, hrhs_lim.eventually (gt_mem_nhds hf_lt)] with
      p hp ⟨hd, hdk, hkp⟩ hrhs m hm hpk_m
    exact (gammaUBEpsilon_le_uniform_of_lt_exact hp hd hdk hkp hm hpk_m hε_pos).trans_lt hrhs
  have hdom' : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ k p ≤ k p :=
    hdom.mono fun _ ⟨hd, hdk, hkp⟩ ↦ ⟨hd, hdk, hkp, le_rfl⟩
  have h_upper : Tendsto (fun p ↦ (k p : ℝ) * (p : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    tendsto_nat_mul_rpow_neg_zero hk (hdom.mono fun _ ⟨hd, hdk, _⟩ ↦ le_trans hd hdk) hεtilde_pos
  exact achievesPartialRecovery_of_shell_threshold hε_pos hdom' hest h_unif_lt h_upper

/-- Existential exact recovery upper bound (Lemma 2) instantiated by
`canonicalMLE` when `∀ p, k p ≤ p`. -/
theorem exists_achievesExactRecovery_of_gt_gammaUBExact
    {k d : ℕ → ℕ} {αk γ : ℝ}
    (hk : HasRate k αk)
    (hkp_all : ∀ p, k p ≤ p)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p)
    (hγ : gammaUBExact αk < γ) :
    ∃ est : ∀ p, ObsVec p (d p) → Solution p (k p),
      (∀ p, IsMLEEstimator (d p) (est p)) ∧
        AchievesExactRecovery k d (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  let est : ∀ p, ObsVec p (d p) → Solution p (k p) := fun p ↦
    let _ := nonempty_solution_of_le (hkp_all p)
    canonicalMLE p (k p) (d p)
  have hest : ∀ p, IsMLEEstimator (d p) (est p) := fun p ↦ by
    have _ := nonempty_solution_of_le (hkp_all p)
    exact isMLEEstimator_canonicalMLE p (k p) (d p)
  have hdom' : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p := by
    filter_upwards [hdom] with p ⟨hd, hdk⟩
    exact ⟨hd, hdk, hkp_all p⟩
  exact ⟨est, hest,
    achievesExactRecovery_of_gt_gammaUBExact hk hdom' (Eventually.of_forall hest) hγ⟩

private lemma hasRate_of_ratio_tendsto {k q : ℕ → ℕ} {αk c : ℝ}
    (hk : HasRate k αk) (hc : 0 < c)
    (hk_pos : ∀ᶠ p in atTop, 1 ≤ k p)
    (hratio : Tendsto (fun p ↦ (q p : ℝ) / (k p : ℝ)) atTop (𝓝 c)) :
    HasRate q αk := by
  rw [hasRate_def]
  have hlog_c : Tendsto (fun p : ℕ ↦ Real.log ((q p : ℝ) / (k p : ℝ))) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hratio
  have hlog_div : Tendsto (fun p : ℕ ↦ Real.log ((q p : ℝ) / (k p : ℝ)) / Real.log p)
      atTop (𝓝 0) :=
    hlog_c.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun p : ℕ ↦
      logRatio p (k p : ℝ) + Real.log ((q p : ℝ) / (k p : ℝ)) / Real.log p) atTop (𝓝 (αk + 0)) :=
    ((hasRate_def _ _).mp hk).add hlog_div
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hk_pos, hratio.eventually (lt_mem_nhds hc)] with
    p hp hk1 hpos
  have hk_real : (0 : ℝ) < k p := by exact_mod_cast hk1
  have hq_real : (0 : ℝ) < q p := (div_pos_iff_of_pos_right hk_real).mp hpos
  rw [logRatio_def, logRatio_def, Real.log_div hq_real.ne' hk_real.ne']
  ring

/-- Linear-fraction partial recovery upper bound (Lemma 2):
when `k' p / k p → lam ∈ (0, 1)`, any eventual MLE estimator achieves `k'`-partial recovery
whenever `gammaUBLinear αk < γ`. -/
theorem achievesPartialRecovery_linear_of_gt_gammaUBLinear
    {k d k' : ℕ → ℕ} {αk lam γ : ℝ} {est : ∀ p, ObsVec p (d p) → Solution p (k p)}
    (hk : HasRate k αk)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hratio : Tendsto (fun p ↦ (k' p : ℝ) / (k p : ℝ)) atTop (𝓝 lam))
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p)
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ : gammaUBLinear αk < γ) :
    AchievesPartialRecovery k d k' (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  have hk_pos : ∀ᶠ p in atTop, 1 ≤ k p := hdom.mono fun _ ⟨hd, hdk, _⟩ ↦ le_trans hd hdk
  have hratio_Ioo : ∀ᶠ p in atTop, 0 < (k' p : ℝ) / (k p : ℝ) ∧ (k' p : ℝ) / (k p : ℝ) < 1 :=
    hratio.eventually (Ioo_mem_nhds hlam₀ hlam₁)
  have hk'_bounds : ∀ᶠ p in atTop, 1 ≤ k' p ∧ k' p ≤ k p := by
    filter_upwards [hk_pos, hratio_Ioo] with p hk1 ⟨h0, h1⟩
    have hk_real : (0 : ℝ) < k p := by exact_mod_cast hk1
    have hq_pos : (0 : ℝ) < k' p := (div_pos_iff_of_pos_right hk_real).mp h0
    have hq_lt : (k' p : ℝ) < k p := (div_lt_one hk_real).mp h1
    exact ⟨Nat.pos_of_ne_zero (by exact_mod_cast hq_pos.ne'), by exact_mod_cast hq_lt.le⟩
  have hk' : HasRate k' αk := hasRate_of_ratio_tendsto hk hlam₀ hk_pos hratio
  have hratio_sub : Tendsto (fun p ↦ ((k p - k' p : ℕ) : ℝ) / (k p : ℝ)) atTop (𝓝 (1 - lam)) := by
    have hlim : Tendsto (fun p : ℕ ↦ 1 - (k' p : ℝ) / (k p : ℝ)) atTop (𝓝 (1 - lam)) :=
      tendsto_const_nhds.sub hratio
    refine hlim.congr' ?_
    filter_upwards [hk_pos, hk'_bounds] with p hk1 ⟨_, hk'k⟩
    have hk_ne : (k p : ℝ) ≠ 0 := by exact_mod_cast (by omega : k p ≠ 0)
    rw [Nat.cast_sub hk'k, sub_div, div_self hk_ne]
  have hkSub : HasRate (fun p ↦ k p - k' p) αk :=
    hasRate_of_ratio_tendsto hk (sub_pos.mpr hlam₁) hk_pos hratio_sub
  have hdom' : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ 1 ≤ k' p ∧ k' p ≤ k p := by
    filter_upwards [hdom, hk'_bounds] with p ⟨hd, hdk, hkp⟩ ⟨hk'1, hk'k⟩
    exact ⟨hd, hdk, hkp, hk'1, hk'k⟩
  have hγ' : gammaUBPartial αk αk αk < γ := by
    rwa [gammaUBPartial_def,
      show 1 + αk - 2 * αk + αk = 1 by ring,
      show αk - αk + αk = αk by ring,
      Real.sqrt_one, ← gammaUBLinear_def]
  exact achievesPartialRecovery_of_gt_gammaUBPartial hk hk' hkSub hdom' hest hγ'

/-- Concrete floor specialization of linear-fraction partial recovery (Lemma 2)
for `k' p = Nat.floor (lam * k p)` when `Tendsto k atTop atTop`. -/
theorem achievesPartialRecovery_floor_linear_of_gt_gammaUBLinear
    {k d : ℕ → ℕ} {αk lam γ : ℝ} {est : ∀ p, ObsVec p (d p) → Solution p (k p)}
    (hk : HasRate k αk) (hk_top : Tendsto k atTop atTop)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p)
    (hest : ∀ᶠ p in atTop, IsMLEEstimator (d p) (est p))
    (hγ : gammaUBLinear αk < γ) :
    AchievesPartialRecovery k d (fun p ↦ Nat.floor (lam * (k p : ℝ)))
      (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  have hratio : Tendsto (fun p ↦ ((Nat.floor (lam * (k p : ℝ)) : ℕ) : ℝ) / (k p : ℝ))
      atTop (𝓝 lam) := by
    have hinv : Tendsto (fun p : ℕ ↦ lam - 1 / (k p : ℝ)) atTop (𝓝 (lam - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hk_top))
    rw [sub_zero] at hinv
    have hbound : ∀ᶠ p : ℕ in atTop,
        lam - 1 / (k p : ℝ) ≤ ((Nat.floor (lam * (k p : ℝ)) : ℕ) : ℝ) / (k p : ℝ) ∧
          ((Nat.floor (lam * (k p : ℝ)) : ℕ) : ℝ) / (k p : ℝ) ≤ lam := by
      filter_upwards [hk_top.eventually_ge_atTop 1] with p hk1
      have hk_pos : (0 : ℝ) < k p := by exact_mod_cast hk1
      have hnonneg : 0 ≤ lam * (k p : ℝ) := mul_nonneg hlam₀.le hk_pos.le
      have hfloor_le : (Nat.floor (lam * (k p : ℝ)) : ℝ) ≤ lam * (k p : ℝ) :=
        Nat.floor_le hnonneg
      have hlt_floor : lam * (k p : ℝ) < (Nat.floor (lam * (k p : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      constructor
      · rw [le_div_iff₀ hk_pos]
        nlinarith [mul_div_cancel₀ (1 : ℝ) hk_pos.ne']
      · rw [div_le_iff₀ hk_pos]
        exact hfloor_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  exact achievesPartialRecovery_linear_of_gt_gammaUBLinear hk hlam₀ hlam₁ hratio hdom hest hγ

private lemma hasRate_sqrt_nat : HasRate (fun p ↦ Nat.sqrt p) (1 / 2) := by
  have hlim : Tendsto (fun p : ℕ ↦ logRatio p (Nat.sqrt p : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hbound : ∀ᶠ p : ℕ in atTop,
        Real.log (Real.sqrt p / 2) / Real.log p ≤ logRatio p (Nat.sqrt p : ℝ) ∧
          logRatio p (Nat.sqrt p : ℝ) ≤ Real.log (Real.sqrt p) / Real.log p := by
      filter_upwards [eventually_ge_atTop 4] with p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hsq_pos : 2 ≤ Nat.sqrt p := by
        rw [Nat.le_sqrt]
        omega
      have hle_sqrt : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
        rw [Real.le_sqrt' (by positivity)]
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le p : Nat.sqrt p ^ 2 ≤ p)
      have hge_half : Real.sqrt p / 2 ≤ (Nat.sqrt p : ℝ) := by
        have hlt : Real.sqrt p < (Nat.sqrt p : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]
          have h1 : p < (Nat.sqrt p + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt p
          exact_mod_cast h1
        have h1 : (1 : ℝ) ≤ Nat.sqrt p := by exact_mod_cast (by omega : 1 ≤ Nat.sqrt p)
        linarith
      rw [logRatio_def]
      refine ⟨div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hge_half) hlog_pos.le,
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle_sqrt) hlog_pos.le⟩
    have hupper : Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p) / Real.log p) atTop (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          Real.log (Real.sqrt p) / Real.log p = (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with p hp
        have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
        field_simp [hlog_ne]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hlower :
        Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p / 2) / Real.log p) atTop (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          Real.log (Real.sqrt p / 2) / Real.log p =
            (1 / 2 : ℝ) - Real.log 2 / Real.log p := by
        filter_upwards [eventually_ge_atTop 2] with p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
        rw [Real.log_div (Real.sqrt_pos.mpr hp_pos).ne' two_ne_zero, Real.sqrt_eq_rpow,
          Real.log_rpow hp_pos]
        field_simp [hlog_ne]
      have hlim_sub : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) - Real.log 2 / Real.log p) atTop
          (𝓝 ((1 / 2 : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      rw [sub_zero] at hlim_sub
      exact hlim_sub.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  rwa [hasRate_def]

/-- Non-vacuity witness for exact recovery: `k p = Nat.sqrt p`, `d _ = 2`, `αk = 1 / 2`,
`γ = 3`, and `canonicalMLE` satisfy all hypotheses of `achievesExactRecovery_of_gt_gammaUBExact`
and achieve asymptotic exact recovery. -/
theorem exists_nonvacuous_exactRecovery_witness :
    ∃ (k d : ℕ → ℕ) (αk γ : ℝ) (est : ∀ p, ObsVec p (d p) → Solution p (k p)),
      HasRate k αk ∧
        gammaUBExact αk < γ ∧
        (∀ p, k p ≤ p) ∧
        (∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p) ∧
        (∀ p, IsMLEEstimator (d p) (est p)) ∧
        AchievesExactRecovery k d (fun p ↦ biasOfSNR p (k p) (d p) γ) est := by
  have hkp_all : ∀ p : ℕ, Nat.sqrt p ≤ p := by
    intro p
    cases p with
    | zero => simp
    | succ n =>
      have hsq : Nat.sqrt (n + 1) * Nat.sqrt (n + 1) ≤ n + 1 := Nat.sqrt_le (n + 1)
      nlinarith
  let est : ∀ p, ObsVec p 2 → Solution p (Nat.sqrt p) := fun p ↦
    let _ := nonempty_solution_of_le (hkp_all p)
    canonicalMLE p (Nat.sqrt p) 2
  have hest : ∀ p, IsMLEEstimator 2 (est p) := fun p ↦ by
    have _ := nonempty_solution_of_le (hkp_all p)
    exact isMLEEstimator_canonicalMLE p (Nat.sqrt p) 2
  have hγ : gammaUBExact (1 / 2 : ℝ) < 3 := by
    rw [gammaUBExact_def, show 1 + 2 * (1 / 2 : ℝ) = 2 by norm_num,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.sqrt_one]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hdom : ∀ᶠ p in atTop, 1 ≤ (2 : ℕ) ∧ 2 ≤ Nat.sqrt p := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    exact ⟨by omega, Nat.le_sqrt.mpr (by omega)⟩
  have hdom_full : ∀ᶠ p in atTop, 1 ≤ (2 : ℕ) ∧ 2 ≤ Nat.sqrt p ∧ Nat.sqrt p ≤ p := by
    filter_upwards [hdom] with p ⟨hd, hdk⟩
    exact ⟨hd, hdk, hkp_all p⟩
  exact ⟨Nat.sqrt, fun _ ↦ 2, 1 / 2, 3, est, hasRate_sqrt_nat, hγ, hkp_all, hdom, hest,
    achievesExactRecovery_of_gt_gammaUBExact hasRate_sqrt_nat hdom_full
      (Eventually.of_forall hest) hγ⟩

end Papers.arxiv_2011_11500

end
