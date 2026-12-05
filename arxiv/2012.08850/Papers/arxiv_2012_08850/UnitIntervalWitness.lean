module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08850.EmpiricalConvergence

import Mathlib.Analysis.PSeries
import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import PaperLib.Probability.Concentration.EmpiricalL1

/-!
# Finite-Sample Concentration Witness on the Unit Interval

This module constructs an explicit finite-sample `1`-Wasserstein concentration guarantee `(β, ε)`
for the atomless uniform distribution `Papers.arxiv_2012_08850.uniformUnitInterval` on
`Set.Icc (0 : ℝ) 1`, proving
`Papers.arxiv_2012_08850.exists_isFiniteSampleGuarantee_uniformUnitInterval`
via dyadic-grid quantization and uniform Hoeffding bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.exists_isFiniteSampleGuarantee_uniformUnitInterval`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III:

* Non-degenerate continuous-distribution witness verifying `IsFiniteSampleGuarantee`:
  `exists_isFiniteSampleGuarantee_uniformUnitInterval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section UnitIntervalWitness

private def unitCell (M : ℕ) (k : Fin M) : Set (Set.Icc (0 : ℝ) 1) :=
  if k.val + 1 < M then
    {x | (k.val : ℝ) / (M : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < ((k.val : ℝ) + 1) / (M : ℝ)}
  else
    {x | (k.val : ℝ) / (M : ℝ) ≤ (x : ℝ)}

private noncomputable def unitCenter (M : ℕ) (k : Fin M) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k.val : ℝ) / (M : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr k.isLt.le) (Nat.cast_nonneg _)⟩

private lemma measurableSet_unitCell (M : ℕ) (k : Fin M) : MeasurableSet (unitCell M k) := by
  unfold unitCell
  split_ifs
  · exact measurable_subtype_coe measurableSet_Ico
  · exact measurable_subtype_coe measurableSet_Ici

private lemma pairwise_disjoint_unitCell (M : ℕ) (hM : 0 < M) :
    Pairwise (Disjoint on unitCell M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlt : ∀ {i j : Fin M}, i < j → Disjoint (unitCell M i) (unitCell M j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi_lt : i.val + 1 < M := Nat.succ_le_of_lt hij |>.trans_lt j.isLt
    have hxi' : (x : ℝ) < ((i.val : ℝ) + 1) / (M : ℝ) := by
      unfold unitCell at hxi
      rw [ite_eq_left hi_lt] at hxi
      exact hxi.2
    have hxj' : (j.val : ℝ) / (M : ℝ) ≤ (x : ℝ) := by
      unfold unitCell at hxj
      split_ifs at hxj with hj_lt
      · exact hxj.1
      · exact hxj
    have hij_le : ((i.val : ℝ) + 1) / (M : ℝ) ≤ (j.val : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) hM_pos.le
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma iUnion_unitCell (M : ℕ) (hM : 0 < M) :
    (⋃ k : Fin M, unitCell M k) = Set.univ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
  · refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ?_⟩
    unfold unitCell
    have hnot : ¬ ((⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).val + 1 < M) := by
      simp only
      omega
    rw [ite_eq_right hnot, mem_ofPred_eq, hx1]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le M 1)) hM_pos.le
  · let j : ℕ := ⌊(x : ℝ) * (M : ℝ)⌋₊
    have hxm_lt : (x : ℝ) * (M : ℝ) < (M : ℝ) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hx1 hM_pos
    have hj_lt : j < M := (Nat.floor_lt (mul_nonneg x.2.1 hM_pos.le)).mpr hxm_lt
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    have hlow : (j : ℝ) / (M : ℝ) ≤ (x : ℝ) :=
      (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg x.2.1 hM_pos.le))
    have hhigh : (x : ℝ) < ((j : ℝ) + 1) / (M : ℝ) :=
      (lt_div_iff₀ hM_pos).mpr (Nat.lt_floor_add_one _)
    unfold unitCell
    split_ifs
    · exact ⟨hlow, hhigh⟩
    · exact hlow

private lemma dist_quantizeMap_unitCell_le {M : ℕ} (hM : 0 < M) (x : Set.Icc (0 : ℝ) 1) :
    dist x (quantizeMap (unitCell M) (unitCenter M) x) ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_unitCell M hM ▸ mem_univ x)
  rw [quantizeMap_of_mem (pairwise_disjoint_unitCell M hM) (unitCenter M) hk,
    Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) - (k.val : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
  have hstep : ((k.val : ℝ) + 1) / (M : ℝ) - (k.val : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
  unfold unitCell at hk
  split_ifs at hk with hk_lt
  · rw [abs_of_nonneg (sub_nonneg.mpr hk.1)]
    linarith [hk.2]
  · have hk_eq : k.val + 1 = M := by omega
    have h1 : ((k.val : ℝ) + 1) / (M : ℝ) = 1 := by
      rw [show (k.val : ℝ) + 1 = (M : ℝ) by exact_mod_cast hk_eq, div_self hM_pos.ne']
    have hx_le : (x : ℝ) ≤ ((k.val : ℝ) + 1) / (M : ℝ) := x.2.2.trans_eq h1.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith

private lemma dist_uniformUnitInterval_empirical_le_of_cell_dev {N : ℕ+} {M : ℕ} (hM : 0 < M)
    {ξ : Fin N → Set.Icc (0 : ℝ) 1} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdev : ∀ k : Fin M,
      |((N : ℝ)⁻¹ * ∑ i : Fin N, (unitCell M k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (ξ i)) -
        (volume : Measure (Set.Icc (0 : ℝ) 1)).real (unitCell M k)| ≤ δ) :
    dist uniformUnitInterval (empiricalWasserstein1 N ξ) ≤ 2 / (M : ℝ) + (M : ℝ) * δ := by
  let I01 := Set.Icc (0 : ℝ) 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let Q := unitCell M
  let c := unitCenter M
  let T : I01 → I01 := quantizeMap Q c
  have hQ_meas := measurableSet_unitCell M
  have hQ_disj := pairwise_disjoint_unitCell M hM
  have hQ_cov := iUnion_unitCell M hM
  have hT_meas : Measurable T := measurable_quantizeMap hQ_meas hQ_disj hQ_cov c
  let μ : Measure I01 := (volume : Measure I01)
  let emp : Measure I01 := (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure I01)
  let empQ : Measure I01 := (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ ξ) : Measure I01)
  have htri : TauCeti.wassersteinEDist 1 μ emp ≤
      TauCeti.wassersteinEDist 1 μ (μ.map T) +
        TauCeti.wassersteinEDist 1 (μ.map T) empQ +
        TauCeti.wassersteinEDist 1 empQ emp :=
    (TauCeti.wassersteinEDist_triangle (X := I01) measurable_edist le_rfl μ (μ.map T) emp).trans
      ((add_le_add le_rfl (TauCeti.wassersteinEDist_triangle (X := I01) measurable_edist le_rfl
        (μ.map T) empQ emp)).trans_eq (add_assoc _ _ _).symm)
  have hb1 : TauCeti.wassersteinEDist 1 μ (μ.map T) ≤ ENNReal.ofReal (1 / (M : ℝ)) :=
    TauCeti.wassersteinEDist_map_le_of_edist_le μ hT_meas.aemeasurable
      (ae_of_all _ fun x ↦ by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (dist_quantizeMap_unitCell_le hM x))
  have hb3 : TauCeti.wassersteinEDist 1 empQ emp ≤ ENNReal.ofReal (1 / (M : ℝ)) := by
    have hd := dist_empiricalWasserstein1_le N (T ∘ ξ) ξ
    have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (T (ξ i)) (ξ i) ≤ 1 / (M : ℝ) := by
      have hpt : ∑ i : Fin N, dist (T (ξ i)) (ξ i) ≤ ∑ _i : Fin N, (1 / (M : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [dist_comm]
          exact dist_quantizeMap_unitCell_le hM (ξ i)
      refine (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr N.ne_zero)]
    have hed : TauCeti.wassersteinEDist 1 empQ emp =
        edist (empiricalWasserstein1 N (T ∘ ξ)) (empiricalWasserstein1 N ξ) := by
      simp [TauCeti.WassersteinSpace.edist_def, empQ, emp]
    rw [hed, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hd.trans hsum)
  have hb2 : TauCeti.wassersteinEDist 1 (μ.map T) empQ ≤ ENNReal.ofReal ((M : ℝ) * δ) := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    dsimp only [empQ, T, Q]
    rw [map_quantizeMap μ hQ_meas hQ_disj hQ_cov c, quantizedMeasure_eq_finiteProbMeasure,
      empiricalMeasureOfFintype_comp_quantizeMap hQ_meas hQ_disj hQ_cov c ξ]
    have hw_μ : IsWeightVec (quantizedWeights μ Q) :=
      isWeightVec_quantizedWeights hQ_meas hQ_disj (by rw [hQ_cov, Set.compl_univ, measure_empty])
    have hw_emp : IsWeightVec (quantizedWeights emp Q) :=
      isWeightVec_quantizedWeights hQ_meas hQ_disj (by rw [hQ_cov, Set.compl_univ, measure_empty])
    have hcdist : ∀ i j : Fin M, dist (c i) (c j) ≤ 1 := fun i j ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [(c i).2.1, (c i).2.2, (c j).2.1, (c j).2.2]
    refine (wassersteinEDist_one_finiteProbMeasure_le_of_dist_le c hw_μ hw_emp hcdist).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hterm : ∀ k : Fin M, |quantizedWeights μ Q k - quantizedWeights emp Q k| ≤ δ := fun k ↦ by
      have hemp_k : (emp (Q k)).toReal =
          (N : ℝ)⁻¹ * ∑ i : Fin N, (Q k).indicator (1 : I01 → ℝ) (ξ i) := by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (hQ_meas k), Fintype.card_fin,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum fun i _ ↦ by
            by_cases hx : ξ i ∈ Q k
            · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact ENNReal.one_ne_top
            · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : ξ i ∈ Q k
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply,
            ENNReal.toReal_one]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.toReal_zero]
      rw [abs_sub_comm, quantizedWeights_def, quantizedWeights_def, hemp_k, ← Measure.real_def]
      exact hdev k
    have hsum_le : ∑ k : Fin M, |quantizedWeights μ Q k - quantizedWeights emp Q k| ≤
        (M : ℝ) * δ :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      abs_nonneg (quantizedWeights μ Q k - quantizedWeights emp Q k)]
  have htot : TauCeti.wassersteinEDist 1 μ emp ≤ ENNReal.ofReal (2 / (M : ℝ) + (M : ℝ) * δ) := by
    refine htri.trans ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [TauCeti.WassersteinSpace.dist_def, toMeasure_uniformUnitInterval,
    toProbabilityMeasure_empiricalWasserstein1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

private lemma tendsto_unitInterval_eps :
    let β : ℕ+ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1) ^ 2
    let M : ℕ+ → ℕ := fun N ↦ Nat.sqrt (Nat.sqrt N) + 1
    Tendsto (fun N : ℕ+ ↦ 2 / (M N : ℝ) +
      (M N : ℝ) * Real.sqrt (Real.log (2 * (M N : ℝ) / β N) / (2 * (N : ℝ)))) atTop (𝓝 0) := by
  intro β M
  have hM_tendsto : Tendsto (fun N : ℕ+ ↦ (M N : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ?_
    obtain ⟨K, hK⟩ := exists_nat_ge B
    refine ⟨⟨(K * K) * (K * K) + 1, Nat.succ_pos _⟩, fun N hN ↦ ?_⟩
    have hN_val : (K * K) * (K * K) ≤ (N : ℕ) := by
      have hle : (K * K) * (K * K) + 1 ≤ (N : ℕ) := hN
      omega
    have hs2 : K ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hN_val)
    exact hK.trans (by dsimp only [M]; exact_mod_cast le_trans hs2 (Nat.le_succ _))
  have hterm1 : Tendsto (fun N : ℕ+ ↦ 2 / (M N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_tendsto
  let s₂ : ℕ+ → ℝ := fun N ↦ Real.sqrt (Real.sqrt (N : ℝ))
  have hpnat_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨⟨b + 1, Nat.succ_pos b⟩, fun N (hN : b + 1 ≤ (N : ℕ)) ↦ by omega⟩
  have hs₂_tendsto : Tendsto s₂ atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hpnat_atTop))
  have hbound_tendsto : Tendsto (fun N : ℕ+ ↦ Real.sqrt (64 / s₂ N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hs₂_tendsto)
  have hterm2 : Tendsto (fun N : ℕ+ ↦
      (M N : ℝ) * Real.sqrt (Real.log (2 * (M N : ℝ) / β N) / (2 * (N : ℝ)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
      (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (Eventually.of_forall fun N ↦ ?_)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr N.pos
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
    have hs₂_ge1 : 1 ≤ s₂ N := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hN_ge1)
    have hs₂_pos : 0 < s₂ N := zero_lt_one.trans_le hs₂_ge1
    have hs₂_pow4 : s₂ N ^ 4 = (N : ℝ) := by
      dsimp only [s₂]
      calc Real.sqrt (Real.sqrt (N : ℝ)) ^ 4
          = (Real.sqrt (Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
        _ = Real.sqrt (N : ℝ) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hM_le_s₂ : (M N : ℝ) ≤ 2 * s₂ N := by
      have h1 : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ Real.sqrt (Nat.sqrt N : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (Nat.sqrt N))
      have h2 : Real.sqrt (Nat.sqrt N : ℝ) ≤ s₂ N :=
        Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N))
      dsimp only [M]; push_cast; linarith
    have hM_le_2N : (M N : ℝ) ≤ 2 * (N : ℝ) := by
      have hle : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
      dsimp only [M]; push_cast; linarith
    have harg_pos : 0 < 2 * (M N : ℝ) / β N := by dsimp only [β, M]; positivity
    have harg_le : 2 * (M N : ℝ) / β N ≤ (2 * s₂ N) ^ 16 := by
      dsimp only [β]; rw [div_div_eq_mul_div, div_one]
      have hf1 : 2 * (M N : ℝ) ≤ 4 * (N : ℝ) := by linarith
      have hf2 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
      have hstep1 : 2 * (M N : ℝ) * ((N : ℝ) + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 3 :=
        (mul_le_mul hf1 hf2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have hstep2 : 16 * (N : ℝ) ^ 3 ≤ 65536 * (N : ℝ) ^ 4 := by
        calc 16 * (N : ℝ) ^ 3 ≤ 65536 * (N : ℝ) ^ 3 * 1 := by linarith [pow_nonneg hN_pos.le 3]
          _ ≤ 65536 * (N : ℝ) ^ 3 * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge1 (by positivity)
          _ = 65536 * (N : ℝ) ^ 4 := by ring
      have hstep3 : (2 * s₂ N) ^ 16 = 65536 * (N : ℝ) ^ 4 := by
        rw [show (2 * s₂ N) ^ 16 = 65536 * (s₂ N ^ 4) ^ 4 by ring, hs₂_pow4]
      linarith
    have hlog_le : Real.log (2 * (M N : ℝ) / β N) ≤ 32 * s₂ N := by
      calc Real.log (2 * (M N : ℝ) / β N)
          ≤ Real.log ((2 * s₂ N) ^ 16) := Real.log_le_log harg_pos harg_le
        _ = 16 * Real.log (2 * s₂ N) := by rw [Real.log_pow]; norm_num
        _ ≤ 16 * (2 * s₂ N) := by
            gcongr; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * s₂ N)]
        _ = 32 * s₂ N := by ring
    have hlog_nn : 0 ≤ Real.log (2 * (M N : ℝ) / β N) := by
      refine Real.log_nonneg ?_; dsimp only [β]; rw [div_div_eq_mul_div, div_one]
      have hM1 : (1 : ℝ) ≤ (M N : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    nth_rw 1 [← Real.sqrt_sq (Nat.cast_nonneg (M N))]
    rw [← Real.sqrt_mul (sq_nonneg (M N : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have hM_nn : (0 : ℝ) ≤ (M N : ℝ) := Nat.cast_nonneg (M N)
    have hM_sq : (M N : ℝ) ^ 2 ≤ 4 * s₂ N ^ 2 := by nlinarith
    have hnum : (M N : ℝ) ^ 2 * (Real.log (2 * (M N : ℝ) / β N) / (2 * (N : ℝ))) ≤
        (4 * s₂ N ^ 2) * (32 * s₂ N) / (2 * s₂ N ^ 4) := by
      rw [← mul_div_assoc, ← hs₂_pow4]
      exact div_le_div_of_nonneg_right (mul_le_mul hM_sq hlog_le hlog_nn (by positivity))
        (by positivity)
    have heq : (4 * s₂ N ^ 2) * (32 * s₂ N) / (2 * s₂ N ^ 4) = 64 / s₂ N := by
      generalize s₂ N = u at hs₂_pos ⊢
      field_simp [hs₂_pos.ne']; ring
    exact hnum.trans_eq heq
  simpa only [add_zero] using hterm1.add hterm2

/-- Non-degenerate continuous-distribution witness: the uniform probability distribution
`uniformUnitInterval` on `Set.Icc (0 : ℝ) 1` admits sequences `β, ε : ℕ+ → ℝ` satisfying
`IsFiniteSampleGuarantee uniformUnitInterval β ε`. -/
theorem exists_isFiniteSampleGuarantee_uniformUnitInterval :
    ∃ β ε : ℕ+ → ℝ, IsFiniteSampleGuarantee uniformUnitInterval β ε := by
  let I01 := Set.Icc (0 : ℝ) 1
  let μ : Measure I01 := (volume : Measure I01)
  let β : ℕ+ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1) ^ 2
  let M : ℕ+ → ℕ := fun N ↦ Nat.sqrt (Nat.sqrt N) + 1
  let rad : ℕ+ → ℝ := fun N ↦ Real.sqrt (Real.log (2 * (M N : ℝ) / β N) / (2 * (N : ℝ)))
  let ε : ℕ+ → ℝ := fun N ↦ 2 / (M N : ℝ) + (M N : ℝ) * rad N
  refine ⟨β, ε, ?_, ?_, ?_, tendsto_unitInterval_eps, ?_⟩
  · intro N
    have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ N.pos
    refine ⟨by positivity, ?_⟩
    dsimp only [β]; rw [div_lt_one (by positivity)]; nlinarith
  · intro N
    have hM_pos : 0 < (M N : ℝ) := by positivity
    have hrad_nn : 0 ≤ rad N := Real.sqrt_nonneg _
    dsimp only [ε]; positivity
  · have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hsum_nat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    exact hsum_nat.comp_injective PNat.coe_injective
  · intro N
    rw [toMeasure_uniformUnitInterval]
    have hM_pos : 0 < M N := Nat.succ_pos _
    have _ : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.mp hM_pos
    let P_N : Measure (Fin N → I01) := Measure.pi fun _ : Fin N ↦ μ
    let X : Fin N → (Fin N → I01) → I01 := fun i ξ ↦ ξ i
    have h_indep : ProbabilityTheory.iIndepFun X P_N :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
    have h_ident : ∀ k : Fin N, ProbabilityTheory.IdentDistrib (X k) (X 0) P_N P_N := fun k ↦
      { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by
          rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) k).map_eq,
            (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) 0).map_eq] }
    let f : Fin (M N) → I01 → ℝ := fun y x ↦ (unitCell (M N) y).indicator (1 : I01 → ℝ) x
    have hf_meas : ∀ y : Fin (M N), Measurable (f y) := fun y ↦
      measurable_const.indicator (measurableSet_unitCell (M N) y)
    have hf_mem : ∀ (y : Fin (M N)) (x : I01), f y x ∈ Set.Icc (0 : ℝ) 1 := fun y x ↦ by
      by_cases hx : x ∈ unitCell (M N) y <;> simp [f, hx]
    have hβ_pos : 0 < β N := by dsimp only [β]; positivity
    have hβ_le1 : β N ≤ 1 := by
      dsimp only [β]; rw [div_le_one (by positivity)]
      have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ N.pos
      nlinarith
    have hconf := ProbabilityTheory.uniform_hoeffding_confidence (μ := P_N)
      h_indep h_ident hf_meas hf_mem hβ_pos hβ_le1
    simp only [Fintype.card_fin, one_mul] at hconf
    refine hconf.trans (measureReal_mono (fun ξ hξ ↦ ?_) (measure_ne_top P_N _))
    have hmean : ∀ y : Fin (M N), ∫ ξ', f y (X 0 ξ') ∂P_N = μ.real (unitCell (M N) y) := fun y ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) (0 : Fin N)
      have hint_map : ∫ ξ', f y (X 0 ξ') ∂P_N = ∫ x, f y x ∂(P_N.map (Function.eval 0)) :=
        (integral_map hmp.measurable.aemeasurable (hf_meas y).aestronglyMeasurable).symm
      rw [hint_map, hmp.map_eq]
      exact integral_indicator_one (measurableSet_unitCell (M N) y)
    refine dist_uniformUnitInterval_empirical_le_of_cell_dev hM_pos (Real.sqrt_nonneg _)
      fun y ↦ ?_
    simpa only [hmean y] using hξ y

end UnitIntervalWitness

end Papers.arxiv_2012_08850
