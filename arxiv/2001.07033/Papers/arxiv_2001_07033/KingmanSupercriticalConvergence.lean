module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.KingmanEquilibrium

import Papers.arxiv_2001_07033.KingmanSubcriticalConvergence
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Cdf

/-!
# Supercritical Weak Convergence and Condensation in Kingman's Model (`Theorem 1`-2)

This module formalizes part 2 of `Theorem 1` of Linglong Yuan, *Kingman's model with
random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`, Section 2.2):

- `kingman_weak_convergence_of_lt`: `Theorem 1`-2 — in the supercritical/condensation
  regime `\int (1 - x/h)^{-1} Q(dx) < b^{-1}`, `(P_n)` converges weakly to
  `\mathcal{K}(dx) = \frac{b}{1 - x/h} Q(dx) + (1 - \int \frac{b}{1 - y/h} Q(dy)) \delta_h(dx)`.

## Main declarations

- `Papers.arxiv_2001_07033.kingman_weak_convergence_of_lt`: `Theorem 1`-2.

## Source correspondence

- Section 2.2 (`Theorem 1`, part 2): `kingman_weak_convergence_of_lt`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α)
    (f : α → ℕ → ℝ) (hf : ∀ i ∈ s, Tendsto (fun n ↦ f i n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_one {α : Type*} (s : Finset α)
    (f : α → ℕ → ℝ) (hf : ∀ i ∈ s, Tendsto (fun n ↦ f i n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_tsum_dom {f : ℕ → ℕ → ℝ} {L g : ℕ → ℝ}
    (hg : Summable g) (hlim : ∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 (L k)))
    (hdom : ∀ n k, ‖f n k‖ ≤ g k) :
    Tendsto (fun n ↦ ∑' k, f n k) atTop (𝓝 (∑' k, L k)) := by
  have hf_sum : ∀ n, Summable (f n) := fun n ↦ hg.of_norm_bounded (hdom n)
  have hL_bound : ∀ k, ‖L k‖ ≤ g k := fun k ↦
    le_of_tendsto_of_tendsto' (hlim k).norm tendsto_const_nhds (fun n ↦ hdom n k)
  have hL_sum : Summable L := hg.of_norm_bounded hL_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_g : Tendsto (fun K ↦ ∑' k, g (k + K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K ↦ (∑' k, g k) - ∑ k ∈ Finset.range K, g k) atTop
        (𝓝 ((∑' k, g k) - ∑' k, g k)) :=
      tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    refine h1.congr fun K ↦ ?_
    have heq := hg.sum_add_tsum_nat_add K
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htail_g.eventually (eventually_lt_nhds (show 0 < ε / 4 by linarith)))
  have hK_bound : ∑' k, g (k + K) < ε / 4 := hK K le_rfl
  have hfin_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, (f n k - L k)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range K) (fun k n ↦ f n k - L k)
      fun k _ ↦ by simpa only [sub_self] using (hlim k).sub (tendsto_const_nhds (x := L k))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hfin_lim).eventually
      (eventually_lt_nhds (show 0 < ε / 2 by linarith)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsplit_f := (hf_sum n).sum_add_tsum_nat_add K
  have hsplit_L := hL_sum.sum_add_tsum_nat_add K
  have hf_shift : Summable (fun k ↦ f n (k + K)) := (summable_nat_add_iff K).mpr (hf_sum n)
  have hL_shift : Summable (fun k ↦ L (k + K)) := (summable_nat_add_iff K).mpr hL_sum
  have hg_shift : Summable (fun k ↦ g (k + K)) := (summable_nat_add_iff K).mpr hg
  have htail_fn : ‖∑' k, f n (k + K)‖ ≤ ∑' k, g (k + K) :=
    (norm_tsum_le_tsum_norm hf_shift.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ hdom n (k + K)) hf_shift.norm hg_shift)
  have htail_L : ‖∑' k, L (k + K)‖ ≤ ∑' k, g (k + K) :=
    (norm_tsum_le_tsum_norm hL_shift.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ hL_bound (k + K)) hL_shift.norm hg_shift)
  have hfin_n : ‖∑ k ∈ Finset.range K, (f n k - L k)‖ < ε / 2 := hN n hn
  have hdiff : (∑' k, f n k) - ∑' k, L k =
      (∑ k ∈ Finset.range K, (f n k - L k)) +
        (∑' k, f n (k + K) - ∑' k, L (k + K)) := by
    rw [← hsplit_f, ← hsplit_L, add_sub_add_comm, ← Finset.sum_sub_distrib]
  rw [Real.dist_eq, hdiff]
  have htri : ‖(∑ k ∈ Finset.range K, (f n k - L k)) +
      (∑' k, f n (k + K) - ∑' k, L (k + K))‖ ≤
      ‖∑ k ∈ Finset.range K, (f n k - L k)‖ +
        (‖∑' k, f n (k + K)‖ + ‖∑' k, L (k + K)‖) :=
    le_trans (norm_add_le _ _) (add_le_add_right (norm_sub_le _ _) _)
  simp only [Real.norm_eq_abs] at hfin_n htail_fn htail_L htri
  linarith

/-! ### `Theorem 1`-2: Weak convergence in the supercritical/condensation regime -/

/-- `Theorem 1` (part 2): in the supercritical/condensation regime
`\int (1 - x/h)^{-1} Q(dx) < b^{-1}`, `(P_n)` converges weakly to
`\mathcal{K}(dx) = \frac{b}{1 - x/h} Q(dx) + (1 - \int \frac{b}{1 - y/h} Q(dy)) \delta_h(dx)`. -/
theorem kingman_weak_convergence_of_lt {b : Fitness} {Q P₀ : FitnessLaw} {h : Fitness}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hP₀ : supSupport P₀ = h) (hcrit : kingmanCriticalIntegral Q h < (ENNReal.ofReal (b : ℝ))⁻¹) :
    Tendsto (fun n ↦ forwardSeq (fun _ ↦ b) Q P₀ n) atTop
      (𝓝 (kingmanSupercriticalLaw b Q h)) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_kingman hQ0 hQh))
  have hm_lim_pos : 0 < (1 - (b : ℝ)) * (h : ℝ) := mul_pos h1b_pos hh_pos
  let K := kingmanSupercriticalLaw b Q h
  let P : ℕ → FitnessLaw := forwardSeq (fun _ ↦ b) Q P₀
  let P' : ℕ → FitnessLaw := forwardSeq (fun _ ↦ b) Q (diracLaw h)
  have hP'_tv : Tendsto (fun n ↦ tvDist (P' n : Measure Fitness) (K : Measure Fitness))
      atTop (𝓝 0) := by
    dsimp only [K]
    rw [← quenchedLimit_const_eq_kingmanSupercriticalLaw hb0 hb1 hQ0 hQh hcrit]
    have h := quenchedLimit_tendsto_tv (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0
    simpa only [P', forwardSeq_const_eq_backwardSeq, tvDist_comm] using h
  have hP'_tendsto : Tendsto P' atTop (𝓝 K) :=
    tendsto_probabilityMeasure_of_tendsto_tv hP'_tv
  have hcomp : ∀ n, CompLtOrder h (P' n : Measure Fitness) (P n : Measure Fitness) :=
    fun n ↦ forwardSeq_const_compLtOrder hb1 hQ0 hQh hP₀.le
      (compLtOrder_diracLaw_self h P₀) n
  have hmean_P' : Tendsto (fun n ↦ meanFitness (P' n)) atTop (𝓝 ((1 - (b : ℝ)) * (h : ℝ))) := by
    rw [← meanFitness_kingmanSupercriticalLaw hb0 hQ0 hQh hcrit]
    exact tendsto_meanFitness_of_tendsto_tv hP'_tv
  have hmean_le : ∀ n, meanFitness (P n) ≤ meanFitness (P' n) := fun n ↦
    ((hcomp n).stochOrder (supSupport_forwardSeq_const_le hb1 hQh hP₀.le n)).meanFitness_le
  have hP₀_ne0 : P₀ ≠ diracLaw 0 := by
    intro h0; rw [h0, supSupport_diracLaw] at hP₀; exact hh_pos.ne' (congrArg Subtype.val hP₀).symm
  have hmean_pos : ∀ n, 0 < meanFitness (P n) :=
    meanFitness_forwardSeq_pos (fun _ ↦ b) Q P₀ hQ0 hP₀_ne0 (fun _ ↦ hb1)
  let u : ℕ → ℝ := fun n ↦ ∏ l ∈ Finset.range n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦
    Finset.prod_pos fun l _ ↦ div_pos (hmean_pos l) hm_lim_pos
  have hcrit_fin : kingmanCriticalIntegral Q h < ⊤ := lt_of_lt_of_le hcrit le_top
  obtain ⟨_, hae_lt⟩ := ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hcrit_fin
  have hmeas_sum_apply : ∀ (s : Finset ℕ) (μ : ℕ → Measure Fitness) (A : Set Fitness),
      (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
    intro s μ A
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert, ha, ih]
  have hmean_tendsto : Tendsto (fun n ↦ meanFitness (P n)) atTop (𝓝 ((1 - (b : ℝ)) * (h : ℝ))) := by
    let u₁ : ℕ → ℝ := fun n ↦ u (n + 1)
    have hu₁_pos : ∀ n : ℕ, 0 < u₁ n := fun n ↦ hu_pos (n + 1)
    let v : ℕ → ℝ := fun n ↦ (moment (n + 1) P₀ / (h : ℝ) ^ (n + 1)) / (1 - (b : ℝ))
    let a : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else ((b : ℝ) / (1 - (b : ℝ))) * (moment k Q / (h : ℝ) ^ k)
    have ha0 : a 0 = 0 := by simp [a]
    have ha_nn : ∀ k ≥ 1, 0 ≤ a k := fun k hk ↦ by
      simp only [a, Nat.ne_of_gt hk, ↓reduceIte]
      exact mul_nonneg (div_nonneg hb_pos.le h1b_pos.le)
        (div_nonneg (moment_nonneg k Q) (pow_nonneg hh_pos.le k))
    have hlint_geom :
        kingmanCriticalIntegral Q h =
          ∑' k : ℕ, ∫⁻ x : Fitness, ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k)
            ∂(Q : Measure Fitness) := by
      rw [← lintegral_tsum (f := fun k (x : Fitness) ↦ ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k))
        fun k ↦ (ENNReal.measurable_ofReal.comp
          ((measurable_coe_fitness.div_const (h : ℝ)).pow_const k)).aemeasurable]
      rw [kingmanCriticalIntegral_def]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_lt] with x hxh
      have hxh_lt : (x : ℝ) / (h : ℝ) < 1 :=
        (div_lt_one hh_pos).mpr (Subtype.coe_lt_coe.mpr hxh)
      have hxh_nn : 0 ≤ (x : ℝ) / (h : ℝ) := div_nonneg x.2.1 hh_pos.le
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hxh_nn k)
        (summable_geometric_of_lt_one hxh_nn hxh_lt),
        tsum_geometric_of_lt_one hxh_nn hxh_lt, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hxh_lt)]
    have hterm_eq : ∀ k : ℕ,
        (∫⁻ x : Fitness, ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k)
          ∂(Q : Measure Fitness)).toReal = moment k Q / (h : ℝ) ^ k := by
      intro k
      have hof := ofReal_integral_eq_lintegral_ofReal
        ((integrable_pow_fitness k Q).div_const ((h : ℝ) ^ k))
        (Eventually.of_forall fun x ↦ div_nonneg (pow_nonneg x.2.1 k) (pow_nonneg hh_pos.le k))
      simp_rw [div_pow]
      rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
        div_nonneg (pow_nonneg x.2.1 k) (pow_nonneg hh_pos.le k)), integral_div, moment_def]
    have hsumm_enn : Summable (fun k : ℕ ↦
        ∫⁻ x : Fitness, ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k) ∂(Q : Measure Fitness)) :=
      CompleteLattice.summable
    have hsumm_real : Summable (fun k : ℕ ↦ moment k Q / (h : ℝ) ^ k) := by
      have hne : ∑' k : ℕ, ∫⁻ x : Fitness, ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k)
          ∂(Q : Measure Fitness) ≠ ⊤ := hlint_geom ▸ hcrit_fin.ne
      exact (ENNReal.summable_toReal hne).congr hterm_eq
    let c₀ : ℝ := (b : ℝ) / (1 - (b : ℝ))
    have hasum : Summable a := by
      have hsing : Summable (fun k : ℕ ↦ if k = 0 then c₀ else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk]
      have hsub : Summable (fun k : ℕ ↦
          c₀ * (moment k Q / (h : ℝ) ^ k) - if k = 0 then c₀ else 0) :=
        (hsumm_real.mul_left c₀).sub hsing
      refine hsub.congr fun k ↦ ?_
      rcases k with _ | k
      · simp [a, c₀, moment_zero]
      · simp [a, c₀]
    have htsum_a : ∑' k, a k = c₀ * ((kingmanCriticalIntegral Q h).toReal - 1) := by
      have hseries : HasSum (fun k : ℕ ↦ c₀ * (moment (k + 1) Q / (h : ℝ) ^ (k + 1)))
          (c₀ * ((kingmanCriticalIntegral Q h).toReal - 1)) := by
        have htsum_eq : (kingmanCriticalIntegral Q h).toReal =
            ∑' k : ℕ, moment k Q / (h : ℝ) ^ k := by
          rw [hlint_geom, ENNReal.tsum_toReal_eq fun k ↦ ?_]
          · exact tsum_congr hterm_eq
          · have hle_const : ∫⁻ x : Fitness, ENNReal.ofReal (((x : ℝ) / (h : ℝ)) ^ k)
                ∂(Q : Measure Fitness) ≤
                ∫⁻ _ : Fitness, ENNReal.ofReal ((1 / (h : ℝ)) ^ k) ∂(Q : Measure Fitness) :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
                (pow_le_pow_left₀ (div_nonneg x.2.1 hh_pos.le)
                  (div_le_div_of_nonneg_right x.2.2 hh_pos.le) k)
            rw [lintegral_const] at hle_const
            exact (hle_const.trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
        rw [htsum_eq, hsumm_real.tsum_eq_zero_add, moment_zero, pow_zero, div_one,
          add_sub_cancel_left]
        exact (((summable_nat_add_iff 1).mpr hsumm_real).hasSum).mul_left c₀
      rw [hasum.tsum_eq_zero_add, ha0, zero_add]
      exact hseries.tsum_eq
    have hρ_lt1 : ∑' k, a k < 1 := by
      rw [htsum_a]
      dsimp only [c₀]
      rw [div_mul_eq_mul_div, div_lt_one h1b_pos]
      have htoReal_lt : (kingmanCriticalIntegral Q h).toReal < (b : ℝ)⁻¹ := by
        have h := ENNReal.toReal_strict_mono
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb_pos).ne') hcrit
        rwa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hb_pos.le] at h
      have h1 : (b : ℝ) * (kingmanCriticalIntegral Q h).toReal < 1 := by
        calc (b : ℝ) * (kingmanCriticalIntegral Q h).toReal
            < (b : ℝ) * (b : ℝ)⁻¹ := mul_lt_mul_of_pos_left htoReal_lt hb_pos
          _ = 1 := mul_inv_cancel₀ hb_pos.ne'
      linarith
    have hu_rec : ∀ n : ℕ, u₁ n = v n + ∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k) := by
      intro n
      have hexp := congrArg (fun μ : Measure Fitness ↦ μ.real Set.univ)
        (forwardSeq_expansion (fun _ ↦ b) Q P₀ hQ0 hP₀_ne0 (fun _ ↦ hb1) (n + 1))
      have huniv_lhs : (P (n + 1) : Measure Fitness).real Set.univ = 1 := by
        simp [Measure.real]
      rw [huniv_lhs] at hexp
      have hterm0 : (((∏ l ∈ Finset.range (n + 1),
            ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) •
            ((P₀ : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ (n + 1)))).real
            Set.univ) = (v n * (1 - (b : ℝ))) / u₁ n := by
        rw [Measure.real, _root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
          setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness (n + 1) P₀)
            (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 (n + 1)), ← moment_def,
          ← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le,
          ← ENNReal.ofReal_mul
            (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le),
          ENNReal.toReal_ofReal (mul_nonneg
            (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
            (moment_nonneg (n + 1) P₀))]
        dsimp only [v, u₁, u]
        rw [div_mul_cancel₀ _ h1b_pos.ne']
        have hpow_prod : (h : ℝ) ^ (n + 1) = ∏ _ ∈ Finset.range (n + 1), (h : ℝ) := by simp
        rw [hpow_prod, div_div, ← Finset.prod_mul_distrib, div_eq_mul_inv, mul_comm,
          ← Finset.prod_inv_distrib]
        congr 1
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        field_simp [h1b_pos.ne', hh_pos.ne', (hmean_pos l).ne']
      have hsplit_sum :
          (∑ j ∈ Finset.Icc 1 (n + 1),
            (((∏ l ∈ Finset.Ico j (n + 1),
              ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) *
              ENNReal.ofReal ((b : ℝ) * moment (n + 1 - j) Q)) •
              (powerTiltedLaw (n + 1 - j) Q : Measure Fitness))).real Set.univ =
          (b : ℝ) +
            ((∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k)) * (1 - (b : ℝ))) / u₁ n := by
        rw [Measure.real, hmeas_sum_apply,
          ENNReal.toReal_sum fun j _ ↦ by
            rw [_root_.smul_apply, smul_eq_mul]
            exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
              (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
              (measure_ne_top _ _),
          show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        congr 1
        · simp [moment_zero, ENNReal.toReal_ofReal hb_pos.le]
        · rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_bij (fun j _ ↦ n + 1 - j)
            (fun j hj ↦ by
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
              simp only [Finset.mem_Icc]
              change 1 ≤ n + 1 - j ∧ n + 1 - j ≤ n
              omega)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              rcases Finset.mem_Icc.mp hj₁ with ⟨_, hjn₁⟩
              rcases Finset.mem_Icc.mp hj₂ with ⟨_, hjn₂⟩
              omega)
            (fun k hk ↦ by
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
              exact ⟨n + 1 - k, by
                simp only [Finset.mem_Icc]
                change 1 ≤ n + 1 - k ∧ n + 1 - k ≤ n
                omega, by omega⟩)
            (fun j hj ↦ ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hnj_pos : 1 ≤ n + 1 - j := by omega
          have hsub_eq : n - (n + 1 - j) + 1 = j := by omega
          rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
            ← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le,
            ← ENNReal.ofReal_mul
              (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le),
            ENNReal.toReal_ofReal (mul_nonneg
              (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
              (mul_nonneg hb_pos.le (moment_nonneg (n + 1 - j) Q)))]
          simp only [a, Nat.ne_of_gt hnj_pos, ↓reduceIte, u₁, hsub_eq, u]
          have hrange_split : Finset.range (n + 1) = Finset.range j ∪ Finset.Ico j (n + 1) := by
            rw [Finset.range_eq_Ico,
              ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le j) (by omega : j ≤ n + 1),
              ← Finset.range_eq_Ico]
          have hdisj : Disjoint (Finset.range j) (Finset.Ico j (n + 1)) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 ↦
              not_le_of_gt (Finset.mem_range.mp hx1) (Finset.mem_Ico.mp hx2).1
          rw [hrange_split, Finset.prod_union hdisj]
          have hne_range :
              ∏ x ∈ Finset.range j, meanFitness (P x) / ((1 - (b : ℝ)) * (h : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun l _ ↦ (div_pos (hmean_pos l) hm_lim_pos).ne'
          have hne_ico :
              ∏ x ∈ Finset.Ico j (n + 1), meanFitness (P x) / ((1 - (b : ℝ)) * (h : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun l _ ↦ (div_pos (hmean_pos l) hm_lim_pos).ne'
          have hpow_prod : (h : ℝ) ^ (n + 1 - j) = ∏ _ ∈ Finset.Ico j (n + 1), (h : ℝ) := by
            simp [Nat.card_Ico]
          have hprod_eq :
              (∏ l ∈ Finset.Ico j (n + 1), (1 - (b : ℝ)) / meanFitness (P l)) =
                ((h : ℝ) ^ (n + 1 - j))⁻¹ /
                  ∏ x ∈ Finset.Ico j (n + 1), meanFitness (P x) / ((1 - (b : ℝ)) * (h : ℝ)) := by
            rw [hpow_prod, ← Finset.prod_inv_distrib, ← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [h1b_pos.ne', hh_pos.ne', (hmean_pos l).ne']
          have hprod_lhs :
              (∏ l ∈ Finset.Ico j (n + 1), (1 - (b : ℝ)) / meanFitness (P l)) *
                ((b : ℝ) * moment (n + 1 - j) Q) =
              ((b : ℝ) * moment (n + 1 - j) Q / (h : ℝ) ^ (n + 1 - j)) /
                ∏ x ∈ Finset.Ico j (n + 1), meanFitness (P x) / ((1 - (b : ℝ)) * (h : ℝ)) := by
            rw [hprod_eq]
            ring
          rw [hprod_lhs]
          field_simp [h1b_pos.ne', hh_pos.ne', hne_range, hne_ico]
      have h1_sum :
          (1 : ℝ) =
            (v n * (1 - (b : ℝ))) / u₁ n +
              ((b : ℝ) + ((∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k)) * (1 - (b : ℝ))) / u₁ n) := by
        calc (1 : ℝ)
            = (((∏ l ∈ Finset.range (n + 1),
                  ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) •
                  ((P₀ : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ (n + 1)))) +
                ∑ j ∈ Finset.Icc 1 (n + 1),
                  ((∏ l ∈ Finset.Ico j (n + 1),
                    ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) *
                    ENNReal.ofReal ((b : ℝ) * moment (n + 1 - j) Q)) •
                    (powerTiltedLaw (n + 1 - j) Q : Measure Fitness)).real Set.univ := hexp
          _ = (((∏ l ∈ Finset.range (n + 1),
                  ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) •
                  ((P₀ : Measure Fitness).withDensity fun x ↦
                    ENNReal.ofReal ((x : ℝ) ^ (n + 1)))).real Set.univ) +
                (∑ j ∈ Finset.Icc 1 (n + 1),
                  ((∏ l ∈ Finset.Ico j (n + 1),
                    ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) *
                    ENNReal.ofReal ((b : ℝ) * moment (n + 1 - j) Q)) •
                    (powerTiltedLaw (n + 1 - j) Q : Measure Fitness)).real Set.univ := by
              rw [Measure.real, _root_.add_apply,
                ENNReal.toReal_add (by
                  rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
                    setLIntegral_univ,
                    ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness (n + 1) P₀)
                      (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 (n + 1))]
                  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
                    ENNReal.ofReal_ne_top)
                  (by
                    rw [hmeas_sum_apply]
                    refine ENNReal.sum_ne_top.mpr fun j _ ↦ ?_
                    rw [_root_.smul_apply, smul_eq_mul]
                    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
                      (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
                      (measure_ne_top _ _)),
                ← Measure.real, ← Measure.real]
          _ = (v n * (1 - (b : ℝ))) / u₁ n +
                ((b : ℝ) + ((∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k)) * (1 - (b : ℝ))) / u₁ n) := by
              rw [hterm0, hsplit_sum]
      have h1_eq :
          1 - (b : ℝ) =
            ((v n + ∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k)) * (1 - (b : ℝ))) / u₁ n := by
        rw [add_mul, add_div]
        linarith
      have hmul_eq :
          u₁ n * (1 - (b : ℝ)) =
            (v n + ∑ k ∈ Finset.Icc 1 n, a k * u₁ (n - k)) * (1 - (b : ℝ)) := by
        have h := (div_eq_iff (hu₁_pos n).ne').mp h1_eq.symm
        linarith
      exact mul_right_cancel₀ h1b_pos.ne' hmul_eq
    have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦
      div_pos (moment_div_pow_pos hP₀ hh_pos (n + 1)) h1b_pos
    have hv_anti : ∀ n : ℕ, v (n + 1) ≤ v n := by
      intro n
      dsimp only [v]
      refine div_le_div_of_nonneg_right ?_ h1b_pos.le
      rw [div_le_div_iff₀ (pow_pos hh_pos (n + 2)) (pow_pos hh_pos (n + 1))]
      have hmul_le : moment (n + 2) P₀ ≤ (h : ℝ) * moment (n + 1) P₀ := by
        rw [moment_def, moment_def, ← integral_const_mul]
        refine integral_mono_ae (integrable_pow_fitness (n + 2) P₀)
          ((integrable_pow_fitness (n + 1) P₀).const_mul (h : ℝ)) ?_
        filter_upwards [ae_le_supSupport P₀] with x hxh
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.mpr (hxh.trans hP₀.le))
          (pow_nonneg x.2.1 (n + 1))
      calc moment (n + 2) P₀ * (h : ℝ) ^ (n + 1)
          ≤ ((h : ℝ) * moment (n + 1) P₀) * (h : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hmul_le (pow_nonneg hh_pos.le _)
        _ = moment (n + 1) P₀ * (h : ℝ) ^ (n + 2) := by
            rw [pow_succ (h : ℝ) (n + 1)]; ring
    have hv_ratio_mono : Monotone (fun n : ℕ ↦ v (n + 1) / v n) := by
      intro m n hmn
      dsimp only
      have heq : ∀ k : ℕ, v (k + 1) / v k =
          (moment (k + 2) P₀ / (h : ℝ) ^ (k + 2)) / (moment (k + 1) P₀ / (h : ℝ) ^ (k + 1)) := by
        intro k
        dsimp only [v]
        exact div_div_div_cancel_right₀ h1b_pos.ne' _ _
      rw [heq m, heq n]
      exact moment_div_pow_ratio_monotone hP₀ hh_pos (Nat.add_le_add_right hmn 1)
    have hv_ratio : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ v (n + 1) / v n) =
          fun n : ℕ ↦ (moment (n + 2) P₀ / (h : ℝ) ^ (n + 2)) /
            (moment (n + 1) P₀ / (h : ℝ) ^ (n + 1)) := by
        ext k; dsimp only [v]; exact div_div_div_cancel_right₀ h1b_pos.ne' _ _
      rw [heq]
      exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_moment_div_pow_ratio hP₀ hh_pos)
    have hv_eta : ∀ η : ℝ, 0 < η → η < 1 → ∃ c > 0, ∀ n : ℕ, c * η ^ n ≤ v n := by
      intro η hη0 hη1
      obtain ⟨c, hc_pos, hc⟩ := moment_div_pow_ge_eta_pow hP₀ hh_pos hη0 hη1
      refine ⟨(c * η) / (1 - (b : ℝ)), div_pos (mul_pos hc_pos hη0) h1b_pos, fun n ↦ ?_⟩
      dsimp only [v]
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h1b_pos.le
      calc (c * η) * η ^ n = c * η ^ (n + 1) := by rw [pow_succ']; ring
        _ ≤ moment (n + 1) P₀ / (h : ℝ) ^ (n + 1) := hc (n + 1)
    have hu_step : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * u₁ n ≤ u₁ (n + 1) := by
      rcases eq_or_lt_of_le hQh with hQh_eq | hQh_lt
      · have ha_pos : ∀ k ≥ 1, 0 < a k := fun k hk ↦ by
          simp only [a, Nat.ne_of_gt hk, ↓reduceIte]
          exact mul_pos (div_pos hb_pos h1b_pos) (moment_div_pow_pos hQh_eq hh_pos k)
        have ha_ratio : Tendsto (fun k : ℕ ↦ a (k + 1) / a k) atTop (𝓝 1) := by
          have heq : (fun k : ℕ ↦ a (k + 1) / a k) =ᶠ[atTop]
              fun k : ℕ ↦ (moment (k + 1) Q / (h : ℝ) ^ (k + 1)) / (moment k Q / (h : ℝ) ^ k) := by
            filter_upwards [eventually_ge_atTop 1] with k hk
            simp only [a, Nat.add_one_ne_zero, Nat.ne_of_gt hk, ↓reduceIte]
            field_simp [hb_pos.ne', h1b_pos.ne']
          exact (tendsto_moment_div_pow_ratio hQh_eq hh_pos).congr' heq.symm
        exact eventually_one_sub_mul_le_of_ratio_one ha0 ha_pos hasum hρ_lt1 ha_ratio
          hv_pos hv_anti hv_ratio hv_eta hu_rec
      · let q : ℝ := (supSupport Q : ℝ) / (h : ℝ)
        have hq0 : 0 ≤ q := div_nonneg (unitInterval.nonneg _) hh_pos.le
        have hq1 : q < 1 := (div_lt_one hh_pos).mpr (Subtype.coe_lt_coe.mpr hQh_lt)
        have ha_exp : ∀ k ≥ 1, a k ≤ c₀ * q ^ k := by
          intro k hk
          simp only [a, Nat.ne_of_gt hk, ↓reduceIte, c₀]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb_pos.le h1b_pos.le)
          have hmk : moment k Q ≤ (supSupport Q : ℝ) ^ k := by
            rw [moment_def]
            calc ∫ x : Fitness, (x : ℝ) ^ k ∂(Q : Measure Fitness)
                ≤ ∫ _ : Fitness, (supSupport Q : ℝ) ^ k ∂(Q : Measure Fitness) := by
                  refine integral_mono_ae (integrable_pow_fitness k Q) (integrable_const _) ?_
                  filter_upwards [ae_le_supSupport Q] with x hxh
                  exact pow_le_pow_left₀ x.2.1 (Subtype.coe_le_coe.mpr hxh) k
              _ = (supSupport Q : ℝ) ^ k := by simp
          dsimp only [q]
          rw [div_pow]
          exact div_le_div_of_nonneg_right hmk (pow_nonneg hh_pos.le k)
        exact eventually_one_sub_mul_le_of_exp_decay ha0 ha_nn hasum hρ_lt1 hv_pos hv_anti
          hv_ratio_mono hv_ratio hv_eta (div_nonneg hb_pos.le h1b_pos.le) hq0 hq1 ha_exp hu_rec
    rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · let c' : ℝ := (c + (1 - (b : ℝ)) * (h : ℝ)) / 2
      have hcc' : c < c' := by dsimp only [c']; linarith
      have hc'm : c' < (1 - (b : ℝ)) * (h : ℝ) := by dsimp only [c']; linarith
      let ε : ℝ := 1 - c' / ((1 - (b : ℝ)) * (h : ℝ))
      have hε : 0 < ε := by
        dsimp only [ε]; rw [sub_pos, div_lt_one hm_lim_pos]; exact hc'm
      have hev_succ : ∀ᶠ n : ℕ in atTop, c < meanFitness (P (n + 1)) := by
        filter_upwards [hu_step ε hε] with n hn
        have hu_eq : u₁ (n + 1) = (meanFitness (P (n + 1)) / ((1 - (b : ℝ)) * (h : ℝ))) * u₁ n := by
          dsimp only [u₁, u]; rw [Finset.prod_range_succ, mul_comm]
        rw [hu_eq] at hn
        have hratio_ge : 1 - ε ≤ meanFitness (P (n + 1)) / ((1 - (b : ℝ)) * (h : ℝ)) :=
          le_of_mul_le_mul_right hn (hu₁_pos n)
        dsimp only [ε] at hratio_ge
        rw [le_div_iff₀ hm_lim_pos] at hratio_ge
        have hcancel :
            (1 - (1 - c' / ((1 - (b : ℝ)) * (h : ℝ)))) * ((1 - (b : ℝ)) * (h : ℝ)) = c' := by
          field_simp [hm_lim_pos.ne']; ring
        rw [hcancel] at hratio_ge
        exact hcc'.trans_le hratio_ge
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_succ
      rw [eventually_atTop]
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have h1 := hN (n - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h1
    · filter_upwards [hmean_P'.eventually (eventually_lt_nhds hc)] with n hn
      exact (hmean_le n).trans_lt hn
  have hcdf_tendsto : ∀ x : Fitness,
      Tendsto (fun n ↦ distFunc (P n) x) atTop (𝓝 (distFunc K x)) := by
    intro x
    by_cases hxh : h ≤ x
    · have hP_one : ∀ n, distFunc (P n) x = 1 := fun n ↦ by
        rw [distFunc_def]
        have hs : supSupport (P n) ≤ x :=
          (supSupport_forwardSeq_const_le hb1 hQh hP₀.le n).trans hxh
        have hcomp := measure_add_measure_compl (μ := (P n : Measure Fitness)) (s := Set.Iic x)
          measurableSet_Iic
        rw [Set.compl_Iic, supSupport_le_iff.mp hs, add_zero, measure_univ] at hcomp
        rw [Measure.real, hcomp, ENNReal.toReal_one]
      have hK_one : distFunc K x = 1 := by
        rw [distFunc_def]
        have hK_supp : supSupport K ≤ x := by
          dsimp only [K]
          rw [← quenchedLimit_const_eq_kingmanSupercriticalLaw hb0 hb1 hQ0 hQh hcrit]
          exact ((quenchedLimit_spec (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0).1).trans hxh
        have hcomp := measure_add_measure_compl (μ := (K : Measure Fitness)) (s := Set.Iic x)
          measurableSet_Iic
        rw [Set.compl_Iic, supSupport_le_iff.mp hK_supp, add_zero, measure_univ] at hcomp
        rw [Measure.real, hcomp, ENNReal.toReal_one]
      simp [hP_one, hK_one]
    push Not at hxh
    have hK_Iic : distFunc K x =
        ∑' k : ℕ, (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness) := by
      have hcoe_sup : (K : Measure Fitness) =
          (Q : Measure Fitness).withDensity
              (fun y ↦ ENNReal.ofReal ((b : ℝ) / (1 - (y : ℝ) / (h : ℝ)))) +
            (1 - ((Q : Measure Fitness).withDensity
              (fun y ↦ ENNReal.ofReal ((b : ℝ) / (1 - (y : ℝ) / (h : ℝ))))) Set.univ) •
              Measure.dirac h := by
        have hw_univ : ((Q : Measure Fitness).withDensity
            (fun y ↦ ENNReal.ofReal ((b : ℝ) / (1 - (y : ℝ) / (h : ℝ))))) Set.univ =
            ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          rw [kingmanCriticalIntegral_def, ← lintegral_const_mul
            (f := fun y : Fitness ↦ (ENNReal.ofReal (1 - (y : ℝ) / (h : ℝ)))⁻¹)
            (ENNReal.ofReal (b : ℝ))
            (ENNReal.measurable_ofReal.comp
              (measurable_const.sub (measurable_coe_fitness.div_const (h : ℝ)))).inv]
          refine lintegral_congr_ae ?_
          filter_upwards [hae_lt] with y hyh
          have h1y_pos : 0 < 1 - (y : ℝ) / (h : ℝ) := by
            rw [sub_pos, div_lt_one hh_pos]; exact Subtype.coe_lt_coe.mpr hyh
          rw [← ENNReal.ofReal_inv_of_pos h1y_pos, ← ENNReal.ofReal_mul hb_pos.le, div_eq_mul_inv]
        have hw_le1 : ((Q : Measure Fitness).withDensity
            (fun y ↦ ENNReal.ofReal ((b : ℝ) / (1 - (y : ℝ) / (h : ℝ))))) Set.univ ≤ 1 := by
          rw [hw_univ]
          calc ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h
              ≤ ENNReal.ofReal (b : ℝ) * (ENNReal.ofReal (b : ℝ))⁻¹ :=
                mul_le_mul_right hcrit.le (ENNReal.ofReal (b : ℝ))
            _ = 1 :=
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top
        dsimp only [K]
        rw [kingmanSupercriticalLaw_def]
        exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left_of_eq_true (eq_true hw_le1))
      have hK_enn : (K : Measure Fitness) (Set.Iic x) =
          ∑' k : ℕ, ∫⁻ y in Set.Iic x,
            ENNReal.ofReal ((b : ℝ) * ((y : ℝ) / (h : ℝ)) ^ k) ∂(Q : Measure Fitness) := by
        rw [hcoe_sup, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ measurableSet_Iic,
          Set.indicator_of_notMem (Set.notMem_Iic.mpr hxh), mul_zero, add_zero,
          withDensity_apply _ measurableSet_Iic,
          ← lintegral_tsum (f := fun k (y : Fitness) ↦
            ENNReal.ofReal ((b : ℝ) * ((y : ℝ) / (h : ℝ)) ^ k)) fun k ↦ by fun_prop]
        refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Iic).mpr
          (hae_lt.mono fun y hyh _ ↦ ?_))
        dsimp only
        have hy_lt : (y : ℝ) / (h : ℝ) < 1 :=
          (div_lt_one hh_pos).mpr (Subtype.coe_lt_coe.mpr hyh)
        have hy_nn : 0 ≤ (y : ℝ) / (h : ℝ) := div_nonneg y.2.1 hh_pos.le
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hb_pos.le (pow_nonneg hy_nn k))
          ((summable_geometric_of_lt_one hy_nn hy_lt).mul_left (b : ℝ)),
          tsum_mul_left, tsum_geometric_of_lt_one hy_nn hy_lt, div_eq_mul_inv]
      have hterm_eq : ∀ k : ℕ,
          (∫⁻ y in Set.Iic x,
            ENNReal.ofReal ((b : ℝ) * ((y : ℝ) / (h : ℝ)) ^ k) ∂(Q : Measure Fitness)).toReal =
            (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness) := by
        intro k
        have hof := ofReal_integral_eq_lintegral_ofReal
          ((((integrable_pow_fitness k Q).div_const ((h : ℝ) ^ k) |>.congr
            (Eventually.of_forall fun y ↦ by dsimp only; rw [div_pow])).const_mul
            (b : ℝ)).integrableOn (s := Set.Iic x))
          (Eventually.of_forall fun y ↦ mul_nonneg hb_pos.le
            (pow_nonneg (div_nonneg y.2.1 hh_pos.le) k))
        rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg hb_pos.le
          (pow_nonneg (div_nonneg y.2.1 hh_pos.le) k)), integral_const_mul]
      rw [distFunc_def, Measure.real, hK_enn, ENNReal.tsum_toReal_eq fun k ↦ ?_]
      · exact tsum_congr hterm_eq
      · have hle_const : ∫⁻ y in Set.Iic x,
            ENNReal.ofReal ((b : ℝ) * ((y : ℝ) / (h : ℝ)) ^ k) ∂(Q : Measure Fitness) ≤
            ∫⁻ _ in Set.Iic x, ENNReal.ofReal ((b : ℝ) * (1 / (h : ℝ)) ^ k)
              ∂(Q : Measure Fitness) :=
          setLIntegral_mono measurable_const fun y _ ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg y.2.1 hh_pos.le)
                (div_le_div_of_nonneg_right y.2.2 hh_pos.le) k) hb_pos.le)
        rw [setLIntegral_const] at hle_const
        exact (hle_const.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
    let qx : ℝ := (x : ℝ) / (h : ℝ)
    have hqx0 : 0 ≤ qx := div_nonneg x.2.1 hh_pos.le
    have hqx1 : qx < 1 := (div_lt_one hh_pos).mpr (Subtype.coe_lt_coe.mpr hxh)
    let ηx : ℝ := (1 + qx) / 2
    have hηx_gt : qx < ηx := by dsimp only [ηx]; linarith
    have hηx0 : 0 < ηx := lt_of_le_of_lt hqx0 hηx_gt
    have hηx1 : ηx < 1 := by dsimp only [ηx]; linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hmean_tendsto.eventually
      (eventually_gt_nhds (show ηx * ((1 - (b : ℝ)) * (h : ℝ)) < (1 - (b : ℝ)) * (h : ℝ) by
        nlinarith)))
    let r_min : ℝ := min ηx ((Finset.range (M₀ + 1)).inf' Finset.nonempty_range_add_one
      fun l ↦ meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))
    have hr_min_pos : 0 < r_min := by
      refine lt_min hηx0 ?_
      rw [Finset.lt_inf'_iff]
      intro l _
      exact div_pos (hmean_pos l) hm_lim_pos
    have hr_min_le1 : r_min ≤ 1 := (min_le_left _ _).trans hηx1.le
    have hstep_all : ∀ l : ℕ, r_min ≤ meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)) := by
      intro l
      by_cases hl : M₀ ≤ l
      · refine (min_le_left _ _).trans ?_
        rw [le_div_iff₀ hm_lim_pos]
        exact (hM₀ l hl).le
      · push Not at hl
        refine (min_le_right _ _).trans ?_
        exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    have hstep_ge : ∀ l ≥ M₀, ηx ≤ meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)) := by
      intro l hl
      rw [le_div_iff₀ hm_lim_pos]
      exact (hM₀ l hl).le
    have hu_ratio_bound : ∀ (n k : ℕ), k ≤ n →
        u (n - k) / u n ≤ (r_min⁻¹) ^ M₀ * (ηx⁻¹) ^ k := by
      intro n k hkn
      have hsplit_u : u n = u (n - k) *
          ∏ l ∈ Finset.Ico (n - k) n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ))) := by
        dsimp only [u]
        have hrange_split : Finset.range n = Finset.range (n - k) ∪ Finset.Ico (n - k) n := by
          rw [Finset.range_eq_Ico,
            ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (n - k)) (by omega : n - k ≤ n),
            ← Finset.range_eq_Ico]
        have hdisj : Disjoint (Finset.range (n - k)) (Finset.Ico (n - k) n) :=
          Finset.disjoint_left.mpr fun m hm1 hm2 ↦
            not_le_of_gt (Finset.mem_range.mp hm1) (Finset.mem_Ico.mp hm2).1
        rw [hrange_split, Finset.prod_union hdisj]
      rw [hsplit_u, div_mul_eq_div_div, div_self (hu_pos (n - k)).ne', one_div]
      have hprod_ge : r_min ^ M₀ * ηx ^ k ≤
          ∏ l ∈ Finset.Ico (n - k) n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ))) := by
        have hcard : (Finset.Ico (n - k) n).card = k := by simp [Nat.card_Ico]; omega
        have hge_each : ∀ l ∈ Finset.Ico (n - k) n,
            (if l < M₀ then r_min else ηx) ≤ meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)) := by
          intro l _
          split_ifs with hl
          · exact hstep_all l
          · exact hstep_ge l (not_lt.mp hl)
        have hprod1 : ∏ l ∈ Finset.Ico (n - k) n, (if l < M₀ then r_min else ηx) ≤
            ∏ l ∈ Finset.Ico (n - k) n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ))) :=
          Finset.prod_le_prod₀ (fun l _ ↦ by split_ifs <;> positivity)
            hge_each
        refine le_trans ?_ hprod1
        have hlt_sub : (Finset.Ico (n - k) n).filter (fun l ↦ l < M₀) ⊆ Finset.range M₀ := by
          intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; exact hl.2
        have hcard_lt : ((Finset.Ico (n - k) n).filter (fun l ↦ l < M₀)).card ≤ M₀ :=
          (Finset.card_le_card hlt_sub).trans (by simp)
        have hprod_ite : ∏ l ∈ Finset.Ico (n - k) n, (if l < M₀ then r_min else ηx) =
            r_min ^ ((Finset.Ico (n - k) n).filter (fun l ↦ l < M₀)).card *
              ηx ^ ((Finset.Ico (n - k) n).filter (fun l ↦ ¬ l < M₀)).card := by
          rw [← Finset.prod_filter_mul_prod_filter_not (p := fun l ↦ l < M₀),
            Finset.prod_congr rfl (fun l hl ↦ ite_eq_left_iff.mpr fun h ↦
              absurd (Finset.mem_filter.mp hl).2 h),
            Finset.prod_congr rfl (fun l hl ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_filter.mp hl).2),
            Finset.prod_const, Finset.prod_const]
        rw [hprod_ite]
        have hsum_cards :
            ((Finset.Ico (n - k) n).filter (fun l ↦ l < M₀)).card +
              ((Finset.Ico (n - k) n).filter (fun l ↦ ¬ l < M₀)).card = k := by
          rw [Finset.card_filter_add_card_filter_not, hcard]
        have hr_pow : r_min ^ M₀ ≤
            r_min ^ ((Finset.Ico (n - k) n).filter (fun l ↦ l < M₀)).card :=
          pow_le_pow_of_le_one hr_min_pos.le hr_min_le1 hcard_lt
        have hη_pow : ηx ^ k ≤
            ηx ^ ((Finset.Ico (n - k) n).filter (fun l ↦ ¬ l < M₀)).card :=
          pow_le_pow_of_le_one hηx0.le hηx1.le (by omega)
        exact mul_le_mul hr_pow hη_pow (pow_nonneg hηx0.le _) (pow_nonneg hr_min_pos.le _)
      have hinv := inv_anti₀ (mul_pos (pow_pos hr_min_pos M₀) (pow_pos hηx0 k)) hprod_ge
      rwa [mul_inv, ← inv_pow, ← inv_pow] at hinv
    let initTerm : ℕ → ℝ := fun n ↦
      (((∏ l ∈ Finset.range n,
        ENNReal.ofReal ((1 - (b : ℝ)) / meanFitness (P l))) •
        ((P₀ : Measure Fitness).withDensity fun y ↦ ENNReal.ofReal ((y : ℝ) ^ n))).real
        (Set.Iic x))
    let mutTerm : ℕ → ℕ → ℝ := fun n k ↦
      if k < n then
        (u (n - k) / u n) *
          ((b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness))
      else 0
    have hdist_eq : ∀ n : ℕ, distFunc (P n) x = initTerm n + ∑' k : ℕ, mutTerm n k := by
      intro n
      have hexp := congrArg (fun μ : Measure Fitness ↦ μ.real (Set.Iic x))
        (forwardSeq_expansion (fun _ ↦ b) Q P₀ hQ0 hP₀_ne0 (fun _ ↦ hb1) n)
      rw [distFunc_def, hexp, Measure.real, _root_.add_apply,
        ENNReal.toReal_add (by
          rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic,
            ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness n P₀).integrableOn
              (Eventually.of_forall fun y ↦ pow_nonneg y.2.1 n)]
          exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)
          (by
            rw [hmeas_sum_apply]
            refine ENNReal.sum_ne_top.mpr fun j _ ↦ ?_
            rw [_root_.smul_apply, smul_eq_mul]
            exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
              (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
              (measure_ne_top _ _)),
        ← Measure.real, ← Measure.real]
      congr 1
      rw [Measure.real, hmeas_sum_apply,
        ENNReal.toReal_sum fun j _ ↦ by
          rw [_root_.smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
            (measure_ne_top _ _),
        tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
          simp only [Finset.mem_range, not_lt] at hk
          simp [mutTerm, not_lt.mpr hk]]
      refine Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
          simp only [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          rcases Finset.mem_Icc.mp hj₁ with ⟨_, hjn₁⟩
          rcases Finset.mem_Icc.mp hj₂ with ⟨_, hjn₂⟩
          omega)
        (fun k hk ↦ by
          have hkn : k < n := Finset.mem_range.mp hk
          exact ⟨n - k, by simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hnj_lt : n - j < n := by omega
      simp only [mutTerm, hnj_lt, ↓reduceIte]
      have hsplit_u : u n = u (n - (n - j)) *
          ∏ l ∈ Finset.Ico j n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ))) := by
        have hsub_eq : n - (n - j) = j := by omega
        rw [hsub_eq]
        dsimp only [u]
        have hrange_split : Finset.range n = Finset.range j ∪ Finset.Ico j n := by
          rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hjn,
            ← Finset.range_eq_Ico]
        have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) :=
          Finset.disjoint_left.mpr fun m hm1 hm2 ↦
            not_le_of_gt (Finset.mem_range.mp hm1) (Finset.mem_Ico.mp hm2).1
        rw [hrange_split, Finset.prod_union hdisj]
      rw [hsplit_u, div_mul_eq_div_div, div_self (hu_pos (n - (n - j))).ne', one_div]
      rcases eq_or_lt_of_le (moment_nonneg (n - j) Q) with hm0 | hm_pos
      · rw [_root_.smul_apply, smul_eq_mul, ← hm0, mul_zero, ENNReal.ofReal_zero, mul_zero,
          zero_mul, ENNReal.toReal_zero]
        have hae0 :
            (fun y : Fitness ↦ ((y : ℝ) / (h : ℝ)) ^ (n - j)) =ᵐ[(Q : Measure Fitness)] 0 := by
          have hae_pow := (integral_eq_zero_iff_of_nonneg_ae
            (Eventually.of_forall fun y ↦ pow_nonneg y.2.1 (n - j))
            (integrable_pow_fitness (n - j) Q)).mp hm0.symm
          filter_upwards [hae_pow] with y hy
          simp [div_pow, hy]
        rw [setIntegral_congr_ae measurableSet_Iic (hae0.mono fun y hy _ ↦ hy)]
        simp
      · rw [_root_.smul_apply, smul_eq_mul, coe_powerTiltedLaw_eq_withDensity hm_pos,
          withDensity_apply _ measurableSet_Iic,
          ← ofReal_integral_eq_lintegral_ofReal
            (((integrable_pow_fitness (n - j) Q).div_const (moment (n - j) Q)).integrableOn)
            (Eventually.of_forall fun y ↦ div_nonneg (pow_nonneg y.2.1 _) hm_pos.le),
          ← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le,
          ← ENNReal.ofReal_mul
            (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le),
          ← ENNReal.ofReal_mul (mul_nonneg
            (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
            (mul_nonneg hb_pos.le hm_pos.le)),
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg
            (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
            (mul_nonneg hb_pos.le hm_pos.le))
            (integral_nonneg fun y ↦ div_nonneg (pow_nonneg y.2.1 _) hm_pos.le)),
          integral_div]
        simp_rw [div_pow]
        rw [integral_div]
        have hpow_prod : (h : ℝ) ^ (n - j) = ∏ _ ∈ Finset.Ico j n, (h : ℝ) := by
          simp [Nat.card_Ico]
        have hrhs :
            (∏ l ∈ Finset.Ico j n, meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ *
              ((b : ℝ) * ((∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)) /
                (h : ℝ) ^ (n - j))) =
            (∏ l ∈ Finset.Ico j n,
              ((meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ * (h : ℝ)⁻¹)) *
              ((b : ℝ) * ∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)) := by
          rw [hpow_prod, div_eq_mul_inv, ← mul_assoc (b : ℝ),
            mul_left_comm _ ((b : ℝ) * ∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)),
            mul_comm ((b : ℝ) * ∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)),
            ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        rw [hrhs]
        have hprod_match :
            (∏ l ∈ Finset.Ico j n, (1 - (b : ℝ)) / meanFitness (P l)) *
              ((b : ℝ) * moment (n - j) Q) *
              ((∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)) / moment (n - j) Q) =
            (∏ l ∈ Finset.Ico j n,
              ((meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ * (h : ℝ)⁻¹)) *
              ((b : ℝ) * ∫ y in Set.Iic x, (y : ℝ) ^ (n - j) ∂(Q : Measure Fitness)) := by
          have h1 : (∏ l ∈ Finset.Ico j n, (1 - (b : ℝ)) / meanFitness (P l)) =
              ∏ l ∈ Finset.Ico j n,
                ((meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹ * (h : ℝ)⁻¹) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [h1b_pos.ne', hh_pos.ne', (hmean_pos l).ne']
          rw [h1]
          field_simp [hm_pos.ne']
        exact hprod_match
    have hinit_tendsto : Tendsto initTerm atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ, |initTerm n| ≤ (r_min⁻¹) ^ M₀ * (qx / ηx) ^ n := by
        intro n
        have hnn : 0 ≤ initTerm n := measureReal_nonneg
        rw [abs_of_nonneg hnn]
        have hle1 : initTerm n ≤ (1 / u n) * qx ^ n := by
          dsimp only [initTerm, u, qx]
          rw [Measure.real, _root_.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic,
            ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness n P₀).integrableOn
              (Eventually.of_forall fun y ↦ pow_nonneg y.2.1 n),
            ← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le,
            ← ENNReal.ofReal_mul
              (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le),
            ENNReal.toReal_ofReal (mul_nonneg
              (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
              (integral_nonneg fun y ↦ pow_nonneg y.2.1 n))]
          have hint_le : ∫ y in Set.Iic x, (y : ℝ) ^ n ∂(P₀ : Measure Fitness) ≤ (x : ℝ) ^ n := by
            calc ∫ y in Set.Iic x, (y : ℝ) ^ n ∂(P₀ : Measure Fitness)
                ≤ ∫ _ in Set.Iic x, (x : ℝ) ^ n ∂(P₀ : Measure Fitness) := by
                  refine setIntegral_mono_on (integrable_pow_fitness n P₀).integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iic fun y hy ↦ ?_
                  exact pow_le_pow_left₀ y.2.1 (Subtype.coe_le_coe.mpr hy) n
              _ = (x : ℝ) ^ n * (P₀ : Measure Fitness).real (Set.Iic x) := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ (x : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left measureReal_le_one
                  (pow_nonneg x.2.1 n)
              _ = (x : ℝ) ^ n := mul_one _
          have hpow_prod : (h : ℝ) ^ n = ∏ _ ∈ Finset.range n, (h : ℝ) := by simp
          have hprod_eq : (∏ l ∈ Finset.range n, (1 - (b : ℝ)) / meanFitness (P l)) =
              (∏ l ∈ Finset.range n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹) *
                ((h : ℝ) ^ n)⁻¹ := by
            rw [hpow_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            field_simp [h1b_pos.ne', hh_pos.ne', (hmean_pos l).ne']
          rw [div_pow, one_div, ← Finset.prod_inv_distrib, div_eq_mul_inv,
            mul_comm ((x : ℝ) ^ n), ← mul_assoc]
          calc (∏ i ∈ Finset.range n, (1 - (b : ℝ)) / meanFitness (P i)) *
                ∫ y in Set.Iic x, (y : ℝ) ^ n ∂(P₀ : Measure Fitness)
              ≤ (∏ i ∈ Finset.range n, (1 - (b : ℝ)) / meanFitness (P i)) * (x : ℝ) ^ n :=
                mul_le_mul_of_nonneg_left hint_le
                  (Finset.prod_nonneg fun l _ ↦ div_nonneg h1b_pos.le (hmean_pos l).le)
            _ = (∏ l ∈ Finset.range n, (meanFitness (P l) / ((1 - (b : ℝ)) * (h : ℝ)))⁻¹) *
                  ((h : ℝ) ^ n)⁻¹ * (x : ℝ) ^ n := by rw [hprod_eq]
        have hu0 : u 0 / u n ≤ (r_min⁻¹) ^ M₀ * (ηx⁻¹) ^ n := by
          have h := hu_ratio_bound n n le_rfl
          rwa [Nat.sub_self] at h
        dsimp only [u] at hu0
        rw [Finset.range_zero, Finset.prod_empty] at hu0
        calc initTerm n
            ≤ (1 / u n) * qx ^ n := hle1
          _ ≤ ((r_min⁻¹) ^ M₀ * (ηx⁻¹) ^ n) * qx ^ n :=
              mul_le_mul_of_nonneg_right hu0 (pow_nonneg hqx0 n)
          _ = (r_min⁻¹) ^ M₀ * (qx / ηx) ^ n := by
              rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
      exact squeeze_zero_norm hbound
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hqx0 hηx0.le)
          ((div_lt_one hηx0).mpr hηx_gt)).const_mul ((r_min⁻¹) ^ M₀)))
    have hmut_tendsto : Tendsto (fun n ↦ ∑' k : ℕ, mutTerm n k) atTop
        (𝓝 (∑' k : ℕ,
          (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness))) := by
      refine tendsto_tsum_dom
        (((summable_geometric_of_lt_one (div_nonneg hqx0 hηx0.le)
          ((div_lt_one hηx0).mpr hηx_gt)).mul_left ((r_min⁻¹) ^ M₀)))
        (fun k ↦ ?_) (fun n k ↦ ?_)
      · have hratio_k : Tendsto (fun n ↦ u (n - k) / u n) atTop (𝓝 1) := by
          have heq : (fun m : ℕ ↦ u m / u (m + k)) =
              fun m : ℕ ↦ ∏ j ∈ Finset.range k,
                ((1 - (b : ℝ)) * (h : ℝ)) / meanFitness (P (m + j)) := by
            ext m
            have hsplit_u : u (m + k) = u m *
                ∏ j ∈ Finset.range k, (meanFitness (P (m + j)) / ((1 - (b : ℝ)) * (h : ℝ))) := by
              dsimp only [u]
              have hrange_split : Finset.range (m + k) = Finset.range m ∪ Finset.Ico m (m + k) := by
                rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
                  (Nat.le_add_right m k), ← Finset.range_eq_Ico]
              have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + k)) :=
                Finset.disjoint_left.mpr fun l hl1 hl2 ↦
                  not_le_of_gt (Finset.mem_range.mp hl1) (Finset.mem_Ico.mp hl2).1
              rw [hrange_split, Finset.prod_union hdisj]
              congr 1
              refine Finset.prod_bij (fun l _ ↦ l - m)
                (fun l hl ↦ by
                  rcases Finset.mem_Ico.mp hl with ⟨hl1, hl2⟩
                  simp only [Finset.mem_range]; omega)
                (fun l₁ hl₁ l₂ hl₂ h ↦ by
                  rcases Finset.mem_Ico.mp hl₁ with ⟨hl1₁, _⟩
                  rcases Finset.mem_Ico.mp hl₂ with ⟨hl1₂, _⟩
                  omega)
                (fun j hj ↦ by
                  have hjk : j < k := Finset.mem_range.mp hj
                  exact ⟨m + j, by simp only [Finset.mem_Ico]; omega, by omega⟩)
                (fun l hl ↦ by
                  rcases Finset.mem_Ico.mp hl with ⟨hl1, _⟩
                  have hml : m + (l - m) = l := by omega
                  rw [hml])
            rw [hsplit_u, div_mul_eq_div_div, div_self (hu_pos m).ne', one_div,
              ← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            field_simp [h1b_pos.ne', hh_pos.ne', (hmean_pos (m + j)).ne']
          have hlim_m : Tendsto (fun m : ℕ ↦ u m / u (m + k)) atTop (𝓝 1) := by
            rw [heq]
            refine tendsto_finset_prod_one (Finset.range k)
              (fun j m ↦ ((1 - (b : ℝ)) * (h : ℝ)) / meanFitness (P (m + j))) fun j _ ↦ ?_
            have hshift : Tendsto (fun m : ℕ ↦ meanFitness (P (m + j))) atTop
                (𝓝 ((1 - (b : ℝ)) * (h : ℝ))) :=
              (tendsto_add_atTop_iff_nat j).mpr hmean_tendsto
            have hdiv : Tendsto (fun m : ℕ ↦ ((1 - (b : ℝ)) * (h : ℝ)) / meanFitness (P (m + j)))
                atTop (𝓝 (((1 - (b : ℝ)) * (h : ℝ)) / ((1 - (b : ℝ)) * (h : ℝ)))) :=
              tendsto_const_nhds.div hshift hm_lim_pos.ne'
            simpa only [div_self hm_lim_pos.ne'] using hdiv
          have hshift_n : Tendsto (fun n : ℕ ↦ u (n - k) / u (n - k + k)) atTop (𝓝 1) :=
            (tendsto_add_atTop_iff_nat k).mp (by simpa only [Nat.add_sub_cancel] using hlim_m)
          refine hshift_n.congr' ?_
          filter_upwards [eventually_ge_atTop k] with n hn
          rw [Nat.sub_add_cancel hn]
        have hev : (fun n ↦ mutTerm n k) =ᶠ[atTop]
            fun n ↦ (u (n - k) / u n) *
              ((b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness)) := by
          filter_upwards [eventually_gt_atTop k] with n hn
          simp [mutTerm, hn]
        exact ((hratio_k.mul_const _).congr' hev.symm).trans (by simp)
      · dsimp only [mutTerm]
        split_ifs with hkn
        · have hint_nn :
              0 ≤ (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness) :=
            mul_nonneg hb_pos.le (integral_nonneg fun y ↦ pow_nonneg (div_nonneg y.2.1 hh_pos.le) k)
          have hnn : 0 ≤ (u (n - k) / u n) *
              ((b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness)) :=
            mul_nonneg (div_nonneg (hu_pos _).le (hu_pos _).le) hint_nn
          rw [Real.norm_of_nonneg hnn]
          have hint_le :
              (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness) ≤
              qx ^ k := by
            have h1 :
                ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness) ≤ qx ^ k := by
              calc ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness)
                  ≤ ∫ _ in Set.Iic x, qx ^ k ∂(Q : Measure Fitness) := by
                    refine setIntegral_mono_on
                      ((integrable_pow_fitness k Q).div_const ((h : ℝ) ^ k) |>.congr
                        (Eventually.of_forall fun y ↦ by dsimp only; rw [div_pow])).integrableOn
                      (integrableOn_const (hs := measure_ne_top _ _))
                      measurableSet_Iic fun y hy ↦ ?_
                    exact pow_le_pow_left₀ (div_nonneg y.2.1 hh_pos.le)
                      (div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr hy) hh_pos.le) k
                _ = qx ^ k * (Q : Measure Fitness).real (Set.Iic x) := by
                    rw [setIntegral_const, smul_eq_mul, mul_comm]
                _ ≤ qx ^ k * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (pow_nonneg hqx0 k)
                _ = qx ^ k := mul_one _
            calc (b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness)
                ≤ 1 * qx ^ k := mul_le_mul (unitInterval.le_one b) h1
                  (integral_nonneg fun y ↦ pow_nonneg (div_nonneg y.2.1 hh_pos.le) k) zero_le_one
              _ = qx ^ k := one_mul _
          calc (u (n - k) / u n) *
                ((b : ℝ) * ∫ y in Set.Iic x, ((y : ℝ) / (h : ℝ)) ^ k ∂(Q : Measure Fitness))
              ≤ ((r_min⁻¹) ^ M₀ * (ηx⁻¹) ^ k) * qx ^ k :=
                mul_le_mul (hu_ratio_bound n k hkn.le) hint_le hint_nn
                  (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_min_pos.le) M₀)
                    (pow_nonneg (inv_nonneg.mpr hηx0.le) k))
            _ = (r_min⁻¹) ^ M₀ * (qx / ηx) ^ k := by
                rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
        · simp only [norm_zero]; positivity
    rw [hK_Iic]
    have hsum_lim := hinit_tendsto.add hmut_tendsto
    rw [zero_add] at hsum_lim
    exact hsum_lim.congr fun n ↦ (hdist_eq n).symm
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let F : ℝ →ᵇ ℝ :=
    { toContinuousMap :=
        { toFun := fun r ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one r)
          continuous_toFun := f.continuous.comp continuous_projIcc }
      map_bounded' := by
        obtain ⟨C, hC⟩ := f.map_bounded'
        exact ⟨C, fun r s ↦ hC _ _⟩ }
  let coeFit : Fitness → ℝ := fun x ↦ (x : ℝ)
  have hF_eq : ∀ u : FitnessLaw,
      ∫ x : Fitness, f x ∂(u : Measure Fitness) =
        ∫ r : ℝ, F r ∂((u.map coeFit : ProbabilityMeasure ℝ) : Measure ℝ) := by
    intro u
    change ∫ x : Fitness, f x ∂(u : Measure Fitness) =
      ∫ r : ℝ, F r ∂((u : Measure Fitness).map coeFit)
    rw [integral_map continuous_coe_fitness.aemeasurable F.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk, coeFit]
    congr 1
    exact (Set.projIcc_val zero_le_one x).symm
  simp_rw [hF_eq]
  have hmap_tendsto :
      Tendsto (fun n ↦ (P n).map coeFit) atTop (𝓝 (K.map coeFit)) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense dense_univ fun r _ ↦ ?_
    have hcdf_eq : ∀ w : FitnessLaw,
        cdf ((w.map coeFit : ProbabilityMeasure ℝ) : Measure ℝ) r =
          if hr0 : r < 0 then 0
          else if hr1 : 1 ≤ r then 1
          else distFunc w ⟨r, not_lt.mp hr0, (not_le.mp hr1).le⟩ := by
      intro w
      change cdf ((w : Measure Fitness).map coeFit) r = _
      rw [ProbabilityTheory.cdf_eq_real, Measure.real,
        Measure.map_apply measurable_coe_fitness measurableSet_Iic]
      split_ifs with hr0 hr1
      · have hemp : coeFit ⁻¹' Set.Iic r = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
            coeFit]
          exact hr0.trans_le y.2.1
        rw [hemp, measure_empty, ENNReal.toReal_zero]
      · have hall : coeFit ⁻¹' Set.Iic r = Set.univ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, coeFit]
          exact y.2.2.trans hr1
        rw [hall, measure_univ, ENNReal.toReal_one]
      · rw [distFunc_def, Measure.real]
        congr 2
    simp_rw [hcdf_eq]
    split_ifs with hr0 hr1
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hcdf_tendsto ⟨r, not_lt.mp hr0, (not_le.mp hr1).le⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_tendsto) F

end Papers.arxiv_2001_07033

