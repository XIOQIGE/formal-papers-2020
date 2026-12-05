module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.InvariantUniqueness
public import Papers.arxiv_2001_07033.RandomWeakConvergenceCases

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Upper-Truncation Monotonicity and Tripling Mean-Fitness Limit (Section 4.7)

This module formalizes the upper-truncation `≤_{a-}` comparison lemmas and the Case 4 tripling
mean-fitness convergence lemma needed in Section 4.7 (`Theorem 2`) of Linglong Yuan,
*Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

- `backwardSeq_compLtOrder_upperTruncate`, `quenchedLimit_compLtOrder_upperTruncate`,
  `forwardSeq_compLtOrder_upperTruncate`: `≤_{a-}` dominance of upper-truncated forward/backward
  Kingman sequences and quenched limits.
- `tendsto_integral_upperTruncate`: weak convergence `Q^{(k)} \Rightarrow Q` as `h_k \uparrow h`.
- `tendsto_meanFitness_randomQuenchedLimit_upperTruncate_ae`: almost sure convergence of
  `m(\mathcal{I}_{0, h_k}^{(k)}) \to m(\mathcal{I}_{0, h})` as `h_k \uparrow h` in the
  condensation regime (`\mathcal{I}_{0,h}(\{h\}) > 0` a.s.).

## Main declarations

- `Papers.arxiv_2001_07033.backwardSeq_compLtOrder_upperTruncate`
- `Papers.arxiv_2001_07033.quenchedLimit_compLtOrder_upperTruncate`
- `Papers.arxiv_2001_07033.forwardSeq_compLtOrder_upperTruncate`
- `Papers.arxiv_2001_07033.tendsto_integral_upperTruncate`
- `Papers.arxiv_2001_07033.tendsto_meanFitness_randomQuenchedLimit_upperTruncate_ae`

## Source correspondence

- Section 4.7 (`Theorem 2`, Case 4 tripling bound `P'_n \le_{h-} P_n \le_{h_k-} P^{(k)}_n`
  and `m(\mathcal{I}_{0, h_k}^{(k)}) \to m(\mathcal{I}_{0, h})`):
  `forwardSeq_compLtOrder_upperTruncate`, `tendsto_integral_upperTruncate`,
  `tendsto_meanFitness_randomQuenchedLimit_upperTruncate_ae`.

-/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Papers.arxiv_2001_07033
/-! ### Truncation Monotonicity and Case 4 Tripling Helpers -/
lemma backwardSeq_compLtOrder_upperTruncate (b : ℕ → Fitness) (Q : FitnessLaw)
    {a h : Fitness} (hQ0 : Q ≠ diracLaw 0) (ha0 : 0 < a) (hah : a ≤ h)
    {n j : ℕ} (hb : ∀ m, j ≤ m → b (m + 1) < 1) (hjn : j ≤ n) :
    CompLtOrder a
      (backwardSeq b Q (diracLaw h) n j : Measure Fitness)
      (backwardSeq b (upperTruncate Q a) (diracLaw a) n j : Measure Fitness) := by
  have ha_ne0 : diracLaw a ≠ diracLaw 0 := fun h0 ↦
    ha0.ne' (by simpa using congrArg supSupport h0)
  have hQa_ne0 : upperTruncate Q a ≠ diracLaw 0 := upperTruncate_ne_diracZero hQ0 ha0
  induction hd : n - j generalizing j with
  | zero =>
    have hge : n ≤ j := by omega
    rw [backwardSeq_of_ge b Q (diracLaw h) hge,
      backwardSeq_of_ge b (upperTruncate Q a) (diracLaw a) hge]
    exact compLtOrder_diracLaw_diracLaw hah
  | succ d ih =>
    have hlt : j < n := by omega
    rw [backwardSeq_of_lt b Q (diracLaw h) hlt,
      backwardSeq_of_lt b (upperTruncate Q a) (diracLaw a) hlt]
    have hb_succ : ∀ m, j + 1 ≤ m → b (m + 1) < 1 := fun m hm ↦ hb m (Nat.le_of_succ_le hm)
    have hih := ih hb_succ (by omega) (by omega)
    let u' := backwardSeq b Q (diracLaw h) n (j + 1)
    let u := backwardSeq b (upperTruncate Q a) (diracLaw a) n (j + 1)
    have hu_supp : supSupport u ≤ a :=
      supSupport_backwardSeq_le b (upperTruncate Q a) (diracLaw a)
        (supSupport_upperTruncate_le Q a) (supSupport_diracLaw (x := a)).le hb_succ
    have hmean_u_pos : 0 < meanFitness u :=
      meanFitness_backwardSeq_pos b (upperTruncate Q a) (diracLaw a) hQa_ne0 ha_ne0 hb_succ
    have hmean_le : meanFitness u ≤ meanFitness u' := (hih.stochOrder hu_supp).meanFitness_le
    intro A hA hAIio
    rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    refine add_le_add (mul_le_mul_right ?_ _)
      (mul_le_mul_right (compLtOrder_upperTruncate A hA hAIio) _)
    change (sizeBiased u' : Measure Fitness) A ≤ (sizeBiased u : Measure Fitness) A
    rw [coe_sizeBiased_apply (hmean_u_pos.trans_le hmean_le) hA,
      coe_sizeBiased_apply hmean_u_pos hA]
    refine mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hmean_le)) ?_
    have hres_le : (u' : Measure Fitness).restrict (Set.Iio a) ≤
        (u : Measure Fitness).restrict (Set.Iio a) := Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact hih (s ∩ Set.Iio a) (hs.inter measurableSet_Iio) Set.inter_subset_right
    have hsubA : A = A ∩ Set.Iio a := (Set.inter_eq_left.mpr hAIio).symm
    have hresA_u' : (u' : Measure Fitness).restrict A =
        ((u' : Measure Fitness).restrict (Set.Iio a)).restrict A := by
      rw [Measure.restrict_restrict hA, ← hsubA]
    have hresA_u : (u : Measure Fitness).restrict A =
        ((u : Measure Fitness).restrict (Set.Iio a)).restrict A := by
      rw [Measure.restrict_restrict hA, ← hsubA]
    rw [hresA_u', hresA_u]
    exact lintegral_mono' (Measure.restrict_mono_measure (s := A) hres_le) le_rfl

lemma quenchedLimit_compLtOrder_upperTruncate (b : ℕ → Fitness) (Q : FitnessLaw)
    {a h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (ha0 : 0 < a) (hah : a ≤ h)
    (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    CompLtOrder a
      (quenchedLimit b Q h j : Measure Fitness)
      (quenchedLimit b (upperTruncate Q a) a j : Measure Fitness) := by
  have hQa0 : upperTruncate Q a ≠ diracLaw 0 := upperTruncate_ne_diracZero hQ0 ha0
  have hQa_le : supSupport (upperTruncate Q a) ≤ a := supSupport_upperTruncate_le Q a
  have htv_u' := quenchedLimit_tendsto_tv b Q h hQ0 hQh hb j
  have htv_u := quenchedLimit_tendsto_tv b (upperTruncate Q a) a hQa0 hQa_le hb j
  intro A hA hAIio
  have hlim_u' : Tendsto (fun n ↦
      ((backwardSeq b Q (diracLaw h) n j : Measure Fitness) A).toReal) atTop
      (𝓝 ((quenchedLimit b Q h j : Measure Fitness) A).toReal) := by
    rw [Metric.tendsto_nhds] at htv_u' ⊢
    intro ε hε
    refine (htv_u' ε hε).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist hA) hn
  have hlim_u : Tendsto (fun n ↦
      ((backwardSeq b (upperTruncate Q a) (diracLaw a) n j : Measure Fitness) A).toReal) atTop
      (𝓝 ((quenchedLimit b (upperTruncate Q a) a j : Measure Fitness) A).toReal) := by
    rw [Metric.tendsto_nhds] at htv_u ⊢
    intro ε hε
    refine (htv_u ε hε).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist hA) hn
  have hle_real : ((quenchedLimit b Q h j : Measure Fitness) A).toReal ≤
      ((quenchedLimit b (upperTruncate Q a) a j : Measure Fitness) A).toReal :=
    le_of_tendsto_of_tendsto hlim_u' hlim_u (eventually_ge_atTop j |>.mono fun n hjn ↦
      ENNReal.toReal_mono (measure_ne_top _ _)
        (backwardSeq_compLtOrder_upperTruncate b Q hQ0 ha0 hah (fun m _ ↦ hb m) hjn A hA hAIio))
  rw [← ENNReal.ofReal_toReal
      (measure_ne_top (quenchedLimit b Q h j : Measure Fitness) A),
    ← ENNReal.ofReal_toReal
      (measure_ne_top (quenchedLimit b (upperTruncate Q a) a j : Measure Fitness) A)]
  exact ENNReal.ofReal_le_ofReal hle_real

lemma forwardSeq_compLtOrder_upperTruncate (b : ℕ → Fitness) (Q P₀ : FitnessLaw)
    {a : Fitness} (hQ0 : Q ≠ diracLaw 0) (ha0 : 0 < a)
    (hP₀_ne0 : P₀ ≠ diracLaw 0) (hb : ∀ n, b n < 1) (n : ℕ) :
    CompLtOrder a
      (forwardSeq b Q P₀ n : Measure Fitness)
      (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) n : Measure Fitness) := by
  have hQa0 : upperTruncate Q a ≠ diracLaw 0 := upperTruncate_ne_diracZero hQ0 ha0
  have hPa0 : upperTruncate P₀ a ≠ diracLaw 0 := upperTruncate_ne_diracZero hP₀_ne0 ha0
  induction n with
  | zero => exact compLtOrder_upperTruncate
  | succ m ih =>
    rw [forwardSeq_succ, forwardSeq_succ]
    have hsupp_m : supSupport (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m) ≤ a :=
      supSupport_forwardSeq_le b (upperTruncate Q a) (upperTruncate P₀ a)
        (supSupport_upperTruncate_le Q a) (supSupport_upperTruncate_le P₀ a) hb m
    have hm_pos : 0 < meanFitness (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m) :=
      meanFitness_forwardSeq_pos b (upperTruncate Q a) (upperTruncate P₀ a) hQa0 hPa0 hb m
    have hmean_le : meanFitness (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m) ≤
        meanFitness (forwardSeq b Q P₀ m) := (ih.stochOrder hsupp_m).meanFitness_le
    intro A hA hAIio
    rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    refine add_le_add (mul_le_mul_right ?_ _)
      (mul_le_mul_right (compLtOrder_upperTruncate A hA hAIio) _)
    change (sizeBiased (forwardSeq b Q P₀ m) : Measure Fitness) A ≤
      (sizeBiased (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m) : Measure Fitness) A
    rw [coe_sizeBiased_apply (hm_pos.trans_le hmean_le) hA, coe_sizeBiased_apply hm_pos hA]
    refine mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hmean_le)) ?_
    have hres_le :
        (forwardSeq b Q P₀ m : Measure Fitness).restrict (Set.Iio a) ≤
        (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m : Measure Fitness).restrict
          (Set.Iio a) := Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact ih (s ∩ Set.Iio a) (hs.inter measurableSet_Iio) Set.inter_subset_right
    have hsubA : A = A ∩ Set.Iio a := (Set.inter_eq_left.mpr hAIio).symm
    have hresA_1 : (forwardSeq b Q P₀ m : Measure Fitness).restrict A =
        ((forwardSeq b Q P₀ m : Measure Fitness).restrict (Set.Iio a)).restrict A := by
      rw [Measure.restrict_restrict hA, ← hsubA]
    have hresA_2 :
        (forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m : Measure Fitness).restrict A =
        ((forwardSeq b (upperTruncate Q a) (upperTruncate P₀ a) m : Measure Fitness).restrict
          (Set.Iio a)).restrict A := by
      rw [Measure.restrict_restrict hA, ← hsubA]
    rw [hresA_1, hresA_2]
    exact lintegral_mono' (Measure.restrict_mono_measure (s := A) hres_le) le_rfl

lemma tendsto_integral_upperTruncate (Q : FitnessLaw) {h : Fitness}
    (hQh : supSupport Q ≤ h) {hk : ℕ → Fitness} (hk_le : ∀ k, hk k ≤ h)
    (hk_tend : Tendsto (fun k ↦ (hk k : ℝ)) atTop (𝓝 (h : ℝ))) (f : C(Fitness, ℝ)) :
    Tendsto (fun k ↦ ∫ x, f x ∂(upperTruncate Q (hk k) : Measure Fitness)) atTop
      (𝓝 (∫ x, f x ∂(Q : Measure Fitness))) := by
  have heq : ∀ k, ∫ x, f x ∂(upperTruncate Q (hk k) : Measure Fitness) =
      ∫ x, (if x < hk k then f x else f (hk k)) ∂(Q : Measure Fitness) := fun k ↦ by
    rw [coe_upperTruncate, integral_add_measure
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
      ((f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).smul_measure (measure_ne_top _ _)),
      integral_smul_measure, smul_eq_mul,
      integral_dirac' _ (hk k) f.continuous.stronglyMeasurable,
      ← Measure.real_def, ← smul_eq_mul,
      ← integral_indicator (f := fun x ↦ f x) measurableSet_Iio,
      ← integral_indicator_const (f (hk k)) measurableSet_Ici,
      ← integral_add
        ((f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator measurableSet_Iio)
        ((integrable_const (f (hk k))).indicator measurableSet_Ici)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x < hk k
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  simp_rw [heq]
  have hnorm_f : ∀ x : Fitness, ‖f x‖ ≤ ‖f‖ := fun x ↦ f.norm_coe_le_norm x
  refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.ite measurableSet_Iio measurable_const).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun k ↦ Eventually.of_forall fun x ↦ by
      split_ifs
      · exact hnorm_f x
      · exact hnorm_f (hk k)) ?_
  filter_upwards [ae_le_supSupport Q] with x hx
  have hxh : x ≤ h := hx.trans hQh
  rcases lt_or_eq_of_le hxh with hlt | hxeq
  · obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hk_tend)
      ((h : ℝ) - (x : ℝ)) (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)))
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hkK ↦ ?_
    have hd := hK k hkK
    rw [Real.dist_eq, abs_lt] at hd
    have hxk : x < hk k := Subtype.coe_lt_coe.mp (by linarith [hd.1])
    simp [hxk]
  · subst hxeq
    have hfk : Tendsto (fun k ↦ f (hk k)) atTop (𝓝 (f x)) :=
      (f.continuous.tendsto x).comp (tendsto_subtype_rng.mpr hk_tend)
    refine Tendsto.congr' ?_ hfk
    refine Eventually.of_forall fun k ↦ ?_
    have hnot : ¬ x < hk k := not_lt.mpr (hk_le k)
    simp [hnot]

lemma isInvariantMeasure_of_step.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
    {μ : Measure Ω} {ℒ Q : FitnessLaw} {ν : Ω → FitnessLaw}
    (hν_meas : Measurable ν)
    (Ω' : Type u_2) [mΩ' : MeasurableSpace Ω'] (μ' : Measure Ω') (hμ' : IsProbabilityMeasure μ')
    {β' : Ω' → Fitness} {ν' : Ω' → FitnessLaw}
    (hβ'_meas : Measurable β') (hν'_meas : Measurable ν')
    (hβ'_law : μ'.map β' = (ℒ : Measure Fitness))
    (hν'_law : μ'.map ν' = μ.map ν)
    (hindep : IndepFun β' ν' μ')
    (hid : IdentDistrib ν' (fun ω' ↦ kingmanStep (β' ω') Q (ν' ω')) μ' μ') :
    IsInvariantMeasure.{u_1, u_2} μ ℒ Q ν := by
  refine ⟨hν_meas, ?_⟩
  exact ⟨Ω', mΩ', μ', hμ', β', ν', hβ'_meas, hν'_meas, hβ'_law, hν'_law, hindep, hid⟩

private lemma map_shift_eval_zero (P : Measure (ℕ → FitnessLaw)) :
    (P.map (TauCeti.Probability.shift FitnessLaw)).map (fun y : ℕ → FitnessLaw ↦ y 0) =
      P.map (fun y : ℕ → FitnessLaw ↦ y 1) := by
  rw [Measure.map_map (measurable_pi_apply 0) TauCeti.Probability.measurable_shift]
  rfl

private lemma indepFun_head_tail_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness)) (m : ℕ) :
    IndepFun (β m) (fun ω (k : ℕ) ↦ β (m + 1 + k) ω) μ := by
  let P_inf := Measure.infinitePi fun _ : ℕ ↦ (ℒ : Measure Fitness)
  let sh : Ω → ℕ → Fitness := fun ω k ↦ β (m + k) ω
  have hsh_meas : Measurable sh := Measurable.of_eval fun k ↦ hβ_meas (m + k)
  have hmap_inf : μ.map sh = P_inf := by
    rw [(hβ_indep.precomp (g := fun k : ℕ ↦ m + k) fun _ _ hk ↦ Nat.add_left_cancel hk
      ).map_fun_eq_infinitePi_map fun k ↦ hβ_meas (m + k)]
    congr 1; funext k; exact hβ_law (m + k)
  have hind_pi := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ (ℒ : Measure Fitness)) (by simp : Disjoint ({0} : Set ℕ) (Set.Ioi 0))).comp
    (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ({0} : Set ℕ)))
    (Measurable.of_eval fun k ↦
      measurable_pi_apply (⟨k + 1, Set.mem_Ioi.mpr (Nat.succ_pos k)⟩ : (Set.Ioi 0 : Set ℕ)))
  have h1 : β m = (fun y : ℕ → Fitness ↦ y 0) ∘ sh := by ext ω; simp [sh]
  have h2 : (fun ω (k : ℕ) ↦ β (m + 1 + k) ω) = (fun y : ℕ → Fitness ↦ fun k ↦ y (k + 1)) ∘ sh := by
    funext ω k; exact congrArg (fun idx ↦ β idx ω) (by omega)
  rw [h1, h2, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    ← Measure.map_apply hsh_meas ((measurable_pi_apply 0 hs).inter
      ((Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)) ht)),
    ← Measure.map_apply hsh_meas (measurable_pi_apply 0 hs),
    ← Measure.map_apply hsh_meas ((Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)) ht),
    hmap_inf]
  exact hind_pi.measure_inter_preimage_eq_mul s t hs ht

private lemma indepFun_one_randomQuenchedLimit_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) (h : Fitness) :
    IndepFun (β 1) (randomQuenchedLimit β Q h 1) μ := by
  have heq : randomQuenchedLimit β Q h 1 =
      quenchedLimitFromOne Q h ∘ fun ω (k : ℕ) ↦ β (1 + 1 + k) ω := by
    ext ω : 1
    rw [randomQuenchedLimit_eq_slidingBlockFactor, ProbabilityTheory.slidingBlockFactor_apply]
    dsimp only [Function.comp_def]; congr 1; funext k
    rw [TauCeti.Probability.processShift_apply]; congr 1; omega
  rw [heq]
  exact (indepFun_head_tail_of_iIndepFun hβ_meas hβ_indep hβ_law 1).comp
    measurable_id (measurable_quenchedLimitFromOne Q h)

lemma randomQuenchedLimit_isInvariantMeasure.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    IsInvariantMeasure.{u_1, u_1} μ ℒ Q (randomQuenchedLimit β Q h 0) := by
  have hI0_meas : Measurable (randomQuenchedLimit β Q h 0) :=
    measurable_randomQuenchedLimit hβ_meas Q h 0
  have hI1_meas : Measurable (randomQuenchedLimit β Q h 1) :=
    measurable_randomQuenchedLimit hβ_meas Q h 1
  have hstat := randomQuenchedLimit_isStationaryProcess hβ_meas hβ_indep hβ_law Q h
  have hmap10 : μ.map (randomQuenchedLimit β Q h 1) = μ.map (randomQuenchedLimit β Q h 0) := by
    have hpath_meas : Measurable (fun ω (n : ℕ) ↦ randomQuenchedLimit β Q h n ω) :=
      Measurable.of_eval fun n ↦ measurable_randomQuenchedLimit hβ_meas Q h n
    have h0 := congrArg
      (fun ρ : Measure (ℕ → FitnessLaw) ↦ ρ.map (fun y : ℕ → FitnessLaw ↦ y 0)) hstat.2.map_eq
    unfold TauCeti.Probability.pathLaw at h0
    rw [map_shift_eval_zero, Measure.map_map (measurable_pi_apply 1) hpath_meas,
      Measure.map_map (measurable_pi_apply 0) hpath_meas] at h0
    exact h0
  have hind_1_tail := indepFun_one_randomQuenchedLimit_one hβ_meas hβ_indep hβ_law Q h
  have hid10 : IdentDistrib (randomQuenchedLimit β Q h 1) (randomQuenchedLimit β Q h 0) μ μ :=
    ⟨hI1_meas.aemeasurable, hI0_meas.aemeasurable, hmap10⟩
  have hae_step :
      randomQuenchedLimit β Q h 0 =ᵐ[μ]
        fun ω ↦ kingmanStep (β 1 ω) Q (randomQuenchedLimit β Q h 1 ω) :=
    Eventually.of_forall fun ω ↦ randomQuenchedLimit_step β Q hQ0 hQh hβ_lt le_rfl ω
  have hid_step := hid10.trans (IdentDistrib.of_ae_eq hI0_meas.aemeasurable hae_step)
  exact isInvariantMeasure_of_step hI0_meas Ω μ ‹IsProbabilityMeasure μ›
    (hβ_meas 1) hI1_meas (hβ_law 1) hmap10 hind_1_tail hid_step

private lemma continuousAt_kingmanStep_of_meanFitness_pos {b : Fitness} {Q u : FitnessLaw}
    (hu : 0 < meanFitness u) :
    ContinuousAt (fun p : Fitness × FitnessLaw ↦ kingmanStep p.1 Q p.2) (b, u) := by
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro ψ
  let xψ : C(Fitness, ℝ) := ⟨fun x ↦ (x : ℝ) * ψ x, continuous_coe_fitness.mul ψ.continuous⟩
  have hψ_int : ∀ ν : FitnessLaw, Integrable ψ (ν : Measure Fitness) := fun ν ↦
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hformula : ∀ (p : Fitness × FitnessLaw), 0 < meanFitness p.2 →
      ∫ x, ψ x ∂(kingmanStep p.1 Q p.2 : Measure Fitness) =
        (1 - (p.1 : ℝ)) * ((∫ x, xψ x ∂(p.2 : Measure Fitness)) / meanFitness p.2) +
          (p.1 : ℝ) * ∫ x, ψ x ∂(Q : Measure Fitness) := fun p hp ↦ by
    rw [coe_kingmanStep, integral_add_measure
        ((hψ_int _).smul_measure ENNReal.ofReal_ne_top)
        ((hψ_int _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_sizeBiased hp,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg _),
      ENNReal.toReal_ofReal (unitInterval.nonneg _)]
    dsimp only [xψ, ContinuousMap.coe_mk, smul_eq_mul]
    simp_rw [mul_comm _ (ψ _)]
    ring
  have hop : {p : Fitness × FitnessLaw | 0 < meanFitness p.2} ∈ 𝓝 (b, u) :=
    (isOpen_lt continuous_const (continuous_meanFitness.comp continuous_snd)).mem_nhds hu
  have hlim : Tendsto (fun p : Fitness × FitnessLaw ↦
      (1 - (p.1 : ℝ)) * ((∫ x, xψ x ∂(p.2 : Measure Fitness)) / meanFitness p.2) +
        (p.1 : ℝ) * ∫ x, ψ x ∂(Q : Measure Fitness))
      (𝓝 (b, u))
      (𝓝 ((1 - (b : ℝ)) * ((∫ x, xψ x ∂(u : Measure Fitness)) / meanFitness u) +
        (b : ℝ) * ∫ x, ψ x ∂(Q : Measure Fitness))) :=
    ((tendsto_const_nhds.sub (continuous_coe_fitness.comp continuous_fst).continuousAt.tendsto).mul
      (((ProbabilityMeasure.continuous_integral_continuousMap xψ).comp
        continuous_snd).continuousAt.tendsto.div
        (continuous_meanFitness.comp continuous_snd).continuousAt.tendsto
        (show (meanFitness ∘ Prod.snd) (b, u) ≠ 0 from hu.ne'))).add
      ((continuous_coe_fitness.comp continuous_fst).continuousAt.tendsto.mul tendsto_const_nhds)
  rw [hformula (b, u) hu]
  exact hlim.congr' (Filter.eventuallyEq_of_mem hop fun p hp ↦ (hformula p hp).symm)

lemma tendsto_meanFitness_randomQuenchedLimit_upperTruncate_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0) {h : Fitness} (hQh : supSupport Q ≤ h)
    (hmass_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω)
    {hk : ℕ → Fitness} (hk0 : ∀ k, 0 < hk k) (hk_lt : ∀ k, hk k < h)
    (hk_mono : Monotone hk)
    (hk_tend : Tendsto (fun k ↦ (hk k : ℝ)) atTop (𝓝 (h : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun k ↦ meanFitness (randomQuenchedLimit β (upperTruncate Q (hk k)) (hk k) 0 ω))
      atTop (𝓝 (meanFitness (randomQuenchedLimit β Q h 0 ω))) := by
  let Qk : ℕ → FitnessLaw := fun k ↦ upperTruncate Q (hk k)
  let mk : ℕ → Ω → ℝ := fun k ω ↦ meanFitness (randomQuenchedLimit β (Qk k) (hk k) 0 ω)
  let m : Ω → ℝ := fun ω ↦ meanFitness (randomQuenchedLimit β Q h 0 ω)
  have hmk_meas : ∀ k, Measurable (mk k) := fun k ↦
    measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas (Qk k) (hk k) 0)
  have hm_meas : Measurable m :=
    measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 0)
  have hmk_le_m : ∀ k ω, mk k ω ≤ m ω := fun k ω ↦ by
    have hcomp := quenchedLimit_compLtOrder_upperTruncate (fun n ↦ β n ω) Q hQ0 hQh
      (hk0 k) (hk_lt k).le (fun n ↦ hβ_lt _ ω) 0
    exact (hcomp.stochOrder (randomQuenchedLimit_supSupport_le β (Qk k)
      (supSupport_upperTruncate_le Q (hk k)) 0 ω)).meanFitness_le
  have hmk_mono : ∀ ω, Monotone (fun k ↦ mk k ω) := fun ω k₁ k₂ hk12 ↦ by
    have hQ_eq : upperTruncate (Qk k₂) (hk k₁) = Qk k₁ :=
      upperTruncate_upperTruncate (hk_mono hk12)
    have hcomp := quenchedLimit_compLtOrder_upperTruncate (fun n ↦ β n ω) (Qk k₂)
      (upperTruncate_ne_diracZero hQ0 (hk0 k₂)) (supSupport_upperTruncate_le Q (hk k₂))
      (hk0 k₁) (hk_mono hk12) (fun n ↦ hβ_lt _ ω) 0
    rw [hQ_eq] at hcomp
    exact (hcomp.stochOrder (randomQuenchedLimit_supSupport_le β (Qk k₁)
      (supSupport_upperTruncate_le Q (hk k₁)) 0 ω)).meanFitness_le
  let minf : Ω → ℝ := fun ω ↦ ⨆ k : ℕ, mk k ω
  have hminf_meas : Measurable minf := Measurable.iSup hmk_meas
  have hmk_tend_minf : ∀ ω, Tendsto (fun k ↦ mk k ω) atTop (𝓝 (minf ω)) := fun ω ↦
    tendsto_atTop_ciSup (hmk_mono ω) ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩
  have hminf_le_m : ∀ ω, minf ω ≤ m ω := fun ω ↦ ciSup_le fun k ↦ hmk_le_m k ω
  have hmk_int_tend : Tendsto (fun k ↦ ∫ ω, mk k ω ∂μ) atTop (𝓝 (∫ ω, minf ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
      (fun k ↦ (hmk_meas k).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _)
      (Eventually.of_forall hmk_tend_minf)
  suffices h_eq : minf =ᵐ[μ] m by
    filter_upwards [h_eq] with ω hω
    change Tendsto (fun k ↦ mk k ω) atTop (𝓝 (m ω))
    rw [← hω]; exact hmk_tend_minf ω
  rcases lt_or_eq_of_le hQh with hQh_lt | hQh_eq
  · by_cases hℒ0 : ℒ = diracLaw 0
    · have hae_b0 : ∀ᵐ ω ∂μ, ∀ n, β n ω = 0 := by
        rw [ae_all_iff]; intro n
        have hmap0 : μ.map (β n) = (diracLaw 0 : Measure Fitness) := by rw [hβ_law n, hℒ0]
        rw [ae_iff]
        have heq : {ω | ¬ β n ω = 0} = (β n) ⁻¹' {0}ᶜ := rfl
        rw [heq, ← Measure.map_apply (hβ_meas n) (measurableSet_singleton 0).compl, hmap0,
          coe_diracLaw, Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
        simp
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hk_tend)
        ((h : ℝ) - (supSupport Q : ℝ)) (sub_pos.mpr (Subtype.coe_lt_coe.mpr hQh_lt)))
      filter_upwards [hae_b0] with ω hb0
      have hk_dirac : ∀ k ≥ K₁, mk k ω = (hk k : ℝ) := fun k hkK ↦ by
        have hd := hK₁ k hkK; rw [Real.dist_eq, abs_lt] at hd
        have hSQ_le : supSupport Q ≤ hk k := Subtype.coe_le_coe.mp (by linarith [hd.1])
        have hQk_eq : Qk k = Q := upperTruncate_eq_self_of_supSupport_le hSQ_le
        dsimp only [mk]; rw [hQk_eq, randomQuenchedLimit_def]
        have hlim_d : quenchedLimit (fun m ↦ β m ω) Q (hk k) 0 = diracLaw (hk k) := by
          apply ProbabilityMeasure.toMeasure_injective
          have ht := quenchedLimit_tendsto_tv (fun m ↦ β m ω) Q (hk k) hQ0 hSQ_le
            (fun m ↦ hβ_lt _ ω) 0
          have hconst : ∀ n, backwardSeq (fun m ↦ β m ω) Q (diracLaw (hk k)) n 0 =
              diracLaw (hk k) := fun n ↦ by
            have hgen : ∀ l ≤ n, backwardSeq (fun m ↦ β m ω) Q (diracLaw (hk k)) n (n - l) =
                diracLaw (hk k) := fun l hl ↦ by
              induction l with
              | zero => simp [backwardSeq_self]
              | succ r ihr =>
                have hlt : n - (r + 1) < n := by omega
                rw [backwardSeq_of_lt _ _ _ hlt, hb0 _, kingmanStep_zero]
                have hidx : n - (r + 1) + 1 = n - r := by omega
                rw [hidx, ihr (by omega), sizeBiased_diracLaw]
            simpa only [Nat.sub_self] using hgen n le_rfl
          simp_rw [hconst] at ht
          have htv0 : tvDist (diracLaw (hk k) : Measure Fitness)
              (quenchedLimit (fun m ↦ β m ω) Q (hk k) 0 : Measure Fitness) = 0 :=
            (tendsto_nhds_unique ht tendsto_const_nhds).symm
          exact (tvDist_eq_zero_iff.mp htv0).symm
        rw [hlim_d, meanFitness_diracLaw]
      have hm_dirac : m ω = (h : ℝ) := by
        dsimp only [m]; rw [randomQuenchedLimit_def]
        have hlim_d : quenchedLimit (fun m ↦ β m ω) Q h 0 = diracLaw h := by
          apply ProbabilityMeasure.toMeasure_injective
          have ht := quenchedLimit_tendsto_tv (fun m ↦ β m ω) Q h hQ0 hQh
            (fun m ↦ hβ_lt _ ω) 0
          have hconst : ∀ n,
              backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0 = diracLaw h := fun n ↦ by
            have hgen : ∀ l ≤ n, backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n (n - l) =
                diracLaw h := fun l hl ↦ by
              induction l with
              | zero => simp [backwardSeq_self]
              | succ r ihr =>
                have hlt : n - (r + 1) < n := by omega
                rw [backwardSeq_of_lt _ _ _ hlt, hb0 _, kingmanStep_zero]
                have hidx : n - (r + 1) + 1 = n - r := by omega
                rw [hidx, ihr (by omega), sizeBiased_diracLaw]
            simpa only [Nat.sub_self] using hgen n le_rfl
          simp_rw [hconst] at ht
          have htv0 : tvDist (diracLaw h : Measure Fitness)
              (quenchedLimit (fun m ↦ β m ω) Q h 0 : Measure Fitness) = 0 :=
            (tendsto_nhds_unique ht tendsto_const_nhds).symm
          exact (tvDist_eq_zero_iff.mp htv0).symm
        rw [hlim_d, meanFitness_diracLaw]
      have ht1 : Tendsto (fun k ↦ mk k ω) atTop (𝓝 (h : ℝ)) :=
        hk_tend.congr' (eventually_ge_atTop K₁ |>.mono fun k hkK ↦ (hk_dirac k hkK).symm)
      rw [hm_dirac]
      exact tendsto_nhds_unique (hmk_tend_minf ω) ht1
    · have hh_ne : h ≠ 0 := ne_zero_of_supSupport_le_here hQ0 hQh
      have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
        (Subtype.coe_ne_coe.mpr hh_ne).symm
      have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
      have hQ_atom_h : (Q : Measure Fitness) {h} = 0 :=
        measure_mono_null (fun x hx ↦
          Set.mem_Ioi.mpr (lt_of_lt_of_eq hQh_lt (Set.mem_singleton_iff.mp hx).symm))
          (supSupport_le_iff.mp le_rfl)
      have hcond_h : HasCondensation μ Q h (randomQuenchedLimit β Q h 0) := by
        refine ⟨hQ_atom_h, ?_⟩
        filter_upwards [hmass_pos] with ω hpos
        rw [randomQuenchedMass_eq_singleton β Q hQ0 hQh hβ_lt hQ_atom_h 0 ω, Measure.real,
          ENNReal.toReal_pos_iff] at hpos
        exact hpos.1
      have hlog_eq_zero : ∀ {a : Fitness}, supSupport Q ≤ a → (Q : Measure Fitness) {a} = 0 →
          (∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q a 0 ω : Measure Fitness) {a}) →
          Integrable (fun ω ↦ Real.log ((a : ℝ) * (1 - (β 1 ω : ℝ)) /
            meanFitness (randomQuenchedLimit β Q a 0 ω))) μ ∧
          ∫ ω, Real.log ((a : ℝ) * (1 - (β 1 ω : ℝ)) /
            meanFitness (randomQuenchedLimit β Q a 0 ω)) ∂μ = 0 := by
        intro a hQa hQ_atom_a hcond_a
        have ha_ne : a ≠ 0 := ne_zero_of_supSupport_le_here hQ0 hQa
        have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne (unitInterval.nonneg a)
          (Subtype.coe_ne_coe.mpr ha_ne).symm
        let Ca := Real.log ((a : ℝ) / meanFitness Q)
        let fa := fun ω ↦ Real.log ((a : ℝ) * (1 - (β 1 ω : ℝ)) /
          meanFitness (randomQuenchedLimit β Q a 0 ω))
        have hfa_meas : Measurable fa := Real.measurable_log.comp
          ((measurable_const.mul
            (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
            (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q a 0)))
        have hfa_le : ∀ ω, fa ω ≤ Ca := fun ω ↦ by
          apply Real.log_le_log
          · exact div_pos (mul_pos ha_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
              (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQa hβ_lt 0 ω)
          · exact div_le_div₀ ha_pos.le
              (mul_le_of_le_one_right ha_pos.le (by linarith [unitInterval.nonneg (β 1 ω)]))
              hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQa hβ_lt 0 ω)
        have hube := expectation_scaledLog_eq_zero_of_condensation hβ_meas hβ_indep hβ_law hβ_lt
          Q hQ0 hQa hQ_atom_a hcond_a
        have hint := integrable_of_bot_lt_upperBoundedExpectation hfa_meas hfa_le
          (by rw [hube]; exact WithBot.bot_lt_coe 0)
        have heq := upperBoundedExpectation_eq_integral hfa_le hint
        rw [hube] at heq
        exact ⟨hint, EReal.coe_eq_zero.mp heq.symm⟩
      obtain ⟨hint_h, hzero_h⟩ := hlog_eq_zero hQh hQ_atom_h hcond_h.2
      let SQ := supSupport Q
      have hcrit_h := mt (not_hasCondensation_iff_of_gt_supSupport hβ_meas hβ_indep hβ_law hβ_lt
        Q hQ0 hQh_lt).mpr (not_not.mpr hcond_h)
      rw [not_le] at hcrit_h
      let C_h := Real.log ((h : ℝ) / meanFitness Q)
      let f_SQ : Fitness → Ω → ℝ := fun a ω ↦
        Real.log ((a : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (randomQuenchedLimit β Q SQ 0 ω))
      have hf_SQ_meas : ∀ a, Measurable (f_SQ a) := fun a ↦ Real.measurable_log.comp
        ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
          (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q SQ 0)))
      have hf_SQ_le : ∀ a, a ≤ h → ∀ ω, f_SQ a ω ≤ C_h := fun a hah ω ↦ by
        by_cases ha0 : a = 0
        · subst ha0
          have h0_coe : ((0 : Fitness) : ℝ) = 0 := rfl
          simp only [f_SQ, C_h, h0_coe, zero_mul, zero_div, Real.log_zero]
          have hmQ_le : meanFitness Q ≤ (h : ℝ) := by
            rw [meanFitness_def]
            refine (integral_mono_ae (integrable_coe_fitness Q)
              (integrable_const (supSupport Q : ℝ)) ?_).trans ?_
            · filter_upwards [ae_le_supSupport Q] with x hx
              exact Subtype.coe_le_coe.mpr hx
            · rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
              exact Subtype.coe_le_coe.mpr hQh
          exact Real.log_nonneg ((one_le_div hmQ_pos).mpr hmQ_le)
        · have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne (unitInterval.nonneg a)
            (Subtype.coe_ne_coe.mpr ha0).symm
          have hle1 : (a : ℝ) * (1 - (β 1 ω : ℝ)) /
              meanFitness (randomQuenchedLimit β Q SQ 0 ω) ≤ (h : ℝ) / meanFitness Q :=
            div_le_div₀ hh_pos.le
              ((mul_le_of_le_one_right (unitInterval.nonneg a)
                (by linarith [unitInterval.nonneg (β 1 ω)])).trans (Subtype.coe_le_coe.mpr hah))
              hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 0 ω)
          exact Real.log_le_log (div_pos
            (mul_pos ha_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
            (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt 0 ω)) hle1
      have hint_fSQh : Integrable (f_SQ h) μ :=
        integrable_of_bot_lt_upperBoundedExpectation (hf_SQ_meas h) (hf_SQ_le h le_rfl)
          (lt_trans (by simp) hcrit_h)
      have hpos_int_fSQh : 0 < ∫ ω, f_SQ h ω ∂μ := by
        have heq := upperBoundedExpectation_eq_integral (hf_SQ_le h le_rfl) hint_fSQh
        rw [heq] at hcrit_h
        exact EReal.coe_pos.mp hcrit_h
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hk_tend)
        ((h : ℝ) - (SQ : ℝ)) (sub_pos.mpr (Subtype.coe_lt_coe.mpr hQh_lt)))
      have hlog_ratio_tend : Tendsto (fun k ↦ Real.log ((hk k : ℝ) / (h : ℝ))) atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp
          (by simpa [div_self hh_pos.ne'] using hk_tend.div_const (h : ℝ))
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlog_ratio_tend)
        ((∫ ω, f_SQ h ω ∂μ) / 2) (by positivity))
      have hlog_int_k : ∀ k ≥ max K₁ K₂,
          Integrable (fun ω ↦ Real.log (((hk k : ℝ) * (1 - (β 1 ω : ℝ))) /
            meanFitness (randomQuenchedLimit β Q (hk k) 0 ω))) μ ∧
          ∫ ω, Real.log (((hk k : ℝ) * (1 - (β 1 ω : ℝ))) /
            meanFitness (randomQuenchedLimit β Q (hk k) 0 ω)) ∂μ = 0 := fun k hkK ↦ by
        have hkK₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hkK
        have hkK₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans hkK
        have hd1 := hK₁ k hkK₁; rw [Real.dist_eq, abs_lt] at hd1
        have hSQ_lt_k : SQ < hk k := Subtype.coe_lt_coe.mp (by linarith [hd1.1])
        have hQ_atom_k : (Q : Measure Fitness) {hk k} = 0 :=
          measure_mono_null (fun x hx ↦
            Set.mem_Ioi.mpr (lt_of_lt_of_eq hSQ_lt_k (Set.mem_singleton_iff.mp hx).symm))
            (supSupport_le_iff.mp le_rfl)
        have hd2 := hK₂ k hkK₂; rw [Real.dist_eq, sub_zero, abs_lt] at hd2
        have hfSQk_eq : f_SQ (hk k) = fun ω ↦ f_SQ h ω + Real.log ((hk k : ℝ) / (h : ℝ)) := by
          ext ω; dsimp only [f_SQ]
          have hpos_k : 0 < (hk k : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
            (Subtype.coe_ne_coe.mpr (hk0 k).ne').symm
          have harg : (hk k : ℝ) * (1 - (β 1 ω : ℝ)) /
              meanFitness (randomQuenchedLimit β Q SQ 0 ω) =
              ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
                meanFitness (randomQuenchedLimit β Q SQ 0 ω)) * ((hk k : ℝ) / (h : ℝ)) := by
            field_simp [hh_pos.ne']
          rw [harg]
          exact Real.log_mul (div_pos (mul_pos hh_pos
              (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
              (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt 0 ω)).ne'
            (div_pos hpos_k hh_pos).ne'
        have hint_k : Integrable (f_SQ (hk k)) μ := by
          rw [hfSQk_eq]; exact hint_fSQh.add (integrable_const _)
        have hpos_k_int : 0 < ∫ ω, f_SQ (hk k) ω ∂μ := by
          rw [hfSQk_eq, integral_add hint_fSQh (integrable_const _), integral_const,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          linarith [hd2.1]
        have hfSQ_le_k : ∀ ω, f_SQ (hk k) ω ≤ Real.log ((hk k : ℝ) / meanFitness Q) := fun ω ↦ by
          have hpos_k : 0 < (hk k : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
            (Subtype.coe_ne_coe.mpr (hk0 k).ne').symm
          exact Real.log_le_log
            (div_pos (mul_pos hpos_k (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
              (meanFitness_randomQuenchedLimit_pos β Q hQ0 le_rfl hβ_lt 0 ω))
            (div_le_div₀ hpos_k.le
              (mul_le_of_le_one_right hpos_k.le (by linarith [unitInterval.nonneg (β 1 ω)]))
              hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 le_rfl hβ_lt 0 ω))
        have hube_k : (0 : EReal) < upperBoundedExpectation μ
            (Real.log ((hk k : ℝ) / meanFitness Q)) (f_SQ (hk k)) := by
          rw [upperBoundedExpectation_eq_integral hfSQ_le_k hint_k]
          exact EReal.coe_pos.mpr hpos_k_int
        have hcond_k : HasCondensation μ Q (hk k) (randomQuenchedLimit β Q (hk k) 0) := by
          by_contra hnoc
          exact not_lt_of_ge
            ((not_hasCondensation_iff_of_gt_supSupport hβ_meas hβ_indep hβ_law hβ_lt
              Q hQ0 hSQ_lt_k).mp hnoc) hube_k
        exact hlog_eq_zero hSQ_lt_k.le hQ_atom_k hcond_k.2
      have hlog_m_int : ∀ (a : Fitness), supSupport Q ≤ a →
          Integrable (fun ω ↦ Real.log (meanFitness (randomQuenchedLimit β Q a 0 ω))) μ :=
        fun a hQa ↦ Integrable.mono' (integrable_const |Real.log (meanFitness Q)|)
          (Real.measurable_log.comp (measurable_meanFitness.comp
            (measurable_randomQuenchedLimit hβ_meas Q a 0))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hge := meanFitness_randomQuenchedLimit_ge β Q hQ0 hQa hβ_lt 0 ω
            have hle1 := meanFitness_le_one (randomQuenchedLimit β Q a 0 ω)
            have h1 := Real.log_le_log hmQ_pos hge
            have h2 := Real.log_le_log (hmQ_pos.trans_le hge) hle1
            rw [Real.log_one] at h2
            exact ⟨by linarith [neg_abs_le (Real.log (meanFitness Q))],
              h2.trans (abs_nonneg _)⟩)
      have hdiff_int_eq : ∀ k ≥ max K₁ K₂,
          ∫ ω, (Real.log (m ω) - Real.log (mk k ω)) ∂μ =
            Real.log (h : ℝ) - Real.log (hk k : ℝ) := fun k hkK ↦ by
        have hkK₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hkK
        have hd1 := hK₁ k hkK₁; rw [Real.dist_eq, abs_lt] at hd1
        have hSQ_le : SQ ≤ hk k := Subtype.coe_le_coe.mp (by linarith [hd1.1])
        have hQk_eq : Qk k = Q := upperTruncate_eq_self_of_supSupport_le hSQ_le
        obtain ⟨hint_k, hzero_k⟩ := hlog_int_k k hkK
        have hdiff_id : (fun ω ↦ Real.log (m ω) - Real.log (mk k ω)) =
            fun ω ↦ (Real.log (((hk k : ℝ) * (1 - (β 1 ω : ℝ))) /
              meanFitness (randomQuenchedLimit β Q (hk k) 0 ω)) -
              Real.log (((h : ℝ) * (1 - (β 1 ω : ℝ))) /
              meanFitness (randomQuenchedLimit β Q h 0 ω))) +
              (Real.log (h : ℝ) - Real.log (hk k : ℝ)) := by
          ext ω; dsimp only [m, mk]; rw [hQk_eq]
          have hpos_k : 0 < (hk k : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
            (Subtype.coe_ne_coe.mpr (hk0 k).ne').symm
          have h1m_pos : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
          have hm_pos := meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 0 ω
          have hmk_pos := meanFitness_randomQuenchedLimit_pos β Q hQ0 hSQ_le hβ_lt 0 ω
          rw [Real.log_div (mul_pos hpos_k h1m_pos).ne' hmk_pos.ne',
            Real.log_mul hpos_k.ne' h1m_pos.ne',
            Real.log_div (mul_pos hh_pos h1m_pos).ne' hm_pos.ne',
            Real.log_mul hh_pos.ne' h1m_pos.ne']
          ring
        rw [hdiff_id, integral_add
          (f := fun ω ↦ Real.log (((hk k : ℝ) * (1 - (β 1 ω : ℝ))) /
            meanFitness (randomQuenchedLimit β Q (hk k) 0 ω)) -
            Real.log (((h : ℝ) * (1 - (β 1 ω : ℝ))) /
            meanFitness (randomQuenchedLimit β Q h 0 ω)))
          (g := fun _ ↦ Real.log (h : ℝ) - Real.log (hk k : ℝ))
          (hint_k.sub hint_h) (integrable_const _),
          integral_sub hint_k hint_h, hzero_k, hzero_h, sub_zero, zero_add,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hmQk0_pos : 0 < meanFitness (Qk 0) :=
        (meanFitness_pos_iff (Qk 0)).mpr (upperTruncate_ne_diracZero hQ0 (hk0 0))
      have hlog_minf_int : Integrable (fun ω ↦ Real.log (minf ω)) μ :=
        Integrable.mono' (integrable_const |Real.log (meanFitness (Qk 0))|)
          (Real.measurable_log.comp hminf_meas).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hge : meanFitness (Qk 0) ≤ minf ω :=
              (meanFitness_randomQuenchedLimit_ge β (Qk 0)
                (upperTruncate_ne_diracZero hQ0 (hk0 0))
                (supSupport_upperTruncate_le Q (hk 0)) hβ_lt 0 ω).trans
                (le_ciSup (f := fun k ↦ mk k ω)
                  ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩ 0)
            have hle1 : minf ω ≤ 1 := (hminf_le_m ω).trans (meanFitness_le_one _)
            have h1 := Real.log_le_log hmQk0_pos hge
            have h2 := Real.log_le_log (hmQk0_pos.trans_le hge) hle1
            rw [Real.log_one] at h2
            exact ⟨by linarith [neg_abs_le (Real.log (meanFitness (Qk 0)))],
              h2.trans (abs_nonneg _)⟩)
      have hlim_zero : ∫ ω, (Real.log (m ω) - Real.log (minf ω)) ∂μ = 0 := by
        have ht_lhs : Tendsto (fun k ↦ ∫ ω, (Real.log (m ω) - Real.log (mk k ω)) ∂μ) atTop
            (𝓝 (∫ ω, (Real.log (m ω) - Real.log (minf ω)) ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence
            (bound := fun _ ↦ 2 * |Real.log (meanFitness (Qk 0))|)
            (fun k ↦ ((Real.measurable_log.comp hm_meas).sub
              (Real.measurable_log.comp (hmk_meas k))).aestronglyMeasurable)
            (integrable_const _)
            (fun k ↦ Eventually.of_forall fun ω ↦ by
              have hge_k : meanFitness (Qk 0) ≤ mk k ω :=
                (meanFitness_randomQuenchedLimit_ge β (Qk 0)
                  (upperTruncate_ne_diracZero hQ0 (hk0 0))
                  (supSupport_upperTruncate_le Q (hk 0)) hβ_lt 0 ω).trans
                  (hmk_mono ω (Nat.zero_le k))
              have hle_k : mk k ω ≤ m ω := hmk_le_m k ω
              have hle_1 : m ω ≤ 1 := meanFitness_le_one _
              have hnn : 0 ≤ Real.log (m ω) - Real.log (mk k ω) :=
                sub_nonneg.mpr (Real.log_le_log (hmQk0_pos.trans_le hge_k) hle_k)
              rw [Real.norm_of_nonneg hnn]
              have h1 := Real.log_le_log hmQk0_pos hge_k
              have h2 := Real.log_le_log (hmQk0_pos.trans_le (hge_k.trans hle_k)) hle_1
              rw [Real.log_one] at h2
              linarith [neg_abs_le (Real.log (meanFitness (Qk 0)))])
            (Eventually.of_forall fun ω ↦ by
              have hminf_pos : 0 < minf ω := lt_of_lt_of_le
                (meanFitness_randomQuenchedLimit_pos β (Qk 0)
                  (upperTruncate_ne_diracZero hQ0 (hk0 0))
                  (supSupport_upperTruncate_le Q (hk 0)) hβ_lt 0 ω)
                (le_ciSup (f := fun k ↦ mk k ω)
                  ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩ 0)
              exact tendsto_const_nhds.sub
                ((Real.continuousAt_log hminf_pos.ne').tendsto.comp (hmk_tend_minf ω)))
        have ht_rhs : Tendsto (fun k ↦ Real.log (h : ℝ) - Real.log (hk k : ℝ)) atTop (𝓝 0) := by
          simpa only [sub_self, Function.comp_apply] using
            (tendsto_const_nhds (x := Real.log (h : ℝ))).sub
              ((Real.continuousAt_log hh_pos.ne').tendsto.comp hk_tend)
        exact tendsto_nhds_unique ht_lhs (ht_rhs.congr'
          (eventually_ge_atTop (max K₁ K₂) |>.mono fun k hkK ↦ (hdiff_int_eq k hkK).symm))
      have hint_eq_zero : ∫ ω, Real.log (m ω) ∂μ = ∫ ω, Real.log (minf ω) ∂μ := by
        have hsub := integral_sub (hlog_m_int h hQh) hlog_minf_int
        linarith
      have hae_log_eq := (integral_eq_iff_of_ae_le hlog_minf_int (hlog_m_int h hQh)
        (Eventually.of_forall fun ω ↦ by
          have hminf_pos : 0 < minf ω := lt_of_lt_of_le
            (meanFitness_randomQuenchedLimit_pos β (Qk 0)
              (upperTruncate_ne_diracZero hQ0 (hk0 0))
              (supSupport_upperTruncate_le Q (hk 0)) hβ_lt 0 ω)
            (le_ciSup (f := fun k ↦ mk k ω)
              ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩ 0)
          exact Real.log_le_log hminf_pos (hminf_le_m ω))).mp hint_eq_zero.symm
      filter_upwards [hae_log_eq] with ω hω
      have hminf_pos : 0 < minf ω := lt_of_lt_of_le
        (meanFitness_randomQuenchedLimit_pos β (Qk 0)
          (upperTruncate_ne_diracZero hQ0 (hk0 0))
          (supSupport_upperTruncate_le Q (hk 0)) hβ_lt 0 ω)
        (le_ciSup (f := fun k ↦ mk k ω)
          ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩ 0)
      exact Real.log_injOn_pos hminf_pos (hminf_pos.trans_le (hminf_le_m ω)) hω
  · refine (integral_eq_iff_of_ae_le
      (Integrable.mono' (integrable_const 1) hminf_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_ciSup_of_le
            ⟨1, Set.forall_mem_range.mpr fun _ ↦ meanFitness_le_one _⟩ 0 (meanFitness_nonneg _))]
          exact (hminf_le_m ω).trans (meanFitness_le_one _)))
      (Integrable.mono' (integrable_const 1) hm_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (meanFitness_nonneg _)]; exact meanFitness_le_one _))
      (Eventually.of_forall hminf_le_m)).mp ?_
    let ρk : ℕ → ProbabilityMeasure FitnessLaw := fun k ↦
      (probOf μ).map (randomQuenchedLimit β (Qk k) (hk k) 0)
    obtain ⟨ρ, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq ρk
    let _ : IsProbabilityMeasure (ρ : Measure FitnessLaw) := ρ.2
    have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
    have hρ_mean : Tendsto (fun j ↦ ∫ ω, mk (φ j) ω ∂μ) atTop
        (𝓝 (∫ u, meanFitness u ∂(ρ : Measure FitnessLaw))) := by
      have h1 : Tendsto (fun j ↦ ∫ u, meanFitness u ∂(ρk (φ j) : Measure FitnessLaw)) atTop
          (𝓝 (∫ u, meanFitness u ∂(ρ : Measure FitnessLaw))) :=
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          ⟨⟨meanFitness, continuous_meanFitness⟩, 1, fun u v ↦
            (Real.dist_le_of_mem_Icc ⟨meanFitness_nonneg u, meanFitness_le_one u⟩
              ⟨meanFitness_nonneg v, meanFitness_le_one v⟩).trans_eq (by ring)⟩
          ).continuousAt.tendsto.comp hφ_tend
      have h2 : ∀ j, ∫ u, meanFitness u ∂(ρk (φ j) : Measure FitnessLaw) = ∫ ω, mk (φ j) ω ∂μ :=
        fun j ↦ by
          simp only [ρk, ProbabilityMeasure.toMeasure_map, coe_probOf]
          exact integral_map
            (measurable_randomQuenchedLimit hβ_meas (Qk (φ j)) (hk (φ j)) 0).aemeasurable
            continuous_meanFitness.aestronglyMeasurable
      simpa only [h2] using h1
    by_cases hℒ0 : ℒ = diracLaw 0
    · have hae_b0 : ∀ᵐ ω ∂μ, ∀ n, β n ω = 0 := by
        rw [ae_all_iff]; intro n
        have hmap0 : μ.map (β n) = (diracLaw 0 : Measure Fitness) := by rw [hβ_law n, hℒ0]
        rw [ae_iff]
        have heq : {ω | ¬ β n ω = 0} = (β n) ⁻¹' {0}ᶜ := rfl
        rw [heq, ← Measure.map_apply (hβ_meas n) (measurableSet_singleton 0).compl, hmap0,
          coe_diracLaw, Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
        simp
      have hae_minf : minf =ᵐ[μ] m := by
        filter_upwards [hae_b0] with ω hb0
        have hdirac_eq : ∀ {Q' : FitnessLaw} {a' : Fitness},
            Q' ≠ diracLaw 0 → supSupport Q' ≤ a' →
            meanFitness (randomQuenchedLimit β Q' a' 0 ω) = (a' : ℝ) := by
          intro Q' a' hQ'0 hQ'a
          rw [randomQuenchedLimit_def]
          have hlim_d : quenchedLimit (fun m ↦ β m ω) Q' a' 0 = diracLaw a' := by
            apply ProbabilityMeasure.toMeasure_injective
            have ht := quenchedLimit_tendsto_tv (fun m ↦ β m ω) Q' a' hQ'0 hQ'a
              (fun m ↦ hβ_lt _ ω) 0
            have hconst : ∀ n, backwardSeq (fun m ↦ β m ω) Q' (diracLaw a') n 0 =
                diracLaw a' := fun n ↦ by
              have hgen : ∀ l ≤ n, backwardSeq (fun m ↦ β m ω) Q' (diracLaw a') n (n - l) =
                  diracLaw a' := fun l hl ↦ by
                induction l with
                | zero => simp [backwardSeq_self]
                | succ r ihr =>
                  have hlt : n - (r + 1) < n := by omega
                  rw [backwardSeq_of_lt _ _ _ hlt, hb0 _, kingmanStep_zero]
                  have hidx : n - (r + 1) + 1 = n - r := by omega
                  rw [hidx, ihr (by omega), sizeBiased_diracLaw]
              simpa only [Nat.sub_self] using hgen n le_rfl
            simp_rw [hconst] at ht
            have htv0 : tvDist (diracLaw a' : Measure Fitness)
                (quenchedLimit (fun m ↦ β m ω) Q' a' 0 : Measure Fitness) = 0 :=
              (tendsto_nhds_unique ht tendsto_const_nhds).symm
            exact (tvDist_eq_zero_iff.mp htv0).symm
          rw [hlim_d, meanFitness_diracLaw]
        have hmk_eq : ∀ k, mk k ω = (hk k : ℝ) := fun k ↦
          hdirac_eq (upperTruncate_ne_diracZero hQ0 (hk0 k))
            (supSupport_upperTruncate_le Q (hk k))
        have hm_eq : m ω = (h : ℝ) := hdirac_eq hQ0 hQh
        have ht1 : Tendsto (fun k ↦ mk k ω) atTop (𝓝 (h : ℝ)) := by
          simp_rw [hmk_eq]; exact hk_tend
        rw [hm_eq]
        exact tendsto_nhds_unique (hmk_tend_minf ω) ht1
      exact integral_congr_ae hae_minf
    · have hℒ1 : (ℒ : Measure Fitness) {1} = 0 := by
        rw [← hβ_law 0, Measure.map_apply (hβ_meas 0) (measurableSet_singleton 1)]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (Eventually.of_forall (hβ_lt 0)))
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp [hω]
      have hρ_inv : IsInvariantMeasure.{0, 0} (ρ : Measure FitnessLaw) ℒ Q id := by
        refine ⟨measurable_id, Fitness × FitnessLaw, inferInstance,
        (ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw), inferInstance,
        Prod.fst, Prod.snd, measurable_fst, measurable_snd,
        Measure.map_fst_prod.trans (by simp), Measure.map_snd_prod.trans (by simp),
        (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable).mpr (by simp [Measure.map_fst_prod, Measure.map_snd_prod]),
        ?_⟩
        refine ⟨measurable_snd.aemeasurable, (measurable_kingmanStep.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable, ?_⟩
        rw [Measure.map_snd_prod]
        simp only [measure_univ, one_smul]
        let ν_rhs : ProbabilityMeasure FitnessLaw :=
          ⟨Measure.map (fun p : Fitness × FitnessLaw ↦ kingmanStep p.1 Q p.2)
            ((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw)),
            ⟨by rw [Measure.map_apply
              (f := fun p : Fitness × FitnessLaw ↦ kingmanStep p.1 Q p.2)
              (measurable_kingmanStep.comp
                (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
              MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
        suffices hpm : ρ = ν_rhs from
          congrArg (fun ν : ProbabilityMeasure FitnessLaw ↦ (ν : Measure FitnessLaw)) hpm
        refine tendsto_nhds_unique hφ_tend ?_
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        have hstep_k : ∀ j,
            ∫ u, f u ∂(((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)).map
              (fun p : Fitness × FitnessLaw ↦ kingmanStep p.1 (Qk (φ j)) p.2)) =
            ∫ u, f u ∂(ρk (φ j) : Measure FitnessLaw) := fun j ↦ by
          have hinv_j := randomQuenchedLimit_isInvariantMeasure hβ_meas hβ_indep hβ_law hβ_lt
            (Qk (φ j)) (upperTruncate_ne_diracZero hQ0 (hk0 (φ j)))
            (supSupport_upperTruncate_le Q (hk (φ j)))
          rcases hinv_j with ⟨_, Ω', mΩ', μ', hμ'_prob, β', ν', hβ'_meas, hν'_meas,
            hβ'_law, hν'_law, hindep', hid'⟩
          have hprod_eq : (ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw) =
              μ'.map (fun ω' ↦ (β' ω', ν' ω')) := by
            rw [hindep'.map_prod_eq_prod_map_map hβ'_meas.aemeasurable hν'_meas.aemeasurable,
              hβ'_law, hν'_law]
            rfl
          have hstep_map : Measurable
              (fun p : Fitness × FitnessLaw ↦ kingmanStep p.1 (Qk (φ j)) p.2) :=
            measurable_kingmanStep.comp
              (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          rw [hprod_eq, Measure.map_map hstep_map (hβ'_meas.prodMk hν'_meas),
            integral_map (hstep_map.comp (hβ'_meas.prodMk hν'_meas)).aemeasurable
              f.continuous.aestronglyMeasurable]
          simp only [Function.comp_apply]
          have hid_f := (hid'.comp f.continuous.measurable).integral_eq
          dsimp only [Function.comp_apply] at hid_f
          rw [← hid_f, ← integral_map hν'_meas.aemeasurable f.continuous.aestronglyMeasurable,
            hν'_law]
          rfl
        have hν_rhs_eq : ∫ u, f u ∂(ν_rhs : Measure FitnessLaw) =
            ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
              ∂((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw)) := by
          dsimp only [ν_rhs]
          exact integral_map (measurable_kingmanStep.comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
            f.continuous.aestronglyMeasurable
        have hgk_eq : ∀ j,
            ∫ u, f u ∂(ρk (φ j) : Measure FitnessLaw) =
            ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 (Qk (φ j)) p.2)
              ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) := fun j ↦ by
          rw [← hstep_k j]
          exact integral_map (measurable_kingmanStep.comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
            f.continuous.aestronglyMeasurable
        have hfun_eq : (fun j ↦ ∫ u, f u ∂(ρk (φ j) : Measure FitnessLaw)) =
            fun j ↦ ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 (Qk (φ j)) p.2)
              ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) := funext hgk_eq
        dsimp only [Function.comp_def]
        rw [hν_rhs_eq, hfun_eq]
        have hQk_tend : Tendsto Qk atTop (𝓝 Q) := by
          rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
          intro ψ
          have hhk_sub : Tendsto hk atTop (𝓝 h) := tendsto_subtype_rng.mpr hk_tend
          have hint_ψ : Integrable ψ (Q : Measure Fitness) :=
            ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hformula_k : ∀ k,
              ∫ x, ψ x ∂(Qk k : Measure Fitness) =
              ∫ x in Set.Iio (hk k), ψ x ∂(Q : Measure Fitness) +
                (Q : Measure Fitness).real (Set.Ici (hk k)) * ψ (hk k) := fun k ↦ by
            dsimp only [Qk]
            rw [coe_upperTruncate, integral_add_measure hint_ψ.restrict
                ((ψ.continuous.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).smul_measure (measure_ne_top _ _)),
              integral_smul_measure, smul_eq_mul,
              integral_dirac' _ (hk k) ψ.continuous.stronglyMeasurable, Measure.real_def]
          have hterm1 : Tendsto (fun k ↦ ∫ x in Set.Iio (hk k), ψ x ∂(Q : Measure Fitness))
              atTop (𝓝 (∫ x in Set.Iio h, ψ x ∂(Q : Measure Fitness))) := by
            simp_rw [← integral_indicator measurableSet_Iio]
            refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ ‖ψ‖)
              (fun _ ↦ ψ.continuous.aestronglyMeasurable.indicator measurableSet_Iio)
              (integrable_const ‖ψ‖)
              (fun k ↦ Eventually.of_forall fun x ↦ by
                rw [norm_indicator_eq_indicator_norm]
                by_cases hx : x ∈ Set.Iio (hk k)
                · rw [Set.indicator_of_mem hx]; exact ψ.norm_coe_le_norm x
                · rw [Set.indicator_of_notMem hx]; exact norm_nonneg _)
              (Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x < h
            · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hx)]
              have hev : ∀ᶠ k in atTop, x < hk k :=
                (tendsto_order.mp hhk_sub).1 x hx
              exact tendsto_const_nhds.congr' (hev.mono fun k hkx ↦
                (Set.indicator_of_mem (Set.mem_Iio.mpr hkx) ψ).symm)
            · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hx)]
              have hnot_k : ∀ k, Set.indicator (Set.Iio (hk k)) ψ x = 0 := fun k ↦
                Set.indicator_of_notMem
                  (Set.mem_Iio.not.mpr (not_lt.mpr ((hk_lt k).le.trans (not_lt.mp hx)))) _
              simp_rw [hnot_k]; exact tendsto_const_nhds
          have hterm2 : Tendsto
              (fun k ↦ (Q : Measure Fitness).real (Set.Ici (hk k)) * ψ (hk k))
              atTop (𝓝 ((Q : Measure Fitness).real (Set.Ici h) * ψ h)) := by
            have hInter : (⋂ k, Set.Ici (hk k)) = Set.Ici h := by
              ext x; simp only [Set.mem_iInter, Set.mem_Ici]
              exact ⟨fun hx ↦ Subtype.coe_le_coe.mp
                  (le_of_tendsto' hk_tend fun k ↦ Subtype.coe_le_coe.mpr (hx k)),
                fun hle k ↦ (hk_lt k).le.trans hle⟩
            have ht_enn := tendsto_measure_iInter_atTop (μ := (Q : Measure Fitness))
              (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
              (fun a b hab ↦ Set.Ici_subset_Ici.mpr (hk_mono hab))
              ⟨0, measure_ne_top _ _⟩
            rw [show (⋂ n, Set.Ici (hk n)) = Set.Ici h from hInter] at ht_enn
            have ht_real : Tendsto (fun k ↦ (Q : Measure Fitness).real (Set.Ici (hk k)))
                atTop (𝓝 ((Q : Measure Fitness).real (Set.Ici h))) :=
              (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht_enn
            exact ht_real.mul (ψ.continuous.continuousAt.tendsto.comp hhk_sub)
          have hlim_sum : ∫ x in Set.Iio h, ψ x ∂(Q : Measure Fitness) +
              (Q : Measure Fitness).real (Set.Ici h) * ψ h =
              ∫ x, ψ x ∂(Q : Measure Fitness) := by
            have hIoi0 : (Q : Measure Fitness) (Set.Ioi h) = 0 :=
              (supSupport_le_iff (a := h)).mp hQh
            have hunion_ici : Set.Ici h = {h} ∪ Set.Ioi h := by
              ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
              exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
            have hdisj_ici : Disjoint ({h} : Set Fitness) (Set.Ioi h) :=
              Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr (le_refl h))
            have hici_eq : (Q : Measure Fitness).real (Set.Ici h) * ψ h =
                ∫ x in Set.Ici h, ψ x ∂(Q : Measure Fitness) := by
              rw [hunion_ici, setIntegral_union hdisj_ici measurableSet_Ioi
                hint_ψ.restrict hint_ψ.restrict, setIntegral_measure_zero _ hIoi0, add_zero,
                MeasureTheory.integral_singleton, smul_eq_mul, Measure.real_def, Measure.real_def,
                measure_union hdisj_ici measurableSet_Ioi, hIoi0, add_zero]
            rw [hici_eq, ← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
              hint_ψ.restrict hint_ψ.restrict, Set.Iio_union_Ici, setIntegral_univ]
          simp_rw [hformula_k]
          exact hlim_sum ▸ hterm1.add hterm2
        have hdist_step : ∀ (b : Fitness) (Q₁ Q₂ u : FitnessLaw),
            levyProkhorovDist (kingmanStep b Q₁ u : Measure Fitness)
              (kingmanStep b Q₂ u : Measure Fitness) ≤
            levyProkhorovDist (Q₁ : Measure Fitness) (Q₂ : Measure Fitness) := fun b Q₁ Q₂ u ↦ by
          unfold levyProkhorovDist
          refine ENNReal.toReal_mono (levyProkhorovEDist_ne_top _ _) ?_
          refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hε_top hB ↦ ?_
          have hsub : B ⊆ Metric.thickening ε.toReal B := Metric.self_subset_thickening
            (ENNReal.toReal_pos (pos_of_gt hε).ne' hε_top.ne) B
          have hb_le : ENNReal.ofReal (b : ℝ) ≤ 1 :=
            ENNReal.ofReal_le_one.mpr (unitInterval.le_one b)
          have hstep_one : ∀ {P₁ P₂ : FitnessLaw},
              (P₁ : Measure Fitness) B ≤ (P₂ : Measure Fitness) (Metric.thickening ε.toReal B) + ε →
              (kingmanStep b P₁ u : Measure Fitness) B ≤
                (kingmanStep b P₂ u : Measure Fitness) (Metric.thickening ε.toReal B) + ε := by
            intro P₁ P₂ hP
            rw [coe_kingmanStep, coe_kingmanStep]
            simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
            calc ENNReal.ofReal (1 - (b : ℝ)) * (sizeBiased u : Measure Fitness) B +
                  ENNReal.ofReal (b : ℝ) * (P₁ : Measure Fitness) B
                ≤ ENNReal.ofReal (1 - (b : ℝ)) *
                    (sizeBiased u : Measure Fitness) (Metric.thickening ε.toReal B) +
                  ENNReal.ofReal (b : ℝ) *
                    ((P₂ : Measure Fitness) (Metric.thickening ε.toReal B) + ε) :=
                  add_le_add (mul_le_mul_right (measure_mono hsub) _) (mul_le_mul_right hP _)
              _ = (ENNReal.ofReal (1 - (b : ℝ)) *
                    (sizeBiased u : Measure Fitness) (Metric.thickening ε.toReal B) +
                  ENNReal.ofReal (b : ℝ) *
                    (P₂ : Measure Fitness) (Metric.thickening ε.toReal B)) +
                  ENNReal.ofReal (b : ℝ) * ε := by ring
              _ ≤ _ + ε := add_le_add_right (mul_le_of_le_one_left' hb_le) _
          exact ⟨hstep_one (left_measure_le_of_levyProkhorovEDist_lt hε hB),
            hstep_one (right_measure_le_of_levyProkhorovEDist_lt hε hB)⟩
        have hpart1 : Tendsto (fun j ↦
            |∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 (Qk (φ j)) p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) -
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw))|) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          let _ : CompactSpace (LevyProkhorov FitnessLaw) :=
            (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Fitness)).compactSpace
          have huc : UniformContinuous
              (f ∘ (LevyProkhorov.toMeasure : LevyProkhorov FitnessLaw → FitnessLaw)) :=
            CompactSpace.uniformContinuous_of_continuous
              (f.continuous.comp LevyProkhorov.continuous_toMeasure_probabilityMeasure)
          obtain ⟨δ, hδ_pos, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
          have hQk_lp : Tendsto (fun j ↦ LevyProkhorov.ofMeasure (Qk (φ j)))
              atTop (𝓝 (LevyProkhorov.ofMeasure Q)) :=
            LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp
              (hQk_tend.comp hφ_mono.tendsto_atTop)
          refine ((Metric.tendsto_nhds.mp hQk_lp) δ hδ_pos).mono fun j hj ↦ ?_
          have hf_step_int : ∀ (Q' : FitnessLaw),
              Integrable (fun p : Fitness × FitnessLaw ↦ f (kingmanStep p.1 Q' p.2))
                ((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) := fun Q' ↦
            Integrable.mono' (integrable_const ‖f‖)
              (f.continuous.measurable.comp (measurable_kingmanStep.comp
                (measurable_fst.prodMk
                  (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable
              (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
          have hint_sub : |∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 (Qk (φ j)) p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) -
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw))| ≤ ε / 2 := by
            rw [← integral_sub (hf_step_int (Qk (φ j))) (hf_step_int Q)]
            calc |∫ p : Fitness × FitnessLaw,
                    (f (kingmanStep p.1 (Qk (φ j)) p.2) - f (kingmanStep p.1 Q p.2))
                    ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw))|
                ≤ ∫ p : Fitness × FitnessLaw,
                    |f (kingmanStep p.1 (Qk (φ j)) p.2) - f (kingmanStep p.1 Q p.2)|
                    ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ : Fitness × FitnessLaw, (ε / 2)
                    ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) := by
                  refine integral_mono_ae
                    ((hf_step_int (Qk (φ j))).sub (hf_step_int Q)).norm
                    (integrable_const _) (Eventually.of_forall fun p ↦ ?_)
                  have hdist_le : dist (LevyProkhorov.ofMeasure (kingmanStep p.1 (Qk (φ j)) p.2))
                      (LevyProkhorov.ofMeasure (kingmanStep p.1 Q p.2)) < δ :=
                    (hdist_step p.1 (Qk (φ j)) Q p.2).trans_lt hj
                  exact (Real.dist_eq _ _ ▸ huc_δ hdist_le).le
              _ = ε / 2 := by
                  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
          linarith
        have hpart2 : Tendsto (fun j ↦
            ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
              ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw))) atTop
            (𝓝 (∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
              ∂((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw)))) := by
          have hf_int_prod : ∀ (ν : ProbabilityMeasure FitnessLaw),
              Integrable (fun p : Fitness × FitnessLaw ↦ f (kingmanStep p.1 Q p.2))
                ((ℒ : Measure Fitness).prod (ν : Measure FitnessLaw)) := fun ν ↦
            Integrable.mono' (integrable_const ‖f‖)
              (f.continuous.measurable.comp (measurable_kingmanStep.comp
                (measurable_fst.prodMk
                  (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable
              (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
          have hf_int_u : ∀ (ν : ProbabilityMeasure FitnessLaw) (b : Fitness),
              Integrable (fun u : FitnessLaw ↦ f (kingmanStep b Q u)) (ν : Measure FitnessLaw) :=
            fun ν b ↦ Integrable.mono' (integrable_const ‖f‖)
              (f.continuous.measurable.comp (measurable_kingmanStep.comp
                (measurable_const.prodMk
                  (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
              (Eventually.of_forall fun u ↦ f.norm_coe_le_norm _)
          have hfub_j : ∀ j,
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) =
              ∫ b : Fitness, ∫ u : FitnessLaw, f (kingmanStep b Q u)
                ∂(ρk (φ j) : Measure FitnessLaw) ∂(ℒ : Measure Fitness) := fun j ↦
            integral_prod _ (hf_int_prod (ρk (φ j)))
          have hfub_ρ :
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw)) =
              ∫ b : Fitness, ∫ u : FitnessLaw, f (kingmanStep b Q u)
                ∂(ρ : Measure FitnessLaw) ∂(ℒ : Measure Fitness) :=
            integral_prod _ (hf_int_prod ρ)
          rw [hfub_ρ]; simp_rw [hfub_j]
          have hmQk0_pos : 0 < meanFitness (Qk 0) :=
            (meanFitness_pos_iff _).mpr (upperTruncate_ne_diracZero hQ0 (hk0 0))
          have hmQk_ge : ∀ j, meanFitness (Qk 0) ≤ meanFitness (Qk (φ j)) := fun j ↦ by
            have h0_le : hk 0 ≤ hk (φ j) := hk_mono (Nat.zero_le _)
            have hle_a : ∀ a : Fitness,
                ∫ x, (x : ℝ) ∂(upperTruncate Q a : Measure Fitness) =
                ∫ x, (if x < a then (x : ℝ) else (a : ℝ)) ∂(Q : Measure Fitness) := fun a ↦ by
              rw [coe_upperTruncate, integral_add_measure
                  (continuous_coe_fitness.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).restrict
                  ((continuous_coe_fitness.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).smul_measure (measure_ne_top _ _)),
                integral_smul_measure, smul_eq_mul,
                integral_dirac' _ a continuous_coe_fitness.stronglyMeasurable,
                ← Measure.real_def, ← smul_eq_mul,
                ← integral_indicator measurableSet_Iio,
                ← integral_indicator_const (a : ℝ) measurableSet_Ici,
                ← integral_add
                  ((continuous_coe_fitness.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).indicator measurableSet_Iio)
                  ((integrable_const (a : ℝ)).indicator measurableSet_Ici)]
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x < a
              · simp [hx, not_le.mpr hx]
              · simp [hx, not_lt.mp hx]
            have hint_ite : ∀ a : Fitness,
                Integrable (fun x : Fitness ↦ if x < a then (x : ℝ) else (a : ℝ))
                  (Q : Measure Fitness) := fun a ↦
              Integrable.mono' (integrable_const 1)
                (continuous_coe_fitness.measurable.ite measurableSet_Iio
                  measurable_const).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by
                  split_ifs
                  · rw [Real.norm_of_nonneg x.2.1]; exact x.2.2
                  · rw [Real.norm_of_nonneg a.2.1]; exact a.2.2)
            simp only [meanFitness_def, Qk, hle_a]
            refine integral_mono_ae (hint_ite _) (hint_ite _) (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact False.elim (h2 (lt_of_lt_of_le h1 h0_le))
            · exact Subtype.coe_le_coe.mpr (not_lt.mp h1)
            · exact Subtype.coe_le_coe.mpr h0_le
          have hC₀_nonneg : 0 ≤ -Real.log (meanFitness (Qk 0)) :=
            neg_nonneg.mpr (Real.log_nonpos hmQk0_pos.le (meanFitness_le_one _))
          have hsmall_bound : ∀ δ : ℝ, 0 < δ → 3 * δ < 1 →
              (∀ j,
                (ρk (φ j) : Measure FitnessLaw).real {u : FitnessLaw | meanFitness u ≤ 2 * δ} ≤
                (-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ))) ∧
              (ρ : Measure FitnessLaw).real {u : FitnessLaw | meanFitness u ≤ 2 * δ} ≤
                (-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ)) := fun δ hδ h3δ1 ↦ by
            have hlog3δ_pos : 0 < -Real.log (3 * δ) :=
              neg_pos.mpr (Real.log_neg (by positivity) h3δ1)
            have hclosed_3δ : IsClosed {u : FitnessLaw | meanFitness u ≤ 3 * δ} :=
              isClosed_Iic.preimage continuous_meanFitness
            have hopen_3δ : IsOpen {u : FitnessLaw | meanFitness u < 3 * δ} :=
              isOpen_lt continuous_meanFitness continuous_const
            have hj_bound3 : ∀ j,
                (ρk (φ j) : Measure FitnessLaw).real {u : FitnessLaw | meanFitness u ≤ 3 * δ} ≤
                (-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ)) := fun j ↦ by
              have hinv_j := randomQuenchedLimit_isInvariantMeasure hβ_meas hβ_indep hβ_law hβ_lt
                (Qk (φ j)) (upperTruncate_ne_diracZero hQ0 (hk0 (φ j)))
                (supSupport_upperTruncate_le Q (hk (φ j)))
              have hlog_j := expectation_log_ratio_invariantMeasure_bounds_of_isInvariantMeasure
                hℒ0 hℒ1 (upperTruncate_ne_diracZero hQ0 (hk0 (φ j))) hinv_j
              have hneg_int : Integrable (fun u : FitnessLaw ↦ -Real.log (meanFitness u))
                  (ρk (φ j) : Measure FitnessLaw) := by
                have hmap_int : Integrable (fun u : FitnessLaw ↦ -Real.log (meanFitness u))
                    (μ.map (randomQuenchedLimit β (Qk (φ j)) (hk (φ j)) 0)) :=
                  (integrable_map_measure
                    (Real.measurable_log.comp measurable_meanFitness).neg.aestronglyMeasurable
                    (measurable_randomQuenchedLimit hβ_meas
                      (Qk (φ j)) (hk (φ j)) 0).aemeasurable).mpr hlog_j.1.neg
                simpa only [ρk, ProbabilityMeasure.toMeasure_map, coe_probOf] using hmap_int
              have hae_pos_j : ∀ᵐ u ∂(ρk (φ j) : Measure FitnessLaw), 0 < meanFitness u := by
                simp only [ρk, ProbabilityMeasure.toMeasure_map, coe_probOf]
                rw [ae_map_iff (measurable_randomQuenchedLimit hβ_meas
                  (Qk (φ j)) (hk (φ j)) 0).aemeasurable
                  (isOpen_lt continuous_const continuous_meanFitness).measurableSet]
                exact Eventually.of_forall fun ω ↦
                  meanFitness_randomQuenchedLimit_pos β (Qk (φ j))
                    (upperTruncate_ne_diracZero hQ0 (hk0 (φ j)))
                    (supSupport_upperTruncate_le Q (hk (φ j))) hβ_lt 0 ω
              have hmarkov : (-Real.log (3 * δ)) *
                  (ρk (φ j) : Measure FitnessLaw).real {u : FitnessLaw | meanFitness u ≤ 3 * δ} ≤
                  ∫ u : FitnessLaw, (-Real.log (meanFitness u))
                    ∂(ρk (φ j) : Measure FitnessLaw) := by
                rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const (-Real.log (3 * δ))
                  hclosed_3δ.measurableSet]
                refine integral_mono_ae
                  ((integrable_const _).indicator hclosed_3δ.measurableSet) hneg_int ?_
                filter_upwards [hae_pos_j] with u hu_pos
                by_cases hu_mem : u ∈ {u : FitnessLaw | meanFitness u ≤ 3 * δ}
                · rw [Set.indicator_of_mem hu_mem]
                  exact neg_le_neg (Real.log_le_log hu_pos hu_mem)
                · rw [Set.indicator_of_notMem hu_mem]
                  exact neg_nonneg.mpr (Real.log_nonpos hu_pos.le (meanFitness_le_one u))
              have hint_ub :
                  ∫ u : FitnessLaw, (-Real.log (meanFitness u)) ∂(ρk (φ j) : Measure FitnessLaw) ≤
                  -Real.log (meanFitness (Qk 0)) := by
                have hmap_eq :
                    ∫ u : FitnessLaw, Real.log (meanFitness u) ∂(ρk (φ j) : Measure FitnessLaw) =
                    ∫ ω, Real.log (meanFitness
                      (randomQuenchedLimit β (Qk (φ j)) (hk (φ j)) 0 ω)) ∂μ := by
                  simp only [ρk, ProbabilityMeasure.toMeasure_map, coe_probOf]
                  exact integral_map
                    (measurable_randomQuenchedLimit hβ_meas (Qk (φ j)) (hk (φ j)) 0).aemeasurable
                    (Real.measurable_log.comp measurable_meanFitness).aestronglyMeasurable
                rw [integral_neg, hmap_eq]
                have h1 := hlog_j.2.1
                have h2 : Real.log (meanFitness (Qk 0)) ≤ Real.log (meanFitness (Qk (φ j))) :=
                  Real.log_le_log hmQk0_pos (hmQk_ge j)
                linarith
              exact (le_div_iff₀' hlog3δ_pos).mpr (hmarkov.trans hint_ub)
            refine ⟨fun j ↦ (measureReal_mono fun _ hu ↦
                Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hu).trans (by linarith))).trans
                (hj_bound3 j), ?_⟩
            have hlim_o := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hφ_tend hopen_3δ
            have hlim_ub : liminf (fun j ↦
                ((ρk ∘ φ) j : Measure FitnessLaw) {u : FitnessLaw | meanFitness u < 3 * δ})
                atTop ≤ ENNReal.ofReal ((-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ))) :=
              liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
                obtain ⟨j, hj⟩ := hb.exists
                refine hj.trans ((measure_mono fun _ hu ↦
                  Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hu))).trans ?_)
                rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (hj_bound3 j)
            have hρ_enn : (ρ : Measure FitnessLaw) {u : FitnessLaw | meanFitness u ≤ 2 * δ} ≤
                ENNReal.ofReal ((-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ))) :=
              (measure_mono fun _ hu ↦ Set.mem_ofPred_eq.mpr
                (lt_of_le_of_lt (Set.mem_ofPred_eq.mp hu) (by linarith))).trans
                (hlim_o.trans hlim_ub)
            have hfinal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ_enn
            rwa [ENNReal.toReal_ofReal (div_nonneg hC₀_nonneg hlog3δ_pos.le)] at hfinal
          have hstep_sm : StronglyMeasurable
              (Function.uncurry fun (b : Fitness) (u : FitnessLaw) ↦ f (kingmanStep b Q u)) :=
            (f.continuous.measurable.comp (measurable_kingmanStep.comp
              (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).stronglyMeasurable
          refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ ‖f‖)
            (fun _ ↦ hstep_sm.integral_prod_right.aestronglyMeasurable)
            (integrable_const ‖f‖)
            (fun j ↦ Eventually.of_forall fun b ↦ by
              rw [Real.norm_eq_abs]
              calc |∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ρk (φ j) : Measure FitnessLaw)|
                  ≤ ∫ u : FitnessLaw, |f (kingmanStep b Q u)| ∂(ρk (φ j) : Measure FitnessLaw) :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : FitnessLaw, ‖f‖ ∂(ρk (φ j) : Measure FitnessLaw) :=
                    integral_mono_ae (hf_int_u (ρk (φ j)) b).norm (integrable_const _)
                      (Eventually.of_forall fun u ↦ f.norm_coe_le_norm _)
                _ = ‖f‖ := by
                    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
                      one_smul])
            (Eventually.of_forall fun b ↦ ?_)
          rw [Metric.tendsto_nhds]
          intro ε hε
          let δ : ℝ := Real.exp (-((4 * (‖f‖ + 1) * (-Real.log (meanFitness (Qk 0))) + 1) /
            (ε / 3))) / 3
          have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
          have h3δ_eq : 3 * δ = Real.exp (-((4 * (‖f‖ + 1) * (-Real.log (meanFitness (Qk 0))) + 1) /
              (ε / 3))) := by dsimp only [δ]; ring
          have h3δ1 : 3 * δ < 1 := by
            rw [h3δ_eq, Real.exp_lt_one_iff]
            have hnum : 0 < 4 * (‖f‖ + 1) * (-Real.log (meanFitness (Qk 0))) + 1 := by
              have := norm_nonneg f; nlinarith
            have hden : 0 < ε / 3 := by linarith
            linarith [div_pos hnum hden]
          have hlog3δ_eq : -Real.log (3 * δ) =
              (4 * (‖f‖ + 1) * (-Real.log (meanFitness (Qk 0))) + 1) / (ε / 3) := by
            rw [h3δ_eq, Real.log_exp, neg_neg]
          have htail_lt : (‖f‖ + 1) * ((-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ))) <
              ε / 3 := by
            rw [hlog3δ_eq, div_div_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by
              have := norm_nonneg f; nlinarith)]
            have hprod_nn : 0 ≤ (‖f‖ + 1) * (-Real.log (meanFitness (Qk 0))) :=
              mul_nonneg (by have := norm_nonneg f; linarith) hC₀_nonneg
            nlinarith [show 0 < ε / 3 by linarith]
          let χ : FitnessLaw → ℝ := fun u ↦ max 0 (min 1 ((meanFitness u - δ) / δ))
          have hχ_cont : Continuous χ :=
            continuous_const.max (continuous_const.min
              ((continuous_meanFitness.sub continuous_const).div_const δ))
          have hχ_nonneg : ∀ u, 0 ≤ χ u := fun _ ↦ le_max_left 0 _
          have hχ_le_one : ∀ u, χ u ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
          have hχ_one_of_gt : ∀ u, 2 * δ < meanFitness u → χ u = 1 := fun u hu ↦ by
            dsimp only [χ]
            have hgt1 : 1 ≤ (meanFitness u - δ) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
            rw [min_eq_left hgt1, max_eq_right zero_le_one]
          have hχf_cont : Continuous (fun u : FitnessLaw ↦ χ u * f (kingmanStep b Q u)) := by
            rw [continuous_iff_continuousAt]; intro u
            by_cases hu : 0 < meanFitness u
            · exact hχ_cont.continuousAt.mul
                (f.continuous.continuousAt.comp
                  ((continuousAt_kingmanStep_of_meanFitness_pos hu).comp
                    (continuous_const.prodMk continuous_id).continuousAt))
            · have hu_le : meanFitness u ≤ 0 := not_lt.mp hu
              have hu0 : meanFitness u = 0 := le_antisymm hu_le (meanFitness_nonneg u)
              have hop : {w : FitnessLaw | meanFitness w < δ} ∈ 𝓝 u :=
                (isOpen_lt continuous_meanFitness continuous_const).mem_nhds
                  (by rw [Set.mem_ofPred_eq, hu0]; exact hδ_pos)
              have hev : (fun w : FitnessLaw ↦ χ w * f (kingmanStep b Q w)) =ᶠ[𝓝 u] fun _ ↦ 0 :=
                Filter.eventuallyEq_of_mem hop fun w hw ↦ by
                  have hχ0 : χ w = 0 := max_eq_left (min_le_of_right_le
                    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Set.mem_ofPred_eq.mp hw).le)
                      hδ_pos.le))
                  simp [hχ0]
              exact continuousAt_const.congr hev.symm
          let χf_bcf : FitnessLaw →ᵇ ℝ :=
            ⟨⟨fun u ↦ χ u * f (kingmanStep b Q u), hχf_cont⟩, 2 * ‖f‖, fun u₁ u₂ ↦ by
              have hb1 : |χ u₁ * f (kingmanStep b Q u₁)| ≤ ‖f‖ := by
                rw [abs_mul, abs_of_nonneg (hχ_nonneg u₁)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_le_one u₁)).trans
                  (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _)
              have hb2 : |χ u₂ * f (kingmanStep b Q u₂)| ≤ ‖f‖ := by
                rw [abs_mul, abs_of_nonneg (hχ_nonneg u₂)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_le_one u₂)).trans
                  (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _)
              dsimp only [BoundedContinuousFunction.coe_mk]
              rw [Real.dist_eq]
              calc |χ u₁ * f (kingmanStep b Q u₁) - χ u₂ * f (kingmanStep b Q u₂)|
                  ≤ |χ u₁ * f (kingmanStep b Q u₁)| + |χ u₂ * f (kingmanStep b Q u₂)| :=
                    abs_sub _ _
                _ ≤ ‖f‖ + ‖f‖ := add_le_add hb1 hb2
                _ = 2 * ‖f‖ := by ring⟩
          have hχf_tend :=
            (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tend) χf_bcf
          obtain ⟨hs_j, hs_ρ⟩ := hsmall_bound δ hδ_pos h3δ1
          have hrem_bound : ∀ (ν : ProbabilityMeasure FitnessLaw),
              (ν : Measure FitnessLaw).real {u : FitnessLaw | meanFitness u ≤ 2 * δ} ≤
                (-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ)) →
              |∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ν : Measure FitnessLaw) -
                ∫ u : FitnessLaw, χ u * f (kingmanStep b Q u) ∂(ν : Measure FitnessLaw)| < ε / 3 :=
            fun ν hν_meas ↦ by
              have hclosed_δ : IsClosed {u : FitnessLaw | meanFitness u ≤ 2 * δ} :=
                isClosed_Iic.preimage continuous_meanFitness
              have hχ_int : Integrable (fun u : FitnessLaw ↦ χ u * f (kingmanStep b Q u))
                  (ν : Measure FitnessLaw) :=
                hχf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              rw [← integral_sub (hf_int_u ν b) hχ_int]
              calc |∫ u : FitnessLaw, (f (kingmanStep b Q u) - χ u * f (kingmanStep b Q u))
                      ∂(ν : Measure FitnessLaw)|
                  ≤ ∫ u : FitnessLaw, |f (kingmanStep b Q u) - χ u * f (kingmanStep b Q u)|
                      ∂(ν : Measure FitnessLaw) := abs_integral_le_integral_abs
                _ ≤ ∫ u : FitnessLaw, Set.indicator {w : FitnessLaw | meanFitness w ≤ 2 * δ}
                      (fun _ ↦ ‖f‖ + 1) u ∂(ν : Measure FitnessLaw) := by
                    refine integral_mono_ae ((hf_int_u ν b).sub hχ_int).norm
                      ((integrable_const _).indicator hclosed_δ.measurableSet)
                      (Eventually.of_forall fun u ↦ ?_)
                    dsimp only
                    by_cases hu : u ∈ {w : FitnessLaw | meanFitness w ≤ 2 * δ}
                    · rw [Set.indicator_of_mem hu]
                      have h1 : f (kingmanStep b Q u) - χ u * f (kingmanStep b Q u) =
                          (1 - χ u) * f (kingmanStep b Q u) := by ring
                      rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le_one u))]
                      calc (1 - χ u) * |f (kingmanStep b Q u)|
                          ≤ 1 * ‖f‖ := mul_le_mul (by linarith [hχ_nonneg u])
                            (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                        _ ≤ ‖f‖ + 1 := by linarith
                    · rw [Set.indicator_of_notMem hu]
                      have hgt : 2 * δ < meanFitness u := not_le.mp hu
                      rw [hχ_one_of_gt u hgt]; simp
                _ = (‖f‖ + 1) * (ν : Measure FitnessLaw).real
                      {u : FitnessLaw | meanFitness u ≤ 2 * δ} := by
                    rw [integral_indicator_const _ hclosed_δ.measurableSet, smul_eq_mul, mul_comm]
                _ ≤ (‖f‖ + 1) * ((-Real.log (meanFitness (Qk 0))) / (-Real.log (3 * δ))) :=
                    mul_le_mul_of_nonneg_left hν_meas (by have := norm_nonneg f; linarith)
                _ < ε / 3 := htail_lt
          refine ((Metric.tendsto_nhds.mp hχf_tend) (ε / 3) (by linarith)).mono fun j hj ↦ ?_
          dsimp only [Function.comp_def, χf_bcf, BoundedContinuousFunction.coe_mk] at hj
          rw [Real.dist_eq] at hj ⊢
          have hb_j := hrem_bound (ρk (φ j)) (hs_j j)
          have hb_ρ := hrem_bound ρ hs_ρ
          have htri := abs_sub_le
            (∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ρk (φ j) : Measure FitnessLaw))
            (∫ u : FitnessLaw, χ u * f (kingmanStep b Q u) ∂(ρk (φ j) : Measure FitnessLaw))
            (∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ρ : Measure FitnessLaw))
          have htri2 := abs_sub_le
            (∫ u : FitnessLaw, χ u * f (kingmanStep b Q u) ∂(ρk (φ j) : Measure FitnessLaw))
            (∫ u : FitnessLaw, χ u * f (kingmanStep b Q u) ∂(ρ : Measure FitnessLaw))
            (∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ρ : Measure FitnessLaw))
          rw [abs_sub_comm (∫ u : FitnessLaw, f (kingmanStep b Q u) ∂(ρ : Measure FitnessLaw))]
            at hb_ρ
          linarith
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have hpart2_norm : Tendsto (fun j ↦
            |∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) -
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw))|) atTop (𝓝 0) := by
          simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hpart2
        have hsum : Tendsto (fun j ↦
            |∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 (Qk (φ j)) p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) -
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw))| +
            |∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρk (φ j) : Measure FitnessLaw)) -
              ∫ p : Fitness × FitnessLaw, f (kingmanStep p.1 Q p.2)
                ∂((ℒ : Measure Fitness).prod (ρ : Measure FitnessLaw))|) atTop (𝓝 0) := by
          simpa only [zero_add] using hpart1.add hpart2_norm
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        rw [Real.norm_eq_abs]
        exact abs_sub_le _ _ _
      have hρ_supp : ∀ᵐ u ∂(ρ : Measure FitnessLaw), supSupport u ≤ supSupport Q := by
        have hclosed : IsClosed {u : FitnessLaw | supSupport u ≤ supSupport Q} := by
          let g : C(Fitness, ℝ) :=
            ⟨fun x ↦ max 0 ((x : ℝ) - (supSupport Q : ℝ)),
              continuous_const.max (continuous_coe_fitness.sub continuous_const)⟩
          have heq : {u : FitnessLaw | supSupport u ≤ supSupport Q} =
              (fun u : FitnessLaw ↦ ∫ x, g x ∂(u : Measure Fitness)) ⁻¹' {0} := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            change supSupport u ≤ supSupport Q ↔
              ∫ x, max 0 ((x : ℝ) - (supSupport Q : ℝ)) ∂(u : Measure Fitness) = 0
            refine Iff.trans ?_ (integral_eq_zero_iff_of_nonneg_ae
              (Eventually.of_forall fun x ↦ le_max_left 0 _)
              ((continuous_const.max
                (continuous_coe_fitness.sub continuous_const)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))).symm
            constructor
            · intro hle
              filter_upwards [ae_le_supSupport u] with x hx
              exact max_eq_left (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (hx.trans hle)))
            · intro hae
              refine supSupport_le_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae))
              simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply,
                max_eq_left_iff, not_le, sub_pos, Subtype.coe_lt_coe]
              exact hx
          rw [heq]
          exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_continuousMap g)
        have h1 : ∀ j, (ρk (φ j) : Measure FitnessLaw)
            {u : FitnessLaw | supSupport u ≤ supSupport Q} = 1 := fun j ↦ by
          simp only [ρk, ProbabilityMeasure.toMeasure_map, coe_probOf]
          rw [Measure.map_apply
            (measurable_randomQuenchedLimit hβ_meas (Qk (φ j)) (hk (φ j)) 0) hclosed.measurableSet]
          refine (prob_compl_eq_zero_iff
            ((measurable_randomQuenchedLimit hβ_meas (Qk (φ j)) (hk (φ j)) 0)
              hclosed.measurableSet)).mp (ae_iff.mp (Eventually.of_forall fun ω ↦ ?_))
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact (randomQuenchedLimit_supSupport_le β (Qk (φ j))
            (supSupport_upperTruncate_le Q (hk (φ j))) 0 ω).trans
            ((hk_lt (φ j)).le.trans hQh_eq.ge)
        have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_tend hclosed
        have hsub_eq : (fun j ↦ (ρk (φ j) : Measure FitnessLaw)
            {u : FitnessLaw | supSupport u ≤ supSupport Q}) = fun _ ↦ 1 := funext h1
        rw [Function.comp_def, hsub_eq, limsup_const] at hlim
        have hρ_one : (ρ : Measure FitnessLaw)
            {u : FitnessLaw | supSupport u ≤ supSupport Q} = 1 := le_antisymm prob_le_one hlim
        exact (prob_compl_eq_zero_iff hclosed.measurableSet).mpr hρ_one
      have hρ_uniq := unique_invariantMeasure_on_Iic_supSupport hβ_meas hβ_indep hβ_law hβ_lt
        hQ0 hℒ0 hℒ1 hρ_inv hρ_supp
      have hmean_eq_m : ∫ u, meanFitness u ∂(ρ : Measure FitnessLaw) = ∫ ω, m ω ∂μ := by
        rw [← Measure.map_id (μ := (ρ : Measure FitnessLaw)), hρ_uniq.map_eq, integral_map
          (measurable_randomQuenchedLimit hβ_meas Q (supSupport Q) 0).aemeasurable
          continuous_meanFitness.aestronglyMeasurable]
        dsimp only [m]; rw [hQh_eq]
      exact tendsto_nhds_unique (hmk_int_tend.comp hφ_mono.tendsto_atTop) (hmean_eq_m ▸ hρ_mean)

end Papers.arxiv_2001_07033
