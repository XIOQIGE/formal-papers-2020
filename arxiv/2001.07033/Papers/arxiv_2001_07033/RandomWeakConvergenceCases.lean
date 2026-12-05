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

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Global Weak Convergence — Cases 2 and 3 (`Theorem 2`, Section 4.7)

This module proves Cases 2 and 3 of `Theorem 2` (Section 4.7) together with the
truncation and counting lemmas used in Case 4 of Linglong Yuan, *Kingman's model with random
mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`).

## Main declarations

- `Papers.arxiv_2001_07033.tendstoInDistribution_randomForwardSeq_of_mass_eq_zero`: Case 2
  (`I_{0,h} = 0` almost surely).
- `Papers.arxiv_2001_07033.tendstoInDistribution_randomForwardSeq_of_mass_pos_atom_pos`: Case 3
  (`I_{0,h} > 0` and `P_0(\{h\}) > 0` almost surely).

## Source correspondence

- Section 4.7 (`Theorem 2`, Cases 2 and 3):
  `tendstoInDistribution_randomForwardSeq_of_mass_eq_zero`,
  `tendstoInDistribution_randomForwardSeq_of_mass_pos_atom_pos`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Auxiliary Measurability, Truncation, and Counting Helpers -/

lemma ne_zero_of_supSupport_le_here {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) : h ≠ 0 := by
  intro hh0; subst hh0
  exact hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm hQh bot_le))

lemma compLtOrder_diracLaw_here {u : FitnessLaw} {h : Fitness} :
    CompLtOrder h (diracLaw h : Measure Fitness) (u : Measure Fitness) := by
  intro A hA hAIio
  rw [coe_diracLaw, Measure.dirac_apply' h hA,
    Set.indicator_of_notMem (fun hhA ↦ lt_irrefl h (hAIio hhA))]
  simp

lemma compLtOrder_diracLaw_diracLaw {a h : Fitness} (hah : a ≤ h) :
    CompLtOrder a (diracLaw h : Measure Fitness) (diracLaw a : Measure Fitness) := by
  intro A hA hAIio
  rw [coe_diracLaw, Measure.dirac_apply' h hA,
    Set.indicator_of_notMem (fun hhA ↦ not_le_of_gt (hAIio hhA) hah)]
  simp

lemma measurable_upperTruncate (a : Fitness) :
    Measurable (fun u : FitnessLaw ↦ upperTruncate u a) := by
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro s hs
  have heq : (fun u : FitnessLaw ↦ (upperTruncate u a : Measure Fitness) s) =
      fun u : FitnessLaw ↦ (u : Measure Fitness) (s ∩ Set.Iio a) +
        (u : Measure Fitness) (Set.Ici a) * (Measure.dirac a s) := by
    ext u
    simp only [coe_upperTruncate, _root_.add_apply, Measure.restrict_apply hs,
      _root_.smul_apply, smul_eq_mul]
  rw [heq]
  exact ((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id)
      (s ∩ Set.Iio a) (hs.inter measurableSet_Iio)).add
    (((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id)
      (Set.Ici a) measurableSet_Ici).mul_const _)

lemma upperTruncate_eq_self_of_supSupport_le {u : FitnessLaw} {a : Fitness}
    (hu : supSupport u ≤ a) : upperTruncate u a = u := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [coe_upperTruncate, _root_.add_apply, Measure.restrict_apply hs,
    _root_.smul_apply, smul_eq_mul]
  have hIci : (u : Measure Fitness) (Set.Ici a) = (u : Measure Fitness) {a} := by
    have hunion : Set.Ici a = {a} ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    have hdisj_a : Disjoint ({a} : Set Fitness) (Set.Ioi a) :=
      Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr (le_refl a))
    rw [hunion, measure_union hdisj_a measurableSet_Ioi, supSupport_le_iff.mp hu, add_zero]
  rw [hIci, Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
    have hdisj : Disjoint (s ∩ Set.Iio a) {a} :=
      Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl a h.2
    have hunion : (s ∩ Set.Iio a) ∪ {a} = s ∩ Set.Iic a := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio,
        Set.mem_singleton_iff, Set.mem_Iic]
      constructor
      · rintro (⟨hxs, hxa⟩ | rfl)
        · exact ⟨hxs, hxa.le⟩
        · exact ⟨ha, le_rfl⟩
      · rintro ⟨hxs, hxa⟩
        rcases lt_or_eq_of_le hxa with hlt | rfl
        · exact Or.inl ⟨hxs, hlt⟩
        · exact Or.inr rfl
    rw [← measure_union hdisj (measurableSet_singleton a), hunion]
    have hsp := measure_inter_add_sdiff (μ := (u : Measure Fitness)) s (measurableSet_Iic (a := a))
    have hdiff : s \ Set.Iic a ⊆ Set.Ioi a := fun x hx ↦ not_le.mp hx.2
    rwa [measure_mono_null hdiff (supSupport_le_iff.mp hu), add_zero] at hsp
  · rw [Set.indicator_of_notMem ha]; simp only [mul_zero, add_zero]
    have hsp := measure_inter_add_sdiff (μ := (u : Measure Fitness)) s (measurableSet_Iio (a := a))
    have hdiff : s \ Set.Iio a ⊆ Set.Ioi a := fun x hx ↦ by
      have hge : a ≤ x := not_lt.mp hx.2
      exact lt_of_le_of_ne hge fun heq ↦ ha (Subtype.ext heq ▸ hx.1)
    rwa [measure_mono_null hdiff (supSupport_le_iff.mp hu), add_zero] at hsp

lemma compLtOrder_upperTruncate {u : FitnessLaw} {a : Fitness} :
    CompLtOrder a (u : Measure Fitness) (upperTruncate u a : Measure Fitness) := by
  intro A hA hAIio
  rw [coe_upperTruncate, _root_.add_apply, Measure.restrict_apply hA,
    _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' a hA]
  have ha_not : a ∉ A := fun haA ↦ lt_irrefl a (hAIio haA)
  have hinter : A ∩ Set.Iio a = A := Set.inter_eq_left.mpr fun _ hx ↦ hAIio hx
  rw [Set.indicator_of_notMem ha_not]; simp [hinter]

lemma upperTruncate_upperTruncate {u : FitnessLaw} {a b : Fitness} (hab : a ≤ b) :
    upperTruncate (upperTruncate u b) a = upperTruncate u a := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [coe_upperTruncate, _root_.add_apply,
    Measure.restrict_apply hs, Measure.restrict_apply (hs.inter measurableSet_Iio),
    Measure.restrict_apply measurableSet_Ici,
    _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' b (hs.inter measurableSet_Iio),
    Measure.dirac_apply' b measurableSet_Ici,
    Measure.dirac_apply' a hs]
  have hb_not : b ∉ s ∩ Set.Iio a := fun h ↦ not_lt_of_ge hab h.2
  have hb_mem : b ∈ Set.Ici a := hab
  rw [Set.indicator_of_notMem hb_not, Set.indicator_of_mem hb_mem,
    Set.inter_assoc, Set.inter_eq_left.mpr (Set.Iio_subset_Iio hab)]
  simp only [Pi.one_apply, mul_zero, mul_one, add_zero]
  have hdisj : Disjoint (Set.Ici a ∩ Set.Iio b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hunion : (Set.Ici a ∩ Set.Iio b) ∪ Set.Ici b = Set.Ici a := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    constructor
    · rintro (⟨hxa, _⟩ | hxb)
      · exact hxa
      · exact hab.trans hxb
    · intro hxa
      rcases lt_or_ge x b with hxb | hxb
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr hxb
  rw [← measure_union hdisj measurableSet_Ici, hunion]

lemma supSupport_upperTruncate_le (u : FitnessLaw) (a : Fitness) :
    supSupport (upperTruncate u a) ≤ a := by
  rw [supSupport_le_iff, coe_upperTruncate, _root_.add_apply,
    Measure.restrict_apply measurableSet_Ioi, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' a measurableSet_Ioi]
  have h1 : Set.Ioi a ∩ Set.Iio a = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]; exact le_of_lt
  have h2 : a ∉ Set.Ioi a := fun h ↦ lt_irrefl a h
  simp [h1, h2]

lemma upperTruncate_ne_diracZero {u : FitnessLaw} {a : Fitness}
    (hu0 : u ≠ diracLaw 0) (ha0 : 0 < a) : upperTruncate u a ≠ diracLaw 0 := by
  intro h0
  rcases le_or_gt (supSupport u) a with hua | hua
  · rw [upperTruncate_eq_self_of_supSupport_le hua] at h0; exact hu0 h0
  · have hs := congrArg supSupport h0
    rw [supSupport_upperTruncate u hua.le, supSupport_diracLaw] at hs
    exact ha0.ne' hs

private lemma finite_count_bounded_visits (S : Set ℕ) [DecidablePred (· ∈ S)] (K N : ℕ) :
    ((Finset.range N).filter fun n ↦
      n ∈ S ∧ ((Finset.range n).filter fun j ↦ j ∈ S).card < K).card ≤ K := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hN
    · rw [Finset.card_insert_of_notMem (by simp)]
      have hsub : ((Finset.range N).filter fun n ↦
          n ∈ S ∧ ((Finset.range n).filter fun j ↦ j ∈ S).card < K) ⊆
          (Finset.range N).filter fun j ↦ j ∈ S := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      exact Nat.succ_le_of_lt ((Finset.card_le_card hsub).trans_lt hN.2)
    · exact ih

private lemma card_filter_range_le_of_prod_le {n : ℕ} {f g : ℕ → ℝ} {c : ℝ} {S : Set ℕ}
    [DecidablePred (· ∈ S)]
    (hc : 1 < c) (hf_pos : ∀ l < n, 0 < f l)
    (hle : ∀ l < n, f l ≤ g l)
    (hstep : ∀ l < n, l ∈ S → c * f l ≤ g l) :
    c ^ ((Finset.range n).filter fun l ↦ l ∈ S).card * (∏ l ∈ Finset.range n, f l) ≤
      ∏ l ∈ Finset.range n, g l := by
  have h1 : ∏ l ∈ Finset.range n, (if l ∈ S then c else 1) * f l ≤
      ∏ l ∈ Finset.range n, g l := by
    refine Finset.prod_le_prod₀ (f := fun l ↦ (if l ∈ S then c else 1) * f l) (g := g)
      (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    · have hl' := Finset.mem_range.mp hl
      split_ifs
      · exact mul_nonneg (zero_lt_one.trans hc).le (hf_pos l hl').le
      · rw [one_mul]; exact (hf_pos l hl').le
    · have hl' := Finset.mem_range.mp hl
      split_ifs with hS
      · exact hstep l hl' hS
      · rw [one_mul]; exact hle l hl'
  rw [Finset.prod_mul_distrib] at h1
  have hprod_c : ∏ l ∈ Finset.range n, (if l ∈ S then c else 1) =
      c ^ ((Finset.range n).filter fun l ↦ l ∈ S).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rwa [hprod_c] at h1

private lemma forwardInitialMeasure_dirac_univ_eq_prod (b : ℕ → Fitness) (Q : FitnessLaw)
    {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hh_ne : h ≠ 0) (hb : ∀ n, b n < 1) (n : ℕ) :
    (forwardInitialMeasure b Q (diracLaw h) n Set.univ).toReal =
      (∏ l ∈ Finset.range n,
        (1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q (diracLaw h) l)) *
        (h : ℝ) ^ n := by
  have hh_dirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh_ne (by simpa using congrArg supSupport h0)
  rw [show forwardInitialMeasure b Q (diracLaw h) n =
    (∏ l ∈ Finset.range n,
      ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q (diracLaw h) l))) •
      ((diracLaw h : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) from rfl]
  rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness n (diracLaw h))
      (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 n),
    coe_diracLaw, integral_dirac, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (pow_nonneg (unitInterval.nonneg h) n)]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.one_sub_nonneg _)
    (meanFitness_forwardSeq_pos b Q (diracLaw h) hQ0 hh_dirac_ne hb l).le)]

/-! ### `Theorem 2` — Case 2 (`I_{0,h} = 0` Almost Surely) -/

theorem tendstoInDistribution_randomForwardSeq_of_mass_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    {h : Fitness} (hQh : supSupport Q ≤ h)
    (hP₀_supp : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h)
    (hmass0 : ∀ᵐ ω ∂μ, randomQuenchedMass β Q h 0 ω = 0) :
    TendstoInDistribution (RandomForwardSeq β Q P₀) atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ := by
  have hh_ne : h ≠ 0 := ne_zero_of_supSupport_le_here hQ0 hQh
  have hh_dirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh_ne (by simpa using congrArg supSupport h0)
  let P' : ℕ → Ω → FitnessLaw := RandomForwardSeq β Q fun _ ↦ diracLaw h
  have hP'_tend : TendstoInDistribution P' atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ :=
    tendstoInDistribution_randomForwardSeq_diracLaw hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh
  refine tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist hP'_tend
    (measurable_randomForwardSeq hβ_meas Q hP₀_meas) ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let M : ℕ → Ω → ℝ := fun n ω ↦
    (∏ l ∈ Finset.range n,
      (1 - (β (l + 1) ω : ℝ)) / meanFitness (P' l ω)) * (h : ℝ) ^ n
  let G : ℕ → Ω → ℝ := fun n ω ↦
    ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (β l ω : ℝ)) /
        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))
  have hG_tend_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ G n ω) atTop (𝓝 0) := by
    filter_upwards [hmass0] with ω h0
    have ht := backwardTopCoeff_tendsto (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω)
    rwa [show quenchedMass (fun m ↦ β m ω) Q h 0 = 0 from h0] at ht
  have hG_meas : ∀ n : ℕ, Measurable (G n) := fun n ↦
    Finset.measurable_prod _ fun j _ ↦ Measurable.div
      (measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas j))))
      (measurable_meanFitness.comp
        ((measurable_backwardSeq_in_b Q (diracLaw h) n j).comp (Measurable.of_eval hβ_meas)))
  have hM_meas : ∀ n : ℕ, Measurable (M n) := fun n ↦
    (Finset.measurable_prod _ fun l _ ↦ Measurable.div
      (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas (l + 1))))
      (measurable_meanFitness.comp (measurable_randomForwardSeq hβ_meas Q measurable_const l))
      ).mul_const _
  have hG_tim : TendstoInMeasure μ G atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hG_meas n).aestronglyMeasurable) hG_tend_ae
  rw [tendstoInMeasure_iff_norm] at hG_tim
  have hε4 : 0 < ε / 4 := by positivity
  have hmeas_r : MeasurableSet {r : ℝ | ε / 4 ≤ |r|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hG_tim (ε / 4) hε4) (fun _ ↦ bot_le) fun n ↦ ?_
  have hid0 := forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff
    hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh n
  have hM_fun : M n = fun ω ↦
      (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal :=
    funext fun ω ↦ (forwardInitialMeasure_dirac_univ_eq_prod (fun m ↦ β m ω) Q hQ0 hh_ne
      (fun m ↦ hβ_lt m ω) n).symm
  have hid_n : IdentDistrib (M n) (G n) μ μ :=
    ⟨(hM_meas n).aemeasurable, (hG_meas n).aemeasurable, by rw [hM_fun]; exact hid0.map_eq⟩
  have hMG_eq : μ {ω | ε / 4 ≤ |M n ω|} = μ {ω | ε / 4 ≤ |G n ω|} := by
    have h1 : {ω | ε / 4 ≤ |M n ω|} = (M n) ⁻¹' {r : ℝ | ε / 4 ≤ |r|} := rfl
    have h2 : {ω | ε / 4 ≤ |G n ω|} = (G n) ⁻¹' {r : ℝ | ε / 4 ≤ |r|} := rfl
    rw [h1, h2, ← Measure.map_apply (hM_meas n) hmeas_r,
      ← Measure.map_apply (hG_meas n) hmeas_r, hid_n.map_eq]
  have hsub : {ω | ε ≤ ‖(fun ω' ↦ levyProkhorovDist
      (RandomForwardSeq β Q P₀ n ω' : Measure Fitness)
      (P' n ω' : Measure Fitness) - (0 : Ω → ℝ) ω') ω‖} ⊆
      {ω | ¬ supSupport (P₀ ω) = h} ∪ {ω | ε / 4 ≤ |M n ω|} := by
    intro ω hω
    by_cases hsupp : supSupport (P₀ ω) = h
    · right
      have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
        hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
      have htv := tvDist_forwardSeq_le_of_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh
        (fun m ↦ hβ_lt m ω) (P₀ := P₀ ω) (P'₀ := diracLaw h)
        hsupp.le hP₀_ne0 hh_dirac_ne compLtOrder_diracLaw_here n
      have hlp := levyProkhorovDist_le_tvDist
        (RandomForwardSeq β Q P₀ n ω) (P' n ω)
      have hMeq : M n ω =
          (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal :=
        congrFun hM_fun ω
      have hM_nn : 0 ≤ M n ω := by rw [hMeq]; exact ENNReal.toReal_nonneg
      have hlp_nn : 0 ≤ levyProkhorovDist (RandomForwardSeq β Q P₀ n ω : Measure Fitness)
          (P' n ω : Measure Fitness) := ENNReal.toReal_nonneg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg hlp_nn] at hω
      simp only [Set.mem_ofPred_eq, abs_of_nonneg hM_nn]
      rw [hMeq]
      dsimp only [P', RandomForwardSeq_def] at hlp hω
      linarith
    · exact Or.inl hsupp
  calc μ {ω | ε ≤ ‖(fun ω' ↦ levyProkhorovDist
          (RandomForwardSeq β Q P₀ n ω' : Measure Fitness)
          (P' n ω' : Measure Fitness) - (0 : Ω → ℝ) ω') ω‖}
      ≤ μ ({ω | ¬ supSupport (P₀ ω) = h} ∪ {ω | ε / 4 ≤ |M n ω|}) := measure_mono hsub
    _ ≤ μ {ω | ¬ supSupport (P₀ ω) = h} + μ {ω | ε / 4 ≤ |M n ω|} := measure_union_le _ _
    _ = μ {ω | ε / 4 ≤ ‖(G n - (0 : Ω → ℝ)) ω‖} := by
        rw [ae_iff.mp hP₀_supp, zero_add, hMG_eq]
        simp [Pi.sub_apply, Real.norm_eq_abs]

/-! ### `Theorem 2` — Case 3 (`I_{0,h} > 0` and `P_0(\{h\}) > 0` Almost Surely) -/

theorem tendstoInDistribution_randomForwardSeq_of_mass_pos_atom_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℕ → Ω → Fitness} {ℒ Q : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (hQ0 : Q ≠ diracLaw 0)
    {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    {h : Fitness} (hQh : supSupport Q ≤ h)
    (hP₀_supp : ∀ᵐ ω ∂μ, supSupport (P₀ ω) = h)
    (hmass_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω)
    (hP₀_atom : ∀ᵐ ω ∂μ, 0 < (P₀ ω : Measure Fitness) {h}) :
    TendstoInDistribution (RandomForwardSeq β Q P₀) atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ := by
  classical
  have hh_ne : h ≠ 0 := ne_zero_of_supSupport_le_here hQ0 hQh
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  have hh_dirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
    hh_ne (by simpa using congrArg supSupport h0)
  let P' : ℕ → Ω → FitnessLaw := RandomForwardSeq β Q fun _ ↦ diracLaw h
  have hP'_tend : TendstoInDistribution P' atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ :=
    tendstoInDistribution_randomForwardSeq_diracLaw hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh
  refine tendstoInDistribution_of_tendstoInMeasure_levyProkhorovDist hP'_tend
    (measurable_randomForwardSeq hβ_meas Q hP₀_meas) ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let δ : ℝ := min (min (ε / 2) 1) (h : ℝ) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_h : δ < (h : ℝ) := by
    have : δ ≤ (h : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hδ_lt_1 : δ < 1 := by
    have : δ ≤ 1 / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right (ε / 2) 1)) (by norm_num)
    linarith
  have hδ_lt_eps : 2 * δ < ε := by
    have h1 : 2 * δ = min (min (ε / 2) 1) (h : ℝ) := by dsimp [δ]; ring
    have h2 : min (min (ε / 2) 1) (h : ℝ) ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  let q : Fitness := ⟨(h : ℝ) - δ, by linarith, by linarith [unitInterval.le_one h]⟩
  have hq0 : 0 < q := Subtype.coe_lt_coe.mp (by dsimp [q]; linarith)
  have hqh : q < h := Subtype.coe_lt_coe.mp (by dsimp [q]; linarith)
  have hhq : (h : ℝ) - (2 * δ) / 2 ≤ (q : ℝ) := by dsimp [q]; linarith
  let c : ℝ := (1 - δ * ((h : ℝ) - (q : ℝ)))⁻¹
  have hc_gt1 : 1 < c := by
    have hha : (h : ℝ) - (q : ℝ) = δ := by dsimp [q]; ring
    have hprod : δ * ((h : ℝ) - (q : ℝ)) < 1 := by rw [hha]; nlinarith
    rw [one_lt_inv₀ (by linarith)]
    nlinarith
  let G : Set Ω := {ω | supSupport (P₀ ω) = h ∧ 0 < (P₀ ω : Measure Fitness) {h}}
  have hG_meas : MeasurableSet G :=
    (measurableSet_eq_fun (measurable_supSupport.comp hP₀_meas) measurable_const).inter
      (measurableSet_lt measurable_const
        ((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp hP₀_meas)
          {h} (measurableSet_singleton h)))
  have hGc_null : μ Gᶜ = 0 := by
    have hsub : Gᶜ ⊆ {ω | ¬ supSupport (P₀ ω) = h} ∪
        {ω | ¬ 0 < (P₀ ω : Measure Fitness) {h}} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and] at hω
      by_cases h1 : supSupport (P₀ ω) = h
      · exact Or.inr (hω h1)
      · exact Or.inl h1
    exact measure_mono_null hsub
      (measure_union_null (ae_iff.mp hP₀_supp) (ae_iff.mp hP₀_atom))
  let A : ℕ → Set Ω := fun j ↦
    G ∩ {ω | distFunc (P' j ω) q + δ ≤ distFunc (RandomForwardSeq β Q P₀ j ω) q}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j ↦
    hG_meas.inter (measurableSet_le
      (((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
        (measurable_randomForwardSeq hβ_meas Q measurable_const j))
        (Set.Iic q) measurableSet_Iic).ennreal_toReal.add_const δ)
      (((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
        (measurable_randomForwardSeq hβ_meas Q hP₀_meas j))
        (Set.Iic q) measurableSet_Iic).ennreal_toReal))
  let M : ℕ → Ω → ℝ := fun n ω ↦
    (∏ l ∈ Finset.range n,
      (1 - (β (l + 1) ω : ℝ)) / meanFitness (P' l ω)) * (h : ℝ) ^ n
  let Gcoeff : ℕ → Ω → ℝ := fun n ω ↦
    ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (β l ω : ℝ)) /
        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))
  have hM_meas : ∀ n : ℕ, Measurable (M n) := fun n ↦
    (Finset.measurable_prod _ fun l _ ↦ Measurable.div
      (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas (l + 1))))
      (measurable_meanFitness.comp (measurable_randomForwardSeq hβ_meas Q measurable_const l))
      ).mul_const _
  have hGcoeff_meas : ∀ n : ℕ, Measurable (Gcoeff n) := fun n ↦
    Finset.measurable_prod _ fun j _ ↦ Measurable.div
      (measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas j))))
      (measurable_meanFitness.comp
        ((measurable_backwardSeq_in_b Q (diracLaw h) n j).comp (Measurable.of_eval hβ_meas)))
  have hprod_bound : ∀ (n : ℕ) {ω : Ω}, ω ∈ G →
      M n ω * (c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
        (P₀ ω : Measure Fitness).real {h}) ≤ 1 := by
    intro n ω ⟨hsupp, _⟩
    have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
      hh_ne (by rw [← hsupp, h0, supSupport_diracLaw])
    have hsupp_P : ∀ l : ℕ, supSupport (RandomForwardSeq β Q P₀ l ω) = h := fun l ↦
      le_antisymm (supSupport_forwardSeq_le (fun m ↦ β m ω) Q (P₀ ω) hQh hsupp.le
        (fun m ↦ hβ_lt m ω) l)
        (by
          induction l with
          | zero => exact hsupp.ge
          | succ m ih =>
            rw [RandomForwardSeq_succ, supSupport_kingmanStep _ _ _ (hβ_lt (m + 1) ω)]
            split_ifs
            · exact ih
            · exact ih.trans (le_max_left _ _))
    have hsupp_P' : ∀ l : ℕ, supSupport (P' l ω) = h := fun l ↦
      le_antisymm (supSupport_forwardSeq_le (fun m ↦ β m ω) Q (diracLaw h) hQh
        (supSupport_diracLaw (x := h)).le (fun m ↦ hβ_lt m ω) l)
        (by
          induction l with
          | zero => exact (supSupport_diracLaw (x := h)).ge
          | succ m ih =>
            dsimp only [P'] at ih ⊢
            rw [RandomForwardSeq_succ, supSupport_kingmanStep _ _ _ (hβ_lt (m + 1) ω)]
            split_ifs
            · exact ih
            · exact ih.trans (le_max_left _ _))
    have hcard := card_filter_range_le_of_prod_le (n := n)
      (f := fun l ↦ meanFitness (RandomForwardSeq β Q P₀ l ω))
      (g := fun l ↦ meanFitness (P' l ω))
      (S := {l | ω ∈ A l}) hc_gt1
      (fun l _ ↦ meanFitness_forwardSeq_pos (fun m ↦ β m ω) Q (P₀ ω) hQ0 hP₀_ne0
        (fun m ↦ hβ_lt m ω) l)
      (fun l _ ↦
        ((forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh (fun m ↦ hβ_lt m ω)
          (P₀ := P₀ ω) (P'₀ := diracLaw h)
          hsupp.le hP₀_ne0 compLtOrder_diracLaw_here l).stochOrder
          (hsupp_P l).le).meanFitness_le)
      (fun l _ hlA ↦ by
        have hcomp_l := forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh (fun m ↦ hβ_lt m ω)
          (P₀ := P₀ ω) (P'₀ := diracLaw h)
          hsupp.le hP₀_ne0 compLtOrder_diracLaw_here l
        exact (meanFitness_ge_mul_of_distFunc_add_le (hsupp_P' l) (hsupp_P l)
          hcomp_l hq0 hqh hδ_pos hlA.2).1)
    have hP_atom : (forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n {h}).toReal =
        (∏ l ∈ Finset.range n,
          ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) /
            meanFitness (RandomForwardSeq β Q P₀ l ω))) *
          (P₀ ω : Measure Fitness).real {h} := by
      have hinit_def : forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n =
          (∏ l ∈ Finset.range n,
            ENNReal.ofReal ((1 - (β (l + 1) ω : ℝ)) /
              meanFitness (forwardSeq (fun m ↦ β m ω) Q (P₀ ω) l))) •
            ((P₀ ω : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) := rfl
      rw [hinit_def]
      simp only [RandomForwardSeq_def]
      rw [_root_.smul_apply, smul_eq_mul,
        withDensity_apply _ (measurableSet_singleton h),
        lintegral_singleton (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) ^ n)) h,
        ENNReal.toReal_mul, ENNReal.toReal_prod,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le n)]
      have hc_pow : (h : ℝ) ^ n = ∏ _ ∈ Finset.range n, (h : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [← mul_assoc, mul_comm _ ((h : ℝ) ^ n), hc_pow, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.one_sub_nonneg _)
        (meanFitness_forwardSeq_pos (fun m ↦ β m ω) Q (P₀ ω) hQ0 hP₀_ne0
          (fun m ↦ hβ_lt m ω) l).le)]
      ring
    have hnum_nn : ∀ l : ℕ, 0 ≤ (h : ℝ) * (1 - (β (l + 1) ω : ℝ)) := fun l ↦
      mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _)
    have hmP_pos : ∀ l : ℕ, 0 < meanFitness (RandomForwardSeq β Q P₀ l ω) := fun l ↦
      meanFitness_forwardSeq_pos (fun m ↦ β m ω) Q (P₀ ω) hQ0 hP₀_ne0 (fun m ↦ hβ_lt m ω) l
    have hmP'_pos : ∀ l : ℕ, 0 < meanFitness (P' l ω) := fun l ↦
      meanFitness_forwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0 hh_dirac_ne
        (fun m ↦ hβ_lt m ω) l
    have hprod_le :
        (∏ l ∈ Finset.range n,
          ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) / meanFitness (P' l ω))) *
        c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card ≤
        ∏ l ∈ Finset.range n,
          ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) / meanFitness (RandomForwardSeq β Q P₀ l ω)) := by
      have hdiv_eq : ∀ (f' : ℕ → ℝ),
          (∏ l ∈ Finset.range n, ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) / f' l)) =
          (∏ l ∈ Finset.range n, (h : ℝ) * (1 - (β (l + 1) ω : ℝ))) /
            (∏ l ∈ Finset.range n, f' l) := fun f' ↦ by
        simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hdiv_eq (fun l ↦ meanFitness (P' l ω)),
        hdiv_eq (fun l ↦ meanFitness (RandomForwardSeq β Q P₀ l ω)),
        div_mul_eq_mul_div, div_le_div_iff₀
          (Finset.prod_pos fun l _ ↦ hmP'_pos l) (Finset.prod_pos fun l _ ↦ hmP_pos l)]
      calc (∏ l ∈ Finset.range n, (h : ℝ) * (1 - (β (l + 1) ω : ℝ))) *
              c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
              (∏ l ∈ Finset.range n, meanFitness (RandomForwardSeq β Q P₀ l ω))
          = (∏ l ∈ Finset.range n, (h : ℝ) * (1 - (β (l + 1) ω : ℝ))) *
              (c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
                (∏ l ∈ Finset.range n, meanFitness (RandomForwardSeq β Q P₀ l ω))) := by ring
        _ ≤ (∏ l ∈ Finset.range n, (h : ℝ) * (1 - (β (l + 1) ω : ℝ))) *
              (∏ l ∈ Finset.range n, meanFitness (P' l ω)) :=
            mul_le_mul_of_nonneg_left hcard (Finset.prod_nonneg fun l _ ↦ hnum_nn l)
    have hM_eq2 : M n ω = ∏ l ∈ Finset.range n,
        ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) / meanFitness (P' l ω)) := by
      dsimp only [M, P', RandomForwardSeq_def]
      have hc_pow : (h : ℝ) ^ n = ∏ _ ∈ Finset.range n, (h : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hc_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ by ring
    calc M n ω * (c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
            (P₀ ω : Measure Fitness).real {h})
        = (M n ω * c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card) *
            (P₀ ω : Measure Fitness).real {h} := by ring
      _ ≤ (∏ l ∈ Finset.range n,
            ((h : ℝ) * (1 - (β (l + 1) ω : ℝ)) /
              meanFitness (RandomForwardSeq β Q P₀ l ω))) *
            (P₀ ω : Measure Fitness).real {h} := by
          rw [hM_eq2]
          exact mul_le_mul_of_nonneg_right hprod_le measureReal_nonneg
      _ = (forwardInitialMeasure (fun m ↦ β m ω) Q (P₀ ω) n {h}).toReal := hP_atom.symm
      _ ≤ (RandomForwardSeq β Q P₀ n ω : Measure Fitness).real {h} := by
          dsimp only [RandomForwardSeq_def]
          rw [Measure.real]
          refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
          rw [forwardSeq_eq_initial_add_mutant (fun m ↦ β m ω) Q (P₀ ω) hQ0
            hP₀_ne0 (fun m ↦ hβ_lt m ω) n, _root_.add_apply]
          exact le_self_add
      _ ≤ 1 := measureReal_le_one
  have hA_tend : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    have hη_tend : Tendsto (fun m : ℕ ↦ μ.real {ω | (P₀ ω : Measure Fitness).real {h} ≤
        1 / ((m : ℝ) + 1)}) atTop (𝓝 0) := by
      have hinter : (⋂ m : ℕ, {ω | (P₀ ω : Measure Fitness).real {h} ≤ 1 / ((m : ℝ) + 1)}) =
          {ω | (P₀ ω : Measure Fitness).real {h} ≤ 0} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun hm ↦ le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Eventually.of_forall hm),
          fun h0 m ↦ h0.trans (by positivity)⟩
      have h0_null : μ {ω | (P₀ ω : Measure Fitness).real {h} ≤ 0} = 0 := by
        have hsub : {ω | (P₀ ω : Measure Fitness).real {h} ≤ 0} ⊆
            {ω | ¬ 0 < (P₀ ω : Measure Fitness) {h}} := fun ω hω hpos ↦ by
          simp only [Set.mem_ofPred_eq, Measure.real] at hω
          have hpos' : 0 < ((P₀ ω : Measure Fitness) {h}).toReal :=
            ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
          linarith
        exact measure_mono_null hsub (ae_iff.mp hP₀_atom)
      have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
        (s := fun m : ℕ ↦ {ω | (P₀ ω : Measure Fitness).real {h} ≤ 1 / ((m : ℝ) + 1)})
        (fun m ↦ (measurableSet_le
          ((ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp hP₀_meas)
            {h} (measurableSet_singleton h)).ennreal_toReal measurable_const).nullMeasurableSet)
        (fun m₁ m₂ hm ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (one_div_le_one_div_of_le
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m₁) zero_lt_one)
          (by linarith [show (m₁ : ℝ) ≤ (m₂ : ℝ) from Nat.cast_le.mpr hm])))
        ⟨0, measure_ne_top _ _⟩
      rw [hinter, h0_null] at hlim
      have hr := (ENNReal.tendsto_toReal (by simp)).comp hlim
      rw [Function.comp_def] at hr
      simpa [Measure.real] using hr
    obtain ⟨m₀, hm₀⟩ := ((Metric.tendsto_nhds.mp hη_tend (γ / 4) (by positivity)).and
      (eventually_ge_atTop 0)).exists
    let η : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hη_small : μ.real {ω | (P₀ ω : Measure Fitness).real {h} ≤ η} ≤ γ / 4 := by
      have hd := hm₀.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
      exact hd.le
    have hI0_tend : Tendsto (fun K : ℕ ↦ μ.real {ω | randomQuenchedMass β Q h 0 ω ≤
        (c ^ K * η)⁻¹}) atTop (𝓝 0) := by
      have hinter : (⋂ K : ℕ, {ω | randomQuenchedMass β Q h 0 ω ≤ (c ^ K * η)⁻¹}) =
          {ω | randomQuenchedMass β Q h 0 ω ≤ 0} := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun hK ↦ le_of_tendsto_of_tendsto
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ randomQuenchedMass β Q h 0 ω) atTop (𝓝 _))
          ?_ (Eventually.of_forall hK),
          fun h0 K ↦ h0.trans (by positivity)⟩
        exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_mul_const hη_pos
          (tendsto_pow_atTop_atTop_of_one_lt hc_gt1))
      have h0_null : μ {ω | randomQuenchedMass β Q h 0 ω ≤ 0} = 0 := by
        have heq : {ω | randomQuenchedMass β Q h 0 ω ≤ 0} =
            {ω | ¬ 0 < randomQuenchedMass β Q h 0 ω} := by ext ω; simp
        rw [heq]; exact ae_iff.mp hmass_pos
      have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
        (s := fun K : ℕ ↦ {ω | randomQuenchedMass β Q h 0 ω ≤ (c ^ K * η)⁻¹})
        (fun K ↦ (measurableSet_le (measurable_randomQuenchedMass hβ_meas Q h 0)
          measurable_const).nullMeasurableSet)
        (fun K₁ K₂ hK ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc_gt1.le hK) hη_pos.le)))
        ⟨0, measure_ne_top _ _⟩
      rw [hinter, h0_null] at hlim
      have hr := (ENNReal.tendsto_toReal (by simp)).comp hlim
      rw [Function.comp_def] at hr
      simpa [Measure.real] using hr
    obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.mp hI0_tend (γ / 8) (by positivity)).and
      (eventually_ge_atTop 0)).exists
    have hK_small : μ.real {ω | randomQuenchedMass β Q h 0 ω ≤ (c ^ K * η)⁻¹} ≤ γ / 8 := by
      have hd := hK.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
      exact hd.le
    let C : Set ℝ := Set.Iic ((c ^ K * η)⁻¹)
    have hC_closed : IsClosed C := isClosed_Iic
    have hG_tend : Tendsto (fun n ↦ (probOf μ).map (Gcoeff n)) atTop
        (𝓝 ((probOf μ).map (randomQuenchedMass β Q h 0))) :=
      (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hGcoeff_meas n).aemeasurable)
        (measurable_randomQuenchedMass hβ_meas Q h 0).aemeasurable
        (Eventually.of_forall fun ω ↦
          backwardTopCoeff_tendsto (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω))).tendsto
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hG_tend hC_closed
    have hM_le_C : ∀ n, μ.real {ω | M n ω ≤ (c ^ K * η)⁻¹} =
        ((probOf μ).map (Gcoeff n) : Measure ℝ).real C := fun n ↦ by
      have hid0 := forwardInitialMeasure_dirac_univ_identDistrib_backwardTopCoeff
        hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh n
      have hM_fun : M n = fun ω ↦
          (forwardInitialMeasure (fun m ↦ β m ω) Q (diracLaw h) n Set.univ).toReal :=
        funext fun ω ↦ (forwardInitialMeasure_dirac_univ_eq_prod (fun m ↦ β m ω) Q hQ0 hh_ne
          (fun m ↦ hβ_lt m ω) n).symm
      have hid_n : IdentDistrib (M n) (Gcoeff n) μ μ :=
        ⟨(hM_meas n).aemeasurable, (hGcoeff_meas n).aemeasurable, by rw [hM_fun]; exact hid0.map_eq⟩
      have h1 : {ω | M n ω ≤ (c ^ K * η)⁻¹} = (M n) ⁻¹' C := rfl
      have h2 : ((probOf μ).map (Gcoeff n) : Measure ℝ) C = μ ((Gcoeff n) ⁻¹' C) :=
        Measure.map_apply (hGcoeff_meas n) hC_closed.measurableSet
      rw [Measure.real, h1, ← Measure.map_apply (hM_meas n) hC_closed.measurableSet,
        hid_n.map_eq, Measure.map_apply (hGcoeff_meas n) hC_closed.measurableSet,
        Measure.real, h2]
    have hC_lim_real :
        ((probOf μ).map (randomQuenchedMass β Q h 0) : Measure ℝ).real C =
        μ.real {ω | randomQuenchedMass β Q h 0 ω ≤ (c ^ K * η)⁻¹} := by
      simp only [Measure.real]
      rw [show ((probOf μ).map (randomQuenchedMass β Q h 0) : Measure ℝ) =
        μ.map (randomQuenchedMass β Q h 0) from rfl,
        Measure.map_apply (measurable_randomQuenchedMass hβ_meas Q h 0) hC_closed.measurableSet]
      rfl
    have hev_M : ∀ᶠ n in atTop, μ.real {ω | M n ω ≤ (c ^ K * η)⁻¹} ≤ γ / 4 := by
      have h1 : ((probOf μ).map (randomQuenchedMass β Q h 0) : Measure ℝ) C <
          ENNReal.ofReal (γ / 4) := by
        have h2 : ((probOf μ).map (randomQuenchedMass β Q h 0) : Measure ℝ) C ≤
            ENNReal.ofReal (γ / 8) := by
          have h3 : ((probOf μ).map (randomQuenchedMass β Q h 0) : Measure ℝ).real C ≤ γ / 8 :=
            hC_lim_real ▸ hK_small
          exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal h3)
        exact h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      have hev_enn := Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt h1)
      filter_upwards [hev_enn] with n hn
      rw [hM_le_C n, Measure.real]
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h3
    let B : ℕ → Set Ω := fun n ↦
      A n ∩ {ω | ((Finset.range n).filter fun l ↦ ω ∈ A l).card < K}
    have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
      refine (hA_meas n).inter ?_
      have hcard_meas : Measurable (fun ω : Ω ↦
          ((Finset.range n).filter fun l ↦ ω ∈ A l).card) := by
        have heq : (fun ω : Ω ↦ ((Finset.range n).filter fun l ↦ ω ∈ A l).card) =
            fun ω : Ω ↦ ∑ l ∈ Finset.range n, if ω ∈ A l then 1 else 0 := by
          ext ω; simp only [Finset.card_filter]
        rw [heq]
        exact Finset.measurable_sum _ fun l _ ↦
          Measurable.ite (hA_meas l) measurable_const measurable_const
      exact measurableSet_lt hcard_meas measurable_const
    have hB_sum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, μ.real (B n) ≤ (K : ℝ) := fun N ↦ by
      have hsum_int : ∀ s : Finset ℕ, ∑ n ∈ s, μ.real (B n) =
          ∫ ω, (∑ n ∈ s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hfn : (fun ω ↦ ∑ n ∈ insert a s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) =
              fun ω ↦ (B a).indicator (fun _ ↦ (1 : ℝ)) ω +
                ∑ n ∈ s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω := by
            ext ω; exact Finset.sum_insert ha
          have hint_s : Integrable (fun ω ↦ ∑ n ∈ s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
            clear ih ha hfn
            induction s using Finset.induction_on with
            | empty => simp
            | @insert b t hb iht =>
              have hfn2 : (fun ω ↦ ∑ n ∈ insert b t, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) =
                  fun ω ↦ (B b).indicator (fun _ ↦ (1 : ℝ)) ω +
                    ∑ n ∈ t, (B n).indicator (fun _ ↦ (1 : ℝ)) ω := by
                ext ω; exact Finset.sum_insert hb
              rw [hfn2]
              exact ((integrable_const (1 : ℝ)).indicator (hB_meas b)).add iht
          rw [Finset.sum_insert ha, hfn,
            integral_add ((integrable_const (1 : ℝ)).indicator (hB_meas a)) hint_s, ih,
            integral_indicator (hB_meas a), setIntegral_const, smul_eq_mul, mul_one]
      have hint_N : Integrable
          (fun ω ↦ ∑ n ∈ Finset.range N, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
        induction Finset.range N using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hfn : (fun ω ↦ ∑ n ∈ insert a s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) =
              fun ω ↦ (B a).indicator (fun _ ↦ (1 : ℝ)) ω +
                ∑ n ∈ s, (B n).indicator (fun _ ↦ (1 : ℝ)) ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfn]
          exact ((integrable_const (1 : ℝ)).indicator (hB_meas a)).add ih
      rw [hsum_int]
      calc ∫ ω, (∑ n ∈ Finset.range N, (B n).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ
          ≤ ∫ _ : Ω, (K : ℝ) ∂μ := by
            refine integral_mono hint_N (integrable_const (K : ℝ)) fun ω ↦ ?_
            have hcnt : ∑ n ∈ Finset.range N, (B n).indicator (fun _ ↦ (1 : ℝ)) ω =
                (((Finset.range N).filter fun n ↦
                  ω ∈ A n ∧ ((Finset.range n).filter fun l ↦ ω ∈ A l).card < K).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases hωB : ω ∈ B n
              · have h1 : ω ∈ A n ∧ ((Finset.range n).filter fun l ↦ ω ∈ A l).card < K := hωB
                simp [Set.indicator_of_mem hωB, h1]
              · have h1 : ¬ (ω ∈ A n ∧ ((Finset.range n).filter fun l ↦ ω ∈ A l).card < K) := hωB
                simp [Set.indicator_of_notMem hωB, h1]
            rw [hcnt]
            exact Nat.cast_le.mpr (finite_count_bounded_visits {n | ω ∈ A n} K N)
        _ = (K : ℝ) := by
            rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hB_summ : Summable (fun n ↦ μ.real (B n)) :=
      summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hB_sum_le
    have hev_B : ∀ᶠ n in atTop, μ.real (B n) < γ / 4 :=
      hB_summ.tendsto_atTop_zero (isOpen_Iio.mem_nhds (div_pos hγ (by norm_num)))
    filter_upwards [hev_B, hev_M] with n hnB hnM
    have hsub_A : A n ⊆ B n ∪
        {ω | (P₀ ω : Measure Fitness).real {h} ≤ η} ∪
        {ω | M n ω ≤ (c ^ K * η)⁻¹} := by
      intro ω hωA
      by_cases hcard : ((Finset.range n).filter fun l ↦ ω ∈ A l).card < K
      · exact Or.inl (Or.inl ⟨hωA, hcard⟩)
      · by_cases hP₀_le : (P₀ ω : Measure Fitness).real {h} ≤ η
        · exact Or.inl (Or.inr hP₀_le)
        · right
          rw [not_lt] at hcard; rw [not_le] at hP₀_le
          have hbnd := hprod_bound n hωA.1
          have hc_pow_le : c ^ K * η ≤
              c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
                (P₀ ω : Measure Fitness).real {h} :=
            mul_le_mul (pow_le_pow_right₀ hc_gt1.le hcard)
              hP₀_le.le hη_pos.le (pow_nonneg (zero_lt_one.trans hc_gt1).le _)
          have hden_pos : 0 < c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
              (P₀ ω : Measure Fitness).real {h} :=
            mul_pos (pow_pos (zero_lt_one.trans hc_gt1) _) (lt_of_lt_of_le hη_pos hP₀_le.le)
          have hM_le : M n ω ≤ (c ^ ((Finset.range n).filter fun l ↦ ω ∈ A l).card *
              (P₀ ω : Measure Fitness).real {h})⁻¹ :=
            le_of_mul_le_mul_right (hbnd.trans_eq (inv_mul_cancel₀ hden_pos.ne').symm) hden_pos
          exact hM_le.trans (inv_anti₀
            (mul_pos (pow_pos (zero_lt_one.trans hc_gt1) K) hη_pos) hc_pow_le)
    have hA_le : μ.real (A n) ≤ γ / 4 + γ / 4 + γ / 4 := by
      have hm1 := measureReal_mono (μ := μ) hsub_A (measure_ne_top μ _)
      have hm2 := measureReal_union_le (μ := μ)
        (B n ∪ {ω | (P₀ ω : Measure Fitness).real {h} ≤ η}) {ω | M n ω ≤ (c ^ K * η)⁻¹}
      have hm3 := measureReal_union_le (μ := μ)
        (B n) {ω | (P₀ ω : Measure Fitness).real {h} ≤ η}
      linarith [hnB.le, hη_small, hnM]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    calc μ.real (A n) ≤ γ / 4 + γ / 4 + γ / 4 := hA_le
      _ < γ := by linarith
  have hof_tend : Tendsto (fun n ↦ ENNReal.ofReal (μ.real (A n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hof_tend (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub_lp : {ω | ε ≤ ‖(fun ω' ↦ levyProkhorovDist
      (RandomForwardSeq β Q P₀ n ω' : Measure Fitness)
      (P' n ω' : Measure Fitness) - (0 : Ω → ℝ) ω') ω‖} ⊆ Gᶜ ∪ A n := by
    intro ω hω
    by_cases hωG : ω ∈ G
    · right
      refine ⟨hωG, ?_⟩
      by_contra hnotD
      simp only [Set.mem_ofPred_eq, not_le] at hnotD
      have hP₀_ne0 : P₀ ω ≠ diracLaw 0 := fun h0 ↦
        hh_ne (by rw [← hωG.1, h0, supSupport_diracLaw])
      have hcomp_n := forwardSeq_compLtOrder (fun m ↦ β m ω) Q hQ0 hQh (fun m ↦ hβ_lt m ω)
        (P₀ := P₀ ω) (P'₀ := diracLaw h)
        hωG.1.le hP₀_ne0 compLtOrder_diracLaw_here n
      have hsupp_P := supSupport_forwardSeq_le (fun m ↦ β m ω) Q (P₀ ω) hQh hωG.1.le
        (fun m ↦ hβ_lt m ω) n
      have hsupp_P' := supSupport_forwardSeq_le (fun m ↦ β m ω) Q (diracLaw h) hQh
        (supSupport_diracLaw (x := h)).le (fun m ↦ hβ_lt m ω) n
      have hlp_nn : 0 ≤ levyProkhorovDist (RandomForwardSeq β Q P₀ n ω : Measure Fitness)
          (P' n ω : Measure Fitness) := ENNReal.toReal_nonneg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg hlp_nn] at hω
      dsimp only [P', RandomForwardSeq_def] at hnotD hω
      have hlp_le := levyProkhorovDist_le_of_compLtOrder_of_distFunc_sub_le (ε := 2 * δ)
        hsupp_P hsupp_P' hcomp_n (by positivity) hqh hhq (by linarith)
      linarith
    · exact Or.inl hωG
  calc μ {ω | ε ≤ ‖(fun ω' ↦ levyProkhorovDist
          (RandomForwardSeq β Q P₀ n ω' : Measure Fitness)
          (P' n ω' : Measure Fitness) - (0 : Ω → ℝ) ω') ω‖}
      ≤ μ (Gᶜ ∪ A n) := measure_mono hsub_lp
    _ ≤ μ Gᶜ + μ (A n) := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real (A n)) := by
        rw [hGc_null, zero_add, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (A n))]


end Papers.arxiv_2001_07033
