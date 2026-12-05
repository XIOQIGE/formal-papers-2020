module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline,
   "Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation
   Policies: An Analytical Model and Comparison", arXiv:2012.02392,
   https://arxiv.org/abs/2012.02392. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2012_02392.DiscreteRenewal
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Probability.HasLaw

/-!
# Replenishment Cycle Stopping Time and Wald Identities (`arXiv:2012.02392`, Section 3.2.1)

Formalizes the replenishment cycle count `K_H` as a stopping time with respect to the i.i.d.
consolidation-cycle demand sequence `{N_j}`, its tail distribution (Eq. 7 `KH`), expected cycle
count `𝔼[K_H] = M_{G_H}(Q_H)` (Eq. 9 `eq:EK`), and Wald's first identity for replenishment demand
(Eq. 8 `eq:replenishment cycle`) from Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `replenishCycleCount`, `replenishStoppingTime`: number of consolidation cycles `K_H` per
  replenishment cycle and its `WithTop ℕ`-valued stopping time.
* `ae_le_replenishCycleCount_iff`, `probReal_le_replenishCycleCount`: tail distribution
  `P(K_H ≥ k) = G_H^{(k-1)}(Q_H)` for `1 ≤ k`.
* `integral_replenishCycleCount_eq`: `𝔼[K_H] = M_{G_H}(Q_H)`.
* `integral_replenishDemand_eq`: `𝔼[∑_{j=1}^{K_H} N_j] = M_{G_H}(Q_H) 𝔼[Y_{q_H}]`.

## Source correspondence

* Eq. (7) (`KH`, `main.tex:323–325`): `replenishCycleCount`, `replenishStoppingTime`.
* Eq. (8) (`eq:replenishment cycle`, `main.tex:341`): `integral_replenishDemand_eq`.
* Eq. (9) (`eq:EK`, `main.tex:346–355`): `ae_le_replenishCycleCount_iff`,
  `probReal_le_replenishCycleCount`, `integral_replenishCycleCount_eq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

@[expose] public section

/-! ### Replenishment Cycle Count `K_H` and Wald's Identity (Eqs. 7–9) -/

/-- Number of shipment consolidation cycles `K_H = min {k ≥ 1 : ∑_{j=1}^k N_j > Q_H}` within one
replenishment cycle. -/
noncomputable def replenishCycleCount {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ) (ω : Ω) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}

theorem replenishCycleCount_def {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ) (ω : Ω) :
    replenishCycleCount N_seq QH ω =
      sInf {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω} :=
  rfl

/-- `WithTop ℕ`-valued stopping time version of `K_H` adapted to `prefixFiltration`. -/
noncomputable def replenishStoppingTime {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ) (ω : Ω) :
    WithTop ℕ :=
  by
    classical
    exact if h : ∃ k : ℕ, 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω then
      WithTop.some (Nat.find h)
    else ⊤

theorem replenishStoppingTime_def {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ) (ω : Ω) :
    replenishStoppingTime N_seq QH ω =
      by
        classical
        exact if h : ∃ k : ℕ, 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω then
          WithTop.some (Nat.find h)
        else ⊤ :=
  rfl

/-- When the partial demand exceeds `Q_H` at some index, `replenishStoppingTime` equals
`WithTop.some (replenishCycleCount N_seq QH ω)`. -/
theorem replenishStoppingTime_eq_coe_of_exists {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ)
    {ω : Ω} (h : ∃ k : ℕ, 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω) :
    replenishStoppingTime N_seq QH ω = WithTop.some (replenishCycleCount N_seq QH ω) := by
  classical
  simp only [replenishStoppingTime, dite_eq_left_of_eq_true (eq_true h), replenishCycleCount_def]
  congr 1
  refine le_antisymm ?_ ?_
  · exact Nat.find_min' h
      (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}) h)
  · exact Nat.sInf_le (Nat.find_spec h)

/-- Characterization `k < replenishStoppingTime` iff partial sums up to `k` remain `≤ Q_H`. -/
theorem lt_replenishStoppingTime_iff {Ω : Type*} (N_seq : ℕ → Ω → ℕ) (QH : ℕ) (ω : Ω)
    (k : ℕ) :
    WithTop.some k < replenishStoppingTime N_seq QH ω ↔
      ∑ j ∈ Finset.range k, N_seq j ω ≤ QH := by
  classical
  simp only [replenishStoppingTime]
  split_ifs with h
  · rw [WithTop.coe_lt_coe]
    constructor
    · intro hk
      by_contra hgt
      push Not at hgt
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hgt
        | succ m => omega
      exact not_lt_of_ge (Nat.find_min' h ⟨hk1, hgt⟩) hk
    · intro hle
      by_contra hle'
      push Not at hle'
      obtain ⟨_, hgt⟩ := Nat.find_spec h
      have hsum_le : ∑ j ∈ Finset.range (Nat.find h), N_seq j ω ≤
          ∑ j ∈ Finset.range k, N_seq j ω :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hle')
      omega
  · push Not at h
    simp only [WithTop.coe_lt_top, true_iff]
    cases k with
    | zero => simp
    | succ m => exact h (m + 1) (by omega)

private lemma isStoppingTime_replenishStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (N_seq : ℕ → Ω → ℕ) (hN : ∀ j, Measurable (N_seq j)) (QH : ℕ) :
    IsStoppingTime
      (prefixFiltration (fun j ω ↦ (N_seq j ω : ℝ)) (fun j ↦ measurable_from_nat.comp (hN j)))
      (replenishStoppingTime N_seq QH) := by
  let ℱ := prefixFiltration (fun j ω ↦ (N_seq j ω : ℝ))
    (fun j ↦ measurable_from_nat.comp (hN j))
  intro n
  cases n with
  | zero =>
    have hempty : {ω : Ω | replenishStoppingTime N_seq QH ω ≤ WithTop.some 0} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (lt_replenishStoppingTime_iff N_seq QH ω 0).mpr (by simp)
    change MeasurableSet[ℱ 0] {ω : Ω | replenishStoppingTime N_seq QH ω ≤ WithTop.some 0}
    rw [hempty]
    exact @MeasurableSet.empty Ω (ℱ 0)
  | succ n =>
    have hset : {ω : Ω | replenishStoppingTime N_seq QH ω ≤ WithTop.some (n + 1)} =
        {ω : Ω | (QH : ℝ) < ∑ j ∈ Finset.range (n + 1), (N_seq j ω : ℝ)} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [← not_lt, lt_replenishStoppingTime_iff, not_le]
      exact_mod_cast Iff.rfl
    change MeasurableSet[ℱ (n + 1)]
      {ω : Ω | replenishStoppingTime N_seq QH ω ≤ WithTop.some (n + 1)}
    rw [hset]
    have hmeas : Measurable[ℱ (n + 1)]
        (fun ω ↦ ∑ j ∈ Finset.range (n + 1), (N_seq j ω : ℝ)) := by
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      exact measurable_prefixFiltration_of_lt _ _ (Finset.mem_range.mp hj)
    let : MeasurableSpace Ω := ℱ (n + 1)
    exact measurableSet_lt measurable_const hmeas

/-- Distribution of the `m`-fold partial sum `∑_{j=0}^{m-1} N_j` equals `truncPoissonConvPMF`. -/
theorem measureReal_partialSum_eq_convPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {μ : ℝ≥0} {qH : ℕ}
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure μ).map (fun x ↦ min x qH)) P)
    (m i : ℕ) :
    P.real {ω | ∑ j ∈ Finset.range m, N_seq j ω = i} = truncPoissonConvPMF μ qH m i := by
  induction m generalizing i with
  | zero =>
    rw [truncPoissonConvPMF_zero]
    split_ifs with hi
    · subst hi
      have huniv : {ω : Ω | ∑ j ∈ Finset.range 0, N_seq j ω = 0} = Set.univ := by ext; simp
      rw [huniv, probReal_univ]
    · have hempty : {ω : Ω | ∑ j ∈ Finset.range 0, N_seq j ω = i} = ∅ := by
        ext
        simp [Ne.symm hi]
      rw [hempty, measureReal_empty]
  | succ m ih =>
    rw [truncPoissonConvPMF_succ]
    have hunion : {ω : Ω | ∑ j ∈ Finset.range (m + 1), N_seq j ω = i} =
        ⋃ j ∈ Finset.range (i + 1),
          ({ω : Ω | ∑ r ∈ Finset.range m, N_seq r ω = j} ∩ {ω : Ω | N_seq m ω = i - j}) := by
      ext ω
      simp only [Finset.sum_range_succ, mem_ofPred_eq, Finset.mem_range, mem_iUnion, mem_inter_iff,
        exists_prop]
      constructor
      · intro h
        exact ⟨∑ r ∈ Finset.range m, N_seq r ω, by omega, rfl, by omega⟩
      · rintro ⟨j, _, hj1, hj2⟩
        omega
    have hdisj : (Finset.range (i + 1) : Set ℕ).PairwiseDisjoint fun j ↦
        ({ω : Ω | ∑ r ∈ Finset.range m, N_seq r ω = j} ∩ {ω : Ω | N_seq m ω = i - j}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωa hωb
      exact hab (hωa.1.symm.trans hωb.1)
    have hmeas_sum : Measurable (fun ω ↦ ∑ r ∈ Finset.range m, N_seq r ω) :=
      Finset.measurable_sum _ fun r _ ↦ hN r
    have hind : IndepFun (fun ω ↦ ∑ r ∈ Finset.range m, N_seq r ω) (N_seq m) P := by
      have hfin := hindep.indepFun_finset (Finset.range m) {m}
        (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hN
      have h1 : (fun ω ↦ ∑ r ∈ Finset.range m, N_seq r ω) =
          (fun f : Finset.range m → ℕ ↦ ∑ r : Finset.range m, f r) ∘
            (fun ω (r : Finset.range m) ↦ N_seq r ω) := by
        ext ω
        exact (Finset.sum_coe_sort (Finset.range m) fun r ↦ N_seq r ω).symm
      have h2 : N_seq m =
          (fun f : ({m} : Finset ℕ) → ℕ ↦ f ⟨m, Finset.mem_singleton_self m⟩) ∘
            (fun ω (r : ({m} : Finset ℕ)) ↦ N_seq r ω) := rfl
      rw [h1, h2]
      exact hfin.comp
        (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
        (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
    rw [hunion, measureReal_biUnion_finset hdisj fun j _ ↦
      (hmeas_sum (measurableSet_singleton j)).inter ((hN m) (measurableSet_singleton (i - j)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpre1 : (fun ω ↦ ∑ r ∈ Finset.range m, N_seq r ω) ⁻¹' {j} =
        {ω | ∑ r ∈ Finset.range m, N_seq r ω = j} := rfl
    have hpre2 : (N_seq m) ⁻¹' {i - j} = {ω | N_seq m ω = i - j} := rfl
    have hprob := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) {j} {i - j}
      (measurableSet_singleton j) (measurableSet_singleton (i - j))
    have hreal : P.real ({ω | ∑ r ∈ Finset.range m, N_seq r ω = j} ∩ {ω | N_seq m ω = i - j}) =
        P.real {ω | ∑ r ∈ Finset.range m, N_seq r ω = j} * P.real {ω | N_seq m ω = i - j} := by
      simpa only [measureReal_def, hpre1, hpre2, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal hprob
    rw [hreal, ih j]
    congr 1
    rw [(hlaw m).measureReal_eq (p := fun y : ℕ ↦ y = i - j) .of_discrete, measureReal_def]
    have hmap : ((poissonMeasure μ).map (fun x ↦ min x qH)) {x | x = i - j} =
        (poissonMeasure μ) {x | min x qH = i - j} :=
      Measure.map_apply (measurable_of_countable _) .of_discrete
    rw [hmap, ← measureReal_def]
    rfl

private lemma measureReal_partialSum_le_eq_convCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {μ : ℝ≥0} {qH : ℕ}
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure μ).map (fun x ↦ min x qH)) P)
    (m QH : ℕ) :
    P.real {ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH} = truncPoissonConvCDF μ qH m QH := by
  rw [truncPoissonConvCDF_def]
  have hunion : {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH} =
      ⋃ i ∈ Finset.range (QH + 1), {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω = i} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_range, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨∑ j ∈ Finset.range m, N_seq j ω, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨_, hi, hEq⟩ ↦ hEq ▸ Nat.lt_succ_iff.mp hi⟩
  have hdisj : (Finset.range (QH + 1) : Set ℕ).PairwiseDisjoint fun i ↦
      {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω = i} := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωa hωb
    exact hab (hωa.symm.trans hωb)
  have hmeas_sum : Measurable (fun ω ↦ ∑ j ∈ Finset.range m, N_seq j ω) :=
    Finset.measurable_sum _ fun j _ ↦ hN j
  rw [hunion, measureReal_biUnion_finset hdisj fun i _ ↦ hmeas_sum (measurableSet_singleton i)]
  exact Finset.sum_congr rfl fun i _ ↦ measureReal_partialSum_eq_convPMF hN hindep hlaw m i

/-- Almost surely there exists an integer `k ≥ 1` where cumulative demand exceeds `Q_H`. -/
theorem ae_exists_partialSum_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω := by
  rw [ae_iff]
  have hcompl : {ω : Ω | ¬ ∃ k : ℕ, 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω} =
      ⋂ m : ℕ, {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH} := by
    ext ω
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt, mem_iInter]
    constructor
    · intro h m
      cases m with
      | zero => simp
      | succ m => exact h (m + 1) (by omega)
    · intro h k hk
      exact h k
  rw [hcompl]
  have hμ : 0 < rate * TH := mul_pos hr hTH
  have htend : Tendsto (fun m : ℕ ↦ P {ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH}) atTop (𝓝 0) := by
    have h0 := (summable_truncPoissonConvCDF hμ hqH QH).tendsto_atTop_zero
    have hofReal := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun m ↦ ?_
    rw [← measureReal_partialSum_le_eq_convCDF hN hindep hlaw m QH, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hanti : Antitone (fun m : ℕ ↦ {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH}) := by
    intro a b hab ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hab)).trans hω
  have hmeas : ∀ m : ℕ, MeasurableSet {ω : Ω | ∑ j ∈ Finset.range m, N_seq j ω ≤ QH} := fun m ↦
    (Finset.measurable_sum _ fun j _ ↦ hN j) (measurableSet_Iic)
  have htend_iInter := tendsto_measure_iInter_atTop (μ := P)
    (fun m ↦ (hmeas m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  exact tendsto_nhds_unique htend_iInter htend

/-- Almost-sure equivalence `{K_H ≥ k} ↔ {∑_{j=1}^{k-1} N_j ≤ Q_H}` for `1 ≤ k`. -/
theorem ae_le_replenishCycleCount_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    ∀ᵐ ω ∂P, ∀ {k : ℕ}, 1 ≤ k →
      (k ≤ replenishCycleCount N_seq QH ω ↔ ∑ j ∈ Finset.range (k - 1), N_seq j ω ≤ QH) := by
  filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω k hk
  have hcoe := replenishStoppingTime_eq_coe_of_exists N_seq QH hω
  have hlt := lt_replenishStoppingTime_iff N_seq QH ω (k - 1)
  rw [hcoe, WithTop.coe_lt_coe] at hlt
  omega

/-- Tail distribution `P(K_H ≥ k) = G_H^{(k-1)}(Q_H)` for `1 ≤ k`. -/
theorem probReal_le_replenishCycleCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | k ≤ replenishCycleCount N_seq QH ω} =
      truncPoissonConvCDF (rate * TH) qH (k - 1) QH := by
  rw [← measureReal_partialSum_le_eq_convCDF hN hindep hlaw (k - 1) QH]
  refine measureReal_congr ?_
  filter_upwards [ae_le_replenishCycleCount_iff hN hindep hr hTH hqH hlaw QH] with ω hω
  exact hω hk

private lemma lintegral_replenishStoppingTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    ∫⁻ ω, ENat.toENNReal (replenishStoppingTime N_seq QH ω) ∂P =
      ENNReal.ofReal (truncRenewalFunc (rate * TH) qH QH) := by
  have hstop := isStoppingTime_replenishStoppingTime N_seq hN QH
  rw [lintegral_toENNReal_eq_tsum_measure_gt P hstop.measurable']
  have hμ : 0 < rate * TH := mul_pos hr hTH
  have hsum := summable_truncPoissonConvCDF hμ hqH QH
  rw [truncRenewalFunc_def,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ truncPoissonConvCDF_nonneg _ _ k QH) hsum]
  refine tsum_congr fun k ↦ ?_
  have hset : {ω : Ω | WithTop.some k < replenishStoppingTime N_seq QH ω} =
      {ω : Ω | ∑ j ∈ Finset.range k, N_seq j ω ≤ QH} := by
    ext ω
    exact lt_replenishStoppingTime_iff N_seq QH ω k
  change P {ω : Ω | WithTop.some k < replenishStoppingTime N_seq QH ω} =
    ENNReal.ofReal (truncPoissonConvCDF (rate * TH) qH k QH)
  rw [hset, ← measureReal_partialSum_le_eq_convCDF hN hindep hlaw k QH, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Expected number of consolidation cycles per replenishment cycle `𝔼[K_H] = M_{G_H}(Q_H)`. -/
theorem integral_replenishCycleCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    ∫ ω, (replenishCycleCount N_seq QH ω : ℝ) ∂P = truncRenewalFunc (rate * TH) qH QH := by
  have hlint := lintegral_replenishStoppingTime_eq hN hindep hr hTH hqH hlaw QH
  have hae : (fun ω ↦ (replenishCycleCount N_seq QH ω : ℝ)) =ᵐ[P]
      fun ω ↦ (ENat.toENNReal (replenishStoppingTime N_seq QH ω)).toReal := by
    filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω
    rw [replenishStoppingTime_eq_coe_of_exists N_seq QH hω]
    have hval : (ENat.toENNReal (WithTop.some (replenishCycleCount N_seq QH ω))).toReal =
        (replenishCycleCount N_seq QH ω : ℝ) := by
      have hset : {k : ℕ | (k : WithTop ℕ) < WithTop.some (replenishCycleCount N_seq QH ω)} =
          {k : ℕ | k < replenishCycleCount N_seq QH ω} :=
        Set.ext fun _ ↦ WithTop.coe_lt_coe
      rw [MeasureTheory.enat_toENNReal_eq_encard_Iio, hset, Set.Nat.encard_range,
        ENat.toENNReal_coe, ENNReal.toReal_natCast]
    exact hval.symm
  have hmeas_to : Measurable (fun ω ↦ ENat.toENNReal (replenishStoppingTime N_seq QH ω)) :=
    (measurable_of_countable (fun x : WithTop ℕ ↦ ENat.toENNReal x)).comp
      (isStoppingTime_replenishStoppingTime N_seq hN QH).measurable'
  rw [integral_congr_ae hae, integral_toReal hmeas_to.aemeasurable (ae_lt_top hmeas_to (by
    rw [hlint]; exact ENNReal.ofReal_ne_top)), hlint,
    ENNReal.toReal_ofReal (truncRenewalFunc_nonneg (rate * TH) qH QH)]

private lemma integrable_natCast_of_hasLaw_truncPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℕ} (hYm : Measurable Y) {μ : ℝ≥0} {q : ℕ}
    (hY : HasLaw Y ((poissonMeasure μ).map (fun x ↦ min x q)) P) :
    Integrable (fun ω ↦ (Y ω : ℝ)) P := by
  refine Integrable.of_bound (measurable_from_nat.comp hYm).aestronglyMeasurable (q : ℝ) ?_
  have hae_le : ∀ᵐ ω ∂P, Y ω ≤ q := by
    rw [hY.ae_iff (p := fun y : ℕ ↦ y ≤ q) (measurable_of_countable _),
      ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
    exact Eventually.of_forall fun x ↦ Nat.min_le_right x q
  filter_upwards [hae_le] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

/-- Integrability of the total demand `∑_{j=0}^{K_H - 1} N_j` accumulated over a replenishment
cycle. -/
theorem integrable_replenishDemand_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    Integrable
      (fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ)) P := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ (N_seq j ω : ℝ)
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ n ↦ (n : ℝ)) fun _ ↦ measurable_from_nat
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ((hlaw j).identDistrib (hlaw 0)).comp measurable_from_nat
  have hX0 : Integrable (X 0) P :=
    integrable_natCast_of_hasLaw_truncPoisson (hN 0) (hlaw 0)
  have hlint := lintegral_replenishStoppingTime_eq hN hindep hr hTH hqH hlaw QH
  have hint_stop := integrable_stoppedValue_partialSumProcess_of_iIndepFun
    (fun j ↦ measurable_from_nat.comp (hN j)) hindepX hident hX0
    (isStoppingTime_replenishStoppingTime N_seq hN QH) (by rw [hlint]; exact ENNReal.ofReal_ne_top)
  refine hint_stop.congr ?_
  filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω
  change partialSumProcess X (replenishStoppingTime N_seq QH ω).untopA ω =
    partialSumProcess X (replenishCycleCount N_seq QH ω) ω
  rw [replenishStoppingTime_eq_coe_of_exists N_seq QH hω]
  rfl

private lemma integral_natCast_of_hasLaw_truncPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℕ} {μ : ℝ≥0} {q : ℕ}
    (hY : HasLaw Y ((poissonMeasure μ).map (fun x ↦ min x q)) P) :
    ∫ ω, (Y ω : ℝ) ∂P = truncPoissonMean μ q := by
  have hcomp := hY.integral_comp (f := fun x : ℕ ↦ (x : ℝ)) measurable_from_nat.aestronglyMeasurable
  change ∫ ω, (Y ω : ℝ) ∂P = ∫ x, (x : ℝ) ∂((poissonMeasure μ).map (fun x ↦ min x q)) at hcomp
  rw [hcomp, integral_map (by fun_prop) measurable_from_nat.aestronglyMeasurable,
    truncPoissonMean_def, truncPoissonFallingMoment_def]
  simp

/-- Wald's first identity for replenishment demand:
`𝔼[∑_{j=1}^{K_H} N_j] = M_{G_H}(Q_H) 𝔼[Y_{q_H}]`. -/
theorem integral_replenishDemand_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ)) ∂P =
      truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ (N_seq j ω : ℝ)
  have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_from_nat.comp (hN j)
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ n ↦ (n : ℝ)) fun _ ↦ measurable_from_nat
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ((hlaw j).identDistrib (hlaw 0)).comp measurable_from_nat
  have hX0_int : Integrable (X 0) P :=
    integrable_natCast_of_hasLaw_truncPoisson (hN 0) (hlaw 0)
  have hstop := isStoppingTime_replenishStoppingTime N_seq hN QH
  have hlint := lintegral_replenishStoppingTime_eq hN hindep hr hTH hqH hlaw QH
  have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindepX hident hX0_int
    hstop (by rw [hlint]; exact ENNReal.ofReal_ne_top)
  have hae : (fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ)) =ᵐ[P]
      stoppedValue (partialSumProcess X) (replenishStoppingTime N_seq QH) := by
    filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω
    change partialSumProcess X (replenishCycleCount N_seq QH ω) ω =
      partialSumProcess X (replenishStoppingTime N_seq QH ω).untopA ω
    rw [replenishStoppingTime_eq_coe_of_exists N_seq QH hω]
    rfl
  rw [integral_congr_ae hae, hwald, integral_natCast_of_hasLaw_truncPoisson (hlaw 0),
    hlint, ENNReal.toReal_ofReal (truncRenewalFunc_nonneg (rate * TH) qH QH),
    mul_comm]

end

end Papers.arxiv_2012_02392
