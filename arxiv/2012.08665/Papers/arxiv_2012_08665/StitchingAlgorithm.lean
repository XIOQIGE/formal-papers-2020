module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Generating from the Strauss
   Process using stitching", arXiv:2012.08665 (v1), https://arxiv.org/abs/2012.08665. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.ProductMeasure

/-!
# Generic Stream Stopping, Acceptance–Rejection `AR`, and Lemma 1

Formalization of Section 2 (lines 118–163 of `draft-svmult.tex`) of
Mark Huber, *Generating from the Strauss Process using stitching* (`arXiv:2012.08665v1`).

## Main declarations

- Generic i.i.d. stream stopping engine: `streamMeasureOf`, `streamStopCount`, `streamOutput`,
  `streamTotalCost`, `ae_streamTerminates`, `streamStopCount_real_pmf`,
  `integrable_streamStopCount`, `integral_streamStopCount`, `map_streamOutput`,
  `stream_local_correct`, `integrable_and_integral_streamTotalCost`.
- General acceptance–rejection `AR(h, μ, S)` and Lemma 1 (lines 120–163): `arTrialMeasure`,
  `arAcceptEvent`, `arStreamMeasure`, `arCallCount`, `arOutput`, `arTrialMeasure_real_accept_eq`,
  `cond_arTrialMeasure_map_fst`, `ae_terminates_ar`, `arCallCount_pmf`, `integrable_arCallCount`,
  `integral_arCallCount_eq_inv`, `ar_local_correct`, `ar_local_correct_real`,
  `map_arOutput_arStreamMeasure`.

## Source correspondence

- `draft-svmult.tex` (Section 2, lines 118–163):
  - Lines 120–139 (`AR(h, μ, S)`): `arTrialMeasure`, `arAcceptEvent`, `arStreamMeasure`,
    `arCallCount`, `arOutput`, `ae_terminates_ar`, `arCallCount_pmf`, `integral_arCallCount_eq_inv`,
    `map_arOutput_arStreamMeasure`.
  - Lines 140–163 (Lemma 1, one-step local correctness / FTPS oracle invariance):
    `stream_local_correct`, `ar_local_correct`, `ar_local_correct_real`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_08665

/-! ### 1. Generic i.i.d. stream stopping engine -/

section StreamStopping

/-- Product law of an i.i.d. sequence of trials drawn from `P`. -/
def streamMeasureOf {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) : Measure (ℕ → Step) :=
  Measure.infinitePi fun _ : ℕ ↦ P

theorem streamMeasureOf_def {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) : streamMeasureOf P = Measure.infinitePi fun _ : ℕ ↦ P := rfl

instance instIsProbabilityMeasureStreamMeasureOf {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (streamMeasureOf P) := by
  rw [streamMeasureOf_def]; infer_instance

/-- First hitting trial count `inf {k | s k ∈ Acc} + 1` (or `0` on the null never-hitting set). -/
def streamStopCount {Step : Type*} (Acc : Set Step) (s : ℕ → Step) : ℕ := by
  classical
  exact if hex : ∃ k : ℕ, s k ∈ Acc then Nat.find hex + 1 else 0

/-- Output extracted from the first trial in `s` that lands in `Acc` (or `default` if none). -/
def streamOutput {Step Ω : Type*} (Acc : Set Step) (out : Step → Ω) (default : Ω)
    (s : ℕ → Step) : Ω := by
  classical
  exact if hex : ∃ k : ℕ, s k ∈ Acc then out (s (Nat.find hex)) else default

/-- Total step cost accumulated across all trials up to the first acceptance in `Acc`. -/
def streamTotalCost {Step : Type*} (Acc : Set Step) (cost : Step → ℕ)
    (s : ℕ → Step) : ℕ :=
  ∑ j ∈ Finset.range (streamStopCount Acc s), cost (s j)

theorem streamTotalCost_def {Step : Type*} (Acc : Set Step) (cost : Step → ℕ)
    (s : ℕ → Step) :
    streamTotalCost Acc cost s = ∑ j ∈ Finset.range (streamStopCount Acc s), cost (s j) := rfl

private def streamFirstHit {Step : Type*} (Acc : Set Step) (k : ℕ) : Set (ℕ → Step) :=
  {s | (∀ j < k, s j ∉ Acc) ∧ s k ∈ Acc}

private lemma measurableSet_streamFirstHit {Step : Type*} [MeasurableSpace Step]
    {Acc : Set Step} (hAcc : MeasurableSet Acc) (k : ℕ) :
    MeasurableSet (streamFirstHit Acc k) := by
  have heq : streamFirstHit Acc k =
      (⋂ j ∈ Finset.range k, (fun s : ℕ → Step ↦ s j) ⁻¹' Accᶜ) ∩
        ((fun s : ℕ → Step ↦ s k) ⁻¹' Acc) := by
    ext s; simp [streamFirstHit]
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun j _ ↦ hAcc.compl.preimage (measurable_pi_apply j)).inter
    (hAcc.preimage (measurable_pi_apply k))

private lemma pairwise_disjoint_streamFirstHit {Step : Type*} (Acc : Set Step) :
    Pairwise (Function.onFun Disjoint (streamFirstHit Acc)) := by
  intro j k hne; rw [Function.onFun, Set.disjoint_left]; intro s hsj hsk
  wlog hlt : j < k generalizing j k
  · exact this hne.symm hsk hsj (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  exact hsk.1 j hlt hsj.2

private lemma iUnion_streamFirstHit {Step : Type*} (Acc : Set Step) :
    (⋃ k : ℕ, streamFirstHit Acc k) = {s | ∃ k : ℕ, s k ∈ Acc} := by
  classical
  ext s; simp only [mem_iUnion, mem_ofPred_eq, streamFirstHit]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun h ↦ ⟨Nat.find h, fun j hj ↦ Nat.find_min h hj, Nat.find_spec h⟩⟩

private lemma measurableSet_exists_hit {Step : Type*} [MeasurableSpace Step]
    {Acc : Set Step} (hAcc : MeasurableSet Acc) :
    MeasurableSet {s : ℕ → Step | ∃ k : ℕ, s k ∈ Acc} := by
  rw [← iUnion_streamFirstHit]; exact MeasurableSet.iUnion (measurableSet_streamFirstHit hAcc)

private lemma streamStopCount_eq_succ_iff {Step : Type*} (Acc : Set Step) (s : ℕ → Step) (k : ℕ) :
    streamStopCount Acc s = k + 1 ↔ s ∈ streamFirstHit Acc k := by
  classical
  rw [streamStopCount]; by_cases hex : ∃ m : ℕ, s m ∈ Acc
  · rw [dite_eq_left_of_eq_true (eq_true hex), Nat.add_right_cancel_iff, Nat.find_eq_iff hex]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  · rw [dite_eq_right_of_eq_false (eq_false hex)]
    exact ⟨fun h ↦ absurd h (Nat.zero_ne_add_one k), fun hs ↦ absurd ⟨k, hs.2⟩ hex⟩

theorem measurable_streamStopCount {Step : Type*} [MeasurableSpace Step]
    {Acc : Set Step} (hAcc : MeasurableSet Acc) :
    Measurable (streamStopCount Acc) := by
  have hfib : ∀ m : ℕ, MeasurableSet (streamStopCount Acc ⁻¹' {m}) := fun m ↦ by
    cases m with
    | zero =>
      have heq : streamStopCount Acc ⁻¹' {0} = {s : ℕ → Step | ∃ k : ℕ, s k ∈ Acc}ᶜ := by
        classical
        ext s
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, streamStopCount]
        split_ifs with hex <;> simp [hex]
      rw [heq]; exact (measurableSet_exists_hit hAcc).compl
    | succ k =>
      have heq : streamStopCount Acc ⁻¹' {k + 1} = streamFirstHit Acc k := by
        ext s; exact streamStopCount_eq_succ_iff Acc s k
      rw [heq]; exact measurableSet_streamFirstHit hAcc k
  exact measurable_to_countable fun s ↦ hfib (streamStopCount Acc s)

private lemma streamOutput_eq_on_firstHit {Step Ω : Type*} (Acc : Set Step) (out : Step → Ω)
    (default : Ω) {s : ℕ → Step} {k : ℕ} (hs : s ∈ streamFirstHit Acc k) :
    streamOutput Acc out default s = out (s k) := by
  classical
  have hex : ∃ m : ℕ, s m ∈ Acc := ⟨k, hs.2⟩
  rw [streamOutput, dite_eq_left_of_eq_true (eq_true hex),
    (Nat.find_eq_iff hex).mpr ⟨hs.2, hs.1⟩]

theorem measurable_streamOutput {Step Ω : Type*} [MeasurableSpace Step]
    [MeasurableSpace Ω] {Acc : Set Step} (hAcc : MeasurableSet Acc) {out : Step → Ω}
    (hout : Measurable out) (default : Ω) :
    Measurable (streamOutput Acc out default) := by
  classical
  intro B hB
  have hpre : streamOutput Acc out default ⁻¹' B =
      (⋃ k : ℕ, streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ out (s k)) ⁻¹' B) ∪
        ((⋃ k : ℕ, streamFirstHit Acc k)ᶜ ∩
          (if default ∈ B then (univ : Set (ℕ → Step)) else ∅)) := by
    ext s; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hterm : ∃ k : ℕ, s k ∈ Acc
    · have hU : s ∈ ⋃ k : ℕ, streamFirstHit Acc k := (iUnion_streamFirstHit Acc).symm ▸ hterm
      obtain ⟨k, hk⟩ := mem_iUnion.mp hU
      refine ⟨fun hsB ↦ Or.inl (mem_iUnion.mpr ⟨k, hk, ?_⟩), fun h ↦ h.elim (fun hI ↦ ?_)
        fun ⟨hnotU, _⟩ ↦ absurd hU hnotU⟩
      · change out (s k) ∈ B; rwa [← streamOutput_eq_on_firstHit Acc out default hk]
      · obtain ⟨m, hm, _⟩ := mem_iUnion.mp hI
        rwa [streamOutput_eq_on_firstHit Acc out default hm]
    · have hnotU : s ∉ ⋃ k : ℕ, streamFirstHit Acc k :=
        fun hU ↦ hterm ((iUnion_streamFirstHit Acc).subset hU)
      have hout_def : streamOutput Acc out default s = default := by
        rw [streamOutput, dite_eq_right_of_eq_false (eq_false hterm)]
      rw [hout_def]; split_ifs with h0
      · exact ⟨fun _ ↦ Or.inr ⟨hnotU, mem_univ _⟩, fun _ ↦ h0⟩
      · refine ⟨fun h ↦ absurd h h0, fun h ↦ h.elim (fun hI ↦ ?_) fun ⟨_, hemp⟩ ↦ False.elim hemp⟩
        obtain ⟨k, hk, _⟩ := mem_iUnion.mp hI
        exact absurd (mem_iUnion.mpr ⟨k, hk⟩) hnotU
  rw [hpre]
  refine (MeasurableSet.iUnion fun k ↦ (measurableSet_streamFirstHit hAcc k).inter
    ((hout.comp (measurable_pi_apply k)) hB)).union ?_
  have hconst : MeasurableSet (if default ∈ B then (univ : Set (ℕ → Step)) else ∅) := by
    by_cases h0 : default ∈ B <;> simp [h0]
  exact (MeasurableSet.iUnion (fun k ↦ measurableSet_streamFirstHit hAcc k)).compl.inter hconst

theorem measurable_streamTotalCost {Step : Type*} [MeasurableSpace Step]
    {Acc : Set Step} (hAcc : MeasurableSet Acc) {cost : Step → ℕ} (hcost : Measurable cost) :
    Measurable (streamTotalCost Acc cost) := by
  have heq : streamTotalCost Acc cost = fun s ↦
      Finset.sum (Finset.range (streamStopCount Acc s)) (fun j ↦ cost (s j)) := rfl
  rw [heq]
  have hfib : ∀ m : ℕ, MeasurableSet
      ((fun s ↦ ∑ j ∈ Finset.range (streamStopCount Acc s), cost (s j)) ⁻¹' {m}) := fun m ↦ by
    have hpre : (fun s ↦ ∑ j ∈ Finset.range (streamStopCount Acc s), cost (s j)) ⁻¹' {m} =
        ⋃ n : ℕ, {s | streamStopCount Acc s = n} ∩
          {s | ∑ j ∈ Finset.range n, cost (s j) = m} := by
      ext s; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hm ↦ ⟨streamStopCount Acc s, rfl, hm⟩, fun ⟨n, hn, hm⟩ ↦ hn ▸ hm⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun n ↦
      ((measurable_streamStopCount hAcc) (measurableSet_singleton n)).inter ?_
    have hsum : Measurable fun s : ℕ → Step ↦ ∑ j ∈ Finset.range n, cost (s j) :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦ hcost.comp (measurable_pi_apply j)
    exact hsum (measurableSet_singleton m)
  exact measurable_to_countable fun s ↦ hfib _

theorem ae_streamTerminates {Step : Type*} [MeasurableSpace Step]
    {P : Measure Step} [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos_real : 0 < P.real Acc) :
    ∀ᵐ s ∂streamMeasureOf P, ∃ k : ℕ, s k ∈ Acc := by
  rw [Measure.real] at hpos_real
  have hpos : 0 < P Acc := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Acc)]
    exact ENNReal.ofReal_pos.mpr hpos_real
  have hlt : P Accᶜ < 1 := by
    rw [measure_compl hAcc (measure_ne_top P Acc), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have htail (N : ℕ) : streamMeasureOf P {s | ¬ ∃ k : ℕ, s k ∈ Acc} ≤ (P Accᶜ) ^ N := by
    have hsub : {s | ¬ ∃ k : ℕ, s k ∈ Acc} ⊆ (Finset.range N : Set ℕ).pi (fun _ ↦ Accᶜ) :=
      fun s hs k _ hk ↦ hs ⟨k, hk⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [streamMeasureOf, Measure.infinitePi_pi _ (fun _ _ ↦ hAcc.compl),
      Finset.prod_const, Finset.card_range]
  exact ae_iff.mpr (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (Filter.Eventually.of_forall htail)) bot_le)

private lemma streamMeasureOf_firstHit_inter {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    {E : Set Step} (hE : MeasurableSet E) (k : ℕ) :
    streamMeasureOf P (streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' E) =
      (P Accᶜ) ^ k * P (Acc ∩ E) := by
  let t : ℕ → Set Step := fun j ↦ if j < k then Accᶜ else Acc ∩ E
  have hcyl : streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' E =
      (Finset.range (k + 1) : Set ℕ).pi t := by
    ext s; simp only [mem_inter_iff, streamFirstHit, mem_ofPred_eq, mem_preimage, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, t]
    refine ⟨fun ⟨⟨hprev, hk⟩, hE_k⟩ j hj ↦ ?_, fun hpi ↦ ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩⟩
    · split_ifs with hjk
      · exact hprev j hjk
      · obtain rfl : j = k := Nat.le_antisymm hj (not_lt.mp hjk); exact ⟨hk, hE_k⟩
    · have hj' := hpi j hj.le; simp only [hj, ↓reduceIte] at hj'; exact hj'
    · have hk' := hpi k le_rfl; simp only [lt_irrefl, ↓reduceIte] at hk'; exact hk'.1
    · have hk' := hpi k le_rfl; simp only [lt_irrefl, ↓reduceIte] at hk'; exact hk'.2
  have ht_meas : ∀ j ∈ Finset.range (k + 1), MeasurableSet (t j) := fun j _ ↦ by
    dsimp only [t]; split_ifs <;> [exact hAcc.compl; exact hAcc.inter hE]
  have hcongr : ∀ j ∈ Finset.range k, P (t j) = P Accᶜ := fun j hj ↦ by
    simp [t, Finset.mem_range.mp hj]
  have hprod_lt : (∏ j ∈ Finset.range k, P (t j)) = (P Accᶜ) ^ k := by
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
  rw [hcyl, streamMeasureOf, Measure.infinitePi_pi _ ht_meas, Finset.prod_range_succ,
    hprod_lt, show t k = Acc ∩ E by simp [t]]

theorem streamStopCount_real_pmf {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (k : ℕ) :
    (streamMeasureOf P).real {s | streamStopCount Acc s = k + 1} =
      (1 - P.real Acc) ^ k * P.real Acc := by
  have heq : {s : ℕ → Step | streamStopCount Acc s = k + 1} =
      streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' univ := by
    ext s; simp [streamStopCount_eq_succ_iff]
  rw [heq, Measure.real, streamMeasureOf_firstHit_inter P hAcc MeasurableSet.univ k,
    inter_univ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    measure_compl hAcc (measure_ne_top P Acc), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, Measure.real]

end StreamStopping

section StreamStoppingCont

private def streamFailCount {Step : Type*} (Acc : Set Step) (s : ℕ → Step) : ℕ := by
  classical
  exact if hex : ∃ k : ℕ, s k ∈ Acc then Nat.find hex else 0

private lemma measurable_streamFailCount {Step : Type*} [MeasurableSpace Step]
    {Acc : Set Step} (hAcc : MeasurableSet Acc) :
    Measurable (streamFailCount Acc) := by
  have heq : streamFailCount Acc = fun s ↦ streamStopCount Acc s - 1 := by
    classical
    ext s; simp only [streamFailCount, streamStopCount]; split_ifs <;> omega
  rw [heq]; exact (measurable_streamStopCount hAcc).sub measurable_const

private lemma measureReal_le_one_of_prob {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] (A : Set Step) :
    P.real A ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma map_streamFailCount_eq_geometric {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) :
    (streamMeasureOf P).map (streamFailCount Acc) =
      geometricMeasure ⟨P.real Acc, ⟨measureReal_nonneg, measureReal_le_one_of_prob P Acc⟩⟩ := by
  let p : unitInterval := ⟨P.real Acc, ⟨measureReal_nonneg, measureReal_le_one_of_prob P Acc⟩⟩
  have hp : p ≠ 0 := by intro h; rw [Subtype.ext_iff] at h; exact hpos.ne' h
  have hterm : streamMeasureOf P {s | ¬ ∃ k : ℕ, s k ∈ Acc} = 0 :=
    ae_iff.mp (ae_streamTerminates hAcc hpos)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_streamFailCount hAcc) (measurableSet_singleton k)]
  cases k with
  | zero =>
    have hset : streamFailCount Acc ⁻¹' {0} =
        {s | streamStopCount Acc s = 1} ∪ {s | ¬ ∃ m : ℕ, s m ∈ Acc} := by
      classical
      ext s; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq,
        streamFailCount, streamStopCount]
      by_cases hex : ∃ m : ℕ, s m ∈ Acc <;> simp [hex]
    change (streamMeasureOf P) (streamFailCount Acc ⁻¹' {0}) = geometricMeasure p {0}
    have hunion : streamMeasureOf P ({s | streamStopCount Acc s = 1} ∪ {s | ¬ ∃ m : ℕ, s m ∈ Acc}) =
        streamMeasureOf P {s | streamStopCount Acc s = 1} :=
      le_antisymm ((measure_union_le _ _).trans_eq (by rw [hterm, add_zero]))
        (measure_mono subset_union_left)
    rw [hset, hunion, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Measure.real, streamStopCount_real_pmf P hAcc 0, geometricMeasure_singleton hp]
  | succ k =>
    have hset : streamFailCount Acc ⁻¹' {k + 1} = {s | streamStopCount Acc s = (k + 1) + 1} := by
      classical
      ext s; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        streamFailCount, streamStopCount]
      by_cases hex : ∃ m : ℕ, s m ∈ Acc <;> simp [hex]
    change (streamMeasureOf P) (streamFailCount Acc ⁻¹' {k + 1}) = geometricMeasure p {k + 1}
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
      streamStopCount_real_pmf P hAcc (k + 1), geometricMeasure_singleton hp]

theorem integrable_streamStopCount {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) :
    Integrable (fun s ↦ (streamStopCount Acc s : ℝ)) (streamMeasureOf P) := by
  have hmap := map_streamFailCount_eq_geometric P hAcc hpos
  have hint_fail : Integrable (fun s ↦ (streamFailCount Acc s : ℝ)) (streamMeasureOf P) := by
    refine (integrable_map_measure
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
      (measurable_streamFailCount hAcc).aemeasurable).mp ?_
    rw [hmap]; exact TauCeti.Probability.integrable_cast_geometricMeasure
  have hae : (fun s ↦ (streamStopCount Acc s : ℝ)) =ᵐ[streamMeasureOf P]
      fun s ↦ (streamFailCount Acc s : ℝ) + 1 := by
    filter_upwards [ae_streamTerminates hAcc hpos] with s hex
    classical
    simp only [streamStopCount, streamFailCount, dite_eq_left_of_eq_true (eq_true hex),
      Nat.cast_add, Nat.cast_one]
  exact (hint_fail.add (integrable_const 1)).congr hae.symm

theorem integral_streamStopCount {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) :
    ∫ s, (streamStopCount Acc s : ℝ) ∂(streamMeasureOf P) = (P.real Acc)⁻¹ := by
  let p : unitInterval := ⟨P.real Acc, ⟨measureReal_nonneg, measureReal_le_one_of_prob P Acc⟩⟩
  have hp : p ≠ 0 := by intro h; rw [Subtype.ext_iff] at h; exact hpos.ne' h
  have hae : (fun s ↦ (streamStopCount Acc s : ℝ)) =ᵐ[streamMeasureOf P]
      fun s ↦ (streamFailCount Acc s : ℝ) + 1 := by
    filter_upwards [ae_streamTerminates hAcc hpos] with s hex
    classical
    simp only [streamStopCount, streamFailCount, dite_eq_left_of_eq_true (eq_true hex),
      Nat.cast_add, Nat.cast_one]
  rw [integral_congr_ae hae,
    ← integral_map (measurable_streamFailCount hAcc).aemeasurable
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) + 1)).aestronglyMeasurable,
    map_streamFailCount_eq_geometric P hAcc hpos,
    ProbabilityTheory.integral_add_one_geometricMeasure hp, one_div]

theorem map_streamOutput {Step Ω : Type*} [MeasurableSpace Step] [MeasurableSpace Ω]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) {out : Step → Ω} (hout : Measurable out) (default : Ω) :
    (streamMeasureOf P).map (streamOutput Acc out default) = (P[|Acc]).map out := by
  have hPAcc_pos : 0 < P Acc := by
    rw [Measure.real] at hpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Acc)]
    exact ENNReal.ofReal_pos.mpr hpos
  have hPAcc_lt : P Accᶜ < 1 := by
    rw [measure_compl hAcc (measure_ne_top P Acc), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hPAcc_pos.ne'
  ext B hB
  rw [Measure.map_apply (measurable_streamOutput hAcc hout default) hB,
    Measure.map_apply hout hB, cond_apply hAcc]
  have hterm : streamMeasureOf P (⋃ k : ℕ, streamFirstHit Acc k)ᶜ = 0 := by
    rw [iUnion_streamFirstHit]; exact ae_iff.mp (ae_streamTerminates hAcc hpos)
  have hsub2 : (⋃ k : ℕ, streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' (out ⁻¹' B)) ⊆
      streamOutput Acc out default ⁻¹' B := fun s hs ↦ by
    obtain ⟨k, hk, hsB⟩ := mem_iUnion.mp hs
    rw [mem_preimage, streamOutput_eq_on_firstHit Acc out default hk]; exact hsB
  have hpre_eq : streamMeasureOf P (streamOutput Acc out default ⁻¹' B) =
      streamMeasureOf P
        (⋃ k : ℕ, streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' (out ⁻¹' B)) := by
    have hsub : (streamOutput Acc out default ⁻¹' B) \
        (⋃ k : ℕ, streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' (out ⁻¹' B)) ⊆
        (⋃ k : ℕ, streamFirstHit Acc k)ᶜ := fun s hs hU ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hU
      refine hs.2 (mem_iUnion.mpr ⟨k, hk, ?_⟩)
      have hs1 : streamOutput Acc out default s ∈ B := hs.1
      rw [streamOutput_eq_on_firstHit Acc out default hk] at hs1
      exact hs1
    refine le_antisymm ?_ (measure_mono hsub2); rw [← Set.sdiff_union_of_subset hsub2]
    exact (measure_union_le _ _).trans_eq (by rw [measure_mono_null hsub hterm, zero_add])
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' (out ⁻¹' B)) := fun j k hne ↦
    (pairwise_disjoint_streamFirstHit Acc hne).mono inter_subset_left inter_subset_left
  have hmeas_k : ∀ k : ℕ, MeasurableSet
      (streamFirstHit Acc k ∩ (fun s : ℕ → Step ↦ s k) ⁻¹' (out ⁻¹' B)) := fun k ↦
    (measurableSet_streamFirstHit hAcc k).inter ((hout.comp (measurable_pi_apply k)) hB)
  rw [hpre_eq, measure_iUnion hdisj hmeas_k]
  simp_rw [streamMeasureOf_firstHit_inter P hAcc (hout hB)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    measure_compl hAcc (measure_ne_top P Acc), measure_univ,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

theorem stream_local_correct {Step Ω : Type*} [MeasurableSpace Step] [MeasurableSpace Ω]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) {out : Step → Ω} (hout : Measurable out)
    {π : Measure Ω} [IsProbabilityMeasure π] (hπ : π = (P[|Acc]).map out) :
    (P.prod π).map (fun q : Step × Ω ↦ @ite _ (q.1 ∈ Acc) (Classical.propDecidable _)
      (out q.1) q.2) = π := by
  classical
  have hPAcc_pos : 0 < P Acc := by
    rw [Measure.real] at hpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Acc)]
    exact ENNReal.ofReal_pos.mpr hpos
  have hPAcc_ne : P Acc ≠ 0 := hPAcc_pos.ne'
  have hPAcc_top : P Acc ≠ ⊤ := measure_ne_top P Acc
  have hstep_meas : Measurable fun q : Step × Ω ↦ if q.1 ∈ Acc then out q.1 else q.2 :=
    (hout.comp measurable_fst).ite (hAcc.preimage measurable_fst) measurable_snd
  ext B hB
  rw [Measure.map_apply hstep_meas hB]
  have hpre : (fun q : Step × Ω ↦ if q.1 ∈ Acc then out q.1 else q.2) ⁻¹' B =
      ((Acc ∩ out ⁻¹' B) ×ˢ univ) ∪ (Accᶜ ×ˢ B) := by
    ext ⟨x, y⟩; simp only [mem_preimage, mem_union, mem_prod, mem_inter_iff, mem_univ, and_true,
      mem_compl_iff]
    by_cases hx : x ∈ Acc <;> simp [hx]
  have hdisj : Disjoint ((Acc ∩ out ⁻¹' B) ×ˢ (univ : Set Ω)) (Accᶜ ×ˢ B) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨⟨hx, _⟩, _⟩ ⟨hxc, _⟩; exact hxc hx
  rw [hpre, measure_union hdisj (hAcc.compl.prod hB), Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, measure_compl hAcc hPAcc_top, measure_univ, hπ,
    Measure.map_apply hout hB, cond_apply hAcc,
    ENNReal.sub_mul (fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPAcc_ne)
      (measure_ne_top P _)),
    one_mul, ← mul_assoc, ENNReal.mul_inv_cancel hPAcc_ne hPAcc_top, one_mul,
    add_tsub_cancel_of_le (le_mul_of_one_le_left' (ENNReal.one_le_inv.mpr prob_le_one))]

theorem integrable_and_integral_streamTotalCost {Step : Type*} [MeasurableSpace Step]
    (P : Measure Step) [IsProbabilityMeasure P] {Acc : Set Step} (hAcc : MeasurableSet Acc)
    (hpos : 0 < P.real Acc) {cost : Step → ℕ} (hcost : Measurable cost)
    (hint : Integrable (fun x ↦ (cost x : ℝ)) P) :
    Integrable (fun s ↦ (streamTotalCost Acc cost s : ℝ)) (streamMeasureOf P) ∧
      ∫ s, (streamTotalCost Acc cost s : ℝ) ∂(streamMeasureOf P) =
        (P.real Acc)⁻¹ * ∫ x, (cost x : ℝ) ∂P := by
  let μ := streamMeasureOf P
  let E : ℕ → Set (ℕ → Step) := fun j ↦ ⋂ i ∈ Finset.range j, (fun s : ℕ → Step ↦ s i) ⁻¹' Accᶜ
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦
    Finset.measurableSet_biInter _ fun i _ ↦ hAcc.compl.preimage (measurable_pi_apply i)
  have hE_prob : ∀ j : ℕ, μ (E j) = (P Accᶜ) ^ j := fun j ↦ by
    have hpi : E j = (Finset.range j : Set ℕ).pi (fun _ ↦ Accᶜ) := by
      ext s; simp [E, Set.mem_pi]
    rw [hpi]; dsimp only [μ, streamMeasureOf]
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ hAcc.compl), Finset.prod_const, Finset.card_range]
  have hterm : μ {s : ℕ → Step | ∃ k : ℕ, s k ∈ Acc}ᶜ = 0 :=
    ae_iff.mp (ae_streamTerminates hAcc hpos)
  have hlt_ae : ∀ j : ℕ, streamStopCount Acc ⁻¹' Set.Ioi j =ᵐ[μ] E j := fun j ↦ by
    have hdiff : symmDiff (streamStopCount Acc ⁻¹' Set.Ioi j) (E j) ⊆
        {s : ℕ → Step | ∃ k : ℕ, s k ∈ Acc}ᶜ := by
      classical
      intro s hs hterm_s
      simp only [mem_symmDiff, mem_preimage, mem_Ioi, E, mem_iInter, mem_compl_iff] at hs
      have hsc : streamStopCount Acc s = Nat.find hterm_s + 1 := by
        rw [streamStopCount]; exact dite_eq_left hterm_s
      rcases hs with ⟨hlt, hnotE⟩ | ⟨hnlt, hE⟩
      · rw [hsc, Nat.lt_succ_iff] at hlt
        apply hnotE; intro i hi; exact Nat.find_min hterm_s ((Finset.mem_range.mp hi).trans_le hlt)
      · rw [hsc, Nat.lt_succ_iff, not_le] at hE
        exact hnlt (Nat.find hterm_s) (Finset.mem_range.mpr hE) (Nat.find_spec hterm_s)
    exact ae_eq_set.mpr
      ⟨measure_mono_null (fun s hs ↦ hdiff (Set.mem_symmDiff.mpr (Or.inl hs))) hterm,
       measure_mono_null (fun s hs ↦ hdiff (Set.mem_symmDiff.mpr (Or.inr hs))) hterm⟩
  have hindep : ∀ j : ℕ, IndepFun (fun s : ℕ → Step ↦ s j)
      (fun s : ℕ → Step ↦ (Finset.range j : Set ℕ).domRestrict s) μ := fun j ↦ by
    have hdisj : Disjoint ({j} : Set ℕ) (Finset.range j : Set ℕ) := by simp
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ P) hdisj).comp
      (measurable_pi_apply (⟨j, mem_singleton j⟩ : ({j} : Set ℕ))) measurable_id
  have hE_indep : ∀ j : ℕ,
      ∫⁻ s in E j, (cost (s j) : ℝ≥0∞) ∂μ = μ (E j) * ∫⁻ x, (cost x : ℝ≥0∞) ∂P := fun j ↦ by
    let restrictJ : (ℕ → Step) → (↥(Finset.range j) → Step) := (Finset.range j : Set ℕ).domRestrict
    let goodJ : Set (↥(Finset.range j) → Step) := {y | ∀ i, y i ∈ Accᶜ}
    have hE_eq : E j = restrictJ ⁻¹' goodJ := by ext s; simp [E, restrictJ, goodJ]
    have hset_meas : MeasurableSet goodJ := by
      have : goodJ = ⋂ i : ↥(Finset.range j), (fun y ↦ y i) ⁻¹' Accᶜ := by ext y; simp [goodJ]
      rw [this]; exact MeasurableSet.iInter fun i ↦ hAcc.compl.preimage (measurable_pi_apply i)
    rw [hE_eq, ← lintegral_indicator (hset_meas.preimage (Set.measurable_restrict _))]
    have hmul : (fun s : ℕ → Step ↦
          (restrictJ ⁻¹' goodJ).indicator (fun _ ↦ (1 : ℝ≥0∞)) s * (cost (s j) : ℝ≥0∞)) =
        (fun s : ℕ → Step ↦
          (restrictJ ⁻¹' goodJ).indicator (fun s ↦ (cost (s j) : ℝ≥0∞)) s) := by
      ext s; by_cases hs : restrictJ s ∈ goodJ <;> simp [hs]
    rw [← hmul]
    simp_rw [mul_comm ((restrictJ ⁻¹' goodJ).indicator (fun _ ↦ (1 : ℝ≥0∞)) _)]
    let f1 : Step → ℝ≥0∞ := fun x ↦ (cost x : ℝ≥0∞)
    let f2 : (↥(Finset.range j) → Step) → ℝ≥0∞ := fun y ↦ goodJ.indicator (fun _ ↦ (1 : ℝ≥0∞)) y
    have h1 : Measurable f1 :=
      measurable_coe_nnreal_ennreal.comp ((Measurable.of_discrete (f := Nat.cast)).comp hcost)
    have h2 : Measurable f2 := Measurable.indicator measurable_const hset_meas
    have hmap_prod : μ.map (fun s : ℕ → Step ↦ (s j, restrictJ s)) =
        (μ.map (fun s : ℕ → Step ↦ s j)).prod (μ.map restrictJ) :=
      (hindep j).map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
        (Set.measurable_restrict _).aemeasurable
    have hprod_eq : ∫⁻ s : ℕ → Step, f1 (s j) * f2 (restrictJ s) ∂μ =
        ∫⁻ p : Step × (↥(Finset.range j) → Step), f1 p.1 * f2 p.2 ∂
          ((μ.map (fun s : ℕ → Step ↦ s j)).prod (μ.map restrictJ)) := by
      rw [← hmap_prod]
      exact (lintegral_map (f := fun p : Step × (↥(Finset.range j) → Step) ↦ f1 p.1 * f2 p.2)
        (g := fun s : ℕ → Step ↦ (s j, restrictJ s))
        ((h1.comp measurable_fst).mul (h2.comp measurable_snd))
        ((measurable_pi_apply j).prodMk (Set.measurable_restrict _))).symm
    change ∫⁻ s : ℕ → Step, f1 (s j) * f2 (restrictJ s) ∂μ = _
    rw [hprod_eq, lintegral_prod (fun p ↦ f1 p.1 * f2 p.2)
      ((h1.comp measurable_fst).mul (h2.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul _ h2]
    rw [lintegral_mul_const _ h1, mul_comm,
      lintegral_map h2 (Set.measurable_restrict (Finset.range j : Set ℕ))]
    dsimp only [f2, restrictJ]
    have hcomp : (fun a : ℕ → Step ↦ goodJ.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((Finset.range j : Set ℕ).domRestrict a)) =
        ((Finset.range j : Set ℕ).domRestrict ⁻¹' goodJ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext a; by_cases ha : (Finset.range j : Set ℕ).domRestrict a ∈ goodJ <;> simp [ha]
    rw [hcomp,
      lintegral_indicator (hset_meas.preimage (Set.measurable_restrict (Finset.range j : Set ℕ))),
      lintegral_const, Measure.restrict_apply_univ, one_mul, ← hE_eq]
    congr 1
    have hmap_j : μ.map (fun s : ℕ → Step ↦ s j) = P :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) j
    rw [← hmap_j, lintegral_map h1 (measurable_pi_apply j)]
  have hsum_eq : ∀ s : ℕ → Step, (streamTotalCost Acc cost s : ℝ≥0∞) =
      ∑' j : ℕ, (streamStopCount Acc ⁻¹' Set.Ioi j).indicator
        (fun t ↦ (cost (t j) : ℝ≥0∞)) s := by
    intro s
    rw [streamTotalCost, Nat.cast_sum,
      Finset.sum_congr rfl fun j hj ↦
        (Set.indicator_of_mem (s := streamStopCount Acc ⁻¹' Set.Ioi j) (a := s)
          (by simpa [Finset.mem_range] using hj) (fun t ↦ (cost (t j) : ℝ≥0∞))).symm,
      ← tsum_eq_sum (L := SummationFilter.unconditional ℕ)
        (s := Finset.range (streamStopCount Acc s))
        (fun j hj ↦ Set.indicator_of_notMem (s := streamStopCount Acc ⁻¹' Set.Ioi j) (a := s)
          (by simpa [Finset.mem_range] using hj) (fun t ↦ (cost (t j) : ℝ≥0∞)))]
  have hlint_total : ∫⁻ s, (streamTotalCost Acc cost s : ℝ≥0∞) ∂μ =
      (P Acc)⁻¹ * ∫⁻ x, (cost x : ℝ≥0∞) ∂P := by
    simp_rw [hsum_eq]
    have hmeas_j : ∀ j : ℕ, AEMeasurable (fun s : ℕ → Step ↦
        (streamStopCount Acc ⁻¹' Set.Ioi j).indicator (fun s ↦ (cost (s j) : ℝ≥0∞)) s) μ := fun j ↦
      (((measurable_coe_nnreal_ennreal.comp
        ((Measurable.of_discrete (f := Nat.cast)).comp hcost)).comp
        (measurable_pi_apply j)).indicator
        ((measurable_streamStopCount hAcc) measurableSet_Ioi)).aemeasurable
    rw [lintegral_tsum hmeas_j]
    have hterm_j : ∀ j : ℕ, ∫⁻ s, (streamStopCount Acc ⁻¹' Set.Ioi j).indicator
        (fun s ↦ (cost (s j) : ℝ≥0∞)) s ∂μ = (P Accᶜ) ^ j * ∫⁻ x, (cost x : ℝ≥0∞) ∂P := by
      intro j
      rw [lintegral_indicator ((measurable_streamStopCount hAcc) measurableSet_Ioi),
        setLIntegral_congr (hlt_ae j), hE_indep j, hE_prob j]
    simp_rw [hterm_j, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      measure_compl hAcc (measure_ne_top P Acc), measure_univ,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  have hcost_lint_lt : ∫⁻ x, (cost x : ℝ≥0∞) ∂P < ⊤ := by
    have hof : ∀ x : Step, (cost x : ℝ≥0∞) = ENNReal.ofReal (cost x : ℝ) := fun x ↦ by
      rw [ENNReal.ofReal_natCast]
    simp_rw [hof]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hPAcc_pos : 0 < P Acc := by
    rw [Measure.real] at hpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Acc)]
    exact ENNReal.ofReal_pos.mpr hpos
  have htotal_lt : ∫⁻ s, (streamTotalCost Acc cost s : ℝ≥0∞) ∂μ < ⊤ := by
    rw [hlint_total]; exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hPAcc_pos) hcost_lint_lt
  have htotal_meas : Measurable fun s ↦ (streamTotalCost Acc cost s : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_streamTotalCost hAcc hcost)
  have hint_total : Integrable (fun s ↦ (streamTotalCost Acc cost s : ℝ)) μ := by
    refine ⟨htotal_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ s, (‖(streamTotalCost Acc cost s : ℝ)‖ₑ) = (streamTotalCost Acc cost s : ℝ≥0∞) :=
      fun s ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hnorm]; exact htotal_lt
  refine ⟨hint_total, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_total
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  simp_rw [ENNReal.ofReal_natCast] at h1 h2
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _), h1, hlint_total,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← h2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

end StreamStoppingCont

/-! ### 2. General Acceptance–Rejection `AR(h, μ, S)` -/

section GeneralAR

/-- Single-trial joint proposal measure $\mu \otimes \mathrm{Unif}(0, 1)$ for general
acceptance–rejection sampling. -/
def arTrialMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Ω × ℝ) :=
  μ.prod (TauCeti.Probability.uniformMeasure 0 1)

theorem arTrialMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    arTrialMeasure μ = μ.prod (TauCeti.Probability.uniformMeasure 0 1) := rfl

instance instIsProbabilityMeasureArTrialMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (arTrialMeasure μ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [arTrialMeasure_def]; infer_instance

/-- Acceptance event $\{(x, u) \in \Omega \times \mathbb{R} \mid u \le h(x)\}$ for penalty
density $h : \Omega \to \mathbb{R}$. -/
def arAcceptEvent {Ω : Type*} (h : Ω → ℝ) : Set (Ω × ℝ) :=
  {p : Ω × ℝ | p.2 ≤ h p.1}

theorem arAcceptEvent_def {Ω : Type*} (h : Ω → ℝ) :
    arAcceptEvent h = {p : Ω × ℝ | p.2 ≤ h p.1} := rfl

@[simp, grind =]
theorem mem_arAcceptEvent_iff {Ω : Type*} {h : Ω → ℝ} {p : Ω × ℝ} :
    p ∈ arAcceptEvent h ↔ p.2 ≤ h p.1 := Iff.rfl

theorem measurableSet_arAcceptEvent {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℝ}
    (hh : Measurable h) : MeasurableSet (arAcceptEvent h) :=
  measurableSet_le measurable_snd (hh.comp measurable_fst)

/-- Infinite i.i.d. trial stream measure $\bigotimes_{n \in \mathbb{N}} (\mu \otimes
\mathrm{Unif}(0, 1))$. -/
def arStreamMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (ℕ → Ω × ℝ) :=
  streamMeasureOf (arTrialMeasure μ)

theorem arStreamMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    arStreamMeasure μ = Measure.infinitePi fun _ : ℕ ↦ arTrialMeasure μ := rfl

instance instIsProbabilityMeasureArStreamMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (arStreamMeasure μ) := by
  rw [arStreamMeasure]; infer_instance

/-- One-indexed number of proposal draws until the first accepted trial along `s`. -/
def arCallCount {Ω : Type*} (h : Ω → ℝ) (s : ℕ → Ω × ℝ) : ℕ :=
  streamStopCount (arAcceptEvent h) s

theorem arCallCount_def {Ω : Type*} (h : Ω → ℝ) (s : ℕ → Ω × ℝ) :
    arCallCount h s = streamStopCount (arAcceptEvent h) s := rfl

/-- Sample returned by general acceptance–rejection along `s` (falling back to `default` on the
null non-terminating set). -/
def arOutput {Ω : Type*} (default : Ω) (h : Ω → ℝ) (s : ℕ → Ω × ℝ) : Ω :=
  streamOutput (arAcceptEvent h) Prod.fst default s

theorem arOutput_def {Ω : Type*} (default : Ω) (h : Ω → ℝ) (s : ℕ → Ω × ℝ) :
    arOutput default h s = streamOutput (arAcceptEvent h) Prod.fst default s := rfl

private lemma arAcceptEvent_ae_eq_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {h : Ω → ℝ} (hh0 : ∀ ω, 0 ≤ h ω) :
    arAcceptEvent h =ᵐ[arTrialMeasure μ] ProbabilityTheory.rejectionAcceptEvent h 1 := by
  have hunif : ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Set.Ioc (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hprod : ∀ᵐ p ∂(arTrialMeasure μ), p.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [arTrialMeasure_def,
      Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
    exact Filter.Eventually.of_forall fun _ ↦ hunif
  filter_upwards [hprod] with p hp
  simp only [mem_arAcceptEvent_iff, ProbabilityTheory.mem_rejectionAcceptEvent,
    abs_of_nonneg (hh0 p.1), hp.1.le, hp.2, true_and]

private lemma isAERejectionEnvelope_of_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {h : Ω → ℝ} (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    ProbabilityTheory.IsAERejectionEnvelope μ h 1 :=
  ⟨zero_lt_one, Filter.Eventually.of_forall fun ω ↦ by rw [abs_of_nonneg (hh0 ω)]; exact hh1 ω⟩

/-- Single-trial acceptance probability $(\mu \otimes \mathrm{Unif}(0, 1))_{\mathbb{R}}
(\{u \le h(x)\}) = \int h\,\mathrm{d}\mu$. -/
theorem arTrialMeasure_real_accept_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    (arTrialMeasure μ).real (arAcceptEvent h) = ∫ ω, h ω ∂μ := by
  rw [Measure.real, measure_congr (arAcceptEvent_ae_eq_norm μ hh0), ← Measure.real]
  change ProbabilityTheory.rejectionAcceptProb μ h 1 = ∫ ω, h ω ∂μ
  rw [ProbabilityTheory.rejectionAcceptProb_eq hh (isAERejectionEnvelope_of_bounds μ hh0 hh1),
    inv_one, one_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ abs_of_nonneg (hh0 ω))

/-- Conditional on acceptance, the first coordinate of `arTrialMeasure μ` has exact normalized
target law `ProbabilityTheory.rejectionTargetMeasure μ h`. -/
theorem cond_arTrialMeasure_map_fst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    ((arTrialMeasure μ)[|arAcceptEvent h]).map Prod.fst =
      ProbabilityTheory.rejectionTargetMeasure μ h := by
  have hcond : (arTrialMeasure μ)[|arAcceptEvent h] =
      (arTrialMeasure μ)[|ProbabilityTheory.rejectionAcceptEvent h 1] := by
    ext B hB
    rw [cond_apply' hB, cond_apply' hB, measure_congr (arAcceptEvent_ae_eq_norm μ hh0),
      measure_congr ((arAcceptEvent_ae_eq_norm μ hh0).inter Filter.EventuallyEqSet.rfl)]
  rw [hcond]
  change ProbabilityTheory.rejectionAcceptedLaw μ h 1 =
    ProbabilityTheory.rejectionTargetMeasure μ h
  exact ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure hh
    (isAERejectionEnvelope_of_bounds μ hh0 hh1)

/-- Almost-sure finite termination of general acceptance–rejection when
$Z_h = \int h\,\mathrm{d}\mu > 0$. -/
theorem ae_terminates_ar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (hZ : 0 < ∫ ω, h ω ∂μ) :
    ∀ᵐ s ∂arStreamMeasure μ, ∃ k : ℕ, s k ∈ arAcceptEvent h := by
  refine ae_streamTerminates (measurableSet_arAcceptEvent hh) ?_
  rwa [arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- Exact shifted-geometric mass function for the number of calls to general acceptance–rejection:
$\mathbb{P}(N = k + 1) = (1 - Z_h)^k Z_h$. -/
theorem arCallCount_pmf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (k : ℕ) :
    (arStreamMeasure μ).real {s | arCallCount h s = k + 1} =
      (1 - ∫ ω, h ω ∂μ) ^ k * ∫ ω, h ω ∂μ := by
  simp_rw [arCallCount_def]
  rw [arStreamMeasure, streamStopCount_real_pmf _ (measurableSet_arAcceptEvent hh) k,
    arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- Integrability of the call count under `arStreamMeasure μ` when $Z_h > 0$. -/
theorem integrable_arCallCount {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (hZ : 0 < ∫ ω, h ω ∂μ) :
    Integrable (fun s ↦ (arCallCount h s : ℝ)) (arStreamMeasure μ) := by
  refine integrable_streamStopCount _ (measurableSet_arAcceptEvent hh) ?_
  rwa [arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- Exact expected number of calls $\mathbb{E}[N] = Z_h^{-1}$ for general acceptance–rejection
when $Z_h > 0$. -/
theorem integral_arCallCount_eq_inv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (hZ : 0 < ∫ ω, h ω ∂μ) :
    ∫ s, (arCallCount h s : ℝ) ∂(arStreamMeasure μ) = (∫ ω, h ω ∂μ)⁻¹ := by
  simp_rw [arCallCount_def]
  rw [arStreamMeasure, integral_streamStopCount _ (measurableSet_arAcceptEvent hh),
    arTrialMeasure_real_accept_eq μ hh hh0 hh1]
  rwa [arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- One-step local correctness (FTPS oracle invariance) of general acceptance–rejection:
replacing the recursive call with an independent oracle draw from the target law yields the exact
target law. -/
theorem ar_local_correct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (hZ : 0 < ∫ ω, h ω ∂μ) :
    ((arTrialMeasure μ).prod (ProbabilityTheory.rejectionTargetMeasure μ h)).map
        (fun q : (Ω × ℝ) × Ω ↦
          @ite _ (q.1 ∈ arAcceptEvent h) (Classical.propDecidable _) q.1.1 q.2) =
      ProbabilityTheory.rejectionTargetMeasure μ h := by
  have hZ_abs : 0 < ∫ ω, |h ω| ∂μ := by
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ abs_of_nonneg (hh0 ω))]
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ h) :=
    ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure hh
      (isAERejectionEnvelope_of_bounds μ hh0 hh1) hZ_abs
  refine stream_local_correct (arTrialMeasure μ) (measurableSet_arAcceptEvent hh) ?_
    measurable_fst (cond_arTrialMeasure_map_fst μ hh hh0 hh1).symm
  rwa [arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- Set-level one-step local correctness identity $Z_h\,\pi(A) + (1 - Z_h)\,\pi(A) = \pi(A)$. -/
theorem ar_local_correct_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {h : Ω → ℝ}
    (A : Set Ω) :
    (∫ ω, h ω ∂μ) * (ProbabilityTheory.rejectionTargetMeasure μ h).real A +
        (1 - ∫ ω, h ω ∂μ) * (ProbabilityTheory.rejectionTargetMeasure μ h).real A =
      (ProbabilityTheory.rejectionTargetMeasure μ h).real A := by
  ring

/-- Exact output law of general acceptance–rejection: when $Z_h = \int h\,\mathrm{d}\mu > 0$,
`arOutput default h` pushes `arStreamMeasure μ` forward to
`ProbabilityTheory.rejectionTargetMeasure μ h`. -/
theorem map_arOutput_arStreamMeasure {Ω : Type*} [MeasurableSpace Ω] (default : Ω)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) (hZ : 0 < ∫ ω, h ω ∂μ) :
    (arStreamMeasure μ).map (arOutput default h) =
      ProbabilityTheory.rejectionTargetMeasure μ h := by
  have hout_eq : arOutput default h = streamOutput (arAcceptEvent h) Prod.fst default :=
    funext (arOutput_def default h)
  rw [arStreamMeasure, hout_eq,
    map_streamOutput _ (measurableSet_arAcceptEvent hh) ?_ measurable_fst default,
    cond_arTrialMeasure_map_fst μ hh hh0 hh1]
  rwa [arTrialMeasure_real_accept_eq μ hh hh0 hh1]

end GeneralAR

end Papers.arxiv_2012_08665
