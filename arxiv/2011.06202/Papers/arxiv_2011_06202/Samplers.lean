module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs
public import PaperLib.Probability.Distributions.TruncatedLaplace
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.ConditionalProbability

/-!
# Exact Inverse-CDF Samplers (`arXiv:2011.06202v1`, Appendix D)

Formalizes Appendix D (`AppendixSampling.tex:1-86`, Algorithms 8–11) of Tzamos,
Vlatakis-Gkaragkounis, and Zadik (`arXiv:2011.06202v1`): exact transformations pushing forward the
standard uniform distribution `TauCeti.Probability.uniformMeasure 0 1` to uniform, categorical,
truncated exponential, Laplace, and truncated Laplace laws via inverse-CDF sampling.

## Main declarations

* `uniformSampler`, `uniformSampler_map`: affine inverse-CDF sampler for `uniformMeasure a b`.
* `coinPrefixSum`, `categoricalCoinIndex`, `categoricalCoinSampler`, `categoricalCoinIndex_map`,
  `categoricalCoinSampler_map`: prefix-sum categorical coin index and outcome samplers.
* `truncExpMeasure`, `isProbabilityMeasure_truncExpMeasure`, `truncExpMeasure_zero`,
  `cdf_truncExpMeasure_eq`, `truncExpInvCDF`, `truncExpInvCDF_map`: truncated (positive,
  negative, or zero-rate) exponential law on `[a, b]`, its CDF, and its repaired inverse CDF.
* `laplaceInvCDF`, `laplaceInvCDF_map`, `truncLaplaceInvCDF`, `truncLaplaceInvCDF_map`,
  `truncLaplaceInvCDF_symm_map`: repaired Laplace inverse CDF and truncated Laplace inverse CDF
  pushing `uniformMeasure 0 1` forward to `laplaceMeasure μ σ`, `cond (laplaceMeasure μ σ)
  (Icc a b)`, and `truncatedLaplaceMeasure μ σ s`.

## Source correspondence

* `\label{appendix:truncated-sampling}` (`AppendixSampling.tex:1-23`): inverse-CDF principle.
* `\label{sampler:Uniform}` (`AppendixSampling.tex:24-32`): `uniformSampler`, `uniformSampler_map`.
* `\label{sampler:coin}` (`AppendixSampling.tex:33-51`): `coinPrefixSum`, `categoricalCoinIndex`,
  `categoricalCoinSampler`, `categoricalCoinIndex_map`, `categoricalCoinSampler_map`.
* `\label{sampler:Exponential}` (`AppendixSampling.tex:52-68`): `truncExpMeasure`,
  `isProbabilityMeasure_truncExpMeasure`, `truncExpMeasure_zero`, `cdf_truncExpMeasure_eq`,
  `truncExpInvCDF`, `truncExpInvCDF_map`.
* `\label{sampler:Laplace}` (`AppendixSampling.tex:69-86`): `laplaceInvCDF`, `laplaceInvCDF_map`,
  `truncLaplaceInvCDF`, `truncLaplaceInvCDF_map`, `truncLaplaceInvCDF_symm_map`.

## Formalization notes

* `AppendixSampling.tex:60` omits parentheses around `ln(...) - β` in the truncated exponential
  inverse CDF, writing `(1 / α) * ln(...) - β` instead of `(1 / α) * (ln(...) - β)`.
* `AppendixSampling.tex:74` inserts a spurious `1 / σ` factor in front of `exp(-|x - μ| / σ)`
  in the Laplace CDF and writes `ω` for `x`.
* `AppendixSampling.tex:75` writes `+ σ * sign(u - 1 / 2) * ln(1 - 2 * |u - 1 / 2|)` instead of
  `- σ * sign(u - 1 / 2) * ln(1 - 2 * |u - 1 / 2|)` in the Laplace inverse CDF.

We formalize the mathematically repaired formulas here and refute the literal expressions in
`Errata.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Uniform Sampler -/

section UniformSampler

/-- Inverse-CDF affine sampler `u ↦ a + (b - a) * u` mapping `Unif[0, 1]` to `Unif[a, b]`. -/
noncomputable def uniformSampler (a b u : ℝ) : ℝ :=
  a + (b - a) * u

/-- Unfolding formula for `uniformSampler`. -/
lemma uniformSampler_def (a b u : ℝ) :
    uniformSampler a b u = a + (b - a) * u := by
  rw [uniformSampler]

/-- `uniformSampler a b` is measurable. -/
@[fun_prop]
lemma measurable_uniformSampler (a b : ℝ) : Measurable (uniformSampler a b) := by
  have h : uniformSampler a b = fun u ↦ a + (b - a) * u := funext (uniformSampler_def a b)
  rw [h]
  fun_prop

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `uniformSampler a b` yields
`TauCeti.Probability.uniformMeasure a b` whenever `a < b`. -/
theorem uniformSampler_map {a b : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure 0 1).map (uniformSampler a b) =
      TauCeti.Probability.uniformMeasure a b := by
  have h : uniformSampler a b = fun u ↦ a + (b - a) * u := funext (uniformSampler_def a b)
  rw [h]
  exact TauCeti.Probability.map_uniformMeasure_affine hab

end UniformSampler

/-! ### Categorical Coin Sampler -/

section CategoricalCoinSampler

/-- Cumulative probability prefix sum `q_i = ∑_{j < i} p_j` for `i : ℕ`. -/
noncomputable def coinPrefixSum {k : ℕ} (p : Fin k → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i), p j

/-- Unfolding formula for `coinPrefixSum`. -/
lemma coinPrefixSum_def {k : ℕ} (p : Fin k → ℝ) (i : ℕ) :
    coinPrefixSum p i = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i), p j := by
  rw [coinPrefixSum]

/-- At index `0`, `coinPrefixSum` equals `0`. -/
@[simp]
lemma coinPrefixSum_zero {k : ℕ} (p : Fin k → ℝ) : coinPrefixSum p 0 = 0 := by
  rw [coinPrefixSum_def]
  simp

/-- Advancing from `i : Fin k` to `i.1 + 1` adds `p i` to `coinPrefixSum p i.1`. -/
lemma coinPrefixSum_succ_fin {k : ℕ} (p : Fin k → ℝ) (i : Fin k) :
    coinPrefixSum p (i.1 + 1) = coinPrefixSum p i.1 + p i := by
  rw [coinPrefixSum_def, coinPrefixSum_def]
  have hfilter : Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1) := by
    simp
  rw [hfilter, Finset.sum_insert hnot, add_comm]

/-- For `k ≤ i`, `coinPrefixSum p i` equals the total sum `∑ j : Fin k, p j`. -/
lemma coinPrefixSum_of_le {k : ℕ} (p : Fin k → ℝ) {i : ℕ} (hi : k ≤ i) :
    coinPrefixSum p i = ∑ j : Fin k, p j := by
  rw [coinPrefixSum_def]
  have hfilter : Finset.univ.filter (fun j : Fin k ↦ j.1 < i) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le j.2 hi
  rw [hfilter]

/-- When all weights `p j` are nonnegative, `coinPrefixSum p` is monotone. -/
lemma monotone_coinPrefixSum {k : ℕ} {p : Fin k → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Monotone (coinPrefixSum p) := by
  intro m n hmn
  rw [coinPrefixSum_def, coinPrefixSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hp j)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- Categorical index sampler choosing the first `i : Fin k` satisfying
`coinPrefixSum p i.1 ≤ u < coinPrefixSum p (i.1 + 1)`, defaulting to `⟨k - 1, _⟩` when no such
index exists (such as `u = 1` or out-of-range inputs). -/
noncomputable def categoricalCoinIndex {k : ℕ} [NeZero k] (p : Fin k → ℝ) (u : ℝ) : Fin k := by
  classical
  exact if h : ∃ i : Fin k, coinPrefixSum p i.1 ≤ u ∧ u < coinPrefixSum p (i.1 + 1) then
    Fin.find (fun i : Fin k ↦ coinPrefixSum p i.1 ≤ u ∧ u < coinPrefixSum p (i.1 + 1)) h
  else ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩

/-- When no index `i : Fin k` satisfies `coinPrefixSum p i.1 ≤ u < coinPrefixSum p (i.1 + 1)`,
`categoricalCoinIndex p u` defaults to `⟨k - 1, _⟩`. -/
lemma categoricalCoinIndex_of_not_exists {k : ℕ} [NeZero k] (p : Fin k → ℝ) {u : ℝ}
    (h : ¬ ∃ i : Fin k, coinPrefixSum p i.1 ≤ u ∧ u < coinPrefixSum p (i.1 + 1)) :
    categoricalCoinIndex p u = ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩ := by
  classical
  change (if h' : _ then _ else _) = _
  rw [dite_eq_right h]

/-- If `i : Fin k` is the least index with `coinPrefixSum p i.1 ≤ u < coinPrefixSum p (i.1 + 1)`,
then `categoricalCoinIndex p u = i`. -/
lemma categoricalCoinIndex_eq_of_first {k : ℕ} [NeZero k] (p : Fin k → ℝ) {u : ℝ} {i : Fin k}
    (hi : coinPrefixSum p i.1 ≤ u ∧ u < coinPrefixSum p (i.1 + 1))
    (hmin : ∀ j : Fin k, j < i → ¬ (coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1))) :
    categoricalCoinIndex p u = i := by
  classical
  have hex : ∃ j : Fin k, coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1) := ⟨i, hi⟩
  have hval : categoricalCoinIndex p u =
      Fin.find (fun j : Fin k ↦
        coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) hex := by
    change (if h' : _ then _ else _) = _
    rw [dite_eq_left hex]
  rw [hval]
  exact le_antisymm (not_lt.mp fun hlt ↦ Fin.find_min hex hlt hi)
    (not_lt.mp fun hlt ↦ hmin _ hlt (Fin.find_spec hex))

/-- When `0 ≤ p j` for all `j` and `∑ j, p j = 1`, on `u ∈ [0, 1)` we have
`categoricalCoinIndex p u = i` iff `coinPrefixSum p i.1 ≤ u < coinPrefixSum p (i.1 + 1)`. -/
lemma categoricalCoinIndex_eq_iff_of_mem_Ico {k : ℕ} [NeZero k] {p : Fin k → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (i : Fin k) :
    categoricalCoinIndex p u = i ↔
      coinPrefixSum p i.1 ≤ u ∧ u < coinPrefixSum p (i.1 + 1) := by
  classical
  have hmono : Monotone (coinPrefixSum p) := monotone_coinPrefixSum hp_nonneg
  have hex : ∃ j : Fin k, coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1) := by
    have h0 : ¬ u < coinPrefixSum p 0 := by
      rw [coinPrefixSum_zero, not_lt]
      exact hu.1
    have hk : u < coinPrefixSum p k := by
      rw [coinPrefixSum_of_le p le_rfl, hp_sum]
      exact hu.2
    have hSne : ∃ m : ℕ, u < coinPrefixSum p m := ⟨k, hk⟩
    let m := Nat.find hSne
    have hm_spec : u < coinPrefixSum p m := Nat.find_spec hSne
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · exact absurd (hm0 ▸ hm_spec) h0
      · exact hpos
    have hm_le : m ≤ k := Nat.find_le hk
    have hpred : coinPrefixSum p (m - 1) ≤ u := by
      by_contra hlt
      exact Nat.find_min hSne (Nat.sub_lt hm_pos one_pos) (not_le.mp hlt)
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    simpa [Nat.sub_add_cancel hm_pos] using ⟨hpred, hm_spec⟩
  have huniq : ∀ j₁ j₂ : Fin k,
      (coinPrefixSum p j₁.1 ≤ u ∧ u < coinPrefixSum p (j₁.1 + 1)) →
      (coinPrefixSum p j₂.1 ≤ u ∧ u < coinPrefixSum p (j₂.1 + 1)) → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · have hle : coinPrefixSum p (j₁.1 + 1) ≤ coinPrefixSum p j₂.1 := hmono (by omega)
      linarith [h₁.2, h₂.1]
    · exact Fin.ext heq
    · have hle : coinPrefixSum p (j₂.1 + 1) ≤ coinPrefixSum p j₁.1 := hmono (by omega)
      linarith [h₁.1, h₂.2]
  have hval : categoricalCoinIndex p u =
      Fin.find (fun j : Fin k ↦ coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) hex := by
    change (if h : _ then _ else _) = _
    rw [dite_eq_left hex]
  have hspec := Fin.find_spec hex
  constructor
  · intro hi
    rw [← hi, hval]
    exact hspec
  · intro hi
    rw [hval]
    exact huniq _ i hspec hi

/-- `categoricalCoinIndex p` is measurable for any weight vector `p : Fin k → ℝ`. -/
@[fun_prop]
lemma measurable_categoricalCoinIndex {k : ℕ} [NeZero k] (p : Fin k → ℝ) :
    Measurable (categoricalCoinIndex p) := by
  classical
  refine measurable_to_countable' fun i ↦ ?_
  let S : Fin k → Set ℝ := fun j ↦
    Set.Ico (coinPrefixSum p j.1) (coinPrefixSum p (j.1 + 1))
  have hS : ∀ j : Fin k, MeasurableSet (S j) := fun _ ↦ measurableSet_Ico
  let firstSet : Set ℝ := S i ∩ ⋂ (j : Fin k) (_ : j < i), (S j)ᶜ
  have hfirst : MeasurableSet firstSet :=
    (hS i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hS j).compl)
  let noneSet : Set ℝ := ⋂ j : Fin k, (S j)ᶜ
  have hnone : MeasurableSet noneSet := MeasurableSet.iInter fun j ↦ (hS j).compl
  let last : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) one_pos⟩
  by_cases hil : i = last
  · have hpre : categoricalCoinIndex p ⁻¹' {i} = firstSet ∪ noneSet := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, firstSet, noneSet, S,
        Set.mem_inter_iff, Set.mem_Ico, Set.mem_iInter, Set.mem_compl_iff]
      change (if h : _ then _ else last) = i ↔ _
      split_ifs with h
      · set j := Fin.find (fun j : Fin k ↦
          coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) h
        have hj := Fin.find_spec h
        constructor
        · rintro rfl
          exact Or.inl ⟨hj, fun j' hj' ↦ Fin.find_min h hj'⟩
        · rintro (⟨hi1, hi2⟩ | hno)
          · exact le_antisymm (not_lt.mp fun hlt ↦ Fin.find_min h hlt hi1)
              (not_lt.mp fun hlt ↦ hi2 j hlt hj)
          · obtain ⟨j₀, hj₀⟩ := h
            exact absurd hj₀ (hno j₀)
      · have hno : ∀ j : Fin k, ¬ (coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) :=
          not_exists.mp h
        simp only [hil, true_iff]
        exact Or.inr hno
    rw [hpre]
    exact hfirst.union hnone
  · have hpre : categoricalCoinIndex p ⁻¹' {i} = firstSet := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, firstSet, S, Set.mem_inter_iff,
        Set.mem_Ico, Set.mem_iInter, Set.mem_compl_iff]
      change (if h : _ then _ else last) = i ↔ _
      split_ifs with h
      · set j := Fin.find (fun j : Fin k ↦
          coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) h
        have hj := Fin.find_spec h
        constructor
        · rintro rfl
          exact ⟨hj, fun j' hj' ↦ Fin.find_min h hj'⟩
        · rintro ⟨hi1, hi2⟩
          exact le_antisymm (not_lt.mp fun hlt ↦ Fin.find_min h hlt hi1)
            (not_lt.mp fun hlt ↦ hi2 j hlt hj)
      · have hno : ∀ j : Fin k, ¬ (coinPrefixSum p j.1 ≤ u ∧ u < coinPrefixSum p (j.1 + 1)) :=
          not_exists.mp h
        exact ⟨fun hEq ↦ absurd hEq.symm hil, fun hi' ↦ absurd hi'.1 (hno i)⟩
    rw [hpre]
    exact hfirst

/-- Categorical outcome sampler returning `o (categoricalCoinIndex p u)`. -/
noncomputable def categoricalCoinSampler {k : ℕ} [NeZero k] {α : Type*}
    (p : Fin k → ℝ) (o : Fin k → α) (u : ℝ) : α :=
  o (categoricalCoinIndex p u)

/-- Unfolding formula for `categoricalCoinSampler`. -/
lemma categoricalCoinSampler_def {k : ℕ} [NeZero k] {α : Type*}
    (p : Fin k → ℝ) (o : Fin k → α) (u : ℝ) :
    categoricalCoinSampler p o u = o (categoricalCoinIndex p u) := by
  rw [categoricalCoinSampler]

/-- `categoricalCoinSampler p o` is measurable into any measurable space `α`. -/
@[fun_prop]
lemma measurable_categoricalCoinSampler {k : ℕ} [NeZero k] {α : Type*} [MeasurableSpace α]
    (p : Fin k → ℝ) (o : Fin k → α) :
    Measurable (categoricalCoinSampler p o) := by
  have h : categoricalCoinSampler p o = o ∘ categoricalCoinIndex p :=
    funext (categoricalCoinSampler_def p o)
  rw [h]
  exact Measurable.of_discrete.comp (measurable_categoricalCoinIndex p)

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `categoricalCoinIndex p` yields
the discrete categorical distribution `∑ i : Fin k, ENNReal.ofReal (p i) • Measure.dirac i`
whenever `0 ≤ p i` and `∑ i, p i = 1`. -/
theorem categoricalCoinIndex_map {k : ℕ} [NeZero k] {p : Fin k → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    (TauCeti.Probability.uniformMeasure 0 1).map (categoricalCoinIndex p) =
      ∑ i : Fin k, ENNReal.ofReal (p i) • Measure.dirac i := by
  set U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  set μ := U.map (categoricalCoinIndex p)
  have hmeas : Measurable (categoricalCoinIndex p) := measurable_categoricalCoinIndex p
  have hU : U = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    dsimp [U]
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
  have hae : Set.Ioc (0 : ℝ) 1 =ᵐ[volume] Set.Ico (0 : ℝ) 1 :=
    Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hsingle : ∀ i : Fin k, μ {i} = ENNReal.ofReal (p i) := by
    intro i
    have hmono := monotone_coinPrefixSum hp_nonneg
    have hlo : 0 ≤ coinPrefixSum p i.1 := by
      rw [← coinPrefixSum_zero p]
      exact hmono (Nat.zero_le _)
    have hhi : coinPrefixSum p (i.1 + 1) ≤ 1 := by
      rw [← hp_sum, ← coinPrefixSum_of_le p le_rfl]
      exact hmono i.2
    have hinter : (categoricalCoinIndex p ⁻¹' {i}) ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico (coinPrefixSum p i.1) (coinPrefixSum p (i.1 + 1)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · rintro ⟨hidx, hu⟩
        exact (categoricalCoinIndex_eq_iff_of_mem_Ico hp_nonneg hp_sum hu i).mp hidx
      · intro hu
        have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hlo.trans hu.1, hu.2.trans_le hhi⟩
        exact ⟨(categoricalCoinIndex_eq_iff_of_mem_Ico hp_nonneg hp_sum hu01 i).mpr hu, hu01⟩
    rw [Measure.map_apply hmeas (measurableSet_singleton i), hU,
      Measure.restrict_apply (hmeas (measurableSet_singleton i)),
      measure_congr (ae_eq_set_inter (EventuallyEqSet.rfl) hae), hinter, Real.volume_Ico,
      coinPrefixSum_succ_fin, add_sub_cancel_left]
  calc μ = Measure.sum fun i : Fin k ↦ μ {i} • Measure.dirac i := (Measure.sum_smul_dirac μ).symm
    _ = ∑ i : Fin k, μ {i} • Measure.dirac i := Measure.sum_fintype _
    _ = ∑ i : Fin k, ENNReal.ofReal (p i) • Measure.dirac i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsingle i]

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `categoricalCoinSampler p o`
yields `∑ i : Fin k, ENNReal.ofReal (p i) • Measure.dirac (o i)` on any measurable space `α`
whenever `0 ≤ p i` and `∑ i, p i = 1`. -/
theorem categoricalCoinSampler_map {k : ℕ} [NeZero k] {α : Type*} [MeasurableSpace α]
    {p : Fin k → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (o : Fin k → α) :
    (TauCeti.Probability.uniformMeasure 0 1).map (categoricalCoinSampler p o) =
      ∑ i : Fin k, ENNReal.ofReal (p i) • Measure.dirac (o i) := by
  have ho : Measurable o := Measurable.of_discrete
  have hfun : categoricalCoinSampler p o = o ∘ categoricalCoinIndex p :=
    funext (categoricalCoinSampler_def p o)
  have hdirac : ∀ i : Fin k, (Measure.dirac i).map o = Measure.dirac (o i) := by
    intro i
    ext s hs
    rw [Measure.map_apply ho hs, Measure.dirac_apply' _ (ho hs), Measure.dirac_apply' _ hs]
    rfl
  rw [hfun, ← Measure.map_map ho (measurable_categoricalCoinIndex p),
    categoricalCoinIndex_map hp_nonneg hp_sum,
    ← Measure.sum_fintype (fun i : Fin k ↦ ENNReal.ofReal (p i) • Measure.dirac i),
    Measure.map_sum ho.aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul, hdirac i]
  exact ho.aemeasurable

end CategoricalCoinSampler

/-! ### Truncated Exponential Distribution and Sampler -/

section TruncExpSampler

/-- Normalized truncated exponential distribution on `[a, b]` with Lebesgue density proportional
to `exp (α * ω + β)`. Reduces to `TauCeti.Probability.uniformMeasure a b` when `α = 0` and
`a < b`, and vanishes when `b ≤ a`. -/
noncomputable def truncExpMeasure (α β a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond
    ((volume.restrict (Set.Icc a b)).withDensity fun ω ↦ ENNReal.ofReal (Real.exp (α * ω + β)))
    Set.univ

/-- Unfolding formula for `truncExpMeasure`. -/
lemma truncExpMeasure_def (α β a b : ℝ) :
    truncExpMeasure α β a b =
      ProbabilityTheory.cond
        ((volume.restrict (Set.Icc a b)).withDensity
          fun ω ↦ ENNReal.ofReal (Real.exp (α * ω + β)))
        Set.univ := by
  rw [truncExpMeasure]

private lemma lintegral_Icc_exp_affine (α β c d : ℝ) (hcd : c ≤ d) :
    ∫⁻ ω in Set.Icc c d, ENNReal.ofReal (Real.exp (α * ω + β)) =
      ENNReal.ofReal (if α = 0 then Real.exp β * (d - c)
        else (Real.exp (α * d + β) - Real.exp (α * c + β)) / α) := by
  have hcont : Continuous fun ω : ℝ ↦ Real.exp (α * ω + β) := by fun_prop
  have hint : IntegrableOn (fun ω : ℝ ↦ Real.exp (α * ω + β)) (Set.Icc c d) :=
    hcont.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)]
  congr 1
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hcd]
  by_cases hα : α = 0
  · simp [hα, mul_comm]
  · rw [ite_eq_right hα]
    have hderiv : ∀ ω ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ Real.exp (α * t + β) / α) (Real.exp (α * ω + β)) ω := by
      intro ω _
      have h1 : HasDerivAt (fun t : ℝ ↦ α * t + β) α ω := by
        simpa using ((hasDerivAt_id' ω).const_mul α).add_const β
      have h2 := (h1.exp).div_const α
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable c d)]
    ring

private lemma truncExp_norm_pos {α : ℝ} (hα : α ≠ 0) (β : ℝ) {c d : ℝ} (hcd : c < d) :
    0 < (Real.exp (α * d + β) - Real.exp (α * c + β)) / α := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hlt : Real.exp (α * d + β) < Real.exp (α * c + β) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) hneg
  · have hlt : Real.exp (α * c + β) < Real.exp (α * d + β) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact div_pos (sub_pos.mpr hlt) hpos

private lemma truncExpUnnorm_univ {α β a b : ℝ} (hab : a < b) :
    ((volume.restrict (Set.Icc a b)).withDensity
      fun ω ↦ ENNReal.ofReal (Real.exp (α * ω + β))) Set.univ =
      ENNReal.ofReal (if α = 0 then Real.exp β * (b - a)
        else (Real.exp (α * b + β) - Real.exp (α * a + β)) / α) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_Icc_exp_affine α β a b hab.le]

/-- For every `α, β` and `a < b`, `truncExpMeasure α β a b` is a probability measure. -/
theorem isProbabilityMeasure_truncExpMeasure (α β : ℝ) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (truncExpMeasure α β a b) := by
  rw [truncExpMeasure_def]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [truncExpUnnorm_univ hab, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    split_ifs with hα
    · exact mul_pos (Real.exp_pos β) (sub_pos.mpr hab)
    · exact truncExp_norm_pos hα β hab
  · rw [truncExpUnnorm_univ hab]
    exact ENNReal.ofReal_ne_top

/-- When `α = 0` and `a < b`, `truncExpMeasure 0 β a b` equals
`TauCeti.Probability.uniformMeasure a b`. -/
theorem truncExpMeasure_zero (β : ℝ) {a b : ℝ} (hab : a < b) :
    truncExpMeasure 0 β a b = TauCeti.Probability.uniformMeasure a b := by
  have huniv :
      ((volume.restrict (Set.Icc a b)).withDensity
        fun ω ↦ ENNReal.ofReal (Real.exp (0 * ω + β))) Set.univ =
        ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (b - a) := by
    rw [truncExpUnnorm_univ hab, ite_eq_left rfl, ENNReal.ofReal_mul (Real.exp_pos β).le]
  have hwd :
      (volume.restrict (Set.Icc a b)).withDensity
          (fun ω ↦ ENNReal.ofReal (Real.exp (0 * ω + β))) =
        ENNReal.ofReal (Real.exp β) • volume.restrict (Set.Icc a b) := by
    have hfun : (fun ω : ℝ ↦ ENNReal.ofReal (Real.exp (0 * ω + β))) =
        fun _ ↦ ENNReal.ofReal (Real.exp β) := by
      funext ω
      simp
    rw [hfun, withDensity_const]
  have hne : ENNReal.ofReal (Real.exp β) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos β)
  rw [truncExpMeasure_def, ProbabilityTheory.cond, Measure.restrict_univ, huniv, hwd,
    ENNReal.mul_inv (.inl hne) (.inl ENNReal.ofReal_ne_top), smul_smul, mul_right_comm,
    ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, TauCeti.Probability.uniformMeasure_eq_smul]

/-- Closed-form cumulative distribution function of `truncExpMeasure α β a b` when `α ≠ 0` and
`a < b`. -/
theorem cdf_truncExpMeasure_eq {α : ℝ} (hα : α ≠ 0) (β : ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    ProbabilityTheory.cdf (truncExpMeasure α β a b) x =
      if x ≤ a then 0
      else if b ≤ x then 1
      else (Real.exp (α * x + β) - Real.exp (α * a + β)) /
        (Real.exp (α * b + β) - Real.exp (α * a + β)) := by
  have hp : IsProbabilityMeasure (truncExpMeasure α β a b) :=
    isProbabilityMeasure_truncExpMeasure α β hab
  set ν := (volume.restrict (Set.Icc a b)).withDensity
    fun ω ↦ ENNReal.ofReal (Real.exp (α * ω + β))
  set Z := (Real.exp (α * b + β) - Real.exp (α * a + β)) / α
  have hZ_pos : 0 < Z := truncExp_norm_pos hα β hab
  have hν_univ : ν Set.univ = ENNReal.ofReal Z := by
    rw [truncExpUnnorm_univ hab, ite_eq_right hα]
  have hcond : ∀ s : Set ℝ, MeasurableSet s →
      (truncExpMeasure α β a b).real s = (ν s).toReal / Z := by
    intro s _
    rw [measureReal_def, truncExpMeasure_def, ProbabilityTheory.cond_apply MeasurableSet.univ,
      Set.univ_inter, hν_univ, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hZ_pos.le, inv_mul_eq_div]
  rw [ProbabilityTheory.cdf_eq_real, hcond _ measurableSet_Iic]
  split_ifs with hxa hbx
  · have hsub : Set.Icc a b ∩ Set.Iic x ⊆ {a} := fun y hy ↦ by
      simp only [Set.mem_singleton_iff]
      exact le_antisymm (hy.2.trans hxa) hy.1.1
    have hν0 : ν (Set.Iic x) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hvol0 : volume.restrict (Set.Iic x ∩ Set.Icc a b) = 0 := by
        rw [Measure.restrict_eq_zero, Set.inter_comm]
        exact measure_mono_null hsub (measure_singleton a)
      rw [hvol0, lintegral_zero_measure]
    rw [hν0, ENNReal.toReal_zero, zero_div]
  · have hinter : Set.Iic x ∩ Set.Icc a b = Set.Icc a b :=
      Set.inter_eq_right.mpr fun y hy ↦ hy.2.trans hbx
    have hν1 : ν (Set.Iic x) = ENNReal.ofReal Z := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        hinter, lintegral_Icc_exp_affine α β a b hab.le, ite_eq_right hα]
    rw [hν1, ENNReal.toReal_ofReal hZ_pos.le, div_self hZ_pos.ne']
  · have hax : a < x := lt_of_not_ge hxa
    have hxb : x < b := lt_of_not_ge hbx
    have hinter : Set.Iic x ∩ Set.Icc a b = Set.Icc a x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hyx, hya, _⟩ ↦ ⟨hya, hyx⟩,
        fun ⟨hya, hyx⟩ ↦ ⟨hyx, hya, hyx.trans hxb.le⟩⟩
    set Zx := (Real.exp (α * x + β) - Real.exp (α * a + β)) / α
    have hZx_pos : 0 < Zx := truncExp_norm_pos hα β hax
    have hνx : ν (Set.Iic x) = ENNReal.ofReal Zx := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        hinter, lintegral_Icc_exp_affine α β a x hax.le, ite_eq_right hα]
    rw [hνx, ENNReal.toReal_ofReal hZx_pos.le]
    dsimp only [Zx, Z]
    field_simp

/-- Repaired inverse CDF of `truncExpMeasure α β a b`, correcting the parenthesization of `- β`
in `AppendixSampling.tex:60` so that `(1 / α)` multiplies `Real.log (...) - β`. -/
noncomputable def truncExpInvCDF (α β a b u : ℝ) : ℝ :=
  if α = 0 then a + (b - a) * u
  else (1 / α) * (Real.log (Real.exp (α * a + β) +
    u * (Real.exp (α * b + β) - Real.exp (α * a + β))) - β)

/-- Unfolding formula for `truncExpInvCDF`. -/
lemma truncExpInvCDF_def (α β a b u : ℝ) :
    truncExpInvCDF α β a b u =
      if α = 0 then a + (b - a) * u
      else (1 / α) * (Real.log (Real.exp (α * a + β) +
        u * (Real.exp (α * b + β) - Real.exp (α * a + β))) - β) := by
  rw [truncExpInvCDF]

/-- `truncExpInvCDF α β a b` is measurable. -/
@[fun_prop]
lemma measurable_truncExpInvCDF (α β a b : ℝ) : Measurable (truncExpInvCDF α β a b) := by
  by_cases hα : α = 0
  · have h : truncExpInvCDF α β a b = fun u ↦ a + (b - a) * u := by
      funext u
      rw [truncExpInvCDF_def, ite_eq_left hα]
    rw [h]
    fun_prop
  · have h : truncExpInvCDF α β a b = fun u ↦
        (1 / α) * (Real.log (Real.exp (α * a + β) +
          u * (Real.exp (α * b + β) - Real.exp (α * a + β))) - β) := by
      funext u
      rw [truncExpInvCDF_def, ite_eq_right hα]
    rw [h]
    fun_prop

private lemma truncExpInvCDF_le_iff {α : ℝ} (hα : α ≠ 0) (β : ℝ) {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    truncExpInvCDF α β a b u ≤ x ↔ u ≤ ProbabilityTheory.cdf (truncExpMeasure α β a b) x := by
  set A := Real.exp (α * a + β)
  set B := Real.exp (α * b + β)
  set X := Real.exp (α * x + β)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hX : 0 < X := Real.exp_pos _
  have hcomb : 0 < A + u * (B - A) := by
    have h1 : 0 < (1 - u) * A + u * B := add_pos (mul_pos (sub_pos.mpr hu.2) hA) (mul_pos hu.1 hB)
    linarith
  have hval : truncExpInvCDF α β a b u = (1 / α) * (Real.log (A + u * (B - A)) - β) := by
    rw [truncExpInvCDF_def, ite_eq_right hα]
  rw [hval, cdf_truncExpMeasure_eq hα β hab x]
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hBA : B < A := Real.exp_lt_exp.mpr (by nlinarith)
    have hX_eq : Real.exp (x * α + β) = X := by
      dsimp [X]
      rw [mul_comm]
    have hmul_iff : (1 / α) * (Real.log (A + u * (B - A)) - β) ≤ x ↔
        X ≤ A + u * (B - A) := by
      rw [one_div, inv_mul_eq_div, div_le_iff_of_neg hneg, le_sub_iff_add_le,
        Real.le_log_iff_exp_le hcomb, hX_eq]
    split_ifs with hxa hbx
    · have hXA : A ≤ X := Real.exp_le_exp.mpr (by nlinarith)
      have hlt : A + u * (B - A) < A := by nlinarith [hu.1]
      constructor
      · intro h; linarith [hmul_iff.mp h]
      · intro hu0; linarith [hu.1]
    · have hBX : X ≤ B := Real.exp_le_exp.mpr (by nlinarith)
      have hgt : B < A + u * (B - A) := by nlinarith [hu.2]
      exact ⟨fun _ ↦ hu.2.le, fun _ ↦ hmul_iff.mpr (hBX.trans hgt.le)⟩
    · rw [hmul_iff, le_div_iff_of_neg (sub_neg.mpr hBA)]
      constructor <;> intro h <;> linarith
  · have hAB : A < B := Real.exp_lt_exp.mpr (by nlinarith)
    have hX_eq : Real.exp (x * α + β) = X := by
      dsimp [X]
      rw [mul_comm]
    have hmul_iff : (1 / α) * (Real.log (A + u * (B - A)) - β) ≤ x ↔
        A + u * (B - A) ≤ X := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos, sub_le_iff_le_add,
        Real.log_le_iff_le_exp hcomb, hX_eq]
    split_ifs with hxa hbx
    · have hXA : X ≤ A := Real.exp_le_exp.mpr (by nlinarith)
      have hgt : A < A + u * (B - A) := by nlinarith [hu.1]
      constructor
      · intro h; linarith [hmul_iff.mp h]
      · intro hu0; linarith [hu.1]
    · have hBX : B ≤ X := Real.exp_le_exp.mpr (by nlinarith)
      have hlt : A + u * (B - A) < B := by nlinarith [hu.2]
      exact ⟨fun _ ↦ hu.2.le, fun _ ↦ hmul_iff.mpr (hlt.le.trans hBX)⟩
    · rw [hmul_iff, le_div_iff₀ (sub_pos.mpr hAB)]
      constructor <;> intro h <;> linarith

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `truncExpInvCDF α β a b` yields
`truncExpMeasure α β a b` whenever `a < b`. -/
theorem truncExpInvCDF_map (α β : ℝ) {a b : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure 0 1).map (truncExpInvCDF α β a b) =
      truncExpMeasure α β a b := by
  by_cases hα : α = 0
  · subst hα
    have hfun : truncExpInvCDF 0 β a b = uniformSampler a b := by
      funext u
      rw [truncExpInvCDF_def, ite_eq_left rfl, uniformSampler_def]
    rw [hfun, uniformSampler_map hab, truncExpMeasure_zero β hab]
  · set U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
    have hmeas : Measurable (truncExpInvCDF α β a b) := measurable_truncExpInvCDF α β a b
    have hp1 : IsProbabilityMeasure (U.map (truncExpInvCDF α β a b)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hp2 : IsProbabilityMeasure (truncExpMeasure α β a b) :=
      isProbabilityMeasure_truncExpMeasure α β hab
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
    rw [Measure.cdf_map U (truncExpInvCDF α β a b) hmeas.aemeasurable x]
    set t := ProbabilityTheory.cdf (truncExpMeasure α β a b) x
    have ht0 : 0 ≤ t := ProbabilityTheory.cdf_nonneg _ _
    have ht1 : t ≤ 1 := ProbabilityTheory.cdf_le_one _ _
    have hU : U = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
      dsimp [U]
      rw [TauCeti.Probability.uniformMeasure_eq_smul]
      norm_num
    have hpre : (truncExpInvCDF α β a b ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun ⟨h1, hu⟩ ↦ ⟨(truncExpInvCDF_le_iff hα β hab hu x).mp h1, hu⟩,
        fun ⟨h1, hu⟩ ↦ ⟨(truncExpInvCDF_le_iff hα β hab hu x).mpr h1, hu⟩⟩
    rw [measureReal_def, hU, Measure.restrict_apply (hmeas measurableSet_Iic),
      measure_congr (ae_eq_set_inter (EventuallyEqSet.rfl) Ioo_ae_eq_Ioc.symm), hpre,
      ← measure_congr (ae_eq_set_inter (EventuallyEqSet.rfl) Ioo_ae_eq_Ioc.symm),
      ← Measure.restrict_apply measurableSet_Iic, ← hU, ← measureReal_def,
      ← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
    by_cases h0 : t = 0
    · simp [h0]
    · have h0' : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_ne ht0 (Ne.symm h0))
      rw [ite_eq_right h0']
      by_cases h1 : 1 ≤ t
      · simp [le_antisymm ht1 h1]
      · rw [ite_eq_right h1]
        ring

end TruncExpSampler

/-! ### Laplace and Truncated Laplace Samplers -/

section TruncLaplaceSampler

/-- Repaired inverse CDF of `TauCeti.Probability.laplaceMeasure μ σ`, correcting the sign error in
`AppendixSampling.tex:75` so that `u > 1 / 2` maps above `μ`. -/
noncomputable def laplaceInvCDF (μ σ u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then μ + σ * Real.log (2 * u) else μ - σ * Real.log (2 * (1 - u))

/-- Unfolding formula for `laplaceInvCDF`. -/
lemma laplaceInvCDF_def (μ σ u : ℝ) :
    laplaceInvCDF μ σ u =
      if u ≤ 1 / 2 then μ + σ * Real.log (2 * u) else μ - σ * Real.log (2 * (1 - u)) := by
  rw [laplaceInvCDF]

/-- Equivalence of `laplaceInvCDF` with the repaired sign-and-absolute-value formula
`μ - σ * (SignType.sign (u - 1 / 2) : ℝ) * Real.log (1 - 2 * |u - 1 / 2|)` from
`AppendixSampling.tex:75`. -/
lemma laplaceInvCDF_eq_sign (μ σ u : ℝ) :
    laplaceInvCDF μ σ u =
      μ - σ * (SignType.sign (u - 1 / 2) : ℝ) * Real.log (1 - 2 * |u - 1 / 2|) := by
  rw [laplaceInvCDF_def]
  rcases lt_trichotomy u (1 / 2 : ℝ) with hlt | rfl | hgt
  · have hsign : (SignType.sign (u - 1 / 2) : ℝ) = -1 := by
      rw [sign_neg (sub_neg.mpr hlt)]
      norm_num
    have habs : |u - 1 / 2| = -(u - 1 / 2) := abs_of_neg (sub_neg.mpr hlt)
    have harg : 1 - 2 * -(u - 1 / 2) = 2 * u := by ring
    rw [ite_eq_left hlt.le, hsign, habs, harg]
    ring
  · simp [sign_zero]
  · have hsign : (SignType.sign (u - 1 / 2) : ℝ) = 1 := by
      rw [sign_pos (sub_pos.mpr hgt)]
      norm_num
    have habs : |u - 1 / 2| = u - 1 / 2 := abs_of_pos (sub_pos.mpr hgt)
    have harg : 1 - 2 * (u - 1 / 2) = 2 * (1 - u) := by ring
    rw [ite_eq_right (not_le.mpr hgt), hsign, habs, harg]
    ring

/-- `laplaceInvCDF μ σ` is measurable. -/
@[fun_prop]
lemma measurable_laplaceInvCDF (μ σ : ℝ) : Measurable (laplaceInvCDF μ σ) := by
  have h : laplaceInvCDF μ σ = fun u ↦
      if u ≤ 1 / 2 then μ + σ * Real.log (2 * u) else μ - σ * Real.log (2 * (1 - u)) :=
    funext (laplaceInvCDF_def μ σ)
  rw [h]
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

private lemma laplaceInvCDF_le_iff {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    laplaceInvCDF μ σ u ≤ x ↔
      u ≤ ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ) x := by
  rw [laplaceInvCDF_def, TauCeti.Probability.cdf_laplaceMeasure_eq hσ μ x]
  by_cases hu_half : u ≤ 1 / 2 <;> by_cases hx_mu : x < μ
  · rw [ite_eq_left hu_half, ite_eq_left hx_mu]
    have h2u : 0 < 2 * u := by linarith [hu.1]
    have hiff : μ + σ * Real.log (2 * u) ≤ x ↔ Real.log (2 * u) ≤ (x - μ) / σ := by
      rw [le_div_iff₀' hσ]
      constructor <;> intro h <;> linarith
    rw [hiff, Real.log_le_iff_le_exp h2u]
    constructor <;> intro h <;> linarith
  · rw [ite_eq_left hu_half, ite_eq_right hx_mu]
    have h2u1 : 2 * u ≤ 1 := by linarith
    have hlog : Real.log (2 * u) ≤ 0 := Real.log_nonpos (by linarith [hu.1]) h2u1
    have hle1 : μ + σ * Real.log (2 * u) ≤ x := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hσ.le hlog, not_lt.mp hx_mu]
    have hexp_le : Real.exp (-(x - μ) / σ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hx_mu]) hσ.le)
    have hle2 : u ≤ 1 - Real.exp (-(x - μ) / σ) / 2 := by linarith
    exact ⟨fun _ ↦ hle2, fun _ ↦ hle1⟩
  · rw [ite_eq_right hu_half, ite_eq_left hx_mu]
    have h2u : 0 < 2 * (1 - u) := by linarith [hu.2]
    have h2u1 : 2 * (1 - u) < 1 := by linarith [not_le.mp hu_half]
    have hlog : Real.log (2 * (1 - u)) < 0 := Real.log_neg h2u h2u1
    have hgt1 : x < μ - σ * Real.log (2 * (1 - u)) := by
      nlinarith [mul_neg_of_pos_of_neg hσ hlog]
    have hexp_lt : Real.exp ((x - μ) / σ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hx_mu) hσ)
    have hgt2 : Real.exp ((x - μ) / σ) / 2 < u := by linarith [not_le.mp hu_half]
    exact ⟨fun h ↦ absurd h (not_le.mpr hgt1), fun h ↦ absurd h (not_le.mpr hgt2)⟩
  · rw [ite_eq_right hu_half, ite_eq_right hx_mu]
    have h2u : 0 < 2 * (1 - u) := by linarith [hu.2]
    have hiff : μ - σ * Real.log (2 * (1 - u)) ≤ x ↔
        -(x - μ) / σ ≤ Real.log (2 * (1 - u)) := by
      rw [div_le_iff₀' hσ]
      constructor <;> intro h <;> linarith
    rw [hiff, Real.le_log_iff_exp_le h2u]
    constructor <;> intro h <;> linarith

private lemma laplaceInvCDF_cdf {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    laplaceInvCDF μ σ (ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ) x) = x := by
  rw [laplaceInvCDF_def, TauCeti.Probability.cdf_laplaceMeasure_eq hσ μ x]
  have hσ0 : σ ≠ 0 := hσ.ne'
  rcases lt_trichotomy x μ with hx_lt | rfl | hx_gt
  · have hexp : Real.exp ((x - μ) / σ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hx_lt) hσ)
    rw [ite_eq_left hx_lt, ite_eq_left (by linarith)]
    have h2 : 2 * (Real.exp ((x - μ) / σ) / 2) = Real.exp ((x - μ) / σ) := by ring
    rw [h2, Real.log_exp]
    field_simp
    ring
  · have hhalf : (if x < x then Real.exp ((x - x) / σ) / 2 else
        1 - Real.exp (-(x - x) / σ) / 2) = 1 / 2 := by
      rw [ite_eq_right (lt_irrefl x)]
      norm_num
    rw [hhalf, ite_eq_left (le_refl (1 / 2 : ℝ))]
    norm_num
  · have hexp : Real.exp (-(x - μ) / σ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hσ)
    rw [ite_eq_right (not_lt.mpr hx_gt.le), ite_eq_right (by linarith)]
    have h2 : 2 * (1 - (1 - Real.exp (-(x - μ) / σ) / 2)) = Real.exp (-(x - μ) / σ) := by ring
    rw [h2, Real.log_exp]
    field_simp
    ring

private lemma strictMonoOn_laplaceInvCDF {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    StrictMonoOn (laplaceInvCDF μ σ) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [laplaceInvCDF_def, laplaceInvCDF_def]
  by_cases hu_half : u ≤ 1 / 2 <;> by_cases hv_half : v ≤ 1 / 2
  · rw [ite_eq_left hu_half, ite_eq_left hv_half]
    have hlog : Real.log (2 * u) < Real.log (2 * v) :=
      Real.log_lt_log (by linarith [hu.1]) (by linarith)
    nlinarith
  · rw [ite_eq_left hu_half, ite_eq_right hv_half]
    have hlog1 : Real.log (2 * u) ≤ 0 := Real.log_nonpos (by linarith [hu.1]) (by linarith)
    have hlog2 : Real.log (2 * (1 - v)) < 0 :=
      Real.log_neg (by linarith [hv.2]) (by linarith [not_le.mp hv_half])
    nlinarith
  · exact absurd (huv.le.trans hv_half) hu_half
  · rw [ite_eq_right hu_half, ite_eq_right hv_half]
    have hlog : Real.log (2 * (1 - v)) < Real.log (2 * (1 - u)) :=
      Real.log_lt_log (by linarith [hv.2]) (by linarith)
    nlinarith

private lemma cdf_laplaceMeasure_mem_Ioo {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ) x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [TauCeti.Probability.cdf_laplaceMeasure_eq hσ μ x]
  split_ifs with hx
  · refine ⟨by positivity, ?_⟩
    have hexp : Real.exp ((x - μ) / σ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hx) hσ)
    linarith
  · refine ⟨?_, ?_⟩
    · have hexp : Real.exp (-(x - μ) / σ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hx]) hσ.le)
      linarith
    · linarith [Real.exp_pos (-(x - μ) / σ)]

private lemma strictMono_cdf_laplaceMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    StrictMono (ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ)) := by
  intro a b hab
  rw [TauCeti.Probability.cdf_laplaceMeasure_eq hσ μ a,
    TauCeti.Probability.cdf_laplaceMeasure_eq hσ μ b]
  rcases lt_or_ge a μ with ha | ha <;> rcases lt_or_ge b μ with hb | hb
  · rw [ite_eq_left ha, ite_eq_left hb]
    have hlt : Real.exp ((a - μ) / σ) < Real.exp ((b - μ) / σ) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hσ)
    linarith
  · rw [ite_eq_left ha, ite_eq_right (not_lt.mpr hb)]
    have hexp1 : Real.exp ((a - μ) / σ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr ha) hσ)
    have hexp2 : Real.exp (-(b - μ) / σ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
    linarith
  · exact absurd hab (not_lt.mpr (hb.le.trans ha))
  · rw [ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb)]
    have hlt : Real.exp (-(b - μ) / σ) < Real.exp (-(a - μ) / σ) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hσ)
    linarith

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `laplaceInvCDF μ σ` yields
`TauCeti.Probability.laplaceMeasure μ σ` whenever `0 < σ`. -/
theorem laplaceInvCDF_map {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (laplaceInvCDF μ σ) =
      TauCeti.Probability.laplaceMeasure μ σ := by
  set U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hmeas : Measurable (laplaceInvCDF μ σ) := measurable_laplaceInvCDF μ σ
  have hp1 : IsProbabilityMeasure (U.map (laplaceInvCDF μ σ)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hp2 : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ σ) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hσ μ
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map U (laplaceInvCDF μ σ) hmeas.aemeasurable x]
  set t := ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ) x
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := cdf_laplaceMeasure_mem_Ioo hσ μ x
  have hU : U = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    dsimp [U]
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
  have hpre : (laplaceInvCDF μ σ ⁻¹' Set.Iic x) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨h1, hu⟩ ↦ ⟨(laplaceInvCDF_le_iff hσ μ hu x).mp h1, hu⟩,
      fun ⟨h1, hu⟩ ↦ ⟨(laplaceInvCDF_le_iff hσ μ hu x).mpr h1, hu⟩⟩
  rw [measureReal_def, hU, Measure.restrict_apply (hmeas measurableSet_Iic),
    measure_congr (ae_eq_set_inter (EventuallyEqSet.rfl) Ioo_ae_eq_Ioc.symm), hpre,
    ← measure_congr (ae_eq_set_inter (EventuallyEqSet.rfl) Ioo_ae_eq_Ioc.symm),
    ← Measure.restrict_apply measurableSet_Iic, ← hU, ← measureReal_def,
    ← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
  rw [ite_eq_right (not_le.mpr ht_mem.1), ite_eq_right (not_le.mpr ht_mem.2)]
  ring

/-- Inverse CDF sampler for the Laplace law conditioned on `[a, b]`, rescaling `u ∈ [0, 1]` into
`[cdf (laplaceMeasure μ σ) a, cdf (laplaceMeasure μ σ) b]` before applying `laplaceInvCDF μ σ`. -/
noncomputable def truncLaplaceInvCDF (μ σ a b u : ℝ) : ℝ :=
  let F := ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ)
  laplaceInvCDF μ σ (F a + u * (F b - F a))

/-- Unfolding formula for `truncLaplaceInvCDF`. -/
lemma truncLaplaceInvCDF_def (μ σ a b u : ℝ) :
    truncLaplaceInvCDF μ σ a b u =
      let F := ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ)
      laplaceInvCDF μ σ (F a + u * (F b - F a)) := by
  rw [truncLaplaceInvCDF]

/-- `truncLaplaceInvCDF μ σ a b` is measurable. -/
@[fun_prop]
lemma measurable_truncLaplaceInvCDF (μ σ a b : ℝ) :
    Measurable (truncLaplaceInvCDF μ σ a b) := by
  let F := ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure μ σ)
  have h : truncLaplaceInvCDF μ σ a b =
      fun u ↦ laplaceInvCDF μ σ (F a + u * (F b - F a)) :=
    funext (truncLaplaceInvCDF_def μ σ a b)
  rw [h]
  exact (measurable_laplaceInvCDF μ σ).comp (by fun_prop)

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward along `truncLaplaceInvCDF μ σ a b`
yields `ProbabilityTheory.cond (TauCeti.Probability.laplaceMeasure μ σ) (Set.Icc a b)` whenever
`0 < σ` and `a < b`. -/
theorem truncLaplaceInvCDF_map {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (μ : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (truncLaplaceInvCDF μ σ a b) =
      ProbabilityTheory.cond (TauCeti.Probability.laplaceMeasure μ σ) (Set.Icc a b) := by
  set U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  set P := TauCeti.Probability.laplaceMeasure μ σ
  set F := ProbabilityTheory.cdf P
  have ha_mem : F a ∈ Set.Ioo (0 : ℝ) 1 := cdf_laplaceMeasure_mem_Ioo hσ μ a
  have hb_mem : F b ∈ Set.Ioo (0 : ℝ) 1 := cdf_laplaceMeasure_mem_Ioo hσ μ b
  have hFab : F a < F b := strictMono_cdf_laplaceMeasure hσ μ hab
  have hU_eq : U = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    dsimp [U]
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
  have hU_Ioo : ∀ᵐ u ∂U, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hU_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hpre_ae : (laplaceInvCDF μ σ ⁻¹' Set.Icc a b) =ᵐ[U] Set.Ioc (F a) (F b) := by
    have hIoc_Icc : Set.Ioc (F a) (F b) =ᵐ[U] Set.Icc (F a) (F b) := by
      have hs0 : U {F a} = 0 := by
        rw [hU_eq, Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton _)
      exact Ioc_ae_eq_Icc' hs0
    refine EventuallyEqSet.trans ?_ hIoc_Icc.symm
    filter_upwards [hU_Ioo] with u hu
    simp only [Set.mem_preimage, Set.mem_Icc]
    have h1 : a ≤ laplaceInvCDF μ σ u ↔ F a ≤ u := by
      nth_rw 1 [← laplaceInvCDF_cdf hσ μ a]
      exact (strictMonoOn_laplaceInvCDF hσ μ).le_iff_le ha_mem hu
    have h2 : laplaceInvCDF μ σ u ≤ b ↔ u ≤ F b := laplaceInvCDF_le_iff hσ μ hu b
    exact ⟨fun h ↦ ⟨h1.mp h.1, h2.mp h.2⟩, fun h ↦ ⟨h1.mpr h.1, h2.mpr h.2⟩⟩
  have hcond_U : U[|laplaceInvCDF μ σ ⁻¹' Set.Icc a b] =
      TauCeti.Probability.uniformMeasure (F a) (F b) := by
    have hsub : Set.Ioc (F a) (F b) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc ha_mem.1.le hb_mem.2.le
    rw [ProbabilityTheory.cond_congr_ae hpre_ae, ProbabilityTheory.cond, hU_eq,
      Measure.restrict_apply' measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub,
      TauCeti.Probability.uniformMeasure_eq_smul, Real.volume_Ioc]
  have hmap_aff : U.map (fun u ↦ F a + u * (F b - F a)) =
      TauCeti.Probability.uniformMeasure (F a) (F b) := by
    have hcomm : (fun u : ℝ ↦ F a + u * (F b - F a)) = fun u ↦ F a + (F b - F a) * u := by
      funext u
      ring
    rw [hcomm]
    exact TauCeti.Probability.map_uniformMeasure_affine hFab
  have hcomp : truncLaplaceInvCDF μ σ a b =
      (laplaceInvCDF μ σ) ∘ (fun u ↦ F a + u * (F b - F a)) :=
    funext (truncLaplaceInvCDF_def μ σ a b)
  rw [hcomp, ← Measure.map_map (measurable_laplaceInvCDF μ σ) (by fun_prop), hmap_aff,
    ← hcond_U]
  refine ProbabilityTheory.map_cond_preimage (measurable_laplaceInvCDF μ σ) one_ne_zero
    ENNReal.one_ne_top (fun A hA ↦ ?_) measurableSet_Icc
  rw [one_mul, ← Measure.map_apply (measurable_laplaceInvCDF μ σ) hA, laplaceInvCDF_map hσ μ]

/-- Symmetric truncation special case: when `0 < σ` and `0 < s`, pushing
`TauCeti.Probability.uniformMeasure 0 1` forward along `truncLaplaceInvCDF μ σ (μ - s) (μ + s)`
yields `ProbabilityTheory.truncatedLaplaceMeasure μ σ s`. -/
theorem truncLaplaceInvCDF_symm_map {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (μ : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (truncLaplaceInvCDF μ σ (μ - s) (μ + s)) =
      ProbabilityTheory.truncatedLaplaceMeasure μ σ s := by
  rw [truncLaplaceInvCDF_map hσ (by linarith : μ - s < μ + s) μ,
    ProbabilityTheory.truncatedLaplaceMeasure_def]

end TruncLaplaceSampler

end Papers.arxiv_2011_06202
