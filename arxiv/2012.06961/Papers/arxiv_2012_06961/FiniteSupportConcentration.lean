module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.DualAndWasserstein

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Finite Support Assumption, Suffix Count Concentration, and Remark Non-Example

Foundational finite-support definitions, Wasserstein expected-count stability, Hoeffding suffix
concentration, and the Remark (`\eqref{eqn:concentration}`) non-example for Section 6.1 and
Appendix D.1 of Jiashuo Jiang, Xiaocheng Li, and Jiawei Zhang,
*Online Stochastic Optimization with Wasserstein Based Non-stationarity*, `arXiv:2012.06961`.

## Main declarations

* Finite support and type classifier: `minSupportSep`, `minSupportSep_pos`,
  `minSupportSep_le_dist`, `FiniteSupportAssumption`, `typeOf`, `measurable_comp_typeOf`.
* Suffix arrival counts: `suffixCount`, `expSuffixCount`, `suffixCount_step`,
  `expSuffixCount_ge_pMin_mul`, `ae_forall_mem_range_support`,
  `integral_suffixCount_eq_expSuffixCount`.
* Wasserstein stability of expected counts: `abs_measureReal_singleton_sub_le_wDist`,
  `abs_expSuffixCount_sub_le_wbdb`.
* Hoeffding concentration for suffix counts: `hoeffding_suffixCount_coord`,
  `hoeffding_suffixCount_sup`.
* Remark (`\eqref{eqn:concentration}`) non-example: `ConcentrationCondition`, `remarkSupport`,
  `twoPointMeasure`, `remarkP1`, `remarkP2`, `remarkProfile`, `wbnb_remarkProfile_le_sqrt`,
  `expSuffixCount_remarkProfile_eq_zero`, `not_finiteSupportAssumption_remarkProfile`,
  `not_concentrationCondition_remarkProfile`.

## Source correspondence

Formalizes Assumption 2, the Wasserstein expected-count bound and
Hoeffding concentration steps of Appendix D.1, and the Remark
(`\eqref{eqn:concentration}`, lines 1875–1882) of `arXiv:2012.06961`.

## Formalization Notes

In Appendix D.1, the Remark's concentration condition `\eqref{eqn:concentration}` is formulated for
an arbitrary fixed tuple of constants `(\kappa^1_j, \kappa^2_j, c_j)` with denominator `(T - t)^2`
(where 1-indexed `T - t` corresponds to 0-indexed `T - t - 1` with `t + 1 < T`).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Finite Support Assumption (`assump:finitesupport`) and Type Classifier -/

/-- Minimum pairwise separation `δ_min = min_{j ≠ j'} dist(θ^{(j)}, θ^{(j')})` of a finite type
support (defaulting to `1` when `n ≤ 1`, so `0 < minSupportSep support` whenever `support` is
injective). -/
noncomputable def minSupportSep {n : ℕ} {Θ : Type*} [MetricSpace Θ]
    (support : Fin n → Θ) : ℝ :=
  if h : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty then
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
      fun p ↦ dist (support p.1) (support p.2)).min' (h.image _)
  else 1

/-- For an injective support map `support : Fin n → Θ`, `minSupportSep support` is strictly
positive. -/
theorem minSupportSep_pos {n : ℕ} {Θ : Type*} [MetricSpace Θ] {support : Fin n → Θ}
    (hinj : Function.Injective support) : 0 < minSupportSep support := by
  dsimp only [minSupportSep]
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    rintro _ hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact dist_pos.mpr fun heq ↦ hp.2 (hinj heq)
  · exact zero_lt_one

/-- For any distinct indices `j ≠ j'`, `minSupportSep support ≤ dist (support j) (support j')`. -/
theorem minSupportSep_le_dist {n : ℕ} {Θ : Type*} [MetricSpace Θ] {support : Fin n → Θ}
    {j j' : Fin n} (hne : j ≠ j') :
    minSupportSep support ≤ dist (support j) (support j') := by
  have hmem : (j, j') ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
    simp [hne]
  have hne_set : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty :=
    ⟨(j, j'), hmem⟩
  dsimp only [minSupportSep]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(j, j'), hmem, rfl⟩)

/-- **Assumption 2**: for each period `t`, `P t` is supported on
the injective finite type set `{θ^{(1)}, ..., θ^{(n)}}` and assigns probability at least
`pMin > 0` to every type `θ^{(j)}`. -/
def FiniteSupportAssumption {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (pMin : ℝ) : Prop :=
  Function.Injective support ∧ 0 < pMin ∧
    (∀ t : Fin T, (P t) (Set.range support)ᶜ = 0) ∧
    (∀ t : Fin T, ∀ j : Fin n, pMin ≤ (P t).real {support j})

@[simp]
lemma finiteSupportAssumption_iff {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} {pMin : ℝ} :
    FiniteSupportAssumption support P pMin ↔
      Function.Injective support ∧ 0 < pMin ∧
        (∀ t : Fin T, (P t) (Set.range support)ᶜ = 0) ∧
        (∀ t : Fin T, ∀ j : Fin n, pMin ≤ (P t).real {support j}) := by rfl

/-- Maps a parameter `θ : Θ` to `some j` when `θ = support j`, and `none` when
`θ ∉ Set.range support`. -/
noncomputable def typeOf {n : ℕ} {Θ : Type*} (support : Fin n → Θ) (θ : Θ) : Option (Fin n) := by
  classical
  exact if h : ∃ j : Fin n, support j = θ then some h.choose else none

/-- If `typeOf support θ = some j`, then `θ = support j`. -/
lemma eq_support_of_typeOf_eq_some {n : ℕ} {Θ : Type*} {support : Fin n → Θ}
    {θ : Θ} {j : Fin n} (h : typeOf support θ = some j) : θ = support j := by
  classical
  by_cases hex : ∃ j' : Fin n, support j' = θ
  · simp only [typeOf, hex, ↓reduceDIte, Option.some.injEq] at h
    rw [← h]
    exact hex.choose_spec.symm
  · simp [typeOf, hex] at h

/-- For an injective `support`, `typeOf support (support j) = some j`. -/
lemma typeOf_support {n : ℕ} {Θ : Type*} {support : Fin n → Θ}
    (hinj : Function.Injective support) (j : Fin n) :
    typeOf support (support j) = some j := by
  classical
  have hex : ∃ j' : Fin n, support j' = support j := ⟨j, rfl⟩
  simp only [typeOf, hex, ↓reduceDIte]
  exact congrArg some (hinj hex.choose_spec)

/-- Characterization of `typeOf support θ = none`: `θ ∉ Set.range support`. -/
lemma typeOf_eq_none_iff {n : ℕ} {Θ : Type*} {support : Fin n → Θ} {θ : Θ} :
    typeOf support θ = none ↔ θ ∉ Set.range support := by
  classical
  dsimp only [typeOf]
  split_ifs with hex <;> simp [hex]

/-- Any function on parameter trajectories `H : Fin T → Θ` that factors through the finite-valued
type profile `t ↦ typeOf support (H t)` is automatically Borel measurable. -/
theorem measurable_comp_typeOf {n T : ℕ} {Θ α : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace α]
    (support : Fin n → Θ) (F : (Fin T → Option (Fin n)) → α) :
    Measurable fun H : Fin T → Θ ↦ F (fun t ↦ typeOf support (H t)) := by
  classical
  intro s _
  have hpre : (fun H : Fin T → Θ ↦ F (fun t ↦ typeOf support (H t))) ⁻¹' s =
      ⋃ σ ∈ Finset.univ.filter (fun σ : Fin T → Option (Fin n) ↦ F σ ∈ s),
        ⋂ t : Fin T, (fun H : Fin T → Θ ↦ H t) ⁻¹' {θ : Θ | typeOf support θ = σ t} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hF ↦ ⟨fun t ↦ typeOf support (H t), hF, fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨σ, hσ, heq⟩
    have hfun : (fun t : Fin T ↦ typeOf support (H t)) = σ := funext heq
    rwa [hfun]
  rw [hpre]
  refine Finset.measurableSet_biUnion _ fun σ _ ↦ MeasurableSet.iInter fun t ↦ ?_
  refine measurable_pi_apply t ?_
  cases hσt : σ t with
  | none =>
    have hset : {θ : Θ | typeOf support θ = none} = (⋃ j : Fin n, ({support j} : Set Θ))ᶜ := by
      ext θ
      simp only [Set.mem_ofPred_eq, typeOf_eq_none_iff, Set.mem_range, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_singleton_iff]
      simp [eq_comm]
    rw [hset]
    exact (MeasurableSet.iUnion fun j ↦ isClosed_singleton.measurableSet).compl
  | some j =>
    by_cases hself : typeOf support (support j) = some j
    · have hset : {θ : Θ | typeOf support θ = some j} = {support j} := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ eq_support_of_typeOf_eq_some h, fun h ↦ h ▸ hself⟩
      rw [hset]
      exact isClosed_singleton.measurableSet
    · have hset : {θ : Θ | typeOf support θ = some j} = ∅ := by
        ext θ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hself (eq_support_of_typeOf_eq_some h ▸ h)
      rw [hset]
      exact MeasurableSet.empty

/-! ### 2. Suffix Arrival Counts -/

/-- Suffix arrival count `\mathcal{H}_j(t)` of type `θ^{(j)}` from 0-indexed period `t` onward. -/
noncomputable def suffixCount {n T : ℕ} {Θ : Type*}
    (support : Fin n → Θ) (t : ℕ) (H : Fin T → Θ) (j : Fin n) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
    Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ)

lemma suffixCount_def {n T : ℕ} {Θ : Type*}
    (support : Fin n → Θ) (t : ℕ) (H : Fin T → Θ) (j : Fin n) :
    suffixCount support t H j =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
        Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ) := by rfl

/-- Expected suffix arrival count `\mathbb{E}_{H \sim P}[\mathcal{H}_j(t)]` from 0-indexed period
`t` onward. -/
noncomputable def expSuffixCount {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (t : ℕ) (j : Fin n) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), (P τ).real {support j}

lemma expSuffixCount_def {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (t : ℕ) (j : Fin n) :
    expSuffixCount support P t j =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), (P τ).real {support j} := by rfl

/-- Cardinality of the suffix index set `{τ : Fin T | t ≤ τ.1}` equals `T - t`. -/
lemma card_filter_le_fin (T t : ℕ) :
    (Finset.univ.filter fun τ : Fin T ↦ t ≤ τ.1).card = T - t := by
  let f : Fin (T - t) → Fin T := fun k ↦ ⟨t + k.1, by omega⟩
  have hbij : Finset.univ.image f = Finset.univ.filter fun τ : Fin T ↦ t ≤ τ.1 := by
    ext τ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩; simp [f]
    · intro hle
      refine ⟨⟨τ.1 - t, by omega⟩, ?_⟩
      ext; dsimp only [f]; omega
  rw [← hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval : t + a.1 = t + b.1 := congrArg Fin.val hab
    ext; omega

/-- Suffix arrival counts are always nonnegative. -/
lemma suffixCount_nonneg {n T : ℕ} {Θ : Type*} (support : Fin n → Θ) (t : ℕ)
    (H : Fin T → Θ) (j : Fin n) : 0 ≤ suffixCount support t H j := by
  rw [suffixCount_def]
  exact Finset.sum_nonneg fun τ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Expected suffix arrival counts are always nonnegative. -/
lemma expSuffixCount_nonneg {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (t : ℕ) (j : Fin n) :
    0 ≤ expSuffixCount support P t j := by
  rw [expSuffixCount_def]
  exact Finset.sum_nonneg fun τ _ ↦ measureReal_nonneg

/-- Suffix arrival counts at `t = T` vanish identically. -/
lemma suffixCount_T_eq_zero {n T : ℕ} {Θ : Type*} (support : Fin n → Θ)
    (H : Fin T → Θ) (j : Fin n) : suffixCount support T H j = 0 := by
  rw [suffixCount_def]
  have hempty : Finset.univ.filter (fun τ : Fin T ↦ T ≤ τ.1) = ∅ := by
    ext τ; simp [not_le.mpr τ.2]
  rw [hempty, Finset.sum_empty]

/-- Suffix arrival counts are bounded above by `T`. -/
lemma suffixCount_le_T {n T : ℕ} {Θ : Type*} (support : Fin n → Θ) (t : ℕ)
    (H : Fin T → Θ) (j : Fin n) : suffixCount support t H j ≤ (T : ℝ) := by
  rw [suffixCount_def]
  calc ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
          Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ)
      ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), (1 : ℝ) :=
        Finset.sum_le_sum fun τ _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    _ = ((Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1)).card : ℝ) := by simp
    _ = ((T - t : ℕ) : ℝ) := by rw [card_filter_le_fin]
    _ ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T t

/-- One-step recursion for `suffixCount`: when `H t = support j₀` and `support` is injective,
`suffixCount support t.1 H = Function.update (suffixCount support (t.1 + 1) H) j₀ (... + 1)`. -/
lemma suffixCount_step {n T : ℕ} {Θ : Type*} {support : Fin n → Θ}
    (hinj : Function.Injective support) (t : Fin T) (H : Fin T → Θ)
    {j₀ : Fin n} (hHt : H t = support j₀) :
    suffixCount support t.1 H =
      Function.update (suffixCount support (t.1 + 1) H) j₀
        (suffixCount support (t.1 + 1) H j₀ + 1) := by
  have hfilt : Finset.univ.filter (fun τ : Fin T ↦ t.1 ≤ τ.1) =
      insert t (Finset.univ.filter fun τ : Fin T ↦ t.1 + 1 ≤ τ.1) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases hle.eq_or_lt with heq | hlt
      · left; exact Fin.ext heq.symm
      · right; omega
    · rintro (rfl | hge)
      · exact le_rfl
      · omega
  have hnotmem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ t.1 + 1 ≤ τ.1) := by simp
  ext j
  rw [suffixCount_def, hfilt, Finset.sum_insert hnotmem, ← suffixCount_def]
  by_cases hj : j = j₀
  · subst hj
    simp [hHt, add_comm]
  · have hne : support j₀ ≠ support j := fun heq ↦ hj (hinj heq).symm
    simp [hHt, Function.update_of_ne hj, hne]

/-- Under `FiniteSupportAssumption`, the expected suffix arrival count from period `t` onward is
at least `pMin * (T - t)`. -/
lemma expSuffixCount_ge_pMin_mul {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} {pMin : ℝ}
    (hfs : FiniteSupportAssumption support P pMin) (t : Fin T) (j : Fin n) :
    pMin * ((T - t.1 : ℕ) : ℝ) ≤ expSuffixCount support P t.1 j := by
  rw [expSuffixCount_def]
  calc pMin * ((T - t.1 : ℕ) : ℝ)
      = ((Finset.univ.filter fun τ : Fin T ↦ t.1 ≤ τ.1).card : ℝ) * pMin := by
        rw [card_filter_le_fin, mul_comm]
    _ = ∑ _τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.1 ≤ τ.1), pMin := by simp
    _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.1 ≤ τ.1), (P τ).real {support j} :=
        Finset.sum_le_sum fun τ _ ↦ hfs.2.2.2 τ j

/-- Under `(P t) (Set.range support)ᶜ = 0` for every `t`, almost every trajectory under
`Measure.pi P` takes values in `Set.range support` at every period. -/
theorem ae_forall_mem_range_support {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} [∀ t, IsProbabilityMeasure (P t)]
    (hsupp : ∀ t : Fin T, (P t) (Set.range support)ᶜ = 0) :
    ∀ᵐ H ∂(Measure.pi P), ∀ t : Fin T, H t ∈ Set.range support := by
  rw [ae_iff]
  have hcompl : {H : Fin T → Θ | ¬ ∀ t : Fin T, H t ∈ Set.range support} =
      ⋃ t : Fin T, (fun H : Fin T → Θ ↦ H t) ⁻¹' (Set.range support)ᶜ := by
    ext H
    simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
  rw [hcompl]
  refine measure_iUnion_null fun t ↦ ?_
  have hmeas_range : MeasurableSet (Set.range support)ᶜ := by
    have hr : Set.range support = ⋃ j : Fin n, ({support j} : Set Θ) := by
      ext θ; simp [eq_comm]
    rw [hr]
    exact (MeasurableSet.iUnion fun j ↦ isClosed_singleton.measurableSet).compl
  rw [(measurePreserving_eval P t).measure_preimage hmeas_range.nullMeasurableSet]
  exact hsupp t

/-- The expectation of `suffixCount support t · j` under `Measure.pi P` equals
`expSuffixCount support P t j`. -/
theorem integral_suffixCount_eq_expSuffixCount {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (t : ℕ) (j : Fin n) :
    ∫ H, suffixCount support t H j ∂(Measure.pi P) = expSuffixCount support P t j := by
  have hint : ∀ τ : Fin T,
      Integrable (fun H : Fin T → Θ ↦
        Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ)) (Measure.pi P) := fun τ ↦
    Integrable.of_bound
      ((measurable_const.indicator isClosed_singleton.measurableSet).comp
        (measurable_pi_apply τ)).aestronglyMeasurable 1
      (Eventually.of_forall fun H ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  simp_rw [suffixCount_def, expSuffixCount_def]
  rw [integral_finsetSum _ fun τ _ ↦ hint τ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_comp_eval
    (measurable_const.indicator isClosed_singleton.measurableSet).aestronglyMeasurable]
  exact integral_indicator_one isClosed_singleton.measurableSet

/-! ### 3. Wasserstein Bound on Expected Arrival Counts -/

/-- For probability measures `Q₁, Q₂` supported on an injective finite set `Set.range support`,
the point mass difference at each type `θ^{(j)}` is bounded by
`(1 / minSupportSep support) * wDist Q₁ Q₂`. -/
theorem abs_measureReal_singleton_sub_le_wDist {k m n : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : Q₁ (Set.range support)ᶜ = 0) (hQ₂ : Q₂ (Set.range support)ᶜ = 0)
    (j : Fin n) :
    |Q₁.real {support j} - Q₂.real {support j}| ≤
      (1 / minSupportSep support) * wDist Q₁ Q₂ := by
  let δ : ℝ := minSupportSep support
  have hδ_pos : 0 < δ := minSupportSep_pos hinj
  let φ : Θ → ℝ := fun θ ↦ max 0 (δ - dist θ (support j))
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hmax (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        exact (by linarith : a ≤ a - b).trans (le_abs_self _)
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        exact (by linarith : b ≤ -(a - b)).trans (neg_le_abs _)
      · simp [max_eq_left ha, max_eq_left hb]
    have h1 := hmax (δ - dist θ₁ (support j)) (δ - dist θ₂ (support j))
    have h2 : |(δ - dist θ₁ (support j)) - (δ - dist θ₂ (support j))| =
        |dist θ₁ (support j) - dist θ₂ (support j)| := by
      rw [show (δ - dist θ₁ (support j)) - (δ - dist θ₂ (support j)) =
        -(dist θ₁ (support j) - dist θ₂ (support j)) by ring, abs_neg]
    exact h1.trans (h2.le.trans (abs_dist_sub_le θ₁ θ₂ (support j)))
  have hφ_int : ∀ Q : Measure Θ, [IsProbabilityMeasure Q] → Integrable φ Q := fun Q _ ↦
    Integrable.of_bound hφ_lip.continuous.measurable.aestronglyMeasurable δ
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le hδ_pos.le (by linarith [dist_nonneg (x := θ) (y := support j)]))
  have hφ_ae : ∀ Q : Measure Θ, Q (Set.range support)ᶜ = 0 →
      φ =ᵐ[Q] Set.indicator ({support j} : Set Θ) (fun _ ↦ δ) := fun Q hQ ↦ by
    have hae : ∀ᵐ θ ∂Q, θ ∈ Set.range support := by rw [ae_iff]; exact hQ
    filter_upwards [hae] with θ hθ
    rcases hθ with ⟨j', rfl⟩
    by_cases hjj' : j' = j
    · subst hjj'; simp [φ, hδ_pos.le]
    · have hdist : δ ≤ dist (support j') (support j) := minSupportSep_le_dist hjj'
      have hne : support j' ≠ support j := fun heq ↦ hjj' (hinj heq)
      simp [φ, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne),
        max_eq_left (sub_nonpos.mpr hdist)]
  have hφ_integral : ∀ Q : Measure Θ, [IsProbabilityMeasure Q] → Q (Set.range support)ᶜ = 0 →
      ∫ θ, φ θ ∂Q = δ * Q.real {support j} := fun Q _ hQ ↦ by
    rw [integral_congr_ae (hφ_ae Q hQ),
      integral_indicator_const δ isClosed_singleton.measurableSet, smul_eq_mul, mul_comm]
  have hone (μ ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμ : μ (Set.range support)ᶜ = 0) (hν : ν (Set.range support)ᶜ = 0) :
      μ.real {support j} - ν.real {support j} ≤ (1 / δ) * wDist μ ν := by
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hφ_lip (hφ_int μ) (hφ_int ν)
    rw [hφ_integral μ hμ, hφ_integral ν hν, ← mul_sub] at hkr
    have htr : (ENNReal.ofReal (δ * (μ.real {support j} - ν.real {support j}))).toReal ≤
        wDist μ ν := by
      rw [wDist_def]
      exact ENNReal.toReal_mono (wassersteinEDist_one_ne_top h μ ν) hkr
    have hle : δ * (μ.real {support j} - ν.real {support j}) ≤ wDist μ ν := by
      rcases le_total 0 (δ * (μ.real {support j} - ν.real {support j})) with hnn | hnp
      · rwa [ENNReal.toReal_ofReal hnn] at htr
      · exact hnp.trans (wDist_nonneg μ ν)
    have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hδ_pos.le)
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul] at hmul
    simpa [one_div] using hmul
  exact abs_sub_le_iff.mpr
    ⟨hone Q₁ Q₂ hQ₁ hQ₂, by rw [wDist_comm h Q₁ Q₂]; exact hone Q₂ Q₁ hQ₂ hQ₁⟩

/-- **Wasserstein expected-count stability (Appendix D.1, L1834)**: for distribution profiles
`P, Phat` supported on `Set.range support`,
`|E_P[H_j(t)] - E_{Phat}[H_j(t)]| ≤ (1 / minSupportSep support) * wbdb P Phat`. -/
theorem abs_expSuffixCount_sub_le_wbdb {k m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
    {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne X f g q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    (P Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Phat t)]
    (hP : ∀ t : Fin T, (P t) (Set.range support)ᶜ = 0)
    (hPhat : ∀ t : Fin T, (Phat t) (Set.range support)ᶜ = 0)
    (t : ℕ) (j : Fin n) :
    |expSuffixCount support P t j - expSuffixCount support Phat t j| ≤
      (1 / minSupportSep support) * wbdb P Phat := by
  rw [expSuffixCount_def, expSuffixCount_def, wbdb_def, ← Finset.sum_sub_distrib]
  have hδ_pos : 0 < minSupportSep support := minSupportSep_pos hinj
  calc |∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
          ((P τ).real {support j} - (Phat τ).real {support j})|
      ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
          |(P τ).real {support j} - (Phat τ).real {support j}| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
          (1 / minSupportSep support) * wDist (P τ) (Phat τ) :=
        Finset.sum_le_sum fun τ _ ↦
          abs_measureReal_singleton_sub_le_wDist h hinj (P τ) (Phat τ) (hP τ) (hPhat τ) j
    _ = (1 / minSupportSep support) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), wDist (P τ) (Phat τ) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / minSupportSep support) * ∑ τ : Fin T, wDist (P τ) (Phat τ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun τ ↦ wDist_nonneg (P τ) (Phat τ))
          (one_div_nonneg.mpr hδ_pos.le)

/-! ### 4. Hoeffding Concentration for Suffix Arrival Counts -/

/-- Coordinatewise two-sided Hoeffding inequality for suffix arrival counts:
`P(|H_j(t) - E[H_j(t)]| ≥ ε) ≤ 2 * exp(-2 * ε^2 / (T - t))`. -/
theorem hoeffding_suffixCount_coord {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (t : Fin T) (j : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi P).real
        {H : Fin T → Θ | ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := by
  let s : Finset (Fin T) := Finset.univ.filter fun τ : Fin T ↦ t.1 ≤ τ.1
  have hs_card : s.card = T - t.1 := card_filter_le_fin T t.1
  have hN_pos : (0 : ℝ) < ((T - t.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt t.2
  let ind : Θ → ℝ := Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ))
  have hind_meas : Measurable ind := measurable_const.indicator isClosed_singleton.measurableSet
  let Y : Fin T → (Fin T → Θ) → ℝ := fun τ H ↦ ind (H τ) - (P τ).real {support j}
  have hY_indep : iIndepFun Y (Measure.pi P) :=
    iIndepFun_pi (X := fun τ θ ↦ ind θ - (P τ).real {support j})
      fun τ ↦ (hind_meas.sub measurable_const).aemeasurable
  have hnegY_indep : iIndepFun (fun τ H ↦ -Y τ H) (Measure.pi P) :=
    iIndepFun_pi (X := fun τ θ ↦ -(ind θ - (P τ).real {support j}))
      fun τ ↦ (hind_meas.sub measurable_const).neg.aemeasurable
  have hY_subG : ∀ τ : Fin T, HasSubgaussianMGF (Y τ) (1 / 4 : ℝ≥0) (Measure.pi P) := fun τ ↦ by
    have hmean : ∫ H, ind (H τ) ∂(Measure.pi P) = (P τ).real {support j} := by
      rw [integral_comp_eval hind_meas.aestronglyMeasurable]
      exact integral_indicator_one isClosed_singleton.measurableSet
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi P)
      (X := fun H : Fin T → Θ ↦ ind (H τ)) (a := 0) (b := 1)
      (hind_meas.comp (measurable_pi_apply τ)).aemeasurable
      (Eventually.of_forall fun H ↦
        ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
          Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩)
    have hparam : ((‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2) = (1 / 4 : ℝ≥0) := by ext; norm_num
    rw [hmean, hparam] at hsg
    exact hsg
  have hsum_eq : ∀ H : Fin T → Θ,
      ∑ τ ∈ s, Y τ H = suffixCount support t.1 H j - expSuffixCount support P t.1 j := fun H ↦ by
    simp only [Y, ind, suffixCount_def, expSuffixCount_def, Finset.sum_sub_distrib, s]
  have hdenom : 2 * (((∑ _τ ∈ s, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) = ((T - t.1 : ℕ) : ℝ) / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hs_card, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hexp_eq : -ε ^ 2 / (2 * (((∑ _τ ∈ s, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) =
      -2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ) := by
    rw [hdenom]; field_simp [hN_pos.ne']
  have hpos_tail : (Measure.pi P).real
      {H : Fin T → Θ | ε ≤ suffixCount support t.1 H j - expSuffixCount support P t.1 j} ≤
      Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s := s)
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (fun τ _ ↦ hY_subG τ) hε
    simpa only [hsum_eq, hexp_eq] using h
  have hneg_tail : (Measure.pi P).real
      {H : Fin T → Θ | ε ≤ -(suffixCount support t.1 H j - expSuffixCount support P t.1 j)} ≤
      Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegY_indep (s := s)
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (fun τ _ ↦ (hY_subG τ).neg) hε
    have hsum_neg : ∀ H : Fin T → Θ,
        ∑ τ ∈ s, -Y τ H = -(suffixCount support t.1 H j - expSuffixCount support P t.1 j) :=
      fun H ↦ by rw [Finset.sum_neg_distrib, hsum_eq]
    simpa only [hsum_neg, hexp_eq] using h
  have hunion :
      {H : Fin T → Θ | ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} =
        {H : Fin T → Θ | ε ≤ suffixCount support t.1 H j - expSuffixCount support P t.1 j} ∪
        {H : Fin T → Θ | ε ≤ -(suffixCount support t.1 H j - expSuffixCount support P t.1 j)} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [hunion]
  calc (Measure.pi P).real
          ({H | ε ≤ suffixCount support t.1 H j - expSuffixCount support P t.1 j} ∪
            {H | ε ≤ -(suffixCount support t.1 H j - expSuffixCount support P t.1 j)})
      ≤ (Measure.pi P).real
          {H | ε ≤ suffixCount support t.1 H j - expSuffixCount support P t.1 j} +
        (Measure.pi P).real
          {H | ε ≤ -(suffixCount support t.1 H j - expSuffixCount support P t.1 j)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) +
        Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := (two_mul _).symm

/-- Union-bound Hoeffding inequality across all `n` support types (Appendix D.1, L1830):
`P(∃ j, |H_j(t) - E[H_j(t)]| ≥ ε) ≤ 2 n * exp(-2 * ε^2 / (T - t))`. -/
theorem hoeffding_suffixCount_sup {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (t : Fin T) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi P).real
        {H : Fin T → Θ | ∃ j : Fin n,
          ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} ≤
      2 * (n : ℝ) * Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := by
  have hunion :
      {H : Fin T → Θ | ∃ j : Fin n,
          ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          {H : Fin T → Θ | ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} := by
    ext H; simp
  rw [hunion]
  calc (Measure.pi P).real
          (⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {H : Fin T → Θ | ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|})
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)),
          (Measure.pi P).real
            {H : Fin T → Θ | ε ≤ |suffixCount support t.1 H j - expSuffixCount support P t.1 j|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          2 * Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hoeffding_suffixCount_coord support P t j hε
    _ = 2 * (n : ℝ) * Real.exp (-2 * ε ^ 2 / ((T - t.1 : ℕ) : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### 5. Remark (`eqn:concentration`) Non-Example: Sublinear WBNB Without Concentration -/

/-- Concentration condition `\eqref{eqn:concentration}` from the Remark in Appendix D.1 (L1877),
written in 0-indexed coordinates (so 1-indexed `T - t` is `T - t.1 - 1` for `t.1 + 1 < T`). -/
def ConcentrationCondition {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ)
    (κ₁ κ₂ cBound : Fin n → ℝ) : Prop :=
  ∀ (j : Fin n) (t : Fin T), (t.1 : ℝ) + κ₂ j ≤ (T : ℝ) → t.1 + 1 < T →
    (Measure.pi P).real
      {H : Fin T → Θ |
        expSuffixCount support P t.1 j / (2 * κ₁ j) ≤
          ((Finset.univ.sup fun j' : Fin n ↦
            ‖suffixCount support t.1 H j' - expSuffixCount support P t.1 j'‖₊ : ℝ≥0) : ℝ)} ≤
      cBound j / ((T : ℝ) - (t.1 : ℝ) - 1) ^ 2

@[simp]
lemma concentrationCondition_iff {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} {κ₁ κ₂ cBound : Fin n → ℝ} :
    ConcentrationCondition support P κ₁ κ₂ cBound ↔
      ∀ (j : Fin n) (t : Fin T), (t.1 : ℝ) + κ₂ j ≤ (T : ℝ) → t.1 + 1 < T →
        (Measure.pi P).real
          {H : Fin T → Θ |
            expSuffixCount support P t.1 j / (2 * κ₁ j) ≤
              ((Finset.univ.sup fun j' : Fin n ↦
                ‖suffixCount support t.1 H j' - expSuffixCount support P t.1 j'‖₊ : ℝ≥0) : ℝ)} ≤
          cBound j / ((T : ℝ) - (t.1 : ℝ) - 1) ^ 2 := by rfl

/-- Two-point support `{0, 1} ⊆ [0, 1]` for the Remark (`\eqref{eqn:concentration}`)
non-example. -/
def remarkSupport : Fin 2 → Set.Icc (0 : ℝ) 1 :=
  ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩]

/-- Two-point distribution `(1 - p) δ_0 + p δ_1` on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def twoPointMeasure (p : ℝ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (remarkSupport 0) +
    ENNReal.ofReal p • Measure.dirac (remarkSupport 1)

/-- First regime distribution `P_1 = (1/2) δ_0 + (1/2) δ_1` in the Remark non-example. -/
noncomputable def remarkP1 : Measure (Set.Icc (0 : ℝ) 1) :=
  twoPointMeasure (1 / 2)

/-- Second regime distribution `P_2 = δ_0` (putting zero mass on `θ^{(1)} = 1`) in the Remark
non-example. -/
noncomputable def remarkP2 : Measure (Set.Icc (0 : ℝ) 1) :=
  twoPointMeasure 0

/-- Two-regime distribution profile from the Remark (L1881): `P_t = P_1` for `t < T - ⌊√T⌋` and
`P_t = P_2` for `t ≥ T - ⌊√T⌋`. -/
noncomputable def remarkProfile (T : ℕ) (t : Fin T) : Measure (Set.Icc (0 : ℝ) 1) :=
  if t.1 < T - Nat.sqrt T then remarkP1 else remarkP2

/-- `twoPointMeasure p` is a probability measure for every `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure p) := by
  constructor
  simp only [twoPointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
    sub_add_cancel, ENNReal.ofReal_one]

/-- Every marginal of `remarkProfile T` is a probability measure. -/
theorem isProbabilityMeasure_remarkProfile (T : ℕ) (t : Fin T) :
    IsProbabilityMeasure (remarkProfile T t) := by
  dsimp only [remarkProfile]
  split_ifs
  · exact isProbabilityMeasure_twoPointMeasure (by norm_num) (by norm_num)
  · exact isProbabilityMeasure_twoPointMeasure le_rfl zero_le_one

private lemma edist_remarkSupport_zero_one :
    edist (remarkSupport 0) (remarkSupport 1) = 1 := by
  rw [edist_dist, Subtype.dist_eq]
  simp [remarkSupport]

private lemma wDist_twoPointMeasure_le_of_le {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    wDist (twoPointMeasure p₁) (twoPointMeasure p₂) ≤ p₂ - p₁ := by
  let S := Set.Icc (0 : ℝ) 1
  let θ₀ : S := remarkSupport 0
  let θ₁ : S := remarkSupport 1
  let π : Measure (S × S) :=
    ENNReal.ofReal (1 - p₂) • Measure.dirac (θ₀, θ₀) +
      ENNReal.ofReal p₁ • Measure.dirac (θ₁, θ₁) +
      ENNReal.ofReal (p₂ - p₁) • Measure.dirac (θ₀, θ₁)
  have hfst : π.fst = twoPointMeasure p₁ := by
    ext E hE
    rw [Measure.fst, Measure.map_apply (measurable_fst : Measurable (Prod.fst : S × S → S)) hE]
    have hpre : MeasurableSet ((Prod.fst : S × S → S) ⁻¹' E) := measurable_fst hE
    simp only [π, twoPointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hE, θ₀, θ₁]
    have hadd : ENNReal.ofReal (1 - p₂) + ENNReal.ofReal (p₂ - p₁) = ENNReal.ofReal (1 - p₁) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp₂1) (sub_nonneg.mpr hp₁₂)]; congr 1; ring
    calc ENNReal.ofReal (1 - p₂) * E.indicator 1 (remarkSupport 0) +
            ENNReal.ofReal p₁ * E.indicator 1 (remarkSupport 1) +
            ENNReal.ofReal (p₂ - p₁) * E.indicator 1 (remarkSupport 0)
        = (ENNReal.ofReal (1 - p₂) + ENNReal.ofReal (p₂ - p₁)) * E.indicator 1 (remarkSupport 0) +
            ENNReal.ofReal p₁ * E.indicator 1 (remarkSupport 1) := by ring
      _ = ENNReal.ofReal (1 - p₁) * E.indicator 1 (remarkSupport 0) +
            ENNReal.ofReal p₁ * E.indicator 1 (remarkSupport 1) := by rw [hadd]
  have hsnd : π.snd = twoPointMeasure p₂ := by
    ext E hE
    rw [Measure.snd, Measure.map_apply (measurable_snd : Measurable (Prod.snd : S × S → S)) hE]
    have hpre : MeasurableSet ((Prod.snd : S × S → S) ⁻¹' E) := measurable_snd hE
    simp only [π, twoPointMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hE, θ₀, θ₁]
    have hadd : ENNReal.ofReal p₁ + ENNReal.ofReal (p₂ - p₁) = ENNReal.ofReal p₂ := by
      rw [← ENNReal.ofReal_add hp₁0 (sub_nonneg.mpr hp₁₂)]; congr 1; ring
    calc ENNReal.ofReal (1 - p₂) * E.indicator 1 (remarkSupport 0) +
            ENNReal.ofReal p₁ * E.indicator 1 (remarkSupport 1) +
            ENNReal.ofReal (p₂ - p₁) * E.indicator 1 (remarkSupport 1)
        = ENNReal.ofReal (1 - p₂) * E.indicator 1 (remarkSupport 0) +
            (ENNReal.ofReal p₁ + ENNReal.ofReal (p₂ - p₁)) * E.indicator 1 (remarkSupport 1) := by
          ring
      _ = ENNReal.ofReal (1 - p₂) * E.indicator 1 (remarkSupport 0) +
            ENNReal.ofReal p₂ * E.indicator 1 (remarkSupport 1) := by rw [hadd]
  have hed_meas : Measurable (fun z : S × S ↦ edist z.1 z.2) := continuous_edist.measurable
  have hed_le : TauCeti.wassersteinEDist 1 (twoPointMeasure p₁) (twoPointMeasure p₂) ≤
      ENNReal.ofReal (p₂ - p₁) := by
    calc TauCeti.wassersteinEDist 1 (twoPointMeasure p₁) (twoPointMeasure p₂)
        ≤ eLpNorm (fun z : S × S ↦ edist z.1 z.2) 1 π :=
          TauCeti.wassersteinEDist_le ⟨hfst, hsnd⟩ 1
      _ = ∫⁻ z, edist z.1 z.2 ∂π := by
          simp [eLpNorm, eLpNorm', hed_meas.aestronglyMeasurable]
      _ = ENNReal.ofReal (p₂ - p₁) := by
          simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hed_meas,
            edist_self, mul_zero, zero_add, smul_eq_mul, θ₀, θ₁]
          rw [edist_remarkSupport_zero_one, mul_one]
  rw [wDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁₂))

private lemma wDist_twoPointMeasure_le {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    wDist (twoPointMeasure p₁) (twoPointMeasure p₂) ≤ |p₁ - p₂| := by
  rcases le_total p₁ p₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact wDist_twoPointMeasure_le_of_le hp₁0 hle hp₂1
  · have hcomm : wDist (twoPointMeasure p₁) (twoPointMeasure p₂) =
        wDist (twoPointMeasure p₂) (twoPointMeasure p₁) := by
      rw [wDist_def, wDist_def, TauCeti.wassersteinEDist_comm continuous_edist.measurable]
    rw [hcomm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact wDist_twoPointMeasure_le_of_le hp₂0 hle hp₁1

/-- **Remark (L1881), part 1**: the two-regime profile `remarkProfile T` has sublinear WBNB,
specifically `wbnb (remarkProfile T) ≤ √T`. -/
theorem wbnb_remarkProfile_le_sqrt (T : ℕ) :
    wbnb (remarkProfile T) ≤ Real.sqrt (T : ℝ) := by
  by_cases hT : T = 0
  · subst hT; simp [wbnb_def]
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    let s : ℕ := Nat.sqrt T
    let k : ℕ := T - s
    have hs_le : s ≤ T := Nat.sqrt_le_self T
    have hks : k + s = T := Nat.sub_add_cancel hs_le
    let pBar : ℝ := (k : ℝ) / (2 * (T : ℝ))
    have hpBar0 : 0 ≤ pBar := by positivity
    have hpBar_half : pBar ≤ 1 / 2 := by
      dsimp only [pBar]
      have hk_le : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T s
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpBar1 : pBar ≤ 1 := hpBar_half.trans (by norm_num)
    have hcard_lt : (Finset.univ.filter fun t : Fin T ↦ t.1 < k).card = k := by
      have hsub : Finset.univ.filter (fun t : Fin T ↦ t.1 < k) =
          Finset.univ.image
            (fun j : Fin k ↦ (⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le T s)⟩ : Fin T)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [hsub, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (congrArg (Fin.val : Fin T → ℕ) hab)
    have hcard_ge : (Finset.univ.filter fun t : Fin T ↦ ¬ t.1 < k).card = s := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
        (p := fun t : Fin T ↦ t.1 < k)
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hmix : uniformMixture (remarkProfile T) = twoPointMeasure pBar := by
      rw [uniformMixture_def]
      have hsum : ∑ t : Fin T, remarkProfile T t =
          (k : ℝ≥0∞) • remarkP1 + (s : ℝ≥0∞) • remarkP2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.1 < k)]
        have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < k), remarkProfile T t =
            (k : ℝ≥0∞) • remarkP1 := by
          have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < k),
              remarkProfile T t = remarkP1 := fun t ht ↦ by
            simp only [Finset.mem_filter] at ht; simp [remarkProfile, k, s, ht.2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_lt,
            ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
        have h2 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < k), remarkProfile T t =
            (s : ℝ≥0∞) • remarkP2 := by
          have hcongr : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < k),
              remarkProfile T t = remarkP2 := fun t ht ↦ by
            simp only [Finset.mem_filter] at ht; simp [remarkProfile, k, s, ht.2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_ge,
            ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
        rw [h1, h2]
      rw [hsum]
      ext E _
      simp only [remarkP1, remarkP2, twoPointMeasure, FunLike.coe_smul, FunLike.coe_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_zero, ENNReal.ofReal_zero, zero_mul,
        add_zero, ENNReal.ofReal_one, one_mul]
      have hinv : (T : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((T : ℝ)⁻¹) := by
        rw [← ENNReal.ofReal_natCast T, ENNReal.ofReal_inv_of_pos hT_rpos]
      have h1 : (T : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / 2) + (s : ℝ≥0∞)) =
          ENNReal.ofReal (1 - pBar) := by
        have hks_r : (k : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast hks
        rw [hinv, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast s,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg s),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hT_rpos.le)]
        congr 1; dsimp only [pBar]; field_simp [hT_rpos.ne']; linarith
      have h2 : (T : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * ENNReal.ofReal (1 / 2)) = ENNReal.ofReal pBar := by
        rw [hinv, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hT_rpos.le)]
        congr 1; dsimp only [pBar]; field_simp [hT_rpos.ne']
      calc (T : ℝ≥0∞)⁻¹ *
              ((k : ℝ≥0∞) * (ENNReal.ofReal (1 - 1 / 2) * Measure.dirac (remarkSupport 0) E +
                ENNReal.ofReal (1 / 2) * Measure.dirac (remarkSupport 1) E) +
              (s : ℝ≥0∞) * Measure.dirac (remarkSupport 0) E)
          = ((T : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / 2) + (s : ℝ≥0∞))) *
                Measure.dirac (remarkSupport 0) E +
              ((T : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * ENNReal.ofReal (1 / 2))) *
                Measure.dirac (remarkSupport 1) E := by ring
        _ = ENNReal.ofReal (1 - pBar) * Measure.dirac (remarkSupport 0) E +
              ENNReal.ofReal pBar * Measure.dirac (remarkSupport 1) E := by rw [h1, h2]
    rw [wbnb_def, hmix,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.1 < k)]
    have hP1_le : wDist remarkP1 (twoPointMeasure pBar) ≤ (s : ℝ) / (2 * (T : ℝ)) := by
      have hle := wDist_twoPointMeasure_le (p₁ := 1 / 2) (p₂ := pBar)
        (by norm_num) (by norm_num) hpBar0 hpBar1
      have hks_r : (k : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast hks
      have habs : |(1 / 2 : ℝ) - pBar| = (s : ℝ) / (2 * (T : ℝ)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hpBar_half)]
        dsimp only [pBar]; field_simp [hT_rpos.ne']; linarith
      exact hle.trans_eq habs
    have hP2_le : wDist remarkP2 (twoPointMeasure pBar) ≤ (k : ℝ) / (2 * (T : ℝ)) := by
      have hle := wDist_twoPointMeasure_le (p₁ := 0) (p₂ := pBar)
        le_rfl zero_le_one hpBar0 hpBar1
      have habs : |(0 : ℝ) - pBar| = (k : ℝ) / (2 * (T : ℝ)) := by
        rw [zero_sub, abs_neg, abs_of_nonneg hpBar0]
      exact hle.trans_eq habs
    have hsum1 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < k),
        wDist (remarkProfile T t) (twoPointMeasure pBar) ≤
          (k : ℝ) * ((s : ℝ) / (2 * (T : ℝ))) := by
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < k),
              wDist (remarkProfile T t) (twoPointMeasure pBar)
          ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < k),
              (s : ℝ) / (2 * (T : ℝ)) := Finset.sum_le_sum fun t ht ↦ by
            simp only [Finset.mem_filter] at ht
            simpa [remarkProfile, k, s, ht.2] using hP1_le
        _ = (k : ℝ) * ((s : ℝ) / (2 * (T : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_lt]
    have hsum2 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < k),
        wDist (remarkProfile T t) (twoPointMeasure pBar) ≤
          (s : ℝ) * ((k : ℝ) / (2 * (T : ℝ))) := by
      calc ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < k),
              wDist (remarkProfile T t) (twoPointMeasure pBar)
          ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.1 < k),
              (k : ℝ) / (2 * (T : ℝ)) := Finset.sum_le_sum fun t ht ↦ by
            simp only [Finset.mem_filter] at ht
            simpa [remarkProfile, k, s, ht.2] using hP2_le
        _ = (s : ℝ) * ((k : ℝ) / (2 * (T : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_ge]
    have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg T), sq]
      exact_mod_cast Nat.sqrt_le T
    have hk_le_T : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T s
    have hcomb : (k : ℝ) * ((s : ℝ) / (2 * (T : ℝ))) + (s : ℝ) * ((k : ℝ) / (2 * (T : ℝ))) ≤
        (s : ℝ) := by
      have heq : (k : ℝ) * ((s : ℝ) / (2 * (T : ℝ))) + (s : ℝ) * ((k : ℝ) / (2 * (T : ℝ))) =
          ((k : ℝ) / (T : ℝ)) * (s : ℝ) := by field_simp [hT_rpos.ne']; ring
      rw [heq]
      exact mul_le_of_le_one_left (Nat.cast_nonneg s) ((div_le_one hT_rpos).mpr hk_le_T)
    linarith

private lemma remarkP2_real_one : remarkP2.real {remarkSupport 1} = 0 := by
  have hne : remarkSupport 0 ≠ remarkSupport 1 := by
    intro heq
    have := congrArg Subtype.val heq
    norm_num [remarkSupport] at this
  simp [remarkP2, twoPointMeasure, Measure.real,
    Measure.dirac_apply' _ isClosed_singleton.measurableSet,
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]

/-- In the second regime `t ≥ T - ⌊√T⌋`, the expected future arrival count of type `1` is zero. -/
theorem expSuffixCount_remarkProfile_eq_zero (T t : ℕ) (ht : T - Nat.sqrt T ≤ t) :
    expSuffixCount remarkSupport (remarkProfile T) t 1 = 0 := by
  rw [expSuffixCount_def]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  have hnotlt : ¬ τ.1 < T - Nat.sqrt T := not_lt.mpr (ht.trans hτ)
  simp [remarkProfile, hnotlt, remarkP2_real_one]

/-- **Remark (L1881), part 2a**: for every `T ≥ 1`, `remarkProfile T` violates Assumption 2
(`FiniteSupportAssumption`) for every `pMin`. -/
theorem not_finiteSupportAssumption_remarkProfile {T : ℕ} (hT : 1 ≤ T) (pMin : ℝ) :
    ¬ FiniteSupportAssumption remarkSupport (remarkProfile T) pMin := by
  intro hfs
  let tLast : Fin T := ⟨T - 1, by omega⟩
  have hsqrt_pos : 1 ≤ Nat.sqrt T := Nat.le_sqrt.mpr (by omega)
  have hnotlt : ¬ tLast.1 < T - Nat.sqrt T := by dsimp only [tLast]; omega
  have hle := hfs.2.2.2 tLast 1
  simp only [remarkProfile, hnotlt, ↓reduceIte, remarkP2_real_one] at hle
  linarith [hfs.2.1]

/-- **Remark (L1881), part 2b**: no fixed tuple of constants `(κ₁, κ₂, cBound)` satisfies the
concentration condition `\eqref{eqn:concentration}` for `remarkProfile T` across all horizons
`T : ℕ`. -/
theorem not_concentrationCondition_remarkProfile (κ₁ κ₂ cBound : Fin 2 → ℝ) :
    ∃ T : ℕ, ¬ ConcentrationCondition remarkSupport (remarkProfile T) κ₁ κ₂ cBound := by
  let M : ℕ := max 2 (max (Nat.ceil (κ₂ 1) + 1) (Nat.ceil (Real.sqrt (max 0 (cBound 1))) + 2))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_k2 : Nat.ceil (κ₂ 1) + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_c : Nat.ceil (Real.sqrt (max 0 (cBound 1))) + 2 ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M * M, fun hcond ↦ ?_⟩
  have hsqrt : Nat.sqrt (M * M) = M := Nat.sqrt_eq M
  have hM_le : M ≤ M * M := Nat.le_mul_self M
  let t : Fin (M * M) := ⟨M * M - M, by omega⟩
  have hprob : ∀ τ : Fin (M * M), IsProbabilityMeasure (remarkProfile (M * M) τ) :=
    isProbabilityMeasure_remarkProfile (M * M)
  have ht_k2 : (t.1 : ℝ) + κ₂ 1 ≤ ((M * M : ℕ) : ℝ) := by
    have h1 : κ₂ 1 ≤ (Nat.ceil (κ₂ 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (κ₂ 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil (κ₂ 1) ≤ M)
    have h3 : ((M * M - M : ℕ) : ℝ) + (M : ℝ) = ((M * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hM_le
    dsimp only [t]; linarith
  have hineq := hcond 1 t ht_k2 (by dsimp only [t]; omega)
  have hexp0 : expSuffixCount remarkSupport (remarkProfile (M * M)) t.1 1 = 0 :=
    expSuffixCount_remarkProfile_eq_zero (M * M) t.1 (by dsimp only [t]; omega)
  rw [hexp0, zero_div] at hineq
  have huniv :
      {H : Fin (M * M) → Set.Icc (0 : ℝ) 1 |
        0 ≤ ((Finset.univ.sup fun j' : Fin 2 ↦
          ‖suffixCount remarkSupport t.1 H j' -
            expSuffixCount remarkSupport (remarkProfile (M * M)) t.1 j'‖₊ : ℝ≥0) : ℝ)} =
        Set.univ := by ext H; simp
  rw [huniv, probReal_univ] at hineq
  have hden_eq : ((M * M : ℕ) : ℝ) - (t.1 : ℝ) - 1 = (M : ℝ) - 1 := by
    have h3 : ((M * M - M : ℕ) : ℝ) + (M : ℝ) = ((M * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hM_le
    dsimp only [t]; linarith
  have hM1_gt : Real.sqrt (max 0 (cBound 1)) < (M : ℝ) - 1 := by
    have h1 : Real.sqrt (max 0 (cBound 1)) ≤ (Nat.ceil (Real.sqrt (max 0 (cBound 1))) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt (max 0 (cBound 1))) : ℝ) + 1 < (M : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.sqrt (max 0 (cBound 1))) + 1 < M)
    linarith
  have hM1_pos : 0 < (M : ℝ) - 1 := lt_of_le_of_lt (Real.sqrt_nonneg _) hM1_gt
  have hsq_gt : cBound 1 < ((M : ℝ) - 1) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max 0 (cBound 1))]) hM1_gt
    rw [Real.sq_sqrt (le_max_left 0 _)] at hsq
    exact (le_max_right 0 _).trans_lt hsq
  rw [hden_eq] at hineq
  have hlt1 : cBound 1 / ((M : ℝ) - 1) ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hM1_pos)).mpr hsq_gt
  linarith

end Papers.arxiv_2012_06961
