module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.AdaptedDrift

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.ConditionalProbability

/-!
# Critical `L²` Drift Lower Bound under Non-Exceeding Expected Clearances

This module establishes `not_bounded_L2_age_of_condExp_clr_le`: no nonempty subset `K` of queues
with `0 < lam i < 1` in an `IsAdaptedQueuingSystem` can simultaneously satisfy
`P[∑_{i ∈ K} W_{s,i} | ℱ s] ≤ arrivalSum lam K` a.e. for all `s` and have uniformly bounded
second moments `∫ (evalAge 0 route coin gap t ω i) ^ 2 ∂P ≤ C_i` for every `i ∈ K`.

## Main declarations

* `Papers.arxiv_2011_10205.not_bounded_L2_age_of_condExp_clr_le`

## Source correspondence

* Queue stability and infeasibility (`arXiv:2011.10205v1`, Theorem 2.1,
  Theorem 4.4): `not_bounded_L2_age_of_condExp_clr_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma cd_projIcc_ne_zero {x : ℝ} (hx : 0 < x) :
    Set.projIcc 0 1 zero_le_one x ≠ 0 := by
  intro h; have hval : (Set.projIcc 0 1 zero_le_one x : ℝ) = 0 := congrArg Subtype.val h
  rw [Set.coe_projIcc] at hval
  linarith [lt_max_of_lt_right (b := (0 : ℝ)) (lt_min zero_lt_one hx)]

private lemma cd_coe_projIcc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

private lemma cd_measurable_of_comap_le {Ω α : Type*} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} (hle : MeasurableSpace.comap f inferInstance ≤ m') :
    Measurable f :=
  fun _ hs ↦ hle _ ⟨_, hs, rfl⟩

private lemma cd_measurable_stepCleared {n m : ℕ} {Ω : Type*} [m' : MeasurableSpace Ω]
    {t : ℕ} {ts : Ω → Fin n → ℤ} {r : Ω → Fin n → Fin m} {c : Ω → Fin m → Bool}
    (hts : Measurable ts) (hr : Measurable r) (hc : Measurable c) (i : Fin n) :
    Measurable (fun ω ↦ stepCleared t (ts ω) (r ω) (c ω) i) := by
  let Φ : (Fin n → ℤ) × (Fin n → Fin m) × (Fin m → Bool) → ℝ :=
    fun u ↦ stepCleared t u.1 u.2.1 u.2.2 i
  exact (Measurable.of_discrete (f := Φ)).comp (hts.prodMk (hr.prodMk hc))

private lemma cd_measurable_sum {ι Ω : Type*} [m' : MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.measurable_sum s hf

private lemma cd_measurable_const_mul {Ω : Type*} [m' : MeasurableSpace Ω]
    (c : ℝ) {f : Ω → ℝ} (hf : Measurable f) : Measurable (fun ω ↦ c * f ω) :=
  hf.const_mul c

private lemma cd_measurable_const_sub {Ω : Type*} [m' : MeasurableSpace Ω]
    (c : ℝ) {f : Ω → ℝ} (hf : Measurable f) : Measurable (fun ω ↦ c - f ω) :=
  measurable_const.sub hf

private lemma cd_measurable_sup' {ι Ω : Type*} [m' : MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ q ∈ s, Measurable (f q)) :
    Measurable (fun ω ↦ s.sup' hs (fun q ↦ f q ω)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons q t hqt ih =>
    by_cases ht : t.Nonempty
    · rw [show (fun ω ↦ (Finset.cons q t hqt).sup' hs (fun x ↦ f x ω)) =
          fun ω ↦ max (f q ω) (t.sup' ht (fun x ↦ f x ω)) by ext ω; rw [Finset.sup'_cons ht]]
      exact (hf q (Finset.mem_cons_self q t)).max
        (ih ht fun x hx ↦ hf x (Finset.mem_cons.mpr (Or.inr hx)))
    · rcases Finset.not_nonempty_iff_eq_empty.mp ht with rfl
      simpa using hf q (Finset.mem_cons_self q ∅)

private lemma cd_indepFun_indicator_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ P)
    {s : Set Ω} (hs : MeasurableSet[m₁] s) {h : Ω → ℝ} (hh : Measurable[m₁] h)
    {g : Ω → ℝ} (hg : Measurable[m₂] g) :
    (fun ω ↦ s.indicator h ω) ⟂ᵢ[P] g := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun R T hR hT ↦ ?_
  have h1 : MeasurableSet[m₁] (s.indicator h ⁻¹' R) := (hh.indicator hs) hR
  exact (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hind _ _ h1 (hg hT)

private lemma cd_indepFun_of_indep_meas {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ P)
    {f : Ω → α} {g : Ω → β} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    f ⟂ᵢ[P] g := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S T hS hT ↦ ?_
  exact (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hind _ _ (hf hS) (hg hT)

private lemma cd_measurableSet_exists_mem_eq_one {ι Ω : Type*} [m' : MeasurableSpace Ω]
    {K : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ K, Measurable (f i)) :
    MeasurableSet {ω | ∃ i ∈ K, f i ω = 1} := by
  rw [show {ω : Ω | ∃ i ∈ K, f i ω = 1} = ⋃ i ∈ K, {ω | f i ω = 1} by ext ω; simp]
  exact Finset.measurableSet_biUnion K fun i hi ↦ measurableSet_eq_fun (hf i hi) measurable_const

private abbrev cdStepMS {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (route : ℕ → Ω → Fin n → Fin m) (coin : ℕ → Ω → Fin m → Bool)
    (s : ℕ) : MeasurableSpace Ω :=
  (ℱ s ⊔ MeasurableSpace.comap (route s) inferInstance) ⊔
    MeasurableSpace.comap (coin s) inferInstance

private lemma cd_measurable_mono {Ω α : Type*} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : Measurable[m₁] f) (hle : m₁ ≤ m₂) : Measurable[m₂] f :=
  hf.mono hle le_rfl

private lemma condExp_Δ_and_drift_sq {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {K : Finset (Fin n)} (hK : K.Nonempty)
    (h_clr_le : ∀ s : ℕ,
      P[fun ω ↦ ∑ i ∈ K, stepCleared s (evalTimestamp 0 route coin gap s ω)
          (route s ω) (coin s ω) i | ℱ s] ≤ᵐ[P] fun _ ↦ arrivalSum lam K)
    (s : ℕ)
    (hΔ_L1 : Integrable (fun ω ↦ ∑ i ∈ K, lam i *
      (1 - stepCleared s (evalTimestamp 0 route coin gap s ω)
        (route s ω) (coin s ω) i * (gap s ω i : ℝ))) P)
    (hΔ_L2 : Integrable (fun ω ↦ (∑ i ∈ K, lam i *
      (1 - stepCleared s (evalTimestamp 0 route coin gap s ω)
        (route s ω) (coin s ω) i * (gap s ω i : ℝ))) ^ 2) P) :
    let W : Ω → Fin n → ℝ := fun ω i ↦
      stepCleared s (evalTimestamp 0 route coin gap s ω) (route s ω) (coin s ω) i
    let Δ : Ω → ℝ := fun ω ↦ ∑ i ∈ K, lam i * (1 - W ω i * (gap s ω i : ℝ))
    let a : Ω → ℝ := P[Δ | ℱ s]
    let d : Ω → ℝ := fun ω ↦ Δ ω - a ω
    let a' : Ω → ℝ := fun ω ↦ min (max (a ω) 0) (arrivalSum lam K)
    let δ₁ : ℝ := K.inf' hK (fun i ↦ 1 - lam i)
    let κ : ℝ := δ₁ ^ 2 * (∏ i : Fin n, lam i) / (K.card : ℝ)
    a =ᵐ[P] a' ∧
    (∀ ω, 0 ≤ a' ω ∧ a' ω ≤ arrivalSum lam K) ∧
    StronglyMeasurable[ℱ s] a' ∧
    Integrable d P ∧
    Integrable (fun ω ↦ (d ω) ^ 2) P ∧
    ∫ ω, d ω ∂P = 0 ∧
    κ * (arrivalSum lam K - ∫ ω, a' ω ∂P) ≤ ∫ ω, (d ω) ^ 2 ∂P := by
  intro W Δ a d a' δ₁ κ
  let a_sum : ℝ := arrivalSum lam K
  have hroute_m : Measurable[mΩ] (route s) := (hsys.route_meas s).mono (ℱ.le (s + 1)) le_rfl
  have hcoin_m : Measurable[mΩ] (coin s) := (hsys.coin_meas s).mono (ℱ.le (s + 1)) le_rfl
  have hm_s_le : cdStepMS ℱ route coin s ≤ mΩ :=
    sup_le (sup_le (ℱ.le s) hroute_m.comap_le) hcoin_m.comap_le
  have hFs_le : ℱ s ≤ cdStepMS ℱ route coin s := le_trans le_sup_left le_sup_left
  have hW_ms : ∀ i : Fin n, Measurable[cdStepMS ℱ route coin s] (fun ω ↦ W ω i) := fun i ↦ by
    have hts : Measurable[cdStepMS ℱ route coin s] (evalTimestamp 0 route coin gap s) :=
      cd_measurable_mono (measurable_evalTimestamp_adapted hsys s) hFs_le
    have hr : Measurable[cdStepMS ℱ route coin s] (route s) :=
      @cd_measurable_of_comap_le Ω (Fin n → Fin m) (cdStepMS ℱ route coin s) _ (route s)
        (le_trans le_sup_right le_sup_left)
    have hc : Measurable[cdStepMS ℱ route coin s] (coin s) :=
      @cd_measurable_of_comap_le Ω (Fin m → Bool) (cdStepMS ℱ route coin s) _ (coin s) le_sup_right
    exact @cd_measurable_stepCleared n m Ω (cdStepMS ℱ route coin s) s
      (evalTimestamp 0 route coin gap s) (route s) (coin s) hts hr hc i
  have hW_mΩ : ∀ i : Fin n, Measurable[mΩ] (fun ω ↦ W ω i) :=
    fun i ↦ cd_measurable_mono (hW_ms i) hm_s_le
  let sumW : Ω → ℝ := fun ω ↦ ∑ i ∈ K, W ω i
  have hsumW_ms : Measurable[cdStepMS ℱ route coin s] sumW :=
    @cd_measurable_sum (Fin n) Ω (cdStepMS ℱ route coin s) K
      (fun i ω ↦ W ω i) (fun i _ ↦ hW_ms i)
  have hsumW_mΩ : Measurable[mΩ] sumW := cd_measurable_mono hsumW_ms hm_s_le
  have hsumW_bd : ∀ ω, 0 ≤ sumW ω ∧ sumW ω ≤ (K.card : ℝ) := fun ω ↦
    ⟨Finset.sum_nonneg fun i _ ↦ stepCleared_nonneg _ _ _ _ _,
      (Finset.sum_le_sum fun i _ ↦ stepCleared_le_one _ _ _ _ _).trans_eq (by simp)⟩
  have hsumW_int : Integrable sumW P :=
    (integrable_const (K.card : ℝ)).mono' hsumW_mΩ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsumW_bd ω).1]; exact (hsumW_bd ω).2)
  have hgap_meas : ∀ i : Fin n, Measurable (fun ω ↦ (gap s ω i : ℝ)) := fun i ↦
    Measurable.of_discrete.comp (((measurable_pi_apply i).comp (hsys.gap_meas s)).mono (ℱ.le _)
      le_rfl)
  have hgap_int : ∀ i : Fin n, Integrable (fun ω ↦ (gap s ω i : ℝ)) P := fun i ↦ by
    have hlaw := hasLaw_gap_coord_of_isAdapted hsys s i
    have hsg := integrable_cast_shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i))
    rw [← hlaw.map_eq] at hsg
    exact hsg.comp_aemeasurable hlaw.aemeasurable
  have hgap_integral : ∀ i : Fin n, ∫ ω, lam i * (gap s ω i : ℝ) ∂P = 1 := fun i ↦ by
    have heq : ∫ ω, (gap s ω i : ℝ) ∂P = (lam i)⁻¹ := by
      have hc : ∫ ω, (gap s ω i : ℝ) ∂P = ∫ g : ℕ, (g : ℝ)
          ∂shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i)) :=
        (hasLaw_gap_coord_of_isAdapted hsys s i).integral_comp (f := fun g : ℕ ↦ (g : ℝ))
          (Measurable.of_discrete.aestronglyMeasurable)
      rw [hc, integral_cast_shiftedGeometricMeasure (cd_projIcc_ne_zero (hlam i).1),
        cd_coe_projIcc (hlam i).1.le (hlam i).2.le]
    rw [integral_const_mul, heq, mul_inv_cancel₀ (hlam i).1.ne']
  have hWgap_int : ∀ i : Fin n, Integrable (fun ω ↦ W ω i * (lam i * (gap s ω i : ℝ))) P :=
    fun i ↦ by
      have hm : Measurable (fun ω ↦ W ω i * (lam i * (gap s ω i : ℝ))) :=
        (hW_mΩ i).mul ((hgap_meas i).const_mul (lam i))
      refine ((hgap_int i).const_mul (lam i)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hW01 := stepCleared_mem_Icc s (evalTimestamp 0 route coin gap s ω) (route s ω)
        (coin s ω) i
      have hnn : 0 ≤ lam i * (gap s ω i : ℝ) := mul_nonneg (hlam i).1.le (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW01.1, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn hW01.2
  have hce_ms : ∀ i ∈ K, P[fun ω ↦ W ω i * (lam i * (gap s ω i : ℝ)) |
      cdStepMS ℱ route coin s] =ᵐ[P] fun ω ↦ W ω i := fun i _ ↦ by
    have hW_int : Integrable (fun ω ↦ W ω i) P :=
      (integrable_const (1 : ℝ)).mono' (hW_mΩ i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have h01 := stepCleared_mem_Icc s (evalTimestamp 0 route coin gap s ω) (route s ω)
            (coin s ω) i
          rw [Real.norm_eq_abs, abs_of_nonneg h01.1]; exact h01.2)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_s_le (hWgap_int i)
      (fun S _ _ ↦ hW_int.integrableOn) (fun S hS _ ↦ ?_)
      ((hW_ms i).stronglyMeasurable.aestronglyMeasurable)).symm
    have hS_mΩ : MeasurableSet S := hm_s_le S hS
    have hm_lg : Measurable[MeasurableSpace.comap (fun ω ↦ gap s ω i) inferInstance]
        (fun ω ↦ lam i * (gap s ω i : ℝ)) :=
      (Measurable.of_discrete (f := fun g : ℕ ↦ lam i * (g : ℝ))).comp
        (@comap_measurable Ω ℕ _ (fun ω ↦ gap s ω i))
    have hind := @cd_indepFun_indicator_mul Ω mΩ P (cdStepMS ℱ route coin s)
      (MeasurableSpace.comap (fun ω ↦ gap s ω i) inferInstance)
      (indep_gap_coord_of_isAdapted hsys s i) S hS (fun ω ↦ W ω i) (hW_ms i)
      (fun ω ↦ lam i * (gap s ω i : ℝ)) hm_lg
    have hmul : S.indicator (fun ω ↦ W ω i * (lam i * (gap s ω i : ℝ))) =
        fun ω ↦ S.indicator (fun ω' ↦ W ω' i) ω * (lam i * (gap s ω i : ℝ)) := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω]
    have hL : ∫ x in S, W x i ∂P = ∫ ω, S.indicator (fun ω ↦ W ω i) ω ∂P :=
      (integral_indicator hS_mΩ).symm
    have hR : ∫ x in S, W x i * (lam i * (gap s x i : ℝ)) ∂P =
        ∫ ω, S.indicator (fun ω ↦ W ω i * (lam i * (gap s ω i : ℝ))) ω ∂P :=
      (integral_indicator hS_mΩ).symm
    rw [hL, hR, hmul,
      hind.integral_fun_mul_eq_mul_integral (hW_int.indicator hS_mΩ).aestronglyMeasurable
        ((hgap_int i).const_mul (lam i)).aestronglyMeasurable,
      hgap_integral i, mul_one]
  have hce_sum : P[fun ω ↦ ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ)) | ℱ s] =ᵐ[P]
      P[sumW | ℱ s] := by
    have hms_sum : P[fun ω ↦ ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ)) |
        cdStepMS ℱ route coin s] =ᵐ[P] sumW := by
      have h1 := condExp_finsetSum (m := cdStepMS ℱ route coin s) (s := K)
        (fun i _ ↦ hWgap_int i)
      have h2 := (Filter.eventually_all_finset K).mpr hce_ms
      filter_upwards [h1, h2] with ω hω1 hω2
      have hfn : (fun ω' ↦ ∑ i ∈ K, W ω' i * (lam i * (gap s ω' i : ℝ))) =
          ∑ i ∈ K, fun ω' ↦ W ω' i * (lam i * (gap s ω' i : ℝ)) :=
        funext fun ω' ↦ by simp only [Finset.sum_apply]
      rw [hfn, hω1, Finset.sum_apply]; exact Finset.sum_congr rfl hω2
    have htower := condExp_condExp_of_le (μ := P) hFs_le hm_s_le
      (f := fun ω ↦ ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ)))
    exact htower.symm.trans (condExp_congr_ae hms_sum)
  have hΔ_eq : Δ = fun ω ↦ a_sum - ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ)) := by
    ext ω; dsimp only [Δ, a_sum]
    simp only [arrivalSum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have ha_eq : a =ᵐ[P] fun ω ↦ a_sum - P[sumW | ℱ s] ω := by
    have hsub := condExp_sub (integrable_const a_sum)
      (integrable_finsetSum K fun i _ ↦ hWgap_int i) (ℱ s)
    have hconst_fn : (fun ω ↦ a_sum - ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ))) =
        (fun _ ↦ a_sum) - fun ω ↦ ∑ i ∈ K, W ω i * (lam i * (gap s ω i : ℝ)) := rfl
    filter_upwards [condExp_congr_ae (Filter.Eventually.of_forall (congrFun hΔ_eq)),
      hsub, hce_sum] with ω h1 h2 h3
    dsimp only [a]; rw [h1, hconst_fn, h2, Pi.sub_apply, condExp_const (ℱ.le s), h3]
  have ha_mem : ∀ᵐ ω ∂P, 0 ≤ a ω ∧ a ω ≤ a_sum := by
    have hnn : 0 ≤ᵐ[P] P[sumW | ℱ s] :=
      condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ (hsumW_bd ω).1)
    filter_upwards [ha_eq, hnn, h_clr_le s] with ω h1 h2 h3
    change 0 ≤ P[sumW | ℱ s] ω at h2
    change P[sumW | ℱ s] ω ≤ a_sum at h3
    exact ⟨by linarith, by linarith⟩
  have ha_ae : a =ᵐ[P] a' := by
    filter_upwards [ha_mem] with ω ⟨h0, h1⟩
    dsimp only [a']; rw [max_eq_left h0, min_eq_left h1]
  have ha'_mem : ∀ ω, 0 ≤ a' ω ∧ a' ω ≤ a_sum := fun ω ↦ by
    have ha_nn : 0 ≤ a_sum := (arrivalSum_pos (fun i ↦ (hlam i).1) hK).le
    dsimp only [a']
    exact ⟨le_min (le_max_right _ _) ha_nn, min_le_right _ _⟩
  have ha'_meas : Measurable[ℱ s] a' :=
    ((stronglyMeasurable_condExp (m := ℱ s)).measurable.max measurable_const).min measurable_const
  have ha'_smeas : StronglyMeasurable[ℱ s] a' := ha'_meas.stronglyMeasurable
  have hd_int : Integrable d P := hΔ_L1.sub integrable_condExp
  have hd_mean : ∫ ω, d ω ∂P = 0 := by
    dsimp only [d]; rw [integral_sub hΔ_L1 integrable_condExp, integral_condExp (ℱ.le s), sub_self]
  have ha'_sq_int : Integrable (fun ω ↦ (a' ω) ^ 2) P :=
    (integrable_const (a_sum ^ 2)).mono'
      ((ha'_meas.mono (ℱ.le s) le_rfl).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [(ha'_mem ω).1, (ha'_mem ω).2]) (ha'_mem ω).2)
  have hd_mΩ : Measurable d := by
    have hΔ_m : Measurable Δ := by
      rw [hΔ_eq]
      exact measurable_const.sub (Finset.measurable_sum K fun i _ ↦
        (hW_mΩ i).mul ((hgap_meas i).const_mul (lam i)))
    exact hΔ_m.sub (stronglyMeasurable_condExp.measurable.mono (ℱ.le s) le_rfl)
  have hd_L2 : Integrable (fun ω ↦ (d ω) ^ 2) P := by
    refine ((hΔ_L2.const_mul 2).add (ha'_sq_int.const_mul 2)).mono'
      (hd_mΩ.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ha_ae] with ω hω
    have heq : d ω = Δ ω - a' ω := by dsimp only [d]; rw [hω]
    rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (sq_nonneg _), heq]
    nlinarith [sq_nonneg (Δ ω + a' ω)]
  let g : Ω → ℝ := fun ω ↦ a_sum - sumW ω
  let r : Ω → ℝ := fun ω ↦ g ω - a' ω
  have hg_ms : Measurable[cdStepMS ℱ route coin s] g :=
    @cd_measurable_const_sub Ω (cdStepMS ℱ route coin s) a_sum sumW hsumW_ms
  have hg_bd : ∀ ω, |g ω| ≤ a_sum + (K.card : ℝ) := fun ω ↦ by
    dsimp only [g]
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (arrivalSum_pos (fun i ↦ (hlam i).1) hK).le])
      (by rw [abs_of_nonneg (hsumW_bd ω).1]; exact (hsumW_bd ω).2))
  have hr_ms : Measurable[cdStepMS ℱ route coin s] r :=
    hg_ms.sub (cd_measurable_mono ha'_meas hFs_le)
  have hr_mΩ : Measurable r := cd_measurable_mono hr_ms hm_s_le
  have hr_bd : ∀ ω, |r ω| ≤ 2 * a_sum + (K.card : ℝ) := fun ω ↦ by
    dsimp only [r]
    exact (abs_sub _ _).trans (by
      linarith [hg_bd ω, abs_of_nonneg (ha'_mem ω).1, (ha'_mem ω).2])
  have hΔg_eq : ∀ ω, Δ ω - g ω = ∑ i ∈ K, W ω i * (1 - lam i * (gap s ω i : ℝ)) := fun ω ↦ by
    rw [hΔ_eq]; dsimp only [g, sumW]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hΔg_sq_int : Integrable (fun ω ↦ (Δ ω - g ω) ^ 2) P := by
    have hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) P :=
      (integrable_const ((a_sum + (K.card : ℝ)) ^ 2)).mono'
        ((cd_measurable_mono hg_ms hm_s_le).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g ω)]
          exact sq_le_sq' (by linarith [abs_nonneg (g ω), hg_bd ω]) (hg_bd ω))
    have hm : Measurable (fun ω ↦ (Δ ω - g ω) ^ 2) := by
      have h1 : Measurable (fun ω ↦ Δ ω - g ω) := by
        simp_rw [hΔg_eq]; exact Finset.measurable_sum K fun i _ ↦
          (hW_mΩ i).mul (measurable_const.sub ((hgap_meas i).const_mul (lam i)))
      exact h1.pow_const 2
    refine ((hΔ_L2.const_mul 2).add (hg_sq.const_mul 2)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (Δ ω + g ω)])
  have hr_sq_int : Integrable (fun ω ↦ (r ω) ^ 2) P :=
    (integrable_const ((2 * a_sum + (K.card : ℝ)) ^ 2)).mono'
      (hr_mΩ.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (r ω)]
        exact sq_le_sq' (by linarith [abs_nonneg (r ω), hr_bd ω]) (hr_bd ω))
  have horth_term : ∀ i ∈ K,
      Integrable (fun ω ↦ (W ω i * r ω) * (1 - lam i * (gap s ω i : ℝ))) P ∧
        ∫ ω, (W ω i * r ω) * (1 - lam i * (gap s ω i : ℝ)) ∂P = 0 := fun i _ ↦ by
    let h_i : Ω → ℝ := fun ω ↦ W ω i * r ω
    let k_i : Ω → ℝ := fun ω ↦ 1 - lam i * (gap s ω i : ℝ)
    have hh_ms : Measurable[cdStepMS ℱ route coin s] h_i := (hW_ms i).mul hr_ms
    have hh_mΩ : Measurable h_i := cd_measurable_mono hh_ms hm_s_le
    have hk_meas : Measurable k_i := measurable_const.sub ((hgap_meas i).const_mul (lam i))
    have hk_int : Integrable k_i P := (integrable_const 1).sub ((hgap_int i).const_mul (lam i))
    have hh_bd : ∀ ω, |h_i ω| ≤ 2 * a_sum + (K.card : ℝ) := fun ω ↦ by
      have h01 := stepCleared_mem_Icc s (evalTimestamp 0 route coin gap s ω) (route s ω)
        (coin s ω) i
      dsimp only [h_i]; rw [abs_mul, abs_of_nonneg h01.1]
      exact (mul_le_mul h01.2 (hr_bd ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hh_int : Integrable h_i P :=
      (integrable_const (2 * a_sum + (K.card : ℝ))).mono' hh_mΩ.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hh_bd ω)
    have hprod_int : Integrable (fun ω ↦ h_i ω * k_i ω) P := by
      refine ((hk_int.norm).const_mul (2 * a_sum + (K.card : ℝ))).mono'
        (hh_mΩ.mul hk_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh_bd ω) (abs_nonneg _)
    have hk_comap : Measurable[MeasurableSpace.comap (fun ω ↦ gap s ω i) inferInstance] k_i :=
      (Measurable.of_discrete (f := fun g : ℕ ↦ 1 - lam i * (g : ℝ))).comp
        (@comap_measurable Ω ℕ _ (fun ω ↦ gap s ω i))
    have hind := @cd_indepFun_of_indep_meas Ω ℝ ℝ mΩ _ _ P (cdStepMS ℱ route coin s)
      (MeasurableSpace.comap (fun ω ↦ gap s ω i) inferInstance)
      (indep_gap_coord_of_isAdapted hsys s i) h_i k_i hh_ms hk_comap
    have hk_zero : ∫ ω, k_i ω ∂P = 0 := by
      dsimp only [k_i]; rw [integral_sub (integrable_const 1) ((hgap_int i).const_mul (lam i)),
        integral_const, probReal_univ, smul_eq_mul, mul_one, hgap_integral i, sub_self]
    refine ⟨hprod_int, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hh_int.aestronglyMeasurable
      hk_int.aestronglyMeasurable, hk_zero, mul_zero]
  have horth : ∫ ω, (Δ ω - g ω) * r ω ∂P = 0 := by
    have heq : (fun ω ↦ (Δ ω - g ω) * r ω) =
        fun ω ↦ ∑ i ∈ K, (W ω i * r ω) * (1 - lam i * (gap s ω i : ℝ)) := by
      ext ω; rw [hΔg_eq ω, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, integral_finsetSum K fun i hi ↦ (horth_term i hi).1]
    exact Finset.sum_eq_zero fun i hi ↦ (horth_term i hi).2
  have hd_ge_Δg : ∫ ω, (Δ ω - g ω) ^ 2 ∂P ≤ ∫ ω, (d ω) ^ 2 ∂P := by
    have hae : (fun ω ↦ (d ω) ^ 2) =ᵐ[P]
        fun ω ↦ ((Δ ω - g ω) ^ 2 + 2 * ((Δ ω - g ω) * r ω)) + (r ω) ^ 2 := by
      filter_upwards [ha_ae] with ω hω
      have heq : d ω = (Δ ω - g ω) + r ω := by dsimp only [d, r]; rw [hω]; ring
      rw [heq]; ring
    have hmul_int : Integrable (fun ω ↦ (Δ ω - g ω) * r ω) P := by
      have heq : (fun ω ↦ (Δ ω - g ω) * r ω) =
          fun ω ↦ ∑ i ∈ K, (W ω i * r ω) * (1 - lam i * (gap s ω i : ℝ)) := by
        ext ω; rw [hΔg_eq ω, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]; exact integrable_finsetSum K fun i hi ↦ (horth_term i hi).1
    have hadd1 : ∫ ω, ((Δ ω - g ω) ^ 2 + 2 * ((Δ ω - g ω) * r ω)) + (r ω) ^ 2 ∂P =
        ∫ ω, (Δ ω - g ω) ^ 2 + 2 * ((Δ ω - g ω) * r ω) ∂P + ∫ ω, (r ω) ^ 2 ∂P := by
      simpa only [Pi.add_apply] using
        integral_add (hΔg_sq_int.add (hmul_int.const_mul 2)) hr_sq_int
    have hadd2 : ∫ ω, (Δ ω - g ω) ^ 2 + 2 * ((Δ ω - g ω) * r ω) ∂P =
        ∫ ω, (Δ ω - g ω) ^ 2 ∂P + ∫ ω, 2 * ((Δ ω - g ω) * r ω) ∂P := by
      simpa only [Pi.add_apply] using integral_add hΔg_sq_int (hmul_int.const_mul 2)
    rw [integral_congr_ae hae, hadd1, hadd2, integral_const_mul, horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg (r ω))
  let E_W : Set Ω := {ω | ∃ i ∈ K, W ω i = 1}
  let E_gap : Set Ω := {ω | ∀ i : Fin n, gap s ω i = 1}
  have hEW_ms : MeasurableSet[cdStepMS ℱ route coin s] E_W :=
    @cd_measurableSet_exists_mem_eq_one (Fin n) Ω (cdStepMS ℱ route coin s) K
      (fun i ω ↦ W ω i) (fun i _ ↦ hW_ms i)
  have hEW_mΩ : MeasurableSet E_W := hm_s_le E_W hEW_ms
  have hEgap_comap : MeasurableSet[MeasurableSpace.comap (gap s) inferInstance] E_gap := by
    refine ⟨{fun _ : Fin n ↦ (1 : ℕ)}, DiscreteMeasurableSpace.forall_measurableSet _, ?_⟩
    ext ω; simp [E_gap, funext_iff]
  have hEgap_mΩ : MeasurableSet E_gap := by
    have hpre : E_gap = (gap s) ⁻¹' {fun _ : Fin n ↦ (1 : ℕ)} := by
      ext ω; simp [E_gap, funext_iff]
    rw [hpre]
    exact ((hsys.gap_meas s).mono (ℱ.le (s + 1)) le_rfl)
      (DiscreteMeasurableSpace.forall_measurableSet _)
  have hPEgap : P.real E_gap = ∏ i : Fin n, lam i := by
    have hpre : E_gap = (gap s) ⁻¹' (Set.univ.pi fun _ : Fin n ↦ ({1} : Set ℕ)) := by
      ext ω; simp [E_gap]
    rw [measureReal_def, hpre,
      ← Measure.map_apply ((hsys.gap_meas s).mono (ℱ.le (s + 1)) le_rfl)
        (DiscreteMeasurableSpace.forall_measurableSet _),
      (hasLaw_gap_of_isAdapted hsys s).map_eq, gapMeasure_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsing := shiftedGeometricMeasure_singleton (cd_projIcc_ne_zero (hlam i).1) 0
    simp only [Nat.zero_add, pow_zero, one_mul, cd_coe_projIcc (hlam i).1.le
      (hlam i).2.le] at hsing
    rw [hsing, ENNReal.toReal_ofReal (hlam i).1.le]
  have hP_inter : P.real (E_W ∩ E_gap) = P.real E_W * ∏ i : Fin n, lam i := by
    rw [measureReal_def, (ProbabilityTheory.Indep_iff _ _ P).mp (indep_gap_of_isAdapted hsys s)
      E_W E_gap hEW_ms hEgap_comap, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hPEgap]
  have hδ₁_pos : 0 < δ₁ :=
    (Finset.lt_inf'_iff hK).mpr fun i _ ↦ sub_pos.mpr (hlam i).2
  have hΔg_on : ∀ ω ∈ E_W ∩ E_gap, δ₁ ^ 2 ≤ (Δ ω - g ω) ^ 2 := fun ω ⟨⟨i₀, hi₀, hi₀1⟩, hgap1⟩ ↦ by
    have hterm_nn : ∀ i ∈ K, 0 ≤ W ω i * (1 - lam i * (gap s ω i : ℝ)) := fun i _ ↦ by
      rw [hgap1 i, Nat.cast_one, mul_one]
      exact mul_nonneg (stepCleared_nonneg _ _ _ _ _) (sub_nonneg.mpr (hlam i).2.le)
    have hle : δ₁ ≤ Δ ω - g ω := by
      rw [hΔg_eq ω]
      have h1 : δ₁ ≤ W ω i₀ * (1 - lam i₀ * (gap s ω i₀ : ℝ)) := by
        rw [hi₀1, hgap1 i₀, Nat.cast_one, mul_one, one_mul]
        exact Finset.inf'_le (fun i ↦ 1 - lam i) hi₀
      exact h1.trans (Finset.single_le_sum hterm_nn hi₀)
    exact pow_le_pow_left₀ hδ₁_pos.le hle 2
  have hsumW_le_ind : ∀ ω, sumW ω ≤ (K.card : ℝ) * E_W.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E_W
    · rw [Set.indicator_of_mem hω, mul_one]; exact (hsumW_bd ω).2
    · rw [Set.indicator_of_notMem hω, mul_zero]
      have h0 : sumW ω = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rcases stepCleared_eq_zero_or_one s (evalTimestamp 0 route coin gap s ω)
          (route s ω) (coin s ω) i with h | h
        · exact h
        · exact absurd ⟨i, hi, h⟩ hω
      rw [h0]
  have hEW_lb : ∫ ω, sumW ω ∂P ≤ (K.card : ℝ) * P.real E_W := by
    have hind_int : Integrable (E_W.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hEW_mΩ
    calc ∫ ω, sumW ω ∂P ≤ ∫ ω, (K.card : ℝ) * E_W.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          integral_mono hsumW_int (hind_int.const_mul _) hsumW_le_ind
      _ = (K.card : ℝ) * P.real E_W := by
          rw [integral_const_mul, show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl,
            integral_indicator_one hEW_mΩ]
  have hsumW_eq : ∫ ω, sumW ω ∂P = a_sum - ∫ ω, a' ω ∂P := by
    have h1 : ∫ ω, a' ω ∂P = a_sum - ∫ ω, P[sumW | ℱ s] ω ∂P := by
      have hae_sub : a' =ᵐ[P] fun ω ↦ a_sum - P[sumW | ℱ s] ω := ha_ae.symm.trans ha_eq
      rw [integral_congr_ae hae_sub, integral_sub (integrable_const a_sum) integrable_condExp,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_condExp (ℱ.le s)] at h1; linarith
  have hK_pos : 0 < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
  have hΔg_lb : κ * (a_sum - ∫ ω, a' ω ∂P) ≤ ∫ ω, (Δ ω - g ω) ^ 2 ∂P := by
    have hset : δ₁ ^ 2 * P.real (E_W ∩ E_gap) ≤ ∫ ω in E_W ∩ E_gap, (Δ ω - g ω) ^ 2 ∂P := by
      have hconst : ∫ _ in E_W ∩ E_gap, δ₁ ^ 2 ∂P = δ₁ ^ 2 * P.real (E_W ∩ E_gap) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
        hΔg_sq_int.integrableOn (hEW_mΩ.inter hEgap_mΩ) hΔg_on
    have hmono : ∫ ω in E_W ∩ E_gap, (Δ ω - g ω) ^ 2 ∂P ≤ ∫ ω, (Δ ω - g ω) ^ 2 ∂P :=
      setIntegral_le_integral hΔg_sq_int (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
    have hEW_le : (a_sum - ∫ ω, a' ω ∂P) / (K.card : ℝ) ≤ P.real E_W :=
      (div_le_iff₀' hK_pos).mpr (hsumW_eq ▸ hEW_lb)
    calc κ * (a_sum - ∫ ω, a' ω ∂P)
        = δ₁ ^ 2 * ((∏ i : Fin n, lam i) * ((a_sum - ∫ ω, a' ω ∂P) / (K.card : ℝ))) := by
          dsimp only [κ]; ring
      _ ≤ δ₁ ^ 2 * ((∏ i : Fin n, lam i) * P.real E_W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEW_le
            (Finset.prod_nonneg fun i _ ↦ (hlam i).1.le)) (sq_nonneg _)
      _ = δ₁ ^ 2 * P.real (E_W ∩ E_gap) := by rw [hP_inter]; ring
      _ ≤ ∫ ω, (Δ ω - g ω) ^ 2 ∂P := hset.trans hmono
  exact ⟨ha_ae, ha'_mem, ha'_smeas, hd_int, hd_L2, hd_mean, hΔg_lb.trans hd_ge_Δg⟩

/-- No nonempty subset `K` of queues with `0 < lam i < 1` can simultaneously satisfy
`P[∑_{i ∈ K} W_{s,i} | ℱ s] ≤ arrivalSum lam K` a.e. for all `s` and have uniformly bounded
second moments `∫ (evalAge 0 route coin gap t ω i) ^ 2 ∂P ≤ C_i` for every `i ∈ K`. -/
theorem not_bounded_L2_age_of_condExp_clr_le {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    {K : Finset (Fin n)} (hK : K.Nonempty)
    (h_clr_le : ∀ s : ℕ,
      P[fun ω ↦ ∑ i ∈ K, stepCleared s (evalTimestamp 0 route coin gap s ω)
          (route s ω) (coin s ω) i | ℱ s] ≤ᵐ[P] fun _ ↦ arrivalSum lam K)
    (hL2 : ∀ i ∈ K, ∃ C : ℝ, ∀ t : ℕ,
      Integrable (fun ω ↦ (evalAge 0 route coin gap t ω i) ^ 2) P ∧
        ∫ ω, (evalAge 0 route coin gap t ω i) ^ 2 ∂P ≤ C) :
    False := by
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ (hlam i).1
  have hK_pos : 0 < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
  let a_sum : ℝ := arrivalSum lam K
  have ha_sum_pos : 0 < a_sum := arrivalSum_pos hlam_pos hK
  have hC_age_all : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ (i ∈ K → ∀ t : ℕ,
      Integrable (fun ω ↦ (evalAge 0 route coin gap t ω i) ^ 2) P ∧
        ∫ ω, (evalAge 0 route coin gap t ω i) ^ 2 ∂P ≤ C) := fun i ↦ by
    by_cases hi : i ∈ K
    · obtain ⟨C, hC⟩ := hL2 i hi
      exact ⟨max C 0, le_max_right _ _, fun _ t ↦ ⟨(hC t).1, (hC t).2.trans (le_max_left _ _)⟩⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
  choose C_age hC_age_nn hC_age using hC_age_all
  let M_age2 : ℝ := ∑ i ∈ K, (lam i) ^ 2 * C_age i
  have hM_age2_nn : 0 ≤ M_age2 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (hC_age_nn i)
  let C_X2 : ℝ := (K.card : ℝ) * M_age2
  have hC_X2_nn : 0 ≤ C_X2 := mul_nonneg hK_pos.le hM_age2_nn
  have hC_ov2 : ∀ i : Fin n, ∃ C > 0, ∀ t : ℕ,
      Integrable (fun ω ↦ (evalOvershoot 0 route coin gap t ω i) ^ 2) P ∧
        ∫ ω, (evalOvershoot 0 route coin gap t ω i) ^ 2 ∂P ≤ C := fun i ↦ by
    simpa using exists_uniform_rpow_moment_bound_evalOvershoot hsys (hlam i).1 (hlam i).2.le
      (r := (2 : ℝ)) (by norm_num)
  have hC_ov8 : ∀ i : Fin n, ∃ C > 0, ∀ t : ℕ,
      Integrable (fun ω ↦ (evalOvershoot 0 route coin gap t ω i) ^ 8) P ∧
        ∫ ω, (evalOvershoot 0 route coin gap t ω i) ^ 8 ∂P ≤ C := fun i ↦ by
    simpa using exists_uniform_rpow_moment_bound_evalOvershoot hsys (hlam i).1 (hlam i).2.le
      (r := (8 : ℝ)) (by norm_num)
  choose C_ov2 hC_ov2_pos hC_ov2 using hC_ov2
  choose C_ov8 hC_ov8_pos hC_ov8 using hC_ov8
  let C_O2 : ℝ := (K.card : ℝ) * ∑ i ∈ K, (lam i) ^ 2 * C_ov2 i
  let C_O8 : ℝ := (K.card : ℝ) ^ 8 * ∑ i ∈ K, (lam i) ^ 8 * C_ov8 i
  have hC_O2_nn : 0 ≤ C_O2 := mul_nonneg hK_pos.le (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (hC_ov2_pos i).le)
  have hC_O8_nn : 0 ≤ C_O8 := mul_nonneg (pow_nonneg hK_pos.le 8) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (hlam i).1.le 8) (hC_ov8_pos i).le)
  let W : ℕ → Ω → Fin n → ℝ := fun s ω i ↦
    stepCleared s (evalTimestamp 0 route coin gap s ω) (route s ω) (coin s ω) i
  let Δ : ℕ → Ω → ℝ := fun s ω ↦ ∑ i ∈ K, lam i * (1 - W s ω i * (gap s ω i : ℝ))
  let X : ℕ → Ω → ℝ := fun t ω ↦ ∑ i ∈ K, lam i * evalAge 0 route coin gap t ω i
  let O : ℕ → Ω → ℝ := fun t ω ↦ ∑ i ∈ K, lam i * evalOvershoot 0 route coin gap t ω i
  let S : ℕ → Ω → ℝ := fun t ω ↦ X t ω - O t ω
  let a : ℕ → Ω → ℝ := fun s ω ↦ P[Δ s | ℱ s] ω
  let a' : ℕ → Ω → ℝ := fun s ω ↦ min (max (a s ω) 0) a_sum
  let d : ℕ → Ω → ℝ := fun s ω ↦ Δ s ω - a s ω
  let A : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, a s ω
  let A' : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, a' s ω
  let M : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, d s ω
  have hX_meas : ∀ t, Measurable[ℱ t] (X t) := fun t ↦
    @cd_measurable_sum (Fin n) Ω (ℱ t) K (fun i ω ↦ lam i * evalAge 0 route coin gap t ω i)
      fun i _ ↦ @cd_measurable_const_mul Ω (ℱ t) (lam i) _
        (measurable_evalAge_coord_adapted hsys t i)
  have hO_meas : ∀ t, Measurable[ℱ t] (O t) := fun t ↦
    @cd_measurable_sum (Fin n) Ω (ℱ t) K (fun i ω ↦ lam i * evalOvershoot 0 route coin gap t ω i)
      fun i _ ↦ @cd_measurable_const_mul Ω (ℱ t) (lam i) _
        (measurable_evalOvershoot_coord_adapted hsys t i)
  have hS_meas : ∀ t, Measurable[ℱ t] (S t) := fun t ↦ (hX_meas t).sub (hO_meas t)
  have hX_nn : ∀ t ω, 0 ≤ X t ω := fun t ω ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).1.le (evalAge_nonneg _ _ _ _ _ _ _)
  have hO_nn : ∀ t ω, 0 ≤ O t ω := fun t ω ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).1.le (evalOvershoot_nonneg _ _ _ _ _ _ _)
  have hS0 : ∀ ω, S 0 ω = 0 := fun ω ↦ by simp [S, X, O]
  have hS_step : ∀ s ω, S (s + 1) ω - S s ω = Δ s ω := fun s ω ↦ by
    dsimp only [S, X, O, Δ]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := evalAge_add_sub 0 route coin gap s 1 ω i
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.cast_one] at h1
    change lam i * evalAge 0 route coin gap (s + 1) ω i -
        lam i * evalOvershoot 0 route coin gap (s + 1) ω i -
        (lam i * evalAge 0 route coin gap s ω i -
          lam i * evalOvershoot 0 route coin gap s ω i) =
      lam i * (1 - W s ω i * (gap s ω i : ℝ))
    have heq : evalAge 0 route coin gap (s + 1) ω i -
        evalOvershoot 0 route coin gap (s + 1) ω i -
        (evalAge 0 route coin gap s ω i - evalOvershoot 0 route coin gap s ω i) =
        1 - W s ω i * (gap s ω i : ℝ) := by linarith
    calc lam i * evalAge 0 route coin gap (s + 1) ω i -
          lam i * evalOvershoot 0 route coin gap (s + 1) ω i -
          (lam i * evalAge 0 route coin gap s ω i -
            lam i * evalOvershoot 0 route coin gap s ω i)
        = lam i * (evalAge 0 route coin gap (s + 1) ω i -
            evalOvershoot 0 route coin gap (s + 1) ω i -
            (evalAge 0 route coin gap s ω i - evalOvershoot 0 route coin gap s ω i)) := by ring
      _ = lam i * (1 - W s ω i * (gap s ω i : ℝ)) := by rw [heq]
  have hS_sum : ∀ t ω, S t ω = ∑ s ∈ Finset.range t, Δ s ω := fun t ω ↦ by
    induction t with
    | zero => simp [hS0 ω]
    | succ t ih => rw [Finset.sum_range_succ, ← ih]; linarith [hS_step t ω]
  have hSAM : ∀ t ω, S t ω = A t ω + M t ω := fun t ω ↦ by
    rw [hS_sum t ω]; dsimp only [A, M, d]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hX_L2 : ∀ t, Integrable (fun ω ↦ (X t ω) ^ 2) P ∧ ∫ ω, (X t ω) ^ 2 ∂P ≤ C_X2 := by
    intro t
    have hptw : ∀ ω, (X t ω) ^ 2 ≤
        (K.card : ℝ) * ∑ i ∈ K, (lam i) ^ 2 * (evalAge 0 route coin gap t ω i) ^ 2 := fun ω ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := K)
        (f := fun i ↦ lam i * evalAge 0 route coin gap t ω i)
      refine hcs.trans_eq ?_; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_rhs : Integrable (fun ω ↦ (K.card : ℝ) *
        ∑ i ∈ K, (lam i) ^ 2 * (evalAge 0 route coin gap t ω i) ^ 2) P :=
      (integrable_finsetSum K fun i hi ↦ ((hC_age i hi t).1).const_mul _).const_mul _
    have hint : Integrable (fun ω ↦ (X t ω) ^ 2) P := by
      refine hint_rhs.mono' (((hX_meas t).mono (ℱ.le t) le_rfl).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptw ω
    refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum K fun i hi ↦ ((hC_age i hi t).1).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC_age i hi t).2 (sq_nonneg _)
  have hX_L1 : ∀ t, Integrable (X t) P ∧ ∫ ω, X t ω ∂P ≤ 1 + C_X2 := fun t ↦ by
    have hptw : ∀ ω, X t ω ≤ 1 + (X t ω) ^ 2 := fun ω ↦ by nlinarith
    have hint_rhs : Integrable (fun ω ↦ 1 + (X t ω) ^ 2) P :=
      (integrable_const 1).add (hX_L2 t).1
    have hint : Integrable (X t) P := by
      refine hint_rhs.mono' ((hX_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn t ω)]; exact hptw ω
    refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
    rw [integral_add (integrable_const 1) (hX_L2 t).1, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    exact add_le_add le_rfl (hX_L2 t).2
  have hO_L2 : ∀ t, Integrable (fun ω ↦ (O t ω) ^ 2) P ∧ ∫ ω, (O t ω) ^ 2 ∂P ≤ C_O2 := by
    intro t
    have hptw : ∀ ω, (O t ω) ^ 2 ≤
        (K.card : ℝ) * ∑ i ∈ K, (lam i) ^ 2 * (evalOvershoot 0 route coin gap t ω i) ^ 2 :=
      fun ω ↦ by
        have hcs := sq_sum_le_card_mul_sum_sq (s := K)
          (f := fun i ↦ lam i * evalOvershoot 0 route coin gap t ω i)
        refine hcs.trans_eq ?_; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_rhs : Integrable (fun ω ↦ (K.card : ℝ) *
        ∑ i ∈ K, (lam i) ^ 2 * (evalOvershoot 0 route coin gap t ω i) ^ 2) P :=
      (integrable_finsetSum K fun i _ ↦ ((hC_ov2 i t).1).const_mul _).const_mul _
    have hint : Integrable (fun ω ↦ (O t ω) ^ 2) P := by
      refine hint_rhs.mono' (((hO_meas t).mono (ℱ.le t) le_rfl).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptw ω
    refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum K fun i _ ↦ ((hC_ov2 i t).1).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC_ov2 i t).2 (sq_nonneg _)
  have hO_L8 : ∀ t, Integrable (fun ω ↦ (O t ω) ^ 8) P ∧ ∫ ω, (O t ω) ^ 8 ∂P ≤ C_O8 := by
    intro t
    have hptw : ∀ ω, (O t ω) ^ 8 ≤
        (K.card : ℝ) ^ 8 * ∑ i ∈ K, (lam i) ^ 8 * (evalOvershoot 0 route coin gap t ω i) ^ 8 :=
      fun ω ↦ by
        let y : Fin n → ℝ := fun i ↦ lam i * evalOvershoot 0 route coin gap t ω i
        have hy_nn : ∀ i, 0 ≤ y i := fun i ↦
          mul_nonneg (hlam i).1.le (evalOvershoot_nonneg _ _ _ _ _ _ _)
        obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_mem_eq_sup' hK y
        have hsum_le : ∑ i ∈ K, y i ≤ (K.card : ℝ) * y i₀ :=
          (Finset.sum_le_sum fun i hi ↦ hi₀ ▸ Finset.le_sup' y hi).trans_eq (by simp)
        have hp8 : (O t ω) ^ 8 ≤ ((K.card : ℝ) * y i₀) ^ 8 :=
          pow_le_pow_left₀ (hO_nn t ω) hsum_le 8
        have hi₀8 : (y i₀) ^ 8 ≤ ∑ i ∈ K, (y i) ^ 8 :=
          Finset.single_le_sum (fun i _ ↦ pow_nonneg (hy_nn i) 8) hi₀_mem
        calc (O t ω) ^ 8 ≤ (K.card : ℝ) ^ 8 * (y i₀) ^ 8 := by rw [← mul_pow]; exact hp8
          _ ≤ (K.card : ℝ) ^ 8 * ∑ i ∈ K, (y i) ^ 8 :=
              mul_le_mul_of_nonneg_left hi₀8 (pow_nonneg hK_pos.le 8)
          _ = (K.card : ℝ) ^ 8 *
                ∑ i ∈ K, (lam i) ^ 8 * (evalOvershoot 0 route coin gap t ω i) ^ 8 := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [y]; ring
    have hint_rhs : Integrable (fun ω ↦ (K.card : ℝ) ^ 8 *
        ∑ i ∈ K, (lam i) ^ 8 * (evalOvershoot 0 route coin gap t ω i) ^ 8) P :=
      (integrable_finsetSum K fun i _ ↦ ((hC_ov8 i t).1).const_mul _).const_mul _
    have hint : Integrable (fun ω ↦ (O t ω) ^ 8) P := by
      refine hint_rhs.mono' (((hO_meas t).mono (ℱ.le t) le_rfl).pow_const 8).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hO_nn t ω) 8)]; exact hptw ω
    refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum K fun i _ ↦ ((hC_ov8 i t).1).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK_pos.le 8)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC_ov8 i t).2 (pow_nonneg (hlam i).1.le 8)
  have hS_L2 : ∀ t, Integrable (fun ω ↦ (S t ω) ^ 2) P ∧
      ∫ ω, (S t ω) ^ 2 ∂P ≤ 2 * C_X2 + 2 * C_O2 := by
    intro t
    have hptw : ∀ ω, (S t ω) ^ 2 ≤ 2 * (X t ω) ^ 2 + 2 * (O t ω) ^ 2 := fun ω ↦ by
      dsimp only [S]; nlinarith [sq_nonneg (X t ω + O t ω)]
    have hint_rhs : Integrable (fun ω ↦ 2 * (X t ω) ^ 2 + 2 * (O t ω) ^ 2) P :=
      ((hX_L2 t).1.const_mul 2).add ((hO_L2 t).1.const_mul 2)
    have hint : Integrable (fun ω ↦ (S t ω) ^ 2) P :=
      hint_rhs.mono' (((hS_meas t).mono (ℱ.le t) le_rfl).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptw ω)
    refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
    rw [integral_add ((hX_L2 t).1.const_mul 2) ((hO_L2 t).1.const_mul 2), integral_const_mul,
      integral_const_mul]
    linarith [(hX_L2 t).2, (hO_L2 t).2]
  have hS_L1 : ∀ t, Integrable (S t) P := fun t ↦
    ((integrable_const (1 : ℝ)).add (hS_L2 t).1).mono'
      ((hS_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
        constructor <;> nlinarith)
  have hΔ_meas : ∀ s, Measurable[ℱ (s + 1)] (Δ s) := fun s ↦ by
    have heq : Δ s = fun ω ↦ S (s + 1) ω - S s ω := funext fun ω ↦ (hS_step s ω).symm
    rw [heq]; exact (hS_meas (s + 1)).sub ((hS_meas s).mono (ℱ.mono (Nat.le_succ s)) le_rfl)
  have hΔ_L2 : ∀ s, Integrable (fun ω ↦ (Δ s ω) ^ 2) P := fun s ↦ by
    have hint_rhs : Integrable (fun ω ↦ 2 * (S (s + 1) ω) ^ 2 + 2 * (S s ω) ^ 2) P :=
      ((hS_L2 (s + 1)).1.const_mul 2).add ((hS_L2 s).1.const_mul 2)
    exact hint_rhs.mono'
      (((hΔ_meas s).mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hS_step s ω]
        nlinarith [sq_nonneg (S (s + 1) ω + S s ω)])
  have hΔ_L1 : ∀ s, Integrable (Δ s) P := fun s ↦
    ((integrable_const (1 : ℝ)).add (hΔ_L2 s)).mono'
      ((hΔ_meas s).mono (ℱ.le _) le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
        constructor <;> nlinarith)
  let δ₁ : ℝ := K.inf' hK (fun i ↦ 1 - lam i)
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hK).mpr fun i _ ↦ sub_pos.mpr (hlam i).2
  let κ : ℝ := δ₁ ^ 2 * (∏ i : Fin n, lam i) / (K.card : ℝ)
  have hκ_pos : 0 < κ :=
    div_pos (mul_pos (sq_pos_of_pos hδ₁_pos) (Finset.prod_pos fun i _ ↦ (hlam i).1)) hK_pos
  have hstep : ∀ s, a s =ᵐ[P] a' s ∧
      (∀ ω, 0 ≤ a' s ω ∧ a' s ω ≤ a_sum) ∧
      StronglyMeasurable[ℱ s] (a' s) ∧
      Integrable (d s) P ∧
      Integrable (fun ω ↦ (d s ω) ^ 2) P ∧
      ∫ ω, d s ω ∂P = 0 ∧
      κ * (a_sum - ∫ ω, a' s ω ∂P) ≤ ∫ ω, (d s ω) ^ 2 ∂P := fun s ↦
    condExp_Δ_and_drift_sq hsys hlam hK h_clr_le s (hΔ_L1 s) (hΔ_L2 s)
  have hM_props : ∀ t, StronglyMeasurable[ℱ t] (M t) ∧
      Integrable (M t) P ∧ Integrable (fun ω ↦ (M t ω) ^ 2) P ∧
      ∫ ω, M t ω ∂P = 0 ∧
      ∫ ω, (M t ω) ^ 2 ∂P = ∑ s ∈ Finset.range t, ∫ ω, (d s ω) ^ 2 ∂P := by
    intro t
    induction t with
    | zero =>
      have h0 : M 0 = fun _ ↦ 0 := funext fun ω ↦ by simp [M]
      rw [h0]
      exact ⟨stronglyMeasurable_const, integrable_const (0 : ℝ),
        (integrable_const (0 : ℝ)).congr (Filter.Eventually.of_forall fun _ ↦ by simp),
        by simp, by simp⟩
    | succ t ih =>
      rcases ih with ⟨ih_sm, ih_int, ih_L2, ih_mean, ih_sq⟩
      rcases hstep t with ⟨_, _, _, hdt_int, hdt_L2, hdt_mean, _⟩
      have hM_eq : M (t + 1) = fun ω ↦ M t ω + d t ω :=
        funext fun ω ↦ Finset.sum_range_succ _ t
      have hdt_meas : Measurable[ℱ (t + 1)] (d t) :=
        (hΔ_meas t).sub ((stronglyMeasurable_condExp (m := ℱ t)).measurable.mono
          (ℱ.mono (Nat.le_succ t)) le_rfl)
      have hM_sm : StronglyMeasurable[ℱ (t + 1)] (M (t + 1)) := by
        rw [hM_eq]
        exact (ih_sm.mono (ℱ.mono (Nat.le_succ t))).add hdt_meas.stronglyMeasurable
      have hM_int : Integrable (M (t + 1)) P := by rw [hM_eq]; exact ih_int.add hdt_int
      have hMd_int : Integrable (fun ω ↦ M t ω * d t ω) P := by
        refine (ih_L2.add hdt_L2).mono'
          ((ih_sm.mono (ℱ.le t)).aestronglyMeasurable.mul
            (hdt_meas.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
        have h0 := sq_nonneg (|M t ω| - |d t ω|)
        have h1 : |M t ω| ^ 2 = (M t ω) ^ 2 := sq_abs _
        have h2 : |d t ω| ^ 2 = (d t ω) ^ 2 := sq_abs _
        nlinarith
      have hM_L2 : Integrable (fun ω ↦ (M (t + 1) ω) ^ 2) P := by
        have heq : (fun ω ↦ (M (t + 1) ω) ^ 2) =
            fun ω ↦ (M t ω) ^ 2 + 2 * (M t ω * d t ω) + (d t ω) ^ 2 := by
          ext ω; rw [hM_eq]; dsimp only; ring
        rw [heq]; exact (ih_L2.add (hMd_int.const_mul 2)).add hdt_L2
      have hM_mean : ∫ ω, M (t + 1) ω ∂P = 0 := by
        rw [hM_eq, integral_add ih_int hdt_int, ih_mean, hdt_mean, add_zero]
      have hMΔ_int : Integrable (fun ω ↦ M t ω * Δ t ω) P := by
        refine (ih_L2.add (hΔ_L2 t)).mono'
          ((ih_sm.mono (ℱ.le t)).aestronglyMeasurable.mul
            ((hΔ_meas t).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
        have h0 := sq_nonneg (|M t ω| - |Δ t ω|)
        have h1 : |M t ω| ^ 2 = (M t ω) ^ 2 := sq_abs _
        have h2 : |Δ t ω| ^ 2 = (Δ t ω) ^ 2 := sq_abs _
        nlinarith
      have hMa_int : Integrable (fun ω ↦ M t ω * a t ω) P := by
        refine (hMΔ_int.sub hMd_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Pi.sub_apply, d]; ring
      have hMd_orth : ∫ ω, M t ω * d t ω ∂P = 0 := by
        have hce : P[fun ω ↦ M t ω * Δ t ω | ℱ t] =ᵐ[P] fun ω ↦ M t ω * a t ω :=
          condExp_mul_of_stronglyMeasurable_left (m := ℱ t) ih_sm hMΔ_int (hΔ_L1 t)
        have h1 : ∫ ω, M t ω * Δ t ω ∂P = ∫ ω, M t ω * a t ω ∂P := by
          rw [← integral_condExp (ℱ.le t), integral_congr_ae hce]
        have hsub : (fun ω ↦ M t ω * d t ω) = fun ω ↦ M t ω * Δ t ω - M t ω * a t ω := by
          ext ω; dsimp only [d]; ring
        rw [hsub, integral_sub hMΔ_int hMa_int, h1, sub_self]
      have hM_sq : ∫ ω, (M (t + 1) ω) ^ 2 ∂P = ∑ s ∈ Finset.range (t + 1), ∫ ω, (d s ω) ^ 2 ∂P := by
        have heq : (fun ω ↦ (M (t + 1) ω) ^ 2) =
            fun ω ↦ ((M t ω) ^ 2 + 2 * (M t ω * d t ω)) + (d t ω) ^ 2 := by
          ext ω; rw [hM_eq]; dsimp only; ring
        have hadd2 : ∫ ω, ((M t ω) ^ 2 + 2 * (M t ω * d t ω)) + (d t ω) ^ 2 ∂P =
            ∫ ω, (M t ω) ^ 2 + 2 * (M t ω * d t ω) ∂P + ∫ ω, (d t ω) ^ 2 ∂P :=
          integral_add (ih_L2.add (hMd_int.const_mul 2)) hdt_L2
        have hadd1 : ∫ ω, (M t ω) ^ 2 + 2 * (M t ω * d t ω) ∂P =
            ∫ ω, (M t ω) ^ 2 ∂P + ∫ ω, 2 * (M t ω * d t ω) ∂P :=
          integral_add ih_L2 (hMd_int.const_mul 2)
        rw [heq, hadd2, hadd1, integral_const_mul, hMd_orth, mul_zero, add_zero,
          Finset.sum_range_succ, ih_sq]
      exact ⟨hM_sm, hM_int, hM_L2, hM_mean, hM_sq⟩
  have hA'_props : ∀ t, StronglyMeasurable[ℱ t] (A' t) ∧
      (∀ ω, 0 ≤ A' t ω ∧ A' t ω ≤ (t : ℝ) * a_sum) ∧
      A t =ᵐ[P] A' t ∧
      Integrable (A' t) P ∧
      Integrable (fun ω ↦ (A' t ω) ^ 2) P ∧
      ∫ ω, A' t ω ∂P ≤ 1 + C_X2 := fun t ↦ by
    have hsm : StronglyMeasurable[ℱ t] (A' t) := by
      have hsum : StronglyMeasurable[ℱ t] (∑ s ∈ Finset.range t, a' s) :=
        Finset.stronglyMeasurable_sum (Finset.range t) fun s hs ↦
          (hstep s).2.2.1.mono (ℱ.mono (Finset.mem_range.mp hs).le)
      have heq : A' t = ∑ s ∈ Finset.range t, a' s :=
        funext fun ω ↦ by simp only [A', Finset.sum_apply]
      rw [heq]; exact hsum
    have hbd : ∀ ω, 0 ≤ A' t ω ∧ A' t ω ≤ (t : ℝ) * a_sum := fun ω ↦ by
      dsimp only [A']
      exact ⟨Finset.sum_nonneg fun s _ ↦ ((hstep s).2.1 ω).1,
        (Finset.sum_le_sum fun s _ ↦ ((hstep s).2.1 ω).2).trans_eq (by simp)⟩
    have hae : A t =ᵐ[P] A' t := by
      have hall : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range t, a s ω = a' s ω :=
        (Filter.eventually_all_finset _).mpr fun s _ ↦ (hstep s).1
      filter_upwards [hall] with ω hω
      dsimp only [A, A']; exact Finset.sum_congr rfl hω
    have hint : Integrable (A' t) P :=
      (integrable_const ((t : ℝ) * a_sum)).mono' (hsm.mono (ℱ.le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd ω).1]; exact (hbd ω).2)
    have hsq : Integrable (fun ω ↦ (A' t ω) ^ 2) P :=
      (integrable_const (((t : ℝ) * a_sum) ^ 2)).mono'
        ((hsm.mono (ℱ.le t)).measurable.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [(hbd ω).1, (hbd ω).2]) (hbd ω).2)
    have hint_le : ∫ ω, A' t ω ∂P ≤ 1 + C_X2 := by
      have hS_eq : ∫ ω, S t ω ∂P = ∫ ω, A' t ω ∂P := by
        have hae_S : S t =ᵐ[P] fun ω ↦ A' t ω + M t ω := by
          filter_upwards [hae] with ω hω; rw [hSAM t ω, hω]
        rw [integral_congr_ae hae_S, integral_add hint (hM_props t).2.1, (hM_props t).2.2.2.1,
          add_zero]
      have hS_le : ∫ ω, S t ω ∂P ≤ ∫ ω, X t ω ∂P := by
        refine integral_mono (hS_L1 t) (hX_L1 t).1 fun ω ↦ ?_
        dsimp only [S]; linarith [hO_nn t ω]
      exact hS_eq ▸ hS_le.trans (hX_L1 t).2
    exact ⟨hsm, hbd, hae, hint, hsq, hint_le⟩
  have hdrift_ineq : ∀ t : ℕ, (t : ℝ) * (κ * a_sum) ≤
      κ * (1 + C_X2) + 4 * C_X2 + 4 * C_O2 + 2 * ∫ ω, (A' t ω) ^ 2 ∂P := fun t ↦ by
    have hM_sq_lb : (t : ℝ) * (κ * a_sum) - κ * ∫ ω, A' t ω ∂P ≤ ∫ ω, (M t ω) ^ 2 ∂P := by
      have ha'_int_s : ∀ s, Integrable (a' s) P := fun s ↦
        (integrable_const a_sum).mono' (((hstep s).2.2.1.mono (ℱ.le s)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hstep s).2.1 ω; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
      have hsum_lb : ∑ s ∈ Finset.range t, κ * (a_sum - ∫ ω, a' s ω ∂P) ≤
          ∫ ω, (M t ω) ^ 2 ∂P := by
        rw [(hM_props t).2.2.2.2]
        exact Finset.sum_le_sum fun s _ ↦ (hstep s).2.2.2.2.2.2
      have hsum_eq : ∑ s ∈ Finset.range t, κ * (a_sum - ∫ ω, a' s ω ∂P) =
          (t : ℝ) * (κ * a_sum) - κ * ∫ ω, A' t ω ∂P := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have : ∑ s ∈ Finset.range t, ∫ ω, a' s ω ∂P = ∫ ω, A' t ω ∂P := by
          dsimp only [A']; rw [integral_finsetSum _ fun s _ ↦ ha'_int_s s]
        rw [this]; ring
      exact hsum_eq ▸ hsum_lb
    have hM_sq_ub : ∫ ω, (M t ω) ^ 2 ∂P ≤ 4 * C_X2 + 4 * C_O2 + 2 * ∫ ω, (A' t ω) ^ 2 ∂P := by
      have hae : (fun ω ↦ (M t ω) ^ 2) =ᵐ[P] fun ω ↦ (S t ω - A' t ω) ^ 2 := by
        filter_upwards [(hA'_props t).2.2.1] with ω hω
        rw [show M t ω = S t ω - A' t ω by linarith [hSAM t ω]]
      have hptw : ∀ ω, (S t ω - A' t ω) ^ 2 ≤
          4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2 + 2 * (A' t ω) ^ 2 := fun ω ↦ by
        dsimp only [S]; nlinarith [sq_nonneg (S t ω + A' t ω), sq_nonneg (X t ω + O t ω)]
      have hint_rhs : Integrable
          (fun ω ↦ (4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2) + 2 * (A' t ω) ^ 2) P :=
        (((hX_L2 t).1.const_mul 4).add ((hO_L2 t).1.const_mul 4)).add
          ((hA'_props t).2.2.2.2.1.const_mul 2)
      have hint_lhs : Integrable (fun ω ↦ (S t ω - A' t ω) ^ 2) P :=
        (hM_props t).2.2.1.congr hae
      have hadd2 : ∫ ω, (4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2) + 2 * (A' t ω) ^ 2 ∂P =
          ∫ ω, 4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2 ∂P + ∫ ω, 2 * (A' t ω) ^ 2 ∂P :=
        integral_add (((hX_L2 t).1.const_mul 4).add ((hO_L2 t).1.const_mul 4))
          ((hA'_props t).2.2.2.2.1.const_mul 2)
      have hadd1 : ∫ ω, 4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2 ∂P =
          ∫ ω, 4 * (X t ω) ^ 2 ∂P + ∫ ω, 4 * (O t ω) ^ 2 ∂P :=
        integral_add ((hX_L2 t).1.const_mul 4) ((hO_L2 t).1.const_mul 4)
      calc ∫ ω, (M t ω) ^ 2 ∂P = ∫ ω, (S t ω - A' t ω) ^ 2 ∂P := integral_congr_ae hae
        _ ≤ ∫ ω, (4 * (X t ω) ^ 2 + 4 * (O t ω) ^ 2) + 2 * (A' t ω) ^ 2 ∂P :=
            integral_mono hint_lhs hint_rhs hptw
        _ = 4 * ∫ ω, (X t ω) ^ 2 ∂P + 4 * ∫ ω, (O t ω) ^ 2 ∂P + 2 * ∫ ω, (A' t ω) ^ 2 ∂P := by
            rw [hadd2, hadd1, integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ 4 * C_X2 + 4 * C_O2 + 2 * ∫ ω, (A' t ω) ^ 2 ∂P := by
            linarith [(hX_L2 t).2, (hO_L2 t).2]
    linarith [mul_le_mul_of_nonneg_left (hA'_props t).2.2.2.2.2 hκ_pos.le]
  have hA'_L2_bound : ∀ u : ℕ, 0 < u →
      ∫ ω, (A' (u ^ 4) ω) ^ 2 ∂P ≤
        8 * C_X2 + 2 * a_sum * (1 + C_X2) + 2 * (C_O8 + 3) * (u : ℝ) := by
    intro u hu
    let t : ℕ := u ^ 4
    have ht_pos : 0 < t := pow_pos hu 4
    have hne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr ht_pos.ne'
    let M_max : Ω → ℝ := fun ω ↦ (Finset.range t).sup' hne (fun s ↦ O (s + 1) ω)
    have hMmax_meas : Measurable M_max :=
      @cd_measurable_sup' ℕ Ω mΩ (Finset.range t) hne (fun s ω ↦ O (s + 1) ω)
        fun s _ ↦ (hO_meas (s + 1)).mono (ℱ.le _) le_rfl
    have hMmax_nn : ∀ ω, 0 ≤ M_max ω := fun ω ↦
      (hO_nn 1 ω).trans (Finset.le_sup' (fun s ↦ O (s + 1) ω) (Finset.mem_range.mpr ht_pos))
    have hMmax_L8 : Integrable (fun ω ↦ (M_max ω) ^ 8) P ∧
        ∫ ω, (M_max ω) ^ 8 ∂P ≤ (t : ℝ) * C_O8 := by
      have hptw : ∀ ω, (M_max ω) ^ 8 ≤ ∑ s ∈ Finset.range t, (O (s + 1) ω) ^ 8 := fun ω ↦ by
        obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun s ↦ O (s + 1) ω)
        rw [show M_max ω = O (s₀ + 1) ω from hs₀_eq]
        exact Finset.single_le_sum (fun s _ ↦ pow_nonneg (hO_nn (s + 1) ω) 8) hs₀
      have hint_rhs : Integrable (fun ω ↦ ∑ s ∈ Finset.range t, (O (s + 1) ω) ^ 8) P :=
        integrable_finsetSum (Finset.range t) fun s _ ↦ (hO_L8 (s + 1)).1
      have hint : Integrable (fun ω ↦ (M_max ω) ^ 8) P :=
        hint_rhs.mono' (hMmax_meas.pow_const 8).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hMmax_nn ω) 8)]; exact hptw ω)
      refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
      rw [integral_finsetSum (Finset.range t) fun s _ ↦ (hO_L8 (s + 1)).1]
      exact (Finset.sum_le_sum fun s _ ↦ (hO_L8 (s + 1)).2).trans_eq (by simp)
    have hMmax_L2 : Integrable (fun ω ↦ (M_max ω) ^ 2) P ∧
        ∫ ω, (M_max ω) ^ 2 ∂P ≤ ((C_O8 + 3) / 4) * (u : ℝ) := by
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
      have hptw : ∀ ω, (M_max ω) ^ 2 ≤ ((M_max ω) ^ 8 + 3 * (u : ℝ) ^ 4) / (4 * (u : ℝ) ^ 3) :=
        fun ω ↦ by
          have hpoly : 0 ≤ ((M_max ω) ^ 2 - (u : ℝ)) ^ 2 *
              ((M_max ω) ^ 4 + 2 * (u : ℝ) * (M_max ω) ^ 2 + 3 * (u : ℝ) ^ 2) := by positivity
          have hsub : (M_max ω) ^ 8 - 4 * (u : ℝ) ^ 3 * (M_max ω) ^ 2 + 3 * (u : ℝ) ^ 4 =
              ((M_max ω) ^ 2 - (u : ℝ)) ^ 2 *
                ((M_max ω) ^ 4 + 2 * (u : ℝ) * (M_max ω) ^ 2 + 3 * (u : ℝ) ^ 2) := by ring
          exact (le_div_iff₀ (by positivity : 0 < 4 * (u : ℝ) ^ 3)).mpr (by linarith)
      have hint_rhs : Integrable
          (fun ω ↦ ((M_max ω) ^ 8 + 3 * (u : ℝ) ^ 4) / (4 * (u : ℝ) ^ 3)) P :=
        (hMmax_L8.1.add (integrable_const _)).div_const _
      have hint : Integrable (fun ω ↦ (M_max ω) ^ 2) P :=
        hint_rhs.mono' (hMmax_meas.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptw ω)
      refine ⟨hint, (integral_mono hint hint_rhs hptw).trans ?_⟩
      rw [integral_div, integral_add hMmax_L8.1 (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      have ht_u : (t : ℝ) = (u : ℝ) ^ 4 := by dsimp only [t]; push_cast; rfl
      calc (∫ ω, (M_max ω) ^ 8 ∂P + 3 * (u : ℝ) ^ 4) / (4 * (u : ℝ) ^ 3)
          ≤ ((u : ℝ) ^ 4 * C_O8 + 3 * (u : ℝ) ^ 4) / (4 * (u : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right (add_le_add (ht_u ▸ hMmax_L8.2) le_rfl) (by positivity)
        _ = ((C_O8 + 3) / 4) * (u : ℝ) := by field_simp [hu_pos.ne']
    have habel_step : ∀ s : ℕ,
        ∫ ω, A' s ω * a' s ω ∂P =
          ∫ ω, (A' (s + 1) ω * S (s + 1) ω - A' s ω * S s ω - a' s ω * S (s + 1) ω) ∂P := by
      intro s
      have hA's_bd := (hA'_props s).2.1
      have hA's_sm := (hA'_props s).1
      have hA'Δ_int : Integrable (fun ω ↦ A' s ω * Δ s ω) P :=
        ((hΔ_L1 s).abs.const_mul ((s : ℝ) * a_sum)).mono'
          ((hA's_sm.mono (ℱ.le s)).aestronglyMeasurable.mul
            ((hΔ_meas s).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            simp_rw [Real.norm_eq_abs]
            rw [abs_mul, abs_of_nonneg (hA's_bd ω).1]
            exact mul_le_mul_of_nonneg_right (hA's_bd ω).2 (abs_nonneg _))
      have hA'a_int : Integrable (fun ω ↦ A' s ω * a s ω) P :=
        (integrable_const ((s : ℝ) * a_sum * a_sum)).mono'
          ((hA's_sm.mono (ℱ.le s)).aestronglyMeasurable.mul
            ((stronglyMeasurable_condExp (m := ℱ s)).mono (ℱ.le s)).aestronglyMeasurable)
          (by
            filter_upwards [(hstep s).1] with ω hω
            have hb := (hstep s).2.1 ω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA's_bd ω).1, hω,
              abs_of_nonneg hb.1]
            exact mul_le_mul (hA's_bd ω).2 hb.2 hb.1 (by positivity))
      have hce := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) hA's_sm hA'Δ_int (hΔ_L1 s)
      have h1 : ∫ ω, A' s ω * a' s ω ∂P = ∫ ω, A' s ω * Δ s ω ∂P := by
        have h1' : ∫ ω, A' s ω * a s ω ∂P = ∫ ω, A' s ω * a' s ω ∂P :=
          integral_congr_ae (by filter_upwards [(hstep s).1] with ω hω; rw [hω])
        have h2' : ∫ ω, P[A' s * Δ s | ℱ s] ω ∂P = ∫ ω, A' s ω * a s ω ∂P :=
          integral_congr_ae hce
        have h3' : ∫ ω, P[A' s * Δ s | ℱ s] ω ∂P = ∫ ω, A' s ω * Δ s ω ∂P := by
          rw [integral_condExp (ℱ.le s)]; simp only [Pi.mul_apply]
        rw [← h1', ← h2', h3']
      have heq : (fun ω ↦ A' s ω * Δ s ω) =
          fun ω ↦ A' (s + 1) ω * S (s + 1) ω - A' s ω * S s ω - a' s ω * S (s + 1) ω := by
        ext ω
        have hA_succ : A' (s + 1) ω = A' s ω + a' s ω := Finset.sum_range_succ _ s
        rw [hA_succ, ← hS_step s ω]; ring
      rw [h1, heq]
    have hA'sq_eq : ∫ ω, (A' t ω) ^ 2 ∂P =
        2 * ∫ ω, (A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω) ∂P +
          ∑ s ∈ Finset.range t, ∫ ω, (a' s ω) ^ 2 ∂P := by
      have hAS_int : ∀ r : ℕ, Integrable (fun ω ↦ A' r ω * S r ω) P := fun r ↦
        ((hS_L1 r).abs.const_mul ((r : ℝ) * a_sum)).mono'
          (((hA'_props r).1.mono (ℱ.le r)).aestronglyMeasurable.mul
            ((hS_meas r).mono (ℱ.le r) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hA'_props r).2.1 ω
            simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg hb.1]
            exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
      have haS_int : ∀ s : ℕ, Integrable (fun ω ↦ a' s ω * S (s + 1) ω) P := fun s ↦
        ((hS_L1 (s + 1)).abs.const_mul a_sum).mono'
          (((hstep s).2.2.1.mono (ℱ.le s)).aestronglyMeasurable.mul
            ((hS_meas (s + 1)).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hstep s).2.1 ω
            simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg hb.1]
            exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
      have hA'a'_int : ∀ s : ℕ, Integrable (fun ω ↦ A' s ω * a' s ω) P := fun s ↦
        (integrable_const ((s : ℝ) * a_sum * a_sum)).mono'
          (((hA'_props s).1.mono (ℱ.le s)).aestronglyMeasurable.mul
            ((hstep s).2.2.1.mono (ℱ.le s)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb1 := (hA'_props s).2.1 ω
            have hb2 := (hstep s).2.1 ω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
            exact mul_le_mul hb1.2 hb2.2 hb2.1 (by positivity))
      have ha'sq_int : ∀ s : ℕ, Integrable (fun ω ↦ (a' s ω) ^ 2) P := fun s ↦
        (integrable_const (a_sum ^ 2)).mono'
          (((hstep s).2.2.1.mono (ℱ.le s)).measurable.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hstep s).2.1 ω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq' (by linarith [hb.1, hb.2]) hb.2)
      have hA_tele : ∀ ω, (A' t ω) ^ 2 =
          2 * ∑ s ∈ Finset.range t, A' s ω * a' s ω + ∑ s ∈ Finset.range t, (a' s ω) ^ 2 := by
        intro ω
        have hstep_sq : ∀ s, (A' (s + 1) ω) ^ 2 - (A' s ω) ^ 2 =
            2 * (A' s ω * a' s ω) + (a' s ω) ^ 2 := fun s ↦ by
          rw [show A' (s + 1) ω = A' s ω + a' s ω from Finset.sum_range_succ _ s]; ring
        have hsum_sq : ∀ n, (A' n ω) ^ 2 =
            ∑ s ∈ Finset.range n, (2 * (A' s ω * a' s ω) + (a' s ω) ^ 2) := fun n ↦ by
          induction n with
          | zero => simp [A']
          | succ n ih => rw [Finset.sum_range_succ, ← ih, ← hstep_sq n]; ring
        rw [hsum_sq t, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_split : ∑ s ∈ Finset.range t, ∫ ω, A' s ω * a' s ω ∂P =
          ∫ ω, (A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω) ∂P := by
        have h1 : ∑ s ∈ Finset.range t, ∫ ω, A' s ω * a' s ω ∂P =
            ∑ s ∈ Finset.range t,
              (∫ ω, A' (s + 1) ω * S (s + 1) ω ∂P - ∫ ω, A' s ω * S s ω ∂P -
                ∫ ω, a' s ω * S (s + 1) ω ∂P) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsub2 : ∫ ω, (A' (s + 1) ω * S (s + 1) ω - A' s ω * S s ω) -
                a' s ω * S (s + 1) ω ∂P =
              ∫ ω, (A' (s + 1) ω * S (s + 1) ω - A' s ω * S s ω) ∂P -
                ∫ ω, a' s ω * S (s + 1) ω ∂P := by
            simpa only [Pi.sub_apply] using
              integral_sub ((hAS_int (s + 1)).sub (hAS_int s)) (haS_int s)
          have hsub1 : ∫ ω, (A' (s + 1) ω * S (s + 1) ω - A' s ω * S s ω) ∂P =
              ∫ ω, A' (s + 1) ω * S (s + 1) ω ∂P - ∫ ω, A' s ω * S s ω ∂P := by
            simpa only [Pi.sub_apply] using integral_sub (hAS_int (s + 1)) (hAS_int s)
          rw [habel_step s, hsub2, hsub1]
        have h2 : ∑ s ∈ Finset.range t,
            (∫ ω, A' (s + 1) ω * S (s + 1) ω ∂P - ∫ ω, A' s ω * S s ω ∂P) =
            ∫ ω, A' t ω * S t ω ∂P := by
          have h0 : ∫ ω, A' 0 ω * S 0 ω ∂P = 0 := by simp [A', S]
          induction t with
          | zero => simp [h0]
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        have hsum_sub : ∑ s ∈ Finset.range t,
            (∫ ω, A' (s + 1) ω * S (s + 1) ω ∂P - ∫ ω, A' s ω * S s ω ∂P -
              ∫ ω, a' s ω * S (s + 1) ω ∂P) =
            (∑ s ∈ Finset.range t,
              (∫ ω, A' (s + 1) ω * S (s + 1) ω ∂P - ∫ ω, A' s ω * S s ω ∂P)) -
              ∑ s ∈ Finset.range t, ∫ ω, a' s ω * S (s + 1) ω ∂P :=
          Finset.sum_sub_distrib _ _
        rw [h1, hsum_sub, h2, ← integral_finsetSum (Finset.range t) fun s _ ↦ haS_int s]
        simpa only [Pi.sub_apply] using
          (integral_sub (hAS_int t)
            (integrable_finsetSum (Finset.range t) fun s _ ↦ haS_int s)).symm
      rw [integral_congr_ae (Filter.Eventually.of_forall hA_tele),
        integral_add ((integrable_finsetSum _ fun s _ ↦ hA'a'_int s).const_mul 2)
          (integrable_finsetSum _ fun s _ ↦ ha'sq_int s),
        integral_const_mul, integral_finsetSum _ fun s _ ↦ hA'a'_int s, hsum_split,
        integral_finsetSum _ fun s _ ↦ ha'sq_int s]
    have hptw_abel : ∀ ω, 2 * (A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω) ≤
        ((1 / 2 : ℝ) * (A' t ω) ^ 2 + 4 * (X t ω) ^ 2) + 4 * (M_max ω) ^ 2 := fun ω ↦ by
      have hA_nn := ((hA'_props t).2.1 ω).1
      have h1 : A' t ω * S t ω ≤ A' t ω * X t ω := by
        dsimp only [S]; nlinarith [hO_nn t ω]
      have h2 : -∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω ≤ A' t ω * M_max ω := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ s ∈ Finset.range t, -(a' s ω * S (s + 1) ω)
            = ∑ s ∈ Finset.range t, (a' s ω * O (s + 1) ω - a' s ω * X (s + 1) ω) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [S]; ring
          _ ≤ ∑ s ∈ Finset.range t, a' s ω * O (s + 1) ω := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              linarith [mul_nonneg ((hstep s).2.1 ω).1 (hX_nn (s + 1) ω)]
          _ ≤ ∑ s ∈ Finset.range t, a' s ω * M_max ω := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ O (k + 1) ω) hs)
                ((hstep s).2.1 ω).1
          _ = A' t ω * M_max ω := by rw [← Finset.sum_mul]
      have h3 : A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω ≤
          A' t ω * (X t ω + M_max ω) := by linarith
      have h4 : 2 * (A' t ω * (X t ω + M_max ω)) ≤
          (1 / 2 : ℝ) * (A' t ω) ^ 2 + 2 * (X t ω + M_max ω) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * A' t ω - (X t ω + M_max ω))]
      have h5 : 2 * (X t ω + M_max ω) ^ 2 ≤ 4 * (X t ω) ^ 2 + 4 * (M_max ω) ^ 2 := by
        nlinarith [sq_nonneg (X t ω - M_max ω)]
      linarith
    have hint_abel_lhs : Integrable
        (fun ω ↦ 2 * (A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω)) P := by
      have hAS_int : Integrable (fun ω ↦ A' t ω * S t ω) P :=
        ((hS_L1 t).abs.const_mul ((t : ℝ) * a_sum)).mono'
          (((hA'_props t).1.mono (ℱ.le t)).aestronglyMeasurable.mul
            ((hS_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hA'_props t).2.1 ω
            simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg hb.1]
            exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
      have haS_int : ∀ s : ℕ, Integrable (fun ω ↦ a' s ω * S (s + 1) ω) P := fun s ↦
        ((hS_L1 (s + 1)).abs.const_mul a_sum).mono'
          (((hstep s).2.2.1.mono (ℱ.le s)).aestronglyMeasurable.mul
            ((hS_meas (s + 1)).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hstep s).2.1 ω
            simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg hb.1]
            exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
      exact (hAS_int.sub (integrable_finsetSum (Finset.range t) fun s _ ↦ haS_int s)).const_mul 2
    have hint_abel_rhs : Integrable
        (fun ω ↦ ((1 / 2 : ℝ) * (A' t ω) ^ 2 + 4 * (X t ω) ^ 2) + 4 * (M_max ω) ^ 2) P :=
      (((hA'_props t).2.2.2.2.1.const_mul (1 / 2)).add ((hX_L2 t).1.const_mul 4)).add
        (hMmax_L2.1.const_mul 4)
    have habel_int_le :
        2 * ∫ ω, (A' t ω * S t ω - ∑ s ∈ Finset.range t, a' s ω * S (s + 1) ω) ∂P ≤
          (1 / 2 : ℝ) * ∫ ω, (A' t ω) ^ 2 ∂P + 4 * C_X2 + 4 * ((C_O8 + 3) / 4 * (u : ℝ)) := by
      have hm := (integral_mono hint_abel_lhs hint_abel_rhs hptw_abel)
      have hadd2 : ∫ ω, ((1 / 2 : ℝ) * (A' t ω) ^ 2 + 4 * (X t ω) ^ 2) + 4 * (M_max ω) ^ 2 ∂P =
          ∫ ω, ((1 / 2 : ℝ) * (A' t ω) ^ 2 + 4 * (X t ω) ^ 2) ∂P +
            ∫ ω, 4 * (M_max ω) ^ 2 ∂P := by
        simpa only [Pi.add_apply] using integral_add
          (((hA'_props t).2.2.2.2.1.const_mul (1 / 2)).add ((hX_L2 t).1.const_mul 4))
          (hMmax_L2.1.const_mul 4)
      have hadd1 : ∫ ω, (1 / 2 : ℝ) * (A' t ω) ^ 2 + 4 * (X t ω) ^ 2 ∂P =
          ∫ ω, (1 / 2 : ℝ) * (A' t ω) ^ 2 ∂P + ∫ ω, 4 * (X t ω) ^ 2 ∂P := by
        simpa only [Pi.add_apply] using integral_add
          ((hA'_props t).2.2.2.2.1.const_mul (1 / 2)) ((hX_L2 t).1.const_mul 4)
      rw [integral_const_mul] at hm
      rw [hadd2, hadd1, integral_const_mul, integral_const_mul, integral_const_mul] at hm
      linarith [(hX_L2 t).2, hMmax_L2.2]
    have ha'_sq_sum_le : ∑ s ∈ Finset.range t, ∫ ω, (a' s ω) ^ 2 ∂P ≤ a_sum * (1 + C_X2) := by
      have ha'sq_int : ∀ s : ℕ, Integrable (fun ω ↦ (a' s ω) ^ 2) P := fun s ↦
        (integrable_const (a_sum ^ 2)).mono'
          (((hstep s).2.2.1.mono (ℱ.le s)).measurable.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            have hb := (hstep s).2.1 ω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq' (by linarith [hb.1, hb.2]) hb.2)
      have h1 : ∀ s ω, (a' s ω) ^ 2 ≤ a_sum * a' s ω := fun s ω ↦ by
        have hb := (hstep s).2.1 ω
        nlinarith [hb.1, hb.2]
      calc ∑ s ∈ Finset.range t, ∫ ω, (a' s ω) ^ 2 ∂P
          = ∫ ω, ∑ s ∈ Finset.range t, (a' s ω) ^ 2 ∂P :=
            (integral_finsetSum _ fun s _ ↦ ha'sq_int s).symm
        _ ≤ ∫ ω, a_sum * A' t ω ∂P := by
            refine integral_mono (integrable_finsetSum _ fun s _ ↦ ha'sq_int s)
              ((hA'_props t).2.2.2.1.const_mul a_sum) fun ω ↦ ?_
            dsimp only [A']; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun s _ ↦ h1 s ω
        _ = a_sum * ∫ ω, A' t ω ∂P := integral_const_mul _ _
        _ ≤ a_sum * (1 + C_X2) := mul_le_mul_of_nonneg_left (hA'_props t).2.2.2.2.2 ha_sum_pos.le
    linarith [hA'sq_eq, habel_int_le, ha'_sq_sum_le]
  let B₀ : ℝ := κ * (1 + C_X2) + 4 * C_X2 + 4 * C_O2 + 2 * (8 * C_X2 + 2 * a_sum * (1 + C_X2))
  let B₁ : ℝ := 4 * (C_O8 + 3)
  let u : ℕ := Nat.ceil (max 1 ((|B₀| + B₁ + 1) / (κ * a_sum))) + 1
  have hu_pos : 0 < u := Nat.succ_pos _
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
  have hu_large : (|B₀| + B₁ + 1) / (κ * a_sum) ≤ (u : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have h1 := hdrift_ineq (u ^ 4)
  have h2 := hA'_L2_bound u hu_pos
  have h3 : ((u ^ 4 : ℕ) : ℝ) * (κ * a_sum) ≤ B₀ + B₁ * (u : ℝ) := by
    dsimp only [B₀, B₁]; linarith
  have h4 : |B₀| + B₁ + 1 ≤ (u : ℝ) * (κ * a_sum) :=
    (div_le_iff₀ (mul_pos hκ_pos ha_sum_pos)).mp hu_large
  have hu2_le_u4 : (u : ℝ) ^ 2 ≤ ((u ^ 4 : ℕ) : ℝ) := by
    push_cast; exact pow_le_pow_right₀ hu_ge1 (by norm_num : 2 ≤ 4)
  have h5 : (|B₀| + B₁ + 1) * (u : ℝ) ≤ ((u ^ 4 : ℕ) : ℝ) * (κ * a_sum) := by
    calc (|B₀| + B₁ + 1) * (u : ℝ) ≤ ((u : ℝ) * (κ * a_sum)) * (u : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hu_ge1)
      _ = (u : ℝ) ^ 2 * (κ * a_sum) := by ring
      _ ≤ ((u ^ 4 : ℕ) : ℝ) * (κ * a_sum) :=
          mul_le_mul_of_nonneg_right hu2_le_u4 (mul_pos hκ_pos ha_sum_pos).le
  have h6 : B₀ + B₁ * (u : ℝ) < (|B₀| + B₁ + 1) * (u : ℝ) := by
    nlinarith [le_abs_self B₀, abs_nonneg B₀, hu_ge1]
  linarith

end Papers.arxiv_2011_10205
