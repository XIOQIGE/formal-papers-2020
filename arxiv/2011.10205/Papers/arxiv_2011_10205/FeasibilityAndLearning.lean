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

public import Papers.arxiv_2011_10205.CriticalDrift

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centralized Feasibility

This module formalizes centralized feasibility necessity and sufficiency from Gaitonde and Tardos
(`arXiv:2011.10205v1`) on top of the general adapted queuing system, window age-decrease engine,
Pemantle–Rosenthal strong stability, and critical `L²` drift lower bound from `AdaptedQueuing`,
`AdaptedDrift`, and `CriticalDrift`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `isCentrallyFeasible_of_isStronglyStableProcess` proves necessity of strict prefix majorization
  `IsCentrallyFeasible μ lam` for any strongly stable `IsAdaptedQueuingSystem` (possibly
  randomized), via critical `L²` drift lower bounds (`not_bounded_L2_age_of_condExp_clr_le`).
* `oldestFirstStep` and `oldestFirstPolicy` construct deterministic oldest-first scheduling on
  `EnvSampleSpace n m`, proving `isAdaptedEnvPolicy_oldestFirstPolicy`,
  `isStronglyStableProcess_oldestFirstPolicy`, and the full equivalence
  `isCentrallyFeasible_iff_exists_stronglyStable_envPolicy`.

## Main declarations

* `Papers.arxiv_2011_10205.isCentrallyFeasible_of_isStronglyStableProcess`
* `Papers.arxiv_2011_10205.pos_of_isCentrallyFeasible`
* `Papers.arxiv_2011_10205.oldestFirstRank`, `Papers.arxiv_2011_10205.oldestFirstStep`,
  `Papers.arxiv_2011_10205.oldestFirstPolicy`
* `Papers.arxiv_2011_10205.isAdaptedEnvPolicy_oldestFirstPolicy`,
  `Papers.arxiv_2011_10205.isStronglyStableProcess_oldestFirstPolicy`,
  `Papers.arxiv_2011_10205.isCentrallyFeasible_iff_exists_stronglyStable_envPolicy`

## Source correspondence

* Centralized feasibility (`arXiv:2011.10205v1`, Theorem 2.1, Eq. (1)):
  `isCentrallyFeasible_of_isStronglyStableProcess`, `oldestFirstStep`, `oldestFirstPolicy`,
  `isStronglyStableProcess_oldestFirstPolicy`,
  `isCentrallyFeasible_iff_exists_stronglyStable_envPolicy`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Prefix-sum inequalities, coin expectations, and block Azuma bounds -/

private lemma card_filter_lt_eq {d : ℕ} {k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < k).card = k := by
  let T := Finset.univ.filter fun i : Fin d ↦ i.1 < k
  let e : Fin k ≃ T :=
    { toFun := fun r ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
      invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun r ↦ Fin.ext rfl
      right_inv := fun i ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.card_coe T, Fintype.card_congr e.symm, Fintype.card_fin]

private lemma sum_le_prefixSum_of_card_le {d : ℕ} {v : Fin d → ℝ} (hv_nn : ∀ j, 0 ≤ v j)
    (hv_anti : Antitone v) (S : Finset (Fin d)) {k : ℕ} (hcard : S.card ≤ k) :
    ∑ j ∈ S, v j ≤ ∑ j : Fin d with j.1 < k, v j := by
  let T : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.1 < k
  change ∑ j ∈ S, v j ≤ ∑ j ∈ T, v j
  by_cases hsub : S ⊆ T
  · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hv_nn _
  · obtain ⟨j₀, hj₀S, hj₀T⟩ := Finset.not_subset.mp hsub
    have hk_le_j0 : k ≤ j₀.1 := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hj₀T
    have hk_lt_d : k < d := lt_of_le_of_lt hk_le_j0 j₀.2
    have hT_card : T.card = k := card_filter_lt_eq hk_lt_d.le
    have hS_split := Finset.card_sdiff_add_card_inter S T
    have hT_split := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at hT_split
    have hcard_sdiff : (S \ T).card ≤ (T \ S).card := by omega
    let jk : Fin d := ⟨k, hk_lt_d⟩
    have hS_le : ∑ j ∈ S \ T, v j ≤ ((S \ T).card : ℝ) * v jk := by
      calc ∑ j ∈ S \ T, v j ≤ ∑ _j ∈ S \ T, v jk := Finset.sum_le_sum fun j hj ↦ by
            have hj_not : j ∉ T := (Finset.mem_sdiff.mp hj).2
            have hkj : jk ≤ j := by
              change k ≤ j.1
              simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hj_not
            exact hv_anti hkj
        _ = ((S \ T).card : ℝ) * v jk := by simp
    have hT_ge : ((T \ S).card : ℝ) * v jk ≤ ∑ j ∈ T \ S, v j := by
      calc ((T \ S).card : ℝ) * v jk = ∑ _j ∈ T \ S, v jk := by simp
        _ ≤ ∑ j ∈ T \ S, v j := Finset.sum_le_sum fun j hj ↦ by
            have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
            have hjk : j ≤ jk := by
              change j.1 ≤ k
              exact ((Finset.mem_filter.mp hjT).2).le
            exact hv_anti hjk
    have hmid : ((S \ T).card : ℝ) * v jk ≤ ((T \ S).card : ℝ) * v jk :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_sdiff) (hv_nn jk)
    have hsum_S : ∑ j ∈ S, v j = ∑ j ∈ S \ T, v j + ∑ j ∈ S ∩ T, v j := by
      calc ∑ j ∈ S, v j = ∑ j ∈ (S \ T) ∪ (S ∩ T), v j := by rw [Finset.sdiff_union_inter]
        _ = ∑ j ∈ S \ T, v j + ∑ j ∈ S ∩ T, v j :=
            Finset.sum_union
              (Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left)
    have hsum_T : ∑ j ∈ T, v j = ∑ j ∈ T \ S, v j + ∑ j ∈ T ∩ S, v j := by
      calc ∑ j ∈ T, v j = ∑ j ∈ (T \ S) ∪ (T ∩ S), v j := by rw [Finset.sdiff_union_inter]
        _ = ∑ j ∈ T \ S, v j + ∑ j ∈ T ∩ S, v j :=
            Finset.sum_union
              (Disjoint.mono_right Finset.inter_subset_right disjoint_sdiff_self_left)
    rw [hsum_S, hsum_T, Finset.inter_comm T S]
    linarith

private lemma arrivalSum_le_arrivalPrefixSum {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam) (K : Finset (Fin n)) :
    arrivalSum lam K ≤ arrivalPrefixSum lam K.card := by
  rw [arrivalSum_apply, arrivalPrefixSum_apply]
  exact sum_le_prefixSum_of_card_le (fun i ↦ (hvalid.lam_pos i).le) hvalid.antitone_lam K le_rfl

private lemma coe_projIcc_eq_self {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

private lemma coinMeasure_real_true {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (j : Fin m) :
    (coinMeasure μ).real {c : Fin m → Bool | c j = true} = μ j := by
  have hset : {c : Fin m → Bool | c j = true} =
      Set.univ.pi fun j' : Fin m ↦ if j' = j then ({true} : Set Bool) else Set.univ := by
    ext c; simp only [mem_ofPred, mem_univ_pi]
    refine ⟨fun h j' ↦ ?_, fun h ↦ by simpa using h j⟩
    split_ifs with hj
    · subst hj; exact h
    · trivial
  rw [measureReal_def, hset, coinMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_eq_single j]
  · simp only [↓reduceIte, ← measureReal_def]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) (mem_singleton true) (by decide)]
    exact coe_projIcc_eq_self (hμ j).1 (hμ j).2
  · intro j' _ hne
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne, measure_univ, ENNReal.toReal_one]
  · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot

theorem measurable_comp_discrete {Ω α β : Type*} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} (g : α → β) (hf : Measurable[m'] f) :
    Measurable[m'] (fun ω ↦ g (f ω)) :=
  @Measurable.comp Ω α β m' _ _ g f (@Measurable.of_discrete α β _ _ _ g) hf

theorem measurable_pi_eval_coord {Ω ι α : Type*} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → ι → α} (hf : Measurable[m'] f) (i : ι) :
    Measurable[m'] (fun ω ↦ f ω i) :=
  @Measurable.comp Ω (ι → α) α m' _ _ (Function.eval i) f
    (@measurable_pi_apply ι (fun _ ↦ α) _ i) hf

private lemma measurable_indicator_one_of_meas {Ω : Type*} [m' : MeasurableSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) :
    Measurable (s.indicator (fun _ ↦ (1 : ℝ))) :=
  measurable_const.indicator hs

private lemma indepFun_indicator_one_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ P)
    {s : Set Ω} (hs : MeasurableSet[m₁] s) {g : Ω → ℝ} (hg : Measurable[m₂] g) :
    s.indicator (fun _ ↦ (1 : ℝ)) ⟂ᵢ[P] g := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun R T hR hT ↦ ?_
  have h1 : MeasurableSet[m₁] (s.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' R) :=
    (@measurable_indicator_one_of_meas Ω m₁ s hs) hR
  exact (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hind _ _ h1 (hg hT)

theorem condExp_const_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₀ m₁ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    (hind : Indep m₀ m₁ P) {f : Ω → ℝ} (hf_m : Measurable[m₁] f) (hf_int : Integrable f P) :
    P[f | m₀] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀ hf_int
    (fun s _ _ ↦ integrableOn_const (hs := measure_ne_top P s)) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs_mΩ : MeasurableSet[mΩ] s := hm₀ s hs
  have hind_ind : s.indicator (fun _ ↦ (1 : ℝ)) ⟂ᵢ[P] f :=
    @indepFun_indicator_one_of_indep Ω mΩ P m₀ m₁ hind s hs f hf_m
  have hind_int : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hs_mΩ
  have hmul : s.indicator f = fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * f ω := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [setIntegral_const, smul_eq_mul]
  calc P.real s * ∫ ω, f ω ∂P
      = (∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * ∫ ω, f ω ∂P := by
        rw [show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hs_mΩ]
    _ = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂P :=
        (hind_ind.integral_fun_mul_eq_mul_integral hind_int.aestronglyMeasurable
          hf_int.aestronglyMeasurable).symm
    _ = ∫ ω in s, f ω ∂P := by rw [← hmul, integral_indicator hs_mΩ]

theorem integral_coin_eq_mu {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (hvalid : IsValidSystemParams μ lam)
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (s : ℕ) (j : Fin m) :
    ∫ ω, (if coin s ω j = true then (1 : ℝ) else 0) ∂P = μ j := by
  have hm_coin : Measurable[mΩ] (coin s) := (hsys.coin_meas s).mono (ℱ.le (s + 1)) le_rfl
  have hm_set : MeasurableSet[mΩ] {ω : Ω | coin s ω j = true} :=
    measurable_comp_discrete (fun c : Fin m → Bool ↦ c j) hm_coin (MeasurableSet.singleton true)
  have hind_fn : (fun ω ↦ if coin s ω j = true then (1 : ℝ) else 0) =
      {ω : Ω | coin s ω j = true}.indicator (1 : Ω → ℝ) := by
    ext ω; simp [Set.indicator_apply]
  rw [hind_fn, integral_indicator_one hm_set]
  have hpre : {ω : Ω | coin s ω j = true} = coin s ⁻¹' {c : Fin m → Bool | c j = true} := rfl
  rw [measureReal_def, hpre,
    ← Measure.map_apply hm_coin (DiscreteMeasurableSpace.forall_measurableSet _),
    (hasLaw_coin_of_isAdapted hsys s).map_eq, ← measureReal_def]
  exact coinMeasure_real_true (fun j' ↦ ⟨hvalid.μ_nonneg j', hvalid.μ_le_one j'⟩) j

private lemma coinPrefix_condExp_eq {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (hvalid : IsValidSystemParams μ lam)
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap) (s : ℕ) (K : Finset (Fin n)) :
    P[fun ω ↦ ∑ j : Fin m with j.1 < K.card,
        (if coin s ω j = true then (1 : ℝ) else 0) | ℱ s] =ᵐ[P]
      fun _ ↦ serverPrefixSum μ K.card := by
  let g : (Fin m → Bool) → ℝ := fun c ↦
    ∑ j : Fin m with j.1 < K.card, (if c j = true then (1 : ℝ) else 0)
  let Y : Ω → ℝ := fun ω ↦ g (coin s ω)
  have hm_coin : Measurable[mΩ] (coin s) := (hsys.coin_meas s).mono (ℱ.le (s + 1)) le_rfl
  have hY_comap : Measurable[MeasurableSpace.comap (coin s) inferInstance] Y :=
    @measurable_comp_discrete Ω (Fin m → Bool) ℝ
      (MeasurableSpace.comap (coin s) inferInstance) _ _ _ (coin s) g
      (@comap_measurable Ω (Fin m → Bool) _ (coin s))
  have hY_mΩ : Measurable[mΩ] Y := measurable_comp_discrete g hm_coin
  have hY_int : Integrable Y P :=
    (integrable_const (m : ℝ)).mono' hY_mΩ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
          split_ifs <;> norm_num).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))
  have hind : Indep (ℱ s) (MeasurableSpace.comap (coin s) inferInstance) P :=
    indep_of_indep_of_le_left (indep_coin_of_isAdapted hsys s) le_sup_left
  have hce := condExp_const_of_indep (ℱ.le s) hind hY_comap hY_int
  have hterm_int : ∀ j : Fin m, Integrable (fun ω ↦ if coin s ω j = true then (1 : ℝ) else 0) P :=
    fun j ↦ (integrable_const (1 : ℝ)).mono'
      (measurable_comp_discrete (fun c : Fin m → Bool ↦
        if c j = true then (1 : ℝ) else 0) hm_coin).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hint_eq : ∫ ω, Y ω ∂P = serverPrefixSum μ K.card := by
    change ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < K.card),
        if coin s ω j = true then (1 : ℝ) else 0) ∂P = _
    rw [integral_finsetSum _ (fun j _ ↦ hterm_int j), serverPrefixSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ integral_coin_eq_mu hvalid hsys s j
  filter_upwards [hce] with ω hω
  exact hω.trans hint_eq

theorem coinPrefix_block_tail {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (hvalid : IsValidSystemParams μ lam)
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hm : 0 < m) (K : Finset (Fin n)) {c_coef δ_c : ℝ}
    (hc_pos : 0 < c_coef) (hδ_c : 0 < δ_c)
    (h_cap : c_coef * arrivalPrefixSum lam K.card ≤ serverPrefixSum μ K.card)
    (t₁ L₁ : ℕ) (hL₁ : 1 ≤ L₁) {E₁ : Set Ω} (hE₁ : MeasurableSet[ℱ t₁] E₁) :
    P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
        ∑ j : Fin m with j.1 < K.card, (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
          (1 - δ_c) * (L₁ : ℝ) * (c_coef * arrivalSum lam K)}) ≤
      Real.exp (-(2 * δ_c ^ 2 * c_coef ^ 2 * (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2) *
          (L₁ : ℝ)) * P.real E₁ := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j : Fin m with j.1 < K.card, (if coin (t₁ + k) ω j = true then (1 : ℝ) else 0)
  let μ_val : ℝ := c_coef * arrivalSum lam K
  let u : ℝ := δ_c * (L₁ : ℝ) * μ_val
  have hμ_val_nn : 0 ≤ μ_val :=
    mul_nonneg hc_pos.le (arrivalSum_nonneg (fun i ↦ (hvalid.lam_pos i).le) K)
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hδ_c.le (Nat.cast_nonneg L₁)) hμ_val_nn
  have hM_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hY_meas : ∀ k < L₁, StronglyMeasurable[ℱ (t₁ + k + 1)] (Y k) := fun k _ ↦ by
    let g : (Fin m → Bool) → ℝ := fun c ↦
      ∑ j : Fin m with j.1 < K.card, (if c j = true then (1 : ℝ) else 0)
    exact (@measurable_comp_discrete Ω (Fin m → Bool) ℝ (ℱ (t₁ + k + 1)) _ _ _
      (coin (t₁ + k)) g (hsys.coin_meas (t₁ + k))).stronglyMeasurable
  have hY_mem : ∀ k < L₁, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc (0 : ℝ) (m : ℝ) := fun k _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
  have hY_ce : ∀ k < L₁, (fun _ ↦ μ_val) ≤ᵐ[P] P[Y k | ℱ (t₁ + k)] := fun k _ ↦ by
    have hle_srv : μ_val ≤ serverPrefixSum μ K.card :=
      (mul_le_mul_of_nonneg_left (arrivalSum_le_arrivalPrefixSum hvalid K) hc_pos.le).trans h_cap
    filter_upwards [coinPrefix_condExp_eq hvalid hsys (t₁ + k) K] with ω hω
    exact hle_srv.trans_eq hω.symm
  have haz := measureReal_inter_sum_le_of_condExp_ge hE₁ hM_pos hu_nn hY_meas hY_mem hY_ce
  have hrhs_eq : (L₁ : ℝ) * μ_val - u = (1 - δ_c) * (L₁ : ℝ) * (c_coef * arrivalSum lam K) := by
    dsimp only [u, μ_val]; ring
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁
  have hexp_eq : -2 * u ^ 2 / ((L₁ : ℝ) * (m : ℝ) ^ 2) =
      -(2 * δ_c ^ 2 * c_coef ^ 2 * (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2) * (L₁ : ℝ) := by
    dsimp only [u, μ_val]; field_simp [hL₁_pos.ne', hM_pos.ne']
  rw [hrhs_eq, hexp_eq] at haz
  exact haz

/-! ### Part 1: Centralized Feasibility (Theorem 2.1) -/

private abbrev necessityStepMS {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (route : ℕ → Ω → Fin n → Fin m) (s : ℕ) : MeasurableSpace Ω :=
  ℱ s ⊔ MeasurableSpace.comap (route s) inferInstance

/-- **Necessity of central feasibility (Theorem 2.1, necessity direction):**
every adapted (possibly randomized) queuing system that is strongly stable satisfies strict prefix
majorization `IsCentrallyFeasible μ lam`. -/
theorem isCentrallyFeasible_of_isStronglyStableProcess {n m : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool}
    {gap : ℕ → Ω → Fin n → ℕ}
    (hvalid : IsValidSystemParams μ lam)
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hss : IsStronglyStableProcess P (evalAge 0 route coin gap)) :
    IsCentrallyFeasible μ lam := by
  by_contra hnot
  simp only [isCentrallyFeasible_iff, not_forall, not_lt] at hnot
  rcases hnot with ⟨k, hk1, hkn, hsrv_le⟩
  let K : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hn_pos : 0 < n := lt_of_lt_of_le hk1 hkn
  have hK_ne : K.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
  have hK_card : K.card = k := card_filter_lt_eq hkn
  have hK_arr : arrivalSum lam K = arrivalPrefixSum lam k := by
    rw [arrivalSum_apply, arrivalPrefixSum_apply]
  have hlam_Ioo : ∀ i : Fin n, 0 < lam i ∧ lam i < 1 :=
    fun i ↦ ⟨hvalid.lam_pos i, hvalid.lam_lt_one i⟩
  have hL2 : ∀ i ∈ K, ∃ C : ℝ, ∀ t : ℕ,
      Integrable (fun ω ↦ (evalAge 0 route coin gap t ω i) ^ 2) P ∧
        ∫ ω, (evalAge 0 route coin gap t ω i) ^ 2 ∂P ≤ C := fun i _ ↦ by
    obtain ⟨C, hC⟩ := (isStronglyStableProcess_iff.mp hss) 2 (by norm_num) i
    refine ⟨C, fun t ↦ ?_⟩
    simpa only [Real.rpow_two] using hC t
  have hclr_le : ∀ s : ℕ,
      P[fun ω ↦ ∑ i ∈ K, stepCleared s (evalTimestamp 0 route coin gap s ω)
          (route s ω) (coin s ω) i | ℱ s] ≤ᵐ[P] fun _ ↦ arrivalSum lam K := by
    intro s
    have hroute_mΩ : Measurable[mΩ] (route s) := (hsys.route_meas s).mono (ℱ.le (s + 1)) le_rfl
    have hcoin_mΩ : Measurable[mΩ] (coin s) := (hsys.coin_meas s).mono (ℱ.le (s + 1)) le_rfl
    have hm_s_le : necessityStepMS ℱ route s ≤ mΩ := sup_le (ℱ.le s) hroute_mΩ.comap_le
    let W : Ω → ℝ := fun ω ↦ ∑ i ∈ K,
      stepCleared s (evalTimestamp 0 route coin gap s ω) (route s ω) (coin s ω) i
    let a_fn : Fin m → Ω → ℝ := fun j ω ↦
      if j ∈ K.image (route s ω) then (1 : ℝ) else 0
    let b_fn : Fin m → Ω → ℝ := fun j ω ↦
      if coin s ω j = true then (1 : ℝ) else 0
    let Z : Ω → ℝ := fun ω ↦ ∑ j : Fin m, a_fn j ω * b_fn j ω
    have hW_int : Integrable W P := by
      have hW_m : Measurable[mΩ] W := Finset.measurable_sum K fun i _ ↦
        (measurable_stepCleared_coord_adapted hsys s i).mono (ℱ.le (s + 1)) le_rfl
      refine (integrable_const (K.card : ℝ)).mono' hW_m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        stepCleared_nonneg _ _ _ _ _)]
      exact (Finset.sum_le_sum fun i _ ↦ stepCleared_le_one _ _ _ _ _).trans_eq (by simp)
    have ha_sm : ∀ j : Fin m, StronglyMeasurable[necessityStepMS ℱ route s] (a_fn j) := fun j ↦ by
      let g : (Fin n → Fin m) → ℝ := fun r ↦ if j ∈ K.image r then (1 : ℝ) else 0
      have hm_comap : Measurable[MeasurableSpace.comap (route s) inferInstance] (a_fn j) :=
        @measurable_comp_discrete Ω (Fin n → Fin m) ℝ
          (MeasurableSpace.comap (route s) inferInstance) _ _ _ (route s) g
          (@comap_measurable Ω (Fin n → Fin m) _ (route s))
      exact (hm_comap.mono
        (le_sup_right :
          MeasurableSpace.comap (route s) inferInstance ≤ necessityStepMS ℱ route s)
        le_rfl).stronglyMeasurable
    have hb_comap : ∀ j : Fin m,
        Measurable[MeasurableSpace.comap (coin s) inferInstance] (b_fn j) := fun j ↦
      @measurable_comp_discrete Ω (Fin m → Bool) ℝ
        (MeasurableSpace.comap (coin s) inferInstance) _ _ _ (coin s)
        (fun c ↦ if c j = true then (1 : ℝ) else 0)
        (@comap_measurable Ω (Fin m → Bool) _ (coin s))
    have hb_int : ∀ j : Fin m, Integrable (b_fn j) P := fun j ↦
      (integrable_const (1 : ℝ)).mono'
        (measurable_comp_discrete (fun c : Fin m → Bool ↦
          if c j = true then (1 : ℝ) else 0) hcoin_mΩ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [b_fn]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hab_int : ∀ j : Fin m, Integrable (fun ω ↦ a_fn j ω * b_fn j ω) P := fun j ↦
      (integrable_const (1 : ℝ)).mono'
        (((ha_sm j).mono hm_s_le).aestronglyMeasurable.mul
          (hb_int j).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [a_fn, b_fn]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hZ_int : Integrable Z P := integrable_finsetSum Finset.univ fun j _ ↦ hab_int j
    have hW_le_Z : W ≤ᵐ[P] Z := Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [W, Z]
      rw [sum_stepCleared_eq_sum_servers]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [a_fn, b_fn]
      by_cases h : coin s ω j = true ∧ ∃ i ∈ K,
          selectedQueue s (evalTimestamp 0 route coin gap s ω) (route s ω) j = some i
      · rcases h with ⟨hcoin, i₀, hi₀K, hsel⟩
        have hj_img : j ∈ K.image (route s ω) := by
          have hir : route s ω i₀ = j :=
            (mem_activeSenders.mp (selectedQueue_mem_activeSenders hsel).1).2
          exact hir ▸ Finset.mem_image_of_mem _ hi₀K
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hcoin, i₀, hi₀K, hsel⟩ hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hj_img hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hcoin hn, one_mul]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
        split_ifs <;> norm_num
    have hZ_ce_term : ∀ j : Fin m,
        P[fun ω ↦ a_fn j ω * b_fn j ω | necessityStepMS ℱ route s] =ᵐ[P]
          fun ω ↦ a_fn j ω * μ j := fun j ↦ by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := necessityStepMS ℱ route s)
        (ha_sm j) (hab_int j) (hb_int j)
      have hconst := condExp_const_of_indep hm_s_le (indep_coin_of_isAdapted hsys s)
        (hb_comap j) (hb_int j)
      have hint_b : ∫ ω, b_fn j ω ∂P = μ j := integral_coin_eq_mu hvalid hsys s j
      filter_upwards [hpull, hconst] with ω h1 h2
      change P[a_fn j * b_fn j | necessityStepMS ℱ route s] ω = _
      rw [h1, Pi.mul_apply, h2, hint_b]
    have hZ_ce : P[Z | necessityStepMS ℱ route s] =ᵐ[P]
        fun ω ↦ ∑ j ∈ K.image (route s ω), μ j := by
      have h1 := condExp_finsetSum (m := necessityStepMS ℱ route s)
        (s := (Finset.univ : Finset (Fin m))) fun j _ ↦ hab_int j
      have h2 : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.univ : Finset (Fin m)),
          P[fun ω' ↦ a_fn j ω' * b_fn j ω' | necessityStepMS ℱ route s] ω = a_fn j ω * μ j :=
        (Filter.eventually_all_finset _).mpr fun j _ ↦ hZ_ce_term j
      filter_upwards [h1, h2] with ω hω1 hω2
      have hZ_fun : Z = ∑ j : Fin m, fun ω' ↦ a_fn j ω' * b_fn j ω' :=
        funext fun ω' ↦ by simp only [Z, Finset.sum_apply]
      rw [hZ_fun, hω1, Finset.sum_apply]
      calc ∑ j : Fin m, P[fun ω' ↦ a_fn j ω' * b_fn j ω' | necessityStepMS ℱ route s] ω
          = ∑ j : Fin m, a_fn j ω * μ j := Finset.sum_congr rfl fun j hj ↦ hω2 j hj
        _ = ∑ j : Fin m, if j ∈ K.image (route s ω) then μ j else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [a_fn]; split_ifs <;> simp
        _ = ∑ j ∈ K.image (route s ω), μ j := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hW_ms : P[W | necessityStepMS ℱ route s] ≤ᵐ[P] fun _ ↦ arrivalSum lam K := by
      filter_upwards [condExp_mono (m := necessityStepMS ℱ route s) hW_int hZ_int hW_le_Z, hZ_ce]
        with ω h1 h2
      rw [h2] at h1
      have himg_card : (K.image (route s ω)).card ≤ k :=
        Finset.card_image_le.trans_eq hK_card
      have hsrv_bd : ∑ j ∈ K.image (route s ω), μ j ≤ serverPrefixSum μ k := by
        rw [serverPrefixSum_apply]
        exact sum_le_prefixSum_of_card_le hvalid.μ_nonneg hvalid.antitone_μ _ himg_card
      exact h1.trans (hsrv_bd.trans (hsrv_le.trans_eq hK_arr.symm))
    have htower := condExp_condExp_of_le (μ := P)
      (le_sup_left : ℱ s ≤ necessityStepMS ℱ route s) hm_s_le (f := W)
    have hmono := condExp_mono (m := ℱ s) integrable_condExp (integrable_const (arrivalSum lam K))
      hW_ms
    filter_upwards [htower, hmono] with ω h1 h2
    rw [h1, condExp_const (ℱ.le s)] at h2
    exact h2
  exact not_bounded_L2_age_of_condExp_clr_le hsys hlam_Ioo hK_ne hclr_le hL2

/-- If `0 < n`, `IsValidSystemParams μ lam`, and `IsCentrallyFeasible μ lam`, then `0 < m`. -/
theorem pos_of_isCentrallyFeasible {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hvalid : IsValidSystemParams μ lam) (hfeas : IsCentrallyFeasible μ lam) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  have h1 := (isCentrallyFeasible_iff.mp hfeas) 1 le_rfl hn
  have hlam0 : 0 < lam ⟨0, hn⟩ := hvalid.lam_pos ⟨0, hn⟩
  have hle : lam ⟨0, hn⟩ ≤ arrivalPrefixSum lam 1 := by
    rw [arrivalPrefixSum_apply]
    exact Finset.single_le_sum (fun i _ ↦ (hvalid.lam_pos i).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩)
  have hsrv0 : serverPrefixSum μ 1 = 0 := by simp [serverPrefixSum_apply]
  linarith

/-- Deterministic oldest-first rank of queue `i` given timestamps `ts : Fin n → ℤ`, breaking ties
by queue index `i.1`. -/
def oldestFirstRank {n : ℕ} (ts : Fin n → ℤ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun q : Fin n ↦ ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)).card

theorem oldestFirstRank_def {n : ℕ} :
    @oldestFirstRank n = fun ts i ↦
      (Finset.univ.filter fun q : Fin n ↦ ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)).card := by
  rfl

@[simp] theorem oldestFirstRank_apply {n : ℕ} (ts : Fin n → ℤ) (i : Fin n) :
    oldestFirstRank ts i =
      (Finset.univ.filter fun q : Fin n ↦ ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)).card := by
  rfl

private lemma oldestFirstRank_lt_of_lex {n : ℕ} (ts : Fin n → ℤ) {q i : Fin n}
    (hqi : ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)) :
    oldestFirstRank ts q < oldestFirstRank ts i := by
  let S : Fin n → Finset (Fin n) := fun x ↦
    Finset.univ.filter fun y : Fin n ↦ ts y < ts x ∨ (ts y = ts x ∧ y.1 < x.1)
  have hssub : S q ⊂ S i := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · have hyq := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hyq with hy1 | ⟨hy1, hy2⟩
      · rcases hqi with h1 | ⟨h1, _⟩
        · exact Or.inl (hy1.trans h1)
        · exact Or.inl (h1 ▸ hy1)
      · rcases hqi with h1 | ⟨h1, h2⟩
        · exact Or.inl (hy1 ▸ h1)
        · exact Or.inr ⟨hy1.trans h1, hy2.trans h2⟩
    · have hq_mem : q ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩
      rw [← heq] at hq_mem
      rcases (Finset.mem_filter.mp hq_mem).2 with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
  exact Finset.card_lt_card hssub

private lemma oldestFirstRank_injective {n : ℕ} (ts : Fin n → ℤ) :
    Function.Injective (oldestFirstRank ts) := by
  intro q i heq
  by_contra hne
  have htri : (ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)) ∨
      (ts i < ts q ∨ (ts i = ts q ∧ i.1 < q.1)) := by
    rcases lt_trichotomy (ts q) (ts i) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy q.1 i.1 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact absurd (Fin.ext h') hne
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  rcases htri with h | h
  · exact (oldestFirstRank_lt_of_lex ts h).ne heq
  · exact (oldestFirstRank_lt_of_lex ts h).ne heq.symm

private lemma oldestFirstRank_image_eq_range {n : ℕ} {ts : Fin n → ℤ} {K : Finset (Fin n)}
    (hdom : ∀ i ∈ K, ∀ q ∉ K, ts i < ts q) :
    K.image (oldestFirstRank ts) = Finset.range K.card := by
  refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
  · rcases Finset.mem_image.mp hr with ⟨i, hiK, rfl⟩
    rw [Finset.mem_range, oldestFirstRank_apply]
    have hsub : (Finset.univ.filter fun q : Fin n ↦
        ts q < ts i ∨ (ts q = ts i ∧ q.1 < i.1)) ⊆ K.erase i := by
      intro q hq
      have hlt := (Finset.mem_filter.mp hq).2
      have hne : q ≠ i := fun h ↦ by
        subst h; rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
      have hqK : q ∈ K := by
        by_contra hq_not
        have := hdom i hiK q hq_not
        rcases hlt with h | ⟨h, _⟩ <;> omega
      exact Finset.mem_erase.mpr ⟨hne, hqK⟩
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hiK)
    have hpos : 0 < K.card := Finset.card_pos.mpr ⟨i, hiK⟩
    omega
  · rw [Finset.card_image_of_injective K (oldestFirstRank_injective ts), Finset.card_range]

/-- Deterministic single-step oldest-first routing rule: routes queue `i` to server
`min (oldestFirstRank ts i) (m - 1)`. -/
def oldestFirstStep {n m : ℕ} (hm : 0 < m) (ts : Fin n → ℤ) (i : Fin n) : Fin m :=
  ⟨min (oldestFirstRank ts i) (m - 1), by omega⟩

theorem oldestFirstStep_def {n m : ℕ} (hm : 0 < m) :
    @oldestFirstStep n m hm = fun ts i ↦ ⟨min (oldestFirstRank ts i) (m - 1), by omega⟩ := by
  rfl

@[simp] theorem oldestFirstStep_apply {n m : ℕ} (hm : 0 < m) (ts : Fin n → ℤ) (i : Fin n) :
    oldestFirstStep hm ts i = ⟨min (oldestFirstRank ts i) (m - 1), by omega⟩ := by
  rfl

private noncomputable def oldestFirstHistoryTimestamp {n m : ℕ} (hm : 0 < m) :
    (t : ℕ) → (Fin t → EnvStep n m) → Fin n → ℤ
  | 0, _, _ => 0
  | t + 1, h, i =>
      let h_prev : Fin t → EnvStep n m := fun s ↦ h s.castSucc
      let ts := oldestFirstHistoryTimestamp hm t h_prev
      let r := oldestFirstStep hm ts
      let out := h (Fin.last t)
      if stepCleared t ts r out.1 i = 1 then ts i + (out.2 i : ℤ) else ts i

/-- Deterministic centralized oldest-first scheduling policy on `EnvSampleSpace n m`. -/
noncomputable def oldestFirstPolicy {n m : ℕ} (hm : 0 < m) (t : ℕ)
    (ω : EnvSampleSpace n m) : Fin n → Fin m :=
  oldestFirstStep hm (oldestFirstHistoryTimestamp hm t (envHistory t ω))

private lemma evalTimestamp_oldestFirstPolicy {n m : ℕ} (hm : 0 < m) :
    ∀ (t : ℕ) (ω : EnvSampleSpace n m),
      evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap t ω =
        oldestFirstHistoryTimestamp hm t (envHistory t ω)
  | 0, _ => by ext i; rw [evalTimestamp_zero]; rfl
  | t + 1, ω => by
    ext i
    rw [evalTimestamp_succ, evalTimestamp_oldestFirstPolicy hm t ω]
    have hprev : (fun s : Fin t ↦ envHistory (t + 1) ω s.castSucc) = envHistory t ω :=
      funext fun s ↦ by simp only [envHistory_apply, Fin.val_castSucc]
    have hr : oldestFirstPolicy hm t ω =
        oldestFirstStep hm (oldestFirstHistoryTimestamp hm t (envHistory t ω)) := rfl
    have hlast1 : (envHistory (t + 1) ω (Fin.last t)).1 = envCoin t ω := by
      simp only [envHistory_apply, Fin.val_last, envCoin_apply]
    have hlast2 : (envHistory (t + 1) ω (Fin.last t)).2 = envGap t ω := by
      simp only [envHistory_apply, Fin.val_last, envGap_apply]
    dsimp only [oldestFirstHistoryTimestamp]
    rw [hprev, hr, hlast1, hlast2]

theorem oldestFirstPolicy_eq_oldestFirstStep {n m : ℕ} (hm : 0 < m) (t : ℕ)
    (ω : EnvSampleSpace n m) :
    oldestFirstPolicy hm t ω =
      oldestFirstStep hm (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap t ω) := by
  rw [evalTimestamp_oldestFirstPolicy hm t ω]; rfl

/-- `oldestFirstPolicy hm` is an adapted policy on `(EnvSampleSpace n m, envFiltration n m)`. -/
theorem isAdaptedEnvPolicy_oldestFirstPolicy {n m : ℕ} (hm : 0 < m) :
    IsAdaptedEnvPolicy (oldestFirstPolicy (n := n) hm) := by
  rw [isAdaptedEnvPolicy_iff]; intro t
  rw [envFiltration_apply, show (oldestFirstPolicy (n := n) hm t) =
    (fun h : Fin t → EnvStep n m ↦ oldestFirstStep hm (oldestFirstHistoryTimestamp hm t h)) ∘
      envHistory t from rfl]
  exact Measurable.of_discrete.comp (comap_measurable _)

private lemma sum_coin_le_sum_stepCleared_oldestFirstStep {n m : ℕ} (hm : 0 < m)
    {t : ℕ} {ts : Fin n → ℤ} (coin : Fin m → Bool) {K : Finset (Fin n)}
    (hact : ∀ i ∈ K, ts i ≤ (t : ℤ))
    (hdom : ∀ i ∈ K, ∀ q ∉ K, ts q ≤ (t : ℤ) → ts i < ts q) :
    ∑ j : Fin m with j.1 < K.card, (if coin j = true then (1 : ℝ) else 0) ≤
      ∑ i ∈ K, stepCleared t ts (oldestFirstStep hm ts) coin i := by
  have hdom_all : ∀ i ∈ K, ∀ q ∉ K, ts i < ts q := fun i hiK q hqK ↦ by
    by_cases hq_act : ts q ≤ (t : ℤ)
    · exact hdom i hiK q hqK hq_act
    · have := hact i hiK; omega
  have himg := oldestFirstRank_image_eq_range hdom_all
  have hhit : ∀ j : Fin m, j.1 < K.card → ∃ i ∈ K, oldestFirstStep hm ts i = j := by
    intro j hj
    have hj_mem : j.1 ∈ K.image (oldestFirstRank ts) := himg ▸ Finset.mem_range.mpr hj
    rcases Finset.mem_image.mp hj_mem with ⟨i, hiK, hi_rk⟩
    refine ⟨i, hiK, Fin.ext ?_⟩
    simp only [oldestFirstStep_apply, hi_rk]
    omega
  have hsum_le : ∑ j : Fin m with j.1 < K.card, (if coin j = true then (1 : ℝ) else 0) ≤
      ∑ j : Fin m, (if coin j = true ∧ (∀ u ∈ (∅ : Finset (Fin n)), oldestFirstStep hm ts u ≠ j) ∧
        (∃ i ∈ K, oldestFirstStep hm ts i = j) then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.1 < K.card
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]
      by_cases hc : coin j = true
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hc, by simp, hhit j hj⟩ hn]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc]; split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hj]; split_ifs <;> norm_num
  exact hsum_le.trans (sum_server_indicator_le_sum_stepCleared
    (oldestFirstStep hm ts) coin (U := ∅) (I := K) hact (by simpa using hdom))

/-- **Sufficiency of central feasibility via oldest-first scheduling (Theorem 2.1):**
under `IsValidSystemParams μ lam` and `IsCentrallyFeasible μ lam`, `oldestFirstPolicy hm` is
strongly stable under `envMeasure μ lam`. -/
theorem isStronglyStableProcess_oldestFirstPolicy {n m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hvalid : IsValidSystemParams μ lam) (hfeas : IsCentrallyFeasible μ lam) :
    IsStronglyStableProcess (envMeasure μ lam)
      (evalAge 0 (oldestFirstPolicy hm) envCoin envGap) := by
  by_cases hn : n = 0
  · subst hn; rw [isStronglyStableProcess_iff]; intro _ _ i; exact Fin.elim0 i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hsys := isAdaptedQueuingSystem_env μ lam (isAdaptedEnvPolicy_oldestFirstPolicy (n := n) hm)
    have hlam : ∀ i : Fin n, 0 < lam i ∧ lam i ≤ 1 :=
      fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos)
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn_pos⟩⟩
    let f₀ : ℝ := (Finset.Icc 1 n).inf' hIcc_ne
      (fun k ↦ serverPrefixSum μ k / arrivalPrefixSum lam k)
    have hf₀_gt1 : 1 < f₀ := (Finset.lt_inf'_iff hIcc_ne).mpr fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      have harr_pos : 0 < arrivalPrefixSum lam k := by
        rw [arrivalPrefixSum_apply]
        exact Finset.sum_pos (fun i _ ↦ hvalid.lam_pos i)
          ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      exact (one_lt_div harr_pos).mpr ((isCentrallyFeasible_iff.mp hfeas) k hk1 hkn)
    have hf₀_pos : 0 < f₀ := zero_lt_one.trans hf₀_gt1
    let ε : ℝ := min (1 / 2) ((f₀ - 1) / (2 * f₀))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h_gt : 1 < (1 - ε) * f₀ := by
      have hle : ε ≤ (f₀ - 1) / (2 * f₀) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ f₀)
      have heq : (f₀ - 1) / (2 * f₀) * f₀ = (f₀ - 1) / 2 := by field_simp [hf₀_pos.ne']
      linarith
    let lam_min : ℝ := Finset.univ.inf' huniv lam
    have hlam_min_pos : 0 < lam_min := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hvalid.lam_pos i
    have h_gap_tail : ∀ δ_rel > 0, ∃ C_g > 0, ∃ c_g > 0,
        ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set (EnvSampleSpace n m)),
          MeasurableSet[envFiltration n m t₁] E₁ →
            (envMeasure μ lam).real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
              stepCleared (t₁ + k)
                  (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                  (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i *
                ((envGap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
              C_g * Real.exp (-c_g * (L₁ : ℝ) ^ (1 : ℝ)) * (envMeasure μ lam).real E₁ :=
      fun δ_rel hδ ↦ adapted_gap_lower_tail hsys hlam (Fin.pos_iff_nonempty.mp hn_pos) hδ
    have h_clr_tail : ∀ δ_rel ∈ Set.Ioo (0 : ℝ) 1, ∃ C_c > 0, ∃ c_c > 0,
        ∀ (t₁ L₁ : ℕ) (K : Finset (Fin n)), K.Nonempty → K ⊆ Finset.univ \ ∅ →
          ∀ (E₁ : Set (EnvSampleSpace n m)), MeasurableSet[envFiltration n m t₁] E₁ →
            (envMeasure μ lam).real (E₁ ∩ {ω |
              (∀ k < L₁, ∀ i ∈ K,
                evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i ≤
                  ((t₁ + k : ℕ) : ℤ) ∧
                ∀ q ∉ ∅ ∪ K,
                  evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q ≤
                    ((t₁ + k : ℕ) : ℤ) →
                  evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i <
                    evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q) ∧
              ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
                stepCleared (t₁ + k)
                  (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                  (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i <
                (1 - δ_rel) * (L₁ : ℝ) * f₀ * arrivalSum lam K}) ≤
              C_c * Real.exp (-c_c * (L₁ : ℝ) ^ (1 : ℝ)) * (envMeasure μ lam).real E₁ := by
      intro δ_rel hδ_rel
      let c_c : ℝ := 2 * δ_rel ^ 2 * f₀ ^ 2 * lam_min ^ 2 / (m : ℝ) ^ 2
      have hc_c_pos : 0 < c_c := by
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hδp : 0 < δ_rel := hδ_rel.1
        positivity
      refine ⟨1, zero_lt_one, c_c, hc_c_pos, fun t₁ L₁ K hK _ E₁ hE₁ ↦ ?_⟩
      rw [Real.rpow_one, one_mul]
      by_cases hL₁ : L₁ = 0
      · subst hL₁
        simp only [Nat.cast_zero]
        have hempty : E₁ ∩ {ω : EnvSampleSpace n m |
            (∀ k < 0, ∀ i ∈ K,
              evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i ≤
                ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ ∅ ∪ K,
                evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q ≤
                  ((t₁ + k : ℕ) : ℤ) →
                evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i <
                  evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range 0, ∑ i ∈ K,
              stepCleared (t₁ + k)
                (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i <
              (1 - δ_rel) * (0 : ℝ) * f₀ * arrivalSum lam K} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω ⟨_, _, hlt⟩ ↦ by simp at hlt
        rw [hempty, measureReal_empty]
        positivity
      · have hL₁_pos : 1 ≤ L₁ := Nat.pos_of_ne_zero hL₁
        have hK_mem : K.card ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hK.card_pos, K.card_le_univ.trans_eq (Fintype.card_fin n)⟩
        have hcap : f₀ * arrivalPrefixSum lam K.card ≤ serverPrefixSum μ K.card := by
          have harr_pos : 0 < arrivalPrefixSum lam K.card := by
            rw [arrivalPrefixSum_apply]
            exact Finset.sum_pos (fun i _ ↦ hvalid.lam_pos i)
              ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK.card_pos⟩⟩
          exact (le_div_iff₀ harr_pos).mp (Finset.inf'_le _ hK_mem)
        have hsub : {ω : EnvSampleSpace n m |
            (∀ k < L₁, ∀ i ∈ K,
              evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i ≤
                ((t₁ + k : ℕ) : ℤ) ∧
              ∀ q ∉ ∅ ∪ K,
                evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q ≤
                  ((t₁ + k : ℕ) : ℤ) →
                evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω i <
                  evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω q) ∧
            ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
              stepCleared (t₁ + k)
                (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i <
              (1 - δ_rel) * (L₁ : ℝ) * f₀ * arrivalSum lam K} ⊆
            {ω : EnvSampleSpace n m |
              ∑ k ∈ Finset.range L₁, ∑ j : Fin m with j.1 < K.card,
                (if envCoin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
                (1 - δ_rel) * (L₁ : ℝ) * (f₀ * arrivalSum lam K)} := by
          intro ω ⟨hprio, hlt⟩
          have hsum_le : ∑ k ∈ Finset.range L₁, ∑ j : Fin m with j.1 < K.card,
              (if envCoin (t₁ + k) ω j = true then (1 : ℝ) else 0) ≤
              ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
                stepCleared (t₁ + k)
                  (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                  (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkL : k < L₁ := Finset.mem_range.mp hk
            rw [oldestFirstPolicy_eq_oldestFirstStep hm (t₁ + k) ω]
            exact sum_coin_le_sum_stepCleared_oldestFirstStep hm (envCoin (t₁ + k) ω)
              (fun i hi ↦ (hprio k hkL i hi).1)
              (fun i hi q hq ↦ (hprio k hkL i hi).2 q (by simpa using hq))
          have hlt' : ∑ k ∈ Finset.range L₁, ∑ i ∈ K,
                stepCleared (t₁ + k)
                  (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap (t₁ + k) ω)
                  (oldestFirstPolicy hm (t₁ + k) ω) (envCoin (t₁ + k) ω) i <
              (1 - δ_rel) * (L₁ : ℝ) * (f₀ * arrivalSum lam K) := by
            rw [← mul_assoc]; exact hlt
          exact (hsum_le.trans hlt'.le)
        have htail := coinPrefix_block_tail hvalid hsys hm K hf₀_pos hδ_rel.1 hcap t₁ L₁
          hL₁_pos hE₁
        have hlam_le_arr : lam_min ≤ arrivalSum lam K := by
          rcases hK with ⟨i₀, hi₀⟩
          rw [arrivalSum_apply]
          exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
            (Finset.single_le_sum (fun i _ ↦ (hvalid.lam_pos i).le) hi₀)
        have hpow_le : lam_min ^ 2 ≤ (arrivalSum lam K) ^ 2 :=
          pow_le_pow_left₀ hlam_min_pos.le hlam_le_arr 2
        have hexp_le : Real.exp (-(2 * δ_rel ^ 2 * f₀ ^ 2 * (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2) *
              (L₁ : ℝ)) ≤ Real.exp (-c_c * (L₁ : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnum_le : 2 * δ_rel ^ 2 * f₀ ^ 2 * lam_min ^ 2 ≤
              2 * δ_rel ^ 2 * f₀ ^ 2 * (arrivalSum lam K) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have hdiv_le : c_c ≤ 2 * δ_rel ^ 2 * f₀ ^ 2 * (arrivalSum lam K) ^ 2 / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (neg_le_neg hdiv_le) (Nat.cast_nonneg L₁)
        exact (measureReal_mono (Set.inter_subset_inter_right E₁ hsub)
          (measure_ne_top (envMeasure μ lam) _)).trans (htail.trans
            (mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg))
    have hhts : ∀ t i, Measurable[envFiltration n m t]
        (fun ω ↦ evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap t ω i) :=
      fun t i ↦ measurable_evalTimestamp_coord_adapted hsys t i
    have hclr_m : ∀ t i, Measurable[envFiltration n m (t + 1)] (fun ω ↦
        stepCleared t (evalTimestamp 0 (oldestFirstPolicy hm) envCoin envGap t ω)
          (oldestFirstPolicy hm t ω) (envCoin t ω) i) :=
      fun t i ↦ measurable_stepCleared_coord_adapted hsys t i
    have hgap_m : ∀ t i, Measurable[envFiltration n m (t + 1)] (fun ω ↦ envGap (m := m) t ω i) :=
      fun t i ↦ @measurable_pi_eval_coord (EnvSampleSpace n m) (Fin n) ℕ
        (envFiltration n m (t + 1)) _ (envGap (m := m) t) (hsys.gap_meas t) i
    have h_win := evalAge_window_decrease_of_block_tail (envMeasure μ lam) (envFiltration n m)
      0 (oldestFirstPolicy hm) envCoin envGap lam (fun i ↦ hvalid.lam_pos i)
      (by simpa using huniv) hf₀_pos.le ⟨zero_lt_one, le_rfl⟩ hhts hclr_m hgap_m
      h_gap_tail h_clr_tail hn_pos hε_pos
    have h_win' : ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
        let w := a * (Nat.ceil (6 / ε)) ^ (n - 1)
        ∀ (E₀ : Set (EnvSampleSpace n m)), MeasurableSet[envFiltration n m t] E₀ →
          (∀ ω ∈ E₀, (w : ℝ) * f₀ ≤
            Finset.univ.sup' huniv (fun q ↦
              evalAge 0 (oldestFirstPolicy hm) envCoin envGap t ω q)) →
          (envMeasure μ lam).real (E₀ ∩ {ω | (1 - (1 - ε) * f₀) * (w : ℝ) <
            Finset.univ.sup' huniv (fun q ↦
              evalAge 0 (oldestFirstPolicy hm) envCoin envGap (t + w) ω q) -
              Finset.univ.sup' huniv (fun q ↦
                evalAge 0 (oldestFirstPolicy hm) envCoin envGap t ω q)}) ≤
            C₁ * Real.exp (-C₂ * (a : ℝ) ^ (1 : ℝ)) * (envMeasure μ lam).real E₀ := by
      rcases h_win with ⟨C₁, hC₁, C₂, hC₂, hbd⟩
      refine ⟨C₁, hC₁, C₂, hC₂, fun t a E₀ hE₀ hcond ↦ ?_⟩
      simpa only [Finset.sdiff_empty] using hbd t a E₀ hE₀ fun ω hω ↦
        ⟨by simpa only [Finset.sdiff_empty] using hcond ω hω,
          ((Finset.univ \ ∅).filter _).card_le_univ.trans_eq (Fintype.card_fin n)⟩
    have hB_pos : 0 < (Nat.ceil (6 / ε)) ^ (n - 1) :=
      pow_pos (Nat.ceil_pos.mpr (by positivity)) (n - 1)
    exact isStronglyStableProcess_of_window_tail_bound hn_pos hsys hlam hB_pos hε_pos hε_lt1
      h_gt ⟨zero_lt_one, le_rfl⟩ h_win'

/-- **Full centralized feasibility theorem (Theorem 2.1):**
a valid queuing system is centrally feasible if and only if there exists an adapted centralized
scheduling policy on `EnvSampleSpace n m` that is strongly stable. -/
theorem isCentrallyFeasible_iff_exists_stronglyStable_envPolicy {n m : ℕ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) :
    IsCentrallyFeasible μ lam ↔
      ∃ route : ℕ → EnvSampleSpace n m → Fin n → Fin m,
        IsAdaptedEnvPolicy route ∧
          IsStronglyStableProcess (envMeasure μ lam) (evalAge 0 route envCoin envGap) := by
  constructor
  · intro hfeas
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ _ ↦ Fin.elim0, ?_, ?_⟩
      · rw [isAdaptedEnvPolicy_iff]; intro t; exact measurable_const
      · rw [isStronglyStableProcess_iff]; intro _ _ i; exact Fin.elim0 i
    · have hm : 0 < m := pos_of_isCentrallyFeasible (Nat.pos_of_ne_zero hn) hvalid hfeas
      exact ⟨oldestFirstPolicy hm, isAdaptedEnvPolicy_oldestFirstPolicy hm,
        isStronglyStableProcess_oldestFirstPolicy hm hvalid hfeas⟩
  · rintro ⟨route, hroute, hss⟩
    exact isCentrallyFeasible_of_isStronglyStableProcess hvalid
      (isAdaptedQueuingSystem_env μ lam hroute) hss

/-! ### Part 2 moved to `Papers.arxiv_2011_10205.NoRegretLearning` -/

end Papers.arxiv_2011_10205
