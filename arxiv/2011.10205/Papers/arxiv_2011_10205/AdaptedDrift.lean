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

public import Papers.arxiv_2011_10205.AdaptedQueuing

import Mathlib.Analysis.Complex.ExponentialBounds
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
# Adapted Gap Tails and Pemantle–Rosenthal Strong Stability

This module establishes the adapted-process gap lower-tail and Pemantle–Rosenthal strong-stability
bridges built on `AdaptedQueuing` under standard Lean axioms:
1. `adapted_gap_lower_tail`: uniform predictable lower-tail bound for cleared arrival gaps in any
   `IsAdaptedQueuingSystem`.
2. `isStronglyStableProcess_subset_of_window_tail_bound` and
   `isStronglyStableProcess_of_window_tail_bound`: Pemantle–Rosenthal uniform `L^r` strong stability
   extracted from stretched-exponential window age-decrease bounds (`γ ∈ (0, 1]`).

## Main declarations

* `Papers.arxiv_2011_10205.adapted_gap_lower_tail`
* `Papers.arxiv_2011_10205.isStronglyStableProcess_subset_of_window_tail_bound`
* `Papers.arxiv_2011_10205.isStronglyStableProcess_of_window_tail_bound`

## Source correspondence

* Queue stability via Pemantle–Rosenthal drift (`arXiv:2011.10205v1`,
  Theorem 2.1, Theorem 2.2, Theorem 4.4):
  `adapted_gap_lower_tail`, `isStronglyStableProcess_subset_of_window_tail_bound`,
  `isStronglyStableProcess_of_window_tail_bound`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private measurability, independence, and projection helpers -/

private lemma projIcc_ne_zero_of_pos_ad {x : ℝ} (hx : 0 < x) :
    Set.projIcc 0 1 zero_le_one x ≠ 0 := by
  intro h; have hval : (Set.projIcc 0 1 zero_le_one x : ℝ) = 0 := congrArg Subtype.val h
  rw [Set.coe_projIcc] at hval
  linarith [lt_max_of_lt_right (b := (0 : ℝ)) (lt_min zero_lt_one hx)]

private lemma coe_projIcc_eq_self_ad {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

private lemma measurable_of_comap_le' {Ω α : Type*} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} (hle : MeasurableSpace.comap f inferInstance ≤ m') :
    Measurable f :=
  fun _ hs ↦ hle _ ⟨_, hs, rfl⟩

private lemma measurable_indicator_of_meas {Ω : Type*} [m' : MeasurableSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) {h : Ω → ℝ} (hh : Measurable h) :
    Measurable (s.indicator h) :=
  hh.indicator hs

private lemma measurable_indicator_one_of_meas {Ω : Type*} [m' : MeasurableSpace Ω]
    {s : Set Ω} (hs : MeasurableSet s) :
    Measurable (s.indicator (fun _ ↦ (1 : ℝ))) :=
  measurable_const.indicator hs

private lemma measurable_stepCleared_of_meas' {n m : ℕ} {Ω : Type*} [m' : MeasurableSpace Ω]
    {t : ℕ} {ts : Ω → Fin n → ℤ} {r : Ω → Fin n → Fin m} {c : Ω → Fin m → Bool}
    (hts : Measurable ts) (hr : Measurable r) (hc : Measurable c) (i : Fin n) :
    Measurable (fun ω ↦ stepCleared t (ts ω) (r ω) (c ω) i) := by
  let Φ : (Fin n → ℤ) × (Fin n → Fin m) × (Fin m → Bool) → ℝ :=
    fun u ↦ stepCleared t u.1 u.2.1 u.2.2 i
  exact (Measurable.of_discrete (f := Φ)).comp (hts.prodMk (hr.prodMk hc))

private lemma measurable_pi_pair_of_meas' {Ω α β : Type*} {k₁ k₂ : ℕ} [m' : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {f : Fin k₁ → Ω → α} {g : Fin k₂ → Ω → β}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun ω ↦ (fun j ↦ f j ω, fun j ↦ g j ω)) :=
  (measurable_pi_iff.mpr hf).prodMk (measurable_pi_iff.mpr hg)

private lemma measurable_sup'_of_meas' {ι Ω : Type*} [m' : MeasurableSpace Ω]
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

private lemma indepFun_indicator_one_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (hind : Indep m₁ m₂ P)
    {s : Set Ω} (hs : MeasurableSet[m₁] s) {g : Ω → ℝ} (hg : Measurable[m₂] g) :
    s.indicator (fun _ ↦ (1 : ℝ)) ⟂ᵢ[P] g := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun R T hR hT ↦ ?_
  have h1 : MeasurableSet[m₁] (s.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' R) :=
    (@measurable_indicator_one_of_meas Ω m₁ s hs) hR
  exact (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hind _ _ h1 (hg hT)

private lemma ad_measurable_mono {Ω α : Type*} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : Measurable[m₁] f) (hle : m₁ ≤ m₂) : Measurable[m₂] f :=
  hf.mono hle le_rfl

private lemma ad_condExp_const_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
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

/-! ### Adapted gap lower tail and Pemantle–Rosenthal strong stability -/

/-- Uniform predictable exponential lower-tail bound for cleared arrival gaps in any
`IsAdaptedQueuingSystem` (`0 < lam i ≤ 1`). -/
theorem adapted_gap_lower_tail {n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1) (hne : Nonempty (Fin n))
    {δ_rel : ℝ} (hδ_rel : 0 < δ_rel) :
    ∃ C_g > 0, ∃ c_g > 0,
      ∀ (t₁ L₁ : ℕ) (i : Fin n) (E₁ : Set Ω), MeasurableSet[ℱ t₁] E₁ →
        P.real (E₁ ∩ {ω | ∑ k ∈ Finset.range L₁,
          stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
            (route (t₁ + k) ω) (coin (t₁ + k) ω) i *
            ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}) ≤
          C_g * Real.exp (-c_g * (L₁ : ℝ) ^ (1 : ℝ)) * P.real E₁ := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hne
  let c_g : ℝ := Finset.univ.inf' huniv_ne (fun i ↦ δ_rel ^ 2 * (lam i) ^ 2 / 2)
  have hc_g_pos : 0 < c_g := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ by
    have := (hlam i).1; positivity
  refine ⟨1, zero_lt_one, c_g, hc_g_pos, fun t₁ L₁ i E₁ hE₁ ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  by_cases hL₁ : L₁ = 0
  · subst hL₁; simp
  · have hE₁_mΩ : MeasurableSet E₁ := ℱ.le t₁ E₁ hE₁
    let bad : Set Ω := {ω | ∑ k ∈ Finset.range L₁,
      stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
        (route (t₁ + k) ω) (coin (t₁ + k) ω) i *
        ((gap (t₁ + k) ω i : ℝ) - (lam i)⁻¹) < -(δ_rel * (L₁ : ℝ))}
    by_cases hE₁_ne : P E₁ = 0
    · simp only [measureReal_def, hE₁_ne, ENNReal.toReal_zero, mul_zero,
        measure_mono_null Set.inter_subset_left hE₁_ne, le_rfl]
    · let Q := ProbabilityTheory.cond P E₁
      have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hE₁_ne
      have hL₁_pos : 0 < (L₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL₁)
      let W : ℕ → Ω → ℝ := fun k ω ↦
        stepCleared (t₁ + k) (evalTimestamp 0 route coin gap (t₁ + k) ω)
          (route (t₁ + k) ω) (coin (t₁ + k) ω) i
      let G : ℕ → Ω → ℕ := fun k ω ↦ gap (t₁ + k) ω i
      have hW_meas : ∀ k < L₁, AEMeasurable (W k) Q := fun k _ ↦
        ((measurable_stepCleared_coord_adapted hsys (t₁ + k) i).mono (ℱ.le _) le_rfl).aemeasurable
      have hW_mem : ∀ k < L₁, ∀ ω, W k ω ∈ Set.Icc (0 : ℝ) 1 := fun k _ ω ↦
        stepCleared_mem_Icc _ _ _ _ _
      have hG_law : ∀ k < L₁,
          HasLaw (G k) (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam i))) Q := by
        intro k _
        have hind_k := indep_gap_coord_of_isAdapted hsys (t₁ + k) i
        have hle_mk : ℱ (t₁ + k) ≤ (ℱ (t₁ + k) ⊔
            MeasurableSpace.comap (route (t₁ + k)) inferInstance) ⊔
            MeasurableSpace.comap (coin (t₁ + k)) inferInstance :=
          le_trans le_sup_left le_sup_left
        have hE₁_m : MeasurableSet[(ℱ (t₁ + k) ⊔
            MeasurableSpace.comap (route (t₁ + k)) inferInstance) ⊔
            MeasurableSpace.comap (coin (t₁ + k)) inferInstance] E₁ :=
          hle_mk E₁ (ℱ.mono (Nat.le_add_right t₁ k) E₁ hE₁)
        have hm_G : Measurable (G k) :=
          ((measurable_pi_apply i).comp (hsys.gap_meas (t₁ + k))).mono (ℱ.le _) le_rfl
        refine ⟨hm_G.aemeasurable, ?_⟩
        ext S hS
        rw [Measure.map_apply hm_G hS, ProbabilityTheory.cond_apply hE₁_mΩ]
        have hS_m : MeasurableSet[MeasurableSpace.comap (G k) inferInstance] (G k ⁻¹' S) :=
          ⟨S, hS, rfl⟩
        rw [(ProbabilityTheory.Indep_iff _ _ P).mp hind_k E₁ (G k ⁻¹' S) hE₁_m hS_m, ← mul_assoc,
          ENNReal.inv_mul_cancel hE₁_ne (measure_ne_top P _), one_mul,
          ← Measure.map_apply hm_G hS, (hasLaw_gap_coord_of_isAdapted hsys (t₁ + k) i).map_eq]
      have hind_WG : ∀ k < L₁,
          (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.1 ω, fun j : Fin k ↦ G j.1 ω)) ⟂ᵢ[Q] G k := by
        intro k _
        have hW_prev_b : ∀ j : Fin (k + 1), j.1 < k →
            Measurable[ℱ (t₁ + j.1 + 1)] (W j.1) := fun j _ ↦
          measurable_stepCleared_coord_adapted hsys (t₁ + j.1) i
        have hts_b : Measurable[ℱ (t₁ + k)] (evalTimestamp 0 route coin gap (t₁ + k)) :=
          measurable_evalTimestamp_adapted hsys (t₁ + k)
        have hG_prev_b : ∀ j : Fin k, Measurable[ℱ (t₁ + j.1 + 1)] (G j.1) := fun j ↦
          (measurable_pi_apply i).comp (hsys.gap_meas (t₁ + j.1))
        have hind_k := indep_gap_coord_of_isAdapted hsys (t₁ + k) i
        let m_k := (ℱ (t₁ + k) ⊔ MeasurableSpace.comap (route (t₁ + k)) inferInstance) ⊔
          MeasurableSpace.comap (coin (t₁ + k)) inferInstance
        have hm_W : ∀ j : Fin (k + 1), Measurable[m_k] (W j.1) := fun j ↦ by
          by_cases hj : j.1 < k
          · have hle : t₁ + j.1 + 1 ≤ t₁ + k := by omega
            have hle_mk : ℱ (t₁ + j.1 + 1) ≤ m_k :=
              le_trans (ℱ.mono hle) (le_trans le_sup_left le_sup_left)
            exact ad_measurable_mono (hW_prev_b j hj) hle_mk
          · have hjeq : j.1 = k := by omega
            rw [hjeq]
            have hle_mk : ℱ (t₁ + k) ≤ m_k := le_trans le_sup_left le_sup_left
            have hts : Measurable[m_k] (evalTimestamp 0 route coin gap (t₁ + k)) :=
              ad_measurable_mono hts_b hle_mk
            have hr : Measurable[m_k] (route (t₁ + k)) :=
              @measurable_of_comap_le' Ω (Fin n → Fin m) m_k _ (route (t₁ + k))
                (le_trans le_sup_right le_sup_left)
            have hc : Measurable[m_k] (coin (t₁ + k)) :=
              @measurable_of_comap_le' Ω (Fin m → Bool) m_k _ (coin (t₁ + k)) le_sup_right
            exact @measurable_stepCleared_of_meas' n m Ω m_k (t₁ + k)
              (evalTimestamp 0 route coin gap (t₁ + k)) (route (t₁ + k)) (coin (t₁ + k))
              hts hr hc i
        have hm_G_prev : ∀ j : Fin k, Measurable[m_k] (G j.1) := fun j ↦ by
          have hle : t₁ + j.1 + 1 ≤ t₁ + k := by omega
          have hle_mk : ℱ (t₁ + j.1 + 1) ≤ m_k :=
            le_trans (ℱ.mono hle) (le_trans le_sup_left le_sup_left)
          exact ad_measurable_mono (hG_prev_b j) hle_mk
        have hm_pair : Measurable[m_k]
            (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.1 ω, fun j : Fin k ↦ G j.1 ω)) :=
          @measurable_pi_pair_of_meas' Ω ℝ ℕ (k + 1) k m_k _ _
            (fun j ↦ W j.1) (fun j ↦ G j.1) hm_W hm_G_prev
        have hle_mk : ℱ (t₁ + k) ≤ m_k := le_trans le_sup_left le_sup_left
        have hE₁_mk : MeasurableSet[m_k] E₁ := hle_mk E₁ (ℱ.mono (Nat.le_add_right t₁ k) E₁ hE₁)
        refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun R S hR hS ↦ ?_
        have hR_mk : MeasurableSet[m_k] (_ ⁻¹' R) := hm_pair hR
        have hS_mG : MeasurableSet[MeasurableSpace.comap (G k) inferInstance] (G k ⁻¹' S) :=
          ⟨S, hS, rfl⟩
        have h1 := (ProbabilityTheory.Indep_iff _ _ P).mp hind_k (E₁ ∩ (_ ⁻¹' R)) (G k ⁻¹' S)
          (@MeasurableSet.inter Ω m_k E₁ (_ ⁻¹' R) hE₁_mk hR_mk) hS_mG
        have h2 := (ProbabilityTheory.Indep_iff _ _ P).mp hind_k E₁ (G k ⁻¹' S) hE₁_mk hS_mG
        rw [ProbabilityTheory.cond_apply hE₁_mΩ, ProbabilityTheory.cond_apply hE₁_mΩ,
          ProbabilityTheory.cond_apply hE₁_mΩ, ← Set.inter_assoc, h1, h2]
        have hmul_inv : (P E₁)⁻¹ * (P E₁ * P (G k ⁻¹' S)) = P (G k ⁻¹' S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hE₁_ne (measure_ne_top P _), one_mul]
        rw [hmul_inv, mul_assoc, mul_comm (P E₁)⁻¹]
      have hcond := measureReal_sum_mul_shiftedGeometric_sub_le_neg_le
        (projIcc_ne_zero_of_pos_ad (hlam i).1) hW_meas hW_mem hG_law hind_WG
        (δ := δ_rel * (L₁ : ℝ)) (mul_pos hδ_rel hL₁_pos)
      rw [coe_projIcc_eq_self_ad (hlam i).1.le (hlam i).2] at hcond
      have hsub : bad ⊆ {ω | ∑ k ∈ Finset.range L₁, W k ω * ((G k ω : ℝ) - (lam i)⁻¹) ≤
          -(δ_rel * (L₁ : ℝ))} := fun _ (h : _ < _) ↦ le_of_lt h
      have hexp_eq : -(δ_rel * (L₁ : ℝ)) ^ 2 / (2 * ((L₁ : ℝ) / (lam i) ^ 2)) =
          -(δ_rel ^ 2 * (lam i) ^ 2 / 2) * (L₁ : ℝ) := by
        have hli : lam i ≠ 0 := (hlam i).1.ne'; field_simp [hL₁_pos.ne', hli]
      have hc_le : c_g ≤ δ_rel ^ 2 * (lam i) ^ 2 / 2 := Finset.inf'_le _ (Finset.mem_univ i)
      have hbad_le : Q.real bad ≤ Real.exp (-c_g * (L₁ : ℝ)) :=
        ((measureReal_mono hsub (measure_ne_top Q _)).trans hcond).trans (by
          rw [hexp_eq]; exact Real.exp_le_exp.mpr (by nlinarith))
      change P.real (E₁ ∩ bad) ≤ _
      rw [measureReal_inter_eq_cond_mul P hE₁_mΩ]
      exact mul_le_mul_of_nonneg_right hbad_le measureReal_nonneg

/-- Strong stability on `Finset.univ \ U` from any stretched-exponential (`γ ∈ (0, 1]`) window
upper bound with `(1 - ε) * f_val > 1` (`0 < ε < 1`) and positive window scale multiplier
`B_step`. -/
theorem isStronglyStableProcess_subset_of_window_tail_bound {n m : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {U : Finset (Fin n)} (hU_compl : (Finset.univ \ U).Nonempty)
    {B_step : ℕ} (hB_pos : 0 < B_step)
    {f_val ε γ : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) (h_gt : 1 < (1 - ε) * f_val)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (h_win : ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
      let w := a * B_step
      ∀ (E₀ : Set Ω), MeasurableSet[ℱ t] E₀ →
        (∀ ω ∈ E₀, (w : ℝ) * f_val ≤
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge 0 route coin gap t ω q)) →
        P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
          (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge 0 route coin gap (t + w) ω q) -
            (Finset.univ \ U).sup' hU_compl (fun q ↦ evalAge 0 route coin gap t ω q)}) ≤
          C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) * P.real E₀) :
    ∀ (r : ℝ), 0 ≤ r → ∀ i₀ ∈ Finset.univ \ U,
      ∃ C : ℝ, ∀ t : ℕ,
        Integrable (fun ω ↦ (evalAge 0 route coin gap t ω i₀) ^ r) P ∧
          ∫ ω, (evalAge 0 route coin gap t ω i₀) ^ r ∂P ≤ C := by
  have hf_val_pos : 0 < f_val := by nlinarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := h_win
  let α₀ : ℝ := ((1 - ε) * f_val - 1) / 2
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith
  let thresh : ℝ := α₀ / (1 + 2 * α₀)
  have hthresh_pos : 0 < thresh := by positivity
  let R : ℝ := max 1 ((Real.log (C₁ / thresh) + 1) / C₂)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let a : ℕ := Nat.ceil (R ^ (1 / γ)) + 1
  have ha_pos : 0 < a := Nat.succ_pos _
  have ha_rpow : R ≤ (a : ℝ) ^ γ := by
    have h1 : R ^ (1 / γ) ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hγ.1.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hγ.1.ne', Real.rpow_one] at h2
  have hc_tail_le : C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) ≤ thresh := by
    have hlog : Real.log (C₁ / thresh) < C₂ * (a : ℝ) ^ γ := by
      have := (le_max_right 1 ((Real.log (C₁ / thresh) + 1) / C₂)).trans ha_rpow
      have hmul := (div_le_iff₀ hC₂).mp this
      linarith
    have hexp : Real.exp (-C₂ * (a : ℝ) ^ γ) ≤ thresh / C₁ := by
      rw [← Real.exp_log (div_pos hthresh_pos hC₁), Real.exp_le_exp,
        Real.log_div hthresh_pos.ne' hC₁.ne', Real.log_div hC₁.ne' hthresh_pos.ne'] at *
      linarith
    calc C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) ≤ C₁ * (thresh / C₁) :=
          mul_le_mul_of_nonneg_left hexp hC₁.le
      _ = thresh := mul_div_cancel₀ _ hC₁.ne'
  let w : ℕ := a * B_step
  have hw_pos : 0 < w := mul_pos ha_pos hB_pos
  have hw_rpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
  let S_rem : Finset (Fin n) := Finset.univ \ U
  let X : ℕ → Ω → ℝ := fun ℓ ω ↦ S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q)
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun ℓ ↦ ℱ (ℓ * w), fun _ _ h ↦ ℱ.mono (Nat.mul_le_mul_right w h), fun ℓ ↦ ℱ.le (ℓ * w)⟩
  have hX_adapt : StronglyAdapted 𝒢 X := fun ℓ ↦ by
    have hm : Measurable[ℱ (ℓ * w)] (X ℓ) :=
      @measurable_sup'_of_meas' (Fin n) Ω (ℱ (ℓ * w)) S_rem hU_compl _ fun q _ ↦
        measurable_evalAge_coord_adapted hsys (ℓ * w) q
    exact hm.stronglyMeasurable
  have hX_nn : ∀ ℓ ω, 0 ≤ X ℓ ω := fun ℓ ω ↦ by
    rcases hU_compl with ⟨q, hq⟩
    exact (evalAge_nonneg 0 route coin gap (ℓ * w) ω q).trans (Finset.le_sup' _ hq)
  have hX0 : X 0 =ᵐ[P] 0 := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [X, Pi.zero_apply]
    have h0_le : 0 ≤ S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (0 * w) ω q) :=
      hX_nn 0 ω
    rw [Nat.zero_mul] at h0_le ⊢
    exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun q _ ↦ by simp) h0_le
  have hdiff_le : ∀ ℓ ω, X (ℓ + 1) ω - X ℓ ω ≤ (w : ℝ) := fun ℓ ω ↦ by
    dsimp only [X]; rw [Nat.add_mul, Nat.one_mul]
    have hsup : S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (ℓ * w + w) ω q) ≤
        S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q) + (w : ℝ) := by
      rw [Finset.sup'_le_iff]; intro q hq
      linarith [evalAge_add_le 0 route coin gap (ℓ * w) w ω q,
        Finset.le_sup' (fun q' ↦ evalAge 0 route coin gap (ℓ * w) ω q') hq]
    linarith
  have habs_diff_le : ∀ ℓ ω, |X (ℓ + 1) ω - X ℓ ω| ≤
      ((n * w : ℕ) : ℝ) + ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) := by
    intro ℓ ω
    obtain ⟨q₁, hq₁, hq₁_eq⟩ := Finset.exists_mem_eq_sup' hU_compl
      (fun q ↦ evalAge 0 route coin gap ((ℓ + 1) * w) ω q)
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hU_compl
      (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q)
    have hup : X (ℓ + 1) ω - X ℓ ω ≤
        evalAge 0 route coin gap ((ℓ + 1) * w) ω q₁ - evalAge 0 route coin gap (ℓ * w) ω q₁ := by
      dsimp only [X]; rw [hq₁_eq]
      linarith [Finset.le_sup' (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q) hq₁]
    have hlo : evalAge 0 route coin gap ((ℓ + 1) * w) ω q₀ -
        evalAge 0 route coin gap (ℓ * w) ω q₀ ≤ X (ℓ + 1) ω - X ℓ ω := by
      dsimp only [X]; rw [hq₀_eq]
      linarith [Finset.le_sup' (fun q ↦ evalAge 0 route coin gap ((ℓ + 1) * w) ω q) hq₀]
    have hbound_q : ∀ q : Fin n,
        |evalAge 0 route coin gap ((ℓ + 1) * w) ω q - evalAge 0 route coin gap (ℓ * w) ω q| ≤
          (w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ) := fun q ↦ by
      rw [Nat.add_mul, Nat.one_mul]
      have htel : ∀ M : ℕ, evalAge 0 route coin gap (ℓ * w + M) ω q -
          evalAge 0 route coin gap (ℓ * w) ω q =
          ∑ k ∈ Finset.range M, (evalAge 0 route coin gap (ℓ * w + k + 1) ω q -
            evalAge 0 route coin gap (ℓ * w + k) ω q) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← ih, ← add_assoc]; ring
      rw [htel w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper : ∑ k ∈ Finset.range w,
          |evalAge 0 route coin gap (ℓ * w + k + 1) ω q -
            evalAge 0 route coin gap (ℓ * w + k) ω q| ≤
          ∑ k ∈ Finset.range w, ((1 : ℝ) + (gap (ℓ * w + k) ω q : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (abs_evalAge_succ_sub_le 0 route coin gap (ℓ * w + k) ω q).trans
          (max_le (by linarith [(Nat.cast_nonneg (α := ℝ) (gap (ℓ * w + k) ω q))])
            (by linarith))
      refine hper.trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have habs_le : |X (ℓ + 1) ω - X ℓ ω| ≤
        ∑ q : Fin n, ((w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ)) := by
      have hq1_le : |evalAge 0 route coin gap ((ℓ + 1) * w) ω q₁ -
          evalAge 0 route coin gap (ℓ * w) ω q₁| ≤
          ∑ q : Fin n, ((w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ)) :=
        (hbound_q q₁).trans (Finset.single_le_sum
          (f := fun q : Fin n ↦ (w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ q₁))
      have hq0_le : |evalAge 0 route coin gap ((ℓ + 1) * w) ω q₀ -
          evalAge 0 route coin gap (ℓ * w) ω q₀| ≤
          ∑ q : Fin n, ((w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ)) :=
        (hbound_q q₀).trans (Finset.single_le_sum
          (f := fun q : Fin n ↦ (w : ℝ) + ∑ k ∈ Finset.range w, (gap (ℓ * w + k) ω q : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ q₀))
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (evalAge 0 route coin gap ((ℓ + 1) * w) ω q₀ -
          evalAge 0 route coin gap (ℓ * w) ω q₀)],
        by linarith [le_abs_self (evalAge 0 route coin gap ((ℓ + 1) * w) ω q₁ -
          evalAge 0 route coin gap (ℓ * w) ω q₁)]⟩
    refine habs_le.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm]
    push_cast; rfl
  have hdrift : ∀ ℓ : ℕ, ∀ᵐ ω ∂P, w * f_val < X ℓ ω →
      (P[fun ω' ↦ X (ℓ + 1) ω' - X ℓ ω' | 𝒢 ℓ]) ω ≤ -(α₀ * (w : ℝ)) := fun ℓ ↦ by
    let E₀ : Set Ω := {ω | (w : ℝ) * f_val ≤ X ℓ ω}
    have hE₀_meas : MeasurableSet[ℱ (ℓ * w)] E₀ :=
      measurableSet_le measurable_const (hX_adapt ℓ).measurable
    have hE₀_mΩ : MeasurableSet E₀ := ℱ.le (ℓ * w) E₀ hE₀_meas
    have hX1_mΩ : Measurable[mΩ] (X (ℓ + 1)) :=
      (hX_adapt (ℓ + 1)).measurable.mono (𝒢.le (ℓ + 1)) le_rfl
    have hX0_mΩ : Measurable[mΩ] (X ℓ) := (hX_adapt ℓ).measurable.mono (𝒢.le ℓ) le_rfl
    let bad : Set Ω := {ω | (1 - (1 - ε) * f_val) * (w : ℝ) < X (ℓ + 1) ω - X ℓ ω}
    have hbad_meas : MeasurableSet bad :=
      measurableSet_lt measurable_const (hX1_mΩ.sub hX0_mΩ)
    have hptw_ind : (fun ω ↦ X (ℓ + 1) ω - X ℓ ω) ≤
        fun ω ↦ (1 - (1 - ε) * f_val) * (w : ℝ) +
          (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      dsimp only
      by_cases hω : ω ∈ bad
      · rw [Set.indicator_of_mem hω]
        have heq : (1 - (1 - ε) * f_val) * (w : ℝ) + (1 + 2 * α₀) * (w : ℝ) * 1 = (w : ℝ) := by
          dsimp only [α₀]; ring
        rw [heq]; exact hdiff_le ℓ ω
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        exact not_lt.mp hω
    have hdiff_int : Integrable (fun ω ↦ X (ℓ + 1) ω - X ℓ ω) P := by
      have hB_int : Integrable (fun ω ↦ ((n * w : ℕ) : ℝ) +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ)) P := by
        refine (integrable_const _).add (integrable_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun q _ ↦ ?_)
        have hlaw := hasLaw_gap_coord_of_isAdapted hsys (ℓ * w + k) q
        have hsg := integrable_cast_shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam q))
        rw [← hlaw.map_eq] at hsg
        exact hsg.comp_aemeasurable hlaw.aemeasurable
      refine hB_int.mono' (hX1_mΩ.sub hX0_mΩ).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact habs_diff_le ℓ ω
    have hind_int : Integrable (bad.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hbad_meas
    have hce_bound : ∀ᵐ ω ∂P, ω ∈ E₀ → P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω ≤ thresh := by
      let S_bad : Set Ω := E₀ ∩ {ω | thresh < P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω}
      have hS_meas : MeasurableSet[ℱ (ℓ * w)] S_bad :=
        hE₀_meas.inter (measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable)
      have hS_mΩ : MeasurableSet S_bad := ℱ.le (ℓ * w) S_bad hS_meas
      have hS_null : P S_bad = 0 := by
        by_contra hne
        have hS_pos : 0 < P.real S_bad := ENNReal.toReal_pos hne (measure_ne_top P S_bad)
        have hbad_eq : bad = {ω | (1 - (1 - ε) * f_val) * ((a * B_step : ℕ) : ℝ) <
            S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (ℓ * w + a * B_step) ω q) -
              S_rem.sup' hU_compl (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q)} := by
          ext ω; simp only [bad, X, w, Nat.add_mul, Nat.one_mul]
        have hwin_S : P.real (S_bad ∩ bad) ≤ C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) * P.real S_bad := by
          rw [hbad_eq]
          exact hbound (ℓ * w) a S_bad hS_meas fun ω hω ↦ hω.1
        have hce_eq : ∫ ω in S_bad, P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω ∂P =
            P.real (S_bad ∩ bad) := by
          rw [setIntegral_condExp (ℱ.le (ℓ * w)) hind_int hS_meas,
            integral_indicator hbad_meas, Measure.restrict_restrict hbad_meas,
            Set.inter_comm bad S_bad, setIntegral_const, smul_eq_mul, mul_one]
        have hlt_int : thresh * P.real S_bad <
            ∫ ω in S_bad, P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω ∂P := by
          have hsub_pos : 0 < ∫ ω in S_bad,
              (P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω - thresh) ∂P := by
            refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
              (integrable_condExp.sub (integrable_const _)).integrableOn).mpr ?_
            · filter_upwards [ae_restrict_mem hS_mΩ] with ω hω
              exact sub_nonneg.mpr hω.2.le
            · refine pos_iff_ne_zero.mpr fun h0 ↦ hne ?_
              refine measure_mono_null (fun ω hω ↦ ?_) h0
              exact ⟨Function.mem_support.mpr (sub_pos.mpr hω.2).ne', hω⟩
          rw [integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn,
            setIntegral_const, smul_eq_mul, mul_comm _ thresh] at hsub_pos
          linarith
        have hbad_le : P.real (S_bad ∩ bad) ≤ thresh * P.real S_bad :=
          hwin_S.trans (mul_le_mul_of_nonneg_right hc_tail_le measureReal_nonneg)
        linarith
      have hS_ae : ∀ᵐ ω ∂P, ω ∉ S_bad := ae_iff.mpr (by simpa using hS_null)
      filter_upwards [hS_ae] with ω hω hωE
      by_contra hlt; push Not at hlt; exact hω ⟨hωE, hlt⟩
    have hrhs_int : Integrable (fun ω ↦ (1 - (1 - ε) * f_val) * (w : ℝ) +
        (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const _).add (hind_int.const_mul _)
    filter_upwards
      [condExp_mono (m := 𝒢 ℓ) hdiff_int hrhs_int (Filter.Eventually.of_forall hptw_ind),
      condExp_add (integrable_const ((1 - (1 - ε) * f_val) * (w : ℝ)))
        (hind_int.const_mul ((1 + 2 * α₀) * (w : ℝ))) (𝒢 ℓ),
      condExp_smul ((1 + 2 * α₀) * (w : ℝ)) (bad.indicator (fun _ ↦ (1 : ℝ))) (𝒢 ℓ),
      hce_bound] with ω h1 h2 h3 h4 hgt
    have h4' := h4 hgt.le
    change P[fun ω' ↦ X (ℓ + 1) ω' - X ℓ ω' | 𝒢 ℓ] ω ≤
      P[(fun _ ↦ (1 - (1 - ε) * f_val) * (w : ℝ)) +
        (fun ω' ↦ (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω') | 𝒢 ℓ] ω at h1
    have h2' : P[(fun _ ↦ (1 - (1 - ε) * f_val) * (w : ℝ)) +
        (fun ω' ↦ (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω') | 𝒢 ℓ] ω =
        P[fun _ ↦ (1 - (1 - ε) * f_val) * (w : ℝ) | 𝒢 ℓ] ω +
          P[fun ω' ↦ (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω' | 𝒢 ℓ] ω := h2
    rw [h2', condExp_const (𝒢.le ℓ)] at h1
    have h3' : P[fun ω' ↦ (1 + 2 * α₀) * (w : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω' | 𝒢 ℓ] ω =
        (1 + 2 * α₀) * (w : ℝ) * P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω := h3
    rw [h3'] at h1
    have hmul : (1 + 2 * α₀) * (w : ℝ) * P[bad.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 ℓ] ω ≤
        (1 + 2 * α₀) * (w : ℝ) * thresh :=
      mul_le_mul_of_nonneg_left h4' (by positivity)
    have hcalc : (1 - (1 - ε) * f_val) * (w : ℝ) + (1 + 2 * α₀) * (w : ℝ) * thresh =
        -(α₀ * (w : ℝ)) := by
      dsimp only [thresh]; field_simp [(by positivity : 0 < 1 + 2 * α₀).ne']; dsimp only [α₀]; ring
    linarith
  intro r hr i₀ hi₀
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, fun t ↦ ⟨(integrable_const (1 : ℝ)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp), by simp⟩⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let p : ℝ := max 3 (r + 2)
    have hp2 : 2 < p := by dsimp only [p]; linarith [le_max_left (3 : ℝ) (r + 2)]
    have hrp : r < p - 1 := by dsimp only [p]; linarith [le_max_right (3 : ℝ) (r + 2)]
    have hp_nn : 0 ≤ p := by linarith
    let K_cnt : ℕ := n * w + 1
    have hK_pos : 0 < (K_cnt : ℝ) := by positivity
    let I_mom : Fin n → ℝ := fun q ↦
      ∫ g : ℕ, (g : ℝ) ^ p ∂shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam q))
    have hI_int : ∀ q, Integrable (fun g : ℕ ↦ (g : ℝ) ^ p)
        (shiftedGeometricMeasure (Set.projIcc 0 1 zero_le_one (lam q))) := fun q ↦
      integrable_rpow_cast_shiftedGeometricMeasure (projIcc_ne_zero_of_pos_ad (hlam q).1) hp_nn
    let θ : ℝ := (K_cnt : ℝ) ^ p *
      (((n * w : ℕ) : ℝ) ^ p + (w : ℝ) * ∑ q : Fin n, I_mom q) + 1
    have hθ_pos : 0 < θ := by
      have : 0 ≤ ∑ q : Fin n, I_mom q := Finset.sum_nonneg fun q _ ↦
        integral_nonneg fun g ↦ Real.rpow_nonneg (Nat.cast_nonneg g) p
      positivity
    have hpow_sum : ∀ ℓ ω, |X (ℓ + 1) ω - X ℓ ω| ^ p ≤
        (K_cnt : ℝ) ^ p * (((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p) := fun ℓ ω ↦ by
      let S_idx := Option (Fin w × Fin n)
      let f_idx : S_idx → ℝ := fun x ↦ match x with
        | none => ((n * w : ℕ) : ℝ)
        | some (k, q) => (gap (ℓ * w + k.1) ω q : ℝ)
      have hcard : (Finset.univ : Finset S_idx).card = K_cnt := by
        simp [K_cnt, S_idx, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, mul_comm,
          add_comm]
      have hsum_eq : ∑ x : S_idx, f_idx x =
          ((n * w : ℕ) : ℝ) + ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) := by
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        congr 1; rw [← Fin.sum_univ_eq_sum_range]
      have hsum_pow_eq : ∑ x : S_idx, (f_idx x) ^ p =
          ((n * w : ℕ) : ℝ) ^ p +
            ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p := by
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        congr 1; rw [← Fin.sum_univ_eq_sum_range]
      have hf_nn : ∀ x : S_idx, 0 ≤ f_idx x := fun x ↦ by
        cases x with
        | none => positivity
        | some kq => exact Nat.cast_nonneg _
      have huniv_s : (Finset.univ : Finset S_idx).Nonempty := ⟨none, Finset.mem_univ _⟩
      obtain ⟨x_max, _, hx_eq⟩ := Finset.exists_mem_eq_sup' huniv_s f_idx
      have hsum_le_card : ∑ x : S_idx, f_idx x ≤ (K_cnt : ℝ) * f_idx x_max := by
        calc ∑ x : S_idx, f_idx x ≤ ∑ _x : S_idx, f_idx x_max :=
              Finset.sum_le_sum fun x hx ↦ hx_eq ▸ Finset.le_sup' f_idx hx
          _ = (K_cnt : ℝ) * f_idx x_max := by simp [hcard]
      have h1 : |X (ℓ + 1) ω - X ℓ ω| ^ p ≤ (∑ x : S_idx, f_idx x) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (hsum_eq ▸ habs_diff_le ℓ ω) hp_nn
      have h2 : (∑ x : S_idx, f_idx x) ^ p ≤ ((K_cnt : ℝ) * f_idx x_max) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ hf_nn x) hsum_le_card hp_nn
      have h3 : ((K_cnt : ℝ) * f_idx x_max) ^ p = (K_cnt : ℝ) ^ p * (f_idx x_max) ^ p :=
        Real.mul_rpow hK_pos.le (hf_nn x_max)
      have h4 : (f_idx x_max) ^ p ≤ ∑ x : S_idx, (f_idx x) ^ p :=
        Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (hf_nn x) p) (Finset.mem_univ x_max)
      rw [hsum_pow_eq] at h4
      exact h1.trans (h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left h4
        (Real.rpow_nonneg hK_pos.le p))))
    have hgap_pow_int : ∀ ℓ k q, Integrable (fun ω ↦ (gap (ℓ * w + k) ω q : ℝ) ^ p) P := by
      intro ℓ k q
      have hlaw := hasLaw_gap_coord_of_isAdapted hsys (ℓ * w + k) q
      have hI := hI_int q
      rw [← hlaw.map_eq] at hI
      exact hI.comp_aemeasurable hlaw.aemeasurable
    have hgap_pow_ce : ∀ ℓ k q,
        P[fun ω ↦ (gap (ℓ * w + k) ω q : ℝ) ^ p | 𝒢 ℓ] =ᵐ[P] fun _ ↦ I_mom q := by
      intro ℓ k q
      have hind_k := indep_gap_coord_of_isAdapted hsys (ℓ * w + k) q
      have hint_eq : ∫ ω, (gap (ℓ * w + k) ω q : ℝ) ^ p ∂P = I_mom q :=
        (hasLaw_gap_coord_of_isAdapted hsys (ℓ * w + k) q).integral_comp
          (f := fun g : ℕ ↦ (g : ℝ) ^ p) (Measurable.of_discrete.aestronglyMeasurable)
      have hgap_int := hgap_pow_int ℓ k q
      have hle_G : 𝒢 ℓ ≤ (ℱ (ℓ * w + k) ⊔
          MeasurableSpace.comap (route (ℓ * w + k)) inferInstance) ⊔
          MeasurableSpace.comap (coin (ℓ * w + k)) inferInstance :=
        le_trans (ℱ.mono (Nat.le_add_right (ℓ * w) k)) (le_trans le_sup_left le_sup_left)
      have hind_le : Indep (𝒢 ℓ)
          (MeasurableSpace.comap (fun ω ↦ gap (ℓ * w + k) ω q) inferInstance) P :=
        indep_of_indep_of_le_left hind_k hle_G
      have hm_pow : Measurable[MeasurableSpace.comap (fun ω ↦ gap (ℓ * w + k) ω q) inferInstance]
          (fun ω ↦ (gap (ℓ * w + k) ω q : ℝ) ^ p) :=
        @Measurable.comp Ω ℕ ℝ
          (MeasurableSpace.comap (fun ω ↦ gap (ℓ * w + k) ω q) inferInstance) _ _
          (fun g : ℕ ↦ (g : ℝ) ^ p) (fun ω ↦ gap (ℓ * w + k) ω q)
          (Measurable.of_discrete (f := fun g : ℕ ↦ (g : ℝ) ^ p))
          (@comap_measurable Ω ℕ _ (fun ω ↦ gap (ℓ * w + k) ω q))
      have hce := ad_condExp_const_of_indep (𝒢.le ℓ) hind_le hm_pow hgap_int
      filter_upwards [hce] with ω hω
      rw [hω, hint_eq]
    have hInc_int : ∀ ℓ, Integrable (fun ω ↦ |X (ℓ + 1) ω - X ℓ ω| ^ p) P := by
      intro ℓ
      have hX1_mΩ : Measurable[mΩ] (X (ℓ + 1)) := (hX_adapt (ℓ + 1)).measurable.mono (𝒢.le _) le_rfl
      have hX0_mΩ : Measurable[mΩ] (X ℓ) := (hX_adapt ℓ).measurable.mono (𝒢.le _) le_rfl
      have hB_int : Integrable (fun ω ↦ (K_cnt : ℝ) ^ p * (((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p)) P :=
        ((integrable_const _).add (integrable_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun q _ ↦ hgap_pow_int ℓ k q)).const_mul _
      refine hB_int.mono'
        (((continuous_abs.measurable.comp (hX1_mΩ.sub hX0_mΩ)).pow_const p).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hpow_sum ℓ ω
    have hInc_mom : ∀ ℓ, ∀ᵐ ω ∂P,
        (P[fun ω' ↦ |X (ℓ + 1) ω' - X ℓ ω'| ^ p | 𝒢 ℓ]) ω ≤ θ := by
      intro ℓ
      have hB_int : Integrable (fun ω ↦ (K_cnt : ℝ) ^ p * (((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p)) P :=
        ((integrable_const _).add (integrable_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun q _ ↦ hgap_pow_int ℓ k q)).const_mul _
      have hsum_ce : P[fun ω ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n,
          (gap (ℓ * w + k) ω q : ℝ) ^ p | 𝒢 ℓ] =ᵐ[P] fun _ ↦ (w : ℝ) * ∑ q : Fin n, I_mom q := by
        have h1 := condExp_finsetSum (m := 𝒢 ℓ) (s := Finset.range w)
          (fun k _ ↦ integrable_finsetSum (Finset.univ : Finset (Fin n)) fun q _ ↦
            hgap_pow_int ℓ k q)
        have h2 : ∀ k ∈ Finset.range w,
            P[fun ω ↦ ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p | 𝒢 ℓ]
            =ᵐ[P] fun _ ↦ ∑ q : Fin n, I_mom q := fun k _ ↦ by
          have h3 := condExp_finsetSum (m := 𝒢 ℓ) (s := (Finset.univ : Finset (Fin n)))
            (fun q _ ↦ hgap_pow_int ℓ k q)
          have h4 : ∀ᵐ ω ∂P, ∀ q ∈ (Finset.univ : Finset (Fin n)),
              P[fun ω' ↦ (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω = I_mom q :=
            (Filter.eventually_all_finset _).mpr fun q _ ↦ hgap_pow_ce ℓ k q
          filter_upwards [h3, h4] with ω hω3 hω4
          have hfn : (fun ω' ↦ ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p) =
              ∑ q : Fin n, fun ω' ↦ (gap (ℓ * w + k) ω' q : ℝ) ^ p :=
            funext fun ω' ↦ by simp only [Finset.sum_apply]
          rw [hfn, hω3, Finset.sum_apply]
          exact Finset.sum_congr rfl fun q hq ↦ hω4 q hq
        have h2_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range w,
            P[fun ω' ↦ ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω =
              ∑ q : Fin n, I_mom q :=
          (Filter.eventually_all_finset _).mpr h2
        filter_upwards [h1, h2_all] with ω hω1 hω2
        have hfn : (fun ω' ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p) =
            ∑ k ∈ Finset.range w, fun ω' ↦ ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p :=
          funext fun ω' ↦ by simp only [Finset.sum_apply]
        rw [hfn, hω1, Finset.sum_apply]
        calc ∑ k ∈ Finset.range w,
              P[fun ω' ↦ ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω
            = ∑ _k ∈ Finset.range w, ∑ q : Fin n, I_mom q := Finset.sum_congr rfl hω2
          _ = (w : ℝ) * ∑ q : Fin n, I_mom q := by simp
      filter_upwards [condExp_mono (m := 𝒢 ℓ) (hInc_int ℓ) hB_int
          (Filter.Eventually.of_forall (hpow_sum ℓ)),
        condExp_smul ((K_cnt : ℝ) ^ p) (fun ω ↦ ((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω q : ℝ) ^ p) (𝒢 ℓ),
        condExp_add (integrable_const (((n * w : ℕ) : ℝ) ^ p))
          (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun q _ ↦ hgap_pow_int ℓ k q)
          (𝒢 ℓ),
        hsum_ce] with ω hm hsm had hsce
      have had1 : P[(fun _ ↦ ((n * w : ℕ) : ℝ) ^ p) +
          (fun ω' ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n,
            (gap (ℓ * w + k) ω' q : ℝ) ^ p) | 𝒢 ℓ] ω =
          P[fun _ ↦ ((n * w : ℕ) : ℝ) ^ p | 𝒢 ℓ] ω +
            P[fun ω' ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n,
              (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω := had
      have had' : P[fun ω' ↦ ((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω =
          ((n * w : ℕ) : ℝ) ^ p + P[fun ω' ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n,
            (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω := by
        rw [show (fun ω' ↦ ((n * w : ℕ) : ℝ) ^ p + _) =
            (fun _ ↦ ((n * w : ℕ) : ℝ) ^ p) +
              (fun ω' ↦ ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p) from rfl,
          had1, condExp_const (𝒢.le ℓ)]
      have hsm' : P[fun ω' ↦ (K_cnt : ℝ) ^ p * (((n * w : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p) | 𝒢 ℓ] ω =
          (K_cnt : ℝ) ^ p * P[fun ω' ↦ ((n * w : ℕ) : ℝ) ^ p +
            ∑ k ∈ Finset.range w, ∑ q : Fin n, (gap (ℓ * w + k) ω' q : ℝ) ^ p | 𝒢 ℓ] ω := hsm
      rw [hsm', had', hsce] at hm
      exact hm.trans (by dsimp only [θ]; linarith)
    obtain ⟨M, hM_pos, hPR⟩ := pemantle_rosenthal_uniform_moment_zero (mul_pos hα₀_pos hw_rpos)
      (mul_pos hw_rpos hf_val_pos) hp2 hθ_pos hr_pos hrp
    obtain ⟨hX_int, hX_bd⟩ := hPR hX_adapt hX_nn hX0 hInc_int hdrift hInc_mom
    refine ⟨(2 : ℝ) ^ r * (M + (w : ℝ) ^ r), fun t ↦ ?_⟩
    let ℓ : ℕ := t / w
    let j : ℕ := t % w
    have htj : t = ℓ * w + j := by rw [mul_comm, Nat.div_add_mod t w]
    have hj_le : (j : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Nat.mod_lt t hw_pos).le
    have hptw : ∀ ω, (evalAge 0 route coin gap t ω i₀) ^ r ≤
        (2 : ℝ) ^ r * ((X ℓ ω) ^ r + (w : ℝ) ^ r) := fun ω ↦ by
      have hage_le : evalAge 0 route coin gap t ω i₀ ≤ X ℓ ω + (w : ℝ) := by
        rw [htj]
        refine (evalAge_add_le 0 route coin gap (ℓ * w) j ω i₀).trans ?_
        exact add_le_add (Finset.le_sup' (fun q ↦ evalAge 0 route coin gap (ℓ * w) ω q) hi₀) hj_le
      have hmax : X ℓ ω + (w : ℝ) ≤ 2 * max (X ℓ ω) (w : ℝ) := by
        linarith [le_max_left (X ℓ ω) (w : ℝ), le_max_right (X ℓ ω) (w : ℝ)]
      have hpow1 := Real.rpow_le_rpow (evalAge_nonneg 0 route coin gap t ω i₀)
        (hage_le.trans hmax) hr_pos.le
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_right hw_rpos.le)] at hpow1
      have hpow_max : (max (X ℓ ω) (w : ℝ)) ^ r ≤ (X ℓ ω) ^ r + (w : ℝ) ^ r := by
        rcases le_total (X ℓ ω) (w : ℝ) with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hX_nn ℓ ω) r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hw_rpos.le r]
      exact hpow1.trans (mul_le_mul_of_nonneg_left hpow_max (Real.rpow_nonneg (by norm_num) r))
    have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ r * ((X ℓ ω) ^ r + (w : ℝ) ^ r)) P :=
      ((hX_int ℓ).add (integrable_const ((w : ℝ) ^ r))).const_mul ((2 : ℝ) ^ r)
    have hint_t : Integrable (fun ω ↦ (evalAge 0 route coin gap t ω i₀) ^ r) P := by
      have hm : Measurable (fun ω ↦ (evalAge 0 route coin gap t ω i₀) ^ r) :=
        ((measurable_evalAge_coord_adapted hsys t i₀).mono (ℱ.le t) le_rfl).pow_const r
      refine hint_rhs.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (evalAge_nonneg _ _ _ _ _ _ _) r)]
      exact hptw ω
    refine ⟨hint_t, ?_⟩
    calc ∫ ω, (evalAge 0 route coin gap t ω i₀) ^ r ∂P
        ≤ ∫ ω, (2 : ℝ) ^ r * ((X ℓ ω) ^ r + (w : ℝ) ^ r) ∂P :=
          integral_mono hint_t hint_rhs hptw
      _ = (2 : ℝ) ^ r * (∫ ω, (X ℓ ω) ^ r ∂P + (w : ℝ) ^ r) := by
          rw [integral_const_mul, integral_add (hX_int ℓ) (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (2 : ℝ) ^ r * (M + (w : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (add_le_add (hX_bd ℓ) le_rfl)
            (Real.rpow_nonneg (by norm_num) r)

/-- Global `IsStronglyStableProcess` wrapper (`U = ∅`) from any stretched-exponential
window upper bound with `(1 - ε) * f_val > 1` (`0 < ε < 1`). -/
theorem isStronglyStableProcess_of_window_tail_bound {n m : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {route : ℕ → Ω → Fin n → Fin m} {coin : ℕ → Ω → Fin m → Bool} {gap : ℕ → Ω → Fin n → ℕ}
    (hn : 0 < n) (hsys : IsAdaptedQueuingSystem P ℱ μ lam route coin gap)
    (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {B_step : ℕ} (hB_pos : 0 < B_step)
    {f_val ε γ : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) (h_gt : 1 < (1 - ε) * f_val)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (h_win : have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ (t a : ℕ),
        let w := a * B_step
        ∀ (E₀ : Set Ω), MeasurableSet[ℱ t] E₀ →
          (∀ ω ∈ E₀, (w : ℝ) * f_val ≤
            Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap t ω q)) →
          P.real (E₀ ∩ {ω | (1 - (1 - ε) * f_val) * (w : ℝ) <
            Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap (t + w) ω q) -
              Finset.univ.sup' huniv (fun q ↦ evalAge 0 route coin gap t ω q)}) ≤
            C₁ * Real.exp (-C₂ * (a : ℝ) ^ γ) * P.real E₀) :
    IsStronglyStableProcess P (evalAge 0 route coin gap) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hcompl : (Finset.univ \ (∅ : Finset (Fin n))).Nonempty := by simpa using huniv
  have hsub := isStronglyStableProcess_subset_of_window_tail_bound hsys hlam hcompl hB_pos
    hε_pos hε_lt h_gt hγ (by simpa only [Finset.sdiff_empty] using h_win)
  rw [isStronglyStableProcess_iff]
  intro r hr i₀
  exact hsub r hr i₀ (by simp)

end Papers.arxiv_2011_10205
