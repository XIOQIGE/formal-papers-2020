module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.VaryingBoxCover

import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Varying-Basepoint Existence for Leafwise Harmonic Disintegrations

This module constructs global varying-basepoint normalized leafwise harmonic disintegrations
`(μ, h)` on arbitrary open domains `W ⊆ ℂ × ℂ` with preconnected horizontal slices
`{ζ : ℂ | (ζ, α) ∈ W}` over a measurable transversal `T_dom` and a measurable basepoint section
`b₀ : ℂ → ℂ`, completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_05909.exists_flowBox_harmonic_disintegration_varying`: global existence of a
  `σ`-finite transversal Borel measure `μ` on `T_dom` (finite on compact subsets of `T_dom` when
  `b₀` is continuous on `T_dom`) and a jointly measurable leafwise harmonic family `h α` strictly
  positive on `{ζ | (ζ, α) ∈ W}` with `h α (b₀ α) = 1`, disintegrating any locally finite
  weakly slice-harmonic measure `ν` on `W`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2011_05909

private lemma gluedTransMeasure_props {W : Set (ℂ × ℂ)} {B T BH TH : ℕ → Set ℂ}
    {r : ℕ → ℝ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j)) (hBH : ∀ j, IsOpen (BH j))
    (hTH : ∀ j, IsOpen (TH j)) (hT : MeasurableSet T_dom) (hb₀_meas : Measurable b₀)
    (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W) (h_sub_BT : ∀ j, BH j ⊆ B j ∧ TH j ⊆ T j)
    (h_cov : (⋃ j, BH j ×ˢ TH j) = W) (hBT_cov : (⋃ j, B j ×ˢ T j) = W)
    (hr_pos : ∀ j, 0 < r j) (h_margin : ∀ j, ∀ z ∈ BH j, closedBall z (r j / 4) ⊆ B j)
    {ν : Measure (ℂ × ℂ)} (hV_lt : ∀ m, ν (boxExhaustion B T m) < ⊤)
    {μ₀ : ℕ → Measure ℂ} {h₀ : ℕ → ℂ → ℂ → ℝ}
    (hμ₀_fin : ∀ m, IsFiniteMeasure (μ₀ m))
    (hh₀_meas : ∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1))
    (hh₀_nn : ∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ)
    (hh₀_harm : ∀ (m : ℕ) (α : ℂ), HarmonicOnNhd (h₀ m α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m})
    (hh₀_lint : ∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m))
    (hμ_norm_compat : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      (normTransMeasure μ₀ h₀ B T T_dom b₀ m₂).restrict (normSliceSet B T T_dom b₀ m₁) =
        normTransMeasure μ₀ h₀ B T T_dom b₀ m₁) :
    let μ := gluedTransMeasure μ₀ h₀ B T T_dom b₀
    (∀ M : ℕ, μ.restrict (normSliceSet B T T_dom b₀ M) =
        normTransMeasure μ₀ h₀ B T T_dom b₀ M) ∧
      μ T_domᶜ = 0 ∧ SigmaFinite μ ∧
      (ContinuousOn b₀ T_dom → ∀ K : Set ℂ, IsCompact K → K ⊆ T_dom → μ K < ⊤) := by
  intro μ
  let S := normSliceSet B T T_dom b₀
  let D : ℕ → Set ℂ := disjointed S
  let μ_norm := normTransMeasure μ₀ h₀ B T T_dom b₀
  have hS_meas : ∀ m, MeasurableSet (S m) := measurableSet_normSliceSet hB hT_o hT hb₀_meas
  have hS_mono : Monotone S := normSliceSet_mono B T T_dom b₀
  have hS_union : (⋃ m : ℕ, S m) = T_dom := iUnion_normSliceSet_eq hBT_cov hb₀
  have hD_meas : ∀ m, MeasurableSet (D m) := MeasurableSet.disjointed hS_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed S
  have hD_union : (⋃ m, D m) = T_dom := iUnion_disjointed.trans hS_union
  have hμ_restrict_S : ∀ M : ℕ, μ.restrict (S M) = μ_norm M := fun M ↦ by
    ext E hE
    have h_SM_eq : E ∩ S M = ⋃ m ∈ Finset.range (M + 1), E ∩ D m := by
      ext α
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨hEα, hSM⟩
        obtain ⟨m, hm_cov⟩ := mem_iUnion.mp
          (show α ∈ ⋃ m : ℕ, D m from (iUnion_disjointed (f := S)).symm ▸ mem_iUnion.mpr ⟨M, hSM⟩)
        have hm_le : m ≤ M := by
          by_contra hgt; push Not at hgt
          have hmem : α ∈ S m ∧ ∀ k < m, α ∉ S k := by simpa [D, disjointed] using hm_cov
          exact hmem.2 M hgt hSM
        exact ⟨m, Nat.lt_succ_of_le hm_le, hEα, hm_cov⟩
      · rintro ⟨m, hm, hEα, hDm⟩
        exact ⟨hEα, hS_mono (Nat.lt_succ_iff.mp hm) (disjointed_subset S m hDm)⟩
    have h_term : ∀ m ∈ Finset.range (M + 1), μ (E ∩ D m) = (μ_norm M) (E ∩ D m) := by
      intro m hm
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hED_m : MeasurableSet (E ∩ D m) := hE.inter (hD_meas m)
      have hμ_apply : μ (E ∩ D m) = μ_norm m (E ∩ D m) := by
        dsimp only [μ]; rw [gluedTransMeasure_def]
        exact sum_restrict_disjoint_apply μ_norm hD_disj hED_m inter_subset_right
      rw [hμ_apply]
      have h1 := congrArg (fun ν' : Measure ℂ ↦ ν' (E ∩ D m)) (hμ_norm_compat m M hm_le).symm
      rwa [Measure.restrict_apply hED_m,
        inter_eq_left.mpr (inter_subset_right.trans (disjointed_subset S m))] at h1
    have h_compl_M : (μ_norm M) (S M)ᶜ = 0 :=
      normTransMeasure_compl μ₀ h₀ hB hT_o hT hb₀_meas M
    rw [Measure.restrict_apply hE, h_SM_eq,
      measure_biUnion_finset (fun i _ j _ hij ↦
        (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun m _ ↦ hE.inter (hD_meas m)),
      Finset.sum_congr rfl h_term,
      ← measure_biUnion_finset (fun i _ j _ hij ↦
        (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun m _ ↦ hE.inter (hD_meas m)),
      ← h_SM_eq, ← measure_inter_add_sdiff E (hS_meas M),
      measure_mono_null (sdiff_subset_compl E (S M)) h_compl_M, add_zero]
  have hμ_compl : μ T_domᶜ = 0 := by
    dsimp only [μ]
    rw [gluedTransMeasure_def, Measure.sum_apply _ hT.compl, tsum_eq_zero_iff]
    intro m; rw [Measure.restrict_apply hT.compl]
    have hemp : T_domᶜ ∩ D m = ∅ := by
      ext α
      exact ⟨fun ⟨h1, h2⟩ ↦ h1 (mem_normSliceSet_iff.mp (disjointed_subset S m h2)).1,
        False.elim⟩
    rw [hemp, measure_empty]
  have hμ_norm_sig : ∀ m, SigmaFinite (μ_norm m) := fun m ↦ by
    have _ : IsFiniteMeasure (μ₀ m) := hμ₀_fin m
    dsimp only [μ_norm]; rw [normTransMeasure_def]
    exact sigmaFinite_withDensity_ofReal ((μ₀ m).restrict (S m))
      ((hh₀_meas m).comp (hb₀_meas.prodMk measurable_id))
  have hμ_sig : SigmaFinite μ := by
    let cov : Option (ℕ × ℕ) → Set ℂ := fun
      | none => T_domᶜ
      | some (m, k) => D m ∩ spanningSets (μ_norm m) k
    have hcov_lt : ∀ s ∈ Set.range cov, μ s < ⊤ := by
      rintro _ ⟨x, rfl⟩; rcases x with _ | ⟨m, k⟩
      · simp [cov, hμ_compl]
      · dsimp only [cov]
        have hmk_meas : MeasurableSet (D m ∩ spanningSets (μ_norm m) k) :=
          (hD_meas m).inter (measurableSet_spanningSets (μ_norm m) k)
        have hμ_apply : μ (D m ∩ spanningSets (μ_norm m) k) =
            μ_norm m (D m ∩ spanningSets (μ_norm m) k) := by
          dsimp only [μ]; rw [gluedTransMeasure_def]
          exact sum_restrict_disjoint_apply μ_norm hD_disj hmk_meas inter_subset_left
        rw [hμ_apply]
        exact (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top (μ_norm m) k)
    have hcov_univ : ⋃₀ Set.range cov = Set.univ := by
      rw [sUnion_range]; ext α; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hα : α ∈ T_dom
      · obtain ⟨m, hDm⟩ := mem_iUnion.mp (show α ∈ ⋃ m : ℕ, D m from hD_union.symm ▸ hα)
        obtain ⟨k, hsk⟩ := mem_iUnion.mp
          (show α ∈ ⋃ k : ℕ, spanningSets (μ_norm m) k from
            iUnion_spanningSets (μ_norm m) ▸ mem_univ α)
        exact ⟨some (m, k), hDm, hsk⟩
      · exact ⟨none, hα⟩
    exact Measure.sigmaFinite_of_countable (Set.countable_range cov) hcov_lt hcov_univ
  have hμ_comp : ContinuousOn b₀ T_dom → ∀ K : Set ℂ, IsCompact K → K ⊆ T_dom → μ K < ⊤ := by
    intro hb₀_cont K hK hKT
    let K' := (fun α ↦ (b₀ α, α)) '' K
    have hK'_comp : IsCompact K' :=
      hK.image_of_continuousOn ((hb₀_cont.prodMk continuousOn_id).mono hKT)
    have hK'_sub : K' ⊆ W := by rintro _ ⟨α, hα, rfl⟩; exact hb₀ α (hKT hα)
    obtain ⟨t, ht_sub⟩ := hK'_comp.elim_finite_subcover (fun j ↦ BH j ×ˢ TH j)
      (fun j ↦ (hBH j).prod (hTH j)) (h_cov.symm ▸ hK'_sub)
    let M : ℕ := t.sup id + 1
    have hK_SM : K ⊆ S M := fun α hα ↦ by
      have hm := ht_sub ⟨α, hα, rfl⟩
      simp only [mem_iUnion, exists_prop] at hm
      obtain ⟨j, hj, hbox⟩ := hm
      exact mem_normSliceSet_iff.mpr ⟨hKT hα, mem_boxExhaustion_iff.mpr
        ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj),
          (h_sub_BT j).1 hbox.1, (h_sub_BT j).2 hbox.2⟩⟩
    have hμK_eq : μ K = (μ_norm M) K := by
      have h1 := congrArg (fun ν' : Measure ℂ ↦ ν' K) (hμ_restrict_S M)
      rwa [Measure.restrict_apply' (hS_meas M), inter_eq_left.mpr hK_SM] at h1
    rw [hμK_eq]
    have hK_biUnion : K ⊆ ⋃ j ∈ t, {α ∈ K | (b₀ α, α) ∈ BH j ×ˢ TH j} := fun α hα ↦ by
      have hm := ht_sub ⟨α, hα, rfl⟩
      simp only [mem_iUnion, exists_prop] at hm
      obtain ⟨j, hj, hbox⟩ := hm
      exact mem_biUnion hj ⟨hα, hbox⟩
    refine (measure_mono hK_biUnion).trans_lt ?_
    refine measure_biUnion_lt_top t.finite_toSet fun j hj ↦ ?_
    let Kj : Set ℂ := {α ∈ K | (b₀ α, α) ∈ BH j ×ˢ TH j}
    have hjM : j < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    have hKj_meas : MeasurableSet Kj :=
      hK.measurableSet.inter (((hBH j).prod (hTH j)).measurableSet.preimage
        (hb₀_meas.prodMk measurable_id))
    have hKj_SM : Kj ⊆ S M := subset_trans (fun _ hα ↦ hα.1) hK_SM
    let rad : ℝ := r j / 4
    have hrad_pos : 0 < rad := div_pos (hr_pos j) (by norm_num)
    have hvol_pos : 0 < volume (ball (0 : ℂ) rad) := measure_ball_pos volume 0 hrad_pos
    have h_mul_le : volume (ball (0 : ℂ) rad) * (μ_norm M) Kj ≤ ν (boxExhaustion B T M) := by
      have hm_val : Measurable (fun α ↦ ENNReal.ofReal (h₀ M α (b₀ α))) :=
        ((hh₀_meas M).comp (hb₀_meas.prodMk measurable_id)).ennreal_ofReal
      dsimp only [μ_norm]
      rw [normTransMeasure_def, withDensity_apply _ hKj_meas, Measure.restrict_restrict hKj_meas,
        inter_eq_left.mpr hKj_SM, ← lintegral_const_mul _ hm_val]
      calc ∫⁻ α in Kj, volume (ball (0 : ℂ) rad) * ENNReal.ofReal (h₀ M α (b₀ α)) ∂(μ₀ M)
          = ∫⁻ α in Kj, ∫⁻ ζ in ball (b₀ α) rad, ENNReal.ofReal (h₀ M α ζ) ∂volume ∂(μ₀ M) := by
            refine setLIntegral_congr_fun hKj_meas fun α hα ↦ ?_
            rw [← Measure.addHaar_ball_center volume (b₀ α) rad]
            have hcb_sub : closedBall (b₀ α) rad ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T M} :=
              fun ζ hζ ↦ mem_boxExhaustion_iff.mpr
                ⟨j, hjM, h_margin j (b₀ α) hα.2.1 hζ, (h_sub_BT j).2 hα.2.2⟩
            exact (setLIntegral_ball_harmonic_ofReal_local hcb_sub (hh₀_harm M α)
              (fun ζ _ ↦ hh₀_nn M α ζ)).symm
        _ ≤ ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T M},
              (boxExhaustion B T M).indicator (fun _ ↦ 1) (ζ, α) *
                ENNReal.ofReal (h₀ M α ζ) ∂volume) ∂(μ₀ M) := by
            rw [← lintegral_indicator hKj_meas]; refine lintegral_mono fun α ↦ ?_
            by_cases hα : α ∈ Kj
            · rw [indicator_of_mem hα]
              have hball_sub : ball (b₀ α) rad ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T M} :=
                fun ζ hζ ↦ mem_boxExhaustion_iff.mpr
                  ⟨j, hjM, h_margin j (b₀ α) hα.2.1 (ball_subset_closedBall hζ),
                    (h_sub_BT j).2 hα.2.2⟩
              refine (lintegral_mono_set hball_sub).trans ?_
              refine setLIntegral_mono'
                ((isOpen_boxExhaustion hB hT_o M).measurableSet.preimage measurable_prodMk_right :
                  MeasurableSet {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T M}) fun ζ hζ ↦ ?_
              rw [indicator_of_mem (show (ζ, α) ∈ boxExhaustion B T M from hζ), one_mul]
            · simp [hα]
        _ = ν (boxExhaustion B T M) := by
            rw [← hh₀_lint M ((boxExhaustion B T M).indicator (fun _ ↦ 1))
              (measurable_const.indicator (isOpen_boxExhaustion hB hT_o M).measurableSet),
              lintegral_indicator (isOpen_boxExhaustion hB hT_o M).measurableSet,
              Measure.restrict_restrict (isOpen_boxExhaustion hB hT_o M).measurableSet,
              inter_self, setLIntegral_one]
    by_contra h_top
    have h_eq_top : (μ_norm M) Kj = ⊤ := top_le_iff.mp (not_lt.mp h_top)
    rw [h_eq_top, ENNReal.mul_top hvol_pos.ne'] at h_mul_le
    exact (hV_lt M).not_ge h_mul_le
  exact ⟨hμ_restrict_S, hμ_compl, hμ_sig, hμ_comp⟩

private lemma exists_glued_harmonic_density {W : Set (ℂ × ℂ)} {B T : ℕ → Set ℂ} {c : ℕ → ℂ}
    {T_dom : Set ℂ} {b₀ : ℂ → ℂ} (hW : IsOpen W) (hB : ∀ j, IsOpen (B j))
    (hT_o : ∀ j, IsOpen (T j)) (hT : MeasurableSet T_dom) (hb₀_meas : Measurable b₀)
    (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W) (hBT_sub : ∀ j, B j ×ˢ T j ⊆ W)
    (hBT_cov : (⋃ j, B j ×ˢ T j) = W)
    (hW_conn : ∀ α ∈ T_dom, IsPreconnected {ζ : ℂ | (ζ, α) ∈ W})
    (hB_conn : ∀ j, (B j).Nonempty → IsConnected (B j) ∧ c j ∈ B j)
    (hT_ne : ∀ j, (T j).Nonempty → (B j).Nonempty)
    {ν : Measure (ℂ × ℂ)} {μ₀ : ℕ → Measure ℂ} {h₀ : ℕ → ℂ → ℂ → ℝ}
    (hμ₀_fin : ∀ m, IsFiniteMeasure (μ₀ m))
    (hh₀_meas : ∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1))
    (hh₀_nn : ∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ)
    (hh₀_harm : ∀ (m : ℕ) (α : ℂ), HarmonicOnNhd (h₀ m α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m})
    (hh₀_dich : ∀ (m : ℕ) (α : ℂ), ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h₀ m α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ m α ζ)
    (hh₀_lint : ∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m))
    (hμ_restrict_S : ∀ M : ℕ, (gluedTransMeasure μ₀ h₀ B T T_dom b₀).restrict
      (normSliceSet B T T_dom b₀ M) = normTransMeasure μ₀ h₀ B T T_dom b₀ M) :
    ∃ (N_bad : Set ℂ) (h : ℂ → ℂ → ℝ),
      MeasurableSet N_bad ∧ N_bad ⊆ T_dom ∧ gluedTransMeasure μ₀ h₀ B T T_dom b₀ N_bad = 0 ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧
      (∀ α ζ : ℂ, 0 ≤ h α ζ) ∧ (∀ α ζ : ℂ, (ζ, α) ∉ W → h α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W}) ∧
      (∀ α ∈ T_dom, ∀ ζ : ℂ, (ζ, α) ∈ W → 0 < h α ζ) ∧
      (∀ α ∈ T_dom, h α (b₀ α) = 1) ∧
      (∀ α ∈ T_dom, α ∉ N_bad → ∀ m : ℕ, ∀ ζ : ℂ, (ζ, α) ∈ reachDom B T T_dom b₀ m m →
        0 < h₀ m α (b₀ α) ∧ 0 < h₀ m α ζ ∧ h α ζ = (h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) := by
  classical
  let S := normSliceSet B T T_dom b₀
  let μ_norm := normTransMeasure μ₀ h₀ B T T_dom b₀
  let μ := gluedTransMeasure μ₀ h₀ B T T_dom b₀
  have hS_meas : ∀ m, MeasurableSet (S m) := measurableSet_normSliceSet hB hT_o hT hb₀_meas
  have hS_mono : Monotone S := normSliceSet_mono B T T_dom b₀
  have hb₀_meas_val : ∀ m, Measurable (fun α ↦ h₀ m α (b₀ α)) := fun m ↦
    (hh₀_meas m).comp (hb₀_meas.prodMk measurable_id)
  let Z_b₀ : ℕ → Set ℂ := fun m ↦ {α ∈ S m | h₀ m α (b₀ α) = 0}
  have hZb₀_meas : ∀ m, MeasurableSet (Z_b₀ m) := fun m ↦
    (hS_meas m).inter ((hb₀_meas_val m) (measurableSet_singleton 0))
  have hZb₀_null : ∀ m, μ (Z_b₀ m) = 0 := fun m ↦ by
    have hZ_sub : Z_b₀ m ⊆ S m := fun _ h ↦ h.1
    have h1 := congrArg (fun ν' : Measure ℂ ↦ ν' (Z_b₀ m)) (hμ_restrict_S m)
    rw [Measure.restrict_apply (hZb₀_meas m), inter_eq_left.mpr hZ_sub] at h1
    rw [h1, normTransMeasure_def, withDensity_apply _ (hZb₀_meas m),
      setLIntegral_congr_fun (hZb₀_meas m) (g := fun _ ↦ 0) fun α hα ↦ by simp [hα.2]]
    simp
  let hb : ℕ → ℕ → ℂ → ℂ → ℝ := fun m j α ζ ↦
    if 0 < h₀ m α (c j) then (h₀ m α (c j))⁻¹ * h₀ m α ζ else 1
  have hB_disc_ex : ∀ m₁ m₂ j : ℕ, ∃ B_s : Set ℂ,
      MeasurableSet B_s ∧ B_s ⊆ T_dom ∧ μ B_s = 0 ∧
      (m₁ ≤ m₂ → j < m₁ → ∀ α ∈ S m₁ ∩ T j, 0 < h₀ m₁ α (c j) → α ∉ B_s →
        EqOn (hb m₁ j α) (hb m₂ j α) (B j)) := by
    intro m₁ m₂ j
    by_cases hcond : m₁ ≤ m₂ ∧ j < m₁
    · obtain ⟨hm, hj⟩ := hcond
      let Sj := T_dom ∩ T j
      let μ₁_j := ((μ₀ m₁).restrict Sj).withDensity (fun α ↦ ENNReal.ofReal (h₀ m₁ α (c j)))
      obtain ⟨-, hae_j⟩ := box_uniqueness_between_stages hB hT_o hT hB_conn hT_ne hμ₀_fin
        hh₀_meas hh₀_nn hh₀_harm hh₀_dich hh₀_lint hm hj
      let B_raw : Set ℂ := {α ∈ S m₁ ∩ T j |
        0 < h₀ m₁ α (c j) ∧ ¬ EqOn (hb m₁ j α) (hb m₂ j α) (B j)}
      have hB_raw_null : μ₁_j B_raw = 0 :=
        measure_mono_null (fun _ hα ↦ hα.2.2) (ae_iff.mp hae_j)
      obtain ⟨F, hBF, hF_meas, hF_null⟩ := exists_measurable_superset_of_null hB_raw_null
      let B_s : Set ℂ := F ∩ {α ∈ S m₁ ∩ T j | 0 < h₀ m₁ α (c j)}
      have hB_meas : MeasurableSet B_s := hF_meas.inter
        (((hS_meas m₁).inter (hT_o j).measurableSet).inter
          (measurableSet_lt measurable_const
            ((hh₀_meas m₁).comp (measurable_const.prodMk measurable_id))))
      have hB_sub_Sm₁ : B_s ⊆ S m₁ := fun _ hα ↦ hα.2.1.1
      have hB_sub_T : B_s ⊆ T_dom := fun _ hα ↦ (mem_normSliceSet_iff.mp (hB_sub_Sm₁ hα)).1
      have hB_sub_Sj : B_s ⊆ Sj := fun α hα ↦ ⟨hB_sub_T hα, hα.2.1.2⟩
      have hμ₀_B : (μ₀ m₁) B_s = 0 := measure_null_of_withDensity_pos_on
        ((hh₀_meas m₁).comp (measurable_const.prodMk measurable_id))
        hB_meas hB_sub_Sj (fun _ hα ↦ hα.2.2) (measure_mono_null inter_subset_left hF_null)
      have hμ_B : μ B_s = 0 := by
        have h1 := congrArg (fun ν' : Measure ℂ ↦ ν' B_s) (hμ_restrict_S m₁)
        rw [Measure.restrict_apply hB_meas, inter_eq_left.mpr hB_sub_Sm₁] at h1
        rw [h1, normTransMeasure_def, withDensity_apply _ hB_meas]
        exact setLIntegral_measure_zero B_s _
          (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hμ₀_B) bot_le)
      refine ⟨B_s, hB_meas, hB_sub_T, hμ_B, fun _ _ α hαS hpos hnotB ↦ ?_⟩
      by_contra hne; exact hnotB ⟨hBF ⟨hαS, hpos, hne⟩, hαS, hpos⟩
    · refine ⟨∅, MeasurableSet.empty, empty_subset _, measure_empty, ?_⟩
      intro hm hj; exact False.elim (hcond ⟨hm, hj⟩)
  choose B_disc hB_meas hB_sub hB_null hB_eq using hB_disc_ex
  let N_bad : Set ℂ :=
    (⋃ m : ℕ, Z_b₀ m) ∪ (⋃ (m₁ : ℕ) (m₂ : ℕ) (j : ℕ), B_disc m₁ m₂ j)
  have hN_meas : MeasurableSet N_bad :=
    (MeasurableSet.iUnion hZb₀_meas).union
      (MeasurableSet.iUnion fun m₁ ↦ MeasurableSet.iUnion fun m₂ ↦
        MeasurableSet.iUnion fun j ↦ hB_meas m₁ m₂ j)
  have hN_sub : N_bad ⊆ T_dom := union_subset
    (iUnion_subset fun m _ hα ↦ (mem_normSliceSet_iff.mp hα.1).1)
    (iUnion_subset fun m₁ ↦ iUnion_subset fun m₂ ↦ iUnion_subset fun j ↦ hB_sub m₁ m₂ j)
  have hN_null : μ N_bad = 0 := measure_union_null (measure_iUnion_null hZb₀_null)
    (measure_iUnion_null fun m₁ ↦ measure_iUnion_null fun m₂ ↦
      measure_iUnion_null fun j ↦ hB_null m₁ m₂ j)
  let R : ℕ → Set (ℂ × ℂ) := fun m ↦ reachDom B T T_dom b₀ m m
  have hR_meas : ∀ m, MeasurableSet (R m) := fun m ↦
    measurableSet_reachDom hB hT_o hT hb₀_meas m m
  have hR_cov : (⋃ m : ℕ, R m) = {q ∈ W | q.2 ∈ T_dom} :=
    iUnion_reachDom_diag_eq hB hBT_sub hBT_cov hW_conn hb₀
  let RD : ℕ → Set (ℂ × ℂ) := disjointed R
  have hRD_meas : ∀ m, MeasurableSet (RD m) := MeasurableSet.disjointed hR_meas
  have hRD_disj : Pairwise (Function.onFun Disjoint RD) := disjoint_disjointed R
  have hRD_cov : (⋃ m : ℕ, RD m) = {q ∈ W | q.2 ∈ T_dom} := iUnion_disjointed.trans hR_cov
  let h_term : ℕ → ℂ × ℂ → ℝ≥0∞ := fun m p ↦
    if p ∈ RD m then ENNReal.ofReal ((h₀ m p.2 (b₀ p.2))⁻¹ * h₀ m p.2 p.1) else 0
  have hh_term_meas : ∀ m, Measurable (h_term m) := fun m ↦
    Measurable.ite (hRD_meas m)
      (((hb₀_meas_val m).comp measurable_snd).inv.mul (hh₀_meas m)).ennreal_ofReal
      measurable_const
  let h_raw : ℂ → ℂ → ℝ := fun α ζ ↦ (⨆ m : ℕ, h_term m (ζ, α)).toReal
  let h : ℂ → ℂ → ℝ := fun α ζ ↦
    if α ∈ N_bad then (if (ζ, α) ∈ W then 1 else 0) else h_raw α ζ
  have hh_meas : Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) :=
    Measurable.ite (hN_meas.preimage measurable_snd)
      (Measurable.ite hW.measurableSet measurable_const measurable_const)
      (ENNReal.measurable_toReal.comp (Measurable.iSup hh_term_meas))
  have hh_nn : ∀ α ζ : ℂ, 0 ≤ h α ζ := fun α ζ ↦ by
    dsimp only [h]; split_ifs
    exacts [zero_le_one, le_rfl, ENNReal.toReal_nonneg]
  have hh_out : ∀ α ζ : ℂ, (ζ, α) ∉ W → h α ζ = 0 := fun α ζ hnot ↦ by
    dsimp only [h, h_raw]
    by_cases hαN : α ∈ N_bad
    · simp [hαN, hnot]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hαN]
      have h0 : ∀ m : ℕ, h_term m (ζ, α) = 0 := fun m ↦ by
        have hnotRD : (ζ, α) ∉ RD m := fun hm ↦
          hnot (show (ζ, α) ∈ {q ∈ W | q.2 ∈ T_dom} from hRD_cov ▸ mem_iUnion.mpr ⟨m, hm⟩).1
        simp [h_term, hnotRD]
      simp [h0]
  have hh_raw_eq : ∀ α ∈ T_dom, α ∉ N_bad → ∀ m : ℕ, ∀ ζ : ℂ, (ζ, α) ∈ R m →
      0 < h₀ m α (b₀ α) ∧ 0 < h₀ m α ζ ∧ h_raw α ζ = (h₀ m α (b₀ α))⁻¹ * h₀ m α ζ := by
    intro α hαT hαN m ζ hζR
    have h_pos_b₀ : ∀ l : ℕ, α ∈ S l → 0 < h₀ l α (b₀ α) := fun l hSl ↦ by
      have hne0 : h₀ l α (b₀ α) ≠ 0 := fun h0 ↦ hαN (Or.inl (mem_iUnion.mpr ⟨l, hSl, h0⟩))
      exact lt_of_le_of_ne (hh₀_nn l α (b₀ α)) hne0.symm
    have h_pos_reach : ∀ l : ℕ, ∀ z : ℂ, (z, α) ∈ R l → 0 < h₀ l α (b₀ α) ∧ 0 < h₀ l α z := by
      intro l z hzR
      simp only [R, mem_reachDom_iff] at hzR
      obtain ⟨j, hj, hzj, hαcomp⟩ := hzR
      have hbl : 0 < h₀ l α (b₀ α) :=
        h_pos_b₀ l (mem_normSliceSet_iff.mpr (compTrans_subset l l j hαcomp).1)
      have hpos_j := (slice_harmonic_pos_or_zero_along_compTrans hB (fun j' h' ↦ (hB_conn j' h').1)
        (hh₀_dich l α) l j hj hαcomp).2
      exact ⟨hbl, hpos_j hbl z hzj⟩
    have h_compat_ratio : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∀ z : ℂ, (z, α) ∈ R m₁ →
        (h₀ m₁ α (b₀ α))⁻¹ * h₀ m₁ α z = (h₀ m₂ α (b₀ α))⁻¹ * h₀ m₂ α z := by
      intro m₁ m₂ hm z hzR
      simp only [R, mem_reachDom_iff] at hzR
      obtain ⟨j, hj, hzj, hαcomp⟩ := hzR
      have hSm₁ : α ∈ S m₁ := mem_normSliceSet_iff.mpr (compTrans_subset m₁ m₁ j hαcomp).1
      have h1b₀ : 0 < h₀ m₁ α (b₀ α) := h_pos_b₀ m₁ hSm₁
      have h2b₀ : 0 < h₀ m₂ α (b₀ α) := h_pos_b₀ m₂ (hS_mono hm hSm₁)
      have hpos1 : ∀ k i : ℕ, i < m₁ → α ∈ compTrans B T T_dom b₀ m₁ k i →
          ∀ w ∈ B i, 0 < h₀ m₁ α w := fun k i hi hci ↦
        (slice_harmonic_pos_or_zero_along_compTrans hB (fun j' h' ↦ (hB_conn j' h').1)
          (hh₀_dich m₁ α) k i hi hci).2 h1b₀
      have hpos2 : ∀ k i : ℕ, i < m₁ → α ∈ compTrans B T T_dom b₀ m₁ k i →
          ∀ w ∈ B i, 0 < h₀ m₂ α w := fun k i hi hci ↦
        (slice_harmonic_pos_or_zero_along_compTrans hB (fun j' h' ↦ (hB_conn j' h').1)
          (hh₀_dich m₂ α) k i (lt_of_lt_of_le hi hm) (compTrans_mono_left hm hci)).2 h2b₀
      have hbox_eq : ∀ i : ℕ, i < m₁ → α ∈ T i → (B i).Nonempty →
          0 < h₀ m₁ α (c i) → 0 < h₀ m₂ α (c i) →
          EqOn (fun w ↦ (h₀ m₁ α (c i))⁻¹ * h₀ m₁ α w)
               (fun w ↦ (h₀ m₂ α (c i))⁻¹ * h₀ m₂ α w) (B i) := by
        intro i hi hit _ hp1 hp2
        have hnotB : α ∉ B_disc m₁ m₂ i := fun hBi ↦
          hαN (Or.inr (mem_iUnion.mpr ⟨m₁, mem_iUnion.mpr ⟨m₂, mem_iUnion.mpr ⟨i, hBi⟩⟩⟩))
        have heq_hb := hB_eq m₁ m₂ i hm hi α ⟨hSm₁, hit⟩ hp1 hnotB
        intro w hw; have heqw := heq_hb hw; dsimp only [hb] at heqw
        rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hp1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hp2 hn)] at heqw
      exact ratio_const_along_compTrans (fun j' h' ↦ (hB_conn j' h').2) rfl h1b₀ h2b₀ hbox_eq
        hpos1 hpos2 m₁ j hj hαcomp hzj
    obtain ⟨hm_b₀, hm_ζ⟩ := h_pos_reach m ζ hζR
    have hV_mem : (ζ, α) ∈ boxExhaustion B T m := reachDom_subset_V m m hζR
    rw [mem_boxExhaustion_iff] at hV_mem
    obtain ⟨j₀, _, hζ₀⟩ := hV_mem
    obtain ⟨k, hkRD⟩ := mem_iUnion.mp
      (show (ζ, α) ∈ ⋃ k : ℕ, RD k from hRD_cov.symm ▸ ⟨hBT_sub j₀ hζ₀, hαT⟩)
    have hkR : (ζ, α) ∈ R k := disjointed_subset R k hkRD
    obtain ⟨hk_b₀, hk_ζ⟩ := h_pos_reach k ζ hkR
    have hsup_eq : (⨆ l : ℕ, h_term l (ζ, α)) = h_term k (ζ, α) := by
      refine le_antisymm (iSup_le fun l ↦ ?_) (le_iSup (fun l ↦ h_term l (ζ, α)) k)
      by_cases hlk : l = k
      · subst hlk; exact le_rfl
      · have hnotRD : (ζ, α) ∉ RD l := Set.disjoint_right.mp (hRD_disj hlk) hkRD
        simp [h_term, hnotRD]
    have hraw_k : h_raw α ζ = (h₀ k α (b₀ α))⁻¹ * h₀ k α ζ := by
      dsimp only [h_raw]; rw [hsup_eq]; dsimp only [h_term]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hkRD hn,
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hk_b₀.le) hk_ζ.le)]
    let M : ℕ := max m k
    exact ⟨hm_b₀, hm_ζ, hraw_k.trans ((h_compat_ratio k M (le_max_right m k) ζ hkR).trans
      (h_compat_ratio m M (le_max_left m k) ζ hζR).symm)⟩
  have hh_harm : ∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W} := by
    intro α ζ₀ hζ₀W
    by_cases hαN : α ∈ N_bad
    · have hev : h α =ᶠ[𝓝 ζ₀] fun _ ↦ (1 : ℝ) := by
        have hWζ : IsOpen {ζ : ℂ | (ζ, α) ∈ W} :=
          hW.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [hWζ.mem_nhds hζ₀W] with ζ hζW
        dsimp only [h]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hαN hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hζW hn]
      exact (harmonicAt_congr_nhds hev).mpr (harmonicOnNhd_const 1 ζ₀ hζ₀W)
    · by_cases hαT : α ∈ T_dom
      · obtain ⟨m, hmR⟩ := mem_iUnion.mp
          (show (ζ₀, α) ∈ ⋃ m : ℕ, R m from hR_cov.symm ▸ ⟨hζ₀W, hαT⟩)
        have hev : h α =ᶠ[𝓝 ζ₀] (h₀ m α (b₀ α))⁻¹ • h₀ m α := by
          filter_upwards [(isOpen_reachDom_slice hB T T_dom b₀ m m α).mem_nhds hmR] with ζ hζR
          dsimp only [h, Pi.smul_apply, smul_eq_mul]
          rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hαN]
          exact (hh_raw_eq α hαT hαN m ζ hζR).2.2
        exact (harmonicAt_congr_nhds hev).mpr
          ((hh₀_harm m α).const_smul ζ₀ (reachDom_subset_V m m hmR))
      · have hev : h α =ᶠ[𝓝 ζ₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards with ζ
          dsimp only [h, h_raw]
          rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (hαT (hN_sub hn)))]
          have h0 : ∀ m : ℕ, h_term m (ζ, α) = 0 := fun m ↦ by
            have hnotRD : (ζ, α) ∉ RD m := fun hm ↦
              hαT (show (ζ, α) ∈ {q ∈ W | q.2 ∈ T_dom} from hRD_cov ▸ mem_iUnion.mpr ⟨m, hm⟩).2
            simp [h_term, hnotRD]
          simp [h0]
        exact (harmonicAt_congr_nhds hev).mpr (harmonicOnNhd_const 0 ζ₀ hζ₀W)
  have hh_pos : ∀ α ∈ T_dom, ∀ ζ : ℂ, (ζ, α) ∈ W → 0 < h α ζ := by
    intro α hαT ζ hζW; dsimp only [h]
    by_cases hαN : α ∈ N_bad
    · simp [hαN, hζW]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hαN]
      obtain ⟨m, hmR⟩ := mem_iUnion.mp
        (show (ζ, α) ∈ ⋃ m : ℕ, R m from hR_cov.symm ▸ ⟨hζW, hαT⟩)
      obtain ⟨hb₀_pos, hζ_pos, h_eq⟩ := hh_raw_eq α hαT hαN m ζ hmR
      rw [h_eq]; exact mul_pos (inv_pos.mpr hb₀_pos) hζ_pos
  have hh_norm : ∀ α ∈ T_dom, h α (b₀ α) = 1 := by
    intro α hαT; have hbW := hb₀ α hαT; dsimp only [h]
    by_cases hαN : α ∈ N_bad
    · simp [hαN, hbW]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hαN]
      obtain ⟨m, hmR⟩ := mem_iUnion.mp
        (show (b₀ α, α) ∈ ⋃ m : ℕ, R m from hR_cov.symm ▸ ⟨hbW, hαT⟩)
      obtain ⟨hb₀_pos, -, h_eq⟩ := hh_raw_eq α hαT hαN m (b₀ α) hmR
      rw [h_eq, inv_mul_cancel₀ hb₀_pos.ne']
  refine ⟨N_bad, h, hN_meas, hN_sub, hN_null, hh_meas, hh_nn, hh_out, hh_harm, hh_pos, hh_norm,
    fun α hαT hαN m ζ hζR ↦ ?_⟩
  obtain ⟨hb₀_pos, hζ_pos, hraw⟩ := hh_raw_eq α hαT hαN m ζ hζR
  refine ⟨hb₀_pos, hζ_pos, ?_⟩
  dsimp only [h]; rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hαN]; exact hraw

private lemma glued_density_lintegral {W : Set (ℂ × ℂ)} {B T : ℕ → Set ℂ} {T_dom : Set ℂ}
    {b₀ : ℂ → ℂ} (hW : IsOpen W) (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j))
    (hT : MeasurableSet T_dom) (hb₀_meas : Measurable b₀) (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W)
    (hBT_sub : ∀ j, B j ×ˢ T j ⊆ W) (hBT_cov : (⋃ j, B j ×ˢ T j) = W)
    (hW_conn : ∀ α ∈ T_dom, IsPreconnected {ζ : ℂ | (ζ, α) ∈ W})
    (hB_conn : ∀ j, (B j).Nonempty → IsConnected (B j))
    {ν : Measure (ℂ × ℂ)} (hνW : ν Wᶜ = 0) (hνT : ν {q : ℂ × ℂ | q.2 ∉ T_dom} = 0)
    {μ₀ : ℕ → Measure ℂ} {h₀ : ℕ → ℂ → ℂ → ℝ}
    (hh₀_meas : ∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1))
    (hh₀_nn : ∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ)
    (hh₀_dich : ∀ (m : ℕ) (α : ℂ), ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h₀ m α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ m α ζ)
    (hh₀_lint : ∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m))
    {μ : Measure ℂ} (hμ_compl : μ T_domᶜ = 0)
    (hμ_restrict_S : ∀ M : ℕ, μ.restrict (normSliceSet B T T_dom b₀ M) =
      normTransMeasure μ₀ h₀ B T T_dom b₀ M)
    {N_bad : Set ℂ} (hN_null : μ N_bad = 0) {h : ℂ → ℂ → ℝ}
    (hh_meas : Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1)) (hh_nn : ∀ α ζ : ℂ, 0 ≤ h α ζ)
    (hh_eq_reach : ∀ α ∈ T_dom, α ∉ N_bad → ∀ m : ℕ, ∀ ζ : ℂ,
      (ζ, α) ∈ reachDom B T T_dom b₀ m m → h α ζ = (h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) :
    (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
    (∀ g : ℂ × ℂ → ℝ, Integrable g ν → ∫ p, g p ∂ν =
      ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ W}, g (ζ, α) * h α ζ ∂volume) ∂μ) := by
  let S := normSliceSet B T T_dom b₀
  let R : ℕ → Set (ℂ × ℂ) := fun m ↦ reachDom B T T_dom b₀ m m
  have hS_meas : ∀ m, MeasurableSet (S m) := measurableSet_normSliceSet hB hT_o hT hb₀_meas
  have hR_meas : ∀ m, MeasurableSet (R m) := fun m ↦
    measurableSet_reachDom hB hT_o hT hb₀_meas m m
  have hR_mono : Monotone R := fun _ _ hm ↦ reachDom_mono hm hm
  have hR_cov : (⋃ m : ℕ, R m) = {q ∈ W | q.2 ∈ T_dom} :=
    iUnion_reachDom_diag_eq hB hBT_sub hBT_cov hW_conn hb₀
  have hV_sub : ∀ m, boxExhaustion B T m ⊆ W := fun m _ hq ↦ by
    rw [mem_boxExhaustion_iff] at hq
    obtain ⟨j, _, hj⟩ := hq
    exact hBT_sub j hj
  have h_lint : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ := by
    intro f hf
    have hR_lint_m : ∀ m : ℕ, ∫⁻ p in R m, f p ∂ν =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
          (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ := fun m ↦ by
      have hR_V : R m ⊆ boxExhaustion B T m := reachDom_subset_V m m
      have h_res_eq : ∫⁻ p in R m, f p ∂ν =
          ∫⁻ p in boxExhaustion B T m, (R m).indicator f p ∂ν := by
        rw [← lintegral_indicator (hR_meas m),
          ← lintegral_indicator (isOpen_boxExhaustion hB hT_o m).measurableSet]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ R m
        · simp [hp, hR_V hp]
        · by_cases hpV : p ∈ boxExhaustion B T m <;> simp [hp, hpV]
      have h_step1 : ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
            (R m).indicator f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m) =
          ∫⁻ α, (S m).indicator (fun α ↦ ENNReal.ofReal (h₀ m α (b₀ α)) *
            ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, (R m).indicator f (ζ, α) *
              ENNReal.ofReal ((h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) ∂volume) α ∂(μ₀ m) := by
        refine lintegral_congr fun α ↦ ?_
        let Vα : Set ℂ := {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m}
        let Wα : Set ℂ := {ζ : ℂ | (ζ, α) ∈ W}
        have hVα : MeasurableSet Vα :=
          (isOpen_boxExhaustion hB hT_o m).measurableSet.preimage measurable_prodMk_right
        have hWα : MeasurableSet Wα := hW.measurableSet.preimage measurable_prodMk_right
        by_cases hαS : α ∈ S m
        · rw [indicator_of_mem hαS]
          rcases (hh₀_nn m α (b₀ α)).eq_or_lt with hb0 | hbpos
          · rw [← hb0, ENNReal.ofReal_zero, zero_mul]
            refine (setLIntegral_congr_fun hVα (g := fun _ ↦ 0) fun ζ _ ↦ ?_).trans (by simp)
            by_cases hζR : (ζ, α) ∈ R m
            · obtain ⟨j, hj, hzj, hαcomp⟩ := by
                simpa only [R, mem_reachDom_iff] using hζR
              have h0_val := (slice_harmonic_pos_or_zero_along_compTrans hB hB_conn (hh₀_dich m α)
                m j hj hαcomp).1 hb0.symm hzj
              simp [h0_val]
            · simp [hζR]
          · have hm_slice : Measurable (fun ζ : ℂ ↦ (R m).indicator f (ζ, α) *
                ENNReal.ofReal ((h₀ m α (b₀ α))⁻¹ * h₀ m α ζ)) :=
              ((hf.indicator (hR_meas m)).comp measurable_prodMk_right).mul
                ((measurable_const.mul ((hh₀_meas m).comp measurable_prodMk_right)).ennreal_ofReal)
            change ∫⁻ ζ in Vα, _ ∂volume = ENNReal.ofReal (h₀ m α (b₀ α)) * ∫⁻ ζ in Wα, _ ∂volume
            rw [← lintegral_const_mul _ hm_slice, ← lintegral_indicator hVα,
              ← lintegral_indicator hWα]
            refine lintegral_congr fun ζ ↦ ?_
            by_cases hζR : (ζ, α) ∈ R m
            · have hζV : ζ ∈ Vα := hR_V hζR
              have hζW : ζ ∈ Wα := hV_sub m hζV
              rw [indicator_of_mem hζV, indicator_of_mem hζW, indicator_of_mem hζR,
                mul_left_comm, ← ENNReal.ofReal_mul hbpos.le, mul_inv_cancel_left₀ hbpos.ne']
            · have h0 : (R m).indicator f (ζ, α) = 0 := indicator_of_notMem hζR f
              by_cases hζV : ζ ∈ Vα
              · rw [indicator_of_mem hζV, indicator_of_mem (show ζ ∈ Wα from hV_sub m hζV), h0]
                simp
              · rw [indicator_of_notMem hζV]
                by_cases hζW : ζ ∈ Wα
                · rw [indicator_of_mem hζW, h0]; simp
                · rw [indicator_of_notMem hζW]
        · rw [indicator_of_notMem hαS]
          refine (setLIntegral_congr_fun hVα (g := fun _ ↦ 0) fun ζ _ ↦ ?_).trans (by simp)
          have hnotR : (ζ, α) ∉ R m := fun hR_mem ↦ by
            obtain ⟨j, _, -, hαcomp⟩ := by
              simpa only [R, mem_reachDom_iff] using hR_mem
            exact hαS (mem_normSliceSet_iff.mpr (compTrans_subset m m j hαcomp).1)
          have h0 : (R m).indicator f (ζ, α) = 0 := indicator_of_notMem hnotR f
          rw [h0, zero_mul]
      have hm_inner : Measurable (fun α ↦ ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
          (R m).indicator f (ζ, α) * ENNReal.ofReal ((h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) ∂volume) := by
        rw [show (fun α ↦ ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
              (R m).indicator f (ζ, α) * ENNReal.ofReal ((h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) ∂volume) =
            fun α ↦ ∫⁻ ζ, W.indicator (fun p : ℂ × ℂ ↦ (R m).indicator f p *
              ENNReal.ofReal ((h₀ m p.2 (b₀ p.2))⁻¹ * h₀ m p.2 p.1)) (ζ, α) ∂volume by
          ext α
          have hWα : MeasurableSet {ζ : ℂ | (ζ, α) ∈ W} :=
            hW.measurableSet.preimage measurable_prodMk_right
          rw [← lintegral_indicator hWα]
          exact lintegral_congr fun ζ ↦ by by_cases hζ : (ζ, α) ∈ W <;> simp [hζ]]
        exact Measurable.lintegral_prod_left' (((hf.indicator (hR_meas m)).mul
          ((((hh₀_meas m).comp (hb₀_meas.prodMk measurable_id)).comp measurable_snd).inv.mul
            (hh₀_meas m)).ennreal_ofReal).indicator hW.measurableSet)
      have hb₀_enn_meas : Measurable (fun α ↦ ENNReal.ofReal (h₀ m α (b₀ α))) :=
        ((hh₀_meas m).comp (hb₀_meas.prodMk measurable_id)).ennreal_ofReal
      have h_wd := lintegral_withDensity_eq_lintegral_mul ((μ₀ m).restrict (S m))
        hb₀_enn_meas hm_inner
      simp only [Pi.mul_apply] at h_wd
      rw [h_res_eq, hh₀_lint m ((R m).indicator f) (hf.indicator (hR_meas m)), h_step1,
        lintegral_indicator (hS_meas m), ← h_wd,
        ← normTransMeasure_def μ₀ h₀ B T T_dom b₀ m, ← hμ_restrict_S m]
      have hae_S : ∀ᵐ α ∂(μ.restrict (S m)),
          (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, (R m).indicator f (ζ, α) *
            ENNReal.ofReal ((h₀ m α (b₀ α))⁻¹ * h₀ m α ζ) ∂volume) =
          (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
            (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) := by
        have hN_ae : ∀ᵐ α ∂μ, α ∉ N_bad := (ae_iff (p := (· ∉ N_bad))).mpr (by simpa using hN_null)
        filter_upwards [ae_restrict_mem (hS_meas m), ae_restrict_of_ae hN_ae] with
          α hαS hαnotN
        have hWα : MeasurableSet {ζ : ℂ | (ζ, α) ∈ W} :=
          hW.measurableSet.preimage measurable_prodMk_right
        refine setLIntegral_congr_fun hWα fun ζ _ ↦ ?_
        by_cases hζR : (ζ, α) ∈ R m
        · rw [hh_eq_reach α (mem_normSliceSet_iff.mp hαS).1 hαnotN m ζ hζR]
        · simp [hζR]
      rw [lintegral_congr_ae hae_S, ← lintegral_indicator (hS_meas m)]
      refine lintegral_congr fun α ↦ ?_
      by_cases hαS : α ∈ S m
      · rw [indicator_of_mem hαS]
      · rw [indicator_of_notMem hαS]; symm
        have hWα : MeasurableSet {ζ : ℂ | (ζ, α) ∈ W} :=
          hW.measurableSet.preimage measurable_prodMk_right
        refine (setLIntegral_congr_fun hWα (g := fun _ ↦ 0) fun ζ _ ↦ ?_).trans (by simp)
        have hnotR : (ζ, α) ∉ R m := fun hR_mem ↦ by
          obtain ⟨j, _, -, hαcomp⟩ := by
            simpa only [R, mem_reachDom_iff] using hR_mem
          exact hαS (mem_normSliceSet_iff.mpr (compTrans_subset m m j hαcomp).1)
        simp [hnotR]
    have hR_compl_eq : {q : ℂ × ℂ | q ∈ W ∧ q.2 ∈ T_dom}ᶜ = Wᶜ ∪ {q : ℂ × ℂ | q.2 ∉ T_dom} := by
      ext q; simp; tauto
    have hR_compl : ν (⋃ m : ℕ, R m)ᶜ = 0 := by
      rw [hR_cov, hR_compl_eq]; exact measure_union_null hνW hνT
    have h_lhs : (⨆ m : ℕ, ∫⁻ p in R m, f p ∂ν) = ∫⁻ p, f p ∂ν := by
      have h1 : ∀ m, ∫⁻ p in R m, f p ∂ν = ∫⁻ p, (R m).indicator f p ∂ν :=
        fun m ↦ Eq.symm (lintegral_indicator (hR_meas m) f)
      simp_rw [h1]
      rw [← lintegral_iSup (fun m ↦ hf.indicator (hR_meas m))
        (fun _ _ hm p ↦ Set.indicator_le_indicator_of_subset (hR_mono hm) (fun _ ↦ zero_le) p)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hR_compl] with p hp
      obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (by simpa using hp)
      exact le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ f p)
        ((indicator_of_mem hm₀ f).symm.trans_le (le_iSup (fun m ↦ (R m).indicator f p) m₀))
    have hm_outer : ∀ m : ℕ, Measurable (fun α : ℂ ↦ ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
        (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) := fun m ↦ by
      rw [show (fun α ↦ ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
            (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) =
          fun α ↦ ∫⁻ ζ, W.indicator (fun p : ℂ × ℂ ↦
            (R m).indicator f p * ENNReal.ofReal (h p.2 p.1)) (ζ, α) ∂volume by
        ext α
        have hWα : MeasurableSet {ζ : ℂ | (ζ, α) ∈ W} :=
          hW.measurableSet.preimage measurable_prodMk_right
        rw [← lintegral_indicator hWα]
        exact lintegral_congr fun ζ ↦ by by_cases hζ : (ζ, α) ∈ W <;> simp [hζ]]
      exact Measurable.lintegral_prod_left'
        (((hf.indicator (hR_meas m)).mul hh_meas.ennreal_ofReal).indicator hW.measurableSet)
    have h_mono_outer : Monotone (fun m (α : ℂ) ↦ ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
        (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) := fun _ _ hm α ↦
      setLIntegral_mono' (hW.measurableSet.preimage measurable_prodMk_right :
          MeasurableSet {ζ : ℂ | (ζ, α) ∈ W})
        fun ζ _ ↦ mul_le_mul_left (Set.indicator_le_indicator_of_subset (hR_mono hm)
          (fun _ ↦ zero_le) (ζ, α)) _
    have h_rhs : (⨆ m : ℕ, ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W},
          (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ := by
      rw [← lintegral_iSup hm_outer h_mono_outer]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμ_compl] with α hαT
      have hαT' : α ∈ T_dom := by simpa using hαT
      have hm_inner_w : ∀ m : ℕ, Measurable (fun ζ : ℂ ↦
          (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ)) := fun m ↦
        ((hf.indicator (hR_meas m)).comp measurable_prodMk_right).mul
          ((hh_meas.comp measurable_prodMk_right).ennreal_ofReal)
      have h_mono_w : Monotone (fun m (ζ : ℂ) ↦
          (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ)) := fun _ _ hm ζ ↦
        mul_le_mul_left (Set.indicator_le_indicator_of_subset (hR_mono hm)
          (fun _ ↦ zero_le) (ζ, α)) _
      rw [← lintegral_iSup hm_inner_w h_mono_w]
      refine setLIntegral_congr_fun
        (hW.measurableSet.preimage measurable_prodMk_right :
          MeasurableSet {ζ : ℂ | (ζ, α) ∈ W}) fun ζ hζW ↦ ?_
      obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp
        (show (ζ, α) ∈ ⋃ m : ℕ, R m from hR_cov.symm ▸ ⟨hζW, hαT'⟩)
      exact le_antisymm (iSup_le fun m ↦ mul_le_mul_left (Set.indicator_le_self _ f _) _)
        ((by rw [indicator_of_mem hm₀] : f (ζ, α) * ENNReal.ofReal (h α ζ) =
            (R m₀).indicator f (ζ, α) * ENNReal.ofReal (h α ζ)).trans_le
          (le_iSup (fun m ↦ (R m).indicator f (ζ, α) * ENNReal.ofReal (h α ζ)) m₀))
    rw [← h_lhs, ← h_rhs]; exact iSup_congr hR_lint_m
  refine ⟨h_lint, fun g hg ↦ ?_⟩
  rw [integral_eq_of_fiberwise_harmonic_disintegration hW hh_meas hh_nn h_lint g hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  exact setIntegral_congr_fun
    (hW.measurableSet.preimage measurable_prodMk_right :
      MeasurableSet {ζ : ℂ | (ζ, α) ∈ W}) fun ζ _ ↦ mul_comm _ _

/-- **Global existence of varying-basepoint leafwise harmonic disintegrations**.
Let `W ⊆ ℂ × ℂ` be open with preconnected horizontal slices `{ζ : ℂ | (ζ, α) ∈ W}` for `α ∈ T_dom`,
a measurable basepoint section `b₀ : ℂ → ℂ` with `(b₀ α, α) ∈ W` on `T_dom`, and a Borel measure
`ν` on `ℂ × ℂ` that is finite on compact subsets of `W`, supported on `W ∩ (ℂ ×ˢ T_dom)`, and
weakly `ℂ`-slice harmonic (`∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0`). Then there exist a `σ`-finite
transversal Borel measure `μ` supported on `T_dom` (which is finite on compact subsets of `T_dom`
whenever `b₀` is continuous on `T_dom`) and a jointly measurable family `h : ℂ → ℂ → ℝ` vanishing
outside `W`, harmonic and strictly positive on `{ζ | (ζ, α) ∈ W}` for `α ∈ T_dom`, normalized by
`h α (b₀ α) = 1` on `T_dom`, and disintegrating `ν`. -/
theorem exists_flowBox_harmonic_disintegration_varying {W : Set (ℂ × ℂ)} {T_dom : Set ℂ}
    (hW : IsOpen W) (hT : MeasurableSet T_dom)
    (hW_conn : ∀ α ∈ T_dom, IsPreconnected {ζ : ℂ | (ζ, α) ∈ W})
    {b₀ : ℂ → ℂ} (hb₀_meas : Measurable b₀) (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W)
    (ν : Measure (ℂ × ℂ)) (hν_comp : ∀ K : Set (ℂ × ℂ), IsCompact K → K ⊆ W → ν K < ⊤)
    (hνW : ν Wᶜ = 0) (hνT : ν {q : ℂ × ℂ | q.2 ∉ T_dom} = 0)
    (h_harm : ∀ ψ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) χ →
      HasCompactSupport ψ → HasCompactSupport χ → tsupport ψ ×ˢ tsupport χ ⊆ W →
      ∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0) :
    ∃ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ),
      SigmaFinite μ ∧ μ T_domᶜ = 0 ∧
      (ContinuousOn b₀ T_dom → ∀ K : Set ℂ, IsCompact K → K ⊆ T_dom → μ K < ⊤) ∧
      Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) ∧
      (∀ α ζ : ℂ, 0 ≤ h α ζ) ∧
      (∀ α ζ : ℂ, (ζ, α) ∉ W → h α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h α) {ζ : ℂ | (ζ, α) ∈ W}) ∧
      (∀ α ∈ T_dom, ∀ ζ, (ζ, α) ∈ W → 0 < h α ζ) ∧
      (∀ α ∈ T_dom, h α (b₀ α) = 1) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) ∧
      (∀ g : ℂ × ℂ → ℝ, Integrable g ν → ∫ p, g p ∂ν =
        ∫ α, (∫ ζ in {ζ : ℂ | (ζ, α) ∈ W}, g (ζ, α) * h α ζ ∂volume) ∂μ) := by
  classical
  obtain ⟨B, T, BH, TH, c, r, K, h_open, hK, h_sub_BT, h_cov, hr_pos, h_margin, hB_conn, hT_ne⟩ :=
    exists_countable_open_box_cover hW
  have hB : ∀ j, IsOpen (B j) := fun j ↦ (h_open j).1
  have hT_o : ∀ j, IsOpen (T j) := fun j ↦ (h_open j).2.1
  have hBT_sub : ∀ j, B j ×ˢ T j ⊆ W := fun j ↦ (hK j).2.2.trans (hK j).2.1
  have hBT_cov : (⋃ j, B j ×ˢ T j) = W := Subset.antisymm (iUnion_subset hBT_sub)
    (h_cov ▸ iUnion_mono fun j ↦ prod_mono (h_sub_BT j).1 (h_sub_BT j).2)
  obtain ⟨hV_lt, μ₀, h₀, hμ₀_fin, hh₀_meas, hh₀_nn, -, hh₀_harm, hh₀_dich, hh₀_lint⟩ :=
    exists_finite_exhaustion_disintegration hB hT_o hK ν hν_comp h_harm
  have hμ_norm_compat := normTransMeasure_compat hB hT_o hT hb₀_meas hB_conn hT_ne hμ₀_fin
    hh₀_meas hh₀_nn hh₀_harm hh₀_dich hh₀_lint
  obtain ⟨hμ_restrict_S, hμ_compl, hμ_sig, hμ_comp⟩ := gluedTransMeasure_props hB hT_o
    (fun j ↦ (h_open j).2.2.1) (fun j ↦ (h_open j).2.2.2) hT hb₀_meas hb₀ h_sub_BT h_cov hBT_cov
    hr_pos h_margin hV_lt hμ₀_fin hh₀_meas hh₀_nn hh₀_harm hh₀_lint hμ_norm_compat
  obtain ⟨N_bad, h, -, -, hN_null, hh_meas, hh_nn, hh_out, hh_harm, hh_pos, hh_norm, hh_reach⟩ :=
    exists_glued_harmonic_density hW hB hT_o hT hb₀_meas hb₀ hBT_sub hBT_cov hW_conn hB_conn
      hT_ne hμ₀_fin hh₀_meas hh₀_nn hh₀_harm hh₀_dich hh₀_lint hμ_restrict_S
  obtain ⟨hh_lint, hh_int⟩ := glued_density_lintegral hW hB hT_o hT hb₀_meas hb₀ hBT_sub
    hBT_cov hW_conn (fun j h' ↦ (hB_conn j h').1) hνW hνT hh₀_meas hh₀_nn hh₀_dich hh₀_lint
    hμ_compl hμ_restrict_S hN_null hh_meas hh_nn
    (fun α hαT hαN m ζ hζR ↦ (hh_reach α hαT hαN m ζ hζR).2.2)
  exact ⟨gluedTransMeasure μ₀ h₀ B T T_dom b₀, h, hμ_sig, hμ_compl, hμ_comp, hh_meas, hh_nn,
    hh_out, hh_harm, hh_pos, hh_norm, hh_lint, hh_int⟩

end Papers.arxiv_2011_05909
end
