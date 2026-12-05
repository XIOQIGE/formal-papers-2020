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

public import Papers.arxiv_2011_05909.LeafPullback

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Global Leafwise Pullback Measure, Shift Invariances, and Strip Mass Formula

This module glues the local leafwise harmonic pullback measures `harmPullbackMeasure` across the
universal covering domain `leafParamDom lam ⊆ ℂ × ℂ`, completely under standard Lean axioms:

1. `leafParamDom`, open preconnected horizontal slices `{ζ | (ζ, α) ∈ leafParamDom lam}`, the
   sheet cover `sheetPB (lam : ℂ) : ℤ × Bool → PartialBiholomorphism`, and the measurable partition
   `sheetTile`.
2. Overlap compatibility (`harmPullbackMeasure_restrict_overlap`) and the glued global measure
   `globalPullbackMeasure lam T`, finite on compacts inside `ℂ × ℂ` and weakly `ℂ`-slice harmonic
   on `leafParamDom lam` (`integral_laplacian_mul_globalPullbackMeasure_eq_zero`).
3. Deck-transformation invariance (`deckShift`, `globalPullbackMeasure_map_deckShift`) and
   horizontal-shift monodromy pushforward (`horizShift`,
   `globalPullbackMeasure_currentPushforwardCLE_monodromy`).
4. Fundamental-strip Kähler mass identity (`kahlerMass_eq_lintegral_strip`) over
   `Re ζ ∈ [2 k₀ π, 2 k₀ π + 2π)` for all `λ ∈ ℝ*`, `k₀ ∈ ℤ`, and `NoSeparatrixMass` currents.
-/

public section
noncomputable section

open Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Manifold

namespace Papers.arxiv_2011_05909

/-! ### 1. Global Leaf Domain, Sheet Cover, and Measurable Partition -/

/-- Global leaf parameter domain `{(ζ, α) ∈ ℂ × ℂ* : ψ_α(ζ) ∈ 𝔻²}`. -/
@[expose] def leafParamDom (lam : ℝ) : Set (ℂ × ℂ) :=
  {q | q.2 ≠ 0 ∧ leafParam (lam : ℂ) q.2 q.1 ∈ unitBidisc}

lemma leafParamDom_def (lam : ℝ) :
    leafParamDom lam = {q | q.2 ≠ 0 ∧ leafParam (lam : ℂ) q.2 q.1 ∈ unitBidisc} := by rfl

@[simp, grind =] lemma mem_leafParamDom_iff {lam : ℝ} {q : ℂ × ℂ} :
    q ∈ leafParamDom lam ↔ q.2 ≠ 0 ∧ leafParam (lam : ℂ) q.2 q.1 ∈ unitBidisc := Iff.rfl

theorem isOpen_leafParamDom (lam : ℝ) : IsOpen (leafParamDom lam) :=
  (isOpen_compl_singleton.preimage continuous_snd).inter
    (isOpen_unitBidisc.preimage (differentiable_coveringMap (lam : ℂ)).continuous)

theorem convex_leafParamDom_slice {lam : ℝ} (hlam : lam ≠ 0) (α : ℂ) :
    Convex ℝ {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} := by
  by_cases hα : α = 0
  · subst hα
    have heq : {ζ : ℂ | (ζ, (0 : ℂ)) ∈ leafParamDom lam} = ∅ := by ext ζ; simp
    rw [heq]; exact convex_empty
  · rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have heq : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} =
          Complex.imCLM ⁻¹' Set.Ioo 0 (Real.log ‖α‖ / lam) := by
        ext ζ
        simp only [Set.mem_ofPred_eq, mem_leafParamDom_iff, mem_preimage, Complex.imCLM_apply,
          Set.mem_Ioo, and_iff_right hα]
        conv_lhs => rw [← Complex.re_add_im ζ]
        exact leafParam_mem_unitBidisc_iff_of_neg hneg hα ζ.re ζ.im
      rw [heq]
      exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
    · have heq : {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} =
          Complex.imCLM ⁻¹' Set.Ioi (posLog ‖α‖ / lam) := by
        ext ζ
        simp only [Set.mem_ofPred_eq, mem_leafParamDom_iff, mem_preimage, Complex.imCLM_apply,
          Set.mem_Ioi, and_iff_right hα]
        conv_lhs => rw [← Complex.re_add_im ζ]
        exact leafParam_mem_unitBidisc_iff_of_pos hpos hα ζ.re ζ.im
      rw [heq]
      exact (convex_Ioi _).linear_preimage Complex.imCLM.toLinearMap

theorem isPreconnected_leafParamDom_slice {lam : ℝ} (hlam : lam ≠ 0) (α : ℂ) :
    IsPreconnected {ζ : ℂ | (ζ, α) ∈ leafParamDom lam} :=
  (convex_leafParamDom_slice hlam α).isPreconnected

/-- Open interval on `Re ζ` covered by sheet index `i : ℤ × Bool`. -/
def sheetCovInterval : ℤ × Bool → Set ℂ
  | (k, false) => {ζ | ζ.re ∈ Set.Ioo (2 * (k : ℝ) * Real.pi - Real.pi)
      (2 * (k : ℝ) * Real.pi + Real.pi)}
  | (k, true) => {ζ | ζ.re ∈ Set.Ioo (2 * (k : ℝ) * Real.pi)
      (2 * (k : ℝ) * Real.pi + 2 * Real.pi)}

lemma isOpen_sheetCovInterval (i : ℤ × Bool) : IsOpen (sheetCovInterval i) := by
  rcases i with ⟨k, b⟩; cases b <;> exact isOpen_Ioo.preimage Complex.continuous_re

lemma iUnion_sheetCovInterval : (⋃ i : ℤ × Bool, sheetCovInterval i) = Set.univ := by
  refine Set.eq_univ_of_forall fun ζ ↦ Set.mem_iUnion.mpr ?_
  set k := ⌊ζ.re / (2 * Real.pi)⌋
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_le : 2 * (k : ℝ) * Real.pi ≤ ζ.re := by
    have := Int.floor_le (ζ.re / (2 * Real.pi)); rw [le_div_iff₀ hpi] at this; linarith
  have hk_lt : ζ.re < 2 * (k : ℝ) * Real.pi + 2 * Real.pi := by
    have := Int.lt_floor_add_one (ζ.re / (2 * Real.pi)); rw [div_lt_iff₀ hpi] at this; linarith
  by_cases hmid : ζ.re < 2 * (k : ℝ) * Real.pi + Real.pi
  · exact ⟨(k, false), ⟨by linarith [Real.pi_pos], hmid⟩⟩
  · push Not at hmid; exact ⟨(k, true), ⟨by linarith [Real.pi_pos], hk_lt⟩⟩

/-- Biholomorphic sheet cover of `leafParamDom lam` indexed by `ℤ × Bool`. -/
noncomputable def sheetPB (lam : ℂ) :
    ℤ × Bool → Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace
  | (k, false) => negSlitPartialBiholomorphism lam k 1
  | (k, true) => slitPartialBiholomorphism lam k 1

@[simp] lemma sheetPB_apply (lam : ℂ) (i : ℤ × Bool) (q : ℂ × ℂ) :
    sheetPB lam i q = coveringMap lam q := by
  rcases i with ⟨k, b⟩; cases b <;> simp [sheetPB]

lemma sheetPB_source_eq (lam : ℝ) (i : ℤ × Bool) :
    (sheetPB (lam : ℂ) i).source = (sheetCovInterval i ×ˢ Set.univ) ∩ leafParamDom lam := by
  rcases i with ⟨k, b⟩
  cases b <;> ext q <;>
    simp only [sheetPB, negSlitPartialBiholomorphism_source, slitPartialBiholomorphism_source,
      mem_negSlitParamDom_iff, mem_slitParamDom_iff, mem_inter_iff, mem_prod, mem_univ, and_true,
      sheetCovInterval, mem_ofPred_eq, mem_leafParamDom_iff, unitBidisc_def]

lemma sheetPB_source_subset (lam : ℝ) (i : ℤ × Bool) :
    (sheetPB (lam : ℂ) i).source ⊆ leafParamDom lam := by
  rw [sheetPB_source_eq]; exact inter_subset_right

@[simp] lemma sheetPB_target_false (lam : ℂ) (k : ℤ) :
    (sheetPB lam (k, false)).target = negSlitBidisc 1 := by simp [sheetPB]

@[simp] lemma sheetPB_target_true (lam : ℂ) (k : ℤ) :
    (sheetPB lam (k, true)).target = slitBidisc 1 := by simp [sheetPB]

lemma sheetPB_target_subset (lam : ℂ) (i : ℤ × Bool) :
    (sheetPB lam i).target ⊆ puncturedBidisc := by
  rcases i with ⟨k, b⟩; cases b <;> intro p hp
  · simp only [sheetPB, negSlitPartialBiholomorphism_target, mem_negSlitBidisc_iff] at hp
    exact ⟨hp.1, fun h0 ↦ hp.2.2 (h0 ▸ wCoord_zero)⟩
  · simp only [sheetPB, slitPartialBiholomorphism_target, mem_slitBidisc_iff] at hp
    exact ⟨hp.1, fun h0 ↦ hp.2.2 (h0 ▸ wCoord_zero)⟩

theorem iUnion_sheetPB_source (lam : ℝ) :
    (⋃ i : ℤ × Bool, (sheetPB (lam : ℂ) i).source) = leafParamDom lam := by
  refine Subset.antisymm (iUnion_subset (sheetPB_source_subset lam)) fun q hq ↦ ?_
  have hmem : q.1 ∈ ⋃ i : ℤ × Bool, sheetCovInterval i := iUnion_sheetCovInterval.symm ▸ mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact mem_iUnion.mpr ⟨i, (sheetPB_source_eq lam i).symm ▸ ⟨⟨hi, mem_univ _⟩, hq⟩⟩

/-- Disjoint measurable tiling of `ℂ × ℂ` subordinate to the sheet cover `sheetPB`. -/
def sheetTile : ℤ × Bool → Set (ℂ × ℂ)
  | (k, false) => {q | q.1.re ∈ Set.Ico (2 * (k : ℝ) * Real.pi - Real.pi / 2)
      (2 * (k : ℝ) * Real.pi + Real.pi / 2)}
  | (k, true) => {q | q.1.re ∈ Set.Ico (2 * (k : ℝ) * Real.pi + Real.pi / 2)
      (2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2)}

lemma measurableSet_sheetTile (i : ℤ × Bool) : MeasurableSet (sheetTile i) := by
  have hm : Measurable (fun q : ℂ × ℂ ↦ q.1.re) :=
    (Complex.continuous_re.comp continuous_fst).measurable
  rcases i with ⟨k, b⟩; cases b <;> exact measurableSet_Ico.preimage hm

private lemma sheetTile_subset_period (k : ℤ) (b : Bool) :
    sheetTile (k, b) ⊆ {q : ℂ × ℂ | q.1.re ∈ Set.Ico
      (2 * (k : ℝ) * Real.pi - Real.pi / 2) (2 * ((k + 1 : ℤ) : ℝ) * Real.pi - Real.pi / 2)} := by
  have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  cases b <;> intro q hq
  · exact ⟨hq.1, by rw [hk1]; nlinarith [Real.pi_pos, hq.2]⟩
  · exact ⟨by linarith [Real.pi_pos, hq.1], by rw [hk1]; nlinarith [Real.pi_pos, hq.2]⟩

theorem pairwise_disjoint_sheetTile : Pairwise (Disjoint on sheetTile) := by
  rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hne
  dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro q hq₁ hq₂
  by_cases hk : k₁ = k₂
  · subst hk; cases b₁ <;> cases b₂
    · exact hne rfl
    · exact absurd hq₂.1 (not_le.mpr hq₁.2)
    · exact absurd hq₁.1 (not_le.mpr hq₂.2)
    · exact hne rfl
  · have hp₁ := sheetTile_subset_period k₁ b₁ hq₁
    have hp₂ := sheetTile_subset_period k₂ b₂ hq₂
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk1 : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := Int.cast_le.mpr (Int.add_one_le_iff.mpr hlt)
      nlinarith [Real.pi_pos, hp₁.2, hp₂.1]
    · have hk1 : ((k₂ + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := Int.cast_le.mpr (Int.add_one_le_iff.mpr hgt)
      nlinarith [Real.pi_pos, hp₂.2, hp₁.1]

theorem iUnion_sheetTile : (⋃ i : ℤ × Bool, sheetTile i) = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ Set.mem_iUnion.mpr ?_
  set k := ⌊(q.1.re + Real.pi / 2) / (2 * Real.pi)⌋
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_le : 2 * (k : ℝ) * Real.pi - Real.pi / 2 ≤ q.1.re := by
    have := Int.floor_le ((q.1.re + Real.pi / 2) / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at this; linarith
  have hk_lt : q.1.re < 2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2 := by
    have := Int.lt_floor_add_one ((q.1.re + Real.pi / 2) / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at this; linarith
  by_cases hmid : q.1.re < 2 * (k : ℝ) * Real.pi + Real.pi / 2
  · exact ⟨(k, false), ⟨hk_le, hmid⟩⟩
  · push Not at hmid; exact ⟨(k, true), ⟨hmid, hk_lt⟩⟩

lemma sheetTile_inter_leafParamDom_subset_source (lam : ℝ) (i : ℤ × Bool) :
    sheetTile i ∩ leafParamDom lam ⊆ (sheetPB (lam : ℂ) i).source := by
  intro q ⟨hq_tile, hq_dom⟩
  rw [sheetPB_source_eq]
  refine ⟨⟨?_, mem_univ _⟩, hq_dom⟩
  rcases i with ⟨k, b⟩; cases b <;> exact ⟨by linarith [Real.pi_pos, hq_tile.1],
    by linarith [Real.pi_pos, hq_tile.2]⟩

/-! ### 2. Overlap Compatibility and Global Pullback Measure -/

/-- Any two local pullback measures along partial biholomorphisms restricting `coveringMap lam`
agree on their source overlap. -/
theorem harmPullbackMeasure_restrict_overlap (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (P₁ P₂ : Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace)
    (hP₁ : ∀ q ∈ P₁.source, P₁ q = coveringMap (lam : ℂ) q)
    (hP₂ : ∀ q ∈ P₂.source, P₂ q = coveringMap (lam : ℂ) q) :
    (harmPullbackMeasure T P₁).restrict (P₁.source ∩ P₂.source) =
      (harmPullbackMeasure T P₂).restrict (P₁.source ∩ P₂.source) := by
  let W := P₁.source ∩ P₂.source
  have hW_meas : MeasurableSet W := (P₁.open_source.inter P₂.open_source).measurableSet
  let μ_z := posCovectorMeasure T zCoordCLM
  have hmap_eq : ((μ_z.restrict P₁.target).map (symmMeas P₁)).restrict W =
      ((μ_z.restrict P₂.target).map (symmMeas P₂)).restrict W := by
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
      Measure.map_apply (measurable_symmMeas P₁) (hE.inter hW_meas),
      Measure.map_apply (measurable_symmMeas P₂) (hE.inter hW_meas),
      Measure.restrict_apply ((measurable_symmMeas P₁) (hE.inter hW_meas)),
      Measure.restrict_apply ((measurable_symmMeas P₂) (hE.inter hW_meas))]
    congr 1; ext p; constructor
    · rintro ⟨⟨hpE, hpW⟩, hp1t⟩
      set q := symmMeas P₁ p
      have hq1 : q ∈ P₁.source := symmMeas_mapsTo_source P₁ hp1t
      have hPq1 : P₁ q = p := by
        dsimp only [q]; rw [symmMeas_apply_of_mem P₁ hp1t, P₁.right_inv hp1t]
      have hPq2 : P₂ q = p := (hP₂ q hpW.2).trans ((hP₁ q hq1).symm.trans hPq1)
      have hp2t : p ∈ P₂.target := hPq2 ▸ P₂.map_source hpW.2
      have hsymm2 : symmMeas P₂ p = q := by
        rw [symmMeas_apply_of_mem P₂ hp2t, ← hPq2, P₂.left_inv hpW.2]
      exact ⟨by rw [mem_preimage, hsymm2]; exact ⟨hpE, hpW⟩, hp2t⟩
    · rintro ⟨⟨hpE, hpW⟩, hp2t⟩
      set q := symmMeas P₂ p
      have hq2 : q ∈ P₂.source := symmMeas_mapsTo_source P₂ hp2t
      have hPq2 : P₂ q = p := by
        dsimp only [q]; rw [symmMeas_apply_of_mem P₂ hp2t, P₂.right_inv hp2t]
      have hPq1 : P₁ q = p := (hP₁ q hpW.1).trans ((hP₂ q hq2).symm.trans hPq2)
      have hp1t : p ∈ P₁.target := hPq1 ▸ P₁.map_source hpW.1
      have hsymm1 : symmMeas P₁ p = q := by
        rw [symmMeas_apply_of_mem P₁ hp1t, ← hPq1, P₁.left_inv hpW.1]
      exact ⟨by rw [mem_preimage, hsymm1]; exact ⟨hpE, hpW⟩, hp1t⟩
  rw [harmPullbackMeasure_def, harmPullbackMeasure_def]
  change (((μ_z.restrict P₁.target).map (symmMeas P₁)).withDensity _).restrict W =
    (((μ_z.restrict P₂.target).map (symmMeas P₂)).withDensity _).restrict W
  rw [restrict_withDensity hW_meas, restrict_withDensity hW_meas, hmap_eq]

/-- Global leafwise harmonic pullback measure `ν_T` on `ℂ × ℂ` supported on `leafParamDom lam`. -/
def globalPullbackMeasure (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) : Measure (ℂ × ℂ) :=
  Measure.sum fun i : ℤ × Bool ↦
    (harmPullbackMeasure T (sheetPB (lam : ℂ) i)).restrict (sheetTile i)

lemma globalPullbackMeasure_def (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    globalPullbackMeasure lam T = Measure.sum fun i : ℤ × Bool ↦
      (harmPullbackMeasure T (sheetPB (lam : ℂ) i)).restrict (sheetTile i) := by rfl

/-- On each open sheet domain `(sheetPB (lam : ℂ) j).source`, `globalPullbackMeasure lam T`
restricts to `harmPullbackMeasure T (sheetPB (lam : ℂ) j)`. -/
theorem globalPullbackMeasure_restrict_sheetPB (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (j : ℤ × Bool) :
    (globalPullbackMeasure lam T).restrict (sheetPB (lam : ℂ) j).source =
      harmPullbackMeasure T (sheetPB (lam : ℂ) j) := by
  let Pj := sheetPB (lam : ℂ) j
  ext E hE
  rw [Measure.restrict_apply hE, globalPullbackMeasure_def,
    Measure.sum_apply _ (hE.inter Pj.open_source.measurableSet)]
  have hterm : ∀ i : ℤ × Bool,
      (harmPullbackMeasure T (sheetPB (lam : ℂ) i)).restrict (sheetTile i) (E ∩ Pj.source) =
        harmPullbackMeasure T Pj (E ∩ Pj.source ∩ sheetTile i) := fun i ↦ by
    let Pi := sheetPB (lam : ℂ) i
    have hmeas_i : MeasurableSet (E ∩ Pj.source ∩ sheetTile i) :=
      (hE.inter Pj.open_source.measurableSet).inter (measurableSet_sheetTile i)
    have hnull : harmPullbackMeasure T Pi ((E ∩ Pj.source ∩ sheetTile i) \ Pi.source) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (harmPullbackMeasure_compl T Pi)
    have hov := congrArg (fun m : Measure (ℂ × ℂ) ↦ m (E ∩ Pj.source ∩ sheetTile i ∩ Pi.source))
      (harmPullbackMeasure_restrict_overlap lam T Pi Pj
        (fun q _ ↦ sheetPB_apply (lam : ℂ) i q) (fun q _ ↦ sheetPB_apply (lam : ℂ) j q))
    have hmeas_ov : MeasurableSet (E ∩ Pj.source ∩ sheetTile i ∩ Pi.source) :=
      hmeas_i.inter Pi.open_source.measurableSet
    have hsub_ov : E ∩ Pj.source ∩ sheetTile i ∩ Pi.source ⊆ Pi.source ∩ Pj.source :=
      fun _ h ↦ ⟨h.2, h.1.1.2⟩
    rw [Measure.restrict_apply hmeas_ov, Measure.restrict_apply hmeas_ov,
      inter_eq_left.mpr hsub_ov] at hov
    have hset_eq : E ∩ Pj.source ∩ sheetTile i ∩ Pi.source = E ∩ Pj.source ∩ sheetTile i := by
      ext q; refine ⟨fun h ↦ h.1, fun h ↦ And.intro h ?_⟩
      exact sheetTile_inter_leafParamDom_subset_source lam i
        ⟨h.2, sheetPB_source_subset lam j h.1.2⟩
    have hdisj_Pi : Disjoint ((E ∩ Pj.source ∩ sheetTile i) ∩ Pi.source)
        ((E ∩ Pj.source ∩ sheetTile i) \ Pi.source) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    calc (harmPullbackMeasure T Pi).restrict (sheetTile i) (E ∩ Pj.source)
        = harmPullbackMeasure T Pi (E ∩ Pj.source ∩ sheetTile i) :=
          Measure.restrict_apply (hE.inter Pj.open_source.measurableSet)
      _ = harmPullbackMeasure T Pi
            ((E ∩ Pj.source ∩ sheetTile i) ∩ Pi.source ∪
              (E ∩ Pj.source ∩ sheetTile i) \ Pi.source) := by
          rw [Set.inter_union_sdiff]
      _ = harmPullbackMeasure T Pi (E ∩ Pj.source ∩ sheetTile i ∩ Pi.source) := by
          rw [measure_union hdisj_Pi (hmeas_i.diff Pi.open_source.measurableSet), hnull, add_zero]
      _ = harmPullbackMeasure T Pj (E ∩ Pj.source ∩ sheetTile i) := by rw [hov, hset_eq]
  simp_rw [hterm]
  have hdisj : Pairwise (Disjoint on fun i : ℤ × Bool ↦ E ∩ Pj.source ∩ sheetTile i) :=
    fun _ _ hne ↦ (pairwise_disjoint_sheetTile hne).mono inter_subset_right inter_subset_right
  have hmeas_i : ∀ i : ℤ × Bool, MeasurableSet (E ∩ Pj.source ∩ sheetTile i) := fun i ↦
    (hE.inter Pj.open_source.measurableSet).inter (measurableSet_sheetTile i)
  have hnull_E : harmPullbackMeasure T Pj (E \ Pj.source) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (harmPullbackMeasure_compl T Pj)
  have hdisj_Pj : Disjoint (E ∩ Pj.source) (E \ Pj.source) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  calc ∑' i : ℤ × Bool, harmPullbackMeasure T Pj (E ∩ Pj.source ∩ sheetTile i)
      = harmPullbackMeasure T Pj (E ∩ Pj.source) := by
        rw [← measure_iUnion hdisj hmeas_i, ← inter_iUnion, iUnion_sheetTile, inter_univ]
    _ = harmPullbackMeasure T Pj (E ∩ Pj.source ∪ E \ Pj.source) := by
        rw [measure_union hdisj_Pj (hE.diff Pj.open_source.measurableSet), hnull_E, add_zero]
    _ = harmPullbackMeasure T Pj E := by rw [Set.inter_union_sdiff]

theorem globalPullbackMeasure_compl (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    globalPullbackMeasure lam T (leafParamDom lam)ᶜ = 0 := by
  rw [globalPullbackMeasure_def, Measure.sum_apply _ (isOpen_leafParamDom lam).measurableSet.compl,
    tsum_eq_zero_iff]
  intro i
  rw [Measure.restrict_apply (isOpen_leafParamDom lam).measurableSet.compl]
  exact measure_mono_null
    (inter_subset_left.trans (compl_subset_compl.mpr (sheetPB_source_subset lam i)))
    (harmPullbackMeasure_compl T (sheetPB (lam : ℂ) i))

theorem globalPullbackMeasure_compact_lt_top (lam : ℝ)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hfin : HasFiniteMass T)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) :
    globalPullbackMeasure lam T K < ⊤ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ × ℂ)
  have h_re_im : ∀ q ∈ K, |q.1.re| ≤ R ∧ q.1.im ≤ R := fun q hq ↦ by
    have hq1 : ‖q.1‖ ≤ R := (norm_fst_le q).trans (mem_closedBall_zero_iff.mp (hR hq))
    exact ⟨(Complex.abs_re_le_norm q.1).trans hq1, (Complex.im_le_norm q.1).trans hq1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + Real.pi / 2) / (2 * Real.pi))
  let F : Finset (ℤ × Bool) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.univ
  have h_out : ∀ i : ℤ × Bool, i ∉ F →
      (harmPullbackMeasure T (sheetPB (lam : ℂ) i)).restrict (sheetTile i) K = 0 := by
    rintro ⟨k, b⟩ hi
    have hk_not : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun hm ↦
      hi (Finset.mem_product.mpr ⟨hm, Finset.mem_univ b⟩)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
    rw [Measure.restrict_apply hK.measurableSet]
    suffices K ∩ sheetTile (k, b) = ∅ by rw [this, measure_empty]
    ext q; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]; rintro ⟨hqK, hq_tile⟩
    have hq_per := sheetTile_subset_period k b hq_tile
    have hre := (h_re_im q hqK).1
    have hpi : 0 < 2 * Real.pi := by positivity
    have hN' : R + Real.pi / 2 < 2 * (N : ℝ) * Real.pi := by rw [div_lt_iff₀ hpi] at hN; linarith
    rcases hk_not with hlt | hgt
    · have hk1 : ((k + 1 : ℤ) : ℝ) ≤ -(N : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : 2 * ((k + 1 : ℤ) : ℝ) * Real.pi - Real.pi / 2 ≤
          2 * (-(N : ℝ)) * Real.pi - Real.pi / 2 := by nlinarith [Real.pi_pos]
      linarith [hq_per.2, (abs_le.mp hre).1]
    · have hk1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : 2 * (N : ℝ) * Real.pi - Real.pi / 2 ≤ 2 * (k : ℝ) * Real.pi - Real.pi / 2 := by
        nlinarith [Real.pi_pos]
      linarith [hq_per.1, (abs_le.mp hre).2]
  rw [globalPullbackMeasure_def, Measure.sum_apply _ hK.measurableSet, tsum_eq_sum (s := F) h_out]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  rw [Measure.restrict_apply hK.measurableSet]
  have hf := isFiniteMeasure_harmPullbackMeasure_restrict_of_im_le hfin (sheetPB (lam : ℂ) i)
    (fun q hq ↦ (h_re_im q hq).2)
  have hlt := hf.measure_univ_lt_top
  rw [Measure.restrict_apply_univ] at hlt
  exact (measure_mono inter_subset_left).trans_lt hlt

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (z : ℂ) :
    Δ (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, Δ (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_const]
  | @insert a s ha ih =>
    have hf_a : ContDiffAt ℝ 2 (f a) z := (hf a (Finset.mem_insert_self a s)).contDiffAt
    have hf_s : ContDiffAt ℝ 2 (fun w ↦ ∑ i ∈ s, f i w) z :=
      (ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).contDiffAt
    simp_rw [Finset.sum_insert ha]
    rw [show (fun w ↦ f a w + ∑ i ∈ s, f i w) = f a + fun w ↦ ∑ i ∈ s, f i w from rfl,
      hf_a.laplacian_add hf_s, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Weak `ℂ`-slice harmonicity of `globalPullbackMeasure lam T` on `leafParamDom lam`. -/
theorem integral_laplacian_mul_globalPullbackMeasure_eq_zero {lam : ℝ}
    (hlam : (lam : ℂ) ≠ 0) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hfin : HasFiniteMass T) {ψ χ : ℂ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hψ_cs : HasCompactSupport ψ)
    (hχ_cs : HasCompactSupport χ) (h_sub : tsupport ψ ×ˢ tsupport χ ⊆ leafParamDom lam) :
    ∫ q, χ q.2 * Δ ψ q.1 ∂(globalPullbackMeasure lam T) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hψ_cs.isCompact.elim_finite_subcover sheetCovInterval
    isOpen_sheetCovInterval fun ζ _ ↦ iUnion_sheetCovInterval.symm ▸ mem_univ ζ
  have hs' : tsupport ψ ⊆ ⋃ i : s, sheetCovInterval (i : ℤ × Bool) := fun ζ hζ ↦ by
    obtain ⟨i, hi, hζi⟩ := mem_iUnion₂.mp (hs hζ)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hζi⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport ψ) (fun i : s ↦ sheetCovInterval (i : ℤ × Bool))
    (fun i ↦ isOpen_sheetCovInterval (i : ℤ × Bool)) hs'
  let ψi (i : s) (ζ : ℂ) : ℝ := ρ i ζ * ψ ζ
  have hψi_cd : ∀ i : s, ContDiff ℝ (⊤ : ℕ∞) (ψi i) := fun i ↦
    ((ρ i).contMDiff.contDiff.of_le (by simp)).mul hψ_cd
  have hψi_cs : ∀ i : s, HasCompactSupport (ψi i) := fun _ ↦ hψ_cs.mul_left
  have hψi_ts : ∀ i : s, tsupport (ψi i) ⊆ sheetCovInterval (i : ℤ × Bool) ∩ tsupport ψ :=
    fun i ↦ subset_inter ((tsupport_mul_subset_left (f := ρ i) (g := ψ)).trans (hρ_sub i))
      (tsupport_mul_subset_right (f := ρ i) (g := ψ))
  have hψ_sum : (fun ζ ↦ ∑ i : s, ψi i ζ) = ψ := by
    ext ζ; dsimp only [ψi]; rw [← Finset.sum_mul]
    by_cases hζ : ζ ∈ tsupport ψ
    · have h1 : ∑ i : s, ρ i ζ = 1 := by simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hζ
      rw [h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hζ]
  have hΔ_sum : ∀ ζ : ℂ, Δ ψ ζ = ∑ i : s, Δ (ψi i) ζ := fun ζ ↦ by
    rw [← hψ_sum]
    exact laplacian_finset_sum Finset.univ ψi (fun i _ ↦ (hψi_cd i).of_le (by simp)) ζ
  have h_int_term : ∀ i : s,
      Integrable (fun q : ℂ × ℂ ↦ χ q.2 * Δ (ψi i) q.1) (globalPullbackMeasure lam T) := by
    intro i
    let Ki : Set (ℂ × ℂ) := tsupport (ψi i) ×ˢ tsupport χ
    have hKi_comp : IsCompact Ki := (hψi_cs i).isCompact.prod hχ_cs.isCompact
    have hKi_lt : globalPullbackMeasure lam T Ki < ⊤ :=
      globalPullbackMeasure_compact_lt_top lam hfin hKi_comp
    have h_cont : Continuous (fun q : ℂ × ℂ ↦ χ q.2 * Δ (ψi i) q.1) :=
      (hχ_cd.continuous.comp continuous_snd).mul
        (((hψi_cd i).of_le (by simp)).continuous_laplacian.comp continuous_fst)
    have h_supp : Function.support (fun q : ℂ × ℂ ↦ χ q.2 * Δ (ψi i) q.1) ⊆ Ki := by
      rintro ⟨ζ, α⟩ hq; rw [Function.mem_support] at hq
      exact ⟨TauCeti.tsupport_laplacian_subset (ψi i)
          (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hq))),
        subset_tsupport χ (Function.mem_support.mpr (left_ne_zero_of_mul hq))⟩
    obtain ⟨C, hC⟩ := hKi_comp.exists_bound_of_continuousOn h_cont.continuousOn
    exact (integrableOn_iff_integrable_of_support_subset h_supp).mp
      ((integrableOn_const (C := C) (hs := hKi_lt.ne)).mono'
        h_cont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem hKi_comp.measurableSet hC))
  have h_zero_term : ∀ i : s,
      ∫ q, χ q.2 * Δ (ψi i) q.1 ∂(globalPullbackMeasure lam T) = 0 := by
    intro i
    let Pi := sheetPB (lam : ℂ) (i : ℤ × Bool)
    have h_sub_src : tsupport (ψi i) ×ˢ tsupport χ ⊆ Pi.source := by
      rw [sheetPB_source_eq]
      rintro ⟨ζ, α⟩ ⟨hζ, hα⟩
      exact ⟨⟨(hψi_ts i hζ).1, mem_univ _⟩, h_sub ⟨(hψi_ts i hζ).2, hα⟩⟩
    have h_compl0 : ∀ q ∉ Pi.source, χ q.2 * Δ (ψi i) q.1 = 0 := fun q hq ↦ by
      by_cases hχ0 : χ q.2 = 0
      · simp [hχ0]
      · have hq1 : q.1 ∉ tsupport (ψi i) := fun h ↦
          hq (h_sub_src ⟨h, subset_tsupport χ (Function.mem_support.mpr hχ0)⟩)
        have hq1' : q.1 ∉ tsupport (Δ (ψi i)) := fun h ↦
          hq1 (TauCeti.tsupport_laplacian_subset (ψi i) h)
        simp [image_eq_zero_of_notMem_tsupport hq1']
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl0]
    change ∫ q, χ q.2 * Δ (ψi i) q.1 ∂((globalPullbackMeasure lam T).restrict Pi.source) = 0
    rw [globalPullbackMeasure_restrict_sheetPB]
    exact integral_laplacian_mul_harmPullbackMeasure_eq_zero hlam hT Pi
      (sheetPB_target_subset (lam : ℂ) i) (fun q _ ↦ sheetPB_apply (lam : ℂ) i q)
      (hψi_cd i) hχ_cd (hψi_cs i) hχ_cs h_sub_src
  simp_rw [hΔ_sum, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ h_int_term i]
  exact Finset.sum_eq_zero fun i _ ↦ h_zero_term i

/-! ### 3. Deck-Shift and Horizontal-Shift Monodromy Invariances -/

/-- Deck transformation `(ζ, α) ↦ (ζ + 2kπ, e^{-2kπ i λ} α)` of `coveringMap lam`. -/
def deckShift (lam : ℝ) (k : ℤ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun q := (q.1 + 2 * (k : ℂ) * Real.pi,
    Complex.exp (-(2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))) * q.2)
  invFun q := (q.1 - 2 * (k : ℂ) * Real.pi,
    Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * q.2)
  left_inv q := by ext <;> simp [← mul_assoc, ← Complex.exp_add]
  right_inv q := by ext <;> simp [← mul_assoc, ← Complex.exp_add]
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (continuous_const.mul continuous_snd)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_const.mul continuous_snd)

@[simp] lemma deckShift_apply (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    deckShift lam k q = (q.1 + 2 * (k : ℂ) * Real.pi,
      Complex.exp (-(2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))) * q.2) := by rfl

@[simp] lemma deckShift_symm_apply (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    (deckShift lam k).symm q = (q.1 - 2 * (k : ℂ) * Real.pi,
      Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)) * q.2) := by rfl

theorem coveringMap_deckShift (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    coveringMap (lam : ℂ) (deckShift lam k q) = coveringMap (lam : ℂ) q := by
  simp only [coveringMap_apply, deckShift_apply, leafParam_add_int_mul_two_pi]
  congr 1; rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp

theorem deckShift_mem_leafParamDom_iff (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    deckShift lam k q ∈ leafParamDom lam ↔ q ∈ leafParamDom lam := by
  have hcov := coveringMap_deckShift lam k q
  rw [coveringMap_apply, coveringMap_apply] at hcov
  simp only [mem_leafParamDom_iff, deckShift_apply] at hcov ⊢
  rw [hcov, mul_ne_zero_iff, and_iff_right (Complex.exp_ne_zero _)]

/-- Horizontal translation `(ζ, α) ↦ (ζ + 2kπ, α)` matching monodromy `monodromyMap lam k`. -/
def horizShift (k : ℤ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun q := (q.1 + 2 * (k : ℂ) * Real.pi, q.2)
  invFun q := (q.1 - 2 * (k : ℂ) * Real.pi, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd

@[simp] lemma horizShift_apply (k : ℤ) (q : ℂ × ℂ) :
    horizShift k q = (q.1 + 2 * (k : ℂ) * Real.pi, q.2) := by rfl

@[simp] lemma horizShift_symm_apply (k : ℤ) (q : ℂ × ℂ) :
    (horizShift k).symm q = (q.1 - 2 * (k : ℂ) * Real.pi, q.2) := by rfl

theorem coveringMap_horizShift (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    coveringMap (lam : ℂ) (horizShift k q) =
      monodromyMap (lam : ℂ) k (coveringMap (lam : ℂ) q) := by
  ext <;> [simp [coveringMap_apply, horizShift_apply, leafParam_add_int_mul_two_pi];
    (simp [coveringMap_apply, horizShift_apply, leafParam_add_int_mul_two_pi]; ring)]

theorem horizShift_mem_leafParamDom_iff (lam : ℝ) (k : ℤ) (q : ℂ × ℂ) :
    horizShift k q ∈ leafParamDom lam ↔ q ∈ leafParamDom lam := by
  have hcov := coveringMap_horizShift lam k q
  rw [coveringMap_apply, coveringMap_apply] at hcov
  simp only [mem_leafParamDom_iff, horizShift_apply] at hcov ⊢
  rw [hcov, unitBidisc_def, monodromyMap_mem_bidisc_iff]

private lemma withDensity_map_homeomorph (h : (ℂ × ℂ) ≃ₜ (ℂ × ℂ)) (μ : Measure (ℂ × ℂ))
    {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) (hf_inv : ∀ q, f (h q) = f q) :
    (μ.withDensity f).map h = (μ.map h).withDensity f := by
  ext E hE
  rw [Measure.map_apply h.continuous.measurable hE,
    withDensity_apply _ (h.continuous.measurable hE), withDensity_apply _ hE,
    ← lintegral_indicator (h.continuous.measurable hE), ← lintegral_indicator hE,
    lintegral_map (hf.indicator hE) h.continuous.measurable]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : h q ∈ E
  · have hq' : q ∈ h ⁻¹' E := hq; rw [indicator_of_mem hq, indicator_of_mem hq', hf_inv q]
  · have hq' : q ∉ h ⁻¹' E := hq; rw [indicator_of_notMem hq, indicator_of_notMem hq']

private lemma restrict_map_homeomorph {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : X ≃ₜ X) (μ : Measure X) {S : Set X} (hS : MeasurableSet S) :
    (μ.restrict S).map h = (μ.map h).restrict (h '' S) := by
  have hS' : MeasurableSet (h '' S) := h.toMeasurableEquiv.measurableSet_image.mpr hS
  ext E hE
  rw [Measure.map_apply h.continuous.measurable hE,
    Measure.restrict_apply (h.continuous.measurable hE),
    Measure.restrict_apply hE, Measure.map_apply h.continuous.measurable (hE.inter hS'),
    Set.preimage_inter, Set.preimage_image_eq S h.injective]

private lemma globalPullbackMeasure_shift_eq {lam : ℝ} {k : ℤ} (f : (ℂ × ℂ) ≃ₜ (ℂ × ℂ))
    (hf_re : ∀ q : ℂ × ℂ, (f q).1.re = q.1.re + 2 * (k : ℝ) * Real.pi)
    (hf_symm_re : ∀ q : ℂ × ℂ, (f.symm q).1.re = q.1.re - 2 * (k : ℝ) * Real.pi)
    {T₁ T₂ : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hharm_shift : ∀ m : ℤ, ∀ b : Bool,
      (harmPullbackMeasure T₁ (sheetPB (lam : ℂ) (m, b))).map f =
        harmPullbackMeasure T₂ (sheetPB (lam : ℂ) (m + k, b))) :
    (globalPullbackMeasure lam T₁).map f = globalPullbackMeasure lam T₂ := by
  have htile : ∀ m b, f '' sheetTile (m, b) = sheetTile (m + k, b) := fun m b ↦ by
    ext q; constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      cases b <;> refine ⟨?_, ?_⟩ <;> rw [hf_re] <;> push_cast <;> linarith [hq₀.1, hq₀.2]
    · intro hq
      refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
      cases b <;> dsimp [sheetTile, Set.mem_Ico] at hq ⊢ <;>
        refine ⟨?_, ?_⟩ <;> rw [hf_symm_re] <;> push_cast at hq ⊢ <;> linarith [hq.1, hq.2]
  have hsum_map : ∀ ν : ℤ × Bool → Measure (ℂ × ℂ),
      (Measure.sum ν).map f = Measure.sum fun i ↦ (ν i).map f := fun ν ↦ by
    ext E hE
    rw [Measure.map_apply f.continuous.measurable hE,
      Measure.sum_apply _ (f.continuous.measurable hE), Measure.sum_apply _ hE]
    congr 1; funext i; exact (Measure.map_apply f.continuous.measurable hE).symm
  rw [globalPullbackMeasure_def, globalPullbackMeasure_def, hsum_map]
  have hterm : ∀ i : ℤ × Bool,
      ((harmPullbackMeasure T₁ (sheetPB (lam : ℂ) i)).restrict (sheetTile i)).map f =
        (harmPullbackMeasure T₂ (sheetPB (lam : ℂ) (i.1 + k, i.2))).restrict
          (sheetTile (i.1 + k, i.2)) := fun ⟨m, b⟩ ↦ by
    rw [restrict_map_homeomorph f _ (measurableSet_sheetTile (m, b)), hharm_shift m b, htile m b]
  simp_rw [hterm]
  let e : ℤ × Bool ≃ ℤ × Bool := Equiv.prodCongr (Equiv.addRight k) (Equiv.refl Bool)
  have he_app : ∀ i : ℤ × Bool, (i.1 + k, i.2) = e i := fun _ ↦ rfl
  simp_rw [he_app]
  ext E hE
  rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE]
  exact e.tsum_eq (fun i ↦ (harmPullbackMeasure T₂ (sheetPB (lam : ℂ) i)).restrict (sheetTile i) E)

private lemma sheetCovInterval_add_two_pi (m k : ℤ) (b : Bool) {ζ : ℂ}
    (hζ : ζ ∈ sheetCovInterval (m, b)) :
    ζ.re + 2 * (k : ℝ) * Real.pi ∈ Complex.re '' sheetCovInterval (m + k, b) := by
  cases b <;> dsimp [sheetCovInterval] at hζ ⊢ <;>
    refine ⟨((ζ.re + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ), ⟨?_, ?_⟩, rfl⟩ <;>
    simp <;> linarith [hζ.1, hζ.2]

private lemma sheetCovInterval_mem_of_re {i : ℤ × Bool} {ζ : ℂ}
    (hre : ζ.re ∈ Complex.re '' sheetCovInterval i) :
    ζ ∈ sheetCovInterval i := by
  rcases hre with ⟨w, hw, hw_re⟩
  rcases i with ⟨m, b⟩; cases b <;> dsimp [sheetCovInterval] at hw ⊢ <;> rw [← hw_re] <;> exact hw

private lemma measurable_exp_half_local :
    Measurable (fun q : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (2 * q.1.im) / 2)) :=
  (ENNReal.continuous_ofReal.comp
    (((Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_im.comp continuous_fst))).div_const 2))).measurable

/-- Deck invariance of `globalPullbackMeasure`: `(globalPullbackMeasure lam T).map (deckShift lam k)
= globalPullbackMeasure lam T` for every `k : ℤ` and every current `T`. -/
theorem globalPullbackMeasure_map_deckShift (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k : ℤ) :
    (globalPullbackMeasure lam T).map (deckShift lam k) = globalPullbackMeasure lam T := by
  refine globalPullbackMeasure_shift_eq (k := k) (deckShift lam k)
    (fun q ↦ by simp) (fun q ↦ by simp) fun m b ↦ ?_
  let P₀ := sheetPB (lam : ℂ) (m, b)
  let P₁ := sheetPB (lam : ℂ) (m + k, b)
  have htar : P₁.target = P₀.target := by cases b <;> simp [P₀, P₁, sheetPB]
  rw [harmPullbackMeasure_def, harmPullbackMeasure_def,
    withDensity_map_homeomorph (deckShift lam k) _ measurable_exp_half_local (fun q ↦ by simp)]
  congr 1
  rw [Measure.map_map (deckShift lam k).continuous.measurable (measurable_symmMeas P₀), htar]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem P₀.open_target.measurableSet] with p hp
  have hp₁ : p ∈ P₁.target := htar.symm ▸ hp
  set q₀ := P₀.symm p
  have hq₀_src : q₀ ∈ P₀.source := P₀.map_target hp
  have hq₁_src : deckShift lam k q₀ ∈ P₁.source := by
    rw [sheetPB_source_eq] at hq₀_src ⊢
    refine ⟨⟨sheetCovInterval_mem_of_re ?_, mem_univ _⟩,
      (deckShift_mem_leafParamDom_iff lam k q₀).mpr hq₀_src.2⟩
    simpa using sheetCovInterval_add_two_pi m k b hq₀_src.1.1
  have hP₁_val : P₁ (deckShift lam k q₀) = p := by
    rw [sheetPB_apply, coveringMap_deckShift, ← sheetPB_apply (lam : ℂ) (m, b) q₀]
    exact P₀.right_inv hp
  dsimp only [Function.comp_apply]
  rw [symmMeas_apply_of_mem P₀ hp]
  conv_rhs => rw [symmMeas_apply_of_mem P₁ hp₁, ← hP₁_val, P₁.left_inv hq₁_src]

/-- Pushing forward a positive `(1,1)`-current `T` under `monodromyMap (lam : ℂ) k` pushes
`globalPullbackMeasure lam T` forward by horizontal translation `horizShift k`. -/
theorem globalPullbackMeasure_currentPushforwardCLE_monodromy (lam : ℝ)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (k : ℤ) :
    globalPullbackMeasure lam (currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T) =
      (globalPullbackMeasure lam T).map (horizShift k) := by
  let M := monodromyMap (lam : ℂ) k
  have hM_img := monodromyMap_image_puncturedBidisc lam k
  let T' := currentPushforwardCLE M hM_img T
  have hz_comp : zCoordCLM.comp M.toContinuousLinearMap = zCoordCLM := by ext p; simp [M]
  have hμz_eq : posCovectorMeasure T' zCoordCLM = (posCovectorMeasure T zCoordCLM).map M := by
    simpa [T', hz_comp] using posCovectorMeasure_currentPushforwardCLE M hM_img hpos zCoordCLM
  symm
  refine globalPullbackMeasure_shift_eq (k := k) (horizShift k)
    (fun q ↦ by simp) (fun q ↦ by simp) fun m b ↦ ?_
  let P₀ := sheetPB (lam : ℂ) (m, b)
  let P₁ := sheetPB (lam : ℂ) (m + k, b)
  have htar_eq : M '' P₀.target = P₁.target := by
    have hMsymm : M.symm = monodromyMap (lam : ℂ) (-k) := monodromyMap_symm _ _
    cases b
    · rw [show P₀.target = negSlitBidisc 1 by simp [P₀, sheetPB],
        show P₁.target = negSlitBidisc 1 by simp [P₁, sheetPB]]
      ext p; refine ⟨?_, ?_⟩
      · rintro ⟨q, hq, rfl⟩; exact (monodromyMap_mem_negSlitBidisc_iff lam k).mpr hq
      · intro hp; exact ⟨M.symm p, hMsymm ▸ (monodromyMap_mem_negSlitBidisc_iff lam (-k)).mpr hp,
          M.apply_symm_apply p⟩
    · rw [show P₀.target = slitBidisc 1 by simp [P₀, sheetPB],
        show P₁.target = slitBidisc 1 by simp [P₁, sheetPB]]
      ext p; refine ⟨?_, ?_⟩
      · rintro ⟨q, hq, rfl⟩; exact (monodromyMap_mem_slitBidisc_iff lam k).mpr hq
      · intro hp; exact ⟨M.symm p, hMsymm ▸ (monodromyMap_mem_slitBidisc_iff lam (-k)).mpr hp,
          M.apply_symm_apply p⟩
  have hM_coe : (M.toHomeomorph : AmbientSpace → AmbientSpace) = M := rfl
  have hrestrict_map : (Measure.map M (posCovectorMeasure T zCoordCLM)).restrict P₁.target =
      Measure.map M ((posCovectorMeasure T zCoordCLM).restrict P₀.target) := by
    rw [← htar_eq, ← hM_coe,
      ← restrict_map_homeomorph M.toHomeomorph _ P₀.open_target.measurableSet]
  rw [harmPullbackMeasure_def, harmPullbackMeasure_def,
    withDensity_map_homeomorph (horizShift k) _ measurable_exp_half_local (fun q ↦ by simp)]
  congr 1
  rw [hμz_eq, hrestrict_map,
    Measure.map_map (horizShift k).continuous.measurable (measurable_symmMeas P₀),
    Measure.map_map (measurable_symmMeas P₁) M.continuous.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem P₀.open_target.measurableSet] with p hp
  have hp₁ : M p ∈ P₁.target := htar_eq ▸ ⟨p, hp, rfl⟩
  set q₀ := P₀.symm p
  have hq₀_src : q₀ ∈ P₀.source := P₀.map_target hp
  have hq₁_src : horizShift k q₀ ∈ P₁.source := by
    rw [sheetPB_source_eq] at hq₀_src ⊢
    refine ⟨⟨sheetCovInterval_mem_of_re ?_, mem_univ _⟩,
      (horizShift_mem_leafParamDom_iff lam k q₀).mpr hq₀_src.2⟩
    simpa using sheetCovInterval_add_two_pi m k b hq₀_src.1.1
  have hP₁_val : P₁ (horizShift k q₀) = M p := by
    rw [sheetPB_apply, coveringMap_horizShift, ← sheetPB_apply (lam : ℂ) (m, b) q₀, P₀.right_inv hp]
  dsimp only [Function.comp_apply]
  rw [symmMeas_apply_of_mem P₀ hp]
  conv_rhs => rw [symmMeas_apply_of_mem P₁ hp₁, ← hP₁_val, P₁.left_inv hq₁_src]

/-! ### 4. Fundamental-Strip Kähler Mass Identity -/

/-- Fundamental half-open vertical strip `{(ζ, α) : Re ζ ∈ [2 k₀ π, 2 k₀ π + 2π)}`. -/
def stripDom (k₀ : ℤ) : Set (ℂ × ℂ) :=
  {q | q.1.re ∈ Set.Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)}

lemma stripDom_def (k₀ : ℤ) :
    stripDom k₀ =
      {q | q.1.re ∈ Set.Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi)} := by
  rfl

@[simp, grind =] lemma mem_stripDom_iff {k₀ : ℤ} {q : ℂ × ℂ} :
    q ∈ stripDom k₀ ↔
      q.1.re ∈ Set.Ico (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) :=
  Iff.rfl

theorem measurableSet_stripDom (k₀ : ℤ) : MeasurableSet (stripDom k₀) :=
  measurableSet_Ico.preimage (Complex.continuous_re.comp continuous_fst).measurable

private lemma kahlerMeasure_eq_lintegral_sheetPB {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (i : ℤ × Bool) {A : Set AmbientSpace} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ (sheetPB (lam : ℂ) i).target) :
    kahlerMeasure T A = ∫⁻ q in (sheetPB (lam : ℂ) i).source ∩ coveringMap (lam : ℂ) ⁻¹' A,
      ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T) := by
  let P := sheetPB (lam : ℂ) i
  let B := P.source ∩ coveringMap (lam : ℂ) ⁻¹' A
  have hB_meas : MeasurableSet B := P.open_source.measurableSet.inter
    (hA_meas.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable)
  have hA_pre : A = symmMeas P ⁻¹' B ∩ P.target := by
    ext p; constructor
    · intro hpA
      have hp_t : p ∈ P.target := hA_sub hpA
      have hcov : coveringMap (lam : ℂ) (P.symm p) = p := by
        rw [← sheetPB_apply (lam : ℂ) i (P.symm p), P.right_inv hp_t]
      refine ⟨?_, hp_t⟩
      rw [mem_preimage, symmMeas_apply_of_mem P hp_t]
      exact ⟨P.map_target hp_t, show coveringMap (lam : ℂ) (P.symm p) ∈ A from hcov.symm ▸ hpA⟩
    · rintro ⟨hpB, hp_t⟩
      rw [mem_preimage, symmMeas_apply_of_mem P hp_t] at hpB
      have hcov : coveringMap (lam : ℂ) (P.symm p) = p := by
        rw [← sheetPB_apply (lam : ℂ) i (P.symm p), P.right_inv hp_t]
      exact hcov ▸ hpB.2
  have h1 : kahlerMeasure T A = (((kahlerMeasure T).restrict P.target).map (symmMeas P)) B := by
    rw [Measure.map_apply (measurable_symmMeas P) hB_meas,
      Measure.restrict_apply ((measurable_symmMeas P) hB_meas), ← hA_pre]
  rw [h1, kahlerMeasure_map_symm_eq_withDensity hlam hT P (fun q _ ↦ sheetPB_apply (lam : ℂ) i q),
    withDensity_apply _ hB_meas, ← globalPullbackMeasure_restrict_sheetPB lam T i]
  change ∫⁻ q, ENNReal.ofReal (leafJacobian lam q.2 q.1.im)
      ∂(((globalPullbackMeasure lam T).restrict P.source).restrict B) = _
  rw [Measure.restrict_restrict hB_meas, inter_eq_left.mpr inter_subset_left]

/-- Exact fundamental-strip Kähler mass formula for any `lam ≠ 0`, any `k₀ ∈ ℤ`, any
measurable `U : Set AmbientSpace`, and any directed harmonic current `T` with finite mass and
no separatrix mass (`lelong.tex`, Lemma 5.2 / `Lem:Mass` and Section 6). -/
theorem kahlerMass_eq_lintegral_strip {lam : ℝ} (hlam : (lam : ℂ) ≠ 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) hlam 1 zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) hlam).symm ▸ T))
    (hnosep : NoSeparatrixMass T) (k₀ : ℤ)
    {U : Set AmbientSpace} (hU : MeasurableSet U) :
    kahlerMass T U = ∫⁻ q in stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U,
      ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T) := by
  let P_true := sheetPB (lam : ℂ) (k₀, true)
  let P_false := sheetPB (lam : ℂ) (k₀, false)
  let T_true : Set AmbientSpace := unitSlitBidisc
  let T_ray : Set AmbientSpace := (puncturedBidisc \ (zSeparatrix ∪ wSeparatrix)) \ unitSlitBidisc
  have hT_true_meas : MeasurableSet T_true := (isOpen_slitBidisc 1).measurableSet
  have hsep_meas : MeasurableSet (zSeparatrix ∪ wSeparatrix) :=
    MeasurableSet.union
      (MeasurableSet.inter isOpen_puncturedBidisc.measurableSet
        (isClosed_singleton.preimage continuous_zCoord).measurableSet)
      (MeasurableSet.inter isOpen_puncturedBidisc.measurableSet
        (isClosed_singleton.preimage continuous_wCoord).measurableSet)
  have hT_ray_meas : MeasurableSet T_ray :=
    MeasurableSet.diff (MeasurableSet.diff isOpen_puncturedBidisc.measurableSet hsep_meas)
      hT_true_meas
  have hT_ray_sub : T_ray ⊆ P_false.target := by
    rw [show P_false.target = negSlitBidisc 1 by simp [P_false, sheetPB]]
    intro p ⟨⟨hp_punc, hp_sep⟩, hp_nslit⟩
    rw [mem_puncturedBidisc_iff] at hp_punc
    have hz0 : zCoord p ≠ 0 := fun hz ↦ hp_sep (Or.inl ⟨hp_punc, hz⟩)
    have hw0 : wCoord p ≠ 0 := fun hw ↦ hp_sep (Or.inr ⟨hp_punc, hw⟩)
    have hz_nneg : zCoord p ∈ nonnegRealRay := by
      by_contra h; exact hp_nslit ⟨hp_punc.1, h, hw0⟩
    have hz_pos : 0 < (zCoord p).re :=
      lt_of_le_of_ne hz_nneg.2 fun h0 ↦ hz0 (Complex.ext h0.symm hz_nneg.1)
    exact ⟨unitBidisc_def ▸ hp_punc.1, fun hnpos ↦ absurd hz_pos (not_lt.mpr hnpos.2), hw0⟩
  have hU_split : kahlerMass T U = kahlerMeasure T (U ∩ T_true) + kahlerMeasure T (U ∩ T_ray) := by
    rw [kahlerMass_def]
    have hU_compl : kahlerMeasure T (U ∩ puncturedBidiscᶜ) = 0 := measure_mono_null
      inter_subset_right (by rw [← coe_puncturedBidiscOpens]; exact kahlerMeasure_compl T)
    have hU_sep : kahlerMeasure T (U ∩ (zSeparatrix ∪ wSeparatrix)) = 0 := by
      have hnosep' := (noSeparatrixMass_iff).mp hnosep
      rw [kahlerMass_def, kahlerMass_def] at hnosep'
      exact measure_mono_null inter_subset_right (measure_union_null hnosep'.1 hnosep'.2)
    have heq_cov : U = (U ∩ (T_true ∪ T_ray)) ∪
        (U ∩ (puncturedBidiscᶜ ∪ (zSeparatrix ∪ wSeparatrix))) := by
      ext p; constructor
      · intro hpU
        by_cases hp_punc : p ∈ puncturedBidisc
        · by_cases hp_sep : p ∈ zSeparatrix ∪ wSeparatrix
          · exact Or.inr ⟨hpU, Or.inr hp_sep⟩
          · by_cases hp_slit : p ∈ T_true
            · exact Or.inl ⟨hpU, Or.inl hp_slit⟩
            · exact Or.inl ⟨hpU, Or.inr ⟨⟨hp_punc, hp_sep⟩, hp_slit⟩⟩
        · exact Or.inr ⟨hpU, Or.inl hp_punc⟩
      · rintro (⟨hpU, _⟩ | ⟨hpU, _⟩) <;> exact hpU
    have h_diff0 : kahlerMeasure T (U ∩ (puncturedBidiscᶜ ∪ (zSeparatrix ∪ wSeparatrix))) = 0 := by
      rw [inter_union_distrib_left]; exact measure_union_null hU_compl hU_sep
    have hle := measure_union_le (μ := kahlerMeasure T)
      (U ∩ (T_true ∪ T_ray)) (U ∩ (puncturedBidiscᶜ ∪ (zSeparatrix ∪ wSeparatrix)))
    rw [h_diff0, add_zero] at hle
    conv_lhs => rw [heq_cov]
    have hdisj_true_ray : Disjoint (U ∩ T_true) (U ∩ T_ray) :=
      Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2.2 h1
    rw [le_antisymm hle (measure_mono subset_union_left), inter_union_distrib_left,
      measure_union hdisj_true_ray (hU.inter hT_ray_meas)]
  have h_true_eq : kahlerMeasure T (U ∩ T_true) =
      ∫⁻ q in P_true.source ∩ coveringMap (lam : ℂ) ⁻¹' U,
        ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T) := by
    have hP_tar : P_true.target = T_true := by simp [P_true, sheetPB, T_true, unitSlitBidisc_def]
    have hsub_true : T_true ⊆ P_true.target := hP_tar.ge
    have hset : P_true.source ∩ coveringMap (lam : ℂ) ⁻¹' (U ∩ T_true) =
        P_true.source ∩ coveringMap (lam : ℂ) ⁻¹' U := by
      ext q; simp only [mem_inter_iff, mem_preimage]; constructor
      · rintro ⟨hq_src, hqU, _⟩; exact ⟨hq_src, hqU⟩
      · rintro ⟨hq_src, hqU⟩
        exact ⟨hq_src, hqU, by
          rw [← sheetPB_apply (lam : ℂ) (k₀, true) q]
          exact hP_tar ▸ P_true.map_source hq_src⟩
    rw [kahlerMeasure_eq_lintegral_sheetPB hlam hT (k₀, true) (hU.inter hT_true_meas)
      (inter_subset_right.trans hsub_true), hset]
  let S_ray : Set (ℂ × ℂ) := {q ∈ leafParamDom lam | q.1.re = 2 * (k₀ : ℝ) * Real.pi}
  have h_ray_set : P_false.source ∩ coveringMap (lam : ℂ) ⁻¹' (U ∩ T_ray) =
      S_ray ∩ coveringMap (lam : ℂ) ⁻¹' U := by
    ext q; simp only [mem_inter_iff, mem_preimage]; constructor
    · rintro ⟨hq_src, hqU, hq_ray⟩
      have hz_nneg : zCoord (coveringMap (lam : ℂ) q) ∈ nonnegRealRay := by
        by_contra h
        exact hq_ray.2 ⟨(mem_puncturedBidisc_iff.mp hq_ray.1.1).1, h,
          fun hw0 ↦ hq_ray.1.2 (Or.inr ⟨hq_ray.1.1, hw0⟩)⟩
      have hz0 : zCoord (coveringMap (lam : ℂ) q) ≠ 0 := by simp [Complex.exp_ne_zero]
      have hz_pos : 0 < (zCoord (coveringMap (lam : ℂ) q)).re :=
        lt_of_le_of_ne hz_nneg.2 fun h0 ↦ hz0 (Complex.ext h0.symm hz_nneg.1)
      have harg : (zCoord (coveringMap (lam : ℂ) q)).arg = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨hz_pos.le, hz_nneg.1⟩
      have hq_inv : P_false.symm (coveringMap (lam : ℂ) q) = q := by
        rw [← sheetPB_apply (lam : ℂ) (k₀, false) q]; exact P_false.left_inv hq_src
      have hre : q.1.re = 2 * (k₀ : ℝ) * Real.pi := by
        have h1 := congrArg (fun x : ℂ × ℂ ↦ x.1.re) hq_inv
        dsimp [P_false, sheetPB] at h1
        rw [negSlitPartialBiholomorphism_symm_apply, negSlitInvMap_fst, negSlitInvZeta_def] at h1
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, Complex.log_re, Complex.log_im, zero_sub] at h1
        rw [harg] at h1; linarith
      exact ⟨⟨sheetPB_source_subset lam (k₀, false) hq_src, hre⟩, hqU⟩
    · rintro ⟨⟨hq_dom, hre⟩, hqU⟩
      have hq_src : q ∈ P_false.source := by
        rw [sheetPB_source_eq]
        refine ⟨⟨?_, mem_univ _⟩, hq_dom⟩
        dsimp [sheetCovInterval]; rw [hre]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      refine ⟨hq_src, hqU, ?_⟩
      have hz_pos_real : zCoord (coveringMap (lam : ℂ) q) = (Real.exp (-q.1.im) : ℂ) := by
        conv_lhs => rw [zCoord_coveringMap, ← Complex.re_add_im q.1, hre]
        have heqI : Complex.I * ((2 * (k₀ : ℝ) * Real.pi : ℝ) + (q.1.im : ℂ) * Complex.I) =
            ((-q.1.im : ℝ) : ℂ) + (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
          calc Complex.I * ((2 * (k₀ : ℝ) * Real.pi : ℝ) + (q.1.im : ℂ) * Complex.I)
              = (q.1.im : ℂ) * Complex.I ^ 2 +
                  (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
            _ = ((-q.1.im : ℝ) : ℂ) + (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
                rw [Complex.I_sq]; push_cast; ring
        rw [heqI, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]
      have hz_nneg : zCoord (coveringMap (lam : ℂ) q) ∈ nonnegRealRay := by
        rw [hz_pos_real, mem_nonnegRealRay_iff]
        exact ⟨Complex.ofReal_im _, (Real.exp_pos _).le⟩
      have hw0 : wCoord (coveringMap (lam : ℂ) q) ≠ 0 := by simp [hq_dom.1, Complex.exp_ne_zero]
      have hz0 : zCoord (coveringMap (lam : ℂ) q) ≠ 0 := by simp [Complex.exp_ne_zero]
      have hp_punc : coveringMap (lam : ℂ) q ∈ puncturedBidisc :=
        ⟨hq_dom.2, fun h0 ↦ hz0 (by rw [h0, zCoord_zero])⟩
      exact ⟨⟨hp_punc, fun hsep ↦ hsep.elim (hz0 ∘ And.right) (hw0 ∘ And.right)⟩,
        fun hm ↦ hm.2.1 hz_nneg⟩
  have h_ray_eq : kahlerMeasure T (U ∩ T_ray) =
      ∫⁻ q in S_ray ∩ coveringMap (lam : ℂ) ⁻¹' U,
        ENNReal.ofReal (leafJacobian lam q.2 q.1.im) ∂(globalPullbackMeasure lam T) := by
    rw [kahlerMeasure_eq_lintegral_sheetPB hlam hT (k₀, false) (hU.inter hT_ray_meas)
      (inter_subset_right.trans hT_ray_sub), h_ray_set]
  have hS_ray_meas : MeasurableSet S_ray := (isOpen_leafParamDom lam).measurableSet.inter
    ((measurableSet_singleton _).preimage (Complex.continuous_re.comp continuous_fst).measurable)
  have h_part : (P_true.source ∩ coveringMap (lam : ℂ) ⁻¹' U) ∪
      (S_ray ∩ coveringMap (lam : ℂ) ⁻¹' U) =
      (stripDom k₀ ∩ leafParamDom lam) ∩ coveringMap (lam : ℂ) ⁻¹' U := by
    rw [← union_inter_distrib_right]; congr 1
    ext q; simp only [mem_union, mem_inter_iff, mem_stripDom_iff, S_ray, mem_ofPred_eq,
      P_true, sheetPB_source_eq, sheetCovInterval, mem_Ioo, mem_Ico, mem_prod, mem_univ, and_true]
    constructor
    · rintro (⟨hq_Ioo, hq_dom⟩ | ⟨hq_dom, hq_eq⟩)
      · exact ⟨⟨hq_Ioo.1.le, hq_Ioo.2⟩, hq_dom⟩
      · exact ⟨⟨hq_eq.ge, by linarith [Real.pi_pos]⟩, hq_dom⟩
    · rintro ⟨⟨h1, h2⟩, hq_dom⟩
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl ⟨⟨hlt, h2⟩, hq_dom⟩
      · exact Or.inr ⟨hq_dom, heq.symm⟩
  have h_disj_src : Disjoint (P_true.source ∩ coveringMap (lam : ℂ) ⁻¹' U)
      (S_ray ∩ coveringMap (lam : ℂ) ⁻¹' U) :=
    Set.disjoint_left.mpr fun q ⟨hq1, _⟩ ⟨hq2, _⟩ ↦ by
      rw [sheetPB_source_eq] at hq1; exact absurd hq1.1.1.1 (not_lt.mpr hq2.2.le)
  have hU_pre : MeasurableSet (coveringMap (lam : ℂ) ⁻¹' U) :=
    hU.preimage (differentiable_coveringMap (lam : ℂ)).continuous.measurable
  have h_part2 : stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U =
      ((stripDom k₀ ∩ leafParamDom lam) ∩ coveringMap (lam : ℂ) ⁻¹' U) ∪
        ((stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U) \ leafParamDom lam) := by
    ext q; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have h_null_diff : globalPullbackMeasure lam T
      ((stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U) \ leafParamDom lam) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (globalPullbackMeasure_compl lam T)
  have h_disj2 : Disjoint ((stripDom k₀ ∩ leafParamDom lam) ∩ coveringMap (lam : ℂ) ⁻¹' U)
      ((stripDom k₀ ∩ coveringMap (lam : ℂ) ⁻¹' U) \ leafParamDom lam) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1.2
  rw [hU_split, h_true_eq, h_ray_eq,
    ← lintegral_union (hS_ray_meas.inter hU_pre) h_disj_src, h_part]
  conv_rhs => rw [h_part2]
  rw [lintegral_union (((measurableSet_stripDom k₀).inter hU_pre).diff
      (isOpen_leafParamDom lam).measurableSet) h_disj2,
    setLIntegral_measure_zero _ _ h_null_diff, add_zero]

end Papers.arxiv_2011_05909
end
