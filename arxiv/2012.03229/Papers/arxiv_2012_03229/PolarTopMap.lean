module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.PolarExtension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Compactness.Compact

/-!
# Top Polar Map Extensions, Mixed Partials, and `UniqueDiffOn`

Provides the top-pole counterpart of `PolarExtension.lean` for double-pole configurations
(`sec:pole-double` of `arXiv:2012.03229v1`):

1. **Constant-field vanishing derivatives**: `tpCombExt_const_derivS` and `tpCombExt_const_derivT`
   showing that constant tensor-product coefficients have zero `s`- and `t`-derivatives on the
   extended domain.
2. **Top-pole MVT bounds (`tpCombExt_top_pole_mvt_bounds`)**: uniform decay estimates near
   `t = composedEnd segT 0` when `E(s, T_end) = 0` and `∂_t E(s, T_end) = 0`.
3. **Top polar map regularity (`IsRegularTopPolarMap`, `uniqueDiffOn_topPolarImage`)**: defines
   `topPolarMapExt`, `topPolarMapDerivS`, `topPolarMapDerivT`, `topPolarMapDerivST`,
   `topPolarImage`, and `IsRegularTopPolarMap`, proving
   `UniqueDiffOn ℝ (topPolarImage segS segT hms)`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1.2 (`conics_3d.tex:138-160`): `topPolarMapExt`,
  `topPolarMapDerivS`, `topPolarMapDerivT`, `topPolarMapDerivST`, `topPolarImage`,
  `IsRegularTopPolarMap`, `uniqueDiffOn_topPolarImage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. Constant-Coefficient Derivatives and Top-Pole MVT Bounds -/

theorem tpCombExt_const_derivS {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (a : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0))
    {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    tpCombDerivS segS segT hms (fun _ ↦ a) (s, t) = 0 := by
  have hd := tpCombExt_hasDerivAt_S segS segT hms hsegS (fun _ ↦ a) hs t
  have hT_pou := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1 t ht
  have hev : (fun s' ↦ tpCombExt segS segT hms (fun _ ↦ a) (s', t)) =ᶠ[𝓝 s] fun _ ↦ a := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
    have hS_pou := sum_mdbPeriodicBasisExt_eq_one segS hms hsegS ⟨hs'.1.le, hs'.2.le⟩
    calc
      tpCombExt segS segT hms (fun _ ↦ a) (s', t)
          = ∑ i : Fin (etaTotal segS), ∑ j : Fin (mdbDim segT),
              mdbPeriodicBasisExt segS hms i s' * (mdbSplineBasis segT 0 j t * a) := by
            rw [tpCombExt_apply, Fintype.sum_prod_type]
            simp_rw [smul_eq_mul, mul_assoc]
      _ = ∑ i : Fin (etaTotal segS),
            mdbPeriodicBasisExt segS hms i s' * ((∑ j, mdbSplineBasis segT 0 j t) * a) :=
          Finset.sum_congr rfl fun i _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i, mdbPeriodicBasisExt segS hms i s') * ((∑ j, mdbSplineBasis segT 0 j t) * a) :=
          (Finset.sum_mul _ _ _).symm
      _ = a := by rw [hS_pou, hT_pou, one_mul, one_mul]
  exact by simpa using (hd.congr_of_eventuallyEq hev.symm).deriv.symm

theorem tpCombExt_const_derivT {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) (a : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0))
    {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    tpCombDerivT segS segT hms (fun _ ↦ a) (s, t) = 0 := by
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  have hd := tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms (fun _ ↦ a) s ht
  have hS_pou := sum_mdbPeriodicBasisExt_eq_one segS hms hsegS hs
  have hconst : Set.EqOn (fun t' ↦ tpCombExt segS segT hms (fun _ ↦ a) (s, t'))
      (fun _ ↦ a) (composedDomain segT 0) := fun t' ht' ↦ by
    have hT_pou := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1 t' ht'
    calc
      tpCombExt segS segT hms (fun _ ↦ a) (s, t')
          = ∑ i : Fin (etaTotal segS), ∑ j : Fin (mdbDim segT),
              mdbPeriodicBasisExt segS hms i s * (mdbSplineBasis segT 0 j t' * a) := by
            rw [tpCombExt_apply, Fintype.sum_prod_type]
            simp_rw [smul_eq_mul, mul_assoc]
      _ = ∑ i : Fin (etaTotal segS),
            mdbPeriodicBasisExt segS hms i s * ((∑ j, mdbSplineBasis segT 0 j t') * a) :=
          Finset.sum_congr rfl fun i _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i, mdbPeriodicBasisExt segS hms i s) * ((∑ j, mdbSplineBasis segT 0 j t') * a) :=
          (Finset.sum_mul _ _ _).symm
      _ = a := by rw [hS_pou, hT_pou, one_mul, one_mul]
  have hd' := hd.congr (fun t' ht' ↦ (hconst ht').symm) (hconst ht).symm
  have hu : UniqueDiffWithinAt ℝ (composedDomain segT 0) t := by
    rw [composedDomain_def] at ht ⊢
    exact uniqueDiffOn_Icc hLt t ht
  exact (hd'.derivWithin hu).symm.trans
    ((hasDerivWithinAt_const t (composedDomain segT 0) a).derivWithin hu)

/-- Uniform top-pole MVT decay for any scalar error `E = tpCombExt c` vanishing to first
order along `t = composedEnd segT 0`. -/
theorem tpCombExt_top_pole_mvt_bounds {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hvalT : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, composedEnd segT 0) = 0)
    (htT : ∀ s ∈ composedDomain segS 0,
      tpCombDerivT segS segT hms c (s, composedEnd segT 0) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
      composedEnd segT 0 - t ≤ δ →
      ‖tpCombExt segS segT hms c (s, t)‖ ≤ ε * (composedEnd segT 0 - t) ∧
        ‖tpCombDerivS segS segT hms c (s, t)‖ ≤ ε * (composedEnd segT 0 - t) ∧
        ‖tpCombDerivT segS segT hms c (s, t)‖ ≤ ε := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  let T := composedEnd segT 0
  have hT_mem : T ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨hLt.le, le_rfl⟩
  have hs_sub : composedDomain segS 0 ⊆ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) :=
    fun s hs ↦ by rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsT_eq : ∀ s ∈ composedDomain segS 0, tpCombDerivS segS segT hms c (s, T) = 0 := by
    intro s hs
    have hd := tpCombExt_hasDerivAt_S segS segT hms hsegS c (hs_sub hs) T
    have hconst : (fun s' ↦ tpCombExt segS segT hms c (s', T)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hs_sub hs)] with s' hs'
      by_cases hneg : s' < 0
      · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
        rw [← tpCombExt_add_period segS segT hms hsegS c
          ⟨hs'.1.le, by linarith [hneg, hLs]⟩ T]
        exact hvalT _ hs1
      · by_cases hle : s' ≤ composedEnd segS 0
        · exact hvalT s' ((mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩)
        · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
          rw [← sub_add_cancel s' (composedEnd segS 0),
            tpCombExt_add_period segS segT hms hsegS c ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ T]
          exact hvalT _ hs1
    exact by simpa using (hd.congr_of_eventuallyEq hconst.symm).deriv.symm
  have hstT_eq : ∀ s ∈ composedDomain segS 0, tpCombDerivST segS segT hms c (s, T) = 0 := by
    intro s hs
    have hd := tpCombDerivT_hasDerivAt_S segS segT hms hsegS c (hs_sub hs) T
    have hconst : (fun s' ↦ tpCombDerivT segS segT hms c (s', T)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hs_sub hs)] with s' hs'
      by_cases hneg : s' < 0
      · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
        rw [← tpCombDerivT_add_period segS segT hms hsegS c
          ⟨hs'.1.le, by linarith [hneg, hLs]⟩ T]
        exact htT _ hs1
      · by_cases hle : s' ≤ composedEnd segS 0
        · exact htT s' ((mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩)
        · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
          rw [← sub_add_cancel s' (composedEnd segS 0),
            tpCombDerivT_add_period segS segT hms hsegS c
              ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ T]
          exact htT _ hs1
    exact by simpa using (hd.congr_of_eventuallyEq hconst.symm).deriv.symm
  have hcp : IsCompact (tpDomain segS segT) := by
    rw [tpDomain_def, composedDomain_def, composedDomain_def]
    exact isCompact_Icc.prod isCompact_Icc
  have hucT : UniformContinuousOn (tpCombDerivT segS segT hms c) (tpDomain segS segT) :=
    hcp.uniformContinuousOn_of_continuous
      ((continuousOn_tpCombDerivT segS segT hms hmt hsegS hsegT c).mono
        (tpDomain_def segS segT ▸ Set.prod_mono hs_sub Set.Subset.rfl))
  have hucST : UniformContinuousOn (tpCombDerivST segS segT hms c) (tpDomain segS segT) :=
    hcp.uniformContinuousOn_of_continuous
      ((continuousOn_tpCombDerivST segS segT hms hmt hsegS hsegT c).mono
        (tpDomain_def segS segT ▸ Set.prod_mono hs_sub Set.Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hucT hucST
  obtain ⟨δ₁, hδ₁, hTbound⟩ := hucT ε hε
  obtain ⟨δ₂, hδ₂, hSTbound⟩ := hucST ε hε
  refine ⟨min δ₁ δ₂ / 2, by positivity, fun s hs t ht htd ↦ ?_⟩
  have hle_T : ∀ τ ∈ composedDomain segT 0, t ≤ τ →
      ‖tpCombDerivT segS segT hms c (s, τ)‖ ≤ ε := by
    intro τ hτ htτ
    have hτT : τ ≤ T := ((mem_composedDomain_iff _ _ _).mp hτ).2
    have hdist : dist (s, τ) (s, T) < δ₁ := by
      have h1 : T - τ < δ₁ := by linarith [min_le_left δ₁ δ₂]
      simp only [Prod.dist_eq, Real.dist_eq, dist_self, abs_of_nonpos (sub_nonpos.mpr hτT),
        neg_sub, max_lt_iff]
      exact ⟨hδ₁, h1⟩
    have h := hTbound (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
      (s, T) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩) hdist
    rw [htT s hs, dist_zero_right] at h
    exact h.le
  have hle_ST : ∀ τ ∈ composedDomain segT 0, t ≤ τ →
      ‖tpCombDerivST segS segT hms c (s, τ)‖ ≤ ε := by
    intro τ hτ htτ
    have hτT : τ ≤ T := ((mem_composedDomain_iff _ _ _).mp hτ).2
    have hdist : dist (s, τ) (s, T) < δ₂ := by
      have h1 : T - τ < δ₂ := by linarith [min_le_right δ₁ δ₂]
      simp only [Prod.dist_eq, Real.dist_eq, dist_self, abs_of_nonpos (sub_nonpos.mpr hτT),
        neg_sub, max_lt_iff]
      exact ⟨hδ₂, h1⟩
    have h := hSTbound (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
      (s, T) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩) hdist
    rw [hstT_eq s hs, dist_zero_right] at h
    exact h.le
  have ht_le : t ≤ T := ((mem_composedDomain_iff _ _ _).mp ht).2
  have ht_nonneg : 0 ≤ t := ((mem_composedDomain_iff _ _ _).mp ht).1
  have hIcc_sub : Set.Icc 0 (T - t) ⊆ (fun u ↦ T - u) ⁻¹' composedDomain segT 0 := fun u hu ↦
    (mem_composedDomain_iff _ _ _).mpr ⟨by linarith [hu.2], by linarith [hu.1, ht_nonneg]⟩
  have hE : ‖tpCombExt segS segT hms c (s, t)‖ ≤ ε * (T - t) := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T - t)
      (f := fun u ↦ tpCombExt segS segT hms c (s, T - u))
      (f' := fun u ↦ -tpCombDerivT segS segT hms c (s, T - u))
      (fun u hu ↦ by
        have hcomp := (tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms c s
          (hIcc_sub hu)).comp (h := fun u ↦ T - u) u
          ((hasDerivWithinAt_id u (Set.Icc 0 (T - t))).const_sub T) hIcc_sub
        simpa [Function.comp_def, mul_neg, mul_one] using hcomp)
      (fun u hu ↦ by
        rw [norm_neg]
        exact hle_T (T - u) (hIcc_sub ⟨hu.1, hu.2.le⟩) (by linarith [hu.2]))
      (T - t) ⟨sub_nonneg.mpr ht_le, le_rfl⟩
    have h0_eq : tpCombExt segS segT hms c (s, T - 0) = 0 := by
      rw [sub_zero]; exact hvalT s hs
    have h1_eq : tpCombExt segS segT hms c (s, T - (T - t)) = tpCombExt segS segT hms c (s, t) := by
      rw [sub_sub_cancel]
    rw [h0_eq, h1_eq, sub_zero, sub_zero] at hmvt
    exact hmvt
  have hEs : ‖tpCombDerivS segS segT hms c (s, t)‖ ≤ ε * (T - t) := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T - t)
      (f := fun u ↦ tpCombDerivS segS segT hms c (s, T - u))
      (f' := fun u ↦ -tpCombDerivST segS segT hms c (s, T - u))
      (fun u hu ↦ by
        have hcomp := (tpCombDerivS_hasDerivWithinAt_T segS segT hmt hsegT hms c s
          (hIcc_sub hu)).comp (h := fun u ↦ T - u) u
          ((hasDerivWithinAt_id u (Set.Icc 0 (T - t))).const_sub T) hIcc_sub
        simpa [Function.comp_def, mul_neg, mul_one] using hcomp)
      (fun u hu ↦ by
        rw [norm_neg]
        exact hle_ST (T - u) (hIcc_sub ⟨hu.1, hu.2.le⟩) (by linarith [hu.2]))
      (T - t) ⟨sub_nonneg.mpr ht_le, le_rfl⟩
    have h0_eq : tpCombDerivS segS segT hms c (s, T - 0) = 0 := by
      rw [sub_zero]; exact hsT_eq s hs
    have h1_eq : tpCombDerivS segS segT hms c (s, T - (T - t)) =
        tpCombDerivS segS segT hms c (s, t) := by
      rw [sub_sub_cancel]
    rw [h0_eq, h1_eq, sub_zero, sub_zero] at hmvt
    exact hmvt
  exact ⟨hE, hEs, hle_T t ht le_rfl⟩

/-! ### 2. Top Polar Map Extension, Regularity Structure, and `UniqueDiffOn` -/

/-- Periodic $s$-extension of `topPolarMap`. -/
noncomputable def topPolarMapExt {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombExt segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem topPolarMapExt_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    topPolarMapExt segS segT hms st =
      tpCombExt segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

/-- Spatial `s`-derivative `∂_s F̂_ext(s, t)`. -/
noncomputable def topPolarMapDerivS {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivS segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem topPolarMapDerivS_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    topPolarMapDerivS segS segT hms st =
      tpCombDerivS segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

/-- Spatial `t`-derivative `∂_t F̂_ext(s, t)`. -/
noncomputable def topPolarMapDerivT {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivT segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem topPolarMapDerivT_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    topPolarMapDerivT segS segT hms st =
      tpCombDerivT segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

/-- Mixed partial derivative `∂_s ∂_t F̂_ext(s, t)`. -/
noncomputable def topPolarMapDerivST {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivST segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem topPolarMapDerivST_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    topPolarMapDerivST segS segT hms st =
      tpCombDerivST segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

theorem topPolarMapExt_eq_topPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) {st : ℝ × ℝ}
    (hst : st ∈ tpDomain segS segT) :
    topPolarMapExt segS segT hms st = topPolarMap segS segT hms st := by
  rw [topPolarMapExt, topPolarMap_def]
  exact tpCombExt_eq_on_tpDomain segS segT hms _ hst

theorem topPolarMapDerivT_top_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {s : ℝ} (hs : s ∈ composedDomain segS 0) :
    topPolarMapDerivT segS segT hms (s, composedEnd segT 0) =
      derivWithin (fun t ↦ topPolarMap segS segT hms (s, t))
        (composedDomain segT 0) (composedEnd segT 0) := by
  have hT : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  have hd := tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms
    (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) s hT
  have heq : (fun t' ↦ topPolarMapExt segS segT hms (s, t'))
      =ᶠ[𝓝[composedDomain segT 0] (composedEnd segT 0)]
      fun t' ↦ topPolarMap segS segT hms (s, t') :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t' ht' ↦
      topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht'⟩)
  have hd' := hd.congr_of_eventuallyEq heq.symm
    (topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT⟩)).symm
  exact (hd'.derivWithin (uniqueDiffWithinAt_composedDomain_end segT hmt hsegT)).symm

/-- Top polar parametric image `F̂(Ω)` (`sec:pole-double`, `conics_3d.tex:141-156`). -/
noncomputable def topPolarImage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) : Set (EuclideanSpace ℝ (Fin 2)) :=
  topPolarMap segS segT hms '' tpDomain segS segT

theorem topPolarImage_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) :
    topPolarImage segS segT hms = topPolarMap segS segT hms '' tpDomain segS segT := by rfl

theorem zero_mem_topPolarImage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ topPolarImage segS segT hms := by
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have hT : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  exact ⟨(0, composedEnd segT 0), (mem_tpDomain_iff _ _ _).mpr ⟨h0S, hT⟩,
    topPolarMap_top segS segT hms hmt hsegT 0⟩

/-- Geometric regularity of the top polar map `F̂` (`sec:pole-double`, `rmk:polar-local`). -/
structure IsRegularTopPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) : Prop where
  seam_injective : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
    topPolarMap segS segT hms st₁ = topPolarMap segS segT hms st₂ →
      (st₁.2 = composedEnd segT 0 ∧ st₂.2 = composedEnd segT 0) ∨
        (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
          (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
          (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0)))
  radial_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ st ∈ tpDomain segS segT,
      c * (composedEnd segT 0 - st.2) ≤ ‖topPolarMap segS segT hms st‖
  det_jacobian_ne_zero : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
    t < composedEnd segT 0 →
    polarDet (topPolarMapDerivS segS segT hms (s, t))
      (topPolarMapDerivT segS segT hms (s, t)) ≠ 0
  det_pole_ne_zero : ∀ s ∈ composedDomain segS 0,
    polarDet (topPolarMapDerivST segS segT hms (s, composedEnd segT 0))
      (topPolarMapDerivT segS segT hms (s, composedEnd segT 0)) ≠ 0

theorem IsRegularTopPolarMap.exists_noncollinear_pole_rays {ms mt : ℕ}
    {segS : Fin ms → NurbsSegment} {segT : Fin mt → NurbsSegment} {hms : 0 < ms}
    (hreg : IsRegularTopPolarMap segS segT hms) (hsegS : ∀ i, (segS i).IsC1) :
    ∃ s₁ ∈ composedDomain segS 0, ∃ s₂ ∈ composedDomain segS 0,
      LinearIndependent ℝ
        ![topPolarMapDerivT segS segT hms (s₁, composedEnd segT 0),
          topPolarMapDerivT segS segT hms (s₂, composedEnd segT 0)] := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLs.le⟩
  let T := composedEnd segT 0
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ topPolarMapDerivT segS segT hms (s, T)
  let h : ℝ → ℝ := fun s ↦ polarDet (g s) (g 0)
  have h0_val : h 0 = 0 := polarDet_self (g 0)
  have hh : h = fun s ↦ g s 0 * g 0 1 - g s 1 * g 0 0 := funext fun s ↦ polarDet_def _ _
  have h_deriv : HasDerivAt h (polarDet (topPolarMapDerivST segS segT hms (0, T)) (g 0)) 0 := by
    have hg0 : HasDerivAt g (topPolarMapDerivST segS segT hms (0, T)) 0 :=
      tpCombDerivT_hasDerivAt_S segS segT hms hsegS _ ⟨by linarith, by linarith⟩ T
    have h0c : HasDerivAt (fun s ↦ g s 0) (topPolarMapDerivST segS segT hms (0, T) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hg0
    have h1c : HasDerivAt (fun s ↦ g s 1) (topPolarMapDerivST segS segT hms (0, T) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hg0
    rw [hh, polarDet_def]
    exact (h0c.mul_const (g 0 1)).sub (h1c.mul_const (g 0 0))
  have hne0 := hreg.det_pole_ne_zero 0 h0S
  by_contra hnone
  push Not at hnone
  have hzero : ∀ s ∈ composedDomain segS 0, h s = 0 := by
    intro s hs
    have hnot : ¬ LinearIndependent ℝ ![g s, g 0] := hnone s hs 0 h0S
    by_contra hs0
    exact hnot (polarDet_linearIndependent hs0)
  have hev : h =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT hLs] with s hs
    exact hzero s ((mem_composedDomain_iff _ _ _).mpr ⟨hs.1.le, hs.2.le⟩)
  have hd_within : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
      (polarDet (topPolarMapDerivST segS segT hms (0, T)) (g 0)) (Set.Ioi 0) 0 :=
    (h_deriv.hasDerivWithinAt (s := Set.Ioi 0)).congr_of_eventuallyEq hev.symm h0_val.symm
  have hd_const := hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (0 : ℝ)
  have heq := (hd_within.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hd_const.derivWithin (uniqueDiffWithinAt_Ioi 0))
  exact hne0 heq

theorem uniqueDiffOn_topPolarImage {ms mt : ℕ} {segS : Fin ms → NurbsSegment}
    {segT : Fin mt → NurbsSegment} {hms : 0 < ms} (hreg : IsRegularTopPolarMap segS segT hms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    UniqueDiffOn ℝ (topPolarImage segS segT hms) := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  let T := composedEnd segT 0
  intro uv huv
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := huv
  rw [mem_tpDomain_iff] at hst
  obtain ⟨hs, ht⟩ := hst
  rcases eq_or_lt_of_le ((mem_composedDomain_iff _ _ _).mp ht).2 with htT | ht_lt
  · dsimp at htT; rw [htT, topPolarMap_top segS segT hms hmt hsegT s]
    obtain ⟨s₁, hs₁, s₂, hs₂, hli⟩ := hreg.exists_noncollinear_pole_rays hsegS
    have hmem_cone : ∀ s' ∈ composedDomain segS 0,
        -topPolarMapDerivT segS segT hms (s', T) ∈
          tangentConeAt ℝ (topPolarImage segS segT hms) 0 := by
      intro s' hs'
      let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / T
      let d : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun n ↦ topPolarMap segS segT hms (s', T - T / ((n : ℝ) + 1))
      refine mem_tangentConeAt_of_seq Filter.atTop c d ?_ ?_ ?_
      · have hcont :=
          (topPolarMap_top_hasDerivWithinAt segS segT hms hmt hsegT s').continuousWithinAt
        have htend := hcont.tendsto
        rw [topPolarMap_top segS segT hms hmt hsegT s'] at htend
        refine htend.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have hlim : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub hlim
        · filter_upwards with n
          rw [mem_composedDomain_iff]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv : T / ((n : ℝ) + 1) ≤ T := div_le_self hLt.le h1
          exact ⟨sub_nonneg.mpr hdiv, sub_le_self T (by positivity)⟩
      · filter_upwards with n
        rw [zero_add]
        refine ⟨(s', T - T / ((n : ℝ) + 1)), (mem_tpDomain_iff _ _ _).mpr ⟨hs', ?_⟩, rfl⟩
        rw [mem_composedDomain_iff]
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : T / ((n : ℝ) + 1) ≤ T := div_le_self hLt.le h1
        exact ⟨sub_nonneg.mpr hdiv, sub_le_self T (by positivity)⟩
      · have hderiv := topPolarMap_top_hasDerivWithinAt segS segT hms hmt hsegT s'
        have hd_eq := (topPolarMapDerivT_top_eq segS segT hms hmt hsegT hs').trans
          (hderiv.derivWithin (uniqueDiffWithinAt_composedDomain_end segT hmt hsegT))
        rw [← hd_eq] at hderiv
        rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
        have hsl : Filter.Tendsto (fun n : ℕ ↦
            slope (fun t' ↦ topPolarMap segS segT hms (s', t')) T (T - T / ((n : ℝ) + 1)))
            Filter.atTop (𝓝 (topPolarMapDerivT segS segT hms (s', T))) := by
          refine hderiv.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
          · have hlim : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.sub hlim
          · filter_upwards with n
            refine ⟨(mem_composedDomain_iff _ _ _).mpr ⟨?_, sub_le_self T (by positivity)⟩, ?_⟩
            · have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact sub_nonneg.mpr (div_le_self hLt.le h1)
            · exact fun h ↦ (div_pos hLt (by positivity)).ne' (sub_eq_self.mp h)
        have hneg : Filter.Tendsto (fun n : ℕ ↦
            -(slope (fun t' ↦ topPolarMap segS segT hms (s', t')) T (T - T / ((n : ℝ) + 1))))
            Filter.atTop (𝓝 (-topPolarMapDerivT segS segT hms (s', T))) := hsl.neg
        refine hneg.congr fun n ↦ ?_
        rw [slope_def_module, sub_sub_cancel_left, topPolarMap_top segS segT hms hmt hsegT s',
          sub_zero, inv_neg, neg_smul, neg_neg, inv_div]
    refine ⟨?_, subset_closure (zero_mem_topPolarImage segS segT hms hmt hsegS hsegT)⟩
    have htop : Submodule.span ℝ (tangentConeAt ℝ (topPolarImage segS segT hms) 0) = ⊤ := by
      rw [eq_top_iff]
      have hli' : LinearIndependent ℝ
          ![-topPolarMapDerivT segS segT hms (s₁, T),
            -topPolarMapDerivT segS segT hms (s₂, T)] := by
        rw [linearIndependent_fin2] at hli ⊢
        refine ⟨fun h ↦ hli.1 (neg_eq_zero.mp h), fun a ha ↦ hli.2 a ?_⟩
        exact neg_inj.mp (by simpa [smul_neg] using ha)
      have hspan2 : Submodule.span ℝ (Set.range
          ![-topPolarMapDerivT segS segT hms (s₁, T),
            -topPolarMapDerivT segS segT hms (s₂, T)]) = ⊤ := by
        have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
          finrank_euclideanSpace_fin
        exact hli'.span_eq_top_of_card_eq_finrank (by simp [hfin])
      rw [← hspan2, Submodule.span_le]
      rintro v ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (hmem_cone s₁ hs₁)
      · exact Submodule.subset_span (hmem_cone s₂ hs₂)
    rw [htop]
    exact dense_univ
  · have hsIoo : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
      rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let D : Set (ℝ × ℝ) :=
      Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0
    have hD_ud : UniqueDiffOn ℝ D :=
      isOpen_Ioo.uniqueDiffOn.prod (by
        rw [composedDomain_def]; exact uniqueDiffOn_Icc hLt)
    have hfd := tpCombExt_hasFDerivWithinAt segS segT hms hmt hsegS hsegT
      (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) hsIoo ht
    change HasFDerivWithinAt (topPolarMapExt segS segT hms) _ D (s, t) at hfd
    have hd_img := hfd.uniqueDiffWithinAt (hD_ud (s, t) ⟨hsIoo, ht⟩)
      (polarDet_denseRange_polarJacobianMap (hreg.det_jacobian_ne_zero s hs t ht ht_lt))
    have himg_eq : topPolarMapExt segS segT hms '' D = topPolarImage segS segT hms := by
      ext y
      constructor
      · rintro ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩
        by_cases hneg : s' < 0
        · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
          refine ⟨(s' + composedEnd segS 0, t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
          conv_lhs =>
            rw [← topPolarMapExt_eq_topPolarMap segS segT hms
              ((mem_tpDomain_iff segS segT (s' + composedEnd segS 0, t')).mpr ⟨hs1, ht'⟩)]
          exact tpCombExt_add_period segS segT hms hsegS _
            ⟨hs'.1.le, by linarith [hneg, hLs]⟩ t'
        · by_cases hle : s' ≤ composedEnd segS 0
          · have hs1 : s' ∈ composedDomain segS 0 :=
              (mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩
            refine ⟨(s', t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
            exact (topPolarMapExt_eq_topPolarMap segS segT hms
              ((mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩)).symm
          · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
              rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
            refine ⟨(s' - composedEnd segS 0, t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
            conv_lhs =>
              rw [← topPolarMapExt_eq_topPolarMap segS segT hms
                ((mem_tpDomain_iff segS segT (s' - composedEnd segS 0, t')).mpr ⟨hs1, ht'⟩)]
            symm
            conv_lhs => rw [← sub_add_cancel s' (composedEnd segS 0)]
            exact tpCombExt_add_period segS segT hms hsegS _
              ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ t'
      · rintro ⟨⟨s', t'⟩, hst', rfl⟩
        rw [mem_tpDomain_iff] at hst'
        have hs'Ioo : s' ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
          rw [mem_composedDomain_iff] at hst'
          exact ⟨by linarith [hst'.1.1], by linarith [hst'.1.2]⟩
        exact ⟨(s', t'), ⟨hs'Ioo, hst'.2⟩,
          topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr hst')⟩
    rw [himg_eq,
      topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht⟩)]
      at hd_img
    exact hd_img

end Papers.arxiv_2012_03229
