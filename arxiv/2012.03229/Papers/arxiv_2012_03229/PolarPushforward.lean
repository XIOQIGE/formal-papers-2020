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

public import Papers.arxiv_2012_03229.PolarPushforwardPole

import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Pushforward $C^1$ Regularity for Single and Double Polar Parameterizations

Specializes `PolarPushforwardCore` and `PolarPushforwardPole` to the bottom and top polar maps:

1. **Bottom polar pushforward**: `polarPreimage`, `polarPushforward`,
   `polarPushforward_comp_polarMap`, `contDiffOn_polarPushforward_of_isPolarC1Bottom_witness`, and
   `contDiffOn_polarPushforward_of_isPolarC1Bottom`.
2. **Top polar pushforward**: `topPolarPreimage`, `topPolarPushforward`,
   `topPolarPushforward_comp_topPolarMap`, `contDiffOn_topPolarPushforward_of_isPolarC1Top_witness`,
   and `contDiffOn_topPolarPushforward_of_isPolarC1Top`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1 (`conics_3d.tex:90-156`):
  `polarPreimage`, `polarPushforward`, `topPolarPreimage`, `topPolarPushforward`.
* Section 3.2 (`conics_3d.tex:166-265`):
  `contDiffOn_polarPushforward_of_isPolarC1Bottom`,
  `contDiffOn_polarPushforward_of_isPolarC1Bottom_witness`,
  `contDiffOn_topPolarPushforward_of_isPolarC1Top`,
  `contDiffOn_topPolarPushforward_of_isPolarC1Top_witness`.

## Formalization Notes

None (regularity hypotheses `IsRegularPolarMap` / `IsRegularTopPolarMap` are explicit; see
`PolarErrata.lean` for the Remark `rmk:polar-local` degenerate-ray counterexample).
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. Single (Bottom) Polar Pushforward Regularity -/

/-- Canonical preimage selector on `polarImage segS segT hms` returning `(0, 0)` at `0`. -/
noncomputable def polarPreimage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (uv : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  genPreimage segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) 0 uv

/-- Pushforward of a tensor-product spline `c` along the bottom polar map `polarMap`, vanishing
outside `polarImage segS segT hms`. -/
noncomputable def polarPushforward {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    (uv : EuclideanSpace ℝ (Fin 2)) : V := by
  classical
  exact if uv ∈ polarImage segS segT hms then
    tpCombExt segS segT hms c (polarPreimage segS segT hms uv)
  else 0

theorem polarPushforward_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {uv : EuclideanSpace ℝ (Fin 2)}
    (h : uv ∈ polarImage segS segT hms) :
    polarPushforward segS segT hms c uv =
      tpCombExt segS segT hms c (polarPreimage segS segT hms uv) := by
  rw [polarPushforward, ite_eq_left h]

theorem polarPushforward_of_not_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {uv : EuclideanSpace ℝ (Fin 2)}
    (h : uv ∉ polarImage segS segT hms) :
    polarPushforward segS segT hms c uv = 0 := by
  rw [polarPushforward, ite_eq_right h]

private lemma polarImage_eq_tpCombExt_image {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) :
    polarImage segS segT hms =
      tpCombExt segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) ''
        tpDomain segS segT := by
  rw [polarImage_def]
  simp_rw [← polarMapExt_apply]
  ext y; constructor <;> rintro ⟨st, hst, rfl⟩ <;> refine ⟨st, hst, ?_⟩ <;> dsimp only
  · exact polarMapExt_eq_polarMap segS segT hms hst
  · exact (polarMapExt_eq_polarMap segS segT hms hst).symm

private lemma polarPushforward_eq_genPushforward {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    polarPushforward segS segT hms c =
      genPushforward segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) 0 c := by
  ext uv
  by_cases himg : uv ∈ polarImage segS segT hms
  · have himg' : uv ∈ tpCombExt segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) '' tpDomain segS segT := by
      rwa [← polarImage_eq_tpCombExt_image]
    rw [polarPushforward_of_mem _ _ _ _ himg, genPushforward_of_mem _ _ _ _ _ _ himg']
    rfl
  · have himg' : uv ∉ tpCombExt segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) '' tpDomain segS segT := by
      rwa [← polarImage_eq_tpCombExt_image]
    rw [polarPushforward_of_not_mem _ _ _ _ himg, genPushforward_of_not_mem _ _ _ _ _ _ himg']

theorem polarPushforward_comp_polarMap {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {α : V}
    (hc0 : ∀ i : Fin (etaTotal segS),
      c (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α)
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarPushforward segS segT hms c (polarMap segS segT hms st) =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st • c p := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms
      (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, 0) = 0 := fun s hs ↦ by
    rw [← polarMapExt_apply,
      polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩)]
    exact polarMap_bottom segS segT hms hmt hsegT s
  have hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₁ =
        tpCombExt segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₂ →
        (st₁.2 = 0 ∧ st₂.2 = 0) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))) := by
    intro st₁ h1 st₂ h2 heq
    rw [← polarMapExt_apply, polarMapExt_eq_polarMap segS segT hms h1, ← polarMapExt_apply,
      polarMapExt_eq_polarMap segS segT hms h2] at heq
    exact hreg.seam_injective st₁ h1 st₂ h2 heq
  have hc_pole : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms c (s, 0) = α := by
    intro s hs
    rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩),
      tpComb_bottom_eval segS segT hms hmt hsegT s c]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
          c (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s • α :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hc0 i]
      _ = (∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s) • α :=
            Finset.sum_smul.symm
      _ = α := by rw [hS_pou s hs, one_smul]
  rw [polarPushforward_eq_genPushforward, ← polarMapExt_eq_polarMap segS segT hms hst,
    polarMapExt_apply]
  have hs_ioo : st.1 ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
    rw [mem_tpDomain_iff, mem_composedDomain_iff] at hst
    exact ⟨by linarith [hst.1.1, hLs], by linarith [hst.1.2, hLs]⟩
  rw [genPushforward_eq_tpCombExt segS segT hms hsegS _ 0 h0T hF0 hseam c hc_pole hs_ioo
    ((mem_tpDomain_iff _ _ _).mp hst).2, tpCombExt_eq_on_tpDomain segS segT hms c hst]

theorem contDiffOn_polarPushforward_of_isPolarC1Bottom_witness {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (α β γ : ℝ)
    (hc_pole : ∀ s ∈ composedDomain segS 0,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, 0) * c p = α) ∧
        derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, t) * c p) (composedDomain segT 0) 0 =
          inner ℝ (derivWithin (fun t ↦ polarMap segS segT hms (s, t))
            (composedDomain segT 0) 0) !₂[β, γ]) :
    ContDiffOn ℝ 1 (polarPushforward segS segT hms c) (polarImage segS segT hms) ∧
      HasFDerivWithinAt (polarPushforward segS segT hms c)
        (innerSL ℝ !₂[β, γ]) (polarImage segS segT hms) 0 := by
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms
      (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, 0) = 0 := fun s hs ↦ by
    rw [← polarMapExt_apply,
      polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩)]
    exact polarMap_bottom segS segT hms hmt hsegT s
  have hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₁ =
        tpCombExt segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₂ →
        (st₁.2 = 0 ∧ st₂.2 = 0) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))) := by
    intro st₁ h1 st₂ h2 heq
    rw [← polarMapExt_apply, polarMapExt_eq_polarMap segS segT hms h1, ← polarMapExt_apply,
      polarMapExt_eq_polarMap segS segT hms h2] at heq
    exact hreg.seam_injective st₁ h1 st₂ h2 heq
  have hrlb : ∃ c_lb : ℝ, 0 < c_lb ∧
      ∀ st ∈ tpDomain segS segT, c_lb * |st.2 - 0| ≤
        ‖tpCombExt segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st‖ := by
    obtain ⟨c_lb, hc_lb, hbd⟩ := hreg.radial_lower_bound
    refine ⟨c_lb, hc_lb, fun st hst ↦ ?_⟩
    rw [← polarMapExt_apply, polarMapExt_eq_polarMap segS segT hms hst, sub_zero,
      abs_of_nonneg ((mem_composedDomain_iff _ _ _).mp ((mem_tpDomain_iff _ _ _).mp hst).2).1]
    exact hbd st hst
  have hdet_pos : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, t ≠ 0 →
      polarDet (tpCombDerivS segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, t))
        (tpCombDerivT segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, t)) ≠ 0 := by
    intro s hs t ht htne
    rw [← polarMapDerivS_apply, ← polarMapDerivT_apply]
    exact hreg.det_jacobian_ne_zero s hs t ht
      (lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp ht).1 htne.symm)
  have hdet_pole : ∀ s ∈ composedDomain segS 0,
      polarDet (tpCombDerivST segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, 0))
        (tpCombDerivT segS segT hms
          (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, 0)) ≠ 0 := by
    intro s hs
    rw [← polarMapDerivST_apply, ← polarMapDerivT_apply]
    exact hreg.det_pole_ne_zero s hs
  have hUd := uniqueDiffOn_polarImage hreg hmt hsegS hsegT
  have hc_ext : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, 0) = α ∧
        tpCombDerivT segS segT hms c (s, 0) =
          inner ℝ (tpCombDerivT segS segT hms
            (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, 0)) !₂[β, γ] := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩)]
      simpa [smul_eq_mul, mul_comm] using (hc_pole s hs).1
    · have hd := tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms c s h0T
      have heq : (fun t' ↦ tpCombExt segS segT hms c (s, t'))
          =ᶠ[𝓝[composedDomain segT 0] 0]
          fun t' ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, t') * c p :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t' ht' ↦ by
          rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht'⟩)]
          simp [smul_eq_mul, mul_comm]
      have hd' := hd.congr_of_eventuallyEq heq.symm (by
        rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩)]
        simp [smul_eq_mul, mul_comm])
      rw [← hd'.derivWithin (uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT),
        ← polarMapDerivT_apply, polarMapDerivT_bottom_eq segS segT hms hmt hsegT hs]
      exact (hc_pole s hs).2
  rw [polarPushforward_eq_genPushforward, polarImage_eq_tpCombExt_image]
  rw [polarImage_eq_tpCombExt_image] at hUd
  exact contDiffOn_genPushforward segS segT hms hmt hsegS hsegT _ 0 (Or.inl rfl) hF0 hseam
    hrlb hdet_pos hdet_pole hUd c hc_ext

theorem contDiffOn_polarPushforward_of_isPolarC1Bottom {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hc : IsPolarC1Bottom segS segT hms hmt hsegT c) :
    ContDiffOn ℝ 1 (polarPushforward segS segT hms c) (polarImage segS segT hms) := by
  obtain ⟨α, β, γ, hherm⟩ := (isPolarC1Bottom_iff_hermite segS segT hms hmt hsegT c).mp hc
  exact (contDiffOn_polarPushforward_of_isPolarC1Bottom_witness segS segT hms hmt hsegS hsegT
    hreg c α β γ hherm).1

/-! ### 2. Double-Pole Top Polar Pushforward Regularity -/

/-- Canonical preimage selector on `topPolarImage segS segT hms` returning `(0, T_end)` at `0`. -/
noncomputable def topPolarPreimage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (uv : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  genPreimage segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
    (composedEnd segT 0) uv

/-- Pushforward of a tensor-product spline `c` along the top polar map `topPolarMap`, vanishing
outside `topPolarImage segS segT hms`. -/
noncomputable def topPolarPushforward {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    (uv : EuclideanSpace ℝ (Fin 2)) : V := by
  classical
  exact if uv ∈ topPolarImage segS segT hms then
    tpCombExt segS segT hms c (topPolarPreimage segS segT hms uv)
  else 0

theorem topPolarPushforward_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {uv : EuclideanSpace ℝ (Fin 2)}
    (h : uv ∈ topPolarImage segS segT hms) :
    topPolarPushforward segS segT hms c uv =
      tpCombExt segS segT hms c (topPolarPreimage segS segT hms uv) := by
  rw [topPolarPushforward, ite_eq_left h]

theorem topPolarPushforward_of_not_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {uv : EuclideanSpace ℝ (Fin 2)}
    (h : uv ∉ topPolarImage segS segT hms) :
    topPolarPushforward segS segT hms c uv = 0 := by
  rw [topPolarPushforward, ite_eq_right h]

private lemma topPolarImage_eq_tpCombExt_image {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) :
    topPolarImage segS segT hms =
      tpCombExt segS segT hms (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) ''
        tpDomain segS segT := by
  rw [topPolarImage_def]
  simp_rw [← topPolarMapExt_apply]
  ext y; constructor <;> rintro ⟨st, hst, rfl⟩ <;> refine ⟨st, hst, ?_⟩ <;> dsimp only
  · exact topPolarMapExt_eq_topPolarMap segS segT hms hst
  · exact (topPolarMapExt_eq_topPolarMap segS segT hms hst).symm

private lemma topPolarPushforward_eq_genPushforward {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    topPolarPushforward segS segT hms c =
      genPushforward segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (composedEnd segT 0) c := by
  ext uv
  by_cases himg : uv ∈ topPolarImage segS segT hms
  · have himg' : uv ∈ tpCombExt segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) '' tpDomain segS segT := by
      rwa [← topPolarImage_eq_tpCombExt_image]
    rw [topPolarPushforward_of_mem _ _ _ _ himg, genPushforward_of_mem _ _ _ _ _ _ himg']
    rfl
  · have himg' : uv ∉ tpCombExt segS segT hms
        (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) '' tpDomain segS segT := by
      rwa [← topPolarImage_eq_tpCombExt_image]
    rw [topPolarPushforward_of_not_mem _ _ _ _ himg, genPushforward_of_not_mem _ _ _ _ _ _ himg']

theorem topPolarPushforward_comp_topPolarMap {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {α : V}
    (hcT : ∀ i : Fin (etaTotal segS),
      c (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α)
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    topPolarPushforward segS segT hms c (topPolarMap segS segT hms st) =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st • c p := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hS_pou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  have hT_mem : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  have hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms
      (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
      (s, composedEnd segT 0) = 0 := fun s hs ↦ by
    rw [← topPolarMapExt_apply,
      topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩)]
    exact topPolarMap_top segS segT hms hmt hsegT s
  have hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₁ =
        tpCombExt segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₂ →
        (st₁.2 = composedEnd segT 0 ∧ st₂.2 = composedEnd segT 0) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))) := by
    intro st₁ h1 st₂ h2 heq
    rw [← topPolarMapExt_apply, topPolarMapExt_eq_topPolarMap segS segT hms h1,
      ← topPolarMapExt_apply, topPolarMapExt_eq_topPolarMap segS segT hms h2] at heq
    exact hreg.seam_injective st₁ h1 st₂ h2 heq
  have hc_pole : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, composedEnd segT 0) = α := by
    intro s hs
    rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩),
      tpComb_top_eval segS segT hms hmt hsegT s c]
    calc
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
          c (i, ⟨mdbDim segT - 1, by
            have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)
          = ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s • α :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcT i]
      _ = (∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s) • α :=
            Finset.sum_smul.symm
      _ = α := by rw [hS_pou s hs, one_smul]
  rw [topPolarPushforward_eq_genPushforward, ← topPolarMapExt_eq_topPolarMap segS segT hms hst,
    topPolarMapExt_apply]
  have hs_ioo : st.1 ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
    rw [mem_tpDomain_iff, mem_composedDomain_iff] at hst
    exact ⟨by linarith [hst.1.1, hLs], by linarith [hst.1.2, hLs]⟩
  rw [genPushforward_eq_tpCombExt segS segT hms hsegS _ (composedEnd segT 0) hT_mem hF0 hseam
    c hc_pole hs_ioo ((mem_tpDomain_iff _ _ _).mp hst).2,
    tpCombExt_eq_on_tpDomain segS segT hms c hst]

theorem contDiffOn_topPolarPushforward_of_isPolarC1Top_witness {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (α β γ : ℝ)
    (hc_pole : ∀ s ∈ composedDomain segS 0,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, composedEnd segT 0) * c p = α) ∧
        derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, t) * c p) (composedDomain segT 0) (composedEnd segT 0) =
          inner ℝ (derivWithin (fun t ↦ topPolarMap segS segT hms (s, t))
            (composedDomain segT 0) (composedEnd segT 0)) !₂[β, γ]) :
    ContDiffOn ℝ 1 (topPolarPushforward segS segT hms c) (topPolarImage segS segT hms) ∧
      HasFDerivWithinAt (topPolarPushforward segS segT hms c)
        (innerSL ℝ !₂[β, γ]) (topPolarImage segS segT hms) 0 := by
  have hT_mem : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  have hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms
      (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
      (s, composedEnd segT 0) = 0 := fun s hs ↦ by
    rw [← topPolarMapExt_apply,
      topPolarMapExt_eq_topPolarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩)]
    exact topPolarMap_top segS segT hms hmt hsegT s
  have hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₁ =
        tpCombExt segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st₂ →
        (st₁.2 = composedEnd segT 0 ∧ st₂.2 = composedEnd segT 0) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))) := by
    intro st₁ h1 st₂ h2 heq
    rw [← topPolarMapExt_apply, topPolarMapExt_eq_topPolarMap segS segT hms h1,
      ← topPolarMapExt_apply, topPolarMapExt_eq_topPolarMap segS segT hms h2] at heq
    exact hreg.seam_injective st₁ h1 st₂ h2 heq
  have hrlb : ∃ c_lb : ℝ, 0 < c_lb ∧
      ∀ st ∈ tpDomain segS segT, c_lb * |st.2 - composedEnd segT 0| ≤
        ‖tpCombExt segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st‖ := by
    obtain ⟨c_lb, hc_lb, hbd⟩ := hreg.radial_lower_bound
    refine ⟨c_lb, hc_lb, fun st hst ↦ ?_⟩
    rw [← topPolarMapExt_apply, topPolarMapExt_eq_topPolarMap segS segT hms hst, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr
        ((mem_composedDomain_iff _ _ _).mp ((mem_tpDomain_iff _ _ _).mp hst).2).2)]
    exact hbd st hst
  have hdet_pos : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0,
      t ≠ composedEnd segT 0 →
      polarDet (tpCombDerivS segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, t))
        (tpCombDerivT segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, t)) ≠ 0 := by
    intro s hs t ht htne
    rw [← topPolarMapDerivS_apply, ← topPolarMapDerivT_apply]
    exact hreg.det_jacobian_ne_zero s hs t ht
      (lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp ht).2 htne)
  have hdet_pole : ∀ s ∈ composedDomain segS 0,
      polarDet (tpCombDerivST segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
          (s, composedEnd segT 0))
        (tpCombDerivT segS segT hms
          (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
          (s, composedEnd segT 0)) ≠ 0 := by
    intro s hs
    rw [← topPolarMapDerivST_apply, ← topPolarMapDerivT_apply]
    exact hreg.det_pole_ne_zero s hs
  have hUd := uniqueDiffOn_topPolarImage hreg hmt hsegS hsegT
  have hc_ext : ∀ s ∈ composedDomain segS 0,
      tpCombExt segS segT hms c (s, composedEnd segT 0) = α ∧
        tpCombDerivT segS segT hms c (s, composedEnd segT 0) =
          inner ℝ (tpCombDerivT segS segT hms
            (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
            (s, composedEnd segT 0)) !₂[β, γ] := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩)]
      simpa [smul_eq_mul, mul_comm] using (hc_pole s hs).1
    · have hd := tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms c s hT_mem
      have heq : (fun t' ↦ tpCombExt segS segT hms c (s, t'))
          =ᶠ[𝓝[composedDomain segT 0] (composedEnd segT 0)]
          fun t' ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, t') * c p :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t' ht' ↦ by
          rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht'⟩)]
          simp [smul_eq_mul, mul_comm]
      have hd' := hd.congr_of_eventuallyEq heq.symm (by
        rw [tpCombExt_eq_on_tpDomain segS segT hms c ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hT_mem⟩)]
        simp [smul_eq_mul, mul_comm])
      rw [← hd'.derivWithin (uniqueDiffWithinAt_composedDomain_end segT hmt hsegT),
        ← topPolarMapDerivT_apply, topPolarMapDerivT_top_eq segS segT hms hmt hsegT hs]
      exact (hc_pole s hs).2
  rw [topPolarPushforward_eq_genPushforward, topPolarImage_eq_tpCombExt_image]
  rw [topPolarImage_eq_tpCombExt_image] at hUd
  exact contDiffOn_genPushforward segS segT hms hmt hsegS hsegT _ (composedEnd segT 0)
    (Or.inr rfl) hF0 hseam hrlb hdet_pos hdet_pole hUd c hc_ext

theorem contDiffOn_topPolarPushforward_of_isPolarC1Top {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hreg : IsRegularTopPolarMap segS segT hms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hc : IsPolarC1Top segS segT hms hmt hsegT c) :
    ContDiffOn ℝ 1 (topPolarPushforward segS segT hms c) (topPolarImage segS segT hms) := by
  obtain ⟨α, β, γ, hherm⟩ := (isPolarC1Top_iff_hermite segS segT hms hmt hsegT c).mp hc
  exact (contDiffOn_topPolarPushforward_of_isPolarC1Top_witness segS segT hms hmt hsegS hsegT
    hreg c α β γ hherm).1

end Papers.arxiv_2012_03229
