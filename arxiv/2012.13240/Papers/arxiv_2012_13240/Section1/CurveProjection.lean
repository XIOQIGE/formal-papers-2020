module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Matveev, V. V. Magerkin, "Robotic
   Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a
   Moving Continuum", arXiv:2012.13240 (v1), https://arxiv.org/abs/2012.13240. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13240.Section1.CurveDefs

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Topology.JordanCurve.Interval

/-!
# Section 1 Regularity of Distances and Nearest-Point Projection (`th.corr`)

This module formalizes Theorem `th.corr` (`tech.tex` lines 265--358) and local regularity of
`signedDist` and `curveProj` near `Γ(t)` (`tech.tex` line 385) for Matveev and Magerkin
(`arXiv:2012.13240v1`).

## Main declarations

* `continuous_unsignedDist`, `continuous_signedDist`: joint continuity of `ddd(r, t)` and
  `d(r, t)` (`th.corr` (i)).
* `continuousOn_curveProj`, `continuousOn_refPreimage_curveProj`: continuity of `π(r, t)` and
  its reference seed on any unique-nearest-point locus `M` (`th.corr` (ii)).
* `eq_curveProj_sub_signedDist_smul_unitNormal`: normal-offset representation
  `r = π(r, t) - d(r, t) • n(π(r, t), t)`.
* `exists_local_C2_paramLift_curveProj`, `contDiffOn_signedDist`, `contDiffOn_curveProj`,
  `thm_corr`: `C²` regularity on any open unique-nearest-point locus where
  `1 + κ(π(r, t), t) d(r, t) ≠ 0` (`th.corr` (iii)).
* `exists_open_nhds_uniqueNearest_and_contDiffOn`, `opZone_eq_setOf_signedDist`,
  `isOpen_opZone`, `AssFocal.contDiffOn_signedDist_opZone`,
  `AssFocal.contDiffOn_curveProj_opZone`: local `C²` regularity near `Γ(t)` and throughout
  the operational zone `Z_op`.

## Source correspondence

* `tech.tex` (`sec1`, lines 265--358 and 385): `th.corr` (i),
  (ii), (iii), `non-focal`, `perehod`, `first.eq`, `frenet-serr`, `impl.fin`.
-/

public section

namespace Papers.arxiv_2012_13240

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Part 1: Joint Continuity of Unsigned and Signed Distance (`th.corr` (i)) -/

private lemma uniform_paramCurve_nhds (S : MovingCurveSystem) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 t₀, ∀ s ∈ Set.Icc 0 S.P, dist (paramCurve S t s) (paramCurve S t₀ s) < ε := by
  have huc : UniformContinuousOn (Function.uncurry (paramCurve S))
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 S.P) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (contDiff_paramCurve S).continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht s hs ↦ ?_⟩
  have ht1 : |t - t₀| < 1 := (Real.dist_eq t t₀ ▸ ht).trans_le (min_le_right _ _)
  have ht_mem : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) :=
    ⟨by linarith [(abs_lt.mp ht1).1], by linarith [(abs_lt.mp ht1).2]⟩
  have ht₀_mem : t₀ ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
  have hp_dist : dist (t, s) (t₀, s) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ht.trans_le (min_le_left _ _)
  exact hδ (t, s) ⟨ht_mem, hs⟩ (t₀, s) ⟨ht₀_mem, hs⟩ hp_dist

/-- Joint continuity of the unsigned distance `ddd(r, t)` (`th.corr` (i), `tech.tex` line 269). -/
theorem continuous_unsignedDist (S : MovingCurveSystem) :
    Continuous (Function.uncurry (unsignedDist S)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ :=
    Metric.eventually_nhds_iff.mp (uniform_paramCurve_nhds S t₀ (half_pos hε))
  refine ⟨min (ε / 2) δ_t, lt_min (half_pos hε) hδ_t_pos, ?_⟩
  rintro ⟨r, t⟩ hrt
  have hr : dist r r₀ < ε / 2 :=
    (le_max_left _ _).trans_lt (hrt.trans_le (min_le_left _ _))
  have ht : dist t t₀ < δ_t :=
    (le_max_right _ _).trans_lt (hrt.trans_le (min_le_right _ _))
  have hle1 : unsignedDist S r t < unsignedDist S r₀ t₀ + ε := by
    obtain ⟨s₀, hs₀, heq₀⟩ := (curve_eq_image_Icc S t₀) ▸ curveProj_mem_curve S r₀ t₀
    calc unsignedDist S r t
        ≤ dist r (paramCurve S t s₀) := by
          rw [unsignedDist_def]
          exact Metric.infDist_le_dist_of_mem (paramCurve_mem_curve S t s₀)
      _ ≤ dist r r₀ + dist r₀ (paramCurve S t₀ s₀) +
            dist (paramCurve S t₀ s₀) (paramCurve S t s₀) :=
          dist_triangle4 _ _ _ _
      _ = dist r r₀ + unsignedDist S r₀ t₀ +
            dist (paramCurve S t s₀) (paramCurve S t₀ s₀) := by
          rw [heq₀, dist_curveProj_eq_unsignedDist, dist_comm (curveProj S r₀ t₀)]
      _ < ε / 2 + unsignedDist S r₀ t₀ + ε / 2 := by linarith [hr, hδ_t ht s₀ hs₀]
      _ = unsignedDist S r₀ t₀ + ε := by ring
  have hle2 : unsignedDist S r₀ t₀ < unsignedDist S r t + ε := by
    obtain ⟨s₁, hs₁, heq₁⟩ := (curve_eq_image_Icc S t) ▸ curveProj_mem_curve S r t
    calc unsignedDist S r₀ t₀
        ≤ dist r₀ (paramCurve S t₀ s₁) := by
          rw [unsignedDist_def]
          exact Metric.infDist_le_dist_of_mem (paramCurve_mem_curve S t₀ s₁)
      _ ≤ dist r₀ r + dist r (paramCurve S t s₁) +
            dist (paramCurve S t s₁) (paramCurve S t₀ s₁) :=
          dist_triangle4 _ _ _ _
      _ = dist r r₀ + unsignedDist S r t +
            dist (paramCurve S t s₁) (paramCurve S t₀ s₁) := by
          rw [heq₁, dist_curveProj_eq_unsignedDist, dist_comm r₀ r]
      _ < ε / 2 + unsignedDist S r t + ε / 2 := by linarith [hr, hδ_t ht s₁ hs₁]
      _ = unsignedDist S r t + ε := by ring
  simp only [Function.uncurry_apply_pair, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma windingNumber_sub_const {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγw : AbsolutelyContinuousOnInterval (fun s ↦ γ s - w) a b)
    (hw : w ∉ γ '' Set.uIcc a b) :
    TauCeti.Contour.windingNumber (fun s ↦ γ s - w) a b 0 =
      TauCeti.Contour.windingNumber γ a b w := by
  have h0 : (0 : ℂ) ∉ (fun s ↦ γ s - w) '' Set.uIcc a b := by
    rintro ⟨s, hs, heq⟩
    exact hw ⟨s, hs, sub_eq_zero.mp heq⟩
  have hderiv : deriv (fun s ↦ γ s - w) = deriv γ := funext fun s ↦ deriv_sub_const w
  rw [hγw.windingNumber_eq_integral h0, hγ.windingNumber_eq_integral hw]
  simp [hderiv]

private lemma complexParam_ac_sub (S : MovingCurveSystem) (t : ℝ) (w : ℂ) :
    AbsolutelyContinuousOnInterval (fun s ↦ e2ToComplex (paramCurve S t s) - w) 0 S.P :=
  ((((e2ToComplex.toContinuousLinearMap.contDiff.comp (contDiff_paramCurve_apply S t)).sub
    contDiff_const).of_le (by decide)).contDiffOn).absolutelyContinuousOnInterval

private lemma mem_jordanInside_iff_windingNumber_ne_zero (S : MovingCurveSystem) (t : ℝ)
    {r : E2} (hr : r ∉ curve S t) :
    e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) ↔
      TauCeti.Contour.windingNumber (fun s ↦ e2ToComplex (paramCurve S t s)) 0 S.P
        (e2ToComplex r) ≠ 0 := by
  let γ : ℝ → ℂ := fun s ↦ e2ToComplex (paramCurve S t s)
  have hac : AbsolutelyContinuousOnInterval γ 0 S.P := by
    simpa [γ] using complexParam_ac_sub S t 0
  have hclosed : γ 0 = γ S.P := by
    have h0 := (periodic_paramCurve S t 0).symm
    rw [zero_add] at h0; exact congrArg e2ToComplex h0
  have hinj : Set.InjOn γ (Set.Ico 0 S.P) := fun _ ha _ hb h ↦
    injOn_paramCurve S t ha hb (e2ToComplex.injective h)
  have himg : γ '' Set.uIcc 0 S.P = e2ToComplex '' curve S t := by
    rw [Set.uIcc_of_le S.hP.le, curve_eq_image_Icc S t, Set.image_image]
  have hnot_img : e2ToComplex r ∉ γ '' Set.uIcc 0 S.P := by
    rw [himg]; rintro ⟨r', hr', heq⟩; exact hr (e2ToComplex.injective heq ▸ hr')
  constructor
  · intro hin
    rw [← himg] at hin
    rw [hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff S.hP hclosed hinj
      (TauCeti.mem_jordanInside_iff.mp hin)]
    exact Int.cast_ne_zero.mpr (hac.jordanSign_ne_zero S.hP hclosed hinj)
  · intro hw
    have hhull : e2ToComplex r ∈ TauCeti.filledHull (γ '' Set.uIcc 0 S.P) := by
      by_contra hnot
      exact hw (hac.windingNumber_eq_zero_of_notMem_filledHull hclosed hnot)
    rw [← himg]
    exact TauCeti.mem_jordanInside_iff.mpr ⟨hhull, hnot_img⟩

/-- Joint continuity of the signed distance `d(r, t)` (`th.corr` (i), `tech.tex` line 269). -/
theorem continuous_signedDist (S : MovingCurveSystem) :
    Continuous (Function.uncurry (signedDist S)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, t₀⟩
  by_cases hr₀ : r₀ ∈ curve S t₀
  · have hd0 : signedDist S r₀ t₀ = 0 := signedDist_eq_zero_iff.mpr hr₀
    have hu0 : unsignedDist S r₀ t₀ = 0 := unsignedDist_eq_zero_iff.mpr hr₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_unsignedDist S).continuousAt ε hε
    refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩
    have h1 := hδ hp
    change |unsignedDist S p.1 p.2 - unsignedDist S r₀ t₀| < ε at h1
    change |signedDist S p.1 p.2 - signedDist S r₀ t₀| < ε
    rw [hd0, sub_zero, abs_signedDist_eq_unsignedDist]
    rw [hu0, sub_zero, abs_of_nonneg (unsignedDist_nonneg S _ _)] at h1
    exact h1
  · set δ : ℝ := unsignedDist S r₀ t₀
    have hδ_pos : 0 < δ :=
      lt_of_le_of_ne (unsignedDist_nonneg S r₀ t₀) (Ne.symm (mt unsignedDist_eq_zero_iff.mp hr₀))
    obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ :=
      Metric.eventually_nhds_iff.mp (uniform_paramCurve_nhds S t₀ (half_pos hδ_pos))
    have hsign_const : ∀ᶠ p : E2 × ℝ in 𝓝 (r₀, t₀),
        (e2ToComplex p.1 ∈ TauCeti.jordanInside (e2ToComplex '' curve S p.2)) ↔
          (e2ToComplex r₀ ∈ TauCeti.jordanInside (e2ToComplex '' curve S t₀)) := by
      refine Metric.eventually_nhds_iff.mpr
        ⟨min (δ / 2) δ_t, lt_min (half_pos hδ_pos) hδ_t_pos, ?_⟩
      rintro ⟨r, t⟩ hrt
      have hr : dist r r₀ < δ / 2 :=
        (le_max_left _ _).trans_lt (hrt.trans_le (min_le_left _ _))
      have ht : dist t t₀ < δ_t :=
        (le_max_right _ _).trans_lt (hrt.trans_le (min_le_right _ _))
      let γ₀ : ℝ → ℂ := fun s ↦ e2ToComplex (paramCurve S t₀ s) - e2ToComplex r₀
      let γ₁ : ℝ → ℂ := fun s ↦ e2ToComplex (paramCurve S t s) - e2ToComplex r
      have hlt : ∀ s ∈ Set.uIcc 0 S.P, dist (γ₁ s) (γ₀ s) < dist (γ₀ s) 0 := fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 S.P := Set.uIcc_of_le S.hP.le ▸ hs
        have hdiff : γ₁ s - γ₀ s =
            e2ToComplex (paramCurve S t s - paramCurve S t₀ s) - e2ToComplex (r - r₀) := by
          simp only [γ₁, γ₀, map_sub]; ring
        have h1 : dist (γ₁ s) (γ₀ s) < δ := by
          rw [dist_eq_norm, hdiff]
          calc ‖e2ToComplex (paramCurve S t s - paramCurve S t₀ s) - e2ToComplex (r - r₀)‖
              ≤ ‖e2ToComplex (paramCurve S t s - paramCurve S t₀ s)‖ + ‖e2ToComplex (r - r₀)‖ :=
                norm_sub_le _ _
            _ = dist (paramCurve S t s) (paramCurve S t₀ s) + dist r r₀ := by
                rw [norm_e2ToComplex, norm_e2ToComplex, dist_eq_norm, dist_eq_norm]
            _ < δ / 2 + δ / 2 := add_lt_add (hδ_t ht s hs') hr
            _ = δ := add_halves δ
        have h2 : δ ≤ dist (γ₀ s) 0 := by
          rw [dist_zero_right]
          have hnorm : ‖γ₀ s‖ = dist r₀ (paramCurve S t₀ s) := by
            simp only [γ₀, ← map_sub, norm_e2ToComplex, dist_eq_norm, norm_sub_rev]
          dsimp only [δ]
          rw [hnorm, unsignedDist_def]
          exact Metric.infDist_le_dist_of_mem (paramCurve_mem_curve S t₀ s)
        exact h1.trans_le h2
      have hr_not : r ∉ curve S t := by
        rw [curve_eq_image_Icc]
        rintro ⟨s, hs, rfl⟩
        have h1 := hlt s (Set.uIcc_of_le S.hP.le ▸ hs)
        have h0 : γ₁ s = 0 := by simp [γ₁]
        rw [h0, dist_zero_left, dist_zero_right] at h1
        exact lt_irrefl _ h1
      have hclosed₀ : γ₀ 0 = γ₀ S.P := by
        have h0 := (periodic_paramCurve S t₀ 0).symm
        rw [zero_add] at h0; simp [γ₀, h0]
      have hclosed₁ : γ₁ 0 = γ₁ S.P := by
        have h0 := (periodic_paramCurve S t 0).symm
        rw [zero_add] at h0; simp [γ₁, h0]
      have hnot_img₀ : e2ToComplex r₀ ∉ (fun s ↦ e2ToComplex (paramCurve S t₀ s)) ''
          Set.uIcc 0 S.P := by
        rw [Set.uIcc_of_le S.hP.le, ← Set.image_image, ← curve_eq_image_Icc]
        rintro ⟨q, hq, heq⟩; exact hr₀ (e2ToComplex.injective heq ▸ hq)
      have hnot_img₁ : e2ToComplex r ∉ (fun s ↦ e2ToComplex (paramCurve S t s)) ''
          Set.uIcc 0 S.P := by
        rw [Set.uIcc_of_le S.hP.le, ← Set.image_image, ← curve_eq_image_Icc]
        rintro ⟨q, hq, heq⟩; exact hr_not (e2ToComplex.injective heq ▸ hq)
      have hw := (complexParam_ac_sub S t₀ (e2ToComplex r₀)).windingNumber_eq_of_dist_lt_dist
        (complexParam_ac_sub S t (e2ToComplex r)) hclosed₀ hclosed₁ hlt
      rw [windingNumber_sub_const (by simpa using complexParam_ac_sub S t₀ 0)
            (complexParam_ac_sub S t₀ _) hnot_img₀,
          windingNumber_sub_const (by simpa using complexParam_ac_sub S t 0)
            (complexParam_ac_sub S t _) hnot_img₁] at hw
      rw [mem_jordanInside_iff_windingNumber_ne_zero S t hr_not,
        mem_jordanInside_iff_windingNumber_ne_zero S t₀ hr₀, hw]
    by_cases hin₀ : e2ToComplex r₀ ∈ TauCeti.jordanInside (e2ToComplex '' curve S t₀)
    · have hev_eq : (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) =ᶠ[𝓝 (r₀, t₀)]
          fun p : E2 × ℝ ↦ -unsignedDist S p.1 p.2 :=
        hsign_const.mono fun p hp ↦ by
          classical
          dsimp only
          rw [signedDist_def]; split_ifs with h
          · rfl
          · exact False.elim (h (hp.mpr hin₀))
      exact ((continuous_unsignedDist S).continuousAt.neg).congr hev_eq.symm
    · have hev_eq : (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) =ᶠ[𝓝 (r₀, t₀)]
          fun p : E2 × ℝ ↦ unsignedDist S p.1 p.2 :=
        hsign_const.mono fun p hp ↦ by
          classical
          dsimp only
          rw [signedDist_def]; split_ifs with h
          · exact False.elim (hin₀ (hp.mp h))
          · rfl
      exact (continuous_unsignedDist S).continuousAt.congr hev_eq.symm

/-! ### Part 2: Continuity of Projection and Reference Preimage (`th.corr` (ii)) -/

/-- Continuity of the nearest-point projection `π(r, t)` on any unique-nearest-point locus `M`
(`th.corr` (ii), `tech.tex` line 270). -/
theorem continuousOn_curveProj (S : MovingCurveSystem) {M : Set (E2 × ℝ)}
    (hM : ∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1) :
    ContinuousOn (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) M := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_seqContinuous]
  intro u p₀ hu
  by_contra hnot
  rw [tendsto_atTop_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hp₀U, hU_open, hinf⟩ := hnot
  choose φ hφ_ge hφ_not using hinf
  let ψ : ℕ → ℕ := Nat.rec (φ 0) fun k prev ↦ φ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (ψ k + 1))
  have hψ_not : ∀ k, curveProj S (u (ψ k)).1.1 (u (ψ k)).1.2 ∉ U := fun k ↦ by
    cases k with
    | zero => exact hφ_not 0
    | succ k => exact hφ_not (ψ k + 1)
  have hs_ex : ∀ k, ∃ s ∈ Set.Icc 0 S.P,
      paramCurve S (u (ψ k)).1.2 s = curveProj S (u (ψ k)).1.1 (u (ψ k)).1.2 := fun k ↦ by
    have hmem := curveProj_mem_curve S (u (ψ k)).1.1 (u (ψ k)).1.2
    rw [curve_eq_image_Icc] at hmem
    exact hmem
  choose s hs_mem hs_eq using hs_ex
  obtain ⟨s_lim, hs_lim_mem, α, hα_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hu_sub : Tendsto (fun k ↦ (u (ψ (α k))).1) atTop (𝓝 p₀.1) :=
    (continuous_subtype_val.tendsto p₀ |>.comp hu).comp (hψ_mono.comp hα_mono).tendsto_atTop
  have hproj_lim : Tendsto (fun k ↦ curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) atTop
      (𝓝 (paramCurve S p₀.1.2 s_lim)) := by
    have h1 : (fun k ↦ curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) =
        fun k ↦ Function.uncurry (paramCurve S) ((u (ψ (α k))).1.2, s (α k)) :=
      funext fun k ↦ (hs_eq (α k)).symm
    rw [h1]
    exact (contDiff_paramCurve S).continuous.continuousAt.tendsto.comp
      ((continuous_snd.tendsto p₀.1 |>.comp hu_sub).prodMk_nhds hs_lim)
  have hdist_lim : dist p₀.1.1 (paramCurve S p₀.1.2 s_lim) = unsignedDist S p₀.1.1 p₀.1.2 := by
    have ht1 : Tendsto (fun k ↦ dist (u (ψ (α k))).1.1 (curveProj S (u (ψ (α k))).1.1
        (u (ψ (α k))).1.2)) atTop (𝓝 (dist p₀.1.1 (paramCurve S p₀.1.2 s_lim))) :=
      (continuous_fst.tendsto p₀.1 |>.comp hu_sub).dist hproj_lim
    have ht2 : Tendsto (fun k ↦ unsignedDist S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) atTop
        (𝓝 (unsignedDist S p₀.1.1 p₀.1.2)) :=
      (continuous_unsignedDist S).continuousAt.tendsto.comp hu_sub
    have heq_fun : (fun k ↦ dist (u (ψ (α k))).1.1 (curveProj S (u (ψ (α k))).1.1
        (u (ψ (α k))).1.2)) =
        fun k ↦ unsignedDist S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2 :=
      funext fun k ↦ dist_curveProj_eq_unsignedDist S _ _
    rw [heq_fun] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [unsignedDist_def] at hdist_lim
  have hmem_proj : paramCurve S p₀.1.2 s_lim ∈ Metric.metricProjSet (curve S p₀.1.2) p₀.1.1 :=
    Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr
      ⟨paramCurve_mem_curve S p₀.1.2 s_lim, hdist_lim⟩
  have heq_proj : paramCurve S p₀.1.2 s_lim = curveProj S p₀.1.1 p₀.1.2 := by
    rw [curveProj_def]
    exact Metric.eq_nearestPointProj_of_mem_unpSet
      (Metric.mem_unpSet_iff.mpr (hM p₀.1 p₀.2)) hmem_proj
  rw [heq_proj] at hproj_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hproj_lim.eventually (hU_open.mem_nhds hp₀U))
  exact hψ_not (α N) (hN N le_rfl)

/-- Continuity of the lifted reference seed `q_*(π(r, t), t) ∈ Γ_ref` on any unique-nearest-point
locus `M`. -/
theorem continuousOn_refPreimage_curveProj (S : MovingCurveSystem) {M : Set (E2 × ℝ)}
    (hM : ∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1) :
    ContinuousOn (fun p : E2 × ℝ ↦ refPreimage S (curveProj S p.1 p.2) p.2) M := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_seqContinuous]
  intro u p₀ hu
  have hcomp_ref : IsCompact (refCurve S) := by
    rw [refCurve_def, range_gammaRef_eq_image_Icc]
    exact isCompact_Icc.image S.contDiff_gammaRef.continuous
  by_contra hnot
  rw [tendsto_atTop_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hp₀U, hU_open, hinf⟩ := hnot
  choose φ hφ_ge hφ_not using hinf
  let ψ : ℕ → ℕ := Nat.rec (φ 0) fun k prev ↦ φ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (ψ k + 1))
  have hψ_not : ∀ k, refPreimage S (curveProj S (u (ψ k)).1.1 (u (ψ k)).1.2) (u (ψ k)).1.2 ∉ U :=
    fun k ↦ by
      cases k with
      | zero => exact hφ_not 0
      | succ k => exact hφ_not (ψ k + 1)
  have hq_mem : ∀ k, refPreimage S (curveProj S (u (ψ k)).1.1 (u (ψ k)).1.2) (u (ψ k)).1.2 ∈
      refCurve S := fun k ↦ refPreimage_mem_refCurve (curveProj_mem_curve S _ _)
  obtain ⟨q_lim, hq_lim_mem, α, hα_mono, hq_lim⟩ := hcomp_ref.tendsto_subseq hq_mem
  have hu_sub : Tendsto (fun k ↦ (u (ψ (α k))).1) atTop (𝓝 p₀.1) :=
    (continuous_subtype_val.tendsto p₀ |>.comp hu).comp (hψ_mono.comp hα_mono).tendsto_atTop
  have hΦ_cont : ContinuousAt (Function.uncurry S.Phi) (q_lim, p₀.1.2) :=
    (S.contDiffOn_Phi.continuousOn.continuousAt
      ((S.isOpen_Ostar.prod isOpen_univ).mem_nhds
        ⟨S.refCurve_subset_Ostar (refCurve_def S ▸ hq_lim_mem), trivial⟩))
  have hΦ_lim1 : Tendsto (fun k ↦ curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) atTop
      (𝓝 (S.Phi q_lim p₀.1.2)) := by
    have heq : (fun k ↦ curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) =
        fun k ↦ Function.uncurry S.Phi
          (refPreimage S (curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) (u (ψ (α k))).1.2,
           (u (ψ (α k))).1.2) :=
      funext fun k ↦ (Phi_refPreimage (curveProj_mem_curve S _ _)).symm
    rw [heq]
    exact hΦ_cont.tendsto.comp (hq_lim.prodMk_nhds (continuous_snd.tendsto p₀.1 |>.comp hu_sub))
  have hΦ_lim2 : Tendsto (fun k ↦ curveProj S (u (ψ (α k))).1.1 (u (ψ (α k))).1.2) atTop
      (𝓝 (curveProj S p₀.1.1 p₀.1.2)) :=
    ((continuousOn_iff_continuous_domRestrict.mp (continuousOn_curveProj S hM)).tendsto p₀).comp
      (hu.comp (hψ_mono.comp hα_mono).tendsto_atTop)
  have hΦ_eq : S.Phi q_lim p₀.1.2 = curveProj S p₀.1.1 p₀.1.2 :=
    tendsto_nhds_unique hΦ_lim1 hΦ_lim2
  have hq_eq : q_lim = refPreimage S (curveProj S p₀.1.1 p₀.1.2) p₀.1.2 := by
    rw [← hΦ_eq]
    exact (refPreimage_eq_of_mem hq_lim_mem).symm
  rw [hq_eq] at hq_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq_lim.eventually (hU_open.mem_nhds hp₀U))
  exact hψ_not (α N) (hN N le_rfl)

/-! ### Part 3: Normal-Offset Identity and `C²` Regularity (`th.corr` (iii)) -/

private lemma e2_orth_decomp (v τ : E2) (hτ : ‖τ‖ = 1) :
    ⟪v, τ⟫_ℝ • τ + ⟪v, EuclideanGeometry.rot90 τ⟫_ℝ • EuclideanGeometry.rot90 τ = v := by
  have hsq : τ 0 ^ 2 + τ 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hτ
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, star_trivial, one_pow] at h1
    linear_combination h1
  ext i; fin_cases i
  · change ⟪v, τ⟫_ℝ * τ 0 + ⟪v, EuclideanGeometry.rot90 τ⟫_ℝ * (EuclideanGeometry.rot90 τ) 0 = v 0
    rw [EuclideanGeometry.rot90_apply_zero, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, star_trivial,
      EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
    linear_combination v 0 * hsq
  · change ⟪v, τ⟫_ℝ * τ 1 + ⟪v, EuclideanGeometry.rot90 τ⟫_ℝ * (EuclideanGeometry.rot90 τ) 1 = v 1
    rw [EuclideanGeometry.rot90_apply_one, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, star_trivial,
      EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
    linear_combination v 1 * hsq

private lemma paramCurve_shift_floor (S : MovingCurveSystem) (t x : ℝ) :
    x - (⌊x / S.P⌋ : ℝ) * S.P ∈ Set.Ico 0 S.P ∧
      paramCurve S t (x - (⌊x / S.P⌋ : ℝ) * S.P) = paramCurve S t x := by
  have hlo : (⌊x / S.P⌋ : ℝ) * S.P ≤ x := (le_div_iff₀ S.hP).mp (Int.floor_le _)
  have hhi : x < ((⌊x / S.P⌋ : ℝ) + 1) * S.P := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one _)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  simpa [sub_eq_add_neg, zsmul_eq_mul] using
    (periodic_paramCurve S t).sub_zsmul_eq (x := x) ⌊x / S.P⌋

private lemma eq_of_paramCurve_eq_of_sub_mem_Ico (S : MovingCurveSystem) (t s u : ℝ)
    (heq : paramCurve S t s = paramCurve S t u) (hsub : s - u ∈ Set.Ico 0 S.P) : s = u := by
  have ha := paramCurve_shift_floor S t s
  have hb := paramCurve_shift_floor S t u
  have hinj := injOn_paramCurve S t ha.1 hb.1 (ha.2.trans (heq.trans hb.2.symm))
  have hk : s - u = ((⌊s / S.P⌋ - ⌊u / S.P⌋ : ℤ) : ℝ) * S.P := by push_cast; linarith
  have hper : paramCurve S t (s - u) = paramCurve S t 0 := by
    set m : ℤ := ⌊s / S.P⌋ - ⌊u / S.P⌋
    have h1 := (periodic_paramCurve S t).sub_zsmul_eq (x := m • S.P) m
    rw [sub_self, zsmul_eq_mul] at h1
    rw [hk]; exact h1.symm
  have h0 := injOn_paramCurve S t hsub ⟨le_rfl, S.hP⟩ hper
  linarith

private lemma ac_shifted_paramCurve (S : MovingCurveSystem) (t d : ℝ) :
    AbsolutelyContinuousOnInterval (fun u ↦ e2ToComplex (paramCurve S t (u + d))) 0 S.P :=
  (((e2ToComplex.toContinuousLinearMap.contDiff.comp ((contDiff_paramCurve_apply S t).comp
    (contDiff_id.add contDiff_const))).of_le
      (by decide)).contDiffOn).absolutelyContinuousOnInterval

private lemma injOn_shifted_paramCurve (S : MovingCurveSystem) (t d : ℝ) :
    Set.InjOn (fun u ↦ e2ToComplex (paramCurve S t (u + d))) (Set.Ico 0 S.P) := by
  intro a ha b hb hab
  have h1 := e2ToComplex.injective hab
  obtain ⟨hsa, heqa⟩ := paramCurve_shift_floor S t (a + d)
  obtain ⟨hsb, heqb⟩ := paramCurve_shift_floor S t (b + d)
  have hinj' := injOn_paramCurve S t hsa hsb (heqa.trans (h1.trans heqb.symm))
  have hdiff : ((⌊(a + d) / S.P⌋ : ℝ) - ⌊(b + d) / S.P⌋) * S.P = a - b := by linarith
  have hlt : |a - b| < S.P :=
    abs_sub_lt_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have hfloor : (⌊(a + d) / S.P⌋ - ⌊(b + d) / S.P⌋ : ℤ) = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ (|⌊(a + d) / S.P⌋ - ⌊(b + d) / S.P⌋| : ℤ) := by
      exact_mod_cast Int.one_le_abs hne
    have hgeP : S.P ≤ |a - b| := by
      rw [← hdiff, abs_mul, abs_of_pos S.hP, ← Int.cast_sub, ← Int.cast_abs]
      exact le_mul_of_one_le_left S.hP.le hge1
    linarith
  have hcz : (⌊(a + d) / S.P⌋ : ℝ) - ⌊(b + d) / S.P⌋ = 0 := by exact_mod_cast hfloor
  rw [hcz, zero_mul] at hdiff; linarith

/-- The inward unit normal `n(γ(s, t), t)` equals the `+π/2` rotation `rot90(τ(γ(s, t), t))`
(`tech.tex` line 183). -/
theorem unitNormalParam_eq_rot90 (S : MovingCurveSystem) (t s : ℝ) :
    unitNormalParam S t s = EuclideanGeometry.rot90 (unitTangentParam S t s) := by
  set τ := unitTangentParam S t s
  set n := unitNormalParam S t s
  set c : ℝ := ⟪n, EuclideanGeometry.rot90 τ⟫_ℝ
  have hn_decomp : n = c • EuclideanGeometry.rot90 τ := by
    have hd := e2_orth_decomp n τ (norm_unitTangentParam S t s)
    have horth : ⟪n, τ⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_unitTangentParam_unitNormalParam S t s
    rw [horth, zero_smul, zero_add] at hd
    exact hd.symm
  have habs_c : |c| = 1 := by
    have hn1 : ‖n‖ = 1 := norm_unitNormalParam S t s
    rw [hn_decomp, norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_rot90,
      norm_unitTangentParam, mul_one] at hn1
    exact hn1
  rcases abs_eq zero_le_one |>.mp habs_c with hc1 | hcm1
  · rw [hn_decomp, hc1, one_smul]
  · exfalso
    have hn_neg : n = -EuclideanGeometry.rot90 τ := by rw [hn_decomp, hcm1, neg_one_smul]
    let F : ℝ → ℂ := fun u ↦ e2ToComplex (paramCurve S t (u + (s - S.P / 2)))
    have hac : AbsolutelyContinuousOnInterval F 0 S.P := ac_shifted_paramCurve S t (s - S.P / 2)
    have hclosed : F 0 = F S.P := by
      simp [F, zero_add, add_comm S.P, periodic_paramCurve S t (s - S.P / 2)]
    have hinj : Set.InjOn F (Set.Ico 0 S.P) := injOn_shifted_paramCurve S t (s - S.P / 2)
    have hjord : TauCeti.Contour.jordanSign F 0 S.P = orientSign S := by
      let G : ℝ → ℝ → ℂ := fun θ u ↦ e2ToComplex (paramCurve S t (u + θ * (s - S.P / 2)))
      have hg : TauCeti.Contour.jordanSign (G 1) 0 S.P =
          TauCeti.Contour.jordanSign (G 0) 0 S.P := by
        have hcont : Continuous (Function.uncurry G) :=
          e2ToComplex.continuous.comp ((contDiff_paramCurve_apply S t).continuous.comp
            (continuous_snd.add (continuous_fst.mul continuous_const)))
        have hacG : ∀ θ, AbsolutelyContinuousOnInterval (G θ) 0 S.P :=
          fun θ ↦ ac_shifted_paramCurve S t (θ * (s - S.P / 2))
        have hclG : ∀ θ, G θ 0 = G θ S.P := fun θ ↦ by
          simp [G, zero_add, add_comm S.P, periodic_paramCurve S t (θ * (s - S.P / 2))]
        have hinjG : ∀ θ, Set.InjOn (G θ) (Set.Ico 0 S.P) :=
          fun θ ↦ injOn_shifted_paramCurve S t (θ * (s - S.P / 2))
        let g : ℝ → ℤ := fun u ↦ TauCeti.Contour.jordanSign (G u) 0 S.P
        have hloc : IsLocallyConstant g := by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro t₀
          have hc₀ : Continuous (G t₀) := hcont.comp (continuous_const.prodMk continuous_id)
          have hC₀ : TauCeti.IsJordanCurve (G t₀ '' Set.uIcc 0 S.P) := by
            rw [Set.uIcc_of_le S.hP.le]
            exact TauCeti.isJordanCurve_image_Icc S.hP hc₀.continuousOn (hclG t₀) (hinjG t₀)
          obtain ⟨z₀, hz₀⟩ := hC₀.jordanInside_nonempty
          rw [TauCeti.mem_jordanInside_iff] at hz₀
          obtain ⟨sₘ, hsₘ, hsₘ_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr S.hP.le⟩
            (hc₀.dist continuous_const).continuousOn
          have hm_pos : 0 < dist (G t₀ sₘ) z₀ :=
            dist_pos.mpr fun h ↦ hz₀.2 ⟨sₘ, Set.uIcc_of_le S.hP.le ▸ hsₘ, h⟩
          have huc : UniformContinuousOn (Function.uncurry G)
              (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 S.P) :=
            (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont.continuousOn
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc _ hm_pos
          refine Metric.eventually_nhds_iff.mpr
            ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun {u} hu ↦ ?_⟩
          have hu_mem : u ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
            have h1' : |u - t₀| < 1 := (Real.dist_eq u t₀ ▸ hu).trans_le (min_le_right _ _)
            exact ⟨by linarith [(abs_lt.mp h1').1], by linarith [(abs_lt.mp h1').2]⟩
          have hlt : ∀ x ∈ Set.uIcc 0 S.P, dist (G u x) (G t₀ x) < dist (G t₀ x) z₀ := fun x hx ↦ by
            have hx' : x ∈ Set.Icc 0 S.P := Set.uIcc_of_le S.hP.le ▸ hx
            have hdp : dist (u, x) (t₀, x) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact hu.trans_le (min_le_left _ _)
            exact (hδ (u, x) ⟨hu_mem, hx'⟩ (t₀, x) ⟨⟨by linarith, by linarith⟩, hx'⟩ hdp).trans_le
              (hsₘ_min hx')
          have hz₀_not : z₀ ∉ G u '' Set.uIcc 0 S.P := by
            rintro ⟨x, hx, heq⟩
            have h1' := hlt x hx; rw [heq, dist_comm] at h1'; exact lt_irrefl _ h1'
          have hw_eq := (hacG t₀).windingNumber_eq_of_dist_lt_dist (hacG u) (hclG t₀) (hclG u) hlt
          have hw₀ := (hacG t₀).windingNumber_eq_jordanSign_of_mem_filledHull_sdiff S.hP
            (hclG t₀) (hinjG t₀) hz₀
          have hg₀_ne : (g t₀ : ℂ) ≠ 0 := by
            rcases (hacG t₀).jordanSign_eq_one_or_neg_one S.hP (hclG t₀) (hinjG t₀) with h | h <;>
              simp [g, h]
          have hz₀_hull : z₀ ∈ TauCeti.filledHull (G u '' Set.uIcc 0 S.P) := by
            by_contra hnot
            have h0 := (hacG u).windingNumber_eq_zero_of_notMem_filledHull (hclG u) hnot
            rw [hw_eq, hw₀] at h0; exact hg₀_ne h0
          have hwu := (hacG u).windingNumber_eq_jordanSign_of_mem_filledHull_sdiff S.hP
            (hclG u) (hinjG u) ⟨hz₀_hull, hz₀_not⟩
          exact Int.cast_inj.mp (hwu.symm.trans (hw_eq.trans hw₀))
        exact congrFun (hloc.eq_const 0) 1
      have hG1 : G 1 = F := funext fun u ↦ by simp [G, F]
      have hG0 : G 0 = fun u ↦ e2ToComplex (paramCurve S t u) := funext fun u ↦ by simp [G]
      rw [← hG1, hg, hG0, jordanSign_paramCurve_eq S t]
    have himg : F '' Set.uIcc 0 S.P = e2ToComplex '' curve S t := by
      rw [Set.uIcc_of_le S.hP.le, curve_eq_image_Icc S t, Set.image_image]
      ext z; simp only [Set.mem_image, F]
      refine ⟨fun ⟨u, _, h⟩ ↦ ?_, fun ⟨u, hu, h⟩ ↦ ?_⟩
      · obtain ⟨hu', heq⟩ := paramCurve_shift_floor S t (u + (s - S.P / 2))
        exact ⟨_, Set.Ico_subset_Icc_self hu', h ▸ congrArg e2ToComplex heq⟩
      · obtain ⟨hv, _⟩ := paramCurve_shift_floor S t (u - (s - S.P / 2))
        refine ⟨_, Set.Ico_subset_Icc_self hv, ?_⟩
        have hper := (periodic_paramCurve S t).sub_zsmul_eq (x := u) ⌊(u - (s - S.P / 2)) / S.P⌋
        rw [sub_eq_add_neg, zsmul_eq_mul] at hper
        have heq : paramCurve S t (u - (s - S.P / 2) - ⌊(u - (s - S.P / 2)) / S.P⌋ * S.P +
            (s - S.P / 2)) = paramCurve S t u := by
          have hidx : u - (s - S.P / 2) - ⌊(u - (s - S.P / 2)) / S.P⌋ * S.P + (s - S.P / 2) =
              u - ⌊(u - (s - S.P / 2)) / S.P⌋ * S.P := by ring
          rw [hidx]; exact hper
        exact (congrArg e2ToComplex heq).trans h
    have hd : HasDerivAt F (e2ToComplex (deriv (paramCurve S t) s)) (S.P / 2) := by
      have hγ := ((contDiff_paramCurve_apply S t).differentiable (by decide) s).hasDerivAt
      have harg : HasDerivAt (fun u ↦ u + (s - S.P / 2)) 1 (S.P / 2) := by
        simpa using (hasDerivAt_id (S.P / 2)).add_const (s - S.P / 2)
      have heq : S.P / 2 + (s - S.P / 2) = s := by ring
      have hc := (heq.symm ▸ hγ : HasDerivAt (paramCurve S t) (deriv (paramCurve S t) s)
        (S.P / 2 + (s - S.P / 2))).scomp (S.P / 2) harg
      rw [one_smul] at hc; exact hasDerivAt_e2ToComplex_comp hc
    have hv_ne : e2ToComplex (deriv (paramCurve S t) s) ≠ 0 := fun h0 ↦
      deriv_paramCurve_ne_zero S t s (e2ToComplex.injective (h0.trans (map_zero _).symm))
    have hev := hac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
      hclosed hinj ⟨by linarith [S.hP], by linarith [S.hP]⟩ hd hv_ne
    rw [himg, hjord] at hev
    have hspeed : 0 < ‖deriv (paramCurve S t) s‖ :=
      norm_pos_iff.mpr (deriv_paramCurve_ne_zero S t s)
    have htend : Tendsto (fun h : ℝ ↦ h * ‖deriv (paramCurve S t) s‖⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ mul_pos hh (inv_pos.mpr hspeed)⟩
      have hc0 : ContinuousAt (fun h : ℝ ↦ h * ‖deriv (paramCurve S t) s‖⁻¹) 0 :=
        (continuous_id.mul continuous_const).continuousAt
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hev_out : ∀ᶠ h : ℝ in 𝓝[>] 0,
        e2ToComplex (paramCurve S t s - h • EuclideanGeometry.rot90 τ) ∈
          TauCeti.jordanOutside (e2ToComplex '' curve S t) := by
      refine (htend.eventually hev).mono fun h hh ↦ ?_
      have hvec : (h * ‖deriv (paramCurve S t) s‖⁻¹) •
          ((orientSign S : ℝ) • (Complex.I * e2ToComplex (deriv (paramCurve S t) s))) =
          e2ToComplex (h • EuclideanGeometry.rot90 τ) := by
        simp only [τ, unitTangentParam_def, EuclideanGeometry.rot90_smul,
          EuclideanGeometry.planarUnitTangent_def, map_smul, e2ToComplex_rot90,
          curveParamBeta_def, smul_smul]
        congr 1; ring
      have hF0 : F (S.P / 2) = e2ToComplex (paramCurve S t s) := by
        dsimp only [F]; congr 2; ring
      have h2 := hh.2
      rw [hF0, hvec, ← map_sub] at h2
      exact TauCeti.mem_jordanOutside_iff.mpr h2
    obtain ⟨h, hh⟩ := ((eventually_mem_jordanInside_unitNormalParam S t s).and hev_out).exists
    have hin_pt : e2ToComplex (paramCurve S t s + h • n) ∈
        TauCeti.jordanInside (e2ToComplex '' curve S t) := hh.1.1
    rw [hn_neg, smul_neg, ← sub_eq_add_neg] at hin_pt
    exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hin_pt hh.2

private lemma eq_of_mem_metricProjSet {S : MovingCurveSystem} {r p : E2} {t : ℝ}
    (hπ : p ∈ Metric.metricProjSet (curve S t) r) :
    r = p - signedDist S r t • unitNormal S p t := by
  have hπ_curve : p ∈ curve S t := (Metric.mem_metricProjSet_iff.mp hπ).1
  have hπ_min : ∀ q ∈ curve S t, dist r p ≤ dist r q := (Metric.mem_metricProjSet_iff.mp hπ).2
  have hdist : dist r p = unsignedDist S r t := by
    rw [unsignedDist_def]
    exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hπ).2
  set s := paramPreimage S p t
  have hs_eq : paramCurve S t s = p := paramCurve_paramPreimage hπ_curve
  have hmin : IsLocalMin (fun u ↦ (1 / 2 : ℝ) * ‖paramCurve S t u - r‖ ^ 2) s := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hle : ‖p - r‖ ≤ ‖paramCurve S t u - r‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using
        hπ_min (paramCurve S t u) (paramCurve_mem_curve S t u)
    dsimp only; rw [hs_eq]; gcongr
  have hdiff : DifferentiableAt ℝ (paramCurve S t) s :=
    (contDiff_paramCurve_apply S t).differentiable (by decide) s
  have horth_deriv : ⟪p - r, deriv (paramCurve S t) s⟫_ℝ = 0 := by
    have h1 := EuclideanGeometry.inner_fderiv_eq_zero_of_isLocalMin_half_norm_sq hmin hdiff 1
    rw [hs_eq] at h1; exact h1
  have horth_tan : ⟪r - p, unitTangent S p t⟫_ℝ = 0 := by
    rw [← hs_eq, unitTangent_paramCurve, unitTangentParam_def,
      EuclideanGeometry.planarUnitTangent_def, smul_smul, real_inner_smul_right,
      show r - paramCurve S t s = -(paramCurve S t s - r) by abel, inner_neg_left, hs_eq,
      horth_deriv, neg_zero, mul_zero]
  set c : ℝ := ⟪r - p, unitNormal S p t⟫_ℝ
  have hdecomp : r - p = c • unitNormal S p t := by
    have hn_rot : unitNormal S p t = EuclideanGeometry.rot90 (unitTangent S p t) := by
      rw [← hs_eq, unitNormal_paramCurve, unitTangent_paramCurve]
      exact unitNormalParam_eq_rot90 S t s
    have hd := e2_orth_decomp (r - p) (unitTangent S p t) (norm_unitTangent S p t)
    rw [horth_tan, zero_smul, zero_add, ← hn_rot] at hd
    exact hd.symm
  have habs_c : |c| = unsignedDist S r t := by
    rw [← hdist, dist_eq_norm, hdecomp, norm_smul, Real.norm_eq_abs, norm_unitNormal, mul_one]
  suffices hc : c = -signedDist S r t by
    calc r = p + c • unitNormal S p t := eq_add_of_sub_eq' hdecomp
      _ = p - signedDist S r t • unitNormal S p t := by rw [hc, neg_smul, ← sub_eq_add_neg]
  by_cases hc0 : c = 0
  · have hr_eq : r = p := sub_eq_zero.mp (by rw [hdecomp, hc0, zero_smul])
    have hd0 : signedDist S r t = 0 := signedDist_eq_zero_iff.mpr (hr_eq ▸ hπ_curve)
    rw [hc0, hd0, neg_zero]
  · have habs_pos : 0 < |c| := abs_pos.mpr hc0
    let seg : Set ℂ := (fun θ : ℝ ↦ e2ToComplex (p + (θ * c) • unitNormal S p t)) '' Set.Ioc 0 1
    have hseg_pre : IsPreconnected seg := isPreconnected_Ioc.image _
      (e2ToComplex.continuous.comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
    have hseg_disj : Disjoint seg (e2ToComplex '' curve S t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨θ, hθ, rfl⟩ ⟨q, hq, heq⟩
      have hq_eq : p + (θ * c) • unitNormal S p t = q := (e2ToComplex.injective heq).symm
      have hlt : dist r q < dist r p := by
        have hrq : r - q = ((1 - θ) * c) • unitNormal S p t := by
          have hrπ : r = p + c • unitNormal S p t := eq_add_of_sub_eq' hdecomp
          rw [← hq_eq, hrπ]; module
        rw [dist_eq_norm, hrq, norm_smul, Real.norm_eq_abs, norm_unitNormal, mul_one,
          abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), hdist, ← habs_c]
        nlinarith [hθ.1]
      exact not_lt_of_ge (hπ_min q hq) hlt
    have hr_mem_seg : e2ToComplex r ∈ seg := by
      refine ⟨1, ⟨zero_lt_one, le_rfl⟩, congrArg e2ToComplex ?_⟩
      rw [one_mul]; exact (eq_add_of_sub_eq' hdecomp).symm
    have hev_nhds := eventually_mem_jordanInside_unitNormalParam S t s
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_nhds
    obtain ⟨h₀, hh₀_pos, hh₀⟩ := hev_nhds
    set θ₁ : ℝ := min 1 (h₀ / (2 * |c|))
    have hθ₁_pos : 0 < θ₁ := lt_min zero_lt_one (div_pos hh₀_pos (by positivity))
    have hθ₁_le : θ₁ ≤ 1 := min_le_left _ _
    have hθ₁_abs : θ₁ * |c| < h₀ := by
      have h1 : θ₁ ≤ h₀ / (2 * |c|) := min_le_right _ _
      calc θ₁ * |c| ≤ (h₀ / (2 * |c|)) * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
        _ = h₀ / 2 := by field_simp [habs_pos.ne']
        _ < h₀ := half_lt_self hh₀_pos
    have hz₁_seg : e2ToComplex (p + (θ₁ * c) • unitNormal S p t) ∈ seg :=
      ⟨θ₁, ⟨hθ₁_pos, hθ₁_le⟩, rfl⟩
    rcases (isJordanCurve_curve S t).subset_jordanInside_or_jordanOutside hseg_pre hseg_disj with
      hsub_in | hsub_out
    · have hr_in : e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) :=
        hsub_in hr_mem_seg
      have hc_pos : 0 < c := by
        by_contra hle; push Not at hle
        have hc_neg : c < 0 := lt_of_le_of_ne hle hc0
        have hev := hh₀ (y := -(θ₁ * c))
          (by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_mul, abs_of_pos hθ₁_pos,
              abs_of_neg hc_neg, ← abs_of_neg hc_neg]
            exact hθ₁_abs)
          (Set.mem_Ioi.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg hθ₁_pos hc_neg)))
        have hpt : paramCurve S t s - (-(θ₁ * c)) • unitNormalParam S t s =
            p + (θ₁ * c) • unitNormal S p t := by
          rw [hs_eq, ← hs_eq, unitNormal_paramCurve, neg_smul, sub_neg_eq_add]
        rw [hpt] at hev
        exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (hsub_in hz₁_seg) hev.2
      classical
      rw [signedDist_def]; split_ifs
      rw [← habs_c, abs_of_pos hc_pos, neg_neg]
    · have hr_out : e2ToComplex r ∈ TauCeti.jordanOutside (e2ToComplex '' curve S t) :=
        hsub_out hr_mem_seg
      have hc_neg : c < 0 := by
        by_contra hge; push Not at hge
        have hc_pos : 0 < c := lt_of_le_of_ne hge (Ne.symm hc0)
        have hev := hh₀ (y := θ₁ * c)
          (by
            rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hθ₁_pos, abs_of_pos hc_pos,
              ← abs_of_pos hc_pos]
            exact hθ₁_abs)
          (Set.mem_Ioi.mpr (mul_pos hθ₁_pos hc_pos))
        have hpt : paramCurve S t s + (θ₁ * c) • unitNormalParam S t s =
            p + (θ₁ * c) • unitNormal S p t := by
          rw [hs_eq, ← hs_eq, unitNormal_paramCurve]
        rw [hpt] at hev
        exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right
          (hsub_out hz₁_seg) hev.1
      have hr_not_in : e2ToComplex r ∉ TauCeti.jordanInside (e2ToComplex '' curve S t) :=
        (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right hr_out
      classical
      rw [signedDist_def]; split_ifs
      rw [← habs_c, abs_of_neg hc_neg]; ring

/-- Normal-offset identity `r = π(r, t) - d(r, t) • n(π(r, t), t)` (`tech.tex` line 329). -/
theorem eq_curveProj_sub_signedDist_smul_unitNormal (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    r = curveProj S r t - signedDist S r t • unitNormal S (curveProj S r t) t := by
  have hmem : curveProj S r t ∈ Metric.metricProjSet (curve S t) r := by
    rw [curveProj_def]
    exact Metric.nearestPointProj_mem_metricProjSet (metricProjSet_curve_nonempty S r t)
  exact eq_of_mem_metricProjSet hmem

private noncomputable def normalOffsetParam (S : MovingCurveSystem) (u d t : ℝ) : E2 :=
  paramCurve S t u - d • unitNormalParam S t u

private lemma deriv_snd_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    deriv (fun u : ℝ ↦ f (p.1, u)) p.2 = fderiv ℝ f p (0, 1) := by
  have hline : HasDerivAt (fun u : ℝ ↦ (p.1, u)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hf (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

private lemma contDiff_deriv_paramCurve_pair (S : MovingCurveSystem) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry (paramCurve S))) :=
    (contDiff_paramCurve S).fderiv_right (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry (paramCurve S)) p ((0 : ℝ), (1 : ℝ))) :=
    h1.clm_apply contDiff_const
  exact contDiffOn_univ.mp (h2.contDiffOn.congr fun p _ ↦
    deriv_snd_eq_fderiv ((contDiff_paramCurve S).differentiable (by decide)) p)

/-- Joint `C²` regularity of `(t, s) ↦ τ(γ(s, t), t)`. -/
theorem contDiff_unitTangentParam (S : MovingCurveSystem) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ unitTangentParam S p.1 p.2) := by
  have hderiv := contDiff_deriv_paramCurve_pair S
  have hnorm : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ‖deriv (paramCurve S p.1) p.2‖) :=
    hderiv.norm ℝ fun p ↦ deriv_paramCurve_ne_zero S p.1 p.2
  have hinv : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ‖deriv (paramCurve S p.1) p.2‖⁻¹) :=
    hnorm.inv fun p ↦ norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S p.1 p.2)
  have hfun : (fun p : ℝ × ℝ ↦ unitTangentParam S p.1 p.2) =
      fun p : ℝ × ℝ ↦ (curveParamBeta S * ‖deriv (paramCurve S p.1) p.2‖⁻¹) •
        deriv (paramCurve S p.1) p.2 :=
    funext fun p ↦ by
      simp [unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def, smul_smul]
  rw [hfun]
  exact (contDiff_const.mul hinv).smul hderiv

/-- Joint `C²` regularity of `(t, s) ↦ n(γ(s, t), t)`. -/
theorem contDiff_unitNormalParam (S : MovingCurveSystem) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ unitNormalParam S p.1 p.2) := by
  have hfun_n : (fun p : ℝ × ℝ ↦ unitNormalParam S p.1 p.2) =
      fun p : ℝ × ℝ ↦ EuclideanGeometry.rot90CLM (unitTangentParam S p.1 p.2) :=
    funext fun p ↦
      (unitNormalParam_eq_rot90 S p.1 p.2).trans (EuclideanGeometry.rot90CLM_apply _).symm
  rw [hfun_n]
  exact EuclideanGeometry.rot90CLM.contDiff.comp (contDiff_unitTangentParam S)

private lemma contDiff_normalOffsetParam (S : MovingCurveSystem) :
    ContDiff ℝ 2 (fun x : ℝ × ℝ × ℝ ↦ normalOffsetParam S x.1 x.2.1 x.2.2) :=
  (((contDiff_paramCurve S).of_le (by decide)).comp
    (contDiff_snd.snd.prodMk contDiff_fst)).sub
    (contDiff_snd.fst.smul ((contDiff_unitNormalParam S).comp
      (contDiff_snd.snd.prodMk contDiff_fst)))

private lemma hasFDerivAt_normalOffsetParam_ud (S : MovingCurveSystem) (u d t : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ normalOffsetParam S w.1 w.2 t)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((curveParamBeta S * ‖deriv (paramCurve S t) u‖ * (1 + d * signedCurvParam S t u)) •
          unitTangentParam S t u) +
       ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (-unitNormalParam S t u)) (u, d) := by
  have hdiff : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ normalOffsetParam S w.1 w.2 t) (u, d) :=
    ((contDiff_normalOffsetParam S).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).differentiable (by decide) (u, d)
  have hdu : HasDerivAt (fun v ↦ normalOffsetParam S v d t)
      ((curveParamBeta S * ‖deriv (paramCurve S t) u‖ * (1 + d * signedCurvParam S t u)) •
        unitTangentParam S t u) u := by
    have hγ := ((contDiff_paramCurve_apply S t).differentiable (by decide) u).hasDerivAt
    refine (hγ.sub ((hasDerivAt_unitNormalParam S t u).const_smul d)).congr_deriv ?_
    have hγ_eq : deriv (paramCurve S t) u =
        (curveParamBeta S * ‖deriv (paramCurve S t) u‖) • unitTangentParam S t u := by
      simp only [unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def, smul_smul]
      have hne : ‖deriv (paramCurve S t) u‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t u)
      conv_lhs => rw [← one_smul ℝ (deriv (paramCurve S t) u)]
      congr 1
      calc (1 : ℝ) = (curveParamBeta S * curveParamBeta S) *
              (‖deriv (paramCurve S t) u‖ * ‖deriv (paramCurve S t) u‖⁻¹) := by
            rw [curveParamBeta_mul_self, mul_inv_cancel₀ hne, mul_one]
        _ = curveParamBeta S * ‖deriv (paramCurve S t) u‖ *
              (curveParamBeta S * ‖deriv (paramCurve S t) u‖⁻¹) := by
            field_simp [hne]
    conv_lhs => rw [hγ_eq]
    rw [neg_smul, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
    congr 1; rw [← hγ_eq]; ring
  have hdd : HasDerivAt (fun δ ↦ normalOffsetParam S u δ t) (-unitNormalParam S t u) d := by
    simpa [normalOffsetParam] using
      (((hasDerivAt_id d).smul_const (unitNormalParam S t u)).const_sub (paramCurve S t u))
  have hline1 : HasDerivAt (fun v : ℝ ↦ (v, d)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u d)
  have hline2 : HasDerivAt (fun δ : ℝ ↦ (u, δ)) ((0 : ℝ), (1 : ℝ)) d :=
    (hasDerivAt_const d u).prodMk (hasDerivAt_id d)
  have hev1 : deriv (fun v ↦ normalOffsetParam S v d t) u =
      fderiv ℝ (fun w : ℝ × ℝ ↦ normalOffsetParam S w.1 w.2 t) (u, d) (1, 0) := by
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hline1).deriv
  have hev2 : deriv (fun δ ↦ normalOffsetParam S u δ t) d =
      fderiv ℝ (fun w : ℝ × ℝ ↦ normalOffsetParam S w.1 w.2 t) (u, d) (0, 1) :=
    (hdiff.hasFDerivAt.comp_hasDerivAt d hline2).deriv
  rw [hdu.deriv] at hev1; rw [hdd.deriv] at hev2
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dd⟩ ↦ ?_)
  have hvec : (du, dd) = du • ((1 : ℝ), (0 : ℝ)) + dd • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, ← hev1, ← hev2]; simp [smul_smul]

private noncomputable def normalOffsetUdEquiv (S : MovingCurveSystem) (u d t : ℝ)
    (hnonfoc : 1 + d * signedCurvParam S t u ≠ 0) : (ℝ × ℝ) ≃L[ℝ] E2 := by
  let α : ℝ := curveParamBeta S * ‖deriv (paramCurve S t) u‖ * (1 + d * signedCurvParam S t u)
  have hα : α ≠ 0 := mul_ne_zero
    (mul_ne_zero (curveParamBeta_ne_zero S) (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t u)))
    hnonfoc
  let L : (ℝ × ℝ) →L[ℝ] E2 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (α • unitTangentParam S t u) +
      ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (-unitNormalParam S t u)
  let Linv : E2 →L[ℝ] (ℝ × ℝ) :=
    (α⁻¹ • innerSL ℝ (unitTangentParam S t u)).prod (-innerSL ℝ (unitNormalParam S t u))
  refine ContinuousLinearEquiv.equivOfInverse L Linv (fun ⟨du, dd⟩ ↦ ?_) (fun v ↦ ?_)
  · ext
    · simp only [L, Linv, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, smul_apply, innerSL_apply_apply,
        inner_add_right, real_inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_unitTangentParam, inner_unitTangentParam_unitNormalParam,
        smul_eq_mul]
      field_simp [hα]; ring
    · have horth : ⟪unitNormalParam S t u, unitTangentParam S t u⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact inner_unitTangentParam_unitNormalParam S t u
      simp only [L, Linv, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, neg_apply, innerSL_apply_apply,
        inner_add_right, real_inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_unitNormalParam, horth]
      ring
  · have hd := e2_orth_decomp v (unitTangentParam S t u) (norm_unitTangentParam S t u)
    simp only [Linv, L, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    have h1 : (α⁻¹ * ⟪unitTangentParam S t u, v⟫_ℝ) • α • unitTangentParam S t u =
        ⟪v, unitTangentParam S t u⟫_ℝ • unitTangentParam S t u := by
      rw [smul_smul]; congr 1; rw [real_inner_comm]; field_simp [hα]
    have h2 : -⟪unitNormalParam S t u, v⟫_ℝ • -unitNormalParam S t u =
        ⟪v, EuclideanGeometry.rot90 (unitTangentParam S t u)⟫_ℝ •
          EuclideanGeometry.rot90 (unitTangentParam S t u) := by
      rw [neg_smul, smul_neg, neg_neg, real_inner_comm, unitNormalParam_eq_rot90]
    rw [h1, h2]; exact hd

private lemma exists_local_gammaRef_lift (S : MovingCurveSystem) (u₀ : ℝ) :
    ∃ lift : E2 → ℝ, ContDiffAt ℝ 3 lift (S.gammaRef u₀) ∧
      lift (S.gammaRef u₀) = u₀ ∧
      ∀ᶠ q : E2 in 𝓝 (S.gammaRef u₀),
        q ∈ refCurve S → S.gammaRef (lift q) = q := by
  let vperp : E2 := EuclideanGeometry.rot90 (deriv S.gammaRef u₀)
  let Ψ : ℝ × ℝ → E2 := fun w ↦ S.gammaRef w.1 + w.2 • vperp
  have hΨ_cd : ContDiff ℝ 3 Ψ :=
    (S.contDiff_gammaRef.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hΨ_diff : DifferentiableAt ℝ Ψ (u₀, 0) := hΨ_cd.differentiable (by decide) (u₀, 0)
  have hd1 : HasDerivAt (fun u ↦ Ψ (u, 0)) (deriv S.gammaRef u₀) u₀ := by
    simpa [Ψ] using (S.contDiff_gammaRef.differentiable (by decide) u₀).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ Ψ (u₀, y)) vperp 0 := by
    simpa [Ψ] using ((hasDerivAt_id (0 : ℝ)).smul_const vperp).const_add (S.gammaRef u₀)
  let L : (ℝ × ℝ) →L[ℝ] E2 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv S.gammaRef u₀) +
      ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) vperp
  have hΨ_fderiv : HasFDerivAt Ψ L (u₀, 0) := by
    refine hΨ_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dy⟩ ↦ ?_)
    have hvec : (du, dy) = du • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hline1 : HasDerivAt (fun u : ℝ ↦ (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) u₀ :=
      (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ 0)
    have hline2 : HasDerivAt (fun y : ℝ ↦ (u₀, y)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) u₀).prodMk (hasDerivAt_id (0 : ℝ))
    have he1 := (hΨ_diff.hasFDerivAt.comp_hasDerivAt u₀ hline1).deriv
    have he2 := (hΨ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline2).deriv
    change deriv (fun u ↦ Ψ (u, 0)) u₀ = _ at he1
    change deriv (fun y ↦ Ψ (u₀, y)) 0 = _ at he2
    rw [hd1.deriv] at he1; rw [hd2.deriv] at he2
    rw [hvec, map_add, map_smul, map_smul, ← he1, ← he2]; simp [L]
  let n₀ : ℝ := ‖deriv S.gammaRef u₀‖
  have hn₀ : n₀ ≠ 0 := norm_ne_zero_iff.mpr (S.deriv_gammaRef_ne_zero u₀)
  let Linv : E2 →L[ℝ] (ℝ × ℝ) :=
    ((n₀ ^ 2)⁻¹ • innerSL ℝ (deriv S.gammaRef u₀)).prod ((n₀ ^ 2)⁻¹ • innerSL ℝ vperp)
  let eL : (ℝ × ℝ) ≃L[ℝ] E2 :=
    ContinuousLinearEquiv.equivOfInverse L Linv (fun ⟨du, dy⟩ ↦ by
      have hsq : ⟪deriv S.gammaRef u₀, deriv S.gammaRef u₀⟫_ℝ = n₀ ^ 2 :=
        real_inner_self_eq_norm_sq _
      have hvsq : ⟪vperp, vperp⟫_ℝ = n₀ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]; simp [vperp, EuclideanGeometry.norm_rot90, n₀]
      have horth : ⟪deriv S.gammaRef u₀, vperp⟫_ℝ = 0 := EuclideanGeometry.inner_self_rot90 _
      ext
      · simp only [L, Linv, add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.prod_apply, smul_apply, innerSL_apply_apply,
          inner_add_right, real_inner_smul_right, hsq, horth, smul_eq_mul]
        field_simp [hn₀]; ring
      · have horth' : ⟪vperp, deriv S.gammaRef u₀⟫_ℝ = 0 := by rwa [real_inner_comm]
        simp only [L, Linv, add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.prod_apply, smul_apply, innerSL_apply_apply,
          inner_add_right, real_inner_smul_right, hvsq, horth', smul_eq_mul]
        field_simp [hn₀]; ring) (fun v ↦ by
      have hunit : ‖n₀⁻¹ • deriv S.gammaRef u₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr
          (S.deriv_gammaRef_ne_zero u₀))), inv_mul_cancel₀ hn₀]
      have hd := e2_orth_decomp v (n₀⁻¹ • deriv S.gammaRef u₀) hunit
      simp only [Linv, L, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      have h1 : ((n₀ ^ 2)⁻¹ * ⟪deriv S.gammaRef u₀, v⟫_ℝ) • deriv S.gammaRef u₀ =
          ⟪v, n₀⁻¹ • deriv S.gammaRef u₀⟫_ℝ • (n₀⁻¹ • deriv S.gammaRef u₀) := by
        rw [real_inner_comm, real_inner_smul_right, smul_smul]; congr 1; ring
      have h2 : ((n₀ ^ 2)⁻¹ * ⟪vperp, v⟫_ℝ) • vperp =
          ⟪v, EuclideanGeometry.rot90 (n₀⁻¹ • deriv S.gammaRef u₀)⟫_ℝ •
            EuclideanGeometry.rot90 (n₀⁻¹ • deriv S.gammaRef u₀) := by
        rw [EuclideanGeometry.rot90_smul, real_inner_comm, real_inner_smul_right, smul_smul]
        congr 1; ring
      rw [h1, h2]; exact hd)
  have hΨ_fderiv' : HasFDerivAt Ψ (eL : (ℝ × ℝ) →L[ℝ] E2) (u₀, 0) := hΨ_fderiv
  let e := hΨ_cd.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_fderiv' (by decide)
  have hu₀_src : (u₀, (0 : ℝ)) ∈ e.source :=
    hΨ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ_fderiv' (by decide)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_id.prodMk continuous_const).continuousAt).eventually_mem
      (e.open_source.mem_nhds hu₀_src))
  set δ : ℝ := min (δ₁ / 2) (S.P / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by linarith [S.hP])
  have hδ_lt : δ < S.P / 2 := (min_le_right _ _).trans_lt (by linarith [S.hP])
  let K : Set E2 := S.gammaRef '' Set.Icc (u₀ + δ) (u₀ + S.P - δ)
  have hu₀_notK : S.gammaRef u₀ ∉ K := by
    rintro ⟨u, hu, heq⟩
    have hzero := eq_of_paramCurve_eq_of_sub_mem_Ico S 0 u u₀ (by simp [paramCurve_def, heq])
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith [hu.1]
  have he0 : e (u₀, (0 : ℝ)) = S.gammaRef u₀ := by simp [e, Ψ]
  refine ⟨fun q ↦ (e.symm q).1, ?_, ?_, ?_⟩
  · have hsymm_cd : ContDiffAt ℝ 3 e.symm (e (u₀, (0 : ℝ))) :=
      hΨ_cd.contDiffAt.to_localInverse hΨ_fderiv' (by decide)
    rw [he0] at hsymm_cd; exact contDiffAt_fst.comp (S.gammaRef u₀) hsymm_cd
  · dsimp only; rw [← he0, e.left_inv hu₀_src]
  · refine Filter.Eventually.mono
        ((isCompact_Icc.image S.contDiff_gammaRef.continuous).isClosed.isOpen_compl.mem_nhds
          hu₀_notK) fun q hqK hq_ref ↦ ?_
    rw [refCurve_def] at hq_ref
    obtain ⟨w, rfl⟩ := hq_ref
    set k : ℤ := ⌊(w - (u₀ - δ)) / S.P⌋
    set u : ℝ := w - (k : ℝ) * S.P
    have hu_Ico : u ∈ Set.Ico (u₀ - δ) (u₀ - δ + S.P) :=
      ⟨by have := (le_div_iff₀ S.hP).mp (Int.floor_le ((w - (u₀ - δ)) / S.P)); linarith,
       by have := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one ((w - (u₀ - δ)) / S.P)); linarith⟩
    have hγu : S.gammaRef u = S.gammaRef w := by
      simpa [u, sub_eq_add_neg, zsmul_eq_mul] using S.periodic_gammaRef.sub_zsmul_eq (x := w) k
    have hu_lt : u < u₀ + δ := by
      by_contra hge; push Not at hge
      exact hqK ⟨u, ⟨hge, by linarith [hu_Ico.2]⟩, hγu⟩
    have hu_src : (u, (0 : ℝ)) ∈ e.source := hδ₁ (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
      exact ⟨by linarith [hu_lt], by linarith [hu_Ico.1]⟩)
    have heu : e (u, (0 : ℝ)) = S.gammaRef w := by simp [e, Ψ, hγu]
    dsimp only
    conv_lhs => rw [← heu, e.left_inv hu_src]
    exact hγu

/-- Local `C²` parameter lift `u(r, t)` of `π(r, t)` on an open neighborhood of any point of `M`
satisfying the hypotheses of `th.corr` (iii). -/
theorem exists_local_C2_paramLift_curveProj (S : MovingCurveSystem) {M : Set (E2 × ℝ)}
    (hOpen : IsOpen M)
    (hM : ∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1)
    (hNonFocal : ∀ p ∈ M,
      1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0)
    {p₀ : E2 × ℝ} (hp₀ : p₀ ∈ M) {u₀ : ℝ}
    (hu₀ : paramCurve S p₀.2 u₀ = curveProj S p₀.1 p₀.2) :
    ∃ U : Set (E2 × ℝ), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ M ∧
      ∃ u : E2 × ℝ → ℝ, ContDiffOn ℝ 2 u U ∧ u p₀ = u₀ ∧
        ∀ p ∈ U, paramCurve S p.2 (u p) = curveProj S p.1 p.2 := by
  have href₀ : S.gammaRef u₀ = refPreimage S (curveProj S p₀.1 p₀.2) p₀.2 := by
    rw [← hu₀, refPreimage_paramCurve]
  obtain ⟨lift, hlift_cd, hlift_self, hlift_ev⟩ := exists_local_gammaRef_lift S u₀
  rw [href₀] at hlift_cd hlift_ev
  let u : E2 × ℝ → ℝ := fun p ↦ lift (refPreimage S (curveProj S p.1 p.2) p.2)
  have href_contAt : ContinuousAt (fun p : E2 × ℝ ↦ refPreimage S (curveProj S p.1 p.2) p.2) p₀ :=
    (continuousOn_refPreimage_curveProj S hM p₀ hp₀).continuousAt (hOpen.mem_nhds hp₀)
  have hu_contAt : ContinuousAt u p₀ := ContinuousAt.comp hlift_cd.continuousAt href_contAt
  have hu_p₀ : u p₀ = u₀ := by dsimp only [u]; rw [← href₀, hlift_self]
  have hu_ev : ∀ᶠ p : E2 × ℝ in 𝓝 p₀, paramCurve S p.2 (u p) = curveProj S p.1 p.2 :=
    (href_contAt.eventually hlift_ev).mono fun p hp ↦ by
      have hγ := hp (refPreimage_mem_refCurve (curveProj_mem_curve S p.1 p.2))
      rw [paramCurve_def, hγ, Phi_refPreimage (curveProj_mem_curve S p.1 p.2)]
  let F : (E2 × ℝ) × (ℝ × ℝ) → E2 := fun z ↦ normalOffsetParam S z.2.1 z.2.2 z.1.2 - z.1.1
  have hF_cd : ContDiff ℝ 2 F :=
    ((contDiff_normalOffsetParam S).comp
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst.snd))).sub contDiff_fst.fst
  set d₀ : ℝ := signedDist S p₀.1 p₀.2
  have hnonfoc₀ : 1 + d₀ * signedCurvParam S p₀.2 u₀ ≠ 0 := by
    have h1 := hNonFocal p₀ hp₀
    rw [← hu₀, signedCurv_paramCurve] at h1
    simpa [d₀, mul_comm] using h1
  let eL := normalOffsetUdEquiv S u₀ d₀ p₀.2 hnonfoc₀
  have hF_inr : HasFDerivAt (fun w : ℝ × ℝ ↦ F (p₀, w)) (eL : (ℝ × ℝ) →L[ℝ] E2) (u₀, d₀) :=
    (hasFDerivAt_normalOffsetParam_ud S u₀ d₀ p₀.2).sub_const p₀.1
  have hF_inr_eq :
      fderiv ℝ F (p₀, (u₀, d₀)) ∘L ContinuousLinearMap.inr ℝ (E2 × ℝ) (ℝ × ℝ) =
        (eL : (ℝ × ℝ) →L[ℝ] E2) := by
    have hcomp : HasFDerivAt (fun w : ℝ × ℝ ↦ F (p₀, w))
        (fderiv ℝ F (p₀, (u₀, d₀)) ∘L ContinuousLinearMap.inr ℝ (E2 × ℝ) (ℝ × ℝ)) (u₀, d₀) :=
      (hF_cd.differentiable (by decide) (p₀, (u₀, d₀))).hasFDerivAt.comp (u₀, d₀)
        ((hasFDerivAt_const p₀ (u₀, d₀)).prodMk (hasFDerivAt_id (u₀, d₀)))
    exact hcomp.unique hF_inr
  have hif₂ :
      (fderiv ℝ F (p₀, (u₀, d₀)) ∘L ContinuousLinearMap.inr ℝ (E2 × ℝ) (ℝ × ℝ)).IsInvertible := by
    rw [hF_inr_eq]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := (eL.symm : E2 →L[ℝ] (ℝ × ℝ)))
      (ContinuousLinearMap.ext fun w ↦ eL.apply_symm_apply w)
      (ContinuousLinearMap.ext fun v ↦ eL.symm_apply_apply v)
  let ψ := hF_cd.contDiffAt.implicitFunction (by decide) hif₂
  have hψ_cd : ContDiffAt ℝ 2 ψ p₀ :=
    hF_cd.contDiffAt.contDiffAt_implicitFunction (by decide) hif₂
  have hψ_uniq := hF_cd.contDiffAt.eventually_apply_eq_iff_implicitFunction (by decide) hif₂
  let g : E2 × ℝ → (E2 × ℝ) × (ℝ × ℝ) := fun p ↦ (p, (u p, signedDist S p.1 p.2))
  have hg_contAt : ContinuousAt g p₀ :=
    continuousAt_id.prodMk (hu_contAt.prodMk (continuous_signedDist S).continuousAt)
  have hg_p₀ : g p₀ = (p₀, (u₀, d₀)) := by simp [g, hu_p₀, d₀]
  have hFg_zero : ∀ᶠ p : E2 × ℝ in 𝓝 p₀, F (g p) = 0 :=
    hu_ev.mono fun p hp ↦ by
      have hnorm : unitNormalParam S p.2 (u p) = unitNormal S (curveProj S p.1 p.2) p.2 := by
        rw [← hp, unitNormal_paramCurve]
      have hoffset := eq_curveProj_sub_signedDist_smul_unitNormal S p.1 p.2
      simp only [F, g, normalOffsetParam, hp, hnorm]; rw [← hoffset, sub_self]
  have hψ_eq : (fun p : E2 × ℝ ↦ (u p, signedDist S p.1 p.2)) =ᶠ[𝓝 p₀] ψ := by
    have hg_tend : Tendsto g (𝓝 p₀) (𝓝 (p₀, (u₀, d₀))) := hg_p₀ ▸ hg_contAt.tendsto
    have hpull : ∀ᶠ p : E2 × ℝ in 𝓝 p₀, F (g p) = F (p₀, (u₀, d₀)) ↔ ψ p = (g p).2 :=
      hg_tend.eventually hψ_uniq
    have h0₀ : F (p₀, (u₀, d₀)) = 0 := by rw [← hg_p₀]; exact hFg_zero.self_of_nhds
    exact (hpull.and hFg_zero).mono fun p ⟨hiff, h0⟩ ↦ (hiff.mp (h0.trans h0₀.symm)).symm
  have hu_cdAt : ContDiffAt ℝ 2 u p₀ :=
    (contDiffAt_fst.comp p₀ hψ_cd).congr_of_eventuallyEq
      (hψ_eq.mono fun p hp ↦ congrArg Prod.fst hp)
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hu_cdAt.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hp₀W⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hu_ev)
  refine ⟨W ∩ M, hW_open.inter hOpen, ⟨hp₀W, hp₀⟩, Set.inter_subset_right, u, ?_, hu_p₀, ?_⟩
  · exact hU₁_cd.mono (Set.inter_subset_left.trans (fun _ hx ↦ (hW_sub hx).1))
  · exact fun p hp ↦ (hW_sub hp.1).2

/-- `C²` regularity of the signed distance `d(r, t)` on any open unique-nearest-point locus `M`
where `1 + κ(π(r, t), t) d(r, t) ≠ 0` (`th.corr` (iii), `tech.tex` line 276). -/
theorem contDiffOn_signedDist (S : MovingCurveSystem) {M : Set (E2 × ℝ)}
    (hOpen : IsOpen M)
    (hM : ∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1)
    (hNonFocal : ∀ p ∈ M,
      1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0) :
    ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) M := by
  intro p₀ hp₀
  obtain ⟨U, hU_open, hp₀U, _, u, hu_cd, _, hu_eq⟩ :=
    exists_local_C2_paramLift_curveProj S hOpen hM hNonFocal hp₀
      (paramCurve_paramPreimage (curveProj_mem_curve S p₀.1 p₀.2))
  have hsd_eq : (fun q : E2 × ℝ ↦ signedDist S q.1 q.2) =ᶠ[𝓝 p₀]
      fun q : E2 × ℝ ↦ ⟪paramCurve S q.2 (u q) - q.1, unitNormalParam S q.2 (u q)⟫_ℝ := by
    refine Filter.Eventually.mono (hU_open.mem_nhds hp₀U) fun q hq ↦ ?_
    dsimp only
    have hoffset := eq_curveProj_sub_signedDist_smul_unitNormal S q.1 q.2
    have hnorm : unitNormalParam S q.2 (u q) = unitNormal S (curveProj S q.1 q.2) q.2 := by
      rw [← hu_eq q hq, unitNormal_paramCurve]
    rw [hu_eq q hq, hnorm]
    have hdiff : curveProj S q.1 q.2 - q.1 =
        signedDist S q.1 q.2 • unitNormal S (curveProj S q.1 q.2) q.2 := by
      calc curveProj S q.1 q.2 - q.1
          = curveProj S q.1 q.2 - (curveProj S q.1 q.2 -
              signedDist S q.1 q.2 • unitNormal S (curveProj S q.1 q.2) q.2) := by
            conv_lhs => arg 2; rw [hoffset]
        _ = signedDist S q.1 q.2 • unitNormal S (curveProj S q.1 q.2) q.2 := by module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal, one_pow, mul_one]
  have hu_cdAt : ContDiffAt ℝ 2 u p₀ := hu_cd.contDiffAt (hU_open.mem_nhds hp₀U)
  have hparam_cdAt : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ paramCurve S q.2 (u q)) p₀ :=
    ((contDiff_paramCurve S).of_le (by decide)).contDiffAt.comp p₀ (contDiffAt_snd.prodMk hu_cdAt)
  have hnorm_cdAt : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ unitNormalParam S q.2 (u q)) p₀ :=
    (contDiff_unitNormalParam S).contDiffAt.comp p₀ (contDiffAt_snd.prodMk hu_cdAt)
  exact (((hparam_cdAt.sub contDiffAt_fst).inner ℝ hnorm_cdAt).congr_of_eventuallyEq
    hsd_eq).contDiffWithinAt

/-- `C²` regularity of the nearest-point projection `π(r, t)` on any open unique-nearest-point
locus `M` where `1 + κ(π(r, t), t) d(r, t) ≠ 0` (`th.corr` (iii), `tech.tex` line 276). -/
theorem contDiffOn_curveProj (S : MovingCurveSystem) {M : Set (E2 × ℝ)}
    (hOpen : IsOpen M)
    (hM : ∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1)
    (hNonFocal : ∀ p ∈ M,
      1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0) :
    ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) M := by
  intro p₀ hp₀
  obtain ⟨U, hU_open, hp₀U, _, u, hu_cd, _, hu_eq⟩ :=
    exists_local_C2_paramLift_curveProj S hOpen hM hNonFocal hp₀
      (paramCurve_paramPreimage (curveProj_mem_curve S p₀.1 p₀.2))
  have hparam_cdAt : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ paramCurve S q.2 (u q)) p₀ :=
    ((contDiff_paramCurve S).of_le (by decide)).contDiffAt.comp p₀
      (contDiffAt_snd.prodMk (hu_cd.contDiffAt (hU_open.mem_nhds hp₀U)))
  exact (hparam_cdAt.congr_of_eventuallyEq
    (Filter.Eventually.mono (hU_open.mem_nhds hp₀U) fun q hq ↦ (hu_eq q hq).symm)).contDiffWithinAt

/-- Theorem `th.corr` (`tech.tex` lines 265--278): joint continuity of `ddd` and `d`, continuity
of `π` on any unique-nearest-point locus `M`, and `C²` regularity of `d` and `π` on any open
unique-nearest-point locus `M` satisfying `1 + κ(π(r, t), t) d(r, t) ≠ 0`. -/
theorem thm_corr (S : MovingCurveSystem) :
    Continuous (Function.uncurry (unsignedDist S)) ∧
    Continuous (Function.uncurry (signedDist S)) ∧
    (∀ M : Set (E2 × ℝ), (∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1) →
      ContinuousOn (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) M) ∧
    (∀ M : Set (E2 × ℝ), IsOpen M →
      (∀ p ∈ M, Metric.HasUniqueNearestPoint (curve S p.2) p.1) →
      (∀ p ∈ M, 1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0) →
      ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) M ∧
      ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) M) :=
  ⟨continuous_unsignedDist S, continuous_signedDist S,
    fun _ hM ↦ continuousOn_curveProj S hM,
    fun _ hOpen hM hNonFocal ↦
      ⟨contDiffOn_signedDist S hOpen hM hNonFocal, contDiffOn_curveProj S hOpen hM hNonFocal⟩⟩

/-! ### Part 4: Local Regularity Near `Γ(t)` and on Operational Zones -/

/-- Joint `C¹` regularity of `(t, s) ↦ κ(γ(s, t), t)`. -/
theorem contDiff_signedCurvParam (S : MovingCurveSystem) :
    ContDiff ℝ 1 (Function.uncurry (signedCurvParam S)) := by
  have htau := contDiff_unitTangentParam S
  have hdtau : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (unitTangentParam S p.1) p.2) := by
    have h1 := ContDiff.clm_apply (htau.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2))
      (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))
    exact contDiffOn_univ.mp (h1.contDiffOn.congr fun p _ ↦
      deriv_snd_eq_fderiv (htau.differentiable (by decide)) p)
  have hfun : Function.uncurry (signedCurvParam S) = fun p : ℝ × ℝ ↦
      curveParamBeta S * ‖deriv (paramCurve S p.1) p.2‖⁻¹ *
        ⟪deriv (unitTangentParam S p.1) p.2, unitNormalParam S p.1 p.2⟫_ℝ := by
    ext ⟨t, s⟩
    have hfs := (hasDerivAt_unitTangentParam S t s).deriv
    rw [Function.uncurry_apply_pair, hfs, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitNormalParam, one_pow, mul_one]
    have hne : ‖deriv (paramCurve S t) s‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)
    calc signedCurvParam S t s
        = (curveParamBeta S * curveParamBeta S) *
            (‖deriv (paramCurve S t) s‖⁻¹ * ‖deriv (paramCurve S t) s‖) *
              signedCurvParam S t s := by
          rw [curveParamBeta_mul_self, inv_mul_cancel₀ hne, mul_one, one_mul]
      _ = curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹ *
            (curveParamBeta S * ‖deriv (paramCurve S t) s‖ * signedCurvParam S t s) := by ring
  rw [hfun]
  have hinv : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ‖deriv (paramCurve S p.1) p.2‖⁻¹) :=
    (((contDiff_deriv_paramCurve_pair S).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).norm ℝ
      fun p ↦ deriv_paramCurve_ne_zero S p.1 p.2).inv
      fun p ↦ norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S p.1 p.2)
  exact (contDiff_const.mul hinv).mul
    (hdtau.inner ℝ ((contDiff_unitNormalParam S).of_le (by decide)))

private lemma continuous_signedCurvParam (S : MovingCurveSystem) :
    Continuous (Function.uncurry (signedCurvParam S)) :=
  (contDiff_signedCurvParam S).continuous

/-- Local uniqueness and `C²` regularity of `signedDist` and `curveProj` on an open neighborhood
of `(ϱ₀, t₀)` for any `ϱ₀ ∈ Γ(t₀)` (`tech.tex` line 385). -/
theorem exists_open_nhds_uniqueNearest_and_contDiffOn (S : MovingCurveSystem)
    {ϱ₀ : E2} {t₀ : ℝ} (hϱ₀ : ϱ₀ ∈ curve S t₀) :
    ∃ W : Set (E2 × ℝ), IsOpen W ∧ (ϱ₀, t₀) ∈ W ∧
      (∀ p ∈ W, Metric.HasUniqueNearestPoint (curve S p.2) p.1) ∧
      (∀ p ∈ W, 1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0) ∧
      ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) W ∧
      ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) W := by
  set u₀ := paramPreimage S ϱ₀ t₀
  have hu₀ : paramCurve S t₀ u₀ = ϱ₀ := paramCurve_paramPreimage hϱ₀
  let G : ℝ × ℝ × ℝ → E2 × ℝ := fun x ↦ (normalOffsetParam S x.1 x.2.1 x.2.2, x.2.2)
  have hG_cd : ContDiff ℝ 2 G := (contDiff_normalOffsetParam S).prodMk contDiff_snd.snd
  have hG_diff : DifferentiableAt ℝ G (u₀, 0, t₀) := hG_cd.differentiable (by decide) (u₀, 0, t₀)
  let eL := normalOffsetUdEquiv S u₀ 0 t₀ (by simp)
  let At : ℝ →L[ℝ] E2 := fderiv ℝ (fun t ↦ normalOffsetParam S u₀ 0 t) t₀
  let projUd : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let projT : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let DG : (ℝ × ℝ × ℝ) →L[ℝ] (E2 × ℝ) :=
    ((eL : (ℝ × ℝ) →L[ℝ] E2).comp projUd + At.comp projT).prod projT
  let DGinv : (E2 × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((eL.symm : E2 →L[ℝ] (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ - At.comp (ContinuousLinearMap.snd ℝ E2 ℝ)))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((eL.symm : E2 →L[ℝ] (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ - At.comp (ContinuousLinearMap.snd ℝ E2 ℝ)))).prod
      (ContinuousLinearMap.snd ℝ E2 ℝ))
  let eDG : (ℝ × ℝ × ℝ) ≃L[ℝ] (E2 × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse DG DGinv (fun ⟨du, dd, dt⟩ ↦ by
      have h1 : (ContinuousLinearMap.fst ℝ E2 ℝ - At.comp (ContinuousLinearMap.snd ℝ E2 ℝ))
          (DG (du, dd, dt)) = eL (du, dd) := by simp [DG, projUd, projT]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (eL.symm ((ContinuousLinearMap.fst ℝ E2 ℝ - At.comp (ContinuousLinearMap.snd ℝ E2 ℝ))
          (DG (du, dd, dt)))).1 = du; rw [h1, eL.symm_apply_apply]
      · change (eL.symm ((ContinuousLinearMap.fst ℝ E2 ℝ - At.comp (ContinuousLinearMap.snd ℝ E2 ℝ))
          (DG (du, dd, dt)))).2 = dd; rw [h1, eL.symm_apply_apply]
      · simp [DGinv, DG, projT]) (fun ⟨dr, dt⟩ ↦ by
      refine Prod.ext ?_ ?_
      · change eL (eL.symm (dr - At dt)) + At dt = dr; rw [eL.apply_symm_apply, sub_add_cancel]
      · simp [DGinv, DG, projT])
  have hG_fderiv : HasFDerivAt G (eDG : (ℝ × ℝ × ℝ) →L[ℝ] (E2 × ℝ)) (u₀, 0, t₀) := by
    have hud := hasFDerivAt_normalOffsetParam_ud S u₀ 0 t₀
    have ht : HasDerivAt (fun t ↦ normalOffsetParam S u₀ 0 t) (At 1) t₀ :=
      (((contDiff_normalOffsetParam S).comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
          (by decide) t₀).hasDerivAt
    have hline1 : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ), t₀)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) u₀ :=
      (hasDerivAt_id u₀).prodMk ((hasDerivAt_const u₀ (0 : ℝ)).prodMk (hasDerivAt_const u₀ t₀))
    have hline2 : HasDerivAt (fun x : ℝ ↦ (u₀, x, t₀)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) u₀).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t₀))
    have hline3 : HasDerivAt (fun x : ℝ ↦ (u₀, (0 : ℝ), x)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ u₀).prodMk ((hasDerivAt_const t₀ (0 : ℝ)).prodMk (hasDerivAt_id t₀))
    have he1 : deriv (fun u ↦ G (u, 0, t₀)) u₀ = fderiv ℝ G (u₀, 0, t₀) (1, 0, 0) :=
      (hG_diff.hasFDerivAt.comp_hasDerivAt u₀ hline1).deriv
    have he2 : deriv (fun d ↦ G (u₀, d, t₀)) (0 : ℝ) = fderiv ℝ G (u₀, 0, t₀) (0, 1, 0) :=
      (hG_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline2).deriv
    have he3 : deriv (fun t ↦ G (u₀, 0, t)) t₀ = fderiv ℝ G (u₀, 0, t₀) (0, 0, 1) :=
      (hG_diff.hasFDerivAt.comp_hasDerivAt t₀ hline3).deriv
    have hline_u : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) u₀ :=
      (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ (0 : ℝ))
    have hline_d : HasDerivAt (fun x : ℝ ↦ (u₀, x)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) u₀).prodMk (hasDerivAt_id (0 : ℝ))
    have hval_u : (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((curveParamBeta S * ‖deriv (paramCurve S t₀) u₀‖ * (1 + 0 * signedCurvParam S t₀ u₀)) •
          unitTangentParam S t₀ u₀) +
       ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (-unitNormalParam S t₀ u₀)) ((1 : ℝ), (0 : ℝ)) = eL (1, 0) := by
      simp [eL, normalOffsetUdEquiv, smul_smul]
    have hval_d : (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((curveParamBeta S * ‖deriv (paramCurve S t₀) u₀‖ * (1 + 0 * signedCurvParam S t₀ u₀)) •
          unitTangentParam S t₀ u₀) +
       ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (-unitNormalParam S t₀ u₀)) ((0 : ℝ), (1 : ℝ)) = eL (0, 1) := by
      simp [eL, normalOffsetUdEquiv]
    have hd_u : HasDerivAt (fun u ↦ G (u, 0, t₀)) (eL (1, 0), (0 : ℝ)) u₀ := by
      dsimp only [G]
      exact ((hud.comp_hasDerivAt u₀ hline_u).congr_deriv hval_u).prodMk (hasDerivAt_const u₀ t₀)
    have hd_d : HasDerivAt (fun d ↦ G (u₀, d, t₀)) (eL (0, 1), (0 : ℝ)) (0 : ℝ) := by
      dsimp only [G]
      exact ((hud.comp_hasDerivAt (0 : ℝ) hline_d).congr_deriv hval_d).prodMk
        (hasDerivAt_const (0 : ℝ) t₀)
    have hd_t : HasDerivAt (fun t ↦ G (u₀, 0, t)) (At 1, (1 : ℝ)) t₀ :=
      ht.prodMk (hasDerivAt_id t₀)
    rw [hd_u.deriv] at he1; rw [hd_d.deriv] at he2; rw [hd_t.deriv] at he3
    refine hG_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dd, dt⟩ ↦ ?_)
    have hvec : (du, dd, dt) =
        du • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + dd • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          dt • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have hlhs : fderiv ℝ G (u₀, 0, t₀) (du, dd, dt) =
        (du • eL (1, 0) + dd • eL (0, 1) + dt • At 1, dt) := by
      rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, ← he1, ← he2, ← he3]
      refine Prod.ext ?_ ?_ <;> simp
    have hpair : (du, dd) = du • ((1 : ℝ), (0 : ℝ)) + dd • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hrhs : eDG (du, dd, dt) = (du • eL (1, 0) + dd • eL (0, 1) + dt • At 1, dt) := by
      change (eL (du, dd) + At dt, dt) = _
      refine Prod.ext ?_ rfl
      rw [hpair, map_add, map_smul, map_smul, ← map_smul At dt, smul_eq_mul, mul_one]
    exact hlhs.trans hrhs.symm
  let e := hG_cd.contDiffAt.toOpenPartialHomeomorph G hG_fderiv (by decide)
  have hsrc₀ : (u₀, 0, t₀) ∈ e.source :=
    hG_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hG_fderiv (by decide)
  obtain ⟨r_src, hr_src_pos, hr_src⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (e.open_source.mem_nhds hsrc₀)
      (((continuous_const.add (continuous_snd.fst.mul ((continuous_signedCurvParam S).comp
        (continuous_snd.snd.prodMk continuous_fst)))).continuousAt).eventually_ne
          (by norm_num : (1 : ℝ) + 0 * signedCurvParam S t₀ u₀ ≠ 0)))
  set η : ℝ := min (r_src / 2) (S.P / 4)
  have hη_pos : 0 < η := lt_min (half_pos hr_src_pos) (by linarith [S.hP])
  have hη_lt : η < S.P / 2 := (min_le_right _ _).trans_lt (by linarith [S.hP])
  let I_far : Set ℝ := Set.Icc (u₀ + η / 2) (u₀ + S.P - η / 2)
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨u₀ + η / 2, le_rfl, by linarith⟩ : I_far.Nonempty)
    (continuous_const.dist (contDiff_paramCurve_apply S t₀).continuous).continuousOn
  set m : ℝ := dist ϱ₀ (paramCurve S t₀ s_min)
  have hm_pos : 0 < m := by
    rw [dist_pos]; intro heq
    have hzero := eq_of_paramCurve_eq_of_sub_mem_Ico S t₀ s_min u₀ (heq.symm.trans hu₀.symm)
      ⟨by linarith [hs_min_mem.1], by linarith [hs_min_mem.2]⟩
    linarith [hs_min_mem.1]
  set r_d : ℝ := min (r_src / 2) (m / 4)
  have hr_d_pos : 0 < r_d := lt_min (half_pos hr_src_pos) (by linarith)
  have hrd_le_m : r_d ≤ m / 4 := min_le_right _ _
  have huc_far : UniformContinuousOn (Function.uncurry (paramCurve S))
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (u₀ - η / 2) (u₀ + S.P)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (contDiff_paramCurve S).continuous.continuousOn
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_far (r_d / 2) (by linarith)
  set δ_t : ℝ := min (min (r_src / 2) 1) δ_uc
  have hδ_t_pos : 0 < δ_t := lt_min (lt_min (half_pos hr_src_pos) zero_lt_one) hδ_uc_pos
  let B_box : Set (ℝ × ℝ × ℝ) :=
    Set.Ioo (u₀ - η) (u₀ + η) ×ˢ Set.Ioo (-r_d) r_d ×ˢ Set.Ioo (t₀ - δ_t) (t₀ + δ_t)
  have hB_hr : ∀ x ∈ B_box, x ∈ e.source ∧ 1 + x.2.1 * signedCurvParam S x.2.2 x.1 ≠ 0 := by
    rintro ⟨u, d, t⟩ ⟨hu, hd, ht⟩
    refine hr_src (y := (u, d, t)) ?_
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    have hδt_le : δ_t ≤ r_src / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h1 : |u - u₀| < r_src / 2 := abs_sub_lt_iff.mpr
      ⟨by linarith [hu.2, min_le_left (r_src / 2) (S.P / 4)],
       by linarith [hu.1, min_le_left (r_src / 2) (S.P / 4)]⟩
    have h2 : |d| < r_src / 2 := abs_lt.mpr
      ⟨by linarith [hd.1, min_le_left (r_src / 2) (m / 4)],
       by linarith [hd.2, min_le_left (r_src / 2) (m / 4)]⟩
    have h3 : |t - t₀| < r_src / 2 := abs_sub_lt_iff.mpr
      ⟨by linarith [ht.2, hδt_le], by linarith [ht.1, hδt_le]⟩
    exact (max_lt h1 (max_lt h2 h3)).trans (half_lt_self hr_src_pos)
  have hB_sub : B_box ⊆ e.source := fun x hx ↦ (hB_hr x hx).1
  have hB_nf : ∀ x ∈ B_box, 1 + x.2.1 * signedCurvParam S x.2.2 x.1 ≠ 0 := fun x hx ↦ (hB_hr x hx).2
  let W : Set (E2 × ℝ) :=
    (e '' B_box) ∩ (Metric.ball ϱ₀ (r_d / 2) ×ˢ Set.Ioo (t₀ - δ_t) (t₀ + δ_t))
  have hW_open : IsOpen W :=
    (e.isOpen_image_of_subset_source (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) hB_sub).inter
      (isOpen_ball.prod isOpen_Ioo)
  have hW_mem₀ : (ϱ₀, t₀) ∈ W := by
    refine ⟨⟨(u₀, 0, t₀),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by simp [e, G, normalOffsetParam, hu₀]⟩,
      mem_ball_self (by linarith), ⟨by linarith, by linarith⟩⟩
  have hW_proj : ∀ p ∈ W, ∀ u_star d_star t',
      (u_star, d_star, t') ∈ B_box → e (u_star, d_star, t') = p →
      Metric.HasUniqueNearestPoint (curve S p.2) p.1 ∧
        curveProj S p.1 p.2 = paramCurve S p.2 u_star := by
    rintro ⟨r, t⟩ ⟨_, hr_ball, ht_ioo⟩ u_star d_star t' hbox_star he_star
    dsimp only at hr_ball ht_ioo
    simp only [e, ContDiffAt.toOpenPartialHomeomorph_coe, G, Prod.mk.injEq] at he_star
    obtain ⟨hr_eq, ht_eq⟩ := he_star; subst t'
    have hdist_star : dist r (paramCurve S t u_star) < r_d := by
      rw [dist_eq_norm, ← hr_eq]; dsimp only [normalOffsetParam]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_unitNormalParam, mul_one]
      exact abs_lt.mpr hbox_star.2.1
    have hproj_eq : ∀ y ∈ Metric.metricProjSet (curve S t) r, y = paramCurve S t u_star := by
      intro y hy
      have hdist_π : dist r y < r_d := ((Metric.mem_metricProjSet_iff.mp hy).2
        (paramCurve S t u_star) (paramCurve_mem_curve S t u_star)).trans_lt hdist_star
      have hπ_curve : y ∈ curve S t := (Metric.mem_metricProjSet_iff.mp hy).1
      rw [curve_eq_range_paramCurve] at hπ_curve
      obtain ⟨w, rfl⟩ := hπ_curve
      set k : ℤ := ⌊(w - (u₀ - η / 2)) / S.P⌋
      set s : ℝ := w - (k : ℝ) * S.P
      have hs_Ico : s ∈ Set.Ico (u₀ - η / 2) (u₀ - η / 2 + S.P) :=
        ⟨by have := (le_div_iff₀ S.hP).mp (Int.floor_le ((w - (u₀ - η / 2)) / S.P)); linarith,
         by have := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one ((w - (u₀ - η / 2)) / S.P))
            linarith⟩
      have hγs : paramCurve S t s = paramCurve S t w := by
        simpa [s, sub_eq_add_neg, zsmul_eq_mul] using
          (periodic_paramCurve S t).sub_zsmul_eq (x := w) k
      rw [← hγs] at hdist_π ⊢
      have hs_not_far : s ∉ I_far := by
        intro hsfar
        have hm_le : m ≤ dist ϱ₀ (paramCurve S t₀ s) := hs_min hsfar
        have hδ1 : δ_t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        have ht_Icc : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) :=
          ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩
        have hs_Icc : s ∈ Set.Icc (u₀ - η / 2) (u₀ + S.P) := ⟨hs_Ico.1, by linarith [hs_Ico.2]⟩
        have hdist_t : dist (paramCurve S t s) (paramCurve S t₀ s) < r_d / 2 := by
          refine hδ_uc (t, s) ⟨ht_Icc, hs_Icc⟩ (t₀, s) ⟨⟨by linarith, by linarith⟩, hs_Icc⟩ ?_
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact abs_sub_lt_iff.mpr
            ⟨by linarith [ht_ioo.2, min_le_right (min (r_src / 2) 1) δ_uc],
             by linarith [ht_ioo.1, min_le_right (min (r_src / 2) 1) δ_uc]⟩
        have htri := dist_triangle4 ϱ₀ r (paramCurve S t s) (paramCurve S t₀ s)
        have hϱ₀_r : dist ϱ₀ r < r_d / 2 := by simpa [dist_comm] using hr_ball
        linarith
      have hs_ioo : s ∈ Set.Ioo (u₀ - η) (u₀ + η) := by
        refine ⟨by linarith [hs_Ico.1], ?_⟩
        by_contra hge; push Not at hge
        exact hs_not_far ⟨by linarith, by linarith [hs_Ico.2]⟩
      set d_π : ℝ := signedDist S r t
      have hd_π_ioo : d_π ∈ Set.Ioo (-r_d) r_d := by
        rw [Set.mem_Ioo, ← abs_lt]
        have habs : |d_π| = unsignedDist S r t := abs_signedDist_eq_unsignedDist S r t
        rw [unsignedDist_def] at habs
        rw [habs, ← (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hγs ▸ hy)).2]
        exact hdist_π
      have he_s : e (s, d_π, t) = e (u_star, d_star, t) := by
        simp only [e, ContDiffAt.toOpenPartialHomeomorph_coe, G, Prod.mk.injEq, and_true]
        have hoff := eq_of_mem_metricProjSet (hγs ▸ hy)
        have hns : unitNormalParam S t w = unitNormalParam S t s := by
          rw [← unitNormal_paramCurve, ← hγs, unitNormal_paramCurve]
        rw [hγs, unitNormal_paramCurve, hns, ← hγs] at hoff
        dsimp only [normalOffsetParam, d_π]; exact hoff.symm.trans hr_eq.symm
      have hs_eq : s = u_star :=
        congrArg Prod.fst (e.injOn (hB_sub ⟨hs_ioo, hd_π_ioo, ht_ioo⟩) (hB_sub hbox_star) he_s)
      rw [hs_eq]
    obtain ⟨π₀, hπ₀⟩ := metricProjSet_curve_nonempty S r t
    have hunp : Metric.HasUniqueNearestPoint (curve S t) r :=
      Metric.hasUniqueNearestPoint_iff.mpr
        ⟨paramCurve S t u_star, by rwa [← hproj_eq π₀ hπ₀], hproj_eq⟩
    refine ⟨hunp, ?_⟩
    dsimp only; rw [curveProj_def]
    exact (Metric.eq_nearestPointProj_of_mem_unpSet
      (Metric.mem_unpSet_iff.mpr hunp) hπ₀).symm.trans (hproj_eq π₀ hπ₀)
  have hW_unp : ∀ p ∈ W, Metric.HasUniqueNearestPoint (curve S p.2) p.1 := by
    rintro p ⟨⟨⟨u_star, d_star, t'⟩, hbox_star, he_star⟩, h1, h2⟩
    exact (hW_proj p ⟨⟨⟨u_star, d_star, t'⟩, hbox_star, he_star⟩, h1, h2⟩
      u_star d_star t' hbox_star he_star).1
  have hW_nf : ∀ p ∈ W, 1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 ≠ 0 := by
    rintro ⟨r, t⟩ ⟨⟨⟨u_star, d_star, t'⟩, hbox_star, he_star⟩, h1, h2⟩
    have hproj_eq := (hW_proj (r, t) ⟨⟨⟨u_star, d_star, t'⟩, hbox_star, he_star⟩, h1, h2⟩
      u_star d_star t' hbox_star he_star).2
    dsimp only at hproj_eq
    simp only [e, ContDiffAt.toOpenPartialHomeomorph_coe, G, Prod.mk.injEq] at he_star
    obtain ⟨hr_eq, ht_eq⟩ := he_star; subst t'
    have hoff := eq_curveProj_sub_signedDist_smul_unitNormal S r t
    rw [hproj_eq, unitNormal_paramCurve] at hoff
    dsimp only [normalOffsetParam] at hr_eq
    have hsmul0 : (signedDist S r t - d_star) • unitNormalParam S t u_star = 0 := by
      rw [sub_smul, sub_right_inj.mp (hoff.symm.trans hr_eq.symm), sub_self]
    have hd_eq : signedDist S r t = d_star := by
      rcases smul_eq_zero.mp hsmul0 with h | h
      · exact sub_eq_zero.mp h
      · exact False.elim (by have := norm_unitNormalParam S t u_star; simp [h] at this)
    dsimp only; rw [hproj_eq, signedCurv_paramCurve, hd_eq, mul_comm]
    exact hB_nf (u_star, d_star, t) hbox_star
  exact ⟨W, hW_open, hW_mem₀, hW_unp, hW_nf,
    contDiffOn_signedDist S hW_open hW_unp hW_nf, contDiffOn_curveProj S hW_open hW_unp hW_nf⟩

/-- `Z_op = {(r, t) | d_- < d(r, t) < d_+}` (`zop`, `tech.tex` line 199). -/
theorem opZone_eq_setOf_signedDist (S : MovingCurveSystem) (dMin dMax : ℝ) :
    OpZone S dMin dMax =
      {p : E2 × ℝ | dMin < signedDist S p.1 p.2 ∧ signedDist S p.1 p.2 < dMax} :=
  Set.ext fun _ ↦ mem_opZone_iff
/-- The operational zone `Z_op` is open in `E2 × ℝ`. -/
theorem isOpen_opZone (S : MovingCurveSystem) (dMin dMax : ℝ) : IsOpen (OpZone S dMin dMax) :=
  opZone_eq_setOf_signedDist S dMin dMax ▸
    (isOpen_lt continuous_const (continuous_signedDist S)).inter
      (isOpen_lt (continuous_signedDist S) continuous_const)
/-- Under `ass.focal`, `d(r, t)` is `C²` on `Z_op`. -/
theorem AssFocal.contDiffOn_signedDist_opZone {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) :
    ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ signedDist S p.1 p.2) (OpZone S dMin dMax) :=
  contDiffOn_signedDist S (isOpen_opZone S dMin dMax) hF.uniqueNearestPoint_opZone
    fun _ hp ↦ (hF.one_add_curv_mul_pos hp).ne'
/-- Under `ass.focal`, `π(r, t)` is `C²` on `Z_op`. -/
theorem AssFocal.contDiffOn_curveProj_opZone {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) :
    ContDiffOn ℝ 2 (fun p : E2 × ℝ ↦ curveProj S p.1 p.2) (OpZone S dMin dMax) :=
  contDiffOn_curveProj S (isOpen_opZone S dMin dMax) hF.uniqueNearestPoint_opZone
    fun _ hp ↦ (hF.one_add_curv_mul_pos hp).ne'
end Papers.arxiv_2012_13240
