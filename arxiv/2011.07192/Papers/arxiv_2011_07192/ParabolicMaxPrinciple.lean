module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Chun Liu, Andrei Tarfulea,
   "Positivity of temperature for some non-isothermal fluid models", arXiv:2011.07192,
   https://arxiv.org/abs/2011.07192, DOI: https://doi.org/10.1016/j.jde.2022.08.025. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07192.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Parabolic Maximum/Minimum Principles and Spatial Calculus on the Torus

Spatial extremum theory (`torusMin`, `torusMax`), parabolic comparison principles on `[0, t₁]`,
open-closed positivity bootstraps on `[0, T)`, and calculus identities for smooth periodic fields
and weighted quantities `F(ρ) ρ θ` on `[0, T) × 𝕋ⁿ`. All proofs use standard Lean axioms.

## Source correspondence

- Spatial extrema and critical-point calculus (`main.tex:574-612`, `807-852`).
- Parabolic max/min principles and continuity bootstrap (`main.tex:611-612`, `718-720`, `1002`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2011_07192

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Spatial extrema, `torusMin`, and `torusMax` -/

section SpatialExtrema

variable {n : ℕ} {T t : ℝ} {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

/-- A smooth periodic field is `C^∞` on `[0, T) × ℝⁿ`. -/
theorem IsSmoothPeriodicField.contDiffOn (hw : IsSmoothPeriodicField n T w) :
    ContDiffOn ℝ ∞ w (Ico 0 T ×ˢ univ) := (isSmoothPeriodicField_iff.mp hw).1

/-- Each time slice `t ∈ [0, T)` of a smooth periodic field is `ℤⁿ`-lattice periodic. -/
theorem IsSmoothPeriodicField.isLatticePeriodic (hw : IsSmoothPeriodicField n T w)
    (ht : t ∈ Ico 0 T) : Dynamics.IsLatticePeriodic (fun y ↦ w (t, y)) :=
  (isSmoothPeriodicField_iff.mp hw).2 t ht

/-- A smooth periodic field attains a spatial global minimum at every time `t ∈ [0, T)`. -/
theorem exists_spatial_isMinOn (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsMinOn (fun y ↦ w (t, y)) univ x :=
  (hw.isLatticePeriodic ht).exists_isMinOn_univ (hw.continuous_space ht)

/-- A smooth periodic field attains a spatial global maximum at every time `t ∈ [0, T)`. -/
theorem exists_spatial_isMaxOn (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsMaxOn (fun y ↦ w (t, y)) univ x :=
  (hw.isLatticePeriodic ht).exists_isMaxOn_univ (hw.continuous_space ht)

/-- At a spatial global minimum, the spatial gradient vanishes. -/
theorem spaceGrad_eq_zero_of_isMinOn (hmin : IsMinOn (fun y ↦ w (t, y)) univ x) :
    spaceGrad w t x = 0 := by
  rw [spaceGrad_apply, TauCeti.gradient_eq_zero_iff]
  exact (hmin.isLocalMin univ_mem).fderiv_eq_zero

/-- At a spatial global maximum, the spatial gradient vanishes. -/
theorem spaceGrad_eq_zero_of_isMaxOn (hmax : IsMaxOn (fun y ↦ w (t, y)) univ x) :
    spaceGrad w t x = 0 := by
  rw [spaceGrad_apply, TauCeti.gradient_eq_zero_iff]
  exact (hmax.isLocalMax univ_mem).fderiv_eq_zero

/-- At a spatial global minimum of a smooth periodic field, the spatial Laplacian is nonnegative. -/
theorem spaceLaplacian_nonneg_of_isMinOn (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T)
    (hmin : IsMinOn (fun y ↦ w (t, y)) univ x) : 0 ≤ spaceLaplacian w t x := by
  rw [spaceLaplacian_apply]; exact TauCeti.laplacian_nonneg_of_isLocalMin
    ((hw.contDiff_space ht).contDiffAt.of_le (by simp)) (hmin.isLocalMin univ_mem)

/-- At a spatial global maximum of a smooth periodic field, the spatial Laplacian is nonpositive. -/
theorem spaceLaplacian_nonpos_of_isMaxOn (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T)
    (hmax : IsMaxOn (fun y ↦ w (t, y)) univ x) : spaceLaplacian w t x ≤ 0 := by
  rw [spaceLaplacian_apply]; exact TauCeti.laplacian_nonpos_of_isLocalMax
    ((hw.contDiff_space ht).contDiffAt.of_le (by simp)) (hmax.isLocalMax univ_mem)

/-- Spatial infimum of a scalar field `w` at time `t`. -/
noncomputable def torusMin {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  sInf (range (fun x ↦ w (t, x)))
lemma torusMin_def {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    torusMin w = fun t ↦ sInf (range (fun x ↦ w (t, x))) := by rfl
@[simp] lemma torusMin_apply {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    torusMin w t = sInf (range (fun x ↦ w (t, x))) := by rfl

/-- Spatial supremum of a scalar field `w` at time `t`. -/
noncomputable def torusMax {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  sSup (range (fun x ↦ w (t, x)))
lemma torusMax_def {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    torusMax w = fun t ↦ sSup (range (fun x ↦ w (t, x))) := by rfl
@[simp] lemma torusMax_apply {n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    torusMax w t = sSup (range (fun x ↦ w (t, x))) := by rfl

/-- A smooth periodic field is bounded below at every `t ∈ [0, T)` by `torusMin w t`. -/
theorem torusMin_le (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : torusMin w t ≤ w (t, x) :=
  csInf_le ((hw.isLatticePeriodic ht).bddBelow_range (hw.continuous_space ht)) (mem_range_self x)

/-- A smooth periodic field is bounded above at every `t ∈ [0, T)` by `torusMax w t`. -/
theorem le_torusMax (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : w (t, x) ≤ torusMax w t :=
  le_csSup ((hw.isLatticePeriodic ht).bddAbove_range (hw.continuous_space ht)) (mem_range_self x)

/-- Any global spatial minimizer attains `torusMin`. -/
theorem eq_torusMin_of_isMinOn (hmin : IsMinOn (fun y ↦ w (t, y)) univ x) :
    w (t, x) = torusMin w t := le_antisymm
  (le_csInf (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)))
  (csInf_le ⟨w (t, x), by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩ (mem_range_self x))

/-- Any global spatial maximizer attains `torusMax`. -/
theorem eq_torusMax_of_isMaxOn (hmax : IsMaxOn (fun y ↦ w (t, y)) univ x) :
    w (t, x) = torusMax w t := le_antisymm
  (le_csSup ⟨w (t, x), by rintro _ ⟨y, rfl⟩; exact hmax (mem_univ y)⟩ (mem_range_self x))
  (csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hmax (mem_univ y)))

/-- A smooth periodic field attains `torusMin w t` at some spatial point. -/
theorem exists_eq_torusMin (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    ∃ x : EuclideanSpace ℝ (Fin n), w (t, x) = torusMin w t :=
  let ⟨x, hx⟩ := exists_spatial_isMinOn hw ht; ⟨x, eq_torusMin_of_isMinOn hx⟩

/-- A smooth periodic field attains `torusMax w t` at some spatial point. -/
theorem exists_eq_torusMax (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    ∃ x : EuclideanSpace ℝ (Fin n), w (t, x) = torusMax w t :=
  let ⟨x, hx⟩ := exists_spatial_isMaxOn hw ht; ⟨x, eq_torusMax_of_isMaxOn hx⟩

private theorem image_closedBall_sqrt_eq_range (hw : IsSmoothPeriodicField n T w)
    (ht : t ∈ Ico 0 T) : (fun x : EuclideanSpace ℝ (Fin n) ↦ w (t, x)) ''
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) = range (fun x ↦ w (t, x)) := by
  refine subset_antisymm (image_subset_range _ _) ?_
  rintro _ ⟨y, rfl⟩; obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube y
  refine ⟨Dynamics.intShift k y, ?_, hw.isLatticePeriodic ht y k⟩
  simpa only [mem_closedBall, dist_zero_right] using Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk

private theorem continuous_domRestrict_field (hw : IsSmoothPeriodicField n T w) :
    Continuous (fun p : (Ico 0 T) × EuclideanSpace ℝ (Fin n) ↦ w (p.1.1, p.2)) :=
  hw.continuousOn.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    fun p ↦ ⟨p.1.2, mem_univ p.2⟩

/-- `torusMin w` is continuous on `[0, T)` for any smooth periodic field `w`. -/
theorem continuousOn_torusMin (hw : IsSmoothPeriodicField n T w) :
    ContinuousOn (torusMin w) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n)).continuous_sInf
    (f := fun (s : Ico 0 T) x ↦ w (s.1, x)) (continuous_domRestrict_field hw)).congr fun s ↦ ?_
  rw [domRestrict_apply, torusMin_apply, image_closedBall_sqrt_eq_range hw s.2]

/-- `torusMax w` is continuous on `[0, T)` for any smooth periodic field `w`. -/
theorem continuousOn_torusMax (hw : IsSmoothPeriodicField n T w) :
    ContinuousOn (torusMax w) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n)).continuous_sSup
    (f := fun (s : Ico 0 T) x ↦ w (s.1, x)) (continuous_domRestrict_field hw)).congr fun s ↦ ?_
  rw [domRestrict_apply, torusMax_apply, image_closedBall_sqrt_eq_range hw s.2]

/-- A smooth periodic field is bounded on `[0, t₁] × ℝⁿ` for every `t₁ ∈ [0, T)`. -/
theorem IsSmoothPeriodicField.exists_bound_on_Icc (hw : IsSmoothPeriodicField n T w)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), |w (t, x)| ≤ M := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 t₁ ×ˢ closedBall 0 (Real.sqrt n)
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n))
  have hc : ContinuousOn (fun p ↦ |w p|) K :=
    (hw.continuousOn.mono (prod_mono (Icc_subset_Ico_right ht₁.2) (subset_univ _))).abs
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hmem : (t, Dynamics.intShift k x) ∈ K := ⟨ht, by
    simpa only [mem_closedBall, dist_zero_right] using
      Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk⟩
  have hper : w (t, Dynamics.intShift k x) = w (t, x) :=
    hw.isLatticePeriodic (Icc_subset_Ico_right ht₁.2 ht) x k
  exact hper ▸ (hB ⟨_, hmem, rfl⟩).trans (le_max_left _ _)

/-- The spatial Laplacian of a smooth periodic field is lattice-periodic at every `t ∈ [0, T)`. -/
theorem IsSmoothPeriodicField.isLatticePeriodic_spaceLaplacian
    (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    Dynamics.IsLatticePeriodic (fun x ↦ spaceLaplacian w t x) := by
  intro x k
  have hshift : ∀ y : EuclideanSpace ℝ (Fin n),
      w (t, y) = w (t, Dynamics.intShift k y) := fun y ↦ (hw.isLatticePeriodic ht y k).symm
  have htr_fn : Dynamics.intShift k =
      fun z : EuclideanSpace ℝ (Fin n) ↦ z + Dynamics.intLatticeVec k :=
    funext (Dynamics.intShift_def k)
  have hfd : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z ↦ w (t, z)) (Dynamics.intShift k y) = fderiv ℝ (fun z ↦ w (t, z)) y := by
    intro y
    have hs : (fun z ↦ w (t, z)) = (fun z ↦ w (t, z)) ∘ Dynamics.intShift k :=
      funext fun z ↦ hshift z
    have hdiff := (hw.contDiff_space ht).differentiable (by simp) (Dynamics.intShift k y)
    have htr : HasFDerivAt (Dynamics.intShift k)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
      rw [htr_fn]
      exact (hasFDerivAt_id y).add_const (Dynamics.intLatticeVec k)
    have hcomp := (hdiff.hasFDerivAt.comp y htr).fderiv
    rw [← hs] at hcomp
    simpa only [ContinuousLinearMap.comp_id] using hcomp.symm
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ w (t, y))) (Dynamics.intShift k x) =
      fderiv ℝ (fderiv ℝ (fun y ↦ w (t, y))) x := by
    have hs : fderiv ℝ (fun y ↦ w (t, y)) =
        fderiv ℝ (fun y ↦ w (t, y)) ∘ Dynamics.intShift k :=
      funext fun z ↦ (hfd z).symm
    have hdiff :=
      ((hw.contDiff_space ht).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
        (Dynamics.intShift k x)
    have htr : HasFDerivAt (Dynamics.intShift k)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
      rw [htr_fn]
      exact (hasFDerivAt_id x).add_const (Dynamics.intLatticeVec k)
    have hcomp := (hdiff.hasFDerivAt.comp x htr).fderiv
    rw [← hs] at hcomp
    simpa only [ContinuousLinearMap.comp_id] using hcomp.symm
  simp only [spaceLaplacian_apply, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, hfd2]

/-- The spatial Laplacian of a smooth periodic field is jointly continuous on `[0, T) × ℝⁿ`. -/
theorem IsSmoothPeriodicField.continuousOn_spaceLaplacian
    (hw : IsSmoothPeriodicField n T w) :
    ContinuousOn (fun p ↦ spaceLaplacian w p.1 p.2) (Ico 0 T ×ˢ univ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (ℝ × E) := Ico 0 T ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  let inr : E →L[ℝ] ℝ × E :=
    ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E)
  let compInr : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inr
  let DF : ℝ × E → E →L[ℝ] ℝ := fun p ↦ compInr (fderivWithin ℝ w S p)
  have hDF_cd : ContDiffOn ℝ ∞ DF S :=
    compInr.contDiff.comp_contDiffOn (hw.contDiffOn.fderivWithin hS_uniq (by simp))
  have hDF_eq : ∀ t ∈ Ico 0 T, ∀ y : E, fderiv ℝ (fun z ↦ w (t, z)) y = DF (t, y) := by
    intro t ht y
    have hι : HasFDerivAt (fun z : E ↦ (t, z)) inr y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    have hw_d : HasFDerivWithinAt w (fderivWithin ℝ w S (t, y)) S (t, y) :=
      ((hw.contDiffOn.differentiableOn (by simp)) (t, y) ⟨ht, trivial⟩).hasFDerivWithinAt
    exact (hw_d.comp_hasFDerivAt y hι (Filter.Eventually.of_forall fun _ ↦ ⟨ht, trivial⟩)).fderiv
  let compInr2 : ((ℝ × E) →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] ℝ)).flip inr
  let D2F : ℝ × E → E →L[ℝ] (E →L[ℝ] ℝ) := fun p ↦ compInr2 (fderivWithin ℝ DF S p)
  have hD2F_cont : ContinuousOn D2F S :=
    compInr2.continuous.comp_continuousOn (hDF_cd.continuousOn_fderivWithin hS_uniq (by simp))
  have hD2F_eq : ∀ t ∈ Ico 0 T, ∀ x : E,
      fderiv ℝ (fderiv ℝ (fun z ↦ w (t, z))) x = D2F (t, x) := by
    intro t ht x
    have hι : HasFDerivAt (fun z : E ↦ (t, z)) inr x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hDF_d : HasFDerivWithinAt DF (fderivWithin ℝ DF S (t, x)) S (t, x) :=
      ((hDF_cd.differentiableOn (by simp)) (t, x) ⟨ht, trivial⟩).hasFDerivWithinAt
    have hcomp : HasFDerivAt (fun y ↦ DF (t, y)) (D2F (t, x)) x :=
      hDF_d.comp_hasFDerivAt x hι (Filter.Eventually.of_forall fun _ ↦ ⟨ht, trivial⟩)
    rw [show fderiv ℝ (fun z ↦ w (t, z)) = fun y ↦ DF (t, y) from funext (hDF_eq t ht)]
    exact hcomp.fderiv
  let b := stdOrthonormalBasis ℝ E
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E ↦ (D2F p (b i)) (b i)) S := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous)).comp_continuousOn hD2F_cont
  have hsum : ContinuousOn (fun p : ℝ × E ↦ ∑ i, (D2F p (b i)) (b i)) S := by
    have hs : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        ContinuousOn (fun p : ℝ × E ↦ ∑ i ∈ s, (D2F p (b i)) (b i)) S := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a s ha ih =>
        refine ((hterm a).add ih).congr fun p _ ↦ ?_
        simp [Finset.sum_insert ha]
    exact hs Finset.univ
  refine hsum.congr fun p hp ↦ ?_
  rw [spaceLaplacian_apply, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD2F_eq p.1 hp.1 p.2]

/-- The spatial Laplacian of a smooth periodic field is bounded on `[0, t₁] × ℝⁿ`. -/
theorem IsSmoothPeriodicField.exists_bound_spaceLaplacian_on_Icc
    (hw : IsSmoothPeriodicField n T w) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), |spaceLaplacian w t x| ≤ M := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 t₁ ×ˢ closedBall 0 (Real.sqrt n)
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n))
  have hc : ContinuousOn (fun p ↦ |spaceLaplacian w p.1 p.2|) K :=
    (hw.continuousOn_spaceLaplacian.mono
      (prod_mono (Icc_subset_Ico_right ht₁.2) (subset_univ _))).abs
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hmem : (t, Dynamics.intShift k x) ∈ K := ⟨ht, by
    simpa only [mem_closedBall, dist_zero_right] using
      Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk⟩
  have hper : spaceLaplacian w t (Dynamics.intShift k x) = spaceLaplacian w t x :=
    hw.isLatticePeriodic_spaceLaplacian (Icc_subset_Ico_right ht₁.2 ht) x k
  exact hper ▸ (hB ⟨_, hmem, rfl⟩).trans (le_max_left _ _)

end SpatialExtrema

/-! ### Parabolic comparison principles on `[0, t₁]` -/

section ParabolicComparison

private theorem torusMin_neg {n : ℕ} {T t : ℝ} {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsSmoothPeriodicField n T w) (ht : t ∈ Ico 0 T) :
    torusMin (fun p ↦ -w p) t = -torusMax w t := by
  refine le_antisymm ?_ (le_csInf (range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ neg_le_neg (le_torusMax hw ht x))
  obtain ⟨x, hx⟩ := exists_eq_torusMax hw ht
  exact csInf_le ((hw.isLatticePeriodic ht).neg.bddBelow_range (hw.continuous_space ht).neg)
    ⟨x, by simp [hx]⟩

private theorem isSmoothPeriodicField_neg {n : ℕ} {T : ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsSmoothPeriodicField n T w) :
    IsSmoothPeriodicField n T (fun p ↦ -w p) :=
  isSmoothPeriodicField_iff.mpr ⟨hw.contDiffOn.neg, fun _ ht ↦ (hw.isLatticePeriodic ht).neg⟩

/-- **Parabolic minimum principle on `[0, t₁]`.** If at every `t ∈ (0, t₁]` and spatial global
minimizer `x` with `w (t, x) < torusMin w 0` we have `∂ₜ w (t, x) ≥ 0`, then
`torusMin w 0 ≤ w (t, x)` on `[0, t₁] × ℝⁿ`. -/
theorem parabolic_min_principle_on_Icc {n : ℕ} {T t₁ : ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsSmoothPeriodicField n T w) (ht₁ : t₁ ∈ Ico 0 T)
    (hmin : ∀ t ∈ Ioc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun y ↦ w (t, y)) univ x → w (t, x) < torusMin w 0 →
        0 ≤ timeDeriv (Ico 0 T) w t x) :
    ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), torusMin w 0 ≤ w (t, x) := by
  by_contra! hbad; rcases hbad with ⟨t_star, ht_star, x_star, hlt_star⟩
  have hT : 0 < T := ht₁.1.trans_lt ht₁.2
  have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star.1 fun h ↦
    (torusMin_le hw (left_mem_Ico.mpr hT) x_star).not_gt (h ▸ hlt_star)
  have ht₁_pos : 0 < t₁ := ht_star_pos.trans_le ht_star.2
  let δ : ℝ := torusMin w 0 - w (t_star, x_star); let ε : ℝ := δ / (2 * t₁)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt_star) (by positivity)
  let u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ w p + ε * p.1
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (Real.sqrt n)
  have hu_cont : ContinuousOn u (Icc 0 t₁ ×ˢ K) :=
    (hw.continuousOn.mono (prod_mono (Icc_subset_Ico_right ht₁.2) (subset_univ _))).add
      (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨t₀, x₀⟩, ht₀K, hu_minK⟩ := (isCompact_Icc.prod (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n))).exists_isMinOn
    ⟨(0, 0), left_mem_Icc.mpr ht₁.1, mem_closedBall_self (Real.sqrt_nonneg n)⟩ hu_cont
  have ht₀_Icc : t₀ ∈ Icc 0 t₁ := ht₀K.1
  have hu_min : ∀ t ∈ Icc 0 t₁, ∀ y : EuclideanSpace ℝ (Fin n), u (t₀, x₀) ≤ u (t, y) := by
    intro t ht y; obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube y
    have hyK : (t, Dynamics.intShift k y) ∈ Icc 0 t₁ ×ˢ K := ⟨ht, by
      simpa only [K, mem_closedBall, dist_zero_right] using
        Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk⟩
    exact (hu_minK hyK).trans_eq (by
      simp only [u, hw.isLatticePeriodic (Icc_subset_Ico_right ht₁.2 ht) y k])
  have hu_star : u (t_star, x_star) < torusMin w 0 := by
    have hle : ε * t_star ≤ δ / 2 := (mul_le_mul_of_nonneg_left ht_star.2 hε.le).trans_eq
      (by dsimp [ε]; field_simp [ht₁_pos.ne'])
    dsimp [u]; linarith [show δ = torusMin w 0 - w (t_star, x_star) from rfl]
  have ht₀_pos : 0 < t₀ := by
    by_contra hle0
    have h0le : torusMin w 0 ≤ u (t₀, x₀) := by
      simpa [u, le_antisymm (not_lt.mp hle0) ht₀_Icc.1] using
        torusMin_le hw (left_mem_Ico.mpr hT) x₀
    exact (h0le.trans (hu_min t_star ht_star x_star)).not_gt hu_star
  have ht₀_Ico : t₀ ∈ Ico 0 T := Icc_subset_Ico_right ht₁.2 ht₀_Icc
  have hx₀_min : IsMinOn (fun y ↦ w (t₀, y)) univ x₀ := fun y _ ↦
    le_of_add_le_add_right (a := ε * t₀) (hu_min t₀ ht₀_Icc y)
  have hw₀_lt : w (t₀, x₀) < torusMin w 0 := by
    have hu_lt := (hu_min t_star ht_star x_star).trans_lt hu_star
    have hpos_eps : 0 < ε * t₀ := mul_pos hε ht₀_pos; dsimp [u] at hu_lt; linarith
  have hderiv_nonneg := hmin t₀ ⟨ht₀_pos, ht₀_Icc.2⟩ x₀ hx₀_min hw₀_lt
  have hderiv_u : HasDerivWithinAt (fun s ↦ u (s, x₀)) (timeDeriv (Ico 0 T) w t₀ x₀ + ε)
      (Ioo 0 t₀) t₀ := ((hw.hasDerivWithinAt_time ht₀_Ico x₀).mono
    (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right ht₀_Ico.2.le))).add
    (by simpa using ((hasDerivAt_id t₀).const_mul ε).hasDerivWithinAt)
  have hne : (𝓝[Ioo 0 t₀] t₀).NeBot := by
    rw [show Ioo 0 t₀ = Iio t₀ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀_pos))]
    exact nhdsLT_neBot t₀
  have hlim_nonpos : timeDeriv (Ico 0 T) w t₀ x₀ + ε ≤ 0 :=
    le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hderiv_u)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        rw [slope_def_field]; exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hu_min s ⟨hs.1.le, hs.2.le.trans ht₀_Icc.2⟩ x₀)) (sub_neg.mpr hs.2).le)
  linarith

/-- **Parabolic maximum principle on `[0, t₁]`.** If at every `t ∈ (0, t₁]` and spatial global
maximizer `x` with `torusMax w 0 < w (t, x)` we have `∂ₜ w (t, x) ≤ 0`, then
`w (t, x) ≤ torusMax w 0` on `[0, t₁] × ℝⁿ`. -/
theorem parabolic_max_principle_on_Icc {n : ℕ} {T t₁ : ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsSmoothPeriodicField n T w) (ht₁ : t₁ ∈ Ico 0 T)
    (hmax : ∀ t ∈ Ioc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      IsMaxOn (fun y ↦ w (t, y)) univ x → torusMax w 0 < w (t, x) →
        timeDeriv (Ico 0 T) w t x ≤ 0) :
    ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), w (t, x) ≤ torusMax w 0 := by
  have hT : 0 < T := ht₁.1.trans_lt ht₁.2
  have hv_min : ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      torusMin (fun p ↦ -w p) 0 ≤ -w (t, x) := by
    refine parabolic_min_principle_on_Icc (isSmoothPeriodicField_neg hw) ht₁
      fun t ht x hmin hlt ↦ ?_
    have ht_Ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans_lt ht₁.2⟩
    rw [torusMin_neg hw (left_mem_Ico.mpr hT)] at hlt
    rw [show timeDeriv (Ico 0 T) (fun p ↦ -w p) t x = -timeDeriv (Ico 0 T) w t x by
      rw [timeDeriv_apply]
      exact (hw.hasDerivWithinAt_time ht_Ico x).neg.derivWithin (uniqueDiffOn_Ico 0 T t ht_Ico)]
    exact neg_nonneg.mpr
      (hmax t ht x (fun y hy ↦ neg_le_neg_iff.mp (hmin hy)) (neg_lt_neg_iff.mp hlt))
  intro t ht x; have h := hv_min t ht x
  rw [torusMin_neg hw (left_mem_Ico.mpr hT)] at h; exact neg_le_neg_iff.mp h

end ParabolicComparison

/-! ### Open-closed positivity bootstrap on `[0, T)` -/

section PositivityBootstrap

/-- Strict positivity on `ℝⁿ` at `t₀ ∈ [0, T)` extends to a time neighborhood in `[0, T)`. -/
theorem isSmoothPeriodicField_pos_open {n : ℕ} {T t₀ : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSmoothPeriodicField n T f) (ht₀ : t₀ ∈ Ico 0 T)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < f (t₀, x)) :
    ∃ δ > 0, ∀ t ∈ Ico 0 T, |t - t₀| < δ → ∀ x : EuclideanSpace ℝ (Fin n), 0 < f (t, x) := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_torusMin hf ht₀
  obtain ⟨δ, hδ, hmem⟩ := Metric.continuousWithinAt_iff.mp (continuousOn_torusMin hf t₀ ht₀)
    (torusMin f t₀) (hx₀ ▸ hpos x₀)
  refine ⟨δ, hδ, fun t ht hdist x ↦ ?_⟩
  have hlt : |torusMin f t - torusMin f t₀| < torusMin f t₀ := by
    simpa only [Real.dist_eq] using hmem ht (by simpa only [Real.dist_eq] using hdist)
  exact lt_of_lt_of_le (by linarith [(abs_lt.mp hlt).1]) (torusMin_le hf ht x)

/-- Abstract open-closed continuity bootstrap on `[0, T)`. -/
theorem bootstrap_Ico {T : ℝ} (P : ℝ → Prop) (h0 : P 0)
    (hopen : ∀ t ∈ Ico 0 T, P t → ∃ δ > 0, ∀ s ∈ Ico 0 T, |s - t| < δ → P s)
    (hclosed : ∀ t₁ ∈ Ioo 0 T, (∀ s ∈ Ico 0 t₁, P s) → P t₁) : ∀ t ∈ Ico 0 T, P t := by
  by_contra! hbad; rcases hbad with ⟨t_star, ht_star, hnot_star⟩
  let B : Set ℝ := {t ∈ Ico 0 T | ¬P t}
  have hB_ne : B.Nonempty := ⟨t_star, ht_star, hnot_star⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ hb ↦ hb.1.1⟩; let t₁ := sInf B
  have ht₁_nonneg : 0 ≤ t₁ := le_csInf hB_ne fun _ hb ↦ hb.1.1
  have ht₁_lt : t₁ < T := (csInf_le hB_bdd ⟨ht_star, hnot_star⟩).trans_lt ht_star.2
  have hPt₁ : P t₁ := by
    rcases eq_or_lt_of_le ht₁_nonneg with ht0 | ht_pos
    · simpa [← ht0] using h0
    · exact hclosed t₁ ⟨ht_pos, ht₁_lt⟩ fun s hs ↦ by
        by_contra hnot; exact (notMem_of_lt_csInf hs.2 hB_bdd) ⟨⟨hs.1, hs.2.trans ht₁_lt⟩, hnot⟩
  obtain ⟨δ, hδ, hball⟩ := hopen t₁ ⟨ht₁_nonneg, ht₁_lt⟩ hPt₁
  have ht₁_add : t₁ + δ ≤ t₁ := le_csInf hB_ne fun b hb ↦ by
    have hnot_lt : ¬|b - t₁| < δ := fun hlt ↦ hb.2 (hball b hb.1 hlt)
    rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd hb))] at hnot_lt; linarith
  linarith

/-- Joint open-closed positivity bootstrap on `[0, T)` for `(ρ, θ)`. -/
theorem bootstrap_pos_on_Ico {n : ℕ} {T : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (h0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (0, x) ∧ 0 < θ (0, x))
    (hclosed : ∀ t₁ ∈ Ioo 0 T,
      (∀ s ∈ Ico 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (s, x) ∧ 0 < θ (s, x)) →
        ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t₁, x) ∧ 0 < θ (t₁, x)) :
    ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t, x) ∧ 0 < θ (t, x) := by
  refine bootstrap_Ico (fun t ↦ ∀ x, 0 < ρ (t, x) ∧ 0 < θ (t, x)) h0 (fun t ht hpos ↦ ?_) hclosed
  obtain ⟨δ₁, hδ₁, ho₁⟩ := isSmoothPeriodicField_pos_open hρ ht fun x ↦ (hpos x).1
  obtain ⟨δ₂, hδ₂, ho₂⟩ := isSmoothPeriodicField_pos_open hθ ht fun x ↦ (hpos x).2
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist x ↦
    ⟨ho₁ s hs (hdist.trans_le (min_le_left _ _)) x,
      ho₂ s hs (hdist.trans_le (min_le_right _ _)) x⟩⟩

/-- If a smooth periodic field is everywhere positive at `t ∈ [0, T)`, its spatial infimum
`torusMin w t` is strictly positive. -/
theorem IsSmoothPeriodicField.torusMin_pos_of_pos {n : ℕ} {T : ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsSmoothPeriodicField n T w)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < w (t, x)) :
    0 < torusMin w t := by
  obtain ⟨x, hx⟩ := exists_eq_torusMin hw ht
  exact hx ▸ hpos x

/-- Endpoint positivity for `w` at `t₁ ∈ (0, T)` from an initial lower bound `0 < w (0, ·)` and a
Gronwall-type spatial-minimum differential inequality `∂ₜ w ≥ -M * w` on `(0, t₁)`. -/
theorem IsSmoothPeriodicField.pos_at_endpoint_of_deriv_ge_neg_mul
    {n : ℕ} {T t₁ M : ℝ} {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsSmoothPeriodicField n T w) (ht₁ : t₁ ∈ Ioo 0 T)
    (hw0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 < w (0, x))
    (hmin : ∀ s ∈ Ioo 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun y ↦ w (s, y)) univ x → -M * w (s, x) ≤ timeDeriv (Ico 0 T) w s x) :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 < w (t₁, x) := by
  have hT : 0 < T := ht₁.1.trans ht₁.2
  let u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ Real.exp (M * p.1) * w p
  have hu : IsSmoothPeriodicField n T u := isSmoothPeriodicField_iff.mpr
    ⟨(((contDiff_const.mul contDiff_fst).exp).contDiffOn).mul hw.contDiffOn,
      fun t ht ↦ (hw.isLatticePeriodic ht).smul (Real.exp (M * t))⟩
  have hu0 : torusMin u 0 = torusMin w 0 := by
    simp [torusMin_apply, u]
  have hmin_pos : 0 < torusMin w 0 := hw.torusMin_pos_of_pos (left_mem_Ico.mpr hT) hw0
  have hbound : ∀ s₀ ∈ Ioo 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      torusMin w 0 ≤ Real.exp (M * s₀) * w (s₀, x) := by
    intro s₀ hs₀ x
    have hs₀_Ico : s₀ ∈ Ico 0 T := ⟨hs₀.1.le, hs₀.2.trans ht₁.2⟩
    have hpar := parabolic_min_principle_on_Icc hu hs₀_Ico (fun s hs y hy _ ↦ by
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt hs₀_Ico.2⟩
      have hs_Ioo : s ∈ Ioo 0 t₁ := ⟨hs.1, hs.2.trans_lt hs₀.2⟩
      have hwy : IsMinOn (fun z ↦ w (s, z)) univ y := fun z hz ↦
        le_of_mul_le_mul_left (hy hz) (Real.exp_pos (M * s))
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (M * r)) (M * Real.exp (M * s)) s := by
        simpa [mul_comm M] using ((hasDerivAt_id s).const_mul M).exp
      have hw_d := hw.hasDerivWithinAt_time hs_Ico y
      have hu_d := hexp.hasDerivWithinAt.mul hw_d
      have hmul_eq : (fun r ↦ u (r, y)) = (fun r ↦ Real.exp (M * r)) * fun r ↦ w (r, y) := rfl
      rw [timeDeriv_apply, hmul_eq, hu_d.derivWithin (uniqueDiffOn_Ico 0 T s hs_Ico)]
      have hineq := hmin s hs_Ioo y hwy
      nlinarith [Real.exp_pos (M * s)])
    simpa [u, hu0] using hpar s₀ (right_mem_Icc.mpr hs₀.1.le) x
  intro x
  have hcont : ContinuousOn (fun s ↦ Real.exp (M * s) * w (s, x)) (Ico 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hw.continuousOn_time x)
  have ht₁_Ico : t₁ ∈ Ico 0 T := ⟨ht₁.1.le, ht₁.2⟩
  have hlim : Tendsto (fun s ↦ Real.exp (M * s) * w (s, x)) (𝓝[Ioo 0 t₁] t₁)
      (𝓝 (Real.exp (M * t₁) * w (t₁, x))) :=
    (hcont t₁ ht₁_Ico).mono_left ((nhdsWithin_mono _ Ioo_subset_Ico_self).trans
      (nhdsWithin_mono _ (Ico_subset_Ico_right ht₁.2.le)))
  have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
    rw [show Ioo 0 t₁ = Iio t₁ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁.1))]
    exact nhdsLT_neBot t₁
  have hle : torusMin w 0 ≤ Real.exp (M * t₁) * w (t₁, x) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hbound s hs x)
  exact pos_of_mul_pos_right (hmin_pos.trans_le hle) (Real.exp_pos _).le

end PositivityBootstrap

/-! ### Smoothness, differential operators, and `F(ρ) ρ θ` calculus -/

section SmoothnessAndCalculus

variable {n : ℕ} {T t : ℝ} {ρ θ f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

/-- Restricting a smooth periodic field to `[0, t₁)` (`t₁ ≤ T`) preserves regularity. -/
theorem IsSmoothPeriodicField.mono {t₁ : ℝ} (ht₁ : t₁ ≤ T) (hf : IsSmoothPeriodicField n T f) :
    IsSmoothPeriodicField n t₁ f := isSmoothPeriodicField_iff.mpr
  ⟨hf.contDiffOn.mono (prod_mono (Ico_subset_Ico_right ht₁) Subset.rfl),
    fun _ ht ↦ hf.isLatticePeriodic (Ico_subset_Ico_right ht₁ ht)⟩

/-- Product of smooth periodic fields is smooth and periodic. -/
theorem IsSmoothPeriodicField.mul (hf : IsSmoothPeriodicField n T f)
    (hg : IsSmoothPeriodicField n T g) : IsSmoothPeriodicField n T (fun p ↦ f p * g p) :=
  isSmoothPeriodicField_iff.mpr ⟨hf.contDiffOn.mul hg.contDiffOn,
    fun _ ht ↦ (hf.isLatticePeriodic ht).mul (hg.isLatticePeriodic ht)⟩

/-- Constant scalar multiple of a smooth periodic field is smooth and periodic. -/
theorem IsSmoothPeriodicField.const_mul (c : ℝ) (hf : IsSmoothPeriodicField n T f) :
    IsSmoothPeriodicField n T (fun p ↦ c * f p) := isSmoothPeriodicField_iff.mpr
  ⟨contDiffOn_const.mul hf.contDiffOn, fun _ ht ↦ (hf.isLatticePeriodic ht).smul c⟩

/-- Composition of a smooth periodic field with a `C^∞` map on a target set `s`. -/
theorem IsSmoothPeriodicField.comp_of_contDiffOn {F : ℝ → ℝ} {s : Set ℝ}
    (hF : ContDiffOn ℝ ∞ F s) (hf : IsSmoothPeriodicField n T f)
    (hmaps : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), f (t, x) ∈ s) :
    IsSmoothPeriodicField n T (fun p ↦ F (f p)) := isSmoothPeriodicField_iff.mpr
  ⟨hF.comp hf.contDiffOn fun p hp ↦ hmaps p.1 hp.1 p.2,
    fun _ ht ↦ (hf.isLatticePeriodic ht).comp F⟩

/-- Smoothness and periodicity of `p ↦ F (ρ p) * ρ p * θ p` when `ρ > 0` and `F` is `C^∞`. -/
theorem IsSmoothPeriodicField.weight_mul {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0))
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t, x)) :
    IsSmoothPeriodicField n T (fun p ↦ F (ρ p) * ρ p * θ p) :=
  ((hρ.comp_of_contDiffOn hF hρ_pos).mul hρ).mul hθ

/-- At each `t ∈ [0, T)` and `x ∈ ℝⁿ`, `y ↦ f (t, y)` is differentiable at `x`. -/
theorem IsSmoothPeriodicField.differentiableAt_space (hf : IsSmoothPeriodicField n T f)
    (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y ↦ f (t, y)) x := (hf.contDiff_space ht).differentiable (by simp) x

/-- At each `t ∈ [0, T)` and `x ∈ ℝⁿ`, `y ↦ spaceGrad f t y` is differentiable at `x`. -/
theorem IsSmoothPeriodicField.differentiableAt_spaceGrad (hf : IsSmoothPeriodicField n T f)
    (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y ↦ spaceGrad f t y) x := by
  have h1 : ContDiffAt ℝ 1 (∇ (fun y ↦ f (t, y))) x :=
    ((hf.contDiff_space ht).contDiffAt.of_le (m := 2) (by simp)).gradient_right (m := 1)
      (by norm_num)
  have h2 : (fun y ↦ spaceGrad f t y) = ∇ (fun y ↦ f (t, y)) := by funext y; rw [spaceGrad_apply]
  exact h2 ▸ h1.differentiableAt (by simp)

/-- Time derivatives on `[0, t₁)` and `[0, T)` agree at interior times `t ∈ (0, t₁)`. -/
theorem timeDeriv_congr_interval {t₁ : ℝ} (ht₁ : t₁ ≤ T) (ht : t ∈ Ioo 0 t₁) :
    timeDeriv (Ico 0 t₁) f t x = timeDeriv (Ico 0 T) f t x := by
  simp only [timeDeriv_apply, derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2),
    derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 (ht.2.trans_le ht₁))]

/-- Product rule for `timeDeriv (Ico 0 T)`. -/
theorem timeDeriv_mul (hf : IsSmoothPeriodicField n T f) (hg : IsSmoothPeriodicField n T g)
    (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    timeDeriv (Ico 0 T) (fun p ↦ f p * g p) t x =
      f (t, x) * timeDeriv (Ico 0 T) g t x + g (t, x) * timeDeriv (Ico 0 T) f t x := by
  have hmul : HasDerivWithinAt (fun s ↦ f (s, x) * g (s, x))
      (timeDeriv (Ico 0 T) f t x * g (t, x) + f (t, x) * timeDeriv (Ico 0 T) g t x)
      (Ico 0 T) t := (hf.hasDerivWithinAt_time ht x).mul (hg.hasDerivWithinAt_time ht x)
  rw [timeDeriv_apply, hmul.derivWithin (uniqueDiffOn_Ico 0 T t ht)]; ring

/-- Time-derivative decomposition `∂ₜ(F(ρ) ρ θ) = θ F'(ρ) ρ ∂ₜρ + F(ρ) ∂ₜ(ρ θ)`. -/
theorem timeDeriv_weight_mul {F : ℝ → ℝ} (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n))
    (hF : DifferentiableAt ℝ F (ρ (t, x))) :
    timeDeriv (Ico 0 T) (fun p ↦ F (ρ p) * ρ p * θ p) t x =
      θ (t, x) * deriv F (ρ (t, x)) * ρ (t, x) * timeDeriv (Ico 0 T) ρ t x +
        F (ρ (t, x)) * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x := by
  have h1 : HasDerivWithinAt (fun s ↦ F (ρ (s, x)))
      (deriv F (ρ (t, x)) * timeDeriv (Ico 0 T) ρ t x) (Ico 0 T) t :=
    hF.hasDerivAt.comp_hasDerivWithinAt t (hρ.hasDerivWithinAt_time ht x)
  have hmul : HasDerivWithinAt (fun s ↦ F (ρ (s, x)) * (ρ (s, x) * θ (s, x)))
      (deriv F (ρ (t, x)) * timeDeriv (Ico 0 T) ρ t x * (ρ (t, x) * θ (t, x)) +
        F (ρ (t, x)) * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x) (Ico 0 T) t :=
    h1.mul ((hρ.mul hθ).hasDerivWithinAt_time ht x)
  have heq : (fun s ↦ F (ρ (s, x)) * ρ (s, x) * θ (s, x)) =
      fun s ↦ F (ρ (s, x)) * (ρ (s, x) * θ (s, x)) := funext fun _ ↦ mul_assoc _ _ _
  rw [timeDeriv_apply, heq, hmul.derivWithin (uniqueDiffOn_Ico 0 T t ht)]; ring

private theorem spaceGrad_mul {f₁ g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hg₁ : DifferentiableAt ℝ g₁ x) :
    ∇ (fun y ↦ f₁ y * g₁ y) x = f₁ x • ∇ g₁ x + g₁ x • ∇ f₁ x := by
  rw [gradient, fderiv_fun_mul hf₁ hg₁, map_add, map_smul, map_smul]; simp [gradient]

private theorem spaceGrad_comp {F : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : DifferentiableAt ℝ F (q x)) (hq : DifferentiableAt ℝ q x) :
    ∇ (fun y ↦ F (q y)) x = deriv F (q x) • ∇ q x :=
  (hF.hasDerivAt.comp_hasGradientAt hq.hasGradientAt).gradient

/-- Divergence of a spatial gradient equals the spatial Laplacian. -/
theorem spaceDiv_spaceGrad (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaceDiv (fun p ↦ spaceGrad φ p.1 p.2) t x = spaceLaplacian φ t x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  let S := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  let T := (toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hf : fderiv ℝ (fun y ↦ spaceGrad φ t y) x =
      S.comp (fderiv ℝ (fderiv ℝ (fun y ↦ φ (t, y))) x) := by
    have hcomp : (fun y ↦ spaceGrad φ t y) = S ∘ fderiv ℝ (fun y ↦ φ (t, y)) := by
      funext y; rw [spaceGrad_apply]; rfl
    rw [hcomp]
    by_cases hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ φ (t, y))) x
    · exact (S.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    · have hnd : ¬DifferentiableAt ℝ (S ∘ fderiv ℝ (fun y ↦ φ (t, y))) x := fun hc ↦ hdiff <| by
        have hid : T ∘ S ∘ fderiv ℝ (fun y ↦ φ (t, y)) = fderiv ℝ (fun y ↦ φ (t, y)) :=
          funext fun y ↦ by simp [S, T]
        exact hid ▸ T.differentiableAt.comp x hc
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdiff,
        ContinuousLinearMap.comp_zero]
  rw [spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply, spaceLaplacian_apply,
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, fderiv ℝ (fun y ↦ spaceGrad φ t y) x (b i)⟫_ℝ =
    fderiv ℝ (fderiv ℝ (fun y ↦ φ (t, y))) x (b i) (b i)
  rw [hf, ContinuousLinearMap.comp_apply, real_inner_comm]; simp [S]

/-- Product rule `∇ₓ · (φ u) = ⟨∇ₓ φ, u⟩ + φ (∇ₓ · u)` for `spaceDiv`. -/
theorem spaceDiv_smul {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ (t, y)) x)
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    spaceDiv (fun p ↦ φ p • u p) t x =
      ⟪spaceGrad φ t x, u (t, x)⟫_ℝ + φ (t, x) * spaceDiv u t x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_smul hφ hu,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    smul_eq_mul, spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply]
  simp_rw [LinearMap.trace_eq_sum_inner _ b]
  have h1 : ∑ i, ⟪b i, (((fderiv ℝ (fun y ↦ φ (t, y)) x).smulRight (u (t, x))).toLinearMap)
      (b i)⟫_ℝ = ⟪spaceGrad φ t x, u (t, x)⟫_ℝ := by
    rw [← b.sum_inner_mul_inner (spaceGrad φ t x) (u (t, x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [real_inner_smul_right, inner_gradient_left, spaceGrad_apply]
  rw [h1]; ring

/-- Expansion of `∇ₓ · (φ ∇ₓ g) = ⟨∇ₓ φ, ∇ₓ g⟩ + φ Δₓ g`. -/
theorem spaceDiv_smul_spaceGrad {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ (t, y)) x)
    (hg : IsSmoothPeriodicField n T g) (ht : t ∈ Ico 0 T) :
    spaceDiv (fun p ↦ φ p • spaceGrad g p.1 p.2) t x =
      ⟪spaceGrad φ t x, spaceGrad g t x⟫_ℝ + φ (t, x) * spaceLaplacian g t x := by
  rw [spaceDiv_smul hφ (hg.differentiableAt_spaceGrad ht x), spaceDiv_spaceGrad]

/-- Spatial gradient formula for the weighted field `p ↦ F (ρ p) * ρ p * θ p`. -/
theorem spaceGrad_weight_mul {F : ℝ → ℝ} (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n))
    (hF : DifferentiableAt ℝ F (ρ (t, x))) :
    spaceGrad (fun p ↦ F (ρ p) * ρ p * θ p) t x =
      ((deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x)) • spaceGrad ρ t x +
        (F (ρ (t, x)) * ρ (t, x)) • spaceGrad θ t x := by
  have hρd := hρ.differentiableAt_space ht x; have hθd := hθ.differentiableAt_space ht x
  have hFρd : DifferentiableAt ℝ (fun y ↦ F (ρ (t, y))) x := hF.comp x hρd
  have h1d : DifferentiableAt ℝ (fun y ↦ F (ρ (t, y)) * ρ (t, y)) x := hFρd.mul hρd
  have hprod1 : ∇ (fun y ↦ F (ρ (t, y)) * ρ (t, y)) x =
      (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) • ∇ (fun y ↦ ρ (t, y)) x := by
    rw [spaceGrad_mul hFρd hρd, spaceGrad_comp hF hρd, smul_smul, ← add_smul, add_comm (F _),
      mul_comm (ρ _)]
  rw [spaceGrad_apply]; change ∇ (fun y ↦ (F (ρ (t, y)) * ρ (t, y)) * θ (t, y)) x = _
  rw [spaceGrad_mul h1d hθd, hprod1, smul_smul, add_comm, mul_comm (θ (t, x))]
  simp only [spaceGrad_apply]

/-- Critical-point relation `\eqref{eq:crit-grad}` / `\eqref{eq:crit-grad2}`: when
`∇ₓ(F(ρ) ρ θ) = 0`, `∇ₓ ρ` is a scalar multiple of `∇ₓ θ`. -/
theorem spaceGrad_rho_eq_of_weight_crit {F : ℝ → ℝ} (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n))
    (hF : DifferentiableAt ℝ F (ρ (t, x)))
    (hcrit : spaceGrad (fun p ↦ F (ρ p) * ρ p * θ p) t x = 0)
    (hc : deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x)) ≠ 0) (hθ0 : θ (t, x) ≠ 0) :
    spaceGrad ρ t x =
      (-(F (ρ (t, x)) * ρ (t, x)) /
        ((deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x))) • spaceGrad θ t x := by
  have hgrad := spaceGrad_weight_mul hρ hθ ht x hF; rw [hcrit] at hgrad
  have hsmul : ((deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x)) • spaceGrad ρ t x =
      (-(F (ρ (t, x)) * ρ (t, x))) • spaceGrad θ t x := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hgrad.symm
  have hinv := congr_arg (((deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x))⁻¹ • ·) hsmul
  simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hθ0), one_smul, ← div_eq_inv_mul]
    using hinv

/-- Spatial Laplacian expansion of `F(ρ) ρ θ`. -/
theorem spaceLaplacian_weight_mul {F : ℝ → ℝ} (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n))
    (hF : ContDiffAt ℝ 2 F (ρ (t, x))) :
    spaceLaplacian (fun p ↦ F (ρ p) * ρ p * θ p) t x =
      (deriv (deriv F) (ρ (t, x)) * ρ (t, x) + 2 * deriv F (ρ (t, x))) * θ (t, x) *
          ‖spaceGrad ρ t x‖ ^ 2 +
        2 * (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) *
          ⟪spaceGrad θ t x, spaceGrad ρ t x⟫_ℝ +
        (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x) * spaceLaplacian ρ t x +
        F (ρ (t, x)) * ρ (t, x) * spaceLaplacian θ t x := by
  have hρ2 : ContDiffAt ℝ 2 (fun y ↦ ρ (t, y)) x :=
    (hρ.contDiff_space ht).contDiffAt.of_le (by simp)
  have hθ2 : ContDiffAt ℝ 2 (fun y ↦ θ (t, y)) x :=
    (hθ.contDiff_space ht).contDiffAt.of_le (by simp)
  have hFρ2 : ContDiffAt ℝ 2 (fun y ↦ F (ρ (t, y))) x := hF.comp x hρ2
  have hFd := hF.differentiableAt (by simp); have hρd := hρ.differentiableAt_space ht x
  have hFρd : DifferentiableAt ℝ (fun y ↦ F (ρ (t, y))) x := hFd.comp x hρd
  have hg_grad : ∇ (fun y ↦ F (ρ (t, y)) * ρ (t, y)) x =
      (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) • ∇ (fun y ↦ ρ (t, y)) x := by
    rw [spaceGrad_mul hFρd hρd, spaceGrad_comp hFd hρd, smul_smul, ← add_smul,
      add_comm (F _), mul_comm (ρ _)]
  have hcomp_lap : Δ (fun y ↦ F (ρ (t, y))) x =
      deriv (deriv F) (ρ (t, x)) * ‖spaceGrad ρ t x‖ ^ 2 +
        deriv F (ρ (t, x)) * spaceLaplacian ρ t x := by
    simpa [Function.comp_def, spaceGrad_apply, spaceLaplacian_apply] using
      hF.laplacian_comp (q := fun y ↦ ρ (t, y)) hρ2
  have hg_lap : Δ (fun y ↦ F (ρ (t, y)) * ρ (t, y)) x =
      (deriv (deriv F) (ρ (t, x)) * ρ (t, x) + 2 * deriv F (ρ (t, x))) * ‖spaceGrad ρ t x‖ ^ 2 +
        (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * spaceLaplacian ρ t x := by
    rw [hFρ2.laplacian_fun_mul hρ2, spaceGrad_comp hFd hρd, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← spaceGrad_apply, hcomp_lap, spaceLaplacian_apply]; ring
  rw [spaceLaplacian_apply]; change Δ (fun y ↦ (F (ρ (t, y)) * ρ (t, y)) * θ (t, y)) x = _
  rw [(hFρ2.mul hρ2).laplacian_fun_mul hθ2, hg_grad, hg_lap, real_inner_smul_left]
  simp only [spaceGrad_apply, spaceLaplacian_apply, real_inner_comm (∇ (fun y ↦ ρ (t, y)) x)]
  ring

/-- Critical-point spatial Laplacian formula for `w = F(ρ) ρ θ`. -/
theorem spaceLaplacian_weight_mul_of_crit {F : ℝ → ℝ} (hρ : IsSmoothPeriodicField n T ρ)
    (hθ : IsSmoothPeriodicField n T θ) (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ (Fin n))
    (hF : ContDiffAt ℝ 2 F (ρ (t, x)))
    (hcrit : spaceGrad (fun p ↦ F (ρ p) * ρ p * θ p) t x = 0)
    (hc : deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x)) ≠ 0) (hθ0 : θ (t, x) ≠ 0) :
    spaceLaplacian (fun p ↦ F (ρ p) * ρ p * θ p) t x =
      (‖spaceGrad θ t x‖ ^ 2 / θ (t, x)) *
          ((F (ρ (t, x)) * ρ (t, x)) ^ 2 *
              (2 * deriv F (ρ (t, x)) + deriv (deriv F) (ρ (t, x)) * ρ (t, x)) /
            (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) ^ 2 -
            2 * (F (ρ (t, x)) * ρ (t, x))) +
        (deriv F (ρ (t, x)) * ρ (t, x) + F (ρ (t, x))) * θ (t, x) * spaceLaplacian ρ t x +
        F (ρ (t, x)) * ρ (t, x) * spaceLaplacian θ t x := by
  have hFd := hF.differentiableAt (by simp)
  have hcr := spaceGrad_rho_eq_of_weight_crit hρ hθ ht x hFd hcrit hc hθ0
  rw [spaceLaplacian_weight_mul hρ hθ ht x hF, hcr, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_div, neg_sq]
  set r := ρ (t, x); set ϑ := θ (t, x); set f := F r
  set f' := deriv F r; set f'' := deriv (deriv F) r; set c := f' * r + f
  have hc' : c ≠ 0 := hc; have hϑ' : ϑ ≠ 0 := hθ0
  field_simp [hc', hϑ']; ring

end SmoothnessAndCalculus

end Papers.arxiv_2011_07192
