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

public import Papers.arxiv_2012_03229.PolarExtraction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Compactness.Compact

/-!
# Periodic Polar Extensions, Mixed Derivatives, and Regular Polar Maps

Provides the $C^1$ differential-calculus infrastructure on periodic tensor-product domains
needed for Theorem `thm:polar_properties` and Corollary `col:polar_properties_pullback` of
`arXiv:2012.03229v1`:

1. **Periodic univariate $C^1$ extension (`periodicExt`)**: glues a $C^1$ periodic spline
   `f : ℝ → ℝ` on `[0, L]` to `[-L, 2 * L]` via `BSpline.contDiffOn_Icc_union_of_derivWithin_eq`,
   yielding `HasDerivAt` and continuous derivatives on the open interval `(-L, 2 * L)`.
2. **Tensor-product extension and mixed partial calculus (`tpCombExt`)**: defines `tpCombExt`,
   `tpCombDerivS`, `tpCombDerivT`, and `tpCombDerivST`, proves joint Fréchet differentiability on
   `(-L_s, 2 * L_s) × [0, T_end]`, proves mixed-partial `HasDerivAt`/`HasDerivWithinAt` identities,
   and derives uniform pole-neighborhood MVT decay bounds when `E(s, 0) = 0` and `∂_t E(s, 0) = 0`.
3. **Regular polar maps (`IsRegularPolarMap`) and `UniqueDiffOn`**: defines `polarMapExt`,
   `polarDet`, `polarJacobianMap`, `polarJacobianInv`, `polarImage`, and `IsRegularPolarMap`,
   proves `UniqueDiffOn ℝ (polarImage segS segT hms)`, and establishes continuous local preimage
   differentiability away from the pole.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1 (`conics_3d.tex:49-136`): `polarMapExt`, `polarMapDerivS`, `polarMapDerivT`,
  `polarMapDerivST`, `IsRegularPolarMap`.
* Section 3.2 (`conics_3d.tex:171-303`, `thm:polar_properties`, `col:polar_properties_pullback`):
  `uniqueDiffOn_polarImage`, `polarCombExt_pole_mvt_bounds`, `hasFDerivWithinAt_polarPreimage`.

## Formalization Notes

None (see `PolarErrata.lean` for the Remark `rmk:polar-local` degenerate-ray counterexample).
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. Periodic Univariate $C^1$ Extension (`periodicExt`) -/

/-- Periodic extension of a function on `[0, L]` by one period to the left and right. -/
noncomputable def periodicExt (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then f (x + L) else if x ≤ L then f x else f (x - L)

theorem periodicExt_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicExt L f x =
      if x < 0 then f (x + L) else if x ≤ L then f x else f (x - L) := by rfl

theorem periodicExt_eq_of_mem_Icc {L : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    periodicExt L f x = f x := by
  rw [periodicExt_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

theorem periodicExt_eq_left_shift {L : ℝ} {f : ℝ → ℝ} (hval : f 0 = f L) {x : ℝ}
    (hx : x ∈ Set.Icc (-L) 0) : periodicExt L f x = f (x + L) := by
  rw [periodicExt_def]
  rcases eq_or_lt_of_le hx.2 with rfl | hneg
  · have hL0 : 0 ≤ L := by linarith [hx.1]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left hL0, zero_add, hval]
  · rw [ite_eq_left hneg]

theorem periodicExt_eq_right_shift {L : ℝ} {f : ℝ → ℝ} (hval : f 0 = f L) {x : ℝ}
    (hx : x ∈ Set.Icc L (2 * L)) (hL : 0 < L) : periodicExt L f x = f (x - L) := by
  rw [periodicExt_def, ite_eq_right (by linarith [hx.1])]
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ite_eq_left le_rfl, sub_self, hval]
  · rw [ite_eq_right (not_le.mpr hgt)]

theorem periodicExt_add_period {L : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (hval : f 0 = f L)
    {x : ℝ} (hx : x ∈ Set.Icc (-L) L) :
    periodicExt L f (x + L) = periodicExt L f x := by
  by_cases hneg : x < 0
  · have h1 : x + L ∈ Set.Icc 0 L := ⟨by linarith [hx.1], by linarith⟩
    rw [periodicExt_eq_of_mem_Icc h1, periodicExt_eq_left_shift hval ⟨hx.1, hneg.le⟩]
  · have hge : 0 ≤ x := not_lt.mp hneg
    have h1 : x + L ∈ Set.Icc L (2 * L) := ⟨by linarith, by linarith [hx.2]⟩
    rw [periodicExt_eq_right_shift hval h1 hL, periodicExt_eq_of_mem_Icc ⟨hge, hx.2⟩,
      add_sub_cancel_right]

/-- Periodic gluing preserves `ContDiffOn ℝ 1` on `[-L, 2 * L]` whenever `f 0 = f L` and
within-interval endpoint derivatives match. -/
theorem contDiffOn_periodicExt {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) (hval : f 0 = f L)
    (hd : derivWithin f (Set.Icc 0 L) 0 = derivWithin f (Set.Icc 0 L) L) :
    ContDiffOn ℝ 1 (periodicExt L f) (Set.Icc (-L) (2 * L)) := by
  have hcontL : ContDiffOn ℝ 1 (periodicExt L f) (Set.Icc (-L) 0) := by
    have hcomp : ContDiffOn ℝ 1 (fun x ↦ f (x + L)) (Set.Icc (-L) 0) :=
      hf.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hcomp.congr fun x hx ↦ periodicExt_eq_left_shift hval hx
  have hcontM : ContDiffOn ℝ 1 (periodicExt L f) (Set.Icc 0 L) :=
    hf.congr fun x hx ↦ periodicExt_eq_of_mem_Icc hx
  have hcontR : ContDiffOn ℝ 1 (periodicExt L f) (Set.Icc L (2 * L)) := by
    have hcomp : ContDiffOn ℝ 1 (fun x ↦ f (x - L)) (Set.Icc L (2 * L)) :=
      hf.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hcomp.congr fun x hx ↦ periodicExt_eq_right_shift hval hx hL
  have hderivL : derivWithin (periodicExt L f) (Set.Icc (-L) 0) 0 =
      derivWithin f (Set.Icc 0 L) L := by
    have hshift : HasDerivWithinAt (fun x ↦ f (x + L)) (derivWithin f (Set.Icc 0 L) L)
        (Set.Icc (-L) 0) 0 := by
      have hdL : HasDerivWithinAt f (derivWithin f (Set.Icc 0 L) L) (Set.Icc 0 L) (0 + L) := by
        rw [zero_add]
        exact (hf.differentiableOn one_ne_zero L ⟨hL.le, le_rfl⟩).hasDerivWithinAt
      have ht : HasDerivWithinAt (fun x : ℝ ↦ x + L) 1 (Set.Icc (-L) 0) 0 :=
        (hasDerivWithinAt_id 0 _).add_const L
      have hcomp : HasDerivWithinAt (f ∘ fun x : ℝ ↦ x + L)
          (derivWithin f (Set.Icc 0 L) L * 1) (Set.Icc (-L) 0) 0 :=
        hdL.comp (h := fun x : ℝ ↦ x + L) 0 ht fun x (hx : x ∈ Set.Icc (-L) 0) ↦
          (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + L ∈ Set.Icc 0 L)
      simpa only [Function.comp_def, mul_one] using hcomp
    have hcon := hshift.congr (fun x hx ↦ periodicExt_eq_left_shift hval hx)
      (periodicExt_eq_left_shift hval ⟨by linarith, le_rfl⟩)
    exact hcon.derivWithin (uniqueDiffOn_Icc (by linarith) 0 ⟨by linarith, le_rfl⟩)
  have hderivM0 : derivWithin (periodicExt L f) (Set.Icc 0 L) 0 =
      derivWithin f (Set.Icc 0 L) 0 := by
    have h1 : HasDerivWithinAt (periodicExt L f) (derivWithin f (Set.Icc 0 L) 0)
        (Set.Icc 0 L) 0 :=
      (hf.differentiableOn one_ne_zero 0 ⟨le_rfl, hL.le⟩).hasDerivWithinAt.congr
        (fun x hx ↦ periodicExt_eq_of_mem_Icc hx)
        (periodicExt_eq_of_mem_Icc ⟨le_rfl, hL.le⟩)
    exact h1.derivWithin (uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩)
  have hLM : ContDiffOn ℝ 1 (periodicExt L f) (Set.Icc (-L) L) :=
    BSpline.contDiffOn_Icc_union_of_derivWithin_eq (by linarith) hL hcontL hcontM
      (by rw [hderivL, hderivM0, hd])
  have hderivML : derivWithin (periodicExt L f) (Set.Icc (-L) L) L =
      derivWithin f (Set.Icc 0 L) L := by
    have hnhd : Set.Icc 0 L ∈ 𝓝[Set.Icc (-L) L] L := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hL)] with y hy1 hy2
      exact ⟨hy2.le, hy1.2⟩
    have hdM : HasDerivWithinAt (periodicExt L f) (derivWithin f (Set.Icc 0 L) L)
        (Set.Icc 0 L) L :=
      (hf.differentiableOn one_ne_zero L ⟨hL.le, le_rfl⟩).hasDerivWithinAt.congr
        (fun x hx ↦ periodicExt_eq_of_mem_Icc hx)
        (periodicExt_eq_of_mem_Icc ⟨hL.le, le_rfl⟩)
    exact (hdM.mono_of_mem_nhdsWithin hnhd).derivWithin
      (uniqueDiffOn_Icc (by linarith) L ⟨by linarith, le_rfl⟩)
  have hderivR : derivWithin (periodicExt L f) (Set.Icc L (2 * L)) L =
      derivWithin f (Set.Icc 0 L) 0 := by
    have hshift : HasDerivWithinAt (fun x ↦ f (x - L)) (derivWithin f (Set.Icc 0 L) 0)
        (Set.Icc L (2 * L)) L := by
      have hd0 : HasDerivWithinAt f (derivWithin f (Set.Icc 0 L) 0) (Set.Icc 0 L) (L - L) := by
        rw [sub_self]
        exact (hf.differentiableOn one_ne_zero 0 ⟨le_rfl, hL.le⟩).hasDerivWithinAt
      have ht : HasDerivWithinAt (fun x : ℝ ↦ x - L) 1 (Set.Icc L (2 * L)) L :=
        (hasDerivWithinAt_id L _).sub_const L
      have hcomp : HasDerivWithinAt (f ∘ fun x : ℝ ↦ x - L)
          (derivWithin f (Set.Icc 0 L) 0 * 1) (Set.Icc L (2 * L)) L :=
        hd0.comp (h := fun x : ℝ ↦ x - L) L ht fun x (hx : x ∈ Set.Icc L (2 * L)) ↦
          (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x - L ∈ Set.Icc 0 L)
      simpa only [Function.comp_def, mul_one] using hcomp
    have hcon := hshift.congr (fun x hx ↦ periodicExt_eq_right_shift hval hx hL)
      (periodicExt_eq_right_shift hval ⟨le_rfl, by linarith⟩ hL)
    exact hcon.derivWithin (uniqueDiffOn_Icc (by linarith) L ⟨le_rfl, by linarith⟩)
  exact BSpline.contDiffOn_Icc_union_of_derivWithin_eq (by linarith) (by linarith) hLM hcontR
    (by rw [hderivML, hderivR, hd])

theorem hasDerivAt_periodicExt {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) (hval : f 0 = f L)
    (hd : derivWithin f (Set.Icc 0 L) 0 = derivWithin f (Set.Icc 0 L) L)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) (2 * L)) :
    HasDerivAt (periodicExt L f) (deriv (periodicExt L f) x) x := by
  have hcd := (contDiffOn_periodicExt hL hf hval hd).mono Set.Ioo_subset_Icc_self
  exact ((hcd.differentiableOn one_ne_zero x hx).differentiableAt
    (isOpen_Ioo.mem_nhds hx)).hasDerivAt

theorem continuousOn_deriv_periodicExt {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) (hval : f 0 = f L)
    (hd : derivWithin f (Set.Icc 0 L) 0 = derivWithin f (Set.Icc 0 L) L) :
    ContinuousOn (deriv (periodicExt L f)) (Set.Ioo (-L) (2 * L)) := by
  have hcd := (contDiffOn_periodicExt hL hf hval hd).mono Set.Ioo_subset_Icc_self
  have hcont := hcd.continuousOn_fderiv_of_isOpen isOpen_Ioo le_rfl
  have heq : Set.EqOn (deriv (periodicExt L f))
      (fun x ↦ fderiv ℝ (periodicExt L f) x 1) (Set.Ioo (-L) (2 * L)) := fun _ _ ↦ rfl
  refine ContinuousOn.congr ?_ heq
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hcont

theorem deriv_periodicExt_eq_derivWithin {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) (hval : f 0 = f L)
    (hd : derivWithin f (Set.Icc 0 L) 0 = derivWithin f (Set.Icc 0 L) L)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    deriv (periodicExt L f) x = derivWithin f (Set.Icc 0 L) x := by
  have hxIoo : x ∈ Set.Ioo (-L) (2 * L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : HasDerivWithinAt (periodicExt L f) (deriv (periodicExt L f) x) (Set.Icc 0 L) x :=
    (hasDerivAt_periodicExt hL hf hval hd hxIoo).hasDerivWithinAt
  have h2 := h1.congr (fun y hy ↦ (periodicExt_eq_of_mem_Icc hy).symm)
    (periodicExt_eq_of_mem_Icc hx).symm
  exact (h2.derivWithin (uniqueDiffOn_Icc hL x hx)).symm

theorem deriv_periodicExt_add_period {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L)) (hval : f 0 = f L)
    (hd : derivWithin f (Set.Icc 0 L) 0 = derivWithin f (Set.Icc 0 L) L)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) L) :
    deriv (periodicExt L f) (x + L) = deriv (periodicExt L f) x := by
  have hx2 : x + L ∈ Set.Ioo (-L) (2 * L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd1 := hasDerivAt_periodicExt hL hf hval hd hx2
  have hcomp : HasDerivAt (fun y ↦ periodicExt L f (y + L))
      (deriv (periodicExt L f) (x + L) * 1) x :=
    hd1.comp (h := fun y ↦ y + L) x ((hasDerivAt_id x).add_const L)
  rw [mul_one] at hcomp
  have hIoo : Set.Ioo (-L) L ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have heq : (fun y ↦ periodicExt L f (y + L)) =ᶠ[𝓝 x] periodicExt L f := by
    filter_upwards [hIoo] with y hy
    exact periodicExt_add_period hL hval ⟨hy.1.le, hy.2.le⟩
  exact (hcomp.congr_of_eventuallyEq heq.symm).deriv.symm

/-! ### 2. Extended Periodic Spline Bases and Tensor-Product Partial Calculus -/

/-- Periodic $C^1$ extension of `mdbPeriodicBasis segS 0 hms i` to `[-L_s, 2 * L_s]`. -/
noncomputable def mdbPeriodicBasisExt {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (i : Fin (etaTotal segS)) (s : ℝ) : ℝ :=
  periodicExt (composedEnd segS 0) (mdbPeriodicBasis segS 0 hms i) s

/-- Spatial `s`-derivative of `mdbPeriodicBasisExt segS hms i`. -/
noncomputable def mdbPeriodicBasisDerivS {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (i : Fin (etaTotal segS)) (s : ℝ) : ℝ :=
  deriv (mdbPeriodicBasisExt segS hms i) s

/-- Spatial `t`-derivative of `mdbSplineBasis segT 0 j` within `[0, T_end]`. -/
noncomputable def mdbSplineBasisDerivT {mt : ℕ} (segT : Fin mt → NurbsSegment)
    (j : Fin (mdbDim segT)) (t : ℝ) : ℝ :=
  derivWithin (mdbSplineBasis segT 0 j) (composedDomain segT 0) t

theorem mdbPeriodicBasisExt_eq_of_mem {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (i : Fin (etaTotal segS)) {s : ℝ} (hs : s ∈ composedDomain segS 0) :
    mdbPeriodicBasisExt segS hms i s = mdbPeriodicBasis segS 0 hms i s :=
  periodicExt_eq_of_mem_Icc (by simpa [composedDomain_def] using hs)

theorem mdbPeriodicBasisExt_add_period {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (i : Fin (etaTotal segS))
    {s : ℝ} (hs : s ∈ Set.Icc (-(composedEnd segS 0)) (composedEnd segS 0)) :
    mdbPeriodicBasisExt segS hms i (s + composedEnd segS 0) = mdbPeriodicBasisExt segS hms i s := by
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  exact periodicExt_add_period (origin_lt_composedEnd segS 0 hms hsegS) hmem.2.1 hs

theorem hasDerivAt_mdbPeriodicBasisExt {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (i : Fin (etaTotal segS))
    {s : ℝ} (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) :
    HasDerivAt (mdbPeriodicBasisExt segS hms i) (mdbPeriodicBasisDerivS segS hms i s) s := by
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  have hcd := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 i
  rw [composedDomain_def] at hcd hmem
  exact hasDerivAt_periodicExt (origin_lt_composedEnd segS 0 hms hsegS) hcd hmem.2.1 hmem.2.2 hs

theorem continuousOn_mdbPeriodicBasisDerivS {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (i : Fin (etaTotal segS)) :
    ContinuousOn (mdbPeriodicBasisDerivS segS hms i)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) := by
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  have hcd := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 i
  rw [composedDomain_def] at hcd hmem
  exact continuousOn_deriv_periodicExt (origin_lt_composedEnd segS 0 hms hsegS) hcd hmem.2.1
    hmem.2.2

theorem mdbPeriodicBasisDerivS_add_period {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (i : Fin (etaTotal segS))
    {s : ℝ} (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (composedEnd segS 0)) :
    mdbPeriodicBasisDerivS segS hms i (s + composedEnd segS 0) =
      mdbPeriodicBasisDerivS segS hms i s := by
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  have hcd := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 i
  rw [composedDomain_def] at hcd hmem
  exact deriv_periodicExt_add_period (origin_lt_composedEnd segS 0 hms hsegS) hcd hmem.2.1
    hmem.2.2 hs

theorem mdbPeriodicBasisDerivS_eq_derivWithin {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (i : Fin (etaTotal segS))
    {s : ℝ} (hs : s ∈ composedDomain segS 0) :
    mdbPeriodicBasisDerivS segS hms i s =
      derivWithin (mdbPeriodicBasis segS 0 hms i) (composedDomain segS 0) s := by
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  have hcd := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 i
  rw [mdbPeriodicBasisDerivS]
  rw [composedDomain_def] at hcd hmem hs ⊢
  exact deriv_periodicExt_eq_derivWithin (origin_lt_composedEnd segS 0 hms hsegS) hcd hmem.2.1
    hmem.2.2 hs

theorem hasDerivWithinAt_mdbSplineBasis {mt : ℕ} (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (j : Fin (mdbDim segT))
    {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    HasDerivWithinAt (mdbSplineBasis segT 0 j) (mdbSplineBasisDerivT segT j t)
      (composedDomain segT 0) t :=
  ((thm_univariate_dta_compatibility segT 0 hmt hsegT).2.1 j
    |>.differentiableOn one_ne_zero t ht).hasDerivWithinAt

theorem continuousOn_mdbSplineBasisDerivT {mt : ℕ} (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (j : Fin (mdbDim segT)) :
    ContinuousOn (mdbSplineBasisDerivT segT j) (composedDomain segT 0) := by
  have hcd := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.1 j
  have hu : UniqueDiffOn ℝ (composedDomain segT 0) := by
    rw [composedDomain_def]; exact uniqueDiffOn_Icc (origin_lt_composedEnd segT 0 hmt hsegT)
  exact ((contDiffOn_one_iff_derivWithin hu).mp hcd).2

theorem sum_mdbPeriodicBasisExt_eq_one {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    {s : ℝ} (hs : s ∈ Set.Icc (-(composedEnd segS 0)) (2 * composedEnd segS 0)) :
    ∑ i : Fin (etaTotal segS), mdbPeriodicBasisExt segS hms i s = 1 := by
  have hL := origin_lt_composedEnd segS 0 hms hsegS
  have hpou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  by_cases hneg : s < 0
  · have hs' : s + composedEnd segS 0 ∈ composedDomain segS 0 := by
      rw [mem_composedDomain_iff]; exact ⟨by linarith [hs.1], by linarith⟩
    have heq : ∀ i, mdbPeriodicBasisExt segS hms i s =
        mdbPeriodicBasis segS 0 hms i (s + composedEnd segS 0) := fun i ↦ by
      rw [← mdbPeriodicBasisExt_add_period segS hms hsegS i ⟨hs.1, by linarith [hneg, hL]⟩,
        mdbPeriodicBasisExt_eq_of_mem segS hms i hs']
    simp_rw [heq]; exact hpou _ hs'
  · by_cases hle : s ≤ composedEnd segS 0
    · have hs' : s ∈ composedDomain segS 0 := by
        rw [mem_composedDomain_iff]; exact ⟨not_lt.mp hneg, hle⟩
      simp_rw [mdbPeriodicBasisExt_eq_of_mem segS hms _ hs']; exact hpou _ hs'
    · have hgt : composedEnd segS 0 < s := not_le.mp hle
      have hs' : s - composedEnd segS 0 ∈ composedDomain segS 0 := by
        rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs.2]⟩
      have heq : ∀ i, mdbPeriodicBasisExt segS hms i s =
          mdbPeriodicBasis segS 0 hms i (s - composedEnd segS 0) := fun i ↦ by
        have hs'' : s - composedEnd segS 0 ∈
            Set.Icc (-(composedEnd segS 0)) (composedEnd segS 0) :=
          ⟨by linarith, by linarith [hs.2]⟩
        conv_lhs =>
          rw [← sub_add_cancel s (composedEnd segS 0),
            mdbPeriodicBasisExt_add_period segS hms hsegS i hs'',
            mdbPeriodicBasisExt_eq_of_mem segS hms i hs']
      simp_rw [heq]; exact hpou _ hs'

/-- Extended tensor-product linear combination on `(-L_s, 2 * L_s) × [0, T_end]`. -/
noncomputable def tpCombExt {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) : V :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) • c p

theorem tpCombExt_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) :
    tpCombExt segS segT hms c st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) • c p := by
  rfl

/-- Spatial `s`-partial derivative of `tpCombExt`. -/
noncomputable def tpCombDerivS {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) : V :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    (mdbPeriodicBasisDerivS segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) • c p

theorem tpCombDerivS_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) :
    tpCombDerivS segS segT hms c st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisDerivS segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) • c p := by
  rfl

/-- Spatial `t`-partial derivative of `tpCombExt`. -/
noncomputable def tpCombDerivT {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) : V :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasisDerivT segT p.2 st.2) • c p

theorem tpCombDerivT_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) :
    tpCombDerivT segS segT hms c st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasisDerivT segT p.2 st.2) • c p := by
  rfl

/-- Mixed partial derivative `∂_s ∂_t` of `tpCombExt`. -/
noncomputable def tpCombDerivST {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) : V :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    (mdbPeriodicBasisDerivS segS hms p.1 st.1 * mdbSplineBasisDerivT segT p.2 st.2) • c p

theorem tpCombDerivST_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (st : ℝ × ℝ) :
    tpCombDerivST segS segT hms c st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisDerivS segS hms p.1 st.1 * mdbSplineBasisDerivT segT p.2 st.2) • c p := by
  rfl

theorem tpCombExt_eq_on_tpDomain {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {st : ℝ × ℝ}
    (hst : st ∈ tpDomain segS segT) :
    tpCombExt segS segT hms c st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st • c p := by
  rw [mem_tpDomain_iff] at hst
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tpBasis_apply, mdbPeriodicBasisExt_eq_of_mem segS hms p.1 hst.1]

/-- First-order linear approximation `(ds, dt) ↦ ds • u + dt • v` on `ℝ × ℝ`. -/
noncomputable def polarJacobianMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) : ℝ × ℝ →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

@[simp]
theorem polarJacobianMap_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) (dsdt : ℝ × ℝ) :
    polarJacobianMap u v dsdt = dsdt.1 • u + dsdt.2 • v := by rfl

/-- Joint Fréchet differentiability of `tpCombExt` on `(-L_s, 2 * L_s) × [0, T_end]`. -/
theorem tpCombExt_hasFDerivWithinAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {st : ℝ × ℝ}
    (hs : st.1 ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0))
    (ht : st.2 ∈ composedDomain segT 0) :
    HasFDerivWithinAt (tpCombExt segS segT hms c)
      (polarJacobianMap (tpCombDerivS segS segT hms c st) (tpCombDerivT segS segT hms c st))
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) st := by
  let D : Set (ℝ × ℝ) :=
    Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0
  have hterm : ∀ p : Fin (etaTotal segS) × Fin (mdbDim segT),
      HasFDerivWithinAt
        (fun q : ℝ × ℝ ↦ (mdbPeriodicBasisExt segS hms p.1 q.1 *
          mdbSplineBasis segT 0 p.2 q.2) • c p)
        (polarJacobianMap
          ((mdbPeriodicBasisDerivS segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) • c p)
          ((mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasisDerivT segT p.2 st.2) • c p))
        D st := by
    intro p
    have hd1 : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ mdbPeriodicBasisExt segS hms p.1 q.1)
        (mdbPeriodicBasisDerivS segS hms p.1 st.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) D st := by
      have hds := hasDerivAt_mdbPeriodicBasisExt segS hms hsegS p.1 hs
      exact
        hds.comp_hasFDerivWithinAt st (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := D) (p := st))
    have hd2 : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ mdbSplineBasis segT 0 p.2 q.2)
        (mdbSplineBasisDerivT segT p.2 st.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) D st := by
      have hdt := hasDerivWithinAt_mdbSplineBasis segT hmt hsegT p.2 ht
      exact
        hdt.comp_hasFDerivWithinAt st (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := D) (p := st))
          fun q (hq : q ∈ D) ↦ hq.2
    have hmul := (hd1.mul hd2).smul_const (c p)
    convert hmul using 1
    apply ContinuousLinearMap.ext
    rintro ⟨ds, dt⟩
    simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', polarJacobianMap_apply]
    module
  have hsum := HasFDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) ↦ hterm p
  convert hsum using 1
  · ext q
    simp [Finset.sum_apply, tpCombExt]
  · apply ContinuousLinearMap.ext
    rintro ⟨ds, dt⟩
    simp only [sum_apply, polarJacobianMap_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, tpCombDerivS, tpCombDerivT]

theorem tpCombDerivS_hasDerivWithinAt_T {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (s : ℝ) {t : ℝ}
    (ht : t ∈ composedDomain segT 0) :
    HasDerivWithinAt (fun t' ↦ tpCombDerivS segS segT hms c (s, t'))
      (tpCombDerivST segS segT hms c (s, t)) (composedDomain segT 0) t := by
  have hsum := HasDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivWithinAt_mdbSplineBasis segT hmt hsegT p.2 ht).const_mul
      (mdbPeriodicBasisDerivS segS hms p.1 s)).smul_const (c p)
  convert hsum using 1
  · ext t'
    simp [Finset.sum_apply, tpCombDerivS]
  · rfl

theorem tpCombDerivT_hasDerivAt_S {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {s : ℝ}
    (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) (t : ℝ) :
    HasDerivAt (fun s' ↦ tpCombDerivT segS segT hms c (s', t))
      (tpCombDerivST segS segT hms c (s, t)) s := by
  have hsum := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivAt_mdbPeriodicBasisExt segS hms hsegS p.1 hs).mul_const
      (mdbSplineBasisDerivT segT p.2 t)).smul_const (c p)
  convert hsum using 1
  · ext s'
    simp [Finset.sum_apply, tpCombDerivT]
  · rfl

theorem tpCombExt_hasDerivWithinAt_T {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (hms : 0 < ms)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) (s : ℝ) {t : ℝ}
    (ht : t ∈ composedDomain segT 0) :
    HasDerivWithinAt (fun t' ↦ tpCombExt segS segT hms c (s, t'))
      (tpCombDerivT segS segT hms c (s, t)) (composedDomain segT 0) t := by
  have hsum := HasDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivWithinAt_mdbSplineBasis segT hmt hsegT p.2 ht).const_mul
      (mdbPeriodicBasisExt segS hms p.1 s)).smul_const (c p)
  convert hsum using 1
  · ext t'
    simp [Finset.sum_apply, tpCombExt]
  · rfl

theorem tpCombExt_hasDerivAt_S {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {s : ℝ}
    (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) (t : ℝ) :
    HasDerivAt (fun s' ↦ tpCombExt segS segT hms c (s', t))
      (tpCombDerivS segS segT hms c (s, t)) s := by
  have hsum := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivAt_mdbPeriodicBasisExt segS hms hsegS p.1 hs).mul_const
      (mdbSplineBasis segT 0 p.2 t)).smul_const (c p)
  convert hsum using 1
  · ext s'
    simp [Finset.sum_apply, tpCombExt]
  · rfl

private lemma continuousOn_finset_sum' {ι X V : Type*} [TopologicalSpace X]
    [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V] (s : Finset ι)
    (f : ι → X → V) (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuousOn_tpCombDerivS {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    ContinuousOn (tpCombDerivS segS segT hms c)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) := by
  refine continuousOn_finset_sum' Finset.univ _ _ fun p _ ↦ ?_
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbPeriodicBasisDerivS segS hms p.1 q.1)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    (continuousOn_mdbPeriodicBasisDerivS segS hms hsegS p.1).comp continuous_fst.continuousOn
      fun _ h ↦ h.1
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbSplineBasis segT 0 p.2 q.2)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    ((thm_univariate_dta_compatibility segT 0 hmt hsegT).2.1 p.2).continuousOn.comp
      continuous_snd.continuousOn fun _ h ↦ h.2
  exact (h1.mul h2).smul continuousOn_const

theorem continuousOn_tpCombDerivT {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    ContinuousOn (tpCombDerivT segS segT hms c)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) := by
  refine continuousOn_finset_sum' Finset.univ _ _ fun p _ ↦ ?_
  have hcS : ContinuousOn (mdbPeriodicBasisExt segS hms p.1)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) := by
    have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 p.1
    rw [mem_mdbPeriodicSplineSpace_iff] at hmem
    have hcd := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 p.1
    rw [composedDomain_def] at hcd hmem
    exact ((contDiffOn_periodicExt (origin_lt_composedEnd segS 0 hms hsegS) hcd hmem.2.1
      hmem.2.2).mono Set.Ioo_subset_Icc_self).continuousOn
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbPeriodicBasisExt segS hms p.1 q.1)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    hcS.comp continuous_fst.continuousOn fun _ h ↦ h.1
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbSplineBasisDerivT segT p.2 q.2)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    (continuousOn_mdbSplineBasisDerivT segT hmt hsegT p.2).comp continuous_snd.continuousOn
      fun _ h ↦ h.2
  exact (h1.mul h2).smul continuousOn_const

theorem continuousOn_tpCombDerivST {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    ContinuousOn (tpCombDerivST segS segT hms c)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) := by
  refine continuousOn_finset_sum' Finset.univ _ _ fun p _ ↦ ?_
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbPeriodicBasisDerivS segS hms p.1 q.1)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    (continuousOn_mdbPeriodicBasisDerivS segS hms hsegS p.1).comp continuous_fst.continuousOn
      fun _ h ↦ h.1
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ mdbSplineBasisDerivT segT p.2 q.2)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
    (continuousOn_mdbSplineBasisDerivT segT hmt hsegT p.2).comp continuous_snd.continuousOn
      fun _ h ↦ h.2
  exact (h1.mul h2).smul continuousOn_const

theorem tpCombExt_add_period {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    {s : ℝ} (hs : s ∈ Set.Icc (-(composedEnd segS 0)) (composedEnd segS 0)) (t : ℝ) :
    tpCombExt segS segT hms c (s + composedEnd segS 0, t) = tpCombExt segS segT hms c (s, t) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mdbPeriodicBasisExt_add_period segS hms hsegS p.1 hs]

theorem tpCombDerivS_add_period {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    {s : ℝ} (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (composedEnd segS 0)) (t : ℝ) :
    tpCombDerivS segS segT hms c (s + composedEnd segS 0, t) =
      tpCombDerivS segS segT hms c (s, t) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mdbPeriodicBasisDerivS_add_period segS hms hsegS p.1 hs]

theorem tpCombDerivT_add_period {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    {s : ℝ} (hs : s ∈ Set.Icc (-(composedEnd segS 0)) (composedEnd segS 0)) (t : ℝ) :
    tpCombDerivT segS segT hms c (s + composedEnd segS 0, t) =
      tpCombDerivT segS segT hms c (s, t) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mdbPeriodicBasisExt_add_period segS hms hsegS p.1 hs]

/-- Uniform pole-neighborhood MVT decay for any tensor-product scalar error `E = tpCombExt c`
vanishing to first order (`E(s, 0) = 0` and `∂_t E(s, 0) = 0`) along `t = 0`. -/
theorem tpCombExt_pole_mvt_bounds {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hval0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms c (s, 0) = 0)
    (ht0 : ∀ s ∈ composedDomain segS 0, tpCombDerivT segS segT hms c (s, 0) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, t ≤ δ →
      ‖tpCombExt segS segT hms c (s, t)‖ ≤ ε * t ∧
        ‖tpCombDerivS segS segT hms c (s, t)‖ ≤ ε * t ∧
        ‖tpCombDerivT segS segT hms c (s, t)‖ ≤ ε := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  have hs_sub : composedDomain segS 0 ⊆ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) :=
    fun s hs ↦ by rw [mem_composedDomain_iff] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs0_eq : ∀ s ∈ composedDomain segS 0, tpCombDerivS segS segT hms c (s, 0) = 0 := by
    intro s hs
    have hd := tpCombExt_hasDerivAt_S segS segT hms hsegS c (hs_sub hs) 0
    have hconst : (fun s' ↦ tpCombExt segS segT hms c (s', 0)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hs_sub hs)] with s' hs'
      by_cases hneg : s' < 0
      · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
        rw [← tpCombExt_add_period segS segT hms hsegS c
          ⟨hs'.1.le, by linarith [hneg, hLs]⟩ 0]
        exact hval0 _ hs1
      · by_cases hle : s' ≤ composedEnd segS 0
        · exact hval0 s' ((mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩)
        · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
          rw [← sub_add_cancel s' (composedEnd segS 0),
            tpCombExt_add_period segS segT hms hsegS c
              ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ 0]
          exact hval0 _ hs1
    exact by simpa using (hd.congr_of_eventuallyEq hconst.symm).deriv.symm
  have hst0_eq : ∀ s ∈ composedDomain segS 0, tpCombDerivST segS segT hms c (s, 0) = 0 := by
    intro s hs
    have hd := tpCombDerivT_hasDerivAt_S segS segT hms hsegS c (hs_sub hs) 0
    have hconst : (fun s' ↦ tpCombDerivT segS segT hms c (s', 0)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hs_sub hs)] with s' hs'
      by_cases hneg : s' < 0
      · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
        rw [← tpCombDerivT_add_period segS segT hms hsegS c
          ⟨hs'.1.le, by linarith [hneg, hLs]⟩ 0]
        exact ht0 _ hs1
      · by_cases hle : s' ≤ composedEnd segS 0
        · exact ht0 s' ((mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩)
        · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
          rw [← sub_add_cancel s' (composedEnd segS 0),
            tpCombDerivT_add_period segS segT hms hsegS c
              ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ 0]
          exact ht0 _ hs1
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
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLt.le⟩
  have hle_T : ∀ τ ∈ composedDomain segT 0, τ ≤ t →
      ‖tpCombDerivT segS segT hms c (s, τ)‖ ≤ ε := by
    intro τ hτ hτt
    have hdist : dist (s, τ) (s, 0) < δ₁ := by
      have h1 : τ < δ₁ := by linarith [min_le_left δ₁ δ₂]
      simp [Prod.dist_eq, abs_of_nonneg ((mem_composedDomain_iff _ _ _).mp hτ).1, hδ₁, h1]
    have h := hTbound (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
      (s, 0) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩) hdist
    rw [ht0 s hs, dist_zero_right] at h
    exact h.le
  have hle_ST : ∀ τ ∈ composedDomain segT 0, τ ≤ t →
      ‖tpCombDerivST segS segT hms c (s, τ)‖ ≤ ε := by
    intro τ hτ hτt
    have hdist : dist (s, τ) (s, 0) < δ₂ := by
      have h1 : τ < δ₂ := by linarith [min_le_right δ₁ δ₂]
      simp [Prod.dist_eq, abs_of_nonneg ((mem_composedDomain_iff _ _ _).mp hτ).1, hδ₂, h1]
    have h := hSTbound (s, τ) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, hτ⟩)
      (s, 0) ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩) hdist
    rw [hst0_eq s hs, dist_zero_right] at h
    exact h.le
  have ht_nonneg : 0 ≤ t := ((mem_composedDomain_iff _ _ _).mp ht).1
  have hIcc_sub : Set.Icc 0 t ⊆ composedDomain segT 0 := fun τ hτ ↦
    (mem_composedDomain_iff _ _ _).mpr
      ⟨hτ.1, hτ.2.trans ((mem_composedDomain_iff _ _ _).mp ht).2⟩
  have hE : ‖tpCombExt segS segT hms c (s, t)‖ ≤ ε * t := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
      (f := fun τ ↦ tpCombExt segS segT hms c (s, τ))
      (f' := fun τ ↦ tpCombDerivT segS segT hms c (s, τ))
      (fun τ hτ ↦ (tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms c s
        (hIcc_sub hτ)).mono hIcc_sub)
      (fun τ hτ ↦ hle_T τ (hIcc_sub ⟨hτ.1, hτ.2.le⟩) hτ.2.le) t ⟨ht_nonneg, le_rfl⟩
    simpa [hval0 s hs] using hmvt
  have hEs : ‖tpCombDerivS segS segT hms c (s, t)‖ ≤ ε * t := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
      (f := fun τ ↦ tpCombDerivS segS segT hms c (s, τ))
      (f' := fun τ ↦ tpCombDerivST segS segT hms c (s, τ))
      (fun τ hτ ↦ (tpCombDerivS_hasDerivWithinAt_T segS segT hmt hsegT hms c s
        (hIcc_sub hτ)).mono hIcc_sub)
      (fun τ hτ ↦ hle_ST τ (hIcc_sub ⟨hτ.1, hτ.2.le⟩) hτ.2.le) t ⟨ht_nonneg, le_rfl⟩
    simpa [hs0_eq s hs] using hmvt
  exact ⟨hE, hEs, hle_T t ht le_rfl⟩

/-! ### 3. Polar Map Extension, Determinant, `IsRegularPolarMap`, and `UniqueDiffOn` -/

/-- Periodic $s$-extension of `polarMap`. -/
noncomputable def polarMapExt {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombExt segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem polarMapExt_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapExt segS segT hms st =
      tpCombExt segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by
  rfl

/-- Spatial `s`-derivative `∂_s F_ext(s, t)`. -/
noncomputable def polarMapDerivS {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivS segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem polarMapDerivS_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivS segS segT hms st =
      tpCombDerivS segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

/-- Spatial `t`-derivative `∂_t F_ext(s, t)`. -/
noncomputable def polarMapDerivT {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivT segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem polarMapDerivT_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivT segS segT hms st =
      tpCombDerivT segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

/-- Mixed partial derivative `∂_s ∂_t F_ext(s, t)`. -/
noncomputable def polarMapDerivST {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  tpCombDerivST segS segT hms (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st

theorem polarMapDerivST_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivST segS segT hms st =
      tpCombDerivST segS segT hms
        (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) st := by rfl

theorem polarMapExt_eq_polarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) {st : ℝ × ℝ}
    (hst : st ∈ tpDomain segS segT) :
    polarMapExt segS segT hms st = polarMap segS segT hms st := by
  rw [polarMapExt, polarMap_def]
  exact tpCombExt_eq_on_tpDomain segS segT hms _ hst

theorem polarMapDerivT_bottom_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {s : ℝ} (hs : s ∈ composedDomain segS 0) :
    polarMapDerivT segS segT hms (s, 0) =
      derivWithin (fun t ↦ polarMap segS segT hms (s, t)) (composedDomain segT 0) 0 := by
  have h0 : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have hd := tpCombExt_hasDerivWithinAt_T segS segT hmt hsegT hms
    (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) s h0
  have heq : (fun t' ↦ tpCombExt segS segT hms
      (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) (s, t'))
      =ᶠ[𝓝[composedDomain segT 0] 0] fun t' ↦ polarMap segS segT hms (s, t') :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t' ht' ↦
      polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht'⟩)
  have hd' := hd.congr_of_eventuallyEq heq.symm
    (polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, h0⟩)).symm
  exact (hd'.derivWithin (uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT)).symm

/-- 2D determinant `u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def polarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem polarDet_def (u v : EuclideanSpace ℝ (Fin 2)) :
    polarDet u v = u 0 * v 1 - u 1 * v 0 := by rfl

theorem polarDet_self (u : EuclideanSpace ℝ (Fin 2)) : polarDet u u = 0 := by
  rw [polarDet_def]; ring

theorem polarDet_linearIndependent {u v : EuclideanSpace ℝ (Fin 2)} (h : polarDet u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  refine ⟨fun hv0 ↦ h (by have hv : v = 0 := hv0; simp [polarDet_def, hv]), fun a ha ↦ ?_⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ha
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at h0 h1
  apply h
  rw [polarDet_def, ← h0, ← h1]
  ring

theorem polarDet_denseRange_polarJacobianMap {u v : EuclideanSpace ℝ (Fin 2)}
    (h : polarDet u v ≠ 0) :
    DenseRange (polarJacobianMap u v) := by
  have hD : polarDet u v ≠ 0 := h
  have hsurj : Function.Surjective (polarJacobianMap u v) := by
    intro w
    let D := polarDet u v
    refine ⟨((v 1 * w 0 - v 0 * w 1) / D, (-u 1 * w 0 + u 0 * w 1) / D), ?_⟩
    ext r
    fin_cases r
    · change ((v 1 * w 0 - v 0 * w 1) / D) * u 0 + ((-u 1 * w 0 + u 0 * w 1) / D) * v 0 = w 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
      dsimp only [D]; rw [polarDet_def]; ring
    · change ((v 1 * w 0 - v 0 * w 1) / D) * u 1 + ((-u 1 * w 0 + u 0 * w 1) / D) * v 1 = w 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
      dsimp only [D]; rw [polarDet_def]; ring
  exact hsurj.denseRange

/-- Explicit Cramer inverse of `polarJacobianMap u v` when `polarDet u v ≠ 0`. -/
noncomputable def polarJacobianInv (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  let D := polarDet u v
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  (((v 1 / D) • p0) - ((v 0 / D) • p1)).prod (((-(u 1 / D)) • p0) + ((u 0 / D) • p1))

theorem polarJacobianInv_apply (u v w : EuclideanSpace ℝ (Fin 2)) :
    polarJacobianInv u v w =
      ((v 1 * w 0 - v 0 * w 1) / polarDet u v,
       (-u 1 * w 0 + u 0 * w 1) / polarDet u v) := by
  ext
  · simp [polarJacobianInv]; ring
  · simp [polarJacobianInv]; ring

theorem polarJacobianInv_comp_map {u v : EuclideanSpace ℝ (Fin 2)} (h : polarDet u v ≠ 0) :
    (polarJacobianInv u v).comp (polarJacobianMap u v) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨ds, dt⟩
  apply Prod.ext
  · simp only [ContinuousLinearMap.comp_apply, polarJacobianInv_apply, polarJacobianMap_apply,
      ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff h, polarDet_def]; ring
  · simp only [ContinuousLinearMap.comp_apply, polarJacobianInv_apply, polarJacobianMap_apply,
      ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_iff h, polarDet_def]; ring

theorem polarJacobianMap_comp_inv {u v : EuclideanSpace ℝ (Fin 2)} (h : polarDet u v ≠ 0) :
    (polarJacobianMap u v).comp (polarJacobianInv u v) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext w r
  fin_cases r <;> dsimp
  · simp only [polarJacobianMap_apply, polarJacobianInv_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h, polarDet_def]; ring
  · simp only [polarJacobianMap_apply, polarJacobianInv_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h, polarDet_def]; ring

theorem continuousOn_polarJacobianMap
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set X} {g1 g2 : X → V} (hg1 : ContinuousOn g1 S) (hg2 : ContinuousOn g2 S) :
    ContinuousOn (fun x ↦ polarJacobianMap (g1 x) (g2 x)) S := by
  have hsm1 : Continuous (fun u : V ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) :=
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous
  have hsm2 : Continuous (fun v : V ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) :=
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous
  exact (hsm1.comp_continuousOn hg1).add (hsm2.comp_continuousOn hg2)

theorem continuousOn_polarJacobianInv_comp
    {X : Type*} [TopologicalSpace X] {S : Set X} {g1 g2 : X → EuclideanSpace ℝ (Fin 2)}
    (hg1 : ContinuousOn g1 S) (hg2 : ContinuousOn g2 S)
    (hdet : ∀ x ∈ S, polarDet (g1 x) (g2 x) ≠ 0) :
    ContinuousOn (fun x ↦ polarJacobianInv (g1 x) (g2 x)) S := by
  intro x hx
  have h0 : ContinuousWithinAt (fun y ↦ g1 y 0) S x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      (hg1 x hx)
  have h1 : ContinuousWithinAt (fun y ↦ g1 y 1) S x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      (hg1 x hx)
  have k0 : ContinuousWithinAt (fun y ↦ g2 y 0) S x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      (hg2 x hx)
  have k1 : ContinuousWithinAt (fun y ↦ g2 y 1) S x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      (hg2 x hx)
  have hD : ContinuousWithinAt (fun y ↦ polarDet (g1 y) (g2 y)) S x :=
    (h0.mul k1).sub (h1.mul k0)
  have hd_ne : polarDet (g1 x) (g2 x) ≠ 0 := hdet x hx
  have c1 : ContinuousWithinAt (fun y ↦ g2 y 1 / polarDet (g1 y) (g2 y)) S x := k1.div hD hd_ne
  have c2 : ContinuousWithinAt (fun y ↦ g2 y 0 / polarDet (g1 y) (g2 y)) S x := k0.div hD hd_ne
  have c3 : ContinuousWithinAt (fun y ↦ -(g1 y 1 / polarDet (g1 y) (g2 y))) S x :=
    (h1.div hD hd_ne).neg
  have c4 : ContinuousWithinAt (fun y ↦ g1 y 0 / polarDet (g1 y) (g2 y)) S x := h0.div hD hd_ne
  have hprod : ContinuousWithinAt
      (fun y ↦ ((((g2 y 1 / polarDet (g1 y) (g2 y)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        ((g2 y 0 / polarDet (g1 y) (g2 y)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))),
        (((-(g1 y 1 / polarDet (g1 y) (g2 y))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((g1 y 0 / polarDet (g1 y) (g2 y)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))) S x :=
    ((c1.smul continuousWithinAt_const).sub (c2.smul continuousWithinAt_const)).prodMk
      ((c3.smul continuousWithinAt_const).add (c4.smul continuousWithinAt_const))
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := EuclideanSpace ℝ (Fin 2))
    (F := ℝ) (G := ℝ)).continuous.continuousAt.comp_continuousWithinAt hprod

/-- Polar parametric image `Ω̂ = F(Ω)` (`conics_3d.tex:49`). -/
noncomputable def polarImage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) : Set (EuclideanSpace ℝ (Fin 2)) :=
  polarMap segS segT hms '' tpDomain segS segT

theorem polarImage_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) :
    polarImage segS segT hms = polarMap segS segT hms '' tpDomain segS segT := by rfl

theorem zero_mem_polarImage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ polarImage segS segT hms := by
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  exact ⟨(0, 0), (mem_tpDomain_iff _ _ _).mpr ⟨h0S, h0T⟩, polarMap_bottom segS segT hms hmt hsegT 0⟩

/-- Geometric regularity of a polar map `F` (`sec:pole-single`, `rmk:polar-local`,
`thm:polar_properties`): periodic quotient injectivity, linear radial lower bound at the pole,
non-vanishing Jacobian for `t > 0`, and non-vanishing limiting polar Jacobian at `t = 0`. -/
structure IsRegularPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) : Prop where
  seam_injective : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
    polarMap segS segT hms st₁ = polarMap segS segT hms st₂ →
      (st₁.2 = 0 ∧ st₂.2 = 0) ∨
        (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
          (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
          (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0)))
  radial_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ st ∈ tpDomain segS segT, c * st.2 ≤ ‖polarMap segS segT hms st‖
  det_jacobian_ne_zero : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, 0 < t →
    polarDet (polarMapDerivS segS segT hms (s, t)) (polarMapDerivT segS segT hms (s, t)) ≠ 0
  det_pole_ne_zero : ∀ s ∈ composedDomain segS 0,
    polarDet (polarMapDerivST segS segT hms (s, 0)) (polarMapDerivT segS segT hms (s, 0)) ≠ 0

theorem IsRegularPolarMap.eq_zero_iff_snd_eq_zero {ms mt : ℕ} {segS : Fin ms → NurbsSegment}
    {segT : Fin mt → NurbsSegment} {hms : 0 < ms} (hreg : IsRegularPolarMap segS segT hms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1)
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    polarMap segS segT hms st = 0 ↔ st.2 = 0 := by
  constructor
  · intro h0
    obtain ⟨c, hc, hlb⟩ := hreg.radial_lower_bound
    have hle := hlb st hst
    rw [h0, norm_zero] at hle
    have hnonneg : 0 ≤ st.2 :=
      ((mem_composedDomain_iff _ _ _).mp ((mem_tpDomain_iff _ _ _).mp hst).2).1
    nlinarith
  · intro h2
    rcases st with ⟨s, t⟩
    dsimp at h2; subst h2
    exact polarMap_bottom segS segT hms hmt hsegT s

theorem IsRegularPolarMap.exists_noncollinear_pole_rays {ms mt : ℕ}
    {segS : Fin ms → NurbsSegment} {segT : Fin mt → NurbsSegment} {hms : 0 < ms}
    (hreg : IsRegularPolarMap segS segT hms) (hsegS : ∀ i, (segS i).IsC1) :
    ∃ s₁ ∈ composedDomain segS 0, ∃ s₂ ∈ composedDomain segS 0,
      LinearIndependent ℝ
        ![polarMapDerivT segS segT hms (s₁, 0), polarMapDerivT segS segT hms (s₂, 0)] := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLs.le⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ polarMapDerivT segS segT hms (s, 0)
  let h : ℝ → ℝ := fun s ↦ polarDet (g s) (g 0)
  have h0_val : h 0 = 0 := polarDet_self (g 0)
  have h_deriv : HasDerivAt h (polarDet (polarMapDerivST segS segT hms (0, 0)) (g 0)) 0 := by
    have hg0 : HasDerivAt g (polarMapDerivST segS segT hms (0, 0)) 0 :=
      tpCombDerivT_hasDerivAt_S segS segT hms hsegS _ ⟨by linarith, by linarith⟩ 0
    have h0c : HasDerivAt (fun s ↦ g s 0) (polarMapDerivST segS segT hms (0, 0) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hg0
    have h1c : HasDerivAt (fun s ↦ g s 1) (polarMapDerivST segS segT hms (0, 0) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hg0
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
      (polarDet (polarMapDerivST segS segT hms (0, 0)) (g 0)) (Set.Ioi 0) 0 :=
    (h_deriv.hasDerivWithinAt (s := Set.Ioi 0)).congr_of_eventuallyEq hev.symm h0_val.symm
  have hd_const := hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (0 : ℝ)
  have heq := (hd_within.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hd_const.derivWithin (uniqueDiffWithinAt_Ioi 0))
  exact hne0 heq

theorem uniqueDiffOn_polarImage {ms mt : ℕ} {segS : Fin ms → NurbsSegment}
    {segT : Fin mt → NurbsSegment} {hms : 0 < ms} (hreg : IsRegularPolarMap segS segT hms)
    (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    UniqueDiffOn ℝ (polarImage segS segT hms) := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  have hLt := origin_lt_composedEnd segT 0 hmt hsegT
  intro uv huv
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := huv
  rw [mem_tpDomain_iff] at hst
  obtain ⟨hs, ht⟩ := hst
  rcases eq_or_lt_of_le ((mem_composedDomain_iff _ _ _).mp ht).1 with ht0 | ht_pos
  · dsimp at ht0; rw [← ht0, polarMap_bottom segS segT hms hmt hsegT s]
    obtain ⟨s₁, hs₁, s₂, hs₂, hli⟩ := hreg.exists_noncollinear_pole_rays hsegS
    have hmem_cone : ∀ s' ∈ composedDomain segS 0,
        polarMapDerivT segS segT hms (s', 0) ∈ tangentConeAt ℝ (polarImage segS segT hms) 0 := by
      intro s' hs'
      let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / composedEnd segT 0
      let d : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun n ↦ polarMap segS segT hms (s', composedEnd segT 0 / ((n : ℝ) + 1))
      refine mem_tangentConeAt_of_seq Filter.atTop c d ?_ ?_ ?_
      · have h0T : (0 : ℝ) ∈ composedDomain segT 0 :=
          (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLt.le⟩
        have htend : Filter.Tendsto (fun t' ↦ polarMap segS segT hms (s', t'))
            (𝓝[composedDomain segT 0] 0) (𝓝 0) := by
          have hcont :=
            (polarMap_bottom_hasDerivWithinAt segS segT hms hmt hsegT s').continuousWithinAt
          have ht := hcont.tendsto
          rwa [polarMap_bottom segS segT hms hmt hsegT s'] at ht
        refine htend.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · simpa using (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
        · filter_upwards with n
          rw [mem_composedDomain_iff]
          refine ⟨by positivity, ?_⟩
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_le_self hLt.le h1
      · filter_upwards with n
        rw [zero_add]
        refine ⟨(s', composedEnd segT 0 / ((n : ℝ) + 1)),
          (mem_tpDomain_iff _ _ _).mpr ⟨hs', ?_⟩, rfl⟩
        rw [mem_composedDomain_iff]
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by positivity, div_le_self hLt.le h1⟩
      · have hderiv := polarMap_bottom_hasDerivWithinAt segS segT hms hmt hsegT s'
        have hd_eq := (polarMapDerivT_bottom_eq segS segT hms hmt hsegT hs').trans
          (hderiv.derivWithin (uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT))
        rw [← hd_eq] at hderiv
        rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
        have hsl : Filter.Tendsto (fun n : ℕ ↦
            slope (fun t' ↦ polarMap segS segT hms (s', t')) 0
              (composedEnd segT 0 / ((n : ℝ) + 1))) Filter.atTop
            (𝓝 (polarMapDerivT segS segT hms (s', 0))) := by
          refine hderiv.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
          · simpa using (tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
          · filter_upwards with n
            refine ⟨(mem_composedDomain_iff _ _ _).mpr ⟨by positivity, ?_⟩, ?_⟩
            · have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact div_le_self hLt.le h1
            · simp only [Set.mem_singleton_iff]
              exact ne_of_gt (by positivity)
        refine hsl.congr fun n ↦ ?_
        rw [slope_def_module, sub_zero, polarMap_bottom segS segT hms hmt hsegT s', sub_zero]
        dsimp [c, d]
        rw [inv_div]
    refine ⟨?_, subset_closure (zero_mem_polarImage segS segT hms hmt hsegS hsegT)⟩
    have htop : Submodule.span ℝ (tangentConeAt ℝ (polarImage segS segT hms) 0) = ⊤ := by
      rw [eq_top_iff]
      have hspan2 : Submodule.span ℝ (Set.range
          ![polarMapDerivT segS segT hms (s₁, 0), polarMapDerivT segS segT hms (s₂, 0)]) = ⊤ := by
        have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
          finrank_euclideanSpace_fin
        exact hli.span_eq_top_of_card_eq_finrank (by simp [hfin])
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
      (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) hsIoo ht
    change HasFDerivWithinAt (polarMapExt segS segT hms) _ D (s, t) at hfd
    have hd_img := hfd.uniqueDiffWithinAt (hD_ud (s, t) ⟨hsIoo, ht⟩)
      (polarDet_denseRange_polarJacobianMap (hreg.det_jacobian_ne_zero s hs t ht ht_pos))
    have himg_eq : polarMapExt segS segT hms '' D = polarImage segS segT hms := by
      ext y
      constructor
      · rintro ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩
        by_cases hneg : s' < 0
        · have hs1 : s' + composedEnd segS 0 ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith [hs'.1], by linarith⟩
          refine ⟨(s' + composedEnd segS 0, t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
          conv_lhs =>
            rw [← polarMapExt_eq_polarMap segS segT hms
              ((mem_tpDomain_iff segS segT (s' + composedEnd segS 0, t')).mpr ⟨hs1, ht'⟩)]
          exact tpCombExt_add_period segS segT hms hsegS _
            ⟨hs'.1.le, by linarith [hneg, hLs]⟩ t'
        · by_cases hle : s' ≤ composedEnd segS 0
          · have hs1 : s' ∈ composedDomain segS 0 :=
              (mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩
            refine ⟨(s', t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
            exact (polarMapExt_eq_polarMap segS segT hms
              ((mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩)).symm
          · have hs1 : s' - composedEnd segS 0 ∈ composedDomain segS 0 := by
              rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs'.2]⟩
            refine ⟨(s' - composedEnd segS 0, t'), (mem_tpDomain_iff _ _ _).mpr ⟨hs1, ht'⟩, ?_⟩
            conv_lhs =>
              rw [← polarMapExt_eq_polarMap segS segT hms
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
          polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr hst')⟩
    rw [himg_eq, polarMapExt_eq_polarMap segS segT hms ((mem_tpDomain_iff _ _ _).mpr ⟨hs, ht⟩)]
      at hd_img
    exact hd_img

/-- Inverse-function `HasFDerivWithinAt` lemma for any continuous local preimage `ψ` of a
differentiable map `F` with invertible derivative `L`. -/
theorem hasFDerivWithinAt_of_continuousWithinAt_leftInverse
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂} {ψ : E₂ → E₁} {L : E₁ →L[ℝ] E₂} {Linv : E₂ →L[ℝ] E₁}
    {D : Set E₁} {S : Set E₂} {p₀ : E₁} {y₀ : E₂}
    (hFp : F p₀ = y₀) (hψ0 : ψ y₀ = p₀)
    (hLinv1 : Linv.comp L = ContinuousLinearMap.id ℝ E₁)
    (hF : HasFDerivWithinAt F L D p₀)
    (hψ_cont : ContinuousWithinAt ψ S y₀)
    (hψ_mem : ∀ᶠ y in 𝓝[S] y₀, ψ y ∈ D ∧ F (ψ y) = y) :
    HasFDerivWithinAt ψ Linv S y₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO] at hF ⊢
  rw [Asymptotics.isLittleO_iff] at hF ⊢
  intro c hc
  let normLinv := ‖Linv‖ + 1
  have hnorm_pos : 0 < normLinv := by positivity
  have hc1 : 0 < min (1 / (2 * normLinv)) (c / (2 * normLinv * normLinv)) := by positivity
  obtain ⟨δ, hδ, hFbound⟩ := Metric.mem_nhdsWithin_iff.mp (hF hc1)
  have hev_ball : ∀ᶠ y in 𝓝[S] y₀, ψ y ∈ Metric.ball p₀ δ := by
    have hball : Metric.ball p₀ δ ∈ 𝓝 (ψ y₀) := by
      rw [hψ0]
      exact Metric.ball_mem_nhds p₀ hδ
    exact hψ_cont hball
  filter_upwards [hψ_mem, hev_ball] with y ⟨hyD, hyF⟩ hyB
  have hy_diff : ‖F (ψ y) - F p₀ - L (ψ y - p₀)‖ ≤
      min (1 / (2 * normLinv)) (c / (2 * normLinv * normLinv)) * ‖ψ y - p₀‖ :=
    hFbound ⟨hyB, hyD⟩
  have h1 : ‖F (ψ y) - F p₀ - L (ψ y - p₀)‖ ≤ (1 / (2 * normLinv)) * ‖ψ y - p₀‖ :=
    hy_diff.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have h2 : ‖F (ψ y) - F p₀ - L (ψ y - p₀)‖ ≤ (c / (2 * normLinv * normLinv)) * ‖ψ y - p₀‖ :=
    hy_diff.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hL : Linv (L (ψ y - p₀)) = ψ y - p₀ :=
    congrArg (fun f : E₁ →L[ℝ] E₁ ↦ f (ψ y - p₀)) hLinv1
  have hlin_id : ψ y - p₀ = Linv (F (ψ y) - F p₀) - Linv (F (ψ y) - F p₀ - L (ψ y - p₀)) := by
    rw [← Linv.map_sub]
    conv_lhs => rw [← hL]
    congr 1
    abel
  have hLinv_le : ‖Linv‖ ≤ normLinv := by dsimp [normLinv]; linarith
  have hbound_p : ‖ψ y - p₀‖ ≤ normLinv * ‖y - y₀‖ + (1 / 2) * ‖ψ y - p₀‖ := by
    calc
      ‖ψ y - p₀‖
          = ‖Linv (F (ψ y) - F p₀) - Linv (F (ψ y) - F p₀ - L (ψ y - p₀))‖ :=
            congrArg norm hlin_id
      _ ≤ ‖Linv (F (ψ y) - F p₀)‖ + ‖Linv (F (ψ y) - F p₀ - L (ψ y - p₀))‖ := norm_sub_le _ _
      _ ≤ ‖Linv‖ * ‖y - y₀‖ + ‖Linv‖ * ‖F (ψ y) - F p₀ - L (ψ y - p₀)‖ := by
            rw [hyF, hFp]
            exact add_le_add (Linv.le_opNorm _) (Linv.le_opNorm _)
      _ ≤ normLinv * ‖y - y₀‖ + normLinv * ((1 / (2 * normLinv)) * ‖ψ y - p₀‖) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hLinv_le (norm_nonneg _)) ?_
            exact (mul_le_mul_of_nonneg_right hLinv_le (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left h1 hnorm_pos.le)
      _ = normLinv * ‖y - y₀‖ + (1 / 2) * ‖ψ y - p₀‖ := by
            congr 1; field_simp [hnorm_pos.ne']
  have hp_le : ‖ψ y - p₀‖ ≤ 2 * normLinv * ‖y - y₀‖ := by linarith
  have hres : ψ y - ψ y₀ - Linv (y - y₀) = -Linv (F (ψ y) - F p₀ - L (ψ y - p₀)) := by
    rw [hψ0, hyF, hFp]
    conv_lhs => rw [← hL]
    rw [← Linv.map_sub, ← Linv.map_neg]
    congr 1
    abel
  rw [hres, norm_neg]
  calc
    ‖Linv (F (ψ y) - F p₀ - L (ψ y - p₀))‖
        ≤ ‖Linv‖ * ‖F (ψ y) - F p₀ - L (ψ y - p₀)‖ := Linv.le_opNorm _
    _ ≤ normLinv * ((c / (2 * normLinv * normLinv)) * ‖ψ y - p₀‖) :=
          (mul_le_mul_of_nonneg_right hLinv_le (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h2 hnorm_pos.le)
    _ ≤ normLinv * ((c / (2 * normLinv * normLinv)) * (2 * normLinv * ‖y - y₀‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_le (by positivity))
            hnorm_pos.le
    _ = c * ‖y - y₀‖ := by field_simp [hnorm_pos.ne']

end Papers.arxiv_2012_03229
