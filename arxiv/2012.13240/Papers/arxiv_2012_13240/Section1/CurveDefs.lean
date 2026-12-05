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

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Topology.JordanCurve.Interval

/-!
# Section 1 Foundation: Moving Planar Curves, Orientation, Frames, and Operational Zones

This module formalizes the geometric and kinematic setup of Section 1 (`sec1`) of Matveev and
Magerkin (`arXiv:2012.13240v1`), lines 166--263 of `tech.tex`.

## Main declarations

* `E2`, `e2ToComplex`: canonical Euclidean plane and its linear isometry onto `ℂ`.
* `MovingCurveSystem`: Lagrangian moving planar curve (`ass.obs`), induced Jordan curves
  `curve S t`, time-independent counterclockwise orientation sign `orientSign S` (`curveParamBeta`),
  Lagrangian seed flow `curveFlow`, velocity `curveVel`, acceleration `curveAccel`, and
  `SatisfiesDerivativeBounds` (`ass.obs1`).
* `unsignedDist`, `signedDist`, `curveProj`, `unitTangent`, `unitNormal`, `signedCurv`,
  `arcDeriv`, `angularVel`, `angularAccel`, `curvRate`, `arcLengthOnParam`, `arcParamOfLength`,
  `stretchRate`, `OpZone`, `AssFocal`, and `AssFocal.one_add_curv_mul_pos`.
* `breathingCircleSystem`: concrete time-varying breathing-circle witness satisfying
  `SatisfiesDerivativeBounds` and `AssFocal`.

## Source correspondence

* `tech.tex` (`sec1`, lines 166--263): `ass.obs`, `def.velacc`,
  `ass.obs1`, `zop`, `ass.focal`, `ineq.focus`, `def.omega`, `def.eps`, `def.rstretch`, and
  notation `π`, `d`, `ddd`, `τ`, `n`, `κ`, `℘`, `L_t`, `ϱ_Γ`, `f'_ϱ`.
-/

public section

namespace Papers.arxiv_2012_13240

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Planar Euclidean–Complex Isometry -/

/-- The canonical Euclidean plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Linear isometry equivalence identifying `E2` with `ℂ`. -/
noncomputable def e2ToComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' a v := by apply Complex.ext <;> simp
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' v := by
    have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, sq]
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(v 0 * v 0 + v 1 * v 1) = ‖v‖
    rw [show v 0 * v 0 + v 1 * v 1 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg v)]

@[simp]
theorem e2ToComplex_apply (v : E2) : e2ToComplex v = ⟨v 0, v 1⟩ := by rfl

@[simp]
theorem e2ToComplex_symm_apply (z : ℂ) :
    e2ToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := by rfl

theorem norm_e2ToComplex (v : E2) : ‖e2ToComplex v‖ = ‖v‖ := e2ToComplex.norm_map v

theorem inner_e2ToComplex (u v : E2) : ⟪e2ToComplex u, e2ToComplex v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [Complex.inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem e2ToComplex_rot90 (v : E2) :
    e2ToComplex (EuclideanGeometry.rot90 v) = Complex.I * e2ToComplex v := by
  apply Complex.ext <;>
    simp [EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]

theorem isometry_e2ToComplex : Isometry e2ToComplex := e2ToComplex.isometry

theorem hasDerivAt_e2ToComplex_comp {γ : ℝ → E2} {v : E2} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun u ↦ e2ToComplex (γ u)) (e2ToComplex v) s :=
  e2ToComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem deriv_e2ToComplex_comp (γ : ℝ → E2) (s : ℝ) :
    deriv (fun u ↦ e2ToComplex (γ u)) s = e2ToComplex (deriv γ s) := by
  by_cases hd : DifferentiableAt ℝ γ s
  · exact (hasDerivAt_e2ToComplex_comp hd.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun u ↦ e2ToComplex (γ u)) s := fun h ↦ hd <| by
      have h1 := e2ToComplex.symm.toContinuousLinearMap.differentiableAt.comp s h
      have h2 : (fun x ↦ e2ToComplex.symm.toContinuousLinearMap (e2ToComplex (γ x))) = γ :=
        funext fun x ↦ e2ToComplex.symm_apply_apply (γ x)
      exact h2 ▸ h1
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

/-! ### Moving Planar Curve System (`ass.obs`) and Constant Orientation -/

/-- Lagrangian moving planar curve system (`ass.obs`, `tech.tex` lines 166--172). -/
@[ext]
structure MovingCurveSystem where
  /-- Period of the reference Jordan curve parametrization `gammaRef`. -/
  P : ℝ
  hP : 0 < P
  /-- Regular `C³` `P`-periodic simple parametrization of `Γ_ref`. -/
  gammaRef : ℝ → E2
  contDiff_gammaRef : ContDiff ℝ 3 gammaRef
  periodic_gammaRef : Function.Periodic gammaRef P
  deriv_gammaRef_ne_zero : ∀ s : ℝ, deriv gammaRef s ≠ 0
  injOn_gammaRef : Set.InjOn gammaRef (Set.Ico 0 P)
  /-- Open connected vicinity `O_*` containing `Γ_ref`. -/
  Ostar : Set E2
  isOpen_Ostar : IsOpen Ostar
  isConnected_Ostar : IsConnected Ostar
  refCurve_subset_Ostar : Set.range gammaRef ⊆ Ostar
  /-- Lagrangian deformation map `Φ(q, t)` of class `C³` on `O_* × ℝ`. -/
  Phi : E2 → ℝ → E2
  contDiffOn_Phi : ContDiffOn ℝ 3 (Function.uncurry Phi) (Ostar ×ˢ Set.univ)
  injOn_Phi : ∀ t : ℝ, Set.InjOn (fun q ↦ Phi q t) Ostar
  isInvertible_fderiv_Phi : ∀ q ∈ Ostar, ∀ t : ℝ,
    (fderiv ℝ (fun q' ↦ Phi q' t) q).IsInvertible

/-- Reference Jordan curve `Γ_ref`. -/
def refCurve (S : MovingCurveSystem) : Set E2 := Set.range S.gammaRef

theorem refCurve_def (S : MovingCurveSystem) : refCurve S = Set.range S.gammaRef := by rfl

/-- Time-dependent parametrization `γ_t(s) = Φ(γ_ref(s), t)` of `Γ(t)`. -/
def paramCurve (S : MovingCurveSystem) (t s : ℝ) : E2 := S.Phi (S.gammaRef s) t

theorem paramCurve_def (S : MovingCurveSystem) (t s : ℝ) :
    paramCurve S t s = S.Phi (S.gammaRef s) t := by rfl

/-- Moving planar curve `Γ(t) = Φ(Γ_ref, t)` at time `t`. -/
def curve (S : MovingCurveSystem) (t : ℝ) : Set E2 := (fun q ↦ S.Phi q t) '' refCurve S

theorem curve_def (S : MovingCurveSystem) (t : ℝ) :
    curve S t = (fun q ↦ S.Phi q t) '' refCurve S := by rfl

theorem curve_eq_range_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    curve S t = Set.range (paramCurve S t) := by
  ext x; simp [curve_def, refCurve_def, paramCurve_def]

theorem paramCurve_mem_curve (S : MovingCurveSystem) (t s : ℝ) :
    paramCurve S t s ∈ curve S t := by
  rw [curve_eq_range_paramCurve]; exact ⟨s, rfl⟩

theorem gammaRef_mem_Ostar (S : MovingCurveSystem) (s : ℝ) : S.gammaRef s ∈ S.Ostar :=
  S.refCurve_subset_Ostar ⟨s, rfl⟩

/-- Joint `C³` regularity of `(t, s) ↦ paramCurve S t s` on `ℝ × ℝ`. -/
theorem contDiff_paramCurve (S : MovingCurveSystem) :
    ContDiff ℝ 3 (Function.uncurry (paramCurve S)) := by
  have hmap : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (S.gammaRef p.2, p.1)) :=
    (S.contDiff_gammaRef.comp contDiff_snd).prodMk contDiff_fst
  exact S.contDiffOn_Phi.comp_contDiff hmap fun p ↦ ⟨gammaRef_mem_Ostar S p.2, trivial⟩

theorem contDiff_paramCurve_apply (S : MovingCurveSystem) (t : ℝ) :
    ContDiff ℝ 3 (paramCurve S t) :=
  (contDiff_paramCurve S).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_paramCurve_time (S : MovingCurveSystem) (s : ℝ) :
    ContDiff ℝ 3 (fun θ ↦ paramCurve S θ s) :=
  (contDiff_paramCurve S).comp (contDiff_id.prodMk contDiff_const)

theorem periodic_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (paramCurve S t) S.P := fun s ↦ by
  simp [paramCurve_def, S.periodic_gammaRef s]

private lemma periodic_deriv_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (deriv (paramCurve S t)) S.P := fun s ↦ by
  rw [← deriv_comp_add_const (paramCurve S t) S.P s,
    show (fun x ↦ paramCurve S t (x + S.P)) = paramCurve S t from funext (periodic_paramCurve S t)]

private lemma shift_floor_Ico (S : MovingCurveSystem) (s : ℝ) :
    s - (⌊s / S.P⌋ : ℝ) * S.P ∈ Set.Ico 0 S.P := by
  have hlo : (⌊s / S.P⌋ : ℝ) * S.P ≤ s := (le_div_iff₀ S.hP).mp (Int.floor_le (s / S.P))
  have hhi : s < ((⌊s / S.P⌋ : ℝ) + 1) * S.P :=
    (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one (s / S.P))
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

private lemma paramCurve_shift_floor (S : MovingCurveSystem) (t s : ℝ) :
    s - (⌊s / S.P⌋ : ℝ) * S.P ∈ Set.Ico 0 S.P ∧
      paramCurve S t (s - (⌊s / S.P⌋ : ℝ) * S.P) = paramCurve S t s :=
  ⟨shift_floor_Ico S s, by
    simpa [sub_eq_add_neg, zsmul_eq_mul] using
      (periodic_paramCurve S t).sub_zsmul_eq (x := s) ⌊s / S.P⌋⟩

theorem deriv_paramCurve_eq (S : MovingCurveSystem) (t s : ℝ) :
    deriv (paramCurve S t) s =
      fderiv ℝ (fun q' ↦ S.Phi q' t) (S.gammaRef s) (deriv S.gammaRef s) := by
  have hΦon : ContDiffOn ℝ 3 (fun q' ↦ S.Phi q' t) S.Ostar :=
    S.contDiffOn_Phi.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hq ↦ ⟨hq, trivial⟩
  have hΦ : DifferentiableAt ℝ (fun q' ↦ S.Phi q' t) (S.gammaRef s) :=
    (hΦon.contDiffAt (S.isOpen_Ostar.mem_nhds (gammaRef_mem_Ostar S s))).differentiableAt
      (by decide)
  have hγ : DifferentiableAt ℝ S.gammaRef s := S.contDiff_gammaRef.differentiable (by decide) s
  exact (hΦ.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv

theorem deriv_paramCurve_ne_zero (S : MovingCurveSystem) (t s : ℝ) :
    deriv (paramCurve S t) s ≠ 0 := by
  rw [deriv_paramCurve_eq S t s]
  intro h0
  exact S.deriv_gammaRef_ne_zero s
    ((S.isInvertible_fderiv_Phi (S.gammaRef s) (gammaRef_mem_Ostar S s) t).injective
      (h0.trans (map_zero _).symm))

theorem injOn_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    Set.InjOn (paramCurve S t) (Set.Ico 0 S.P) := fun a ha b hb hab ↦
  S.injOn_gammaRef ha hb <|
    S.injOn_Phi t (gammaRef_mem_Ostar S a) (gammaRef_mem_Ostar S b) hab

theorem range_gammaRef_eq_image_Icc (S : MovingCurveSystem) :
    Set.range S.gammaRef = S.gammaRef '' Set.Icc 0 S.P := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  refine ⟨s - (⌊s / S.P⌋ : ℝ) * S.P, Ico_subset_Icc_self (shift_floor_Ico S s), ?_⟩
  simpa [sub_eq_add_neg, zsmul_eq_mul] using S.periodic_gammaRef.sub_zsmul_eq (x := s) ⌊s / S.P⌋

theorem curve_eq_image_Icc (S : MovingCurveSystem) (t : ℝ) :
    curve S t = paramCurve S t '' Set.Icc 0 S.P := by
  rw [curve_def, refCurve_def, range_gammaRef_eq_image_Icc S, image_image]; rfl

theorem isCompact_curve (S : MovingCurveSystem) (t : ℝ) : IsCompact (curve S t) := by
  rw [curve_eq_image_Icc S t]
  exact isCompact_Icc.image (contDiff_paramCurve_apply S t).continuous

theorem isClosed_curve (S : MovingCurveSystem) (t : ℝ) : IsClosed (curve S t) :=
  (isCompact_curve S t).isClosed

theorem nonempty_curve (S : MovingCurveSystem) (t : ℝ) : (curve S t).Nonempty :=
  ⟨paramCurve S t 0, paramCurve_mem_curve S t 0⟩

private lemma complexParam_ac (S : MovingCurveSystem) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun s ↦ e2ToComplex (paramCurve S t s)) 0 S.P :=
  (((e2ToComplex.toContinuousLinearMap.contDiff.comp
    (contDiff_paramCurve_apply S t)).of_le (by decide)).contDiffOn).absolutelyContinuousOnInterval

private lemma complexParam_closed (S : MovingCurveSystem) (t : ℝ) :
    e2ToComplex (paramCurve S t 0) = e2ToComplex (paramCurve S t S.P) := by
  have h0 := (periodic_paramCurve S t 0).symm
  rw [zero_add] at h0; exact congrArg e2ToComplex h0

private lemma complexParam_injOn (S : MovingCurveSystem) (t : ℝ) :
    Set.InjOn (fun s ↦ e2ToComplex (paramCurve S t s)) (Set.Ico 0 S.P) :=
  fun _ ha _ hb h ↦ injOn_paramCurve S t ha hb (e2ToComplex.injective h)

/-- At every time `t`, the image of `Γ(t)` in `ℂ` is a topological Jordan curve. -/
theorem isJordanCurve_curve (S : MovingCurveSystem) (t : ℝ) :
    TauCeti.IsJordanCurve (e2ToComplex '' curve S t) := by
  rw [curve_eq_image_Icc S t, image_image]
  exact TauCeti.isJordanCurve_image_Icc S.hP
    (e2ToComplex.continuous.comp (contDiff_paramCurve_apply S t).continuous).continuousOn
    (complexParam_closed S t) (complexParam_injOn S t)

private lemma jordanSign_homotopy_eq {S : MovingCurveSystem} {F : ℝ → ℝ → ℂ}
    (hcont : Continuous (Function.uncurry F))
    (hac : ∀ θ, AbsolutelyContinuousOnInterval (F θ) 0 S.P)
    (hclosed : ∀ θ, F θ 0 = F θ S.P)
    (hinj : ∀ θ, Set.InjOn (F θ) (Set.Ico 0 S.P)) (θ : ℝ) :
    TauCeti.Contour.jordanSign (F θ) 0 S.P = TauCeti.Contour.jordanSign (F 0) 0 S.P := by
  let g : ℝ → ℤ := fun u ↦ TauCeti.Contour.jordanSign (F u) 0 S.P
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hc₀ : Continuous (F t₀) := hcont.comp (continuous_const.prodMk continuous_id)
    have hC₀ : TauCeti.IsJordanCurve (F t₀ '' uIcc 0 S.P) := by
      rw [uIcc_of_le S.hP.le]
      exact TauCeti.isJordanCurve_image_Icc S.hP hc₀.continuousOn (hclosed t₀) (hinj t₀)
    obtain ⟨z₀, hz₀⟩ := hC₀.jordanInside_nonempty
    rw [TauCeti.mem_jordanInside_iff] at hz₀
    obtain ⟨sₘ, hsₘ, hsₘ_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr S.hP.le⟩
      (hc₀.dist continuous_const).continuousOn
    have hm_pos : 0 < dist (F t₀ sₘ) z₀ :=
      dist_pos.mpr fun h ↦ hz₀.2 ⟨sₘ, uIcc_of_le S.hP.le ▸ hsₘ, h⟩
    have huc := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc 0 S.P)).uniformContinuousOn_of_continuous
      hcont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc _ hm_pos
    refine Metric.eventually_nhds_iff.mpr ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Icc (t₀ - 1) (t₀ + 1) := by
      have h1 : |u - t₀| < 1 := (Real.dist_eq u t₀ ▸ hu).trans_le (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    have hlt : ∀ s ∈ uIcc 0 S.P, dist (F u s) (F t₀ s) < dist (F t₀ s) z₀ := fun s hs ↦ by
      have hs' : s ∈ Icc 0 S.P := uIcc_of_le S.hP.le ▸ hs
      have hdp : dist (u, s) (t₀, s) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hu.trans_le (min_le_left _ _)
      exact (hδ (u, s) ⟨hu_mem, hs'⟩ (t₀, s) ⟨⟨by linarith, by linarith⟩, hs'⟩ hdp).trans_le
        (hsₘ_min hs')
    have hz₀_not : z₀ ∉ F u '' uIcc 0 S.P := by
      rintro ⟨s, hs, heq⟩
      have h1 := hlt s hs
      rw [heq, dist_comm] at h1
      exact lt_irrefl _ h1
    have hw_eq := (hac t₀).windingNumber_eq_of_dist_lt_dist (hac u) (hclosed t₀) (hclosed u) hlt
    have hw₀ := (hac t₀).windingNumber_eq_jordanSign_of_mem_filledHull_sdiff S.hP
      (hclosed t₀) (hinj t₀) hz₀
    have hg₀_ne : (g t₀ : ℂ) ≠ 0 := by
      rcases (hac t₀).jordanSign_eq_one_or_neg_one S.hP (hclosed t₀) (hinj t₀) with h | h <;>
        simp [g, h]
    have hz₀_hull : z₀ ∈ TauCeti.filledHull (F u '' uIcc 0 S.P) := by
      by_contra hnot
      have h0 := (hac u).windingNumber_eq_zero_of_notMem_filledHull (hclosed u) hnot
      rw [hw_eq, hw₀] at h0
      change (g t₀ : ℂ) = 0 at h0
      exact hg₀_ne h0
    have hwu := (hac u).windingNumber_eq_jordanSign_of_mem_filledHull_sdiff S.hP
      (hclosed u) (hinj u) ⟨hz₀_hull, hz₀_not⟩
    exact Int.cast_inj.mp (hwu.symm.trans (hw_eq.trans hw₀))
  exact congrFun (hloc.eq_const 0) θ

/-- Orientation sign `β = ±1` of the parametrization at `t = 0`. -/
noncomputable def orientSign (S : MovingCurveSystem) : ℤ :=
  TauCeti.Contour.jordanSign (fun s ↦ e2ToComplex (paramCurve S 0 s)) 0 S.P

theorem orientSign_def (S : MovingCurveSystem) :
    orientSign S = TauCeti.Contour.jordanSign (fun s ↦ e2ToComplex (paramCurve S 0 s)) 0 S.P := by
  rfl

theorem orientSign_eq_one_or_neg_one (S : MovingCurveSystem) :
    orientSign S = 1 ∨ orientSign S = -1 :=
  (complexParam_ac S 0).jordanSign_eq_one_or_neg_one S.hP
    (complexParam_closed S 0) (complexParam_injOn S 0)

/-- The Jordan orientation sign of `t ↦ paramCurve S t` is constant in `t`. -/
theorem jordanSign_paramCurve_eq (S : MovingCurveSystem) (t : ℝ) :
    TauCeti.Contour.jordanSign (fun s ↦ e2ToComplex (paramCurve S t s)) 0 S.P = orientSign S :=
  jordanSign_homotopy_eq (F := fun θ s ↦ e2ToComplex (paramCurve S θ s))
    (e2ToComplex.continuous.comp (contDiff_paramCurve S).continuous)
    (complexParam_ac S) (complexParam_closed S) (complexParam_injOn S) t

/-- Real orientation sign `β ∈ {1, -1}` ensuring counterclockwise traversal `β • τ`. -/
noncomputable def curveParamBeta (S : MovingCurveSystem) : ℝ := (orientSign S : ℝ)

theorem curveParamBeta_def (S : MovingCurveSystem) : curveParamBeta S = (orientSign S : ℝ) := by
  rfl

theorem curveParamBeta_eq_one_or_neg_one (S : MovingCurveSystem) :
    curveParamBeta S = 1 ∨ curveParamBeta S = -1 := by
  rcases orientSign_eq_one_or_neg_one S with h | h <;> simp [curveParamBeta_def, h]

@[simp]
theorem curveParamBeta_mul_self (S : MovingCurveSystem) :
    curveParamBeta S * curveParamBeta S = 1 := by
  rcases curveParamBeta_eq_one_or_neg_one S with h | h <;> simp [h]

@[simp]
theorem curveParamBeta_sq (S : MovingCurveSystem) : curveParamBeta S ^ 2 = 1 := by
  rw [sq, curveParamBeta_mul_self]

theorem curveParamBeta_ne_zero (S : MovingCurveSystem) : curveParamBeta S ≠ 0 := by
  rcases curveParamBeta_eq_one_or_neg_one S with h | h <;> simp [h]

@[simp]
theorem abs_curveParamBeta (S : MovingCurveSystem) : |curveParamBeta S| = 1 := by
  rcases curveParamBeta_eq_one_or_neg_one S with h | h <;> simp [h]

/-! ### Preimages, Lagrangian Flow, Velocity, Acceleration, and `ass.obs1` -/

/-- Reference seed `q_* ∈ Γ_ref` satisfying `Φ(q_*, t) = ϱ`, or `0` if `ϱ ∉ Γ(t)`. -/
noncomputable def refPreimage (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : E2 := by
  classical
  exact if h : ∃ q ∈ refCurve S, S.Phi q t = ϱ then h.choose else 0

theorem refPreimage_mem_refCurve {S : MovingCurveSystem} {ϱ : E2} {t : ℝ}
    (h : ϱ ∈ curve S t) : refPreimage S ϱ t ∈ refCurve S := by
  classical
  have he : ∃ q ∈ refCurve S, S.Phi q t = ϱ := h
  simp only [refPreimage, he, ↓reduceDIte]
  exact he.choose_spec.1

@[simp]
theorem Phi_refPreimage {S : MovingCurveSystem} {ϱ : E2} {t : ℝ} (h : ϱ ∈ curve S t) :
    S.Phi (refPreimage S ϱ t) t = ϱ := by
  classical
  have he : ∃ q ∈ refCurve S, S.Phi q t = ϱ := h
  simp only [refPreimage, he, ↓reduceDIte]
  exact he.choose_spec.2

theorem refPreimage_eq_of_mem {S : MovingCurveSystem} {q : E2} {t : ℝ} (hq : q ∈ refCurve S) :
    refPreimage S (S.Phi q t) t = q :=
  S.injOn_Phi t (S.refCurve_subset_Ostar (refPreimage_mem_refCurve ⟨q, hq, rfl⟩))
    (S.refCurve_subset_Ostar hq) (Phi_refPreimage ⟨q, hq, rfl⟩)

@[simp]
theorem refPreimage_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    refPreimage S (paramCurve S t s) t = S.gammaRef s :=
  refPreimage_eq_of_mem ⟨s, rfl⟩

/-- Unique parameter `s ∈ [0, P)` with `paramCurve S t s = ϱ`, or `0` if `ϱ ∉ Γ(t)`. -/
noncomputable def paramPreimage (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Set.Ico 0 S.P, paramCurve S t s = ϱ then h.choose else 0

private lemma exists_paramPreimage_Ico {S : MovingCurveSystem} {ϱ : E2} {t : ℝ}
    (h : ϱ ∈ curve S t) : ∃ s ∈ Set.Ico 0 S.P, paramCurve S t s = ϱ := by
  rw [curve_eq_range_paramCurve] at h
  obtain ⟨u, rfl⟩ := h
  exact ⟨u - (⌊u / S.P⌋ : ℝ) * S.P, paramCurve_shift_floor S t u⟩

theorem paramPreimage_mem_Ico {S : MovingCurveSystem} {ϱ : E2} {t : ℝ}
    (h : ϱ ∈ curve S t) : paramPreimage S ϱ t ∈ Set.Ico 0 S.P := by
  classical
  have he := exists_paramPreimage_Ico h
  simp only [paramPreimage, he, ↓reduceDIte]
  exact he.choose_spec.1

@[simp]
theorem paramCurve_paramPreimage {S : MovingCurveSystem} {ϱ : E2} {t : ℝ}
    (h : ϱ ∈ curve S t) : paramCurve S t (paramPreimage S ϱ t) = ϱ := by
  classical
  have he := exists_paramPreimage_Ico h
  simp only [paramPreimage, he, ↓reduceDIte]
  exact he.choose_spec.2

theorem paramPreimage_eq_of_mem_Ico {S : MovingCurveSystem} {t s : ℝ}
    (hs : s ∈ Set.Ico 0 S.P) : paramPreimage S (paramCurve S t s) t = s :=
  injOn_paramCurve S t (paramPreimage_mem_Ico (paramCurve_mem_curve S t s)) hs
    (paramCurve_paramPreimage (paramCurve_mem_curve S t s))

private lemma paramPreimage_paramCurve_mod (S : MovingCurveSystem) (t s : ℝ) :
    paramPreimage S (paramCurve S t s) t = s - (⌊s / S.P⌋ : ℝ) * S.P := by
  have hshift := paramCurve_shift_floor S t s
  rw [← hshift.2, paramPreimage_eq_of_mem_Ico hshift.1]

theorem gammaRef_paramPreimage {S : MovingCurveSystem} {ϱ : E2} {t : ℝ}
    (h : ϱ ∈ curve S t) : S.gammaRef (paramPreimage S ϱ t) = refPreimage S ϱ t :=
  S.injOn_Phi t (gammaRef_mem_Ostar S _) (S.refCurve_subset_Ostar (refPreimage_mem_refCurve h))
    ((paramCurve_paramPreimage h).trans (Phi_refPreimage h).symm)

/-- Lagrangian curve trajectory `ϱ_Γ(θ | t, ϱ) = Φ(q_*, θ)`. -/
noncomputable def curveFlow (S : MovingCurveSystem) (θ t : ℝ) (ϱ : E2) : E2 :=
  S.Phi (refPreimage S ϱ t) θ

theorem curveFlow_def (S : MovingCurveSystem) (θ t : ℝ) (ϱ : E2) :
    curveFlow S θ t ϱ = S.Phi (refPreimage S ϱ t) θ := by rfl

theorem curveFlow_mem {S : MovingCurveSystem} {θ t : ℝ} {ϱ : E2} (h : ϱ ∈ curve S t) :
    curveFlow S θ t ϱ ∈ curve S θ :=
  ⟨refPreimage S ϱ t, refPreimage_mem_refCurve h, rfl⟩

@[simp]
theorem curveFlow_self {S : MovingCurveSystem} {t : ℝ} {ϱ : E2} (h : ϱ ∈ curve S t) :
    curveFlow S t t ϱ = ϱ := by
  simp [curveFlow_def, h]

@[simp]
theorem curveFlow_paramCurve (S : MovingCurveSystem) (θ t s : ℝ) :
    curveFlow S θ t (paramCurve S t s) = paramCurve S θ s := by
  rw [curveFlow_def, refPreimage_paramCurve, paramCurve_def]

theorem curveFlow_trans {S : MovingCurveSystem} {θ₁ θ₂ t : ℝ} {ϱ : E2} (h : ϱ ∈ curve S t) :
    curveFlow S θ₂ θ₁ (curveFlow S θ₁ t ϱ) = curveFlow S θ₂ t ϱ := by
  rw [curveFlow_def, curveFlow_def, curveFlow_def,
    refPreimage_eq_of_mem (refPreimage_mem_refCurve h)]

/-- Lagrangian velocity along parameter `s`: `∂_t γ_t(s)`. -/
noncomputable def curveVelOnParam (S : MovingCurveSystem) (s t : ℝ) : E2 :=
  deriv (fun θ ↦ paramCurve S θ s) t

/-- Lagrangian acceleration along parameter `s`: `∂_t² γ_t(s)`. -/
noncomputable def curveAccelOnParam (S : MovingCurveSystem) (s t : ℝ) : E2 :=
  deriv (fun θ ↦ curveVelOnParam S s θ) t

/-- Eulerian curve velocity `V(ϱ, t)` (`def.velacc`, `tech.tex` line 177). -/
noncomputable def curveVel (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : E2 :=
  deriv (fun θ ↦ S.Phi (refPreimage S ϱ t) θ) t

theorem curveVel_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    curveVel S ϱ t = deriv (fun θ ↦ S.Phi (refPreimage S ϱ t) θ) t := by rfl

/-- Eulerian curve acceleration `A(ϱ, t)` (`def.velacc`, `tech.tex` line 177). -/
noncomputable def curveAccel (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : E2 :=
  deriv (fun θ ↦ deriv (fun u ↦ S.Phi (refPreimage S ϱ t) u) θ) t

theorem curveAccel_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    curveAccel S ϱ t = deriv (fun θ ↦ deriv (fun u ↦ S.Phi (refPreimage S ϱ t) u) θ) t := by rfl

@[simp]
theorem curveVel_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    curveVel S (paramCurve S t s) t = curveVelOnParam S s t := by
  rw [curveVel, curveVelOnParam, refPreimage_paramCurve]
  rfl

@[simp]
theorem curveAccel_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    curveAccel S (paramCurve S t s) t = curveAccelOnParam S s t := by
  rw [curveAccel, curveAccelOnParam, refPreimage_paramCurve]
  rfl

theorem hasDerivAt_curveFlow {S : MovingCurveSystem} {t θ : ℝ} {ϱ : E2} (h : ϱ ∈ curve S t) :
    HasDerivAt (fun u ↦ curveFlow S u t ϱ) (curveVel S (curveFlow S θ t ϱ) θ) θ := by
  have hΦon : ContDiffOn ℝ 3 (fun u : ℝ ↦ S.Phi (refPreimage S ϱ t) u) Set.univ :=
    S.contDiffOn_Phi.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦
      ⟨S.refCurve_subset_Ostar (refPreimage_mem_refCurve h), trivial⟩
  have hdiff : DifferentiableAt ℝ (fun u ↦ S.Phi (refPreimage S ϱ t) u) θ :=
    (hΦon.contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt (by decide)
  have href : refPreimage S (curveFlow S θ t ϱ) θ = refPreimage S ϱ t :=
    refPreimage_eq_of_mem (refPreimage_mem_refCurve h)
  rw [curveVel, href]
  simpa [curveFlow_def] using hdiff.hasDerivAt

/-- Uniform boundedness of `Φ`, its `1..3` Fréchet derivatives, and `(Φ_q')⁻¹` on
`O_* × [0, ∞)` (`ass.obs1`, `tech.tex` line 184). -/
def SatisfiesDerivativeBounds (S : MovingCurveSystem) : Prop :=
  (∃ C₀ : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t → ‖S.Phi q t‖ ≤ C₀) ∧
  (∀ k ∈ ({1, 2, 3} : Set ℕ), ∃ Ck : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t →
    ‖iteratedFDeriv ℝ k (Function.uncurry S.Phi) (q, t)‖ ≤ Ck) ∧
  (∃ Cinv : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t →
    ‖(fderiv ℝ (fun q' ↦ S.Phi q' t) q).inverse‖ ≤ Cinv)

theorem satisfiesDerivativeBounds_def (S : MovingCurveSystem) :
    SatisfiesDerivativeBounds S ↔
      (∃ C₀ : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t → ‖S.Phi q t‖ ≤ C₀) ∧
      (∀ k ∈ ({1, 2, 3} : Set ℕ), ∃ Ck : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t →
        ‖iteratedFDeriv ℝ k (Function.uncurry S.Phi) (q, t)‖ ≤ Ck) ∧
      (∃ Cinv : ℝ, ∀ q ∈ S.Ostar, ∀ t : ℝ, 0 ≤ t →
        ‖(fderiv ℝ (fun q' ↦ S.Phi q' t) q).inverse‖ ≤ Cinv) := Iff.rfl

/-- Under `ass.obs1`, the curve velocity `V(ϱ, t)` is uniformly bounded on `Γ(t)` for `t ≥ 0`. -/
theorem bounded_curveVel_of_bounds {S : MovingCurveSystem} (hB : SatisfiesDerivativeBounds S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ∀ ϱ ∈ curve S t, ‖curveVel S ϱ t‖ ≤ M := by
  obtain ⟨C₁, hC₁⟩ := hB.2.1 1 (by simp)
  refine ⟨max C₁ 0, le_max_right _ _, fun t ht ϱ hϱ ↦ ?_⟩
  set q := refPreimage S ϱ t
  have hq : q ∈ S.Ostar := S.refCurve_subset_Ostar (refPreimage_mem_refCurve hϱ)
  have hΦ : DifferentiableAt ℝ (Function.uncurry S.Phi) (q, t) :=
    (S.contDiffOn_Phi.contDiffAt ((S.isOpen_Ostar.prod isOpen_univ).mem_nhds
      ⟨hq, trivial⟩)).differentiableAt (by decide)
  have hline : HasDerivAt (fun θ : ℝ ↦ (q, θ)) ((0 : E2), (1 : ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
  have hv : curveVel S ϱ t = fderiv ℝ (Function.uncurry S.Phi) (q, t) ((0 : E2), (1 : ℝ)) :=
    (hΦ.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hnorm1 : ‖((0 : E2), (1 : ℝ))‖ = (1 : ℝ) := by simp [Prod.norm_def]
  calc ‖curveVel S ϱ t‖
      = ‖fderiv ℝ (Function.uncurry S.Phi) (q, t) ((0 : E2), (1 : ℝ))‖ := by rw [hv]
    _ ≤ ‖fderiv ℝ (Function.uncurry S.Phi) (q, t)‖ * ‖((0 : E2), (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 1 (Function.uncurry S.Phi) (q, t)‖ := by
        rw [hnorm1, mul_one, norm_iteratedFDeriv_one]
    _ ≤ C₁ := hC₁ q hq t ht
    _ ≤ max C₁ 0 := le_max_left _ _

/-! ### Distances, Projection, Frenet Frame, Curvature, and Operational Zone -/

/-- Unsigned Euclidean distance `\ddd(r, t)` from `r` to `Γ(t)`. -/
noncomputable def unsignedDist (S : MovingCurveSystem) (r : E2) (t : ℝ) : ℝ :=
  Metric.infDist r (curve S t)

theorem unsignedDist_def (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    unsignedDist S r t = Metric.infDist r (curve S t) := by rfl

theorem unsignedDist_nonneg (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    0 ≤ unsignedDist S r t := Metric.infDist_nonneg

@[simp]
theorem unsignedDist_eq_zero_iff {S : MovingCurveSystem} {r : E2} {t : ℝ} :
    unsignedDist S r t = 0 ↔ r ∈ curve S t := by
  rw [unsignedDist_def]
  simpa [(isClosed_curve S t).closure_eq] using
    ((isClosed_curve S t).mem_iff_infDist_zero (nonempty_curve S t)).symm

/-- Signed distance `d(r, t)`: negative inside `Γ(t)`, positive outside, `0` on `Γ(t)`. -/
noncomputable def signedDist (S : MovingCurveSystem) (r : E2) (t : ℝ) : ℝ := by
  classical
  exact if e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) then
    -unsignedDist S r t
  else unsignedDist S r t

theorem signedDist_def (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    signedDist S r t = by
      classical
      exact if e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) then
        -unsignedDist S r t
      else unsignedDist S r t := by rfl

@[simp]
theorem abs_signedDist_eq_unsignedDist (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    |signedDist S r t| = unsignedDist S r t := by
  classical
  rw [signedDist_def]
  split_ifs <;> simp [abs_of_nonneg (unsignedDist_nonneg S r t)]

theorem signedDist_neg_of_mem_inside {S : MovingCurveSystem} {r : E2} {t : ℝ}
    (hr : e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t)) :
    signedDist S r t < 0 := by
  classical
  have hnot : r ∉ curve S t := fun h ↦
    (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left hr ⟨r, h, rfl⟩
  have hpos : 0 < unsignedDist S r t :=
    lt_of_le_of_ne (unsignedDist_nonneg S r t) (Ne.symm (mt unsignedDist_eq_zero_iff.mp hnot))
  rw [signedDist_def]; split_ifs
  exact neg_lt_zero.mpr hpos

theorem signedDist_pos_of_mem_outside {S : MovingCurveSystem} {r : E2} {t : ℝ}
    (hr : e2ToComplex r ∈ TauCeti.jordanOutside (e2ToComplex '' curve S t)) :
    0 < signedDist S r t := by
  classical
  have hnot_in : e2ToComplex r ∉ TauCeti.jordanInside (e2ToComplex '' curve S t) :=
    (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right hr
  have hnot : r ∉ curve S t := fun h ↦
    Set.disjoint_left.mp (TauCeti.disjoint_self_jordanOutside (e2ToComplex '' curve S t))
      ⟨r, h, rfl⟩ hr
  have hpos : 0 < unsignedDist S r t :=
    lt_of_le_of_ne (unsignedDist_nonneg S r t) (Ne.symm (mt unsignedDist_eq_zero_iff.mp hnot))
  rw [signedDist_def]; split_ifs
  exact hpos

@[simp]
theorem signedDist_eq_zero_iff {S : MovingCurveSystem} {r : E2} {t : ℝ} :
    signedDist S r t = 0 ↔ r ∈ curve S t := by
  rw [← abs_eq_zero, abs_signedDist_eq_unsignedDist, unsignedDist_eq_zero_iff]

@[simp]
theorem signedDist_lt_zero_iff {S : MovingCurveSystem} {r : E2} {t : ℝ} :
    signedDist S r t < 0 ↔ e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) := by
  classical
  refine ⟨fun h ↦ ?_, signedDist_neg_of_mem_inside⟩
  by_contra hnot
  have hge : 0 ≤ signedDist S r t := by
    rw [signedDist_def]; split_ifs
    exact unsignedDist_nonneg S r t
  exact not_le_of_gt h hge

@[simp]
theorem signedDist_gt_zero_iff {S : MovingCurveSystem} {r : E2} {t : ℝ} :
    0 < signedDist S r t ↔ e2ToComplex r ∈ TauCeti.jordanOutside (e2ToComplex '' curve S t) := by
  refine ⟨fun h ↦ ?_, signedDist_pos_of_mem_outside⟩
  have htri : e2ToComplex r ∈ TauCeti.jordanInside (e2ToComplex '' curve S t) ∪
      (e2ToComplex '' curve S t) ∪ TauCeti.jordanOutside (e2ToComplex '' curve S t) := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  rcases htri with (hIn | hOn) | hOut
  · exact (not_lt_of_gt h (signedDist_neg_of_mem_inside hIn)).elim
  · obtain ⟨r', hr', heq⟩ := hOn
    exact (ne_of_gt h (signedDist_eq_zero_iff.mpr (e2ToComplex.injective heq ▸ hr'))).elim
  · exact hOut

/-- Nearest-point projection `π(r, t)` of `r` onto `Γ(t)`. -/
noncomputable def curveProj (S : MovingCurveSystem) (r : E2) (t : ℝ) : E2 :=
  Metric.nearestPointProj (curve S t) r

theorem curveProj_def (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    curveProj S r t = Metric.nearestPointProj (curve S t) r := by rfl

theorem metricProjSet_curve_nonempty (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    (Metric.metricProjSet (curve S t) r).Nonempty :=
  Metric.metricProjSet_nonempty (nonempty_curve S t) (isClosed_curve S t) r

theorem curveProj_mem_curve (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    curveProj S r t ∈ curve S t :=
  Metric.nearestPointProj_mem (metricProjSet_curve_nonempty S r t)

theorem dist_curveProj_eq_unsignedDist (S : MovingCurveSystem) (r : E2) (t : ℝ) :
    dist r (curveProj S r t) = unsignedDist S r t :=
  Metric.dist_nearestPointProj (metricProjSet_curve_nonempty S r t)

@[simp]
theorem curveProj_of_mem {S : MovingCurveSystem} {r : E2} {t : ℝ} (h : r ∈ curve S t) :
    curveProj S r t = r :=
  Metric.nearestPointProj_of_mem h

/-- Counterclockwise unit tangent along `paramCurve S t`. -/
noncomputable def unitTangentParam (S : MovingCurveSystem) (t s : ℝ) : E2 :=
  curveParamBeta S • EuclideanGeometry.planarUnitTangent (paramCurve S t) s

/-- Inward unit normal `rot90 τ` along `paramCurve S t`. -/
noncomputable def unitNormalParam (S : MovingCurveSystem) (t s : ℝ) : E2 :=
  EuclideanGeometry.rot90 (unitTangentParam S t s)

/-- Orientation-normalized signed curvature along `paramCurve S t`. -/
noncomputable def signedCurvParam (S : MovingCurveSystem) (t s : ℝ) : ℝ :=
  curveParamBeta S * EuclideanGeometry.planarSignedCurvature (paramCurve S t) s

theorem unitTangentParam_def (S : MovingCurveSystem) (t s : ℝ) :
    unitTangentParam S t s =
      curveParamBeta S • EuclideanGeometry.planarUnitTangent (paramCurve S t) s := by rfl

theorem signedCurvParam_def (S : MovingCurveSystem) (t s : ℝ) :
    signedCurvParam S t s =
      curveParamBeta S * EuclideanGeometry.planarSignedCurvature (paramCurve S t) s := by rfl

@[simp]
theorem norm_unitTangentParam (S : MovingCurveSystem) (t s : ℝ) :
    ‖unitTangentParam S t s‖ = 1 := by
  rw [unitTangentParam, norm_smul, Real.norm_eq_abs, abs_curveParamBeta, one_mul,
    EuclideanGeometry.norm_planarUnitTangent (deriv_paramCurve_ne_zero S t s)]

@[simp]
theorem norm_unitNormalParam (S : MovingCurveSystem) (t s : ℝ) :
    ‖unitNormalParam S t s‖ = 1 := by
  rw [unitNormalParam, EuclideanGeometry.norm_rot90, norm_unitTangentParam]

@[simp]
theorem inner_unitTangentParam_unitNormalParam (S : MovingCurveSystem) (t s : ℝ) :
    ⟪unitTangentParam S t s, unitNormalParam S t s⟫_ℝ = 0 :=
  EuclideanGeometry.inner_self_rot90 _

theorem unitTangentParam_periodic (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (unitTangentParam S t) S.P := fun s ↦ by
  simp only [unitTangentParam, EuclideanGeometry.planarUnitTangent_def,
    periodic_deriv_paramCurve S t s]

theorem unitNormalParam_periodic (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (unitNormalParam S t) S.P := fun s ↦ by
  simp only [unitNormalParam, unitTangentParam_periodic S t s]

theorem signedCurvParam_periodic (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (signedCurvParam S t) S.P := fun s ↦ by
  have hd2 : Function.Periodic (deriv (deriv (paramCurve S t))) S.P := fun u ↦ by
    rw [← deriv_comp_add_const (deriv (paramCurve S t)) S.P u,
      show (fun x ↦ deriv (paramCurve S t) (x + S.P)) = deriv (paramCurve S t) from
        funext (periodic_deriv_paramCurve S t)]
  simp [signedCurvParam, EuclideanGeometry.planarSignedCurvature_def,
    periodic_deriv_paramCurve S t s, hd2 s]

/-- First Frenet–Serret equation along `paramCurve S t`. -/
theorem hasDerivAt_unitTangentParam (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (unitTangentParam S t)
      ((curveParamBeta S * ‖deriv (paramCurve S t) s‖ * signedCurvParam S t s) •
        unitNormalParam S t s) s := by
  have hpl := EuclideanGeometry.hasDerivAt_planarUnitTangent
    ((contDiff_paramCurve_apply S t).contDiffAt.of_le (by decide))
    (deriv_paramCurve_ne_zero S t s)
  have hfun : unitTangentParam S t =
      fun x ↦ curveParamBeta S • EuclideanGeometry.planarUnitTangent (paramCurve S t) x :=
    funext fun _ ↦ rfl
  rw [hfun]
  refine (hpl.const_smul (curveParamBeta S)).congr_deriv ?_
  rw [unitNormalParam, unitTangentParam, EuclideanGeometry.planarUnitNormal_def,
    EuclideanGeometry.rot90_smul, smul_smul, smul_smul, signedCurvParam]
  congr 1
  rw [← mul_assoc, ← mul_assoc, mul_right_comm (curveParamBeta S) _ (curveParamBeta S),
    curveParamBeta_mul_self, one_mul]
  ring

/-- Second Frenet–Serret equation along `paramCurve S t`. -/
theorem hasDerivAt_unitNormalParam (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (unitNormalParam S t)
      (-(curveParamBeta S * ‖deriv (paramCurve S t) s‖ * signedCurvParam S t s) •
        unitTangentParam S t s) s := by
  have hfun : (⇑EuclideanGeometry.rot90CLM ∘ unitTangentParam S t) = unitNormalParam S t :=
    funext fun u ↦ by simp [unitNormalParam]
  rw [← hfun]
  simpa only [EuclideanGeometry.rot90CLM_apply, unitNormalParam, EuclideanGeometry.rot90_smul,
    EuclideanGeometry.rot90_rot90, smul_neg, neg_smul] using
    EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitTangentParam S t s)

/-- Moving along `+unitNormalParam` enters `jordanInside (Γ(t))` and moving along
`-unitNormalParam` enters `jordanOutside (Γ(t))`. -/
theorem eventually_mem_jordanInside_unitNormalParam (S : MovingCurveSystem) (t s : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      e2ToComplex (paramCurve S t s + h • unitNormalParam S t s) ∈
        TauCeti.jordanInside (e2ToComplex '' curve S t) ∧
      e2ToComplex (paramCurve S t s - h • unitNormalParam S t s) ∈
        TauCeti.jordanOutside (e2ToComplex '' curve S t) := by
  let F : ℝ → ℝ → ℂ := fun θ u ↦ e2ToComplex (paramCurve S t (u + θ * (s - S.P / 2)))
  have hcont : Continuous (Function.uncurry F) :=
    e2ToComplex.continuous.comp ((contDiff_paramCurve_apply S t).continuous.comp
      (continuous_snd.add (continuous_fst.mul continuous_const)))
  have hac : ∀ θ, AbsolutelyContinuousOnInterval (F θ) 0 S.P := fun θ ↦
    (((e2ToComplex.toContinuousLinearMap.contDiff.comp ((contDiff_paramCurve_apply S t).comp
      (contDiff_id.add contDiff_const))).of_le
        (by decide)).contDiffOn).absolutelyContinuousOnInterval
  have hclosed : ∀ θ, F θ 0 = F θ S.P := fun θ ↦ by
    simp [F, zero_add, add_comm S.P, periodic_paramCurve S t (θ * (s - S.P / 2))]
  have hinj : ∀ θ, Set.InjOn (F θ) (Set.Ico 0 S.P) := fun θ a ha b hb hab ↦ by
    have h1 := e2ToComplex.injective hab
    set d := θ * (s - S.P / 2)
    obtain ⟨hsa, heqa⟩ := paramCurve_shift_floor S t (a + d)
    obtain ⟨hsb, heqb⟩ := paramCurve_shift_floor S t (b + d)
    have hinj' := injOn_paramCurve S t hsa hsb (heqa.trans (h1.trans heqb.symm))
    have hdiff : ((⌊(a + d) / S.P⌋ : ℝ) - ⌊(b + d) / S.P⌋) * S.P = a - b := by
      dsimp only [d] at hinj' ⊢; linarith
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
    rw [hcz, zero_mul] at hdiff
    linarith
  have hjord : TauCeti.Contour.jordanSign (F 1) 0 S.P = orientSign S :=
    (jordanSign_homotopy_eq hcont hac hclosed hinj 1).trans <| by
      simpa [F] using jordanSign_paramCurve_eq S t
  have himg : F 1 '' uIcc 0 S.P = e2ToComplex '' curve S t := by
    rw [uIcc_of_le S.hP.le, curve_eq_image_Icc S t, image_image]
    ext z; simp only [mem_image, F, one_mul]
    constructor
    · rintro ⟨u, -, rfl⟩
      obtain ⟨hu', heq⟩ := paramCurve_shift_floor S t (u + (s - S.P / 2))
      exact ⟨_, Ico_subset_Icc_self hu', congrArg e2ToComplex heq⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hv, _⟩ := paramCurve_shift_floor S t (u - (s - S.P / 2))
      refine ⟨_, Ico_subset_Icc_self hv, congrArg e2ToComplex ?_⟩
      rw [sub_add_eq_add_sub, sub_add_cancel]
      simpa [sub_eq_add_neg, zsmul_eq_mul] using
        (periodic_paramCurve S t).sub_zsmul_eq (x := u) ⌊(u - (s - S.P / 2)) / S.P⌋
  have hd : HasDerivAt (F 1) (e2ToComplex (deriv (paramCurve S t) s)) (S.P / 2) := by
    have hγ := ((contDiff_paramCurve_apply S t).differentiable (by decide) s).hasDerivAt
    have harg : HasDerivAt (fun u ↦ u + 1 * (s - S.P / 2)) 1 (S.P / 2) := by
      simpa using (hasDerivAt_id (S.P / 2)).add_const (1 * (s - S.P / 2))
    have heq : S.P / 2 + 1 * (s - S.P / 2) = s := by ring
    have hγ' : HasDerivAt (paramCurve S t) (deriv (paramCurve S t) s)
        (S.P / 2 + 1 * (s - S.P / 2)) := heq.symm ▸ hγ
    have hc := hγ'.scomp (S.P / 2) harg
    rw [one_smul] at hc
    exact hasDerivAt_e2ToComplex_comp hc
  have hv_ne : e2ToComplex (deriv (paramCurve S t) s) ≠ 0 := fun h0 ↦
    deriv_paramCurve_ne_zero S t s (e2ToComplex.injective (h0.trans (map_zero _).symm))
  have hev := (hac 1).eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
    (hclosed 1) (hinj 1) ⟨by linarith [S.hP], by linarith [S.hP]⟩ hd hv_ne
  rw [himg, hjord] at hev
  have hspeed : 0 < ‖deriv (paramCurve S t) s‖ := norm_pos_iff.mpr (deriv_paramCurve_ne_zero S t s)
  have htend : Tendsto (fun h : ℝ ↦ h * ‖deriv (paramCurve S t) s‖⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ mul_pos hh (inv_pos.mpr hspeed)⟩
    have hc0 : ContinuousAt (fun h : ℝ ↦ h * ‖deriv (paramCurve S t) s‖⁻¹) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
  refine (htend.eventually hev).mono fun h hh ↦ ?_
  have hF0 : F 1 (S.P / 2) = e2ToComplex (paramCurve S t s) := by simp [F]
  have hvec : (h * ‖deriv (paramCurve S t) s‖⁻¹) •
      ((orientSign S : ℝ) • (Complex.I * e2ToComplex (deriv (paramCurve S t) s))) =
      e2ToComplex (h • unitNormalParam S t s) := by
    simp only [unitNormalParam, unitTangentParam, EuclideanGeometry.rot90_smul,
      EuclideanGeometry.planarUnitTangent_def, map_smul, e2ToComplex_rot90,
      curveParamBeta_def, smul_smul]
    congr 1; ring
  refine ⟨TauCeti.mem_jordanInside_iff.mpr ?_, TauCeti.mem_jordanOutside_iff.mpr ?_⟩
  · have h1 := hh.1; rwa [hF0, hvec, ← map_add] at h1
  · have h2 := hh.2; rwa [hF0, hvec, ← map_sub] at h2

/-- Counterclockwise unit tangent `τ(ϱ, t)` at `ϱ ∈ Γ(t)`. -/
noncomputable def unitTangent (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : E2 :=
  unitTangentParam S t (paramPreimage S ϱ t)

/-- Inward unit normal `n(ϱ, t) = τ(ϱ, t)^⊥` at `ϱ ∈ Γ(t)`. -/
noncomputable def unitNormal (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : E2 :=
  unitNormalParam S t (paramPreimage S ϱ t)

/-- Signed curvature `κ(ϱ, t)` at `ϱ ∈ Γ(t)`. -/
noncomputable def signedCurv (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ :=
  signedCurvParam S t (paramPreimage S ϱ t)

@[simp]
theorem unitTangent_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    unitTangent S (paramCurve S t s) t = unitTangentParam S t s := by
  rw [unitTangent, paramPreimage_paramCurve_mod]
  simpa [sub_eq_add_neg, zsmul_eq_mul] using
    (unitTangentParam_periodic S t).sub_zsmul_eq (x := s) ⌊s / S.P⌋

@[simp]
theorem unitNormal_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    unitNormal S (paramCurve S t s) t = unitNormalParam S t s := by
  simp [unitNormal, unitNormalParam, ← unitTangent_paramCurve S t s, unitTangent]

@[simp]
theorem signedCurv_paramCurve (S : MovingCurveSystem) (t s : ℝ) :
    signedCurv S (paramCurve S t s) t = signedCurvParam S t s := by
  rw [signedCurv, paramPreimage_paramCurve_mod]
  simpa [sub_eq_add_neg, zsmul_eq_mul] using
    (signedCurvParam_periodic S t).sub_zsmul_eq (x := s) ⌊s / S.P⌋

@[simp]
theorem norm_unitTangent (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    ‖unitTangent S ϱ t‖ = 1 := norm_unitTangentParam S t _

@[simp]
theorem norm_unitNormal (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    ‖unitNormal S ϱ t‖ = 1 := norm_unitNormalParam S t _

@[simp]
theorem inner_unitTangent_unitNormal (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    ⟪unitTangent S ϱ t, unitNormal S ϱ t⟫_ℝ = 0 :=
  inner_unitTangentParam_unitNormalParam S t _

@[simp]
theorem inner_unitNormal_unitTangent (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    ⟪unitNormal S ϱ t, unitTangent S ϱ t⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_unitTangent_unitNormal]

/-- Arc-length derivative `f'_ϱ(ϱ, t)` along counterclockwise `Γ(t)` (`tech.tex` line 259). -/
noncomputable def arcDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : MovingCurveSystem) (f : E2 → F) (ϱ : E2) (t : ℝ) : F :=
  let s := paramPreimage S ϱ t
  (curveParamBeta S * ‖deriv (paramCurve S t) s‖)⁻¹ •
    deriv (fun u ↦ f (paramCurve S t u)) s

theorem arcDeriv_paramCurve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : MovingCurveSystem) (f : E2 → F) (t s : ℝ) :
    arcDeriv S f (paramCurve S t s) t =
      (curveParamBeta S * ‖deriv (paramCurve S t) s‖)⁻¹ •
        deriv (fun u ↦ f (paramCurve S t u)) s := by
  have hfper : Function.Periodic (deriv (fun u ↦ f (paramCurve S t u))) S.P := fun u ↦ by
    rw [← deriv_comp_add_const (fun x ↦ f (paramCurve S t x)) S.P u,
      show (fun x ↦ f (paramCurve S t (x + S.P))) = fun x ↦ f (paramCurve S t x) from
        funext fun x ↦ by rw [periodic_paramCurve S t x]]
  dsimp only [arcDeriv]
  rw [paramPreimage_paramCurve_mod]
  have h1 := (periodic_deriv_paramCurve S t).sub_zsmul_eq (x := s) ⌊s / S.P⌋
  have h2 := hfper.sub_zsmul_eq (x := s) ⌊s / S.P⌋
  simp only [sub_eq_add_neg, zsmul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]

/-- Pointwise Frenet–Serret equation `τ'_ϱ = κ n` on `Γ(t)`. -/
theorem arcDeriv_unitTangent {S : MovingCurveSystem} {ϱ : E2} {t : ℝ} (h : ϱ ∈ curve S t) :
    arcDeriv S (fun q ↦ unitTangent S q t) ϱ t = signedCurv S ϱ t • unitNormal S ϱ t := by
  rw [← paramCurve_paramPreimage h, arcDeriv_paramCurve, signedCurv_paramCurve,
    unitNormal_paramCurve]
  have hfun : (fun u ↦ unitTangent S (paramCurve S t u) t) = unitTangentParam S t :=
    funext (unitTangent_paramCurve S t)
  rw [hfun, (hasDerivAt_unitTangentParam S t _).deriv, smul_smul]
  have hne : curveParamBeta S * ‖deriv (paramCurve S t) (paramPreimage S ϱ t)‖ ≠ 0 :=
    mul_ne_zero (curveParamBeta_ne_zero S)
      (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t _))
  congr 1; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Pointwise Frenet–Serret equation `n'_ϱ = -κ τ` on `Γ(t)`. -/
theorem arcDeriv_unitNormal {S : MovingCurveSystem} {ϱ : E2} {t : ℝ} (h : ϱ ∈ curve S t) :
    arcDeriv S (fun q ↦ unitNormal S q t) ϱ t = -(signedCurv S ϱ t) • unitTangent S ϱ t := by
  rw [← paramCurve_paramPreimage h, arcDeriv_paramCurve, signedCurv_paramCurve,
    unitTangent_paramCurve]
  have hfun : (fun u ↦ unitNormal S (paramCurve S t u) t) = unitNormalParam S t :=
    funext (unitNormal_paramCurve S t)
  rw [hfun, (hasDerivAt_unitNormalParam S t _).deriv, smul_smul]
  have hne : curveParamBeta S * ‖deriv (paramCurve S t) (paramPreimage S ϱ t)‖ ≠ 0 :=
    mul_ne_zero (curveParamBeta_ne_zero S)
      (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t _))
  congr 1; rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Angular velocity `ω(ϱ, t)` of the curve tangent (`def.omega`, `tech.tex` line 235). -/
noncomputable def angularVel (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ :=
  ⟪deriv (fun θ ↦ unitTangent S (curveProj S ϱ (t + θ)) (t + θ)) 0, unitNormal S ϱ t⟫_ℝ

theorem angularVel_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    angularVel S ϱ t =
      ⟪deriv (fun θ ↦ unitTangent S (curveProj S ϱ (t + θ)) (t + θ)) 0, unitNormal S ϱ t⟫_ℝ := by
  rfl

/-- Angular acceleration `ε(ϱ, t)` (`def.eps`, `tech.tex` line 240). -/
noncomputable def angularAccel (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ :=
  deriv (fun θ ↦ angularVel S (curveProj S ϱ (t + θ)) (t + θ)) 0

theorem angularAccel_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    angularAccel S ϱ t =
      deriv (fun θ ↦ angularVel S (curveProj S ϱ (t + θ)) (t + θ)) 0 := by rfl

/-- Rate of change of curvature `℘(ϱ, t)` (`tech.tex` line 245). -/
noncomputable def curvRate (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ :=
  deriv (fun θ ↦ signedCurv S (curveProj S ϱ (t + θ)) (t + θ)) 0

theorem curvRate_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    curvRate S ϱ t =
      deriv (fun θ ↦ signedCurv S (curveProj S ϱ (t + θ)) (t + θ)) 0 := by rfl

/-- Counterclockwise signed arc length `L_t` between parameter values `s₁` and `s₂`. -/
noncomputable def arcLengthOnParam (S : MovingCurveSystem) (t s₁ s₂ : ℝ) : ℝ :=
  curveParamBeta S * ∫ u in s₁..s₂, ‖deriv (paramCurve S t) u‖

theorem arcLengthOnParam_def (S : MovingCurveSystem) (t s₁ s₂ : ℝ) :
    arcLengthOnParam S t s₁ s₂ =
      curveParamBeta S * ∫ u in s₁..s₂, ‖deriv (paramCurve S t) u‖ := by rfl

theorem arcLengthOnParam_symm (S : MovingCurveSystem) (t s₁ s₂ : ℝ) :
    arcLengthOnParam S t s₂ s₁ = -arcLengthOnParam S t s₁ s₂ := by
  rw [arcLengthOnParam, arcLengthOnParam, intervalIntegral.integral_symm, mul_neg]

theorem arcLengthOnParam_add (S : MovingCurveSystem) (t s₁ s₂ s₃ : ℝ) :
    arcLengthOnParam S t s₁ s₂ + arcLengthOnParam S t s₂ s₃ = arcLengthOnParam S t s₁ s₃ := by
  have hc : Continuous (fun u ↦ ‖deriv (paramCurve S t) u‖) :=
    ((contDiff_paramCurve_apply S t).continuous_deriv (by decide)).norm
  rw [arcLengthOnParam, arcLengthOnParam, arcLengthOnParam, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable s₁ s₂) (hc.intervalIntegrable s₂ s₃)]

private lemma existsUnique_arcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) :
    ∃! s : ℝ, arcLengthOnParam S t s₀ s = δ := by
  let g : ℝ → ℝ := fun u ↦ ‖deriv (paramCurve S t) u‖
  have hg_cont : Continuous g := ((contDiff_paramCurve_apply S t).continuous_deriv (by decide)).norm
  have hg_pos : ∀ u, 0 < g u := fun u ↦ norm_pos_iff.mpr (deriv_paramCurve_ne_zero S t u)
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr S.hP.le⟩
    hg_cont.continuousOn
  set m : ℝ := g u₀
  have hm_pos : 0 < m := hg_pos u₀
  have hm_le : ∀ u, m ≤ g u := fun u ↦ by
    have hper : g (u - (⌊u / S.P⌋ : ℝ) * S.P) = g u := by
      simpa [g, sub_eq_add_neg, zsmul_eq_mul] using
        congrArg norm ((periodic_deriv_paramCurve S t).sub_zsmul_eq (x := u) ⌊u / S.P⌋)
    exact hper ▸ hu₀ (Ico_subset_Icc_self (shift_floor_Ico S u))
  let I : ℝ → ℝ := fun s ↦ ∫ u in s₀..s, g u
  have hI_deriv : ∀ s, HasDerivAt I (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable s₀ s)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hI_strict : StrictMono I :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hI_deriv s).deriv]; exact hg_pos s
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  set δ' : ℝ := curveParamBeta S * δ
  set a : ℝ := min s₀ (s₀ + (δ' - 1) / m)
  set b : ℝ := max s₀ (s₀ + (δ' + 1) / m)
  have ha_le_s₀ : a ≤ s₀ := min_le_left _ _
  have hs₀_le_b : s₀ ≤ b := le_max_left _ _
  have hIa : I a ≤ δ' := by
    have hint : ∫ _ in a..s₀, m ≤ ∫ u in a..s₀, g u :=
      intervalIntegral.integral_mono_on ha_le_s₀ (continuous_const.intervalIntegrable a s₀)
        (hg_cont.intervalIntegrable a s₀) fun u _ ↦ hm_le u
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm s₀ a] at hint
    have ha2 : a ≤ s₀ + (δ' - 1) / m := min_le_right _ _
    have hmul : 1 - δ' ≤ (s₀ - a) * m := by
      have : (1 - δ') / m ≤ s₀ - a := by
        rw [show (1 - δ') / m = -((δ' - 1) / m) by ring]; linarith
      calc 1 - δ' = ((1 - δ') / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (s₀ - a) * m := mul_le_mul_of_nonneg_right this hm_pos.le
    change (s₀ - a) * m ≤ -I a at hint
    linarith
  have hIb : δ' ≤ I b := by
    have hint : ∫ _ in s₀..b, m ≤ ∫ u in s₀..b, g u :=
      intervalIntegral.integral_mono_on hs₀_le_b (continuous_const.intervalIntegrable s₀ b)
        (hg_cont.intervalIntegrable s₀ b) fun u _ ↦ hm_le u
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hb2 : s₀ + (δ' + 1) / m ≤ b := le_max_right _ _
    have hmul : δ' + 1 ≤ (b - s₀) * m := by
      have : (δ' + 1) / m ≤ b - s₀ := by linarith
      calc δ' + 1 = ((δ' + 1) / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (b - s₀) * m := mul_le_mul_of_nonneg_right this hm_pos.le
    change (b - s₀) * m ≤ I b at hint
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (ha_le_s₀.trans hs₀_le_b) hI_cont.continuousOn
    ⟨hIa, hIb⟩
  refine ⟨s, ?_, fun s' hs' ↦ hI_strict.injective ?_⟩
  · change curveParamBeta S * I s = δ
    rw [hs, ← mul_assoc, curveParamBeta_mul_self, one_mul]
  · rw [hs]
    have h1 : curveParamBeta S * I s' = δ := hs'
    calc I s' = (curveParamBeta S * curveParamBeta S) * I s' := by
            rw [curveParamBeta_mul_self, one_mul]
      _ = curveParamBeta S * (curveParamBeta S * I s') := by ring
      _ = δ' := by rw [h1]

/-- Unique parameter `u(δ)` satisfying `arcLengthOnParam S t s₀ u = δ`. -/
noncomputable def arcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) : ℝ :=
  (existsUnique_arcParamOfLength S t s₀ δ).choose

@[simp]
theorem arcLengthOnParam_arcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) :
    arcLengthOnParam S t s₀ (arcParamOfLength S t s₀ δ) = δ :=
  (existsUnique_arcParamOfLength S t s₀ δ).choose_spec.1

@[simp]
theorem arcParamOfLength_arcLengthOnParam (S : MovingCurveSystem) (t s₀ s : ℝ) :
    arcParamOfLength S t s₀ (arcLengthOnParam S t s₀ s) = s :=
  ((existsUnique_arcParamOfLength S t s₀ (arcLengthOnParam S t s₀ s)).choose_spec.2 s rfl).symm

theorem neBot_stretchRate_filter (t : ℝ) :
    (𝓝[{p : ℝ × ℝ | p.1 ≠ t ∧ p.2 ≠ 0}] (t, 0)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t + ε / 2, ε / 2), ⟨by linarith, by linarith⟩, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp [abs_of_pos (half_pos hε), half_lt_self hε]

/-- Rate of stretch `ς(ϱ, t)` of the dynamic curve (`def.rstretch`, `tech.tex` line 255). -/
noncomputable def stretchRate (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) : ℝ :=
  let s₀ := paramPreimage S ϱ t
  Filter.limUnder (𝓝[{p : ℝ × ℝ | p.1 ≠ t ∧ p.2 ≠ 0}] (t, 0)) fun p : ℝ × ℝ ↦
    (arcLengthOnParam S p.1 s₀ (arcParamOfLength S t s₀ p.2) - p.2) / ((p.1 - t) * p.2)

theorem stretchRate_def (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    stretchRate S ϱ t =
      let s₀ := paramPreimage S ϱ t
      Filter.limUnder (𝓝[{p : ℝ × ℝ | p.1 ≠ t ∧ p.2 ≠ 0}] (t, 0)) fun p : ℝ × ℝ ↦
        (arcLengthOnParam S p.1 s₀ (arcParamOfLength S t s₀ p.2) - p.2) / ((p.1 - t) * p.2) := by
  rfl

/-- Operational zone `Z_op = {(r, t) : d_- < d(r, t) < d_+}` (`zop`, `tech.tex` line 199). -/
def OpZone (S : MovingCurveSystem) (dMin dMax : ℝ) : Set (E2 × ℝ) :=
  {p : E2 × ℝ | dMin < signedDist S p.1 p.2 ∧ signedDist S p.1 p.2 < dMax}

@[simp]
theorem mem_opZone_iff {S : MovingCurveSystem} {dMin dMax : ℝ} {p : E2 × ℝ} :
    p ∈ OpZone S dMin dMax ↔ dMin < signedDist S p.1 p.2 ∧ signedDist S p.1 p.2 < dMax :=
  Iff.rfl

/-- Focal and unique-nearest-point assumption (`ass.focal`, `tech.tex` lines 202--210). -/
structure AssFocal (S : MovingCurveSystem) (dMin dMax : ℝ) : Prop where
  dMin_neg : dMin < 0
  dMax_pos : 0 < dMax
  one_add_curv_focal_pos : ∀ t : ℝ, ∀ ϱ ∈ curve S t,
    0 < 1 + signedCurv S ϱ t *
      (if 0 < signedCurv S ϱ t then dMin else if signedCurv S ϱ t < 0 then dMax else 0)
  uniqueNearestPoint_opZone : ∀ p ∈ OpZone S dMin dMax,
    Metric.HasUniqueNearestPoint (curve S p.2) p.1

theorem AssFocal.one_add_curv_mul_pos_of_mem_Ioo {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t) {d : ℝ}
    (hd : d ∈ Set.Ioo dMin dMax) : 0 < 1 + signedCurv S ϱ t * d := by
  have hfoc := hF.one_add_curv_focal_pos t ϱ hϱ
  rcases lt_trichotomy (signedCurv S ϱ t) 0 with hneg | hzero | hpos
  · simp only [not_lt_of_gt hneg, ↓reduceIte, hneg] at hfoc; nlinarith [hd.2]
  · simp [hzero]
  · simp only [hpos, ↓reduceIte] at hfoc; nlinarith [hd.1]

/-- Non-focal property `0 < 1 + κ(π(r, t), t) d(r, t)` throughout the operational zone. -/
theorem AssFocal.one_add_curv_mul_pos {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {p : E2 × ℝ} (hp : p ∈ OpZone S dMin dMax) :
    0 < 1 + signedCurv S (curveProj S p.1 p.2) p.2 * signedDist S p.1 p.2 :=
  hF.one_add_curv_mul_pos_of_mem_Ioo (curveProj_mem_curve S p.1 p.2) hp

/-! ### Non-Trivial Witness: Breathing Unit Circle -/

/-- Time-varying radial scaling map `Φ(q, t) = (1 + (1/4) sin t) • q` on `B(0, 2) × ℝ`. -/
noncomputable def breathingCirclePhi (q : E2) (t : ℝ) : E2 :=
  (1 + (1 / 4 : ℝ) * Real.sin t) • q

private lemma breathingScale_bounds (t : ℝ) :
    (3 / 4 : ℝ) ≤ 1 + (1 / 4 : ℝ) * Real.sin t ∧
      1 + (1 / 4 : ℝ) * Real.sin t ≤ (5 / 4 : ℝ) := by
  have h := Real.sin_mem_Icc t
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma breathingCircleGamma_eq (s : ℝ) :
    WithLp.toLp 2 ![Real.cos s, Real.sin s] =
      Real.cos s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma norm_unitCircle_pt (s : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos s, Real.sin s] : E2)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![Real.cos s, Real.sin s] : E2)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos s, Real.sin s] : E2)]

private lemma breathingCircle_injOn :
    Set.InjOn (fun s : ℝ ↦ (WithLp.toLp 2 ![Real.cos s, Real.sin s] : E2)) (Set.Ico 0 (2 * π)) := by
  intro a ha b hb hab
  have hca : Real.cos a = Real.cos b := by simpa using congrArg (fun v : E2 ↦ v 0) hab
  have hsa : Real.sin a = Real.sin b := by simpa using congrArg (fun v : E2 ↦ v 1) hab
  have hexp : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hca, hsa]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : (a : ℂ) = b + k * (2 * π) := by
    have := congrArg (· / Complex.I) hk
    simpa [mul_div_cancel_right₀ _ Complex.I_ne_zero, add_div, mul_assoc] using this
  have hreal : a = b + (k : ℝ) * (2 * π) := by exact_mod_cast congrArg Complex.re hk'
  have hlt : |a - b| < 2 * π :=
    abs_sub_lt_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (|k| : ℤ) := by exact_mod_cast Int.one_le_abs hne
    have h2 : 2 * π ≤ |a - b| := by
      rw [show a - b = (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos,
        ← Int.cast_abs]
      exact le_mul_of_one_le_left Real.two_pi_pos.le h1
    linarith
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hreal; exact hreal

/-- Concrete moving curve system: a breathing circle `‖r‖ = 1 + (1/4) sin t`. -/
noncomputable def breathingCircleSystem : MovingCurveSystem where
  P := 2 * π
  hP := Real.two_pi_pos
  gammaRef s := WithLp.toLp 2 ![Real.cos s, Real.sin s]
  contDiff_gammaRef := by
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]) = fun s ↦
        Real.cos s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          Real.sin s • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext breathingCircleGamma_eq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  periodic_gammaRef s := by ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  deriv_gammaRef_ne_zero s := by
    have hd : HasDerivAt (fun u : ℝ ↦ WithLp.toLp 2 ![Real.cos u, Real.sin u])
        (WithLp.toLp 2 ![-Real.sin s, Real.cos s]) s := by
      rw [show (fun u : ℝ ↦ WithLp.toLp 2 ![Real.cos u, Real.sin u]) = fun u ↦
          Real.cos u • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            Real.sin u • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext breathingCircleGamma_eq,
        show WithLp.toLp 2 ![-Real.sin s, Real.cos s] =
          (-Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            Real.cos s • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
          ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
      exact ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)
    rw [hd.deriv]
    intro h0
    have h00 := congrArg (fun v : E2 ↦ v 0) h0
    have h01 := congrArg (fun v : E2 ↦ v 1) h0
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    nlinarith [Real.sin_sq_add_cos_sq s]
  injOn_gammaRef := breathingCircle_injOn
  Ostar := Metric.ball (0 : E2) 2
  isOpen_Ostar := isOpen_ball
  isConnected_Ostar := (convex_ball (0 : E2) 2).isConnected ⟨0, mem_ball_self two_pos⟩
  refCurve_subset_Ostar := by
    rintro _ ⟨s, rfl⟩
    rw [mem_ball_zero_iff, norm_unitCircle_pt s]
    norm_num
  Phi := breathingCirclePhi
  contDiffOn_Phi :=
    (((contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))).smul
      contDiff_fst).contDiffOn)
  injOn_Phi t a _ b _ hab := by
    have hs : 0 < 1 + (1 / 4 : ℝ) * Real.sin t := by linarith [(breathingScale_bounds t).1]
    exact smul_right_injective E2 hs.ne' hab
  isInvertible_fderiv_Phi q _ t := by
    have hc : 1 + (1 / 4 : ℝ) * Real.sin t ≠ 0 := by
      have hb := (breathingScale_bounds t).1; linarith
    have hd : HasFDerivAt ((1 + (1 / 4 : ℝ) * Real.sin t) • (id : E2 → E2))
        ((1 + (1 / 4 : ℝ) * Real.sin t) • ContinuousLinearMap.id ℝ E2) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).const_smul _
    change (fderiv ℝ ((1 + (1 / 4 : ℝ) * Real.sin t) • (id : E2 → E2)) q).IsInvertible
    rw [hd.fderiv]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ • ContinuousLinearMap.id ℝ E2)
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul])
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc, one_smul])

/-- `breathingCircleSystem` satisfies the uniform derivative bounds (`ass.obs1`). -/
theorem breathingCircleSystem_satisfiesDerivativeBounds :
    SatisfiesDerivativeBounds breathingCircleSystem := by
  refine ⟨⟨5 / 2, fun q hq t _ ↦ ?_⟩, fun k _ ↦ ?_, ⟨4 / 3, fun q _ t _ ↦ ?_⟩⟩
  · change q ∈ Metric.ball (0 : E2) 2 at hq
    rw [mem_ball_zero_iff] at hq
    simp only [breathingCircleSystem, breathingCirclePhi, norm_smul, Real.norm_eq_abs]
    have hb := breathingScale_bounds t
    rw [abs_of_nonneg (by linarith [hb.1])]
    nlinarith [norm_nonneg q]
  · let f : E2 × ℝ → ℝ := (fun u : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.sin u) ∘ Prod.snd
    let g : E2 × ℝ → E2 := fun p ↦ ContinuousLinearMap.fst ℝ E2 ℝ p
    have hf_cd : ContDiff ℝ k f :=
      (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).comp contDiff_snd
    have hg_cd : ContDiff ℝ k g := (ContinuousLinearMap.fst ℝ E2 ℝ).contDiff
    have hf_bd : ∀ i (p : E2 × ℝ), ‖iteratedFDeriv ℝ i f p‖ ≤ (5 / 4 : ℝ) := fun i p ↦ by
      refine (TauCeti.norm_iteratedFDeriv_comp_snd_le p).trans ?_
      rcases i with _ | i
      · rw [norm_iteratedFDeriv_zero]
        have hb := breathingScale_bounds p.2
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hb.1])]
        exact hb.2
      · rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (fun u : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.sin u) =
              fderiv ℝ (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.sin u) from
            funext fun _ ↦ fderiv_const_add (1 : ℝ),
          norm_iteratedFDeriv_fderiv]
        have hsmul : ‖iteratedFDeriv ℝ (i + 1) ((1 / 4 : ℝ) • Real.sin) p.2‖ =
            (1 / 4 : ℝ) * ‖iteratedFDeriv ℝ (i + 1) Real.sin p.2‖ := by
          rw [iteratedFDeriv_const_smul_apply Real.contDiff_sin.contDiffAt, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num)]
        rw [show (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.sin u) = (1 / 4 : ℝ) • Real.sin from rfl,
          hsmul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        nlinarith [Real.abs_iteratedDeriv_sin_le_one (i + 1) p.2]
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((5 / 4) * 2), fun q hq t _ ↦ ?_⟩
    change q ∈ Metric.ball (0 : E2) 2 at hq
    rw [mem_ball_zero_iff] at hq
    have hunc : Function.uncurry breathingCircleSystem.Phi = fun p : E2 × ℝ ↦ f p • g p := rfl
    rw [hunc]
    refine (norm_iteratedFDeriv_smul_le hf_cd hg_cd (q, t) le_rfl).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hg_bd : ∀ j, ‖iteratedFDeriv ℝ j g (q, t)‖ ≤ 2 := fun j ↦ by
      rcases j with _ | _ | j
      · rw [norm_iteratedFDeriv_zero]; exact hq.le
      · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        have hfst : ‖ContinuousLinearMap.fst ℝ E2 ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
            simpa using norm_fst_le p
        exact hfst.trans (by norm_num)
      · rw [(ContinuousLinearMap.fst ℝ E2 ℝ).iteratedFDeriv_add_two, norm_zero]; norm_num
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf_bd i (q, t)) (hg_bd (k - i)) (norm_nonneg _) (by norm_num))
      (Nat.cast_nonneg _)
  · have hb := (breathingScale_bounds t).1
    have hpos : 0 < 1 + (1 / 4 : ℝ) * Real.sin t := by linarith
    have hd : HasFDerivAt ((1 + (1 / 4 : ℝ) * Real.sin t) • (id : E2 → E2))
        ((1 + (1 / 4 : ℝ) * Real.sin t) • ContinuousLinearMap.id ℝ E2) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).const_smul _
    have hinv : (fderiv ℝ (fun q' ↦ breathingCircleSystem.Phi q' t) q).inverse =
        (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ • ContinuousLinearMap.id ℝ E2 := by
      change (fderiv ℝ ((1 + (1 / 4 : ℝ) * Real.sin t) • (id : E2 → E2)) q).inverse = _
      rw [hd.fderiv]
      exact ContinuousLinearMap.inverse_eq
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hpos.ne',
            one_smul])
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hpos.ne',
            one_smul])
    rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    have hle : (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ ≤ 4 / 3 := by
      rw [← one_div, div_le_iff₀ hpos]; linarith
    calc (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ * ‖ContinuousLinearMap.id ℝ E2‖
        ≤ (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hpos.le)
      _ ≤ 4 / 3 := by linarith

private lemma sphere_zero_hasUniqueNearestPoint {R : ℝ} (hR : 0 < R) {r : E2} (hr : r ≠ 0) :
    Metric.HasUniqueNearestPoint (Metric.sphere (0 : E2) R) r := by
  set p₀ : E2 := (R / ‖r‖) • r
  have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hp₀S : p₀ ∈ Metric.sphere (0 : E2) R := by
    simp [p₀, norm_smul, abs_of_pos hR, div_mul_cancel₀ _ hrn.ne']
  have hp₀_norm : ‖r - p₀‖ = |‖r‖ - R| := by
    rw [show r - p₀ = (1 - R / ‖r‖) • r by simp [p₀, sub_smul], norm_smul, Real.norm_eq_abs,
      show |1 - R / ‖r‖| * ‖r‖ = |1 - R / ‖r‖| * |‖r‖| by rw [abs_of_pos hrn], ← abs_mul,
      sub_mul, one_mul, div_mul_cancel₀ _ hrn.ne']
  rw [Metric.hasUniqueNearestPoint_iff]
  refine ⟨p₀, Metric.mem_metricProjSet_iff.mpr ⟨hp₀S, fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, hp₀_norm, ← mem_sphere_zero_iff_norm.mp hq]
    exact abs_norm_sub_norm_le r q
  · have hq' := Metric.mem_metricProjSet_iff.mp hq
    have hqR : ‖q‖ = R := mem_sphere_zero_iff_norm.mp hq'.1
    have hle : ‖r - q‖ ≤ ‖r - p₀‖ := by simpa [dist_eq_norm] using hq'.2 p₀ hp₀S
    have hsq : ‖r - q‖ ^ 2 ≤ ‖r - p₀‖ ^ 2 := by gcongr
    rw [norm_sub_sq_real, hp₀_norm, sq_abs, hqR] at hsq
    have hinn : R * ‖r‖ ≤ ⟪r, q⟫_ℝ := by linarith
    have hdiff0 : ‖‖r‖ • q - R • r‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hrn, abs_of_pos hR, hqR, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm r q]
      nlinarith [mul_nonneg hrn.le hR.le]
    have hzero : ‖‖r‖ • q - R • r‖ = 0 := by nlinarith [norm_nonneg (‖r‖ • q - R • r)]
    have heq := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hq'' := congrArg (fun v : E2 ↦ ‖r‖⁻¹ • v) heq
    simpa [p₀, smul_smul, hrn.ne', div_eq_mul_inv, mul_comm] using hq''

/-- `breathingCircleSystem` satisfies the focal and unique-nearest-point condition `AssFocal`
on `OpZone (-1 / 2) 1`. -/
theorem breathingCircleSystem_assFocal :
    AssFocal breathingCircleSystem (-1 / 2) 1 := by
  have hcurve (t : ℝ) : curve breathingCircleSystem t =
      Metric.sphere (0 : E2) (1 + (1 / 4 : ℝ) * Real.sin t) := by
    have hR : 0 < 1 + (1 / 4 : ℝ) * Real.sin t := by linarith [(breathingScale_bounds t).1]
    set R : ℝ := 1 + (1 / 4 : ℝ) * Real.sin t
    ext x
    rw [curve_eq_range_paramCurve, mem_range, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨s, rfl⟩
      simp only [paramCurve_def, breathingCircleSystem, breathingCirclePhi, norm_smul,
        Real.norm_eq_abs, norm_unitCircle_pt s, mul_one]
      exact abs_of_pos hR
    · intro hx
      set z : ℂ := ⟨x 0 / R, x 1 / R⟩
      have hz : ‖z‖ = 1 := by
        have hns : Complex.normSq z = 1 := by
          rw [Complex.normSq_apply]
          have hsq : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := by
            rw [← hx, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_two, sq]
          change (x 0 / R) * (x 0 / R) + (x 1 / R) * (x 1 / R) = 1
          field_simp [hR.ne']; linarith
        rw [Complex.norm_def, hns, Real.sqrt_one]
      refine ⟨Complex.arg z, ?_⟩
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at harg
      have hre : x 0 / R = Real.cos (Complex.arg z) := by
        simpa [z, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re harg.symm
      have him : x 1 / R = Real.sin (Complex.arg z) := by
        simpa [z, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im harg.symm
      ext i; fin_cases i
      · change (1 + (1 / 4 : ℝ) * Real.sin t) * Real.cos (Complex.arg z) = x 0
        rw [← hre]; dsimp only [R]; exact mul_div_cancel₀ _ hR.ne'
      · change (1 + (1 / 4 : ℝ) * Real.sin t) * Real.sin (Complex.arg z) = x 1
        rw [← him]; dsimp only [R]; exact mul_div_cancel₀ _ hR.ne'
  have hbeta : curveParamBeta breathingCircleSystem = 1 := by
    have h0 : (fun s ↦ e2ToComplex (paramCurve breathingCircleSystem 0 s)) =
        circleMap 0 1 := by
      funext s; apply Complex.ext <;>
        simp [paramCurve_def, breathingCircleSystem, breathingCirclePhi, circleMap,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    change (TauCeti.Contour.jordanSign
      (fun s ↦ e2ToComplex (paramCurve breathingCircleSystem 0 s)) 0 (2 * π) : ℝ) = 1
    rw [h0, TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero]
    norm_num
  have hcurv (t : ℝ) (ϱ : E2) :
      signedCurv breathingCircleSystem ϱ t = (1 + (1 / 4 : ℝ) * Real.sin t)⁻¹ := by
    have hR : 0 < 1 + (1 / 4 : ℝ) * Real.sin t := by linarith [(breathingScale_bounds t).1]
    have hparam : paramCurve breathingCircleSystem t =
        fun s ↦ WithLp.toLp 2
          ![(1 + (1 / 4 : ℝ) * Real.sin t) * Real.cos s,
            (1 + (1 / 4 : ℝ) * Real.sin t) * Real.sin s] := by
      funext s; ext i; fin_cases i <;>
        simp [paramCurve_def, breathingCircleSystem, breathingCirclePhi]
    rw [signedCurv, signedCurvParam, hbeta, one_mul, hparam,
      EuclideanGeometry.planarSignedCurvature_circle hR]
  refine ⟨by norm_num, by norm_num, fun t ϱ _ ↦ ?_, fun p hp ↦ ?_⟩
  · have hb := (breathingScale_bounds t).1
    have hR : 0 < 1 + (1 / 4 : ℝ) * Real.sin t := by linarith
    have hpos : 0 < signedCurv breathingCircleSystem ϱ t := by rw [hcurv t ϱ, inv_pos]; exact hR
    have hle : signedCurv breathingCircleSystem ϱ t ≤ 4 / 3 := by
      rw [hcurv t ϱ, ← one_div, div_le_iff₀ hR]; linarith
    simp only [hpos, ↓reduceIte]; linarith
  · have hb := (breathingScale_bounds p.2).1
    have hR : 0 < 1 + (1 / 4 : ℝ) * Real.sin p.2 := by linarith
    set R : ℝ := 1 + (1 / 4 : ℝ) * Real.sin p.2
    have himg : e2ToComplex '' curve breathingCircleSystem p.2 = Metric.sphere (0 : ℂ) R := by
      rw [hcurve p.2]
      ext z; simp only [mem_image, mem_sphere_zero_iff_norm]
      refine ⟨fun ⟨v, hv, he⟩ ↦ ?_, fun hz ↦ ⟨e2ToComplex.symm z, ?_, ?_⟩⟩
      · rw [← he, norm_e2ToComplex]; exact hv
      · rw [← norm_e2ToComplex, LinearIsometryEquiv.apply_symm_apply]; exact hz
      · exact LinearIsometryEquiv.apply_symm_apply _ _
    have hin_iff : e2ToComplex p.1 ∈ TauCeti.jordanInside
        (e2ToComplex '' curve breathingCircleSystem p.2) ↔ ‖p.1‖ < R := by
      rw [himg, TauCeti.jordanInside_sphere 0 hR.le, mem_ball_zero_iff, norm_e2ToComplex]
    have hinf : unsignedDist breathingCircleSystem p.1 p.2 = |‖p.1‖ - R| := by
      rw [unsignedDist_def, hcurve p.2]
      refine le_antisymm ?_ ((Metric.le_infDist ⟨paramCurve breathingCircleSystem p.2 0,
        by rw [← hcurve p.2]; exact paramCurve_mem_curve _ _ _⟩).mpr fun q hq ↦ ?_)
      · by_cases hr0 : p.1 = 0
        · have hmem : (WithLp.toLp 2 ![R, 0] : E2) ∈ Metric.sphere (0 : E2) R := by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖(WithLp.toLp 2 ![R, 0] : E2)‖ ^ 2 = R ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
              simp [dotProduct, Fin.sum_univ_two, sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![R, 0] : E2)]
          calc Metric.infDist p.1 (Metric.sphere (0 : E2) R)
              ≤ dist p.1 (WithLp.toLp 2 ![R, 0]) := Metric.infDist_le_dist_of_mem hmem
            _ = |‖p.1‖ - R| := by
                rw [hr0, dist_zero_left, norm_zero, zero_sub, abs_neg,
                  mem_sphere_zero_iff_norm.mp hmem, abs_of_pos hR]
        · have hrn : 0 < ‖p.1‖ := norm_pos_iff.mpr hr0
          have hmem : (R / ‖p.1‖) • p.1 ∈ Metric.sphere (0 : E2) R := by
            simp [norm_smul, abs_of_pos hR, div_mul_cancel₀ _ hrn.ne']
          calc Metric.infDist p.1 (Metric.sphere (0 : E2) R)
              ≤ dist p.1 ((R / ‖p.1‖) • p.1) := Metric.infDist_le_dist_of_mem hmem
            _ = |‖p.1‖ - R| := by
                rw [dist_eq_norm, show p.1 - (R / ‖p.1‖) • p.1 = (1 - R / ‖p.1‖) • p.1 by
                    simp [sub_smul], norm_smul, Real.norm_eq_abs,
                  show |1 - R / ‖p.1‖| * ‖p.1‖ = |1 - R / ‖p.1‖| * |‖p.1‖| by rw [abs_of_pos hrn],
                  ← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hrn.ne']
      · have hqR : ‖q‖ = R := mem_sphere_zero_iff_norm.mp hq
        rw [dist_eq_norm, ← hqR]; exact abs_norm_sub_norm_le p.1 q
    have hsdist : signedDist breathingCircleSystem p.1 p.2 = ‖p.1‖ - R := by
      classical
      rw [signedDist_def, hinf]
      split_ifs with hin
      · have hlt : ‖p.1‖ < R := hin_iff.mp hin
        rw [abs_of_neg (sub_neg.mpr hlt), neg_neg]
      · have hge : R ≤ ‖p.1‖ := not_lt.mp (fun h ↦ hin (hin_iff.mpr h))
        exact abs_of_nonneg (sub_nonneg.mpr hge)
    rw [mem_opZone_iff, hsdist] at hp
    have hr_pos : 0 < ‖p.1‖ := by linarith [hp.1]
    rw [hcurve p.2]
    exact sphere_zero_hasUniqueNearestPoint hR (norm_ne_zero_iff.mp hr_pos.ne')

end Papers.arxiv_2012_13240
