module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09603.IsothermalTorus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Exactness of Closed 1-Forms and Proposition 2.1

Formalization of the first half of Section 2 of Sharafutdinov's paper (`arXiv:2011.09603v1`) under
standard Lean axioms: exactness of closed smooth `1`-forms on `ℂ`, the complex `(a, b)`
parametrization of rank-`3` symmetric tensor fields on `IsothermalPlane`, and Proposition 2.1
characterizing third-rank Killing tensor fields on a Riemannian 2-torus via the
traceless Hessian equation Eq. (2.1).

## Main declarations

* `Papers.arxiv_2011_09603.exists_smooth_potential_of_closed`: smooth potential on `ℂ` for any
  closed smooth `1`-form `p dx + q dy`.
* `Papers.arxiv_2011_09603.conformalAccel_eq_wzDeriv`: complex Wirtinger form of the conformal
  acceleration for `λ(z) |dz|²`.
* `Papers.arxiv_2011_09603.mkPlaneSymmetricTensorField₃`: smooth rank-`3` symmetric tensor field
  on `IsothermalPlane` parametrized by complex functions `(a, b)`.
* `Papers.arxiv_2011_09603.proposition_2_1`: Proposition 2.1.

## Source correspondence

* Section 2, Proposition 2.1, Eq. (2.1): `proposition_2_1`.
-/

public section
noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Module Set Submodule
open TauCeti TauCeti.Manifold TauCeti.WithMetric Topology
open scoped ContDiff ComplexConjugate Interval Manifold Real RealInnerProductSpace

namespace Papers.arxiv_2011_09603

/-! ### Part 1: Exactness of closed smooth `1`-forms on `ℂ` -/

private theorem partialX_eq_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (z.im : ℂ) * Complex.I)) (partialX f z) z.re := by
  have hdf : HasFDerivAt f (_root_.fderiv ℝ f z) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im z]; exact (hf.differentiable one_ne_zero z).hasFDerivAt
  simpa only [Function.comp_def, partialX_def] using hdf.comp_hasDerivAt z.re
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * Complex.I))

private theorem partialY_eq_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ f ((z.re : ℂ) + (s : ℂ) * Complex.I)) (partialY f z) z.im := by
  have hdf : HasFDerivAt f (_root_.fderiv ℝ f z) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im z]; exact (hf.differentiable one_ne_zero z).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ ↦ (z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I z.im := by
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
  simpa only [Function.comp_def, partialY_def] using hdf.comp_hasDerivAt z.im hl

private theorem hasFDerivAt_of_partialXY {u p q : ℂ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hux : ∀ z, HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) + (z.im : ℂ) * Complex.I)) (p z) z.re)
    (huy : ∀ z, HasDerivAt (fun s : ℝ ↦ u ((z.re : ℂ) + (s : ℂ) * Complex.I)) (q z) z.im)
    (z : ℂ) :
    HasFDerivAt u (p z • Complex.reCLM + q z • Complex.imCLM) z := by
  have mvt_1d {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (x₀ δx : ℝ) :
      ∃ c : ℝ, |c - x₀| ≤ |δx| ∧ g (x₀ + δx) - g x₀ = g' c * δx := by
    have step {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, g b - g a = g' c * (b - a) := by
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hab
        (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ hg x)
      exact ⟨c, hc, by rw [eq_div_iff (by linarith)] at hsl; linarith⟩
    rcases lt_trichotomy δx 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, heq⟩ := step (by linarith : x₀ + δx < x₀)
      exact ⟨c, by rw [abs_of_neg hlt, abs_le]; constructor <;> linarith [hc.1, hc.2], by linarith⟩
    · exact ⟨x₀, by simp, by simp⟩
    · obtain ⟨c, hc, heq⟩ := step (by linarith : x₀ < x₀ + δx)
      exact ⟨c, by rw [abs_of_pos hgt, abs_le]; constructor <;> linarith [hc.1, hc.2], by linarith⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hp.continuousAt (ε / 4) (by positivity))
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hq.continuousAt (ε / 4) (by positivity))
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂ / 2, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h_re_split : z + h = (z.re : ℂ) + (h.re : ℂ) + ((z.im + h.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  obtain ⟨c, hcx, hux_eq⟩ := mvt_1d (fun t : ℝ ↦ by
    simpa using hux ((t : ℂ) + (z.im : ℂ) * Complex.I)) z.re h.re
  obtain ⟨d, hdy, huy_eq⟩ := mvt_1d (fun s : ℝ ↦ by
    simpa using huy (((z.re + h.re : ℝ) : ℂ) + (s : ℂ) * Complex.I)) z.im h.im
  rw [show (z.re : ℂ) + (z.im : ℂ) * Complex.I = z from Complex.re_add_im z] at hux_eq
  rw [← h_re_split] at huy_eq
  set xc : ℂ := (c : ℂ) + (z.im : ℂ) * Complex.I
  set yd : ℂ := ((z.re + h.re : ℝ) : ℂ) + (d : ℂ) * Complex.I
  have hxc_dist : dist xc z < δ₁ := by
    rw [dist_eq_norm, show xc - z = ((c - z.re : ℝ) : ℂ) by apply Complex.ext <;> simp [xc],
      Complex.norm_real, Real.norm_eq_abs]; linarith [Complex.abs_re_le_norm h, min_le_left δ₁ δ₂]
  have hyd_dist : dist yd z < δ₂ := by
    have hnorm : ‖yd - z‖ ≤ |h.re| + |d - z.im| := by
      have hy : yd - z = (h.re : ℂ) + ((d - z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [yd]
      rw [hy]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [dist_eq_norm]
    linarith [Complex.abs_re_le_norm h, Complex.abs_im_le_norm h, min_le_right δ₁ δ₂]
  have hp_diff : |p xc - p z| < ε / 4 := hB₁ (Metric.mem_ball.mpr hxc_dist)
  have hq_diff : |q yd - q z| < ε / 4 := hB₂ (Metric.mem_ball.mpr hyd_dist)
  have herr : u (z + h) - u z - (p z * h.re + q z * h.im) =
      (p xc - p z) * h.re + (q yd - q z) * h.im := by
    have hyd' : yd = (z.re : ℂ) + (h.re : ℂ) + (d : ℂ) * Complex.I := by
      dsimp only [yd]; push_cast; rfl
    rw [← hyd'] at huy_eq; rw [Complex.ofReal_add] at hux_eq; linarith
  rw [show (p z • Complex.reCLM + q z • Complex.imCLM) h = p z * h.re + q z * h.im by
    simp [smul_eq_mul], Real.norm_eq_abs, herr]
  calc |((p xc - p z) * h.re + (q yd - q z) * h.im)|
      ≤ |p xc - p z| * |h.re| + |q yd - q z| * |h.im| := by
        simpa [abs_mul] using abs_add_le ((p xc - p z) * h.re) ((q yd - q z) * h.im)
    _ ≤ (ε / 4) * ‖h‖ + (ε / 4) * ‖h‖ := add_le_add
        (mul_le_mul hp_diff.le (Complex.abs_re_le_norm h) (abs_nonneg _) (by positivity))
        (mul_le_mul hq_diff.le (Complex.abs_im_le_norm h) (abs_nonneg _) (by positivity))
    _ ≤ ε * ‖h‖ := by linarith [mul_nonneg hε.le (norm_nonneg h)]

/-- **Exactness of closed smooth `1`-forms on `ℂ`**: if `p, q : ℂ → ℝ` are `C^∞` and satisfy
`∂_y p = ∂_x q`, then there exists `u : ℂ → ℝ` with `ContDiff ℝ ∞ u`, `partialX u = p`, and
`partialY u = q`. -/
theorem exists_smooth_potential_of_closed {p q : ℂ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hclosed : ∀ z, partialY p z = partialX q z) :
    ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧ partialX u = p ∧ partialY u = q := by
  let u : ℂ → ℝ := fun z ↦
    (∫ t in (0 : ℝ)..z.re, p (t : ℂ)) + ∫ s in (0 : ℝ)..z.im, q ((z.re : ℂ) + (s : ℂ) * Complex.I)
  have hline_c (x : ℝ) : Continuous (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hux (z : ℂ) :
      HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) + (z.im : ℂ) * Complex.I)) (p z) z.re := by
    have hp_cont : Continuous (fun r : ℝ ↦ p (r : ℂ)) :=
      hp.continuous.comp Complex.continuous_ofReal
    have h1 := intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 z.re)
      (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt
    let F : ℝ → ℝ → ℝ := fun t s ↦ q ((t : ℂ) + (s : ℂ) * Complex.I)
    let F' : ℝ → ℝ → ℝ := fun t s ↦ partialX q ((t : ℂ) + (s : ℂ) * Complex.I)
    have hF'_cont : Continuous (F' z.re) := (contDiff_partialX hq).continuous.comp (hline_c z.re)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      ((contDiff_partialX hq).continuous.comp
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
    have h2 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (μ := volume) (a := 0) (b := z.im) (x₀ := z.re) (s := Icc (z.re - 1) (z.re + 1))
      (bound := fun _ ↦ C) (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun t ↦ (hq.continuous.comp (hline_c t)).aestronglyMeasurable)
      ((hq.continuous.comp (hline_c z.re)).intervalIntegrable 0 z.im) hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun s hs t ht ↦
        hC (t, s) ⟨ht, Ioc_subset_Icc_self (by simpa [uIoc, uIcc] using hs)⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ t _ ↦ by
        simpa [F, F'] using partialX_eq_deriv (hq.of_le (by simp))
          ((t : ℂ) + (s : ℂ) * Complex.I))).2
    have hftc : ∫ s in (0 : ℝ)..z.im, F' z.re s = p z - p (z.re : ℂ) := by
      simpa only [ofReal_zero, zero_mul, add_zero, Complex.re_add_im] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := z.im)
          (f := fun s : ℝ ↦ p ((z.re : ℂ) + (s : ℂ) * Complex.I)) (f' := F' z.re)
          (fun s _ ↦ by
            simpa [F', hclosed] using
              partialY_eq_deriv (hp.of_le (by simp)) ((z.re : ℂ) + (s : ℂ) * Complex.I))
          (hF'_cont.intervalIntegrable 0 z.im)
    have hsum := h1.add h2; rw [hftc, add_sub_cancel] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp only [u, F]; simp)
  have huy (z : ℂ) :
      HasDerivAt (fun s : ℝ ↦ u ((z.re : ℂ) + (s : ℂ) * Complex.I)) (q z) z.im := by
    have hq_cont := hq.continuous.comp (hline_c z.re)
    have h2 : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, q ((z.re : ℂ) + (r : ℂ) * Complex.I))
        (q z) z.im := by
      simpa only [Function.comp_apply, Complex.re_add_im] using
        intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 z.im)
          (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
    have h12 := (hasDerivAt_const z.im (∫ r in (0 : ℝ)..z.re, p (r : ℂ))).add h2
    rw [zero_add] at h12
    exact h12.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only [u]; simp)
  have hfderiv (z : ℂ) : HasFDerivAt u (p z • Complex.reCLM + q z • Complex.imCLM) z :=
    hasFDerivAt_of_partialXY hp.continuous hq.continuous hux huy z
  have hfderiv_eq : _root_.fderiv ℝ u = fun z ↦ p z • Complex.reCLM + q z • Complex.imCLM :=
    funext fun z ↦ (hfderiv z).fderiv
  have hdiff : Differentiable ℝ u := fun z ↦ (hfderiv z).differentiableAt
  have hfderiv_smooth : ContDiff ℝ ∞ (_root_.fderiv ℝ u) := by
    rw [hfderiv_eq]; exact (hp.smul contDiff_const).add (hq.smul contDiff_const)
  have hsm : ContDiff ℝ ∞ u := contDiff_infty.mpr fun n ↦ by
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ k _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨hdiff, fun h ↦ absurd h (by simp), hfderiv_smooth.of_le (by simp)⟩
  refine ⟨u, hsm, funext fun z ↦ ?_, funext fun z ↦ ?_⟩ <;>
    simp [partialX_def, partialY_def, hfderiv_eq]

/-! ### Part 2: Complex `(a, b)` parametrization and Proposition 2.1 -/

private theorem fderiv_ofReal_comp (f : ℂ → ℝ) (z v : ℂ) :
    _root_.fderiv ℝ (fun y ↦ (f y : ℂ)) z v = (_root_.fderiv ℝ f z v : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    change _root_.fderiv ℝ (fun y ↦ Complex.ofRealCLM (f y)) z =
      Complex.ofRealCLM.comp (_root_.fderiv ℝ f z) at h
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) h
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) z := fun hc ↦
      hf ((Complex.reCLM.hasFDerivAt.comp z hc.hasFDerivAt).differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf]; simp

private theorem partialX_ofReal_comp (f : ℂ → ℝ) (z : ℂ) :
    _root_.fderiv ℝ (fun y ↦ (f y : ℂ)) z 1 = (partialX f z : ℂ) := by
  rw [fderiv_ofReal_comp, partialX_def]

private theorem partialY_ofReal_comp (f : ℂ → ℝ) (z : ℂ) :
    _root_.fderiv ℝ (fun y ↦ (f y : ℂ)) z Complex.I = (partialY f z : ℂ) := by
  rw [fderiv_ofReal_comp, partialY_def]

private theorem wzDeriv_ofReal_eq (f : ℂ → ℝ) (z : ℂ) :
    wzDeriv (fun y ↦ (f y : ℂ)) z =
      ((1 / 2 : ℝ) : ℂ) * ((partialX f z : ℂ) - Complex.I * (partialY f z : ℂ)) := by
  rw [wzDeriv_apply, partialX_ofReal_comp, partialY_ofReal_comp]; norm_num

private theorem wzBarDeriv_ofReal_eq (f : ℂ → ℝ) (z : ℂ) :
    wzBarDeriv (fun y ↦ (f y : ℂ)) z =
      ((1 / 2 : ℝ) : ℂ) * ((partialX f z : ℂ) + Complex.I * (partialY f z : ℂ)) := by
  rw [wzBarDeriv_apply, partialX_ofReal_comp, partialY_ofReal_comp]; norm_num

private theorem fderiv_complex_eq_wzDeriv (g : ℂ → ℂ) (z v : ℂ) :
    _root_.fderiv ℝ g z v = wzDeriv g z * v + wzBarDeriv g z * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hv]
  rw [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  simp only [Complex.real_smul, wzDeriv_apply, wzBarDeriv_apply]
  apply Complex.ext <;> simp <;> ring

private theorem fderiv_re_eq_wzDeriv {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    _root_.fderiv ℝ (fun y ↦ (g y).re) z v =
      (wzDeriv g z * v + wzBarDeriv g z * conj v).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  have hre : _root_.fderiv ℝ (fun y ↦ (g y).re) z v = (_root_.fderiv ℝ g z v).re :=
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h
  rw [hre, fderiv_complex_eq_wzDeriv]

private theorem mlieBracket_planeConstField {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} (u v : ℂ) (x : IsothermalPlane hlam hpos) :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) (planeConstField hlam hpos u)
      (planeConstField hlam hpos v) x = 0 := by
  have hrel (w : ℂ) (y : IsothermalPlane hlam hpos) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofWithMetric : IsothermalPlane hlam hpos → ℂ) y
          (planeConstField hlam hpos w y) = (fun _ : ℂ ↦ w) y.ofWithMetric := by
    have h := planeTangentEquiv_apply y (planeConstField hlam hpos w y)
    rw [planeTangentEquiv_planeConstField] at h; exact h.symm
  have hmb := TauCeti.mfderiv_mlieBracket_of_eventually_related (n := ∞)
    (f := (ofWithMetric : IsothermalPlane hlam hpos → ℂ))
    (V := planeConstField hlam hpos u) (W := planeConstField hlam hpos v)
    (V' := fun _ : ℂ ↦ u) (W' := fun _ : ℂ ↦ v) (y := x)
    contMDiff_ofWithMetric.contMDiffAt (by simp)
    ((contMDiff_planeConstField u).mdifferentiableAt (by simp))
    ((contMDiff_planeConstField v).mdifferentiableAt (by simp))
    (mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const u))
    (mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const v))
    (Eventually.of_forall (hrel u)) (Eventually.of_forall (hrel v))
  rw [mfderiv_ofWithMetric_apply, VectorField.mlieBracket_const_model_space] at hmb
  exact hmb

/-- Complex form of the conformal acceleration for `λ(z) |dz|²`:
`conformalAccel lam z ζ = λ(z)⁻¹ (∂_z λ)(z) ζ²`. -/
theorem conformalAccel_eq_wzDeriv {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ z, 0 < lam z) (z ζ : ℂ) :
    conformalAccel lam z ζ =
      ((lam z : ℂ)⁻¹ * wzDeriv (fun y ↦ (lam y : ℂ)) z) * ζ ^ 2 := by
  apply ext_inner_right ℝ; intro w
  let x : IsothermalPlane hlam hpos := toWithMetric _ z
  let X := planeConstField hlam hpos ζ
  let W := planeConstField hlam hpos w
  have hkos := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (I := 𝓘(ℝ, ℂ)) (M := IsothermalPlane hlam hpos) (x := x)
    ((contMDiff_planeConstField ζ).mdifferentiableAt (by simp))
    ((contMDiff_planeConstField ζ).mdifferentiableAt (by simp))
    ((contMDiff_planeConstField w).mdifferentiableAt (by simp))
  have hconst_eq (u : ℂ) (y : IsothermalPlane hlam hpos) :
      planeConstField hlam hpos u y = (planeTangentEquiv y).symm u :=
    (planeTangentEquiv y).injective <| by
      rw [planeTangentEquiv_planeConstField, ContinuousLinearEquiv.apply_symm_apply]
  have hlc : leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) X x (X x) =
      (planeTangentEquiv x).symm (conformalAccel lam z ζ) :=
    (planeTangentEquiv x).injective <| by
      dsimp only [X]; rw [hconst_eq ζ x, ContinuousLinearEquiv.apply_symm_apply]
      simpa only [planeTangentEquiv_planeConstField, fderiv_const_apply,
        _root_.zero_apply, zero_add, conformalChristoffel_self] using
        leviCivitaConnection_isothermalPlane_apply (hlam := hlam) (hpos := hpos)
          (contMDiff_planeConstField ζ) z ζ
  have hlhs : 2 * inner ℝ (leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) X x (X x))
      (W x) = 2 * lam z * inner ℝ (conformalAccel lam z ζ) w := by
    dsimp only [W]; rw [hlc, hconst_eq w x, inner_planeTangentEquiv_symm]
    change 2 * (lam z * _) = _; ring
  have hmv (u v t : ℂ) :
      mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ inner ℝ (planeConstField hlam hpos u y)
          (planeConstField hlam hpos v y)) x (planeConstField hlam hpos t x) =
        _root_.fderiv ℝ lam z t * inner ℝ u v := by
    have hfn : (fun y : IsothermalPlane hlam hpos ↦ inner ℝ (planeConstField hlam hpos u y)
          (planeConstField hlam hpos v y)) =
        (fun y : ℂ ↦ lam y * inner ℝ u v) ∘ ofWithMetric := funext fun y ↦ by
      rw [hconst_eq u y, hconst_eq v y, inner_planeTangentEquiv_symm]; rfl
    rw [hfn, mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv]
    have harg : NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x (planeConstField hlam hpos t x)) = t := by
      rw [← planeTangentEquiv_apply, planeTangentEquiv_planeConstField]
    change _root_.fderiv ℝ (fun y : ℂ ↦ lam y * inner ℝ u v) z
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x (planeConstField hlam hpos t x))) = _
    rw [harg, show (fun y : ℂ ↦ lam y * inner ℝ u v) = (inner ℝ u v) • lam from
      funext fun y ↦ mul_comm _ _, fderiv_const_smul (hlam.differentiable (by simp) z)]
    simp [smul_eq_mul, mul_comm]
  rw [hlhs, TauCeti.Manifold.koszul_apply, hmv ζ w ζ, hmv w ζ ζ, hmv ζ ζ w,
    mlieBracket_planeConstField, mlieBracket_planeConstField, inner_zero_left, inner_zero_left]
    at hkos
  refine mul_left_cancel₀ (by positivity [hpos z] : 2 * lam z ≠ 0) (hkos.trans ?_)
  rw [fderiv_eq_partialX_partialY, fderiv_eq_partialX_partialY, wzDeriv_ofReal_eq]
  simp only [Complex.inner, pow_two, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    Complex.I_re, Complex.I_im, conj_re, conj_im, Complex.inv_re, Complex.inv_im,
    Complex.normSq_ofReal]
  field_simp [(hpos z).ne']; ring

private def planeTensor₃Form (a b : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℂ) ℝ :=
  { toFun := fun v ↦
      2 * ((a * (v 0 * v 1 * v 2) +
        b * (v 0 * v 1 * conj (v 2) + v 0 * conj (v 1) * v 2 + conj (v 0) * v 1 * v 2) *
          ((1 / 3 : ℝ) : ℂ)).re)
    map_update_add' := fun v i x y ↦ by
      have h01 : (0 : Fin 3) ≠ 1 := fun h ↦ by cases h
      have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ by cases h
      have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases h
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · rw [show (⟨0, hn⟩ : Fin 3) = 0 from rfl]
        simp only [Function.update_self, Function.update_of_ne h01.symm,
          Function.update_of_ne h02.symm, map_add]
        rw [← mul_add, ← Complex.add_re]; congr 2; ring
      · rw [show (⟨1, hn⟩ : Fin 3) = 1 from rfl]
        simp only [Function.update_self, Function.update_of_ne h01,
          Function.update_of_ne h12.symm, map_add]
        rw [← mul_add, ← Complex.add_re]; congr 2; ring
      · rw [show (⟨2, hn⟩ : Fin 3) = 2 from rfl]
        simp only [Function.update_self, Function.update_of_ne h02,
          Function.update_of_ne h12, map_add]
        rw [← mul_add, ← Complex.add_re]; congr 2; ring
      · omega
    map_update_smul' := fun v i c x ↦ by
      have h01 : (0 : Fin 3) ≠ 1 := fun h ↦ by cases h
      have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ by cases h
      have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases h
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · rw [show (⟨0, hn⟩ : Fin 3) = 0 from rfl]
        simp only [Function.update_self, Function.update_of_ne h01.symm,
          Function.update_of_ne h02.symm, Complex.real_smul, smul_eq_mul, map_mul, conj_ofReal,
          RingHom.id_apply]
        rw [mul_left_comm c 2]; congr 1; rw [← Complex.re_ofReal_mul]; congr 1; ring
      · rw [show (⟨1, hn⟩ : Fin 3) = 1 from rfl]
        simp only [Function.update_self, Function.update_of_ne h01,
          Function.update_of_ne h12.symm, Complex.real_smul, smul_eq_mul, map_mul, conj_ofReal,
          RingHom.id_apply]
        rw [mul_left_comm c 2]; congr 1; rw [← Complex.re_ofReal_mul]; congr 1; ring
      · rw [show (⟨2, hn⟩ : Fin 3) = 2 from rfl]
        simp only [Function.update_self, Function.update_of_ne h02,
          Function.update_of_ne h12, Complex.real_smul, smul_eq_mul, map_mul, conj_ofReal,
          RingHom.id_apply]
        rw [mul_left_comm c 2]; congr 1; rw [← Complex.re_ofReal_mul]; congr 1; ring
      · omega
    cont := by fun_prop }

private theorem planeTensor₃Form_symm (a b : ℂ) (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) :
    planeTensor₃Form a b (v ∘ σ) = planeTensor₃Form a b v := by
  have h3 : v (σ 0) * v (σ 1) * v (σ 2) = v 0 * v 1 * v 2 := by
    simpa only [Fin.prod_univ_three, Function.comp_apply, mul_assoc] using Equiv.prod_comp σ v
  have h21 : v (σ 0) * v (σ 1) * conj (v (σ 2)) + v (σ 0) * conj (v (σ 1)) * v (σ 2) +
      conj (v (σ 0)) * v (σ 1) * v (σ 2) =
      v 0 * v 1 * conj (v 2) + v 0 * conj (v 1) * v 2 + conj (v 0) * v 1 * v 2 := by
    have h012 : σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 2 :=
      ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2) with h0 | h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2) with h1 | h1 | h1 <;>
      rcases (by omega : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2) with h2 | h2 | h2 <;>
      simp_all <;> ring
  change 2 * ((a * (v (σ 0) * v (σ 1) * v (σ 2)) +
      b * (v (σ 0) * v (σ 1) * conj (v (σ 2)) + v (σ 0) * conj (v (σ 1)) * v (σ 2) +
        conj (v (σ 0)) * v (σ 1) * v (σ 2)) * ((1 / 3 : ℝ) : ℂ)).re) = _
  rw [h3, h21]; rfl

/-- Smooth rank-`3` symmetric tensor field on `IsothermalPlane` parametrized by complex functions
`a, b : ℂ → ℂ` via `f(z)(ζ, ζ, ζ) = 2 Re(a(z) ζ³ + b(z) ζ² ζ̄)`. -/
def mkPlaneSymmetricTensorField₃ {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 3 :=
  mkPlaneSymmetricTensorField (fun z ↦ planeTensor₃Form (a z) (b z))
    (fun z ↦ planeTensor₃Form_symm (a z) (b z))
    (fun v ↦ show ContDiff ℝ ∞ (fun z ↦ planeTensor₃Form (a z) (b z) v) from
      contDiff_const.mul <| Complex.reCLM.contDiff.comp <|
        (ha.mul contDiff_const).add ((hb.mul contDiff_const).mul contDiff_const))

private theorem mkPlaneSymmetricTensorField₃_apply {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (z : ℂ) (v : Fin 3 → ℂ) :
    mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb (toWithMetric _ z)
        (fun i ↦ (planeTangentEquiv _).symm (v i)) =
      2 * ((a z * (v 0 * v 1 * v 2) +
        b z * (v 0 * v 1 * conj (v 2) + v 0 * conj (v 1) * v 2 + conj (v 0) * v 1 * v 2) *
          ((1 / 3 : ℝ) : ℂ)).re) := by
  dsimp only [mkPlaneSymmetricTensorField₃]
  rw [mkPlaneSymmetricTensorField_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem mkPlaneSymmetricTensorField₃_diag {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (z ζ : ℂ) :
    mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb (toWithMetric _ z)
        (fun _ ↦ (planeTangentEquiv _).symm ζ) =
      2 * (a z * ζ ^ 3 + b z * ζ ^ 2 * conj ζ).re := by
  rw [mkPlaneSymmetricTensorField₃_apply]; congr 2; simp only [pow_three, pow_two]; push_cast; ring

private theorem cubic_complex_eq_zero_iff (a b : ℂ) :
    (∀ ζ : ℂ, 2 * (a * ζ ^ 3 + b * ζ ^ 2 * conj ζ).re = 0) ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ζ ↦ by simp [ha, hb]⟩
  have h1 := h 1; have hI := h Complex.I
  have h1I := h (1 + Complex.I); have h1mI := h (1 - Complex.I)
  simp only [mul_one, map_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, conj_I, one_re, one_im,
    pow_three, pow_two, map_add, map_sub] at h1 hI h1I h1mI
  norm_num at h1 hI h1I h1mI
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;> simp only [zero_re, zero_im] <;> linarith

private theorem isPeriodic_mkPlaneSymmetricTensorField₃ {Γ : Submodule ℤ ℂ}
    {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z}
    {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : IsLatticePeriodic Γ a) (hpb : IsLatticePeriodic Γ b) :
    IsPeriodicSymmetricTensorField Γ
      (mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb) := by
  rw [isPeriodicSymmetricTensorField_iff]; intro γ hγ z v
  rw [mkPlaneSymmetricTensorField₃_apply, mkPlaneSymmetricTensorField₃_apply,
    (isLatticePeriodic_iff.mp hpa) γ hγ z, (isLatticePeriodic_iff.mp hpb) γ hγ z]

private theorem mkPlaneSymmetricTensorField₃_ne_zero {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb ≠ 0 := by
  intro h0
  have hab (z : ℂ) := (cubic_complex_eq_zero_iff (a z) (b z)).mp fun ζ ↦ by
    rw [← mkPlaneSymmetricTensorField₃_diag ha hb z ζ, h0, SymmetricTensorField.zero_apply,
      _root_.zero_apply]
  rcases hne with ha0 | hb0
  · exact ha0 (funext fun z ↦ (hab z).1)
  · exact hb0 (funext fun z ↦ (hab z).2)

private theorem planeConstField_toWithMetric {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z} (u z : ℂ) :
    planeConstField hlam hpos u (toWithMetric _ z) = (planeTangentEquiv _).symm u :=
  (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).injective <| by
    rw [planeTangentEquiv_planeConstField, ContinuousLinearEquiv.apply_symm_apply]

private theorem exists_complex_coords_of_tensor₃ {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam}
    {hpos : ∀ z, 0 < lam z}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 3) :
    ∃ (a b : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b),
      f = mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb ∧
      ∀ Γ : Submodule ℤ ℂ, IsPeriodicSymmetricTensorField Γ f →
        IsLatticePeriodic Γ a ∧ IsLatticePeriodic Γ b := by
  let vec3 {α : Type} (x₀ x₁ x₂ : α) : Fin 3 → α :=
    fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂
  let comp (v₀ v₁ v₂ : ℂ) (z : ℂ) : ℝ :=
    let x := toWithMetric (isothermalPlaneMetric hlam hpos) z
    f x (vec3 ((planeTangentEquiv x).symm v₀)
      ((planeTangentEquiv x).symm v₁) ((planeTangentEquiv x).symm v₂))
  have hcomp_sm (v₀ v₁ v₂ : ℂ) : ContDiff ℝ ∞ (comp v₀ v₁ v₂) := by
    have hev : comp v₀ v₁ v₂ =
        (fun x : IsothermalPlane hlam hpos ↦
          f x (vec3 (planeConstField hlam hpos v₀ x) (planeConstField hlam hpos v₁ x)
            (planeConstField hlam hpos v₂ x))) ∘ toWithMetric _ := funext fun z ↦ by
      simp only [comp, Function.comp_apply, planeConstField_toWithMetric]
    rw [hev]
    refine contMDiff_iff_contDiff.mp ((f.contMDiff_eval _ fun i ↦ ?_).comp contMDiff_toWithMetric)
    fin_cases i <;> exact contMDiff_planeConstField _
  let f₁₁₁ := comp 1 1 1; let f₁₁₂ := comp 1 1 Complex.I
  let f₁₂₂ := comp 1 Complex.I Complex.I; let f₂₂₂ := comp Complex.I Complex.I Complex.I
  let a : ℂ → ℂ := fun z ↦
    (((f₁₁₁ z - 3 * f₁₂₂ z) / 8 : ℝ) : ℂ) + Complex.I * (((f₂₂₂ z - 3 * f₁₁₂ z) / 8 : ℝ) : ℂ)
  let b : ℂ → ℂ := fun z ↦
    ((3 * (f₁₁₁ z + f₁₂₂ z) / 8 : ℝ) : ℂ) +
      Complex.I * ((-3 * (f₂₂₂ z + f₁₁₂ z) / 8 : ℝ) : ℂ)
  have h_re_sm {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun z ↦ (g z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have ha : ContDiff ℝ ∞ a := by
    dsimp only [a, f₁₁₁, f₁₁₂, f₁₂₂, f₂₂₂]
    exact (h_re_sm (((hcomp_sm 1 1 1).sub
      ((contDiff_const (c := (3 : ℝ))).mul (hcomp_sm 1 Complex.I Complex.I))).div_const 8)).add
      ((contDiff_const (c := Complex.I)).mul (h_re_sm (((hcomp_sm Complex.I Complex.I Complex.I).sub
        ((contDiff_const (c := (3 : ℝ))).mul (hcomp_sm 1 1 Complex.I))).div_const 8)))
  have hb : ContDiff ℝ ∞ b := by
    dsimp only [b, f₁₁₁, f₁₁₂, f₁₂₂, f₂₂₂]
    exact (h_re_sm (((contDiff_const (c := (3 : ℝ))).mul ((hcomp_sm 1 1 1).add
      (hcomp_sm 1 Complex.I Complex.I))).div_const 8)).add
      ((contDiff_const (c := Complex.I)).mul (h_re_sm (((contDiff_const (c := (-3 : ℝ))).mul
        ((hcomp_sm Complex.I Complex.I Complex.I).add (hcomp_sm 1 1 Complex.I))).div_const 8)))
  refine ⟨a, b, ha, hb, SymmetricTensorField.ext_diag.mpr fun x w ↦ ?_, fun Γ hf ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z, x = toWithMetric _ z :=
      ⟨x.ofWithMetric, (toWithMetric_ofWithMetric _ x).symm⟩
    set ζ : ℂ := planeTangentEquiv (toWithMetric _ z) w
    rw [((planeTangentEquiv _).symm_apply_apply w).symm, mkPlaneSymmetricTensorField₃_diag]
    set e₁ := (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).symm 1
    set e₂ := (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).symm Complex.I
    have hζ : (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).symm ζ =
        ζ.re • e₁ + ζ.im • e₂ :=
      (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).injective <| by
        simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, e₁, e₂]
        apply Complex.ext <;> simp [Complex.real_smul]
    have hperm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℂ) (toWithMetric _ z)) :
        f (toWithMetric _ z) (v ∘ σ) = f (toWithMetric _ z) v :=
      f.map_comp_perm (toWithMetric _ z) σ v
    have h121 : f (toWithMetric _ z) (vec3 e₁ e₂ e₁) = f₁₁₂ z := by
      convert hperm (Equiv.swap 1 2) (vec3 e₁ e₁ e₂) using 2; ext i; fin_cases i <;> rfl
    have h211 : f (toWithMetric _ z) (vec3 e₂ e₁ e₁) = f₁₁₂ z := by
      convert hperm (Equiv.swap 0 2) (vec3 e₁ e₁ e₂) using 2; ext i; fin_cases i <;> rfl
    have h212 : f (toWithMetric _ z) (vec3 e₂ e₁ e₂) = f₁₂₂ z := by
      convert hperm (Equiv.swap 0 1) (vec3 e₁ e₂ e₂) using 2; ext i; fin_cases i <;> rfl
    have h221 : f (toWithMetric _ z) (vec3 e₂ e₂ e₁) = f₁₂₂ z := by
      convert hperm (Equiv.swap 0 2) (vec3 e₁ e₂ e₂) using 2; ext i; fin_cases i <;> rfl
    have hs_idx (i : Fin 3) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℂ) (toWithMetric _ z)) :
        f (toWithMetric _ z) (Function.update v i (ζ.re • e₁ + ζ.im • e₂)) =
          ζ.re * f (toWithMetric _ z) (Function.update v i e₁) +
            ζ.im * f (toWithMetric _ z) (Function.update v i e₂) := by
      rw [(f (toWithMetric _ z)).map_update_add, (f (toWithMetric _ z)).map_update_smul,
        (f (toWithMetric _ z)).map_update_smul, smul_eq_mul, smul_eq_mul]
    have u0 (u v w : TangentSpace 𝓘(ℝ, ℂ) (toWithMetric _ z)) :
        Function.update (vec3 u v w) 0 e₁ = vec3 e₁ v w ∧
        Function.update (vec3 u v w) 0 e₂ = vec3 e₂ v w :=
      ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    have u1 (u v : TangentSpace 𝓘(ℝ, ℂ) (toWithMetric _ z)) :
        vec3 u (ζ.re • e₁ + ζ.im • e₂) v =
          Function.update (vec3 u e₁ v) 1 (ζ.re • e₁ + ζ.im • e₂) ∧
        Function.update (vec3 u e₁ v) 1 e₁ = vec3 u e₁ v ∧
        Function.update (vec3 u e₁ v) 1 e₂ = vec3 u e₂ v :=
      ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    have u2 (u v : TangentSpace 𝓘(ℝ, ℂ) (toWithMetric _ z)) :
        vec3 u v (ζ.re • e₁ + ζ.im • e₂) =
          Function.update (vec3 u v e₁) 2 (ζ.re • e₁ + ζ.im • e₂) ∧
        Function.update (vec3 u v e₁) 2 e₁ = vec3 u v e₁ ∧
        Function.update (vec3 u v e₁) 2 e₂ = vec3 u v e₂ :=
      ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    rw [show (fun _ : Fin 3 ↦ (planeTangentEquiv (toWithMetric _ z)).symm ζ) =
        Function.update (vec3 (ζ.re • e₁ + ζ.im • e₂) (ζ.re • e₁ + ζ.im • e₂)
          (ζ.re • e₁ + ζ.im • e₂)) 0 (ζ.re • e₁ + ζ.im • e₂) by
        ext i; fin_cases i <;> exact hζ,
      hs_idx, (u0 _ _ _).1, (u0 _ _ _).2]
    simp only [(u1 _ _).1, hs_idx, (u1 _ _).2.1, (u1 _ _).2.2]
    simp only [(u2 _ _).1, hs_idx, (u2 _ _).2.1, (u2 _ _).2.2]
    rw [h121, h211, h212, h221]
    change _ = 2 * (a z * ζ ^ 3 + b z * ζ ^ 2 * conj ζ).re
    dsimp only [a, b, f₁₁₁, f₁₁₂, f₁₂₂, f₂₂₂, comp, vec3, e₁, e₂]
    simp only [pow_three, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, conj_re, conj_im]
    ring
  · have hcomp_per (v₀ v₁ v₂ : ℂ) : IsLatticePeriodic Γ (comp v₀ v₁ v₂) :=
      isLatticePeriodic_iff.mpr fun γ hγ z ↦ by
        convert (isPeriodicSymmetricTensorField_iff.mp hf) γ hγ z (vec3 v₀ v₁ v₂) using 2 <;>
          (ext i; fin_cases i <;> rfl)
    refine ⟨isLatticePeriodic_iff.mpr fun γ hγ z ↦ ?_, isLatticePeriodic_iff.mpr fun γ hγ z ↦ ?_⟩
    · dsimp only [a, f₁₁₁, f₁₁₂, f₁₂₂, f₂₂₂]
      simp only [(isLatticePeriodic_iff.mp (hcomp_per _ _ _)) γ hγ z]
    · dsimp only [b, f₁₁₁, f₁₁₂, f₁₂₂, f₂₂₂]
      simp only [(isLatticePeriodic_iff.mp (hcomp_per _ _ _)) γ hγ z]

private theorem conj_wzDeriv_ofReal (f : ℂ → ℝ) (z : ℂ) :
    conj (wzDeriv (fun y ↦ (f y : ℂ)) z) = wzBarDeriv (fun y ↦ (f y : ℂ)) z := by
  rw [wzDeriv_ofReal_eq, wzBarDeriv_ofReal_eq]; apply Complex.ext <;> simp

private theorem wzDeriv_const_mul_add {a b : ℂ → ℂ} {c d : ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    wzDeriv (fun y ↦ a y * c + b y * d) z = wzDeriv a z * c + wzDeriv b z * d := by
  rw [wzDeriv_apply, show (fun y ↦ a y * c + b y * d) = (fun y ↦ a y * c) + (fun y ↦ b y * d)
    from rfl, ((ha.hasFDerivAt.mul_const c).add (hb.hasFDerivAt.mul_const d)).fderiv]
  simp [wzDeriv_apply, smul_eq_mul]; ring
private theorem wzBarDeriv_const_mul_add {a b : ℂ → ℂ} {c d : ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    wzBarDeriv (fun y ↦ a y * c + b y * d) z = wzBarDeriv a z * c + wzBarDeriv b z * d := by
  rw [wzBarDeriv_apply, show (fun y ↦ a y * c + b y * d) = (fun y ↦ a y * c) + (fun y ↦ b y * d)
    from rfl, ((ha.hasFDerivAt.mul_const c).add (hb.hasFDerivAt.mul_const d)).fderiv]
  simp [wzBarDeriv_apply, smul_eq_mul]; ring
private theorem wzDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wzDeriv (fun y ↦ f y * g y) z = wzDeriv f z * g z + f z * wzDeriv g z := by
  rw [wzDeriv_apply, show (fun y ↦ f y * g y) = f * g from rfl,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]; simp [wzDeriv_apply, smul_eq_mul]; ring
private theorem wzBarDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wzBarDeriv (fun y ↦ f y * g y) z = wzBarDeriv f z * g z + f z * wzBarDeriv g z := by
  rw [wzBarDeriv_apply, show (fun y ↦ f y * g y) = f * g from rfl,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]; simp [wzBarDeriv_apply, smul_eq_mul]; ring
private theorem wzDeriv_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wzDeriv (fun y ↦ (f y)⁻¹) z = -((f z)⁻¹ ^ 2) * wzDeriv f z := by
  have hev : (fun y ↦ f y * f⁻¹ y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
    ((hf.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hf0).mono fun _ ↦ mul_inv_cancel₀
  have hprod : wzDeriv (fun y ↦ f y * f⁻¹ y) z = 0 := by rw [wzDeriv_apply, hev.fderiv_eq]; simp
  rw [wzDeriv_mul hf (hf.inv hf0)] at hprod; apply mul_left_cancel₀ hf0
  calc f z * wzDeriv (fun y ↦ (f y)⁻¹) z = -((f z)⁻¹ * wzDeriv f z) := by linear_combination hprod
    _ = f z * (-((f z)⁻¹ ^ 2) * wzDeriv f z) := by field_simp [hf0]
private theorem wzBarDeriv_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wzBarDeriv (fun y ↦ (f y)⁻¹) z = -((f z)⁻¹ ^ 2) * wzBarDeriv f z := by
  have hev : (fun y ↦ f y * f⁻¹ y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
    ((hf.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hf0).mono fun _ ↦ mul_inv_cancel₀
  have hprod : wzBarDeriv (fun y ↦ f y * f⁻¹ y) z = 0 := by
    rw [wzBarDeriv_apply, hev.fderiv_eq]; simp
  rw [wzBarDeriv_mul hf (hf.inv hf0)] at hprod; apply mul_left_cancel₀ hf0
  calc f z * wzBarDeriv (fun y ↦ (f y)⁻¹) z = -((f z)⁻¹ * wzBarDeriv f z) := by
        linear_combination hprod
    _ = f z * (-((f z)⁻¹ ^ 2) * wzBarDeriv f z) := by field_simp [hf0]
private theorem wzDeriv_ofReal_linComb {p q : ℂ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (z : ℂ) :
    wzDeriv (fun y ↦ (q y : ℂ) + Complex.I * (p y : ℂ)) z =
      ((1 / 2 : ℝ) : ℂ) * (((partialX q z + partialY p z : ℝ) : ℂ) +
        Complex.I * ((partialX p z - partialY q z : ℝ) : ℂ)) := by
  have hqd := Complex.ofRealCLM.differentiableAt.comp z (hq.differentiable (by simp) z)
  have hpd := Complex.ofRealCLM.differentiableAt.comp z (hp.differentiable (by simp) z)
  rw [wzDeriv_apply, show (fun y ↦ (q y : ℂ) + Complex.I * (p y : ℂ)) =
      (⇑Complex.ofRealCLM ∘ q) + Complex.I • (⇑Complex.ofRealCLM ∘ p) from
    funext fun y ↦ by simp [smul_eq_mul],
    (hqd.hasFDerivAt.add (hpd.hasFDerivAt.const_smul Complex.I)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_def, Complex.ofRealCLM_apply,
    partialX_ofReal_comp, partialY_ofReal_comp]
  apply Complex.ext <;> simp
private theorem wzBarDeriv_ofReal_linComb {p q : ℂ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (z : ℂ) :
    wzBarDeriv (fun y ↦ (q y : ℂ) + Complex.I * (p y : ℂ)) z =
      ((1 / 2 : ℝ) : ℂ) * (((partialX q z - partialY p z : ℝ) : ℂ) +
        Complex.I * ((partialY q z + partialX p z : ℝ) : ℂ)) := by
  have hqd := Complex.ofRealCLM.differentiableAt.comp z (hq.differentiable (by simp) z)
  have hpd := Complex.ofRealCLM.differentiableAt.comp z (hp.differentiable (by simp) z)
  rw [wzBarDeriv_apply, show (fun y ↦ (q y : ℂ) + Complex.I * (p y : ℂ)) =
      (⇑Complex.ofRealCLM ∘ q) + Complex.I • (⇑Complex.ofRealCLM ∘ p) from
    funext fun y ↦ by simp [smul_eq_mul],
    (hqd.hasFDerivAt.add (hpd.hasFDerivAt.const_smul Complex.I)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_def, Complex.ofRealCLM_apply,
    partialX_ofReal_comp, partialY_ofReal_comp]
  apply Complex.ext <;> simp <;> ring

private theorem innerDeriv_mkPlaneSymmetricTensorField₃_diag {lam : ℂ → ℝ}
    {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z ζ : ℂ) :
    innerDeriv (mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb)
        (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm ζ) =
      2 * (((lam z : ℂ) ^ 3 * wzDeriv (fun y ↦ (lam y : ℂ)⁻¹ ^ 3 * a y) z) * ζ ^ 4 +
        (wzBarDeriv a z + (lam z : ℂ) ^ 2 * wzDeriv (fun y ↦ (lam y : ℂ)⁻¹ ^ 2 * b y) z) *
          ζ ^ 3 * conj ζ +
        ((lam z : ℂ) * wzBarDeriv (fun y ↦ (lam y : ℂ)⁻¹ * b y) z) *
          (ζ ^ 2 * conj ζ ^ 2)).re := by
  let f := mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb
  rw [innerDeriv_isothermalPlane_diag_succ f z ζ]
  have ha_d : DifferentiableAt ℝ a z := ha.differentiable (by simp) z
  have hb_d : DifferentiableAt ℝ b z := hb.differentiable (by simp) z
  have hab_d : DifferentiableAt ℝ (fun y ↦ a y * ζ ^ 3 + b y * (ζ ^ 2 * conj ζ)) z :=
    (ha_d.mul_const (ζ ^ 3)).add (hb_d.mul_const (ζ ^ 2 * conj ζ))
  have h1 : _root_.fderiv ℝ
      (fun y ↦ f (toWithMetric _ y) (fun _ ↦ (planeTangentEquiv _).symm ζ)) z ζ =
      2 * ((wzDeriv a z * ζ + wzBarDeriv a z * conj ζ) * ζ ^ 3 +
        (wzDeriv b z * ζ + wzBarDeriv b z * conj ζ) * ζ ^ 2 * conj ζ).re := by
    rw [show (fun y ↦ f (toWithMetric _ y) (fun _ ↦ (planeTangentEquiv _).symm ζ)) =
        (2 : ℝ) • (⇑Complex.reCLM ∘ fun y ↦ a y * (ζ ^ 3) + b y * (ζ ^ 2 * conj ζ)) from
          funext fun y ↦ by
            dsimp only [f]; rw [mkPlaneSymmetricTensorField₃_diag]; simp [smul_eq_mul, mul_assoc],
      fderiv_const_smul (Complex.reCLM.differentiableAt.comp z hab_d)]
    simp only [smul_apply, smul_eq_mul, Function.comp_def, Complex.reCLM_apply]
    rw [fderiv_re_eq_wzDeriv hab_d ζ,
      wzDeriv_const_mul_add ha_d hb_d, wzBarDeriv_const_mul_add ha_d hb_d]
    congr 2; ring
  let w := conformalAccel lam z ζ
  let x := toWithMetric (isothermalPlaneMetric hlam hpos) z
  have hupd : Function.update (fun _ : Fin 3 ↦ (planeTangentEquiv x).symm ζ) 0
      ((planeTangentEquiv x).symm w) =
      fun i : Fin 3 ↦ (planeTangentEquiv x).symm (Function.update (fun _ : Fin 3 ↦ ζ) 0 w i) := by
    ext i; fin_cases i <;> rfl
  have h2 : (((2 : ℕ) : ℝ) + 1) * f (toWithMetric _ z)
      (Function.update (fun _ ↦ (planeTangentEquiv _).symm ζ) 0 ((planeTangentEquiv _).symm w)) =
      2 * (3 * a z * w * ζ ^ 2 + b z * (2 * w * ζ * conj ζ + conj w * ζ ^ 2)).re := by
    change (((2 : ℕ) : ℝ) + 1) * mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb x
      (Function.update (fun _ : Fin 3 ↦ (planeTangentEquiv x).symm ζ) 0
        ((planeTangentEquiv x).symm w)) = _
    rw [hupd, mkPlaneSymmetricTensorField₃_apply ha hb z]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20]
    rw [← mul_assoc, show (((2 : ℕ) : ℝ) + 1) * 2 = 2 * 3 by norm_num, mul_assoc]
    congr 1; rw [← Complex.re_ofReal_mul]; congr 1; push_cast; ring
  let L : ℂ → ℂ := fun y ↦ (lam y : ℂ)
  let α : ℂ := (L z)⁻¹ * wzDeriv L z
  have hL_d : DifferentiableAt ℝ L z := Complex.ofRealCLM.differentiableAt.comp z
    (hlam.differentiable (by simp) z)
  have hL0 : L z ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos z).ne'
  have hLinv_d : DifferentiableAt ℝ (fun y ↦ (L y)⁻¹) z := hL_d.inv hL0
  have hLinv2_d : DifferentiableAt ℝ (fun y ↦ (L y)⁻¹ * (L y)⁻¹) z := hLinv_d.mul hLinv_d
  have hLinv3_d : DifferentiableAt ℝ (fun y ↦ (L y)⁻¹ * ((L y)⁻¹ * (L y)⁻¹)) z :=
    hLinv_d.mul hLinv2_d
  have hterm1 : (L z) ^ 3 * wzDeriv (fun y ↦ (L y)⁻¹ ^ 3 * a y) z = wzDeriv a z - 3 * α * a z := by
    rw [show (fun y ↦ (L y)⁻¹ ^ 3 * a y) = fun y ↦ ((L y)⁻¹ * ((L y)⁻¹ * (L y)⁻¹)) * a y from
        funext fun y ↦ by ring,
      wzDeriv_mul hLinv3_d ha_d, wzDeriv_mul hLinv_d hLinv2_d, wzDeriv_mul hLinv_d hLinv_d,
      wzDeriv_inv hL_d hL0]
    dsimp only [α]; field_simp [hL0]; ring
  have hterm2 : (L z) ^ 2 * wzDeriv (fun y ↦ (L y)⁻¹ ^ 2 * b y) z = wzDeriv b z - 2 * α * b z := by
    rw [show (fun y ↦ (L y)⁻¹ ^ 2 * b y) = fun y ↦ ((L y)⁻¹ * (L y)⁻¹) * b y from
        funext fun y ↦ by ring,
      wzDeriv_mul hLinv2_d hb_d, wzDeriv_mul hLinv_d hLinv_d, wzDeriv_inv hL_d hL0]
    dsimp only [α]; field_simp [hL0]; ring
  have hterm3 : L z * wzBarDeriv (fun y ↦ (L y)⁻¹ * b y) z = wzBarDeriv b z - conj α * b z := by
    rw [wzBarDeriv_mul hLinv_d hb_d, wzBarDeriv_inv hL_d hL0]
    have hL0' : (lam z : ℂ) ≠ 0 := hL0
    dsimp only [α, L]
    simp only [map_mul, map_inv₀, conj_ofReal, conj_wzDeriv_ofReal]; field_simp [hL0']; ring
  rw [h1, h2, ← mul_sub, ← Complex.sub_re]
  congr 2
  change _ = ((L z) ^ 3 * wzDeriv (fun y ↦ (L y)⁻¹ ^ 3 * a y) z) * ζ ^ 4 +
    (wzBarDeriv a z + (L z) ^ 2 * wzDeriv (fun y ↦ (L y)⁻¹ ^ 2 * b y) z) * ζ ^ 3 * conj ζ +
    (L z * wzBarDeriv (fun y ↦ (L y)⁻¹ * b y) z) * (ζ ^ 2 * conj ζ ^ 2)
  dsimp only [w]
  rw [hterm1, hterm2, hterm3, conformalAccel_eq_wzDeriv hlam hpos z ζ]
  simp only [L, α, map_mul, map_pow]; ring

private theorem quartic_complex_eq_zero_iff (A B C : ℂ) :
    (∀ ζ : ℂ, 2 * (A * ζ ^ 4 + B * ζ ^ 3 * conj ζ + C * (ζ ^ 2 * conj ζ ^ 2)).re = 0) ↔
      A = 0 ∧ B = 0 ∧ C.re = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hC⟩ ζ ↦ ?_⟩
  · have h1 := h 1; have hI := h Complex.I
    have h1I := h (1 + Complex.I); have h1mI := h (1 - Complex.I); have h2I := h (2 + Complex.I)
    simp only [mul_one, map_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      conj_I, one_re, one_im, conj_re, conj_im, pow_succ', pow_zero, map_add, map_sub]
      at h1 hI h1I h1mI h2I
    norm_num at h1 hI h1I h1mI h2I
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, ?_⟩ <;>
      (try simp only [zero_re, zero_im]) <;> linarith
  · have hreal : ζ ^ 2 * conj ζ ^ 2 = ((Complex.normSq ζ ^ 2 : ℝ) : ℂ) := by
      rw [show ζ ^ 2 * conj ζ ^ 2 = (ζ * conj ζ) ^ 2 by ring, Complex.mul_conj, Complex.ofReal_pow]
    rw [hA, hB, hreal]
    simp only [zero_mul, zero_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, hC]

private theorem isKillingTensor_mkPlaneSymmetricTensorField₃_iff {lam : ℂ → ℝ}
    {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z} {a b : ℂ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    IsKillingTensor (mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb) ↔
      (∀ z : ℂ, wzDeriv (fun y ↦ (lam y : ℂ)⁻¹ ^ 3 * a y) z = 0) ∧
      (∀ z : ℂ, wzBarDeriv a z + (lam z : ℂ) ^ 2 *
        wzDeriv (fun y ↦ (lam y : ℂ)⁻¹ ^ 2 * b y) z = 0) ∧
      (∀ z : ℂ, (wzBarDeriv (fun y ↦ (lam y : ℂ)⁻¹ * b y) z).re = 0) := by
  rw [isKillingTensor_def, SymmetricTensorField.ext_diag]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ x v ↦ ?_⟩
  · have hpt (z : ℂ) := (quartic_complex_eq_zero_iff _ _ _).mp fun ζ ↦ by
      rw [← innerDeriv_mkPlaneSymmetricTensorField₃_diag ha hb z ζ]
      exact h (toWithMetric _ z) ((planeTangentEquiv _).symm ζ)
    refine ⟨fun z ↦ (mul_eq_zero.mp (hpt z).1).resolve_left
        (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hpos z).ne')),
      fun z ↦ (hpt z).2.1, fun z ↦ ?_⟩
    have hr := (hpt z).2.2; rw [Complex.re_ofReal_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left (hpos z).ne'
  · obtain ⟨z, rfl⟩ : ∃ z, x = toWithMetric _ z :=
      ⟨x.ofWithMetric, (toWithMetric_ofWithMetric _ x).symm⟩
    rw [← (planeTangentEquiv _).symm_apply_apply v,
      innerDeriv_mkPlaneSymmetricTensorField₃_diag ha hb z, SymmetricTensorField.zero_apply]
    exact (quartic_complex_eq_zero_iff _ _ _).mpr ⟨by rw [h1 z, mul_zero], h2 z,
      by rw [Complex.re_ofReal_mul, h3 z, mul_zero]⟩ _

private theorem eq_const_of_wzDeriv_eq_zero {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) (hper : IsLatticePeriodic Γ h)
    (hwz : ∀ z, wzDeriv h z = 0) : ∃ c₀ : ℂ, ∀ z, h z = c₀ := by
  have hzero : (fun z ↦ h z - fourierCoeffLattice Γ h 0) = 0 := by
    refine eq_zero_of_fourierCoeffLattice_eq_zero (Γ := Γ) (hh.continuous.sub continuous_const)
      (isLatticePeriodic_iff.mpr fun γ hγ z ↦ by simp [(isLatticePeriodic_iff.mp hper) γ hγ z])
      fun k ↦ ?_
    rw [show (fun z ↦ h z - fourierCoeffLattice Γ h 0) = h - fun _ ↦ fourierCoeffLattice Γ h 0
      from rfl, fourierCoeffLattice_sub hh.continuous continuous_const]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [fourierCoeffLattice_const_of_ne_zero Γ _ (ZeroMemClass.coe_eq_zero.not.mpr hk0), sub_zero]
      have hmul := fourierCoeffLattice_wzDeriv hh hper k.2
      rw [show wzDeriv h = 0 from funext hwz, fourierCoeffLattice_zero] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left <|
        mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
          ((map_ne_zero (starRingEnd ℂ)).mpr (ZeroMemClass.coe_eq_zero.not.mpr hk0))
  exact ⟨fourierCoeffLattice Γ h 0, fun z ↦ sub_eq_zero.mp (congrFun hzero z)⟩

/-- Traceless Hessian characterization of third-rank Killing tensor fields on an isothermal torus:
`(ℂ / Γ, λ |dz|²)` admits a non-zero third-rank Killing tensor field if and only if there exist
`(c₁, c₂) ≠ (0, 0)` and a smooth function `u : ℂ → ℝ` with `Γ`-periodic gradient `(u_x, u_y)`
solving the traceless Hessian equation `∇∇ u - (1 / 2) (Δ_g u) g = T^c`. -/
theorem proposition_2_1 (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) :
    (∃ F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) 3,
      IsKillingTensor F ∧ F ≠ 0) ↔
    (∃ (c₁ c₂ : ℝ) (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u),
      (c₁, c₂) ≠ (0, 0) ∧
      IsLatticePeriodic Γ (partialX u) ∧
      IsLatticePeriodic Γ (partialY u) ∧
      tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu =
        sourceTensorTc hlam hpos c₁ c₂) := by
  let L : ℂ → ℂ := fun y ↦ (lam y : ℂ)
  have hL_sm : ContDiff ℝ ∞ L := Complex.ofRealCLM.contDiff.comp hlam
  have hL_per : IsLatticePeriodic Γ L := hper.ofReal
  have hL_ne (z : ℂ) : L z ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos z).ne'
  have hLinv_sm : ContDiff ℝ ∞ (fun y ↦ (L y)⁻¹) := hL_sm.inv hL_ne
  have hL_pow_per (m : ℕ) : IsLatticePeriodic Γ (fun y ↦ (L y) ^ m) :=
    isLatticePeriodic_iff.mpr fun γ hγ z ↦ by simp [(isLatticePeriodic_iff.mp hL_per) γ hγ z]
  have hLinv_pow_per (m : ℕ) : IsLatticePeriodic Γ (fun y ↦ (L y)⁻¹ ^ m) :=
    isLatticePeriodic_iff.mpr fun γ hγ z ↦ by simp [L, (isLatticePeriodic_iff.mp hper) γ hγ z]
  have hL_d (z : ℂ) : DifferentiableAt ℝ L z := hL_sm.differentiable (by simp) z
  have hwz_const_L {k : ℂ} {m : ℕ} (z : ℂ) :
      wzDeriv (fun y ↦ k * (L y) ^ m) z = k * (m * (L z) ^ (m - 1) * wzDeriv L z) ∧
      wzBarDeriv (fun y ↦ k * (L y) ^ m) z = k * (m * (L z) ^ (m - 1) * wzBarDeriv L z) := by
    induction m with
    | zero => simp [wzDeriv_apply, wzBarDeriv_apply]
    | succ n ih =>
      have hd := (differentiableAt_const k).mul ((hL_d z).pow n)
      rw [show (fun y ↦ k * (L y) ^ (n + 1)) =
            fun y ↦ (((fun _ ↦ k) * L ^ n : ℂ → ℂ) y) * L y from
          funext fun y ↦ by simp [pow_succ]; ring,
        wzDeriv_mul hd (hL_d z), wzBarDeriv_mul hd (hL_d z), Pi.mul_apply, Pi.pow_apply,
        show wzDeriv ((fun _ ↦ k) * L ^ n) z = wzDeriv (fun y ↦ k * L y ^ n) z from rfl,
        show wzBarDeriv ((fun _ ↦ k) * L ^ n) z = wzBarDeriv (fun y ↦ k * L y ^ n) z from rfl,
        ih.1, ih.2]
      cases n with
      | zero => simp
      | succ m => exact ⟨by push_cast; ring, by push_cast; ring⟩
  have hwzBar_const_L3 (k : ℂ) (z : ℂ) :
      wzBarDeriv (fun y ↦ k * (L y) ^ 3) z = k * (3 * (L z) ^ 2 * wzBarDeriv L z) := by
    simpa using (hwz_const_L (k := k) (m := 3) z).2
  have hwz_linComb_b {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
      wzDeriv (fun y ↦ (L y)⁻¹ * ((partialY u y : ℂ) + Complex.I * (partialX u y : ℂ))) z =
        -((L z)⁻¹ ^ 2) * wzDeriv L z * ((partialY u z : ℂ) + Complex.I * (partialX u z : ℂ)) +
          (L z)⁻¹ * wzDeriv (fun y ↦ (partialY u y : ℂ) + Complex.I * (partialX u y : ℂ)) z := by
    have hLinv_dz : DifferentiableAt ℝ (fun y ↦ (L y)⁻¹) z := (hL_d z).inv (hL_ne z)
    have hlin_d : DifferentiableAt ℝ
        (fun y ↦ (partialY u y : ℂ) + Complex.I * (partialX u y : ℂ)) z :=
      (Complex.ofRealCLM.differentiableAt.comp z ((contDiff_partialY hu).differentiable
        (by simp) z)).add ((differentiableAt_const Complex.I).mul
        (Complex.ofRealCLM.differentiableAt.comp z ((contDiff_partialX hu).differentiable
          (by simp) z)))
    rw [wzDeriv_mul hLinv_dz hlin_d, wzDeriv_inv (hL_d z) (hL_ne z)]
  have hII_iff {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (c₁ c₂ : ℝ) (z : ℂ) :
      wzBarDeriv (fun y ↦ (-(((c₁ : ℂ) - Complex.I * c₂) / 3)) * (L y) ^ 3) z +
          (L z) ^ 2 * wzDeriv (fun y ↦ (L y)⁻¹ * ((partialY u y : ℂ) +
            Complex.I * (partialX u y : ℂ))) z = 0 ↔
        (partialX (partialX u) z - partialY (partialY u) z -
            (lam z)⁻¹ * partialX lam z * partialX u z +
            (lam z)⁻¹ * partialY lam z * partialY u z =
          lam z * (-c₂ * partialX lam z + c₁ * partialY lam z) ∧
          2 * partialX (partialY u) z -
            (lam z)⁻¹ * partialY lam z * partialX u z -
            (lam z)⁻¹ * partialX lam z * partialY u z =
          lam z * (c₁ * partialX lam z + c₂ * partialY lam z)) := by
    simp only [hwzBar_const_L3, hwz_linComb_b hu,
      wzDeriv_ofReal_linComb (contDiff_partialX hu) (contDiff_partialY hu),
      L, wzBarDeriv_ofReal_eq, wzDeriv_ofReal_eq,
      partialX_partialY_comm ((hu.of_le (by simp)).contDiffAt)]
    have h6eq : 6 * ((-(((c₁ : ℂ) - Complex.I * c₂) / 3)) * (3 * ((lam z : ℂ)) ^ 2 *
          (((1 / 2 : ℝ) : ℂ) * ((partialX lam z : ℂ) + Complex.I * (partialY lam z : ℂ)))) +
        ((lam z : ℂ)) ^ 2 * (-(((lam z : ℂ))⁻¹ ^ 2) * (((1 / 2 : ℝ) : ℂ) *
            ((partialX lam z : ℂ) - Complex.I * (partialY lam z : ℂ))) *
          ((partialY u z : ℂ) + Complex.I * (partialX u z : ℂ)) +
          ((lam z : ℂ))⁻¹ * (((1 / 2 : ℝ) : ℂ) *
            (((partialY (partialX u) z + partialY (partialX u) z : ℝ) : ℂ) +
              Complex.I * ((partialX (partialX u) z - partialY (partialY u) z : ℝ) : ℂ))))) =
        -3 * ((c₁ : ℂ) - Complex.I * c₂) * ((lam z : ℂ)) ^ 2 *
          ((partialX lam z : ℂ) + Complex.I * (partialY lam z : ℂ)) -
        3 * ((partialX lam z : ℂ) - Complex.I * (partialY lam z : ℂ)) *
          ((partialY u z : ℂ) + Complex.I * (partialX u z : ℂ)) +
        3 * (lam z : ℂ) * (((2 * partialY (partialX u) z : ℝ) : ℂ) +
          Complex.I * ((partialX (partialX u) z - partialY (partialY u) z : ℝ) : ℂ)) := by
      have hne : (lam z : ℂ) ≠ 0 := hL_ne z; field_simp [hne]; push_cast; ring
    refine ⟨fun h ↦ ?_, fun ⟨heq1, heq2⟩ ↦ ?_⟩
    · have h6 := congrArg (fun w : ℂ ↦ 6 * w) h; rw [h6eq, mul_zero] at h6
      have hre := congrArg Complex.re h6; have him := congrArg Complex.im h6
      simp only [zero_re, zero_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, pow_two, neg_re,
        neg_im] at hre him
      refine ⟨?_, ?_⟩ <;> (field_simp [(hpos z).ne']; linarith)
    · apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0); rw [mul_zero, h6eq]
      field_simp [(hpos z).ne'] at heq1 heq2
      apply Complex.ext <;>
        simp only [zero_re, zero_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, pow_two, neg_re,
          neg_im] <;> linarith
  constructor
  · rintro ⟨F, hKF, hFne⟩
    obtain ⟨f, hperf, hKf, hfne⟩ :=
      (exists_nonzero_killingTensor_torus_iff_periodic_plane Γ hlam hpos hper 3).mp ⟨F, hKF, hFne⟩
    obtain ⟨a₀, b₀, ha₀, hb₀, rfl, hper_ab₀⟩ := exists_complex_coords_of_tensor₃ f
    obtain ⟨hpa₀, hpb₀⟩ := hper_ab₀ Γ hperf
    obtain ⟨hI₀, hII₀, hIII₀⟩ := (isKillingTensor_mkPlaneSymmetricTensorField₃_iff ha₀ hb₀).mp hKf
    obtain ⟨c0, hc0_eq⟩ := eq_const_of_wzDeriv_eq_zero
      (((hLinv_sm.pow 3).mul ha₀).of_le (by simp)) ((hLinv_pow_per 3).fun_mul hpa₀) hI₀
    have ha₀_eq (z : ℂ) : a₀ z = c0 * (L z) ^ 3 := by
      calc a₀ z = (L z) ^ 3 * ((L z)⁻¹ ^ 3 * a₀ z) := by field_simp [hL_ne z]
        _ = c0 * (L z) ^ 3 := by rw [hc0_eq z]; ring
    obtain ⟨a, b, ha, hb, hpa, hpb, hI, hII, hIII, ctilde, hctilde_ne, ha_eq⟩ :
        ∃ (a b : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b),
          IsLatticePeriodic Γ a ∧ IsLatticePeriodic Γ b ∧
          (∀ z : ℂ, wzDeriv (fun y ↦ (L y)⁻¹ ^ 3 * a y) z = 0) ∧
          (∀ z : ℂ, wzBarDeriv a z + (L z) ^ 2 * wzDeriv (fun y ↦ (L y)⁻¹ ^ 2 * b y) z = 0) ∧
          (∀ z : ℂ, (wzBarDeriv (fun y ↦ (L y)⁻¹ * b y) z).re = 0) ∧
          ∃ ctilde : ℂ, ctilde ≠ 0 ∧ ∀ z : ℂ, a z = ctilde * (L z) ^ 3 := by
      by_cases hc0 : c0 = 0
      · have ha0_zero : a₀ = 0 := funext fun z ↦ by simp [ha₀_eq z, hc0]
        have hb0_ne : b₀ ≠ 0 := fun hb0 ↦ hfne <| SymmetricTensorField.ext_diag.mpr fun x v ↦ by
          obtain ⟨z, rfl⟩ : ∃ z, x = toWithMetric _ z :=
            ⟨x.ofWithMetric, (toWithMetric_ofWithMetric _ x).symm⟩
          rw [← (planeTangentEquiv _).symm_apply_apply v, mkPlaneSymmetricTensorField₃_diag]
          simp [ha0_zero, hb0]
        have hII_zero (z : ℂ) : wzDeriv (fun y ↦ (L y)⁻¹ ^ 2 * b₀ y) z = 0 := by
          have h := hII₀ z
          rw [ha0_zero, show wzBarDeriv (0 : ℂ → ℂ) z = 0 by simp [wzBarDeriv_apply], zero_add] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (hL_ne z))
        obtain ⟨d₀, hd₀⟩ := eq_const_of_wzDeriv_eq_zero
          (((hLinv_sm.pow 2).mul hb₀).of_le (by simp)) ((hLinv_pow_per 2).fun_mul hpb₀) hII_zero
        have hb₀_eq (z : ℂ) : b₀ z = d₀ * (L z) ^ 2 := by
          calc b₀ z = (L z) ^ 2 * ((L z)⁻¹ ^ 2 * b₀ z) := by field_simp [hL_ne z]
            _ = d₀ * (L z) ^ 2 := by rw [hd₀ z]; ring
        have hd₀_ne : d₀ ≠ 0 := fun hd ↦ hb0_ne (funext fun z ↦ by simp [hb₀_eq z, hd])
        have hd₀_orth (z : ℂ) : (d₀ * wzBarDeriv L z).re = 0 := by
          have h := hIII₀ z
          rw [show (fun y ↦ (L y)⁻¹ * b₀ y) = fun y ↦ d₀ * (L y) ^ 1 from
                funext fun y ↦ by rw [hb₀_eq y, pow_one]; field_simp [hL_ne y],
              (hwz_const_L (k := d₀) (m := 1) z).2] at h; simpa using h
        let ctilde' : ℂ := ((1 / 2 : ℝ) : ℂ) * d₀ ^ 3
        let k' : ℂ := ((3 / 2 : ℝ) : ℂ) * ((Complex.normSq d₀ : ℝ) : ℂ) * d₀
        refine ⟨fun z ↦ ctilde' * (L z) ^ 3, fun z ↦ k' * (L z) ^ 3,
          contDiff_const.mul (hL_sm.pow 3), contDiff_const.mul (hL_sm.pow 3),
          (hL_pow_per 3).const_smul ctilde', (hL_pow_per 3).const_smul k',
          fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, ctilde',
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) (pow_ne_zero 3 hd₀_ne),
          fun _ ↦ rfl⟩
        · have h1 : (fun y ↦ (L y)⁻¹ ^ 3 * (ctilde' * (L y) ^ 3)) = fun _ ↦ ctilde' :=
            funext fun y ↦ by field_simp [hL_ne y]
          rw [h1, wzDeriv_apply, _root_.fderiv_const_apply]; simp
        · rw [show (fun y ↦ (L y)⁻¹ ^ 2 * (k' * (L y) ^ 3)) = fun y ↦ k' * (L y) ^ 1 from
                funext fun y ↦ by rw [pow_one]; field_simp [hL_ne y],
              hwzBar_const_L3, (hwz_const_L (k := k') (m := 1) z).1]
          have hpair : d₀ * wzBarDeriv L z + conj d₀ * wzDeriv L z = 0 := by
            have hconj : wzDeriv (fun y ↦ (lam y : ℂ)) z =
                starRingEnd ℂ (wzBarDeriv (fun y ↦ (lam y : ℂ)) z) := by
              rw [← conj_wzDeriv_ofReal lam z, starRingEnd_self_apply]
            dsimp only [L]; rw [hconj, ← map_mul, Complex.add_conj]
            simpa [L] using congrArg Complex.ofReal (hd₀_orth z)
          simp only [ctilde', k', Complex.normSq_eq_conj_mul_self, Complex.ofReal_div,
            Complex.ofReal_ofNat, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
          calc (1 / 2 : ℂ) * d₀ ^ 3 * (3 * (L z) ^ 2 * wzBarDeriv L z) +
                (L z) ^ 2 * (3 / 2 * (conj d₀ * d₀) * d₀ * wzDeriv L z)
              = ((3 / 2 : ℝ) : ℂ) * d₀ ^ 2 * (L z) ^ 2 *
                  (d₀ * wzBarDeriv L z + conj d₀ * wzDeriv L z) := by push_cast; ring
            _ = 0 := by rw [hpair, mul_zero]
        · have h3 : (fun y ↦ (L y)⁻¹ * (k' * (L y) ^ 3)) = fun y ↦ k' * (L y) ^ 2 :=
            funext fun y ↦ by field_simp [hL_ne y]
          rw [h3, (hwz_const_L (k := k') (m := 2) z).2]
          have h3eq : k' * ((2 : ℕ) * (L z) ^ (2 - 1) * wzBarDeriv L z) =
              ((3 * Complex.normSq d₀ * lam z : ℝ) : ℂ) * (d₀ * wzBarDeriv L z) := by
            dsimp only [k', L]; push_cast; ring
          rw [h3eq, Complex.re_ofReal_mul, hd₀_orth z]; simp
      · exact ⟨a₀, b₀, ha₀, hb₀, hpa₀, hpb₀, hI₀, hII₀, hIII₀, c0, hc0, ha₀_eq⟩
    let c₁ : ℝ := -3 * ctilde.re; let c₂ : ℝ := 3 * ctilde.im
    have hc_ne : (c₁, c₂) ≠ (0, 0) := fun h0 ↦ hctilde_ne <| Complex.ext
      (by have := (Prod.mk.inj h0).1; dsimp only [c₁] at this; simp only [zero_re]; linarith)
      (by have := (Prod.mk.inj h0).2; dsimp only [c₂] at this; simp only [zero_im]; linarith)
    let p : ℂ → ℝ := fun z ↦ ((L z)⁻¹ * b z).im; let q : ℂ → ℝ := fun z ↦ ((L z)⁻¹ * b z).re
    have hp_sm : ContDiff ℝ ∞ p := Complex.imCLM.contDiff.comp (hLinv_sm.mul hb)
    have hq_sm : ContDiff ℝ ∞ q := Complex.reCLM.contDiff.comp (hLinv_sm.mul hb)
    have hLinv_b_per : IsLatticePeriodic Γ (fun y ↦ (L y)⁻¹ * b y) := by
      simpa using (hLinv_pow_per 1).fun_mul hpb
    have hclosed (z : ℂ) : partialY p z = partialX q z := by
      have h3 := hIII z
      rw [show (fun y ↦ (L y)⁻¹ * b y) = fun y ↦ (q y : ℂ) + Complex.I * (p y : ℂ) from
            funext fun y ↦ by dsimp only [p, q]; rw [mul_comm Complex.I, Complex.re_add_im],
          wzBarDeriv_ofReal_linComb hp_sm hq_sm] at h3
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at h3; linarith
    obtain ⟨u, hu, hux, huy⟩ := exists_smooth_potential_of_closed hp_sm hq_sm hclosed
    have hctilde_eq : ctilde = -(((c₁ : ℂ) - Complex.I * c₂) / 3) := by
      apply Complex.ext <;> simp [c₁, c₂, div_eq_mul_inv] <;> ring
    have hb_eq : (fun y ↦ (L y)⁻¹ ^ 2 * b y) =
        fun y ↦ (L y)⁻¹ * ((partialY u y : ℂ) + Complex.I * (partialX u y : ℂ)) := funext fun y ↦ by
      rw [hux, huy]; dsimp only [p, q]
      rw [pow_two, mul_assoc, mul_comm Complex.I, Complex.re_add_im]
    refine ⟨c₁, c₂, u, hu, hc_ne,
      hux ▸ isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.im ((isLatticePeriodic_iff.mp hLinv_b_per) γ hγ z),
      huy ▸ isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.re ((isLatticePeriodic_iff.mp hLinv_b_per) γ hγ z),
      (tracelessHessianPlane_eq_sourceTensorTc_iff hu c₁ c₂).mpr fun z ↦ (hII_iff hu c₁ c₂ z).mp ?_⟩
    have h2 := hII z
    rwa [show a = fun y ↦ (-(((c₁ : ℂ) - Complex.I * c₂) / 3)) * (L y) ^ 3 from
      funext fun y ↦ by rw [ha_eq y, hctilde_eq], hb_eq] at h2
  · rintro ⟨c₁, c₂, u, hu, hc_ne, hux_per, huy_per, heq⟩
    let ctilde : ℂ := -(((c₁ : ℂ) - Complex.I * c₂) / 3)
    let a : ℂ → ℂ := fun z ↦ ctilde * (L z) ^ 3
    let b : ℂ → ℂ := fun z ↦ L z * ((partialY u z : ℂ) + Complex.I * (partialX u z : ℂ))
    have ha : ContDiff ℝ ∞ a := contDiff_const.mul (hL_sm.pow 3)
    have hb : ContDiff ℝ ∞ b :=
      hL_sm.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_partialY hu)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_partialX hu))))
    have hpa : IsLatticePeriodic Γ a := (hL_pow_per 3).const_smul ctilde
    have hpb : IsLatticePeriodic Γ b :=
      hL_per.fun_mul (huy_per.ofReal.fun_add (hux_per.ofReal.const_smul Complex.I))
    let f := mkPlaneSymmetricTensorField₃ (hlam := hlam) (hpos := hpos) ha hb
    refine (exists_nonzero_killingTensor_torus_iff_periodic_plane Γ hlam hpos hper 3).mpr
      ⟨f, isPeriodic_mkPlaneSymmetricTensorField₃ ha hb hpa hpb,
        (isKillingTensor_mkPlaneSymmetricTensorField₃_iff ha hb).mpr ⟨fun z ↦ ?_, fun z ↦ ?_,
          fun z ↦ ?_⟩, mkPlaneSymmetricTensorField₃_ne_zero ha hb (Or.inl fun ha0 ↦ ?_)⟩
    · have h1 : (fun y ↦ (lam y : ℂ)⁻¹ ^ 3 * a y) = fun _ ↦ ctilde := funext fun y ↦ by
        have hne : (lam y : ℂ) ≠ 0 := hL_ne y; dsimp only [a, L]; field_simp [hne]
      rw [h1, wzDeriv_apply, _root_.fderiv_const_apply]; simp
    · have h2 : (fun y ↦ (lam y : ℂ)⁻¹ ^ 2 * b y) =
          fun y ↦ (L y)⁻¹ * ((partialY u y : ℂ) + Complex.I * (partialX u y : ℂ)) :=
        funext fun y ↦ by
          have hne : (lam y : ℂ) ≠ 0 := hL_ne y; dsimp only [b, L]; field_simp [hne]
      rw [h2]; exact (hII_iff hu c₁ c₂ z).mpr
        ((tracelessHessianPlane_eq_sourceTensorTc_iff hu c₁ c₂).mp heq z)
    · have h3 : (fun y ↦ (lam y : ℂ)⁻¹ * b y) =
          fun y ↦ (partialY u y : ℂ) + Complex.I * (partialX u y : ℂ) := funext fun y ↦ by
        have hne : (lam y : ℂ) ≠ 0 := hL_ne y; dsimp only [b, L]; field_simp [hne]
      rw [h3, wzBarDeriv_ofReal_linComb (contDiff_partialX hu) (contDiff_partialY hu),
        partialX_partialY_comm ((hu.of_le (by simp)).contDiffAt)]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    · have ha00 := congrFun ha0 0; dsimp only [a] at ha00
      have hct0 : ctilde = 0 := (mul_eq_zero.mp ha00).resolve_right (pow_ne_zero 3 (hL_ne 0))
      have hre := congrArg Complex.re hct0; have him := congrArg Complex.im hct0
      dsimp only [ctilde] at hre him
      simp [div_eq_mul_inv, zero_re, zero_im] at hre him
      exact hc_ne <| Prod.ext (by linarith) (by linarith)


end Papers.arxiv_2011_09603
