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

public import Papers.arxiv_2011_09603.KillingTensors
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Velocity Polynomials and Geodesic First Integrals of Killing Tensors

This module associates to every smooth symmetric covariant tensor field `f` of rank `m` on a
smooth Riemannian manifold its homogeneous degree-`m` velocity polynomial on the tangent bundle
`T M`, differentiates it along `C²` curves and geodesics, and establishes the equivalence between
the Killing tensor equation `d f = 0` and conservation of the velocity polynomial along all
geodesics (`arXiv:2011.09603v1`, Section 1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.velocityPolynomial`: the homogeneous degree-`m` velocity polynomial
  `F(x, ξ) = f_x(ξ, ..., ξ)` on `TangentBundle I M`.
* `Papers.arxiv_2011_09603.contMDiff_velocityPolynomial`: smoothness of `velocityPolynomial f`.
* `Papers.arxiv_2011_09603.hasDerivAt_velocityPolynomial_along_curve`: differentiation formula
  along any `C²` curve `γ` on an open interval `s`.
* `Papers.arxiv_2011_09603.hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn`,
  `Papers.arxiv_2011_09603.hasDerivAt_velocityPolynomial_of_isGeodesicCurve`: along any geodesic,
  `d/dt F(γ(t), γ'(t)) = (d f)_{γ(t)}(γ'(t), ..., γ'(t))`.
* `Papers.arxiv_2011_09603.isKillingTensor_iff_velocityPolynomial_const_along_geodesics`: a
  symmetric tensor field is a Killing tensor field if and only if its velocity polynomial is
  constant along every open-interval geodesic.

## Source correspondence

* Section 1 (geodesic first-integral characterization of Killing tensor fields):
  `velocityPolynomial`, `contMDiff_velocityPolynomial`, `hasDerivAt_velocityPolynomial_along_curve`,
  `hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn`,
  `hasDerivAt_velocityPolynomial_of_isGeodesicCurve`,
  `isKillingTensor_iff_velocityPolynomial_const_along_geodesics`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold Module Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2011_09603

section VelocityPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The homogeneous degree-`m` velocity polynomial `F ∈ C^∞(T M)` associated to a symmetric
covariant tensor field `f` of rank `m`: `F(x, ξ) = f_x(ξ, ..., ξ)`. -/
def velocityPolynomial {m : ℕ} (f : SymmetricTensorField I M m) (p : TangentBundle I M) : ℝ :=
  f p.proj (fun _ ↦ p.snd)

@[simp]
theorem velocityPolynomial_apply {m : ℕ} (f : SymmetricTensorField I M m)
    (x : M) (ξ : TangentSpace I x) :
    velocityPolynomial f (TotalSpace.mk' E x ξ) = f x (fun _ ↦ ξ) := by rfl

section Smoothness

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Smoothness of `velocityPolynomial f : TangentBundle I M → ℝ`. -/
theorem contMDiff_velocityPolynomial {m : ℕ} (f : SymmetricTensorField I M m) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (velocityPolynomial f) := by
  intro p₀
  let e := trivializationAt E (TangentSpace I : M → Type _) p₀.proj
  let b := Module.finBasis ℝ E
  have hp₀ : p₀.proj ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀.proj
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hp₀
  have hall : ∀ᶠ y in 𝓝 p₀.proj, ∀ i, F i y = e.localFrame b i y :=
    Filter.eventually_all.mpr hFeq
  have hproj_cont : ContinuousAt (TotalSpace.proj : TangentBundle I M → M) p₀ :=
    (contMDiff_proj (IB := I) (TangentSpace I) (n := ∞)).continuous.continuousAt
  have hnear : ∀ᶠ p in 𝓝 p₀,
      velocityPolynomial f p =
        ∑ r : Fin m → Fin (finrank ℝ E),
          (∏ k : Fin m, b.repr (e p).2 (r k)) * f p.proj (fun k ↦ F (r k) p.proj) := by
    filter_upwards [hproj_cont.eventually (e.open_baseSet.mem_nhds hp₀),
      hproj_cont.eventually hall] with p hp_base hpF
    have hp_exp : p.snd = ∑ i : Fin (finrank ℝ E), b.repr (e p).2 i • F i p.proj := by
      have h1 := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hp_base p.snd
      have h2 : e.continuousLinearMapAt ℝ p.proj p.snd = (e p).2 :=
        e.continuousLinearMapAt_apply_of_mem ℝ hp_base p.snd
      rw [h2] at h1
      simpa only [hpF] using h1
    rw [velocityPolynomial_apply]
    change (f p.proj).toMultilinearMap (fun _ ↦ p.snd) = _
    conv_lhs => rw [hp_exp]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(f p.proj).toMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hnear
  refine ContMDiffAt.sum fun r _ ↦ ContMDiffAt.mul ?_ ?_
  · refine ContMDiffAt.prod fun k _ ↦ ?_
    have he_sm : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun p ↦ (e p).2) p₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp contMDiffAt_id).2
    have hcoord : ContDiff ℝ ∞ (fun w : E ↦ b.repr w (r k)) :=
      (LinearMap.toContinuousLinearMap (b.coord (r k))).contDiff
    exact hcoord.contMDiff.contMDiffAt.comp p₀ he_sm
  · exact ((f.contMDiff_eval (fun k ↦ F (r k)) (fun k ↦ hF (r k))).comp
      (contMDiff_proj (IB := I) (TangentSpace I) (n := ∞))).contMDiffAt

end Smoothness

section GeodesicFlow

variable [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Along any `C²` curve `γ` on an open interval `s`, the derivative of
`t ↦ f(γ t)(γ'(t), ..., γ'(t))` is
`(d f)_{γ t}(γ'(t), ..., γ'(t)) + ∑_i f_{γ t}(γ'(t), ..., D_t γ'(t), ..., γ'(t))`. -/
theorem hasDerivAt_velocityPolynomial_along_curve {m : ℕ} (f : SymmetricTensorField I M m)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r))
      (innerDeriv f (γ t) (fun _ ↦ curveVelocity I γ t) +
        ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (acceleration (leviCivitaConnection I M) γ t))) t := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  let b := Module.finBasis ℝ E
  have hx : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  have hall : ∀ᶠ y in 𝓝 (γ t), ∀ l, F l y = e.localFrame b l y :=
    Filter.eventually_all.mpr hFeq
  have hγ_cont : ContinuousAt γ t := hγ.continuousOn.continuousAt (hs.mem_nhds ht)
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by norm_num)
  let c : Fin (finrank ℝ E) → ℝ → ℝ :=
    fun l r ↦ b.coord l (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t) r)
  have hc_diff (l : Fin (finrank ℝ E)) : DifferentiableAt ℝ (c l) t := by
    have hsc := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs.uniqueDiffOn hγ ht hx
    have hvel_eq : ∀ᶠ r in 𝓝 t, curveVelocityWithin I γ s r = curveVelocity I γ r := by
      filter_upwards [hs.mem_nhds ht] with r hr using
        curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr)
    have hsc' : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
      (hsc.differentiableAt (hs.mem_nhds ht)).congr_of_eventuallyEq
        (hvel_eq.mono fun r hr ↦ by simp [sectionCoord_apply, hr])
    exact (LinearMap.toContinuousLinearMap (b.coord l)).differentiableAt.comp t hsc'
  -- Expand `γ'(r) = ∑ l, c l r • F l (γ r)` near `t`:
  have hvel_exp : ∀ᶠ r in 𝓝 t,
      curveVelocity I γ r = ∑ l : Fin (finrank ℝ E), c l r • F l (γ r) := by
    filter_upwards [hγ_cont.eventually (e.open_baseSet.mem_nhds hx),
      hγ_cont.eventually hall] with r hr_base hrF
    have h1 := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hr_base
      (curveVelocity I γ r)
    simpa only [c, b.coord_apply, sectionCoord_apply, hrF] using h1
  have hvt : curveVelocity I γ t = ∑ l : Fin (finrank ℝ E), c l t • F l (γ t) :=
    hvel_exp.self_of_nhds
  -- Freeze the frame coordinates at time `t` to form a smooth ambient vector field `Y` extending
  -- `γ'(t)`. Its covariant derivative along `γ'(t)` cancels the connection part of `D_t γ'(t)`.
  let Y : Π y : M, TangentSpace I y := ∑ l : Fin (finrank ℝ E), c l t • F l
  have hY : CMDiff ∞ (T% Y) := by
    simpa only [Y, Finset.sum_apply] using
      ContMDiff.sum_section (s := Finset.univ) (t := fun l y ↦ (c l t • F l) y)
        fun l _ ↦ (hF l).const_smul_section
  have hYt : Y (γ t) = curveVelocity I γ t := by
    simp only [Y, Finset.sum_apply, Pi.smul_apply, hvt]
  have hnablaY : leviCivitaConnection I M Y (γ t) (curveVelocity I γ t) =
      ∑ l : Fin (finrank ℝ E),
        c l t • leviCivitaConnection I M (F l) (γ t) (curveVelocity I γ t) := by
    have hind : ∀ (A : Finset (Fin (finrank ℝ E))),
        leviCivitaConnection I M (∑ l ∈ A, c l t • F l) (γ t) (curveVelocity I γ t) =
          ∑ l ∈ A, c l t • leviCivitaConnection I M (F l) (γ t) (curveVelocity I γ t) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [(leviCivitaConnection I M).zero]
      | @insert a B haB ih =>
        have hB_sm : CMDiff ∞ (T% (∑ l ∈ B, c l t • F l)) := by
          simpa only [Finset.sum_apply] using
            ContMDiff.sum_section (s := B) (t := fun l y ↦ (c l t • F l) y)
              fun l _ ↦ (hF l).const_smul_section
        have ha_sm : CMDiff ∞ (T% (c a t • F a)) := (hF a).const_smul_section
        rw [Finset.sum_insert haB, Finset.sum_insert haB]
        have hadd := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add (x := γ t)
          (ha_sm.mdifferentiableAt (by simp)) (hB_sm.mdifferentiableAt (by simp))
        have hsm := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (x := γ t)
          (c a t) ((hF a).mdifferentiableAt (by simp))
        rw [congrArg (· (curveVelocity I γ t)) hadd, _root_.add_apply,
          congrArg (· (curveVelocity I γ t)) hsm, _root_.smul_apply, ih]
    exact hind Finset.univ
  -- Acceleration at `t` in the frame `F`:
  have hacc_exp : acceleration (leviCivitaConnection I M) γ t =
      (∑ l : Fin (finrank ℝ E), deriv (c l) t • F l (γ t)) +
        leviCivitaConnection I M Y (γ t) (curveVelocity I γ t) := by
    rw [hnablaY, ← Finset.sum_add_distrib, acceleration_def]
    have hterm_coord (l) : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ c l r • F l (γ r)) (γ t)) t := by
      rw [sectionCoord_fun_smul]
      exact (hc_diff l).smul (differentiableWithinAt_sectionCoord γ (fun r ↦ F l (γ r))
        (((hF l).mdifferentiable (by simp) (γ t)).comp_mdifferentiableWithinAt t
          hγ_diff.mdifferentiableWithinAt) hx |>.differentiableAt Filter.univ_mem)
    have hF_coord (l) : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ F l (γ r)) (γ t)) univ t :=
      differentiableWithinAt_sectionCoord γ (fun r ↦ F l (γ r))
        (((hF l).mdifferentiable (by simp) (γ t)).comp_mdifferentiableWithinAt t
          hγ_diff.mdifferentiableWithinAt) hx
    rw [← alongCurveWithin_univ,
      alongCurveWithin_congr (leviCivitaConnection I M) γ _
        (mem_nhdsWithin_of_mem_nhds hvel_exp) hvel_exp.self_of_nhds]
    have hsum_ac : ∀ (A : Finset (Fin (finrank ℝ E))),
        alongCurveWithin (leviCivitaConnection I M) γ
          (fun r ↦ ∑ l ∈ A, c l r • F l (γ r)) univ t =
          ∑ l ∈ A, (deriv (c l) t • F l (γ t) +
            c l t • leviCivitaConnection I M (F l) (γ t) (curveVelocity I γ t)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a B haB ih =>
        have hB_coord : DifferentiableWithinAt ℝ
            (sectionCoord ℝ (F := E) γ (fun r ↦ ∑ l ∈ B, c l r • F l (γ r)) (γ t)) univ t :=
          differentiableWithinAt_sectionCoord_sum γ fun l _ ↦
            (hterm_coord l).differentiableWithinAt
        have hadd := alongCurveWithin_add (leviCivitaConnection I M) γ
          (fun r ↦ c a r • F a (γ r)) (fun r ↦ ∑ l ∈ B, c l r • F l (γ r)) univ
          (hterm_coord a).differentiableWithinAt hB_coord
        have hfn : (fun r ↦ ∑ l ∈ insert a B, c l r • F l (γ r)) =
            (fun r ↦ c a r • F a (γ r) + ∑ l ∈ B, c l r • F l (γ r)) := by
          ext r; exact Finset.sum_insert haB
        rw [hfn, hadd, Finset.sum_insert haB, ih]
        congr 1
        rw [alongCurveWithin_smul (leviCivitaConnection I M) γ (fun r ↦ F a (γ r)) (c a) univ
          (hc_diff a).differentiableWithinAt (hF_coord a), derivWithin_univ,
          alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ (F a)
            uniqueDiffWithinAt_univ hγ_diff.mdifferentiableWithinAt
            ((hF a).mdifferentiable (by simp) (γ t)), curveVelocityWithin_univ]
    exact hsum_ac Finset.univ
  -- Expand `velocityPolynomial f (curveVelocityLift I γ r)` near `t`:
  have hpoly_eq : (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r)) =ᶠ[𝓝 t]
      fun r ↦ ∑ idx : Fin m → Fin (finrank ℝ E),
        (∏ k : Fin m, c (idx k) r) * f (γ r) (fun k ↦ F (idx k) (γ r)) := by
    filter_upwards [hvel_exp] with r hr
    rw [velocityPolynomial_apply, curveVelocityLift_apply]
    change (f (γ r)).toMultilinearMap (fun _ ↦ curveVelocity I γ r) = _
    rw [hr, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [(f (γ r)).toMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  -- Differentiate the multilinear expansion term by term:
  have hderiv_sum : HasDerivAt
      (fun r ↦ ∑ idx : Fin m → Fin (finrank ℝ E),
        (∏ k : Fin m, c (idx k) r) * f (γ r) (fun k ↦ F (idx k) (γ r)))
      (∑ idx : Fin m → Fin (finrank ℝ E),
        ((∑ i : Fin m, (∏ k ∈ Finset.univ.erase i, c (idx k) t) * deriv (c (idx i)) t) *
          f (γ t) (fun k ↦ F (idx k) (γ t)) +
        (∏ k : Fin m, c (idx k) t) *
          mvfderiv I (fun y ↦ f y (fun k ↦ F (idx k) y)) (γ t) (curveVelocity I γ t))) t := by
    refine HasDerivAt.fun_sum fun idx _ ↦ ?_
    have hprod_d : HasDerivAt (fun r ↦ ∏ k : Fin m, c (idx k) r)
        (∑ i : Fin m, (∏ k ∈ Finset.univ.erase i, c (idx k) t) * deriv (c (idx i)) t) t := by
      simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd fun k _ ↦ (hc_diff (idx k)).hasDerivAt
    have hf_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ f y (fun k ↦ F (idx k) y)) :=
      f.contMDiff_eval (fun k ↦ F (idx k)) (fun k ↦ hF (idx k))
    have hf_d : HasDerivAt (fun r ↦ f (γ r) (fun k ↦ F (idx k) (γ r)))
        (mvfderiv I (fun y ↦ f y (fun k ↦ F (idx k) y)) (γ t) (curveVelocity I γ t)) t := by
      have hc1 := hasDerivWithinAt_comp_curve (hf_sm.mdifferentiableAt (by simp))
        (hasMFDerivWithinAt_curveVelocityWithin (s := univ) hγ_diff.mdifferentiableWithinAt)
      rw [curveVelocityWithin_univ, hasDerivWithinAt_univ] at hc1
      exact hc1
    exact hprod_d.fun_mul hf_d
  -- Cancel the connection terms between `innerDeriv f` and `acceleration`:
  have hinner_plus_acc :
      innerDeriv f (γ t) (fun _ ↦ curveVelocity I γ t) +
        ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (acceleration (leviCivitaConnection I M) γ t)) =
      mvfderiv I (fun y ↦ f y (fun _ ↦ Y y)) (γ t) (curveVelocity I γ t) +
        ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (∑ l : Fin (finrank ℝ E), deriv (c l) t • F l (γ t))) := by
    have hd := innerDeriv_diag f hY (γ t)
    rw [hYt] at hd
    rw [hd]
    have hacc_split :
        ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (acceleration (leviCivitaConnection I M) γ t)) =
        (∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (∑ l : Fin (finrank ℝ E), deriv (c l) t • F l (γ t)))) +
        ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (leviCivitaConnection I M Y (γ t) (curveVelocity I γ t))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hacc_exp, (f (γ t)).map_update_add]
    rw [hacc_split]
    ring
  -- Expand `mvfderiv I (fun y ↦ f y (fun _ ↦ Y y))` by multilinearity with frozen coefficients:
  have hmvf_Y : mvfderiv I (fun y ↦ f y (fun _ ↦ Y y)) (γ t) (curveVelocity I γ t) =
      ∑ idx : Fin m → Fin (finrank ℝ E), (∏ k : Fin m, c (idx k) t) *
        mvfderiv I (fun y ↦ f y (fun k ↦ F (idx k) y)) (γ t) (curveVelocity I γ t) := by
    have hY_fun : (fun y ↦ f y (fun _ ↦ Y y)) =
        fun y ↦ ∑ idx : Fin m → Fin (finrank ℝ E),
          (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y) := by
      ext y
      change (f y).toMultilinearMap (fun _ ↦ Y y) = _
      have hYy : Y y = ∑ l : Fin (finrank ℝ E), c l t • F l y := by
        simp only [Y, Finset.sum_apply, Pi.smul_apply]
      rw [hYy, MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [(f y).toMultilinearMap.map_smul_univ, smul_eq_mul]
      rfl
    rw [hY_fun]
    have hdiff_term (idx : Fin m → Fin (finrank ℝ E)) :
        MDiffAt (fun y ↦ (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y)) (γ t) :=
      (contMDiff_const.mul (f.contMDiff_eval (fun k ↦ F (idx k)) (fun k ↦ hF (idx k))))
        |>.mdifferentiableAt (by simp)
    have hmvf_sum : ∀ (A : Finset (Fin m → Fin (finrank ℝ E))),
        mvfderiv I (fun y ↦ ∑ idx ∈ A,
            (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y)) (γ t)
          (curveVelocity I γ t) =
        ∑ idx ∈ A, (∏ k : Fin m, c (idx k) t) *
          mvfderiv I (fun y ↦ f y (fun k ↦ F (idx k) y)) (γ t) (curveVelocity I γ t) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [mvfderiv_const]
      | @insert a B haB ih =>
        have hsum_fn : (fun y ↦ ∑ idx ∈ insert a B,
            (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y)) =
            fun y ↦ (∏ k : Fin m, c (a k) t) * f y (fun k ↦ F (a k) y) +
              ∑ idx ∈ B, (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y) :=
          funext fun y ↦ Finset.sum_insert haB
        have hB_diff : MDiffAt (fun y ↦ ∑ idx ∈ B,
            (∏ k : Fin m, c (idx k) t) * f y (fun k ↦ F (idx k) y)) (γ t) :=
          (ContMDiff.sum fun idx _ ↦ contMDiff_const.mul
            (f.contMDiff_eval (fun k ↦ F (idx k)) (fun k ↦ hF (idx k)))).mdifferentiableAt
            (by simp)
        have ha_f : MDiffAt (fun y ↦ f y (fun k ↦ F (a k) y)) (γ t) :=
          (f.contMDiff_eval (fun k ↦ F (a k)) (fun k ↦ hF (a k))).mdifferentiableAt (by simp)
        rw [hsum_fn, mvfderiv_fun_add (hdiff_term a) hB_diff, _root_.add_apply,
          Finset.sum_insert haB, ih, mvfderiv_fun_mul mdifferentiableAt_const ha_f, mvfderiv_const]
        simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
          mul_zero, add_zero]
    exact hmvf_sum Finset.univ
  -- Expand the coordinate-derivative sum by multilinearity of `f (γ t)`:
  have hderiv_c_sum :
      ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
          (∑ l : Fin (finrank ℝ E), deriv (c l) t • F l (γ t))) =
      ∑ idx : Fin m → Fin (finrank ℝ E),
        (∑ i : Fin m, (∏ k ∈ Finset.univ.erase i, c (idx k) t) * deriv (c (idx i)) t) *
          f (γ t) (fun k ↦ F (idx k) (γ t)) := by
    trans ∑ i : Fin m, ∑ idx : Fin m → Fin (finrank ℝ E),
        ((∏ k ∈ Finset.univ.erase i, c (idx k) t) * deriv (c (idx i)) t) *
          f (γ t) (fun k ↦ F (idx k) (γ t))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvec : Function.update (fun _ : Fin m ↦ curveVelocity I γ t) i
            (∑ l : Fin (finrank ℝ E), deriv (c l) t • F l (γ t)) =
          fun k : Fin m ↦ ∑ l : Fin (finrank ℝ E),
            (if k = i then deriv (c l) t else c l t) • F l (γ t) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, hvt]
      change (f (γ t)).toMultilinearMap _ = _
      rw [hvec, MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [(f (γ t)).toMultilinearMap.map_smul_univ, smul_eq_mul]
      simp only [RingHom.id_apply]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ if k = i then deriv (c (idx k)) t else c (idx k) t) (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_comm (deriv (c (idx i)) t)]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [← Finset.sum_mul]
  refine (hderiv_sum.congr_of_eventuallyEq hpoly_eq).congr_deriv ?_
  rw [hinner_plus_acc, hmvf_Y, hderiv_c_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- Along any geodesic `γ` on an open set `s`, the derivative of the velocity polynomial
`t ↦ F(γ(t), γ'(t))` equals `(d f)_{γ(t)}(γ'(t), ..., γ'(t))`. -/
theorem hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn {m : ℕ}
    (f : SymmetricTensorField I M m) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsGeodesicCurveOn I γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r))
      (innerDeriv f (γ t) (fun _ ↦ curveVelocity I γ t)) t := by
  have hacc : acceleration (leviCivitaConnection I M) γ t = 0 := by
    rw [← accelerationWithin_of_mem_nhds _ _ (hs.mem_nhds ht)]
    exact hγ.accelerationWithin_eq_zero t ht
  have hsum_zero :
      ∑ i : Fin m, f (γ t) (Function.update (fun _ ↦ curveVelocity I γ t) i
        (acceleration (leviCivitaConnection I M) γ t)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (f (γ t)).map_coord_zero i (by simp [hacc])
  simpa [hsum_zero] using hasDerivAt_velocityPolynomial_along_curve f hs hγ.contMDiffOn ht

/-- Along an all-time geodesic `γ : ℝ → M`, the derivative of `t ↦ F(γ(t), γ'(t))` is
`(d f)_{γ(t)}(γ'(t), ..., γ'(t))`. -/
theorem hasDerivAt_velocityPolynomial_of_isGeodesicCurve {m : ℕ}
    (f : SymmetricTensorField I M m) {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    HasDerivAt (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r))
      (innerDeriv f (γ t) (fun _ ↦ curveVelocity I γ t)) t :=
  hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn f isOpen_univ
    (isGeodesicCurveOn_univ.mpr hγ) (mem_univ t)

/-- **Geodesic first-integral equivalence**: on a boundaryless smooth Riemannian manifold, a
symmetric covariant tensor field `f` is a Killing tensor field (`d f = 0`) if and only if its
velocity polynomial `F(x, ξ) = f_x(ξ, ..., ξ)` is constant along every open-interval geodesic
`γ : (a, b) → M`. -/
theorem isKillingTensor_iff_velocityPolynomial_const_along_geodesics [I.Boundaryless]
    {m : ℕ} (f : SymmetricTensorField I M m) :
    IsKillingTensor f ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsGeodesicCurveOn I γ (Ioo a b) →
        ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
          velocityPolynomial f (curveVelocityLift I γ t₁) =
            velocityPolynomial f (curveVelocityLift I γ t₂) := by
  rw [isKillingTensor_iff]
  refine ⟨fun hf γ a b hγ t₁ ht₁ t₂ ht₂ ↦ ?_, fun hconst x v ↦ ?_⟩
  · refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ ((hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn f isOpen_Ioo hγ hr)
        |>.differentiableAt.differentiableWithinAt))
      (fun r hr ↦ ?_) ht₁ ht₂
    have hd := hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn f isOpen_Ioo hγ hr
    rw [hf (γ r) (curveVelocity I γ r)] at hd
    rw [fderivWithin_of_isOpen isOpen_Ioo hr, hd.hasFDerivAt.fderiv]
    ext
    simp
  · obtain ⟨a, b, _, h0, γ, hγ⟩ := exists_geodesicCurveOnFrom_Ioo (I := I) (M := M) x v
    have hbase := hγ.base_eq
    subst hbase
    have hv : curveVelocity I γ 0 = v := by
      rw [← curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)]
      simpa using hγ.velocity_eq
    have hd := hasDerivAt_velocityPolynomial_of_isGeodesicCurveOn f isOpen_Ioo
      hγ.isGeodesicCurveOn h0
    have heq_const : (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r)) =ᶠ[𝓝 0]
        fun _ ↦ velocityPolynomial f (curveVelocityLift I γ 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with r hr
      exact hconst γ a b hγ.isGeodesicCurveOn r hr 0 h0
    have hd0 : HasDerivAt (fun r ↦ velocityPolynomial f (curveVelocityLift I γ r)) 0 0 :=
      (hasDerivAt_const 0 _).congr_of_eventuallyEq heq_const
    rw [← hv]
    exact hd.unique hd0

end GeodesicFlow

end VelocityPolynomial

end Papers.arxiv_2011_09603
end
