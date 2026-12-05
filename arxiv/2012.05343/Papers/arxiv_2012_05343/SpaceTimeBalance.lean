module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05343.SpaceTimePDE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Affine

/-!
# Space-Time Integral Balance Laws (Section 2, Part 2)

Formalization of Section 2, Part 2 (Equations (4)–(5)) of Patel, Manickam, Trask, Wood, Lee,
Tomas, and Cyr, *Thermodynamically consistent physics-informed neural networks for hyperbolic
systems* (`arXiv:2012.05343`), under standard Lean axioms, extending
`Papers.«arxiv-2012.05343».SpaceTimePDE`:

1. **Boundary surface flux integrals**: `cellBoundaryFluxInt` and `cellBoundaryStateFluxInt` over
   all `2 * (d + 1)` facets of an affine parallelepiped space-time control volume.
2. **Exact Gauss divergence theorem on space-time cells**:
   `cellBoundaryFluxInt_eq_integral_spaceTimeDiv`,
   `cellBoundaryFluxInt_eq_integral_spaceTimeDiv_of_contDiff`,
   `cellBoundaryStateFluxInt_extendedFlux_eq_zero`, and
   `cellBoundaryFluxInt_extendedEntropyFlux_nonpos`.
3. **1D Cartesian control volume specialization**: `cartesianCell1DEquiv`,
   `cellBoundaryFluxInt_cartesian1D`, and `cellBoundaryStateFluxInt_cartesian1D`.
4. **Non-vacuity benchmark witness**: Burgers flux $F(u) = u^2/2$, quadratic entropy-flux pair
   $(u^2, \frac{2}{3}u^3)$, and smooth centered rarefaction profile $u(t, x) = x/(t+1)$ satisfying
   exact differential and integral conservation and entropy balance on $[0, 1] \times [0, 1]$.

## Source correspondence

Corresponds to Section 2 (`\label{spacetimeClawint}`, Equations (4)–(5)) of
`main.tex` (lines 147–163):
- `cellBoundaryFluxInt`, `cellBoundaryStateFluxInt`,
  `cellBoundaryFluxInt_eq_integral_spaceTimeDiv`,
  `cellBoundaryStateFluxInt_extendedFlux_eq_zero`,
  `cellBoundaryFluxInt_extendedEntropyFlux_nonpos`,
  `cellBoundaryStateFluxInt_cartesian1D`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology PaperLib
open scoped Interval

namespace Papers.arxiv_2012_05343

/-! ### 4. Gauss divergence theorem and space-time integral balance laws -/

section SpaceTimeIntegralBalance

/-- Oriented boundary surface flux integral
$\int_{\partial \omega} \bm{Q} \cdot d\bm{A}$ over the `2 * (d + 1)` facets of an affine
parallelepiped space-time control volume $\omega = p_0 + L([0, 1]^{d + 1})$. -/
noncomputable def cellBoundaryFluxInt {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ e : Fin (d + 1) × Bool, NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ e
    (fun z ↦ ∑ k : Fin (d + 1),
      Q z k * NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L e k)

theorem cellBoundaryFluxInt_def {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) :
    cellBoundaryFluxInt L p₀ Q = ∑ e : Fin (d + 1) × Bool,
      NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ e (fun z ↦ ∑ k : Fin (d + 1),
        Q z k * NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L e k) := rfl

/-- Componentwise oriented boundary flux integral
$\int_{\partial \omega} \hat{\bm{F}} \cdot d\bm{A}$ for vector-valued flux fields
$\hat{\bm{F}}$. -/
noncomputable def cellBoundaryStateFluxInt {d P : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ) : Fin P → ℝ :=
  fun p ↦ cellBoundaryFluxInt L p₀ (fun z k ↦ Fhat z k p)

theorem cellBoundaryStateFluxInt_def {d P : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ) :
    cellBoundaryStateFluxInt L p₀ Fhat =
      fun p ↦ cellBoundaryFluxInt L p₀ (fun z k ↦ Fhat z k p) := rfl

@[simp, grind =]
theorem cellBoundaryStateFluxInt_apply {d P : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Fhat : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin P → ℝ) (p : Fin P) :
    cellBoundaryStateFluxInt L p₀ Fhat p = cellBoundaryFluxInt L p₀ (fun z k ↦ Fhat z k p) := rfl

/-- **Exact Gauss divergence theorem on affine parallelepiped space-time control volumes**:
$\int_{\partial \omega} \bm{Q} \cdot d\bm{A} = \int_\omega \mathrm{div}(\bm{Q})\,dz$. -/
theorem cellBoundaryFluxInt_eq_integral_spaceTimeDiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    (Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (s : Set (Fin (d + 1) → ℝ)) (hs : s.Countable)
    (hc : ContinuousOn Q ((fun u ↦ p₀ + L u) '' Set.Icc 0 1))
    (hd : ∀ u ∈ (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) \ s,
      ∀ k : Fin (d + 1), DifferentiableAt ℝ (fun w ↦ Q w k) (p₀ + L u))
    (hi : IntegrableOn (spaceTimeDiv Q) ((fun u ↦ p₀ + L u) '' Set.Icc 0 1)) :
    cellBoundaryFluxInt L p₀ Q =
      ∫ z in (fun u ↦ p₀ + L u) '' Set.Icc 0 1, spaceTimeDiv Q z := by
  let detL : ℝ := LinearMap.det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin (d + 1) → ℝ)
  let sgn : ℝ := if 0 ≤ detL then 1 else -1
  have hsgn_det : sgn * detL = |detL| := by
    by_cases h : 0 ≤ detL <;> simp [sgn, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  let F : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun k z ↦ Q z k
  let F' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    fun k z ↦ fderiv ℝ (fun w ↦ Q w k) z
  have hinj : InjOn (fun u ↦ p₀ + L u) (Set.Icc (0 : Fin (d + 1) → ℝ) 1) :=
    fun _ _ _ _ h ↦ L.injective (add_left_cancel h)
  have hfd : ∀ u ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1, HasFDerivWithinAt (fun v ↦ p₀ + L v)
      (L : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ) (Set.Icc 0 1) u := fun u _ ↦
    ((L : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ).hasFDerivAt.const_add p₀).hasFDerivWithinAt
  have hcov : ∫ z in (fun u ↦ p₀ + L u) '' Set.Icc (0 : Fin (d + 1) → ℝ) 1, spaceTimeDiv Q z =
      |detL| * ∫ u in Set.Icc (0 : Fin (d + 1) → ℝ) 1, spaceTimeDiv Q (p₀ + L u) := by
    simpa [show (L : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ).det = detL from rfl,
      smul_eq_mul, integral_const_mul] using integral_image_eq_integral_abs_det_fderiv_smul volume
        measurableSet_Icc hfd hinj (spaceTimeDiv Q)
  have hi_pull : IntegrableOn (fun u ↦ ∑ k : Fin (d + 1), F' k (p₀ + L u) (Pi.single k 1))
      (Set.Icc 0 1) := by
    have hdet_nz : detL ≠ 0 := fun h0 ↦ by
      have h1 : LinearMap.det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin (d + 1) → ℝ) *
          LinearMap.det (L.symm : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin (d + 1) → ℝ) = 1 := by
        rw [← LinearMap.det_comp]; convert LinearMap.det_id; ext v k; simp
      change detL * _ = 1 at h1; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hdiv_eq : (fun u ↦ ∑ k : Fin (d + 1), F' k (p₀ + L u) (Pi.single k 1)) =
        fun u ↦ |detL|⁻¹ * (|(L : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ).det| •
          spaceTimeDiv Q (p₀ + L u)) := funext fun u ↦ by
      change spaceTimeDiv Q (p₀ + L u) = _
      have hdet_eq : (L : (Fin (d + 1) → ℝ) →L[ℝ] Fin (d + 1) → ℝ).det = detL := rfl
      rw [smul_eq_mul, ← mul_assoc, hdet_eq, inv_mul_cancel₀ (abs_ne_zero.mpr hdet_nz), one_mul]
    rw [hdiv_eq]
    exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_Icc hfd
      hinj (spaceTimeDiv Q)).mp hi).const_mul |detL|⁻¹
  have hdiv := L.integral_divergence_affineFluxPullback p₀ F F' s hs
    (fun k ↦ (continuous_apply k).comp_continuousOn hc)
    (fun u hu k ↦ (hd u hu k).hasFDerivAt) hi_pull
  have hface_id : ∀ j : Fin (d + 1),
      NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ (j, true) (fun z ↦
        ∑ k : Fin (d + 1), Q z k *
          NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, true) k) +
      NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ (j, false) (fun z ↦
        ∑ k : Fin (d + 1), Q z k *
          NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, false) k) =
      sgn * ((∫ y in Set.Icc (0 : Fin d → ℝ) 1, L.affineFluxPullback p₀ F j (j.insertNth 1 y)) -
        ∫ y in Set.Icc (0 : Fin d → ℝ) 1, L.affineFluxPullback p₀ F j (j.insertNth 0 y)) :=
    fun j ↦ by
      have hpt : ∀ (b : Bool) (y : Fin d → ℝ),
          |detL| * (∑ k : Fin (d + 1), Q (p₀ + L (j.insertNth (if b then 1 else 0) y)) k *
            NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, b) k) =
          (if b then (1 : ℝ) else -1) *
            (sgn * L.affineFluxPullback p₀ F j (j.insertNth (if b then 1 else 0) y)) :=
        fun b y ↦ by
          simp only [NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal_def,
            ContinuousLinearEquiv.affineFluxPullback_apply, F, smul_eq_mul]
          have h1 : ∑ k : Fin (d + 1), Q (p₀ + L (j.insertNth (if b then 1 else 0) y)) k *
                ((if b then (1 : ℝ) else -1) * L.symm (Pi.single k 1) j) =
              (if b then (1 : ℝ) else -1) * ∑ k : Fin (d + 1),
                L.symm (Pi.single k 1) j * Q (p₀ + L (j.insertNth (if b then 1 else 0) y)) k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          change |detL| * (∑ k : Fin (d + 1), Q (p₀ + L (j.insertNth (if b then 1 else 0) y)) k *
              ((if b then (1 : ℝ) else -1) * L.symm (Pi.single k 1) j)) =
            (if b then (1 : ℝ) else -1) * (sgn * (detL * ∑ k : Fin (d + 1),
              L.symm (Pi.single k 1) j * Q (p₀ + L (j.insertNth (if b then 1 else 0) y)) k))
          rw [h1, ← hsgn_det]; ring
      simp only [NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_def]
      rw [← integral_const_mul, ← integral_const_mul]
      have hptT : (fun y ↦ |LinearMap.det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin (d + 1) → ℝ)| *
          ∑ k, Q (p₀ + L (j.insertNth (if True then 1 else 0) y)) k *
            NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, true) k) =
          fun y ↦ sgn * L.affineFluxPullback p₀ F j (j.insertNth 1 y) := funext fun y ↦ by
        simpa using hpt true y
      have hptF : (fun y ↦ |LinearMap.det (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] Fin (d + 1) → ℝ)| *
          ∑ k, Q (p₀ + L (j.insertNth (if false = true then 1 else 0) y)) k *
            NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, false) k) =
          fun y ↦ -(sgn * L.affineFluxPullback p₀ F j (j.insertNth 0 y)) := funext fun y ↦ by
        have h := hpt false y
        change |detL| * ∑ k, Q (p₀ + L (j.insertNth 0 y)) k *
          NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, false) k =
          -(sgn * L.affineFluxPullback p₀ F j (j.insertNth 0 y))
        simpa using h
      rw [hptT, hptF, integral_neg, integral_const_mul, integral_const_mul]; ring
  rw [cellBoundaryFluxInt_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, hface_id, ← Finset.mul_sum]
  have hdiv' : ∑ j : Fin (d + 1),
        ((∫ y in Set.Icc (0 : Fin d → ℝ) 1, L.affineFluxPullback p₀ F j (j.insertNth 1 y)) -
          ∫ y in Set.Icc (0 : Fin d → ℝ) 1, L.affineFluxPullback p₀ F j (j.insertNth 0 y)) =
      detL * ∫ u in Set.Icc (0 : Fin (d + 1) → ℝ) 1, spaceTimeDiv Q (p₀ + L u) := by
    simpa [detL, F', spaceTimeDiv_def, smul_eq_mul] using hdiv.symm
  rw [hdiv', ← mul_assoc, hsgn_det, hcov]

/-- Gauss divergence theorem for globally $C^1$ fields on affine parallelepiped space-time
control volumes. -/
theorem cellBoundaryFluxInt_eq_integral_spaceTimeDiv_of_contDiff {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    {Q : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} (hQ : ContDiff ℝ 1 Q) :
    cellBoundaryFluxInt L p₀ Q =
      ∫ z in (fun u ↦ p₀ + L u) '' Set.Icc 0 1, spaceTimeDiv Q z :=
  cellBoundaryFluxInt_eq_integral_spaceTimeDiv L p₀ Q ∅ countable_empty hQ.continuous.continuousOn
    (fun u _ k ↦ ((contDiff_pi.mp hQ) k).differentiable one_ne_zero (p₀ + L u))
    ((continuous_finsetSum _ fun k _ ↦ (((contDiff_pi.mp hQ) k).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      (isCompact_Icc.image (continuous_const.add L.continuous)))

/-- Integral conservation law on an affine parallelepiped space-time control volume $\omega$:
if $\mathrm{div}(\hat{\bm{F}}) = 0$ on the interior of $\omega$, then
$\int_{\partial \omega} \hat{\bm{F}} \cdot d\bm{A} = 0$. -/
theorem cellBoundaryStateFluxInt_extendedFlux_eq_zero {d P : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    {F : (Fin P → ℝ) → Fin d → Fin P → ℝ} {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hu_cont : ContinuousOn u ((fun v ↦ p₀ + L v) '' Set.Icc 0 1))
    (hF_cont : ContinuousOn F (u '' ((fun v ↦ p₀ + L v) '' Set.Icc 0 1)))
    (hu_diff : ∀ v ∈ Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u (p₀ + L v))
    (hF_diff : ∀ v ∈ Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ F (u (p₀ + L v)))
    (hclaw : ∀ v ∈ Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1,
      spaceTimeFluxDiv (extendedFlux F u) (p₀ + L v) = 0) :
    cellBoundaryStateFluxInt L p₀ (extendedFlux F u) = 0 := by
  ext p; rw [cellBoundaryStateFluxInt_apply, Pi.zero_apply]
  have hQ_cont : ContinuousOn (fun z k ↦ extendedFlux F u z k p)
      ((fun v ↦ p₀ + L v) '' Set.Icc 0 1) := by
    rw [continuousOn_pi]; intro k
    refine Fin.cases ((continuous_apply p).comp_continuousOn hu_cont) (fun j ↦ ?_) k
    exact ((continuous_apply p).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hF_cont)).comp hu_cont (mapsTo_image _ _)
  have hae : spaceTimeDiv (fun z k ↦ extendedFlux F u z k p) =ᵐ[volume.restrict
      ((fun v ↦ p₀ + L v) '' Set.Icc 0 1)] 0 := by
    have hmap_open : IsOpen ((fun v ↦ p₀ + L v) '' (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1)) := by
      rw [show (fun v ↦ p₀ + L v) '' (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) =
          (fun z ↦ L.symm (z - p₀)) ⁻¹' (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) from
        Set.ext fun z ↦ ⟨fun ⟨v, hv, h⟩ ↦ by subst h; simpa using hv,
          fun hz ↦ ⟨L.symm (z - p₀), hz, by simp⟩⟩]
      exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
        (L.symm.continuous.comp (continuous_id.sub continuous_const))
    have hnull_diff : volume (((fun v ↦ p₀ + L v) '' Set.Icc 0 1) \
        ((fun v ↦ p₀ + L v) '' (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1))) = 0 := by
      refine measure_mono_null
        (t := (fun v ↦ p₀ + L v) '' (Set.Icc 0 1 \ (Set.univ.pi fun _ ↦ Set.Ioo 0 1)))
        (fun z ⟨⟨v, hv1, h⟩, hnot⟩ ↦ ⟨v, ⟨hv1, fun hv2 ↦ hnot ⟨v, hv2, h⟩⟩, h⟩) ?_
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        volume ((differentiable_const p₀).add L.differentiable).differentiableOn
        (MeasureTheory.ae_eq_set.mp Measure.univ_pi_Ioo_ae_eq_Icc).2
    have hsub_oo : (fun v ↦ p₀ + L v) '' (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) ⊆
        (fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin (d + 1) → ℝ) 1 :=
      Set.image_mono fun v hv ↦ ⟨fun i ↦ (hv i (Set.mem_univ _)).1.le,
        fun i ↦ (hv i (Set.mem_univ _)).2.le⟩
    rw [← Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub_oo).subset (by simp), hnull_diff⟩)]
    refine (ae_restrict_mem hmap_open.measurableSet).mono ?_
    rintro z ⟨v, hv, rfl⟩
    simpa [spaceTimeDiv_def, spaceTimeFluxDiv_apply] using congrFun (hclaw v hv) p
  rw [cellBoundaryFluxInt_eq_integral_spaceTimeDiv L p₀ (fun z k ↦ extendedFlux F u z k p)
    ∅ countable_empty hQ_cont
    (fun v hv k ↦ differentiableAt_extendedFlux (hu_diff v hv.1) (hF_diff v hv.1) k p)
    ((integrable_zero _ ℝ _).congr hae.symm), integral_congr_ae hae]
  simp

/-- Integral entropy inequality on an affine parallelepiped space-time control volume $\omega$:
for $C^1$ fields satisfying $\mathrm{div}(\hat{\bm{q}}) \le 0$ on $\omega$,
$\int_{\partial \omega} \hat{\bm{q}} \cdot d\bm{A} \le 0$. -/
theorem cellBoundaryFluxInt_extendedEntropyFlux_nonpos {d P : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (p₀ : Fin (d + 1) → ℝ)
    {η : (Fin P → ℝ) → ℝ} {q : (Fin P → ℝ) → Fin d → ℝ}
    {u : (Fin (d + 1) → ℝ) → Fin P → ℝ}
    (hu : ContDiff ℝ 1 u) (hη : ContDiff ℝ 1 η) (hq : ContDiff ℝ 1 q)
    (hent : ∀ z ∈ (fun v ↦ p₀ + L v) '' Set.Icc 0 1,
      spaceTimeDiv (extendedEntropyFlux η q u) z ≤ 0) :
    cellBoundaryFluxInt L p₀ (extendedEntropyFlux η q u) ≤ 0 := by
  have hQ : ContDiff ℝ 1 (extendedEntropyFlux η q u) := contDiff_pi.mpr fun k ↦
    Fin.cases (by change ContDiff ℝ 1 (η ∘ u); exact hη.comp hu)
      (fun j ↦ by change ContDiff ℝ 1 (fun z ↦ (q ∘ u) z j)
                  exact (contDiff_pi.mp (hq.comp hu)) j) k
  rw [cellBoundaryFluxInt_eq_integral_spaceTimeDiv_of_contDiff L p₀ hQ]
  exact setIntegral_nonpos
    (isCompact_Icc.image (continuous_const.add L.continuous)).measurableSet hent

/-- Linear scaling automorphism for a 1D Cartesian space-time cell
$[t_0, t_1] \times [x_0, x_1]$. -/
noncomputable def cartesianCell1DEquiv {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁) (hx : x₀ < x₁) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  { toFun := fun v ↦ ![(t₁ - t₀) * v 0, (x₁ - x₀) * v 1]
    invFun := fun v ↦ ![(t₁ - t₀)⁻¹ * v 0, (x₁ - x₀)⁻¹ * v 1]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun v ↦ by
      ext i; fin_cases i <;> simp [(sub_pos.mpr ht).ne', (sub_pos.mpr hx).ne']
    right_inv := fun v ↦ by
      ext i; fin_cases i <;> simp [(sub_pos.mpr ht).ne', (sub_pos.mpr hx).ne']
    continuous_toFun := continuous_pi fun i ↦ by
      fin_cases i <;> exact continuous_const.mul (continuous_apply _)
    continuous_invFun := continuous_pi fun i ↦ by
      fin_cases i <;> exact continuous_const.mul (continuous_apply _) }

@[simp, grind =]
theorem cartesianCell1DEquiv_apply {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁) (hx : x₀ < x₁) (v : Fin 2 → ℝ) :
    cartesianCell1DEquiv ht hx v = ![(t₁ - t₀) * v 0, (x₁ - x₀) * v 1] := rfl

@[simp, grind =]
theorem cartesianCell1DEquiv_symm_apply {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁) (hx : x₀ < x₁)
    (v : Fin 2 → ℝ) :
    (cartesianCell1DEquiv ht hx).symm v = ![(t₁ - t₀)⁻¹ * v 0, (x₁ - x₀)⁻¹ * v 1] := rfl

theorem det_cartesianCell1DEquiv {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁) (hx : x₀ < x₁) :
    LinearMap.det ((cartesianCell1DEquiv ht hx : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = (t₁ - t₀) * (x₁ - x₀) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![t₁ - t₀, 0; 0, x₁ - x₀]
  have hlin : ((cartesianCell1DEquiv ht hx : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = M.toLin' := by
    ext v i; fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [hlin, LinearMap.det_toLin', Matrix.det_fin_two]; simp [M]

private lemma integral_Icc_zero_one_fin1_eq_interval {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (b - a) * ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, f (a + (b - a) * y 0) = ∫ r in a..b, f r := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have him : e '' Set.Icc (0 : Fin 1 → ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext r; exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨hy.1 0, hy.2 0⟩,
      fun hr ↦ ⟨fun _ ↦ r, ⟨fun _ ↦ hr.1, fun _ ↦ hr.2⟩, rfl⟩⟩
  have h1 : ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, f (a + (b - a) * y 0) =
      ∫ s in Set.Icc (0 : ℝ) 1, f (a + (b - a) * s) := by
    rw [← him, (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_image_emb e.measurableEmbedding]
    rfl
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp :=
    intervalIntegral.integral_comp_mul_add f (sub_ne_zero.mpr hab.ne') a (a := 0) (b := 1)
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul, sub_add_cancel] at hcomp
  simp_rw [add_comm a]; rw [hcomp]; field_simp [(sub_pos.mpr hab).ne']

/-- Exact 4-facet Cartesian expansion of `cellBoundaryFluxInt` on $[t_0, t_1] \times [x_0, x_1]$. -/
theorem cellBoundaryFluxInt_cartesian1D {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁) (hx : x₀ < x₁)
    (Q : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    cellBoundaryFluxInt (cartesianCell1DEquiv ht hx) (spaceTimeCoord t₀ ![x₀]) Q =
      (∫ x in x₀..x₁, Q (Fin.cons t₁ ![x]) 0) - (∫ x in x₀..x₁, Q (Fin.cons t₀ ![x]) 0) +
        ((∫ t in t₀..t₁, Q (Fin.cons t ![x₁]) 1) - (∫ t in t₀..t₁, Q (Fin.cons t ![x₀]) 1)) := by
  set L := cartesianCell1DEquiv ht hx; set p₀ := spaceTimeCoord t₀ ![x₀]
  have hdet : |LinearMap.det (L : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)| = (t₁ - t₀) * (x₁ - x₀) := by
    rw [det_cartesianCell1DEquiv ht hx, abs_of_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hx))]
  have hN : ∀ (j : Fin 2) (b : Bool) (k : Fin 2),
      NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, b) k =
        if k = j then (if b then 1 else -1) * (if j = 0 then (t₁ - t₀)⁻¹ else (x₁ - x₀)⁻¹)
        else 0 := fun j b k ↦ by
    rw [NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal_apply]
    fin_cases j <;> fin_cases k <;> simp [L]
  have heval : ∀ (j : Fin 2) (b : Bool),
      NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ (j, b) (fun z ↦ ∑ k : Fin 2,
        Q z k * NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, b) k) =
      (if b then (1 : ℝ) else -1) *
        (if j = 0 then ∫ x in x₀..x₁, Q (Fin.cons (if b then t₁ else t₀) ![x]) 0
         else ∫ t in t₀..t₁, Q (Fin.cons t ![if b then x₁ else x₀]) 1) := fun j b ↦ by
    rw [NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_def, hdet]
    have hsum : ∀ z : Fin 2 → ℝ,
        (∑ k : Fin 2, Q z k * NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L (j, b) k) =
          (if b then (1 : ℝ) else -1) * (if j = 0 then (t₁ - t₀)⁻¹ else (x₁ - x₀)⁻¹) * Q z j :=
      fun z ↦ by
        rw [Finset.sum_eq_single j]
        · rw [hN j b j]; fin_cases j <;> cases b <;> simp <;> ring
        · intro k _ hk; rw [hN j b k]; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hsum, integral_const_mul]; fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      have hcoord : ∀ y : Fin 1 → ℝ, p₀ + L (Fin.insertNth 0 (if b then (1 : ℝ) else 0) y) =
          Fin.cons (if b then t₁ else t₀) ![x₀ + (x₁ - x₀) * y 0] := fun y ↦ by
        ext i; fin_cases i
        · cases b <;> simp [p₀, spaceTimeCoord_zero, L]
        · have hp1 : p₀ 1 = x₀ := spaceTimeCoord_succ t₀ ![x₀] 0
          simp [hp1, L]
      simp_rw [hcoord]
      rw [show (t₁ - t₀) * (x₁ - x₀) * ((if b then (1 : ℝ) else -1) * (t₁ - t₀)⁻¹ *
          ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1,
            Q (Fin.cons (if b then t₁ else t₀) ![x₀ + (x₁ - x₀) * y 0]) 0) =
          (if b then (1 : ℝ) else -1) * ((x₁ - x₀) * ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1,
            Q (Fin.cons (if b then t₁ else t₀) ![x₀ + (x₁ - x₀) * y 0]) 0) by
        field_simp [(sub_pos.mpr ht).ne'],
        integral_Icc_zero_one_fin1_eq_interval hx
          (fun x ↦ Q (Fin.cons (if b then t₁ else t₀) ![x]) 0)]
    · simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
      have hcoord : ∀ y : Fin 1 → ℝ, p₀ + L (Fin.insertNth 1 (if b then (1 : ℝ) else 0) y) =
          Fin.cons (t₀ + (t₁ - t₀) * y 0) ![if b then x₁ else x₀] := fun y ↦ by
        have hins0 : Fin.insertNth (α := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
            (if b then (1 : ℝ) else 0) y 0 = y 0 :=
          Fin.insertNth_apply_succAbove (α := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) _ y 0
        ext i; fin_cases i
        · simp [p₀, spaceTimeCoord_zero, hins0, L]
        · have hp1 : p₀ 1 = x₀ := spaceTimeCoord_succ t₀ ![x₀] 0
          cases b <;> simp [hp1, L]
      simp_rw [hcoord]
      rw [show (t₁ - t₀) * (x₁ - x₀) * ((if b then (1 : ℝ) else -1) * (x₁ - x₀)⁻¹ *
          ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1,
            Q (Fin.cons (t₀ + (t₁ - t₀) * y 0) ![if b then x₁ else x₀]) 1) =
          (if b then (1 : ℝ) else -1) * ((t₁ - t₀) * ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1,
            Q (Fin.cons (t₀ + (t₁ - t₀) * y 0) ![if b then x₁ else x₀]) 1) by
        field_simp [(sub_pos.mpr hx).ne'],
        integral_Icc_zero_one_fin1_eq_interval ht
          (fun t ↦ Q (Fin.cons t ![if b then x₁ else x₀]) 1)]
  rw [cellBoundaryFluxInt_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, heval]; rw [Fin.sum_univ_two]; simp; ring

/-- 1D Cartesian space-time cell specialization of `cellBoundaryStateFluxInt (extendedFlux F u)`
on $[t_0, t_1] \times [x_0, x_1]$. -/
theorem cellBoundaryStateFluxInt_cartesian1D {P : ℕ} {t₀ t₁ x₀ x₁ : ℝ} (ht : t₀ < t₁)
    (hx : x₀ < x₁) (F : (Fin P → ℝ) → Fin 1 → Fin P → ℝ) (u : (Fin 2 → ℝ) → Fin P → ℝ)
    (hu_cont : ContinuousOn u ((fun v ↦ spaceTimeCoord t₀ ![x₀] + cartesianCell1DEquiv ht hx v) ''
      Set.Icc 0 1))
    (hF_cont : ContinuousOn F (u '' ((fun v ↦ spaceTimeCoord t₀ ![x₀] +
      cartesianCell1DEquiv ht hx v) '' Set.Icc 0 1))) :
    ∀ p : Fin P,
      cellBoundaryStateFluxInt (cartesianCell1DEquiv ht hx) (spaceTimeCoord t₀ ![x₀])
          (extendedFlux F u) p =
        (∫ x in x₀..x₁, (u (Fin.cons t₁ ![x]) p - u (Fin.cons t₀ ![x]) p)) +
          ∫ t in t₀..t₁, (F (u (Fin.cons t ![x₁])) 0 p - F (u (Fin.cons t ![x₀])) 0 p) := by
  intro p
  rw [cellBoundaryStateFluxInt_apply,
    cellBoundaryFluxInt_cartesian1D ht hx (fun z k ↦ extendedFlux F u z k p)]
  have hcell_mem : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Set.Icc x₀ x₁,
      Fin.cons t ![x] ∈ (fun v ↦ spaceTimeCoord t₀ ![x₀] + cartesianCell1DEquiv ht hx v) ''
        Set.Icc (0 : Fin 2 → ℝ) 1 := fun t ht' x hx' ↦ by
    refine ⟨![(t - t₀) / (t₁ - t₀), (x - x₀) / (x₁ - x₀)], ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> exact div_nonneg (sub_nonneg.mpr (by first | exact ht'.1 | exact hx'.1))
        (sub_pos.mpr (by first | exact ht | exact hx)).le
    · fin_cases i <;> exact (div_le_one (sub_pos.mpr (by first | exact ht | exact hx))).mpr
        (by linarith [ht'.2, hx'.2])
    · have hp1 : spaceTimeCoord t₀ ![x₀] 1 = x₀ := spaceTimeCoord_succ t₀ ![x₀] 0
      ext i; fin_cases i
      · simp [spaceTimeCoord_zero]; field_simp [(sub_pos.mpr ht).ne']; ring
      · simp [hp1]; field_simp [(sub_pos.mpr hx).ne']; ring
  have hint_u : ∀ t ∈ Set.Icc t₀ t₁,
      IntervalIntegrable (fun x ↦ u (Fin.cons t ![x]) p) volume x₀ x₁ := fun t ht' ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx.le]
    have hmap : Continuous (fun x : ℝ ↦ (Fin.cons t ![x] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    exact ((continuous_apply p).comp_continuousOn hu_cont).comp hmap.continuousOn
      fun x hx' ↦ hcell_mem t ht' x hx'
  have hF_comp : ContinuousOn (fun z ↦ F (u z) 0 p)
      ((fun v ↦ spaceTimeCoord t₀ ![x₀] + cartesianCell1DEquiv ht hx v) '' Set.Icc 0 1) :=
    ((continuous_apply p).comp_continuousOn ((continuous_apply 0).comp_continuousOn hF_cont)).comp
      hu_cont (mapsTo_image _ _)
  have hint_F : ∀ x ∈ Set.Icc x₀ x₁,
      IntervalIntegrable (fun t ↦ F (u (Fin.cons t ![x])) 0 p) volume t₀ t₁ := fun x hx' ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.le]
    have hmap : Continuous (fun t : ℝ ↦ (Fin.cons t ![x] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    exact hF_comp.comp hmap.continuousOn fun t ht' ↦ hcell_mem t ht' x hx'
  simp only [extendedFlux_zero]
  rw [intervalIntegral.integral_sub (hint_u t₁ ⟨ht.le, le_rfl⟩) (hint_u t₀ ⟨le_rfl, ht.le⟩),
    intervalIntegral.integral_sub (hint_F x₁ ⟨hx.le, le_rfl⟩) (hint_F x₀ ⟨le_rfl, hx.le⟩)]
  rfl

end SpaceTimeIntegralBalance

/-! ### 5. Non-vacuity benchmark witness (Burgers flux and rarefaction profile) -/

section BenchmarkWitness

/-- Scalar Burgers flux $F(u) = u^2 / 2$ on `Fin 1 → ℝ`. -/
noncomputable def burgersBenchmarkFlux (v : Fin 1 → ℝ) (_ : Fin 1) : Fin 1 → ℝ :=
  fun _ ↦ v 0 ^ 2 / 2

lemma burgersBenchmarkFlux_def (v : Fin 1 → ℝ) (j : Fin 1) :
    burgersBenchmarkFlux v j = fun _ ↦ v 0 ^ 2 / 2 := rfl

/-- Quadratic mathematical entropy $\eta(u) = u^2$ for Burgers' equation. -/
def burgersBenchmarkEntropy (v : Fin 1 → ℝ) : ℝ := v 0 ^ 2

lemma burgersBenchmarkEntropy_def (v : Fin 1 → ℝ) :
    burgersBenchmarkEntropy v = v 0 ^ 2 := rfl

/-- Quadratic entropy flux $q(u) = \frac{2}{3} u^3$ for Burgers' equation. -/
noncomputable def burgersBenchmarkEntropyFlux (v : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  (2 / 3 : ℝ) * v 0 ^ 3

lemma burgersBenchmarkEntropyFlux_def (v : Fin 1 → ℝ) (j : Fin 1) :
    burgersBenchmarkEntropyFlux v j = (2 / 3 : ℝ) * v 0 ^ 3 := rfl

/-- Non-vacuity witness: `(burgersBenchmarkEntropy, burgersBenchmarkEntropyFlux)` is a genuine
entropy-flux pair on `Set.univ` for `burgersBenchmarkFlux`. -/
theorem isEntropyFluxPairOn_burgersBenchmark :
    IsEntropyFluxPairOn Set.univ burgersBenchmarkFlux
      burgersBenchmarkEntropy burgersBenchmarkEntropyFlux := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  refine ⟨convex_univ, ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
  · have hsq : 0 ≤ a * b * (u 0 - v 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    simp only [burgersBenchmarkEntropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [show a = 1 - b by linarith]
  · intro v _
    exact ⟨((p0.contDiff.pow 2).differentiable one_ne_zero v),
      differentiableAt_pi.mpr fun _ ↦ differentiableAt_pi.mpr fun _ ↦
        ((p0.contDiff.pow 2).div_const 2).differentiable one_ne_zero v,
      differentiableAt_pi.mpr fun _ ↦
        (contDiff_const.mul (p0.contDiff.pow 3)).differentiable one_ne_zero v⟩
  · intro v _ j w
    have hη_f : HasFDerivAt burgersBenchmarkEntropy ((2 * v 0) • p0) v := by
      convert p0.hasFDerivAt.mul p0.hasFDerivAt using 1
      · ext u; simp [burgersBenchmarkEntropy, p0, sq]
      · ext u; simp [p0]; ring
    have hF_f : HasFDerivAt (fun u ↦ burgersBenchmarkFlux u j)
        (ContinuousLinearMap.pi fun _ ↦ v 0 • p0) v := by
      rw [hasFDerivAt_pi]; intro _
      convert (p0.hasFDerivAt.mul p0.hasFDerivAt).mul_const (2 : ℝ)⁻¹ using 1
      · ext u; simp [burgersBenchmarkFlux, p0, sq, div_eq_mul_inv]
      · ext u; simp [p0]; ring
    have hq_f : HasFDerivAt (fun u ↦ burgersBenchmarkEntropyFlux u j) ((2 * v 0 ^ 2) • p0) v := by
      convert (p0.hasFDerivAt.mul (p0.hasFDerivAt.mul p0.hasFDerivAt)).const_mul (2 / 3 : ℝ) using 1
      · ext u; simp [burgersBenchmarkEntropyFlux, p0, pow_succ]; ring
      · ext u; simp [p0]; ring
    rw [hη_f.fderiv, hF_f.fderiv, hq_f.fderiv]; simp [p0]; ring

/-- Smooth centered rarefaction profile $u(t, x) = x / (t + 1)$ on $t > -1$, witnessing exact
non-constant smooth conservation, entropy conservation, and vanishing 1D cell boundary flux on
$[0, 1] \times [0, 1]$. -/
theorem burgersBenchmark_rarefaction_balance :
    let u : (Fin 2 → ℝ) → Fin 1 → ℝ := fun z _ ↦ z 1 / (z 0 + 1)
    let L := cartesianCell1DEquiv (zero_lt_one : (0 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1)
    let p₀ := spaceTimeCoord (0 : ℝ) ![0]
    (∀ z : Fin 2 → ℝ, -1 < z 0 →
      spaceTimeFluxDiv (extendedFlux burgersBenchmarkFlux u) z = 0 ∧
      spaceTimeDiv (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u) z =
        0) ∧
    cellBoundaryStateFluxInt L p₀ (extendedFlux burgersBenchmarkFlux u) = 0 ∧
    cellBoundaryFluxInt L p₀
      (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u) = 0 := by
  intro u L p₀
  let q0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let q1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hu_diff : ∀ z : Fin 2 → ℝ, -1 < z 0 → DifferentiableAt ℝ u z := fun z hz ↦ by
    rw [differentiableAt_pi]; intro _
    have hden : q0 z + 1 ≠ 0 := by change z 0 + 1 ≠ 0; linarith
    have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hden).comp z
      (q0.hasFDerivAt.add (hasFDerivAt_const 1 z))
    exact ((q1.hasFDerivAt.fun_mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [u, q0, q1, div_eq_mul_inv])).differentiableAt
  have hpt : ∀ z : Fin 2 → ℝ, -1 < z 0 →
      spaceTimeFluxDiv (extendedFlux burgersBenchmarkFlux u) z = 0 ∧
      spaceTimeDiv (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u) z =
        0 := by
    intro z hz
    have h0 : z 0 + 1 ≠ 0 := by linarith
    have hu_z := hu_diff z hz
    have hF_z := (isEntropyFluxPairOn_burgersBenchmark.2.2.1 (u z) (Set.mem_univ _)).2.1
    have hclaw : spaceTimeFluxDiv (extendedFlux burgersBenchmarkFlux u) z = 0 := by
      have hz' : spaceTimeCoord (timeOfCoord z) (spaceOfCoord z) = z :=
        spaceTimeCoord_timeOfCoord_spaceOfCoord z
      rw [← hz', spaceTimeFluxDiv_extendedFlux_eq (by simpa only [hz'] using hu_z)
        (by simpa only [hz'] using hF_z)]
      ext p; rw [Pi.zero_apply, spatialFluxDiv_apply, Fin.sum_univ_one]
      have ht_eq : deriv (fun s ↦ u (spaceTimeCoord s (spaceOfCoord z)) p) (timeOfCoord z) =
          -(z 1 / (z 0 + 1) ^ 2) := by
        have hd := (hasDerivAt_const (z 0) (z 1)).fun_div ((hasDerivAt_id (z 0)).add_const 1) h0
        change deriv (fun s : ℝ ↦ z 1 / (s + 1)) (z 0) = -(z 1 / (z 0 + 1) ^ 2)
        simpa [neg_div] using hd.deriv
      have hx_eq : fderiv ℝ (fun y : Fin 1 → ℝ ↦ burgersBenchmarkFlux
          (u (spaceTimeCoord (timeOfCoord z) y)) 0 p) (spaceOfCoord z) (Pi.single 0 1) =
          z 1 / (z 0 + 1) ^ 2 := by
        let r0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
        have hlin : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 / (z 0 + 1)) ((z 0 + 1)⁻¹ • r0)
            (spaceOfCoord z) :=
          (r0.hasFDerivAt.const_mul (z 0 + 1)⁻¹).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ by simp [r0, div_eq_mul_inv, mul_comm])
        have hcomp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ (y 0 / (z 0 + 1)) ^ 2 / 2)
            ((z 1 / (z 0 + 1) ^ 2) • r0) (spaceOfCoord z) := by
          convert (hlin.mul hlin).mul_const (2 : ℝ)⁻¹ using 1
          · ext y; simp [sq, div_eq_mul_inv]
          · ext v; simp [r0, spaceOfCoord_def, show Fin.tail z 0 = z 1 from rfl]
            field_simp [h0]; ring
        change fderiv ℝ (fun y : Fin 1 → ℝ ↦ (y 0 / (z 0 + 1)) ^ 2 / 2) (spaceOfCoord z)
          (Pi.single 0 1) = _
        rw [hcomp.fderiv]; simp [r0]
      rw [ht_eq, hx_eq, neg_add_cancel]
    exact ⟨hclaw, spaceTimeDiv_extendedEntropyFlux_eq_zero_of_fluxDiv_eq_zero
      isEntropyFluxPairOn_burgersBenchmark (Set.mem_univ _) hu_z hclaw⟩
  have hcell_pos : ∀ z ∈ (fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1, -1 < z 0 := by
    rintro z ⟨v, hv, rfl⟩; have hv0 : 0 ≤ v 0 := hv.1 0
    simp [p₀, spaceTimeCoord_zero, L]; linarith
  have hu_cont : ContinuousOn u ((fun v ↦ p₀ + L v) '' Set.Icc 0 1) :=
    continuousOn_pi.mpr fun _ ↦ (continuous_apply 1).continuousOn.div
      ((continuous_apply 0).continuousOn.add continuousOn_const) fun z hz ↦ by
        linarith [hcell_pos z hz]
  have hF_cont : ContinuousOn burgersBenchmarkFlux (u '' ((fun v ↦ p₀ + L v) '' Set.Icc 0 1)) :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦
      (((continuous_apply 0).pow 2).div_const 2).continuousOn
  have hmem_v : ∀ v ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1,
      p₀ + L v ∈ (fun w ↦ p₀ + L w) '' Set.Icc (0 : Fin 2 → ℝ) 1 := fun v hv ↦
    ⟨v, ⟨fun i ↦ (hv i (Set.mem_univ _)).1.le, fun i ↦ (hv i (Set.mem_univ _)).2.le⟩, rfl⟩
  have hclaw_cell := cellBoundaryStateFluxInt_extendedFlux_eq_zero L p₀ hu_cont hF_cont
    (fun v hv ↦ hu_diff _ (hcell_pos _ (hmem_v v hv)))
    (fun _ _ ↦ (isEntropyFluxPairOn_burgersBenchmark.2.2.1 _ (Set.mem_univ _)).2.1)
    (fun v hv ↦ (hpt _ (hcell_pos _ (hmem_v v hv))).1)
  have hQ_cont : ContinuousOn
      (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u)
      ((fun v ↦ p₀ + L v) '' Set.Icc 0 1) :=
    continuousOn_pi.mpr fun k ↦
      Fin.cases (((continuous_apply 0).pow 2).continuousOn.comp hu_cont (mapsTo_image _ _))
        (fun _ ↦ (continuousOn_const.mul ((continuous_apply 0).pow 3).continuousOn).comp
          hu_cont (mapsTo_image _ _)) k
  have hmeas : MeasurableSet ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1) :=
    (isCompact_Icc.image (continuous_const.add L.continuous)).measurableSet
  have hi_ent : IntegrableOn
      (spaceTimeDiv (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u))
      ((fun v ↦ p₀ + L v) '' Set.Icc 0 1) :=
    integrableOn_zero.congr_fun (fun z hz ↦ (hpt z (hcell_pos z hz)).2.symm) hmeas
  have hent_cell : cellBoundaryFluxInt L p₀
      (extendedEntropyFlux burgersBenchmarkEntropy burgersBenchmarkEntropyFlux u) = 0 := by
    rw [cellBoundaryFluxInt_eq_integral_spaceTimeDiv L p₀ _ ∅ countable_empty hQ_cont _ hi_ent,
      setIntegral_congr_fun hmeas fun z hz ↦ (hpt z (hcell_pos z hz)).2]
    · simp
    · intro v hv k
      have huz := hu_diff _ (hcell_pos _ (hmem_v v hv.1))
      exact Fin.cases ((isEntropyFluxPairOn_burgersBenchmark.2.2.1 _ (Set.mem_univ _)).1.comp
        _ huz) (fun j ↦ ((differentiableAt_pi.mp
          (isEntropyFluxPairOn_burgersBenchmark.2.2.1 _ (Set.mem_univ _)).2.2) j).comp _ huz) k
  exact ⟨hpt, hclaw_cell, hent_cell⟩

end BenchmarkWitness

end Papers.arxiv_2012_05343
