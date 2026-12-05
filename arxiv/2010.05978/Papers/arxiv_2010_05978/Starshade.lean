module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2010_05978.NUFFT

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Starshade Occulter Geometry, Petal Quadrature, and Hyper-Gaussian Apodization

This module formalizes the starshade occulter geometry, radial-angular petal decomposition, exact
petal Jacobian, Gauss--Legendre petal quadrature (including the printed radial-index discrepancy
witness), and the offset hyper-Gaussian (HG) apodization profile from Section 3.2 of
`arXiv:2010.05978v2`.

## Main declarations

- `Papers.arxiv_2010_05978.starshadeDomain`, `Papers.arxiv_2010_05978.petalMap`,
  `Papers.arxiv_2010_05978.fderivPetalMap`, `Papers.arxiv_2010_05978.det_fderivPetalMap`,
  `Papers.arxiv_2010_05978.hasFDerivAt_equivRealProd_petalMap`,
  `Papers.arxiv_2010_05978.integral_starshadeDomain_eq`,
  `Papers.arxiv_2010_05978.fresnelPotential_starshadeDomain_eq`
- `Papers.arxiv_2010_05978.starshadeRadialNode`,
  `Papers.arxiv_2010_05978.starshadeRadialWeight`,
  `Papers.arxiv_2010_05978.starshadeAngularNode`,
  `Papers.arxiv_2010_05978.starshadeAngularWeight`,
  `Papers.arxiv_2010_05978.petalQuadNode`, `Papers.arxiv_2010_05978.petalQuadWeight`,
  `Papers.arxiv_2010_05978.starshadeTotalNodeCount`,
  `Papers.arxiv_2010_05978.petalQuad_area_exact`,
  `Papers.arxiv_2010_05978.printedPetalQuadWeight`,
  `Papers.arxiv_2010_05978.printedPetalQuadWeight_area_ne_exact`
- `Papers.arxiv_2010_05978.hgApodization`,
  `Papers.arxiv_2010_05978.continuousOn_hgApodization`,
  `Papers.arxiv_2010_05978.hgApodization_tip_jump`,
  `Papers.arxiv_2010_05978.fresnelPotential_hgStarshade_eq`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Section 3.2, Eq. `(15)`: `starshadeDomain`, `mem_starshadeDomain_iff`,
  `measurableSet_starshadeDomain`, `integral_starshadeDomain_eq`,
  `fresnelPotential_starshadeDomain_eq`.
- Section 3.2, unnumbered petal quadrature equations (lines 905–925): `petalMap`,
  `fderivPetalMap`, `det_fderivPetalMap`, `starshadeRadialNode`, `starshadeRadialWeight`,
  `starshadeAngularNode`, `starshadeAngularWeight`, `petalQuadNode`, `petalQuadWeight`,
  `starshadeTotalNodeCount`, `petalQuad_area_exact`.
- Section 3.2.1 (lines 1002–1006): `hgApodization`, `continuousOn_hgApodization`,
  `hgApodization_tip_jump`, `fresnelPotential_hgStarshade_eq`.

## Formalization notes

- In `paper_resub.tex:920`, the displayed petal weight formula prints
  $w_{l+(i-1)m} = r_l \hat{w}_l A(r_i) \hat{\omega}_i$, evaluating $A$ at the angular index $i$
  instead of the radial index $l$ ($A(r_l)$); see `printedPetalQuadWeight_area_ne_exact` and
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real Polynomial ENNReal Function

namespace Papers.arxiv_2010_05978

/-! ### Starshade flower domain and radial-angular petal map -/

/-- The $N_p$-petal starshade occulter domain
$\Omega = \{(r, \theta) : 0 \le r \le R,\; P(N_p \theta) \in (-\pi A(r), \pi A(r))\}$
(Eq. `(15)` of `arXiv:2010.05978v2`). -/
def starshadeDomain (R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ R ∧
    principalAngle ((N_p : ℝ) * Complex.arg z) ∈ Set.Ioo (-Real.pi * A ‖z‖) (Real.pi * A ‖z‖)}

theorem starshadeDomain_def (R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) :
    starshadeDomain R N_p A =
      {z : ℂ | ‖z‖ ≤ R ∧
        principalAngle ((N_p : ℝ) * Complex.arg z) ∈
          Set.Ioo (-Real.pi * A ‖z‖) (Real.pi * A ‖z‖)} := by rfl

@[simp, grind =]
theorem mem_starshadeDomain_iff {R : ℝ} {N_p : ℕ} {A : ℝ → ℝ} {z : ℂ} :
    z ∈ starshadeDomain R N_p A ↔
      ‖z‖ ≤ R ∧
        principalAngle ((N_p : ℝ) * Complex.arg z) ∈
          Set.Ioo (-Real.pi * A ‖z‖) (Real.pi * A ‖z‖) := by rfl

/-- Every point of `starshadeDomain R N_p A` lies in the closed disc of radius `R`. -/
theorem starshadeDomain_subset_closedBall (R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) :
    starshadeDomain R N_p A ⊆ Metric.closedBall 0 R := by
  intro z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hz.1

/-- Measurability of `starshadeDomain R N_p A` whenever the apodization profile `A` is
measurable. -/
theorem measurableSet_starshadeDomain (R : ℝ) (N_p : ℕ) {A : ℝ → ℝ} (hA : Measurable A) :
    MeasurableSet (starshadeDomain R N_p A) := by
  have h1 : MeasurableSet {z : ℂ | ‖z‖ ≤ R} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hp : Measurable fun z : ℂ ↦ principalAngle ((N_p : ℝ) * Complex.arg z) := by
    simp only [principalAngle_def]
    have harg : Measurable fun z : ℂ ↦ (N_p : ℝ) * Complex.arg z :=
      measurable_const.mul Complex.measurable_arg
    have hfloor : Measurable (Int.floor : ℝ → ℤ) :=
      Monotone.measurable fun _ _ h ↦ Int.floor_mono h
    have hfl : Measurable fun z : ℂ ↦
        (Int.floor (((N_p : ℝ) * Complex.arg z + Real.pi) / (2 * Real.pi)) : ℝ) :=
      measurable_from_top.comp (hfloor.comp ((harg.add measurable_const).div measurable_const))
    exact harg.sub (measurable_const.mul hfl)
  have hAr : Measurable fun z : ℂ ↦ A ‖z‖ := hA.comp continuous_norm.measurable
  have h2 : MeasurableSet {z : ℂ | -Real.pi * A ‖z‖ < principalAngle ((N_p : ℝ) * Complex.arg z)} :=
    measurableSet_lt (measurable_const.mul hAr) hp
  have h3 : MeasurableSet {z : ℂ | principalAngle ((N_p : ℝ) * Complex.arg z) < Real.pi * A ‖z‖} :=
    measurableSet_lt hp (measurable_const.mul hAr)
  exact h1.inter (h2.inter h3)

/-- The `k`-th petal coordinate map $(r, t) \mapsto r \exp(i (A(r) t + 2\pi k / N_p))$ mapping
$(a, R) \times (-\pi / N_p, \pi / N_p)$ onto the `k`-th starshade petal (Section 3.2, lines
914–924). -/
def petalMap (N_p : ℕ) (A : ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (Complex.I * ((A p.1 * p.2 + 2 * Real.pi * (k : ℝ) / N_p : ℝ) : ℂ))

theorem petalMap_def (N_p : ℕ) (A : ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    petalMap N_p A k p =
      (p.1 : ℂ) * Complex.exp
        (Complex.I * ((A p.1 * p.2 + 2 * Real.pi * (k : ℝ) / N_p : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem petalMap_apply (N_p : ℕ) (A : ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    petalMap N_p A k p =
      (p.1 : ℂ) * Complex.exp
        (Complex.I * ((A p.1 * p.2 + 2 * Real.pi * (k : ℝ) / N_p : ℝ) : ℂ)) := by rfl

/-- Rotation symmetry: the `k`-th petal map equals the `0`-th petal map rotated by
$2\pi k / N_p$ (Section 3.2, line 924). -/
theorem petalMap_eq_rotate_zero (N_p : ℕ) (A : ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    petalMap N_p A k p =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / N_p : ℝ) : ℂ)) *
        petalMap N_p A 0 p := by
  simp only [petalMap_apply, Nat.cast_zero, mul_zero, zero_div, add_zero]
  rw [← mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Cartesian coordinates of the `0`-th petal map $(r \cos(A(r)t), r \sin(A(r)t))$
(Section 3.2, line 915). -/
theorem petalMap_zero_re_im (N_p : ℕ) (A : ℝ → ℝ) (r t : ℝ) :
    (petalMap N_p A 0 (r, t)).re = r * Real.cos (A r * t) ∧
      (petalMap N_p A 0 (r, t)).im = r * Real.sin (A r * t) := by
  rw [petalMap_apply, Nat.cast_zero, mul_zero, zero_div, add_zero, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- Explicit $2 \times 2$ real Jacobian linear map of `Complex.equivRealProdCLM ∘ petalMap N_p A k`
at `(r, t)` when `A` has derivative `A'` at `r`. -/
def fderivPetalMap (N_p : ℕ) (A : ℝ → ℝ) (A' : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let φ : ℝ := A p.1 * p.2 + 2 * Real.pi * (k : ℝ) / N_p
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos φ - p.1 * Real.sin φ * (A' * p.2), -p.1 * Real.sin φ * A p.1;
       Real.sin φ + p.1 * Real.cos φ * (A' * p.2), p.1 * Real.cos φ * A p.1]).toContinuousLinearMap

/-- **Exact petal Jacobian determinant**: the $A'(r)$ terms cancel identically, giving
$\det D\Phi_k(r, t) = r A(r)$ (Section 3.2, line 920). -/
theorem det_fderivPetalMap (N_p : ℕ) (A : ℝ → ℝ) (A' : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    (fderivPetalMap N_p A A' k p).det = p.1 * A p.1 := by
  set φ : ℝ := A p.1 * p.2 + 2 * Real.pi * (k : ℝ) / N_p
  conv_rhs => rw [← mul_one (p.1 * A p.1), ← Real.cos_sq_add_sin_sq φ]
  unfold fderivPetalMap
  dsimp only
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Fréchet differentiability of `Complex.equivRealProdCLM ∘ petalMap N_p A k` with derivative
`fderivPetalMap N_p A A' k p`. -/
theorem hasFDerivAt_equivRealProd_petalMap {N_p : ℕ} {A : ℝ → ℝ} {A' : ℝ} {k : ℕ} {p : ℝ × ℝ}
    (hA : HasDerivAt A A' p.1) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Complex.equivRealProdCLM (petalMap N_p A k q))
      (fderivPetalMap N_p A A' k p) p := by
  have hfun : (fun q : ℝ × ℝ ↦ Complex.equivRealProdCLM (petalMap N_p A k q)) =
      fun q : ℝ × ℝ ↦
        (q.1 * Real.cos (A q.1 * q.2 + 2 * Real.pi * (k : ℝ) / N_p),
         q.1 * Real.sin (A q.1 * q.2 + 2 * Real.pi * (k : ℝ) / N_p)) := by
    ext q <;>
    · rw [petalMap_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      simp only [Complex.equivRealProdCLM_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  rw [hfun]
  unfold fderivPetalMap
  dsimp only
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hA1 : HasFDerivAt (fun q : ℝ × ℝ ↦ A q.1) (A' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hA.comp_hasFDerivAt p hasFDerivAt_fst
  have hφ : HasFDerivAt (fun q : ℝ × ℝ ↦ A q.1 * q.2 + 2 * Real.pi * (k : ℝ) / N_p)
      ((A' * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (A p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hA1.mul hasFDerivAt_snd).add_const (2 * Real.pi * (k : ℝ) / N_p) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
    ring
  convert
    HasFDerivAt.prodMk
      (hasFDerivAt_fst.mul ((Real.hasDerivAt_cos _).comp_hasFDerivAt p hφ))
      (hasFDerivAt_fst.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt p hφ)) using 1
  · ext q <;> simp
  · refine ContinuousLinearMap.ext (R₁ := ℝ) (R₂ := ℝ) (M₁ := ℝ × ℝ) (M₂ := ℝ × ℝ) fun v ↦ ?_
    ext <;> (simp; ring)

/-! ### Exact disc-plus-petals integral decomposition -/

private theorem principalAngle_add_int_mul_two_pi (α : ℝ) (m : ℤ) :
    principalAngle (α + 2 * Real.pi * (m : ℝ)) = principalAngle α := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hdiv : (α + 2 * Real.pi * (m : ℝ) + Real.pi) / (2 * Real.pi) =
      (α + Real.pi) / (2 * Real.pi) + (m : ℝ) := by
    field_simp [h2pi.ne']
    ring
  simp only [principalAngle_def, hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

private theorem volume_boundary_rays_eq_zero {N_p : ℕ} (hNp : 1 ≤ N_p) :
    volume {z : ℂ | principalAngle ((N_p : ℝ) * Complex.arg z) = -Real.pi} = 0 := by
  let S : Set ℂ := {z : ℂ | principalAngle ((N_p : ℝ) * Complex.arg z) = -Real.pi}
  have hsub : S ⊆ {0} ∪ (⋃ m ∈ Finset.Icc (-(N_p : ℤ)) (N_p : ℤ),
      {z : ℂ | Complex.arg z = (2 * (m : ℝ) - 1) * Real.pi / N_p}) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
      have hpa : principalAngle ((N_p : ℝ) * Complex.arg z) = -Real.pi := hz
      set m : ℤ := Int.floor (((N_p : ℝ) * Complex.arg z + Real.pi) / (2 * Real.pi))
      have hm_eq : (N_p : ℝ) * Complex.arg z = (2 * (m : ℝ) - 1) * Real.pi := by
        rw [principalAngle_def] at hpa
        linarith
      have hNp_pos : (0 : ℝ) < N_p := Nat.cast_pos.mpr hNp
      have harg_lo : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
      have harg_hi : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
      have hm_lo : -(N_p : ℤ) ≤ m := by
        have hlt : -(N_p : ℝ) * Real.pi < (2 * (m : ℝ) - 1) * Real.pi := by nlinarith
        have hlt2 : -(N_p : ℝ) < 2 * (m : ℝ) - 1 := by nlinarith [Real.pi_pos]
        exact Int.le_of_lt_add_one (by exact_mod_cast (show -(N_p : ℝ) < (m : ℝ) + 1 by linarith))
      have hm_hi : m ≤ (N_p : ℤ) := by
        have hle : (2 * (m : ℝ) - 1) * Real.pi ≤ (N_p : ℝ) * Real.pi := by nlinarith
        have hle2 : 2 * (m : ℝ) - 1 ≤ (N_p : ℝ) := by nlinarith [Real.pi_pos]
        exact Int.lt_add_one_iff.mp (by exact_mod_cast (show (m : ℝ) < (N_p : ℝ) + 1 by linarith))
      refine ⟨m, ⟨hm_lo, hm_hi⟩, ?_⟩
      field_simp [hNp_pos.ne']
      linarith
  refine measure_mono_null hsub (measure_union_null (measure_singleton 0) ?_)
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq ?_) bot_le
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  let θ₀ : ℝ := (2 * (m : ℝ) - 1) * Real.pi / N_p
  have hlint : ∫⁻ z : ℂ, ({z : ℂ | Complex.arg z = θ₀}).indicator 1 z =
      ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ({z : ℂ | Complex.arg z = θ₀}).indicator 1
          (Complex.polarCoord.symm p) :=
    (Complex.lintegral_comp_polarCoord_symm _).symm
  rw [lintegral_indicator_one (measurableSet_eq_fun Complex.measurable_arg measurable_const)]
    at hlint
  rw [hlint]
  let B : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ {θ₀}
  have hB_meas : MeasurableSet B := measurableSet_Ioi.prod (measurableSet_singleton θ₀)
  have hB_zero : volume B = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  refine le_antisymm ?_ bot_le
  calc ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ({z : ℂ | Complex.arg z = θ₀}).indicator 1
          (Complex.polarCoord.symm p)
      ≤ ∫⁻ p : ℝ × ℝ, B.indicator (fun p ↦ ENNReal.ofReal p.1) p := by
        rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet]
        refine lintegral_mono fun ⟨r, θ⟩ ↦ ?_
        by_cases hpt : (r, θ) ∈ Complex.polarCoord.target
        · rw [Set.indicator_of_mem hpt]
          by_cases hmem : Complex.polarCoord.symm (r, θ) ∈ {z : ℂ | Complex.arg z = θ₀}
          · have hmem' : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ₀ := hmem
            simp only [Complex.polarCoord_symm_apply, Complex.ofReal_cos,
              Complex.ofReal_sin] at hmem'
            rw [Complex.arg_mul_cos_add_sin_mul_I hpt.1 ⟨hpt.2.1, hpt.2.2.le⟩] at hmem'
            have hpB : (r, θ) ∈ B := ⟨hpt.1, hmem'⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpB, Pi.one_apply, smul_eq_mul,
              mul_one]
          · rw [Set.indicator_of_notMem hmem, smul_zero]
            exact bot_le
        · rw [Set.indicator_of_notMem hpt]
          exact bot_le
    _ = 0 := by rw [lintegral_indicator hB_meas]; exact setLIntegral_measure_zero B _ hB_zero

private theorem starshadeDomain_inter_ball_ae_eq {a R : ℝ} {N_p : ℕ} {A : ℝ → ℝ}
    (haR : a ≤ R) (hNp : 1 ≤ N_p) (hA_disc : ∀ r, r < a → A r = 1) :
    (starshadeDomain R N_p A ∩ Metric.ball (0 : ℂ) a : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) a := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun z hz ↦ absurd hz.1.2 hz.2) measure_empty,
    measure_mono_null (fun z hz ↦ ?_) (volume_boundary_rays_eq_zero hNp)⟩
  simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_starshadeDomain_iff,
    Metric.mem_ball, dist_zero_right, not_and] at hz
  have hza : ‖z‖ < a := hz.1
  have hAz : A ‖z‖ = 1 := hA_disc ‖z‖ hza
  have hzR : ‖z‖ ≤ R := hza.le.trans haR
  have hpa_mem := principalAngle_mem_Ico ((N_p : ℝ) * Complex.arg z)
  rw [Set.mem_ofPred_eq]
  by_contra hpa_ne
  apply hz.2 ⟨hzR, ?_⟩ hza
  rw [hAz, mul_one, mul_one]
  exact ⟨lt_of_le_of_ne hpa_mem.1 (Ne.symm hpa_ne), hpa_mem.2⟩

private theorem volume_sphere_eq_zero (r₀ : ℝ) :
    volume {z : ℂ | ‖z‖ = r₀} = 0 := by
  have hlint : ∫⁻ z : ℂ, ({z : ℂ | ‖z‖ = r₀}).indicator 1 z =
      ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ({z : ℂ | ‖z‖ = r₀}).indicator 1 (Complex.polarCoord.symm p) :=
    (Complex.lintegral_comp_polarCoord_symm _).symm
  rw [lintegral_indicator_one (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
    at hlint
  rw [hlint]
  let B : Set (ℝ × ℝ) := {r₀} ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hB_meas : MeasurableSet B := (measurableSet_singleton r₀).prod measurableSet_Ioo
  have hB_zero : volume B = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  refine le_antisymm ?_ bot_le
  calc ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ({z : ℂ | ‖z‖ = r₀}).indicator 1 (Complex.polarCoord.symm p)
      ≤ ∫⁻ p : ℝ × ℝ, B.indicator (fun p ↦ ENNReal.ofReal p.1) p := by
        rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet]
        refine lintegral_mono fun ⟨r, θ⟩ ↦ ?_
        by_cases hpt : (r, θ) ∈ Complex.polarCoord.target
        · rw [Set.indicator_of_mem hpt]
          by_cases hmem : Complex.polarCoord.symm (r, θ) ∈ {z : ℂ | ‖z‖ = r₀}
          · have hmem' : ‖Complex.polarCoord.symm (r, θ)‖ = r₀ := hmem
            rw [Complex.norm_polarCoord_symm, abs_of_pos hpt.1] at hmem'
            have hpB : (r, θ) ∈ B := ⟨hmem', hpt.2⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpB, Pi.one_apply, smul_eq_mul,
              mul_one]
          · rw [Set.indicator_of_notMem hmem, smul_zero]
            exact bot_le
        · rw [Set.indicator_of_notMem hpt]
          exact bot_le
    _ = 0 := by rw [lintegral_indicator hB_meas]; exact setLIntegral_measure_zero B _ hB_zero

private theorem setIntegral_Ioo_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a b : ℝ} (hab : a ≤ b) (d : ℝ) :
    ∫ θ in Set.Ioo a b, g (θ + d) = ∫ θ in Set.Ioo (a + d) (b + d), g θ := by
  have h1 : ∫ θ in Set.Ioo a b, g (θ + d) = ∫ θ in a..b, g (θ + d) := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ θ in Set.Ioo (a + d) (b + d), g θ = ∫ θ in (a + d)..(b + d), g θ := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1, h2, intervalIntegral.integral_comp_add_right]

private theorem integral_Ioo_periodic_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : Function.Periodic g (2 * Real.pi)) (c : ℝ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ = ∫ θ in Set.Ioo c (c + 2 * Real.pi), g θ := by
  have hpi : (-Real.pi + 2 * Real.pi : ℝ) = Real.pi := by ring
  have h1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ θ in Set.Ioo c (c + 2 * Real.pi), g θ =
      ∫ θ in c..(c + 2 * Real.pi), g θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1, h2]
  simpa [hpi] using hg.intervalIntegral_add_eq (-Real.pi) c

/-- **Exact disc-plus-petals integral identity**: under $A(r) = 1$ on $[0, a)$ and
$0 \le A(r) \le 1$ on $[a, R]$, the integral over `starshadeDomain R N_p A` decomposes into the
inner disc integral over `Metric.ball 0 a` plus the sum of $N_p$ radial-angular petal integrals
weighted by the exact Jacobian $r A(r)$ (Section 3.2, lines 895–924). -/
theorem integral_starshadeDomain_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R : ℝ} {N_p : ℕ} {A : ℝ → ℝ} {f : ℂ → E}
    (ha : 0 < a) (haR : a < R) (hNp : 1 ≤ N_p) (hA : Measurable A)
    (hA_disc : ∀ r, r < a → A r = 1)
    (hA_petal : ∀ r ∈ Set.Icc a R, 0 ≤ A r ∧ A r ≤ 1)
    (hf : IntegrableOn f (starshadeDomain R N_p A ∪ Metric.ball (0 : ℂ) a)) :
    (∫ ζ in starshadeDomain R N_p A, f ζ) =
      (∫ ζ in Metric.ball (0 : ℂ) a, f ζ) +
        ∑ k : Fin N_p,
          ∫ r in Set.Ioo a R, ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
            (r * A r) • f (petalMap N_p A k (r, t)) := by
  have hNp_pos : (0 : ℝ) < N_p := Nat.cast_pos.mpr hNp
  have hf_star : IntegrableOn f (starshadeDomain R N_p A) :=
    hf.mono_set Set.subset_union_left
  -- Step 1: Split `starshadeDomain R N_p A` along `Metric.ball 0 a`
  have hsplit_ball : (∫ ζ in starshadeDomain R N_p A, f ζ) =
      (∫ ζ in starshadeDomain R N_p A ∩ Metric.ball (0 : ℂ) a, f ζ) +
        ∫ ζ in starshadeDomain R N_p A \ Metric.ball (0 : ℂ) a, f ζ := by
    have hstar_meas : MeasurableSet (starshadeDomain R N_p A) :=
      measurableSet_starshadeDomain R N_p hA
    have hunion : starshadeDomain R N_p A =
        (starshadeDomain R N_p A ∩ Metric.ball (0 : ℂ) a) ∪
          (starshadeDomain R N_p A \ Metric.ball (0 : ℂ) a) :=
      (Set.inter_union_sdiff _ _).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_inf_sdiff (hstar_meas.diff measurableSet_ball)
      (hf_star.mono_set Set.inter_subset_left) (hf_star.mono_set Set.sdiff_subset)
  have hdisc_eq : (∫ ζ in starshadeDomain R N_p A ∩ Metric.ball (0 : ℂ) a, f ζ) =
      ∫ ζ in Metric.ball (0 : ℂ) a, f ζ :=
    setIntegral_congr_set (starshadeDomain_inter_ball_ae_eq haR.le hNp hA_disc)
  -- Step 2: Replace the outer annulus `starshadeDomain \ ball 0 a` by the open radial shell
  let Ω_open : Set ℂ :=
    {ζ : ℂ | ‖ζ‖ ∈ Set.Ioo a R ∧
      principalAngle ((N_p : ℝ) * Complex.arg ζ) ∈ Set.Ioo (-Real.pi * A ‖ζ‖) (Real.pi * A ‖ζ‖)}
  have hΩ_meas : MeasurableSet Ω_open := by
    have h_eq : Ω_open = starshadeDomain R N_p A ∩ {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < R} := by
      ext ζ
      simp only [Ω_open, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_inter_iff,
        mem_starshadeDomain_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.le, h3⟩, ⟨h1, h2⟩⟩,
        fun ⟨⟨_, h3⟩, ⟨h1, h2⟩⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [h_eq]
    exact (measurableSet_starshadeDomain R N_p hA).inter
      (measurableSet_Ioo.preimage continuous_norm.measurable)
  have h_ann_ae : (starshadeDomain R N_p A \ Metric.ball (0 : ℂ) a : Set ℂ) =ᵐ[volume] Ω_open := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun ζ hζ ↦ ?_)
        (measure_union_null (volume_sphere_eq_zero a) (volume_sphere_eq_zero R)),
      measure_mono_null (fun ζ hζ ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, mem_starshadeDomain_iff, Metric.mem_ball, dist_zero_right,
        not_lt, Set.mem_Ioo, Ω_open, Set.mem_ofPred_eq, Set.mem_union] at hζ ⊢
      by_contra hne
      push Not at hne
      exact hζ.2 ⟨⟨lt_of_le_of_ne hζ.1.2 (Ne.symm hne.1),
        lt_of_le_of_ne hζ.1.1.1 hne.2⟩, hζ.1.1.2⟩
    · simp only [Set.mem_sdiff, mem_starshadeDomain_iff, Metric.mem_ball, dist_zero_right,
        not_lt, Set.mem_Ioo, Ω_open, Set.mem_ofPred_eq] at hζ
      exact hζ.2 ⟨⟨hζ.1.1.2.le, hζ.1.2⟩, hζ.1.1.1.le⟩
  have hann_eq : (∫ ζ in starshadeDomain R N_p A \ Metric.ball (0 : ℂ) a, f ζ) =
      ∫ ζ in Ω_open, f ζ :=
    setIntegral_congr_set h_ann_ae
  -- Step 3: Change to polar coordinates `(r, θ)` on `Ioo a R ×ˢ Ioo (-π) π`
  let gPol : ℝ × ℝ → E := fun p ↦
    if principalAngle ((N_p : ℝ) * p.2) ∈ Set.Ioo (-Real.pi * A p.1) (Real.pi * A p.1) then
      p.1 • f (Complex.polarCoord.symm p)
    else 0
  have hgPol_int : IntegrableOn gPol (Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hΩ_int : IntegrableOn f Ω_open :=
      (hf_star.mono_set Set.sdiff_subset).congr_set_ae h_ann_ae.symm
    have hind_int : Integrable (Ω_open.indicator f) :=
      (integrable_indicator_iff hΩ_meas).mpr hΩ_int
    have hpol_int :
        IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • Ω_open.indicator f (Complex.polarCoord.symm p))
          Complex.polarCoord.target := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ p.1 • Ω_open.indicator f (Complex.polarCoord.symm p))
          (volume.restrict Complex.polarCoord.target) := by
        let g' : ℂ → E := hind_int.aestronglyMeasurable.mk (Ω_open.indicator f)
        have hg'_sm : StronglyMeasurable g' := hind_int.aestronglyMeasurable.stronglyMeasurable_mk
        have hg'_ae : Ω_open.indicator f =ᵐ[volume] g' := hind_int.aestronglyMeasurable.ae_eq_mk
        have hsymm_cont : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
          have hfn : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
              fun p ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
            ext p; simp [Complex.polarCoord_symm_apply]
          rw [hfn]
          fun_prop
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 • g' (Complex.polarCoord.symm p)) :=
          continuous_fst.stronglyMeasurable.smul (hg'_sm.comp_measurable hsymm_cont.measurable)
        refine hsm.aestronglyMeasurable.congr ?_
        obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
          exists_measurable_superset_of_null (ae_iff.mp hg'_ae)
        have hlint_N : ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • N.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) = 0 := by
          erw [Complex.lintegral_comp_polarCoord_symm (N.indicator (1 : ℂ → ℝ≥0∞)),
            lintegral_indicator hN_meas]
          exact setLIntegral_measure_zero N 1 hN_zero
        have hzero_ae : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Complex.polarCoord.target,
            ENNReal.ofReal p.1 • N.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) = 0 := by
          rw [ae_restrict_iff' Complex.polarCoord.open_target.measurableSet]
          refine (setLIntegral_eq_zero_iff' Complex.polarCoord.open_target.measurableSet ?_).mp
            hlint_N
          exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
            (((measurable_const (a := (1 : ℝ≥0∞))).indicator hN_meas).comp
              hsymm_cont.measurable)).aemeasurable
        filter_upwards [hzero_ae, ae_restrict_mem Complex.polarCoord.open_target.measurableSet]
          with p hp_zero hp_mem
        have hpos : ENNReal.ofReal p.1 ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_mem.1
        simp only [smul_eq_mul, mul_eq_zero, hpos, false_or] at hp_zero
        have hnot_N : Complex.polarCoord.symm p ∉ N := fun hmem ↦ by
          rw [Set.indicator_of_mem hmem] at hp_zero
          exact one_ne_zero hp_zero
        have heq_p : Ω_open.indicator f (Complex.polarCoord.symm p) =
            g' (Complex.polarCoord.symm p) :=
          by_contra fun hne ↦ hnot_N (hN_sub hne)
        rw [heq_p]
      refine ⟨hmeas, ?_⟩
      have hlint := (Complex.lintegral_comp_polarCoord_symm (fun ζ ↦ ‖Ω_open.indicator f ζ‖ₑ)).symm
      have hfin : (∫⁻ ζ : ℂ, ‖Ω_open.indicator f ζ‖ₑ) < ⊤ := hind_int.2
      rw [hlint] at hfin
      refine lt_of_le_of_lt (setLIntegral_mono' Complex.polarCoord.open_target.measurableSet
        fun p hp ↦ ?_) hfin
      simp only [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hp.1, smul_eq_mul, le_refl]
    have hsub : Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target :=
      Set.prod_mono (fun r hr ↦ ha.trans hr.1) Subset.rfl
    refine (hpol_int.mono_set hsub).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    rcases p with ⟨r, θ⟩
    rcases hp with ⟨hr, hθ⟩
    have hrpos : 0 < r := ha.trans hr.1
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hrpos]
    have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
      rw [Complex.polarCoord_symm_apply]
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_mul_cos_add_sin_mul_I hrpos ⟨hθ.1, hθ.2.le⟩
    dsimp only [gPol]
    by_cases hpa : principalAngle ((N_p : ℝ) * θ) ∈ Set.Ioo (-Real.pi * A r) (Real.pi * A r)
    · have hmem : Complex.polarCoord.symm (r, θ) ∈ Ω_open := by
        simp only [Ω_open, Set.mem_ofPred_eq, hnorm, harg]
        exact ⟨hr, hpa⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpa h), Set.indicator_of_mem hmem]
    · have hnotMem : Complex.polarCoord.symm (r, θ) ∉ Ω_open := by
        simp only [Ω_open, Set.mem_ofPred_eq, hnorm, harg]
        exact fun h ↦ hpa h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpa), Set.indicator_of_notMem hnotMem, smul_zero]
  have hpolar : (∫ ζ in Ω_open, f ζ) =
      ∫ p in Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi, gPol p := by
    rw [← integral_indicator hΩ_meas, ← Complex.integral_comp_polarCoord_symm (Ω_open.indicator f)]
    have hsub : Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target :=
      Set.prod_mono (fun r hr ↦ ha.trans hr.1) Subset.rfl
    have hpol_meas : MeasurableSet Complex.polarCoord.target :=
      Complex.polarCoord.open_target.measurableSet
    have h1 : (∫ p in Complex.polarCoord.target,
        p.1 • Ω_open.indicator f (Complex.polarCoord.symm p)) =
        ∫ p, Complex.polarCoord.target.indicator
          (fun q : ℝ × ℝ ↦ q.1 • Ω_open.indicator f (Complex.polarCoord.symm q)) p :=
      (integral_indicator hpol_meas).symm
    have h2 : (∫ p in Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi, gPol p) =
        ∫ p, (Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator gPol p :=
      (integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)).symm
    erw [h1, h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi
    · rcases p with ⟨r, θ⟩
      rcases hp with ⟨hr, hθ⟩
      have hrpos : 0 < r := ha.trans hr.1
      have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hrpos]
      have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
        rw [Complex.polarCoord_symm_apply]
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
          Complex.arg_mul_cos_add_sin_mul_I hrpos ⟨hθ.1, hθ.2.le⟩
      have hp_sub : (r, θ) ∈ Complex.polarCoord.target := hsub ⟨hr, hθ⟩
      have hp_box : (r, θ) ∈ Set.Ioo a R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr, hθ⟩
      rw [Set.indicator_of_mem hp_sub, Set.indicator_of_mem hp_box]
      dsimp only [gPol]
      by_cases hpa : principalAngle ((N_p : ℝ) * θ) ∈ Set.Ioo (-Real.pi * A r) (Real.pi * A r)
      · have hmem : Complex.polarCoord.symm (r, θ) ∈ Ω_open := by
          simp only [Ω_open, Set.mem_ofPred_eq, hnorm, harg]
          exact ⟨hr, hpa⟩
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun h ↦ absurd hpa h)]
      · have hnotMem : Complex.polarCoord.symm (r, θ) ∉ Ω_open := by
          simp only [Ω_open, Set.mem_ofPred_eq, hnorm, harg]
          exact fun h ↦ hpa h.2
        rw [Set.indicator_of_notMem hnotMem, smul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hpa)]
    · rw [Set.indicator_of_notMem hp]
      by_cases hpt : p ∈ Complex.polarCoord.target
      · rw [Set.indicator_of_mem hpt]
        have hnotMem : Complex.polarCoord.symm p ∉ Ω_open := by
          intro hmem
          apply hp
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hpt.1]
          simp only [Ω_open, Set.mem_ofPred_eq, hnorm] at hmem
          exact ⟨hmem.1, hpt.2⟩
        rw [Set.indicator_of_notMem hnotMem, smul_zero]
      · rw [Set.indicator_of_notMem hpt]
  -- Step 4: Apply Fubini, shift `(-π, π)` to `(-π/N_p, -π/N_p + 2π)`, and split into `N_p` petals
  rw [hsplit_ball, hdisc_eq, hann_eq, hpolar, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ hgPol_int]
  have hgPol_prod_int : Integrable gPol
      ((volume.restrict (Set.Ioo a R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgPol_int
  let J : Fin N_p → Set ℝ := fun k ↦
    Set.Ioo ((-Real.pi + 2 * Real.pi * (k : ℝ)) / N_p) ((Real.pi + 2 * Real.pi * (k : ℝ)) / N_p)
  have hper_slice : ∀ r : ℝ, Function.Periodic (fun θ ↦ gPol (r, θ)) (2 * Real.pi) := by
    intro r θ
    dsimp only [gPol]
    have hpa_per : principalAngle ((N_p : ℝ) * (θ + 2 * Real.pi)) =
        principalAngle ((N_p : ℝ) * θ) := by
      have heq : (N_p : ℝ) * (θ + 2 * Real.pi) =
          (N_p : ℝ) * θ + 2 * Real.pi * ((N_p : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, principalAngle_add_int_mul_two_pi]
    have hsymm_per : Complex.polarCoord.symm (r, θ + 2 * Real.pi) =
        Complex.polarCoord.symm (r, θ) := by
      simp only [Complex.polarCoord_symm_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hpa_per, hsymm_per]
  have hslice_k : ∀ (k : Fin N_p) {r : ℝ}, r ∈ Set.Ioo a R →
      (∫ θ in J k, gPol (r, θ)) =
        ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
          (r * A r) • f (petalMap N_p A k (r, t)) := by
    intro k r hr
    have hshift_k : ∫ θ in J k, gPol (r, θ) =
        ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
          gPol (r, t + 2 * Real.pi * (k : ℝ) / N_p) := by
      have heq1 : (-Real.pi / N_p + 2 * Real.pi * (k : ℝ) / N_p) =
          (-Real.pi + 2 * Real.pi * (k : ℝ)) / N_p := by ring
      have heq2 : (Real.pi / N_p + 2 * Real.pi * (k : ℝ) / N_p) =
          (Real.pi + 2 * Real.pi * (k : ℝ)) / N_p := by ring
      have hle : -Real.pi / (N_p : ℝ) ≤ Real.pi / (N_p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hNp_pos.le
      dsimp only [J]
      rw [← heq1, ← heq2, ← setIntegral_Ioo_add_right _ hle]
    rw [hshift_k]
    have hAr_bounds := hA_petal r (Set.Ioo_subset_Icc_self hr)
    rcases eq_or_lt_of_le hAr_bounds.1 with hAr0 | hAr_pos
    · have hzero_fn : (fun t : ℝ ↦ gPol (r, t + 2 * Real.pi * (k : ℝ) / N_p)) = fun _ ↦ 0 := by
        ext t
        simp only [gPol, ← hAr0, mul_zero, Set.mem_Ioo]
        split_ifs with h
        · linarith [h.1, h.2]
        · rfl
      rw [hzero_fn, integral_zero, ← hAr0]
      simp
    · have hsimp_t : ∀ t ∈ Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
          gPol (r, t + 2 * Real.pi * (k : ℝ) / N_p) =
            (Set.Ioo (-Real.pi * A r / N_p) (Real.pi * A r / N_p)).indicator
              (fun s ↦ r • f (petalMap N_p A k (r, s / A r))) t := by
        intro t ht
        have hpa_val : principalAngle ((N_p : ℝ) * (t + 2 * Real.pi * (k : ℝ) / N_p)) =
            (N_p : ℝ) * t := by
          have heq : (N_p : ℝ) * (t + 2 * Real.pi * (k : ℝ) / N_p) =
              (N_p : ℝ) * t + 2 * Real.pi * (k : ℤ) := by
            field_simp [hNp_pos.ne']
            push_cast; ring
          rw [heq, principalAngle_add_int_mul_two_pi, principalAngle_eq_self]
          rw [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos] at ht
          exact ⟨by linarith, by linarith⟩
        have hsymm_val : Complex.polarCoord.symm (r, t + 2 * Real.pi * (k : ℝ) / N_p) =
            petalMap N_p A k (r, t / A r) := by
          rw [Complex.polarCoord_symm_apply, petalMap_apply, mul_comm Complex.I,
            Complex.exp_ofReal_mul_I, mul_div_cancel₀ _ hAr_pos.ne', mul_add]
        dsimp only [gPol]
        rw [hpa_val, hsymm_val]
        have hmem_iff : (N_p : ℝ) * t ∈ Set.Ioo (-Real.pi * A r) (Real.pi * A r) ↔
            t ∈ Set.Ioo (-Real.pi * A r / N_p) (Real.pi * A r / N_p) := by
          simp only [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        by_cases hmem : t ∈ Set.Ioo (-Real.pi * A r / N_p) (Real.pi * A r / N_p)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mpr hmem) h), Set.indicator_of_mem hmem]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mp h) hmem),
            Set.indicator_of_notMem hmem]
      rw [setIntegral_congr_fun measurableSet_Ioo hsimp_t]
      have hsub_u : Set.Ioo (-Real.pi * A r / N_p) (Real.pi * A r / N_p) ⊆
          Set.Ioo (-Real.pi / N_p) (Real.pi / N_p) := by
        intro t ht
        simp only [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos] at ht ⊢
        have hAr1 := hAr_bounds.2
        exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hle_pi : -Real.pi / (N_p : ℝ) ≤ Real.pi / (N_p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hNp_pos.le
      have hle_scaled : -Real.pi * A r / (N_p : ℝ) ≤ Real.pi * A r / (N_p : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNp_pos.le
      have hlo_eq : -Real.pi * A r / (N_p : ℝ) = A r * (-Real.pi / (N_p : ℝ)) := by ring
      have hhi_eq : Real.pi * A r / (N_p : ℝ) = A r * (Real.pi / (N_p : ℝ)) := by ring
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_u,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle_pi,
        ← intervalIntegral.integral_of_le hle_scaled,
        hlo_eq, hhi_eq]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ r • f (petalMap N_p A k (r, u / A r))) hAr_pos.ne'
        (a := -Real.pi / (N_p : ℝ)) (b := Real.pi / (N_p : ℝ))
      have hscaled_eq : (∫ x in (A r * (-Real.pi / (N_p : ℝ)))..(A r * (Real.pi / (N_p : ℝ))),
          r • f (petalMap N_p A k (r, x / A r))) =
          A r • ∫ u in (-Real.pi / (N_p : ℝ))..(Real.pi / (N_p : ℝ)),
            r • f (petalMap N_p A k (r, (A r * u) / A r)) :=
        (inv_smul_eq_iff₀ hAr_pos.ne').mp hcomp.symm
      rw [hscaled_eq, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_div_cancel_left₀ _ hAr_pos.ne', smul_smul, mul_comm (A r) r]
  have hslice_ae : ∀ᵐ r ∂volume, r ∈ Set.Ioo a R →
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, gPol (r, θ)) =
        ∑ k : Fin N_p, ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
          (r * A r) • f (petalMap N_p A k (r, t)) := by
    have hae_int : ∀ᵐ r ∂(volume.restrict (Set.Ioo a R)),
        IntegrableOn (fun θ ↦ gPol (r, θ)) (Set.Ioo (-Real.pi) Real.pi) :=
      hgPol_prod_int.prod_right_ae
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_int
    refine hae_int.mono fun r hr_int hr ↦ ?_
    have hr_int' := hr_int hr
    rw [integral_Ioo_periodic_shift (fun θ ↦ gPol (r, θ)) (hper_slice r) (-Real.pi / N_p)]
    have hJ_ae : Set.Ioo (-Real.pi / N_p) (-Real.pi / N_p + 2 * Real.pi) =ᵐ[volume]
        ⋃ k : Fin N_p, J k := by
      rw [ae_eq_set]
      let cuts : Finset ℝ := Finset.univ.image fun k : Fin N_p ↦
        (-Real.pi + 2 * Real.pi * (k : ℝ)) / N_p
      have hcuts_null : volume (cuts : Set ℝ) = 0 :=
        (Finset.finite_toSet cuts).measure_zero volume
      refine ⟨measure_mono_null (fun θ hθ ↦ ?_) hcuts_null, measure_mono_null (fun θ hθ ↦ ?_)
        hcuts_null⟩
      · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_iUnion, J, Finset.mem_coe,
          Finset.mem_image, Finset.mem_univ, true_and, cuts] at hθ ⊢
        by_contra hnot_cut
        push Not at hnot_cut
        apply hθ.2
        have hu_lo : 0 < (N_p : ℝ) * θ + Real.pi := by
          rw [div_lt_iff₀ hNp_pos] at hθ; linarith [hθ.1.1]
        have hu_hi : (N_p : ℝ) * θ + Real.pi < 2 * Real.pi * N_p := by
          have hhi' : θ * N_p < -Real.pi + 2 * Real.pi * N_p := by
            have := mul_lt_mul_of_pos_right hθ.1.2 hNp_pos
            field_simp [hNp_pos.ne'] at this ⊢
            linarith
          linarith
        set m : ℕ := Nat.floor (((N_p : ℝ) * θ + Real.pi) / (2 * Real.pi))
        have hm_lt : m < N_p := by
          rw [Nat.floor_lt (div_nonneg hu_lo.le Real.two_pi_pos.le), div_lt_iff₀ Real.two_pi_pos]
          linarith
        refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
        · have hfl := Nat.floor_le (div_nonneg hu_lo.le Real.two_pi_pos.le)
          rw [le_div_iff₀ Real.two_pi_pos] at hfl
          have hle_m : (-Real.pi + 2 * Real.pi * (m : ℝ)) / N_p ≤ θ := by
            rw [div_le_iff₀ hNp_pos]; linarith
          exact lt_of_le_of_ne hle_m (hnot_cut ⟨m, hm_lt⟩)
        · have hlt := Nat.lt_floor_add_one (((N_p : ℝ) * θ + Real.pi) / (2 * Real.pi))
          rw [div_lt_iff₀ Real.two_pi_pos] at hlt
          rw [lt_div_iff₀ hNp_pos]
          linarith
      · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_iUnion, J] at hθ
        rcases hθ with ⟨⟨k, h1, h2⟩, hnot⟩
        exfalso
        apply hnot
        rw [div_lt_iff₀ hNp_pos] at h1
        rw [lt_div_iff₀ hNp_pos] at h2
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk_le : (k : ℝ) + 1 ≤ N_p := by exact_mod_cast k.isLt
        constructor
        · rw [div_lt_iff₀ hNp_pos]; nlinarith [Real.pi_pos]
        · have : θ * N_p < (-Real.pi / N_p + 2 * Real.pi) * N_p := by
            field_simp [hNp_pos.ne']
            nlinarith [Real.pi_pos]
          exact (mul_lt_mul_iff_of_pos_right hNp_pos).mp this
    rw [setIntegral_congr_set hJ_ae]
    have hJ_disj : Pairwise (Disjoint on J) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro θ h1 h2
      rw [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos] at h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
        nlinarith [Real.pi_pos]
      · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
    have hJ_meas : ∀ k : Fin N_p, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioo
    have hr_int_shift : IntegrableOn (fun θ ↦ gPol (r, θ))
        (Set.Ioo (-Real.pi / N_p) (-Real.pi / N_p + 2 * Real.pi)) := by
      have hioc : IntervalIntegrable (fun θ ↦ gPol (r, θ)) volume (-Real.pi)
          (-Real.pi + 2 * Real.pi) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.two_pi_pos]),
          show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring]
        exact hr_int'
      have hper_int := (hper_slice r).intervalIntegrable Real.two_pi_pos.ne' hioc
        (-Real.pi / N_p) (-Real.pi / N_p + 2 * Real.pi)
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.two_pi_pos])]
        at hper_int
    have hJ_int : ∀ k : Fin N_p, IntegrableOn (fun θ ↦ gPol (r, θ)) (J k) := by
      intro k
      refine hr_int_shift.mono_set fun θ hθ ↦ ?_
      rw [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos] at hθ
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : (k : ℝ) + 1 ≤ N_p := by exact_mod_cast k.isLt
      constructor
      · rw [div_lt_iff₀ hNp_pos]; nlinarith [Real.pi_pos]
      · have : θ * N_p < (-Real.pi / N_p + 2 * Real.pi) * N_p := by
          field_simp [hNp_pos.ne']
          nlinarith [Real.pi_pos]
        exact (mul_lt_mul_iff_of_pos_right hNp_pos).mp this
    rw [MeasureTheory.integral_iUnion_fintype hJ_meas hJ_disj hJ_int]
    exact Finset.sum_congr rfl fun k _ ↦ hslice_k k hr
  have hfub_int : ∀ k : Fin N_p, IntegrableOn
      (fun r : ℝ ↦ ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
        (r * A r) • f (petalMap N_p A k (r, t))) (Set.Ioo a R) := by
    intro k
    have hgPol_Ioc1 : IntegrableOn gPol (Set.Ioo a R ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
      refine hgPol_int.congr_set_ae ?_
      rw [ae_eq_set]
      have hnull1 : volume (Set.Ioo a R ×ˢ ({Real.pi} : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
      refine ⟨measure_mono_null (fun p hp ↦ ?_) hnull1,
        measure_mono_null (fun p hp ↦ ?_) measure_empty⟩
      · simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioc,
          Set.mem_singleton_iff] at hp ⊢
        exact ⟨hp.1.1, le_antisymm hp.1.2.2 (not_lt.mp fun hlt ↦ hp.2 ⟨hp.1.1, hp.1.2.1, hlt⟩)⟩
      · simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioc] at hp
        exact hp.2 ⟨hp.1.1, hp.1.2.1, hp.1.2.2.le⟩
    have hgPol_Ioc2 : IntegrableOn gPol (Set.Ioo a R ×ˢ Set.Ioc Real.pi (3 * Real.pi)) := by
      let T : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight (2 * Real.pi))
      have hT_mp : MeasurePreserving T volume volume := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod
          (MeasureTheory.measurePreserving_add_right volume (2 * Real.pi))
      rw [← integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioc)]
      rw [← hT_mp.integrable_comp_emb T.measurableEmbedding]
      have hind_eq : (fun p : ℝ × ℝ ↦
          ((Set.Ioo a R ×ˢ Set.Ioc Real.pi (3 * Real.pi)).indicator gPol) (T p)) =
          (Set.Ioo a R ×ˢ Set.Ioc (-Real.pi) Real.pi).indicator gPol := by
        ext ⟨r, θ⟩
        have hTp : T (r, θ) = (r, θ + 2 * Real.pi) := by rfl
        rw [hTp]
        by_cases hp : (r, θ) ∈ Set.Ioo a R ×ˢ Set.Ioc (-Real.pi) Real.pi
        · have hp' : (r, θ + 2 * Real.pi) ∈ Set.Ioo a R ×ˢ Set.Ioc Real.pi (3 * Real.pi) :=
            ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
          exact hper_slice r θ
        · have hp' : (r, θ + 2 * Real.pi) ∉ Set.Ioo a R ×ˢ Set.Ioc Real.pi (3 * Real.pi) :=
            fun h ↦ hp ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
          rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
      change Integrable (fun p : ℝ × ℝ ↦
          ((Set.Ioo a R ×ˢ Set.Ioc Real.pi (3 * Real.pi)).indicator gPol) (T p)) volume
      rw [hind_eq]
      exact (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioc)).mpr hgPol_Ioc1
    have hgPol_Jk : IntegrableOn gPol (Set.Ioo a R ×ˢ J k) := by
      refine (hgPol_Ioc1.union hgPol_Ioc2).mono_set fun ⟨r, θ⟩ hp ↦ ?_
      rcases hp with ⟨hr, hθ⟩
      rw [Set.mem_Ioo, div_lt_iff₀ hNp_pos, lt_div_iff₀ hNp_pos] at hθ
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : (k : ℝ) + 1 ≤ N_p := by exact_mod_cast k.isLt
      have hlo : -Real.pi < θ := by nlinarith [Real.pi_pos]
      have hhi : θ < 3 * Real.pi := by nlinarith [Real.pi_pos]
      rcases le_or_gt θ Real.pi with hle | hgt
      · exact Or.inl ⟨hr, hlo, hle⟩
      · exact Or.inr ⟨hr, hgt, hhi.le⟩
    have hgPol_Jk_prod : Integrable gPol
        ((volume.restrict (Set.Ioo a R)).prod (volume.restrict (J k))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgPol_Jk
    exact hgPol_Jk_prod.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r hr ↦ hslice_k k hr))
  congr 1
  rw [setIntegral_congr_ae measurableSet_Ioo hslice_ae]
  induction (Finset.univ : Finset (Fin N_p)) using Finset.induction_on with
  | empty => simp
  | @insert a₀ s ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    have hsum_int : IntegrableOn
        (fun r : ℝ ↦ ∑ k ∈ s, ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
          (r * A r) • f (petalMap N_p A k (r, t))) (Set.Ioo a R) := by
      clear ih ha₀
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hfub_int b).add iht
    rw [integral_add (hfub_int a₀) hsum_int, ih]

/-- Exact Fresnel potential decomposition over the starshade occulter `starshadeDomain R N_p A`
into the inner disc potential plus $N_p$ petal integrals (Section 1 Eq. `(1)` and Section 3.2,
lines 895–924). -/
theorem fresnelPotential_starshadeDomain_eq {lam z a R : ℝ} {N_p : ℕ} {A : ℝ → ℝ}
    (ha : 0 < a) (haR : a < R) (hNp : 1 ≤ N_p) (hA : Measurable A)
    (hA_disc : ∀ r, r < a → A r = 1)
    (hA_petal : ∀ r ∈ Set.Icc a R, 0 ≤ A r ∧ A r ≤ 1) (w : ℂ) :
    fresnelPotential lam z (starshadeDomain R N_p A) w =
      fresnelPotential lam z (Metric.ball (0 : ℂ) a) w +
        (1 / (Complex.I * lam * z)) *
          ∑ k : Fin N_p,
            ∫ r in Set.Ioo a R, ∫ t in Set.Ioo (-Real.pi / N_p) (Real.pi / N_p),
              ((r * A r : ℝ) : ℂ) * fresnelKernel lam z w (petalMap N_p A k (r, t)) := by
  have hvol : volume (starshadeDomain R N_p A ∪ Metric.ball (0 : ℂ) a) ≠ ⊤ := by
    have hsub : starshadeDomain R N_p A ∪ Metric.ball (0 : ℂ) a ⊆ Metric.closedBall 0 R :=
      Set.union_subset (starshadeDomain_subset_closedBall R N_p A)
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall haR.le))
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top).ne (measure_mono hsub)
  have hf : IntegrableOn (fresnelKernel lam z w)
      (starshadeDomain R N_p A ∪ Metric.ball (0 : ℂ) a) :=
    integrableOn_fresnelKernel lam z hvol w
  simp only [fresnelPotential_apply]
  rw [integral_starshadeDomain_eq ha haR hNp hA hA_disc hA_petal hf, mul_add]
  simp_rw [Complex.real_smul]

/-! ### Starshade areal quadrature and printed radial-index discrepancy witness -/

/-- `(M + 1)`-point Gauss--Legendre radial quadrature node $r_l \in (a, R)$ for the starshade
petals (Section 3.2, lines 905–907). -/
def starshadeRadialNode (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  a + (R - a) * Quadrature.gaussLegendreUnitNodes M l

theorem starshadeRadialNode_def (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    starshadeRadialNode a R M l =
      a + (R - a) * Quadrature.gaussLegendreUnitNodes M l := by rfl

@[simp, grind =]
theorem starshadeRadialNode_apply (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    starshadeRadialNode a R M l =
      a + (R - a) * Quadrature.gaussLegendreUnitNodes M l := by rfl

/-- `(M + 1)`-point Gauss--Legendre radial quadrature weight $\hat{w}_l$ on $(a, R)$
(Section 3.2, lines 905–907). -/
def starshadeRadialWeight (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) : ℝ :=
  (R - a) * (Quadrature.gaussLegendreUnitRule M).weights l

theorem starshadeRadialWeight_def (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    starshadeRadialWeight a R M l =
      (R - a) * (Quadrature.gaussLegendreUnitRule M).weights l := by rfl

@[simp, grind =]
theorem starshadeRadialWeight_apply (a R : ℝ) (M : ℕ) (l : Fin (M + 1)) :
    starshadeRadialWeight a R M l =
      (R - a) * (Quadrature.gaussLegendreUnitRule M).weights l := by rfl

/-- `(P + 1)`-point Gauss--Legendre angular reference node $t_i \in (-\pi/N_p, \pi/N_p)$
(Section 3.2, lines 907–909). -/
def starshadeAngularNode (N_p P : ℕ) (i : Fin (P + 1)) : ℝ :=
  -Real.pi / N_p + (2 * Real.pi / N_p) * Quadrature.gaussLegendreUnitNodes P i

theorem starshadeAngularNode_def (N_p P : ℕ) (i : Fin (P + 1)) :
    starshadeAngularNode N_p P i =
      -Real.pi / N_p + (2 * Real.pi / N_p) * Quadrature.gaussLegendreUnitNodes P i := by rfl

@[simp, grind =]
theorem starshadeAngularNode_apply (N_p P : ℕ) (i : Fin (P + 1)) :
    starshadeAngularNode N_p P i =
      -Real.pi / N_p + (2 * Real.pi / N_p) * Quadrature.gaussLegendreUnitNodes P i := by rfl

/-- `(P + 1)`-point Gauss--Legendre angular reference weight $\hat{\omega}_i$ on
$(-\pi/N_p, \pi/N_p)$ (Section 3.2, lines 907–909). -/
def starshadeAngularWeight (N_p P : ℕ) (i : Fin (P + 1)) : ℝ :=
  (2 * Real.pi / N_p) * (Quadrature.gaussLegendreUnitRule P).weights i

theorem starshadeAngularWeight_def (N_p P : ℕ) (i : Fin (P + 1)) :
    starshadeAngularWeight N_p P i =
      (2 * Real.pi / N_p) * (Quadrature.gaussLegendreUnitRule P).weights i := by rfl

@[simp, grind =]
theorem starshadeAngularWeight_apply (N_p P : ℕ) (i : Fin (P + 1)) :
    starshadeAngularWeight N_p P i =
      (2 * Real.pi / N_p) * (Quadrature.gaussLegendreUnitRule P).weights i := by rfl

/-- Corrected areal quadrature node
$\Phi_0(r_l, t_i) = (r_l \cos(A(r_l) t_i), r_l \sin(A(r_l) t_i))$
for the `0`-th starshade petal (Section 3.2, lines 914–917). -/
def petalQuadNode (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) : ℂ :=
  petalMap N_p A 0 (starshadeRadialNode a R M idx.1, starshadeAngularNode N_p P idx.2)

theorem petalQuadNode_def (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) :
    petalQuadNode a R N_p A M P idx =
      petalMap N_p A 0 (starshadeRadialNode a R M idx.1, starshadeAngularNode N_p P idx.2) := by rfl

@[simp, grind =]
theorem petalQuadNode_apply (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) :
    petalQuadNode a R N_p A M P idx =
      petalMap N_p A 0 (starshadeRadialNode a R M idx.1, starshadeAngularNode N_p P idx.2) := by rfl

/-- Corrected areal quadrature weight $w_{l,i} = r_l \hat{w}_l A(r_l) \hat{\omega}_i$ for a single
starshade petal, using $A(r_l)$ at the radial node $r_l$ (Section 3.2, line 920). -/
def petalQuadWeight (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) : ℝ :=
  starshadeRadialNode a R M idx.1 * starshadeRadialWeight a R M idx.1 *
    A (starshadeRadialNode a R M idx.1) * starshadeAngularWeight N_p P idx.2

theorem petalQuadWeight_def (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) :
    petalQuadWeight a R N_p A M P idx =
      starshadeRadialNode a R M idx.1 * starshadeRadialWeight a R M idx.1 *
        A (starshadeRadialNode a R M idx.1) * starshadeAngularWeight N_p P idx.2 := by rfl

@[simp, grind =]
theorem petalQuadWeight_apply (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M P : ℕ)
    (idx : Fin (M + 1) × Fin (P + 1)) :
    petalQuadWeight a R N_p A M P idx =
      starshadeRadialNode a R M idx.1 * starshadeRadialWeight a R M idx.1 *
        A (starshadeRadialNode a R M idx.1) * starshadeAngularWeight N_p P idx.2 := by rfl

/-- Total areal quadrature node count $N = n_d m_d + N_p n_p m$ combining the inner disc and
$N_p$ petals (Section 3.2, line 925). -/
def starshadeTotalNodeCount (n_d m_d N_p n_p m : ℕ) : ℕ :=
  n_d * m_d + N_p * n_p * m

theorem starshadeTotalNodeCount_def (n_d m_d N_p n_p m : ℕ) :
    starshadeTotalNodeCount n_d m_d N_p n_p m = n_d * m_d + N_p * n_p * m := by rfl

@[simp, grind =]
theorem starshadeTotalNodeCount_apply (n_d m_d N_p n_p m : ℕ) :
    starshadeTotalNodeCount n_d m_d N_p n_p m = n_d * m_d + N_p * n_p * m := by rfl

/-- Sum of angular Gauss--Legendre weights over $(-\pi / N_p, \pi / N_p)$ equals $2\pi / N_p$. -/
theorem sum_starshadeAngularWeight (N_p P : ℕ) :
    ∑ i : Fin (P + 1), starshadeAngularWeight N_p P i = 2 * Real.pi / N_p := by
  simp only [starshadeAngularWeight_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule P).sum_weights, mul_one]

/-- Exactness of `(M + 1)`-point Gauss--Legendre radial quadrature on $(a, R)$ for polynomials of
degree at most `2 * M + 1`. -/
theorem sum_starshadeRadialWeight_mul_eval {a R : ℝ} (haR : a < R) (M : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ 2 * M + 1) :
    ∑ l : Fin (M + 1), starshadeRadialWeight a R M l * p.eval (starshadeRadialNode a R M l) =
      ∫ r in Set.Ioo a R, p.eval r := by
  let aff : ℝ[X] := Polynomial.C a + Polynomial.C (R - a) * Polynomial.X
  let q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 := by
    dsimp [aff]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hq_deg : q.natDegree ≤ 2 * M + 1 :=
    (Polynomial.natDegree_comp_le).trans (by nlinarith)
  have hgl := Quadrature.isExactOfDegree_gaussLegendreUnitRule M q hq_deg
  have hq_eval : ∀ u : ℝ, q.eval u = p.eval (a + (R - a) * u) := by
    intro u
    simp [q, aff, Polynomial.eval_comp]
  simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul, hq_eval] at hgl
  have hRa : R - a ≠ 0 := sub_ne_zero.mpr haR.ne'
  have hint : ∫ u in (0 : ℝ)..1, p.eval (a + (R - a) * u) =
      (R - a)⁻¹ * ∫ r in Set.Ioo a R, p.eval r := by
    have hcomp := intervalIntegral.integral_comp_mul_add (fun r ↦ p.eval r) hRa a (a := 0) (b := 1)
    simp only [mul_zero, mul_one, zero_add, sub_add_cancel, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_of_le haR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcomp
    simpa [add_comm a] using hcomp
  rw [hint] at hgl
  calc ∑ l : Fin (M + 1), starshadeRadialWeight a R M l * p.eval (starshadeRadialNode a R M l)
      = (R - a) * ∑ l : Fin (M + 1),
          (Quadrature.gaussLegendreUnitRule M).weights l *
            p.eval (a + (R - a) * Quadrature.gaussLegendreUnitNodes M l) := by
        simp only [starshadeRadialWeight_apply, starshadeRadialNode_apply, Finset.mul_sum,
          mul_assoc]
    _ = (R - a) * ((R - a)⁻¹ * ∫ r in Set.Ioo a R, p.eval r) := by rw [hgl]
    _ = ∫ r in Set.Ioo a R, p.eval r := by rw [← mul_assoc, mul_inv_cancel₀ hRa, one_mul]

/-- **Exact petal area quadrature**: when $A(r)$ is a polynomial of degree at most $2M$, the
corrected Gauss--Legendre petal rule reproduces the exact petal area
$\frac{2\pi}{N_p} \int_a^R r A(r)\,dr$. -/
theorem petalQuad_area_exact {a R : ℝ} (haR : a < R) (N_p M P : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ 2 * M) :
    ∑ idx : Fin (M + 1) × Fin (P + 1),
        petalQuadWeight a R N_p (fun r ↦ p.eval r) M P idx =
      (2 * Real.pi / N_p) * ∫ r in Set.Ioo a R, r * p.eval r := by
  have hdeg : (Polynomial.X * p).natDegree ≤ 2 * M + 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp; omega)
  rw [Fintype.sum_prod_type]
  have hfactor : ∑ l : Fin (M + 1), ∑ i : Fin (P + 1),
      petalQuadWeight a R N_p (fun r ↦ p.eval r) M P (l, i) =
      (∑ i : Fin (P + 1), starshadeAngularWeight N_p P i) *
        ∑ l : Fin (M + 1),
          starshadeRadialWeight a R M l *
            (Polynomial.X * p).eval (starshadeRadialNode a R M l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [petalQuadWeight_apply, Polynomial.eval_mul, Polynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor, sum_starshadeAngularWeight, sum_starshadeRadialWeight_mul_eval haR M _ hdeg]
  simp only [Polynomial.eval_mul, Polynomial.eval_X]

/-- Literal printed weight formula from `paper_resub.tex:920`, which evaluates $A(r_i)$ at the
angular index $i$ rather than $A(r_l)$ at the radial index $l$ (when $n_p = m$, i.e. $P = M$). -/
def printedPetalQuadWeight (a R : ℝ) (N_p : ℕ) (A : ℝ → ℝ) (M : ℕ)
    (idx : Fin (M + 1) × Fin (M + 1)) : ℝ :=
  starshadeRadialNode a R M idx.1 * starshadeRadialWeight a R M idx.1 *
    A (starshadeRadialNode a R M idx.2) * starshadeAngularWeight N_p M idx.2

/-- **Source discrepancy counterexample (`paper_resub.tex:920`)**: for $a = 1$, $R = 3$, $N_p = 4$,
$M = P = 1$ ($m = n_p = 2$), and linear apodization $A(r) = (3 - r)/2$, the printed weights
with $A(r_i)$ sum to $\pi$, whereas the exact petal area (and corrected `petalQuadWeight` sum) is
$5\pi / 6 \ne \pi$. -/
theorem printedPetalQuadWeight_area_ne_exact :
    let A : ℝ → ℝ := fun r ↦ (3 - r) / 2
    let exactArea : ℝ := (2 * Real.pi / 4) * ∫ r in Set.Ioo (1 : ℝ) 3, r * A r
    (∑ idx : Fin 2 × Fin 2, petalQuadWeight 1 3 4 A 1 1 idx = exactArea) ∧
      (∑ idx : Fin 2 × Fin 2, printedPetalQuadWeight 1 3 4 A 1 idx ≠ exactArea) := by
  intro A exactArea
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : starshadeRadialNode 1 3 1 0 = 2 - 1 / Real.sqrt 3 := by
    simp only [starshadeRadialNode_apply, Quadrature.gaussLegendreUnitNodes_one_zero]
    field_simp [hpos.ne']; ring
  have hr1 : starshadeRadialNode 1 3 1 1 = 2 + 1 / Real.sqrt 3 := by
    simp only [starshadeRadialNode_apply, Quadrature.gaussLegendreUnitNodes_one_one]
    field_simp [hpos.ne']; ring
  have hw0 : starshadeRadialWeight 1 3 1 0 = 1 := by
    simp only [starshadeRadialWeight_apply, Quadrature.gaussLegendreUnitRule_one_weights_zero]
    norm_num
  have hw1 : starshadeRadialWeight 1 3 1 1 = 1 := by
    simp only [starshadeRadialWeight_apply, Quadrature.gaussLegendreUnitRule_one_weights_one]
    norm_num
  have hwp0 : starshadeAngularWeight 4 1 0 = Real.pi / 4 := by
    simp only [starshadeAngularWeight_apply, Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Nat.cast_ofNat]
    ring
  have hwp1 : starshadeAngularWeight 4 1 1 = Real.pi / 4 := by
    simp only [starshadeAngularWeight_apply, Quadrature.gaussLegendreUnitRule_one_weights_one,
      Nat.cast_ofNat]
    ring
  have hcorr : ∑ idx : Fin 2 × Fin 2, petalQuadWeight 1 3 4 A 1 1 idx = 5 * Real.pi / 6 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, petalQuadWeight_apply, hr0, hr1, hw0, hw1, hwp0, hwp1, A]
    field_simp [hpos.ne']
    nlinarith [hsq]
  have hprint : ∑ idx : Fin 2 × Fin 2, printedPetalQuadWeight 1 3 4 A 1 idx = Real.pi := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, printedPetalQuadWeight, hr0, hr1, hw0, hw1, hwp0, hwp1, A]
    field_simp [hpos.ne']
    ring
  have hexact : exactArea = 5 * Real.pi / 6 := by
    let p : ℝ[X] := Polynomial.C (3 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X
    have hp_eval : ∀ r : ℝ, p.eval r = A r := by
      intro r; simp [p, A]; ring
    have hp_deg : p.natDegree ≤ 2 * 1 := by
      dsimp [p]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hpe := petalQuad_area_exact (a := 1) (R := 3) (by norm_num) 4 1 1 p hp_deg
    have hpe_lhs : ∑ idx : Fin 2 × Fin 2, petalQuadWeight 1 3 4 (fun r ↦ p.eval r) 1 1 idx =
        5 * Real.pi / 6 := by
      have hfn : (fun r ↦ p.eval r) = A := funext hp_eval
      rw [hfn]
      exact hcorr
    have hpe_rhs :
        (2 * Real.pi / (4 : ℕ)) * ∫ r in Set.Ioo (1 : ℝ) 3, r * p.eval r = exactArea := by
      dsimp only [exactArea]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun (r : ℝ) _ ↦ ?_
      rw [hp_eval]
    exact hpe_rhs.symm.trans (hpe.symm.trans hpe_lhs)
  refine ⟨hcorr.trans hexact.symm, ?_⟩
  rw [hprint, hexact]
  intro hpi
  have : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero this

/-! ### Offset hyper-Gaussian (HG) apodization profile -/

/-- Offset hyper-Gaussian (HG) starshade apodization profile: $A(r) = 1$ for $r < a$,
$A(r) = \exp(-((r - a)/b)^p)$ for $r \in [a, R]$, and $A(r) = 0$ for $r > R$
(Section 3.2, lines 862–865 and Section 3.2.1, lines 1002–1006). -/
def hgApodization (a b R : ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  if r < a then 1 else if r ≤ R then Real.exp (-(((r - a) / b) ^ p)) else 0

theorem hgApodization_def (a b R : ℝ) (p : ℕ) (r : ℝ) :
    hgApodization a b R p r =
      if r < a then 1 else if r ≤ R then Real.exp (-(((r - a) / b) ^ p)) else 0 := by rfl

@[simp, grind =]
theorem hgApodization_apply (a b R : ℝ) (p : ℕ) (r : ℝ) :
    hgApodization a b R p r =
      if r < a then 1 else if r ≤ R then Real.exp (-(((r - a) / b) ^ p)) else 0 := by rfl

/-- Measurability of `hgApodization a b R p` on `ℝ`. -/
theorem measurable_hgApodization (a b R : ℝ) (p : ℕ) :
    Measurable (hgApodization a b R p) := by
  have heq : hgApodization a b R p =
      fun r ↦ if r < a then (1 : ℝ)
        else if r ≤ R then Real.exp (-(((r - a) / b) ^ p)) else 0 := rfl
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ measurable_const
  exact (((measurable_id.sub measurable_const).div_const b).pow_const p).neg.exp

/-- Nonnegativity of `hgApodization` for every radius `r : ℝ`. -/
theorem hgApodization_nonneg (a b R : ℝ) (p : ℕ) (r : ℝ) :
    0 ≤ hgApodization a b R p r := by
  rw [hgApodization_apply]
  split_ifs <;> positivity

/-- Upper bound `hgApodization a b R p r ≤ 1` whenever `0 < b`. -/
theorem hgApodization_le_one {a b R : ℝ} (hb : 0 < b) (p : ℕ) (r : ℝ) :
    hgApodization a b R p r ≤ 1 := by
  rw [hgApodization_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact pow_nonneg (div_nonneg (sub_nonneg.mpr (not_lt.mp h1)) hb.le) p
  · exact zero_le_one

/-- Strict positivity of `hgApodization` on `[0, R]`. -/
theorem hgApodization_pos_of_mem_Icc {a b R : ℝ} (p : ℕ) {r : ℝ} (hr : r ∈ Set.Icc 0 R) :
    0 < hgApodization a b R p r := by
  rw [hgApodization_apply]
  split_ifs with h1 h2
  · exact zero_lt_one
  · exact Real.exp_pos _
  · exact absurd hr.2 h2

/-- Continuity of `hgApodization a b R p` on `[0, R]` for `1 ≤ p` (matching at $r = a$ since
$\exp(-0^p) = 1$). -/
theorem continuousOn_hgApodization (a b R : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ContinuousOn (hgApodization a b R p) (Set.Icc 0 R) := by
  have hp0 : p ≠ 0 := by omega
  let g_aux : ℝ → ℝ := fun r ↦ if r ≤ a then 1 else Real.exp (-(((r - a) / b) ^ p))
  have hg_cont : Continuous g_aux :=
    Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const fun r hr ↦ by
      simp [hr, zero_pow hp0]
  refine hg_cont.continuousOn.congr fun r hr ↦ ?_
  rw [hgApodization_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hr.2 h)]
  dsimp only [g_aux]
  rcases lt_trichotomy r a with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    simp [zero_pow hp0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.asymm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_ge)]

/-- **Tip jump discontinuity at $r = R$** (Section 3.2, lines 879–881): for $a \le R$,
$A(R) = \exp(-((R - a)/b)^p) > 0$ (finite petal tip width) while $A(r) \to 0$ as $r \to R^+$. -/
theorem hgApodization_tip_jump {a b R : ℝ} (haR : a ≤ R) (p : ℕ) :
    0 < hgApodization a b R p R ∧
      Filter.Tendsto (hgApodization a b R p) (nhdsWithin R (Set.Ioi R)) (nhds 0) := by
  refine ⟨?_, ?_⟩
  · rw [hgApodization_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr haR)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    exact Real.exp_pos _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Set.mem_Ioi] at hr
    rw [hgApodization_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (haR.trans hr.le))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hr))]

/-- Concrete HG starshade design parameters from Section 3.2.1 (`paper_resub.tex:1005–1006`):
$a = b = 12.5\,\mathrm{m}$, $R = 31\,\mathrm{m}$, $p = 6$, $N_p = 16$ petals, yielding a
strictly positive petal-tip apodization value $A(31) = \exp(-(37/25)^6) > 0$. -/
theorem hgDesign_tip_pos :
    0 < hgApodization (12.5 : ℝ) 12.5 31 6 31 :=
  (hgApodization_tip_jump (by norm_num) 6).1

/-- **Concrete HG starshade potential decomposition** (Section 3.2.1,
`paper_resub.tex:1005–1006`): for the $N_p = 16$ hyper-Gaussian design with
$a = b = 12.5\,\mathrm{m}$, $R = 31\,\mathrm{m}$, and $p = 6$,
`fresnelPotential_starshadeDomain_eq` splits the full occulter integral into the inner disc of
radius $12.5$ plus $16$ petal integrals. -/
theorem fresnelPotential_hgStarshade_eq (lam z : ℝ) (w : ℂ) :
    let A := hgApodization (12.5 : ℝ) 12.5 31 6
    fresnelPotential lam z (starshadeDomain 31 16 A) w =
      fresnelPotential lam z (Metric.ball (0 : ℂ) 12.5) w +
        (1 / (Complex.I * lam * z)) *
          ∑ k : Fin 16,
            ∫ r in Set.Ioo (12.5 : ℝ) 31,
              ∫ t in Set.Ioo (-Real.pi / 16) (Real.pi / 16),
                ((r * A r : ℝ) : ℂ) * fresnelKernel lam z w (petalMap 16 A k (r, t)) := by
  intro A
  exact fresnelPotential_starshadeDomain_eq (by norm_num) (by norm_num) (by omega)
    (measurable_hgApodization 12.5 12.5 31 6) (fun r hr ↦ by simp [hgApodization_apply, hr])
    (fun r _ ↦ ⟨hgApodization_nonneg _ _ _ _ r, hgApodization_le_one (by norm_num) _ r⟩) w

end Papers.arxiv_2010_05978
