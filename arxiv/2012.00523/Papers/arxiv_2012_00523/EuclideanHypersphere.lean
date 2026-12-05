module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova,
   "Hyperspheres in Euclidean and Minkowski 4-spaces as almost paracontact almost paracomplex
   Riemannian manifolds", arXiv:2012.00523, https://arxiv.org/abs/2012.00523v1, DOI:
   https://doi.org/10.30755/NSJOM.12136. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2012_00523.FrameStructure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Hypersphere `S₁` in Euclidean 4-Space

Formalization of Section 3 of Manev and Tavkova (arXiv:2012.00523): the
hypersphere `S₁` of radius `r > 0` in Euclidean 4-space `E4` equipped with its canonical almost
paracontact almost paracomplex Riemannian structure `(φ, ξ, η, g)` on the regular coordinate chart
`s1Domain = {u ∈ E3 | sin(u¹) ≠ 0 ∧ cos(u¹) ≠ 0}`.

## Source correspondence & conventions

- Matches `main.tex`,  (`\eqref{defS1}`–Theorem):
  parametrization, induced metric, orthonormal `φ`-frame, commutators, Levi-Civita connection,
  fundamental tensor `F`, Nijenhuis tensors `N` and `N̂`, Manev–Staikova class `𝓕₁ ⊕ 𝓕₁₁`,
  curvature tensor, Ricci/`*`-Ricci/scalar/`*`-scalar/sectional curvatures, and main theorem.
- Kulkarni–Nomizu sign: `TauCeti`'s `LinearMap.BilinForm.kulkarniNomizu` is the exact negative of
  the source paper's `g ⊙ h`, so eq. `\eqref{Rpi1}` reads
  `g(R(u, v)w, z) = (1 / (2 r²)) (g ⊙_{TauCeti} g)(u, v, w, z)`.
- Radius positivity `0 < r` is implicit in `e₁ = (1 / r) ∂₁`. All results use standard Lean axioms.
-/

public section

open Bundle FiberBundle Manifold TauCeti.Manifold TauCeti.ParacontactStructure VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2012_00523

private abbrev projE3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
private theorem projE3_apply (i : Fin 3) (v : E3) : projE3 i v = v i := rfl

private theorem hasFDerivAt_comp_proj {φ : ℝ → ℝ} {φ' : ℝ} (i : Fin 3) (u : E3)
    (hφ : HasDerivAt φ φ' (u i)) :
    HasFDerivAt (fun y : E3 ↦ φ (y i)) (φ' • projE3 i) u :=
  hφ.comp_hasFDerivAt u (projE3 i).hasFDerivAt

private theorem finrank_E3_real : (Module.finrank ℝ E3 : ℝ) = 3 := by
  exact_mod_cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

/-! ### 1. Coordinate Domain, Parametrization, and Tangent Frame -/

/-- Regular coordinate domain `{u ∈ E3 | sin(u¹) ≠ 0 ∧ cos(u¹) ≠ 0}` for the hypersphere `S₁`. -/
def s1Domain : TopologicalSpace.Opens E3 :=
  ⟨{u : E3 | Real.sin (u 1) ≠ 0 ∧ Real.cos (u 1) ≠ 0},
    (isOpen_ne.preimage (Real.continuous_sin.comp (projE3 1).continuous)).inter
      (isOpen_ne.preimage (Real.continuous_cos.comp (projE3 1).continuous))⟩

@[simp] theorem mem_s1Domain_iff (u : E3) :
    u ∈ s1Domain ↔ Real.sin (u 1) ≠ 0 ∧ Real.cos (u 1) ≠ 0 := Iff.rfl

/-- On `s1Domain`, `sin(x¹) ≠ 0`. -/
theorem s1Domain_sin_ne_zero (x : s1Domain) : Real.sin (x.1 1) ≠ 0 := x.2.1
/-- On `s1Domain`, `cos(x¹) ≠ 0`. -/
theorem s1Domain_cos_ne_zero (x : s1Domain) : Real.cos (x.1 1) ≠ 0 := x.2.2

/-- Every point `u : E3` with `u 1 ∈ [0, 2π)` avoiding `k π / 2` (`k : Fin 4`) belongs to
`s1Domain`. -/
theorem mem_s1Domain_of_ne_quarter_pi {u : E3} (hlo : 0 ≤ u 1) (hhi : u 1 < 2 * Real.pi)
    (hne : ∀ k : Fin 4, u 1 ≠ (k.1 : ℝ) * (Real.pi / 2)) : u ∈ s1Domain := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩
  · rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
    have h0 : (0 : ℤ) ≤ k := by
      by_contra hlt
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have hneg : (k : ℝ) * Real.pi ≤ -Real.pi := by nlinarith
      linarith
    have h2 : k < 2 := by
      by_contra hge
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.mp hge
      have hbig : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith
      linarith
    interval_cases k
    · exact hne 0 (by simp [← hk])
    · exact hne 2 (by
        simp only [Fin.val_two, Nat.cast_ofNat]
        simp only [Int.cast_one, one_mul] at hk; linarith)
  · have hs' : Real.sin (u 1 + Real.pi / 2) = 0 := by rw [Real.sin_add_pi_div_two, hc]
    rcases Real.sin_eq_zero_iff.mp hs' with ⟨k, hk⟩
    have h0 : (1 : ℤ) ≤ k := by
      by_contra hlt
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have hneg : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hpi.le
      linarith
    have h3 : k < 3 := by
      by_contra hge
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast not_lt.mp hge
      have hbig : 3 * Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith
      linarith
    interval_cases k
    · exact hne 1 (by norm_num; linarith)
    · exact hne 3 (by norm_num; linarith)

/-- Concrete witness point `(0, π/4, 0)` in `s1Domain`. -/
def s1WitnessPoint : s1Domain :=
  ⟨(Real.pi / 4) • stdBasis3 1, by
    have hu1 : ((Real.pi / 4) • stdBasis3 1) 1 = Real.pi / 4 := by simp [stdBasis3_apply]
    rw [mem_s1Domain_iff, hu1, Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by positivity, by positivity⟩⟩

/-- The regular coordinate chart `s1Domain` is nonempty. -/
theorem s1Domain_nonempty : (s1Domain : Set E3).Nonempty := ⟨s1WitnessPoint.1, s1WitnessPoint.2⟩

/-- Parametrization `z(u⁰, u¹, u²) = (r cos u¹ cos u², r cos u¹ sin u², r sin u¹ cos u⁰,
r sin u¹ sin u⁰)` of the Euclidean hypersphere `S₁ ⊂ E4` of radius `r`. -/
def s1Param (r : ℝ) (u : E3) : E4 :=
  WithLp.toLp 2 ![r * Real.cos (u 1) * Real.cos (u 2), r * Real.cos (u 1) * Real.sin (u 2),
    r * Real.sin (u 1) * Real.cos (u 0), r * Real.sin (u 1) * Real.sin (u 0)]

/-- Coordinate partial derivatives `∂_i z` (`i : Fin 3`) of `s1Param r` at `u`. -/
def s1Partial (r : ℝ) (u : E3) : Fin 3 → E4
  | 0 => WithLp.toLp 2
      ![0, 0, -(r * Real.sin (u 1) * Real.sin (u 0)), r * Real.sin (u 1) * Real.cos (u 0)]
  | 1 => WithLp.toLp 2 ![-(r * Real.sin (u 1) * Real.cos (u 2)),
      -(r * Real.sin (u 1) * Real.sin (u 2)),
      r * Real.cos (u 1) * Real.cos (u 0), r * Real.cos (u 1) * Real.sin (u 0)]
  | 2 => WithLp.toLp 2
      ![-(r * Real.cos (u 1) * Real.sin (u 2)), r * Real.cos (u 1) * Real.cos (u 2), 0, 0]

/-- Squared Euclidean norm identity `⟨z, z⟩ = r²` for `s1Param r u`. -/
theorem s1Param_inner_self (r : ℝ) (u : E3) : inner ℝ (s1Param r u) (s1Param r u) = r ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [s1Param, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (r * Real.cos (u 1)) ^ 2 * Real.sin_sq_add_cos_sq (u 2) +
    (r * Real.sin (u 1)) ^ 2 * Real.sin_sq_add_cos_sq (u 0) + r ^ 2 * Real.sin_sq_add_cos_sq (u 1)

/-- For `r > 0`, `s1Param r u` lies in the centered Euclidean sphere `Metric.sphere 0 r`. -/
theorem s1Param_mem_sphere {r : ℝ} (hr : 0 < r) (u : E3) :
    s1Param r u ∈ Metric.sphere (0 : E4) r := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖s1Param r u‖ ^ 2 = r ^ 2 := by rw [← real_inner_self_eq_norm_sq, s1Param_inner_self]
  nlinarith [norm_nonneg (s1Param r u)]

private theorem hasFDerivAt_s1Param (r : ℝ) (u : E3) :
    HasFDerivAt (s1Param r) (∑ i : Fin 3, (projE3 i).smulRight (s1Partial r u i)) u := by
  let L : E3 →L[ℝ] E4 := ∑ i : Fin 3, (projE3 i).smulRight (s1Partial r u i)
  let e : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  have hsin (i : Fin 3) := hasFDerivAt_comp_proj i u (Real.hasDerivAt_sin (u i))
  have hcos (i : Fin 3) := hasFDerivAt_comp_proj i u (Real.hasDerivAt_cos (u i))
  have hcoord : ∀ k : Fin 4, HasFDerivAt (fun y : E3 ↦ e (s1Param r y) k)
      ((ContinuousLinearMap.proj k).comp (e.toContinuousLinearMap.comp L)) u := fun k ↦ by
    fin_cases k
    · exact (((hcos 1).const_mul r).mul (hcos 2)).congr_fderiv <|
        ContinuousLinearMap.ext fun v ↦ by simp [L, e, s1Partial, Fin.sum_univ_three]; ring
    · exact (((hcos 1).const_mul r).mul (hsin 2)).congr_fderiv <|
        ContinuousLinearMap.ext fun v ↦ by simp [L, e, s1Partial, Fin.sum_univ_three]; ring
    · exact (((hsin 1).const_mul r).mul (hcos 0)).congr_fderiv <|
        ContinuousLinearMap.ext fun v ↦ by simp [L, e, s1Partial, Fin.sum_univ_three]; ring
    · exact (((hsin 1).const_mul r).mul (hsin 0)).congr_fderiv <|
        ContinuousLinearMap.ext fun v ↦ by simp [L, e, s1Partial, Fin.sum_univ_three]; ring
  refine ((e.symm.hasFDerivAt.comp u (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ e.symm_apply_apply (s1Param r y))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.comp_apply, L])

/-- Explicit differential of `s1Param r` in coordinate partial derivatives. -/
theorem fderiv_s1Param_apply (r : ℝ) (u v : E3) :
    fderiv ℝ (s1Param r) u v =
      v 0 • s1Partial r u 0 + v 1 • s1Partial r u 1 + v 2 • s1Partial r u 2 := by
  rw [(hasFDerivAt_s1Param r u).fderiv]; simp [Fin.sum_univ_three]

/-- Coordinate derivative `∂_i z = fderiv ℝ (s1Param r) u (stdBasis3 i)`. -/
theorem fderiv_s1Param_stdBasis3 (r : ℝ) (u : E3) (i : Fin 3) :
    fderiv ℝ (s1Param r) u (stdBasis3 i) = s1Partial r u i := by
  rw [fderiv_s1Param_apply]; fin_cases i <;> simp [stdBasis3_apply]

private theorem s1Partial_inner (r : ℝ) (u : E3) (i j : Fin 3) :
    inner ℝ (s1Partial r u i) (s1Partial r u j) =
      match i.1, j.1 with
      | 0, 0 => r ^ 2 * Real.sin (u 1) ^ 2
      | 1, 1 => r ^ 2
      | 2, 2 => r ^ 2 * Real.cos (u 1) ^ 2
      | _, _ => 0 := by
  have h0 := Real.sin_sq_add_cos_sq (u 0)
  have h1 := Real.sin_sq_add_cos_sq (u 1)
  have h2 := Real.sin_sq_add_cos_sq (u 2)
  fin_cases i <;> fin_cases j <;>
    (rw [PiLp.inner_apply, Fin.sum_univ_four]
     simp only [s1Partial, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]) <;>
    first
    | ring1
    | linear_combination (r * Real.sin (u 1)) ^ 2 * h0
    | linear_combination (r * Real.cos (u 1)) ^ 2 * h2
    | linear_combination (r * Real.sin (u 1)) ^ 2 * h2 +
        (r * Real.cos (u 1)) ^ 2 * h0 + r ^ 2 * h1

/-- Inner product `⟨∂₀, ∂₀⟩ = r² sin² u¹`. -/
theorem fderiv_s1Param_inner_zero (r : ℝ) (u : E3) :
    inner ℝ (fderiv ℝ (s1Param r) u (stdBasis3 0)) (fderiv ℝ (s1Param r) u (stdBasis3 0)) =
      r ^ 2 * Real.sin (u 1) ^ 2 := by
  rw [fderiv_s1Param_stdBasis3]; exact s1Partial_inner r u 0 0

/-- Inner product `⟨∂₁, ∂₁⟩ = r²`. -/
theorem fderiv_s1Param_inner_one (r : ℝ) (u : E3) :
    inner ℝ (fderiv ℝ (s1Param r) u (stdBasis3 1)) (fderiv ℝ (s1Param r) u (stdBasis3 1)) =
      r ^ 2 := by
  rw [fderiv_s1Param_stdBasis3]; exact s1Partial_inner r u 1 1

/-- Inner product `⟨∂₂, ∂₂⟩ = r² cos² u¹`. -/
theorem fderiv_s1Param_inner_two (r : ℝ) (u : E3) :
    inner ℝ (fderiv ℝ (s1Param r) u (stdBasis3 2)) (fderiv ℝ (s1Param r) u (stdBasis3 2)) =
      r ^ 2 * Real.cos (u 1) ^ 2 := by
  rw [fderiv_s1Param_stdBasis3]; exact s1Partial_inner r u 2 2

/-- Orthogonality `⟨∂_i, ∂_j⟩ = 0` for `i ≠ j`. -/
theorem fderiv_s1Param_inner_of_ne (r : ℝ) (u : E3) {i j : Fin 3} (hij : i ≠ j) :
    inner ℝ (fderiv ℝ (s1Param r) u (stdBasis3 i)) (fderiv ℝ (s1Param r) u (stdBasis3 j)) = 0 := by
  rw [fderiv_s1Param_stdBasis3, fderiv_s1Param_stdBasis3, s1Partial_inner]
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### 2. Scale Functions, Orthonormal `φ`-Frame, and Induced Structure -/

/-- Metric scale functions `f₀(u) = r |sin u¹|`, `f₁(u) = r`, `f₂(u) = r |cos u¹|`. -/
def s1Scale (r : ℝ) : Fin 3 → E3 → ℝ :=
  ![fun u ↦ r * |Real.sin (u 1)|, fun _ ↦ r, fun u ↦ r * |Real.cos (u 1)|]

private theorem contDiffAt_abs_of_ne_zero {g : E3 → ℝ} {u : E3}
    (hg : ContDiffAt ℝ ∞ g u) (hne : g u ≠ 0) : ContDiffAt ℝ ∞ (fun y ↦ |g y|) u := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hg.neg.congr_of_eventuallyEq <|
      (hg.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ ↦ abs_of_neg
  · exact hg.congr_of_eventuallyEq <|
      (hg.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)).mono fun _ ↦ abs_of_pos

/-- Smoothness of the metric scale functions `s1Scale r i` on `s1Domain`. -/
theorem s1Scale_contDiffOn (r : ℝ) (i : Fin 3) : ContDiffOn ℝ ∞ (s1Scale r i) s1Domain := by
  have hproj1 : ContDiff ℝ ∞ (fun u : E3 ↦ u 1) := (projE3 1).contDiff
  fin_cases i
  · exact fun u hu ↦ (contDiffAt_const.mul (contDiffAt_abs_of_ne_zero
      (Real.contDiff_sin.comp hproj1).contDiffAt hu.1)).contDiffWithinAt
  · exact contDiffOn_const
  · exact fun u hu ↦ (contDiffAt_const.mul (contDiffAt_abs_of_ne_zero
      (Real.contDiff_cos.comp hproj1).contDiffAt hu.2)).contDiffWithinAt

/-- Nonvanishing of `s1Scale r i` on `s1Domain` when `0 < r`. -/
theorem s1Scale_ne_zero {r : ℝ} (hr : 0 < r) (i : Fin 3) (x : s1Domain) :
    s1Scale r i x.1 ≠ 0 := by
  fin_cases i
  · exact mul_ne_zero hr.ne' (abs_ne_zero.mpr x.2.1)
  · exact hr.ne'
  · exact mul_ne_zero hr.ne' (abs_ne_zero.mpr x.2.2)

/-- Orthonormal `φ`-basis `{e₀(x), e₁(x), e₂(x)}` on `T_x S₁`. -/
def s1Basis (r : ℝ) (hr : 0 < r) (x : s1Domain) :
    Module.Basis (Fin 3) ℝ (TangentSpace I3 x) :=
  frameBasis (s1Scale r) (s1Scale_ne_zero hr) x

/-- Orthonormal coordinate frame `e_i` on `s1Domain`. -/
def s1Frame (r : ℝ) (hr : 0 < r) (i : Fin 3) (x : s1Domain) : TangentSpace I3 x :=
  s1Basis r hr x i

theorem s1Frame_def {r : ℝ} (hr : 0 < r) (i : Fin 3) (x : s1Domain) :
    s1Frame r hr i x = s1Basis r hr x i := by rfl

/-- Identification of `s1Frame` with `frameVec (s1Scale r)`. -/
theorem s1Frame_eq_frameVec {r : ℝ} (hr : 0 < r) (i : Fin 3) (x : s1Domain) :
    s1Frame r hr i x = frameVec (s1Scale r) i x :=
  frameBasis_apply (s1Scale r) (s1Scale_ne_zero hr) x i

@[simp] theorem s1Basis_repr_s1Frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    (s1Basis r hr x).repr (s1Frame r hr i x) j = if i = j then 1 else 0 := by
  rw [s1Frame_def, Module.Basis.repr_self, Finsupp.single_apply]

private theorem inv_mul_abs_eq_sign_div {r t : ℝ} (ht : t ≠ 0) :
    (r * |t|)⁻¹ = Real.sign t / (r * t) := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring

/-- Explicit expression `e₀ = (sgn(sin u¹) / (r sin u¹)) ∂₀` on `S₁`. -/
theorem s1Frame_zero {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    s1Frame r hr 0 x = (Real.sign (Real.sin (x.1 1)) / (r * Real.sin (x.1 1))) • stdBasis3 0 := by
  rw [s1Frame_eq_frameVec, frameVec_def]
  change (r * |Real.sin (x.1 1)|)⁻¹ • stdBasis3 0 = _; rw [inv_mul_abs_eq_sign_div x.2.1]

/-- Explicit expression `e₁ = (1 / r) ∂₁` on `S₁`. -/
theorem s1Frame_one {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    s1Frame r hr 1 x = (1 / r) • stdBasis3 1 := by
  rw [s1Frame_eq_frameVec, frameVec_def]; change r⁻¹ • stdBasis3 1 = _; rw [one_div]

/-- Explicit expression `e₂ = (sgn(cos u¹) / (r cos u¹)) ∂₂` on `S₁`. -/
theorem s1Frame_two {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    s1Frame r hr 2 x = (Real.sign (Real.cos (x.1 1)) / (r * Real.cos (x.1 1))) • stdBasis3 2 := by
  rw [s1Frame_eq_frameVec, frameVec_def]
  change (r * |Real.cos (x.1 1)|)⁻¹ • stdBasis3 2 = _; rw [inv_mul_abs_eq_sign_div x.2.2]

/-- Canonical 3-dimensional almost paracontact almost paracomplex Riemannian structure
`(φ, ξ, η, g)` on the Euclidean hypersphere `S₁` of radius `r > 0`. -/
def s1Structure (r : ℝ) (hr : 0 < r) : AlmostParacontactRiemannianStructure I3 s1Domain :=
  diagParacontactStructure (s1Scale r) (s1Scale_contDiffOn r) (s1Scale_ne_zero hr)

/-- `{e₀, e₁, e₂}` is an orthonormal `φ`-basis for `s1Structure r hr` at every `x : s1Domain`. -/
theorem s1Structure_isPhiBasis3 {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    ((s1Structure r hr).toParacontact x).IsPhiBasis3
      ((s1Structure r hr).metric x).toBilinForm (s1Basis r hr x) :=
  diagParacontactStructure_isPhiBasis3 (s1Scale r) (s1Scale_contDiffOn r) (s1Scale_ne_zero hr) x

/-- Half-dimension `n = 1` (`2n + 1 = 3`) for `s1Structure r hr`. -/
theorem s1Structure_halfDim {r : ℝ} (hr : 0 < r) : (s1Structure r hr).halfDim = 1 :=
  diagParacontactStructure_halfDim (s1Scale r) (s1Scale_contDiffOn r) (s1Scale_ne_zero hr)

@[simp] theorem s1Structure_φ_zero {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).φ x (s1Frame r hr 0 x) = 0 :=
  ((isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)).1

@[simp] theorem s1Structure_φ_one {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).φ x (s1Frame r hr 1 x) = s1Frame r hr 2 x :=
  ((isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)).2.1

@[simp] theorem s1Structure_φ_two {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).φ x (s1Frame r hr 2 x) = s1Frame r hr 1 x :=
  ((isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)).2.2.1

@[simp] theorem s1Structure_ξ {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).ξ x = s1Frame r hr 0 x :=
  ((isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)).2.2.2.1

@[simp] theorem s1Structure_η_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i : Fin 3) :
    (s1Structure r hr).η x (s1Frame r hr i x) = if i = 0 then 1 else 0 := by
  have h := (isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)
  fin_cases i <;> [exact h.2.2.2.2.1; exact h.2.2.2.2.2.1; exact h.2.2.2.2.2.2.1]

/-- Orthonormality `g(e_i, e_j) = δ_{ij}` of `s1Frame r hr`. -/
theorem s1Structure_metric_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    (s1Structure r hr).metric x (s1Frame r hr i x) (s1Frame r hr j x) =
      if i = j then 1 else 0 :=
  ((isPhiBasis3_iff _ _ _).mp (s1Structure_isPhiBasis3 hr x)).2.2.2.2.2.2.2 i j

/-- The Riemannian metric of `s1Structure r hr` coincides with the pullback of the Euclidean inner
product on `E4` along `s1Param r`. -/
theorem s1Structure_metric_eq_pullback {r : ℝ} (hr : 0 < r) (x : s1Domain)
    (v w : TangentSpace I3 x) :
    (s1Structure r hr).metric x v w =
      inner ℝ (fderiv ℝ (s1Param r) x.1 v) (fderiv ℝ (s1Param r) x.1 w) := by
  have hframe (i j : Fin 3) :
      inner ℝ (fderiv ℝ (s1Param r) x.1 (s1Frame r hr i x))
        (fderiv ℝ (s1Param r) x.1 (s1Frame r hr j x)) = if i = j then 1 else 0 := by
    rw [s1Frame_eq_frameVec, s1Frame_eq_frameVec, frameVec_def, frameVec_def, map_smul, map_smul,
      fderiv_s1Param_stdBasis3, fderiv_s1Param_stdBasis3, inner_smul_left, inner_smul_right,
      conj_trivial, s1Partial_inner]
    fin_cases i <;> fin_cases j <;> simp [s1Scale]
    · field_simp [hr.ne', x.2.1]; rw [sq_abs]
    · field_simp [hr.ne']
    · field_simp [hr.ne', x.2.2]; rw [sq_abs]
  have hrepr (z : TangentSpace I3 x) :
      z = ∑ i : Fin 3, (s1Basis r hr x).repr z i • s1Frame r hr i x :=
    ((s1Basis r hr x).sum_repr z).symm
  have hfd (z : TangentSpace I3 x) :
      fderiv ℝ (s1Param r) x.1 z =
        ∑ i : Fin 3, (s1Basis r hr x).repr z i • fderiv ℝ (s1Param r) x.1 (s1Frame r hr i x) := by
    conv_lhs => rw [hrepr z]
    exact (map_sum (fderiv ℝ (s1Param r) x.1) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
  conv_lhs => rw [hrepr v, hrepr w]
  rw [hfd v, hfd w]
  simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    s1Structure_metric_frame, hframe, Fin.reduceEq, ↓reduceIte]

/-- `s1Param r` is an immersion at every point of `s1Domain`. -/
theorem s1Param_fderiv_injective {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    Function.Injective (fderiv ℝ (s1Param r) x.1) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  by_contra hv0
  have hpos : 0 < (s1Structure r hr).metric x v v := (s1Structure r hr).metric_pos x v hv0
  rw [s1Structure_metric_eq_pullback hr x v v, hv, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Frame Commutators and Levi-Civita Connection -/

private theorem hasFDerivAt_inv_mul_abs {r : ℝ} (hr : r ≠ 0) {g : E3 → ℝ} {u : E3}
    {L : E3 →L[ℝ] ℝ} (hg : HasFDerivAt g L u) (hne : g u ≠ 0) :
    HasFDerivAt (fun y ↦ (r * |g y|)⁻¹) (-((r * |g u|)⁻¹ * (g u)⁻¹) • L) u := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g u ^ 2)⁻¹) • L) u := by
    simpa [Function.comp_def] using (hasDerivAt_inv hne).comp_hasFDerivAt u hg
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ((hinv.const_mul (-r)⁻¹).congr_of_eventuallyEq <|
      (hg.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hy ↦ by
        rw [abs_of_neg hy]; ring).congr_fderiv ?_
    rw [abs_of_neg hlt, smul_smul]; congr 1; field_simp [hr, hne]
  · refine ((hinv.const_mul r⁻¹).congr_of_eventuallyEq <|
      (hg.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)).mono fun _ hy ↦ by
        rw [abs_of_pos hy]; ring).congr_fderiv ?_
    rw [abs_of_pos hgt, smul_smul]; congr 1; field_simp [hr, hne]

private theorem hasFDerivAt_s1Inv {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    HasFDerivAt (fun y : E3 ↦ (s1Scale r 0 y)⁻¹)
      (-((r * |Real.sin (x.1 1)|)⁻¹ * (Real.sin (x.1 1))⁻¹) •
        Real.cos (x.1 1) • projE3 1) x.1 ∧
    HasFDerivAt (fun y : E3 ↦ (s1Scale r 1 y)⁻¹) (0 : E3 →L[ℝ] ℝ) x.1 ∧
    HasFDerivAt (fun y : E3 ↦ (s1Scale r 2 y)⁻¹)
      (-((r * |Real.cos (x.1 1)|)⁻¹ * (Real.cos (x.1 1))⁻¹) •
        (-Real.sin (x.1 1)) • projE3 1) x.1 :=
  ⟨hasFDerivAt_inv_mul_abs hr.ne' (hasFDerivAt_comp_proj 1 x.1 (Real.hasDerivAt_sin _)) x.2.1,
    hasFDerivAt_const r⁻¹ x.1,
    hasFDerivAt_inv_mul_abs hr.ne' (hasFDerivAt_comp_proj 1 x.1 (Real.hasDerivAt_cos _)) x.2.2⟩

private theorem s1_lieBracket_scaled {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3)
    {La Lb : E3 →L[ℝ] ℝ}
    (ha : HasFDerivAt (fun y : E3 ↦ (s1Scale r i y)⁻¹) La x.1)
    (hb : HasFDerivAt (fun y : E3 ↦ (s1Scale r j y)⁻¹) Lb x.1) :
    mlieBracket I3 (s1Frame r hr i) (s1Frame r hr j) x =
      ((s1Scale r i x.1)⁻¹ * Lb (stdBasis3 i)) • stdBasis3 j -
      ((s1Scale r j x.1)⁻¹ * La (stdBasis3 j)) • stdBasis3 i := by
  have hfun (m : Fin 3) : s1Frame r hr m = fun y : s1Domain ↦ (s1Scale r m y.1)⁻¹ • stdBasis3 m :=
    funext fun y ↦ by rw [s1Frame_eq_frameVec, frameVec_def]
  rw [hfun i, hfun j, mlieBracket_scaled_stdBasis3 ha.differentiableAt hb.differentiableAt i j,
    ha.fderiv, hb.fderiv]

/-- Lie bracket `[e₀, e₁] = (1 / r) cot(u¹) e₀` on `S₁`. -/
theorem s1_lieBracket_01 {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    mlieBracket I3 (s1Frame r hr 0) (s1Frame r hr 1) x =
      ((1 / r) * Real.cot (x.1 1)) • s1Frame r hr 0 x := by
  have hd := hasFDerivAt_s1Inv hr x
  rw [s1_lieBracket_scaled hr x 0 1 hd.1 hd.2.1, s1Frame_eq_frameVec, frameVec_def]
  simp only [s1Scale, Matrix.cons_val_zero, Matrix.cons_val_one, zero_apply, mul_zero, zero_smul,
    zero_sub, smul_apply, projE3_apply, stdBasis3_apply, ↓reduceIte, smul_eq_mul, mul_one]
  change -((r⁻¹ * (-((r * |Real.sin (x.1 1)|)⁻¹ * (Real.sin (x.1 1))⁻¹) * Real.cos (x.1 1))) •
      stdBasis3 0) =
    ((1 / r * Real.cot (x.1 1)) • ((r * |Real.sin (x.1 1)|)⁻¹ • stdBasis3 0) : E3)
  rw [← neg_smul, smul_smul, Real.cot_eq_cos_div_sin]; congr 1; field_simp [hr.ne', x.2.1]

/-- Lie bracket `[e₀, e₂] = 0` on `S₁`. -/
theorem s1_lieBracket_02 {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    mlieBracket I3 (s1Frame r hr 0) (s1Frame r hr 2) x = 0 := by
  have hd := hasFDerivAt_s1Inv hr x
  rw [s1_lieBracket_scaled hr x 0 2 hd.1 hd.2.2]
  simp [stdBasis3_apply]; rfl

/-- Lie bracket `[e₁, e₂] = (1 / r) tan(u¹) e₂` on `S₁`. -/
theorem s1_lieBracket_12 {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    mlieBracket I3 (s1Frame r hr 1) (s1Frame r hr 2) x =
      ((1 / r) * Real.tan (x.1 1)) • s1Frame r hr 2 x := by
  have hd := hasFDerivAt_s1Inv hr x
  rw [s1_lieBracket_scaled hr x 1 2 hd.2.1 hd.2.2, s1Frame_eq_frameVec, frameVec_def]
  simp only [s1Scale, Matrix.cons_val_one, Matrix.cons_val, zero_apply, mul_zero, zero_smul,
    sub_zero, smul_apply, projE3_apply, stdBasis3_apply, ↓reduceIte, smul_eq_mul, mul_one]
  change (r⁻¹ * (-((r * |Real.cos (x.1 1)|)⁻¹ * (Real.cos (x.1 1))⁻¹) * -Real.sin (x.1 1))) •
      stdBasis3 2 =
    ((1 / r * Real.tan (x.1 1)) • ((r * |Real.cos (x.1 1)|)⁻¹ • stdBasis3 2) : E3)
  rw [smul_smul, Real.tan_eq_sin_div_cos]; congr 1; field_simp [hr.ne', x.2.2]

private theorem s1_lieBracket_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    mlieBracket I3 (s1Frame r hr i) (s1Frame r hr j) x =
      match i.1, j.1 with
      | 0, 1 => ((1 / r) * Real.cot (x.1 1)) • s1Frame r hr 0 x
      | 1, 0 => -(((1 / r) * Real.cot (x.1 1)) • s1Frame r hr 0 x)
      | 1, 2 => ((1 / r) * Real.tan (x.1 1)) • s1Frame r hr 2 x
      | 2, 1 => -(((1 / r) * Real.tan (x.1 1)) • s1Frame r hr 2 x)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only
  · simp [mlieBracket_self]
  · exact s1_lieBracket_01 hr x
  · exact s1_lieBracket_02 hr x
  · rw [mlieBracket_swap_apply]; exact congrArg Neg.neg (s1_lieBracket_01 hr x)
  · simp [mlieBracket_self]
  · exact s1_lieBracket_12 hr x
  · rw [mlieBracket_swap_apply, show mlieBracket I3 (s1Frame r hr ⟨0, by decide⟩)
      (s1Frame r hr ⟨2, by decide⟩) x = 0 from s1_lieBracket_02 hr x, neg_zero]; rfl
  · rw [mlieBracket_swap_apply]; exact congrArg Neg.neg (s1_lieBracket_12 hr x)
  · simp [mlieBracket_self]

private theorem contMDiff_s1Frame {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : s1Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (s1Frame r hr i x)) := by
  have h : (fun x : s1Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (s1Frame r hr i x)) =
      fun x : s1Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (frameVec (s1Scale r) i x) :=
    funext fun x ↦ by rw [s1Frame_eq_frameVec]
  rw [h]; exact contMDiff_frameVec (s1Scale r) (s1Scale_contDiffOn r) (s1Scale_ne_zero hr) i

/-- All 9 Levi-Civita covariant derivatives `∇_{e_i} e_j` (`S.cov (e j) x (e i x)`) along the
orthonormal frame `{e₀, e₁, e₂}` on `S₁`. -/
theorem s1_cov_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    (s1Structure r hr).cov (s1Frame r hr j) x (s1Frame r hr i x) =
      match i, j with
      | 0, 0 => -((1 / r) * Real.cot (x.1 1)) • s1Frame r hr 1 x
      | 0, 1 => ((1 / r) * Real.cot (x.1 1)) • s1Frame r hr 0 x
      | 2, 1 => -((1 / r) * Real.tan (x.1 1)) • s1Frame r hr 2 x
      | 2, 2 => ((1 / r) * Real.tan (x.1 1)) • s1Frame r hr 1 x
      | _, _ => 0 := by
  rw [cov_orthonormalFrame_eq_koszul (s1Structure r hr) (s1Frame r hr) (contMDiff_s1Frame hr)
    (s1Structure_metric_frame hr) x i j, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [s1_lieBracket_frame, s1Structure_metric_frame] <;> module

/-! ### 4. Fundamental Tensor `F`, Nijenhuis Tensors, and Manev–Staikova Classification -/

/-- All 27 frame components `F(e_i, e_j, e_k)` of the fundamental tensor on `S₁`. -/
theorem s1_tensorF_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j k : Fin 3) :
    (s1Structure r hr).tensorF x (s1Frame r hr i x) (s1Frame r hr j x) (s1Frame r hr k x) =
      match i, j, k with
      | 0, 0, 2 | 0, 2, 0 => (1 / r) * Real.cot (x.1 1)
      | 2, 1, 1 => (2 / r) * Real.tan (x.1 1)
      | 2, 2, 2 => -((2 / r) * Real.tan (x.1 1))
      | _, _, _ => 0 := by
  have hfeq (m : Fin 3) : frameVec (s1Scale r) m = s1Frame r hr m :=
    funext fun y ↦ (s1Frame_eq_frameVec hr m y).symm
  have hs : diagParacontactStructure (s1Scale r) (s1Scale_contDiffOn r)
      (s1Scale_ne_zero hr) = s1Structure r hr := rfl
  fin_cases j
  · change (s1Structure r hr).tensorF x (s1Frame r hr i x) (s1Frame r hr 0 x) _ = _
    rw [s1Frame_eq_frameVec hr 0 x, s1Structure,
      diagParacontactStructure_tensorF_zero (s1Scale r) (s1Scale_contDiffOn r)
        (s1Scale_ne_zero hr), hfeq 0, hs]
    fin_cases i <;> fin_cases k <;> simp [s1_cov_frame, s1Structure_metric_frame]
  · change (s1Structure r hr).tensorF x (s1Frame r hr i x) (s1Frame r hr 1 x) _ = _
    rw [s1Frame_eq_frameVec hr 1 x, s1Structure,
      diagParacontactStructure_tensorF_one (s1Scale r) (s1Scale_contDiffOn r)
        (s1Scale_ne_zero hr), hfeq 1, hfeq 2, hs]
    fin_cases i <;> fin_cases k <;> simp [s1_cov_frame, s1Structure_metric_frame]; ring
  · change (s1Structure r hr).tensorF x (s1Frame r hr i x) (s1Frame r hr 2 x) _ = _
    rw [s1Frame_eq_frameVec hr 2 x, s1Structure,
      diagParacontactStructure_tensorF_two (s1Scale r) (s1Scale_contDiffOn r)
        (s1Scale_ne_zero hr), hfeq 1, hfeq 2, hs]
    fin_cases i <;> fin_cases k <;> simp [s1_cov_frame, s1Structure_metric_frame]; ring

/-- All 27 frame components `N(e_i, e_j, e_k)` of the Nijenhuis tensor on `S₁`. -/
theorem s1_nijenhuisTensor_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j k : Fin 3) :
    (s1Structure r hr).nijenhuisTensor x
        (s1Frame r hr i x) (s1Frame r hr j x) (s1Frame r hr k x) =
      match i, j, k with
      | 0, 1, 0 => (1 / r) * Real.cot (x.1 1)
      | 1, 0, 0 => -((1 / r) * Real.cot (x.1 1))
      | _, _, _ => 0 := by
  rw [AlmostParacontactRiemannianStructure.nijenhuisTensor_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [s1_tensorF_frame]

/-- All 27 frame components `N̂(e_i, e_j, e_k)` of the associated Nijenhuis tensor on `S₁`. -/
theorem s1_assocNijenhuisTensor_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j k : Fin 3) :
    (s1Structure r hr).assocNijenhuisTensor x
        (s1Frame r hr i x) (s1Frame r hr j x) (s1Frame r hr k x) =
      match i, j, k with
      | 2, 2, 1 | 1, 1, 1 => (4 / r) * Real.tan (x.1 1)
      | 1, 2, 2 | 2, 1, 2 => -((4 / r) * Real.tan (x.1 1))
      | 0, 0, 1 => -((2 / r) * Real.cot (x.1 1))
      | 0, 1, 0 | 1, 0, 0 => (1 / r) * Real.cot (x.1 1)
      | _, _, _ => 0 := by
  rw [AlmostParacontactRiemannianStructure.assocNijenhuisTensor_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [s1_tensorF_frame] <;> ring

/-- `S₁` lies in the Manev–Staikova direct-sum class `𝓕₁ ⊕ 𝓕₁₁` (`IsInClassSet {0, 10}`). -/
theorem s1_isInClassSet {r : ℝ} (hr : 0 < r) : (s1Structure r hr).IsInClassSet {0, 10} := by
  rw [AlmostParacontactRiemannianStructure.isInClassSet_iff]
  intro k hk x u v w
  have hb := s1Structure_isPhiBasis3 hr x
  fin_cases k
  · exact absurd (by decide : (0 : Fin 11) ∈ ({0, 10} : Finset (Fin 11))) hk
  · exact (s1Structure r hr).component_one_eq_zero_of_isPhiBasis3 hb u v w
  · exact (s1Structure r hr).component_two_eq_zero_of_isPhiBasis3 hb u v w
  · simp [(s1Structure r hr).component_three_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · simp [(s1Structure r hr).component_four_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · exact (s1Structure r hr).component_five_eq_zero_of_isPhiBasis3 hb u v w
  · exact (s1Structure r hr).component_six_eq_zero_of_isPhiBasis3 hb u v w
  · simp [(s1Structure r hr).component_seven_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · simp [(s1Structure r hr).component_eight_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · simp [(s1Structure r hr).component_nine_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · exact absurd (by decide : (10 : Fin 11) ∈ ({0, 10} : Finset (Fin 11))) hk

/-- `F = F¹ + F¹¹` identically on `S₁`. -/
theorem s1_tensorF_eq_component_zero_add_ten {r : ℝ} (hr : 0 < r) (x : s1Domain)
    (u v w : TangentSpace I3 x) :
    (s1Structure r hr).tensorF x u v w =
      (s1Structure r hr).component 0 x u v w + (s1Structure r hr).component 10 x u v w := by
  simpa using (s1_isInClassSet hr).tensorF_eq_sum x u v w

/-- Explicit coordinate formula for `F(u, v, w)` in the `φ`-basis `{e₀, e₁, e₂}` on `S₁`. -/
theorem s1_tensorF_coord {r : ℝ} (hr : 0 < r) (x : s1Domain) (u v w : TangentSpace I3 x) :
    (s1Structure r hr).tensorF x u v w =
      (2 / r) * Real.tan (x.1 1) * (s1Basis r hr x).repr u 2 *
        ((s1Basis r hr x).repr v 1 * (s1Basis r hr x).repr w 1 -
          (s1Basis r hr x).repr v 2 * (s1Basis r hr x).repr w 2) +
      (1 / r) * Real.cot (x.1 1) * (s1Basis r hr x).repr u 0 *
        ((s1Basis r hr x).repr v 0 * (s1Basis r hr x).repr w 2 +
          (s1Basis r hr x).repr v 2 * (s1Basis r hr x).repr w 0) := by
  have hb := s1Structure_isPhiBasis3 hr x
  rw [s1_tensorF_eq_component_zero_add_ten hr x u v w,
    (s1Structure r hr).component_zero_of_isPhiBasis3 hb u v w,
    (s1Structure r hr).component_ten_of_isPhiBasis3 hb u v w]
  simp only [← s1Frame_def, s1_tensorF_frame]; ring

/-- Non-vanishing components of `F¹` and `F¹¹` and Lee-form evaluations on `S₁`. -/
theorem s1_component_vals {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).component 0 x (s1Frame r hr 2 x) (s1Frame r hr 1 x) (s1Frame r hr 1 x) =
      (2 / r) * Real.tan (x.1 1) ∧
    (s1Structure r hr).component 0 x (s1Frame r hr 2 x) (s1Frame r hr 2 x) (s1Frame r hr 2 x) =
      -((2 / r) * Real.tan (x.1 1)) ∧
    -(s1Structure r hr).leeFormTheta x (s1Frame r hr 2 x) = (2 / r) * Real.tan (x.1 1) ∧
    (2 / r) * Real.tan (x.1 1) ≠ 0 ∧
    (s1Structure r hr).component 10 x (s1Frame r hr 0 x) (s1Frame r hr 0 x) (s1Frame r hr 2 x) =
      (1 / r) * Real.cot (x.1 1) ∧
    (s1Structure r hr).component 10 x (s1Frame r hr 0 x) (s1Frame r hr 2 x) (s1Frame r hr 0 x) =
      (1 / r) * Real.cot (x.1 1) ∧
    (s1Structure r hr).leeFormOmega x (s1Frame r hr 2 x) = (1 / r) * Real.cot (x.1 1) ∧
    (1 / r) * Real.cot (x.1 1) ≠ 0 := by
  have hb := s1Structure_isPhiBasis3 hr x
  have hlee := (s1Structure r hr).leeForms_of_isPhiBasis3 hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [(s1Structure r hr).component_zero_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · simp [(s1Structure r hr).component_zero_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · rw [s1Frame_def, hlee.2.2.2.2.1]; simp [← s1Frame_def, s1_tensorF_frame]
  · rw [Real.tan_eq_sin_div_cos]
    exact mul_ne_zero (div_ne_zero (by norm_num) hr.ne') (div_ne_zero x.2.1 x.2.2)
  · simp [(s1Structure r hr).component_ten_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · simp [(s1Structure r hr).component_ten_of_isPhiBasis3 hb, ← s1Frame_def, s1_tensorF_frame]
  · rw [s1Frame_def, hlee.2.2.2.2.2.2.2.2.2.2]; simp [← s1Frame_def, s1_tensorF_frame]
  · rw [Real.cot_eq_cos_div_sin]
    exact mul_ne_zero (div_ne_zero one_ne_zero hr.ne') (div_ne_zero x.2.2 x.2.1)

/-- `S₁` does not belong to the basic class `𝓕₁` (`IsBasicClass 0`). -/
theorem s1_not_isBasicClass_zero {r : ℝ} (hr : 0 < r) : ¬ (s1Structure r hr).IsBasicClass 0 := by
  intro h
  have hval := s1_component_vals hr s1WitnessPoint
  have h0 := (AlmostParacontactRiemannianStructure.isBasicClass_iff _ 0).mp h 10 (by decide)
    s1WitnessPoint (s1Frame r hr 0 _) (s1Frame r hr 0 _) (s1Frame r hr 2 _)
  exact hval.2.2.2.2.2.2.2 (hval.2.2.2.2.1 ▸ h0)

/-- `S₁` does not belong to the basic class `𝓕₁₁` (`IsBasicClass 10`). -/
theorem s1_not_isBasicClass_ten {r : ℝ} (hr : 0 < r) : ¬ (s1Structure r hr).IsBasicClass 10 := by
  intro h
  have hval := s1_component_vals hr s1WitnessPoint
  have h0 := (AlmostParacontactRiemannianStructure.isBasicClass_iff _ 10).mp h 0 (by decide)
    s1WitnessPoint (s1Frame r hr 2 _) (s1Frame r hr 1 _) (s1Frame r hr 1 _)
  exact hval.2.2.2.1 (hval.1 ▸ h0)

/-- `N(u, v, w) = -dη(u, v) η(w)` identically on `S₁`. -/
theorem s1_nijenhuisTensor_eq_neg_extDerivEta {r : ℝ} (hr : 0 < r) (x : s1Domain)
    (u v w : TangentSpace I3 x) :
    (s1Structure r hr).nijenhuisTensor x u v w =
      -(s1Structure r hr).extDerivEta x u v * (s1Structure r hr).η x w := by
  have hφz (z : TangentSpace I3 x) :
      (s1Structure r hr).φ x z = (s1Basis r hr x).repr z 1 • s1Frame r hr 2 x +
        (s1Basis r hr x).repr z 2 • s1Frame r hr 1 x := by
    conv_lhs => rw [← (s1Basis r hr x).sum_repr z, Fin.sum_univ_three]
    simp [map_add, map_smul, ← s1Frame_def]
  have hφ0 (z) : (s1Basis r hr x).repr ((s1Structure r hr).φ x z) 0 = 0 := by rw [hφz]; simp
  have hφ1 (z) : (s1Basis r hr x).repr ((s1Structure r hr).φ x z) 1 = (s1Basis r hr x).repr z 2 :=
    by rw [hφz]; simp
  have hφ2 (z) : (s1Basis r hr x).repr ((s1Structure r hr).φ x z) 2 = (s1Basis r hr x).repr z 1 :=
    by rw [hφz]; simp
  rw [AlmostParacontactRiemannianStructure.nijenhuisTensor_def,
    AlmostParacontactRiemannianStructure.extDerivEta_eq_tensorF]
  simp only [s1_tensorF_coord, hφ0, hφ1, hφ2]; ring

/-- Vector form `N(X, Y) = -dη(X, Y) • ξ` for differentiable vector fields `X, Y` on `S₁`. -/
theorem s1_nijenhuisVec_eq_neg_extDerivEta_smul_ξ {r : ℝ} (hr : 0 < r)
    {X Y : Π y : s1Domain, TangentSpace I3 y} {x : s1Domain}
    (hX : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : s1Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (X y)) x)
    (hY : MDifferentiableAt I3 (I3.prod 𝓘(ℝ, E3))
      (fun y : s1Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) y (Y y)) x) :
    (s1Structure r hr).nijenhuisVec X Y x =
      -(s1Structure r hr).extDerivEta x (X x) (Y x) • (s1Structure r hr).ξ x := by
  refine sub_eq_zero.mp (((s1Structure r hr).metric.nondegenerate x).1 _ fun w ↦ ?_)
  change (s1Structure r hr).metric x ((s1Structure r hr).nijenhuisVec X Y x -
    (-(s1Structure r hr).extDerivEta x (X x) (Y x) • (s1Structure r hr).ξ x)) w = 0
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    (s1Structure r hr).metric_nijenhuisVec_eq_nijenhuisTensor hX hY w,
    (s1Structure r hr).metric_ξ_apply, s1_nijenhuisTensor_eq_neg_extDerivEta hr x (X x) (Y x) w,
    sub_self]

/-- The characteristic vector field `ξ` is non-geodesic at every point of `S₁`: `∇_ξ ξ ≠ 0`. -/
theorem s1_cov_ξ_ξ_ne_zero {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).cov (s1Structure r hr).ξ x ((s1Structure r hr).ξ x) ≠ 0 := by
  have hξfun : (s1Structure r hr).ξ = s1Frame r hr 0 := funext (s1Structure_ξ hr)
  rw [hξfun, s1_cov_frame hr x 0 0]
  intro h0
  have hm := congrArg (fun v ↦ (s1Structure r hr).metric x v (s1Frame r hr 1 x)) h0
  simp only [map_smul, map_zero, smul_apply, zero_apply, s1Structure_metric_frame, ↓reduceIte,
    smul_eq_mul, mul_one, neg_eq_zero] at hm
  exact (s1_component_vals hr x).2.2.2.2.2.2.2 hm

/-- The Reeb vector field `ξ` on `S₁` is not geodesic. -/
theorem s1_not_isGeodesicReeb {r : ℝ} (hr : 0 < r) : ¬ (s1Structure r hr).IsGeodesicReeb :=
  fun h ↦ s1_cov_ξ_ξ_ne_zero hr s1WitnessPoint
    ((AlmostParacontactRiemannianStructure.isGeodesicReeb_iff _).mp h s1WitnessPoint)

/-! ### 5. Curvature Tensor, Kulkarni–Nomizu Form, Ricci, Scalar, and Sectional Curvature -/

private def s1Gamma (r : ℝ) (j k m : Fin 3) : s1Domain → ℝ :=
  match j.1, k.1, m.1 with
  | 0, 0, 1 => fun x ↦ -(r⁻¹ * Real.cot (x.1 1))
  | 0, 1, 0 => fun x ↦ r⁻¹ * Real.cot (x.1 1)
  | 2, 1, 2 => fun x ↦ -(r⁻¹ * Real.tan (x.1 1))
  | 2, 2, 1 => fun x ↦ r⁻¹ * Real.tan (x.1 1)
  | _, _, _ => fun _ ↦ 0

private theorem contMDiff_s1Trig (r : ℝ) :
    ContMDiff I3 𝓘(ℝ) ∞ (fun x : s1Domain ↦ r⁻¹ * Real.cot (x.1 1)) ∧
    ContMDiff I3 𝓘(ℝ) ∞ (fun x : s1Domain ↦ r⁻¹ * Real.tan (x.1 1)) := by
  have hproj : ContDiff ℝ ∞ (fun u : E3 ↦ u 1) := (projE3 1).contDiff
  refine ⟨?_, ?_⟩
  · have heq : (fun y : s1Domain ↦ r⁻¹ * Real.cot (y.1 1)) =
        fun y : s1Domain ↦ r⁻¹ * (Real.cos (y.1 1) / Real.sin (y.1 1)) :=
      funext fun y ↦ by rw [Real.cot_eq_cos_div_sin]
    rw [heq]; exact fun x ↦ (contDiffAt_const.mul ((Real.contDiff_cos.comp hproj).contDiffAt.div
      (Real.contDiff_sin.comp hproj).contDiffAt x.2.1)).contMDiffAt.comp x (contMDiff_subtype_val x)
  · have heq : (fun y : s1Domain ↦ r⁻¹ * Real.tan (y.1 1)) =
        fun y : s1Domain ↦ r⁻¹ * (Real.sin (y.1 1) / Real.cos (y.1 1)) :=
      funext fun y ↦ by rw [Real.tan_eq_sin_div_cos]
    rw [heq]; exact fun x ↦ (contDiffAt_const.mul ((Real.contDiff_sin.comp hproj).contDiffAt.div
      (Real.contDiff_cos.comp hproj).contDiffAt x.2.2)).contMDiffAt.comp x (contMDiff_subtype_val x)

private theorem contMDiff_s1Gamma (r : ℝ) (j k m : Fin 3) :
    ContMDiff I3 𝓘(ℝ) ∞ (s1Gamma r j k m) := by
  have ht := contMDiff_s1Trig r
  fin_cases j <;> fin_cases k <;> fin_cases m <;>
    first | exact contMDiff_const | exact ht.1 | exact ht.1.neg | exact ht.2 | exact ht.2.neg

private theorem mvfderiv_comp_proj1 {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {φ' : ℝ}
    (x : s1Domain) (hφ : HasDerivAt φ φ' (x.1 1)) (i : Fin 3) :
    mvfderiv I3 (fun y : s1Domain ↦ φ (y.1 1)) x (s1Frame r hr i x) =
      if i = 1 then (1 / r) * φ' else 0 := by
  have hd := hasFDerivAt_comp_proj 1 x.1 hφ
  rw [mvfderiv_open_eq_fderiv hd.differentiableAt, hd.fderiv]
  fin_cases i
  · rw [s1Frame_eq_frameVec, frameVec_def]; simp [stdBasis3_apply]
  · change (_ : E3 →L[ℝ] ℝ) (s1Frame r hr 1 x) = _; rw [s1Frame_one]; simp [stdBasis3_apply]
  · rw [s1Frame_eq_frameVec, frameVec_def]; simp [stdBasis3_apply]

private theorem mvfderiv_s1Cot {r : ℝ} (hr : 0 < r) (x : s1Domain) (i : Fin 3) :
    mvfderiv I3 (fun y : s1Domain ↦ r⁻¹ * Real.cot (y.1 1)) x (s1Frame r hr i x) =
      if i = 1 then -((r ^ 2)⁻¹ + (r⁻¹ * Real.cot (x.1 1)) * (r⁻¹ * Real.cot (x.1 1))) else 0 := by
  have hd1 : HasDerivAt (fun t ↦ r⁻¹ * Real.cot t) (r⁻¹ * ((-Real.sin (x.1 1) * Real.sin (x.1 1) -
      Real.cos (x.1 1) * Real.cos (x.1 1)) / Real.sin (x.1 1) ^ 2)) (x.1 1) := by
    simpa [Real.cot_eq_cos_div_sin] using
      ((Real.hasDerivAt_cos (x.1 1)).div (Real.hasDerivAt_sin (x.1 1)) x.2.1).const_mul r⁻¹
  rw [mvfderiv_comp_proj1 hr x hd1 i]; split_ifs
  · have h1 := Real.sin_sq_add_cos_sq (x.1 1)
    rw [Real.cot_eq_cos_div_sin]; field_simp [hr.ne', x.2.1]; nlinarith
  · rfl

private theorem mvfderiv_s1Tan {r : ℝ} (hr : 0 < r) (x : s1Domain) (i : Fin 3) :
    mvfderiv I3 (fun y : s1Domain ↦ r⁻¹ * Real.tan (y.1 1)) x (s1Frame r hr i x) =
      if i = 1 then (r ^ 2)⁻¹ + (r⁻¹ * Real.tan (x.1 1)) * (r⁻¹ * Real.tan (x.1 1)) else 0 := by
  have hd1 : HasDerivAt (fun t ↦ r⁻¹ * Real.tan t) (r⁻¹ * ((Real.cos (x.1 1) * Real.cos (x.1 1) -
      Real.sin (x.1 1) * (-Real.sin (x.1 1))) / Real.cos (x.1 1) ^ 2)) (x.1 1) := by
    simpa [Real.tan_eq_sin_div_cos] using
      ((Real.hasDerivAt_sin (x.1 1)).div (Real.hasDerivAt_cos (x.1 1)) x.2.2).const_mul r⁻¹
  rw [mvfderiv_comp_proj1 hr x hd1 i]; split_ifs
  · have h1 := Real.sin_sq_add_cos_sq (x.1 1)
    rw [Real.tan_eq_sin_div_cos]; field_simp [hr.ne', x.2.2]; nlinarith
  · rfl

private theorem mvfderiv_s1Gamma {r : ℝ} (hr : 0 < r) (x : s1Domain) (a j k m : Fin 3) :
    mvfderiv I3 (s1Gamma r j k m) x (s1Frame r hr a x) =
      match j.1, k.1, m.1, a.1 with
      | 0, 0, 1, 1 => (r ^ 2)⁻¹ + (r⁻¹ * Real.cot (x.1 1)) * (r⁻¹ * Real.cot (x.1 1))
      | 0, 1, 0, 1 => -((r ^ 2)⁻¹ + (r⁻¹ * Real.cot (x.1 1)) * (r⁻¹ * Real.cot (x.1 1)))
      | 2, 1, 2, 1 => -((r ^ 2)⁻¹ + (r⁻¹ * Real.tan (x.1 1)) * (r⁻¹ * Real.tan (x.1 1)))
      | 2, 2, 1, 1 => (r ^ 2)⁻¹ + (r⁻¹ * Real.tan (x.1 1)) * (r⁻¹ * Real.tan (x.1 1))
      | _, _, _, _ => 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases m <;> fin_cases a <;>
    simp [s1Gamma, mvfderiv_const, mvfderiv_fun_neg, mvfderiv_s1Cot hr x, mvfderiv_s1Tan hr x]

private theorem s1_curvatureTensor_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j k : Fin 3) :
    (s1Structure r hr).cov.curvatureTensor x
        (s1Frame r hr i x) (s1Frame r hr j x) (s1Frame r hr k x) =
      (1 / r ^ 2) •
        ((s1Structure r hr).metric x (s1Frame r hr j x) (s1Frame r hr k x) • s1Frame r hr i x -
          (s1Structure r hr).metric x (s1Frame r hr i x) (s1Frame r hr k x) •
            s1Frame r hr j x) := by
  have hcov (a b : Fin 3) (y : s1Domain) :
      (s1Structure r hr).cov (s1Frame r hr b) y (s1Frame r hr a y) =
        ∑ m : Fin 3, s1Gamma r a b m y • s1Frame r hr m y := by
    rw [Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> simp [s1_cov_frame, s1Gamma]
  have htc : (r⁻¹ * Real.tan (x.1 1)) * (r⁻¹ * Real.cot (x.1 1)) = (r ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]; field_simp [hr.ne', x.2.1, x.2.2]
  have hct : (r⁻¹ * Real.cot (x.1 1)) * (r⁻¹ * Real.tan (x.1 1)) = (r ^ 2)⁻¹ :=
    (mul_comm _ _).trans htc
  rw [curvatureTensor_frame_eq (s1Structure r hr) (s1Frame r hr) (contMDiff_s1Frame hr)
    (s1Gamma r) (contMDiff_s1Gamma r) hcov x i j k]
  simp only [Fin.sum_univ_three, mvfderiv_s1Gamma hr x]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [s1Gamma, s1_lieBracket_frame, s1_cov_frame, s1Structure_metric_frame,
      smul_smul, htc, hct] <;> module

/-- Constant positive curvature tensor `R(u, v)w = (1 / r²) (g(v, w) u - g(u, w) v)` on `S₁`. -/
theorem s1_curvatureTensor_eq {r : ℝ} (hr : 0 < r) (x : s1Domain) (u v w : TangentSpace I3 x) :
    (s1Structure r hr).cov.curvatureTensor x u v w =
      (1 / r ^ 2) • ((s1Structure r hr).metric x v w • u - (s1Structure r hr).metric x u w • v) :=
  curvatureTensor_eq_const_of_basis3 (s1Structure r hr) x (s1Basis r hr x) (1 / r ^ 2)
    (s1_curvatureTensor_frame hr x) u v w

/-- Lowered Kulkarni–Nomizu curvature formula on `S₁` (with the opposite sign convention to the
paper's `g ⊙ g` because `TauCeti`'s `kulkarniNomizu` is its exact negative). -/
theorem s1_curvatureTensor_kulkarniNomizu {r : ℝ} (hr : 0 < r) (x : s1Domain)
    (u v w z : TangentSpace I3 x) :
    (s1Structure r hr).metric x ((s1Structure r hr).cov.curvatureTensor x u v w) z =
      (1 / (2 * r ^ 2)) *
        LinearMap.BilinForm.kulkarniNomizu ((s1Structure r hr).metric x).toBilinForm
          ((s1Structure r hr).metric x).toBilinForm u v w z := by
  rw [((s1Structure r hr).curvatureTensor_eq_const_iff_kulkarniNomizu x (1 / r ^ 2)).mp
    (s1_curvatureTensor_eq hr x) u v w z]; ring

/-- Basic lowered curvature components `R₀₁₀₁ = R₀₂₀₂ = R₁₂₁₂ = -1 / r²`. -/
theorem s1_curvature_components {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).metric x ((s1Structure r hr).cov.curvatureTensor x
        (s1Frame r hr 0 x) (s1Frame r hr 1 x) (s1Frame r hr 0 x)) (s1Frame r hr 1 x) =
      -(1 / r ^ 2) ∧
    (s1Structure r hr).metric x ((s1Structure r hr).cov.curvatureTensor x
        (s1Frame r hr 0 x) (s1Frame r hr 2 x) (s1Frame r hr 0 x)) (s1Frame r hr 2 x) =
      -(1 / r ^ 2) ∧
    (s1Structure r hr).metric x ((s1Structure r hr).cov.curvatureTensor x
        (s1Frame r hr 1 x) (s1Frame r hr 2 x) (s1Frame r hr 1 x)) (s1Frame r hr 2 x) =
      -(1 / r ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [s1_curvatureTensor_eq, s1Structure_metric_frame]

/-- Ricci tensor `Ric(u, v) = (2 / r²) g(u, v)` on `S₁`. -/
theorem s1_ricciTensor_eq {r : ℝ} (hr : 0 < r) (x : s1Domain) (u v : TangentSpace I3 x) :
    (s1Structure r hr).cov.ricciTensor x u v = (2 / r ^ 2) * (s1Structure r hr).metric x u v := by
  rw [(s1Structure r hr).ricciTensor_eq_of_const_curv x (s1_curvatureTensor_eq hr x) u v,
    finrank_E3_real]; ring

/-- Frame components `ρ_{ij}` of the Ricci tensor on `S₁`: `ρ_{ii} = 2 / r²`, others `0`. -/
theorem s1_ricciTensor_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    (s1Structure r hr).cov.ricciTensor x (s1Frame r hr i x) (s1Frame r hr j x) =
      if i = j then 2 / r ^ 2 else 0 := by
  rw [s1_ricciTensor_eq hr x, s1Structure_metric_frame]; split_ifs <;> ring

/-- `*`-Ricci tensor `Ric*(u, v) = -(1 / r²) g(φ u, v)` on `S₁`. -/
theorem s1_starRicciTensor_eq {r : ℝ} (hr : 0 < r) (x : s1Domain) (u v : TangentSpace I3 x) :
    (s1Structure r hr).starRicciTensor x u v =
      -(1 / r ^ 2) * (s1Structure r hr).metric x ((s1Structure r hr).φ x u) v :=
  (s1Structure r hr).starRicciTensor_eq_of_const_curv x (s1_curvatureTensor_eq hr x) u v

/-- Frame components `ρ*_{ij}` of the `*`-Ricci tensor on `S₁`: `ρ*₁₂ = ρ*₂₁ = -1 / r²`,
others `0`. -/
theorem s1_starRicciTensor_frame {r : ℝ} (hr : 0 < r) (x : s1Domain) (i j : Fin 3) :
    (s1Structure r hr).starRicciTensor x (s1Frame r hr i x) (s1Frame r hr j x) =
      match i, j with | 1, 2 | 2, 1 => -(1 / r ^ 2) | _, _ => 0 := by
  rw [s1_starRicciTensor_eq hr x]; fin_cases i <;> fin_cases j <;> simp [s1Structure_metric_frame]

/-- Scalar curvature `τ = 6 / r²` on `S₁`. -/
theorem s1_scalarCurvature_eq {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).metric.scalarCurvature (s1Structure r hr).cov x = 6 / r ^ 2 := by
  rw [(s1Structure r hr).scalarCurvature_eq_of_const_curv x (s1_curvatureTensor_eq hr x),
    finrank_E3_real]; ring

/-- Scalar curvature of `S₁` is strictly positive at every point. -/
theorem s1_scalarCurvature_pos {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    0 < (s1Structure r hr).metric.scalarCurvature (s1Structure r hr).cov x := by
  rw [s1_scalarCurvature_eq hr x]; positivity

/-- The `*`-scalar curvature of `S₁` vanishes identically (`τ* = 0`). -/
theorem s1_starScalarCurvature_eq {r : ℝ} (hr : 0 < r) (x : s1Domain) :
    (s1Structure r hr).starScalarCurvature x = 0 :=
  (s1Structure r hr).starScalarCurvature_eq_zero_of_const_curv x (s1_curvatureTensor_eq hr x)

/-- The Euclidean hypersphere `S₁` is `*`-scalar-flat. -/
theorem s1_isStarScalarFlat {r : ℝ} (hr : 0 < r) : (s1Structure r hr).IsStarScalarFlat :=
  (s1Structure r hr).isStarScalarFlat_of_const_curv (s1_curvatureTensor_eq hr)

/-- Every non-degenerate tangent 2-plane of `S₁` has constant positive sectional curvature
`k = 1 / r²`. -/
theorem s1_sectionalCurvature_eq {r : ℝ} (hr : 0 < r) (x : s1Domain)
    {u v : TangentSpace I3 x} (hnd : (s1Structure r hr).metric.IsNonDegeneratePlane x u v) :
    (s1Structure r hr).metric.sectionalCurvature (s1Structure r hr).cov x u v = 1 / r ^ 2 :=
  (s1Structure r hr).sectionalCurvature_eq_of_const_curv x (s1_curvatureTensor_eq hr x) hnd

/-- Any pair of distinct orthonormal frame vectors spans a non-degenerate 2-plane on `S₁`. -/
theorem s1_isNonDegeneratePlane_frame {r : ℝ} (hr : 0 < r) (x : s1Domain)
    {i j : Fin 3} (hij : i ≠ j) :
    (s1Structure r hr).metric.IsNonDegeneratePlane x (s1Frame r hr i x) (s1Frame r hr j x) := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def, s1Structure_metric_frame,
    s1Structure_metric_frame, s1Structure_metric_frame]
  simp [hij]

/-- Basic sectional curvatures `k₀₁ = k₀₂ = k₁₂ = 1 / r²` on `S₁`. -/
theorem s1_sectionalCurvature_frame {r : ℝ} (hr : 0 < r) (x : s1Domain)
    {i j : Fin 3} (hij : i ≠ j) :
    (s1Structure r hr).metric.sectionalCurvature (s1Structure r hr).cov x
        (s1Frame r hr i x) (s1Frame r hr j x) = 1 / r ^ 2 :=
  s1_sectionalCurvature_eq hr x (s1_isNonDegeneratePlane_frame hr x hij)

/-! ### 6. Proposition, Main Theorem, and Non-Vacuity Witness -/

/-- Proposition (Section 3): `(S₁, φ, ξ, η, g)` is a 3-dimensional almost paracontact almost
paracomplex Riemannian manifold equipped with the pullback Euclidean metric and orthonormal
`φ`-frame `{e₀, e₁, e₂}`. -/
theorem s1_proposition {r : ℝ} (hr : 0 < r) :
    Module.finrank ℝ E3 = 3 ∧
    2 * (s1Structure r hr).halfDim + 1 = 3 ∧
    (∀ x : s1Domain, ((s1Structure r hr).toParacontact x).IsPhiBasis3
      ((s1Structure r hr).metric x).toBilinForm (s1Basis r hr x)) ∧
    (∀ (x : s1Domain) (v w : TangentSpace I3 x), (s1Structure r hr).metric x v w =
      inner ℝ (fderiv ℝ (s1Param r) x.1 v) (fderiv ℝ (s1Param r) x.1 w)) :=
  ⟨finrank_euclideanSpace_fin, by rw [s1Structure_halfDim hr],
    s1Structure_isPhiBasis3 hr, s1Structure_metric_eq_pullback hr⟩

/-- Main characterization theorem for the Euclidean hypersphere `(S₁, φ, ξ, η, g)` of radius
`r > 0`:
1. it belongs strictly to the Manev–Staikova class `𝓕₁ ⊕ 𝓕₁₁` (neither `𝓕₁` nor `𝓕₁₁`),
2. it has strictly positive scalar curvature (`τ = 6 / r² > 0`),
3. it is `*`-scalar-flat (`τ* = 0`), and
4. it is a space form of constant positive sectional curvature `κ = 1 / r² > 0`. -/
theorem s1_main_theorem {r : ℝ} (hr : 0 < r) :
    ((s1Structure r hr).IsInClassSet {0, 10} ∧
      ¬ (s1Structure r hr).IsBasicClass 0 ∧
      ¬ (s1Structure r hr).IsBasicClass 10) ∧
    (∀ x : s1Domain,
      0 < (s1Structure r hr).metric.scalarCurvature (s1Structure r hr).cov x) ∧
    (s1Structure r hr).IsStarScalarFlat ∧
    (∃ κ : ℝ, 0 < κ ∧ ∀ (x : s1Domain) (u v : TangentSpace I3 x),
      (s1Structure r hr).metric.IsNonDegeneratePlane x u v →
        (s1Structure r hr).metric.sectionalCurvature (s1Structure r hr).cov x u v = κ) :=
  ⟨⟨s1_isInClassSet hr, s1_not_isBasicClass_zero hr, s1_not_isBasicClass_ten hr⟩,
    s1_scalarCurvature_pos hr, s1_isStarScalarFlat hr,
    ⟨1 / r ^ 2, by positivity, fun x _ _ hnd ↦ s1_sectionalCurvature_eq hr x hnd⟩⟩

/-- Joint intended-domain non-vacuity witness at `r = 1` and `u = (0, π/4, 0)`. -/
theorem s1_witness :
    s1Param 1 s1WitnessPoint.1 ∈ Metric.sphere (0 : E4) 1 ∧
    (s1Structure 1 zero_lt_one).component 0 s1WitnessPoint
      (s1Frame 1 zero_lt_one 2 s1WitnessPoint) (s1Frame 1 zero_lt_one 1 s1WitnessPoint)
      (s1Frame 1 zero_lt_one 1 s1WitnessPoint) = 2 ∧
    (s1Structure 1 zero_lt_one).component 10 s1WitnessPoint
      (s1Frame 1 zero_lt_one 0 s1WitnessPoint) (s1Frame 1 zero_lt_one 0 s1WitnessPoint)
      (s1Frame 1 zero_lt_one 2 s1WitnessPoint) = 1 ∧
    (s1Structure 1 zero_lt_one).metric.scalarCurvature (s1Structure 1 zero_lt_one).cov
      s1WitnessPoint = 6 ∧
    (s1Structure 1 zero_lt_one).starScalarCurvature s1WitnessPoint = 0 ∧
    (s1Structure 1 zero_lt_one).metric.sectionalCurvature (s1Structure 1 zero_lt_one).cov
      s1WitnessPoint (s1Frame 1 zero_lt_one 0 s1WitnessPoint)
      (s1Frame 1 zero_lt_one 1 s1WitnessPoint) = 1 := by
  have hu1 : s1WitnessPoint.1 1 = Real.pi / 4 := by simp [s1WitnessPoint, stdBasis3_apply]
  have hval := s1_component_vals zero_lt_one s1WitnessPoint
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  refine ⟨s1Param_mem_sphere zero_lt_one s1WitnessPoint.1, ?_, ?_, ?_,
    s1_starScalarCurvature_eq zero_lt_one s1WitnessPoint, ?_⟩
  · rw [hval.1, hu1, Real.tan_pi_div_four]; norm_num
  · rw [hval.2.2.2.2.1, hu1, hcot]; norm_num
  · rw [s1_scalarCurvature_eq zero_lt_one s1WitnessPoint]; norm_num
  · rw [s1_sectionalCurvature_frame zero_lt_one s1WitnessPoint (by decide)]; norm_num

end Papers.arxiv_2012_00523
