module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.SphereDirac

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Smooth Algebra and Rotational Vector Fields on the Round Two-Sphere

This module formalizes the smooth algebra `C^∞(S², ℂ)` and rotational vector fields `X_{jk}` on
the round two-sphere `S² ⊂ ℝ³` needed for Section 3.3 (`L584-625`) of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- Smooth algebra `C^∞(S², ℂ)` (`IsSmoothSphere`, `sphereSmoothSubmodule`, `sphereSmoothSubspace`)
  and uniform density via spherical harmonic polynomials (`dense_sphereSmoothSubmodule`,
  `dense_sphereSmoothSubspace`).
- Rotational vector fields `X_{jk} = x_j ∂_k - x_k ∂_j` (`sphereRotVec`, `rotFlowLin`,
  `sphereRotFlow`, `sphereRotDeriv`), their `su(2)` Lie bracket (`sphereRotDeriv_comm`),
  integration by parts (`integral_sphereRotDeriv`, `integral_sphereRotDeriv_mul`), linear
  tangency relation (`sphereRotDeriv_linear_relation`), and algebraic Casimir action on
  homogeneous harmonic polynomials (`mvPolyRotDeriv`, `mvPolyRotDeriv_mem_harmonicSubmodule`,
  `mvPolyRotDeriv_casimir_of_mem_harmonicSubmodule`).

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.3 (`arXiv:2005.08544`):
  - `L598`: `IsSmoothSphere`, `sphereSmoothSubmodule`, `sphereSmoothSubspace`.
  - `L602`, `L620`: `sphereRotVec`, `sphereRotDeriv`, `sphereRotDeriv_comm`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

/-- Shorthand for `ℝ³` as `EuclideanSpace ℝ (Fin 3)`. -/
abbrev SphereAmbient : Type := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Smooth Functions `C^∞(S², ℂ)` and Uniform Density -/

section SmoothFunctions

/-- Homogeneous degree-`0` radial extension of `f : C(S², ℂ)` to `ℝ³` (set to `0` at `0`). -/
def sphereRadialExt (f : C(SphereSpace, ℂ)) (x : SphereAmbient) : ℂ :=
  if hx : x = 0 then 0
  else f ⟨NormedSpace.normalize x,
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 hx)⟩

@[simp]
theorem sphereRadialExt_coe (f : C(SphereSpace, ℂ)) (x : SphereSpace) :
    sphereRadialExt f (x : SphereAmbient) = f x := by
  have hx0 : (x : SphereAmbient) ≠ 0 := ne_zero_of_mem_unit_sphere x
  simp only [sphereRadialExt, hx0, ↓reduceDIte]
  congr 1
  apply Subtype.ext
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)

theorem sphereRadialExt_smul_pos (f : C(SphereSpace, ℂ)) {r : ℝ} (hr : 0 < r)
    (x : SphereAmbient) :
    sphereRadialExt f (r • x) = sphereRadialExt f x := by
  unfold sphereRadialExt
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (smul_eq_zero.mp h1 |>.resolve_left hr.ne') h2
  · exact absurd (by rw [h2, smul_zero]) h1
  · congr 1
    apply Subtype.ext
    exact NormedSpace.normalize_smul_of_pos hr x

/-- Predicate expressing that `f : C(S², ℂ)` is `C^∞`-smooth with respect to the canonical
smooth manifold structure `𝓡 2` on `SphereSpace`. -/
def IsSmoothSphere (f : C(SphereSpace, ℂ)) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) f

theorem isSmoothSphere_iff (f : C(SphereSpace, ℂ)) :
    IsSmoothSphere f ↔ ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) f := by rfl

theorem isSmoothSphere_iff_contDiffOn_radialExt (f : C(SphereSpace, ℂ)) :
    IsSmoothSphere f ↔
      ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) := by
  let U : TopologicalSpace.Opens SphereAmbient := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hcomp_eq : (fun x : U ↦ sphereRadialExt f (x : SphereAmbient)) =
      f ∘ fun x : U ↦ (⟨NormedSpace.normalize (x : SphereAmbient),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩ : SphereSpace) :=
    funext fun x ↦ by simp [sphereRadialExt, show (x : SphereAmbient) ≠ 0 from x.2]
  constructor
  · intro hf
    have hcmd : ContMDiff 𝓘(ℝ, SphereAmbient) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω)
        (fun x : U ↦ sphereRadialExt f (x : SphereAmbient)) := by
      rw [hcomp_eq]
      exact hf.comp (TauCeti.contMDiff_normalize_sphere (E := SphereAmbient) (n := 2))
    intro x hx
    exact (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_subtype_iff.mp (hcmd ⟨x, hx⟩))).contDiffWithinAt
  · intro hcd
    have hcmdOn : ContMDiffOn 𝓘(ℝ, SphereAmbient) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω)
        (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
      contMDiffOn_iff_contDiffOn.mpr hcd
    have hf_eq : (f : SphereSpace → ℂ) =
        sphereRadialExt f ∘ ((↑) : SphereSpace → SphereAmbient) :=
      funext fun x ↦ (sphereRadialExt_coe f x).symm
    change ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) (f : SphereSpace → ℂ)
    rw [hf_eq]
    exact hcmdOn.comp_contMDiff (contMDiff_coe_sphere (E := SphereAmbient) (n := 2))
      fun x ↦ ne_zero_of_mem_unit_sphere x

theorem isSmoothSphere_of_contDiff_ambient {f : C(SphereSpace, ℂ)} {F : SphereAmbient → ℂ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hEq : ∀ x : SphereSpace, f x = F x) : IsSmoothSphere f := by
  have hfun : (f : SphereSpace → ℂ) = F ∘ ((↑) : SphereSpace → SphereAmbient) := funext hEq
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) (f : SphereSpace → ℂ)
  rw [hfun]
  exact hF.contMDiff.comp (contMDiff_coe_sphere (E := SphereAmbient) (n := 2))

/-- The submodule `C^∞(S², ℂ)` inside `C(SphereSpace, ℂ)`. -/
def sphereSmoothSubmodule : Submodule ℂ C(SphereSpace, ℂ) where
  carrier := {f | IsSmoothSphere f}
  zero_mem' := isSmoothSphere_of_contDiff_ambient contDiff_const fun _ ↦ rfl
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_contDiffOn_radialExt] at hf hg ⊢
    refine (hf.add hg).congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := hx
    simp [sphereRadialExt, hx0]
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_contDiffOn_radialExt] at hf ⊢
    refine (contDiffOn_const (c := c).smul hf).congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := hx
    simp [sphereRadialExt, hx0]

@[simp]
theorem mem_sphereSmoothSubmodule_iff (f : C(SphereSpace, ℂ)) :
    f ∈ sphereSmoothSubmodule ↔ IsSmoothSphere f := by rfl

/-- The smooth dense subspace `ℰ = C^∞(S²)` inside `sphereOpSys`. -/
def sphereSmoothSubspace : Submodule ℂ sphereOpSys :=
  sphereSmoothSubmodule.map sphereOpOfContinuous

theorem mem_sphereSmoothSubspace_iff (x : sphereOpSys) :
    x ∈ sphereSmoothSubspace ↔ continuousOfSphereOp x ∈ sphereSmoothSubmodule :=
  ⟨fun ⟨_, hf, h⟩ ↦ by subst h; simpa using hf,
   fun hx ↦ ⟨continuousOfSphereOp x, hx, sphereOpOfContinuous_continuousOfSphereOp x⟩⟩

@[simp]
theorem sphereOpOfContinuous_mem_sphereSmoothSubspace_iff (f : C(SphereSpace, ℂ)) :
    sphereOpOfContinuous f ∈ sphereSmoothSubspace ↔ f ∈ sphereSmoothSubmodule := by
  rw [mem_sphereSmoothSubspace_iff, continuousOfSphereOp_sphereOpOfContinuous]

theorem one_mem_sphereSmoothSubmodule : (1 : C(SphereSpace, ℂ)) ∈ sphereSmoothSubmodule :=
  isSmoothSphere_of_contDiff_ambient contDiff_const fun _ ↦ rfl

theorem one_mem_sphereSmoothSubspace : (1 : sphereOpSys) ∈ sphereSmoothSubspace := by
  rw [← sphereOpOfContinuous_one, sphereOpOfContinuous_mem_sphereSmoothSubspace_iff]
  exact one_mem_sphereSmoothSubmodule

theorem mul_mem_sphereSmoothSubmodule {f g : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (hg : g ∈ sphereSmoothSubmodule) :
    f * g ∈ sphereSmoothSubmodule := by
  rw [mem_sphereSmoothSubmodule_iff, isSmoothSphere_iff_contDiffOn_radialExt] at hf hg ⊢
  refine (hf.mul hg).congr fun x hx ↦ ?_
  have hx0 : x ≠ 0 := hx
  simp [sphereRadialExt, hx0]

theorem star_mem_sphereSmoothSubmodule {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) : star f ∈ sphereSmoothSubmodule := by
  rw [mem_sphereSmoothSubmodule_iff, isSmoothSphere_iff_contDiffOn_radialExt] at hf ⊢
  refine (Complex.conjCLE.contDiff.comp_contDiffOn hf).congr fun x hx ↦ ?_
  have hx0 : x ≠ 0 := hx
  simp [sphereRadialExt, hx0]

/-- Coordinate function `x ↦ (x a : ℂ)` on `SphereSpace`. -/
def sphereCoord (a : Fin 3) : C(SphereSpace, ℂ) :=
  ⟨fun x ↦ ((x : SphereAmbient) a : ℂ),
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp continuous_subtype_val)⟩

@[simp]
theorem sphereCoord_apply (a : Fin 3) (x : SphereSpace) :
    sphereCoord a x = ((x : SphereAmbient) a : ℂ) := by rfl

theorem sphereCoord_mem_sphereSmoothSubmodule (a : Fin 3) :
    sphereCoord a ∈ sphereSmoothSubmodule :=
  isSmoothSphere_of_contDiff_ambient
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj a).contDiff) fun _ ↦ rfl

/-- Complexification of a real-valued continuous function on `SphereSpace`. -/
def complexifySphereC : C(SphereSpace, ℝ) →ₗ[ℝ] C(SphereSpace, ℂ) where
  toFun f := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp]
theorem complexifySphereC_apply (f : C(SphereSpace, ℝ)) (x : SphereSpace) :
    complexifySphereC f x = (f x : ℂ) := by rfl

theorem complexifySphereC_sphereEval_mem_sphereSmoothSubmodule (p : MvPolynomial (Fin 3) ℝ) :
    complexifySphereC (MvPolynomial.sphereEval p) ∈ sphereSmoothSubmodule := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : complexifySphereC (MvPolynomial.sphereEval (MvPolynomial.C a)) =
        (a : ℂ) • (1 : C(SphereSpace, ℂ)) := by
      ext x; simp
    rw [h]
    exact sphereSmoothSubmodule.smul_mem _ one_mem_sphereSmoothSubmodule
  | add p q hp hq =>
    have h : complexifySphereC (MvPolynomial.sphereEval (p + q)) =
        complexifySphereC (MvPolynomial.sphereEval p) +
          complexifySphereC (MvPolynomial.sphereEval q) := by
      ext x; simp [map_add]
    rw [h]
    exact sphereSmoothSubmodule.add_mem hp hq
  | mul_X p a hp =>
    have h : complexifySphereC (MvPolynomial.sphereEval (p * MvPolynomial.X a)) =
        complexifySphereC (MvPolynomial.sphereEval p) * sphereCoord a := by
      ext x; simp [MvPolynomial.sphereEval_apply]
    rw [h]
    exact mul_mem_sphereSmoothSubmodule hp (sphereCoord_mem_sphereSmoothSubmodule a)

theorem dense_sphereSmoothSubmodule :
    Dense (sphereSmoothSubmodule : Set C(SphereSpace, ℂ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let fRe : C(SphereSpace, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(SphereSpace, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hdenseR : Dense ((MvPolynomial.sphereEval (σ := Fin 3)).range : Set C(SphereSpace, ℝ)) := by
    rw [dense_iff_closure_eq]
    exact congrArg (fun S : Subalgebra ℝ C(SphereSpace, ℝ) ↦ (S : Set C(SphereSpace, ℝ)))
      MvPolynomial.sphereEval_range_topologicalClosure
  obtain ⟨gRe, hgRe_dist, ⟨pRe, rfl⟩⟩ := Metric.dense_iff.mp hdenseR fRe (ε / 2) (half_pos hε)
  obtain ⟨gIm, hgIm_dist, ⟨pIm, rfl⟩⟩ := Metric.dense_iff.mp hdenseR fIm (ε / 2) (half_pos hε)
  let g : C(SphereSpace, ℂ) :=
    complexifySphereC (MvPolynomial.sphereEval pRe) +
      Complex.I • complexifySphereC (MvPolynomial.sphereEval pIm)
  refine ⟨g, ?_, sphereSmoothSubmodule.add_mem
    (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule pRe)
    (sphereSmoothSubmodule.smul_mem Complex.I
      (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule pIm))⟩
  rw [Metric.mem_ball, dist_eq_norm] at hgRe_dist hgIm_dist ⊢
  have hRe_lt : ‖MvPolynomial.sphereEval pRe - fRe‖ < ε / 2 := hgRe_dist
  have hIm_lt : ‖MvPolynomial.sphereEval pIm - fIm‖ < ε / 2 := hgIm_dist
  have hle : ‖g - f‖ ≤ ‖MvPolynomial.sphereEval pRe - fRe‖ +
      ‖MvPolynomial.sphereEval pIm - fIm‖ := by
    rw [ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    have hsplit : g x - f x =
        (((MvPolynomial.sphereEval pRe x - fRe x : ℝ) : ℂ)) +
          Complex.I * (((MvPolynomial.sphereEval pIm x - fIm x : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [g, fRe, fIm]
    rw [ContinuousMap.sub_apply, hsplit]
    calc ‖(((MvPolynomial.sphereEval pRe x - fRe x : ℝ) : ℂ)) +
            Complex.I * (((MvPolynomial.sphereEval pIm x - fIm x : ℝ) : ℂ))‖
        ≤ ‖(((MvPolynomial.sphereEval pRe x - fRe x : ℝ) : ℂ))‖ +
            ‖Complex.I * (((MvPolynomial.sphereEval pIm x - fIm x : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖MvPolynomial.sphereEval pRe x - fRe x‖ + ‖MvPolynomial.sphereEval pIm x - fIm x‖ := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      _ ≤ ‖MvPolynomial.sphereEval pRe - fRe‖ + ‖MvPolynomial.sphereEval pIm - fIm‖ :=
          add_le_add ((MvPolynomial.sphereEval pRe - fRe).norm_coe_le_norm x)
            ((MvPolynomial.sphereEval pIm - fIm).norm_coe_le_norm x)
  linarith

theorem dense_sphereSmoothSubspace : Dense (sphereSmoothSubspace : Set sphereOpSys) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨g, hdist, hg⟩ := Metric.dense_iff.mp dense_sphereSmoothSubmodule
    (continuousOfSphereOp y) ε hε
  refine ⟨sphereOpOfContinuous g, ?_, (sphereOpOfContinuous_mem_sphereSmoothSubspace_iff g).mpr hg⟩
  rw [Metric.mem_ball, dist_eq_norm, ← sphereOpOfContinuous_continuousOfSphereOp y, ← map_sub,
    norm_sphereOpOfContinuous]
  simpa [Metric.mem_ball, dist_eq_norm] using hdist

end SmoothFunctions

/-! ### 2. Rotational Vector Fields `X_{jk}`, `su(2)` Bracket, Integration by Parts, and Casimir -/

section Rotations

/-- Linear generator `v ↦ v_j e_k - v_k e_j` of the `(j, k)`-plane rotation on `ℝ³`. -/
private def rotGen (j k : Fin 3) : SphereAmbient →L[ℝ] SphereAmbient :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single k 1) -
    (EuclideanSpace.proj k).smulRight (EuclideanSpace.single j 1)

private lemma rotGen_apply_coord (j k l : Fin 3) (v : SphereAmbient) :
    rotGen j k v l = (if l = k then v j else 0) - (if l = j then v k else 0) := by
  simp only [rotGen, sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  change v j * (if l = k then 1 else 0) - v k * (if l = j then 1 else 0) = _
  split_ifs <;> ring

/-- Tangent vector `X_{jk}(x) = x_j e_k - x_k e_j` at `x ∈ S²` (`L602`). -/
def sphereRotVec (j k : Fin 3) (x : SphereSpace) : SphereAmbient :=
  rotGen j k (x : SphereAmbient)

@[simp]
theorem sphereRotVec_apply (j k l : Fin 3) (x : SphereSpace) :
    sphereRotVec j k x l = (if l = k then (x : SphereAmbient) j else 0) -
      (if l = j then (x : SphereAmbient) k else 0) :=
  rotGen_apply_coord j k l (x : SphereAmbient)

theorem inner_sphereRotVec_eq_zero (j k : Fin 3) (x : SphereSpace) :
    ⟪(x : SphereAmbient), sphereRotVec j k x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, sphereRotVec_apply]
  fin_cases j <;> fin_cases k <;> simp <;> ring

/-- One-parameter rotation in the `(j, k)`-plane on `ℝ³` (`SO(3)` flow of `X_{jk}`). -/
def rotFlowLin (j k : Fin 3) (t : ℝ) : SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient :=
  if hjk : j = k then LinearIsometryEquiv.refl ℝ SphereAmbient
  else
    { toLinearEquiv := LinearEquiv.ofLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun l : Fin 3 ↦
            if l = j then Real.cos t * v j - Real.sin t * v k
            else if l = k then Real.sin t * v j + Real.cos t * v k
            else v l
          map_add' := fun u v ↦ by
            ext l
            by_cases h1 : l = j
            · simp [h1]; ring
            · by_cases h2 : l = k
              · subst h2; simp [Ne.symm hjk]; ring
              · simp [h1, h2]
          map_smul' := fun c v ↦ by
            ext l
            by_cases h1 : l = j
            · simp [h1]; ring
            · by_cases h2 : l = k
              · subst h2; simp [Ne.symm hjk]; ring
              · simp [h1, h2] }
        { toFun := fun v ↦ WithLp.toLp 2 fun l : Fin 3 ↦
            if l = j then Real.cos t * v j + Real.sin t * v k
            else if l = k then -Real.sin t * v j + Real.cos t * v k
            else v l
          map_add' := fun u v ↦ by
            ext l
            by_cases h1 : l = j
            · simp [h1]; ring
            · by_cases h2 : l = k
              · subst h2; simp [Ne.symm hjk]; ring
              · simp [h1, h2]
          map_smul' := fun c v ↦ by
            ext l
            by_cases h1 : l = j
            · simp [h1]; ring
            · by_cases h2 : l = k
              · subst h2; simp [Ne.symm hjk]; ring
              · simp [h1, h2] }
        (by
          ext v l
          by_cases h1 : l = j
          · subst h1
            have hne : k ≠ l := Ne.symm hjk
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
              WithLp.ofLp_toLp, ↓reduceIte, hne]
            linear_combination (v l) * Real.cos_sq_add_sin_sq t
          · by_cases h2 : l = k
            · subst h2
              simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
                WithLp.ofLp_toLp, ↓reduceIte, h1]
              linear_combination (v l) * Real.cos_sq_add_sin_sq t
            · simp [h1, h2])
        (by
          ext v l
          by_cases h1 : l = j
          · subst h1
            have hne : k ≠ l := Ne.symm hjk
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
              WithLp.ofLp_toLp, ↓reduceIte, hne]
            linear_combination (v l) * Real.cos_sq_add_sin_sq t
          · by_cases h2 : l = k
            · subst h2
              simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
                WithLp.ofLp_toLp, ↓reduceIte, h1]
              linear_combination (v l) * Real.cos_sq_add_sin_sq t
            · simp [h1, h2])
      norm_map' := fun (v : SphereAmbient) ↦ by
        have hsq : ‖(WithLp.toLp 2 fun l : Fin 3 ↦
            if l = j then Real.cos t * v j - Real.sin t * v k
            else if l = k then Real.sin t * v j + Real.cos t * v k
            else v l : SphereAmbient)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
          fin_cases j <;> fin_cases k <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
              zero_ne_one, one_ne_zero, ↓reduceIte] at hjk ⊢ <;>
            (try contradiction) <;> (ring_nf; rw [hcs]; ring)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma rotFlowLin_apply_coord (j k l : Fin 3) (t : ℝ) (v : SphereAmbient) :
    rotFlowLin j k t v l =
      if j = k then v l
      else if l = j then Real.cos t * v j - Real.sin t * v k
      else if l = k then Real.sin t * v j + Real.cos t * v k
      else v l := by
  unfold rotFlowLin
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    rfl

/-- The `SO(3)` rotation flow on `SphereSpace` generated by `X_{jk}`. -/
def sphereRotFlow (j k : Fin 3) (t : ℝ) (x : SphereSpace) : SphereSpace :=
  (rotFlowLin j k t).unitSphereEquiv x

@[simp]
theorem coe_sphereRotFlow (j k : Fin 3) (t : ℝ) (x : SphereSpace) :
    (sphereRotFlow j k t x : SphereAmbient) = rotFlowLin j k t (x : SphereAmbient) :=
  (rotFlowLin j k t).coe_unitSphereEquiv_apply x

theorem sphereRotFlow_zero (j k : Fin 3) (x : SphereSpace) :
    sphereRotFlow j k 0 x = x := by
  apply Subtype.ext; ext l
  rw [coe_sphereRotFlow, rotFlowLin_apply_coord]
  by_cases hjk : j = k
  · simp [hjk]
  · by_cases h1 : l = j
    · subst h1; simp [hjk]
    · by_cases h2 : l = k
      · subst h2; simp [hjk, h1]
      · simp [hjk, h1, h2]

theorem sphereRotFlow_add (j k : Fin 3) (s t : ℝ) (x : SphereSpace) :
    sphereRotFlow j k (s + t) x = sphereRotFlow j k s (sphereRotFlow j k t x) := by
  apply Subtype.ext; ext l
  rw [coe_sphereRotFlow, coe_sphereRotFlow, coe_sphereRotFlow, rotFlowLin_apply_coord,
    rotFlowLin_apply_coord]
  by_cases hjk : j = k
  · simp [hjk, rotFlowLin_apply_coord]
  · simp only [hjk, ↓reduceIte]
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [rotFlowLin_apply_coord, Real.cos_add, Real.sin_add] at hjk ⊢ <;> ring

private lemma hasDerivAt_rotFlowLin_apply (j k : Fin 3) (t : ℝ) (v : SphereAmbient) :
    HasDerivAt (fun u : ℝ ↦ rotFlowLin j k u v) (rotGen j k (rotFlowLin j k t v)) t := by
  have hpi : HasDerivAt (fun u : ℝ ↦ fun l : Fin 3 ↦ rotFlowLin j k u v l)
      (fun l : Fin 3 ↦ rotGen j k (rotFlowLin j k t v) l) t := by
    rw [hasDerivAt_pi]
    intro l
    simp_rw [rotFlowLin_apply_coord j k l]
    by_cases hjk : j = k
    · subst hjk
      simpa [rotGen_apply_coord] using hasDerivAt_const t (v l)
    · simp only [hjk, ↓reduceIte, rotGen_apply_coord]
      by_cases h1 : l = j
      · subst h1
        have hne : k ≠ l := Ne.symm hjk
        simp only [↓reduceIte, hne, rotFlowLin_apply_coord, hjk]
        have h := ((Real.hasDerivAt_cos t).mul_const (v l)).sub
          ((Real.hasDerivAt_sin t).mul_const (v k))
        convert h using 1; ring
      · by_cases h2 : l = k
        · subst h2
          simp only [↓reduceIte, h1, rotFlowLin_apply_coord, hjk]
          have h := ((Real.hasDerivAt_sin t).mul_const (v j)).add
            ((Real.hasDerivAt_cos t).mul_const (v l))
          convert h using 1; ring
        · simp only [h1, h2, ↓reduceIte, sub_self]
          exact hasDerivAt_const t (v l)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Action of the rotational vector field `X_{jk} = x_j ∂_k - x_k ∂_j` (`L602`) on
`C(SphereSpace, ℂ)` (defined via `fderiv` of the radial extension when smooth, and `0` otherwise).
-/
def sphereRotDeriv (j k : Fin 3) (f : C(SphereSpace, ℂ)) : C(SphereSpace, ℂ) := by
  classical
  exact if hf : f ∈ sphereSmoothSubmodule then
    ⟨fun x ↦ fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) (sphereRotVec j k x), by
      have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
        (isSmoothSphere_iff_contDiffOn_radialExt f).mp hf
      have hfd : ContinuousOn (fun x : SphereAmbient ↦ fderiv ℝ (sphereRadialExt f) x)
          ({0}ᶜ : Set SphereAmbient) :=
        (hcd.fderiv_of_isOpen isOpen_compl_singleton
          (m := (∞ : ℕ∞ω)) (by simp)).continuousOn
      have hsub : ContinuousOn
          (fun x : SphereAmbient ↦ fderiv ℝ (sphereRadialExt f) x (rotGen j k x))
          ({0}ᶜ : Set SphereAmbient) :=
        hfd.clm_apply (rotGen j k).continuous.continuousOn
      exact hsub.comp_continuous continuous_subtype_val fun x ↦ ne_zero_of_mem_unit_sphere x⟩
  else 0

theorem sphereRotDeriv_apply_of_mem (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) :
    sphereRotDeriv j k f x =
      fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) (sphereRotVec j k x) := by
  classical
  simp only [sphereRotDeriv, hf, ↓reduceDIte]
  rfl

private lemma fderiv_sphereRadialExt_smul_pos {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) {r : ℝ} (hr : 0 < r) {x : SphereAmbient} (hx : x ≠ 0)
    (v : SphereAmbient) :
    fderiv ℝ (sphereRadialExt f) (r • x) (r • v) = fderiv ℝ (sphereRadialExt f) x v := by
  have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
    (isSmoothSphere_iff_contDiffOn_radialExt f).mp hf
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  have hdiff : DifferentiableAt ℝ (sphereRadialExt f) (r • x) :=
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hrx)
  have hsmul : HasFDerivAt (fun y : SphereAmbient ↦ r • y)
      (r • ContinuousLinearMap.id ℝ SphereAmbient) x :=
    (ContinuousLinearMap.id ℝ SphereAmbient).hasFDerivAt.const_smul r
  have hcomp := hdiff.hasFDerivAt.comp x hsmul
  have heq : (sphereRadialExt f ∘ fun y : SphereAmbient ↦ r • y) = sphereRadialExt f :=
    funext fun y ↦ sphereRadialExt_smul_pos f hr y
  rw [heq] at hcomp
  have h := congrArg (fun L : SphereAmbient →L[ℝ] ℂ ↦ L v) hcomp.fderiv
  simpa using h.symm

private lemma sphereRadialExt_sphereRotDeriv_eqOn (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    Set.EqOn (sphereRadialExt (sphereRotDeriv j k f))
      (fun x : SphereAmbient ↦ fderiv ℝ (sphereRadialExt f) x (rotGen j k x))
      ({0}ᶜ : Set SphereAmbient) := fun x hx ↦ by
  have hx0 : x ≠ 0 := hx
  have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx0)
  simp only [sphereRadialExt, hx0, ↓reduceDIte]
  rw [sphereRotDeriv_apply_of_mem j k hf]
  change fderiv ℝ (sphereRadialExt f) (‖x‖⁻¹ • x) (rotGen j k (‖x‖⁻¹ • x)) = _
  rw [map_smul, fderiv_sphereRadialExt_smul_pos hf hpos hx0 (rotGen j k x)]

theorem hasDerivAt_sphereRotFlow (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (sphereRotFlow j k u x))
      (sphereRotDeriv j k f (sphereRotFlow j k t x)) t := by
  have hfun : (fun u : ℝ ↦ f (sphereRotFlow j k u x)) =
      fun u : ℝ ↦ sphereRadialExt f (rotFlowLin j k u (x : SphereAmbient)) := by
    funext u
    rw [← coe_sphereRotFlow, sphereRadialExt_coe]
  rw [hfun, sphereRotDeriv_apply_of_mem j k hf, sphereRotVec, coe_sphereRotFlow]
  have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
    (isSmoothSphere_iff_contDiffOn_radialExt f).mp hf
  have hxne : rotFlowLin j k t (x : SphereAmbient) ≠ 0 := by
    rw [← coe_sphereRotFlow]
    exact ne_zero_of_mem_unit_sphere (sphereRotFlow j k t x)
  have hdiff : DifferentiableAt ℝ (sphereRadialExt f) (rotFlowLin j k t (x : SphereAmbient)) :=
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hxne)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rotFlowLin_apply j k t (x : SphereAmbient))

theorem deriv_sphereRotFlow_eq_sphereRotDeriv (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) :
    deriv (fun u : ℝ ↦ f (sphereRotFlow j k u x)) 0 = sphereRotDeriv j k f x := by
  simpa [sphereRotFlow_zero] using (hasDerivAt_sphereRotFlow j k hf x 0).deriv

theorem sphereRotDeriv_mem_sphereSmoothSubmodule (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k f ∈ sphereSmoothSubmodule := by
  have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
    (isSmoothSphere_iff_contDiffOn_radialExt f).mp hf
  rw [mem_sphereSmoothSubmodule_iff, isSmoothSphere_iff_contDiffOn_radialExt]
  have hfd : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x : SphereAmbient ↦ fderiv ℝ (sphereRadialExt f) x)
      ({0}ᶜ : Set SphereAmbient) :=
    hcd.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hgen : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun x : SphereAmbient ↦ fderiv ℝ (sphereRadialExt f) x (rotGen j k x))
      ({0}ᶜ : Set SphereAmbient) :=
    hfd.clm_apply (rotGen j k).contDiff.contDiffOn
  exact hgen.congr (sphereRadialExt_sphereRotDeriv_eqOn j k hf)

theorem sphereRotDeriv_add (j k : Fin 3) {f g : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (hg : g ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (f + g) = sphereRotDeriv j k f + sphereRotDeriv j k g := by
  ext x
  rw [ContinuousMap.add_apply, ← deriv_sphereRotFlow_eq_sphereRotDeriv j k
    (sphereSmoothSubmodule.add_mem hf hg)]
  have h := ((hasDerivAt_sphereRotFlow j k hf x 0).add
    (hasDerivAt_sphereRotFlow j k hg x 0)).deriv
  simpa only [sphereRotFlow_zero, Pi.add_def, ContinuousMap.add_apply] using h

theorem sphereRotDeriv_sub (j k : Fin 3) {f g : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (hg : g ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (f - g) = sphereRotDeriv j k f - sphereRotDeriv j k g := by
  ext x
  rw [ContinuousMap.sub_apply, ← deriv_sphereRotFlow_eq_sphereRotDeriv j k
    (sphereSmoothSubmodule.sub_mem hf hg)]
  have h := ((hasDerivAt_sphereRotFlow j k hf x 0).sub
    (hasDerivAt_sphereRotFlow j k hg x 0)).deriv
  simpa only [sphereRotFlow_zero, Pi.sub_def, ContinuousMap.sub_apply] using h

theorem sphereRotDeriv_smul (j k : Fin 3) (c : ℂ) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (c • f) = c • sphereRotDeriv j k f := by
  ext x
  rw [ContinuousMap.smul_apply, smul_eq_mul, ← deriv_sphereRotFlow_eq_sphereRotDeriv j k
    (sphereSmoothSubmodule.smul_mem c hf)]
  simpa [sphereRotFlow_zero, ContinuousMap.smul_apply, smul_eq_mul] using
    ((hasDerivAt_sphereRotFlow j k hf x 0).const_mul c).deriv

theorem sphereRotDeriv_zero (j k : Fin 3) :
    sphereRotDeriv j k (0 : C(SphereSpace, ℂ)) = 0 := by
  have h := sphereRotDeriv_smul j k (0 : ℂ) one_mem_sphereSmoothSubmodule
  rwa [zero_smul, zero_smul] at h

theorem sphereRotDeriv_mul (j k : Fin 3) {f g : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (hg : g ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (f * g) =
      f * sphereRotDeriv j k g + sphereRotDeriv j k f * g := by
  ext x
  rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    ← deriv_sphereRotFlow_eq_sphereRotDeriv j k (mul_mem_sphereSmoothSubmodule hf hg)]
  have h := ((hasDerivAt_sphereRotFlow j k hf x 0).mul
    (hasDerivAt_sphereRotFlow j k hg x 0)).deriv
  simpa only [sphereRotFlow_zero, Pi.mul_def, ContinuousMap.mul_apply, add_comm, mul_comm] using h

theorem sphereRotDeriv_star (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (star f) = star (sphereRotDeriv j k f) := by
  ext x
  rw [ContinuousMap.star_apply, ← deriv_sphereRotFlow_eq_sphereRotDeriv j k
    (star_mem_sphereSmoothSubmodule hf)]
  simpa [sphereRotFlow_zero, Function.comp_def] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_sphereRotFlow j k hf x 0)).deriv

theorem sphereRotDeriv_one (j k : Fin 3) :
    sphereRotDeriv j k (1 : C(SphereSpace, ℂ)) = 0 := by
  ext x
  rw [← deriv_sphereRotFlow_eq_sphereRotDeriv j k one_mem_sphereSmoothSubmodule]
  simp

theorem sphereRotDeriv_coord (j k l : Fin 3) :
    sphereRotDeriv j k (sphereCoord l) =
      (if k = l then sphereCoord j else 0) - (if j = l then sphereCoord k else 0) := by
  ext x
  rw [← deriv_sphereRotFlow_eq_sphereRotDeriv j k (sphereCoord_mem_sphereSmoothSubmodule l)]
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((EuclideanSpace.proj l).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_rotFlowLin_apply j k 0 (x : SphereAmbient)))).deriv
  have h0 : rotFlowLin j k 0 (x : SphereAmbient) = (x : SphereAmbient) := by
    rw [← coe_sphereRotFlow, sphereRotFlow_zero]
  rw [h0] at h
  have hfn : (fun u : ℝ ↦ sphereCoord l (sphereRotFlow j k u x)) =
      (Complex.ofRealCLM ∘ (EuclideanSpace.proj l) ∘
        fun u : ℝ ↦ rotFlowLin j k u (x : SphereAmbient)) := by
    funext u; simp [sphereCoord_apply, coe_sphereRotFlow, Function.comp_def]
  rw [hfn, h]
  change ((rotGen j k (x : SphereAmbient) l : ℝ) : ℂ) = _
  rw [rotGen_apply_coord]
  simp only [ContinuousMap.sub_apply]
  by_cases h1 : k = l <;> by_cases h2 : j = l
  · subst h1; subst h2; simp
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem sphereRotDeriv_antisymm (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv k j f = -sphereRotDeriv j k f := by
  ext x
  rw [ContinuousMap.neg_apply, sphereRotDeriv_apply_of_mem k j hf,
    sphereRotDeriv_apply_of_mem j k hf, ← map_neg]
  congr 1; ext l; simp [sphereRotVec_apply]

theorem sphereRotDeriv_self (j : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j j f = 0 := by
  ext x
  rw [sphereRotDeriv_apply_of_mem j j hf]
  have h0 : sphereRotVec j j x = 0 := by ext l; simp [sphereRotVec_apply]
  rw [h0, map_zero, ContinuousMap.zero_apply]

/-- The `su(2)` Lie bracket relation (`L604`, `L620`):
`[X_{jk}, X_{lm}] = δ_{kl} X_{jm} - δ_{km} X_{jl} - δ_{jl} X_{km} + δ_{jm} X_{kl}` on `C^∞(S²)`. -/
theorem sphereRotDeriv_comm (j k l m : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    sphereRotDeriv j k (sphereRotDeriv l m f) - sphereRotDeriv l m (sphereRotDeriv j k f) =
      (if k = l then sphereRotDeriv j m f else 0) -
      (if k = m then sphereRotDeriv j l f else 0) -
      (if j = l then sphereRotDeriv k m f else 0) +
      (if j = m then sphereRotDeriv k l f else 0) := by
  have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereRadialExt f) ({0}ᶜ : Set SphereAmbient) :=
    (isSmoothSphere_iff_contDiffOn_radialExt f).mp hf
  have hstep (a b c d : Fin 3) (x : SphereSpace) :
      sphereRotDeriv a b (sphereRotDeriv c d f) x =
        fderiv ℝ (fderiv ℝ (sphereRadialExt f)) (x : SphereAmbient) (rotGen a b x) (rotGen c d x) +
        fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) (rotGen c d (rotGen a b x)) := by
    rw [sphereRotDeriv_apply_of_mem a b (sphereRotDeriv_mem_sphereSmoothSubmodule c d hf)]
    have hx0 : (x : SphereAmbient) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hcdAt : ContDiffAt ℝ (∞ : ℕ∞ω) (sphereRadialExt f) (x : SphereAmbient) :=
      (hcd x hx0).contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
    have hfdAt : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (sphereRadialExt f) y) (x : SphereAmbient) :=
      (hcdAt.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hclm := hfdAt.hasFDerivAt.clm_apply (rotGen c d).hasFDerivAt
    have hev : sphereRadialExt (sphereRotDeriv c d f) =ᶠ[𝓝 (x : SphereAmbient)]
        (fun y ↦ fderiv ℝ (sphereRadialExt f) y (rotGen c d y)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
      exact sphereRadialExt_sphereRotDeriv_eqOn c d hf hy
    have hderiv_eq : fderiv ℝ (sphereRadialExt (sphereRotDeriv c d f)) (x : SphereAmbient) =
        fderiv ℝ (fun y ↦ fderiv ℝ (sphereRadialExt f) y (rotGen c d y)) (x : SphereAmbient) :=
      hev.fderiv_eq
    rw [sphereRotVec, hderiv_eq, hclm.fderiv]
    simp [ContinuousLinearMap.comp_apply, add_comm]
  ext x
  have hx0 : (x : SphereAmbient) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hcdAt : ContDiffAt ℝ (∞ : ℕ∞ω) (sphereRadialExt f) (x : SphereAmbient) :=
    (hcd x hx0).contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
  have hsymm : fderiv ℝ (fderiv ℝ (sphereRadialExt f)) (x : SphereAmbient)
      (rotGen j k x) (rotGen l m x) =
      fderiv ℝ (fderiv ℝ (sphereRadialExt f)) (x : SphereAmbient)
        (rotGen l m x) (rotGen j k x) :=
    (hcdAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hvec : rotGen l m (rotGen j k (x : SphereAmbient)) -
      rotGen j k (rotGen l m (x : SphereAmbient)) =
      (if k = l then rotGen j m x else 0) -
      (if k = m then rotGen j l x else 0) -
      (if j = l then rotGen k m x else 0) +
      (if j = m then rotGen k l x else 0) := by
    ext r
    fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases r <;>
      simp [rotGen_apply_coord]
  set L : SphereAmbient →L[ℝ] ℂ := fderiv ℝ (sphereRadialExt f) (x : SphereAmbient)
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, hstep, hsymm,
    add_sub_add_left_eq_sub, apply_ite (f := fun g : C(SphereSpace, ℂ) ↦ g x),
    ContinuousMap.zero_apply, sphereRotDeriv_apply_of_mem _ _ hf, sphereRotVec]
  rw [← map_sub L, hvec, map_add L, map_sub L, map_sub L]
  simp only [apply_ite (f := fun v ↦ L v), map_zero]
  rfl

/-- Integration by parts for `X_{jk}` on `S²`: `∫ X_{jk}(f) = 0` for all `f ∈ C^∞(S²)`. -/
theorem integral_sphereRotDeriv (j k : Fin 3) {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) :
    ∫ x, sphereRotDeriv j k f x ∂sphereMeasure = 0 := by
  have hconst : ∀ t : ℝ, ∫ x, f (sphereRotFlow j k t x) ∂sphereMeasure =
      ∫ x, f x ∂sphereMeasure := fun t ↦ by
    let e : SphereSpace ≃ᵐ SphereSpace :=
      { toEquiv := (rotFlowLin j k t).unitSphereEquiv
        measurable_toFun := (rotFlowLin j k t).isometry_unitSphereEquiv.continuous.measurable
        measurable_invFun :=
          ((rotFlowLin j k t).unitSphereEquiv_symm ▸
            (rotFlowLin j k t).symm.isometry_unitSphereEquiv.continuous.measurable) }
    have he_eq : (e : SphereSpace → SphereSpace) =
        Subtype.map (rotFlowLin j k t) (fun _ hx ↦ by
          simpa using hx) := by
      funext x; apply Subtype.ext; exact coe_sphereRotFlow j k t x
    have hmp : MeasurePreserving e sphereMeasure sphereMeasure :=
      ⟨e.measurable, by rw [he_eq]; exact (rotFlowLin j k t).map_uniformSphereMeasure⟩
    exact hmp.integral_comp' (g := f)
  have hbound : ∀ t : ℝ, ∀ x : SphereSpace,
      ‖sphereRotDeriv j k f (sphereRotFlow j k t x)‖ ≤ ‖sphereRotDeriv j k f‖ :=
    fun _ _ ↦ (sphereRotDeriv j k f).norm_coe_le_norm _
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereMeasure)
    (F := fun t x ↦ f (sphereRotFlow j k t x))
    (F' := fun t x ↦ sphereRotDeriv j k f (sphereRotFlow j k t x))
    (x₀ := (0 : ℝ))
    (bound := fun _ ↦ ‖sphereRotDeriv j k f‖)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t ↦
      (f.continuous.comp
        (rotFlowLin j k t).isometry_unitSphereEquiv.continuous).aestronglyMeasurable)
    ((f.continuous.comp
      (rotFlowLin j k 0).isometry_unitSphereEquiv.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    (((sphereRotDeriv j k f).continuous.comp
      (rotFlowLin j k 0).isometry_unitSphereEquiv.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ ↦ hbound t x)
    (integrable_const _)
    (Eventually.of_forall fun x t _ ↦ hasDerivAt_sphereRotFlow j k hf x t)
  have h0 : HasDerivAt (fun t : ℝ ↦ ∫ x, f (sphereRotFlow j k t x) ∂sphereMeasure) 0 0 := by
    simpa only [hconst] using hasDerivAt_const (0 : ℝ) (∫ x, f x ∂sphereMeasure)
  have heq := hderiv.2.unique h0
  simpa only [sphereRotFlow_zero] using heq

/-- Skew-symmetry of `X_{jk}` under integration on `S²`. -/
theorem integral_sphereRotDeriv_mul (j k : Fin 3) {f g : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (hg : g ∈ sphereSmoothSubmodule) :
    ∫ x, sphereRotDeriv j k f x * g x ∂sphereMeasure =
      -∫ x, f x * sphereRotDeriv j k g x ∂sphereMeasure := by
  have h := integral_sphereRotDeriv j k (mul_mem_sphereSmoothSubmodule hf hg)
  rw [sphereRotDeriv_mul j k hf hg] at h
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply] at h
  have h1 : Integrable (fun x : SphereSpace ↦ f x * sphereRotDeriv j k g x) sphereMeasure :=
    (f.continuous.mul (sphereRotDeriv j k g).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 : Integrable (fun x : SphereSpace ↦ sphereRotDeriv j k f x * g x) sphereMeasure :=
    ((sphereRotDeriv j k f).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_add h1 h2] at h
  exact eq_neg_of_add_eq_zero_right h

theorem sphereRotDeriv_linear_relation {f : C(SphereSpace, ℂ)}
    (hf : f ∈ sphereSmoothSubmodule) (x : SphereSpace) :
    ((x : SphereAmbient) 2 : ℂ) * sphereRotDeriv 0 1 f x -
      ((x : SphereAmbient) 1 : ℂ) * sphereRotDeriv 0 2 f x +
      ((x : SphereAmbient) 0 : ℂ) * sphereRotDeriv 1 2 f x = 0 := by
  rw [sphereRotDeriv_apply_of_mem 0 1 hf, sphereRotDeriv_apply_of_mem 0 2 hf,
    sphereRotDeriv_apply_of_mem 1 2 hf]
  have hreal (r : ℝ) (v : SphereAmbient) :
      (r : ℂ) * fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) v =
        fderiv ℝ (sphereRadialExt f) (x : SphereAmbient) (r • v) := by
    rw [map_smul, Complex.real_smul]
  rw [hreal, hreal, hreal, ← map_sub, ← map_add]
  have hvec : (x : SphereAmbient) 2 • sphereRotVec 0 1 x -
      (x : SphereAmbient) 1 • sphereRotVec 0 2 x +
      (x : SphereAmbient) 0 • sphereRotVec 1 2 x = 0 := by
    ext l
    fin_cases l <;> simp [sphereRotVec_apply] <;> ring
  rw [hvec, map_zero]

/-- Algebraic rotational derivation `X_j ∂_k - X_k ∂_j` on `MvPolynomial (Fin 3) ℝ`. -/
def mvPolyRotDeriv (j k : Fin 3) : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X j)).comp (MvPolynomial.pderiv k).toLinearMap -
    (LinearMap.mulLeft ℝ (MvPolynomial.X k)).comp (MvPolynomial.pderiv j).toLinearMap

theorem mvPolyRotDeriv_apply (j k : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    mvPolyRotDeriv j k p = MvPolynomial.X j * MvPolynomial.pderiv k p -
      MvPolynomial.X k * MvPolynomial.pderiv j p := by rfl

theorem sphereRotDeriv_complexifySphereC_sphereEval (j k : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    sphereRotDeriv j k (complexifySphereC (MvPolynomial.sphereEval p)) =
      complexifySphereC (MvPolynomial.sphereEval (mvPolyRotDeriv j k p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : complexifySphereC (MvPolynomial.sphereEval (MvPolynomial.C a)) =
        (a : ℂ) • (1 : C(SphereSpace, ℂ)) := by ext x; simp
    rw [h1, sphereRotDeriv_smul j k _ one_mem_sphereSmoothSubmodule, sphereRotDeriv_one]
    ext x; simp [mvPolyRotDeriv_apply]
  | add p q hp hq =>
    have h1 : complexifySphereC (MvPolynomial.sphereEval (p + q)) =
        complexifySphereC (MvPolynomial.sphereEval p) +
          complexifySphereC (MvPolynomial.sphereEval q) := by ext x; simp [map_add]
    rw [h1, sphereRotDeriv_add j k (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p)
      (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q), hp, hq, map_add, map_add, map_add]
  | mul_X p l hp =>
    have h1 : complexifySphereC (MvPolynomial.sphereEval (p * MvPolynomial.X l)) =
        complexifySphereC (MvPolynomial.sphereEval p) * sphereCoord l := by
      ext x; simp [MvPolynomial.sphereEval_apply]
    rw [h1, sphereRotDeriv_mul j k (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p)
      (sphereCoord_mem_sphereSmoothSubmodule l), hp, sphereRotDeriv_coord]
    ext x
    simp only [mvPolyRotDeriv_apply, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      complexifySphereC_apply, MvPolynomial.sphereEval_apply, map_sub, map_add, map_mul,
      MvPolynomial.eval_X, sphereCoord_apply, Pi.single_apply]
    by_cases hkl : k = l <;> by_cases hjl : j = l
    · subst hkl; subst hjl; simp
    · subst hkl; simp [hjl, Ne.symm hjl]; ring
    · subst hjl; simp [hkl, Ne.symm hkl]; ring
    · simp [hkl, hjl, Ne.symm hkl, Ne.symm hjl]; ring

private lemma pderiv_mvPolyRotDeriv (j k l : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv l (mvPolyRotDeriv j k p) =
      mvPolyRotDeriv j k (MvPolynomial.pderiv l p) +
      (if j = l then MvPolynomial.pderiv k p else 0) -
      (if k = l then MvPolynomial.pderiv j p else 0) := by
  simp only [mvPolyRotDeriv_apply, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
    Pi.single_apply, MvPolynomial.pderiv_comm (i := l)]
  by_cases hjl : j = l <;> by_cases hkl : k = l <;> simp [hjl, hkl, eq_comm] <;> ring

theorem mvPolyRotDeriv_mem_harmonicSubmodule (j k : Fin 3) {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) :
    mvPolyRotDeriv j k p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  obtain ⟨hhom, hlap⟩ := hp
  constructor
  · rcases d with _ | d
    · have h0 (a : Fin 3) : MvPolynomial.pderiv a p = 0 := by
        ext m
        have hdeg : (m + Finsupp.single a 1).sum (fun _ e ↦ e) ≠ 0 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
          omega
        have hc0 : p.coeff (m + Finsupp.single a 1) = 0 := by
          by_contra hc
          exact hdeg (by simpa [Finsupp.weight_apply] using hhom hc)
        simp [MvPolynomial.coeff_pderiv, hc0]
      rw [mvPolyRotDeriv_apply, h0 k, h0 j, mul_zero, mul_zero, sub_self]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have h1 : (MvPolynomial.X j * MvPolynomial.pderiv k p).IsHomogeneous (d + 1) := by
        simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℝ j).mul hhom.pderiv
      have h2 : (MvPolynomial.X k * MvPolynomial.pderiv j p).IsHomogeneous (d + 1) := by
        simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℝ k).mul hhom.pderiv
      exact h1.sub h2
  · have hcomm : MvPolynomial.laplacian (mvPolyRotDeriv j k p) =
        mvPolyRotDeriv j k (MvPolynomial.laplacian p) := by
      rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [pderiv_mvPolyRotDeriv, map_sub, map_add]
      have h01 := MvPolynomial.pderiv_comm (R := ℝ) (i := (0 : Fin 3)) (j := (1 : Fin 3)) p
      have h02 := MvPolynomial.pderiv_comm (R := ℝ) (i := (0 : Fin 3)) (j := (2 : Fin 3)) p
      have h12 := MvPolynomial.pderiv_comm (R := ℝ) (i := (1 : Fin 3)) (j := (2 : Fin 3)) p
      fin_cases j <;> fin_cases k <;> simp [h01, h02, h12] <;> ring
    rw [hcomm, hlap, map_zero]

/-- Casimir identity on degree-`d` homogeneous harmonic polynomials in 3 variables:
`-(X_{01}² + X_{02}² + X_{12}²) p = d(d + 1) p`. -/
theorem mvPolyRotDeriv_casimir_of_mem_harmonicSubmodule {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) :
    -(mvPolyRotDeriv 0 1 (mvPolyRotDeriv 0 1 p) +
      mvPolyRotDeriv 0 2 (mvPolyRotDeriv 0 2 p) +
      mvPolyRotDeriv 1 2 (mvPolyRotDeriv 1 2 p)) = (d * (d + 1)) • p := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp
  obtain ⟨hhom, hlap⟩ := hp
  have hE1 : ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p = d • p :=
    hhom.sum_X_mul_pderiv
  have hE2 : ∑ i : Fin 3, MvPolynomial.X i *
      MvPolynomial.pderiv i (∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j p) =
      (d * d) • p := by
    rw [hE1]
    have hstep (i : Fin 3) :
        MvPolynomial.X i * MvPolynomial.pderiv i (d • p) =
          d • (MvPolynomial.X i * MvPolynomial.pderiv i p) := by
      rw [map_nsmul, mul_smul_comm]
    simp_rw [hstep, ← Finset.smul_sum, hE1, smul_smul]
  have hExpand :
      mvPolyRotDeriv 0 1 (mvPolyRotDeriv 0 1 p) +
      mvPolyRotDeriv 0 2 (mvPolyRotDeriv 0 2 p) +
      mvPolyRotDeriv 1 2 (mvPolyRotDeriv 1 2 p) =
      MvPolynomial.normSq (Fin 3) ℝ * MvPolynomial.laplacian p -
      (∑ i : Fin 3, MvPolynomial.X i *
        MvPolynomial.pderiv i (∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j p)) -
      (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p) := by
    simp only [mvPolyRotDeriv_apply, MvPolynomial.normSq_def, MvPolynomial.laplacian_apply,
      Fin.sum_univ_three, map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
      Pi.single_apply, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    have h01 := MvPolynomial.pderiv_comm (R := ℝ) (i := (0 : Fin 3)) (j := (1 : Fin 3)) p
    have h02 := MvPolynomial.pderiv_comm (R := ℝ) (i := (0 : Fin 3)) (j := (2 : Fin 3)) p
    have h12 := MvPolynomial.pderiv_comm (R := ℝ) (i := (1 : Fin 3)) (j := (2 : Fin 3)) p
    rw [h01, h02, h12]
    ring
  rw [hExpand, hlap, mul_zero, hE2, hE1]
  rw [show d * (d + 1) = d * d + d by ring, add_nsmul]
  abel

end Rotations

end

end Papers.arxiv_2005_08544
