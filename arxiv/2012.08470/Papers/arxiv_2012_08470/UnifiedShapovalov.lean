module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Osetrin, Evgeny Osetrin, Altair
   Filippov, "Exact models of pure radiation in R2 gravity for spatially homogeneous wave-like
   Shapovalov spacetimes type II", arXiv:2012.08470, https://arxiv.org/abs/2012.08470v1, DOI:
   https://doi.org/10.1063/5.0054684. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.WeylTensor
public import PaperLib.Geometry.PseudoRiemannian.MetricHessian
public import PaperLib.Geometry.PseudoRiemannian.OpenChart
public import Papers.arxiv_2012_08470.BianchiIII

/-!
# Unified Geometry, Curvature, Field Equations, and Separation for Shapovalov Type II Metrics

This module establishes the common differential-geometric and physical infrastructure shared by
both spatially homogeneous wave-like Shapovalov type II spacetime families B1 and B2 in
`arXiv:2012.08470`:
$$ds^2 = \frac{1}{(x^3)^2}\left(2\,dx^0 dx^1 + f(x^0)\,(dx^2)^2 + (dx^3)^2\right)$$
on an open chart `U : TopologicalSpace.Opens (Fin 4 → ℝ)` where `f(x⁰) > 0` and `x³ ≠ 0`.

## Main declarations

- `Papers.arxiv_2012_08470.waveProfileQ`: the wave-profile curvature function
  `Q(t) = (2 f''(t) f(t) - (f'(t))²) / (4 f(t)²)`.
- `Papers.arxiv_2012_08470.waveMatrix`, `waveBilin`, `waveMetric`,
  `isLorentzianMetric_waveMetric`: metric determinant `-f(x⁰) / (x³)⁸`, smooth nondegenerate
  metric on `U`, and Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`).
- `Papers.arxiv_2012_08470.waveGamma`, `curvatureTensor_waveMetric_apply`,
  `ricciTensor_waveMetric_apply`, `scalarCurvature_waveMetric_eq`, `weylTensor_waveMetric_apply`,
  `isPetrovTypeNAt_waveMetric_iff`: coordinate Christoffel symbols, Riemann/Ricci/Weyl tensors,
  constant scalar curvature `R = -12`, and Petrov type N criterion `Q(x⁰) ≠ 0`.
- `Papers.arxiv_2012_08470.waveKillingX₀`, `waveKillingX₁`, `waveKillingX₂`,
  `isKillingField_waveMetric_ansatz`: universal Killing vector fields `∂₁`, `∂₂`,
  `2 x¹ ∂₁ + x² ∂₂ + x³ ∂₃` and fourth-generator characterization.
- `Papers.arxiv_2012_08470.isR2FieldEq_waveMetric_pureRadiation_iff`,
  `waveMetric_pureRadiation_deduction`: exact equivalence and wave-vector/covector deduction for
  Starobinsky $R^2$ gravity with arbitrary null pure radiation (`Λ = 3`, `L^k = (0, L¹, 0, 0)`,
  `L_k = (L₀, 0, 0, 0)`, and `κ² ε (L¹)² = -Q(x⁰)(1 - 24 γ)(x³)⁴`).
- `Papers.arxiv_2012_08470.eikonalNorm_waveMetric_separated_hj`,
  `eikonalNorm_waveMetric_separated_eikonal`,
  `isPseudoGeodesicCurveOn_waveMetric_of_separated_hj`: complete separation of variables in the
  Hamilton–Jacobi and eikonal equations and geodesic trajectory theorem.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 1 Equations (2)–(5),
  Section 2 Equations (6)–(23), and Section 3 Equations (24)–(38).

## Formalization notes

None (establishes the unified signs and factors used across Sections 2 and 3).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

private def coordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

@[simp] private theorem coordProj_apply (i : Fin 4) (v : Fin 4 → ℝ) :
    coordProj i v = v i := rfl

/-! ### 2. Coordinate Christoffel Map and Levi-Civita Connection -/

private def mkBilinCLM (B : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hadd₁ : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul₁ : ∀ (r : ℝ) u v, B (r • u) v = r • B u v)
    (hadd₂ : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul₂ : ∀ (r : ℝ) u v, B u (r • v) = r • B u v) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ B u v
          map_add' := hadd₂ u
          map_smul' := fun r v ↦ hsmul₂ r u v }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ hadd₁ u₁ u₂ v
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ hsmul₁ r u v }

private def gammaBase0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkBilinCLM
    (fun u v ↦ ![u 0 * v 3 + u 3 * v 0, u 1 * v 3 + u 3 * v 1, u 2 * v 3 + u 3 * v 2,
      -(u 0 * v 1 + u 1 * v 0 - u 3 * v 3)])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private def gammaBase1 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkBilinCLM
    (fun u v ↦ ![0, 0, 0, u 2 * v 2])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)

private def gammaBase2 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkBilinCLM
    (fun u v ↦ ![0, -(u 2 * v 2), 0, 0])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)

private def gammaBase3 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkBilinCLM
    (fun u v ↦ ![0, 0, u 0 * v 2 + u 2 * v 0, 0])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp; ring)

/-- Coordinate Christoffel bilinear map `Γ_x(u, v)` of `waveMetric U f`. -/
def waveGamma (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (-(x 3)⁻¹) • gammaBase0 + (f (x 0) / x 3) • gammaBase1 +
    (deriv f (x 0) / 2) • gammaBase2 + (deriv f (x 0) / (2 * f (x 0))) • gammaBase3

@[simp] theorem waveGamma_apply (f : ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    waveGamma f x u v =
      ![-(u 0 * v 3 + u 3 * v 0) / x 3,
        -(u 1 * v 3 + u 3 * v 1) / x 3 - (deriv f (x 0) / 2) * (u 2 * v 2),
        (deriv f (x 0) / (2 * f (x 0))) * (u 0 * v 2 + u 2 * v 0) - (u 2 * v 3 + u 3 * v 2) / x 3,
        (u 0 * v 1 + u 1 * v 0 + f (x 0) * (u 2 * v 2) - u 3 * v 3) / x 3] := by
  funext i
  fin_cases i <;>
    simp [waveGamma, gammaBase0, gammaBase1, gammaBase2, gammaBase3, mkBilinCLM, div_eq_inv_mul] <;>
    ring

theorem waveGamma_symm (f : ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    waveGamma f x u v = waveGamma f x v u := by
  funext i
  fin_cases i <;> simp [waveGamma_apply] <;> ring

private theorem hasFDerivAt_waveBilin {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ∞ f (x 0)) (hx3 : x 3 ≠ 0) :
    HasFDerivAt (waveBilin f)
      ((-2 * (x 3)⁻¹ ^ 3) • (coordProj 3).smulRight
          ((coordProj 0).smulRight (coordProj 1) + (coordProj 1).smulRight (coordProj 0) +
            f (x 0) • (coordProj 2).smulRight (coordProj 2) +
            (coordProj 3).smulRight (coordProj 3)) +
        ((x 3)⁻¹ ^ 2 * deriv f (x 0)) • (coordProj 0).smulRight
          ((coordProj 2).smulRight (coordProj 2))) x := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hf0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y 0))
      (deriv f (x 0) • coordProj 0) x :=
    hfd.hasDerivAt.comp_hasFDerivAt x (coordProj 0).hasFDerivAt
  have hx3_pow : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ((y 3) ^ 2)⁻¹)
      ((-2 * (x 3)⁻¹ ^ 3) • coordProj 3) x := by
    have hi := ((hasDerivAt_pow 2 (x 3)).inv (pow_ne_zero 2 hx3)).comp_hasFDerivAt x
      (coordProj 3).hasFDerivAt
    refine hi.congr_fderiv ?_
    ext z
    simp only [smul_apply, coordProj_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    field_simp [hx3]
  let B0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (coordProj 0).smulRight (coordProj 1) + (coordProj 1).smulRight (coordProj 0) +
      (coordProj 3).smulRight (coordProj 3)
  let B2 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (coordProj 2).smulRight (coordProj 2)
  have hB : HasFDerivAt (fun y : Fin 4 → ℝ ↦ B0 + f (y 0) • B2)
      ((deriv f (x 0) • coordProj 0).smulRight B2) x :=
    (hf0.smul_const B2).const_add B0
  have hprod := hx3_pow.smul hB
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · ext u v
    change waveBilin f y u v = ((y 3 ^ 2)⁻¹ • (B0 + f (y 0) • B2)) u v
    simp only [waveBilin_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      coordProj_apply, smul_eq_mul, div_eq_inv_mul, B0, B2]
    ring
  · ext z u v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordProj_apply,
      smul_eq_mul, B0, B2]
    ring

private theorem fderiv_waveBilin_apply {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ∞ f (x 0)) (hx3 : x 3 ≠ 0) (u v w : Fin 4 → ℝ) :
    fderiv ℝ (waveBilin f) x u v w =
      (-2 * u 3 * (v 0 * w 1 + v 1 * w 0 + f (x 0) * (v 2 * w 2) + v 3 * w 3) +
        x 3 * u 0 * deriv f (x 0) * (v 2 * w 2)) / (x 3) ^ 3 := by
  rw [(hasFDerivAt_waveBilin hf hx3).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordProj_apply,
    smul_eq_mul]
  field_simp [hx3]

theorem waveGamma_compat {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ∞ f (x 0)) (hf0 : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0)
    (u v w : Fin 4 → ℝ) :
    fderiv ℝ (waveBilin f) x u v w =
      waveBilin f x (waveGamma f x u v) w + waveBilin f x v (waveGamma f x u w) := by
  rw [fderiv_waveBilin_apply hf hx3]
  simp only [waveBilin_apply, waveGamma_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hf0, hx3]
  ring

theorem christoffelMap_waveMetric_eq {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (Fin 4 → ℝ)) (x₀ x : U)
    (v u : Fin 4 → ℝ) :
    christoffelMap b
      ((waveMetric U f hf hf_pos hx3).leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet)) x v u =
      waveGamma f (x : Fin 4 → ℝ) v u :=
  (waveMetric U f hf hf_pos hx3).christoffelMap_ofOpen_eq
    (fun y u₁ u₂ ↦ waveMetric_eq_waveBilin U f hf hf_pos hx3 y u₁ u₂)
    (fun a b ↦ waveGamma_symm f (x : Fin 4 → ℝ) a b)
    (fun a b c ↦ waveGamma_compat (hf x x.2) (hf_pos x x.2).ne' (hx3 x x.2) a b c)
    b v u

/-! ### 3. Curvature, Ricci, Scalar Curvature `R = -12`, Weyl Tensor, and Petrov Type N -/

private theorem hasFDerivAt_waveGamma {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ∞ f (x 0)) (hf0 : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0) :
    HasFDerivAt (waveGamma f)
      (((x 3)⁻¹ ^ 2 • coordProj 3).smulRight gammaBase0 +
        ((deriv f (x 0) / x 3) • coordProj 0 - (f (x 0) / (x 3) ^ 2) • coordProj 3).smulRight
          gammaBase1 +
        ((deriv (deriv f) (x 0) / 2) • coordProj 0).smulRight gammaBase2 +
        (((deriv (deriv f) (x 0) * f (x 0) - (deriv f (x 0)) ^ 2) / (2 * f (x 0) ^ 2)) •
          coordProj 0).smulRight gammaBase3) x := by
  have hfd : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hf'd : DifferentiableAt ℝ (deriv f) (x 0) :=
    (hf.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  have hf0x : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y 0)) (deriv f (x 0) • coordProj 0) x :=
    hfd.hasDerivAt.comp_hasFDerivAt x (coordProj 0).hasFDerivAt
  have hf'0x : HasFDerivAt (fun y : Fin 4 → ℝ ↦ deriv f (y 0))
      (deriv (deriv f) (x 0) • coordProj 0) x :=
    (hf'd.hasDerivAt.comp_hasFDerivAt x (coordProj 0).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hx3_pos_inv : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (y 3)⁻¹)
      ((-(x 3)⁻¹ ^ 2) • coordProj 3) x := by
    refine ((hasDerivAt_inv hx3).comp_hasFDerivAt x (coordProj 3).hasFDerivAt).congr_fderiv ?_
    ext z
    simp [coordProj_apply]
  have hx3_inv : HasFDerivAt (fun y : Fin 4 → ℝ ↦ -(y 3)⁻¹)
      ((x 3)⁻¹ ^ 2 • coordProj 3) x := by
    refine hx3_pos_inv.neg.congr_fderiv ?_
    ext z; simp
  have hc1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y 0) / y 3)
      ((deriv f (x 0) / x 3) • coordProj 0 - (f (x 0) / (x 3) ^ 2) • coordProj 3) x := by
    have hd := hf0x.mul hx3_pos_inv
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      (div_eq_mul_inv (f (y 0)) (y 3)).symm)).congr_fderiv ?_
    ext z
    simp [coordProj_apply]
    field_simp [hx3]
    ring
  have hc2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ deriv f (y 0) / 2)
      ((deriv (deriv f) (x 0) / 2) • coordProj 0) x := by
    have hd := hf'0x.const_mul (2 : ℝ)⁻¹
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)).congr_fderiv ?_
    ext z
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    ring
  have hc3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ deriv f (y 0) / (2 * f (y 0)))
      (((deriv (deriv f) (x 0) * f (x 0) - (deriv f (x 0)) ^ 2) / (2 * f (x 0) ^ 2)) •
        coordProj 0) x := by
    have hinv : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (2 * f (y 0))⁻¹)
        ((-((2 * f (x 0)) ^ 2)⁻¹ * (2 * deriv f (x 0))) • coordProj 0) x := by
      have h2f : HasFDerivAt (fun y : Fin 4 → ℝ ↦ 2 * f (y 0))
          ((2 * deriv f (x 0)) • coordProj 0) x :=
        (hf0x.const_mul 2).congr_fderiv (by ext z; simp [coordProj_apply]; ring)
      refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero hf0)).comp_hasFDerivAt x h2f).congr_fderiv ?_
      ext z
      simp [coordProj_apply]
      ring
    have hd := hf'0x.mul hinv
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      (div_eq_mul_inv (deriv f (y 0)) (2 * f (y 0))).symm)).congr_fderiv ?_
    ext z
    simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]
    field_simp [hf0]
    ring
  exact (((hx3_inv.smul_const gammaBase0).add (hc1.smul_const gammaBase1)).add
    (hc2.smul_const gammaBase2)).add (hc3.smul_const gammaBase3)

private theorem fderiv_waveGamma_apply {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ∞ f (x 0)) (hf0 : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0)
    (a w c : Fin 4 → ℝ) :
    fderiv ℝ (waveGamma f) x a w c =
      ![a 3 * (w 0 * c 3 + w 3 * c 0) / (x 3) ^ 2,
        a 3 * (w 1 * c 3 + w 3 * c 1) / (x 3) ^ 2 -
          (deriv (deriv f) (x 0) / 2) * a 0 * (w 2 * c 2),
        ((deriv (deriv f) (x 0) * f (x 0) - (deriv f (x 0)) ^ 2) / (2 * f (x 0) ^ 2)) *
            a 0 * (w 0 * c 2 + w 2 * c 0) +
          a 3 * (w 2 * c 3 + w 3 * c 2) / (x 3) ^ 2,
        -a 3 * (w 0 * c 1 + w 1 * c 0 - w 3 * c 3) / (x 3) ^ 2 +
          (deriv f (x 0) * a 0 * x 3 - f (x 0) * a 3) / (x 3) ^ 2 * (w 2 * c 2)] := by
  rw [(hasFDerivAt_waveGamma hf hf0 hx3).fderiv]
  funext i
  fin_cases i <;>
    simp [gammaBase0, gammaBase1, gammaBase2, gammaBase3, mkBilinCLM] <;>
    field_simp [hf0, hx3] <;>
    ring

/-- Auxiliary wave-profile curvature direction `(0, -f(x⁰) w₂, w₀, 0)` on `TangentSpace` at `x`. -/
@[expose] def waveCurvDir {U : Opens (Fin 4 → ℝ)} (f : ℝ → ℝ) (x : U)
    (w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  ![0, -(f ((x : Fin 4 → ℝ) 0) * w 2), w 0, 0]

/-- Explicit curvature endomorphism `R(a, c) w` of `waveMetric U f`. When `Q(x⁰) = 0` this
reduces to constant sectional curvature `-1` (`AdS₄`); when `Q(x⁰) ≠ 0` the sole additional
term is the rank-1 wave contribution proportional to `Q(x⁰)`. -/
theorem curvatureTensor_waveMetric_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (a c w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (waveMetric U f hf hf_pos hx3).leviCivitaConnection.curvatureTensor x a c w =
      -(waveMetric U f hf hf_pos hx3 x c w • a -
          waveMetric U f hf hf_pos hx3 x a w • c) +
        (waveProfileQ f ((x : Fin 4 → ℝ) 0) * (a 0 * c 2 - a 2 * c 0)) •
          waveCurvDir f x w := by
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos x.1 x.2).ne'
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 x.1 x.2
  rw [(waveMetric U f hf hf_pos hx3).curvatureTensor_ofOpen_eq
    (fun y u₁ u₂ ↦ waveMetric_eq_waveBilin U f hf hf_pos hx3 y u₁ u₂)
    (fun y _ u v ↦ waveGamma_symm f y u v)
    (fun y hy u v z ↦ waveGamma_compat (hf y hy) (hf_pos y hy).ne' (hx3 y hy) u v z)
    x a c w]
  rw [waveMetric_tangent_apply, waveMetric_tangent_apply,
    fderiv_waveGamma_apply (hf x.1 x.2) hfp hx3p a w c,
    fderiv_waveGamma_apply (hf x.1 x.2) hfp hx3p c w a]
  let a' : Fin 4 → ℝ := a
  let c' : Fin 4 → ℝ := c
  let w' : Fin 4 → ℝ := w
  have hg1 : waveGamma f (x : Fin 4 → ℝ) (waveGamma f (x : Fin 4 → ℝ) w c) a =
      waveGamma f (x : Fin 4 → ℝ) (waveGamma f (x : Fin 4 → ℝ) w' c') a' := rfl
  have hg2 : waveGamma f (x : Fin 4 → ℝ) (waveGamma f (x : Fin 4 → ℝ) w a) c =
      waveGamma f (x : Fin 4 → ℝ) (waveGamma f (x : Fin 4 → ℝ) w' a') c' := rfl
  have hadd (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (i : Fin 4) : (u + v) i = u i + v i := rfl
  have hsub (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (i : Fin 4) : (u - v) i = u i - v i := rfl
  have hneg (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (i : Fin 4) : (-u) i = -u i := rfl
  have hsmul (r : ℝ) (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (i : Fin 4) :
      (r • u) i = r * u i := rfl
  rw [hg1, hg2]
  simp only [waveGamma_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  funext i
  rw [hadd, hneg, hsub, hsmul, hsmul, hsmul]
  fin_cases i <;>
    simp [waveCurvDir, a', c', w', waveProfileQ_def] <;>
    field_simp [hfp, hx3p] <;>
    ring

/-- Explicit Riemann 4-tensor `g(R(a, c) w, z)` of `waveMetric U f` (Lee's sign convention,
opposite in overall sign to the paper's `R_{ijkl}`). -/
theorem riemannTensor_waveMetric_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    riemannTensor (waveMetric U f hf hf_pos hx3)
        (waveMetric U f hf hf_pos hx3).leviCivitaConnection x a c w z =
      -(waveMetric U f hf hf_pos hx3 x c w * waveMetric U f hf hf_pos hx3 x a z -
          waveMetric U f hf hf_pos hx3 x a w * waveMetric U f hf hf_pos hx3 x c z) +
        (waveProfileQ f ((x : Fin 4 → ℝ) 0) * f ((x : Fin 4 → ℝ) 0) /
          ((x : Fin 4 → ℝ) 3) ^ 2) * (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) := by
  let g := waveMetric U f hf hf_pos hx3
  change riemannTensor g g.leviCivitaConnection x a c w z = _
  rw [riemannTensor_apply]
  dsimp only [g]
  rw [curvatureTensor_waveMetric_apply, map_add, map_neg, map_sub, map_smul, map_smul, map_smul]
  simp only [add_apply, neg_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [waveMetric_tangent_apply U f hf hf_pos hx3 x (waveCurvDir f x w) z]
  simp only [waveCurvDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def coordBasis {U : Opens (Fin 4 → ℝ)} (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Pi.basisFun ℝ (Fin 4)

private theorem coordBasis_apply {U : Opens (Fin 4 → ℝ)} (x : U) (k i : Fin 4) :
    coordBasis x k i = if i = k then 1 else 0 := by
  change ((Pi.basisFun ℝ (Fin 4) : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ)) k) i = _
  rw [Pi.basisFun_apply, Pi.single_apply]

private theorem waveMetric_basis_dual (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) (x : U) :
    let g := waveMetric U f hf hf_pos hx3
    let b := coordBasis x
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    d 0 = (((x : Fin 4 → ℝ) 3) ^ 2) • b 1 ∧
      d 1 = (((x : Fin 4 → ℝ) 3) ^ 2) • b 0 ∧
      d 2 = (((x : Fin 4 → ℝ) 3) ^ 2 / f ((x : Fin 4 → ℝ) 0)) • b 2 ∧
      d 3 = (((x : Fin 4 → ℝ) 3) ^ 2) • b 3 := by
  intro g b d
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos (x : Fin 4 → ℝ) x.2).ne'
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 (x : Fin 4 → ℝ) x.2
  let v : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x
    | 0 => (((x : Fin 4 → ℝ) 3) ^ 2) • b 1
    | 1 => (((x : Fin 4 → ℝ) 3) ^ 2) • b 0
    | 2 => (((x : Fin 4 → ℝ) 3) ^ 2 / f ((x : Fin 4 → ℝ) 0)) • b 2
    | 3 => (((x : Fin 4 → ℝ) 3) ^ 2) • b 3
  have hd : ⇑d = v := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g, b, v, waveMetric_tangent_apply, coordBasis_apply] <;>
      field_simp [hfp, hx3p]
  exact ⟨congrFun hd 0, congrFun hd 1, congrFun hd 2, congrFun hd 3⟩

/-- Ricci tensor `Ric(u, v) = -3 g(u, v) - Q(x⁰) u₀ v₀` of `waveMetric U f`. -/
theorem ricciTensor_waveMetric_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (waveMetric U f hf hf_pos hx3).leviCivitaConnection.ricciTensor x u v =
      -3 * waveMetric U f hf hf_pos hx3 x u v -
        waveProfileQ f ((x : Fin 4 → ℝ) 0) * (u 0 * v 0) := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := waveMetric_basis_dual U f hf hf_pos hx3 x
  rw [ricciTensor_eq_metricTrace_riemannTensor (waveMetric U f hf hf_pos hx3),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
      ((waveMetric U f hf hf_pos hx3).nondegenerate x) _ (coordBasis x),
    Fin.sum_univ_four, hd0, hd1, hd2, hd3]
  simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    riemannTensor_waveMetric_apply, waveMetric_tangent_apply, coordBasis_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos (x : Fin 4 → ℝ) x.2).ne'
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 (x : Fin 4 → ℝ) x.2
  field_simp [hfp, hx3p]
  ring

/-- Constant scalar curvature `R = -12` for every `waveMetric U f`. -/
theorem scalarCurvature_waveMetric_eq {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) (x : U) :
    (waveMetric U f hf hf_pos hx3).scalarCurvature
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection x = -12 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := waveMetric_basis_dual U f hf hf_pos hx3 x
  rw [(waveMetric U f hf hf_pos hx3).scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
      ((waveMetric U f hf hf_pos hx3).nondegenerate x) _ (coordBasis x),
    Fin.sum_univ_four, hd0, hd1, hd2, hd3]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_waveMetric_apply, waveMetric_tangent_apply, coordBasis_apply,
    Fin.reduceEq, Fin.isValue, ↓reduceIte]
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos (x : Fin 4 → ℝ) x.2).ne'
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 (x : Fin 4 → ℝ) x.2
  field_simp [hfp, hx3p]
  ring

/-- Schouten tensor `P(u, v) = -(1/2) g(u, v) - (1/2) Q(x⁰) u₀ v₀` of `waveMetric U f`. -/
theorem schoutenTensor_waveMetric_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schoutenTensor (waveMetric U f hf hf_pos hx3)
        (waveMetric U f hf hf_pos hx3).leviCivitaConnection x u v =
      -(1 / 2 : ℝ) * waveMetric U f hf hf_pos hx3 x u v -
        (1 / 2 : ℝ) * waveProfileQ f ((x : Fin 4 → ℝ) 0) * (u 0 * v 0) := by
  rw [schoutenTensor_apply,
    ricciTensor_waveMetric_apply, scalarCurvature_waveMetric_eq]
  have hrank : (Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : ℝ) = 4 := by
    change (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) = 4
    simp
  rw [hrank]
  ring

/-- Explicit Weyl tensor `W(a, c, w, z)` of `waveMetric U f` (Lee's sign convention, opposite in
overall sign to the coordinate Weyl components `C_{ijkl}`). -/
theorem weylTensor_waveMetric_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor (waveMetric U f hf hf_pos hx3)
        (waveMetric U f hf hf_pos hx3).leviCivitaConnection x a c w z =
      (waveProfileQ f ((x : Fin 4 → ℝ) 0) / (2 * ((x : Fin 4 → ℝ) 3) ^ 2)) *
        (f ((x : Fin 4 → ℝ) 0) * (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) -
          (a 0 * c 3 - a 3 * c 0) * (w 0 * z 3 - w 3 * z 0)) := by
  rw [weylTensor_apply, riemannTensor_waveMetric_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply, schoutenTensor_waveMetric_apply,
    waveMetric_tangent_apply]
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 (x : Fin 4 → ℝ) x.2
  field_simp [hx3p]
  ring

/-- **Petrov Type N & Conformal-Flatness Criterion**: `waveMetric U f` has Petrov type N at `x`
with repeated principal null direction `k = ∂₁` (`![0, 1, 0, 0]`) if and only if
`Q(x⁰) ≠ 0`; when `Q(x⁰) = 0`, the Weyl tensor vanishes identically (conformally flat). -/
theorem isPetrovTypeNAt_waveMetric_iff {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) (x : U) :
    (waveMetric U f hf hf_pos hx3).IsPetrovTypeNAt
        (waveMetric U f hf hf_pos hx3).leviCivitaConnection x ↔
      waveProfileQ f ((x : Fin 4 → ℝ) 0) ≠ 0 := by
  rw [(waveMetric U f hf hf_pos hx3).isPetrovTypeNAt_iff]
  constructor
  · rintro ⟨hW, _⟩ hQ
    apply hW
    ext a c w z
    rw [weylTensor_waveMetric_apply, hQ]
    simp
  · intro hQ
    let e0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := ![1, 0, 0, 0]
    let e1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := ![0, 1, 0, 0]
    let e3 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := ![0, 0, 0, 1]
    refine ⟨?_, e1, ?_, ?_, ?_⟩
    · intro hW
      have h0 : weylTensor (waveMetric U f hf hf_pos hx3)
          (waveMetric U f hf hf_pos hx3).leviCivitaConnection x e0 e3 e0 e3 = 0 := by
        rw [hW]
        rfl
      rw [weylTensor_waveMetric_apply] at h0
      simp only [e0, e3, Matrix.cons_val_zero, Matrix.cons_val, mul_zero, mul_one,
        sub_zero, zero_sub, mul_neg] at h0
      have hden : 2 * ((x : Fin 4 → ℝ) 3) ^ 2 ≠ 0 :=
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hx3 (x : Fin 4 → ℝ) x.2))
      have hdiv : -(waveProfileQ f ((x : Fin 4 → ℝ) 0) / (2 * ((x : Fin 4 → ℝ) 3) ^ 2)) = 0 := by
        linarith
      exact hQ ((div_eq_zero_iff.mp (neg_eq_zero.mp hdiv)).resolve_right hden)
    · intro h0
      have h1 := congrFun h0 1
      simp only [e1, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact one_ne_zero h1
    · simp only [waveMetric_apply, e1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · intro u v w
      rw [weylTensor_waveMetric_apply]
      simp only [e1, Matrix.cons_val_zero, Matrix.cons_val]
      ring

/-! ### 4. Universal Killing Vector Fields and Fourth-Generator Criterion -/

/-- First universal Killing vector field `X₀ = ∂₁` (`![0, 1, 0, 0]`). -/
@[expose] def waveKillingX₀ (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- Second universal Killing vector field `X₁ = ∂₂` (`![0, 0, 1, 0]`). -/
@[expose] def waveKillingX₁ (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 1, 0]

/-- Third universal Killing vector field `X₂ = 2 x¹ ∂₁ + x² ∂₂ + x³ ∂₃`. -/
@[expose] def waveKillingX₂ (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 2 * x 1, x 2, x 3]

private def waveKillingX₂CLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := waveKillingX₂
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp [waveKillingX₂]; ring
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp [waveKillingX₂]; ring }

theorem isKillingField_waveKillingX₀ (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    (waveMetric U f hf hf_pos hx3).IsKillingField
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection
      (openVectorField U waveKillingX₀) := by
  rw [(waveMetric U f hf hf_pos hx3).isKillingField_openVectorField_iff (Y := waveKillingX₀)
    (fun _ _ _ ↦ by rw [waveMetric_apply, waveBilin_apply]) (fun _ _ ↦ differentiableAt_const _)]
  intro x hx u v
  have hfd : fderiv ℝ waveKillingX₀ x = 0 := by
    change fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![0, 1, 0, 0] : Fin 4 → ℝ)) x = 0
    rw [fderiv_const_apply]
  rw [fderiv_waveBilin_apply (hf x hx) (hx3 x hx), hfd]
  simp [waveKillingX₀]

theorem isKillingField_waveKillingX₁ (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    (waveMetric U f hf hf_pos hx3).IsKillingField
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection
      (openVectorField U waveKillingX₁) := by
  rw [(waveMetric U f hf hf_pos hx3).isKillingField_openVectorField_iff (Y := waveKillingX₁)
    (fun _ _ _ ↦ by rw [waveMetric_apply, waveBilin_apply]) (fun _ _ ↦ differentiableAt_const _)]
  intro x hx u v
  have hfd : fderiv ℝ waveKillingX₁ x = 0 := by
    change fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ)) x = 0
    rw [fderiv_const_apply]
  rw [fderiv_waveBilin_apply (hf x hx) (hx3 x hx), hfd]
  simp [waveKillingX₁]

theorem isKillingField_waveKillingX₂ (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    (waveMetric U f hf hf_pos hx3).IsKillingField
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection
      (openVectorField U waveKillingX₂) := by
  rw [(waveMetric U f hf hf_pos hx3).isKillingField_openVectorField_iff (Y := waveKillingX₂)
    (fun _ _ _ ↦ by rw [waveMetric_apply, waveBilin_apply])
    (fun _ _ ↦ waveKillingX₂CLM.differentiableAt)]
  intro x hx u v
  have hfd : fderiv ℝ waveKillingX₂ x = waveKillingX₂CLM := waveKillingX₂CLM.hasFDerivAt.fderiv
  rw [fderiv_waveBilin_apply (hf x hx) (hx3 x hx), hfd]
  simp only [waveBilin_apply, waveKillingX₂CLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, waveKillingX₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hx3 x hx]
  ring

private def waveKillingX₃DerivCLM (d₀ a₁ a₂ d₃ a₃ x₃ : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![d₀ * u 0, 2 * a₁ * x₃ * u 3, a₂ * u 2, d₃ * x₃ * u 0 + a₃ * u 3]
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring }

/-- Fourth Killing vector field criterion for the Shapovalov type II ansatz
`X₃(x) = (a₀(x⁰), a₁ (x³)², a₂ x², a₃(x⁰) x³)`. -/
theorem isKillingField_waveMetric_ansatz (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (a₀ a₃ : ℝ → ℝ) (a₁ a₂ : ℝ)
    (ha₀ : ∀ x ∈ U, DifferentiableAt ℝ a₀ (x 0))
    (ha₃ : ∀ x ∈ U, DifferentiableAt ℝ a₃ (x 0))
    (heq₁ : ∀ x ∈ U, deriv a₀ (x 0) = 2 * a₃ (x 0))
    (heq₂ : ∀ x ∈ U, 2 * a₁ + deriv a₃ (x 0) = 0)
    (heq₃ : ∀ x ∈ U, a₀ (x 0) * deriv f (x 0) + 2 * (a₂ - a₃ (x 0)) * f (x 0) = 0) :
    (waveMetric U f hf hf_pos hx3).IsKillingField
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection
      (openVectorField U fun x ↦ ![a₀ (x 0), a₁ * (x 3) ^ 2, a₂ * x 2, a₃ (x 0) * x 3]) := by
  let X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun x ↦ ![a₀ (x 0), a₁ * (x 3) ^ 2, a₂ * x 2, a₃ (x 0) * x 3]
  have hX₃ : ∀ x ∈ U, HasFDerivAt X₃
      (waveKillingX₃DerivCLM (deriv a₀ (x 0)) a₁ a₂ (deriv a₃ (x 0)) (a₃ (x 0)) (x 3)) x := by
    intro x hx
    have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ a₀ (y 0)) (deriv a₀ (x 0) • coordProj 0) x :=
      (ha₀ x hx).hasDerivAt.comp_hasFDerivAt x (coordProj 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ a₁ * (y 3) ^ 2)
        (a₁ • ((2 * x 3) • coordProj 3)) x := by
      simpa [Nat.add_one_sub_one] using
        ((hasDerivAt_pow 2 (x 3)).comp_hasFDerivAt x (coordProj 3).hasFDerivAt).const_mul a₁
    have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ a₂ * y 2) (a₂ • coordProj 2) x := by
      simpa using (coordProj 2).hasFDerivAt.const_mul a₂
    have h3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ a₃ (y 0) * y 3)
        (x 3 • (deriv a₃ (x 0) • coordProj 0) + a₃ (x 0) • coordProj 3) x := by
      refine (((ha₃ x hx).hasDerivAt.comp_hasFDerivAt x (coordProj 0).hasFDerivAt).mul
        (coordProj 3).hasFDerivAt).congr_fderiv ?_
      ext u
      simp [coordProj_apply]
      ring
    have hsum := (((h0.smul_const (![1, 0, 0, 0] : Fin 4 → ℝ)).add
        (h1.smul_const ![0, 1, 0, 0])).add
        (h2.smul_const ![0, 0, 1, 0])).add
        (h3.smul_const ![0, 0, 0, 1])
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · funext i; fin_cases i <;> simp [X₃]
    · ext u i
      fin_cases i <;> simp [waveKillingX₃DerivCLM, coordProj_apply] <;> ring
  rw [(waveMetric U f hf hf_pos hx3).isKillingField_openVectorField_iff (Y := X₃)
    (fun _ _ _ ↦ by rw [waveMetric_apply, waveBilin_apply])
    (fun x hx ↦ (hX₃ x hx).differentiableAt)]
  intro x hx u v
  rw [fderiv_waveBilin_apply (hf x hx) (hx3 x hx), (hX₃ x hx).fderiv]
  simp only [waveBilin_apply, X₃, waveKillingX₃DerivCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := heq₁ x hx
  have h2 := heq₂ x hx
  have h3 := heq₃ x hx
  have hx3p : x 3 ≠ 0 := hx3 x hx
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hx3p)
  field_simp [hx3p]
  linear_combination (u 0 * v 1 + u 1 * v 0) * x 3 * h1 +
    (u 0 * v 3 + u 3 * v 0) * (x 3) ^ 2 * h2 + (u 2 * v 2) * x 3 * h3

/-! ### 5. Starobinsky $R^2$ Field Equations with Pure Radiation -/

/-- Null pure-radiation wave vector `L^k = (0, L¹(x), 0, 0)`. -/
def waveNullWaveVector (L₁ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, L₁ x, 0, 0]

theorem waveNullWaveVector_def (L₁ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    waveNullWaveVector L₁ x = ![0, L₁ x, 0, 0] := by rw [waveNullWaveVector]

@[simp] theorem waveNullWaveVector_apply (L₁ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    waveNullWaveVector L₁ x = ![0, L₁ x, 0, 0] := by rw [waveNullWaveVector]

/-- The pure-radiation wave vector `waveNullWaveVector L₁` is null with respect to
`waveMetric U f`. -/
theorem waveMetric_waveNullWaveVector_self (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (L₁ : (Fin 4 → ℝ) → ℝ) (x : U) :
    waveMetric U f hf hf_pos hx3 x
      (openVectorField U (waveNullWaveVector L₁) x)
      (openVectorField U (waveNullWaveVector L₁) x) = 0 := by
  simp [waveMetric_apply, waveNullWaveVector]

/-- Covariant wave covector `L_k = g_{kl} L^l = (L¹ / (x³)², 0, 0, 0)`, i.e., `L¹ = (x³)² L₀`. -/
theorem waveMetric_waveNullWaveVector_covector (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (L₁ : (Fin 4 → ℝ) → ℝ) (x : U) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    waveMetric U f hf hf_pos hx3 x (openVectorField U (waveNullWaveVector L₁) x) v =
      (L₁ (x : Fin 4 → ℝ) / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0 := by
  rw [waveMetric_tangent_apply]
  simp only [openVectorField_apply, waveNullWaveVector, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, add_zero]
  ring

/-- **Unified Starobinsky $R^2$ pure-radiation field equation equivalence**: on a nonempty chart
`U`, `waveMetric U f` solves the Starobinsky $R^2$ field equations with arbitrary null pure
radiation `(ε, L)` (`g(L, L) = 0`) if and only if `Λ = 3`, every non-degenerate source point
(`κ ≠ 0`, `ε(y) ≠ 0`) forces `L^k = (0, L¹, 0, 0)` and `L_k = (L¹ / (y³)², 0, 0, 0)`, and
`κ² ε(y) (L¹(y))² = -Q(y⁰) (1 - 24 γ) (y³)⁴` everywhere on `U`. -/
theorem isR2FieldEq_waveMetric_pureRadiation_iff {U : Opens (Fin 4 → ℝ)}
    (hU : (U : Set (Fin 4 → ℝ)).Nonempty) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (Λ γ κ : ℝ) (ε : U → ℝ)
    {L : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    (hnull : ∀ y : U, waveMetric U f hf hf_pos hx3 y (L y) (L y) = 0) :
    let g := waveMetric U f hf hf_pos hx3
    g.IsR2FieldEq Λ γ κ (g.pureRadiationTensor ε L) ↔
      Λ = 3 ∧
        ∀ y : U,
          (κ ≠ 0 → ε y ≠ 0 →
            (L y) 0 = 0 ∧ (L y) 2 = 0 ∧ (L y) 3 = 0 ∧
            ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y,
              g y (L y) v = ((L y) 1 / ((y : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          κ ^ 2 * ε y * ((L y) 1) ^ 2 =
            -waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ) * ((y : Fin 4 → ℝ) 3) ^ 4 := by
  intro g
  dsimp only [g]
  have : Nonempty U := hU.to_subtype
  have hR : ∀ y : U,
      (waveMetric U f hf hf_pos hx3).scalarCurvature
        (waveMetric U f hf hf_pos hx3).leviCivitaConnection y = -12 := fun y ↦
    scalarCurvature_waveMetric_eq hf hf_pos hx3 y
  have hstar_apply : ∀ (y : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y),
      (waveMetric U f hf hf_pos hx3).starobinskyTensor Λ γ y u v =
        -(Λ - 3) * waveMetric U f hf hf_pos hx3 y u v -
          (1 - 24 * γ) * waveProfileQ f ((y : Fin 4 → ℝ) 0) * (u 0 * v 0) := by
    intro y u v
    rw [(waveMetric U f hf hf_pos hx3).starobinskyTensor_eq_of_scalarCurvature_eq_const
      Λ γ (-12) hR y]
    simp only [sub_apply, smul_apply, ContMDiffNondegenerateMetric.ricciCLM_apply,
      ricciTensor_waveMetric_apply, smul_eq_mul]
    ring
  have hrad_apply : ∀ (y : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y),
      ((κ ^ 2) • (waveMetric U f hf hf_pos hx3).pureRadiationTensor ε L y) u v =
        κ ^ 2 * ε y * (waveMetric U f hf hf_pos hx3 y (L y) u *
          waveMetric U f hf hf_pos hx3 y (L y) v) := by
    intro y u v
    simp only [smul_apply, ContMDiffNondegenerateMetric.pureRadiationTensor_apply, smul_eq_mul]
    ring
  rw [(waveMetric U f hf hf_pos hx3).isR2FieldEq_iff]
  constructor
  · intro heq
    have hΛ : Λ = 3 := by
      have h := (waveMetric U f hf hf_pos hx3).eq_neg_div_four_of_isR2FieldEq_pureRadiation
        (Module.finrank_fin_fun ℝ) hR hnull
        ((waveMetric U f hf hf_pos hx3).isR2FieldEq_iff _ _ _ _ |>.mpr heq)
      linarith
    refine ⟨hΛ, fun y ↦ ⟨fun hκ hε ↦ ?_, ?_⟩⟩
    · have hx3p : (y : Fin 4 → ℝ) 3 ≠ 0 := hx3 y.1 y.2
      have hfp : f ((y : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos y.1 y.2).ne'
      have hx3_2 : ((y : Fin 4 → ℝ) 3) ^ 2 ≠ 0 := pow_ne_zero 2 hx3p
      have hL0 : (L y) 0 = 0 := by
        let e₁ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := ![0, 1, 0, 0]
        have h11 := congrArg (fun B ↦ B e₁ e₁) (heq y)
        rw [hstar_apply, hrad_apply, hΛ] at h11
        simp_rw [waveMetric_tangent_apply] at h11
        simp only [e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_self, neg_zero, zero_mul, mul_zero, mul_one, add_zero] at h11
        have h1 := (mul_eq_zero.mp h11.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hε)
        exact (div_eq_zero_iff.mp (mul_self_eq_zero.mp h1)).resolve_right hx3_2
      have hL2 : (L y) 2 = 0 := by
        let e₂ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := ![0, 0, 1, 0]
        have h22 := congrArg (fun B ↦ B e₂ e₂) (heq y)
        rw [hstar_apply, hrad_apply, hΛ] at h22
        simp_rw [waveMetric_tangent_apply] at h22
        simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_self, neg_zero, zero_mul, mul_zero, mul_one, zero_add, add_zero] at h22
        have h2 := (mul_eq_zero.mp h22.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hε)
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (mul_self_eq_zero.mp h2)).resolve_right
          hx3_2)).resolve_left hfp
      have hL3 : (L y) 3 = 0 := by
        let e₃ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := ![0, 0, 0, 1]
        have h33 := congrArg (fun B ↦ B e₃ e₃) (heq y)
        rw [hstar_apply, hrad_apply, hΛ] at h33
        simp_rw [waveMetric_tangent_apply] at h33
        simp only [e₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_self, neg_zero, zero_mul, mul_zero, mul_one, zero_add, add_zero] at h33
        have h3 := (mul_eq_zero.mp h33.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hε)
        exact (div_eq_zero_iff.mp (mul_self_eq_zero.mp h3)).resolve_right hx3_2
      refine ⟨hL0, hL2, hL3, fun v ↦ ?_⟩
      rw [waveMetric_tangent_apply, hL0, hL2, hL3]
      ring
    · let e₀ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := ![1, 0, 0, 0]
      have h00 := congrArg (fun B ↦ B e₀ e₀) (heq y)
      rw [hstar_apply, hrad_apply, hΛ] at h00
      simp_rw [waveMetric_tangent_apply] at h00
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_self, neg_zero, zero_mul, zero_sub, mul_zero, mul_one, zero_add, add_zero] at h00
      have hx3p : (y : Fin 4 → ℝ) 3 ≠ 0 := hx3 y.1 y.2
      have h00' : -((1 - 24 * γ) * waveProfileQ f ((y : Fin 4 → ℝ) 0)) *
          ((y : Fin 4 → ℝ) 3) ^ 4 = κ ^ 2 * ε y * ((L y) 1) ^ 2 := by
        rw [h00]
        field_simp [hx3p]
      linarith
  · rintro ⟨hΛ, hrad⟩ y
    obtain ⟨hvec, hbal⟩ := hrad y
    ext u v
    rw [hstar_apply, hrad_apply, hΛ]
    have hx3p : (y : Fin 4 → ℝ) 3 ≠ 0 := hx3 y.1 y.2
    have hx3_4 : ((y : Fin 4 → ℝ) 3) ^ 4 ≠ 0 := pow_ne_zero 4 hx3p
    by_cases hκ : κ = 0
    · subst hκ
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hbal ⊢
      have hq : waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ) = 0 := by
        have h' : (waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ)) *
            ((y : Fin 4 → ℝ) 3) ^ 4 = 0 := by linarith
        exact (mul_eq_zero.mp h').resolve_right hx3_4
      have hterm : (1 - 24 * γ) * waveProfileQ f ((y : Fin 4 → ℝ) 0) = 0 := by linarith
      rw [hterm]
      ring
    · by_cases hε : ε y = 0
      · simp only [hε, mul_zero, zero_mul] at hbal ⊢
        have hq : waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ) = 0 := by
          have h' : (waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ)) *
              ((y : Fin 4 → ℝ) 3) ^ 4 = 0 := by linarith
          exact (mul_eq_zero.mp h').resolve_right hx3_4
        have hterm : (1 - 24 * γ) * waveProfileQ f ((y : Fin 4 → ℝ) 0) = 0 := by linarith
        rw [hterm]
        ring
      · obtain ⟨_, _, _, hcov⟩ := hvec hκ hε
        rw [hcov u, hcov v]
        have heq : κ ^ 2 * ε y * (((L y) 1 / ((y : Fin 4 → ℝ) 3) ^ 2 * u 0) *
            ((L y) 1 / ((y : Fin 4 → ℝ) 3) ^ 2 * v 0)) =
            (κ ^ 2 * ε y * ((L y) 1) ^ 2) / ((y : Fin 4 → ℝ) 3) ^ 4 * (u 0 * v 0) := by
          ring
        rw [heq, hbal]
        field_simp [hx3_4]
        ring

/-- **Wave-vector and covector deduction for Starobinsky $R^2$ pure radiation**:
given an arbitrary null vector field `L` solving `IsR2FieldEq` on `waveMetric U f`, `Λ = 3` and
at every non-degenerate point `y : U` (`κ ≠ 0`, `ε y ≠ 0`) `L` takes the form `L^k = (0, L¹, 0, 0)`
and `L_k = (L₀, 0, 0, 0)` with `L¹ = (y³)² L₀`. -/
theorem waveMetric_pureRadiation_deduction {U : Opens (Fin 4 → ℝ)}
    (hU : (U : Set (Fin 4 → ℝ)).Nonempty) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {Λ γ κ : ℝ} {ε : U → ℝ}
    {L : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    (hnull : ∀ y : U, waveMetric U f hf hf_pos hx3 y (L y) (L y) = 0)
    (hsol : (waveMetric U f hf hf_pos hx3).IsR2FieldEq Λ γ κ
      ((waveMetric U f hf hf_pos hx3).pureRadiationTensor ε L)) :
    Λ = 3 ∧
      ∀ y : U,
        (κ ≠ 0 → ε y ≠ 0 →
          L y = (![0, (L y) 1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) ∧
          (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y,
            waveMetric U f hf hf_pos hx3 y (L y) v =
              ((L y) 1 / ((y : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          (L y) 1 = ((y : Fin 4 → ℝ) 3) ^ 2 *
            waveMetric U f hf hf_pos hx3 y (L y) ![1, 0, 0, 0]) ∧
        κ ^ 2 * ε y * ((L y) 1) ^ 2 =
          -waveProfileQ f ((y : Fin 4 → ℝ) 0) * (1 - 24 * γ) * ((y : Fin 4 → ℝ) 3) ^ 4 := by
  obtain ⟨hΛ, hrad⟩ :=
    (isR2FieldEq_waveMetric_pureRadiation_iff hU f hf hf_pos hx3 Λ γ κ ε hnull).mp hsol
  refine ⟨hΛ, fun y ↦ ⟨fun hκ hε ↦ ?_, (hrad y).2⟩⟩
  obtain ⟨hL0, hL2, hL3, hcov⟩ := (hrad y).1 hκ hε
  refine ⟨?_, hcov, ?_⟩
  · funext i
    fin_cases i <;> simp [hL0, hL2, hL3]
  · rw [hcov ![1, 0, 0, 0]]
    simp only [Matrix.cons_val_zero, mul_one]
    have hx3p : (y : Fin 4 → ℝ) 3 ≠ 0 := hx3 y.1 y.2
    field_simp [hx3p]

/-! ### 6. Separated Hamilton–Jacobi & Eikonal Equations and Geodesic Theorem -/

/-- Explicit coordinates of the Lorentzian gradient `lorentzGrad g (S ∘ Subtype.val) x` for
`waveMetric U f`. -/
theorem lorentzGrad_waveMetric_open_apply {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (S : (Fin 4 → ℝ) → ℝ) (x : U) :
    let p : Fin 4 → ℝ := x.1
    lorentzGrad (waveMetric U f hf hf_pos hx3) (fun y : U ↦ S (y : Fin 4 → ℝ)) x =
      (![(p 3) ^ 2 * fderiv ℝ S p ![0, 1, 0, 0],
        (p 3) ^ 2 * fderiv ℝ S p ![1, 0, 0, 0],
        ((p 3) ^ 2 / f (p 0)) * fderiv ℝ S p ![0, 0, 1, 0],
        (p 3) ^ 2 * fderiv ℝ S p ![0, 0, 0, 1]] : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := by
  intro p
  symm
  let w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    ![(p 3) ^ 2 * fderiv ℝ S p ![0, 1, 0, 0],
      (p 3) ^ 2 * fderiv ℝ S p ![1, 0, 0, 0],
      ((p 3) ^ 2 / f (p 0)) * fderiv ℝ S p ![0, 0, 1, 0],
      (p 3) ^ 2 * fderiv ℝ S p ![0, 0, 0, 1]]
  change w = _
  refine ((waveMetric U f hf hf_pos hx3).eq_lorentzGrad_open_iff S x w).mpr fun v ↦ ?_
  have hfp : f (p 0) ≠ 0 := (hf_pos p x.2).ne'
  have hx3p : p 3 ≠ 0 := hx3 p x.2
  let v' : Fin 4 → ℝ := v
  have hv : v' = v' 0 • ![1, 0, 0, 0] + v' 1 • ![0, 1, 0, 0] +
      v' 2 • ![0, 0, 1, 0] + v' 3 • ![0, 0, 0, 1] := by
    funext i
    fin_cases i <;> simp [v']
  rw [waveMetric_tangent_apply]
  change _ = fderiv ℝ S p v'
  rw [hv]
  simp only [w, v', map_add, map_smul, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [p] at hfp hx3p ⊢
  field_simp [hfp, hx3p]
  ring

/-- Eikonal norm `g(∇S, ∇S) = (x³)² (2 ∂₀S ∂₁S + (∂₂S)² / f(x⁰) + (∂₃S)²)` on `waveMetric U f`. -/
theorem eikonalNorm_waveMetric_eq {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (S : (Fin 4 → ℝ) → ℝ) (x : U) :
    let p : Fin 4 → ℝ := x.1
    (waveMetric U f hf hf_pos hx3).eikonalNorm (fun y : U ↦ S (y : Fin 4 → ℝ)) x =
      (p 3) ^ 2 *
        (2 * fderiv ℝ S p ![1, 0, 0, 0] * fderiv ℝ S p ![0, 1, 0, 0] +
          (fderiv ℝ S p ![0, 0, 1, 0]) ^ 2 / f (p 0) +
          (fderiv ℝ S p ![0, 0, 0, 1]) ^ 2) := by
  intro p
  rw [(waveMetric U f hf hf_pos hx3).eikonalNorm_def, lorentzGrad_waveMetric_open_apply]
  simp only [waveMetric_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfp : f (p 0) ≠ 0 := (hf_pos p x.2).ne'
  have hx3p : p 3 ≠ 0 := hx3 p x.2
  dsimp only [p]
  field_simp [hfp, hx3p]
  ring

/-- Inverse-metric coordinate identity `g(∇S, ∇S) = ∑ i j, g^{ij} ∂_i S ∂_j S` using
`waveInvMatrix f x`. -/
theorem eikonalNorm_waveMetric_eq_sum_waveInvMatrix {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (S : (Fin 4 → ℝ) → ℝ) (x : U) :
    let p : Fin 4 → ℝ := x.1
    (waveMetric U f hf hf_pos hx3).eikonalNorm (fun y : U ↦ S (y : Fin 4 → ℝ)) x =
      ∑ i : Fin 4, ∑ j : Fin 4,
        waveInvMatrix f p i j * fderiv ℝ S p (Pi.single i 1) * fderiv ℝ S p (Pi.single j 1) := by
  intro p
  rw [eikonalNorm_waveMetric_eq]
  have he0 : (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  have he1 : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) = ![0, 1, 0, 0] := by
    ext i; fin_cases i <;> rfl
  have he2 : (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) = ![0, 0, 1, 0] := by
    ext i; fin_cases i <;> rfl
  have he3 : (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;> rfl
  simp only [Fin.sum_univ_four, he0, he1, he2, he3]
  have h01 : waveInvMatrix f p 0 1 = p 3 ^ 2 := rfl
  have h10 : waveInvMatrix f p 1 0 = p 3 ^ 2 := rfl
  have h22 : waveInvMatrix f p 2 2 = p 3 ^ 2 / f (p 0) := rfl
  have h33 : waveInvMatrix f p 3 3 = p 3 ^ 2 := rfl
  have h00 : waveInvMatrix f p 0 0 = 0 := rfl
  have h02 : waveInvMatrix f p 0 2 = 0 := rfl
  have h03 : waveInvMatrix f p 0 3 = 0 := rfl
  have h11 : waveInvMatrix f p 1 1 = 0 := rfl
  have h12 : waveInvMatrix f p 1 2 = 0 := rfl
  have h13 : waveInvMatrix f p 1 3 = 0 := rfl
  have h20 : waveInvMatrix f p 2 0 = 0 := rfl
  have h21 : waveInvMatrix f p 2 1 = 0 := rfl
  have h23 : waveInvMatrix f p 2 3 = 0 := rfl
  have h30 : waveInvMatrix f p 3 0 = 0 := rfl
  have h31 : waveInvMatrix f p 3 1 = 0 := rfl
  have h32 : waveInvMatrix f p 3 2 = 0 := rfl
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  ring

/-- **Complete separation of variables for the Hamilton–Jacobi equation** (`g(∇S, ∇S) = m²`):
any separated action `S(x) = S₀(x⁰) + lam₁ x¹ + lam₂ x² + S₃(x³) + F₀` with `lam₁ ≠ 0`,
`S₀'(x⁰) = (lam₃ - lam₂² / f(x⁰)) / (2 lam₁)`, and `(S₃'(x³))² = m² / (x³)² - lam₃` satisfies
`g.eikonalNorm S x = m²`. -/
theorem eikonalNorm_waveMetric_separated_hj {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (S₀ S₃ : ℝ → ℝ) (lam₁ lam₂ lam₃ F₀ m : ℝ) (hlam₁ : lam₁ ≠ 0)
    (x : U) (hS₀ : DifferentiableAt ℝ S₀ ((x : Fin 4 → ℝ) 0))
    (hS₃ : DifferentiableAt ℝ S₃ ((x : Fin 4 → ℝ) 3))
    (hode₀ : deriv S₀ ((x : Fin 4 → ℝ) 0) =
      (lam₃ - lam₂ ^ 2 / f ((x : Fin 4 → ℝ) 0)) / (2 * lam₁))
    (hode₃ : (deriv S₃ ((x : Fin 4 → ℝ) 3)) ^ 2 =
      m ^ 2 / ((x : Fin 4 → ℝ) 3) ^ 2 - lam₃) :
    let S : (Fin 4 → ℝ) → ℝ := fun y ↦ S₀ (y 0) + lam₁ * y 1 + lam₂ * y 2 + S₃ (y 3) + F₀
    (waveMetric U f hf hf_pos hx3).eikonalNorm (fun y : U ↦ S (y : Fin 4 → ℝ)) x = m ^ 2 := by
  intro S
  let p : Fin 4 → ℝ := x.1
  have hS : HasFDerivAt S
      (deriv S₀ (p 0) • coordProj 0 + lam₁ • coordProj 1 + lam₂ • coordProj 2 +
        deriv S₃ (p 3) • coordProj 3) p := by
    have d0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ S₀ (y 0)) (deriv S₀ (p 0) • coordProj 0) p :=
      hS₀.hasDerivAt.comp_hasFDerivAt p (coordProj 0).hasFDerivAt
    have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • coordProj 1) p := by
      simpa using (coordProj 1).hasFDerivAt.const_mul lam₁
    have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • coordProj 2) p := by
      simpa using (coordProj 2).hasFDerivAt.const_mul lam₂
    have d3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ S₃ (y 3)) (deriv S₃ (p 3) • coordProj 3) p :=
      hS₃.hasDerivAt.comp_hasFDerivAt p (coordProj 3).hasFDerivAt
    exact (((d0.add d1).add d2).add d3).add_const F₀
  rw [eikonalNorm_waveMetric_eq, hS.fderiv]
  simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
  dsimp only [p] at hode₀ hode₃ ⊢
  rw [hode₀, hode₃]
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos (x : Fin 4 → ℝ) x.2).ne'
  have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := hx3 (x : Fin 4 → ℝ) x.2
  field_simp [hlam₁, hfp, hx3p]
  ring

/-- **Complete separation of variables for the eikonal equation** (`g(∇Ψ, ∇Ψ) = 0`):
any separated eikonal function `Ψ(x) = Ψ₀(x⁰) + lam₁ x¹ + lam₂ x² + lam₃ x³ + F₀` with `lam₁ ≠ 0`
and `Ψ₀'(x⁰) = -(lam₃² + lam₂² / f(x⁰)) / (2 lam₁)` satisfies `g.eikonalNorm Ψ x = 0`. -/
theorem eikonalNorm_waveMetric_separated_eikonal {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (Ψ₀ : ℝ → ℝ) (lam₁ lam₂ lam₃ F₀ : ℝ) (hlam₁ : lam₁ ≠ 0)
    (x : U) (hΨ₀ : DifferentiableAt ℝ Ψ₀ ((x : Fin 4 → ℝ) 0))
    (hode₀ : deriv Ψ₀ ((x : Fin 4 → ℝ) 0) =
      -(lam₃ ^ 2 + lam₂ ^ 2 / f ((x : Fin 4 → ℝ) 0)) / (2 * lam₁)) :
    let Ψ : (Fin 4 → ℝ) → ℝ := fun y ↦ Ψ₀ (y 0) + lam₁ * y 1 + lam₂ * y 2 + lam₃ * y 3 + F₀
    (waveMetric U f hf hf_pos hx3).eikonalNorm (fun y : U ↦ Ψ (y : Fin 4 → ℝ)) x = 0 := by
  intro Ψ
  let p : Fin 4 → ℝ := x.1
  have hΨ : HasFDerivAt Ψ
      (deriv Ψ₀ (p 0) • coordProj 0 + lam₁ • coordProj 1 + lam₂ • coordProj 2 +
        lam₃ • coordProj 3) p := by
    have d0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Ψ₀ (y 0)) (deriv Ψ₀ (p 0) • coordProj 0) p :=
      hΨ₀.hasDerivAt.comp_hasFDerivAt p (coordProj 0).hasFDerivAt
    have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • coordProj 1) p := by
      simpa using (coordProj 1).hasFDerivAt.const_mul lam₁
    have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • coordProj 2) p := by
      simpa using (coordProj 2).hasFDerivAt.const_mul lam₂
    have d3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₃ * y 3) (lam₃ • coordProj 3) p := by
      simpa using (coordProj 3).hasFDerivAt.const_mul lam₃
    exact (((d0.add d1).add d2).add d3).add_const F₀
  rw [eikonalNorm_waveMetric_eq, hΨ.fderiv]
  simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
  dsimp only [p] at hode₀ ⊢
  rw [hode₀]
  have hfp : f ((x : Fin 4 → ℝ) 0) ≠ 0 := (hf_pos (x : Fin 4 → ℝ) x.2).ne'
  field_simp [hlam₁, hfp]
  ring

/-- **Hamilton–Jacobi Geodesic Trajectory Theorem**: on an open subset `V ⊆ U`, every integral
curve `γ` of the Lorentzian gradient `lorentzGrad g S` of a `C²` solution to the separated
Hamilton–Jacobi PDE (`g(∇S, ∇S) = m²`) is a pseudo-Riemannian geodesic of `waveMetric U f`
with constant squared speed `m²`. -/
theorem isPseudoGeodesicCurveOn_waveMetric_of_separated_hj
    {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {V : Set U} (hV : IsOpen V) {S : (Fin 4 → ℝ) → ℝ}
    (hS : ContDiffOn ℝ 2 S (Subtype.val '' V)) {m : ℝ}
    (heik : ∀ y ∈ V,
      (waveMetric U f hf hf_pos hx3).eikonalNorm (fun z : U ↦ S (z : Fin 4 → ℝ)) y = m ^ 2)
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s) (hγV : ∀ r ∈ s, γ r ∈ V)
    (hγ : IsMIntegralCurveOn γ
      (lorentzGrad (waveMetric U f hf hf_pos hx3) (fun z : U ↦ S (z : Fin 4 → ℝ))) s) :
    (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ s ∧
      ∀ r ∈ s,
        waveMetric U f hf hf_pos hx3 (γ r)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ s r)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ s r) = m ^ 2 := by
  have hSM : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) 2 (fun z : U ↦ S (z : Fin 4 → ℝ)) V := by
    intro y hy
    have h1 := (hS ((y : Fin 4 → ℝ)) ⟨y, hy, rfl⟩).contDiffAt
      ((U.2.isOpenMap_subtype_val V hV).mem_nhds ⟨y, hy, rfl⟩)
    exact h1.contMDiffAt.comp_contMDiffWithinAt y
      ((contMDiff_subtype_val y).of_le le_top).contMDiffWithinAt
  exact (waveMetric U f hf hf_pos hx3).isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_lorentzGrad_on
    hV hSM heik hs hγV hγ

end Papers.arxiv_2012_08470

end
