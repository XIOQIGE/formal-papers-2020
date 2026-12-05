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
public import PaperLib.Geometry.PseudoRiemannian.OpenChart

/-!
# Shared Definitions and Unified Metric Carrier for `arXiv:2012.08470`

This module provides the shared coordinate-chart definitions for `arXiv:2012.08470` (*Exact models
of pure radiation in R2 gravity for spatially homogeneous wave-like Shapovalov spacetimes type II*,
Osetrin, Osetrin, and Filippov, *J. Math. Phys.* 2021):

- Coordinate vector-field commutator `coordBracket` and its agreement with
  `VectorField.mlieBracket` on open charts `U : Opens (Fin 4 → ℝ)`.
- `IsBianchiIIIKillingFrame`: four pointwise linearly independent smooth vector fields
  `(X₀, X₁, X₂, X₃)` satisfying the Bianchi type III commutator table with parameter `c : ℝ`.
- `waveProfileQ`, `waveMatrix`, `waveInvMatrix`, `waveBilin`, and `waveMetric`: the unified
  Shapovalov type II wave-like Lorentzian metric
  `ds² = (x³)⁻² (2 dx⁰ dx¹ + f(x⁰)(dx²)² + (dx³)²)` together with its inverse coordinate matrix
  `g^{ij}`, determinant `-f(x⁰) / (x³)⁸`, and Levi-Civita smoothness instance.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 1 (lines 72–88),
  Section 2 (lines 101–160), and Section 3 (lines 349–391).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Coordinate Lie Bracket and Bianchi III Killing Frame Predicate -/

/-- Coordinate commutator `[X, Y]_x = DY_x(X(x)) - DX_x(Y(x))` of two maps `Fin 4 → ℝ` to
`Fin 4 → ℝ`. -/
def coordBracket (X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem coordBracket_def (X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    coordBracket X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  rw [coordBracket]

/-- On an open subset `U : Opens (Fin 4 → ℝ)`, `coordBracket X Y` matches the manifold Lie
bracket of `openVectorField U X` and `openVectorField U Y`. -/
theorem mlieBracket_openVectorField_eq_coordBracket {U : Opens (Fin 4 → ℝ)}
    {X Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {x : U}
    (hX : DifferentiableAt ℝ X (x : Fin 4 → ℝ))
    (hY : DifferentiableAt ℝ Y (x : Fin 4 → ℝ)) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField U X) (openVectorField U Y) x =
      coordBracket X Y (x : Fin 4 → ℝ) :=
  mlieBracket_openVectorField hX hY

/-- A four-tuple `(X₀, X₁, X₂, X₃)` of vector fields on an open subset `U : Opens (Fin 4 → ℝ)`
forms a **Bianchi type III Killing frame** with structure parameter `c : ℝ` if they are smooth and
pointwise linearly independent on `U` and satisfy `[X₀, X₁] = 0`, `[X₀, X₂] = 2 X₀`,
`[X₀, X₃] = 0`, `[X₁, X₂] = X₁`, `[X₁, X₃] = c X₁`, and `[X₂, X₃] = 0`. -/
structure IsBianchiIIIKillingFrame (U : Opens (Fin 4 → ℝ)) (c : ℝ)
    (X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop where
  smooth_X₀ : ContDiffOn ℝ ∞ X₀ U
  smooth_X₁ : ContDiffOn ℝ ∞ X₁ U
  smooth_X₂ : ContDiffOn ℝ ∞ X₂ U
  smooth_X₃ : ContDiffOn ℝ ∞ X₃ U
  linearIndependent : ∀ x ∈ U, LinearIndependent ℝ ![X₀ x, X₁ x, X₂ x, X₃ x]
  bracket_X₀_X₁ : ∀ x ∈ U, coordBracket X₀ X₁ x = 0
  bracket_X₀_X₂ : ∀ x ∈ U, coordBracket X₀ X₂ x = (2 : ℝ) • X₀ x
  bracket_X₀_X₃ : ∀ x ∈ U, coordBracket X₀ X₃ x = 0
  bracket_X₁_X₂ : ∀ x ∈ U, coordBracket X₁ X₂ x = X₁ x
  bracket_X₁_X₃ : ∀ x ∈ U, coordBracket X₁ X₃ x = c • X₁ x
  bracket_X₂_X₃ : ∀ x ∈ U, coordBracket X₂ X₃ x = 0

theorem IsBianchiIIIKillingFrame.diff_X₀ {U : Opens (Fin 4 → ℝ)} {c : ℝ}
    {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (x : Fin 4 → ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ X₀ x :=
  (hf.smooth_X₀.contDiffAt (U.2.mem_nhds hx)).differentiableAt (by simp)

theorem IsBianchiIIIKillingFrame.diff_X₁ {U : Opens (Fin 4 → ℝ)} {c : ℝ}
    {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (x : Fin 4 → ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ X₁ x :=
  (hf.smooth_X₁.contDiffAt (U.2.mem_nhds hx)).differentiableAt (by simp)

theorem IsBianchiIIIKillingFrame.diff_X₂ {U : Opens (Fin 4 → ℝ)} {c : ℝ}
    {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (x : Fin 4 → ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ X₂ x :=
  (hf.smooth_X₂.contDiffAt (U.2.mem_nhds hx)).differentiableAt (by simp)

theorem IsBianchiIIIKillingFrame.diff_X₃ {U : Opens (Fin 4 → ℝ)} {c : ℝ}
    {X₀ X₁ X₂ X₃ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsBianchiIIIKillingFrame U c X₀ X₁ X₂ X₃) (x : Fin 4 → ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ X₃ x :=
  (hf.smooth_X₃.contDiffAt (U.2.mem_nhds hx)).differentiableAt (by simp)

/-! ### 2. Unified Shapovalov Type II Wave Profile, Matrices, and Metric Carrier -/

/-- Wave-profile curvature invariant `Q(t) = (2 f''(t) f(t) - (f'(t))²) / (4 f(t)²)`. -/
@[expose] def waveProfileQ (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * deriv (deriv f) t * f t - (deriv f t) ^ 2) / (4 * f t ^ 2)

theorem waveProfileQ_def (f : ℝ → ℝ) (t : ℝ) :
    waveProfileQ f t = (2 * deriv (deriv f) t * f t - (deriv f t) ^ 2) / (4 * f t ^ 2) := rfl

/-- Logarithmic-derivative identity `Q(t) = (1/2) (f'/f)'(t) + (1/4) (f'(t)/f(t))²`. -/
theorem waveProfileQ_eq_deriv_logDeriv {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (hf0 : f t ≠ 0) :
    waveProfileQ f t =
      (1 / 2 : ℝ) * deriv (fun s ↦ deriv f s / f s) t + (1 / 4 : ℝ) * (deriv f t / f t) ^ 2 := by
  have hfd : DifferentiableAt ℝ f t := hf.differentiableAt (by simp)
  have hf'd : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  change waveProfileQ f t =
    (1 / 2 : ℝ) * deriv (deriv f / f) t + (1 / 4 : ℝ) * (deriv f t / f t) ^ 2
  rw [deriv_div hf'd hfd hf0, waveProfileQ_def]
  field_simp
  ring

private def coordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

@[simp] private theorem coordProj_apply (i : Fin 4) (v : Fin 4 → ℝ) :
    coordProj i v = v i := rfl

/-- Coordinate metric matrix `g_{ij}(x)` of `ds² = (x³)⁻² (2 dx⁰ dx¹ + f(x⁰)(dx²)² + (dx³)²)`. -/
@[expose] def waveMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 1 => (x 3)⁻¹ ^ 2
  | 1, 0 => (x 3)⁻¹ ^ 2
  | 2, 2 => f (x 0) / (x 3) ^ 2
  | 3, 3 => (x 3)⁻¹ ^ 2
  | _, _ => 0

/-- Inverse coordinate metric matrix `g^{ij}(x)` of `waveMatrix f x`. -/
@[expose] def waveInvMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 1 => (x 3) ^ 2
  | 1, 0 => (x 3) ^ 2
  | 2, 2 => (x 3) ^ 2 / f (x 0)
  | 3, 3 => (x 3) ^ 2
  | _, _ => 0

theorem waveMatrix_isSymm (f : ℝ → ℝ) (x : Fin 4 → ℝ) : (waveMatrix f x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem waveInvMatrix_isSymm (f : ℝ → ℝ) (x : Fin 4 → ℝ) : (waveInvMatrix f x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The coordinate metric `waveMatrix f x` ignores the two coordinates `x 1` and `x 2`. -/
theorem waveMatrix_eq_of_coord0_coord3_eq {f : ℝ → ℝ} {x y : Fin 4 → ℝ}
    (h0 : x 0 = y 0) (h3 : x 3 = y 3) :
    waveMatrix f x = waveMatrix f y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [waveMatrix, h0, h3]

theorem waveMatrix_mul_waveInvMatrix {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0) :
    waveMatrix f x * waveInvMatrix f x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, waveMatrix, waveInvMatrix] <;>
    field_simp [hf, hx3]

theorem waveInvMatrix_mul_waveMatrix {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0) :
    waveInvMatrix f x * waveMatrix f x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, waveMatrix, waveInvMatrix] <;>
    field_simp [hf, hx3]

/-- Determinant `det(g_{ij}) = -f(x⁰) / (x³)⁸` of `waveMatrix f x`. -/
theorem waveMatrix_det (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (waveMatrix f x).det = -f (x 0) / (x 3) ^ 8 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, waveMatrix]
  ring

theorem waveMatrix_det_ne_zero {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0) : (waveMatrix f x).det ≠ 0 := by
  rw [waveMatrix_det]
  exact div_ne_zero (neg_ne_zero.mpr hf) (pow_ne_zero 8 hx3)

/-- Continuous bilinear form field `G(x) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ` corresponding
to `waveMatrix f x`. -/
def waveBilin (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ((x 3) ^ 2)⁻¹ •
    ((coordProj 0).smulRight (coordProj 1) + (coordProj 1).smulRight (coordProj 0) +
      f (x 0) • (coordProj 2).smulRight (coordProj 2) + (coordProj 3).smulRight (coordProj 3))

@[simp] theorem waveBilin_apply (f : ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    waveBilin f x u v =
      (u 0 * v 1 + u 1 * v 0 + f (x 0) * (u 2 * v 2) + u 3 * v 3) / (x 3) ^ 2 := by
  simp only [waveBilin, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    coordProj_apply, smul_eq_mul, div_eq_inv_mul]

theorem waveBilin_eq_of_coord0_coord3_eq {f : ℝ → ℝ} {x y : Fin 4 → ℝ}
    (h0 : x 0 = y 0) (h3 : x 3 = y 3) :
    waveBilin f x = waveBilin f y := by
  ext u v
  simp only [waveBilin_apply, h0, h3]

theorem waveBilin_isSymm (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (waveBilin f x).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, waveBilin_apply]
  ring

theorem waveBilin_nondegenerate {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : f (x 0) ≠ 0) (hx3 : x 3 ≠ 0) :
    (waveBilin f x).toBilinForm.Nondegenerate := by
  have hleft :
      ∀ u : Fin 4 → ℝ, (∀ v : Fin 4 → ℝ, (waveBilin f x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have h0 := hu ![0, 1, 0, 0]
    have h1 := hu ![1, 0, 0, 0]
    have h2 := hu ![0, 0, 1, 0]
    have h3 := hu ![0, 0, 0, 1]
    simp only [ContinuousLinearMap.toBilinForm_apply, waveBilin_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2 h3
    have hx2 : (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 hx3
    have hu0 : u 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hx2
    have hu1 : u 1 = 0 := (div_eq_zero_iff.mp h1).resolve_right hx2
    have hu2 : u 2 = 0 := by
      have hmul : f (x 0) * u 2 = 0 := (div_eq_zero_iff.mp h2).resolve_right hx2
      exact (mul_eq_zero.mp hmul).resolve_left hf
    have hu3 : u 3 = 0 := (div_eq_zero_iff.mp h3).resolve_right hx2
    funext i
    fin_cases i <;> assumption
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ by rw [(waveBilin_isSymm f x).eq]; exact hv u⟩

theorem contDiffOn_waveBilin {U : Opens (Fin 4 → ℝ)} {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    ContDiffOn ℝ ∞ (waveBilin f) U := by
  intro x hx
  have hf0 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 0)) x :=
    (hf x hx).comp x (coordProj 0).contDiff.contDiffAt
  have hx3_inv : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ ((y 3) ^ 2)⁻¹) x :=
    (((coordProj 3).contDiff.contDiffAt.pow 2).inv (pow_ne_zero 2 (hx3 x hx)))
  have hB : ContDiffAt ℝ ∞
      (fun y : Fin 4 → ℝ ↦
        (coordProj 0).smulRight (coordProj 1) + (coordProj 1).smulRight (coordProj 0) +
          f (y 0) • (coordProj 2).smulRight (coordProj 2) +
          (coordProj 3).smulRight (coordProj 3)) x :=
    ((contDiffAt_const.add contDiffAt_const).add (hf0.smul contDiffAt_const)).add
      contDiffAt_const
  exact (hx3_inv.smul hB).contDiffWithinAt

/-- Smooth nondegenerate metric `waveMetric U f` on an open subset `U : Opens (Fin 4 → ℝ)`
where `f(x⁰) > 0` and `x³ ≠ 0`. -/
def waveMetric (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  ContMDiffNondegenerateMetric.ofOpen U (waveBilin f) (contDiffOn_waveBilin hf hx3)
    (fun x _ ↦ waveBilin_isSymm f x)
    (fun x hx ↦ waveBilin_nondegenerate (hf_pos x hx).ne' (hx3 x hx))

instance instContMDiffCovariantDerivativeWaveMetric (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0) :
    ContMDiffCovariantDerivative
      (waveMetric U f hf hf_pos hx3).leviCivitaConnection ∞ :=
  (waveMetric U f hf hf_pos hx3).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

@[simp] theorem waveMetric_apply (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (u v : Fin 4 → ℝ) :
    waveMetric U f hf hf_pos hx3 x u v =
      (u 0 * v 1 + u 1 * v 0 + f ((x : Fin 4 → ℝ) 0) * (u 2 * v 2) + u 3 * v 3) /
        ((x : Fin 4 → ℝ) 3) ^ 2 := by
  change waveBilin f (x : Fin 4 → ℝ) u v = _
  rw [waveBilin_apply]

theorem waveMetric_tangent_apply (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    waveMetric U f hf hf_pos hx3 x u v =
      (u 0 * v 1 + u 1 * v 0 + f ((x : Fin 4 → ℝ) 0) * (u 2 * v 2) + u 3 * v 3) /
        ((x : Fin 4 → ℝ) 3) ^ 2 :=
  waveMetric_apply U f hf hf_pos hx3 x u v

theorem waveMetric_eq_waveBilin (U : Opens (Fin 4 → ℝ)) (f : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    waveMetric U f hf hf_pos hx3 x u v = waveBilin f (x : Fin 4 → ℝ) u v :=
  (waveMetric_apply U f hf hf_pos hx3 x u v).trans (waveBilin_apply f (x : Fin 4 → ℝ) u v).symm

end Papers.arxiv_2012_08470

end
