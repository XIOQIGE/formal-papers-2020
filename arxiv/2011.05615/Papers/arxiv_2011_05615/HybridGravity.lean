module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "New cosmological
   solutions in hybrid metric-Palatini gravity from dynamical symmetries", arXiv:2011.05615
   (v1), https://arxiv.org/abs/2011.05615, DOI: https://doi.org/10.1142/S0217732321501005.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
public import TauCeti.Topology.Algebra.Module.BilinearForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Hybrid Metric-Palatini Cosmology and Minisuperspace Geometry

This module formalizes the geometric and variational framework of Section 2 of
*New cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries*
(`arXiv:2011.05615v1`, `Eqs. (1)`–`(11)`), under standard Lean axioms.

## Main contents

1. **4D spatially flat FLRW spacetime**: `flrwMetric`, `flrwInvMetric`, determinant `-N^2 a^6`,
   volume density `N a^3`, `flrwMetricCLM`, `flrwChristoffel` (matching the Koszul identity and
   `TauCeti.Manifold.christoffelSecondKind`), coordinate Ricci tensor `flrwRicci` matching
   `ricciFromChristoffel`, and Ricci scalar `flrwRicciScalar`.
2. **Conformal Palatini metric and scalar-tensor action density**: `palatiniMetric` for
   `h_{μν} = φ g_{μν}` (repaired `Eq. (3)` where `φ = f'(R)` rather than `f(R)`),
   `palatiniFLRWRicci` and `palatiniFLRWScalar` satisfying the 4D conformal transformation
   identities (also clarifying the inline conformal scalar formula between `Eq. (5)` and `Eq. (6)`),
   and `hybridActionDensity`.
3. **Point-like Lagrangian and field equations**: `hybridLagrangian`, equivalence with
   `hybridActionDensity` up to a total time derivative, and exact equivalence of the
   Euler–Lagrange equations at `N = 1` with `friedmannEq`, `raychaudhuriEq`, and `kleinGordonEq`.
4. **Conformal-time (`N = a`) minisuperspace and flat isometry**: `hybridDomain`,
   `hybridMinisuperspaceMetric` (symmetric, positive definite, smooth, with explicit inverse
   `hybridMinisuperspaceInvMatrix`), `hybridGaugeLagrangian`, smooth inverse diffeomorphism
   `hybridToCartesian` / `cartesianToHybrid` pulling back `hybridMinisuperspaceMetric` to the
   flat Euclidean metric `12 • inner`, and `hybridPhaseDomain` / `hybridHamiltonian`.
-/

public section

namespace Papers.arxiv_2011_05615

open Matrix ContinuousLinearMap Filter Topology TauCeti TauCeti.Manifold
open scoped ContDiff

/-! ### 1. 4D Spatially Flat FLRW Spacetime -/

/-- The 4D spatially flat FLRW metric `diag(-N(t)^2, a(t)^2, a(t)^2, a(t)^2)` in
coordinates `(t, x, y, z) : Fin 4 → ℝ`. -/
noncomputable def flrwMetric (N a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(N (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2]

/-- Definitional formula for `flrwMetric`. -/
theorem flrwMetric_def (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwMetric N a x =
      Matrix.diagonal ![-(N (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2, (a (x 0)) ^ 2] := by
  rfl

@[simp] theorem flrwMetric_zero_zero (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwMetric N a x 0 0 = -(N (x 0)) ^ 2 := by simp [flrwMetric]

@[simp] theorem flrwMetric_succ_succ (N a : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flrwMetric N a x i.succ i.succ = (a (x 0)) ^ 2 := by
  fin_cases i <;> simp [flrwMetric]

@[simp] theorem flrwMetric_apply_ne (N a : ℝ → ℝ) (x : Fin 4 → ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    flrwMetric N a x μ ν = 0 := by simp [flrwMetric, Matrix.diagonal_apply_ne _ h]

/-- Symmetry of the FLRW metric matrix. -/
theorem flrwMetric_isSymm (N a : ℝ → ℝ) (x : Fin 4 → ℝ) : (flrwMetric N a x).IsSymm := by
  rw [flrwMetric_def]; exact Matrix.isSymm_diagonal _

/-- The inverse FLRW metric matrix `diag(-N(t)^{-2}, a(t)^{-2}, a(t)^{-2}, a(t)^{-2})`. -/
noncomputable def flrwInvMetric (N a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(N (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹]

/-- Definitional formula for `flrwInvMetric`. -/
theorem flrwInvMetric_def (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwInvMetric N a x =
      Matrix.diagonal ![-(N (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹, (a (x 0) ^ 2)⁻¹] := by
  rfl

@[simp]
theorem flrwInvMetric_zero_zero (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwInvMetric N a x 0 0 = -(N (x 0) ^ 2)⁻¹ := by simp [flrwInvMetric]

@[simp]
theorem flrwInvMetric_succ_succ (N a : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flrwInvMetric N a x i.succ i.succ = (a (x 0) ^ 2)⁻¹ := by
  fin_cases i <;> simp [flrwInvMetric]

@[simp]
theorem flrwInvMetric_apply_ne (N a : ℝ → ℝ) (x : Fin 4 → ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    flrwInvMetric N a x μ ν = 0 := by simp [flrwInvMetric, Matrix.diagonal_apply_ne _ h]

/-- Right inverse identity `g * g⁻¹ = 1` for the FLRW metric when `N ≠ 0` and `a ≠ 0`. -/
theorem flrwMetric_mul_flrwInvMetric (N a : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN : N (x 0) ≠ 0) (ha : a (x 0) ≠ 0) :
    flrwMetric N a x * flrwInvMetric N a x = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric, flrwInvMetric, Matrix.mul_apply, Fin.sum_univ_four,
      pow_ne_zero 2 hN, pow_ne_zero 2 ha]

/-- Left inverse identity `g⁻¹ * g = 1` for the FLRW metric when `N ≠ 0` and `a ≠ 0`. -/
theorem flrwInvMetric_mul_flrwMetric (N a : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN : N (x 0) ≠ 0) (ha : a (x 0) ≠ 0) :
    flrwInvMetric N a x * flrwMetric N a x = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric, flrwInvMetric, Matrix.mul_apply, Fin.sum_univ_four,
      pow_ne_zero 2 hN, pow_ne_zero 2 ha]

/-- The determinant of the 4D FLRW metric is `-N(t)^2 a(t)^6`. -/
theorem flrwMetric_det (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (flrwMetric N a x).det = -(N (x 0)) ^ 2 * (a (x 0)) ^ 6 := by
  rw [flrwMetric_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Nonvanishing of the FLRW metric determinant when `N ≠ 0` and `a ≠ 0`. -/
theorem flrwMetric_det_ne_zero (N a : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN : N (x 0) ≠ 0) (ha : a (x 0) ≠ 0) : (flrwMetric N a x).det ≠ 0 := by
  rw [flrwMetric_det]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hN)) (pow_ne_zero 6 ha)

/-- The FLRW volume density `√(-det g)` equals `N(t) a(t)^3` for `0 ≤ N(t)` and `0 ≤ a(t)`. -/
theorem flrwVolumeDensity (N a : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN : 0 ≤ N (x 0)) (ha : 0 ≤ a (x 0)) :
    Real.sqrt (-(flrwMetric N a x).det) = N (x 0) * (a (x 0)) ^ 3 := by
  rw [flrwMetric_det, show -(-(N (x 0)) ^ 2 * (a (x 0)) ^ 6) =
    (N (x 0) * (a (x 0)) ^ 3) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg hN (pow_nonneg ha 3))

/-- The continuous bilinear form associated with the FLRW metric at `x`. -/
noncomputable def flrwMetricCLM (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' (flrwMetric N a x)).toContinuousBilinearMap

/-- Definitional formula for `flrwMetricCLM`. -/
theorem flrwMetricCLM_def (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwMetricCLM N a x = (Matrix.toBilin' (flrwMetric N a x)).toContinuousBilinearMap := by rfl

@[simp]
theorem flrwMetricCLM_apply (N a : ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    flrwMetricCLM N a x u v =
      -(N (x 0)) ^ 2 * (u 0 * v 0) +
        (a (x 0)) ^ 2 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  simp only [flrwMetricCLM, LinearMap.toContinuousBilinearMap_apply, Matrix.toBilin'_apply,
    Fin.sum_univ_four]
  simp [flrwMetric]; ring

/-- The algebraic bilinear form underlying `flrwMetricCLM`. -/
theorem toBilinForm_flrwMetricCLM (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (flrwMetricCLM N a x).toBilinForm = Matrix.toBilin' (flrwMetric N a x) := by
  rw [flrwMetricCLM_def]; exact LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap _

/-- The FLRW continuous bilinear form is symmetric at every point. -/
theorem flrwMetricCLM_isSymm (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (flrwMetricCLM N a x).toBilinForm.IsSymm := by
  rw [isSymm_toBilinForm_iff]; intro u v; simp only [flrwMetricCLM_apply]; ring

/-- The FLRW continuous bilinear form is nondegenerate whenever `N(x₀) ≠ 0` and `a(x₀) ≠ 0`. -/
theorem flrwMetricCLM_nondegenerate (N a : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN : N (x 0) ≠ 0) (ha : a (x 0) ≠ 0) :
    (flrwMetricCLM N a x).toBilinForm.Nondegenerate := by
  rw [toBilinForm_flrwMetricCLM,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ _),
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
  exact flrwMetric_det_ne_zero N a hN ha

private noncomputable def basisBilin4 (i j : Fin 4) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

private theorem flrwMetricCLM_eq_comb (N a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwMetricCLM N a x = (-(N (x 0)) ^ 2) • basisBilin4 0 0 +
      (a (x 0)) ^ 2 • (basisBilin4 1 1 + basisBilin4 2 2 + basisBilin4 3 3) := by
  ext u v; simp [basisBilin4, Fin.isValue]; ring

private theorem hasFDerivAt_flrwMetricCLM_comb {N a N' a' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN : HasDerivAt N (N' (x 0)) (x 0)) (ha : HasDerivAt a (a' (x 0)) (x 0)) :
    HasFDerivAt (flrwMetricCLM N a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
        ((-2 * N (x 0) * N' (x 0)) • basisBilin4 0 0 +
          (2 * a (x 0) * a' (x 0)) •
            (basisBilin4 1 1 + basisBilin4 2 2 + basisBilin4 3 3))) x := by
  have hp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have hN2 : HasDerivAt (fun t ↦ -(N t) ^ 2) (-2 * N (x 0) * N' (x 0)) (x 0) := by
    convert HasDerivAt.neg (HasDerivAt.pow hN 2) using 1; ring
  have ha2 : HasDerivAt (fun t ↦ (a t) ^ 2) (2 * a (x 0) * a' (x 0)) (x 0) := by
    convert HasDerivAt.pow ha 2 using 1; ring
  have h1 := (hN2.comp_hasFDerivAt x hp).smul_const (basisBilin4 0 0)
  have h2 := (ha2.comp_hasFDerivAt x hp).smul_const
    (basisBilin4 1 1 + basisBilin4 2 2 + basisBilin4 3 3)
  refine ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ flrwMetricCLM_eq_comb N a y)).congr_fderiv ?_
  ext u v w; simp [smul_add]; ring

/-- Differentiability of `flrwMetricCLM N a` when `N` and `a` are differentiable at `x₀`. -/
theorem differentiableAt_flrwMetricCLM {N a N' a' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN : HasDerivAt N (N' (x 0)) (x 0)) (ha : HasDerivAt a (a' (x 0)) (x 0)) :
    DifferentiableAt ℝ (flrwMetricCLM N a) x :=
  (hasFDerivAt_flrwMetricCLM_comb hN ha).differentiableAt

/-- Explicit directional derivative of `flrwMetricCLM N a`. -/
theorem fderiv_flrwMetricCLM_apply {N a N' a' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN : HasDerivAt N (N' (x 0)) (x 0)) (ha : HasDerivAt a (a' (x 0)) (x 0))
    (u v w : Fin 4 → ℝ) :
    fderiv ℝ (flrwMetricCLM N a) x u v w =
      (-2 * N (x 0) * N' (x 0) * v 0 * w 0 +
        2 * a (x 0) * a' (x 0) * (v 1 * w 1 + v 2 * w 2 + v 3 * w 3)) * u 0 := by
  rw [(hasFDerivAt_flrwMetricCLM_comb hN ha).fderiv]
  simp [basisBilin4, Fin.isValue]; ring

/-- Explicit Christoffel symbols of the second kind `Γ^λ_{μν}` for the 4D FLRW metric. -/
noncomputable def flrwChristoffel (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ)
    (lam μ ν : Fin 4) : ℝ :=
  if lam = 0 then
    if μ = 0 ∧ ν = 0 then N' (x 0) / N (x 0)
    else if μ = ν ∧ μ ≠ 0 then a (x 0) * a' (x 0) / (N (x 0)) ^ 2 else 0
  else if (μ = 0 ∧ ν = lam) ∨ (ν = 0 ∧ μ = lam) then a' (x 0) / a (x 0) else 0

/-- Definitional formula for `flrwChristoffel`. -/
theorem flrwChristoffel_def (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) (lam μ ν : Fin 4) :
    flrwChristoffel N a N' a' x lam μ ν =
      if lam = 0 then
        if μ = 0 ∧ ν = 0 then N' (x 0) / N (x 0)
        else if μ = ν ∧ μ ≠ 0 then a (x 0) * a' (x 0) / (N (x 0)) ^ 2 else 0
      else if (μ = 0 ∧ ν = lam) ∨ (ν = 0 ∧ μ = lam) then a' (x 0) / a (x 0) else 0 := by rfl

@[simp]
theorem flrwChristoffel_zero_zero_zero (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flrwChristoffel N a N' a' x 0 0 0 = N' (x 0) / N (x 0) := by simp [flrwChristoffel]

@[simp]
theorem flrwChristoffel_zero_succ_succ (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flrwChristoffel N a N' a' x 0 i.succ i.succ = a (x 0) * a' (x 0) / (N (x 0)) ^ 2 := by
  simp [flrwChristoffel, Fin.succ_ne_zero]

@[simp]
theorem flrwChristoffel_succ_zero_succ (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flrwChristoffel N a N' a' x i.succ 0 i.succ = a' (x 0) / a (x 0) := by
  simp [flrwChristoffel, Fin.succ_ne_zero]

@[simp]
theorem flrwChristoffel_succ_succ_zero (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flrwChristoffel N a N' a' x i.succ i.succ 0 = a' (x 0) / a (x 0) := by
  simp [flrwChristoffel, Fin.succ_ne_zero]

/-- Symmetry of the FLRW Christoffel symbols in their lower indices. -/
theorem flrwChristoffel_comm (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) (lam μ ν : Fin 4) :
    flrwChristoffel N a N' a' x lam μ ν = flrwChristoffel N a N' a' x lam ν μ := by
  fin_cases lam <;> fin_cases μ <;> fin_cases ν <;> simp [flrwChristoffel]

private noncomputable def flrwChristoffelCLM (N a N' a' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun u v lam ↦
      ∑ μ : Fin 4, ∑ ν : Fin 4, flrwChristoffel N a N' a' x lam μ ν * u μ * v ν)
    (fun _ _ _ ↦ by ext lam; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext lam; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by ext lam; simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext lam; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  ).toContinuousBilinearMap

/-- The explicit FLRW Christoffel symbols satisfy the metric-compatibility (Koszul) identity
and agree with `TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) x`. -/
theorem christoffelSecondKind_flrwMetricCLM {N a N' a' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN : HasDerivAt N (N' (x 0)) (x 0)) (ha : HasDerivAt a (a' (x 0)) (x 0))
    (hN0 : N (x 0) ≠ 0) (ha0 : a (x 0) ≠ 0) (μ ν lam : Fin 4) :
    TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) x
        (Pi.single μ 1) (Pi.single ν 1) lam =
      flrwChristoffel N a N' a' x lam μ ν := by
  have hA : flrwChristoffelCLM N a N' a' x =
      TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) x := by
    refine eq_christoffelSecondKind_of_fderiv_apply_eq
      (flrwMetricCLM_isSymm N a x) (flrwMetricCLM_nondegenerate N a hN0 ha0) ?_ ?_
    · intro u v; ext k
      simp only [flrwChristoffelCLM, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [flrwChristoffel_comm]; ring
    · intro u v w
      rw [fderiv_flrwMetricCLM_apply hN ha]
      simp only [flrwMetricCLM_apply, flrwChristoffelCLM, LinearMap.toContinuousBilinearMap_apply,
        LinearMap.mk₂_apply, Fin.sum_univ_four, flrwChristoffel, Fin.isValue]
      norm_num; field_simp [hN0, ha0]; ring
  rw [← hA]; simp [flrwChristoffelCLM, Pi.single_apply]

/-- Exact coordinate Koszul identity for `flrwChristoffel`. -/
theorem flrwChristoffel_koszul (N a N' a' : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hN0 : N (x 0) ≠ 0) (ha0 : a (x 0) ≠ 0) (μ ν ρ : Fin 4) :
    flrwMetric N a x ρ ρ * flrwChristoffel N a N' a' x ρ μ ν =
      2⁻¹ *
        ((if μ = 0 ∧ ν = ρ then (if ρ = 0 then -2 * N (x 0) * N' (x 0) else 2 * a (x 0) * a' (x 0))
          else 0) +
         (if ν = 0 ∧ μ = ρ then (if ρ = 0 then -2 * N (x 0) * N' (x 0) else 2 * a (x 0) * a' (x 0))
          else 0) -
         (if ρ = 0 ∧ μ = ν then (if μ = 0 then -2 * N (x 0) * N' (x 0) else 2 * a (x 0) * a' (x 0))
          else 0)) := by
  have h1 : a (x 0) ^ 2 * (a' (x 0) / a (x 0)) = a (x 0) * a' (x 0) := by
    rw [pow_two, mul_assoc, mul_div_cancel₀ _ ha0]
  have h2 : -(N (x 0)) ^ 2 * (a (x 0) * a' (x 0) / (N (x 0)) ^ 2) = -(a (x 0) * a' (x 0)) := by
    rw [neg_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hN0)]
  have h3 : -(N (x 0)) ^ 2 * (N' (x 0) / N (x 0)) = -(N (x 0) * N' (x 0)) := by
    rw [neg_mul, pow_two, mul_assoc, mul_div_cancel₀ _ hN0]
  fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;>
    simp [flrwMetric, flrwChristoffel, h1, h2, h3] <;> ring

/-- Coordinate Ricci tensor `R_{μν}` computed from a Christoffel symbol field `Γ^λ_{μν}`. -/
noncomputable def ricciFromChristoffel
    (Γ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ lam : Fin 4,
    (fderiv ℝ (fun y ↦ Γ y lam μ ν) x (Pi.single lam 1) -
      fderiv ℝ (fun y ↦ Γ y lam μ lam) x (Pi.single ν 1) +
      ∑ sig : Fin 4, (Γ x lam lam sig * Γ x sig μ ν - Γ x lam ν sig * Γ x sig μ lam))

/-- Definitional formula for `ricciFromChristoffel`. -/
theorem ricciFromChristoffel_def
    (Γ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ricciFromChristoffel Γ x μ ν =
      ∑ lam : Fin 4,
        (fderiv ℝ (fun y ↦ Γ y lam μ ν) x (Pi.single lam 1) -
          fderiv ℝ (fun y ↦ Γ y lam μ lam) x (Pi.single ν 1) +
          ∑ sig : Fin 4, (Γ x lam lam sig * Γ x sig μ ν - Γ x lam ν sig * Γ x sig μ lam)) := by
  rfl

/-- Explicit FLRW Ricci tensor `R_{μν}` at time `t`. -/
noncomputable def flrwRicci (N a N' a' a'' : ℝ → ℝ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![
    -3 * a'' t / a t + 3 * a' t * N' t / (a t * N t),
    a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3,
    a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3,
    a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3]

/-- Definitional formula for `flrwRicci`. -/
theorem flrwRicci_def (N a N' a' a'' : ℝ → ℝ) (t : ℝ) :
    flrwRicci N a N' a' a'' t = Matrix.diagonal ![
      -3 * a'' t / a t + 3 * a' t * N' t / (a t * N t),
      a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3,
      a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3,
      a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 - a t * a' t * N' t / (N t) ^ 3] := by
  rfl

@[simp]
theorem flrwRicci_zero_zero (N a N' a' a'' : ℝ → ℝ) (t : ℝ) :
    flrwRicci N a N' a' a'' t 0 0 = -3 * a'' t / a t + 3 * a' t * N' t / (a t * N t) := by
  simp [flrwRicci]

@[simp]
theorem flrwRicci_succ_succ (N a N' a' a'' : ℝ → ℝ) (t : ℝ) (i : Fin 3) :
    flrwRicci N a N' a' a'' t i.succ i.succ =
      a t * a'' t / (N t) ^ 2 + 2 * (a' t) ^ 2 / (N t) ^ 2 -
        a t * a' t * N' t / (N t) ^ 3 := by
  fin_cases i <;> simp [flrwRicci]

@[simp]
theorem flrwRicci_apply_ne (N a N' a' a'' : ℝ → ℝ) (t : ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    flrwRicci N a N' a' a'' t μ ν = 0 := by
  simp [flrwRicci, Matrix.diagonal_apply_ne _ h]

private theorem fderiv_comp_proj0_single_zero {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 0)) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ f (y 0)) x (Pi.single 0 1) = f' := by
  have hp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y 0))
      (f' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) x :=
    (hf.comp_hasFDerivAt x hp).congr_fderiv (by ext v; simp)
  rw [hcomp.fderiv]; simp

private theorem fderiv_comp_proj0_single_ne (f : ℝ → ℝ) (x : Fin 4 → ℝ) {k : Fin 4} (hk : k ≠ 0) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ f (y 0)) x (Pi.single k 1) = 0 := by
  by_cases hf : DifferentiableAt ℝ f (x 0)
  · have hp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ f (y 0))
        (deriv f (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) x :=
      (hf.hasDerivAt.comp_hasFDerivAt x hp).congr_fderiv (by ext v; simp [mul_comm])
    rw [hcomp.fderiv]; simp [hk.symm]
  · have hnd : ¬ DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ f (y 0)) x := by
      intro hdiff
      let g : ℝ → Fin 4 → ℝ := fun t ↦ x + (t - x 0) • Pi.single 0 (1 : ℝ)
      have hg0 : g (x 0) = x := by simp [g]
      have hcomp := (by simpa [hg0] using hdiff : DifferentiableAt ℝ _ (g (x 0))).comp (x 0)
        ((differentiableAt_const x).add (((differentiableAt_id).sub_const (x 0)).smul_const _))
      have hcomp_eq : (fun y : Fin 4 → ℝ ↦ f (y 0)) ∘ g = f := by ext t; simp [g]
      rw [hcomp_eq] at hcomp; exact hf hcomp
    rw [fderiv_zero_of_not_differentiableAt hnd]; simp

/-- The explicit FLRW Ricci tensor equals the coordinate contraction `ricciFromChristoffel`
of `flrwChristoffel`. -/
theorem flrwRicci_eq_ricciFromChristoffel {N a N' a' a'' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN : HasDerivAt N (N' (x 0)) (x 0)) (ha : HasDerivAt a (a' (x 0)) (x 0))
    (ha' : HasDerivAt a' (a'' (x 0)) (x 0)) (hN0 : N (x 0) ≠ 0) (ha0 : a (x 0) ≠ 0)
    (μ ν : Fin 4) :
    ricciFromChristoffel (flrwChristoffel N a N' a') x μ ν =
      flrwRicci N a N' a' a'' (x 0) μ ν := by
  have hd_aa' : HasDerivAt (fun t ↦ a t * a' t / (N t) ^ 2)
      (((a' (x 0)) ^ 2 + a (x 0) * a'' (x 0)) / (N (x 0)) ^ 2 -
        2 * a (x 0) * a' (x 0) * N' (x 0) / (N (x 0)) ^ 3) (x 0) := by
    have hnum : HasDerivAt (fun t ↦ a t * a' t) (a' (x 0) * a' (x 0) + a (x 0) * a'' (x 0))
        (x 0) := ha.mul ha'
    have hden : HasDerivAt (fun t ↦ (N t) ^ 2) (2 * N (x 0) * N' (x 0)) (x 0) := by
      convert HasDerivAt.pow hN 2 using 1; ring
    convert hnum.div hden (pow_ne_zero 2 hN0) using 1; field_simp [hN0]
  have hd_a'a : HasDerivAt (fun t ↦ a' t / a t)
      ((a'' (x 0) * a (x 0) - (a' (x 0)) ^ 2) / (a (x 0)) ^ 2) (x 0) := by
    convert ha'.div ha ha0 using 1; ring
  have h1 := fderiv_comp_proj0_single_zero hd_aa'
  have h2 := fderiv_comp_proj0_single_zero hd_a'a
  have h31 := fderiv_comp_proj0_single_ne (fun t ↦ N' t / N t) x (by decide : (1 : Fin 4) ≠ 0)
  have h32 := fderiv_comp_proj0_single_ne (fun t ↦ N' t / N t) x (by decide : (2 : Fin 4) ≠ 0)
  have h33 := fderiv_comp_proj0_single_ne (fun t ↦ N' t / N t) x (by decide : (3 : Fin 4) ≠ 0)
  have h41 := fderiv_comp_proj0_single_ne (fun t ↦ a' t / a t) x (by decide : (1 : Fin 4) ≠ 0)
  have h42 := fderiv_comp_proj0_single_ne (fun t ↦ a' t / a t) x (by decide : (2 : Fin 4) ≠ 0)
  have h43 := fderiv_comp_proj0_single_ne (fun t ↦ a' t / a t) x (by decide : (3 : Fin 4) ≠ 0)
  fin_cases μ <;> fin_cases ν <;>
    simp [ricciFromChristoffel, Fin.sum_univ_four, flrwChristoffel, flrwRicci,
      h1, h2, h31, h32, h33, h41, h42, h43] <;>
    field_simp [hN0, ha0] <;> ring

/-- Agreement of `ricciFromChristoffel` on `TauCeti.Manifold.christoffelSecondKind` with `flrwRicci`
when `N` and `a` are differentiable on a neighborhood of `x₀`. -/
theorem flrwRicci_eq_ricciFrom_christoffelSecondKind {N a N' a' a'' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hN_ev : ∀ᶠ t in 𝓝 (x 0), HasDerivAt N (N' t) t ∧ N t ≠ 0)
    (ha_ev : ∀ᶠ t in 𝓝 (x 0), HasDerivAt a (a' t) t ∧ a t ≠ 0)
    (ha' : HasDerivAt a' (a'' (x 0)) (x 0)) (μ ν : Fin 4) :
    ricciFromChristoffel
        (fun y lam μ' ν' ↦
          TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) y
            (Pi.single μ' 1) (Pi.single ν' 1) lam) x μ ν =
      flrwRicci N a N' a' a'' (x 0) μ ν := by
  have hev : ∀ lam μ' ν' : Fin 4,
      (fun y : Fin 4 → ℝ ↦
        TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) y
          (Pi.single μ' 1) (Pi.single ν' 1) lam) =ᶠ[𝓝 x]
        fun y ↦ flrwChristoffel N a N' a' y lam μ' ν' := by
    intro lam μ' ν'
    have hcont : ContinuousAt (fun y : Fin 4 → ℝ ↦ y 0) x := (continuous_apply 0).continuousAt
    filter_upwards [hcont.eventually hN_ev, hcont.eventually ha_ev] with y hyN hya
    exact christoffelSecondKind_flrwMetricCLM hyN.1 hya.1 hyN.2 hya.2 μ' ν' lam
  have hev_x (lam μ' ν' : Fin 4) :
      TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) x
          (Pi.single μ' 1) (Pi.single ν' 1) lam =
        flrwChristoffel N a N' a' x lam μ' ν' := (hev lam μ' ν').self_of_nhds
  have hricci_eq : ricciFromChristoffel
      (fun y lam μ' ν' ↦
        TauCeti.Manifold.christoffelSecondKind (flrwMetricCLM N a) y
          (Pi.single μ' 1) (Pi.single ν' 1) lam) x μ ν =
      ricciFromChristoffel (flrwChristoffel N a N' a') x μ ν := by
    simp only [ricciFromChristoffel]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [(hev lam μ ν).fderiv_eq, (hev lam μ lam).fderiv_eq]
    congr 1
    refine Finset.sum_congr rfl fun sig _ ↦ ?_
    rw [hev_x lam lam sig, hev_x sig μ ν, hev_x lam ν sig, hev_x sig μ lam]
  rw [hricci_eq]
  exact flrwRicci_eq_ricciFromChristoffel hN_ev.self_of_nhds.1 ha_ev.self_of_nhds.1 ha'
    hN_ev.self_of_nhds.2 ha_ev.self_of_nhds.2 μ ν

/-- The FLRW Ricci scalar `R(t) = g^{μν} R_{μν}`. -/
noncomputable def flrwRicciScalar (N a N' a' a'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ μ : Fin 4, flrwInvMetric N a ![t, 0, 0, 0] μ μ * flrwRicci N a N' a' a'' t μ μ

/-- Definitional formula for `flrwRicciScalar`. -/
theorem flrwRicciScalar_def (N a N' a' a'' : ℝ → ℝ) (t : ℝ) :
    flrwRicciScalar N a N' a' a'' t =
      ∑ μ : Fin 4, flrwInvMetric N a ![t, 0, 0, 0] μ μ * flrwRicci N a N' a' a'' t μ μ := by
  rfl

/-- Explicit formula for the 4D FLRW Ricci scalar. -/
theorem flrwRicciScalar_eq (N a N' a' a'' : ℝ → ℝ) {t : ℝ} (hN : N t ≠ 0) (ha : a t ≠ 0) :
    flrwRicciScalar N a N' a' a'' t =
      6 / (N t) ^ 2 * (a'' t / a t + (a' t / a t) ^ 2 - a' t * N' t / (a t * N t)) := by
  simp only [flrwRicciScalar, Fin.sum_univ_four, flrwInvMetric, flrwRicci,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hN, ha]; ring

/-! ### 2. Conformal Palatini Metric and Scalar-Tensor FLRW Density -/

/- Note on source `Eq. (3)` and the inline Ricci scalar display between `Eq. (5)` and `Eq. (6)`:
   In Section 2 of the paper, the conformal metric is `h_{μν} = φ g_{μν}` with `φ = f'(R)`.
   `Eq. (3)` writes `f(R)` in place of `φ = f'(R)`, and the inline scalar display mixes `f` and
   `f'`; the exact 4D conformal formulas for `h = φ g` (`φ > 0`) are proved below
   (`palatiniFLRWRicci_eq_conformal` and `palatiniFLRWScalar_eq`), matching the scalar-tensor
   action density `Eq. (6)` up to `-3 d/dt (a^3 φ' / N)`. -/

/-- The conformally related Palatini metric `h_{μν} = φ(x₀) g_{μν}` (`φ = f'(R)`). -/
noncomputable def palatiniMetric (φ : ℝ → ℝ)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := φ (x 0) • g x

/-- Definitional formula for `palatiniMetric`. -/
theorem palatiniMetric_def (φ : ℝ → ℝ)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    palatiniMetric φ g x = φ (x 0) • g x := by rfl

@[simp]
theorem palatiniMetric_apply (φ : ℝ → ℝ)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    palatiniMetric φ g x μ ν = φ (x 0) * g x μ ν := by simp [palatiniMetric]

/-- On FLRW spacetime with `0 ≤ φ`, `h = φ g` is the FLRW metric with `N_h = √φ N` and
`a_h = √φ a`. -/
theorem palatiniMetric_flrw (φ N a : ℝ → ℝ) {x : Fin 4 → ℝ} (hφ : 0 ≤ φ (x 0)) :
    palatiniMetric φ (flrwMetric N a) x =
      flrwMetric (fun s ↦ Real.sqrt (φ s) * N s) (fun s ↦ Real.sqrt (φ s) * a s) x := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [palatiniMetric, flrwMetric, mul_pow, Real.sq_sqrt hφ]

/-- First derivative of the conformal lapse `N_h = √φ N`. -/
noncomputable def palatiniLapseDeriv (N φ N' φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ' t / (2 * Real.sqrt (φ t)) * N t + Real.sqrt (φ t) * N' t

/-- First derivative of the conformal scale factor `a_h = √φ a`. -/
noncomputable def palatiniScaleDeriv (a φ a' φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ' t / (2 * Real.sqrt (φ t)) * a t + Real.sqrt (φ t) * a' t

/-- Second derivative of the conformal scale factor `a_h = √φ a`. -/
noncomputable def palatiniScaleSecondDeriv (a φ a' a'' φ' φ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ'' t / (2 * Real.sqrt (φ t)) - (φ' t) ^ 2 / (4 * φ t * Real.sqrt (φ t))) * a t +
    φ' t / Real.sqrt (φ t) * a' t + Real.sqrt (φ t) * a'' t

/-- Verification that `palatiniLapseDeriv` is the derivative of `s ↦ √(φ s) * N s`. -/
theorem hasDerivAt_palatiniLapse {N φ N' φ' : ℝ → ℝ} {t : ℝ}
    (hN : HasDerivAt N (N' t) t) (hφ : HasDerivAt φ (φ' t) t) (hφ0 : φ t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt (φ s) * N s) (palatiniLapseDeriv N φ N' φ' t) t := by
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (φ s)) (1 / (2 * Real.sqrt (φ t)) * φ' t) t :=
    ((Real.hasDerivAt_sqrt hφ0).comp t hφ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hsq.fun_mul hN).congr_deriv ?_
  simp only [palatiniLapseDeriv]; ring

/-- Verification that `palatiniScaleDeriv` is the derivative of `s ↦ √(φ s) * a s`. -/
theorem hasDerivAt_palatiniScale {a φ a' φ' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (hφ : HasDerivAt φ (φ' t) t) (hφ0 : φ t ≠ 0) :
    HasDerivAt (fun s ↦ Real.sqrt (φ s) * a s) (palatiniScaleDeriv a φ a' φ' t) t := by
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (φ s)) (1 / (2 * Real.sqrt (φ t)) * φ' t) t :=
    ((Real.hasDerivAt_sqrt hφ0).comp t hφ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hsq.fun_mul ha).congr_deriv ?_
  simp only [palatiniScaleDeriv]; ring

/-- Verification that `palatiniScaleSecondDeriv` is the derivative of `palatiniScaleDeriv`. -/
theorem hasDerivAt_palatiniScaleDeriv {a φ a' a'' φ' φ'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t) (hφ0 : 0 < φ t) :
    HasDerivAt (palatiniScaleDeriv a φ a' φ')
      (palatiniScaleSecondDeriv a φ a' a'' φ' φ'' t) t := by
  have hne : φ t ≠ 0 := hφ0.ne'
  have hsqrt_ne : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.mpr hφ0).ne'
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (φ s)) (φ' t / (2 * Real.sqrt (φ t))) t := by
    refine ((Real.hasDerivAt_sqrt hne).comp t hφ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [one_div_mul_eq_div]
  have h2sq : HasDerivAt (fun s ↦ 2 * Real.sqrt (φ s)) (2 * (φ' t / (2 * Real.sqrt (φ t)))) t :=
    (hsq.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcoeff : HasDerivAt (fun s ↦ φ' s / (2 * Real.sqrt (φ s)))
      (φ'' t / (2 * Real.sqrt (φ t)) - (φ' t) ^ 2 / (4 * φ t * Real.sqrt (φ t))) t := by
    refine (hφ'.fun_div h2sq (mul_ne_zero two_ne_zero hsqrt_ne)).congr_deriv ?_
    field_simp [hne, hsqrt_ne]; rw [Real.sq_sqrt hφ0.le]; ring
  refine (hcoeff.fun_mul ha |>.fun_add (hsq.fun_mul ha')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  simp only [palatiniScaleSecondDeriv]; ring

/-- Conformal FLRW Ricci tensor `R_{μν}(h)` for `h = φ g`. -/
noncomputable def palatiniFLRWRicci (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  flrwRicci (fun s ↦ Real.sqrt (φ s) * N s) (fun s ↦ Real.sqrt (φ s) * a s)
    (palatiniLapseDeriv N φ N' φ') (palatiniScaleDeriv a φ a' φ')
    (palatiniScaleSecondDeriv a φ a' a'' φ' φ'') t
/-- Definitional formula for `palatiniFLRWRicci`. -/
theorem palatiniFLRWRicci_def (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) (t : ℝ) :
    palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t = flrwRicci (fun s ↦ Real.sqrt (φ s) * N s)
      (fun s ↦ Real.sqrt (φ s) * a s) (palatiniLapseDeriv N φ N' φ')
      (palatiniScaleDeriv a φ a' φ') (palatiniScaleSecondDeriv a φ a' a'' φ' φ'') t := by rfl

/-- Conformal FLRW Ricci scalar `h^{μν} R_{μν}(h)` for `h = φ g`. -/
noncomputable def palatiniFLRWScalar (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  flrwRicciScalar (fun s ↦ Real.sqrt (φ s) * N s) (fun s ↦ Real.sqrt (φ s) * a s)
    (palatiniLapseDeriv N φ N' φ') (palatiniScaleDeriv a φ a' φ')
    (palatiniScaleSecondDeriv a φ a' a'' φ' φ'') t

/-- The covariant Hessian `∇_μ ∇_ν φ = ∂_μ ∂_ν φ - Γ^λ_{μν} ∂_λ φ` of `φ(t)` on FLRW. -/
noncomputable def flrwCovHessian (N a N' a' φ' φ'' : ℝ → ℝ) (t : ℝ) (μ ν : Fin 4) : ℝ :=
  (if μ = 0 ∧ ν = 0 then φ'' t else 0) -
    flrwChristoffel N a N' a' ![t, 0, 0, 0] 0 μ ν * φ' t
/-- Definitional formula for `flrwCovHessian`. -/
theorem flrwCovHessian_def (N a N' a' φ' φ'' : ℝ → ℝ) (t : ℝ) (μ ν : Fin 4) :
    flrwCovHessian N a N' a' φ' φ'' t μ ν = (if μ = 0 ∧ ν = 0 then φ'' t else 0) -
      flrwChristoffel N a N' a' ![t, 0, 0, 0] 0 μ ν * φ' t := by rfl

/-- The d'Alembertian `□_g φ = g^{μν} ∇_μ ∇_ν φ` of `φ(t)` on FLRW. -/
noncomputable def flrwBox (N a N' a' φ' φ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ μ : Fin 4, flrwInvMetric N a ![t, 0, 0, 0] μ μ * flrwCovHessian N a N' a' φ' φ'' t μ μ

/-- Explicit coordinate formula for `□_g φ` on FLRW spacetime. -/
theorem flrwBox_eq (N a N' a' φ' φ'' : ℝ → ℝ) {t : ℝ} (hN : N t ≠ 0) (ha : a t ≠ 0) :
    flrwBox N a N' a' φ' φ'' t =
      -(φ'' t + (3 * a' t / a t - N' t / N t) * φ' t) / (N t) ^ 2 := by
  simp only [flrwBox, Fin.sum_univ_four, flrwInvMetric, flrwCovHessian, flrwChristoffel,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; field_simp [hN, ha]; ring

/-- The volume-weighted d'Alembertian `N a^3 □_g φ` is a total time derivative. -/
theorem flrwVolume_mul_flrwBox_eq_deriv {N a N' a' φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hN : HasDerivAt N (N' t) t) (ha : HasDerivAt a (a' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (hN0 : N t ≠ 0) (ha0 : a t ≠ 0) :
    HasDerivAt (fun s ↦ -(a s) ^ 3 * φ' s / N s)
      (N t * (a t) ^ 3 * flrwBox N a N' a' φ' φ'' t) t := by
  have ha3 : HasDerivAt (fun s ↦ -(a s) ^ 3) (-3 * (a t) ^ 2 * a' t) t := by
    refine ((ha.fun_pow 3).fun_neg).congr_deriv ?_; ring
  refine ((ha3.fun_mul hφ').fun_div hN hN0).congr_deriv ?_
  rw [flrwBox_eq N a N' a' φ' φ'' hN0 ha0]; field_simp [hN0, ha0]; ring

private theorem palatini_ratios {N a φ N' a' a'' φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ : 0 < φ t) (hN : N t ≠ 0) (ha : a t ≠ 0) :
    palatiniLapseDeriv N φ N' φ' t / (Real.sqrt (φ t) * N t) =
        φ' t / (2 * φ t) + N' t / N t ∧
      palatiniScaleDeriv a φ a' φ' t / (Real.sqrt (φ t) * a t) =
        φ' t / (2 * φ t) + a' t / a t ∧
      palatiniScaleSecondDeriv a φ a' a'' φ' φ'' t / (Real.sqrt (φ t) * a t) =
        a'' t / a t + a' t * φ' t / (a t * φ t) + φ'' t / (2 * φ t) -
          (φ' t) ^ 2 / (4 * (φ t) ^ 2) := by
  have hsqrt_ne : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.mpr hφ).ne'
  have hsq : (Real.sqrt (φ t)) ^ 2 = φ t := Real.sq_sqrt hφ.le
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [palatiniLapseDeriv, palatiniScaleDeriv, palatiniScaleSecondDeriv];
      field_simp [hφ.ne', hsqrt_ne, hN, ha];
      rw [show (Real.sqrt (φ t)) ^ 2 = φ t from hsq]; ring)

/-- Exact 4D conformal transformation law for the FLRW Ricci tensor of `h = φ g`. -/
theorem palatiniFLRWRicci_eq_conformal (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) {t : ℝ}
    (hφ : 0 < φ t) (hN : N t ≠ 0) (ha : a t ≠ 0) (μ ν : Fin 4) :
    palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t μ ν =
      flrwRicci N a N' a' a'' t μ ν +
        3 / (2 * (φ t) ^ 2) * ((if μ = 0 then φ' t else 0) * (if ν = 0 then φ' t else 0)) -
        1 / φ t * flrwCovHessian N a N' a' φ' φ'' t μ ν -
        1 / (2 * φ t) * flrwMetric N a ![t, 0, 0, 0] μ ν * flrwBox N a N' a' φ' φ'' t := by
  have hsqrt_ne : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.mpr hφ).ne'
  have hsq : (Real.sqrt (φ t)) ^ 2 = φ t := Real.sq_sqrt hφ.le
  obtain ⟨hrN, hra, hra2⟩ := palatini_ratios (N := N) (a := a) (φ := φ)
    (N' := N') (a' := a') (a'' := a'') (φ' := φ') (φ'' := φ'') hφ hN ha
  have h00 : palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t 0 0 =
      -3 * (palatiniScaleSecondDeriv a φ a' a'' φ' φ'' t / (Real.sqrt (φ t) * a t)) +
        3 * (palatiniScaleDeriv a φ a' φ' t / (Real.sqrt (φ t) * a t)) *
          (palatiniLapseDeriv N φ N' φ' t / (Real.sqrt (φ t) * N t)) := by
    simp only [palatiniFLRWRicci, flrwRicci_zero_zero]; ring
  have hii (i : Fin 3) : palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t i.succ i.succ =
      (a t / N t) ^ 2 *
        (palatiniScaleSecondDeriv a φ a' a'' φ' φ'' t / (Real.sqrt (φ t) * a t) +
          2 * (palatiniScaleDeriv a φ a' φ' t / (Real.sqrt (φ t) * a t)) ^ 2 -
          (palatiniScaleDeriv a φ a' φ' t / (Real.sqrt (φ t) * a t)) *
            (palatiniLapseDeriv N φ N' φ' t / (Real.sqrt (φ t) * N t))) := by
    simp only [palatiniFLRWRicci, flrwRicci_succ_succ]
    field_simp [hsqrt_ne, hN, ha]
  rw [flrwBox_eq N a N' a' φ' φ'' hN ha]
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ ν with rfl | ⟨j, rfl⟩
  · rw [h00, hrN, hra, hra2]
    simp [flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric]
    field_simp [hφ.ne', hN, ha]; ring
  · simp [palatiniFLRWRicci, flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric,
      (Fin.succ_ne_zero j).symm]
  · simp [palatiniFLRWRicci, flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric,
      Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij
      rw [hii i, hrN, hra, hra2]
      fin_cases i <;>
        (simp [flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric];
          field_simp [hφ.ne', hN, ha]; ring)
    · simp [palatiniFLRWRicci, flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric,
        Fin.succ_ne_zero, Fin.succ_inj, hij]

/-- Exact 4D conformal transformation law for the Ricci scalar `R(h)` of `h = φ g` on FLRW. -/
theorem palatiniFLRWScalar_eq (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) {t : ℝ}
    (hφ : 0 < φ t) (hN : N t ≠ 0) (ha : a t ≠ 0) :
    palatiniFLRWScalar N a φ N' a' a'' φ' φ'' t =
      1 / φ t *
        (flrwRicciScalar N a N' a' a'' t +
          3 / (2 * (φ t) ^ 2) * (-(φ' t) ^ 2 / (N t) ^ 2) -
          3 / φ t * flrwBox N a N' a' φ' φ'' t) := by
  have hsqrt_ne : Real.sqrt (φ t) ≠ 0 := (Real.sqrt_pos.mpr hφ).ne'
  obtain ⟨hrN, hra, hra2⟩ := palatini_ratios (N := N) (a := a) (φ := φ)
    (N' := N') (a' := a') (a'' := a'') (φ' := φ') (φ'' := φ'') hφ hN ha
  rw [palatiniFLRWScalar,
    flrwRicciScalar_eq (fun s ↦ Real.sqrt (φ s) * N s) (fun s ↦ Real.sqrt (φ s) * a s)
      (palatiniLapseDeriv N φ N' φ') (palatiniScaleDeriv a φ a' φ')
      (palatiniScaleSecondDeriv a φ a' a'' φ' φ'')
      (mul_ne_zero hsqrt_ne hN) (mul_ne_zero hsqrt_ne ha),
    flrwRicciScalar_eq N a N' a' a'' hN ha, flrwBox_eq N a N' a' φ' φ'' hN ha]
  rw [mul_pow, Real.sq_sqrt hφ.le, ← div_mul_div_comm, hrN, hra, hra2]
  field_simp [hφ.ne', hN, ha]; ring

/-- The Palatini scalar contraction `g^{μν} R_{μν}(h)` equals `φ R(h)`. -/
theorem palatiniMetric_ricci_gTrace_eq (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) {t : ℝ}
    (hφ : 0 < φ t) (hN : N t ≠ 0) (ha : a t ≠ 0) :
    (∑ μ : Fin 4,
        flrwInvMetric N a ![t, 0, 0, 0] μ μ *
          palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t μ μ) =
      flrwRicciScalar N a N' a' a'' t +
        3 / (2 * (φ t) ^ 2) * (-(φ' t) ^ 2 / (N t) ^ 2) -
        3 / φ t * flrwBox N a N' a' φ' φ'' t := by
  simp only [Fin.sum_univ_four, palatiniFLRWRicci_eq_conformal N a φ N' a' a'' φ' φ'' hφ hN ha]
  rw [flrwRicciScalar_eq N a N' a' a'' hN ha, flrwBox_eq N a N' a' φ' φ'' hN ha]
  simp [flrwInvMetric, flrwRicci, flrwCovHessian, flrwChristoffel, flrwMetric]
  field_simp [hφ.ne', hN, ha]; ring

/-- The scalar-tensor FLRW action density `Eq. (6)` on FLRW spacetime. -/
noncomputable def hybridActionDensity (V : ℝ → ℝ) (N a φ N' a' a'' φ' : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  N t * (a t) ^ 3 *
    ((1 + φ t) * flrwRicciScalar N a N' a' a'' t +
      3 / (2 * φ t) * (-(φ' t) ^ 2 / (N t) ^ 2) - V (φ t))

/-- Definitional formula for `hybridActionDensity`. -/
theorem hybridActionDensity_def (V : ℝ → ℝ) (N a φ N' a' a'' φ' : ℝ → ℝ) (t : ℝ) :
    hybridActionDensity V N a φ N' a' a'' φ' t =
      N t * (a t) ^ 3 *
        ((1 + φ t) * flrwRicciScalar N a N' a' a'' t +
          3 / (2 * φ t) * (-(φ' t) ^ 2 / (N t) ^ 2) - V (φ t)) := by rfl

/-- Difference between the Palatini action density and `hybridActionDensity` is `-3 N a^3 □_g φ`. -/
theorem palatiniActionDensity_sub_hybridActionDensity
    (V : ℝ → ℝ) (N a φ N' a' a'' φ' φ'' : ℝ → ℝ) {t : ℝ}
    (hφ : 0 < φ t) (hN : N t ≠ 0) (ha : a t ≠ 0) :
    N t * (a t) ^ 3 *
        (flrwRicciScalar N a N' a' a'' t +
          φ t * (∑ μ : Fin 4,
            flrwInvMetric N a ![t, 0, 0, 0] μ μ *
              palatiniFLRWRicci N a φ N' a' a'' φ' φ'' t μ μ) -
          V (φ t)) -
      hybridActionDensity V N a φ N' a' a'' φ' t =
      -3 * (N t * (a t) ^ 3 * flrwBox N a N' a' φ' φ'' t) := by
  rw [palatiniMetric_ricci_gTrace_eq N a φ N' a' a'' φ' φ'' hφ hN ha, hybridActionDensity]
  field_simp [hφ.ne', hN, ha]; ring

/-! ### 3. Point-Like Lagrangian and Field Equations -/

/-- The point-like cosmological Lagrangian `Eq. (11)` in hybrid metric-Palatini gravity. -/
noncomputable def hybridLagrangian (V : ℝ → ℝ) (N a a' φ φ' : ℝ) : ℝ :=
  1 / N * (6 * a * a' ^ 2 * (1 + φ) + 6 * a ^ 2 * a' * φ' + 3 / (2 * φ) * a ^ 3 * φ' ^ 2) +
    N * a ^ 3 * V φ

/-- Definitional formula for `hybridLagrangian`. -/
theorem hybridLagrangian_def (V : ℝ → ℝ) (N a a' φ φ' : ℝ) :
    hybridLagrangian V N a a' φ φ' =
      1 / N * (6 * a * a' ^ 2 * (1 + φ) + 6 * a ^ 2 * a' * φ' + 3 / (2 * φ) * a ^ 3 * φ' ^ 2) +
        N * a ^ 3 * V φ := by rfl

/-- The scalar-tensor FLRW action density and `-hybridLagrangian` differ by the exact total
time derivative `d/dt (6 (1 + φ) a^2 a' / N)`. -/
theorem hybridActionDensity_add_hybridLagrangian_eq_deriv
    (V : ℝ → ℝ) {N a φ N' a' a'' φ' : ℝ → ℝ} {t : ℝ}
    (hN : HasDerivAt N (N' t) t) (ha : HasDerivAt a (a' t) t)
    (ha' : HasDerivAt a' (a'' t) t) (hφ : HasDerivAt φ (φ' t) t)
    (hN0 : N t ≠ 0) (ha0 : a t ≠ 0) (hφ0 : φ t ≠ 0) :
    HasDerivAt (fun s ↦ 6 * (1 + φ s) * (a s) ^ 2 * a' s / N s)
      (hybridActionDensity V N a φ N' a' a'' φ' t +
        hybridLagrangian V (N t) (a t) (a' t) (φ t) (φ' t)) t := by
  have h1p : HasDerivAt (fun s ↦ 6 * (1 + φ s)) (6 * φ' t) t := by
    convert HasDerivAt.const_mul 6 (HasDerivAt.add (hasDerivAt_const t (1 : ℝ)) hφ) using 1
    ring
  have ha2 : HasDerivAt (fun s ↦ (a s) ^ 2) (2 * a t * a' t) t := by
    convert HasDerivAt.pow ha 2 using 1; ring
  have hnum : HasDerivAt (fun s ↦ 6 * (1 + φ s) * (a s) ^ 2 * a' s)
      ((6 * φ' t * (a t) ^ 2 + 6 * (1 + φ t) * (2 * a t * a' t)) * a' t +
        6 * (1 + φ t) * (a t) ^ 2 * a'' t) t := by
    convert (h1p.mul ha2).mul ha' using 1
  convert hnum.div hN hN0 using 1
  rw [hybridActionDensity, hybridLagrangian, flrwRicciScalar_eq N a N' a' a'' hN0 ha0]
  field_simp [hN0, ha0, hφ0]; ring

/-- The Friedmann constraint equation `Eq. (8)` at lapse `N = 1`. -/
def friedmannEq (V : ℝ → ℝ) (a a' φ φ' : ℝ) : Prop :=
  6 * a * a' ^ 2 * (1 + φ) + 6 * a ^ 2 * a' * φ' + 3 / (2 * φ) * a ^ 3 * φ' ^ 2 -
    a ^ 3 * V φ = 0

/-- Definitional formula for `friedmannEq`. -/
theorem friedmannEq_def (V : ℝ → ℝ) (a a' φ φ' : ℝ) :
    friedmannEq V a a' φ φ' ↔
      6 * a * a' ^ 2 * (1 + φ) + 6 * a ^ 2 * a' * φ' + 3 / (2 * φ) * a ^ 3 * φ' ^ 2 -
        a ^ 3 * V φ = 0 := by rfl

/-- The Raychaudhuri / acceleration equation `Eq. (9)` at lapse `N = 1`. -/
def raychaudhuriEq (V : ℝ → ℝ) (H H' φ φ' φ'' : ℝ) : Prop :=
  4 * (1 + φ) * H' + 4 * H * φ' + 6 * (1 + φ) * H ^ 2 - 3 / 2 * (φ' ^ 2 / φ) +
    2 * φ'' - V φ = 0

/-- Definitional formula for `raychaudhuriEq`. -/
theorem raychaudhuriEq_def (V : ℝ → ℝ) (H H' φ φ' φ'' : ℝ) :
    raychaudhuriEq V H H' φ φ' φ'' ↔
      4 * (1 + φ) * H' + 4 * H * φ' + 6 * (1 + φ) * H ^ 2 - 3 / 2 * (φ' ^ 2 / φ) +
        2 * φ'' - V φ = 0 := by rfl

/-- The Klein–Gordon equation `Eq. (10)` for the scalar field `φ` at lapse `N = 1`. -/
def kleinGordonEq (V' H H' φ φ' φ'' : ℝ) : Prop :=
  3 * (φ'' / φ) - 3 / 2 * (φ' / φ) ^ 2 + 9 * H * (φ' / φ) + 6 * H' + 12 * H ^ 2 -
    V' = 0

/-- Definitional formula for `kleinGordonEq`. -/
theorem kleinGordonEq_def (V' H H' φ φ' φ'' : ℝ) :
    kleinGordonEq V' H H' φ φ' φ'' ↔
      3 * (φ'' / φ) - 3 / 2 * (φ' / φ) ^ 2 + 9 * H * (φ' / φ) + 6 * H' + 12 * H ^ 2 -
        V' = 0 := by rfl

private theorem hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
  ((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp)

/-- Variation of `hybridLagrangian` with respect to `N` at `N = 1` gives `friedmannEq`. -/
theorem partialN_hybridLagrangian_eq_zero_iff_friedmannEq
    (V : ℝ → ℝ) (a a' φ φ' : ℝ) :
    deriv (fun N ↦ hybridLagrangian V N a a' φ φ') 1 = 0 ↔
      friedmannEq V a a' φ φ' := by
  let c := 6 * a * a' ^ 2 * (1 + φ) + 6 * a ^ 2 * a' * φ' + 3 / (2 * φ) * a ^ 3 * φ' ^ 2
  have hinv : HasDerivAt (fun N : ℝ ↦ 1 / N) (-1) 1 := by
    simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hd : HasDerivAt (fun N ↦ hybridLagrangian V N a a' φ φ') (-c + a ^ 3 * V φ) 1 := by
    refine ((hinv.mul_const c).fun_add
      ((hasDerivAt_id (1 : ℝ)).mul_const (a ^ 3 * V φ))).congr_of_eventuallyEq
      (Eventually.of_forall fun N ↦ ?_) |>.congr_deriv (by ring)
    simp [hybridLagrangian, c]; ring
  rw [hd.deriv, friedmannEq_def]
  constructor <;> intro h <;> linarith

/-- Equivalence of the Euler–Lagrange equation for `a` at `N = 1` with `raychaudhuriEq`. -/
theorem eulerLagrange_a_hybridLagrangian_iff_raychaudhuriEq
    (V : ℝ → ℝ) {a a' a'' φ φ' φ'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (ha0 : a t ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ hybridLagrangian V 1 (a s) u (φ s) (φ' s)) (a' s))
        (deriv (fun u ↦ hybridLagrangian V 1 u (a' t) (φ t) (φ' t)) (a t)) t ↔
      raychaudhuriEq V (a' t / a t) ((a'' t * a t - (a' t) ^ 2) / (a t) ^ 2)
        (φ t) (φ' t) (φ'' t) := by
  have hm_eq (s : ℝ) : deriv (fun u ↦ hybridLagrangian V 1 (a s) u (φ s) (φ' s)) (a' s) =
      12 * a s * a' s * (1 + φ s) + 6 * (a s) ^ 2 * φ' s := by
    have hpoly :=
      ((((hasDerivAt_sq_id (a' s)).const_mul (6 * a s)).mul_const (1 + φ s)).fun_add
        (((hasDerivAt_id (a' s)).const_mul (6 * (a s) ^ 2)).mul_const (φ' s))).fun_add
        (hasDerivAt_const (a' s) (3 / (2 * φ s) * (a s) ^ 3 * (φ' s) ^ 2 + (a s) ^ 3 * V (φ s)))
    have hd : HasDerivAt (fun u ↦ hybridLagrangian V 1 (a s) u (φ s) (φ' s))
        (12 * a s * a' s * (1 + φ s) + 6 * (a s) ^ 2 * φ' s) (a' s) := by
      refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · simp [hybridLagrangian]; ring
      · ring
    exact hd.deriv
  have hda : deriv (fun u ↦ hybridLagrangian V 1 u (a' t) (φ t) (φ' t)) (a t) =
      6 * (a' t) ^ 2 * (1 + φ t) + 12 * a t * a' t * φ' t +
        9 / (2 * φ t) * (a t) ^ 2 * (φ' t) ^ 2 + 3 * (a t) ^ 2 * V (φ t) := by
    have hu1 := ((hasDerivAt_id (a t)).mul_const ((a' t) ^ 2 * (1 + φ t))).const_mul 6
    have hu2 := (((hasDerivAt_id (a t)).fun_pow 2).const_mul 6).mul_const (a' t * φ' t)
    have hu3 := (((hasDerivAt_id (a t)).fun_pow 3).const_mul
      (3 / (2 * φ t))).mul_const ((φ' t) ^ 2)
    have hu4 := ((hasDerivAt_id (a t)).fun_pow 3).mul_const (V (φ t))
    have hd : HasDerivAt (fun u ↦ hybridLagrangian V 1 u (a' t) (φ t) (φ' t))
        (6 * (a' t) ^ 2 * (1 + φ t) + 12 * a t * a' t * φ' t +
          9 / (2 * φ t) * (a t) ^ 2 * (φ' t) ^ 2 + 3 * (a t) ^ 2 * V (φ t)) (a t) := by
      refine (((hu1.fun_add hu2).fun_add hu3).fun_add hu4
        ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · simp [hybridLagrangian]; ring
      · simp; ring
    exact hd.deriv
  have hdm : HasDerivAt (fun s ↦ 12 * a s * a' s * (1 + φ s) + 6 * (a s) ^ 2 * φ' s)
      (12 * (a' t) ^ 2 * (1 + φ t) + 12 * a t * a'' t * (1 + φ t) +
        24 * a t * a' t * φ' t + 6 * (a t) ^ 2 * φ'' t) t := by
    have ha2 : HasDerivAt (fun s ↦ (a s) ^ 2) (2 * a t * a' t) t := by
      refine (ha.fun_pow 2).congr_deriv ?_; simp
    have h1p : HasDerivAt (fun s ↦ 1 + φ s) (φ' t) t := hφ.const_add 1
    refine ((((ha.const_mul 12).fun_mul ha').fun_mul h1p).fun_add
      ((ha2.const_mul 6).fun_mul hφ')).congr_deriv ?_
    ring
  have hdiff_id : (12 * (a' t) ^ 2 * (1 + φ t) + 12 * a t * a'' t * (1 + φ t) +
        24 * a t * a' t * φ' t + 6 * (a t) ^ 2 * φ'' t) -
      (6 * (a' t) ^ 2 * (1 + φ t) + 12 * a t * a' t * φ' t +
        9 / (2 * φ t) * (a t) ^ 2 * (φ' t) ^ 2 + 3 * (a t) ^ 2 * V (φ t)) =
      3 * (a t) ^ 2 *
        (4 * (1 + φ t) * ((a'' t * a t - (a' t) ^ 2) / (a t) ^ 2) +
          4 * (a' t / a t) * φ' t + 6 * (1 + φ t) * (a' t / a t) ^ 2 -
          3 / 2 * ((φ' t) ^ 2 / φ t) + 2 * φ'' t - V (φ t)) := by
    field_simp [ha0]; ring
  simp_rw [hm_eq]; rw [hda, raychaudhuriEq_def]
  constructor
  · intro h
    have h0 : 3 * (a t) ^ 2 * _ = 0 := hdiff_id.symm.trans (sub_eq_zero.mpr (hdm.unique h))
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0))
  · intro h
    have h0 := congrArg (fun z ↦ 3 * (a t) ^ 2 * z) h
    rw [mul_zero, ← hdiff_id, sub_eq_zero] at h0
    rw [← h0]; exact hdm

/-- Equivalence of the Euler–Lagrange equation for `φ` at `N = 1` with `kleinGordonEq`. -/
theorem eulerLagrange_phi_hybridLagrangian_iff_kleinGordonEq
    (V : ℝ → ℝ) {V' : ℝ} {a a' a'' φ φ' φ'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (hV : HasDerivAt V V' (φ t)) (ha0 : a t ≠ 0) (hφ0 : φ t ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ hybridLagrangian V 1 (a s) (a' s) (φ s) u) (φ' s))
        (deriv (fun u ↦ hybridLagrangian V 1 (a t) (a' t) u (φ' t)) (φ t)) t ↔
      kleinGordonEq V' (a' t / a t) ((a'' t * a t - (a' t) ^ 2) / (a t) ^ 2)
        (φ t) (φ' t) (φ'' t) := by
  have hm_eq (s : ℝ) : deriv (fun u ↦ hybridLagrangian V 1 (a s) (a' s) (φ s) u) (φ' s) =
      6 * (a s) ^ 2 * a' s + 3 / φ s * (a s) ^ 3 * φ' s := by
    have hpoly :=
      (hasDerivAt_const (φ' s) (6 * a s * (a' s) ^ 2 * (1 + φ s) + (a s) ^ 3 * V (φ s))).fun_add
        (((hasDerivAt_id (φ' s)).const_mul (6 * (a s) ^ 2 * a' s)).fun_add
          ((hasDerivAt_sq_id (φ' s)).const_mul (3 / (2 * φ s) * (a s) ^ 3)))
    have hd : HasDerivAt (fun u ↦ hybridLagrangian V 1 (a s) (a' s) (φ s) u)
        (6 * (a s) ^ 2 * a' s + 3 / φ s * (a s) ^ 3 * φ' s) (φ' s) := by
      refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · simp [hybridLagrangian]; ring
      · ring
    exact hd.deriv
  have hdφ : deriv (fun u ↦ hybridLagrangian V 1 (a t) (a' t) u (φ' t)) (φ t) =
      6 * a t * (a' t) ^ 2 - 3 / (2 * (φ t) ^ 2) * (a t) ^ 3 * (φ' t) ^ 2 +
        (a t) ^ 3 * V' := by
    have h1u : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 (φ t) := (hasDerivAt_id (φ t)).const_add 1
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / (φ t) ^ 2) (φ t) := by
      simpa [one_div, neg_div] using hasDerivAt_inv hφ0
    have hd : HasDerivAt (fun u ↦ hybridLagrangian V 1 (a t) (a' t) u (φ' t))
        (6 * a t * (a' t) ^ 2 - 3 / (2 * (φ t) ^ 2) * (a t) ^ 3 * (φ' t) ^ 2 +
          (a t) ^ 3 * V') (φ t) := by
      have hpoly :=
        (((h1u.const_mul (6 * a t * (a' t) ^ 2)).fun_add
          (hasDerivAt_const (φ t) (6 * (a t) ^ 2 * a' t * φ' t))).fun_add
          (hinv.mul_const (3 / 2 * (a t) ^ 3 * (φ' t) ^ 2))).fun_add
          (hV.const_mul ((a t) ^ 3))
      refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · simp [hybridLagrangian]; ring
      · ring
    exact hd.deriv
  have hdm : HasDerivAt (fun s ↦ 6 * (a s) ^ 2 * a' s + 3 / φ s * (a s) ^ 3 * φ' s)
      (12 * a t * (a' t) ^ 2 + 6 * (a t) ^ 2 * a'' t -
        3 / (φ t) ^ 2 * (a t) ^ 3 * (φ' t) ^ 2 +
        9 / φ t * (a t) ^ 2 * a' t * φ' t + 3 / φ t * (a t) ^ 3 * φ'' t) t := by
    have ha2 : HasDerivAt (fun s ↦ (a s) ^ 2) (2 * a t * a' t) t := by
      refine (ha.fun_pow 2).congr_deriv ?_; simp
    have ha3 : HasDerivAt (fun s ↦ (a s) ^ 3) (3 * (a t) ^ 2 * a' t) t := by
      refine (ha.fun_pow 3).congr_deriv ?_; norm_num
    have hinvφ : HasDerivAt (fun s ↦ 3 / φ s) (-3 * φ' t / (φ t) ^ 2) t := by
      refine ((hasDerivAt_const t (3 : ℝ)).fun_div hφ hφ0).congr_deriv ?_; ring
    have h1 := (ha2.const_mul 6).fun_mul ha'
    have h2 := (hinvφ.fun_mul ha3).fun_mul hφ'
    refine (h1.fun_add h2).congr_deriv ?_; ring
  have hdiff_id : (12 * a t * (a' t) ^ 2 + 6 * (a t) ^ 2 * a'' t -
        3 / (φ t) ^ 2 * (a t) ^ 3 * (φ' t) ^ 2 +
        9 / φ t * (a t) ^ 2 * a' t * φ' t + 3 / φ t * (a t) ^ 3 * φ'' t) -
      (6 * a t * (a' t) ^ 2 - 3 / (2 * (φ t) ^ 2) * (a t) ^ 3 * (φ' t) ^ 2 +
        (a t) ^ 3 * V') =
      (a t) ^ 3 *
        (3 * (φ'' t / φ t) - 3 / 2 * (φ' t / φ t) ^ 2 + 9 * (a' t / a t) * (φ' t / φ t) +
          6 * ((a'' t * a t - (a' t) ^ 2) / (a t) ^ 2) + 12 * (a' t / a t) ^ 2 - V') := by
    field_simp [ha0, hφ0]; ring
  simp_rw [hm_eq]; rw [hdφ, kleinGordonEq_def]
  constructor
  · intro h
    have h0 : (a t) ^ 3 * _ = 0 := hdiff_id.symm.trans (sub_eq_zero.mpr (hdm.unique h))
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha0)
  · intro h
    have h0 := congrArg (fun z ↦ (a t) ^ 3 * z) h
    rw [mul_zero, ← hdiff_id, sub_eq_zero] at h0
    rw [← h0]; exact hdm

/-! ### 4. Conformal-Time (`N = a`) Minisuperspace and Flat Isometry -/

/-- The positive quadrant `(0, ∞) × (0, ∞)` where `a > 0` and `φ > 0`. -/
def hybridDomain : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ 0 < q 1}

@[simp]
theorem mem_hybridDomain_iff (q : Fin 2 → ℝ) :
    q ∈ hybridDomain ↔ 0 < q 0 ∧ 0 < q 1 := by rfl

/-- `hybridDomain` is an open subset of `Fin 2 → ℝ`. -/
theorem isOpen_hybridDomain : IsOpen hybridDomain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- `hybridDomain` is convex. -/
theorem convex_hybridDomain : Convex ℝ hybridDomain := by
  intro x hx y hy a b ha hb hab
  simp only [mem_hybridDomain_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le),
      add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)⟩

/-- The 2×2 matrix of the conformal-time (`N = a`) minisuperspace metric `γ(a, φ)`. -/
noncomputable def hybridMinisuperspaceMatrix (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![12 * (1 + q 1), 6 * q 0; 6 * q 0, 3 * (q 0) ^ 2 / q 1]

/-- Definitional formula for `hybridMinisuperspaceMatrix`. -/
theorem hybridMinisuperspaceMatrix_def (q : Fin 2 → ℝ) :
    hybridMinisuperspaceMatrix q =
      !![12 * (1 + q 1), 6 * q 0; 6 * q 0, 3 * (q 0) ^ 2 / q 1] := by rfl

/-- The explicit inverse matrix `γ(a, φ)⁻¹` of the minisuperspace metric. -/
noncomputable def hybridMinisuperspaceInvMatrix (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 12, -q 1 / (6 * q 0); -q 1 / (6 * q 0), q 1 * (1 + q 1) / (3 * (q 0) ^ 2)]

/-- Definitional formula for `hybridMinisuperspaceInvMatrix`. -/
theorem hybridMinisuperspaceInvMatrix_def (q : Fin 2 → ℝ) :
    hybridMinisuperspaceInvMatrix q =
      !![1 / 12, -q 1 / (6 * q 0); -q 1 / (6 * q 0), q 1 * (1 + q 1) / (3 * (q 0) ^ 2)] := by
  rfl

/-- The minisuperspace metric `γ(a, φ)` as a continuous bilinear form on `Fin 2 → ℝ`. -/
noncomputable def hybridMinisuperspaceMetric (q : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' (hybridMinisuperspaceMatrix q)).toContinuousBilinearMap

/-- Definitional formula for `hybridMinisuperspaceMetric`. -/
theorem hybridMinisuperspaceMetric_def (q : Fin 2 → ℝ) :
    hybridMinisuperspaceMetric q =
      (Matrix.toBilin' (hybridMinisuperspaceMatrix q)).toContinuousBilinearMap := by rfl

@[simp]
theorem hybridMinisuperspaceMetric_apply (q u v : Fin 2 → ℝ) :
    hybridMinisuperspaceMetric q u v =
      12 * (1 + q 1) * (u 0 * v 0) + 6 * q 0 * (u 0 * v 1 + u 1 * v 0) +
        3 * (q 0) ^ 2 / q 1 * (u 1 * v 1) := by
  simp only [hybridMinisuperspaceMetric, LinearMap.toContinuousBilinearMap_apply,
    Matrix.toBilin'_apply, Fin.sum_univ_two, hybridMinisuperspaceMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The algebraic bilinear form underlying `hybridMinisuperspaceMetric q`. -/
theorem toBilinForm_hybridMinisuperspaceMetric (q : Fin 2 → ℝ) :
    (hybridMinisuperspaceMetric q).toBilinForm =
      Matrix.toBilin' (hybridMinisuperspaceMatrix q) := by
  rw [hybridMinisuperspaceMetric_def]
  exact LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap _

/-- Symmetry of `hybridMinisuperspaceMetric q` everywhere. -/
theorem hybridMinisuperspaceMetric_isSymm (q : Fin 2 → ℝ) :
    (hybridMinisuperspaceMetric q).toBilinForm.IsSymm := by
  rw [isSymm_toBilinForm_iff]; intro u v; simp only [hybridMinisuperspaceMetric_apply]; ring

/-- Determinant of `γ(a, φ)` is `36 a^2 / φ`. -/
theorem hybridMinisuperspaceMatrix_det (q : Fin 2 → ℝ) (hφ : q 1 ≠ 0) :
    (hybridMinisuperspaceMatrix q).det = 36 * (q 0) ^ 2 / q 1 := by
  rw [hybridMinisuperspaceMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hφ]; ring

/-- Matrix inverse identity `γ(q) * γ(q)⁻¹ = 1` when `q₀ ≠ 0` and `q₁ ≠ 0`. -/
theorem hybridMinisuperspaceMatrix_mul_inv {q : Fin 2 → ℝ} (ha : q 0 ≠ 0) (hφ : q 1 ≠ 0) :
    hybridMinisuperspaceMatrix q * hybridMinisuperspaceInvMatrix q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hybridMinisuperspaceMatrix, hybridMinisuperspaceInvMatrix, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp [ha, hφ] <;> ring

/-- Strict positivity of the quadratic form `γ_q(v, v)` on `hybridDomain`. -/
theorem hybridMinisuperspaceMetric_pos {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < hybridMinisuperspaceMetric q v v := by
  rcases hq with ⟨ha, hφ⟩
  have hsq : hybridMinisuperspaceMetric q v v =
      12 * v 0 ^ 2 + 12 * q 1 * (v 0 + q 0 / (2 * q 1) * v 1) ^ 2 := by
    rw [hybridMinisuperspaceMetric_apply]; field_simp [hφ.ne']; ring
  rw [hsq]
  have h1 : 0 ≤ 12 * v 0 ^ 2 := by positivity
  have h2 : 0 ≤ 12 * q 1 * (v 0 + q 0 / (2 * q 1) * v 1) ^ 2 := by positivity
  rcases lt_or_eq_of_le h1 with h1pos | h1zero
  · linarith
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
    have hv1 : v 1 ≠ 0 := fun hv1z ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1z])
    have hne : v 0 + q 0 / (2 * q 1) * v 1 ≠ 0 := by
      rw [hv0, zero_add]
      exact mul_ne_zero (div_ne_zero ha.ne' (mul_ne_zero two_ne_zero hφ.ne')) hv1
    have h12 : (0 : ℝ) < 12 := by norm_num
    linarith [mul_pos (mul_pos h12 hφ) (sq_pos_of_ne_zero hne)]

/-- Positive definiteness of `hybridMinisuperspaceMatrix q` on `hybridDomain`. -/
theorem hybridMinisuperspaceMatrix_posDef {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    (hybridMinisuperspaceMatrix q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hybridMinisuperspaceMatrix]
  · have hpos := hybridMinisuperspaceMetric_pos hq hv
    rw [hybridMinisuperspaceMetric_def, LinearMap.toContinuousBilinearMap_apply,
      Matrix.toBilin'_apply'] at hpos
    exact hpos

/-- Invertibility of `hybridMinisuperspaceMetric q` as a continuous linear map on `hybridDomain`. -/
theorem hybridMinisuperspaceMetric_isInvertible {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    (hybridMinisuperspaceMetric q).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos fun _ hv ↦ hybridMinisuperspaceMetric_pos hq hv

/-- Nondegeneracy of `hybridMinisuperspaceMetric q` on `hybridDomain`. -/
theorem hybridMinisuperspaceMetric_nondegenerate {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    (hybridMinisuperspaceMetric q).toBilinForm.Nondegenerate :=
  ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
    (hybridMinisuperspaceMetric_isInvertible hq)

/-- Explicit coordinate formula for `(hybridMinisuperspaceMetric q).inverse` on `hybridDomain`. -/
theorem hybridMinisuperspaceMetric_inverse_apply {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (p : StrongDual ℝ (Fin 2 → ℝ)) (i : Fin 2) :
    (hybridMinisuperspaceMetric q).inverse p i =
      ∑ j : Fin 2, hybridMinisuperspaceInvMatrix q i j * p (Pi.single j 1) := by
  let v : Fin 2 → ℝ := fun k ↦
    ∑ j : Fin 2, hybridMinisuperspaceInvMatrix q k j * p (Pi.single j 1)
  have hv : hybridMinisuperspaceMetric q v = p := by
    ext w
    have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    have hcomp (k : Fin 2) :
        hybridMinisuperspaceMetric q v (Pi.single k 1) = p (Pi.single k 1) := by
      rcases hq with ⟨ha, hφ⟩
      fin_cases k <;>
        simp [v, hybridMinisuperspaceMetric_apply, hybridMinisuperspaceInvMatrix,
          Fin.sum_univ_two] <;> field_simp [ha.ne', hφ.ne'] <;> ring
    conv_lhs => rw [hw, map_add, map_smul, map_smul, hcomp 0, hcomp 1]
    conv_rhs => rw [hw, map_add, map_smul, map_smul]
  have hinv := congrArg (fun φ ↦ (hybridMinisuperspaceMetric q).inverse φ i) hv
  rw [(hybridMinisuperspaceMetric_isInvertible hq).inverse_apply_self] at hinv
  exact hinv.symm

private noncomputable def basisBilin2 (i j : Fin 2) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)

private theorem hybridMinisuperspaceMetric_eq_comb (q : Fin 2 → ℝ) :
    hybridMinisuperspaceMetric q =
      (12 * (1 + q 1)) • basisBilin2 0 0 +
        (6 * q 0) • (basisBilin2 0 1 + basisBilin2 1 0) +
        (3 * (q 0) ^ 2 / q 1) • basisBilin2 1 1 := by
  ext u v; simp [basisBilin2, Fin.isValue]; ring

/-- Smoothness (`C^∞`) of `hybridMinisuperspaceMetric` on `hybridDomain`. -/
theorem contDiffOn_hybridMinisuperspaceMetric :
    ContDiffOn ℝ ∞ hybridMinisuperspaceMetric hybridDomain := by
  have hp0 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 0) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 1) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffOn
  have hc00 := (contDiffOn_const (c := (12 : ℝ))).mul
    ((contDiffOn_const (c := (1 : ℝ))).add hp1)
  have hc01 := (contDiffOn_const (c := (6 : ℝ))).mul hp0
  have hc11 := ((contDiffOn_const (c := (3 : ℝ))).mul (hp0.pow 2)).div hp1
    fun _ hq ↦ hq.2.ne'
  have hsum := ((hc00.smul (contDiffOn_const (c := basisBilin2 0 0))).add
    (hc01.smul (contDiffOn_const (c := basisBilin2 0 1 + basisBilin2 1 0)))).add
    (hc11.smul (contDiffOn_const (c := basisBilin2 1 1)))
  exact hsum.congr fun q _ ↦ hybridMinisuperspaceMetric_eq_comb q

/-- The effective potential `U(a, φ) = -a^4 V(φ)` in conformal time `N = a`. -/
def hybridEffPotential (V : ℝ → ℝ) (q : Fin 2 → ℝ) : ℝ := -(q 0) ^ 4 * V (q 1)

@[simp]
theorem hybridEffPotential_apply (V : ℝ → ℝ) (q : Fin 2 → ℝ) :
    hybridEffPotential V q = -(q 0) ^ 4 * V (q 1) := by rfl

/-- The conformal-time (`N = a`) mechanical Lagrangian `T - U` built from
`TauCeti.kineticLagrangian hybridMinisuperspaceMetric`. -/
noncomputable def hybridGaugeLagrangian (V : ℝ → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  TauCeti.kineticLagrangian hybridMinisuperspaceMetric x - hybridEffPotential V x.1

/-- Definitional formula for `hybridGaugeLagrangian`. -/
theorem hybridGaugeLagrangian_def (V : ℝ → ℝ) :
    hybridGaugeLagrangian V = fun x ↦
      TauCeti.kineticLagrangian hybridMinisuperspaceMetric x - hybridEffPotential V x.1 := by
  rfl

@[simp]
theorem hybridGaugeLagrangian_apply (V : ℝ → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    hybridGaugeLagrangian V x =
      TauCeti.kineticLagrangian hybridMinisuperspaceMetric x - hybridEffPotential V x.1 := by
  rfl

/-- On `hybridDomain`, `hybridGaugeLagrangian` coincides with `hybridLagrangian` at `N = a`. -/
theorem hybridGaugeLagrangian_eq_hybridLagrangian (V : ℝ → ℝ) {q v : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) :
    hybridGaugeLagrangian V (q, v) =
      hybridLagrangian V (q 0) (q 0) (v 0) (q 1) (v 1) := by
  simp only [hybridGaugeLagrangian, TauCeti.kineticLagrangian_apply,
    hybridMinisuperspaceMetric_apply, hybridEffPotential_apply, hybridLagrangian]
  field_simp [hq.1.ne', hq.2.ne']; ring

/-- The flat-coordinates diffeomorphism `(a, φ) ↦ (a, a √φ)`. -/
noncomputable def hybridToCartesian (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0, q 0 * Real.sqrt (q 1)]

/-- Definitional formula for `hybridToCartesian`. -/
theorem hybridToCartesian_def (q : Fin 2 → ℝ) :
    hybridToCartesian q = ![q 0, q 0 * Real.sqrt (q 1)] := by rfl

/-- The inverse diffeomorphism `(z₀, z₁) ↦ (z₀, (z₁ / z₀)^2)`. -/
noncomputable def cartesianToHybrid (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0, (z 1 / z 0) ^ 2]

/-- Definitional formula for `cartesianToHybrid`. -/
theorem cartesianToHybrid_def (z : Fin 2 → ℝ) :
    cartesianToHybrid z = ![z 0, (z 1 / z 0) ^ 2] := by rfl

@[simp] theorem hybridToCartesian_zero (q : Fin 2 → ℝ) : hybridToCartesian q 0 = q 0 := by
  simp [hybridToCartesian]

@[simp] theorem hybridToCartesian_one (q : Fin 2 → ℝ) :
    hybridToCartesian q 1 = q 0 * Real.sqrt (q 1) := by simp [hybridToCartesian]

@[simp] theorem cartesianToHybrid_zero (z : Fin 2 → ℝ) : cartesianToHybrid z 0 = z 0 := by
  simp [cartesianToHybrid]

@[simp] theorem cartesianToHybrid_one (z : Fin 2 → ℝ) :
    cartesianToHybrid z 1 = (z 1 / z 0) ^ 2 := by simp [cartesianToHybrid]

/-- `hybridToCartesian` maps `hybridDomain` into `hybridDomain`. -/
theorem hybridToCartesian_mem_hybridDomain {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    hybridToCartesian q ∈ hybridDomain := ⟨hq.1, mul_pos hq.1 (Real.sqrt_pos.mpr hq.2)⟩

/-- `cartesianToHybrid` maps `hybridDomain` into `hybridDomain`. -/
theorem cartesianToHybrid_mem_hybridDomain {z : Fin 2 → ℝ} (hz : z ∈ hybridDomain) :
    cartesianToHybrid z ∈ hybridDomain := ⟨hz.1, sq_pos_of_pos (div_pos hz.2 hz.1)⟩

/-- Left inverse identity `cartesianToHybrid (hybridToCartesian q) = q` on `hybridDomain`. -/
theorem cartesianToHybrid_hybridToCartesian {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    cartesianToHybrid (hybridToCartesian q) = q := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hq.1.ne', Real.sq_sqrt hq.2.le]

/-- Right inverse identity `hybridToCartesian (cartesianToHybrid z) = z` on `hybridDomain`. -/
theorem hybridToCartesian_cartesianToHybrid {z : Fin 2 → ℝ} (hz : z ∈ hybridDomain) :
    hybridToCartesian (cartesianToHybrid z) = z := by
  ext i; fin_cases i <;>
    simp [Real.sqrt_sq (div_pos hz.2 hz.1).le, mul_div_cancel₀ _ hz.1.ne']

/-- Smoothness (`C^∞`) of `hybridToCartesian` on `hybridDomain`. -/
theorem contDiffOn_hybridToCartesian :
    ContDiffOn ℝ ∞ hybridToCartesian hybridDomain := by
  have hp0 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 0) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 1) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffOn
  have hsqrt : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ Real.sqrt (q 1)) hybridDomain := fun q hq ↦
    ((Real.contDiffAt_sqrt hq.2.ne').comp q (hp1.contDiffAt (isOpen_hybridDomain.mem_nhds hq))
      ).contDiffWithinAt
  have hvec : ContDiffOn ℝ ∞
      (fun q : Fin 2 → ℝ ↦ q 0 • (Pi.single 0 1 : Fin 2 → ℝ) +
        (q 0 * Real.sqrt (q 1)) • (Pi.single 1 1 : Fin 2 → ℝ)) hybridDomain :=
    (hp0.smul contDiffOn_const).add ((hp0.mul hsqrt).smul contDiffOn_const)
  refine hvec.congr fun q _ ↦ ?_; ext i; fin_cases i <;> simp

/-- Smoothness (`C^∞`) of `cartesianToHybrid` on `hybridDomain`. -/
theorem contDiffOn_cartesianToHybrid :
    ContDiffOn ℝ ∞ cartesianToHybrid hybridDomain := by
  have hp0 : ContDiffOn ℝ ∞ (fun z : Fin 2 → ℝ ↦ z 0) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun z : Fin 2 → ℝ ↦ z 1) hybridDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffOn
  have hcomp1 := (hp1.div hp0 fun _ hz ↦ hz.1.ne').pow 2
  have hvec : ContDiffOn ℝ ∞
      (fun z : Fin 2 → ℝ ↦ z 0 • (Pi.single 0 1 : Fin 2 → ℝ) +
        ((z 1 / z 0) ^ 2) • (Pi.single 1 1 : Fin 2 → ℝ)) hybridDomain :=
    (hp0.smul contDiffOn_const).add (hcomp1.smul contDiffOn_const)
  refine hvec.congr fun z _ ↦ ?_; ext i; fin_cases i <;> simp

/-- Explicit Jacobian of `hybridToCartesian` at `q ∈ hybridDomain`. -/
theorem hasFDerivAt_hybridToCartesian {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    HasFDerivAt hybridToCartesian
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (Pi.single 0 1) +
        (Real.sqrt (q 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (q 0 / (2 * Real.sqrt (q 1))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 1 1)) q := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsqrt : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 1))
      ((1 / (2 * Real.sqrt (q 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) q :=
    (Real.hasDerivAt_sqrt hq.2.ne').comp_hasFDerivAt q hp1
  have hvec := (hp0.smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).add
    ((hp0.mul hsqrt).smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
  refine (hvec.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp
  · ext v i; fin_cases i <;> simp; ring

/-- The constant flat metric `12 • I_2` on `Fin 2 → ℝ`. -/
noncomputable def flatMinisuperspaceMetric : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (12 : ℝ) • (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousBilinearMap

/-- Definitional formula for `flatMinisuperspaceMetric`. -/
theorem flatMinisuperspaceMetric_def :
    flatMinisuperspaceMetric =
      (12 : ℝ) • (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousBilinearMap := by
  rfl

@[simp]
theorem flatMinisuperspaceMetric_apply (u w : Fin 2 → ℝ) :
    flatMinisuperspaceMetric u w = 12 * (u 0 * w 0 + u 1 * w 1) := by
  simp [flatMinisuperspaceMetric, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- `flatMinisuperspaceMetric` coincides with `12 • inner` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem flatMinisuperspaceMetric_eq_inner (u w : Fin 2 → ℝ) :
    flatMinisuperspaceMetric u w =
      12 * inner ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm u)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm w) := by
  rw [flatMinisuperspaceMetric_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Pullback of the constant flat metric `12 • inner` under `hybridToCartesian` equals
`hybridMinisuperspaceMetric` on `hybridDomain`. -/
theorem hybridMinisuperspaceMetric_pullback_eq_flat {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (u w : Fin 2 → ℝ) :
    flatMinisuperspaceMetric (fderiv ℝ hybridToCartesian q u)
        (fderiv ℝ hybridToCartesian q w) =
      hybridMinisuperspaceMetric q u w := by
  rw [(hasFDerivAt_hybridToCartesian hq).fderiv]
  have hsqrt_ne : Real.sqrt (q 1) ≠ 0 := (Real.sqrt_pos.mpr hq.2).ne'
  simp only [flatMinisuperspaceMetric_apply, hybridMinisuperspaceMetric_apply, add_apply,
    smulRight_apply, smul_apply, proj_apply, smul_eq_mul]
  norm_num; field_simp [hsqrt_ne, hq.2.ne']; rw [Real.sq_sqrt hq.2.le]; ring

/-- Kinetic Lagrangian in flat coordinates `(z₀, z₁) = (a, a √φ)` equals
`6 * ((z'₀)^2 + (z'₁)^2)` and matches `kineticLagrangian hybridMinisuperspaceMetric`. -/
theorem kineticLagrangian_hybridToCartesian {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (v : Fin 2 → ℝ) :
    TauCeti.kineticLagrangian (fun _ ↦ flatMinisuperspaceMetric)
        (hybridToCartesian q, fderiv ℝ hybridToCartesian q v) =
      6 * ((fderiv ℝ hybridToCartesian q v 0) ^ 2 +
        (fderiv ℝ hybridToCartesian q v 1) ^ 2) ∧
      TauCeti.kineticLagrangian (fun _ ↦ flatMinisuperspaceMetric)
        (hybridToCartesian q, fderiv ℝ hybridToCartesian q v) =
      TauCeti.kineticLagrangian hybridMinisuperspaceMetric (q, v) := by
  refine ⟨?_, ?_⟩
  · simp only [TauCeti.kineticLagrangian_apply, flatMinisuperspaceMetric_apply]; ring
  · simp only [TauCeti.kineticLagrangian_apply]
    rw [hybridMinisuperspaceMetric_pullback_eq_flat hq v v]

/-- Open phase domain `hybridDomain × StrongDual ℝ (Fin 2 → ℝ)` in cotangent space. -/
def hybridPhaseDomain :
    TopologicalSpace.Opens ((Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :=
  ⟨{z | z.1 ∈ hybridDomain}, isOpen_hybridDomain.preimage continuous_fst⟩

@[simp]
theorem mem_hybridPhaseDomain_iff (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    z ∈ hybridPhaseDomain ↔ z.1 ∈ hybridDomain := by rfl

/-- The conformal-time Hamiltonian `H(q, p)` defined by the Legendre transform of
`hybridGaugeLagrangian V`. -/
noncomputable def hybridHamiltonian (V : ℝ → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  TauCeti.legendreHamiltonian (hybridGaugeLagrangian V)
    (fun y ↦ (hybridMinisuperspaceMetric y.1).inverse y.2) z

/-- Definitional formula for `hybridHamiltonian`. -/
theorem hybridHamiltonian_def (V : ℝ → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    hybridHamiltonian V z =
      TauCeti.legendreHamiltonian (hybridGaugeLagrangian V)
        (fun y ↦ (hybridMinisuperspaceMetric y.1).inverse y.2) z := by rfl

/-- Explicit coordinate formula for `hybridHamiltonian V` on `hybridPhaseDomain`. -/
theorem hybridHamiltonian_apply_hybridDomain (V : ℝ → ℝ)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain) :
    hybridHamiltonian V z =
      1 / 24 * (z.2 (Pi.single 0 1)) ^ 2 -
        z.1 1 / (6 * z.1 0) * (z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1)) +
        z.1 1 * (1 + z.1 1) / (6 * (z.1 0) ^ 2) * (z.2 (Pi.single 1 1)) ^ 2 -
        (z.1 0) ^ 4 * V (z.1 1) := by
  rcases z with ⟨q, p⟩
  rw [mem_hybridPhaseDomain_iff] at hz
  rw [hybridHamiltonian, TauCeti.legendreHamiltonian_apply, hybridGaugeLagrangian,
    TauCeti.kineticLagrangian_apply, hybridEffPotential_apply]
  have hinv := hybridMinisuperspaceMetric_isInvertible hz
  rw [hinv.self_apply_inverse p]
  have hpe : p ((hybridMinisuperspaceMetric q).inverse p) =
      p (Pi.single 0 1) * ((hybridMinisuperspaceMetric q).inverse p 0) +
        p (Pi.single 1 1) * ((hybridMinisuperspaceMetric q).inverse p 1) := by
    have hvec : (hybridMinisuperspaceMetric q).inverse p =
        ((hybridMinisuperspaceMetric q).inverse p 0) • Pi.single 0 (1 : ℝ) +
          ((hybridMinisuperspaceMetric q).inverse p 1) • Pi.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hvec, map_add, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]
  rw [show p ((hybridMinisuperspaceMetric q).inverse p) -
      (p ((hybridMinisuperspaceMetric q).inverse p) / 2 - -(q 0) ^ 4 * V (q 1)) =
      p ((hybridMinisuperspaceMetric q).inverse p) / 2 - (q 0) ^ 4 * V (q 1) by ring,
    hpe, hybridMinisuperspaceMetric_inverse_apply hz p 0,
    hybridMinisuperspaceMetric_inverse_apply hz p 1]
  simp only [Fin.sum_univ_two, hybridMinisuperspaceInvMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hz.1.ne', hz.2.ne']; ring

/-- The Legendre map of `hybridGaugeLagrangian V` agrees with `(q, γ_q(v, ·))`. -/
@[simp]
theorem linearLegendreMap_hybridGaugeLagrangian (V : ℝ → ℝ) (q v : Fin 2 → ℝ) :
    TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v) =
      (q, hybridMinisuperspaceMetric q v) := by
  refine Prod.ext (TauCeti.linearLegendreMap_fst _ _) ?_
  rw [TauCeti.linearLegendreMap_snd]
  have hf : (fun u ↦ hybridGaugeLagrangian V (q, u)) =
      fun u ↦ TauCeti.kineticLagrangian hybridMinisuperspaceMetric (q, u) -
        hybridEffPotential V q := rfl
  rw [hf, fderiv_sub_const]
  exact TauCeti.fderiv_kineticLagrangian_snd (hybridMinisuperspaceMetric_isSymm q) v

/-- Equivalence between Hamilton's equations for `hybridHamiltonian V` w.r.t.
`TauCeti.strongDualCotangentSymplecticForm` and the Euler–Lagrange equations for
`hybridGaugeLagrangian V` on `hybridDomain`. -/
theorem hasDerivAt_linearLegendreMap_hybridGaugeLagrangian_iff
    {V : ℝ → ℝ} {q v : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hq_dom : q t ∈ hybridDomain) (hV : DifferentiableAt ℝ V (q t 1)) :
    HasDerivAt
        (fun s ↦ TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q s, v s))
        ((TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).hamiltonianVectorField
          (hybridHamiltonian V)
          (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q t, v t))) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦ hybridGaugeLagrangian V (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ hybridGaugeLagrangian V (y, v t)) (q t)) t := by
  have hg_diff : DifferentiableAt ℝ hybridMinisuperspaceMetric (q t) :=
    (contDiffOn_hybridMinisuperspaceMetric.differentiableOn (by simp) (q t) hq_dom
      ).differentiableAt (isOpen_hybridDomain.mem_nhds hq_dom)
  have hU_diff : DifferentiableAt ℝ (hybridEffPotential V) (q t) := by
    have hp0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) (q t) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hp1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) (q t) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    exact (hp0.pow 4).neg.mul (hV.comp (q t) hp1)
  have hU_prod : DifferentiableAt ℝ (hybridEffPotential V ∘ Prod.fst) (q t, v t) :=
    hU_diff.comp (q t, v t) differentiableAt_fst
  change DifferentiableAt ℝ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ hybridEffPotential V x.1)
    (q t, v t) at hU_prod
  have hL_diff : DifferentiableAt ℝ (hybridGaugeLagrangian V) (q t, v t) :=
    (hg_diff.kineticLagrangian.sub hU_prod).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hinv := hybridMinisuperspaceMetric_isInvertible hq_dom
  have hw : DifferentiableAt ℝ
      (fun z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) ↦
        (hybridMinisuperspaceMetric z.1).inverse z.2)
      (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q t, v t)) := by
    rw [linearLegendreMap_hybridGaugeLagrangian]
    have h1 : DifferentiableAt ℝ (hybridMinisuperspaceMetric ∘ Prod.fst)
        (q t, hybridMinisuperspaceMetric (q t) (v t)) :=
      hg_diff.comp (q t, hybridMinisuperspaceMetric (q t) (v t)) differentiableAt_fst
    change DifferentiableAt ℝ
        (fun z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) ↦ hybridMinisuperspaceMetric z.1)
        (q t, hybridMinisuperspaceMetric (q t) (v t)) at h1
    have hi : DifferentiableAt ℝ ContinuousLinearMap.inverse
        (hybridMinisuperspaceMetric (q t)) :=
      (hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
    exact (hi.comp (q t, hybridMinisuperspaceMetric (q t) (v t)) h1).clm_apply
      differentiableAt_snd
  have hwv : (hybridMinisuperspaceMetric
        (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q t, v t)).1).inverse
      (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q t, v t)).2 = v t := by
    rw [linearLegendreMap_hybridGaugeLagrangian]; exact hinv.inverse_apply_self (v t)
  exact TauCeti.hasDerivAt_linearLegendreMap_iff hw hL_diff hwv

end Papers.arxiv_2011_05615
