module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2007_11785.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Galerkin System, Hamiltonian Gradients, and Explicit Control Law

Formalizes the finite-dimensional Galerkin reduction, Pontryagin Hamiltonian calculus, and
explicit box-constrained control law from Sections 3.1–3.2 of `arXiv:2007.11785v1`:

- Galerkin cubic interaction tensor `B_{jk}^i`, control coupling matrix `M_{ij}`, state vector
  field `f(ξ, Γ)`, costate vector field `g(ξ, z)`, and coordinate-to-`L²` equivalence.
- Galerkin Pontryagin Hamiltonian `H_G` via `Dynamics.pontryaginHamiltonian`, `C¹` regularity
  of the nonlinear Galerkin drift field, and exact gradients `∇_z H_G = f`, `-∇_ξ H_G = g`,
  and `∇_Γ H_G = κ • Γ + M z`.
- Explicit box-constrained optimal control law `h_j(w)` matching `Set.projIcc` and
  `Dynamics.quadControlMinimizer`, exact equivalence with Hamiltonian minimization on the
  control box, and the unconstrained optimality characterization.

## Main declarations

- `galerkinCubicTensor`, `galerkinCubicTensor_symm_jk`, `galerkinCubicTensor_symm_ij`,
  `galerkinCubicTensor_symm_ik`, `galerkinControlMatrix`, `galerkinControlOp`,
  `galerkinDriftField`, `galerkinField`, `galerkinCostateField`, `galerkinProjection`,
  `inner_kpphNonlin_eq`, `hasDerivAt_galerkin_coord_iff_L2`.
- `galerkinRunningCost`, `galerkinHamiltonian`, `galerkinJacobian`,
  `hasFDerivAt_galerkinDriftField`, `continuous_galerkinJacobian`,
  `contDiff_galerkinDriftField`, `neg_adjoint_galerkinJacobian_sub_eq_costateField`,
  `hasGradientAt_galerkinHamiltonian_costate`, `hasGradientAt_galerkinHamiltonian_state`,
  `hasGradientAt_galerkinHamiltonian_control`.
- `controlBox`, `galerkinControlLaw`, `galerkinControlLaw_eq_projIcc`,
  `galerkinControlLaw_eq_quadControlMinimizer`, `isMinOn_galerkinHamiltonian_iff_controlLaw`,
  `isMin_galerkinHamiltonian_unconstrained_iff_gradient_zero`,
  `isMin_galerkinHamiltonian_unconstrained_iff_eq`, `galerkinControlLaw_eq_unconstrained`.

## Source correspondence

Formalizes Sections 3.1–3.2 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 520–720):

- eq. (3.4): `galerkinCubicTensor`, `galerkinCubicTensor_symm_jk`.
- eq. (3.5): `galerkinControlMatrix`, `galerkinControlOp`.
- eq. (3.6), eq. (3.17): `galerkinField`,
  `hasDerivAt_galerkin_coord_iff_L2`.
- eq. (3.16): `galerkinHamiltonian`.
- eq. (3.21): `galerkinCostateField`, `hasGradientAt_galerkinHamiltonian_state`,
  `hasGradientAt_galerkinHamiltonian_costate`, `hasGradientAt_galerkinHamiltonian_control`.
- eq. (3.23)–eq. (3.27): `galerkinControlLaw`,
  `isMinOn_galerkinHamiltonian_iff_controlLaw`.
- Remark 3.2, eq. (3.30),
  eq. (3.31):
  `isMin_galerkinHamiltonian_unconstrained_iff_gradient_zero`,
  `isMin_galerkinHamiltonian_unconstrained_iff_eq`, `galerkinControlLaw_eq_unconstrained`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace Matrix
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Galerkin cubic tensor, control matrix, and vector fields -/

section GalerkinSystem

variable {d N K : ℕ}

/-- Galerkin cubic interaction tensor `B_{jk}^i = -∫_Ω ν(x) e_i(x) e_j(x) e_k(x) dx`. -/
noncomputable def galerkinCubicTensor (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i j k : Fin N) : ℝ :=
  -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x * e i x * e j x * e k x

theorem galerkinCubicTensor_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i j k : Fin N) :
    galerkinCubicTensor Ω ν e i j k =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x * e i x * e j x * e k x := rfl

/-- Symmetry of `B_{jk}^i` in the lower indices `j` and `k`. -/
theorem galerkinCubicTensor_symm_jk (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i j k : Fin N) :
    galerkinCubicTensor Ω ν e i j k = galerkinCubicTensor Ω ν e i k j := by
  simp only [galerkinCubicTensor_def]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  ring

/-- Symmetry of `B_{jk}^i` in the indices `i` and `j`. -/
theorem galerkinCubicTensor_symm_ij (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i j k : Fin N) :
    galerkinCubicTensor Ω ν e i j k = galerkinCubicTensor Ω ν e j i k := by
  simp only [galerkinCubicTensor_def]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  ring

/-- Symmetry of `B_{jk}^i` in the indices `i` and `k`. -/
theorem galerkinCubicTensor_symm_ik (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (i j k : Fin N) :
    galerkinCubicTensor Ω ν e i j k = galerkinCubicTensor Ω ν e k j i := by
  simp only [galerkinCubicTensor_def]
  congr 1
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  ring

/-- `K × N` Galerkin control coupling matrix `M_{ij} = ⟪φ_i, e_j⟫_{L²(Ω)}`. -/
noncomputable def galerkinControlMatrix (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin K → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (e : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪φ i, e j⟫_ℝ

@[simp]
theorem galerkinControlMatrix_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (φ : Fin K → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (e : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (i : Fin K) (j : Fin N) :
    galerkinControlMatrix Ω φ e i j = ⟪φ i, e j⟫_ℝ := rfl

/-- Continuous linear control input operator `Γ ↦ Mᵀ Γ` from `ℝ^K` to `ℝ^N`. -/
noncomputable def galerkinControlOp (M : Matrix (Fin K) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Γ ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin K, M j i * Γ j
      map_add' := fun Γ₁ Γ₂ ↦ by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Γ ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }

@[simp]
theorem galerkinControlOp_apply (M : Matrix (Fin K) (Fin N) ℝ)
    (Γ : EuclideanSpace ℝ (Fin K)) (i : Fin N) :
    galerkinControlOp M Γ i = ∑ j : Fin K, M j i * Γ j := rfl

/-- Inner-product duality `⟪z, Mᵀ Γ⟫ = ⟪M z, Γ⟫` for `galerkinControlOp`. -/
theorem inner_galerkinControlOp (M : Matrix (Fin K) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    ⟪z, galerkinControlOp M Γ⟫_ℝ = ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp z), Γ⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, galerkinControlOp_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Hilbert adjoint of `galerkinControlOp M` is `z ↦ M *ᵥ z`. -/
theorem adjoint_galerkinControlOp_apply (M : Matrix (Fin K) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    (galerkinControlOp M).adjoint z = WithLp.toLp 2 (M *ᵥ WithLp.ofLp z) := by
  refine ext_inner_right ℝ fun Γ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_galerkinControlOp]

/-- Nonlinear drift vector field `f₀(ξ)` of the `N`-mode Galerkin system (without control). -/
noncomputable def galerkinDriftField (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    -(lam i) * ξ i + ∑ j : Fin N, ∑ k : Fin N, B i j k * ξ j * ξ k -
      δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ρ (∑ j : Fin N, ξ j * e j x) * e i x

@[simp]
theorem galerkinDriftField_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    galerkinDriftField Ω lam B δ ρ e ξ i =
      -(lam i) * ξ i + ∑ j : Fin N, ∑ k : Fin N, B i j k * ξ j * ξ k -
        δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ρ (∑ j : Fin N, ξ j * e j x) * e i x := rfl

/-- Controlled `N`-mode Galerkin state vector field `f(ξ, Γ) = f₀(ξ) + Mᵀ Γ`. -/
noncomputable def galerkinField (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin N) :=
  galerkinDriftField Ω lam B δ ρ e ξ + galerkinControlOp M Γ

theorem galerkinField_eq_drift_add_control (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    galerkinField Ω lam B δ ρ e M ξ Γ =
      galerkinDriftField Ω lam B δ ρ e ξ + galerkinControlOp M Γ := rfl

@[simp]
theorem galerkinField_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) (i : Fin N) :
    galerkinField Ω lam B δ ρ e M ξ Γ i =
      -(lam i) * ξ i + ∑ j : Fin N, ∑ k : Fin N, B i j k * ξ j * ξ k -
        δ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ρ (∑ j : Fin N, ξ j * e j x) * e i x) +
        ∑ j : Fin K, M j i * Γ j := rfl

/-- Costate vector field `g(ξ, z) = -∇_ξ H_G(ξ, z, Γ)` for the `N`-mode Galerkin PMP system. -/
noncomputable def galerkinCostateField (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    -(ξ i - P i) - ∑ j : Fin N, z j *
      ((if i = j then -(lam i) else 0) +
        ∑ k : Fin N, (B j i k + B j k i) * ξ k -
        δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x)

@[simp]
theorem galerkinCostateField_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    galerkinCostateField Ω lam B δ ρ e P ξ z i =
      -(ξ i - P i) - ∑ j : Fin N, z j *
        ((if i = j then -(lam i) else 0) +
          ∑ k : Fin N, (B j i k + B j k i) * ξ k -
          δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) := rfl

/-- Orthogonal Galerkin projection `Π_N v = ∑ i, ⟪v, e_i⟫ • e_i` onto the span of `e`. -/
noncomputable def galerkinProjection {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (e : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin N, (innerSL ℝ (e i)).smulRight (e i)

@[simp]
theorem galerkinProjection_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (e : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    galerkinProjection e v = ∑ i : Fin N, ⟪v, e i⟫_ℝ • e i := by
  simp only [galerkinProjection, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]

/-- Inner product of the KPPH nonlinearity `-ν y_N² - δ ρ(y_N)` against `e_i` equals the Galerkin
quadratic tensor sum minus the projected harvesting integral. -/
theorem inner_kpphNonlin_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hquad : ∀ i j k : Fin N,
      IntegrableOn (fun x ↦ ν x * e i x * e j x * e k x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hharv : ∀ i : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin N),
      IntegrableOn (fun x ↦ ρ (∑ j : Fin N, ξ j * e j x) * e i x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume)
    (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (-ν x * (∑ j : Fin N, ξ j * e j x) ^ 2 -
          δ * ρ (∑ j : Fin N, ξ j * e j x)) * e i x =
      (∑ j : Fin N, ∑ k : Fin N, galerkinCubicTensor Ω ν e i j k * ξ j * ξ k) -
        δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ρ (∑ j : Fin N, ξ j * e j x) * e i x := by
  have hexpand : ∀ x, (-ν x * (∑ j : Fin N, ξ j * e j x) ^ 2) * e i x =
      ∑ j : Fin N, ∑ k : Fin N, (-(ν x * e i x * e j x * e k x)) * (ξ j * ξ k) := fun x ↦ by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hjk : ∀ j k : Fin N,
      IntegrableOn (fun x ↦ -(ν x * e i x * e j x * e k x) * (ξ j * ξ k))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := fun j k ↦
    (hquad i j k).neg.mul_const (ξ j * ξ k)
  have hint_q : IntegrableOn (fun x ↦ (-ν x * (∑ j : Fin N, ξ j * e j x) ^ 2) * e i x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk j k
  have hint_h : IntegrableOn (fun x ↦ (δ * ρ (∑ j : Fin N, ξ j * e j x)) * e i x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have hmul : (fun x ↦ (δ * ρ (∑ j : Fin N, ξ j * e j x)) * e i x) =
        fun x ↦ δ * (ρ (∑ j : Fin N, ξ j * e j x) * e i x) := by ext x; ring
    rw [hmul]
    exact (hharv i ξ).const_mul δ
  have hsplit : (fun x ↦ (-ν x * (∑ j : Fin N, ξ j * e j x) ^ 2 -
        δ * ρ (∑ j : Fin N, ξ j * e j x)) * e i x) =
      fun x ↦ (-ν x * (∑ j : Fin N, ξ j * e j x) ^ 2) * e i x -
        (δ * ρ (∑ j : Fin N, ξ j * e j x)) * e i x := by ext x; ring
  rw [hsplit, integral_sub hint_q hint_h]
  congr 1
  · simp_rw [hexpand]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hjk j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, integral_neg, galerkinCubicTensor_def]
    ring
  · simpa only [mul_assoc] using integral_const_mul δ
      (fun x ↦ ρ (∑ j : Fin N, ξ j * e j x) * e i x)

/-- **Coordinate-to-`L²` equivalence for the controlled Galerkin ODE.** For an orthonormal
eigenfamily `eLp` in `L²(Ω)` and control basis `φ`, setting `y_N(t) = ∑_i ξ_i(t) • e_i` and
`u(t) = ∑_j Γ_j(t) • φ_j`, the coordinate ODE `ξ'(t) = f(ξ(t), Γ(t))` holds iff the `L²(Ω)`
Galerkin evolution `y_N'(t) = ∑_i (-λ_i ξ_i(t)) • e_i + Π_N(F_N) + Π_N(u(t))` holds. -/
theorem hasDerivAt_galerkin_coord_iff_L2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {eLp : Fin N → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (he : Orthonormal ℝ eLp)
    {φ : Fin K → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {lam : Fin N → ℝ} {B : Fin N → Fin N → Fin N → ℝ} {δ : ℝ} {ρ : ℝ → ℝ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin N)} {Γ : ℝ → EuclideanSpace ℝ (Fin K)} {t : ℝ}
    {F_N : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hF : ∀ i : Fin N, ⟪F_N, eLp i⟫_ℝ =
      (∑ j : Fin N, ∑ k : Fin N, B i j k * ξ t j * ξ t k) -
        δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ρ (∑ j : Fin N, ξ t j * e j x) * e i x) :
    HasDerivAt ξ
        (galerkinField Ω lam B δ ρ e (galerkinControlMatrix Ω φ eLp) (ξ t) (Γ t)) t ↔
      HasDerivAt (fun s ↦ ∑ i : Fin N, ξ s i • eLp i)
        ((∑ i : Fin N, (-(lam i) * ξ t i) • eLp i) +
          galerkinProjection eLp F_N +
          galerkinProjection eLp (∑ j : Fin K, Γ t j • φ j)) t := by
  let S : EuclideanSpace ℝ (Fin N) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (eLp i)
  have hS_apply : ∀ v : EuclideanSpace ℝ (Fin N), S v = ∑ i : Fin N, v i • eLp i := fun v ↦ by
    simp [S]
  have hS_rhs : S (galerkinField Ω lam B δ ρ e (galerkinControlMatrix Ω φ eLp) (ξ t) (Γ t)) =
      (∑ i : Fin N, (-(lam i) * ξ t i) • eLp i) +
        galerkinProjection eLp F_N +
        galerkinProjection eLp (∑ j : Fin K, Γ t j • φ j) := by
    rw [hS_apply, galerkinProjection_apply, galerkinProjection_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [galerkinField_apply, ← add_smul, ← add_smul]
    congr 1
    rw [hF i, sum_inner]
    have hctrl : ∑ j : Fin K, ⟪Γ t j • φ j, eLp i⟫_ℝ =
        ∑ j : Fin K, galerkinControlMatrix Ω φ eLp j i * Γ t j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, galerkinControlMatrix_apply, mul_comm]
    rw [hctrl]; ring
  constructor
  · intro hξ
    have hcomp := S.hasFDerivAt.comp_hasDerivAt t hξ
    rw [hS_rhs] at hcomp
    simpa only [Function.comp_def, hS_apply] using hcomp
  · intro hy
    let P_op : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
        EuclideanSpace ℝ (Fin N) :=
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin N ↦ innerSL ℝ (eLp i))
    have hP_comp : ∀ v : EuclideanSpace ℝ (Fin N), P_op (S v) = v := fun v ↦ by
      ext i
      rw [hS_apply]
      change ⟪eLp i, ∑ j : Fin N, v j • eLp j⟫_ℝ = v i
      rw [inner_sum]
      simp [inner_smul_right, orthonormal_iff_ite.mp he]
    have hcomp := P_op.hasFDerivAt.comp_hasDerivAt t hy
    have hfun : (fun s ↦ P_op (∑ i : Fin N, ξ s i • eLp i)) = ξ := by
      ext s i
      rw [← hS_apply (ξ s), hP_comp (ξ s)]
    rw [← hS_rhs, hP_comp] at hcomp
    simpa only [Function.comp_def, hfun] using hcomp

end GalerkinSystem

/-! ### Galerkin Hamiltonian, `C¹` drift regularity, and exact gradients -/

section HamiltonianAndGradients

variable {d N K : ℕ}

/-- Instantaneous running cost `(1/2) ‖ξ - P‖² + (κ/2) ‖Γ‖²` of the Galerkin problem. -/
noncomputable def galerkinRunningCost (κ : ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + (κ / 2) * ‖Γ‖ ^ 2

@[simp]
theorem galerkinRunningCost_apply (κ : ℝ) (P : EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    galerkinRunningCost κ P ξ Γ = (1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + (κ / 2) * ‖Γ‖ ^ 2 := rfl

/-- Galerkin Pontryagin Hamiltonian
`H_G(ξ, z, Γ) = (1/2) ‖ξ - P‖² + (κ/2) ‖Γ‖² + ⟪z, f(ξ, Γ)⟫`, defined via
`Dynamics.pontryaginHamiltonian`. -/
noncomputable def galerkinHamiltonian (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P : EuclideanSpace ℝ (Fin N)) (ξ z : EuclideanSpace ℝ (Fin N))
    (Γ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ ξ' Γ' ↦ galerkinField Ω lam B δ ρ e M ξ' Γ')
    (fun _ ξ' Γ' ↦ galerkinRunningCost κ P ξ' Γ')
    0 ξ z Γ

@[simp]
theorem galerkinHamiltonian_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P : EuclideanSpace ℝ (Fin N)) (ξ z : EuclideanSpace ℝ (Fin N))
    (Γ : EuclideanSpace ℝ (Fin K)) :
    galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ =
      (1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + (κ / 2) * ‖Γ‖ ^ 2 +
        ⟪z, galerkinField Ω lam B δ ρ e M ξ Γ⟫_ℝ := rfl

/-- Explicit state Jacobian `D_ξ f₀(ξ) : ℝ^N →L[ℝ] ℝ^N` of the Galerkin drift field. -/
noncomputable def galerkinJacobian (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦
        -(lam j) * v j +
          ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i -
          δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i
      map_add' := fun v₁ v₂ ↦ by
        ext j
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * (c * v i) =
            c * ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * (c * v i) =
            c * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, h2]; ring }

@[simp]
theorem galerkinJacobian_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ξ v : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    galerkinJacobian Ω lam B δ ρ e ξ v j =
      -(lam j) * v j +
        ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i -
        δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i := rfl

/-- Exact adjoint relation `-(D_ξ f₀(ξ))^* z - (ξ - P) = g(ξ, z)`. -/
theorem neg_adjoint_galerkinJacobian_sub_eq_costateField
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (P ξ z : EuclideanSpace ℝ (Fin N)) :
    -((galerkinJacobian Ω lam B δ ρ e ξ).adjoint z) - (ξ - P) =
      galerkinCostateField Ω lam B δ ρ e P ξ z := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, galerkinJacobian_apply,
    galerkinCostateField_apply, PiLp.sub_apply]
  have h1 : ∑ j : Fin N,
      (-(lam j) * v j + ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i -
        δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i) * z j =
      ∑ i : Fin N, v i * ∑ j : Fin N, z j *
        ((if i = j then -(lam i) else 0) +
          ∑ k : Fin N, (B j i k + B j k i) * ξ k -
          δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) := by
    have hdiag : ∑ j : Fin N, (-(lam j) * v j) * z j =
        ∑ i : Fin N, v i * ∑ j : Fin N, z j * (if i = j then -(lam i) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hquad : ∑ j : Fin N,
        (∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i) * z j =
        ∑ i : Fin N, v i * ∑ j : Fin N, z j * ∑ k : Fin N, (B j i k + B j k i) * ξ k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have hharv : ∑ j : Fin N,
        (δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i) * z j =
        ∑ i : Fin N, v i * ∑ j : Fin N, z j *
          (δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ j : Fin N,
          (-(lam j) * v j + ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i -
            δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i) * z j
        = (∑ j : Fin N, (-(lam j) * v j) * z j) +
          (∑ j : Fin N, (∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i) * z j) -
          (∑ j : Fin N, (δ * ∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) * v i) * z j) := by
            simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
            rw [hdiag, hquad, hharv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
  rw [h1]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_deriv_bound_of_isHarvestingFunc {ε : ℝ} {ρ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hρ : IsHarvestingFunc ε ρ) :
    ∃ K_ρ : ℝ, 0 ≤ K_ρ ∧ ∀ s : ℝ, ‖deriv ρ s‖ ≤ K_ρ := by
  obtain ⟨K, hK⟩ := hρ.exists_lipschitzWith hε
  exact ⟨K, K.coe_nonneg, fun _ ↦ norm_deriv_le_of_lipschitz hK⟩

private lemma hasFDerivAt_galerkinHarvestComp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (j : Fin N) (ξ : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt
      (fun ξ' : EuclideanSpace ℝ (Fin N) ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ρ (∑ k : Fin N, ξ' k * e k x) * e j x)
      (∑ i : Fin N, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) •
          EuclideanSpace.proj (𝕜 := ℝ) i) ξ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨K_ρ, hK_ρ0, hK_ρ⟩ := exists_deriv_bound_of_isHarvestingFunc hε hρ
  obtain ⟨C_e₀, hC_e₀⟩ := he_bdd
  let C_e : ℝ := max C_e₀ 0
  have hC_e0 : 0 ≤ C_e := le_max_right _ _
  have hC_e : ∀ i, ∀ᵐ x ∂μ, ‖e i x‖ ≤ C_e := fun i ↦
    (hC_e₀ i).mono fun x hx ↦ hx.trans (le_max_left _ _)
  let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ' x ↦ ρ (∑ k : Fin N, ξ' k * e k x) * e j x
  let F' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    fun ξ' x ↦ ∑ i : Fin N,
      (deriv ρ (∑ k : Fin N, ξ' k * e k x) * e i x * e j x) • EuclideanSpace.proj (𝕜 := ℝ) i
  have hlin_meas : ∀ ξ' : EuclideanSpace ℝ (Fin N),
      AEStronglyMeasurable (fun x ↦ ∑ k : Fin N, ξ' k * e k x) μ := fun ξ' ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (he_meas k).const_mul (ξ' k)
  have hF_meas : ∀ ξ', AEStronglyMeasurable (F ξ') μ := fun ξ' ↦
    (hρ.differentiable.continuous.comp_aestronglyMeasurable (hlin_meas ξ')).mul (he_meas j)
  have hF_int : Integrable (F ξ) μ := by
    refine (integrableOn_const (C := C_e) hΩ).mono' (hF_meas ξ) ?_
    filter_upwards [hC_e j] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    calc |ρ (∑ k : Fin N, ξ k * e k x)| * ‖e j x‖
        ≤ 1 * C_e := mul_le_mul (hρ.abs_le_one _) hx (norm_nonneg _) zero_le_one
      _ = C_e := one_mul C_e
  have hF'_meas : AEStronglyMeasurable (F' ξ) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (((hρ.continuous_deriv.comp_aestronglyMeasurable (hlin_meas ξ)).mul (he_meas i)).mul
        (he_meas j)).smul aestronglyMeasurable_const
  have hF'_bd : ∀ᵐ x ∂μ, ∀ ξ' ∈ (univ : Set (EuclideanSpace ℝ (Fin N))),
      ‖F' ξ' x‖ ≤ (N : ℝ) * (K_ρ * C_e * C_e) := by
    have hall : ∀ᵐ x ∂μ, ∀ i : Fin N, ‖e i x‖ ≤ C_e := ae_all_iff.mpr hC_e
    filter_upwards [hall] with x hx ξ' _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin N, ‖(deriv ρ (∑ k : Fin N, ξ' k * e k x) * e i x * e j x) •
            EuclideanSpace.proj (𝕜 := ℝ) i‖
        ≤ ∑ _ : Fin N, (K_ρ * C_e * C_e) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, norm_mul, norm_mul]
          have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa only [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v i
          have hprod : ‖deriv ρ (∑ k : Fin N, ξ' k * e k x)‖ * ‖e i x‖ * ‖e j x‖ ≤
              K_ρ * C_e * C_e :=
            mul_le_mul (mul_le_mul (hK_ρ _) (hx i) (norm_nonneg _) hK_ρ0)
              (hx j) (norm_nonneg _) (mul_nonneg hK_ρ0 hC_e0)
          calc ‖deriv ρ (∑ k : Fin N, ξ' k * e k x)‖ * ‖e i x‖ * ‖e j x‖ *
                ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i‖
              ≤ (K_ρ * C_e * C_e) * 1 := mul_le_mul hprod hp (norm_nonneg _) (by positivity)
            _ = K_ρ * C_e * C_e := mul_one _
      _ = (N : ℝ) * (K_ρ * C_e * C_e) := by simp
  have hdiff : ∀ᵐ x ∂μ, ∀ ξ' ∈ (univ : Set (EuclideanSpace ℝ (Fin N))),
      HasFDerivAt (F · x) (F' ξ' x) ξ' := Eventually.of_forall fun x ξ' _ ↦ by
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ k : Fin N, y k * e k x)
        (∑ k : Fin N, e k x • EuclideanSpace.proj (𝕜 := ℝ) k) ξ' := by
      refine (HasFDerivAt.fun_sum fun k _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := ξ')).const_mul
          (e k x)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.proj_apply]
      ring
    have hcomp := ((hρ.differentiable _).hasDerivAt.comp_hasFDerivAt ξ' hsum).mul_const (e j x)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [F', FunLike.coe_sum, smul_apply, Finset.sum_apply, PiLp.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bd
    (integrableOn_const (C := (N : ℝ) * (K_ρ * C_e * C_e)) hΩ) hdiff
  have hint_eq : (∫ x, F' ξ x ∂μ) = ∑ i : Fin N,
      (∫ x, deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x ∂μ) •
        EuclideanSpace.proj (𝕜 := ℝ) i := by
    have hint_i : ∀ i : Fin N,
        Integrable (fun x ↦ deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x) μ := fun i ↦ by
      refine (integrableOn_const (C := K_ρ * C_e * C_e) hΩ).mono'
        (((hρ.continuous_deriv.comp_aestronglyMeasurable (hlin_meas ξ)).mul (he_meas i)).mul
          (he_meas j)) ?_
      filter_upwards [hC_e i, hC_e j] with x hxi hxj
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hK_ρ _) hxi (norm_nonneg _) hK_ρ0)
        hxj (norm_nonneg _) (mul_nonneg hK_ρ0 hC_e0)
    rw [integral_finsetSum _ fun i _ ↦ (hint_i i).smul_const (EuclideanSpace.proj (𝕜 := ℝ) i)]
    refine Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _
  rwa [hint_eq] at hmain

/-- Exact Fréchet derivative of `galerkinDriftField` is `galerkinJacobian`. -/
theorem hasFDerivAt_galerkinDriftField {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (galerkinDriftField Ω lam B δ ρ e)
      (galerkinJacobian Ω lam B δ ρ e ξ) ξ := by
  let equiv := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hcomp : ∀ j : Fin N, HasFDerivAt
      (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ galerkinDriftField Ω lam B δ ρ e ξ' j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (galerkinJacobian Ω lam B δ ρ e ξ)) ξ := by
    intro j
    have h1 : HasFDerivAt (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ -(lam j) * ξ' j)
        (-(lam j) • EuclideanSpace.proj (𝕜 := ℝ) j) ξ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := ξ)).const_mul (-(lam j))
    have h2 : HasFDerivAt
        (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, ∑ k : Fin N, B j i k * ξ' i * ξ' k)
        (∑ i : Fin N, ∑ k : Fin N,
          ((B j i k * ξ k) • EuclideanSpace.proj (𝕜 := ℝ) i +
            (B j i k * ξ i) • EuclideanSpace.proj (𝕜 := ℝ) k))
        ξ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := ξ)).const_mul (B j i k)
      have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := ξ)
      refine (hi.mul hk).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have h3 := (hasFDerivAt_galerkinHarvestComp hΩ hε hρ he_meas he_bdd j ξ).const_mul δ
    refine ((h1.add h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, galerkinJacobian_apply,
      sub_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    have hquad_eq : ∑ i : Fin N, ∑ k : Fin N, (B j i k * ξ k * v i + B j i k * ξ i * v k) =
        ∑ i : Fin N, (∑ k : Fin N, (B j i k + B j k i) * ξ k) * v i := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hquad_eq, Finset.mul_sum]
  have hpi : HasFDerivAt (fun ξ' ↦ WithLp.ofLp (galerkinDriftField Ω lam B δ ρ e ξ'))
      (ContinuousLinearMap.pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (galerkinJacobian Ω lam B δ ρ e ξ)) ξ := hasFDerivAt_pi.mpr hcomp
  exact (equiv.hasFDerivAt.comp ξ hpi).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    ext j; rfl)

/-- Continuity of the Galerkin state Jacobian `ξ ↦ D_ξ f₀(ξ)`. -/
theorem continuous_galerkinJacobian {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e) :
    Continuous (galerkinJacobian Ω lam B δ ρ e) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨K_ρ, hK_ρ0, hK_ρ⟩ := exists_deriv_bound_of_isHarvestingFunc hε hρ
  obtain ⟨C_e₀, hC_e₀⟩ := he_bdd
  let C_e : ℝ := max C_e₀ 0
  have hC_e0 : 0 ≤ C_e := le_max_right _ _
  have hC_e : ∀ i, ∀ᵐ x ∂μ, ‖e i x‖ ≤ C_e := fun i ↦
    (hC_e₀ i).mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hcont_int : ∀ i j : Fin N,
      Continuous fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x := fun i j ↦ by
    refine continuous_of_dominated (bound := fun _ ↦ K_ρ * C_e * C_e) ?_ ?_
      (integrableOn_const hΩ) ?_
    · intro ξ
      exact ((hρ.continuous_deriv.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (he_meas k).const_mul (ξ k))).mul (he_meas i)).mul (he_meas j)
    · intro ξ
      filter_upwards [hC_e i, hC_e j] with x hxi hxj
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hK_ρ _) hxi (norm_nonneg _) hK_ρ0)
        hxj (norm_nonneg _) (mul_nonneg hK_ρ0 hC_e0)
    · refine Eventually.of_forall fun x ↦ ?_
      have hlin : Continuous fun ξ : EuclideanSpace ℝ (Fin N) ↦ ∑ k : Fin N, ξ k * e k x :=
        continuous_finsetSum _ fun k _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul continuous_const
      exact ((hρ.continuous_deriv.comp hlin).mul continuous_const).mul continuous_const
  let matToCLM : (Fin N → Fin N → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ ∑ j : Fin N, ∑ i : Fin N,
          A j i • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single j (1 : ℝ))
        map_add' := fun A₁ A₂ ↦ by
          ext v j
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          ext v j
          simp [mul_smul, Finset.smul_sum] }
  have hjac_eq : galerkinJacobian Ω lam B δ ρ e = fun ξ ↦ matToCLM fun j i ↦
      (if j = i then -(lam j) else 0) + ∑ k : Fin N, (B j i k + B j k i) * ξ k -
        δ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (∑ k : Fin N, ξ k * e k x) * e i x * e j x := by
    ext ξ v j
    simp only [matToCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, WithLp.ofLp_sum, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, galerkinJacobian_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hjac_eq]
  refine matToCLM.continuous.comp (continuous_pi fun j ↦ continuous_pi fun i ↦ ?_)
  have hq : Continuous fun ξ : EuclideanSpace ℝ (Fin N) ↦
      ∑ k : Fin N, (B j i k + B j k i) * ξ k :=
    continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (continuous_const.add hq).sub (continuous_const.mul (hcont_int i j))

/-- The Galerkin drift vector field `f₀` is `C¹` on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_galerkinDriftField {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e) :
    ContDiff ℝ 1 (galerkinDriftField Ω lam B δ ρ e) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ ↦
      (hasFDerivAt_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd ξ).differentiableAt, ?_⟩
  have heq : fderiv ℝ (galerkinDriftField Ω lam B δ ρ e) = galerkinJacobian Ω lam B δ ρ e :=
    funext fun ξ ↦ (hasFDerivAt_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd ξ).fderiv
  rw [heq]
  exact continuous_galerkinJacobian hΩ lam B δ hε hρ he_meas he_bdd

/-- Costate gradient of the Galerkin Hamiltonian: `∇_z H_G(ξ, z, Γ) = f(ξ, Γ)`. -/
theorem hasGradientAt_galerkinHamiltonian_costate
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (fun z' ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z' Γ)
      (galerkinField Ω lam B δ ρ e M ξ Γ) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z' ↦ ⟪z', galerkinField Ω lam B δ ρ e M ξ Γ⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (galerkinField Ω lam B δ ρ e M ξ Γ)) z := by
    refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
      (galerkinField Ω lam B δ ρ e M ξ Γ)).hasFDerivAt (x := z)).congr_of_eventuallyEq
      (Eventually.of_forall fun z' ↦ ?_)
    exact real_inner_comm _ _
  simpa only [galerkinHamiltonian_apply] using hlin.const_add _

/-- State gradient of the Galerkin Hamiltonian: `∇_ξ H_G(ξ, z, Γ) = -g(ξ, z)`. -/
theorem hasGradientAt_galerkinHamiltonian_state {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (M : Matrix (Fin K) (Fin N) ℝ) (P ξ z : EuclideanSpace ℝ (Fin N))
    (Γ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (fun ξ' ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ' z Γ)
      (-(galerkinCostateField Ω lam B δ ρ e P ξ z)) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖ξ' - P‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (ξ - P)) ξ := by
    have hsub : HasFDerivAt (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ ξ' - P)
        (ContinuousLinearMap.id ℝ _) ξ := (hasFDerivAt_id ξ).sub_const P
    have hin : HasFDerivAt (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ ‖ξ' - P‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (ξ - P)) ξ := by
      have h := hsub.inner ℝ hsub
      have heq : (fun ξ' : EuclideanSpace ℝ (Fin N) ↦ ‖ξ' - P‖ ^ 2) =
          fun ξ' ↦ ⟪ξ' - P, ξ' - P⟫_ℝ := funext fun ξ' ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm]
      ring
    refine (hin.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hf : HasFDerivAt
      (fun ξ' ↦ ⟪z, galerkinField Ω lam B δ ρ e M ξ' Γ⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) z).comp
        (galerkinJacobian Ω lam B δ ρ e ξ)) ξ := by
    have hdf := (hasFDerivAt_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd ξ).add_const
      (galerkinControlOp M Γ)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) z).hasFDerivAt.comp ξ hdf
  have htot := ((hnorm.add_const ((κ / 2) * ‖Γ‖ ^ 2)).add hf)
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hadj := neg_adjoint_galerkinJacobian_sub_eq_costateField Ω lam B δ ρ e P ξ z
  have hneg : -(galerkinCostateField Ω lam B δ ρ e P ξ z) =
      (galerkinJacobian Ω lam B δ ρ e ξ).adjoint z + (ξ - P) := by
    rw [← hadj]; abel
  rw [hneg]
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Control gradient of the Galerkin Hamiltonian: `∇_Γ H_G(ξ, z, Γ) = κ • Γ + M z`. -/
theorem hasGradientAt_galerkinHamiltonian_control
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (fun Γ' ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ')
      (κ • Γ + WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) Γ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun Γ' : EuclideanSpace ℝ (Fin K) ↦ (κ / 2) * ‖Γ'‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (κ • Γ)) Γ := by
    have hin := (hasFDerivAt_id Γ).inner ℝ (hasFDerivAt_id Γ)
    have heq : (fun Γ' : EuclideanSpace ℝ (Fin K) ↦ (κ / 2) * ‖Γ'‖ ^ 2) =
        fun Γ' ↦ (κ / 2) * ⟪Γ', Γ'⟫_ℝ :=
      funext fun Γ' ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    refine (hin.const_mul (κ / 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id_eq,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
      real_inner_comm]
    ring
  have hlin : HasFDerivAt
      (fun Γ' ↦ ⟪z, galerkinField Ω lam B δ ρ e M ξ Γ'⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
        (WithLp.toLp 2 (M *ᵥ WithLp.ofLp z))) Γ := by
    have heq : (fun Γ' ↦ ⟪z, galerkinField Ω lam B δ ρ e M ξ Γ'⟫_ℝ) =
        fun Γ' ↦ ⟪z, galerkinDriftField Ω lam B δ ρ e ξ⟫_ℝ +
          ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp z), Γ'⟫_ℝ :=
      funext fun Γ' ↦ by
        rw [galerkinField_eq_drift_add_control, inner_add_right, inner_galerkinControlOp]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
      (WithLp.toLp 2 (M *ᵥ WithLp.ofLp z))).hasFDerivAt.const_add _
  refine ((hnorm.const_add ((1 / 2 : ℝ) * ‖ξ - P‖ ^ 2)).add hlin).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]

end HamiltonianAndGradients

/-! ### Explicit control law, Hamiltonian minimization equivalence, and unconstrained remark -/

section ControlLaw

variable {d N K : ℕ}

/-- Admissible instantaneous box `{Γ ∈ ℝ^K | ∀ j, 0 ≤ Γ_j ≤ C_j}` for the Galerkin controls. -/
def controlBox (C : Fin K → ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {Γ | ∀ j : Fin K, Γ j ∈ Icc 0 (C j)}

@[simp]
theorem mem_controlBox_iff {C : Fin K → ℝ} {Γ : EuclideanSpace ℝ (Fin K)} :
    Γ ∈ controlBox C ↔ ∀ j : Fin K, Γ j ∈ Icc 0 (C j) := Iff.rfl

/-- Explicit componentwise optimal control law `h(w)` clipping `-w / κ` to `[0, C_j]`. -/
noncomputable def galerkinControlLaw (κ : ℝ) (C : Fin K → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j ↦
    if -(w j) < 0 then 0
    else if -(w j) ≤ κ * C j then -(1 / κ) * w j
    else C j

@[simp]
theorem galerkinControlLaw_apply (κ : ℝ) (C : Fin K → ℝ)
    (w : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    galerkinControlLaw κ C w j =
      if -(w j) < 0 then 0
      else if -(w j) ≤ κ * C j then -(1 / κ) * w j
      else C j := rfl

/-- `galerkinControlLaw` equals the coordinatewise interval projection `Set.projIcc 0 (C j)`. -/
theorem galerkinControlLaw_eq_projIcc {κ : ℝ} (hκ : 0 < κ) {C : Fin K → ℝ}
    (hC : ∀ j, 0 ≤ C j) (w : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    galerkinControlLaw κ C w j = (Set.projIcc 0 (C j) (hC j) (-(w j) / κ) : ℝ) := by
  rw [galerkinControlLaw_apply]
  split_ifs with h1 h2
  · have hle : -(w j) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1.le hκ.le
    rw [Set.projIcc_of_le_left (hC j) hle]
  · have hmem : -(w j) / κ ∈ Icc 0 (C j) :=
      ⟨div_nonneg (not_lt.mp h1) hκ.le, (div_le_iff₀ hκ).mpr (by linarith)⟩
    rw [Set.projIcc_of_mem (hC j) hmem]; ring
  · have hge : C j ≤ -(w j) / κ := (le_div_iff₀ hκ).mpr (by linarith [not_le.mp h2])
    rw [Set.projIcc_of_right_le (hC j) hge]

/-- `galerkinControlLaw` agrees coordinatewise with `Dynamics.quadControlMinimizer`. -/
theorem galerkinControlLaw_eq_quadControlMinimizer {κ : ℝ} (hκ : 0 < κ) {C : Fin K → ℝ}
    (hC : ∀ j, 0 ≤ C j) (w : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    galerkinControlLaw κ C w j = Dynamics.quadControlMinimizer (hC j) (κ / 2) (-(w j)) := by
  rw [galerkinControlLaw_eq_projIcc hκ hC, Dynamics.quadControlMinimizer_apply]
  have hmul : 2 * (κ / 2) = κ := by ring
  rw [hmul]

/-- `galerkinControlLaw` always lies in `controlBox C`. -/
theorem galerkinControlLaw_mem_controlBox {κ : ℝ} (hκ : 0 < κ) {C : Fin K → ℝ}
    (hC : ∀ j, 0 ≤ C j) (w : EuclideanSpace ℝ (Fin K)) :
    galerkinControlLaw κ C w ∈ controlBox C := fun j ↦ by
  rw [galerkinControlLaw_eq_projIcc hκ hC]
  exact (Set.projIcc 0 (C j) (hC j) (-(w j) / κ)).property

/-- Continuity of `w ↦ galerkinControlLaw κ C w`. -/
theorem continuous_galerkinControlLaw {κ : ℝ} (hκ : 0 < κ) {C : Fin K → ℝ}
    (hC : ∀ j, 0 ≤ C j) : Continuous (galerkinControlLaw κ C) := by
  have hfun : galerkinControlLaw κ C = fun w ↦
      (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap.toContinuousLinearMap
        (fun j ↦ (Set.projIcc 0 (C j) (hC j) (-(w j) / κ) : ℝ)) := by
    ext w j; exact galerkinControlLaw_eq_projIcc hκ hC w j
  rw [hfun]
  refine ContinuousLinearMap.continuous _ |>.comp (continuous_pi fun j ↦ ?_)
  exact continuous_subtype_val.comp
    ((continuous_projIcc (a := (0 : ℝ)) (b := C j) (h := hC j)).comp
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.neg).div_const κ))

/-- Reduction of `galerkinHamiltonian` in the control variable to
`Dynamics.separableQuadObjective`. -/
theorem galerkinHamiltonian_eq_separableQuadObjective
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ κ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) (Γ : EuclideanSpace ℝ (Fin K)) :
    galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ =
      Dynamics.separableQuadObjective (fun _ : Fin K ↦ κ / 2)
        (fun j ↦ -((M *ᵥ WithLp.ofLp z) j))
        ((1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + ⟪z, galerkinDriftField Ω lam B δ ρ e ξ⟫_ℝ)
        (WithLp.ofLp Γ) := by
  rw [galerkinHamiltonian_apply, galerkinField_eq_drift_add_control, inner_add_right,
    inner_galerkinControlOp, Dynamics.separableQuadObjective_apply, EuclideanSpace.norm_sq_eq Γ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    neg_mul, sub_neg_eq_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hcomm : ∑ j : Fin K, Γ j * (M *ᵥ WithLp.ofLp z) j =
      ∑ j : Fin K, (M *ᵥ WithLp.ofLp z) j * Γ j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- **Exact Hamiltonian minimization equivalence.** For `κ > 0`, `∀ j, 0 ≤ C j`, and
`Γ_star ∈ controlBox C`, `Γ_star` minimizes `H_G(ξ, z, ·)` over `controlBox C` iff
`Γ_star = galerkinControlLaw κ C (M z)`. -/
theorem isMinOn_galerkinHamiltonian_iff_controlLaw
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) {κ : ℝ} (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    {Γ_star : EuclideanSpace ℝ (Fin K)} (hΓ : Γ_star ∈ controlBox C) :
    IsMinOn (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ) (controlBox C) Γ_star ↔
      ∀ j : Fin K,
        Γ_star j = galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) j := by
  have hB : ∀ _ : Fin K, 0 < κ / 2 := fun _ ↦ half_pos hκ
  have hiff := Dynamics.isMinOn_separableQuadObjective_iff hC hB
    (a := fun j ↦ -((M *ᵥ WithLp.ofLp z) j))
    ((1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + ⟪z, galerkinDriftField Ω lam B δ ρ e ξ⟫_ℝ)
    (v := WithLp.ofLp Γ_star) hΓ
  have hmin_eq : IsMinOn (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ)
        (controlBox C) Γ_star ↔
      IsMinOn (Dynamics.separableQuadObjective (fun _ : Fin K ↦ κ / 2)
          (fun j ↦ -((M *ᵥ WithLp.ofLp z) j))
          ((1 / 2 : ℝ) * ‖ξ - P‖ ^ 2 + ⟪z, galerkinDriftField Ω lam B δ ρ e ξ⟫_ℝ))
        {w : Fin K → ℝ | ∀ j, w j ∈ Icc 0 (C j)} (WithLp.ofLp Γ_star) := by
    simp only [isMinOn_iff, mem_controlBox_iff, mem_ofPred_eq,
      galerkinHamiltonian_eq_separableQuadObjective]
    exact ⟨fun h w hw ↦ h (WithLp.toLp 2 w) hw, fun h Γ hΓ' ↦ h (WithLp.ofLp Γ) hΓ'⟩
  rw [hmin_eq, hiff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Dynamics.separableQuadMinimizer_apply,
    ← galerkinControlLaw_eq_quadControlMinimizer hκ hC (WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) j]

/-- **Unconstrained optimality via vanishing control gradient** (Remark 3.2). -/
theorem isMin_galerkinHamiltonian_unconstrained_iff_gradient_zero
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) {κ : ℝ} (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) (Γ_star : EuclideanSpace ℝ (Fin K)) :
    (∀ Γ : EuclideanSpace ℝ (Fin K),
        galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ_star ≤
          galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ) ↔
      gradient (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ) Γ_star = 0 := by
  set w : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)
  have hgrad : gradient (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ) Γ_star =
      κ • Γ_star + w :=
    (hasGradientAt_galerkinHamiltonian_control Ω lam B δ κ ρ e M P ξ z Γ_star).gradient
  have hexp : ∀ Γ : EuclideanSpace ℝ (Fin K),
      galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ -
          galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ_star =
        (κ / 2) * ‖Γ - Γ_star‖ ^ 2 + ⟪κ • Γ_star + w, Γ - Γ_star⟫_ℝ := fun Γ ↦ by
    simp only [galerkinHamiltonian_apply, galerkinField_eq_drift_add_control, inner_add_right,
      inner_galerkinControlOp, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm Γ_star Γ, w]
    ring
  rw [hgrad]
  constructor
  · intro hmin
    by_contra hne
    set dvec := κ • Γ_star + w
    have hd_pos : 0 < ‖dvec‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    let t : ℝ := -(1 / κ)
    have ht_neg : t < 0 := neg_lt_zero.mpr (by positivity)
    have hdiff := hexp (Γ_star + t • dvec)
    have hle := hmin (Γ_star + t • dvec)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_neg ht_neg,
      inner_smul_right, real_inner_self_eq_norm_sq] at hdiff
    have hneg : (κ / 2) * (-t * ‖dvec‖) ^ 2 + t * ‖dvec‖ ^ 2 = -(1 / (2 * κ)) * ‖dvec‖ ^ 2 := by
      dsimp only [t]; field_simp [hκ.ne']; ring
    rw [hneg] at hdiff
    have : 0 < (1 / (2 * κ)) * ‖dvec‖ ^ 2 := by positivity
    linarith
  · intro h0 Γ
    have hdiff := hexp Γ
    rw [h0, inner_zero_left, add_zero] at hdiff
    have hnn : 0 ≤ (κ / 2) * ‖Γ - Γ_star‖ ^ 2 := by positivity
    linarith

/-- **Unconstrained control law equivalence:** `Γ*` globally minimizes `H_G(ξ, z, ·)` over all
of `ℝ^K` iff `Γ* = -(1/κ) • M z`. -/
theorem isMin_galerkinHamiltonian_unconstrained_iff_eq
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : Fin N → ℝ)
    (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ) {κ : ℝ} (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin N) ℝ)
    (P ξ z : EuclideanSpace ℝ (Fin N)) (Γ_star : EuclideanSpace ℝ (Fin K)) :
    (∀ Γ : EuclideanSpace ℝ (Fin K),
        galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ_star ≤
          galerkinHamiltonian Ω lam B δ κ ρ e M P ξ z Γ) ↔
      Γ_star = -(1 / κ) • WithLp.toLp 2 (M *ᵥ WithLp.ofLp z) := by
  rw [isMin_galerkinHamiltonian_unconstrained_iff_gradient_zero Ω lam B δ hκ ρ e M P ξ z Γ_star,
    (hasGradientAt_galerkinHamiltonian_control Ω lam B δ κ ρ e M P ξ z Γ_star).gradient]
  constructor
  · intro h
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v j) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hj ⊢
    field_simp [hκ.ne']; linarith
  · intro h
    rw [h]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    field_simp [hκ.ne']; ring

/-- When `-(M z)_j ∈ [0, κ C_j]` for all `j`, the box-constrained control law coincides
identically with the unconstrained law `-(1/κ) • M z`. -/
theorem galerkinControlLaw_eq_unconstrained {κ : ℝ} {C : Fin K → ℝ}
    (M : Matrix (Fin K) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (hbounds : ∀ j : Fin K,
      0 ≤ -((M *ᵥ WithLp.ofLp z) j) ∧ -((M *ᵥ WithLp.ofLp z) j) ≤ κ * C j) :
    galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) =
      -(1 / κ) • WithLp.toLp 2 (M *ᵥ WithLp.ofLp z) := by
  ext j
  simp only [galerkinControlLaw_apply, PiLp.smul_apply, smul_eq_mul,
    not_lt.mpr (hbounds j).1, ↓reduceIte, (hbounds j).2]

end ControlLaw

end Papers.arxiv_2007_11785
