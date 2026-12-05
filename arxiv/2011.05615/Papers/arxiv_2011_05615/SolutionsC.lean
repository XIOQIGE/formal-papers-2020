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

public import Papers.arxiv_2011_05615.HybridGravity
public import Papers.arxiv_2011_05615.SolutionsA
public import Papers.arxiv_2011_05615.SolutionsB
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exact and Analytic Cosmological Solutions for Potential `V_C`

This module formalizes Section 4.3 of *New cosmological solutions in hybrid metric-Palatini gravity
from dynamical symmetries* (`arXiv:2011.05615v1`), under standard Lean axioms.

## Main contents

1. **Hyperbolic coordinate reduction**: `uvToHybridC` on `uvDomainC`, smoothness, `uvJacobianC`,
   and pullback of `hybridGaugeLagrangian` to `2 * lagrangianC` (clarifying the omitted factor `2`
   in the unnumbered display between `Eq. (47)` and `Eq. (48)`).
2. **Separated first-order system and exact solutions**: `eulerLagrangeC`, `constraintC`, repaired
   `separatedOdeC` (`4 * V₁ - V₀` vs source `V₁` in `Eq. (48)`), Jacobi elliptic solutions
   (`negPosPos` and `posPosPos`), and exact `h₁ = 0` inverse-linear solutions.
3. **ARS singularity analysis and de Sitter leading order**: leading-order pole `p = -1` (refuting
   the source `Eq. (45)` / matter-dominated `τ^4` claim following `Eq. (48)`), resonance `s = -1`,
   step-4 Laurent consistency, convergent analytic `1 / u, 1 / v` solutions in `uvDomainC`, and
   `τ⁻¹` de Sitter conformal metric scaling.
-/

public section

namespace Papers.arxiv_2011_05615

open Filter Topology Set TauCeti TauCeti.Real
open scoped ContDiff

/-! ### 1. Section 4.3: Potential `V_C(φ)` -/

/-- The coordinate domain `{(u, v) | 0 < u - v ∧ 0 < u + v}` for potential `V_C`. -/
def uvDomainC : Set (Fin 2 → ℝ) := {p | 0 < p 0 - p 1 ∧ 0 < p 0 + p 1}

@[simp]
theorem mem_uvDomainC_iff (p : Fin 2 → ℝ) :
    p ∈ uvDomainC ↔ 0 < p 0 - p 1 ∧ 0 < p 0 + p 1 := by rfl

/-- `uvDomainC` is open in `Fin 2 → ℝ`. -/
theorem isOpen_uvDomainC : IsOpen uvDomainC :=
  (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_apply 1))).inter
    (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1)))

/-- Coordinate transformation `(u, v) ↦ (u + v, ((u - v) / (u + v)) ^ 2)` for `V_C`. -/
noncomputable def uvToHybridC (u v : ℝ) : Fin 2 → ℝ := ![u + v, ((u - v) / (u + v)) ^ 2]

/-- Definitional formula for `uvToHybridC`. -/
theorem uvToHybridC_def :
    uvToHybridC = fun u v ↦ ![u + v, ((u - v) / (u + v)) ^ 2] := by rfl

@[simp]
theorem uvToHybridC_zero (u v : ℝ) : uvToHybridC u v 0 = u + v := by simp [uvToHybridC]

@[simp]
theorem uvToHybridC_one (u v : ℝ) : uvToHybridC u v 1 = ((u - v) / (u + v)) ^ 2 := by
  simp [uvToHybridC]

/-- `uvToHybridC` maps `uvDomainC` into `hybridDomain`. -/
theorem uvToHybridC_mem_hybridDomain {u v : ℝ} (huv_sub : 0 < u - v) (huv_add : 0 < u + v) :
    uvToHybridC u v ∈ hybridDomain := by
  rw [mem_hybridDomain_iff, uvToHybridC_zero, uvToHybridC_one]
  exact ⟨huv_add, sq_pos_of_pos (div_pos huv_sub huv_add)⟩

/-- On `uvDomainC`, flat Cartesian coordinates `(a, a √φ)` simplify to `(u + v, u - v)`. -/
theorem hybridToCartesian_uvToHybridC {u v : ℝ} (huv_sub : 0 < u - v) (huv_add : 0 < u + v) :
    hybridToCartesian (uvToHybridC u v) = ![u + v, u - v] := by
  ext i; fin_cases i
  · simp [hybridToCartesian_zero]
  · simp [Real.sqrt_sq (div_pos huv_sub huv_add).le, mul_div_cancel₀ _ huv_add.ne']

/-- Smoothness (`C^∞`) of `p ↦ uvToHybridC (p 0) (p 1)` on `uvDomainC`. -/
theorem contDiffOn_uvToHybridC :
    ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ uvToHybridC (p 0) (p 1)) uvDomainC := by
  have hp0 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ p 0) uvDomainC :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ p 1) uvDomainC :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffOn
  have h0 := hp0.add hp1
  have h1 := ((hp0.sub hp1).div h0 fun _ hp ↦ hp.2.ne').pow 2
  have hvec := (h0.smul (contDiffOn_const (c := (Pi.single 0 1 : Fin 2 → ℝ)))).add
    (h1.smul (contDiffOn_const (c := (Pi.single 1 1 : Fin 2 → ℝ))))
  refine hvec.congr fun p _ ↦ ?_; ext i; fin_cases i <;> simp

/-- Explicit Jacobian linear map of `(u, v) ↦ uvToHybridC u v`. -/
noncomputable def uvJacobianC (u v : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single 0 1) +
    ((4 * (u - v) * v / (u + v) ^ 3) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      (4 * (u - v) * u / (u + v) ^ 3) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single 1 1)

/-- Definitional formula for `uvJacobianC`. -/
theorem uvJacobianC_def :
    uvJacobianC = fun u v ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 0 1) +
        ((4 * (u - v) * v / (u + v) ^ 3) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          (4 * (u - v) * u / (u + v) ^ 3) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 1 1) := by rfl

@[simp]
theorem uvJacobianC_apply (u v u' v' : ℝ) :
    uvJacobianC u v ![u', v'] =
      ![u' + v', 4 * (u - v) * (v * u' - u * v') / (u + v) ^ 3] := by
  ext i; fin_cases i
  · simp [uvJacobianC]
  · simp [uvJacobianC]; ring

/-- Explicit Fréchet derivative of `p ↦ uvToHybridC (p 0) (p 1)` when `p 0 + p 1 ≠ 0`. -/
theorem hasFDerivAt_uvToHybridC {p : Fin 2 → ℝ} (hp : p 0 + p 1 ≠ 0) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ uvToHybridC (q 0) (q 1)) (uvJacobianC (p 0) (p 1)) p := by
  have hp0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have h0 := hp0.add hp1
  have hq : HasFDerivAt (fun q : Fin 2 → ℝ ↦ (q 0 - q 1) / (q 0 + q 1)) _ p :=
    ((hp0.sub hp1).mul ((hasDerivAt_inv hp).comp_hasFDerivAt p h0)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ((q 0 - q 1) / (q 0 + q 1)) ^ 2) _ p :=
    (((hasDerivAt_id ((p 0 - p 1) / (p 0 + p 1))).fun_pow 2).comp_hasFDerivAt p hq
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hvec := (h0.smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).add
    (h1.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
  refine (hvec.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp
  · ext w i; fin_cases i
    · simp [uvJacobianC]
    · simp [uvJacobianC]; field_simp [hp]; ring

/-- Derivative of `t ↦ uvToHybridC (u t) (v t)` along curves `u, v : ℝ → ℝ`. -/
theorem hasDerivAt_uvToHybridC {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (huv : u t + v t ≠ 0) :
    HasDerivAt (fun s ↦ uvToHybridC (u s) (v s))
      ![u' + v', 4 * (u t - v t) * (v t * u' - u t * v') / (u t + v t) ^ 3] t := by
  have h1 : HasDerivAt (fun s ↦ ((u s - v s) / (u s + v s)) ^ 2)
      (4 * (u t - v t) * (v t * u' - u t * v') / (u t + v t) ^ 3) t := by
    refine (((hu.fun_sub hv).fun_div (hu.fun_add hv) huv).fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [huv]; ring
  have hvec := ((hu.fun_add hv).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).fun_add
    (h1.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
  refine hvec.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_ <;>
    (ext i; fin_cases i <;> simp)

/-- The transformed Lagrangian `L_C(u, u', v, v')` (unnumbered display between `Eq. (47)` and
`Eq. (48)`). -/
def lagrangianC (V₀ V₁ u u' v v' : ℝ) : ℝ :=
  6 * (u' ^ 2 + v' ^ 2) + (V₀ + 4 * V₁) * u ^ 4 + (4 * V₁ - V₀) * v ^ 4

/-- Definitional formula for `lagrangianC`. -/
theorem lagrangianC_def :
    lagrangianC = fun V₀ V₁ u u' v v' ↦
      6 * (u' ^ 2 + v' ^ 2) + (V₀ + 4 * V₁) * u ^ 4 + (4 * V₁ - V₀) * v ^ 4 := by rfl

@[simp]
theorem lagrangianC_apply (V₀ V₁ u u' v v' : ℝ) :
    lagrangianC V₀ V₁ u u' v v' =
      6 * (u' ^ 2 + v' ^ 2) + (V₀ + 4 * V₁) * u ^ 4 + (4 * V₁ - V₀) * v ^ 4 := by rfl

private theorem lagrangianC_pullback_aux (V₀ V₁ u u' v v' : ℝ)
    (huv_sub : 0 < u - v) (huv_add : 0 < u + v) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2))
        (uvToHybridC u v, ![u' + v', 4 * (u - v) * (v * u' - u * v') / (u + v) ^ 3]) =
      2 * lagrangianC V₀ V₁ u u' v v' := by
  rw [hybridGaugeLagrangian_eq_hybridLagrangian _ (uvToHybridC_mem_hybridDomain huv_sub huv_add),
    hybridLagrangian_def]
  simp only [uvToHybridC_zero, uvToHybridC_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_sq (div_pos huv_sub huv_add).le, lagrangianC_apply]
  field_simp [huv_sub.ne', huv_add.ne']; ring

/-- On `uvDomainC`, pulling back `hybridGaugeLagrangian` for `V_C` along `uvToHybridC` yields
`2 * lagrangianC`. -/
theorem hybridGaugeLagrangian_uvToHybridC (V₀ V₁ u u' v v' : ℝ)
    (huv_sub : 0 < u - v) (huv_add : 0 < u + v) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2))
        (uvToHybridC u v,
          fderiv ℝ (fun p : Fin 2 → ℝ ↦ uvToHybridC (p 0) (p 1)) ![u, v] ![u', v']) =
      2 * lagrangianC V₀ V₁ u u' v v' := by
  rw [(hasFDerivAt_uvToHybridC (p := ![u, v]) (by simpa using huv_add.ne')).fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uvJacobianC_apply]
  exact lagrangianC_pullback_aux V₀ V₁ u u' v v' huv_sub huv_add

/-- Curve pullback version of `hybridGaugeLagrangian_uvToHybridC`. -/
theorem hybridGaugeLagrangian_uvToHybridC_deriv (V₀ V₁ : ℝ) {u v : ℝ → ℝ} {u' v' t : ℝ}
    {q' : Fin 2 → ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t)
    (huv_sub : 0 < u t - v t) (huv_add : 0 < u t + v t)
    (hq' : HasDerivAt (fun s ↦ uvToHybridC (u s) (v s)) q' t) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2))
        (uvToHybridC (u t) (v t), q') =
      2 * lagrangianC V₀ V₁ (u t) u' (v t) v' := by
  rw [hq'.unique (hasDerivAt_uvToHybridC hu hv huv_add.ne')]
  exact lagrangianC_pullback_aux V₀ V₁ (u t) u' (v t) v' huv_sub huv_add

/-- The Euler–Lagrange equations for `lagrangianC`. -/
def eulerLagrangeC (V₀ V₁ u u'' v v'' : ℝ) : Prop :=
  u'' - (V₀ + 4 * V₁) / 3 * u ^ 3 = 0 ∧ v'' - (4 * V₁ - V₀) / 3 * v ^ 3 = 0

/-- Definitional equivalence for `eulerLagrangeC`. -/
theorem eulerLagrangeC_def (V₀ V₁ u u'' v v'' : ℝ) :
    eulerLagrangeC V₀ V₁ u u'' v v'' ↔
      u'' - (V₀ + 4 * V₁) / 3 * u ^ 3 = 0 ∧ v'' - (4 * V₁ - V₀) / 3 * v ^ 3 = 0 := by rfl

private theorem deriv_sq_add (a b x : ℝ) : deriv (fun w ↦ a * w ^ 2 + b) x = 2 * a * x :=
  (((((hasDerivAt_id x).fun_pow 2).const_mul a).fun_add
    (hasDerivAt_const x b)).congr_deriv (by simp; ring)).deriv

private theorem deriv_quartic_add (a b x : ℝ) :
    deriv (fun w ↦ a * w ^ 4 + b) x = 4 * a * x ^ 3 :=
  (((((hasDerivAt_id x).fun_pow 4).const_mul a).fun_add
    (hasDerivAt_const x b)).congr_deriv (by simp; ring)).deriv

/-- Equivalence of the variational Euler–Lagrange equations of `lagrangianC` with
`eulerLagrangeC`. -/
theorem eulerLagrange_lagrangianC_iff (V₀ V₁ : ℝ) {u u' u'' v v' v'' : ℝ → ℝ} {t : ℝ}
    (hu' : HasDerivAt u' (u'' t) t) (hv' : HasDerivAt v' (v'' t) t) :
    (HasDerivAt (fun s ↦ deriv (fun w ↦ lagrangianC V₀ V₁ (u s) w (v s) (v' s)) (u' s))
          (deriv (fun w ↦ lagrangianC V₀ V₁ w (u' t) (v t) (v' t)) (u t)) t ∧
        HasDerivAt (fun s ↦ deriv (fun w ↦ lagrangianC V₀ V₁ (u s) (u' s) (v s) w) (v' s))
          (deriv (fun w ↦ lagrangianC V₀ V₁ (u t) (u' t) w (v' t)) (v t)) t) ↔
      eulerLagrangeC V₀ V₁ (u t) (u'' t) (v t) (v'' t) := by
  have hpu (s : ℝ) : deriv (fun w ↦ lagrangianC V₀ V₁ (u s) w (v s) (v' s)) (u' s) =
      12 * u' s := by
    rw [show (fun w ↦ lagrangianC V₀ V₁ (u s) w (v s) (v' s)) =
        fun w ↦ 6 * w ^ 2 + (6 * v' s ^ 2 + (V₀ + 4 * V₁) * u s ^ 4 + (4 * V₁ - V₀) * v s ^ 4)
      from funext fun w ↦ by simp only [lagrangianC_apply]; ring, deriv_sq_add]; ring
  have hpv (s : ℝ) : deriv (fun w ↦ lagrangianC V₀ V₁ (u s) (u' s) (v s) w) (v' s) =
      12 * v' s := by
    rw [show (fun w ↦ lagrangianC V₀ V₁ (u s) (u' s) (v s) w) =
        fun w ↦ 6 * w ^ 2 + (6 * u' s ^ 2 + (V₀ + 4 * V₁) * u s ^ 4 + (4 * V₁ - V₀) * v s ^ 4)
      from funext fun w ↦ by simp only [lagrangianC_apply]; ring, deriv_sq_add]; ring
  have hqu : deriv (fun w ↦ lagrangianC V₀ V₁ w (u' t) (v t) (v' t)) (u t) =
      4 * (V₀ + 4 * V₁) * u t ^ 3 := by
    rw [show (fun w ↦ lagrangianC V₀ V₁ w (u' t) (v t) (v' t)) =
        fun w ↦ (V₀ + 4 * V₁) * w ^ 4 + (6 * (u' t ^ 2 + v' t ^ 2) + (4 * V₁ - V₀) * v t ^ 4)
      from funext fun w ↦ by simp only [lagrangianC_apply]; ring, deriv_quartic_add]
  have hqv : deriv (fun w ↦ lagrangianC V₀ V₁ (u t) (u' t) w (v' t)) (v t) =
      4 * (4 * V₁ - V₀) * v t ^ 3 := by
    rw [show (fun w ↦ lagrangianC V₀ V₁ (u t) (u' t) w (v' t)) =
        fun w ↦ (4 * V₁ - V₀) * w ^ 4 + (6 * (u' t ^ 2 + v' t ^ 2) + (V₀ + 4 * V₁) * u t ^ 4)
      from funext fun w ↦ by simp only [lagrangianC_apply]; ring, deriv_quartic_add]
  simp_rw [hpu, hpv]; rw [hqu, hqv, eulerLagrangeC_def]
  have hdu := hu'.const_mul 12; have hdv := hv'.const_mul 12
  constructor
  · rintro ⟨h1, h2⟩; have := hdu.unique h1; have := hdv.unique h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨hdu.congr_deriv (by linarith), hdv.congr_deriv (by linarith)⟩

/-- Scaling `lagrangianC` by `2` yields the exact same Euler–Lagrange equations. -/
theorem eulerLagrange_two_mul_lagrangianC_iff (V₀ V₁ : ℝ) {u u' u'' v v' v'' : ℝ → ℝ} {t : ℝ}
    (hu' : HasDerivAt u' (u'' t) t) (hv' : HasDerivAt v' (v'' t) t) :
    (HasDerivAt (fun s ↦ deriv (fun w ↦ 2 * lagrangianC V₀ V₁ (u s) w (v s) (v' s)) (u' s))
          (deriv (fun w ↦ 2 * lagrangianC V₀ V₁ w (u' t) (v t) (v' t)) (u t)) t ∧
        HasDerivAt (fun s ↦ deriv (fun w ↦ 2 * lagrangianC V₀ V₁ (u s) (u' s) (v s) w) (v' s))
          (deriv (fun w ↦ 2 * lagrangianC V₀ V₁ (u t) (u' t) w (v' t)) (v t)) t) ↔
      eulerLagrangeC V₀ V₁ (u t) (u'' t) (v t) (v'' t) := by
  have hd_mul (f : ℝ → ℝ) (x : ℝ) : deriv (fun w ↦ 2 * f w) x = 2 * deriv f x := by simp
  simp_rw [hd_mul]; rw [← eulerLagrange_lagrangianC_iff V₀ V₁ hu' hv']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((h1.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring),
      ((h2.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.const_mul 2, h2.const_mul 2⟩

/-- The energy constraint `6(u'^2 + v'^2) - (V₀ + 4 V₁) u^4 - (4 V₁ - V₀) v^4 = 0`. -/
def constraintC (V₀ V₁ u u' v v' : ℝ) : Prop :=
  6 * (u' ^ 2 + v' ^ 2) - (V₀ + 4 * V₁) * u ^ 4 - (4 * V₁ - V₀) * v ^ 4 = 0

/-- Definitional equivalence for `constraintC`. -/
theorem constraintC_def (V₀ V₁ u u' v v' : ℝ) :
    constraintC V₀ V₁ u u' v v' ↔
      6 * (u' ^ 2 + v' ^ 2) - (V₀ + 4 * V₁) * u ^ 4 - (4 * V₁ - V₀) * v ^ 4 = 0 := by rfl

/-- On `uvDomainC`, `hybridHamiltonian` for `V_C` along `linearLegendreMap` equals
`2 * (6(u'^2 + v'^2) - (V₀ + 4 V₁) u^4 - (4 V₁ - V₀) v^4)`, hence vanishes iff `constraintC`. -/
theorem hybridHamiltonian_uvToHybridC (V₀ V₁ u u' v v' : ℝ)
    (huv_sub : 0 < u - v) (huv_add : 0 < u + v) :
    let potC : ℝ → ℝ := fun φ ↦ V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2)
    let q := uvToHybridC u v
    let q' := ![u' + v', 4 * (u - v) * (v * u' - u * v') / (u + v) ^ 3]
    hybridHamiltonian potC (TauCeti.linearLegendreMap (hybridGaugeLagrangian potC) (q, q')) =
      2 * (6 * (u' ^ 2 + v' ^ 2) - (V₀ + 4 * V₁) * u ^ 4 - (4 * V₁ - V₀) * v ^ 4) := by
  intro potC q q'
  have hq : q ∈ hybridDomain := uvToHybridC_mem_hybridDomain huv_sub huv_add
  rw [linearLegendreMap_hybridGaugeLagrangian,
    hybridHamiltonian_apply_hybridDomain potC (by rw [mem_hybridPhaseDomain_iff]; exact hq)]
  simp only [hybridMinisuperspaceMetric_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    q, q', potC, uvToHybridC_zero, uvToHybridC_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_sq (div_pos huv_sub huv_add).le]
  field_simp [huv_sub.ne', huv_add.ne']; ring

/-- The **repaired** separated first-order system (`Eq. (48)`, replacing `V₁` with
`4 * V₁ - V₀`): `6 u'^2 - (V₀ + 4 V₁) u^4 = h₁` and `6 v'^2 - (4 * V₁ - V₀) v^4 = -h₁`. -/
def separatedOdeC (V₀ V₁ h₁ u u' v v' : ℝ) : Prop :=
  6 * u' ^ 2 - (V₀ + 4 * V₁) * u ^ 4 = h₁ ∧ 6 * v' ^ 2 - (4 * V₁ - V₀) * v ^ 4 = -h₁

/-- Definitional equivalence for `separatedOdeC`. -/
theorem separatedOdeC_def (V₀ V₁ h₁ u u' v v' : ℝ) :
    separatedOdeC V₀ V₁ h₁ u u' v v' ↔
      6 * u' ^ 2 - (V₀ + 4 * V₁) * u ^ 4 = h₁ ∧ 6 * v' ^ 2 - (4 * V₁ - V₀) * v ^ 4 = -h₁ := by
  rfl

/-- Any solution of `eulerLagrangeC` on an open preconnected set `s` satisfying `constraintC` at
one point `t₀ ∈ s` satisfies `separatedOdeC` on all of `s`. -/
theorem separatedOdeC_of_eulerLagrangeC (V₀ V₁ : ℝ) {s : Set ℝ} {u u' u'' v v' v'' : ℝ → ℝ}
    {t₀ : ℝ} (hs : IsOpen s) (hsp : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hsol : ∀ t ∈ s, HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t ∧
      HasDerivAt v (v' t) t ∧ HasDerivAt v' (v'' t) t ∧
      eulerLagrangeC V₀ V₁ (u t) (u'' t) (v t) (v'' t))
    (hc₀ : constraintC V₀ V₁ (u t₀) (u' t₀) (v t₀) (v' t₀)) :
    let h₁ := 6 * u' t₀ ^ 2 - (V₀ + 4 * V₁) * u t₀ ^ 4
    ∀ t ∈ s, separatedOdeC V₀ V₁ h₁ (u t) (u' t) (v t) (v' t) ∧
      constraintC V₀ V₁ (u t) (u' t) (v t) (v' t) := by
  intro h₁ t ht
  let Eu : ℝ → ℝ := fun r ↦ 6 * u' r ^ 2 - (V₀ + 4 * V₁) * u r ^ 4
  let Ev : ℝ → ℝ := fun r ↦ 6 * v' r ^ 2 - (4 * V₁ - V₀) * v r ^ 4
  have hEu_deriv : ∀ r ∈ s, HasDerivAt Eu 0 r := fun r hr ↦ by
    obtain ⟨hu, hu', _, _, hel⟩ := hsol r hr
    have hd : HasDerivAt Eu (12 * u' r * (u'' r - (V₀ + 4 * V₁) / 3 * u r ^ 3)) r :=
      (((hu'.fun_pow 2).const_mul 6).fun_sub
        ((hu.fun_pow 4).const_mul (V₀ + 4 * V₁))).congr_deriv (by ring)
    rwa [hel.1, mul_zero] at hd
  have hEv_deriv : ∀ r ∈ s, HasDerivAt Ev 0 r := fun r hr ↦ by
    obtain ⟨_, _, hv, hv', hel⟩ := hsol r hr
    have hd : HasDerivAt Ev (12 * v' r * (v'' r - (4 * V₁ - V₀) / 3 * v r ^ 3)) r :=
      (((hv'.fun_pow 2).const_mul 6).fun_sub
        ((hv.fun_pow 4).const_mul (4 * V₁ - V₀))).congr_deriv (by ring)
    rwa [hel.2, mul_zero] at hd
  have hEu_const : Eu t = Eu t₀ := hs.is_const_of_deriv_eq_zero hsp
    (fun r hr ↦ (hEu_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hEu_deriv r hr).deriv) ht ht₀
  have hEv_const : Ev t = Ev t₀ := hs.is_const_of_deriv_eq_zero hsp
    (fun r hr ↦ (hEv_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hEv_deriv r hr).deriv) ht ht₀
  rw [constraintC_def] at hc₀
  have hsep : separatedOdeC V₀ V₁ h₁ (u t) (u' t) (v t) (v' t) :=
    ⟨hEu_const, hEv_const.trans (by dsimp [Ev, h₁]; linarith)⟩
  exact ⟨hsep, by rw [constraintC_def]; linarith [hsep.1, hsep.2]⟩

/-- Conversely, along any curve solving `separatedOdeC` on an open set `s`, wherever `u' t ≠ 0` and
`v' t ≠ 0`, both `eulerLagrangeC` and `constraintC` hold. -/
theorem eulerLagrangeC_and_constraintC_of_separatedOdeC (V₀ V₁ h₁ : ℝ) {s : Set ℝ}
    {u u' u'' v v' v'' : ℝ → ℝ} {t : ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hsep : ∀ r ∈ s, separatedOdeC V₀ V₁ h₁ (u r) (u' r) (v r) (v' r))
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' (u'' t) t)
    (hv : HasDerivAt v (v' t) t) (hv' : HasDerivAt v' (v'' t) t)
    (hu0 : u' t ≠ 0) (hv0 : v' t ≠ 0) :
    eulerLagrangeC V₀ V₁ (u t) (u'' t) (v t) (v'' t) ∧
      constraintC V₀ V₁ (u t) (u' t) (v t) (v' t) := by
  have hdu : HasDerivAt (fun r ↦ 6 * u' r ^ 2 - (V₀ + 4 * V₁) * u r ^ 4)
      (12 * u' t * (u'' t - (V₀ + 4 * V₁) / 3 * u t ^ 3)) t :=
    (((hu'.fun_pow 2).const_mul 6).fun_sub
      ((hu.fun_pow 4).const_mul (V₀ + 4 * V₁))).congr_deriv (by ring)
  have hdv : HasDerivAt (fun r ↦ 6 * v' r ^ 2 - (4 * V₁ - V₀) * v r ^ 4)
      (12 * v' t * (v'' t - (4 * V₁ - V₀) / 3 * v t ^ 3)) t :=
    (((hv'.fun_pow 2).const_mul 6).fun_sub
      ((hv.fun_pow 4).const_mul (4 * V₁ - V₀))).congr_deriv (by ring)
  have hdu0 := (hasDerivAt_const t h₁).congr_of_eventuallyEq
    (eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ (hsep r hr).1)
  have hdv0 := (hasDerivAt_const t (-h₁)).congr_of_eventuallyEq
    (eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ (hsep r hr).2)
  exact ⟨⟨(mul_eq_zero.mp (hdu.unique hdu0)).resolve_left (mul_ne_zero (by norm_num) hu0),
      (mul_eq_zero.mp (hdv.unique hdv0)).resolve_left (mul_ne_zero (by norm_num) hv0)⟩,
    by rw [constraintC_def]; linarith [(hsep t ht).1, (hsep t ht).2]⟩

private theorem kC_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem kC_sq_lt_one : (1 / Real.sqrt 2 : ℝ) ^ 2 < 1 := by rw [kC_sq]; norm_num

private theorem jacobiDn_kC_sq (θ : ℝ) :
    jacobiDn (1 / Real.sqrt 2) θ ^ 2 = (1 + jacobiCn (1 / Real.sqrt 2) θ ^ 2) / 2 := by
  rw [jacobiDn_sq kC_sq_lt_one.le θ, kC_sq]
  linarith [jacobiSn_sq_add_jacobiCn_sq (1 / Real.sqrt 2) θ]

private theorem hasDerivAt_jacobiSn_aff (Ω t₀ t : ℝ) :
    HasDerivAt (fun r ↦ jacobiSn (1 / Real.sqrt 2) (Ω * (r - t₀)))
      (Ω * jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
        jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))) t := by
  have haff := ((hasDerivAt_id t).sub_const t₀).const_mul Ω
  exact ((hasDerivAt_jacobiSn kC_sq_lt_one (Ω * (t - t₀))).comp t haff).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private theorem hasDerivAt_jacobiCn_aff (Ω t₀ t : ℝ) :
    HasDerivAt (fun r ↦ jacobiCn (1 / Real.sqrt 2) (Ω * (r - t₀)))
      (-Ω * jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
        jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))) t := by
  have haff := ((hasDerivAt_id t).sub_const t₀).const_mul Ω
  exact ((hasDerivAt_jacobiCn kC_sq_lt_one (Ω * (t - t₀))).comp t haff).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private theorem hasDerivAt_jacobiDn_aff (Ω t₀ t : ℝ) :
    HasDerivAt (fun r ↦ jacobiDn (1 / Real.sqrt 2) (Ω * (r - t₀)))
      (-(1 / 2 : ℝ) * Ω * jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
        jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀))) t := by
  have haff := ((hasDerivAt_id t).sub_const t₀).const_mul Ω
  exact ((hasDerivAt_jacobiDn kC_sq_lt_one (Ω * (t - t₀))).comp t haff).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by rw [kC_sq]; ring)

private theorem jacobi_kC_package (Ω t₀ t : ℝ) :
    HasDerivAt (fun r ↦ jacobiSn (1 / Real.sqrt 2) (Ω * (r - t₀)))
        (Ω * jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
          jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))) t ∧
      HasDerivAt (fun r ↦ jacobiCn (1 / Real.sqrt 2) (Ω * (r - t₀)))
        (-Ω * jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
          jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))) t ∧
      HasDerivAt (fun r ↦ jacobiDn (1 / Real.sqrt 2) (Ω * (r - t₀)))
        (-(1 / 2 : ℝ) * Ω * jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) *
          jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀))) t ∧
      jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) ^ 2 =
        1 - jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ^ 2 ∧
      jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀)) ^ 2 =
        (1 + jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ^ 2) / 2 :=
  ⟨hasDerivAt_jacobiSn_aff Ω t₀ t, hasDerivAt_jacobiCn_aff Ω t₀ t,
    hasDerivAt_jacobiDn_aff Ω t₀ t,
    by linarith [jacobiSn_sq_add_jacobiCn_sq (1 / Real.sqrt 2) (Ω * (t - t₀))],
    jacobiDn_kC_sq (Ω * (t - t₀))⟩

/-- Jacobi `cn` solution `u(t) = A * jacobiCn (1 / √2) (Ω * (t - t₀))` of the quartic ODE
`6 u'^2 - Vbar * u^4 = 3 A^2 Ω^2` and `u'' - (Vbar / 3) * u^3 = 0` (`Vbar = -3 Ω^2 / A^2`). -/
theorem jacobiCn_solves_quarticC (A Ω t₀ t : ℝ) (hA : A ≠ 0) :
    let k := 1 / Real.sqrt 2
    let u : ℝ → ℝ := fun r ↦ A * jacobiCn k (Ω * (r - t₀))
    let u' : ℝ → ℝ := fun r ↦ -A * Ω * jacobiSn k (Ω * (r - t₀)) * jacobiDn k (Ω * (r - t₀))
    let u'' : ℝ := -A * Ω ^ 2 * jacobiCn k (Ω * (t - t₀)) ^ 3
    let Vbar := -3 * Ω ^ 2 / A ^ 2
    HasDerivAt u (u' t) t ∧ HasDerivAt u' u'' t ∧
      6 * u' t ^ 2 - Vbar * u t ^ 4 = 3 * A ^ 2 * Ω ^ 2 ∧ u'' - Vbar / 3 * u t ^ 3 = 0 := by
  intro k u u' u'' Vbar
  obtain ⟨hs, hc, hd, hsc, hdn⟩ := jacobi_kC_package Ω t₀ t
  refine ⟨(hc.const_mul A).congr_deriv (by simp only [u']; ring), ?_, ?_, ?_⟩
  · have hprod := (hs.fun_mul hd).const_mul (-A * Ω)
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp only [u']; ring)
      ).congr_deriv ?_
    dsimp only [u'', k]
    generalize jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) = s at hsc
    generalize jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) = c at hsc hdn
    generalize jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀)) = d at hdn
    linear_combination -A * Ω ^ 2 * c * hdn + 1 / 2 * A * Ω ^ 2 * c * hsc
  · dsimp only [u', u, Vbar, k]
    generalize jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀)) = s at hsc
    generalize jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) = c at hsc hdn
    generalize jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀)) = d at hdn
    rw [show (-A * Ω * s * d) ^ 2 = A ^ 2 * Ω ^ 2 * s ^ 2 * d ^ 2 by ring, hsc, hdn]
    field_simp [hA]; ring
  · dsimp only [u'', u, Vbar, k]
    generalize jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) = c
    field_simp [hA]; ring

/-- Reciprocal Jacobi `cn` solution `u(t) = A / jacobiCn (1 / √2) (Ω * (t - t₀))` of the
quartic ODE (`Vbar = 3 Ω^2 / A^2`, `Hbar = -3 A^2 Ω^2`). -/
theorem jacobiInvCn_solves_quarticC (A Ω t₀ t : ℝ) (hA : A ≠ 0)
    (hc0 : jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ≠ 0) :
    let k := 1 / Real.sqrt 2
    let u : ℝ → ℝ := fun r ↦ A / jacobiCn k (Ω * (r - t₀))
    let u' : ℝ → ℝ := fun r ↦
      A * Ω * jacobiSn k (Ω * (r - t₀)) * jacobiDn k (Ω * (r - t₀)) /
        jacobiCn k (Ω * (r - t₀)) ^ 2
    let u'' : ℝ := A * Ω ^ 2 / jacobiCn k (Ω * (t - t₀)) ^ 3
    let Vbar := 3 * Ω ^ 2 / A ^ 2
    HasDerivAt u (u' t) t ∧ HasDerivAt u' u'' t ∧
      6 * u' t ^ 2 - Vbar * u t ^ 4 = -3 * A ^ 2 * Ω ^ 2 ∧ u'' - Vbar / 3 * u t ^ 3 = 0 := by
  intro k u u' u'' Vbar
  obtain ⟨hs, hc, hd, hsc, hdn⟩ := jacobi_kC_package Ω t₀ t
  set s := jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀))
  set c := jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀))
  set d := jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))
  have hc0' : c ≠ 0 := hc0
  refine ⟨((hasDerivAt_const t A).fun_div hc hc0).congr_deriv ?_, ?_, ?_, ?_⟩
  · change (0 * c - A * (-Ω * s * d)) / c ^ 2 = A * Ω * s * d / c ^ 2; ring
  · have hq := ((hs.fun_mul hd).const_mul (A * Ω)).fun_div (hc.fun_pow 2) (pow_ne_zero 2 hc0)
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp only [u']; ring)
      ).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change (A * Ω * (Ω * c * d * d + s * (-(1 / 2) * Ω * s * c)) * c ^ 2 -
        A * Ω * (s * d) * (2 * c * (-Ω * s * d))) / (c ^ 2) ^ 2 = A * Ω ^ 2 / c ^ 3
    rw [show Ω * c * d * d + s * (-(1 / 2) * Ω * s * c) =
        Ω * c * d ^ 2 - 1 / 2 * Ω * c * s ^ 2 by ring,
      show A * Ω * (s * d) * (2 * c * (-Ω * s * d)) =
        -2 * A * Ω ^ 2 * c * s ^ 2 * d ^ 2 by ring, hdn, hsc]
    field_simp [hc0']; ring
  · change 6 * (A * Ω * s * d / c ^ 2) ^ 2 - (3 * Ω ^ 2 / A ^ 2) * (A / c) ^ 4 =
      -3 * A ^ 2 * Ω ^ 2
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsc, hdn]; field_simp [hA, hc0']; ring
  · change A * Ω ^ 2 / c ^ 3 - (3 * Ω ^ 2 / A ^ 2) / 3 * (A / c) ^ 3 = 0
    field_simp [hA, hc0']; ring

/-- Ratio Jacobi solution `u(t) = A * sn / (1 + cn)` at `k = 1 / √2` solving the quartic ODE
with `Vbar = 3 Ω^2 / (2 A^2)` and `Hbar = 3 / 2 * A^2 * Ω^2`. -/
theorem jacobiSnDivOneAddCn_solves_quarticC (A Ω t₀ t : ℝ) (hA : A ≠ 0)
    (h1c : 1 + jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ≠ 0) :
    let k := 1 / Real.sqrt 2
    let u : ℝ → ℝ := fun r ↦ A * jacobiSn k (Ω * (r - t₀)) / (1 + jacobiCn k (Ω * (r - t₀)))
    let u' : ℝ → ℝ := fun r ↦ A * Ω * jacobiDn k (Ω * (r - t₀)) / (1 + jacobiCn k (Ω * (r - t₀)))
    let u'' : ℝ := A * Ω ^ 2 / 2 * (jacobiSn k (Ω * (t - t₀)) / (1 + jacobiCn k (Ω * (t - t₀)))) ^ 3
    let Vbar := 3 * Ω ^ 2 / (2 * A ^ 2)
    HasDerivAt u (u' t) t ∧ HasDerivAt u' u'' t ∧
      6 * u' t ^ 2 - Vbar * u t ^ 4 = 3 / 2 * A ^ 2 * Ω ^ 2 ∧ u'' - Vbar / 3 * u t ^ 3 = 0 := by
  intro k u u' u'' Vbar
  obtain ⟨hs, hc, hd, hsc, hdn⟩ := jacobi_kC_package Ω t₀ t
  set d := jacobiDn (1 / Real.sqrt 2) (Ω * (t - t₀))
  set c := jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀))
  set s := jacobiSn (1 / Real.sqrt 2) (Ω * (t - t₀))
  have h1c' : 1 + c ≠ 0 := h1c
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((hs.const_mul A).fun_div (hc.const_add 1) h1c).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (A * (Ω * c * d) * (1 + c) - A * s * (-Ω * s * d)) / (1 + c) ^ 2 =
      A * Ω * d / (1 + c)
    rw [show A * (Ω * c * d) * (1 + c) - A * s * (-Ω * s * d) =
      A * Ω * c * d * (1 + c) + A * Ω * d * s ^ 2 by ring, hsc]
    field_simp [h1c']; ring
  · refine (((hd.const_mul (A * Ω)).fun_div (hc.const_add 1) h1c).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (A * Ω * (-(1 / 2) * Ω * s * c) * (1 + c) - A * Ω * d * (-Ω * s * d)) / (1 + c) ^ 2 =
      A * Ω ^ 2 / 2 * (s / (1 + c)) ^ 3
    rw [div_pow, show s ^ 3 = s * s ^ 2 by ring,
      show A * Ω * d * (-Ω * s * d) = -A * Ω ^ 2 * s * d ^ 2 by ring, hsc, hdn]
    field_simp [h1c']; ring
  · change 6 * (A * Ω * d / (1 + c)) ^ 2 - (3 * Ω ^ 2 / (2 * A ^ 2)) * (A * s / (1 + c)) ^ 4 =
      3 / 2 * A ^ 2 * Ω ^ 2
    rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, show s ^ 4 = (s ^ 2) ^ 2 by ring, hdn, hsc]
    field_simp [hA, h1c']; ring
  · change A * Ω ^ 2 / 2 * (s / (1 + c)) ^ 3 - (3 * Ω ^ 2 / (2 * A ^ 2)) / 3 *
      (A * s / (1 + c)) ^ 3 = 0
    field_simp [hA, h1c']; ring

private theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Exact Jacobi elliptic solution `(u, v)` of `separatedOdeC`, `eulerLagrangeC`, and `constraintC`
in the regime `V₀ + 4 V₁ < 0`, `4 V₁ - V₀ > 0`, `h₁ > 0` (`u` via `jacobiCn`, `v` via
`1 / jacobiCn`, staying in `uvDomainC` at `t₀` whenever `0 < V₁`). -/
theorem jacobiElliptic_solves_separatedOdeC_negPosPos (V₀ V₁ h₁ t₀ : ℝ)
    (hV0b : V₀ + 4 * V₁ < 0) (hV1b : 0 < 4 * V₁ - V₀) (hh₁ : 0 < h₁) :
    let Au := (h₁ / (-(V₀ + 4 * V₁))) ^ (1 / 4 : ℝ)
    let Ωu := Real.sqrt ((-(V₀ + 4 * V₁)) / 3 * Au ^ 2)
    let Av := (h₁ / (4 * V₁ - V₀)) ^ (1 / 4 : ℝ)
    let Ωv := Real.sqrt ((4 * V₁ - V₀) / 3 * Av ^ 2)
    let k := 1 / Real.sqrt 2
    let u : ℝ → ℝ := fun t ↦ Au * jacobiCn k (Ωu * (t - t₀))
    let v : ℝ → ℝ := fun t ↦ Av / jacobiCn k (Ωv * (t - t₀))
    (∀ t, jacobiCn k (Ωv * (t - t₀)) ≠ 0 →
      separatedOdeC V₀ V₁ h₁ (u t) (deriv u t) (v t) (deriv v t) ∧
      eulerLagrangeC V₀ V₁ (u t) (deriv (deriv u) t) (v t) (deriv (deriv v) t) ∧
      constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t)) ∧
    (0 < V₁ → uvToHybridC (u t₀) (v t₀) ∈ hybridDomain) := by
  intro Au Ωu Av Ωv k u v
  have hneg : 0 < -(V₀ + 4 * V₁) := neg_pos.mpr hV0b
  have hAu_pos : 0 < Au := Real.rpow_pos_of_pos (div_pos hh₁ hneg) _
  have hAv_pos : 0 < Av := Real.rpow_pos_of_pos (div_pos hh₁ hV1b) _
  have hAu4 : Au ^ 4 = h₁ / (-(V₀ + 4 * V₁)) := rpow_quarter_pow_four (div_pos hh₁ hneg).le
  have hAv4 : Av ^ 4 = h₁ / (4 * V₁ - V₀) := rpow_quarter_pow_four (div_pos hh₁ hV1b).le
  have hΩu2 : Ωu ^ 2 = -(V₀ + 4 * V₁) / 3 * Au ^ 2 := Real.sq_sqrt (by positivity)
  have hΩv2 : Ωv ^ 2 = (4 * V₁ - V₀) / 3 * Av ^ 2 := Real.sq_sqrt (by positivity)
  have hVu_eq : -3 * Ωu ^ 2 / Au ^ 2 = V₀ + 4 * V₁ := by
    rw [hΩu2]; field_simp [hAu_pos.ne']
  have hVv_eq : 3 * Ωv ^ 2 / Av ^ 2 = 4 * V₁ - V₀ := by
    rw [hΩv2]; field_simp [hAv_pos.ne']
  have hHu_eq : 3 * Au ^ 2 * Ωu ^ 2 = h₁ := by
    rw [hΩu2, show 3 * Au ^ 2 * (-(V₀ + 4 * V₁) / 3 * Au ^ 2) =
      -(V₀ + 4 * V₁) * Au ^ 4 by ring, hAu4, mul_div_cancel₀ _ hneg.ne']
  have hHv_eq : -3 * Av ^ 2 * Ωv ^ 2 = -h₁ := by
    rw [hΩv2, show -3 * Av ^ 2 * ((4 * V₁ - V₀) / 3 * Av ^ 2) =
      -(4 * V₁ - V₀) * Av ^ 4 by ring, hAv4]; field_simp [hV1b.ne']
  refine ⟨fun t hcn ↦ ?_, fun hV1 ↦ ?_⟩
  · obtain ⟨hu, hu', hode_u, hel_u⟩ := jacobiCn_solves_quarticC Au Ωu t₀ t hAu_pos.ne'
    obtain ⟨hv, hv', hode_v, hel_v⟩ := jacobiInvCn_solves_quarticC Av Ωv t₀ t hAv_pos.ne' hcn
    have hdu' : deriv (deriv u) t = -Au * Ωu ^ 2 * jacobiCn k (Ωu * (t - t₀)) ^ 3 := by
      rw [show deriv u = fun r ↦
        -Au * Ωu * jacobiSn k (Ωu * (r - t₀)) * jacobiDn k (Ωu * (r - t₀))
        from funext fun r ↦ (jacobiCn_solves_quarticC Au Ωu t₀ r hAu_pos.ne').1.deriv]
      exact hu'.deriv
    have hdv' : deriv (deriv v) t = Av * Ωv ^ 2 / jacobiCn k (Ωv * (t - t₀)) ^ 3 := by
      have hcont : Continuous fun r ↦ jacobiCn k (Ωv * (r - t₀)) :=
        (continuous_jacobiCn k).comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hev : deriv v =ᶠ[𝓝 t] fun r ↦
          Av * Ωv * jacobiSn k (Ωv * (r - t₀)) * jacobiDn k (Ωv * (r - t₀)) /
            jacobiCn k (Ωv * (r - t₀)) ^ 2 :=
        eventually_of_mem ((isOpen_ne.preimage hcont).mem_nhds hcn) fun r hr ↦
          (jacobiInvCn_solves_quarticC Av Ωv t₀ r hAv_pos.ne' hr).1.deriv
      rw [hev.deriv_eq]; exact hv'.deriv
    rw [hVu_eq, hHu_eq, ← hu.deriv] at hode_u; rw [hVu_eq, ← hdu'] at hel_u
    rw [hVv_eq, hHv_eq, ← hv.deriv] at hode_v; rw [hVv_eq, ← hdv'] at hel_v
    exact ⟨⟨hode_u, hode_v⟩, ⟨hel_u, hel_v⟩, by rw [constraintC_def]; linarith [hode_u, hode_v]⟩
  · have hAv_lt_Au : Av < Au := Real.rpow_lt_rpow (div_pos hh₁ hV1b).le
      (div_lt_div_of_pos_left hh₁ hneg (by linarith)) (by norm_num)
    refine uvToHybridC_mem_hybridDomain ?_ ?_ <;>
      · simp only [u, v, sub_self, mul_zero, jacobiCn_zero, mul_one, div_one]; linarith

/-- Exact Jacobi elliptic solution `(u, v)` of `separatedOdeC`, `eulerLagrangeC`, and
`constraintC` in the regime `V₀ + 4 V₁ > 0`, `4 V₁ - V₀ > 0`, `h₁ > 0` (`u` via `sn / (1 + cn)`,
`v` via `1 / cn`), together with shifted initial phases placing `(u, v)` in `uvDomainC` (hence
mapping to `hybridDomain`). -/
theorem jacobiElliptic_solves_separatedOdeC_posPosPos (V₀ V₁ h₁ : ℝ)
    (hV0b : 0 < V₀ + 4 * V₁) (hV1b : 0 < 4 * V₁ - V₀) (hh₁ : 0 < h₁) :
    let Au := (h₁ / (V₀ + 4 * V₁)) ^ (1 / 4 : ℝ)
    let Ωu := Real.sqrt (2 / 3 * (V₀ + 4 * V₁) * Au ^ 2)
    let Av := (h₁ / (4 * V₁ - V₀)) ^ (1 / 4 : ℝ)
    let Ωv := Real.sqrt ((4 * V₁ - V₀) / 3 * Av ^ 2)
    let k := 1 / Real.sqrt 2
    let u : ℝ → ℝ → ℝ := fun t₀u r ↦
      Au * jacobiSn k (Ωu * (r - t₀u)) / (1 + jacobiCn k (Ωu * (r - t₀u)))
    let v : ℝ → ℝ → ℝ := fun t₀v r ↦ Av / jacobiCn k (Ωv * (r - t₀v))
    (∀ t₀u t₀v t : ℝ,
      1 + jacobiCn k (Ωu * (t - t₀u)) ≠ 0 → jacobiCn k (Ωv * (t - t₀v)) ≠ 0 →
      separatedOdeC V₀ V₁ h₁ (u t₀u t) (deriv (u t₀u) t) (v t₀v t) (deriv (v t₀v) t) ∧
      eulerLagrangeC V₀ V₁ (u t₀u t) (deriv (deriv (u t₀u)) t)
        (v t₀v t) (deriv (deriv (v t₀v)) t) ∧
      constraintC V₀ V₁ (u t₀u t) (deriv (u t₀u) t) (v t₀v t) (deriv (v t₀v) t)) ∧
    (∃ t₀u t₀v t : ℝ,
      1 + jacobiCn k (Ωu * (t - t₀u)) ≠ 0 ∧ jacobiCn k (Ωv * (t - t₀v)) ≠ 0 ∧
      uvToHybridC (u t₀u t) (v t₀v t) ∈ hybridDomain) := by
  intro Au Ωu Av Ωv k u v
  have hAu_pos : 0 < Au := Real.rpow_pos_of_pos (div_pos hh₁ hV0b) _
  have hAv_pos : 0 < Av := Real.rpow_pos_of_pos (div_pos hh₁ hV1b) _
  have hΩu_pos : 0 < Ωu := Real.sqrt_pos.mpr (by positivity)
  have hAu4 : Au ^ 4 = h₁ / (V₀ + 4 * V₁) := rpow_quarter_pow_four (div_pos hh₁ hV0b).le
  have hAv4 : Av ^ 4 = h₁ / (4 * V₁ - V₀) := rpow_quarter_pow_four (div_pos hh₁ hV1b).le
  have hΩu2 : Ωu ^ 2 = 2 / 3 * (V₀ + 4 * V₁) * Au ^ 2 := Real.sq_sqrt (by positivity)
  have hΩv2 : Ωv ^ 2 = (4 * V₁ - V₀) / 3 * Av ^ 2 := Real.sq_sqrt (by positivity)
  have hVu_eq : 3 * Ωu ^ 2 / (2 * Au ^ 2) = V₀ + 4 * V₁ := by
    rw [hΩu2]; field_simp [hAu_pos.ne']
  have hVv_eq : 3 * Ωv ^ 2 / Av ^ 2 = 4 * V₁ - V₀ := by
    rw [hΩv2]; field_simp [hAv_pos.ne']
  have hHu_eq : 3 / 2 * Au ^ 2 * Ωu ^ 2 = h₁ := by
    rw [hΩu2, show 3 / 2 * Au ^ 2 * (2 / 3 * (V₀ + 4 * V₁) * Au ^ 2) =
      (V₀ + 4 * V₁) * Au ^ 4 by ring, hAu4]; field_simp [hV0b.ne']
  have hHv_eq : -3 * Av ^ 2 * Ωv ^ 2 = -h₁ := by
    rw [hΩv2, show -3 * Av ^ 2 * ((4 * V₁ - V₀) / 3 * Av ^ 2) =
      -(4 * V₁ - V₀) * Av ^ 4 by ring, hAv4]; field_simp [hV1b.ne']
  refine ⟨fun t₀u t₀v t h1c hcn ↦ ?_, ?_⟩
  · obtain ⟨hu, hu', hode_u, hel_u⟩ :=
      jacobiSnDivOneAddCn_solves_quarticC Au Ωu t₀u t hAu_pos.ne' h1c
    obtain ⟨hv, hv', hode_v, hel_v⟩ := jacobiInvCn_solves_quarticC Av Ωv t₀v t hAv_pos.ne' hcn
    have hdu' : deriv (deriv (u t₀u)) t =
        Au * Ωu ^ 2 / 2 *
          (jacobiSn k (Ωu * (t - t₀u)) / (1 + jacobiCn k (Ωu * (t - t₀u)))) ^ 3 := by
      have hcont : Continuous fun r ↦ 1 + jacobiCn k (Ωu * (r - t₀u)) :=
        continuous_const.add ((continuous_jacobiCn k).comp
          (continuous_const.mul (continuous_id.sub continuous_const)))
      have hev : deriv (u t₀u) =ᶠ[𝓝 t] fun r ↦
          Au * Ωu * jacobiDn k (Ωu * (r - t₀u)) / (1 + jacobiCn k (Ωu * (r - t₀u))) :=
        eventually_of_mem ((isOpen_ne.preimage hcont).mem_nhds h1c) fun r hr ↦
          (jacobiSnDivOneAddCn_solves_quarticC Au Ωu t₀u r hAu_pos.ne' hr).1.deriv
      rw [hev.deriv_eq]; exact hu'.deriv
    have hdv' : deriv (deriv (v t₀v)) t = Av * Ωv ^ 2 / jacobiCn k (Ωv * (t - t₀v)) ^ 3 := by
      have hcont : Continuous fun r ↦ jacobiCn k (Ωv * (r - t₀v)) :=
        (continuous_jacobiCn k).comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hev : deriv (v t₀v) =ᶠ[𝓝 t] fun r ↦
          Av * Ωv * jacobiSn k (Ωv * (r - t₀v)) * jacobiDn k (Ωv * (r - t₀v)) /
            jacobiCn k (Ωv * (r - t₀v)) ^ 2 :=
        eventually_of_mem ((isOpen_ne.preimage hcont).mem_nhds hcn) fun r hr ↦
          (jacobiInvCn_solves_quarticC Av Ωv t₀v r hAv_pos.ne' hr).1.deriv
      rw [hev.deriv_eq]; exact hv'.deriv
    rw [hVu_eq, hHu_eq, ← hu.deriv] at hode_u; rw [hVu_eq, ← hdu'] at hel_u
    rw [hVv_eq, hHv_eq, ← hv.deriv] at hode_v; rw [hVv_eq, ← hdv'] at hel_v
    exact ⟨⟨hode_u, hode_v⟩, ⟨hel_u, hel_v⟩, by rw [constraintC_def]; linarith [hode_u, hode_v]⟩
  · let M : ℝ := Av / Au + 1
    let α : ℝ := 2 * Real.arctan M
    let θ : ℝ := legendreF α k
    refine ⟨-(θ / Ωu), 0, 0, ?_, by simp [jacobiCn_zero], ?_⟩
    · have harg : Ωu * ((0 : ℝ) - -(θ / Ωu)) = θ := by field_simp [hΩu_pos.ne']; ring
      have hcos_pos : 0 < Real.cos (Real.arctan M) := Real.cos_arctan_pos M
      have h1c : 1 + Real.cos α = 2 * Real.cos (Real.arctan M) ^ 2 := by
        rw [show α = 2 * Real.arctan M from rfl, Real.cos_two_mul]; ring
      rw [harg, jacobiCn_def, jacobiAm_legendreF kC_sq_lt_one, h1c]
      exact (mul_pos two_pos (sq_pos_of_ne_zero hcos_pos.ne')).ne'
    · have harg : Ωu * ((0 : ℝ) - -(θ / Ωu)) = θ := by field_simp [hΩu_pos.ne']; ring
      have hcos_pos : 0 < Real.cos (Real.arctan M) := Real.cos_arctan_pos M
      have h1c : 1 + Real.cos α = 2 * Real.cos (Real.arctan M) ^ 2 := by
        rw [show α = 2 * Real.arctan M from rfl, Real.cos_two_mul]; ring
      have hsin : Real.sin α = 2 * Real.sin (Real.arctan M) * Real.cos (Real.arctan M) := by
        rw [show α = 2 * Real.arctan M from rfl, Real.sin_two_mul]
      have hrat : Real.sin α / (1 + Real.cos α) = M := by
        rw [hsin, h1c, show (2 * Real.sin (Real.arctan M) * Real.cos (Real.arctan M)) /
            (2 * Real.cos (Real.arctan M) ^ 2) =
            Real.sin (Real.arctan M) / Real.cos (Real.arctan M) by
          field_simp [hcos_pos.ne'], ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hu0 : u (-(θ / Ωu)) 0 = Av + Au := by
        dsimp only [u]; rw [harg, jacobiSn_def, jacobiCn_def, jacobiAm_legendreF kC_sq_lt_one,
          mul_div_assoc, hrat]
        dsimp only [M]; field_simp [hAu_pos.ne']
      have hv0 : v 0 0 = Av := by simp [v, jacobiCn_zero]
      exact uvToHybridC_mem_hybridDomain (by rw [hu0, hv0]; linarith) (by rw [hu0, hv0]; linarith)

/-- Exact `h₁ = 0` power-law solution `u(t) = ± √(6 / (V₀ + 4 V₁)) * (t - t₀)⁻¹`,
`v(t) = ± √(6 / (4 V₁ - V₀)) * (t - t₀)⁻¹` of `separatedOdeC`, `eulerLagrangeC`, and
`constraintC`. -/
theorem h1Zero_solves_separatedOdeC (V₀ V₁ su sv t₀ t : ℝ)
    (hV0b : 0 < V₀ + 4 * V₁) (hV1b : 0 < 4 * V₁ - V₀)
    (hsu : su ^ 2 = 1) (hsv : sv ^ 2 = 1) (ht : t ≠ t₀) :
    let u : ℝ → ℝ := fun r ↦ su * Real.sqrt (6 / (V₀ + 4 * V₁)) * (r - t₀)⁻¹
    let v : ℝ → ℝ := fun r ↦ sv * Real.sqrt (6 / (4 * V₁ - V₀)) * (r - t₀)⁻¹
    separatedOdeC V₀ V₁ 0 (u t) (deriv u t) (v t) (deriv v t) ∧
      eulerLagrangeC V₀ V₁ (u t) (deriv (deriv u) t) (v t) (deriv (deriv v) t) ∧
      constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t) := by
  intro u v
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  have hinv2 : HasDerivAt (fun r ↦ -1 / (r - t₀) ^ 2) (2 * (t - t₀) / ((t - t₀) ^ 2) ^ 2) t :=
    (((((hasDerivAt_id t).sub_const t₀).fun_pow 2).inv
      (pow_ne_zero 2 hsub)).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [neg_div, one_div]) |>.congr_deriv (by simp; ring)
  have hdu : ∀ r, r ≠ t₀ → deriv u r =
      su * Real.sqrt (6 / (V₀ + 4 * V₁)) * (-1 / (r - t₀) ^ 2) := fun r hr ↦
    ((((hasDerivAt_id r).sub_const t₀).inv (sub_ne_zero.mpr hr)).const_mul
      (su * Real.sqrt (6 / (V₀ + 4 * V₁)))).deriv
  have hdv : ∀ r, r ≠ t₀ → deriv v r =
      sv * Real.sqrt (6 / (4 * V₁ - V₀)) * (-1 / (r - t₀) ^ 2) := fun r hr ↦
    ((((hasDerivAt_id r).sub_const t₀).inv (sub_ne_zero.mpr hr)).const_mul
      (sv * Real.sqrt (6 / (4 * V₁ - V₀)))).deriv
  have hev_u : deriv u =ᶠ[𝓝 t] fun r ↦
      su * Real.sqrt (6 / (V₀ + 4 * V₁)) * (-1 / (r - t₀) ^ 2) :=
    eventually_of_mem (isOpen_ne.mem_nhds ht) fun r hr ↦ hdu r hr
  have hev_v : deriv v =ᶠ[𝓝 t] fun r ↦
      sv * Real.sqrt (6 / (4 * V₁ - V₀)) * (-1 / (r - t₀) ^ 2) :=
    eventually_of_mem (isOpen_ne.mem_nhds ht) fun r hr ↦ hdv r hr
  have hdu' : deriv (deriv u) t =
      su * Real.sqrt (6 / (V₀ + 4 * V₁)) * (2 * (t - t₀) / ((t - t₀) ^ 2) ^ 2) := by
    rw [hev_u.deriv_eq]; exact (hinv2.const_mul (su * Real.sqrt (6 / (V₀ + 4 * V₁)))).deriv
  have hdv' : deriv (deriv v) t =
      sv * Real.sqrt (6 / (4 * V₁ - V₀)) * (2 * (t - t₀) / ((t - t₀) ^ 2) ^ 2) := by
    rw [hev_v.deriv_eq]; exact (hinv2.const_mul (sv * Real.sqrt (6 / (4 * V₁ - V₀)))).deriv
  have hsq1 : Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 2 = 6 / (V₀ + 4 * V₁) :=
    Real.sq_sqrt (div_pos (by norm_num) hV0b).le
  have hsq2 : Real.sqrt (6 / (4 * V₁ - V₀)) ^ 2 = 6 / (4 * V₁ - V₀) :=
    Real.sq_sqrt (div_pos (by norm_num) hV1b).le
  have hsq1_4 : Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 4 = (6 / (V₀ + 4 * V₁)) ^ 2 := by
    rw [show Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 4 = (Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 2) ^ 2 by ring,
      hsq1]
  have hsq2_4 : Real.sqrt (6 / (4 * V₁ - V₀)) ^ 4 = (6 / (4 * V₁ - V₀)) ^ 2 := by
    rw [show Real.sqrt (6 / (4 * V₁ - V₀)) ^ 4 = (Real.sqrt (6 / (4 * V₁ - V₀)) ^ 2) ^ 2 by ring,
      hsq2]
  have hsu4 : su ^ 4 = 1 := by rw [show su ^ 4 = (su ^ 2) ^ 2 by ring, hsu, one_pow]
  have hsv4 : sv ^ 4 = 1 := by rw [show sv ^ 4 = (sv ^ 2) ^ 2 by ring, hsv, one_pow]
  have hode_u : 6 * deriv u t ^ 2 - (V₀ + 4 * V₁) * u t ^ 4 = 0 := by
    rw [hdu t ht]; dsimp [u]
    simp only [mul_pow, hsu, one_mul, hsu4, hsq1, hsq1_4]
    field_simp [hV0b.ne', hsub]; ring
  have hode_v : 6 * deriv v t ^ 2 - (4 * V₁ - V₀) * v t ^ 4 = -0 := by
    rw [hdv t ht]; dsimp [v]
    simp only [mul_pow, hsv, one_mul, hsv4, hsq2, hsq2_4]
    field_simp [hV1b.ne', hsub]; ring
  have hel_u : deriv (deriv u) t - (V₀ + 4 * V₁) / 3 * u t ^ 3 = 0 := by
    rw [hdu']; dsimp [u]
    rw [mul_pow, mul_pow, show su ^ 3 = su ^ 2 * su by ring, hsu, one_mul,
      show Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 3 =
        Real.sqrt (6 / (V₀ + 4 * V₁)) ^ 2 * Real.sqrt (6 / (V₀ + 4 * V₁)) by ring, hsq1]
    field_simp [hV0b.ne', hsub]; ring
  have hel_v : deriv (deriv v) t - (4 * V₁ - V₀) / 3 * v t ^ 3 = 0 := by
    rw [hdv']; dsimp [v]
    rw [mul_pow, mul_pow, show sv ^ 3 = sv ^ 2 * sv by ring, hsv, one_mul,
      show Real.sqrt (6 / (4 * V₁ - V₀)) ^ 3 =
        Real.sqrt (6 / (4 * V₁ - V₀)) ^ 2 * Real.sqrt (6 / (4 * V₁ - V₀)) by ring, hsq2]
    field_simp [hV1b.ne', hsub]; ring
  exact ⟨⟨hode_u, hode_v⟩, ⟨hel_u, hel_v⟩, by rw [constraintC_def]; linarith [hode_u, hode_v]⟩

/-- For `h₁ = 0` and `0 < V₀ + 4 V₁ < 4 V₁ - V₀` (i.e. `V₀ < 0 < V₀ + 4 V₁`), the positive
branch remains in `uvDomainC` for `t > t₀` with `a(t) = (√(6/(V₀+4V₁)) + √(6/(4V₁-V₀)))/(t-t₀)`. -/
theorem h1Zero_uvToHybridC_scaleFactor (V₀ V₁ t₀ t : ℝ)
    (hV0b : 0 < V₀ + 4 * V₁) (hV0 : V₀ < 0) (ht : t₀ < t) :
    let u := Real.sqrt (6 / (V₀ + 4 * V₁)) * (t - t₀)⁻¹
    let v := Real.sqrt (6 / (4 * V₁ - V₀)) * (t - t₀)⁻¹
    uvToHybridC u v ∈ hybridDomain ∧
      uvToHybridC u v 0 =
        (Real.sqrt (6 / (V₀ + 4 * V₁)) + Real.sqrt (6 / (4 * V₁ - V₀))) * (t - t₀)⁻¹ := by
  intro u v
  have hV1b : 0 < 4 * V₁ - V₀ := by linarith
  have hsq : Real.sqrt (6 / (4 * V₁ - V₀)) < Real.sqrt (6 / (V₀ + 4 * V₁)) :=
    Real.sqrt_lt_sqrt (div_pos (by norm_num) hV1b).le
      (div_lt_div_of_pos_left (by norm_num) hV0b (by linarith))
  have hsub : 0 < t - t₀ := sub_pos.mpr ht
  refine ⟨uvToHybridC_mem_hybridDomain ?_ ?_, by simp [uvToHybridC_zero, u, v, add_mul]⟩
  · dsimp [u, v]; rw [← sub_mul]; exact mul_pos (sub_pos.mpr hsq) (inv_pos.mpr hsub)
  · dsimp [u, v]; rw [← add_mul]
    exact mul_pos (add_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) hV0b))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) hV1b))) (inv_pos.mpr hsub)

/-- Equivalence of `separatedOdeC` with decoupled `separatedOdeBExpr` systems for `u` and `v`. -/
theorem separatedOdeC_iff_separatedOdeBExpr (V₀ V₁ h₁ u u' v v' : ℝ) :
    separatedOdeC V₀ V₁ h₁ u u' v v' ↔
      separatedOdeBExpr (V₀ + 4 * V₁) h₁ u u' = 0 ∧
        separatedOdeBExpr (4 * V₁ - V₀) (-h₁) v v' = 0 := by
  simp only [separatedOdeC_def, separatedOdeBExpr_apply, sub_eq_zero]

/-- Leading-order ARS balance for the `u`-component of `separatedOdeC` at `p = -1, q = -4`:
holds iff `V₀ + 4 V₁ = 6 / u₀^2`. -/
theorem hasLeadingOrderBalance_separatedOdeC_u (V₀ V₁ h₁ : ℝ) {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    HasLeadingOrderBalance (separatedOdeBExpr (V₀ + 4 * V₁) h₁) u₀ (-1) (-4) ↔
      V₀ + 4 * V₁ = 6 / u₀ ^ 2 :=
  hasLeadingOrderBalance_separatedOdeB (V₀ + 4 * V₁) h₁ hu₀

/-- Leading-order ARS balance for the `v`-component of `separatedOdeC` at `p = -1, q = -4`:
holds iff `4 V₁ - V₀ = 6 / v₀^2`. -/
theorem hasLeadingOrderBalance_separatedOdeC_v (V₀ V₁ h₁ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    HasLeadingOrderBalance (separatedOdeBExpr (4 * V₁ - V₀) (-h₁)) v₀ (-1) (-4) ↔
      4 * V₁ - V₀ = 6 / v₀ ^ 2 :=
  hasLeadingOrderBalance_separatedOdeB (4 * V₁ - V₀) (-h₁) hv₀

/-- Refutation of the `Eq. (45)` leading pole `p = -2` claimed after `Eq. (48)`: for every
nonzero `V̄`, `c ≠ 0`, and `q ≥ -8`, `separatedOdeBExpr V̄ h₁` admits no leading-order balance at
`p = -2` (the quartic potential `-V̄ c^4 τ^{-8}` dominates `6 c'^2 ∝ τ^{-6}`). -/
theorem not_hasLeadingOrderBalance_separatedOdeB_neg_two {Vbar c : ℝ} (hV : Vbar ≠ 0) (hc : c ≠ 0)
    (h₁ : ℝ) {q : ℝ} (hq : -8 ≤ q) :
    ¬ HasLeadingOrderBalance (separatedOdeBExpr Vbar h₁) c (-2) q := by
  intro hbal
  rw [hasLeadingOrderBalance_iff] at hbal
  have hq8 : 0 ≤ q + 8 := by linarith
  have hpow : Tendsto (fun τ : ℝ ↦ τ ^ (q + 8) * (τ ^ (-q) *
      separatedOdeBExpr Vbar h₁ (c * τ ^ (-2 : ℝ)) (c * (-2 : ℝ) * τ ^ ((-2 : ℝ) - 1))))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ τ ^ (q + 8)) 0 :=
      Real.continuousAt_rpow_const (0 : ℝ) (q + 8) (Or.inr hq8)
    have hbd : Tendsto (fun τ : ℝ ↦ τ ^ (q + 8)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (q + 8))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hbd.mul hbal.2
  have hlim : Tendsto (fun τ : ℝ ↦ 24 * c ^ 2 * τ ^ 2 - Vbar * c ^ 4 - h₁ * τ ^ 8)
      (𝓝[>] 0) (𝓝 (-(Vbar * c ^ 4))) := by
    have hcP : Continuous (fun τ : ℝ ↦ 24 * c ^ 2 * τ ^ 2 - Vbar * c ^ 4 - h₁ * τ ^ 8) := by
      fun_prop
    convert (hcP.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 1
    simp
  have hzero : Tendsto (fun τ : ℝ ↦ 24 * c ^ 2 * τ ^ 2 - Vbar * c ^ 4 - h₁ * τ ^ 8)
      (𝓝[>] 0) (𝓝 0) := by
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have h2 : τ ^ (-2 : ℝ) = (τ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ.le, Real.rpow_natCast]
    have h3 : τ ^ ((-2 : ℝ) - 1) = (τ ^ 3)⁻¹ := by
      rw [show (-2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ.le, Real.rpow_natCast]
    simp only [separatedOdeBExpr_apply, h2, h3]
    rw [← mul_assoc, ← Real.rpow_add hτ, show q + 8 + -q = ((8 : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
    field_simp [hτ.ne']; ring
  exact mul_ne_zero hV (pow_ne_zero 4 hc) (neg_eq_zero.mp (tendsto_nhds_unique hlim hzero))

/-- ARS resonance for the `u`-component of `separatedOdeC` at `p = -1, q = -4`: iff `s = -1`. -/
theorem isARSResonance_separatedOdeC_u (h₁ : ℝ) {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (s : ℝ) :
    IsARSResonance (separatedOdeBExpr (6 / u₀ ^ 2) h₁) u₀ (-1) (-4) s ↔ s = -1 :=
  isARSResonance_separatedOdeB h₁ hu₀ s

/-- ARS resonance for the `v`-component of `separatedOdeC` at `p = -1, q = -4`: iff `s = -1`. -/
theorem isARSResonance_separatedOdeC_v (h₁ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (s : ℝ) :
    IsARSResonance (separatedOdeBExpr (6 / v₀ ^ 2) (-h₁)) v₀ (-1) (-4) s ↔ s = -1 :=
  isARSResonance_separatedOdeB (-h₁) hv₀ s

/-- Step 3 ARS consistency (`O(τ^4)`) for both components of `separatedOdeC` via `aB_laurent2`. -/
theorem isARSConsistentUpTo_separatedOdeC (h₁ : ℝ) {u₀ v₀ : ℝ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    IsARSConsistentUpTo (separatedOdeBExpr (6 / u₀ ^ 2) h₁)
        (aB_laurent2 u₀ h₁) (aB_laurent2_deriv u₀ h₁) 4 ∧
      IsARSConsistentUpTo (separatedOdeBExpr (6 / v₀ ^ 2) (-h₁))
        (aB_laurent2 v₀ (-h₁)) (aB_laurent2_deriv v₀ (-h₁)) 4 :=
  ⟨isARSConsistentUpTo_aB_laurent2 h₁ hu₀, isARSConsistentUpTo_aB_laurent2 (-h₁) hv₀⟩

/-- Convergent Laurent solution and de Sitter leading-order era (`a(t) ≃ (u₀ + v₀)(t - t₀)⁻¹`)
for `V_C` in `uvDomainC`: for any `0 < v₀ < u₀`, `h₁`, `t₀`, setting `V₀ = 3/u₀² - 3/v₀²` and
`V₁ = 3/(4u₀²) + 3/(4v₀²)` (so `V₀ + 4 V₁ = 6/u₀²` and `4 V₁ - V₀ = 6/v₀²`), Cauchy majorants yield
analytic `wu = 1/u`, `wv = 1/v` such that `(u, v)` stays in `uvDomainC` (mapping into
`hybridDomain`), solves `separatedOdeC`, `constraintC`, and `eulerLagrangeC` on `(t₀, t₀ + δ)`, and
induces a de Sitter `τ⁻²` conformal FLRW metric scaling as `t → t₀⁺`. -/
theorem exists_analytic_inv_sol_separatedOdeC (h₁ t₀ : ℝ) {u₀ v₀ : ℝ}
    (hv₀ : 0 < v₀) (hvu : v₀ < u₀) :
    let V₀ : ℝ := 3 / u₀ ^ 2 - 3 / v₀ ^ 2
    let V₁ : ℝ := 3 / (4 * u₀ ^ 2) + 3 / (4 * v₀ ^ 2)
    ∃ δ > 0, ∃ wu wv : ℝ → ℝ, wu 0 = 0 ∧ deriv wu 0 = u₀⁻¹ ∧ AnalyticOnNhd ℝ wu (Ioo (-δ) δ) ∧
      wv 0 = 0 ∧ deriv wv 0 = v₀⁻¹ ∧ AnalyticOnNhd ℝ wv (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo t₀ (t₀ + δ),
        let u : ℝ → ℝ := fun s ↦ (wu (s - t₀))⁻¹
        let v : ℝ → ℝ := fun s ↦ (wv (s - t₀))⁻¹
        0 < v t ∧ v t < u t ∧ uvToHybridC (u t) (v t) ∈ hybridDomain ∧
          separatedOdeC V₀ V₁ h₁ (u t) (deriv u t) (v t) (deriv v t) ∧
          constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t) ∧
          eulerLagrangeC V₀ V₁ (u t) (deriv (deriv u) t) (v t) (deriv (deriv v) t)) ∧
      Tendsto (fun t ↦ (t - t₀) * uvToHybridC (wu (t - t₀))⁻¹ (wv (t - t₀))⁻¹ 0)
        (𝓝[>] t₀) (𝓝 (u₀ + v₀)) ∧
      (∀ x₁ x₂ x₃ : ℝ,
        let a : ℝ → ℝ := fun s ↦ uvToHybridC (wu (s - t₀))⁻¹ (wv (s - t₀))⁻¹ 0
        Tendsto (fun t ↦ (t - t₀) ^ 2 • flrwMetric a a ![t, x₁, x₂, x₃])
          (𝓝[>] t₀) (𝓝 ((u₀ + v₀) ^ 2 • Matrix.diagonal ![-1, 1, 1, 1]))) := by
  intro V₀ V₁
  have hu₀ : 0 < u₀ := hv₀.trans hvu
  have hV0b : V₀ + 4 * V₁ = 6 / u₀ ^ 2 := by dsimp only [V₀, V₁]; ring
  have hV1b : 4 * V₁ - V₀ = 6 / v₀ ^ 2 := by dsimp only [V₀, V₁]; ring
  obtain ⟨δu, hδu, wu, hwu0, hdwu0, hwu_an, hwu_sol, htu⟩ :=
    exists_analytic_inv_sol_separatedOdeB h₁ t₀ hu₀.ne'
  obtain ⟨δv, hδv, wv, hwv0, hdwv0, hwv_an, hwv_sol, htv⟩ :=
    exists_analytic_inv_sol_separatedOdeB (-h₁) t₀ hv₀.ne'
  let u : ℝ → ℝ := fun s ↦ (wu (s - t₀))⁻¹
  let v : ℝ → ℝ := fun s ↦ (wv (s - t₀))⁻¹
  have htu_r : Tendsto (fun t ↦ (t - t₀) * u t) (𝓝[>] t₀) (𝓝 u₀) :=
    htu.mono_left (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  have htv_r : Tendsto (fun t ↦ (t - t₀) * v t) (𝓝[>] t₀) (𝓝 v₀) :=
    htv.mono_left (nhdsWithin_mono t₀ fun _ ht ↦ ne_of_gt ht)
  have h_pos_v : ∀ᶠ t in 𝓝[>] t₀, 0 < (t - t₀) * v t := htv_r (Ioi_mem_nhds hv₀)
  have h_lt_uv : ∀ᶠ t in 𝓝[>] t₀, (t - t₀) * v t < (t - t₀) * u t := by
    have hsub := (htu_r.sub htv_r) (Ioi_mem_nhds (sub_pos.mpr hvu))
    filter_upwards [hsub] with t ht
    change 0 < (t - t₀) * u t - (t - t₀) * v t at ht
    linarith
  have hsub_gt : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ t - t₀) := continuous_id.sub continuous_const
      simpa using (hc.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t); exact sub_pos.mpr ht
  have h_bu : ∀ᶠ t in 𝓝[>] t₀, (6 / u₀ ^ 2) * (u t) ^ 4 + h₁ > 0 := by
    have htu_abs : Tendsto (fun t ↦ ((t - t₀) * u t) * (t - t₀)⁻¹) (𝓝[>] t₀) atTop :=
      htu_r.pos_mul_atTop hu₀ (tendsto_inv_nhdsGT_zero.comp hsub_gt)
    have hu_top : Tendsto u (𝓝[>] t₀) atTop := htu_abs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      have hsub : t - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
      field_simp [hsub])
    have hu4_top : Tendsto (fun t ↦ (6 / u₀ ^ 2) * u t ^ 4 + h₁) (𝓝[>] t₀) atTop :=
      ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hu_top).const_mul_atTop
        (div_pos (by norm_num) (sq_pos_of_pos hu₀)) |>.atTop_add tendsto_const_nhds
    exact hu4_top (Ioi_mem_atTop 0)
  have h_bv : ∀ᶠ t in 𝓝[>] t₀, (6 / v₀ ^ 2) * (v t) ^ 4 - h₁ > 0 := by
    have htv_abs : Tendsto (fun t ↦ ((t - t₀) * v t) * (t - t₀)⁻¹) (𝓝[>] t₀) atTop :=
      htv_r.pos_mul_atTop hv₀ (tendsto_inv_nhdsGT_zero.comp hsub_gt)
    have hv_top : Tendsto v (𝓝[>] t₀) atTop := htv_abs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      have hsub : t - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
      field_simp [hsub])
    have hv4_top : Tendsto (fun t ↦ (6 / v₀ ^ 2) * v t ^ 4 - h₁) (𝓝[>] t₀) atTop := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hv_top).const_mul_atTop
          (div_pos (by norm_num) (sq_pos_of_pos hv₀)) |>.atTop_add tendsto_const_nhds
    exact hv4_top (Ioi_mem_atTop 0)
  obtain ⟨δ₁, hδ₁, hcond⟩ := Metric.mem_nhdsWithin_iff.1
    (h_pos_v.and (h_lt_uv.and (h_bu.and h_bv)))
  let δ : ℝ := min δ₁ (min δu δv)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδu hδv)
  have hIoo_sub_u : Ioo (-δ) δ ⊆ Ioo (-δu) δu := fun τ hτ ↦
    ⟨by linarith [hτ.1, min_le_right δ₁ (min δu δv), min_le_left δu δv],
      by linarith [hτ.2, min_le_right δ₁ (min δu δv), min_le_left δu δv]⟩
  have hIoo_sub_v : Ioo (-δ) δ ⊆ Ioo (-δv) δv := fun τ hτ ↦
    ⟨by linarith [hτ.1, min_le_right δ₁ (min δu δv), min_le_right δu δv],
      by linarith [hτ.2, min_le_right δ₁ (min δu δv), min_le_right δu δv]⟩
  have hdiff_all : ∀ s ∈ Ioo t₀ (t₀ + δ),
      DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ v s ∧
      separatedOdeC V₀ V₁ h₁ (u s) (deriv u s) (v s) (deriv v s) ∧
      0 < (6 / u₀ ^ 2) * u s ^ 4 + h₁ ∧ 0 < (6 / v₀ ^ 2) * v s ^ 4 - h₁ ∧
      0 < v s ∧ v s < u s := by
    intro s hs
    have hdist : dist s t₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2, min_le_left δ₁ (min δu δv)]
    obtain ⟨hpv, hlt, hbu, hbv⟩ := hcond ⟨Metric.mem_ball.mpr hdist, hs.1⟩
    have hδu_le : δ ≤ δu := (min_le_right δ₁ (min δu δv)).trans (min_le_left δu δv)
    have hδv_le : δ ≤ δv := (min_le_right δ₁ (min δu δv)).trans (min_le_right δu δv)
    have hsu : s ∈ Ioo (t₀ - δu) (t₀ + δu) \ {t₀} :=
      ⟨⟨by linarith [hs.1, hδu], by linarith [hs.2, hδu_le]⟩, hs.1.ne'⟩
    have hsv : s ∈ Ioo (t₀ - δv) (t₀ + δv) \ {t₀} :=
      ⟨⟨by linarith [hs.1, hδv], by linarith [hs.2, hδv_le]⟩, hs.1.ne'⟩
    obtain ⟨hdu, hode_u⟩ := hwu_sol s hsu
    obtain ⟨hdv, hode_v⟩ := hwv_sol s hsv
    have hτ_pos : 0 < s - t₀ := sub_pos.mpr hs.1
    have hv_pos : 0 < v s := (mul_pos_iff_of_pos_left hτ_pos).1 hpv
    have hlt_uv : v s < u s := (mul_lt_mul_iff_right₀ hτ_pos).1 hlt
    have hsep : separatedOdeC V₀ V₁ h₁ (u s) (deriv u s) (v s) (deriv v s) := by
      rw [separatedOdeC_iff_separatedOdeBExpr, hV0b, hV1b]
      exact ⟨hode_u, hode_v⟩
    exact ⟨hdu, hdv, hsep, hbu, hbv, hv_pos, hlt_uv⟩
  have hsol_el : ∀ t ∈ Ioo t₀ (t₀ + δ),
      0 < v t ∧ v t < u t ∧ uvToHybridC (u t) (v t) ∈ hybridDomain ∧
        separatedOdeC V₀ V₁ h₁ (u t) (deriv u t) (v t) (deriv v t) ∧
        constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t) ∧
        eulerLagrangeC V₀ V₁ (u t) (deriv (deriv u) t) (v t) (deriv (deriv v) t) := by
    intro t ht
    obtain ⟨hdu, hdv, hsep, hbu, hbv, hv_pos, hlt_uv⟩ := hdiff_all t ht
    have hcon : constraintC V₀ V₁ (u t) (deriv u t) (v t) (deriv v t) := by
      rw [constraintC_def]; obtain ⟨h1, h2⟩ := (separatedOdeC_def _ _ _ _ _ _ _).1 hsep; linarith
    have hdu_ne : deriv u t ≠ 0 := fun h0 ↦ by
      obtain ⟨h1, _⟩ := (separatedOdeC_def _ _ _ _ _ _ _).1 hsep
      rw [hV0b, h0, zero_pow two_ne_zero, mul_zero, zero_sub] at h1; linarith
    have hdv_ne : deriv v t ≠ 0 := fun h0 ↦ by
      obtain ⟨_, h2⟩ := (separatedOdeC_def _ _ _ _ _ _ _).1 hsep
      rw [hV1b, h0, zero_pow two_ne_zero, mul_zero, zero_sub] at h2; linarith
    have hdu'_eq : ∀ s ∈ Ioo t₀ (t₀ + δ),
        6 * deriv u s ^ 2 - (6 / u₀ ^ 2) * u s ^ 4 = h₁ := fun s hs ↦ by
      have h := (hdiff_all s hs).2.2.1; rw [separatedOdeC_def, hV0b] at h; exact h.1
    have hdv'_eq : ∀ s ∈ Ioo t₀ (t₀ + δ),
        6 * deriv v s ^ 2 - (6 / v₀ ^ 2) * v s ^ 4 = -h₁ := fun s hs ↦ by
      have h := (hdiff_all s hs).2.2.1; rw [separatedOdeC_def, hV1b] at h; exact h.2
    have hdu_diff : DifferentiableAt ℝ (deriv u) t := by
      have hsq_u : (fun s ↦ (6 * deriv u s) ^ 2) =ᶠ[𝓝 t]
          fun s ↦ 6 * ((6 / u₀ ^ 2) * u s ^ 4 + h₁) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        linarith [hdu'_eq s hs]
      have hcont_du : ContinuousAt (deriv u) t := by
        have hwu_s : (fun s ↦ -(deriv wu (s - t₀)) / (wu (s - t₀)) ^ 2) =ᶠ[𝓝 t] deriv u := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hτ : s - t₀ ∈ Ioo (-δu) δu :=
            hIoo_sub_u ⟨by linarith [hs.1, hδ], by linarith [hs.2]⟩
          have hne_w : wu (s - t₀) ≠ 0 := by
            intro h0; have := (hdiff_all s hs).2.2.2.2.2.2; dsimp only [u] at this
            rw [h0, inv_zero] at this; linarith [(hdiff_all s hs).2.2.2.2.2.1]
          have hda := (hwu_an (s - t₀) hτ).differentiableAt
          exact (((hda.hasDerivAt.comp s ((hasDerivAt_id s).sub_const t₀)).congr_deriv
            (mul_one _)).inv hne_w).deriv.symm
        rw [continuousAt_congr hwu_s.symm]
        have hτ : t - t₀ ∈ Ioo (-δu) δu :=
          hIoo_sub_u ⟨by linarith [ht.1, hδ], by linarith [ht.2]⟩
        have hsub_c : ContinuousAt (fun s : ℝ ↦ s - t₀) t := continuousAt_id.sub continuousAt_const
        have hwu_c : ContinuousAt (fun s ↦ wu (s - t₀)) t :=
          (hwu_an (t - t₀) hτ).continuousAt.comp_of_eq hsub_c rfl
        have hdwu_c : ContinuousAt (fun s ↦ deriv wu (s - t₀)) t :=
          (((hwu_an (t - t₀) hτ).contDiffAt (n := 1)).derivWithin (m := 0) (by simp)
            ).continuousAt.comp_of_eq hsub_c rfl
        have hw_ne : wu (t - t₀) ≠ 0 := by
          intro h0; dsimp only [u] at hlt_uv; rw [h0, inv_zero] at hlt_uv; linarith
        exact (hdwu_c.neg).div (hwu_c.pow 2) (pow_ne_zero 2 hw_ne)
      have hdiff_rhs : DifferentiableAt ℝ
          (fun s ↦ Real.sqrt (6 * ((6 / u₀ ^ 2) * u s ^ 4 + h₁))) t :=
        ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt t
          (((hdu.hasFDerivAt.pow 4).const_mul (6 / u₀ ^ 2)).add_const h₁ |>.const_mul 6)
          ).differentiableAt
      have hev_sign : (fun s ↦ 6 * deriv u s) =ᶠ[𝓝 t]
          fun s ↦ (if 0 < deriv u t then 1 else -1) *
            Real.sqrt (6 * ((6 / u₀ ^ 2) * u s ^ 4 + h₁)) := by
        have hnh : ∀ᶠ s in 𝓝 t, (0 < deriv u t ∧ 0 < deriv u s) ∨
            (deriv u t < 0 ∧ deriv u s < 0) := by
          rcases lt_or_gt_of_ne hdu_ne with hlt0 | hgt0
          · exact ((hcont_du.eventually (Iio_mem_nhds hlt0)).mono fun s hs ↦ Or.inr ⟨hlt0, hs⟩)
          · exact ((hcont_du.eventually (Ioi_mem_nhds hgt0)).mono fun s hs ↦ Or.inl ⟨hgt0, hs⟩)
        filter_upwards [hnh, hsq_u] with s hs hsq
        have hrt : Real.sqrt (6 * ((6 / u₀ ^ 2) * u s ^ 4 + h₁)) = |6 * deriv u s| := by
          rw [← hsq, Real.sqrt_sq_eq_abs]
        rcases hs with ⟨htp, hsp⟩ | ⟨htn, hsn⟩
        · have h6p : 0 < 6 * deriv u s := mul_pos (by norm_num) hsp
          rw [hrt, abs_of_pos h6p]; simp only [htp, ↓reduceIte, one_mul]
        · have h6n : 6 * deriv u s < 0 := mul_neg_of_pos_of_neg (by norm_num) hsn
          rw [hrt, abs_of_neg h6n]; simp only [not_lt.2 htn.le, ↓reduceIte]; ring
      have h6 := (hdiff_rhs.const_mul (if 0 < deriv u t then (1 : ℝ) else -1)
        ).congr_of_eventuallyEq hev_sign
      exact (h6.const_mul (1 / 6 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    have hdv_diff : DifferentiableAt ℝ (deriv v) t := by
      have hsq_v : (fun s ↦ (6 * deriv v s) ^ 2) =ᶠ[𝓝 t]
          fun s ↦ 6 * ((6 / v₀ ^ 2) * v s ^ 4 - h₁) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        linarith [hdv'_eq s hs]
      have hcont_dv : ContinuousAt (deriv v) t := by
        have hwv_s : (fun s ↦ -(deriv wv (s - t₀)) / (wv (s - t₀)) ^ 2) =ᶠ[𝓝 t] deriv v := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hτ : s - t₀ ∈ Ioo (-δv) δv :=
            hIoo_sub_v ⟨by linarith [hs.1, hδ], by linarith [hs.2]⟩
          have hne_w : wv (s - t₀) ≠ 0 := by
            intro h0; have := (hdiff_all s hs).2.2.2.2.2.1; dsimp only [v] at this
            rw [h0, inv_zero] at this; linarith
          have hda := (hwv_an (s - t₀) hτ).differentiableAt
          exact (((hda.hasDerivAt.comp s ((hasDerivAt_id s).sub_const t₀)).congr_deriv
            (mul_one _)).inv hne_w).deriv.symm
        rw [continuousAt_congr hwv_s.symm]
        have hτ : t - t₀ ∈ Ioo (-δv) δv :=
          hIoo_sub_v ⟨by linarith [ht.1, hδ], by linarith [ht.2]⟩
        have hsub_c : ContinuousAt (fun s : ℝ ↦ s - t₀) t := continuousAt_id.sub continuousAt_const
        have hwv_c : ContinuousAt (fun s ↦ wv (s - t₀)) t :=
          (hwv_an (t - t₀) hτ).continuousAt.comp_of_eq hsub_c rfl
        have hdwv_c : ContinuousAt (fun s ↦ deriv wv (s - t₀)) t :=
          (((hwv_an (t - t₀) hτ).contDiffAt (n := 1)).derivWithin (m := 0) (by simp)
            ).continuousAt.comp_of_eq hsub_c rfl
        have hw_ne : wv (t - t₀) ≠ 0 := by
          intro h0; dsimp only [v] at hv_pos; rw [h0, inv_zero] at hv_pos; linarith
        exact (hdwv_c.neg).div (hwv_c.pow 2) (pow_ne_zero 2 hw_ne)
      have hdiff_rhs : DifferentiableAt ℝ
          (fun s ↦ Real.sqrt (6 * ((6 / v₀ ^ 2) * v s ^ 4 - h₁))) t :=
        ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt t
          (((hdv.hasFDerivAt.pow 4).const_mul (6 / v₀ ^ 2)).sub_const h₁ |>.const_mul 6)
          ).differentiableAt
      have hev_sign : (fun s ↦ 6 * deriv v s) =ᶠ[𝓝 t]
          fun s ↦ (if 0 < deriv v t then 1 else -1) *
            Real.sqrt (6 * ((6 / v₀ ^ 2) * v s ^ 4 - h₁)) := by
        have hnh : ∀ᶠ s in 𝓝 t, (0 < deriv v t ∧ 0 < deriv v s) ∨
            (deriv v t < 0 ∧ deriv v s < 0) := by
          rcases lt_or_gt_of_ne hdv_ne with hlt0 | hgt0
          · exact ((hcont_dv.eventually (Iio_mem_nhds hlt0)).mono fun s hs ↦ Or.inr ⟨hlt0, hs⟩)
          · exact ((hcont_dv.eventually (Ioi_mem_nhds hgt0)).mono fun s hs ↦ Or.inl ⟨hgt0, hs⟩)
        filter_upwards [hnh, hsq_v] with s hs hsq
        have hrt : Real.sqrt (6 * ((6 / v₀ ^ 2) * v s ^ 4 - h₁)) = |6 * deriv v s| := by
          rw [← hsq, Real.sqrt_sq_eq_abs]
        rcases hs with ⟨htp, hsp⟩ | ⟨htn, hsn⟩
        · have h6p : 0 < 6 * deriv v s := mul_pos (by norm_num) hsp
          rw [hrt, abs_of_pos h6p]; simp only [htp, ↓reduceIte, one_mul]
        · have h6n : 6 * deriv v s < 0 := mul_neg_of_pos_of_neg (by norm_num) hsn
          rw [hrt, abs_of_neg h6n]; simp only [not_lt.2 htn.le, ↓reduceIte]; ring
      have h6 := (hdiff_rhs.const_mul (if 0 < deriv v t then (1 : ℝ) else -1)
        ).congr_of_eventuallyEq hev_sign
      exact (h6.const_mul (1 / 6 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    have hel := (eulerLagrangeC_and_constraintC_of_separatedOdeC V₀ V₁ h₁ isOpen_Ioo ht
      (fun r hr ↦ (hdiff_all r hr).2.2.1) hdu.hasDerivAt hdu_diff.hasDerivAt
      hdv.hasDerivAt hdv_diff.hasDerivAt hdu_ne hdv_ne).1
    exact ⟨hv_pos, hlt_uv, uvToHybridC_mem_hybridDomain (sub_pos.mpr hlt_uv) (add_pos
      (hv_pos.trans hlt_uv) hv_pos), hsep, hcon, hel⟩
  have hta : Tendsto (fun t ↦ (t - t₀) * uvToHybridC (u t) (v t) 0) (𝓝[>] t₀) (𝓝 (u₀ + v₀)) := by
    refine (htu_r.add htv_r).congr' ?_
    filter_upwards with t; simp only [uvToHybridC_zero]; ring
  refine ⟨δ, hδ, wu, wv, hwu0, hdwu0, hwu_an.mono hIoo_sub_u, hwv0, hdwv0, hwv_an.mono hIoo_sub_v,
    hsol_el, hta, fun x₁ x₂ x₃ ↦ ?_⟩
  let a : ℝ → ℝ := fun s ↦ uvToHybridC (wu (s - t₀))⁻¹ (wv (s - t₀))⁻¹ 0
  have hsq : Tendsto (fun t ↦ (t - t₀) ^ 2 * a t ^ 2) (𝓝[>] t₀) (𝓝 ((u₀ + v₀) ^ 2)) := by
    simpa only [mul_pow] using (hta.pow 2)
  dsimp only
  refine (hsq.smul_const (Matrix.diagonal ![-1, 1, 1, 1])).congr fun t ↦ ?_
  rw [flrwMetric_def]; ext μ ν
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  fin_cases μ <;> fin_cases ν <;> dsimp [a] <;> norm_num

end Papers.arxiv_2011_05615
