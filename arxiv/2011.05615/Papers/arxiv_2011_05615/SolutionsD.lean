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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_05615.HybridGravity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact and Analytic Cosmological Solutions for Potential `V_D`

This module formalizes Section 4.4 of *New cosmological solutions in hybrid metric-Palatini gravity
from dynamical symmetries* (`arXiv:2011.05615v1`), under standard Lean axioms.

## Main contents

1. **Parabolic coordinate reduction**: `uvToHybridD` on `uvDomainD`, smoothness, Jacobian
   `uvJacobianD`, and pullback of `hybridGaugeLagrangian` to `lagrangianD`.
2. **Hamilton–Jacobi separation**: canonical momenta `pU_D`, `pV_D`, repaired Hamiltonian
   `hamiltonianD` (`24` vs `6`), Legendre identity, separated Hamilton–Jacobi actions `actionU_D`
   and `actionV_D`, `separatedOdeD` implying `hamiltonianD = 0` and Euler–Lagrange equations of
   `lagrangianD`, and parametric `u' / v'`.
3. **Closed-form de Sitter solution**: `h₁ = 0` invariant locus `ratioD`, reduction to
   `u' = -c₀ * u ^ 3`, closed-form `uSolD`, `vSolD`, constant scalar field `φ`, and exact
   `(t - t₀)⁻¹` de Sitter scale factor `uvToHybridD_uSolD_vSolD_deSitter`.
-/

public section

namespace Papers.arxiv_2011_05615

open Filter Topology TauCeti
open scoped ContDiff

private theorem deriv_sq_add (a b x : ℝ) : deriv (fun w ↦ a * w ^ 2 + b) x = 2 * a * x :=
  ((((hasDerivAt_id x).fun_pow 2).const_mul a).add_const b).congr_deriv (by simp; ring) |>.deriv

/-! ### 2. Section 4.4: Potential `V_D(φ)` -/

/-- The parabolic coordinate domain `{(u, v) | 0 < v ∧ v < u}` for potential `V_D`. -/
def uvDomainD : Set (Fin 2 → ℝ) := {p | 0 < p 1 ∧ p 1 < p 0}

@[simp]
theorem mem_uvDomainD_iff (p : Fin 2 → ℝ) :
    p ∈ uvDomainD ↔ 0 < p 1 ∧ p 1 < p 0 := by rfl

/-- `uvDomainD` is open in `Fin 2 → ℝ`. -/
theorem isOpen_uvDomainD : IsOpen uvDomainD :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt (continuous_apply 1) (continuous_apply 0))

/-- Parabolic coordinate transformation `(u, v) ↦ (u * v, ((u^2 - v^2) / (2 * u * v))^2)`
(`Eq. (49)`). -/
noncomputable def uvToHybridD (u v : ℝ) : Fin 2 → ℝ :=
  ![u * v, ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2]

/-- Definitional formula for `uvToHybridD`. -/
theorem uvToHybridD_def :
    uvToHybridD = fun u v ↦ ![u * v, ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2] := by rfl

@[simp]
theorem uvToHybridD_zero (u v : ℝ) : uvToHybridD u v 0 = u * v := by simp [uvToHybridD]

@[simp]
theorem uvToHybridD_one (u v : ℝ) :
    uvToHybridD u v 1 = ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2 := by simp [uvToHybridD]

/-- `uvToHybridD` maps `uvDomainD` into `hybridDomain`. -/
theorem uvToHybridD_mem_hybridDomain {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    uvToHybridD u v ∈ hybridDomain := by
  have hu : 0 < u := hv.trans hvu
  have hdiff : 0 < u ^ 2 - v ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hvu)
  rw [mem_hybridDomain_iff, uvToHybridD_zero, uvToHybridD_one]
  exact ⟨mul_pos hu hv, sq_pos_of_pos (div_pos hdiff (by positivity))⟩

/-- On `uvDomainD`, flat Cartesian coordinates `(a, a √φ)` simplify to `(u * v, (u^2 - v^2)/2)`. -/
theorem hybridToCartesian_uvToHybridD {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    hybridToCartesian (uvToHybridD u v) = ![u * v, (u ^ 2 - v ^ 2) / 2] := by
  have hu : 0 < u := hv.trans hvu
  have hdiff : 0 < u ^ 2 - v ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hvu)
  ext i; fin_cases i
  · simp [hybridToCartesian_zero]
  · change hybridToCartesian (uvToHybridD u v) 1 = ![u * v, (u ^ 2 - v ^ 2) / 2] 1
    rw [hybridToCartesian_one, uvToHybridD_zero, uvToHybridD_one,
      Real.sqrt_sq (div_pos hdiff (by positivity)).le]
    simp; field_simp [hu.ne', hv.ne']

/-- Smoothness (`C^∞`) of `p ↦ uvToHybridD (p 0) (p 1)` on `uvDomainD`. -/
theorem contDiffOn_uvToHybridD :
    ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ uvToHybridD (p 0) (p 1)) uvDomainD := by
  have hp0 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ p 0) uvDomainD :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun p : Fin 2 → ℝ ↦ p 1) uvDomainD :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffOn
  have h1 := (((hp0.pow 2).sub (hp1.pow 2)).div ((contDiffOn_const.mul hp0).mul hp1) fun p hp ↦
    mul_ne_zero (mul_ne_zero two_ne_zero (hp.1.trans hp.2).ne') hp.1.ne').pow 2
  have hvec := ((hp0.mul hp1).smul (contDiffOn_const (c := (Pi.single 0 1 : Fin 2 → ℝ)))).add
    (h1.smul (contDiffOn_const (c := (Pi.single 1 1 : Fin 2 → ℝ))))
  refine hvec.congr fun p _ ↦ ?_; ext i; fin_cases i <;> simp

/-- Explicit Jacobian linear map of `(u, v) ↦ uvToHybridD u v`. -/
noncomputable def uvJacobianD (u v : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single 0 1) +
    (((u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) / (2 * u ^ 3 * v ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      ((u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 3)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single 1 1)

/-- Definitional formula for `uvJacobianD`. -/
theorem uvJacobianD_def :
    uvJacobianD = fun u v ↦
      (v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 0 1) +
        (((u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) / (2 * u ^ 3 * v ^ 2)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          ((u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 3)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 1 1) := by rfl

@[simp]
theorem uvJacobianD_apply {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (u' v' : ℝ) :
    uvJacobianD u v ![u', v'] =
      ![v * u' + u * v',
        (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) * (v * u' - u * v') / (2 * u ^ 3 * v ^ 3)] := by
  ext i; fin_cases i
  · simp [uvJacobianD]
  · simp [uvJacobianD]; field_simp [hu, hv]

/-- Explicit Fréchet derivative of `p ↦ uvToHybridD (p 0) (p 1)` when `p 0 ≠ 0` and `p 1 ≠ 0`. -/
theorem hasFDerivAt_uvToHybridD {p : Fin 2 → ℝ} (hp0_ne : p 0 ≠ 0) (hp1_ne : p 1 ≠ 0) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ uvToHybridD (q 0) (q 1)) (uvJacobianD (p 0) (p 1)) p := by
  have hp0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hden_ne : 2 * p 0 * p 1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp0_ne) hp1_ne
  have hq : HasFDerivAt (fun q : Fin 2 → ℝ ↦ (q 0 ^ 2 - q 1 ^ 2) / (2 * q 0 * q 1)) _ p :=
    (((hp0.pow 2).sub (hp1.pow 2)).mul
      ((hasDerivAt_inv hden_ne).comp_hasFDerivAt p ((hp0.const_mul 2).mul hp1))
      ).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])
  have h1 : HasFDerivAt
      (fun q : Fin 2 → ℝ ↦ ((q 0 ^ 2 - q 1 ^ 2) / (2 * q 0 * q 1)) ^ 2) _ p :=
    (((hasDerivAt_id ((p 0 ^ 2 - p 1 ^ 2) / (2 * p 0 * p 1))).fun_pow 2).comp_hasFDerivAt p hq
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hvec := ((hp0.mul hp1).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).add
    (h1.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
  refine (hvec.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp
  · ext w i; fin_cases i
    · simp [uvJacobianD]; ring
    · simp [uvJacobianD]; field_simp [hp0_ne, hp1_ne]; ring

/-- Derivative of `t ↦ uvToHybridD (u t) (v t)` along curves `u, v : ℝ → ℝ`. -/
theorem hasDerivAt_uvToHybridD {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ uvToHybridD (u s) (v s))
      ![v t * u' + u t * v',
        (u t ^ 2 - v t ^ 2) * (u t ^ 2 + v t ^ 2) * (v t * u' - u t * v') /
          (2 * u t ^ 3 * v t ^ 3)] t := by
  have h1 : HasDerivAt (fun s ↦ ((u s ^ 2 - v s ^ 2) / (2 * u s * v s)) ^ 2)
      ((u t ^ 2 - v t ^ 2) * (u t ^ 2 + v t ^ 2) * (v t * u' - u t * v') /
        (2 * u t ^ 3 * v t ^ 3)) t := by
    have hden_ne : 2 * u t * v t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hu0) hv0
    refine ((((hu.fun_pow 2).fun_sub (hv.fun_pow 2)).fun_div
      ((hu.const_mul 2).fun_mul hv) hden_ne).fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hu0, hv0]; ring
  have hvec := ((hu.fun_mul hv).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).fun_add
    (h1.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
  refine hvec.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp; ring

/-- The parabolic Lagrangian `L_D(u, u', v, v')` (`Eq. (50)`). -/
noncomputable def lagrangianD (V₀ V₁ u u' v v' : ℝ) : ℝ :=
  6 * (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) +
    ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10) / (u ^ 2 + v ^ 2)

/-- Definitional formula for `lagrangianD`. -/
theorem lagrangianD_def :
    lagrangianD = fun V₀ V₁ u u' v v' ↦
      6 * (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) +
        ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10) / (u ^ 2 + v ^ 2) := by rfl

@[simp]
theorem lagrangianD_apply (V₀ V₁ u u' v v' : ℝ) :
    lagrangianD V₀ V₁ u u' v v' =
      6 * (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) +
        ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10) / (u ^ 2 + v ^ 2) := by rfl

private theorem sqrt_phi_div_one_add_phi_uvToHybridD {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    Real.sqrt (((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2 / (1 + ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2)) =
      (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) := by
  have hu : 0 < u := hv.trans hvu
  have hdiff : 0 < u ^ 2 - v ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hvu)
  have hsum : 0 < u ^ 2 + v ^ 2 := add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)
  have h1p : 1 + ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2 = ((u ^ 2 + v ^ 2) / (2 * u * v)) ^ 2 := by
    field_simp [hu.ne', hv.ne']; ring
  rw [h1p, show ((u ^ 2 - v ^ 2) / (2 * u * v)) ^ 2 / ((u ^ 2 + v ^ 2) / (2 * u * v)) ^ 2 =
    ((u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2)) ^ 2 by field_simp [hu.ne', hv.ne']]
  exact Real.sqrt_sq (div_pos hdiff hsum).le

private theorem lagrangianD_pullback_aux (V₀ V₁ u u' v v' : ℝ) (hv : 0 < v) (hvu : v < u) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
          V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ)))
        (uvToHybridD u v,
          ![v * u' + u * v',
            (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) * (v * u' - u * v') / (2 * u ^ 3 * v ^ 3)]) =
      lagrangianD V₀ V₁ u u' v v' := by
  have hu : 0 < u := hv.trans hvu
  have hdiff : 0 < u ^ 2 - v ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hvu)
  have hsum : 0 < u ^ 2 + v ^ 2 := add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)
  rw [hybridGaugeLagrangian_eq_hybridLagrangian _ (uvToHybridD_mem_hybridDomain hv hvu),
    hybridLagrangian_def]
  simp only [uvToHybridD_zero, uvToHybridD_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sqrt_phi_div_one_add_phi_uvToHybridD hv hvu, lagrangianD_apply]
  field_simp [hu.ne', hv.ne', hdiff.ne', hsum.ne']; ring

/-- On `uvDomainD`, pulling back `hybridGaugeLagrangian` for `V_D` along `uvToHybridD` equals
`lagrangianD`. -/
theorem hybridGaugeLagrangian_uvToHybridD (V₀ V₁ u u' v v' : ℝ) (hv : 0 < v) (hvu : v < u) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
          V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ)))
        (uvToHybridD u v,
          fderiv ℝ (fun p : Fin 2 → ℝ ↦ uvToHybridD (p 0) (p 1)) ![u, v] ![u', v']) =
      lagrangianD V₀ V₁ u u' v v' := by
  have hu : 0 < u := hv.trans hvu
  rw [(hasFDerivAt_uvToHybridD (p := ![u, v]) (by simpa using hu.ne')
    (by simpa using hv.ne')).fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uvJacobianD_apply hu.ne' hv.ne']
  exact lagrangianD_pullback_aux V₀ V₁ u u' v v' hv hvu

/-- Curve pullback version of `hybridGaugeLagrangian_uvToHybridD`. -/
theorem hybridGaugeLagrangian_uvToHybridD_deriv (V₀ V₁ : ℝ) {u v : ℝ → ℝ} {u' v' t : ℝ}
    {q' : Fin 2 → ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t)
    (hv_pos : 0 < v t) (hvu : v t < u t)
    (hq' : HasDerivAt (fun s ↦ uvToHybridD (u s) (v s)) q' t) :
    hybridGaugeLagrangian
        (fun φ ↦ V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
          V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ)))
        (uvToHybridD (u t) (v t), q') =
      lagrangianD V₀ V₁ (u t) u' (v t) v' := by
  rw [hq'.unique (hasDerivAt_uvToHybridD hu hv (hv_pos.trans hvu).ne' hv_pos.ne')]
  exact lagrangianD_pullback_aux V₀ V₁ (u t) u' (v t) v' hv_pos hvu

/-- Canonical momentum `p_u = ∂L_D/∂u' = 12 (u^2 + v^2) u'`. -/
def pU_D (u v u' : ℝ) : ℝ := 12 * (u ^ 2 + v ^ 2) * u'

/-- Definitional formula for `pU_D`. -/
theorem pU_D_def : pU_D = fun u v u' ↦ 12 * (u ^ 2 + v ^ 2) * u' := by rfl

@[simp]
theorem pU_D_apply (u v u' : ℝ) : pU_D u v u' = 12 * (u ^ 2 + v ^ 2) * u' := by rfl

/-- Canonical momentum `p_v = ∂L_D/∂v' = 12 (u^2 + v^2) v'`. -/
def pV_D (u v v' : ℝ) : ℝ := 12 * (u ^ 2 + v ^ 2) * v'

/-- Definitional formula for `pV_D`. -/
theorem pV_D_def : pV_D = fun u v v' ↦ 12 * (u ^ 2 + v ^ 2) * v' := by rfl

@[simp]
theorem pV_D_apply (u v v' : ℝ) : pV_D u v v' = 12 * (u ^ 2 + v ^ 2) * v' := by rfl

/-- Verification `∂L_D/∂u' = pU_D`. -/
theorem deriv_lagrangianD_u' (V₀ V₁ u u' v v' : ℝ) :
    deriv (fun w ↦ lagrangianD V₀ V₁ u w v v') u' = pU_D u v u' := by
  rw [show (fun w ↦ lagrangianD V₀ V₁ u w v v') =
      fun w ↦ 6 * (u ^ 2 + v ^ 2) * w ^ 2 + (6 * (u ^ 2 + v ^ 2) * v' ^ 2 +
        ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10) / (u ^ 2 + v ^ 2))
    from funext fun w ↦ by simp only [lagrangianD_apply]; ring, deriv_sq_add, pU_D_apply]; ring

/-- Verification `∂L_D/∂v' = pV_D`. -/
theorem deriv_lagrangianD_v' (V₀ V₁ u u' v v' : ℝ) :
    deriv (fun w ↦ lagrangianD V₀ V₁ u u' v w) v' = pV_D u v v' := by
  rw [show (fun w ↦ lagrangianD V₀ V₁ u u' v w) =
      fun w ↦ 6 * (u ^ 2 + v ^ 2) * w ^ 2 + (6 * (u ^ 2 + v ^ 2) * u' ^ 2 +
        ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10) / (u ^ 2 + v ^ 2))
    from funext fun w ↦ by simp only [lagrangianD_apply]; ring, deriv_sq_add, pV_D_apply]; ring

/-- Explicit coordinate derivative `∂L_D/∂u`. -/
theorem deriv_lagrangianD_u (V₀ V₁ u u' v v' : ℝ) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    deriv (fun w ↦ lagrangianD V₀ V₁ w u' v v') u =
      12 * u * (u' ^ 2 + v' ^ 2) +
        (10 * (V₀ + V₁) * u ^ 9 * (u ^ 2 + v ^ 2) -
          2 * u * ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10)) / (u ^ 2 + v ^ 2) ^ 2 := by
  have hden : HasDerivAt (fun w ↦ w ^ 2 + v ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).fun_pow 2).add_const (v ^ 2)
  have hnum : HasDerivAt (fun w ↦ (V₀ + V₁) * w ^ 10 + (V₀ - V₁) * v ^ 10)
      (10 * (V₀ + V₁) * u ^ 9) u :=
    ((((hasDerivAt_id u).fun_pow 10).const_mul (V₀ + V₁)).add_const _).congr_deriv (by simp; ring)
  exact (((hden.const_mul (6 * (u' ^ 2 + v' ^ 2))).fun_add
    (hnum.fun_div hden huv)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [lagrangianD_apply]; ring)).congr_deriv (by ring) |>.deriv

/-- Explicit coordinate derivative `∂L_D/∂v`. -/
theorem deriv_lagrangianD_v (V₀ V₁ u u' v v' : ℝ) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    deriv (fun w ↦ lagrangianD V₀ V₁ u u' w v') v =
      12 * v * (u' ^ 2 + v' ^ 2) +
        (10 * (V₀ - V₁) * v ^ 9 * (u ^ 2 + v ^ 2) -
          2 * v * ((V₀ + V₁) * u ^ 10 + (V₀ - V₁) * v ^ 10)) / (u ^ 2 + v ^ 2) ^ 2 := by
  have hden : HasDerivAt (fun w ↦ u ^ 2 + w ^ 2) (2 * v) v := by
    simpa using ((hasDerivAt_id v).fun_pow 2).const_add (u ^ 2)
  have hnum : HasDerivAt (fun w ↦ (V₀ + V₁) * u ^ 10 + (V₀ - V₁) * w ^ 10)
      (10 * (V₀ - V₁) * v ^ 9) v :=
    ((((hasDerivAt_id v).fun_pow 10).const_mul (V₀ - V₁)).const_add _).congr_deriv (by simp; ring)
  exact (((hden.const_mul (6 * (u' ^ 2 + v' ^ 2))).fun_add
    (hnum.fun_div hden huv)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [lagrangianD_apply]; ring)).congr_deriv (by ring) |>.deriv

/-- The **repaired** Hamiltonian for `V_D` (`Eqs. (51)`–`(52)`, fixing `6` to `24`,
`(u'^2 + v'^2)` to `(u^2 + v^2)`, and signs). -/
noncomputable def hamiltonianD (V₀ V₁ u v pu pv : ℝ) : ℝ :=
  1 / (24 * (u ^ 2 + v ^ 2)) *
    (pu ^ 2 + pv ^ 2 - 24 * (V₀ + V₁) * u ^ 10 - 24 * (V₀ - V₁) * v ^ 10)

/-- Definitional formula for `hamiltonianD`. -/
theorem hamiltonianD_def :
    hamiltonianD = fun V₀ V₁ u v pu pv ↦
      1 / (24 * (u ^ 2 + v ^ 2)) *
        (pu ^ 2 + pv ^ 2 - 24 * (V₀ + V₁) * u ^ 10 - 24 * (V₀ - V₁) * v ^ 10) := by rfl

@[simp]
theorem hamiltonianD_apply (V₀ V₁ u v pu pv : ℝ) :
    hamiltonianD V₀ V₁ u v pu pv =
      1 / (24 * (u ^ 2 + v ^ 2)) *
        (pu ^ 2 + pv ^ 2 - 24 * (V₀ + V₁) * u ^ 10 - 24 * (V₀ - V₁) * v ^ 10) := by rfl

/-- `hamiltonianD` equals the Legendre energy `p_u u' + p_v v' - L_D` whenever `u^2 + v^2 ≠ 0`. -/
theorem hamiltonianD_eq_legendre (V₀ V₁ u u' v v' : ℝ) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    hamiltonianD V₀ V₁ u v (pU_D u v u') (pV_D u v v') =
      pU_D u v u' * u' + pV_D u v v' * v' - lagrangianD V₀ V₁ u u' v v' := by
  simp only [hamiltonianD_apply, pU_D_apply, pV_D_apply, lagrangianD_apply]
  field_simp [huv]; ring

/-- On `uvDomainD`, `hybridHamiltonian` for `V_D` pulled back along `uvToHybridD` equals
`hamiltonianD`. -/
theorem hybridHamiltonian_uvToHybridD (V₀ V₁ u u' v v' : ℝ) (hv : 0 < v) (hvu : v < u) :
    let potD : ℝ → ℝ := fun φ ↦ V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
      V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ))
    let q := uvToHybridD u v
    let q' := ![v * u' + u * v',
      (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2) * (v * u' - u * v') / (2 * u ^ 3 * v ^ 3)]
    hybridHamiltonian potD (TauCeti.linearLegendreMap (hybridGaugeLagrangian potD) (q, q')) =
      hamiltonianD V₀ V₁ u v (pU_D u v u') (pV_D u v v') := by
  intro potD q q'
  have hu : 0 < u := hv.trans hvu
  have hdiff : 0 < u ^ 2 - v ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hvu)
  have hsum : 0 < u ^ 2 + v ^ 2 := add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)
  have hq : q ∈ hybridDomain := uvToHybridD_mem_hybridDomain hv hvu
  rw [linearLegendreMap_hybridGaugeLagrangian,
    hybridHamiltonian_apply_hybridDomain potD (by rw [mem_hybridPhaseDomain_iff]; exact hq)]
  simp only [hybridMinisuperspaceMetric_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    q, q', potD, uvToHybridD_zero, uvToHybridD_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    hamiltonianD_apply, pU_D_apply, pV_D_apply]
  rw [sqrt_phi_div_one_add_phi_uvToHybridD hv hvu]
  field_simp [hu.ne', hv.ne', hdiff.ne', hsum.ne']; ring

/-- The `u`-component of the separated Hamilton–Jacobi action (`Eq. (53)`, repaired `24`). -/
noncomputable def actionU_D (V₀ V₁ h₁ u₀ u : ℝ) : ℝ :=
  -∫ x in u₀..u, Real.sqrt (h₁ + 24 * (V₀ + V₁) * x ^ 10)

/-- Definitional formula for `actionU_D`. -/
theorem actionU_D_def :
    actionU_D = fun V₀ V₁ h₁ u₀ u ↦ -∫ x in u₀..u, Real.sqrt (h₁ + 24 * (V₀ + V₁) * x ^ 10) := by
  rfl

/-- The `v`-component of the separated Hamilton–Jacobi action (`Eq. (53)`, repaired `24`). -/
noncomputable def actionV_D (V₀ V₁ h₁ v₀ v : ℝ) : ℝ :=
  -∫ y in v₀..v, Real.sqrt (-h₁ + 24 * (V₀ - V₁) * y ^ 10)

/-- Definitional formula for `actionV_D`. -/
theorem actionV_D_def :
    actionV_D = fun V₀ V₁ h₁ v₀ v ↦ -∫ y in v₀..v, Real.sqrt (-h₁ + 24 * (V₀ - V₁) * y ^ 10) := by
  rfl

/-- Derivative of `actionU_D`. -/
theorem hasDerivAt_actionU_D (V₀ V₁ h₁ u₀ u : ℝ) :
    HasDerivAt (actionU_D V₀ V₁ h₁ u₀) (-Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10)) u := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (h₁ + 24 * (V₀ + V₁) * x ^ 10)) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 10))).sqrt
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable u₀ u)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg

/-- Derivative of `actionV_D`. -/
theorem hasDerivAt_actionV_D (V₀ V₁ h₁ v₀ v : ℝ) :
    HasDerivAt (actionV_D V₀ V₁ h₁ v₀) (-Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10)) v := by
  have hcont : Continuous (fun y : ℝ ↦ Real.sqrt (-h₁ + 24 * (V₀ - V₁) * y ^ 10)) :=
    (continuous_const.add (continuous_const.mul (continuous_pow 10))).sqrt
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable v₀ v)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).neg

/-- Any separated Hamilton–Jacobi action `S(u, v) = Su u + Sv v` satisfying the repaired
first-order equations solves `hamiltonianD V₀ V₁ u v (deriv Su u) (deriv Sv v) = 0`. -/
theorem hamiltonianD_eq_zero_of_separatedHJ (V₀ V₁ h₁ u v : ℝ) {Su Sv : ℝ → ℝ}
    (hSu : HasDerivAt Su (-Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10)) u)
    (hSv : HasDerivAt Sv (-Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10)) v)
    (hu_nn : 0 ≤ h₁ + 24 * (V₀ + V₁) * u ^ 10) (hv_nn : 0 ≤ -h₁ + 24 * (V₀ - V₁) * v ^ 10) :
    hamiltonianD V₀ V₁ u v (deriv Su u) (deriv Sv v) = 0 := by
  rw [hSu.deriv, hSv.deriv, hamiltonianD_apply, neg_sq, neg_sq, Real.sq_sqrt hu_nn,
    Real.sq_sqrt hv_nn]
  ring_nf

/-- When `u^2 + v^2 ≠ 0` and `pu, pv ≤ 0`, `hamiltonianD = 0` is equivalent to the existence of
a separation constant `h₁` with `pu = -√(h₁ + 24(V₀ + V₁)u^10)` and
`pv = -√(-h₁ + 24(V₀ - V₁)v^10)`. -/
theorem hamiltonianD_eq_zero_iff_separatedMomenta (V₀ V₁ u v pu pv : ℝ)
    (huv : u ^ 2 + v ^ 2 ≠ 0) (hpu : pu ≤ 0) (hpv : pv ≤ 0) :
    hamiltonianD V₀ V₁ u v pu pv = 0 ↔
      ∃ h₁ : ℝ, 0 ≤ h₁ + 24 * (V₀ + V₁) * u ^ 10 ∧ 0 ≤ -h₁ + 24 * (V₀ - V₁) * v ^ 10 ∧
        pu = -Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10) ∧
        pv = -Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10) := by
  have hden : 24 * (u ^ 2 + v ^ 2) ≠ 0 := mul_ne_zero (by norm_num) huv
  constructor
  · intro hH
    rw [hamiltonianD_apply, one_div_mul_eq_div, div_eq_zero_iff] at hH
    have hnum := hH.resolve_right hden
    refine ⟨pu ^ 2 - 24 * (V₀ + V₁) * u ^ 10, by linarith [sq_nonneg pu], ?_, ?_, ?_⟩
    · rw [show -(pu ^ 2 - 24 * (V₀ + V₁) * u ^ 10) + 24 * (V₀ - V₁) * v ^ 10 = pv ^ 2 by linarith]
      exact sq_nonneg pv
    · rw [show pu ^ 2 - 24 * (V₀ + V₁) * u ^ 10 + 24 * (V₀ + V₁) * u ^ 10 = (-pu) ^ 2 by ring,
        Real.sqrt_sq (neg_nonneg.mpr hpu), neg_neg]
    · rw [show -(pu ^ 2 - 24 * (V₀ + V₁) * u ^ 10) + 24 * (V₀ - V₁) * v ^ 10 = (-pv) ^ 2
        by linarith, Real.sqrt_sq (neg_nonneg.mpr hpv), neg_neg]
  · rintro ⟨h₁, hu_nn, hv_nn, rfl, rfl⟩
    rw [hamiltonianD_apply, neg_sq, neg_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]; ring_nf

/-- The **repaired** separated first-order ODEs (`Eqs. (54)`–`(55)`, with `24` in place of
`6`). -/
def separatedOdeD (V₀ V₁ h₁ u u' v v' : ℝ) : Prop :=
  12 * (u ^ 2 + v ^ 2) * u' = -Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10) ∧
    12 * (u ^ 2 + v ^ 2) * v' = -Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10)

/-- Definitional equivalence for `separatedOdeD`. -/
theorem separatedOdeD_def (V₀ V₁ h₁ u u' v v' : ℝ) :
    separatedOdeD V₀ V₁ h₁ u u' v v' ↔
      12 * (u ^ 2 + v ^ 2) * u' = -Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10) ∧
        12 * (u ^ 2 + v ^ 2) * v' = -Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10) := by rfl

/-- Any point satisfying `separatedOdeD` with nonnegative radicands satisfies `hamiltonianD = 0`. -/
theorem hamiltonianD_eq_zero_of_separatedOdeD (V₀ V₁ h₁ u u' v v' : ℝ)
    (hode : separatedOdeD V₀ V₁ h₁ u u' v v')
    (hu_nn : 0 ≤ h₁ + 24 * (V₀ + V₁) * u ^ 10) (hv_nn : 0 ≤ -h₁ + 24 * (V₀ - V₁) * v ^ 10) :
    hamiltonianD V₀ V₁ u v (pU_D u v u') (pV_D u v v') = 0 := by
  rw [hamiltonianD_apply, pU_D_apply, pV_D_apply, hode.1, hode.2, neg_sq, neg_sq,
    Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]; ring_nf

/-- Any curve solving `separatedOdeD` on an open set `s` satisfies the Euler–Lagrange equations of
`lagrangianD` wherever `u^2 + v^2 ≠ 0` and both radicands are strictly positive. -/
theorem eulerLagrange_lagrangianD_of_separatedOdeD (V₀ V₁ h₁ : ℝ) {s : Set ℝ}
    {u u' v v' : ℝ → ℝ} {t : ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hsol : ∀ r ∈ s, HasDerivAt u (u' r) r ∧ HasDerivAt v (v' r) r ∧
      separatedOdeD V₀ V₁ h₁ (u r) (u' r) (v r) (v' r))
    (huv : u t ^ 2 + v t ^ 2 ≠ 0)
    (hu_pos : 0 < h₁ + 24 * (V₀ + V₁) * u t ^ 10)
    (hv_pos : 0 < -h₁ + 24 * (V₀ - V₁) * v t ^ 10) :
    HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) w (v r) (v' r)) (u' r))
        (deriv (fun w ↦ lagrangianD V₀ V₁ w (u' t) (v t) (v' t)) (u t)) t ∧
      HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) (u' r) (v r) w) (v' r))
        (deriv (fun w ↦ lagrangianD V₀ V₁ (u t) (u' t) w (v' t)) (v t)) t := by
  simp_rw [deriv_lagrangianD_u', deriv_lagrangianD_v']
  rw [deriv_lagrangianD_u V₀ V₁ (u t) (u' t) (v t) (v' t) huv,
    deriv_lagrangianD_v V₀ V₁ (u t) (u' t) (v t) (v' t) huv]
  have hH := hamiltonianD_eq_zero_of_separatedOdeD V₀ V₁ h₁ (u t) (u' t) (v t) (v' t)
    (hsol t ht).2.2 hu_pos.le hv_pos.le
  rw [hamiltonianD_apply, pU_D_apply, pV_D_apply, one_div_mul_eq_div, div_eq_zero_iff] at hH
  have hH_num := hH.resolve_right (mul_ne_zero (by norm_num) huv)
  have hH_kin : 6 * (u t ^ 2 + v t ^ 2) ^ 2 * (u' t ^ 2 + v' t ^ 2) =
      (V₀ + V₁) * u t ^ 10 + (V₀ - V₁) * v t ^ 10 := by linarith
  rw [show 12 * u t * (u' t ^ 2 + v' t ^ 2) +
        (10 * (V₀ + V₁) * u t ^ 9 * (u t ^ 2 + v t ^ 2) -
          2 * u t * ((V₀ + V₁) * u t ^ 10 + (V₀ - V₁) * v t ^ 10)) / (u t ^ 2 + v t ^ 2) ^ 2 =
      10 * (V₀ + V₁) * u t ^ 9 / (u t ^ 2 + v t ^ 2) by rw [← hH_kin]; field_simp [huv]; ring,
    show 12 * v t * (u' t ^ 2 + v' t ^ 2) +
        (10 * (V₀ - V₁) * v t ^ 9 * (u t ^ 2 + v t ^ 2) -
          2 * v t * ((V₀ + V₁) * u t ^ 10 + (V₀ - V₁) * v t ^ 10)) / (u t ^ 2 + v t ^ 2) ^ 2 =
      10 * (V₀ - V₁) * v t ^ 9 / (u t ^ 2 + v t ^ 2) by rw [← hH_kin]; field_simp [huv]; ring]
  obtain ⟨hu, hv, hode⟩ := hsol t ht
  have hu'_ne : u' t ≠ 0 := fun hz ↦ by
    have := hode.1; rw [hz, mul_zero] at this; linarith [Real.sqrt_pos.mpr hu_pos]
  have hv'_ne : v' t ≠ 0 := fun hz ↦ by
    have := hode.2; rw [hz, mul_zero] at this; linarith [Real.sqrt_pos.mpr hv_pos]
  refine ⟨?_, ?_⟩
  · have hrad : HasDerivAt (fun r ↦ h₁ + 24 * (V₀ + V₁) * u r ^ 10)
        (240 * (V₀ + V₁) * u t ^ 9 * u' t) t :=
      (((hu.fun_pow 10).const_mul (24 * (V₀ + V₁))).const_add h₁).congr_deriv (by simp; ring)
    have hsq := (hrad.sqrt hu_pos.ne').neg
    have hev : (fun r ↦ pU_D (u r) (v r) (u' r)) =ᶠ[𝓝 t]
        fun r ↦ -Real.sqrt (h₁ + 24 * (V₀ + V₁) * u r ^ 10) :=
      eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ by dsimp; rw [pU_D_apply, (hsol r hr).2.2.1]
    refine (hsq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show Real.sqrt (h₁ + 24 * (V₀ + V₁) * u t ^ 10) =
      -(12 * (u t ^ 2 + v t ^ 2) * u' t) by linarith [hode.1]]
    field_simp [huv, hu'_ne]; ring
  · have hrad : HasDerivAt (fun r ↦ -h₁ + 24 * (V₀ - V₁) * v r ^ 10)
        (240 * (V₀ - V₁) * v t ^ 9 * v' t) t :=
      (((hv.fun_pow 10).const_mul (24 * (V₀ - V₁))).const_add (-h₁)).congr_deriv (by simp; ring)
    have hsq := (hrad.sqrt hv_pos.ne').neg
    have hev : (fun r ↦ pV_D (u r) (v r) (v' r)) =ᶠ[𝓝 t]
        fun r ↦ -Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v r ^ 10) :=
      eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ by dsimp; rw [pV_D_apply, (hsol r hr).2.2.2]
    refine (hsq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v t ^ 10) =
      -(12 * (u t ^ 2 + v t ^ 2) * v' t) by linarith [hode.2]]
    field_simp [huv, hv'_ne]; ring

/-- Parametric ODE `u' / v' = √(h₁ + 24 (V₀ + V₁) u^10) / √(-h₁ + 24 (V₀ - V₁) v^10)`
(`Eq. (56)`, repaired `24`). -/
theorem parametricOdeD_of_separatedOdeD (V₀ V₁ h₁ u u' v v' : ℝ)
    (hode : separatedOdeD V₀ V₁ h₁ u u' v v') (huv : u ^ 2 + v ^ 2 ≠ 0)
    (hv_pos : 0 < -h₁ + 24 * (V₀ - V₁) * v ^ 10) :
    v' ≠ 0 ∧
      u' / v' =
        Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10) / Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10) := by
  have hv'_ne : v' ≠ 0 := fun hz ↦ by
    have := hode.2; rw [hz, mul_zero] at this; linarith [Real.sqrt_pos.mpr hv_pos]
  have h12 : 12 * (u ^ 2 + v ^ 2) ≠ 0 := mul_ne_zero (by norm_num) huv
  have hu'_eq : u' = -Real.sqrt (h₁ + 24 * (V₀ + V₁) * u ^ 10) / (12 * (u ^ 2 + v ^ 2)) :=
    (eq_div_iff h12).mpr (by linarith [hode.1])
  have hv'_eq : v' = -Real.sqrt (-h₁ + 24 * (V₀ - V₁) * v ^ 10) / (12 * (u ^ 2 + v ^ 2)) :=
    (eq_div_iff h12).mpr (by linarith [hode.2])
  refine ⟨hv'_ne, ?_⟩
  rw [hu'_eq, hv'_eq]
  field_simp [h12, (Real.sqrt_pos.mpr hv_pos).ne']

/-- The invariant ratio `R = ((V₀ + V₁) / (V₀ - V₁)) ^ (1 / 8)` along the `h₁ = 0` invariant
curve (`Eq. (57)`). -/
noncomputable def ratioD (V₀ V₁ : ℝ) : ℝ := ((V₀ + V₁) / (V₀ - V₁)) ^ (1 / 8 : ℝ)

/-- Definitional formula for `ratioD`. -/
theorem ratioD_def : ratioD = fun V₀ V₁ ↦ ((V₀ + V₁) / (V₀ - V₁)) ^ (1 / 8 : ℝ) := by rfl

/-- Positivity of `ratioD` when `0 < V₀ + V₁` and `0 < V₀ - V₁`. -/
theorem ratioD_pos {V₀ V₁ : ℝ} (hp : 0 < V₀ + V₁) (hm : 0 < V₀ - V₁) : 0 < ratioD V₀ V₁ :=
  Real.rpow_pos_of_pos (div_pos hp hm) _

/-- `ratioD < 1` when `0 < V₀ + V₁ < V₀ - V₁` (so `v = R * u < u` stays inside `uvDomainD`). -/
theorem ratioD_lt_one {V₀ V₁ : ℝ} (hp : 0 < V₀ + V₁) (hlt : V₀ + V₁ < V₀ - V₁) :
    ratioD V₀ V₁ < 1 := by
  have hm : 0 < V₀ - V₁ := hp.trans hlt
  rw [ratioD, Real.rpow_lt_one_iff' (div_pos hp hm).le (by norm_num)]
  exact (div_lt_one hm).mpr hlt

/-- Fourth power `ratioD^4 = √((V₀ + V₁) / (V₀ - V₁))`. -/
theorem ratioD_pow_four {V₀ V₁ : ℝ} (hp : 0 ≤ V₀ + V₁) (hm : 0 < V₀ - V₁) :
    ratioD V₀ V₁ ^ 4 = Real.sqrt ((V₀ + V₁) / (V₀ - V₁)) := by
  rw [ratioD, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hp hm.le), Real.sqrt_eq_rpow]
  norm_num

/-- Exact equivalence between the `h₁ = 0` invariant locus
`u⁻¹ ^ 4 / √(V₀ + V₁) = v⁻¹ ^ 4 / √(V₀ - V₁)` (`Eq. (57)`) and `v = ratioD V₀ V₁ * u`. -/
theorem invariantCurveD_iff_eq_ratioD_mul {V₀ V₁ u v : ℝ} (hp : 0 < V₀ + V₁) (hm : 0 < V₀ - V₁)
    (hu : 0 < u) (hv : 0 < v) :
    u⁻¹ ^ 4 / Real.sqrt (V₀ + V₁) = v⁻¹ ^ 4 / Real.sqrt (V₀ - V₁) ↔ v = ratioD V₀ V₁ * u := by
  have hsp : 0 < Real.sqrt (V₀ + V₁) := Real.sqrt_pos.mpr hp
  have hsm : 0 < Real.sqrt (V₀ - V₁) := Real.sqrt_pos.mpr hm
  have hR : 0 < ratioD V₀ V₁ := ratioD_pos hp hm
  have hR4 : ratioD V₀ V₁ ^ 4 = Real.sqrt (V₀ + V₁) / Real.sqrt (V₀ - V₁) := by
    rw [ratioD_pow_four hp.le hm, Real.sqrt_div hp.le]
  constructor
  · intro h
    have hv4 : v ^ 4 = (ratioD V₀ V₁ * u) ^ 4 := by
      rw [mul_pow, hR4]
      have h' := congrArg (fun x ↦ u ^ 4 * v ^ 4 * Real.sqrt (V₀ + V₁) * Real.sqrt (V₀ - V₁) * x) h
      field_simp [hu.ne', hv.ne', hsp.ne', hsm.ne'] at h' ⊢; linarith
    have hinj : (v ^ 2) ^ 2 = ((ratioD V₀ V₁ * u) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; exact hv4
    exact (sq_eq_sq₀ hv.le (mul_pos hR hu).le).mp ((sq_eq_sq₀ (sq_nonneg v) (sq_nonneg _)).mp hinj)
  · rintro rfl; simp only [inv_pow, mul_pow, hR4]; field_simp [hu.ne', hsp.ne', hsm.ne']

/-- The decay constant `c₀ = √(24 (V₀ + V₁)) / (12 (1 + ratioD^2))` for the `h₁ = 0` solution
(Sec. 4.4, following `Eq. (57)`). -/
noncomputable def c0D (V₀ V₁ : ℝ) : ℝ :=
  Real.sqrt (24 * (V₀ + V₁)) / (12 * (1 + ratioD V₀ V₁ ^ 2))

/-- Definitional formula for `c0D`. -/
theorem c0D_def :
    c0D = fun V₀ V₁ ↦ Real.sqrt (24 * (V₀ + V₁)) / (12 * (1 + ratioD V₀ V₁ ^ 2)) := by rfl

/-- Positivity of `c0D` when `0 < V₀ + V₁`. -/
theorem c0D_pos {V₀ V₁ : ℝ} (hp : 0 < V₀ + V₁) : 0 < c0D V₀ V₁ :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)

/-- On `v = ratioD V₀ V₁ * u` (`u > 0`), the `u'` ODE of `separatedOdeD` at `h₁ = 0` reduces to
`u' = -c0D V₀ V₁ * u^3`, and `v' = ratioD V₀ V₁ * u'` simultaneously solves the `v'` ODE. -/
theorem uDeriv_eq_of_separatedOdeD_h1Zero {V₀ V₁ u u' : ℝ}
    (hp : 0 < V₀ + V₁) (hm : 0 < V₀ - V₁) (hu : 0 < u) :
    let R := ratioD V₀ V₁
    let v := R * u
    (12 * (u ^ 2 + v ^ 2) * u' = -Real.sqrt (24 * (V₀ + V₁) * u ^ 10) ↔
        u' = -c0D V₀ V₁ * u ^ 3) ∧
      (u' = -c0D V₀ V₁ * u ^ 3 →
        12 * (u ^ 2 + v ^ 2) * (R * u') = -Real.sqrt (24 * (V₀ - V₁) * v ^ 10)) := by
  intro R v
  have hR : 0 < R := ratioD_pos hp hm
  have hden : 12 * (1 + R ^ 2) * u ^ 2 ≠ 0 := by positivity
  have hsqrt_u : Real.sqrt (24 * (V₀ + V₁) * u ^ 10) = Real.sqrt (24 * (V₀ + V₁)) * u ^ 5 := by
    rw [Real.sqrt_mul (by positivity), show u ^ 10 = (u ^ 5) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hu.le 5)]
  have h12 : 12 * (u ^ 2 + v ^ 2) * u' = 12 * (1 + R ^ 2) * u ^ 2 * u' := by dsimp [v]; ring
  have hequiv : 12 * (u ^ 2 + v ^ 2) * u' = -Real.sqrt (24 * (V₀ + V₁) * u ^ 10) ↔
      u' = -c0D V₀ V₁ * u ^ 3 := by
    rw [h12, hsqrt_u, c0D_def]
    constructor
    · intro h
      have h' := congrArg (fun x ↦ x / (12 * (1 + R ^ 2) * u ^ 2)) h
      field_simp [hden, hu.ne'] at h' ⊢; linarith
    · intro h; rw [h]; field_simp [hden]; ring
  refine ⟨hequiv, fun hu' ↦ ?_⟩
  have hsqrt_v : Real.sqrt (24 * (V₀ - V₁) * v ^ 10) = R * Real.sqrt (24 * (V₀ + V₁)) * u ^ 5 := by
    have hv_nn : 0 ≤ R ^ 5 * u ^ 5 := mul_nonneg (pow_nonneg hR.le 5) (pow_nonneg hu.le 5)
    rw [show v ^ 10 = (R ^ 5 * u ^ 5) ^ 2 by dsimp [v]; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hv_nn, show R ^ 5 * u ^ 5 = R * (R ^ 4 * u ^ 5) by ring,
      ratioD_pow_four hp.le hm,
      show Real.sqrt (24 * (V₀ - V₁)) * (R * (Real.sqrt ((V₀ + V₁) / (V₀ - V₁)) * u ^ 5)) =
        R * (Real.sqrt (24 * (V₀ - V₁)) * Real.sqrt ((V₀ + V₁) / (V₀ - V₁))) * u ^ 5 by ring,
      ← Real.sqrt_mul (by positivity),
      show 24 * (V₀ - V₁) * ((V₀ + V₁) / (V₀ - V₁)) = 24 * (V₀ + V₁) by field_simp [hm.ne']]
  rw [hsqrt_v, hu', c0D_def]; dsimp [v]; field_simp [show (1 + R ^ 2) ≠ 0 by positivity]; ring

/-- The closed-form `h₁ = 0` exact solution `u(t) = (2 * c₀ * (t - t₀)) ^ (-1 / 2)`
(Sec. 4.4, following `Eq. (57)`). -/
noncomputable def uSolD (V₀ V₁ t₀ t : ℝ) : ℝ :=
  (2 * c0D V₀ V₁ * (t - t₀)) ^ (-(1 / 2 : ℝ))

/-- Definitional formula for `uSolD`. -/
theorem uSolD_def :
    uSolD = fun V₀ V₁ t₀ t ↦ (2 * c0D V₀ V₁ * (t - t₀)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- The companion closed-form `h₁ = 0` exact solution `v(t) = ratioD V₀ V₁ * uSolD V₀ V₁ t₀ t`. -/
noncomputable def vSolD (V₀ V₁ t₀ t : ℝ) : ℝ := ratioD V₀ V₁ * uSolD V₀ V₁ t₀ t

/-- Definitional formula for `vSolD`. -/
theorem vSolD_def : vSolD = fun V₀ V₁ t₀ t ↦ ratioD V₀ V₁ * uSolD V₀ V₁ t₀ t := by rfl

/-- Positivity of `uSolD` for `t > t₀` and `0 < V₀ + V₁`. -/
theorem uSolD_pos {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (ht : t₀ < t) : 0 < uSolD V₀ V₁ t₀ t :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos (c0D_pos hp)) (sub_pos.mpr ht)) _

/-- Positivity of `vSolD` for `t > t₀`, `0 < V₀ + V₁`, `0 < V₀ - V₁`. -/
theorem vSolD_pos {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (hm : 0 < V₀ - V₁) (ht : t₀ < t) :
    0 < vSolD V₀ V₁ t₀ t := mul_pos (ratioD_pos hp hm) (uSolD_pos hp ht)

/-- When `0 < V₀ + V₁ < V₀ - V₁` and `t₀ < t`, `(uSolD, vSolD)` lies strictly inside `uvDomainD`
(`0 < v < u`) and maps into `hybridDomain`. -/
theorem vSolD_lt_uSolD {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (hlt : V₀ + V₁ < V₀ - V₁)
    (ht : t₀ < t) :
    vSolD V₀ V₁ t₀ t < uSolD V₀ V₁ t₀ t ∧
      uvToHybridD (uSolD V₀ V₁ t₀ t) (vSolD V₀ V₁ t₀ t) ∈ hybridDomain := by
  have hlt_u : vSolD V₀ V₁ t₀ t < uSolD V₀ V₁ t₀ t := by
    rw [vSolD]; exact mul_lt_of_lt_one_left (uSolD_pos hp ht) (ratioD_lt_one hp hlt)
  exact ⟨hlt_u, uvToHybridD_mem_hybridDomain (vSolD_pos hp (hp.trans hlt) ht) hlt_u⟩

/-- `uSolD` solves `u' = -c0D * u^3` for all `t > t₀`. -/
theorem hasDerivAt_uSolD {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (ht : t₀ < t) :
    HasDerivAt (uSolD V₀ V₁ t₀) (-c0D V₀ V₁ * uSolD V₀ V₁ t₀ t ^ 3) t := by
  have hbase : 0 < 2 * c0D V₀ V₁ * (t - t₀) :=
    mul_pos (mul_pos two_pos (c0D_pos hp)) (sub_pos.mpr ht)
  have haff := ((hasDerivAt_id t).sub_const t₀).const_mul (2 * c0D V₀ V₁)
  have hpow := (Real.hasDerivAt_rpow_const (Or.inl hbase.ne') (p := -(1 / 2 : ℝ))).comp t haff
  refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [show uSolD V₀ V₁ t₀ t ^ 3 = (2 * c0D V₀ V₁ * (t - t₀)) ^ (-(1 / 2 : ℝ) - 1) by
    rw [uSolD, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num]; ring

/-- `vSolD` satisfies `HasDerivAt vSolD (ratioD * (-c0D * uSolD^3))` for all `t > t₀`. -/
theorem hasDerivAt_vSolD {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (ht : t₀ < t) :
    HasDerivAt (vSolD V₀ V₁ t₀) (ratioD V₀ V₁ * (-c0D V₀ V₁ * uSolD V₀ V₁ t₀ t ^ 3)) t :=
  (hasDerivAt_uSolD hp ht).const_mul (ratioD V₀ V₁)

/-- `(uSolD, vSolD)` solves the `h₁ = 0` invariant curve (`Eq. (57)`), `separatedOdeD`,
`hamiltonianD = 0`, and the Euler–Lagrange equations of `lagrangianD` on `Set.Ioi t₀`. -/
theorem uSolD_vSolD_solves_all {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁) (hlt : V₀ + V₁ < V₀ - V₁)
    (ht : t₀ < t) :
    let u := uSolD V₀ V₁ t₀
    let v := vSolD V₀ V₁ t₀
    (u t)⁻¹ ^ 4 / Real.sqrt (V₀ + V₁) = (v t)⁻¹ ^ 4 / Real.sqrt (V₀ - V₁) ∧
      separatedOdeD V₀ V₁ 0 (u t) (deriv u t) (v t) (deriv v t) ∧
      hamiltonianD V₀ V₁ (u t) (v t) (pU_D (u t) (v t) (deriv u t))
        (pV_D (u t) (v t) (deriv v t)) = 0 ∧
      HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) w (v r) (deriv v r)) (deriv u r))
        (deriv (fun w ↦ lagrangianD V₀ V₁ w (deriv u t) (v t) (deriv v t)) (u t)) t ∧
      HasDerivAt (fun r ↦ deriv (fun w ↦ lagrangianD V₀ V₁ (u r) (deriv u r) (v r) w) (deriv v r))
        (deriv (fun w ↦ lagrangianD V₀ V₁ (u t) (deriv u t) w (deriv v t)) (v t)) t := by
  intro u v
  have hm : 0 < V₀ - V₁ := hp.trans hlt
  have hinv : (u t)⁻¹ ^ 4 / Real.sqrt (V₀ + V₁) = (v t)⁻¹ ^ 4 / Real.sqrt (V₀ - V₁) :=
    (invariantCurveD_iff_eq_ratioD_mul hp hm (uSolD_pos hp ht) (vSolD_pos hp hm ht)).mpr rfl
  have hsep_Ioi : ∀ r ∈ Set.Ioi t₀,
      HasDerivAt u (deriv u r) r ∧ HasDerivAt v (deriv v r) r ∧
        separatedOdeD V₀ V₁ 0 (u r) (deriv u r) (v r) (deriv v r) := fun r hr ↦ by
    have hu_r := hasDerivAt_uSolD (V₀ := V₀) (V₁ := V₁) (t₀ := t₀) hp hr
    have hv_r := hasDerivAt_vSolD (V₀ := V₀) (V₁ := V₁) (t₀ := t₀) hp hr
    have hdu_r : deriv u r = -c0D V₀ V₁ * u r ^ 3 := hu_r.deriv
    have hdv_r : deriv v r = ratioD V₀ V₁ * deriv u r := by rw [hv_r.deriv, hdu_r]
    obtain ⟨heq, himp⟩ := uDeriv_eq_of_separatedOdeD_h1Zero hp hm (uSolD_pos hp hr)
    refine ⟨hu_r.deriv ▸ hu_r, hv_r.deriv ▸ hv_r, ?_, ?_⟩
    · simpa [zero_add, v, vSolD] using heq.mpr hdu_r
    · simpa [neg_zero, zero_add, v, vSolD, hdv_r] using himp hdu_r
  have hu_pos : 0 < u t := uSolD_pos hp ht
  have hv_pos : 0 < v t := vSolD_pos hp hm ht
  have hH := hamiltonianD_eq_zero_of_separatedOdeD V₀ V₁ 0 (u t) (deriv u t) (v t) (deriv v t)
    (hsep_Ioi t ht).2.2 (by positivity) (by positivity)
  have hEL := eulerLagrange_lagrangianD_of_separatedOdeD V₀ V₁ 0 isOpen_Ioi ht hsep_Ioi
    (by positivity) (by simp only [zero_add]; positivity)
    (by simp only [neg_zero, zero_add]; positivity)
  exact ⟨hinv, (hsep_Ioi t ht).2.2, hH, hEL.1, hEL.2⟩

/-- Exact de Sitter scale factor `a(t) = u(t) * v(t) = (ratioD / (2 * c0D)) * (t - t₀)⁻¹` and
constant scalar field `φ(t)` along `(uSolD, vSolD)` (Sec. 4.4, following `Eq. (57)`). -/
theorem uvToHybridD_uSolD_vSolD_deSitter {V₀ V₁ t₀ t : ℝ} (hp : 0 < V₀ + V₁)
    (hm : 0 < V₀ - V₁) (ht : t₀ < t) :
    let a : ℝ → ℝ := fun r ↦ uvToHybridD (uSolD V₀ V₁ t₀ r) (vSolD V₀ V₁ t₀ r) 0
    a t = ratioD V₀ V₁ / (2 * c0D V₀ V₁) * (t - t₀)⁻¹ ∧
      uvToHybridD (uSolD V₀ V₁ t₀ t) (vSolD V₀ V₁ t₀ t) 1 =
        ((1 - ratioD V₀ V₁ ^ 2) / (2 * ratioD V₀ V₁)) ^ 2 ∧
      HasDerivAt a (-(ratioD V₀ V₁ / (2 * c0D V₀ V₁)) * ((t - t₀) ^ 2)⁻¹) t ∧
      deriv a t / a t ^ 2 = -2 * c0D V₀ V₁ / ratioD V₀ V₁ := by
  intro a
  have hc : 0 < c0D V₀ V₁ := c0D_pos hp
  have hR : 0 < ratioD V₀ V₁ := ratioD_pos hp hm
  have hsub : 0 < t - t₀ := sub_pos.mpr ht
  have ha_eq : ∀ r, t₀ < r → a r = ratioD V₀ V₁ / (2 * c0D V₀ V₁) * (r - t₀)⁻¹ := by
    intro r hr
    have hb : 0 < 2 * c0D V₀ V₁ * (r - t₀) := mul_pos (mul_pos two_pos hc) (sub_pos.mpr hr)
    simp only [a, uvToHybridD_zero, vSolD, uSolD]
    rw [show (2 * c0D V₀ V₁ * (r - t₀)) ^ (-(1 / 2 : ℝ)) *
        (ratioD V₀ V₁ * (2 * c0D V₀ V₁ * (r - t₀)) ^ (-(1 / 2 : ℝ))) =
        ratioD V₀ V₁ * ((2 * c0D V₀ V₁ * (r - t₀)) ^ (-(1 / 2 : ℝ)) *
          (2 * c0D V₀ V₁ * (r - t₀)) ^ (-(1 / 2 : ℝ))) by ring,
      ← Real.rpow_add hb, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = (-1 : ℤ) by norm_num,
      Real.rpow_intCast, zpow_neg_one, mul_inv]; ring
  have hphi : uvToHybridD (uSolD V₀ V₁ t₀ t) (vSolD V₀ V₁ t₀ t) 1 =
      ((1 - ratioD V₀ V₁ ^ 2) / (2 * ratioD V₀ V₁)) ^ 2 := by
    simp only [uvToHybridD_one, vSolD]; congr 1
    field_simp [(uSolD_pos hp ht).ne', hR.ne']
  have hda : HasDerivAt a (-(ratioD V₀ V₁ / (2 * c0D V₀ V₁)) * ((t - t₀) ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun r ↦ ratioD V₀ V₁ / (2 * c0D V₀ V₁) * (r - t₀)⁻¹)
        (ratioD V₀ V₁ / (2 * c0D V₀ V₁) * (-1 / (t - t₀) ^ 2)) t :=
      (((hasDerivAt_id t).sub_const t₀).inv hsub.ne').const_mul (ratioD V₀ V₁ / (2 * c0D V₀ V₁))
    exact (h1.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun r hr ↦
      ha_eq r hr)).congr_deriv (by ring)
  refine ⟨ha_eq t ht, hphi, hda, ?_⟩
  rw [hda.deriv, ha_eq t ht]; field_simp [hR.ne', hc.ne', hsub.ne']

end Papers.arxiv_2011_05615
