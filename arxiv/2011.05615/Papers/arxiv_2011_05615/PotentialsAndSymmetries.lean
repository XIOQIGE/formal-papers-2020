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

public import PaperLib.Analysis.Variational.DynamicalNoether
public import Papers.arxiv_2011_05615.HybridGravity
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Integrable Potentials, Clairaut Duals, and Quadratic Killing Symmetries

Section 3.1 of *New cosmological solutions in hybrid metric-Palatini gravity from dynamical
symmetries* (`arXiv:2011.05615v1`, `Eqs. (22)`–`(29)`), under standard Lean axioms:

1. **Potentials (`Eqs. (22)`–`(25)`)**: `potentialA`–`potentialD`, `C^∞` smoothness on `(0, ∞)`,
   and derivatives.
2. **Clairaut duals**: `clairautFA`, `clairautFB`, `clairautFC_V1Zero` (repaired `2 / (27 V₀^2)`
   and exponent `3 / 2`), `clairautFC_V0Zero`, `clairautFD_V1Zero`.
3. **Quadratic Killing tensors (`Eqs. (26)`–`(29)`)**: `killingTensorA`–`D`,
   `killingPotentialA`–`D` (`a^5` restored in `Φ_D`), `conservedPhiA`–`D`,
   `IsQuadraticKillingTensorOn`, `IsKillingPotentialPairOn`, and Euler–Lagrange conservation.
4. **Liouville integrability**: `phasePhiA`–`D`, vanishing Poisson brackets, and
   `TauCeti.SmoothTwoForm.IsIntegrableSystem` on `hybridPhaseDomain` for all four potentials.
-/

public section

namespace Papers.arxiv_2011_05615

open ContinuousLinearMap Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

/-! ### 1. Four Integrable Potentials (`Eqs. (22)`–`(25)`) -/

/-- Potential `V_A(φ) = V₀ (1 + φ)^2` (`Eq. (22)`). -/
def potentialA (V₀ φ : ℝ) : ℝ := V₀ * (1 + φ) ^ 2
theorem potentialA_def (V₀ : ℝ) : potentialA V₀ = fun φ ↦ V₀ * (1 + φ) ^ 2 := by rfl
@[simp] theorem potentialA_apply (V₀ φ : ℝ) : potentialA V₀ φ = V₀ * (1 + φ) ^ 2 := by rfl

/-- Potential `V_B(φ) = V₀ + V₁ φ^2` (`Eq. (23)`). -/
def potentialB (V₀ V₁ φ : ℝ) : ℝ := V₀ + V₁ * φ ^ 2
theorem potentialB_def (V₀ V₁ : ℝ) : potentialB V₀ V₁ = fun φ ↦ V₀ + V₁ * φ ^ 2 := by rfl
@[simp] theorem potentialB_apply (V₀ V₁ φ : ℝ) : potentialB V₀ V₁ φ = V₀ + V₁ * φ ^ 2 := by rfl

/-- Potential `V_C(φ) = V₀ √φ (1 + φ) + V₁ (1 + 6 φ + φ^2)` (`Eq. (24)`). -/
noncomputable def potentialC (V₀ V₁ φ : ℝ) : ℝ :=
  V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2)
theorem potentialC_def (V₀ V₁ : ℝ) :
    potentialC V₀ V₁ = fun φ ↦ V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2) := by rfl
@[simp] theorem potentialC_apply (V₀ V₁ φ : ℝ) :
    potentialC V₀ V₁ φ = V₀ * Real.sqrt φ * (1 + φ) + V₁ * (1 + 6 * φ + φ ^ 2) := by rfl

/-- Potential `V_D(φ) = V₀ (1 + 12 φ + 16 φ^2) + V₁ (5 + 20 φ + 16 φ^2) √(φ / (1 + φ))`
(`Eq. (25)`). -/
noncomputable def potentialD (V₀ V₁ φ : ℝ) : ℝ :=
  V₀ * (1 + 12 * φ + 16 * φ ^ 2) + V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ))
theorem potentialD_def (V₀ V₁ : ℝ) :
    potentialD V₀ V₁ = fun φ ↦ V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
      V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ)) := by rfl
@[simp] theorem potentialD_apply (V₀ V₁ φ : ℝ) :
    potentialD V₀ V₁ φ = V₀ * (1 + 12 * φ + 16 * φ ^ 2) +
      V₁ * (5 + 20 * φ + 16 * φ ^ 2) * Real.sqrt (φ / (1 + φ)) := by rfl

private theorem cdIoi (c : ℝ) : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ c) (Ioi 0) := contDiffOn_const

/-- Smoothness (`C^∞`) of `potentialA V₀` on `(0, ∞)`. -/
theorem contDiffOn_potentialA (V₀ : ℝ) : ContDiffOn ℝ ∞ (potentialA V₀) (Ioi 0) := by
  rw [potentialA_def]; exact (cdIoi V₀).mul (((cdIoi 1).add contDiffOn_id).pow 2)

/-- Smoothness (`C^∞`) of `potentialB V₀ V₁` on `(0, ∞)`. -/
theorem contDiffOn_potentialB (V₀ V₁ : ℝ) : ContDiffOn ℝ ∞ (potentialB V₀ V₁) (Ioi 0) := by
  rw [potentialB_def]; exact (cdIoi V₀).add ((cdIoi V₁).mul (contDiffOn_id.pow 2))

/-- Smoothness (`C^∞`) of `potentialC V₀ V₁` on `(0, ∞)`. -/
theorem contDiffOn_potentialC (V₀ V₁ : ℝ) : ContDiffOn ℝ ∞ (potentialC V₀ V₁) (Ioi 0) := by
  rw [potentialC_def]
  have hsqrt : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) :=
    contDiffOn_id.sqrt fun _ hφ ↦ (mem_Ioi.1 hφ).ne'
  exact (((cdIoi V₀).mul hsqrt).mul ((cdIoi 1).add contDiffOn_id)).add
    ((cdIoi V₁).mul (((cdIoi 1).add ((cdIoi 6).mul contDiffOn_id)).add (contDiffOn_id.pow 2)))

/-- Smoothness (`C^∞`) of `potentialD V₀ V₁` on `(0, ∞)`. -/
theorem contDiffOn_potentialD (V₀ V₁ : ℝ) : ContDiffOn ℝ ∞ (potentialD V₀ V₁) (Ioi 0) := by
  rw [potentialD_def]
  have hid : ContDiffOn ℝ ∞ (fun φ : ℝ ↦ φ) (Ioi 0) := contDiff_id.contDiffOn
  have hratio : ContDiffOn ℝ ∞ (fun φ : ℝ ↦ φ / (1 + φ)) (Ioi 0) :=
    hid.div ((cdIoi 1).add hid) fun φ hφ ↦ (by linarith [mem_Ioi.1 hφ] : 1 + φ ≠ 0)
  have hsqrt : ContDiffOn ℝ ∞ (fun φ : ℝ ↦ Real.sqrt (φ / (1 + φ))) (Ioi 0) :=
    hratio.sqrt fun φ hφ ↦ (div_pos (mem_Ioi.1 hφ) (by linarith [mem_Ioi.1 hφ])).ne'
  have hp1 := ((cdIoi 1).add ((cdIoi 12).mul hid)).add ((cdIoi 16).mul (hid.pow 2))
  have hp2 := ((cdIoi 5).add ((cdIoi 20).mul hid)).add ((cdIoi 16).mul (hid.pow 2))
  exact ((cdIoi V₀).mul hp1).add (((cdIoi V₁).mul hp2).mul hsqrt)

/-- Explicit derivative of `potentialA V₀` at any `φ : ℝ`. -/
theorem hasDerivAt_potentialA (V₀ φ : ℝ) :
    HasDerivAt (potentialA V₀) (2 * V₀ * (1 + φ)) φ := by
  rw [potentialA_def]
  refine ((((hasDerivAt_id φ).const_add 1).fun_pow 2).const_mul V₀).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, id_eq]; ring

/-- Explicit derivative of `potentialB V₀ V₁` at any `φ : ℝ`. -/
theorem hasDerivAt_potentialB (V₀ V₁ φ : ℝ) :
    HasDerivAt (potentialB V₀ V₁) (2 * V₁ * φ) φ := by
  rw [potentialB_def]
  refine ((((hasDerivAt_id φ).fun_pow 2).const_mul V₁).const_add V₀).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, id_eq]; ring

/-- Explicit derivative of `potentialC V₀ V₁` on `(0, ∞)`. -/
theorem hasDerivAt_potentialC (V₀ V₁ : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    HasDerivAt (potentialC V₀ V₁)
      (V₀ * (1 + 3 * φ) / (2 * Real.sqrt φ) + 2 * V₁ * (3 + φ)) φ := by
  rw [potentialC_def]
  have h1 := ((Real.hasDerivAt_sqrt hφ.ne').const_mul V₀).fun_mul ((hasDerivAt_id φ).const_add 1)
  have h2 := ((((hasDerivAt_id φ).const_mul 6).const_add 1).fun_add
    ((hasDerivAt_id φ).fun_pow 2)).const_mul V₁
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, id_eq]
  field_simp [(Real.sqrt_pos.mpr hφ).ne']; rw [Real.sq_sqrt hφ.le]; ring

/-- Explicit derivative of `potentialD V₀ V₁` on `(0, ∞)`. -/
theorem hasDerivAt_potentialD (V₀ V₁ : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    HasDerivAt (potentialD V₀ V₁)
      (4 * V₀ * (3 + 8 * φ) + V₁ * (5 + 60 * φ + 120 * φ ^ 2 + 64 * φ ^ 3) /
        (2 * Real.sqrt φ * (1 + φ) * Real.sqrt (1 + φ))) φ := by
  rw [potentialD_def]
  have h1p : 0 < 1 + φ := by linarith
  have hsq1 : Real.sqrt φ ≠ 0 := (Real.sqrt_pos.mpr hφ).ne'
  have hsq2 : Real.sqrt (1 + φ) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hrat : HasDerivAt (fun x : ℝ ↦ x / (1 + x)) (1 / (1 + φ) ^ 2) φ := by
    refine ((hasDerivAt_id φ).fun_div ((hasDerivAt_id φ).const_add 1) h1p.ne').congr_deriv ?_
    simp only [id_eq]; field_simp [h1p.ne']; ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x / (1 + x)))
      (1 / (2 * Real.sqrt (φ / (1 + φ))) * (1 / (1 + φ) ^ 2)) φ :=
    (Real.hasDerivAt_sqrt (div_pos hφ h1p).ne').comp φ hrat
  have hp1 := ((((hasDerivAt_id φ).const_mul 12).const_add 1).fun_add
    (((hasDerivAt_id φ).fun_pow 2).const_mul 16)).const_mul V₀
  have hp2 := ((((hasDerivAt_id φ).const_mul 20).const_add 5).fun_add
    (((hasDerivAt_id φ).fun_pow 2).const_mul 16)).const_mul V₁
  refine (hp1.fun_add (hp2.fun_mul hsqrt)).congr_deriv ?_
  rw [Real.sqrt_div hφ.le]; simp only [Nat.add_one_sub_one, pow_one, id_eq]
  field_simp [hsq1, hsq2, h1p.ne']; rw [Real.sq_sqrt hφ.le, Real.sq_sqrt h1p.le]; ring

/-! ### 2. Clairaut / Legendre Duals -/

/-- Clairaut dual `f_A(R) = -R + R^2 / (4 V₀)` for `potentialA`. -/
noncomputable def clairautFA (V₀ R : ℝ) : ℝ := -R + R ^ 2 / (4 * V₀)
theorem clairautFA_def (V₀ : ℝ) : clairautFA V₀ = fun R ↦ -R + R ^ 2 / (4 * V₀) := by rfl
@[simp] theorem clairautFA_apply (V₀ R : ℝ) : clairautFA V₀ R = -R + R ^ 2 / (4 * V₀) := by rfl

/-- Clairaut dual `f_B(R) = R^2 / (4 V₁) - V₀` for `potentialB`. -/
noncomputable def clairautFB (V₀ V₁ R : ℝ) : ℝ := R ^ 2 / (4 * V₁) - V₀
theorem clairautFB_def (V₀ V₁ : ℝ) : clairautFB V₀ V₁ = fun R ↦ R ^ 2 / (4 * V₁) - V₀ := by rfl
@[simp] theorem clairautFB_apply (V₀ V₁ R : ℝ) :
    clairautFB V₀ V₁ R = R ^ 2 / (4 * V₁) - V₀ := by rfl

/-- Clairaut dual `f_C(R)` for `potentialC V₀ 0` (`V₁ = 0`), repairing the Sec. 3.1 inline display
by restoring `2 / (27 V₀^2)` and exponent `3 / 2` in place of `2 / 2`. -/
noncomputable def clairautFC_V1Zero (V₀ R : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * R + 2 / (27 * V₀ ^ 2) * R ^ 3 +
    2 / (27 * V₀ ^ 2) * (R ^ 2 - 3 * V₀ ^ 2) ^ ((3 : ℝ) / 2)
theorem clairautFC_V1Zero_def (V₀ : ℝ) :
    clairautFC_V1Zero V₀ = fun R ↦ -(1 / 3 : ℝ) * R + 2 / (27 * V₀ ^ 2) * R ^ 3 +
      2 / (27 * V₀ ^ 2) * (R ^ 2 - 3 * V₀ ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp] theorem clairautFC_V1Zero_apply (V₀ R : ℝ) :
    clairautFC_V1Zero V₀ R = -(1 / 3 : ℝ) * R + 2 / (27 * V₀ ^ 2) * R ^ 3 +
      2 / (27 * V₀ ^ 2) * (R ^ 2 - 3 * V₀ ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Clairaut dual `f_C(R) = -3 R + R^2 / (4 V₁) + 8 V₁` for `potentialC 0 V₁` (`V₀ = 0`). -/
noncomputable def clairautFC_V0Zero (V₁ R : ℝ) : ℝ := -3 * R + R ^ 2 / (4 * V₁) + 8 * V₁
theorem clairautFC_V0Zero_def (V₁ : ℝ) :
    clairautFC_V0Zero V₁ = fun R ↦ -3 * R + R ^ 2 / (4 * V₁) + 8 * V₁ := by rfl
@[simp] theorem clairautFC_V0Zero_apply (V₁ R : ℝ) :
    clairautFC_V0Zero V₁ R = -3 * R + R ^ 2 / (4 * V₁) + 8 * V₁ := by rfl

/-- Clairaut dual `f_D(R) = -(3 / 8) R + R^2 / (64 V₀) + (5 / 4) V₀` for `potentialD V₀ 0`. -/
noncomputable def clairautFD_V1Zero (V₀ R : ℝ) : ℝ :=
  -(3 / 8 : ℝ) * R + R ^ 2 / (64 * V₀) + (5 / 4 : ℝ) * V₀
theorem clairautFD_V1Zero_def (V₀ : ℝ) : clairautFD_V1Zero V₀ =
    fun R ↦ -(3 / 8 : ℝ) * R + R ^ 2 / (64 * V₀) + (5 / 4 : ℝ) * V₀ := by rfl
@[simp] theorem clairautFD_V1Zero_apply (V₀ R : ℝ) :
    clairautFD_V1Zero V₀ R = -(3 / 8 : ℝ) * R + R ^ 2 / (64 * V₀) + (5 / 4 : ℝ) * V₀ := by rfl

/-- Derivative and Clairaut ODE solution verification for `clairautFA`. -/
theorem hasDerivAt_clairautFA {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (R : ℝ) :
    HasDerivAt (clairautFA V₀) (-1 + R / (2 * V₀)) R ∧
      potentialA V₀ (deriv (clairautFA V₀) R) =
        R * deriv (clairautFA V₀) R - clairautFA V₀ R := by
  have hd : HasDerivAt (clairautFA V₀) (-1 + R / (2 * V₀)) R := by
    rw [clairautFA_def]
    refine ((hasDerivAt_id R).neg.fun_add
      (((hasDerivAt_id R).fun_pow 2).div_const (4 * V₀))).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hV₀]; ring)
  exact ⟨hd, by rw [hd.deriv, potentialA_apply, clairautFA_apply]; field_simp [hV₀]; ring⟩

/-- Derivative and Clairaut ODE solution verification for `clairautFB`. -/
theorem hasDerivAt_clairautFB (V₀ : ℝ) {V₁ : ℝ} (hV₁ : V₁ ≠ 0) (R : ℝ) :
    HasDerivAt (clairautFB V₀ V₁) (R / (2 * V₁)) R ∧
      potentialB V₀ V₁ (deriv (clairautFB V₀ V₁) R) =
        R * deriv (clairautFB V₀ V₁) R - clairautFB V₀ V₁ R := by
  have hd : HasDerivAt (clairautFB V₀ V₁) (R / (2 * V₁)) R := by
    rw [clairautFB_def]
    refine ((((hasDerivAt_id R).fun_pow 2).div_const (4 * V₁)).sub_const V₀).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hV₁]; ring)
  exact ⟨hd, by rw [hd.deriv, potentialB_apply, clairautFB_apply]; field_simp [hV₁]; ring⟩

/-- Derivative and Clairaut ODE solution verification for `clairautFC_V1Zero` using
`Variational.clairaut_legendre_solve_eq` for `0 < V₀` and `√3 V₀ < R`. -/
theorem hasDerivAt_clairautFC_V1Zero {V₀ R : ℝ} (hV₀ : 0 < V₀) (hR : Real.sqrt 3 * V₀ < R) :
    HasDerivAt (clairautFC_V1Zero V₀)
        (((R + Real.sqrt (R ^ 2 - 3 * V₀ ^ 2)) / (3 * V₀)) ^ 2) R ∧
      potentialC V₀ 0 (deriv (clairautFC_V1Zero V₀) R) =
        R * deriv (clairautFC_V1Zero V₀) R - clairautFC_V1Zero V₀ R := by
  let ψ : ℝ → ℝ := fun r ↦ ((r + Real.sqrt (r ^ 2 - 3 * V₀ ^ 2)) / (3 * V₀)) ^ 2
  have hdisc : ∀ r, Real.sqrt 3 * V₀ < r → 0 < r ^ 2 - 3 * V₀ ^ 2 := fun r hr ↦ by
    have hsq := pow_lt_pow_left₀ hr (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have hψ_pos : ∀ r, Real.sqrt 3 * V₀ < r →
      0 < (r + Real.sqrt (r ^ 2 - 3 * V₀ ^ 2)) / (3 * V₀) := fun r hr ↦
    div_pos (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) hr) (Real.sqrt_nonneg _))
      (by positivity)
  have hψ_diff : DifferentiableAt ℝ ψ R :=
    ((differentiableAt_fun_id.add ((Real.hasDerivAt_sqrt (hdisc R hR).ne').differentiableAt.comp
      R ((differentiableAt_fun_id.pow 2).sub_const _ :
        DifferentiableAt ℝ (fun r : ℝ ↦ r ^ 2 - 3 * V₀ ^ 2) R))).div_const (3 * V₀)).pow 2
  have hV_deriv : HasDerivAt (potentialC V₀ 0) R (ψ R) := by
    refine (hasDerivAt_potentialC V₀ 0 (sq_pos_of_pos (hψ_pos R hR))).congr_deriv ?_
    set s := Real.sqrt (R ^ 2 - 3 * V₀ ^ 2); set x := (R + s) / (3 * V₀)
    have hx_eq : 3 * V₀ * x - R = s := by dsimp only [x]; field_simp [hV₀.ne']; ring
    have hsq : (3 * V₀ * x - R) ^ 2 = R ^ 2 - 3 * V₀ ^ 2 := hx_eq ▸ Real.sq_sqrt (hdisc R hR).le
    have hm : 3 * V₀ * (V₀ * (1 + 3 * x ^ 2) - 2 * R * x) = 0 := by linear_combination hsq
    have hpoly : V₀ * (1 + 3 * x ^ 2) = 2 * R * x :=
      sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_left (mul_ne_zero (by norm_num) hV₀.ne'))
    have hx0 : x ≠ 0 := (hψ_pos R hR).ne'
    change V₀ * (1 + 3 * x ^ 2) / (2 * Real.sqrt (x ^ 2)) + 2 * 0 * (3 + x ^ 2) = R
    rw [Real.sqrt_sq (hψ_pos R hR).le, hpoly]; simp only [mul_zero, zero_mul, add_zero]
    rw [mul_assoc 2 R x, mul_div_mul_left _ _ two_ne_zero, mul_div_cancel_right₀ _ hx0]
  have hsol := Variational.clairaut_legendre_solve_eq hV_deriv hψ_diff.hasDerivAt
  have hev : (fun r ↦ r * ψ r - potentialC V₀ 0 (ψ r)) =ᶠ[𝓝 R] clairautFC_V1Zero V₀ := by
    filter_upwards [isOpen_Ioi.mem_nhds hR] with r hr
    set s := Real.sqrt (r ^ 2 - 3 * V₀ ^ 2); set x := (r + s) / (3 * V₀)
    have hrpow : (r ^ 2 - 3 * V₀ ^ 2) ^ ((3 : ℝ) / 2) = (r ^ 2 - 3 * V₀ ^ 2) * s := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (hdisc r hr), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hs_sq : s ^ 2 = r ^ 2 - 3 * V₀ ^ 2 := Real.sq_sqrt (hdisc r hr).le
    have hx3 : 3 * V₀ * x = r + s := by dsimp only [x]; field_simp [hV₀.ne']
    rw [potentialC_apply, Real.sqrt_sq (hψ_pos r hr).le, clairautFC_V1Zero_apply, hrpow]
    dsimp only [ψ]; simp only [zero_mul, add_zero]
    change r * x ^ 2 - V₀ * x * (1 + x ^ 2) =
      -(1 / 3 : ℝ) * r + 2 / (27 * V₀ ^ 2) * r ^ 3 + 2 / (27 * V₀ ^ 2) * ((r ^ 2 - 3 * V₀ ^ 2) * s)
    refine mul_left_cancel₀ (a := 27 * V₀ ^ 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hV₀.ne')) ?_
    calc
      27 * V₀ ^ 2 * (r * x ^ 2 - V₀ * x * (1 + x ^ 2))
          = 3 * r * (3 * V₀ * x) ^ 2 - 9 * V₀ ^ 2 * (3 * V₀ * x) - (3 * V₀ * x) ^ 3 := by ring
      _ = 3 * r * (r + s) ^ 2 - 9 * V₀ ^ 2 * (r + s) - (r + s) ^ 3 := by rw [hx3]
      _ = 27 * V₀ ^ 2 * (-(1 / 3 : ℝ) * r + 2 / (27 * V₀ ^ 2) * r ^ 3 +
            2 / (27 * V₀ ^ 2) * ((r ^ 2 - 3 * V₀ ^ 2) * s)) := by
          rw [show 3 * r * (r + s) ^ 2 - 9 * V₀ ^ 2 * (r + s) - (r + s) ^ 3 =
              2 * r ^ 3 + 3 * r ^ 2 * s - 9 * V₀ ^ 2 * r - 9 * V₀ ^ 2 * s - s * s ^ 2 by ring,
            hs_sq]
          field_simp [hV₀.ne']; ring
  refine ⟨hsol.1.congr_of_eventuallyEq hev.symm, ?_⟩
  rw [← hev.deriv_eq, ← hev.self_of_nhds]; exact hsol.2

/-- Derivative and Clairaut ODE solution verification for `clairautFC_V0Zero`. -/
theorem hasDerivAt_clairautFC_V0Zero {V₁ : ℝ} (hV₁ : V₁ ≠ 0) (R : ℝ) :
    HasDerivAt (clairautFC_V0Zero V₁) (-3 + R / (2 * V₁)) R ∧
      potentialC 0 V₁ (deriv (clairautFC_V0Zero V₁) R) =
        R * deriv (clairautFC_V0Zero V₁) R - clairautFC_V0Zero V₁ R := by
  have hd : HasDerivAt (clairautFC_V0Zero V₁) (-3 + R / (2 * V₁)) R := by
    rw [clairautFC_V0Zero_def]
    refine ((((hasDerivAt_id R).const_mul (-3 : ℝ)).fun_add
      (((hasDerivAt_id R).fun_pow 2).div_const (4 * V₁))).add_const (8 * V₁)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hV₁]; ring)
  exact ⟨hd, by rw [hd.deriv, potentialC_apply, clairautFC_V0Zero_apply]; field_simp [hV₁]; ring⟩

/-- Derivative and Clairaut ODE solution verification for `clairautFD_V1Zero`. -/
theorem hasDerivAt_clairautFD_V1Zero {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (R : ℝ) :
    HasDerivAt (clairautFD_V1Zero V₀) (-(3 / 8 : ℝ) + R / (32 * V₀)) R ∧
      potentialD V₀ 0 (deriv (clairautFD_V1Zero V₀) R) =
        R * deriv (clairautFD_V1Zero V₀) R - clairautFD_V1Zero V₀ R := by
  have hd : HasDerivAt (clairautFD_V1Zero V₀) (-(3 / 8 : ℝ) + R / (32 * V₀)) R := by
    rw [clairautFD_V1Zero_def]
    refine ((((hasDerivAt_id R).const_mul (-(3 / 8 : ℝ))).fun_add
      (((hasDerivAt_id R).fun_pow 2).div_const (64 * V₀))).add_const
      ((5 / 4 : ℝ) * V₀)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hV₀]; ring)
  exact ⟨hd, by rw [hd.deriv, potentialD_apply, clairautFD_V1Zero_apply]; field_simp [hV₀]; ring⟩

/-! ### 3. Quadratic Killing Tensors, Potential Pairs, and Conservation Laws -/

private noncomputable def basisBilin2 (i j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)
@[simp] private theorem basisBilin2_apply (i j : Fin 2) (u v : Fin 2 → ℝ) :
    basisBilin2 i j u v = u i * v j := rfl

private noncomputable def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
@[simp] private theorem proj2_apply (i : Fin 2) (x : Fin 2 → ℝ) : proj2 i x = x i := rfl

private theorem sqrt_even_odd {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ 2 = x ∧ Real.sqrt x ^ 3 = x * Real.sqrt x ∧ Real.sqrt x ^ 4 = x ^ 2 := by
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  exact ⟨h2, by rw [pow_succ, h2, mul_comm], by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]⟩

private theorem hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    ((hasDerivAt_inv hx).comp_hasFDerivAt x hg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hf.mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (g y)).symm)).congr_fderiv ?_
  ext w; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private theorem inverse_fderiv_eq {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    {U : (Fin 2 → ℝ) → ℝ} {d₀ d₁ : ℝ} (hU : HasFDerivAt U (d₀ • proj2 0 + d₁ • proj2 1) q) :
    (hybridMinisuperspaceMetric q).inverse (fderiv ℝ U q) =
      ![1 / 12 * d₀ - q 1 / (6 * q 0) * d₁,
        -(q 1 / (6 * q 0)) * d₀ + q 1 * (1 + q 1) / (3 * q 0 ^ 2) * d₁] := by
  ext i; rw [hybridMinisuperspaceMetric_inverse_apply hq, hU.fderiv]
  fin_cases i <;>
    simp [Fin.sum_univ_two, hybridMinisuperspaceInvMatrix_def, proj2_apply, Pi.single_apply] <;>
    ring

private noncomputable def hybridChristoffelCLM (q : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (LinearMap.mk₂ ℝ (fun u v ↦ ![0, (u 0 * v 1 + u 1 * v 0) / q 0 - (u 1 * v 1) / (2 * q 1)])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp; ring)).toContinuousBilinearMap

private theorem christoffelSecondKind_hybridMinisuperspaceMetric {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) (u v : Fin 2 → ℝ) :
    TauCeti.Manifold.christoffelSecondKind hybridMinisuperspaceMetric q u v =
      ![0, (u 0 * v 1 + u 1 * v 0) / q 0 - (u 1 * v 1) / (2 * q 1)] := by
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  have hg_fderiv : HasFDerivAt hybridMinisuperspaceMetric
      (((12 : ℝ) • proj2 1).smulRight (basisBilin2 0 0) +
        ((6 : ℝ) • proj2 0).smulRight (basisBilin2 0 1 + basisBilin2 1 0) +
        (((6 * q 0 / q 1) • proj2 0 + (-3 * q 0 ^ 2 / q 1 ^ 2) • proj2 1)).smulRight
          (basisBilin2 1 1)) q := by
    have hc00 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 12 * (1 + y 1)) ((12 : ℝ) • proj2 1) q := by
      simpa using ((proj2 1).hasFDerivAt.const_add 1).const_mul (12 : ℝ)
    have hc01 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 6 * y 0) ((6 : ℝ) • proj2 0) q :=
      (proj2 0).hasFDerivAt.const_mul (6 : ℝ)
    have hnum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 3 * y 0 ^ 2) ((6 * q 0) • proj2 0) q :=
      (((proj2 0).hasFDerivAt.pow 2).const_mul 3).congr_fderiv
        (by ext w; simp [proj2_apply]; ring)
    have hc11 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 3 * y 0 ^ 2 / y 1)
        ((6 * q 0 / q 1) • proj2 0 + (-3 * q 0 ^ 2 / q 1 ^ 2) • proj2 1) q := by
      refine (hasFDerivAt_div hnum (proj2 1).hasFDerivAt hφ0.ne').congr_fderiv ?_
      ext w; simp only [sub_apply, add_apply, smul_apply, proj2_apply, smul_eq_mul]
      field_simp [hφ0.ne']; ring
    refine (((hc00.smul_const (basisBilin2 0 0)).add
        (hc01.smul_const (basisBilin2 0 1 + basisBilin2 1 0))).add
        (hc11.smul_const (basisBilin2 1 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    ext a b; simp [hybridMinisuperspaceMetric_apply]; ring
  have hA : hybridChristoffelCLM q =
      TauCeti.Manifold.christoffelSecondKind hybridMinisuperspaceMetric q := by
    refine eq_christoffelSecondKind_of_fderiv_apply_eq
      (hybridMinisuperspaceMetric_isSymm q) (hybridMinisuperspaceMetric_nondegenerate hq)
      (fun a b ↦ by
        ext i; fin_cases i <;>
          simp [hybridChristoffelCLM, LinearMap.toContinuousBilinearMap_apply]; ring)
      fun a b c ↦ ?_
    rw [hg_fderiv.fderiv]
    simp only [hybridMinisuperspaceMetric_apply, hybridChristoffelCLM,
      LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, add_apply, smulRight_apply,
      smul_apply, proj2_apply, basisBilin2_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [ha0.ne', hφ0.ne']; ring
  rw [← hA]; rfl

/-- Quadratic Killing tensor `K_A` corresponding to `Eq. (26)`: `K_A(v, v) = a^4 / φ * v_1^2`. -/
noncomputable def killingTensorA (q : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' !![0, 0; 0, (q 0) ^ 4 / q 1]).toContinuousBilinearMap
theorem killingTensorA_def (q : Fin 2 → ℝ) : killingTensorA q =
    (Matrix.toBilin' !![0, 0; 0, (q 0) ^ 4 / q 1]).toContinuousBilinearMap := by rfl
@[simp] theorem killingTensorA_apply (q u v : Fin 2 → ℝ) :
    killingTensorA q u v = (q 0) ^ 4 / q 1 * (u 1 * v 1) := by
  simp [killingTensorA, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- Scalar Killing potential `f_A = 0` for `potentialA` (`Eq. (26)`). -/
def killingPotentialA (_q : Fin 2 → ℝ) : ℝ := 0
theorem killingPotentialA_def : killingPotentialA = fun _ ↦ (0 : ℝ) := by rfl
@[simp] theorem killingPotentialA_apply (q : Fin 2 → ℝ) : killingPotentialA q = 0 := by rfl

/-- Conserved quantity `Φ_A = a^4 / φ * φ'^2` (`Eq. (26)`). -/
noncomputable def conservedPhiA (q v : Fin 2 → ℝ) : ℝ := (q 0) ^ 4 / q 1 * (v 1) ^ 2
theorem conservedPhiA_def : conservedPhiA = fun q v ↦ (q 0) ^ 4 / q 1 * (v 1) ^ 2 := by rfl
@[simp] theorem conservedPhiA_apply (q v : Fin 2 → ℝ) :
    conservedPhiA q v = (q 0) ^ 4 / q 1 * (v 1) ^ 2 := by rfl

/-- `conservedPhiA` equals `Variational.quadraticCharge killingTensorA killingPotentialA`. -/
theorem conservedPhiA_eq_quadraticCharge (q v : Fin 2 → ℝ) :
    conservedPhiA q v = Variational.quadraticCharge killingTensorA killingPotentialA q v := by
  simp only [conservedPhiA_apply, Variational.quadraticCharge_apply, killingTensorA_apply,
    killingPotentialA_apply]; ring

/-- Quadratic Killing tensor `K_B` corresponding to `Eq. (27)`: `K_B(v, v) = 6 v_0^2`. -/
noncomputable def killingTensorB (_q : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' !![(6 : ℝ), 0; 0, 0]).toContinuousBilinearMap
theorem killingTensorB_def (q : Fin 2 → ℝ) :
    killingTensorB q = (Matrix.toBilin' !![(6 : ℝ), 0; 0, 0]).toContinuousBilinearMap := by rfl
@[simp] theorem killingTensorB_apply (q u v : Fin 2 → ℝ) :
    killingTensorB q u v = 6 * (u 0 * v 0) := by
  simp [killingTensorB, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- Scalar Killing potential `f_B = V₀ a^4` for `potentialB` (`Eq. (27)`). -/
def killingPotentialB (V₀ : ℝ) (q : Fin 2 → ℝ) : ℝ := V₀ * (q 0) ^ 4
theorem killingPotentialB_def (V₀ : ℝ) : killingPotentialB V₀ = fun q ↦ V₀ * (q 0) ^ 4 := by rfl
@[simp] theorem killingPotentialB_apply (V₀ : ℝ) (q : Fin 2 → ℝ) :
    killingPotentialB V₀ q = V₀ * (q 0) ^ 4 := by rfl

/-- Conserved quantity `Φ_B = 6 a'^2 - V₀ a^4` (`Eq. (27)`). -/
def conservedPhiB (V₀ : ℝ) (q v : Fin 2 → ℝ) : ℝ := 6 * (v 0) ^ 2 - V₀ * (q 0) ^ 4
theorem conservedPhiB_def (V₀ : ℝ) :
    conservedPhiB V₀ = fun q v ↦ 6 * (v 0) ^ 2 - V₀ * (q 0) ^ 4 := by rfl
@[simp] theorem conservedPhiB_apply (V₀ : ℝ) (q v : Fin 2 → ℝ) :
    conservedPhiB V₀ q v = 6 * (v 0) ^ 2 - V₀ * (q 0) ^ 4 := by rfl

/-- `conservedPhiB` equals `Variational.quadraticCharge killingTensorB (killingPotentialB V₀)`. -/
theorem conservedPhiB_eq_quadraticCharge (V₀ : ℝ) (q v : Fin 2 → ℝ) :
    conservedPhiB V₀ q v =
      Variational.quadraticCharge killingTensorB (killingPotentialB V₀) q v := by
  simp only [conservedPhiB_apply, Variational.quadraticCharge_apply, killingTensorB_apply,
    killingPotentialB_apply]; ring

/-- Quadratic Killing tensor `K_C` corresponding to `Eq. (28)`. -/
noncomputable def killingTensorC (q : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' !![-36 * Real.sqrt (q 1), -9 * q 0 / Real.sqrt (q 1);
    -9 * q 0 / Real.sqrt (q 1), 0]).toContinuousBilinearMap
theorem killingTensorC_def (q : Fin 2 → ℝ) :
    killingTensorC q = (Matrix.toBilin' !![-36 * Real.sqrt (q 1), -9 * q 0 / Real.sqrt (q 1);
      -9 * q 0 / Real.sqrt (q 1), 0]).toContinuousBilinearMap := by rfl
@[simp] theorem killingTensorC_apply (q u v : Fin 2 → ℝ) :
    killingTensorC q u v = -36 * Real.sqrt (q 1) * (u 0 * v 0) -
      9 * q 0 / Real.sqrt (q 1) * (u 0 * v 1 + u 1 * v 0) := by
  simp [killingTensorC, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- Scalar Killing potential `f_C` for `potentialC` (`Eq. (28)`). -/
noncomputable def killingPotentialC (V₀ V₁ : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  -(3 / 4 : ℝ) * (q 0) ^ 4 *
    (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1))
theorem killingPotentialC_def (V₀ V₁ : ℝ) : killingPotentialC V₀ V₁ = fun q ↦
    -(3 / 4 : ℝ) * (q 0) ^ 4 *
      (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1)) := by rfl
@[simp] theorem killingPotentialC_apply (V₀ V₁ : ℝ) (q : Fin 2 → ℝ) :
    killingPotentialC V₀ V₁ q = -(3 / 4 : ℝ) * (q 0) ^ 4 *
      (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1)) := by rfl

/-- Conserved quantity `Φ_C` (`Eq. (28)`). -/
noncomputable def conservedPhiC (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) : ℝ :=
  -(18 / Real.sqrt (q 1)) * (2 * q 1 * (v 0) ^ 2 + q 0 * v 0 * v 1) +
    (3 / 4 : ℝ) * (q 0) ^ 4 *
      (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1))
theorem conservedPhiC_def (V₀ V₁ : ℝ) : conservedPhiC V₀ V₁ = fun q v ↦
    -(18 / Real.sqrt (q 1)) * (2 * q 1 * (v 0) ^ 2 + q 0 * v 0 * v 1) +
      (3 / 4 : ℝ) * (q 0) ^ 4 *
        (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1)) := by rfl
@[simp] theorem conservedPhiC_apply (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) :
    conservedPhiC V₀ V₁ q v =
      -(18 / Real.sqrt (q 1)) * (2 * q 1 * (v 0) ^ 2 + q 0 * v 0 * v 1) +
        (3 / 4 : ℝ) * (q 0) ^ 4 *
          (V₀ * (1 + 6 * q 1 + (q 1) ^ 2) + 16 * V₁ * Real.sqrt (q 1) * (1 + q 1)) := by rfl

/-- On `hybridDomain`, `conservedPhiC` equals
`Variational.quadraticCharge killingTensorC (killingPotentialC V₀ V₁)`. -/
theorem conservedPhiC_eq_quadraticCharge (V₀ V₁ : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (v : Fin 2 → ℝ) :
    conservedPhiC V₀ V₁ q v =
      Variational.quadraticCharge killingTensorC (killingPotentialC V₀ V₁) q v := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  simp only [conservedPhiC_apply, Variational.quadraticCharge_apply, killingTensorC_apply,
    killingPotentialC_apply]
  field_simp [(Real.sqrt_pos.mpr hφ0).ne']; ring_nf; simp only [Real.sq_sqrt hφ0.le]

/-- Quadratic Killing tensor `K_D` corresponding to `Eq. (29)`. -/
noncomputable def killingTensorD (q : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (Matrix.toBilin' !![0, (q 0) ^ 2 / (2 * Real.sqrt (q 1));
    (q 0) ^ 2 / (2 * Real.sqrt (q 1)), 0]).toContinuousBilinearMap
theorem killingTensorD_def (q : Fin 2 → ℝ) :
    killingTensorD q = (Matrix.toBilin' !![0, (q 0) ^ 2 / (2 * Real.sqrt (q 1));
      (q 0) ^ 2 / (2 * Real.sqrt (q 1)), 0]).toContinuousBilinearMap := by rfl
@[simp] theorem killingTensorD_apply (q u v : Fin 2 → ℝ) :
    killingTensorD q u v = (q 0) ^ 2 / (2 * Real.sqrt (q 1)) * (u 0 * v 1 + u 1 * v 0) := by
  simp [killingTensorD, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring

/-- Scalar Killing potential `f_D` for `potentialD` (`Eq. (29)` with `a^5` restored in `V₀`). -/
noncomputable def killingPotentialD (V₀ V₁ : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
    V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1)
theorem killingPotentialD_def (V₀ V₁ : ℝ) : killingPotentialD V₀ V₁ = fun q ↦
    (2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
      V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1) := by rfl
@[simp] theorem killingPotentialD_apply (V₀ V₁ : ℝ) (q : Fin 2 → ℝ) :
    killingPotentialD V₀ V₁ q = (2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
      V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1) := by rfl

/-- Conserved quantity `Φ_D` (`Eq. (29)` with `a^5` restored in the `V₀` term). -/
noncomputable def conservedPhiD (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) : ℝ :=
  (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
    ((2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
      V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1))
theorem conservedPhiD_def (V₀ V₁ : ℝ) : conservedPhiD V₀ V₁ = fun q v ↦
    (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
      ((2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
        V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1)) := by rfl
@[simp] theorem conservedPhiD_apply (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) :
    conservedPhiD V₀ V₁ q v = (q 0) ^ 2 / Real.sqrt (q 1) * (v 0 * v 1) -
      ((2 / 3 : ℝ) * V₀ * (q 0) ^ 5 * Real.sqrt (q 1) * (1 + 2 * q 1) +
        V₁ / 6 * (q 0) ^ 5 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1)) := by rfl

/-- `conservedPhiD` equals `Variational.quadraticCharge` for `killingTensorD`. -/
theorem conservedPhiD_eq_quadraticCharge (V₀ V₁ : ℝ) (q v : Fin 2 → ℝ) :
    conservedPhiD V₀ V₁ q v =
      Variational.quadraticCharge killingTensorD (killingPotentialD V₀ V₁) q v := by
  simp only [conservedPhiD_apply, Variational.quadraticCharge_apply, killingTensorD_apply,
    killingPotentialD_apply]; ring

private theorem hasFDerivAt_killingTensorA {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    HasFDerivAt killingTensorA
      (((4 * q 0 ^ 3 / q 1) • proj2 0 + (-(q 0 ^ 4 / q 1 ^ 2)) • proj2 1).smulRight
        (basisBilin2 1 1)) q := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  have hnum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 4) ((4 * q 0 ^ 3) • proj2 0) q :=
    ((proj2 0).hasFDerivAt.pow 4).congr_fderiv (by ext w; simp [proj2_apply])
  have hdiv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 4 / y 1)
      ((4 * q 0 ^ 3 / q 1) • proj2 0 + (-(q 0 ^ 4 / q 1 ^ 2)) • proj2 1) q := by
    refine (hasFDerivAt_div hnum (proj2 1).hasFDerivAt hφ0.ne').congr_fderiv ?_
    ext w; simp only [sub_apply, add_apply, smul_apply, proj2_apply, smul_eq_mul]
    field_simp [hφ0.ne']; ring
  refine (hdiv.smul_const (basisBilin2 1 1)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  ext u v; simp [killingTensorA_apply, basisBilin2_apply]

private theorem hasFDerivAt_killingTensorC {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    HasFDerivAt killingTensorC
      (((-18 / Real.sqrt (q 1)) • proj2 1).smulRight (basisBilin2 0 0) +
        ((-9 / Real.sqrt (q 1)) • proj2 0 +
          (9 * q 0 / (2 * q 1 * Real.sqrt (q 1))) • proj2 1).smulRight
          (basisBilin2 0 1 + basisBilin2 1 0)) q := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  have hsq_ne : Real.sqrt (q 1) ≠ 0 := (Real.sqrt_pos.mpr hφ0).ne'
  have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 1))
      ((1 / (2 * Real.sqrt (q 1))) • proj2 1) q :=
    (Real.hasDerivAt_sqrt hφ0.ne').comp_hasFDerivAt q (proj2 1).hasFDerivAt
  have ha00 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -36 * Real.sqrt (y 1))
      ((-18 / Real.sqrt (q 1)) • proj2 1) q :=
    (hsq.const_mul (-36 : ℝ)).congr_fderiv
      (by ext w; simp only [smul_apply, proj2_apply, smul_eq_mul]; field_simp [hsq_ne]; ring)
  have ha01 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -9 * y 0 / Real.sqrt (y 1))
      ((-9 / Real.sqrt (q 1)) • proj2 0 +
        (9 * q 0 / (2 * q 1 * Real.sqrt (q 1))) • proj2 1) q := by
    refine (hasFDerivAt_div ((proj2 0).hasFDerivAt.const_mul (-9 : ℝ)) hsq hsq_ne).congr_fderiv ?_
    ext w; simp only [sub_apply, add_apply, smul_apply, proj2_apply, smul_eq_mul]
    field_simp [hφ0.ne', hsq_ne]; ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring
  refine ((ha00.smul_const (basisBilin2 0 0)).add
    (ha01.smul_const (basisBilin2 0 1 + basisBilin2 1 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  ext u v; simp [killingTensorC_apply, basisBilin2_apply]; ring

private theorem hasFDerivAt_killingTensorD {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    HasFDerivAt killingTensorD
      (((q 0 / Real.sqrt (q 1)) • proj2 0 +
        (-(q 0 ^ 2 / (4 * q 1 * Real.sqrt (q 1)))) • proj2 1).smulRight
        (basisBilin2 0 1 + basisBilin2 1 0)) q := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  have hsq_ne : Real.sqrt (q 1) ≠ 0 := (Real.sqrt_pos.mpr hφ0).ne'
  have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * Real.sqrt (y 1))
      ((1 / Real.sqrt (q 1)) • proj2 1) q :=
    (((Real.hasDerivAt_sqrt hφ0.ne').comp_hasFDerivAt q (proj2 1).hasFDerivAt).const_mul
      2).congr_fderiv (by ext w; simp only [smul_apply, proj2_apply, smul_eq_mul]; ring)
  have hnum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) ((2 * q 0) • proj2 0) q :=
    ((proj2 0).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [proj2_apply])
  have hdiv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 / (2 * Real.sqrt (y 1)))
      ((q 0 / Real.sqrt (q 1)) • proj2 0 +
        (-(q 0 ^ 2 / (4 * q 1 * Real.sqrt (q 1)))) • proj2 1) q := by
    refine (hasFDerivAt_div hnum hsq (mul_ne_zero two_ne_zero hsq_ne)).congr_fderiv ?_
    ext w; simp only [sub_apply, add_apply, smul_apply, proj2_apply, smul_eq_mul]
    field_simp [hφ0.ne', hsq_ne]; ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring
  refine (hdiv.smul_const (basisBilin2 0 1 + basisBilin2 1 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  ext u v; simp [killingTensorD_apply, basisBilin2_apply]; ring

private theorem isQuadraticKillingTensorOn_hybrid
    {K : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hsym : ∀ q, (K q).toBilinForm.IsSymm)
    (hres : ∀ q ∈ hybridDomain, ∀ v, fderiv ℝ K q v v v -
      2 * K q ![0, (v 0 * v 1 + v 1 * v 0) / q 0 - v 1 * v 1 / (2 * q 1)] v = 0) :
    Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric K hybridDomain := by
  rw [Variational.isQuadraticKillingTensorOn_iff]; intro q hq
  refine ⟨hsym q, fun v ↦ ?_⟩
  rw [Variational.quadraticKillingResidual_eq_of_isSymm (hsym q),
    christoffelSecondKind_hybridMinisuperspaceMetric hq]
  exact hres q hq v

/-- `killingTensorA` is a quadratic Killing tensor for `hybridMinisuperspaceMetric`. -/
theorem isQuadraticKillingTensorOn_killingTensorA :
    Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric killingTensorA
      hybridDomain :=
  isQuadraticKillingTensorOn_hybrid
    (fun _ ↦ isSymm_toBilinForm_iff.2 fun _ _ ↦ by simp only [killingTensorA_apply]; ring)
    fun q hq v ↦ by
      rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
      rw [(hasFDerivAt_killingTensorA hq).fderiv]
      simp only [smulRight_apply, add_apply, smul_apply, proj2_apply, basisBilin2_apply,
        killingTensorA_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [ha0.ne', hφ0.ne']; ring

/-- `killingTensorB` is a quadratic Killing tensor for `hybridMinisuperspaceMetric`. -/
theorem isQuadraticKillingTensorOn_killingTensorB :
    Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric killingTensorB
      hybridDomain :=
  isQuadraticKillingTensorOn_hybrid
    (fun _ ↦ isSymm_toBilinForm_iff.2 fun _ _ ↦ by simp only [killingTensorB_apply]; ring)
    fun q _ v ↦ by
      rw [show killingTensorB = fun _ ↦ killingTensorB q from rfl, fderiv_const_apply]
      simp [killingTensorB_apply]

/-- `killingTensorC` is a quadratic Killing tensor for `hybridMinisuperspaceMetric`. -/
theorem isQuadraticKillingTensorOn_killingTensorC :
    Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric killingTensorC
      hybridDomain :=
  isQuadraticKillingTensorOn_hybrid
    (fun _ ↦ isSymm_toBilinForm_iff.2 fun _ _ ↦ by simp only [killingTensorC_apply]; ring)
    fun q hq v ↦ by
      rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
      rw [(hasFDerivAt_killingTensorC hq).fderiv]
      simp only [add_apply, smulRight_apply, smul_apply, proj2_apply, basisBilin2_apply,
        killingTensorC_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [ha0.ne', hφ0.ne', (Real.sqrt_pos.mpr hφ0).ne']; ring_nf

/-- `killingTensorD` is a quadratic Killing tensor for `hybridMinisuperspaceMetric`. -/
theorem isQuadraticKillingTensorOn_killingTensorD :
    Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric killingTensorD
      hybridDomain :=
  isQuadraticKillingTensorOn_hybrid
    (fun _ ↦ isSymm_toBilinForm_iff.2 fun _ _ ↦ by simp only [killingTensorD_apply]; ring)
    fun q hq v ↦ by
      rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
      rw [(hasFDerivAt_killingTensorD hq).fderiv]
      simp only [smulRight_apply, add_apply, smul_apply, proj2_apply, basisBilin2_apply,
        killingTensorD_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [ha0.ne', hφ0.ne', (Real.sqrt_pos.mpr hφ0).ne']; ring_nf

private theorem hasFDerivAt_hybridEffPotential {V : ℝ → ℝ} {V' : ℝ} {q : Fin 2 → ℝ}
    (hV : HasDerivAt V V' (q 1)) :
    HasFDerivAt (hybridEffPotential V)
      ((-4 * q 0 ^ 3 * V (q 1)) • proj2 0 + (-(q 0 ^ 4 * V')) • proj2 1) q := by
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -(y 0 ^ 4)) ((-4 * q 0 ^ 3) • proj2 0) q := by
    refine ((proj2 0).hasFDerivAt.pow 4).neg.congr_fderiv ?_; ext w; simp [proj2_apply]
  refine ((h1.mul (hV.comp_hasFDerivAt q (proj2 1).hasFDerivAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [hybridEffPotential_apply]; rfl)).congr_fderiv ?_
  ext w; simp [proj2_apply]; ring

private theorem hasFDerivAt_killingPotentialC (V₀ V₁ : ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) :
    HasFDerivAt (killingPotentialC V₀ V₁)
      ((-3 * q 0 ^ 3 * (V₀ * (1 + 6 * q 1 + q 1 ^ 2) +
          16 * V₁ * Real.sqrt (q 1) * (1 + q 1))) • proj2 0 +
        (-(3 / 4 : ℝ) * q 0 ^ 4 *
          (2 * V₀ * (3 + q 1) + 8 * V₁ * (1 + 3 * q 1) / Real.sqrt (q 1))) • proj2 1) q := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  have hsq_ne : Real.sqrt (q 1) ≠ 0 := (Real.sqrt_pos.mpr hφ0).ne'
  have ha : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -(3 / 4 : ℝ) * y 0 ^ 4)
      ((-3 * q 0 ^ 3) • proj2 0) q := by
    refine (((proj2 0).hasFDerivAt.pow 4).const_mul (-(3 / 4 : ℝ))).congr_fderiv ?_
    ext w; simp [proj2_apply]; ring
  have hg : HasDerivAt (fun φ : ℝ ↦ V₀ * (1 + 6 * φ + φ ^ 2) + 16 * V₁ * Real.sqrt φ * (1 + φ))
      (2 * V₀ * (3 + q 1) + 8 * V₁ * (1 + 3 * q 1) / Real.sqrt (q 1)) (q 1) := by
    have h1 := ((((hasDerivAt_id (q 1)).const_mul 6).const_add 1).fun_add
      ((hasDerivAt_id (q 1)).fun_pow 2)).const_mul V₀
    have h2 := ((Real.hasDerivAt_sqrt hφ0.ne').const_mul (16 * V₁)).fun_mul
      ((hasDerivAt_id (q 1)).const_add 1)
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hsq_ne]
    ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring
  refine ((ha.mul (hg.comp_hasFDerivAt q (proj2 1).hasFDerivAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [killingPotentialC_apply]; rfl)).congr_fderiv ?_
  ext w; simp [proj2_apply]; ring

private theorem hasFDerivAt_killingPotentialD (V₀ V₁ : ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) :
    HasFDerivAt (killingPotentialD V₀ V₁)
      ((5 * q 0 ^ 4 * ((2 / 3 : ℝ) * V₀ * Real.sqrt (q 1) * (1 + 2 * q 1) +
          V₁ / 6 * (1 + 8 * q 1 * (1 + q 1)) / Real.sqrt (1 + q 1))) • proj2 0 +
        (q 0 ^ 5 * (V₀ * (1 + 6 * q 1) / (3 * Real.sqrt (q 1)) +
          V₁ * (15 + 40 * q 1 + 24 * q 1 ^ 2) /
            (12 * (1 + q 1) * Real.sqrt (1 + q 1)))) • proj2 1) q := by
  have hφ0 : 0 < q 1 := ((mem_hybridDomain_iff q).1 hq).2
  have h1p : 0 < 1 + q 1 := by linarith
  have hsq1 : Real.sqrt (q 1) ≠ 0 := (Real.sqrt_pos.mpr hφ0).ne'
  have hsq2 : Real.sqrt (1 + q 1) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have ha5 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 5) ((5 * q 0 ^ 4) • proj2 0) q := by
    refine ((proj2 0).hasFDerivAt.pow 5).congr_fderiv ?_; ext w; simp [proj2_apply]
  have hg1 : HasDerivAt (fun φ : ℝ ↦ (2 / 3 : ℝ) * V₀ * Real.sqrt φ * (1 + 2 * φ))
      (V₀ * (1 + 6 * q 1) / (3 * Real.sqrt (q 1))) (q 1) := by
    refine (((Real.hasDerivAt_sqrt hφ0.ne').const_mul ((2 / 3 : ℝ) * V₀)).fun_mul
      (((hasDerivAt_id (q 1)).const_mul 2).const_add 1)).congr_deriv ?_
    simp only [id_eq]; field_simp [hsq1]; ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring
  have hg2 : HasDerivAt (fun φ : ℝ ↦ V₁ / 6 * (1 + 8 * φ * (1 + φ)) / Real.sqrt (1 + φ))
      (V₁ * (15 + 40 * q 1 + 24 * q 1 ^ 2) / (12 * (1 + q 1) * Real.sqrt (1 + q 1))) (q 1) := by
    have hnum := ((((hasDerivAt_id (q 1)).const_mul 8).fun_mul
      ((hasDerivAt_id (q 1)).const_add 1)).const_add 1).const_mul (V₁ / 6)
    have hden := (Real.hasDerivAt_sqrt h1p.ne').comp (q 1) ((hasDerivAt_id (q 1)).const_add 1)
    refine (hnum.fun_div hden hsq2).congr_deriv ?_
    dsimp only [Function.comp_def]; simp only [id_eq]
    field_simp [hsq2, h1p.ne']; ring_nf; simp only [Real.sq_sqrt h1p.le]; ring
  refine ((ha5.mul
      ((hg1.fun_add hg2).comp_hasFDerivAt q (proj2 1).hasFDerivAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [killingPotentialD_apply]; ring)).congr_fderiv ?_
  ext w; simp [proj2_apply]; ring

/-- Killing potential pair property for `(potentialA, killingTensorA, killingPotentialA)`. -/
theorem isKillingPotentialPairOn_killingTensorA (V₀ : ℝ) :
    Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric killingTensorA
      (hybridEffPotential (potentialA V₀)) killingPotentialA hybridDomain := by
  rw [Variational.isKillingPotentialPairOn_iff]; intro q hq v
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  rw [inverse_fderiv_eq hq (hasFDerivAt_hybridEffPotential (hasDerivAt_potentialA V₀ (q 1))),
    killingPotentialA_def, fderiv_const_apply]
  simp only [killingTensorA_apply, potentialA_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_apply]
  field_simp [ha0.ne', hφ0.ne']; ring

/-- Killing potential pair property for `(potentialB, killingTensorB, killingPotentialB)`. -/
theorem isKillingPotentialPairOn_killingTensorB (V₀ V₁ : ℝ) :
    Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric killingTensorB
      (hybridEffPotential (potentialB V₀ V₁)) (killingPotentialB V₀) hybridDomain := by
  rw [Variational.isKillingPotentialPairOn_iff]; intro q hq v
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  have hf : HasFDerivAt (killingPotentialB V₀) ((4 * V₀ * q 0 ^ 3) • proj2 0) q := by
    refine ((((proj2 0).hasFDerivAt.pow 4).const_mul V₀).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (killingPotentialB_apply V₀ y).symm)).congr_fderiv ?_
    ext w; simp [proj2_apply]; ring
  rw [inverse_fderiv_eq hq (hasFDerivAt_hybridEffPotential (hasDerivAt_potentialB V₀ V₁ (q 1))),
    hf.fderiv]
  simp only [killingTensorB_apply, potentialB_apply, smul_apply, proj2_apply, smul_eq_mul,
    Matrix.cons_val_zero]
  field_simp [ha0.ne', hφ0.ne']; ring

/-- Killing potential pair property for `(potentialC, killingTensorC, killingPotentialC)`. -/
theorem isKillingPotentialPairOn_killingTensorC (V₀ V₁ : ℝ) :
    Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric killingTensorC
      (hybridEffPotential (potentialC V₀ V₁)) (killingPotentialC V₀ V₁) hybridDomain := by
  rw [Variational.isKillingPotentialPairOn_iff]; intro q hq v
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  have hsq := sqrt_even_odd hφ0.le
  rw [inverse_fderiv_eq hq (hasFDerivAt_hybridEffPotential (hasDerivAt_potentialC V₀ V₁ hφ0)),
    (hasFDerivAt_killingPotentialC V₀ V₁ hq).fderiv]
  simp only [killingTensorC_apply, potentialC_apply, add_apply, smul_apply, proj2_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha0.ne', hφ0.ne', (Real.sqrt_pos.mpr hφ0).ne']
  ring_nf; simp only [hsq.1, hsq.2.1, hsq.2.2]; ring

/-- Killing potential pair property for `(potentialD, killingTensorD, killingPotentialD)`. -/
theorem isKillingPotentialPairOn_killingTensorD (V₀ V₁ : ℝ) :
    Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric killingTensorD
      (hybridEffPotential (potentialD V₀ V₁)) (killingPotentialD V₀ V₁) hybridDomain := by
  rw [Variational.isKillingPotentialPairOn_iff]; intro q hq v
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  have h1p : 0 < 1 + q 1 := by linarith
  have hsq := sqrt_even_odd hφ0.le
  rw [inverse_fderiv_eq hq (hasFDerivAt_hybridEffPotential (hasDerivAt_potentialD V₀ V₁ hφ0)),
    (hasFDerivAt_killingPotentialD V₀ V₁ hq).fderiv]
  simp only [killingTensorD_apply, potentialD_apply, add_apply, smul_apply, proj2_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_div hφ0.le]
  field_simp [ha0.ne', hφ0.ne', h1p.ne', (Real.sqrt_pos.mpr hφ0).ne',
    (Real.sqrt_pos.mpr h1p).ne']
  ring_nf; simp only [hsq.1, hsq.2.1]; ring

private theorem hybridGaugeLagrangian_eq_naturalLagrangian (V : ℝ → ℝ) :
    hybridGaugeLagrangian V =
      Variational.naturalLagrangian hybridMinisuperspaceMetric (hybridEffPotential V) := by
  funext x
  rw [hybridGaugeLagrangian_apply, Variational.naturalLagrangian_apply,
    TauCeti.kineticLagrangian_apply]

private theorem differentiableAt_hybridMinisuperspaceMetric {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) : DifferentiableAt ℝ hybridMinisuperspaceMetric q :=
  (contDiffOn_hybridMinisuperspaceMetric.differentiableOn (by simp) q hq).differentiableAt
    (isOpen_hybridDomain.mem_nhds hq)

private theorem diff_hyb_A (V₀ : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    DifferentiableAt ℝ (hybridEffPotential (potentialA V₀)) q ∧
      DifferentiableAt ℝ killingTensorA q ∧ DifferentiableAt ℝ killingPotentialA q :=
  ⟨(hasFDerivAt_hybridEffPotential (hasDerivAt_potentialA V₀ (q 1))).differentiableAt,
    (hasFDerivAt_killingTensorA hq).differentiableAt,
    by rw [killingPotentialA_def]; exact differentiableAt_const 0⟩

private theorem diff_hyb_B (V₀ V₁ : ℝ) {q : Fin 2 → ℝ} (_hq : q ∈ hybridDomain) :
    DifferentiableAt ℝ (hybridEffPotential (potentialB V₀ V₁)) q ∧
      DifferentiableAt ℝ killingTensorB q ∧ DifferentiableAt ℝ (killingPotentialB V₀) q :=
  ⟨(hasFDerivAt_hybridEffPotential (hasDerivAt_potentialB V₀ V₁ (q 1))).differentiableAt,
    by rw [show killingTensorB = fun _ ↦ killingTensorB 0 from rfl]; exact differentiableAt_const _,
    by rw [killingPotentialB_def]; exact ((proj2 0).differentiableAt.pow 4).const_mul V₀⟩

private theorem diff_hyb_C (V₀ V₁ : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    DifferentiableAt ℝ (hybridEffPotential (potentialC V₀ V₁)) q ∧
      DifferentiableAt ℝ killingTensorC q ∧ DifferentiableAt ℝ (killingPotentialC V₀ V₁) q :=
  ⟨(hasFDerivAt_hybridEffPotential
      (hasDerivAt_potentialC V₀ V₁ ((mem_hybridDomain_iff q).1 hq).2)).differentiableAt,
    (hasFDerivAt_killingTensorC hq).differentiableAt,
    (hasFDerivAt_killingPotentialC V₀ V₁ hq).differentiableAt⟩

private theorem diff_hyb_D (V₀ V₁ : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) :
    DifferentiableAt ℝ (hybridEffPotential (potentialD V₀ V₁)) q ∧
      DifferentiableAt ℝ killingTensorD q ∧ DifferentiableAt ℝ (killingPotentialD V₀ V₁) q :=
  ⟨(hasFDerivAt_hybridEffPotential
      (hasDerivAt_potentialD V₀ V₁ ((mem_hybridDomain_iff q).1 hq).2)).differentiableAt,
    (hasFDerivAt_killingTensorD hq).differentiableAt,
    (hasFDerivAt_killingPotentialD V₀ V₁ hq).differentiableAt⟩

private theorem conservedPhi_eq_of_killing_aux {V : ℝ → ℝ}
    {K : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} {f : (Fin 2 → ℝ) → ℝ}
    {q v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hq_mem : ∀ r ∈ I, q r ∈ hybridDomain)
    (hdiff : ∀ y ∈ hybridDomain, DifferentiableAt ℝ (hybridEffPotential V) y ∧
      DifferentiableAt ℝ K y ∧ DifferentiableAt ℝ f y)
    (hEL : ∀ r ∈ I, Variational.IsTimeDepEulerLagrange
      (fun x : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ hybridGaugeLagrangian V x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r)
    (hKill : Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric K hybridDomain)
    (hPair : Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric K
      (hybridEffPotential V) f hybridDomain)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Variational.quadraticCharge K f (q s) (v s) = Variational.quadraticCharge K f (q t) (v t) :=
  Variational.quadraticCharge_eq_of_killing hI
    (fun _ _ ↦ Eventually.of_forall hybridMinisuperspaceMetric_isSymm)
    (fun r hr ↦ hybridMinisuperspaceMetric_nondegenerate (hq_mem r hr))
    (fun r hr ↦ differentiableAt_hybridMinisuperspaceMetric (hq_mem r hr))
    (fun r hr ↦ (hdiff (q r) (hq_mem r hr)).1)
    (fun r hr ↦ (hdiff (q r) (hq_mem r hr)).2.1)
    (fun r hr ↦ (hdiff (q r) (hq_mem r hr)).2.2) hq_mem
    (fun r hr ↦ by simpa only [← hybridGaugeLagrangian_eq_naturalLagrangian] using hEL r hr)
    hv hKill hPair hs ht

/-- Conservation of `conservedPhiA` along any Euler–Lagrange solution of
`hybridGaugeLagrangian (potentialA V₀)` on `hybridDomain`. -/
theorem conservedPhiA_eq_of_eulerLagrange (V₀ : ℝ) {q v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hq_mem : ∀ r ∈ I, q r ∈ hybridDomain)
    (hEL : ∀ r ∈ I, Variational.IsTimeDepEulerLagrange
      (fun x ↦ hybridGaugeLagrangian (potentialA V₀) x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    conservedPhiA (q s) (v s) = conservedPhiA (q t) (v t) := by
  rw [conservedPhiA_eq_quadraticCharge, conservedPhiA_eq_quadraticCharge]
  exact conservedPhi_eq_of_killing_aux hI hq_mem (fun _ hy ↦ diff_hyb_A V₀ hy) hEL hv
    isQuadraticKillingTensorOn_killingTensorA (isKillingPotentialPairOn_killingTensorA V₀) hs ht

/-- Conservation of `conservedPhiB` along any Euler–Lagrange solution of
`hybridGaugeLagrangian (potentialB V₀ V₁)` on `hybridDomain`. -/
theorem conservedPhiB_eq_of_eulerLagrange (V₀ V₁ : ℝ) {q v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hq_mem : ∀ r ∈ I, q r ∈ hybridDomain)
    (hEL : ∀ r ∈ I, Variational.IsTimeDepEulerLagrange
      (fun x ↦ hybridGaugeLagrangian (potentialB V₀ V₁) x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    conservedPhiB V₀ (q s) (v s) = conservedPhiB V₀ (q t) (v t) := by
  rw [conservedPhiB_eq_quadraticCharge, conservedPhiB_eq_quadraticCharge]
  exact conservedPhi_eq_of_killing_aux hI hq_mem (fun _ hy ↦ diff_hyb_B V₀ V₁ hy) hEL hv
    isQuadraticKillingTensorOn_killingTensorB (isKillingPotentialPairOn_killingTensorB V₀ V₁) hs ht

/-- Conservation of `conservedPhiC` along any Euler–Lagrange solution of
`hybridGaugeLagrangian (potentialC V₀ V₁)` on `hybridDomain`. -/
theorem conservedPhiC_eq_of_eulerLagrange (V₀ V₁ : ℝ) {q v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hq_mem : ∀ r ∈ I, q r ∈ hybridDomain)
    (hEL : ∀ r ∈ I, Variational.IsTimeDepEulerLagrange
      (fun x ↦ hybridGaugeLagrangian (potentialC V₀ V₁) x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    conservedPhiC V₀ V₁ (q s) (v s) = conservedPhiC V₀ V₁ (q t) (v t) := by
  rw [conservedPhiC_eq_quadraticCharge V₀ V₁ (hq_mem s hs),
    conservedPhiC_eq_quadraticCharge V₀ V₁ (hq_mem t ht)]
  exact conservedPhi_eq_of_killing_aux hI hq_mem (fun _ hy ↦ diff_hyb_C V₀ V₁ hy) hEL hv
    isQuadraticKillingTensorOn_killingTensorC (isKillingPotentialPairOn_killingTensorC V₀ V₁) hs ht

/-- Conservation of `conservedPhiD` along any Euler–Lagrange solution of
`hybridGaugeLagrangian (potentialD V₀ V₁)` on `hybridDomain`. -/
theorem conservedPhiD_eq_of_eulerLagrange (V₀ V₁ : ℝ) {q v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hq_mem : ∀ r ∈ I, q r ∈ hybridDomain)
    (hEL : ∀ r ∈ I, Variational.IsTimeDepEulerLagrange
      (fun x ↦ hybridGaugeLagrangian (potentialD V₀ V₁) x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    conservedPhiD V₀ V₁ (q s) (v s) = conservedPhiD V₀ V₁ (q t) (v t) := by
  rw [conservedPhiD_eq_quadraticCharge, conservedPhiD_eq_quadraticCharge]
  exact conservedPhi_eq_of_killing_aux hI hq_mem (fun _ hy ↦ diff_hyb_D V₀ V₁ hy) hEL hv
    isQuadraticKillingTensorOn_killingTensorD (isKillingPotentialPairOn_killingTensorD V₀ V₁) hs ht

/-! ### 4. Phase-Space Poisson Brackets and Liouville Integrability -/

/-- Phase-space observable `phasePhiA` from `killingTensorA` and `killingPotentialA`. -/
noncomputable def phasePhiA (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  Variational.quadraticPhaseCharge hybridMinisuperspaceMetric killingTensorA killingPotentialA z
theorem phasePhiA_def : phasePhiA = Variational.quadraticPhaseCharge
    hybridMinisuperspaceMetric killingTensorA killingPotentialA := by rfl
@[simp] theorem phasePhiA_apply (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    phasePhiA z = Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
      killingTensorA killingPotentialA z := by rfl

/-- Phase-space observable `phasePhiB` from `killingTensorB` and `killingPotentialB`. -/
noncomputable def phasePhiB (V₀ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
    killingTensorB (killingPotentialB V₀) z
theorem phasePhiB_def (V₀ : ℝ) : phasePhiB V₀ = Variational.quadraticPhaseCharge
    hybridMinisuperspaceMetric killingTensorB (killingPotentialB V₀) := by rfl
@[simp] theorem phasePhiB_apply (V₀ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    phasePhiB V₀ z = Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
      killingTensorB (killingPotentialB V₀) z := by rfl

/-- Phase-space observable `phasePhiC` from `killingTensorC` and `killingPotentialC`. -/
noncomputable def phasePhiC (V₀ V₁ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
    killingTensorC (killingPotentialC V₀ V₁) z
theorem phasePhiC_def (V₀ V₁ : ℝ) : phasePhiC V₀ V₁ = Variational.quadraticPhaseCharge
    hybridMinisuperspaceMetric killingTensorC (killingPotentialC V₀ V₁) := by rfl
@[simp] theorem phasePhiC_apply (V₀ V₁ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    phasePhiC V₀ V₁ z = Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
      killingTensorC (killingPotentialC V₀ V₁) z := by rfl

/-- Phase-space observable `phasePhiD` from `killingTensorD` and `killingPotentialD`. -/
noncomputable def phasePhiD (V₀ V₁ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
    killingTensorD (killingPotentialD V₀ V₁) z
theorem phasePhiD_def (V₀ V₁ : ℝ) : phasePhiD V₀ V₁ = Variational.quadraticPhaseCharge
    hybridMinisuperspaceMetric killingTensorD (killingPotentialD V₀ V₁) := by rfl
@[simp] theorem phasePhiD_apply (V₀ V₁ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    phasePhiD V₀ V₁ z = Variational.quadraticPhaseCharge hybridMinisuperspaceMetric
      killingTensorD (killingPotentialD V₀ V₁) z := by rfl

private theorem phasePhi_linearLegendreMap_aux (V : ℝ → ℝ)
    {K : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} {f : (Fin 2 → ℝ) → ℝ}
    {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) (v : Fin 2 → ℝ) :
    Variational.quadraticPhaseCharge hybridMinisuperspaceMetric K f
        (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v)) =
      Variational.quadraticCharge K f q v := by
  rw [hybridGaugeLagrangian_eq_naturalLagrangian]
  exact Variational.quadraticPhaseCharge_linearLegendreMap _ _
    (hybridMinisuperspaceMetric_isSymm q) (hybridMinisuperspaceMetric_nondegenerate hq) v

/-- Along `TauCeti.linearLegendreMap`, `phasePhiA` recovers `conservedPhiA`. -/
theorem phasePhiA_linearLegendreMap (V : ℝ → ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (v : Fin 2 → ℝ) :
    phasePhiA (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v)) =
      conservedPhiA q v := by
  rw [phasePhiA_apply, phasePhi_linearLegendreMap_aux V hq, ← conservedPhiA_eq_quadraticCharge]

/-- Along `TauCeti.linearLegendreMap`, `phasePhiB` recovers `conservedPhiB`. -/
theorem phasePhiB_linearLegendreMap (V : ℝ → ℝ) (V₀ : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (v : Fin 2 → ℝ) :
    phasePhiB V₀ (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v)) =
      conservedPhiB V₀ q v := by
  rw [phasePhiB_apply, phasePhi_linearLegendreMap_aux V hq, ← conservedPhiB_eq_quadraticCharge]

/-- Along `TauCeti.linearLegendreMap`, `phasePhiC` recovers `conservedPhiC`. -/
theorem phasePhiC_linearLegendreMap (V : ℝ → ℝ) (V₀ V₁ : ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) (v : Fin 2 → ℝ) :
    phasePhiC V₀ V₁ (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v)) =
      conservedPhiC V₀ V₁ q v := by
  rw [phasePhiC_apply, phasePhi_linearLegendreMap_aux V hq,
    ← conservedPhiC_eq_quadraticCharge V₀ V₁ hq]

/-- Along `TauCeti.linearLegendreMap`, `phasePhiD` recovers `conservedPhiD`. -/
theorem phasePhiD_linearLegendreMap (V : ℝ → ℝ) (V₀ V₁ : ℝ) {q : Fin 2 → ℝ}
    (hq : q ∈ hybridDomain) (v : Fin 2 → ℝ) :
    phasePhiD V₀ V₁ (TauCeti.linearLegendreMap (hybridGaugeLagrangian V) (q, v)) =
      conservedPhiD V₀ V₁ q v := by
  rw [phasePhiD_apply, phasePhi_linearLegendreMap_aux V hq, ← conservedPhiD_eq_quadraticCharge]

private theorem inverse_apply_fin2 {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain)
    (p : StrongDual ℝ (Fin 2 → ℝ)) :
    (hybridMinisuperspaceMetric q).inverse p =
      ![1 / 12 * p (Pi.single 0 1) - q 1 / (6 * q 0) * p (Pi.single 1 1),
        -(q 1 / (6 * q 0)) * p (Pi.single 0 1) +
          q 1 * (1 + q 1) / (3 * q 0 ^ 2) * p (Pi.single 1 1)] := by
  ext i; rw [hybridMinisuperspaceMetric_inverse_apply hq]
  fin_cases i <;> simp [Fin.sum_univ_two, hybridMinisuperspaceInvMatrix_def] <;> ring

private def quadMom (c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  c₀₀ z.1 * (z.2 (Pi.single 0 1)) ^ 2 +
    c₀₁ z.1 * (z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1)) +
    c₁₁ z.1 * (z.2 (Pi.single 1 1)) ^ 2 + c₀ z.1

/-- Explicit coordinate formula for `phasePhiA` on `hybridPhaseDomain`. -/
theorem phasePhiA_apply_hybridDomain {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)}
    (hz : z ∈ hybridPhaseDomain) :
    phasePhiA z =
      z.1 1 / 36 * (2 * (1 + z.1 1) * z.2 (Pi.single 1 1) - z.1 0 * z.2 (Pi.single 0 1)) ^ 2 := by
  rcases (mem_hybridDomain_iff z.1).1 ((mem_hybridPhaseDomain_iff z).1 hz) with ⟨ha0, hφ0⟩
  rw [phasePhiA_apply, Variational.quadraticPhaseCharge_apply,
    inverse_apply_fin2 ((mem_hybridPhaseDomain_iff z).1 hz)]
  simp only [killingTensorA_apply, killingPotentialA_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]
  field_simp [ha0.ne', hφ0.ne']; ring

/-- Explicit coordinate formula for `phasePhiB` on `hybridPhaseDomain`. -/
theorem phasePhiB_apply_hybridDomain (V₀ : ℝ) {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)}
    (hz : z ∈ hybridPhaseDomain) :
    phasePhiB V₀ z =
      1 / 24 * (z.2 (Pi.single 0 1) - 2 * z.1 1 / z.1 0 * z.2 (Pi.single 1 1)) ^ 2 -
        V₀ * z.1 0 ^ 4 := by
  rcases (mem_hybridDomain_iff z.1).1 ((mem_hybridPhaseDomain_iff z).1 hz) with ⟨ha0, hφ0⟩
  rw [phasePhiB_apply, Variational.quadraticPhaseCharge_apply,
    inverse_apply_fin2 ((mem_hybridPhaseDomain_iff z).1 hz)]
  simp only [killingTensorB_apply, killingPotentialB_apply, Matrix.cons_val_zero]
  field_simp [ha0.ne', hφ0.ne']; ring

/-- Explicit coordinate formula for `phasePhiC` on `hybridPhaseDomain`. -/
theorem phasePhiC_apply_hybridDomain (V₀ V₁ : ℝ) {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)}
    (hz : z ∈ hybridPhaseDomain) :
    phasePhiC V₀ V₁ z =
      -(Real.sqrt (z.1 1) / (2 * z.1 0)) * (z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1)) +
        z.1 1 * Real.sqrt (z.1 1) / z.1 0 ^ 2 * (z.2 (Pi.single 1 1)) ^ 2 -
        killingPotentialC V₀ V₁ z.1 := by
  rcases (mem_hybridDomain_iff z.1).1 ((mem_hybridPhaseDomain_iff z).1 hz) with ⟨ha0, hφ0⟩
  rw [phasePhiC_apply, Variational.quadraticPhaseCharge_apply,
    inverse_apply_fin2 ((mem_hybridPhaseDomain_iff z).1 hz)]
  simp only [killingTensorC_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha0.ne', hφ0.ne', (Real.sqrt_pos.mpr hφ0).ne']
  ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring

/-- Explicit coordinate formula for `phasePhiD` on `hybridPhaseDomain`. -/
theorem phasePhiD_apply_hybridDomain (V₀ V₁ : ℝ) {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)}
    (hz : z ∈ hybridPhaseDomain) :
    phasePhiD V₀ V₁ z =
      Real.sqrt (z.1 1) / (72 * z.1 0) *
          (-(z.1 0 ^ 2 * (z.2 (Pi.single 0 1)) ^ 2) +
            2 * z.1 0 * (1 + 2 * z.1 1) * (z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1)) -
            4 * z.1 1 * (1 + z.1 1) * (z.2 (Pi.single 1 1)) ^ 2) -
        killingPotentialD V₀ V₁ z.1 := by
  rcases (mem_hybridDomain_iff z.1).1 ((mem_hybridPhaseDomain_iff z).1 hz) with ⟨ha0, hφ0⟩
  rw [phasePhiD_apply, Variational.quadraticPhaseCharge_apply,
    inverse_apply_fin2 ((mem_hybridPhaseDomain_iff z).1 hz)]
  simp only [killingTensorD_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha0.ne', hφ0.ne', (Real.sqrt_pos.mpr hφ0).ne']
  ring_nf; simp only [Real.sq_sqrt hφ0.le]; ring

private theorem hybridHamiltonian_eq_naturalHamiltonian (V : ℝ → ℝ) :
    hybridHamiltonian V =
      Variational.naturalHamiltonian hybridMinisuperspaceMetric (hybridEffPotential V) := by
  funext z
  rw [hybridHamiltonian_def, hybridGaugeLagrangian_eq_naturalLagrangian,
    Variational.legendreHamiltonian_naturalLagrangian]

private theorem poissonBracket_hybrid_aux {V : ℝ → ℝ}
    {K : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ} {f : (Fin 2 → ℝ) → ℝ}
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain)
    (hdiff : DifferentiableAt ℝ (hybridEffPotential V) z.1 ∧
      DifferentiableAt ℝ K z.1 ∧ DifferentiableAt ℝ f z.1)
    (hKill : Variational.IsQuadraticKillingTensorOn hybridMinisuperspaceMetric K hybridDomain)
    (hPair : Variational.IsKillingPotentialPairOn hybridMinisuperspaceMetric K
      (hybridEffPotential V) f hybridDomain) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian V)
      (Variational.quadraticPhaseCharge hybridMinisuperspaceMetric K f) z = 0 := by
  have hq : z.1 ∈ hybridDomain := (mem_hybridPhaseDomain_iff z).1 hz
  rw [hybridHamiltonian_eq_naturalHamiltonian]
  exact Variational.poissonBracket_naturalHamiltonian_quadraticPhaseCharge_eq_zero hq
    (Eventually.of_forall hybridMinisuperspaceMetric_isSymm)
    (hybridMinisuperspaceMetric_nondegenerate hq) (differentiableAt_hybridMinisuperspaceMetric hq)
    hdiff.1 hdiff.2.1 hdiff.2.2 hKill hPair

/-- Vanishing of `{hybridHamiltonian (potentialA V₀), phasePhiA}` on `hybridPhaseDomain`. -/
theorem poissonBracket_hybridHamiltonian_phasePhiA (V₀ : ℝ)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian (potentialA V₀)) phasePhiA z = 0 :=
  phasePhiA_def.symm ▸ poissonBracket_hybrid_aux hz
    (diff_hyb_A V₀ ((mem_hybridPhaseDomain_iff z).1 hz))
    isQuadraticKillingTensorOn_killingTensorA (isKillingPotentialPairOn_killingTensorA V₀)

/-- Vanishing of `{hybridHamiltonian (potentialB V₀ V₁), phasePhiB V₀}` on
`hybridPhaseDomain`. -/
theorem poissonBracket_hybridHamiltonian_phasePhiB (V₀ V₁ : ℝ)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian (potentialB V₀ V₁)) (phasePhiB V₀) z = 0 :=
  (phasePhiB_def V₀).symm ▸ poissonBracket_hybrid_aux hz
    (diff_hyb_B V₀ V₁ ((mem_hybridPhaseDomain_iff z).1 hz))
    isQuadraticKillingTensorOn_killingTensorB (isKillingPotentialPairOn_killingTensorB V₀ V₁)

/-- Vanishing of `{hybridHamiltonian (potentialC V₀ V₁), phasePhiC V₀ V₁}` on
`hybridPhaseDomain`. -/
theorem poissonBracket_hybridHamiltonian_phasePhiC (V₀ V₁ : ℝ)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian (potentialC V₀ V₁)) (phasePhiC V₀ V₁) z = 0 :=
  (phasePhiC_def V₀ V₁).symm ▸ poissonBracket_hybrid_aux hz
    (diff_hyb_C V₀ V₁ ((mem_hybridPhaseDomain_iff z).1 hz))
    isQuadraticKillingTensorOn_killingTensorC (isKillingPotentialPairOn_killingTensorC V₀ V₁)

/-- Vanishing of `{hybridHamiltonian (potentialD V₀ V₁), phasePhiD V₀ V₁}` on
`hybridPhaseDomain`. -/
theorem poissonBracket_hybridHamiltonian_phasePhiD (V₀ V₁ : ℝ)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z ∈ hybridPhaseDomain) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
      (hybridHamiltonian (potentialD V₀ V₁)) (phasePhiD V₀ V₁) z = 0 :=
  (phasePhiD_def V₀ V₁).symm ▸ poissonBracket_hybrid_aux hz
    (diff_hyb_D V₀ V₁ ((mem_hybridPhaseDomain_iff z).1 hz))
    isQuadraticKillingTensorOn_killingTensorD (isKillingPotentialPairOn_killingTensorD V₀ V₁)

private noncomputable def momDet (c₀₀ c₀₁ c₁₁ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ)
    (p : StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  (1 / 12 * p (Pi.single 0 1) - q 1 / (6 * q 0) * p (Pi.single 1 1)) *
      (c₀₁ q * p (Pi.single 0 1) + 2 * c₁₁ q * p (Pi.single 1 1)) -
    (-(q 1 / (6 * q 0)) * p (Pi.single 0 1) +
        q 1 * (1 + q 1) / (3 * q 0 ^ 2) * p (Pi.single 1 1)) *
      (2 * c₀₀ q * p (Pi.single 0 1) + c₀₁ q * p (Pi.single 1 1))

private theorem momDet_proj0 (c₀₀ c₀₁ c₁₁ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    momDet c₀₀ c₀₁ c₁₁ q (proj2 0) = 1 / 12 * c₀₁ q + q 1 / (3 * q 0) * c₀₀ q := by
  simp only [momDet, proj2_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one]; ring

private theorem momDet_proj1 (c₀₀ c₀₁ c₁₁ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    momDet c₀₀ c₀₁ c₁₁ q (proj2 1) =
      -(q 1 / (3 * q 0)) * c₁₁ q - q 1 * (1 + q 1) / (3 * q 0 ^ 2) * c₀₁ q := by
  simp only [momDet, proj2_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring

private theorem contDiffAt_of_eq_quadMom {f : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ}
    {c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ} (hc00 : ContDiffOn ℝ ∞ c₀₀ hybridDomain)
    (hc01 : ContDiffOn ℝ ∞ c₀₁ hybridDomain) (hc11 : ContDiffOn ℝ ∞ c₁₁ hybridDomain)
    (hc0 : ContDiffOn ℝ ∞ c₀ hybridDomain)
    (heq : ∀ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ),
      z.1 ∈ hybridDomain → f z = quadMom c₀₀ c₀₁ c₁₁ c₀ z)
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z.1 ∈ hybridDomain) :
    ContDiffAt ℝ ∞ f z := by
  have h := isOpen_hybridDomain.mem_nhds hz
  let ev (i : Fin 2) : StrongDual ℝ (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  let hp (i : Fin 2) : ContDiff ℝ ∞
      (fun y : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) ↦ y.2 (Pi.single i 1)) :=
    (ev i).contDiff.comp contDiff_snd
  let qd {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g hybridDomain) :=
    (hg.contDiffAt h).comp z contDiffAt_fst
  exact (((((qd hc00).mul ((hp 0).pow 2).contDiffAt).add
        ((qd hc01).mul ((hp 0).mul (hp 1)).contDiffAt)).add
      ((qd hc11).mul ((hp 1).pow 2).contDiffAt)).add (qd hc0)).congr_of_eventuallyEq
    (Eventually.mono ((isOpen_hybridDomain.preimage continuous_fst).mem_nhds hz) heq)

private theorem hasDerivAt_quadMom_proj0 (c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) (p : StrongDual ℝ (Fin 2 → ℝ)) :
    HasDerivAt (fun t : ℝ ↦ quadMom c₀₀ c₀₁ c₁₁ c₀ (q, p + t • proj2 0))
      (2 * c₀₀ q * p (Pi.single 0 1) + c₀₁ q * p (Pi.single 1 1)) 0 := by
  let p₀ := p (Pi.single 0 1); let p₁ := p (Pi.single 1 1)
  have h1 : HasDerivAt (fun t : ℝ ↦ p₀ + t) 1 0 := (hasDerivAt_id 0).const_add p₀
  have hsq : HasDerivAt (fun t : ℝ ↦ (p₀ + t) ^ 2) (2 * p₀) 0 :=
    (h1.fun_pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
  exact (((((hsq.const_mul (c₀₀ q)).fun_add ((h1.mul_const p₁).const_mul (c₀₁ q))).add_const
      (c₁₁ q * p₁ ^ 2)).add_const (c₀ q)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [quadMom, proj2_apply, p₀, p₁])).congr_deriv (by ring)

private theorem hasDerivAt_quadMom_proj1 (c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) (p : StrongDual ℝ (Fin 2 → ℝ)) :
    HasDerivAt (fun t : ℝ ↦ quadMom c₀₀ c₀₁ c₁₁ c₀ (q, p + t • proj2 1))
      (c₀₁ q * p (Pi.single 0 1) + 2 * c₁₁ q * p (Pi.single 1 1)) 0 := by
  let p₀ := p (Pi.single 0 1); let p₁ := p (Pi.single 1 1)
  have h1 : HasDerivAt (fun t : ℝ ↦ p₁ + t) 1 0 := (hasDerivAt_id 0).const_add p₁
  have hsq : HasDerivAt (fun t : ℝ ↦ (p₁ + t) ^ 2) (2 * p₁) 0 :=
    (h1.fun_pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
  exact (((((hasDerivAt_const 0 (c₀₀ q * p₀ ^ 2)).fun_add ((h1.const_mul p₀).const_mul
      (c₀₁ q))).fun_add (hsq.const_mul (c₁₁ q))).add_const (c₀ q)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [quadMom, proj2_apply, p₀, p₁])).congr_deriv (by ring)

private theorem fderiv_quadMom_comp {c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ}
    {F₀ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → Fin 2 → ℝ}
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (k j : Fin 2) {d : ℝ}
    (hF : DifferentiableAt ℝ F₀ z)
    (hFq : ∀ t : ℝ, F₀ (z.1, z.2 + t • proj2 k) j = quadMom c₀₀ c₀₁ c₁₁ c₀ (z.1, z.2 + t • proj2 k))
    (hd : HasDerivAt (fun t : ℝ ↦ quadMom c₀₀ c₀₁ c₁₁ c₀ (z.1, z.2 + t • proj2 k)) d 0) :
    (fderiv ℝ F₀ z) ((0 : Fin 2 → ℝ), proj2 k) j = d := by
  have hF' : HasFDerivAt F₀ (fderiv ℝ F₀ z) (z.1, z.2 + (0 : ℝ) • proj2 k) := by
    simpa using hF.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ ↦ (z.1, z.2 + t • proj2 k)) ((0 : Fin 2 → ℝ), proj2 k) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.1)
      (((hasDerivAt_id (0 : ℝ)).smul_const (proj2 k)).const_add z.2)
  exact ((proj2 j).hasFDerivAt.comp_hasDerivAt 0 (hF'.comp_hasDerivAt 0 hγ)).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_def, proj2_apply]; rw [hFq t]))

private theorem surjective_of_two_by_two_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] Fin 2 → ℝ} (δ₀ δ₁ : E)
    (hdet : L δ₀ 0 * L δ₁ 1 - L δ₁ 0 * L δ₀ 1 ≠ 0) : Function.Surjective L := by
  intro w; let d := L δ₀ 0 * L δ₁ 1 - L δ₁ 0 * L δ₀ 1; have hd : d ≠ 0 := hdet
  refine ⟨((L δ₁ 1 * w 0 - L δ₁ 0 * w 1) / d) • δ₀ +
      ((L δ₀ 0 * w 1 - L δ₀ 1 * w 0) / d) • δ₁, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> field_simp [hd] <;> dsimp only [d] <;> ring

private theorem dense_of_nonzero_quadratic_mom
    (Δ : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ) → ℝ)
    (hquad : ∀ q ∈ hybridDomain, ∃ pstar : StrongDual ℝ (Fin 2 → ℝ),
      ∀ p : StrongDual ℝ (Fin 2 → ℝ), ∃ c₀ c₁ c₂ : ℝ, c₂ ≠ 0 ∧
        ∀ t : ℝ, Δ q (p + t • pstar) = c₀ + c₁ * t + c₂ * t ^ 2) :
    Dense {z : hybridPhaseDomain | Δ z.1.1 z.1.2 ≠ 0} := by
  rw [dense_iff_closure_eq]; ext ⟨⟨q, p⟩, hqz⟩
  simp only [mem_univ, iff_true, mem_closure_iff_nhds]; intro U hU
  have hq : q ∈ hybridDomain := (mem_hybridPhaseDomain_iff (q, p)).1 hqz
  obtain ⟨pstar, hp⟩ := hquad q hq; obtain ⟨c₀, c₁, c₂, hc₂, hpoly⟩ := hp p
  let γ : ℝ → hybridPhaseDomain := fun t ↦ ⟨(q, p + t • pstar), (mem_hybridPhaseDomain_iff _).2 hq⟩
  have hγ_cont : Continuous γ := (continuous_const.prodMk
    (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _
  have hγ0 : γ 0 = ⟨(q, p), hqz⟩ := by simp [γ]
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hU))
  by_contra hnone
  have hz (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) : c₀ + c₁ * (k * ε) + c₂ * (k * ε) ^ 2 = 0 := by
    rw [← hpoly]
    have hmem : k * ε ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (mul_pos hk0 hε).le]; nlinarith
    by_contra hne; exact hnone ⟨γ (k * ε), hball hmem, hne⟩
  have hc : (1 / 8 : ℝ) * c₂ * ε ^ 2 = 0 := by
    linear_combination hz (1 / 4) (by norm_num) (by norm_num) -
      2 * hz (1 / 2) (by norm_num) (by norm_num) + hz (3 / 4) (by norm_num) (by norm_num)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) (pow_ne_zero 2 hε.ne')) hc

private theorem cdH (c : ℝ) : ContDiffOn ℝ ∞ (fun _ ↦ c) hybridDomain := contDiffOn_const
private theorem cdP0 : ContDiffOn ℝ ∞ (fun q ↦ q 0) hybridDomain := (proj2 0).contDiff.contDiffOn
private theorem cdP1 : ContDiffOn ℝ ∞ (fun q ↦ q 1) hybridDomain := (proj2 1).contDiff.contDiffOn
private theorem cdS1 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ Real.sqrt (q 1)) hybridDomain :=
  cdP1.sqrt fun q hq ↦ ((mem_hybridDomain_iff q).1 hq).2.ne'
private theorem ha0_ne {q : Fin 2 → ℝ} (hq : q ∈ hybridDomain) : q 0 ≠ 0 :=
  ((mem_hybridDomain_iff q).1 hq).1.ne'

private theorem isIntegrableSystem_hybrid
    {V : ℝ → ℝ} {Φ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ}
    (c₀₀ c₀₁ c₁₁ c₀ : (Fin 2 → ℝ) → ℝ) (hV_cd : ContDiffOn ℝ ∞ V (Ioi 0))
    (hc00_cd : ContDiffOn ℝ ∞ c₀₀ hybridDomain) (hc01_cd : ContDiffOn ℝ ∞ c₀₁ hybridDomain)
    (hc11_cd : ContDiffOn ℝ ∞ c₁₁ hybridDomain) (hc0_cd : ContDiffOn ℝ ∞ c₀ hybridDomain)
    (hΦ_eq : ∀ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ),
      z.1 ∈ hybridDomain → Φ z = quadMom c₀₀ c₀₁ c₁₁ c₀ z)
    (hPoisson : ∀ z ∈ hybridPhaseDomain,
      (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).poissonBracket
        (hybridHamiltonian V) Φ z = 0)
    (hdet_ne : ∀ q ∈ hybridDomain, ∃ pstar : StrongDual ℝ (Fin 2 → ℝ),
      momDet c₀₀ c₀₁ c₁₁ q pstar ≠ 0) :
    TauCeti.SmoothTwoForm.IsIntegrableSystem
      (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
      (fun z : hybridPhaseDomain ↦ ![hybridHamiltonian V z.1, Φ z.1]) := by
  let h₀₀ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1 / 24
  let h₀₁ : (Fin 2 → ℝ) → ℝ := fun q ↦ -(q 1 / (6 * q 0))
  let h₁₁ : (Fin 2 → ℝ) → ℝ := fun q ↦ q 1 * (1 + q 1) / (6 * q 0 ^ 2)
  let h₀ : (Fin 2 → ℝ) → ℝ := fun q ↦ -(q 0 ^ 4 * V (q 1))
  have hh01_cd : ContDiffOn ℝ ∞ h₀₁ hybridDomain :=
    (cdP1.div ((cdH 6).mul cdP0) fun q hq ↦ mul_ne_zero (by norm_num) (ha0_ne hq)).neg
  have hh11_cd : ContDiffOn ℝ ∞ h₁₁ hybridDomain := (cdP1.mul ((cdH 1).add cdP1)).div
    ((cdH 6).mul (cdP0.pow 2)) fun q hq ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (ha0_ne hq))
  have hh0_cd : ContDiffOn ℝ ∞ h₀ hybridDomain := ((cdP0.pow 4).mul fun q hq ↦
    ((hV_cd.contDiffAt (isOpen_Ioi.mem_nhds ((mem_hybridDomain_iff q).1 hq).2)).comp q
      (cdP1.contDiffAt (isOpen_hybridDomain.mem_nhds hq))).contDiffWithinAt).neg
  have hH_eq : ∀ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ),
      z.1 ∈ hybridDomain → hybridHamiltonian V z = quadMom h₀₀ h₀₁ h₁₁ h₀ z := fun z hz ↦ by
    rw [hybridHamiltonian_apply_hybridDomain V ((mem_hybridPhaseDomain_iff z).2 hz)]
    simp only [quadMom, h₀₀, h₀₁, h₁₁, h₀]; ring
  let F₀ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun z ↦ ![hybridHamiltonian V z, Φ z]
  have hH_cd {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z.1 ∈ hybridDomain) :
      ContDiffAt ℝ ∞ (hybridHamiltonian V) z :=
    contDiffAt_of_eq_quadMom contDiffOn_const hh01_cd hh11_cd hh0_cd hH_eq hz
  have hΦ_cd {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z.1 ∈ hybridDomain) :
      ContDiffAt ℝ ∞ Φ z := contDiffAt_of_eq_quadMom hc00_cd hc01_cd hc11_cd hc0_cd hΦ_eq hz
  have hF₀_cd {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hz : z.1 ∈ hybridDomain) :
      ContDiffAt ℝ ∞ F₀ z :=
    contDiffAt_pi.2 fun i ↦ by fin_cases i <;> [exact hH_cd hz; exact hΦ_cd hz]
  refine ⟨fun z ↦ ((hF₀_cd ((mem_hybridPhaseDomain_iff z.1).1 z.2)).contMDiffAt).comp z
      (contMDiff_subtype_val z), ?_, ?_, ?_⟩
  · intro i j z
    let hσ₀ := TauCeti.SymplecticForm.isNondegenerate_constSmooth
      (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ))
    have hz' : z.1.1 ∈ hybridDomain := (mem_hybridPhaseDomain_iff z.1).1 z.2
    have h01 : SmoothTwoForm.poissonBracket
        (SmoothForm.mpullback Subtype.val contMDiff_subtype_val
          (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
        (hybridHamiltonian V ∘ Subtype.val) (Φ ∘ Subtype.val) z = 0 := by
      refine ((hσ₀.mpullback_subtype_val hybridPhaseDomain).poissonBracket_comp hσ₀
        contMDiff_subtype_val rfl (isRegularPoint_iff.1 (isRegularPoint_subtype_val z))
        ((hH_cd hz').differentiableAt (by simp)).mdifferentiableAt
        ((hΦ_cd hz').differentiableAt (by simp)).mdifferentiableAt).trans ?_
      rw [SymplecticForm.poissonBracket_constSmooth]; exact hPoisson z.1 z.2
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | exact SmoothTwoForm.poissonBracket_self _ _ z | exact h01 |
        (rw [← SmoothTwoForm.neg_poissonBracket, neg_eq_zero]; exact h01)
  · refine Dense.mono (s₁ := {z : hybridPhaseDomain | momDet c₀₀ c₀₁ c₁₁ z.1.1 z.1.2 ≠ 0})
        (fun z hΔ ↦ ?_) (dense_of_nonzero_quadratic_mom (momDet c₀₀ c₀₁ c₁₁) fun q hq ↦ ?_)
    · have hz' : z.1.1 ∈ hybridDomain := (mem_hybridPhaseDomain_iff z.1).1 z.2
      have hF₀_diff : DifferentiableAt ℝ F₀ z.1 := (hF₀_cd hz').differentiableAt (by simp)
      have he00 := fderiv_quadMom_comp 0 0 hF₀_diff (fun _ ↦ hH_eq _ hz')
        (hasDerivAt_quadMom_proj0 h₀₀ h₀₁ h₁₁ h₀ z.1.1 z.1.2)
      have he01 := fderiv_quadMom_comp 0 1 hF₀_diff (fun _ ↦ hΦ_eq _ hz')
        (hasDerivAt_quadMom_proj0 c₀₀ c₀₁ c₁₁ c₀ z.1.1 z.1.2)
      have he10 := fderiv_quadMom_comp 1 0 hF₀_diff (fun _ ↦ hH_eq _ hz')
        (hasDerivAt_quadMom_proj1 h₀₀ h₀₁ h₁₁ h₀ z.1.1 z.1.2)
      have he11 := fderiv_quadMom_comp 1 1 hF₀_diff (fun _ ↦ hΦ_eq _ hz')
        (hasDerivAt_quadMom_proj1 c₀₀ c₀₁ c₁₁ c₀ z.1.1 z.1.2)
      have hsurj := surjective_of_two_by_two_det_ne_zero (L := fderiv ℝ F₀ z.1)
        ((0 : Fin 2 → ℝ), proj2 0) ((0 : Fin 2 → ℝ), proj2 1) fun h0 ↦
          (hΔ : momDet c₀₀ c₀₁ c₁₁ z.1.1 z.1.2 ≠ 0) (by
            rw [← h0, he00, he01, he10, he11]; simp only [momDet, h₀₀, h₀₁, h₁₁]; ring)
      exact (TauCeti.isRegularPoint_iff_surjective_fderiv.2 hsurj).comp
        (TauCeti.isRegularPoint_subtype_val z)
    · obtain ⟨pstar, hpstar⟩ := hdet_ne q hq
      refine ⟨pstar, fun p ↦ ?_⟩
      let p₀ := p (Pi.single 0 1); let p₁ := p (Pi.single 1 1)
      let s₀ := pstar (Pi.single 0 1); let s₁ := pstar (Pi.single 1 1)
      let u₀ := 1 / 12 * p₀ - q 1 / (6 * q 0) * p₁
      let u₁ := -(q 1 / (6 * q 0)) * p₀ + q 1 * (1 + q 1) / (3 * q 0 ^ 2) * p₁
      let v₀ := 1 / 12 * s₀ - q 1 / (6 * q 0) * s₁
      let v₁ := -(q 1 / (6 * q 0)) * s₀ + q 1 * (1 + q 1) / (3 * q 0 ^ 2) * s₁
      refine ⟨momDet c₀₀ c₀₁ c₁₁ q p,
        u₀ * (c₀₁ q * s₀ + 2 * c₁₁ q * s₁) + v₀ * (c₀₁ q * p₀ + 2 * c₁₁ q * p₁) -
          u₁ * (2 * c₀₀ q * s₀ + c₀₁ q * s₁) - v₁ * (2 * c₀₀ q * p₀ + c₀₁ q * p₁),
        momDet c₀₀ c₀₁ c₁₁ q pstar, hpstar, fun t ↦ ?_⟩
      simp only [momDet, add_apply, smul_apply, smul_eq_mul, u₀, u₁, v₀, v₁, p₀, p₁, s₀, s₁]; ring
  · rw [Module.finrank_prod, Module.finrank_fin_fun,
      LinearMap.toContinuousLinearMap.symm.finrank_eq, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]; simp

/-- Energy–integral map `(H_A, Φ_A)` on `hybridPhaseDomain`. -/
noncomputable def hybridIntegrableMapA (V₀ : ℝ) (z : hybridPhaseDomain) : Fin 2 → ℝ :=
  ![hybridHamiltonian (potentialA V₀) z.1, phasePhiA z.1]
theorem hybridIntegrableMapA_def (V₀ : ℝ) : hybridIntegrableMapA V₀ =
    fun z ↦ ![hybridHamiltonian (potentialA V₀) z.1, phasePhiA z.1] := by rfl
@[simp] theorem hybridIntegrableMapA_apply (V₀ : ℝ) (z : hybridPhaseDomain) :
    hybridIntegrableMapA V₀ z = ![hybridHamiltonian (potentialA V₀) z.1, phasePhiA z.1] := by rfl

/-- Energy–integral map `(H_B, Φ_B)` on `hybridPhaseDomain`. -/
noncomputable def hybridIntegrableMapB (V₀ V₁ : ℝ) (z : hybridPhaseDomain) : Fin 2 → ℝ :=
  ![hybridHamiltonian (potentialB V₀ V₁) z.1, phasePhiB V₀ z.1]
theorem hybridIntegrableMapB_def (V₀ V₁ : ℝ) : hybridIntegrableMapB V₀ V₁ =
    fun z ↦ ![hybridHamiltonian (potentialB V₀ V₁) z.1, phasePhiB V₀ z.1] := by rfl
@[simp] theorem hybridIntegrableMapB_apply (V₀ V₁ : ℝ) (z : hybridPhaseDomain) :
    hybridIntegrableMapB V₀ V₁ z =
      ![hybridHamiltonian (potentialB V₀ V₁) z.1, phasePhiB V₀ z.1] := by rfl

/-- Energy–integral map `(H_C, Φ_C)` on `hybridPhaseDomain`. -/
noncomputable def hybridIntegrableMapC (V₀ V₁ : ℝ) (z : hybridPhaseDomain) : Fin 2 → ℝ :=
  ![hybridHamiltonian (potentialC V₀ V₁) z.1, phasePhiC V₀ V₁ z.1]
theorem hybridIntegrableMapC_def (V₀ V₁ : ℝ) : hybridIntegrableMapC V₀ V₁ =
    fun z ↦ ![hybridHamiltonian (potentialC V₀ V₁) z.1, phasePhiC V₀ V₁ z.1] := by rfl
@[simp] theorem hybridIntegrableMapC_apply (V₀ V₁ : ℝ) (z : hybridPhaseDomain) :
    hybridIntegrableMapC V₀ V₁ z =
      ![hybridHamiltonian (potentialC V₀ V₁) z.1, phasePhiC V₀ V₁ z.1] := by rfl

/-- Energy–integral map `(H_D, Φ_D)` on `hybridPhaseDomain`. -/
noncomputable def hybridIntegrableMapD (V₀ V₁ : ℝ) (z : hybridPhaseDomain) : Fin 2 → ℝ :=
  ![hybridHamiltonian (potentialD V₀ V₁) z.1, phasePhiD V₀ V₁ z.1]
theorem hybridIntegrableMapD_def (V₀ V₁ : ℝ) : hybridIntegrableMapD V₀ V₁ =
    fun z ↦ ![hybridHamiltonian (potentialD V₀ V₁) z.1, phasePhiD V₀ V₁ z.1] := by rfl
@[simp] theorem hybridIntegrableMapD_apply (V₀ V₁ : ℝ) (z : hybridPhaseDomain) :
    hybridIntegrableMapD V₀ V₁ z =
      ![hybridHamiltonian (potentialD V₀ V₁) z.1, phasePhiD V₀ V₁ z.1] := by rfl

/-- **Complete Liouville integrability for `potentialA`.** -/
theorem isIntegrableSystem_potentialA (V₀ : ℝ) :
    TauCeti.SmoothTwoForm.IsIntegrableSystem
      (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
      (hybridIntegrableMapA V₀) := by
  rw [hybridIntegrableMapA_def]
  refine isIntegrableSystem_hybrid
    (fun q ↦ q 0 ^ 2 * q 1 / 36) (fun q ↦ -(q 0 * q 1 * (1 + q 1) / 9))
    (fun q ↦ q 1 * (1 + q 1) ^ 2 / 9) (fun _ ↦ 0) (contDiffOn_potentialA V₀)
    (((cdP0.pow 2).mul cdP1).div_const 36)
    (((cdP0.mul cdP1).mul ((cdH 1).add cdP1)).div_const 9 |>.neg)
    ((cdP1.mul (((cdH 1).add cdP1).pow 2)).div_const 9) (cdH 0)
    (fun z hz ↦ by
      rw [phasePhiA_apply_hybridDomain ((mem_hybridPhaseDomain_iff z).2 hz)]
      simp only [quadMom]; ring)
    (fun z hz ↦ poissonBracket_hybridHamiltonian_phasePhiA V₀ hz) fun q hq ↦ ⟨proj2 0, ?_⟩
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  rw [momDet_proj0, show 1 / 12 * -(q 0 * q 1 * (1 + q 1) / 9) +
    q 1 / (3 * q 0) * (q 0 ^ 2 * q 1 / 36) = -(q 0 * q 1) / 108 by field_simp [ha0.ne']; ring]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha0.ne' hφ0.ne')) (by norm_num)

/-- **Complete Liouville integrability for `potentialB`.** -/
theorem isIntegrableSystem_potentialB (V₀ V₁ : ℝ) :
    TauCeti.SmoothTwoForm.IsIntegrableSystem
      (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
      (hybridIntegrableMapB V₀ V₁) := by
  rw [hybridIntegrableMapB_def]
  refine isIntegrableSystem_hybrid
    (fun _ ↦ 1 / 24) (fun q ↦ -(q 1 / (6 * q 0))) (fun q ↦ q 1 ^ 2 / (6 * q 0 ^ 2))
    (fun q ↦ -(V₀ * q 0 ^ 4)) (contDiffOn_potentialB V₀ V₁) (cdH (1 / 24))
    ((cdP1.div ((cdH 6).mul cdP0) fun q hq ↦ mul_ne_zero (by norm_num) (ha0_ne hq)).neg)
    ((cdP1.pow 2).div ((cdH 6).mul (cdP0.pow 2))
      fun q hq ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (ha0_ne hq)))
    ((cdH V₀).mul (cdP0.pow 4) |>.neg)
    (fun z hz ↦ by
      rw [phasePhiB_apply_hybridDomain V₀ ((mem_hybridPhaseDomain_iff z).2 hz)]
      simp only [quadMom]; field_simp [ha0_ne hz]; ring)
    (fun z hz ↦ poissonBracket_hybridHamiltonian_phasePhiB V₀ V₁ hz) fun q hq ↦ ⟨proj2 1, ?_⟩
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  rw [momDet_proj1, show -(q 1 / (3 * q 0)) * (q 1 ^ 2 / (6 * q 0 ^ 2)) -
    q 1 * (1 + q 1) / (3 * q 0 ^ 2) * -(q 1 / (6 * q 0)) =
    q 1 ^ 2 / (18 * q 0 ^ 3) by field_simp [ha0.ne']; ring]
  exact div_ne_zero (pow_ne_zero 2 hφ0.ne') (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0.ne'))

/-- **Complete Liouville integrability for `potentialC`.** -/
theorem isIntegrableSystem_potentialC (V₀ V₁ : ℝ) :
    TauCeti.SmoothTwoForm.IsIntegrableSystem
      (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
      (hybridIntegrableMapC V₀ V₁) := by
  have hc0 : ContDiffOn ℝ ∞ (fun q ↦ -killingPotentialC V₀ V₁ q) hybridDomain :=
    (((cdH (-(3 / 4 : ℝ))).mul (cdP0.pow 4)).mul
      (((cdH V₀).mul (((cdH 1).add ((cdH 6).mul cdP1)).add (cdP1.pow 2))).add
        (((cdH (16 * V₁)).mul cdS1).mul ((cdH 1).add cdP1)))).neg
  rw [hybridIntegrableMapC_def]
  refine isIntegrableSystem_hybrid
    (fun _ ↦ 0) (fun q ↦ -(Real.sqrt (q 1) / (2 * q 0)))
    (fun q ↦ q 1 * Real.sqrt (q 1) / q 0 ^ 2) (fun q ↦ -killingPotentialC V₀ V₁ q)
    (contDiffOn_potentialC V₀ V₁) (cdH 0)
    ((cdS1.div ((cdH 2).mul cdP0) fun q hq ↦ mul_ne_zero (by norm_num) (ha0_ne hq)).neg)
    ((cdP1.mul cdS1).div (cdP0.pow 2) fun q hq ↦ pow_ne_zero 2 (ha0_ne hq)) hc0
    (fun z hz ↦ by
      rw [phasePhiC_apply_hybridDomain V₀ V₁ ((mem_hybridPhaseDomain_iff z).2 hz)]
      simp only [quadMom]; ring)
    (fun z hz ↦ poissonBracket_hybridHamiltonian_phasePhiC V₀ V₁ hz) fun q hq ↦ ⟨proj2 0, ?_⟩
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  rw [momDet_proj0, show 1 / 12 * -(Real.sqrt (q 1) / (2 * q 0)) + q 1 / (3 * q 0) * 0 =
    -(Real.sqrt (q 1)) / (24 * q 0) by field_simp [ha0.ne']; ring]
  exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr hφ0).ne')
    (mul_ne_zero (by norm_num) ha0.ne')

/-- **Complete Liouville integrability for `potentialD`.** -/
theorem isIntegrableSystem_potentialD (V₀ V₁ : ℝ) :
    TauCeti.SmoothTwoForm.IsIntegrableSystem
      (TauCeti.SmoothForm.mpullback Subtype.val contMDiff_subtype_val
        (TauCeti.strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)).constSmooth)
      (hybridIntegrableMapD V₀ V₁) := by
  have hsq2 : ContDiffOn ℝ ∞ (fun q : Fin 2 → ℝ ↦ Real.sqrt (1 + q 1)) hybridDomain :=
    ((cdH 1).add cdP1).sqrt fun q hq ↦ by linarith [((mem_hybridDomain_iff q).1 hq).2]
  have hc0_1 := (((cdH ((2 / 3 : ℝ) * V₀)).mul (cdP0.pow 5)).mul cdS1).mul
    ((cdH 1).add ((cdH 2).mul cdP1))
  have hc0_2 := (((cdH (V₁ / 6)).mul (cdP0.pow 5)).mul
    ((cdH 1).add ((cdH 8).mul (cdP1.mul ((cdH 1).add cdP1))))).div hsq2 fun q hq ↦
      (Real.sqrt_pos.mpr (by linarith [((mem_hybridDomain_iff q).1 hq).2])).ne'
  rw [hybridIntegrableMapD_def]
  refine isIntegrableSystem_hybrid
    (fun q ↦ -(q 0 * Real.sqrt (q 1) / 72))
    (fun q ↦ Real.sqrt (q 1) * (1 + 2 * q 1) / 36)
    (fun q ↦ -(q 1 * (1 + q 1) * Real.sqrt (q 1) / (18 * q 0)))
    (fun q ↦ -killingPotentialD V₀ V₁ q) (contDiffOn_potentialD V₀ V₁)
    ((cdP0.mul cdS1).div_const 72 |>.neg)
    ((cdS1.mul ((cdH 1).add ((cdH 2).mul cdP1))).div_const 36)
    (((cdP1.mul ((cdH 1).add cdP1)).mul cdS1).div ((cdH 18).mul cdP0)
      (fun q hq ↦ mul_ne_zero (by norm_num) (ha0_ne hq)) |>.neg)
    ((hc0_1.add hc0_2).neg.congr fun q _ ↦ by simp [killingPotentialD_apply]; ring)
    (fun z hz ↦ by
      rw [phasePhiD_apply_hybridDomain V₀ V₁ ((mem_hybridPhaseDomain_iff z).2 hz)]
      simp only [quadMom]; field_simp [ha0_ne hz]; ring)
    (fun z hz ↦ poissonBracket_hybridHamiltonian_phasePhiD V₀ V₁ hz) fun q hq ↦ ⟨proj2 0, ?_⟩
  rcases (mem_hybridDomain_iff q).1 hq with ⟨ha0, hφ0⟩
  rw [momDet_proj0, show 1 / 12 * (Real.sqrt (q 1) * (1 + 2 * q 1) / 36) +
    q 1 / (3 * q 0) * -(q 0 * Real.sqrt (q 1) / 72) = Real.sqrt (q 1) / 432 by
    field_simp [ha0.ne']; ring]
  exact div_ne_zero (Real.sqrt_pos.mpr hφ0).ne' (by norm_num)

end Papers.arxiv_2011_05615
