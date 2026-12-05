module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Chun Liu, Andrei Tarfulea,
   "Positivity of temperature for some non-isothermal fluid models", arXiv:2011.07192,
   https://arxiv.org/abs/2011.07192, DOI: https://doi.org/10.1016/j.jde.2022.08.025. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07192.Defs
public import Papers.arxiv_2011_07192.ParabolicMaxPrinciple

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Maximum and Minimum Principles for the Thermal Ideal Gas Model

Section 4 of `arXiv:2011.07192`: algebraic roots `γ_±`, general conductivity reduction
`\eqref{eq:002}` and `\eqref{eq:G}` for weighted variables `f(ρ) ρ θ`, explicit power-law
reductions `G̃_±`, open-closed positivity bootstrap from initial data, and Theorem 4.1
(`thm:idmodel-maxmin`, including Parts I, II, repaired Part III, qualitative blow-up/vanishing
density bounds, and a constant-solution refutation of literal `\eqref{drate}`). All proofs use
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_07192.idealGasBeta`, `idealGasGenDiscrim`, `idealGasDiscrim`,
  `idealGasGammaPos`, `idealGasGammaNeg`, `idealGasGTilde`: Section 4 parameters and auxiliary
  coefficients.
- `Papers.arxiv_2011_07192.idealGas_weighted_pde_of_ode`: pointwise critical-point evolution
  equation `\eqref{eq:002}` / `\eqref{eq:G}` for general `κ₃ = κ₂ θ D(ρ)`.
- `Papers.arxiv_2011_07192.idealGasGTilde_rpow_eq`, `idealGasGTildePosFactor_neg`,
  `idealGasGTildeNegFactor_pos`: power-law simplification and definite signs for `G̃_±`.
- `Papers.arxiv_2011_07192.idealGas_positivity_of_initial_pos`: global positivity of `(ρ, θ)`
  on `[0, T) × ℝⁿ` from initial positivity alone.
- `Papers.arxiv_2011_07192.idealGas_maxMin`: Theorem 4.1 (Parts I, II, repaired III, and
  qualitative vanishing as `θ → ∞` or `θ → 0⁺`).
- `Papers.arxiv_2011_07192.not_idealGas_literal_drate`, `idealGas_hypotheses_nonvacuous`:
  counterexample to literal `\eqref{drate}` without initial-data multiplier and joint
  non-vacuity witness.

## Source correspondence

- `β`, generalized discriminant, and ODE `\eqref{eq:ODE}` (`main.tex:550, 628-663`).
- Weighted PDE reduction `\eqref{eq:002}`, `\eqref{eq:G}`, and Remark (`main.tex:569-686`).
- Power-law `G̃_±` reduction and sign proofs (`main.tex:688-716`).
- Theorem 4.1 (`thm:idmodel-maxmin`, `main.tex:531-547, 718-728`).

## Formalization Notes

- `main.tex:541-546` (`\eqref{drate}`): omits the initial-data-dependent multiplier `C > 0`
  (disproved in `not_idealGas_literal_drate`; repaired to `ρ ≤ C * min (θ^(-c₁)) (θ^(-c₂))`).
- `main.tex:642`: claims the ODE discriminant is bounded below by `(β^2 - 1) κ₂^2 ρ^2`, which
  fails for `κ₁ = 1, κ₂ = 10, β = 1.1, ρ = 1, D = 0.9` (disproved in
  `not_idealGasGenDiscrim_ge_paper_bound`; sharp lower bound `4 (β - 1) κ₁^2 r^2` proved in
  `idealGasGenDiscrim_ge`).
- `main.tex:709`: writes `+ 4 \tilde{D}` instead of `+ 4 \tilde{D}^2`.
- `main.tex:714`: writes `\kappa_2` instead of `\kappa_1`.
-/

public section

namespace Papers.arxiv_2011_07192

open Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Constants, Discriminants, and Quadratic Roots -/

section ConstantsAndRoots

/-- Rescaled parameter `β = 1 + κ₁ / κ₂` for the ideal gas system. -/
noncomputable def idealGasBeta (κ₁ κ₂ : ℝ) : ℝ := 1 + κ₁ / κ₂

lemma idealGasBeta_def : idealGasBeta = fun κ₁ κ₂ ↦ 1 + κ₁ / κ₂ := by rfl

@[simp]
lemma idealGasBeta_apply (κ₁ κ₂ : ℝ) : idealGasBeta κ₁ κ₂ = 1 + κ₁ / κ₂ := by rfl

/-- When `κ₁ > 0` and `κ₂ > 0`, `β = 1 + κ₁ / κ₂ > 1`. -/
theorem one_lt_idealGasBeta {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    1 < idealGasBeta κ₁ κ₂ := by
  rw [idealGasBeta_apply, lt_add_iff_pos_right]; exact div_pos hκ₁ hκ₂

/-- Discriminant of the general weight ODE for conductivity `κ₂ θ D(ρ)`. -/
noncomputable def idealGasGenDiscrim (β κ₁ D r : ℝ) : ℝ :=
  β ^ 2 * κ₁ ^ 2 * r ^ 2 + 2 * (β - 2) * κ₁ * r * D + D ^ 2

lemma idealGasGenDiscrim_def :
    idealGasGenDiscrim =
      fun β κ₁ D r ↦ β ^ 2 * κ₁ ^ 2 * r ^ 2 + 2 * (β - 2) * κ₁ * r * D + D ^ 2 := by rfl

@[simp]
lemma idealGasGenDiscrim_apply (β κ₁ D r : ℝ) :
    idealGasGenDiscrim β κ₁ D r =
      β ^ 2 * κ₁ ^ 2 * r ^ 2 + 2 * (β - 2) * κ₁ * r * D + D ^ 2 := by rfl

/-- Sharp lower bound `4 (β - 1) κ₁^2 r^2 ≤ idealGasGenDiscrim β κ₁ D r`. -/
theorem idealGasGenDiscrim_ge (β κ₁ D r : ℝ) :
    4 * (β - 1) * κ₁ ^ 2 * r ^ 2 ≤ idealGasGenDiscrim β κ₁ D r := by
  rw [idealGasGenDiscrim_apply]
  linarith [sq_nonneg ((β - 2) * κ₁ * r + D)]

/-- Counterexample refuting the lower bound `(β^2 - 1) κ₂^2 r^2` from the source paper. -/
theorem not_idealGasGenDiscrim_ge_paper_bound :
    ∃ κ₁ κ₂ D r : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < D ∧ 0 < r ∧
      idealGasGenDiscrim (idealGasBeta κ₁ κ₂) κ₁ D r <
        (idealGasBeta κ₁ κ₂ ^ 2 - 1) * κ₂ ^ 2 * r ^ 2 := by
  refine ⟨1, 10, 0.9, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [idealGasBeta_apply, idealGasGenDiscrim_apply]; norm_num

/-- Discriminant `(β + D₀)^2 - 4 D₀` for the linear conductivity `D(r) = κ₁ D₀ r`. -/
noncomputable def idealGasDiscrim (β D₀ : ℝ) : ℝ := (β + D₀) ^ 2 - 4 * D₀

lemma idealGasDiscrim_def : idealGasDiscrim = fun β D₀ ↦ (β + D₀) ^ 2 - 4 * D₀ := by rfl

@[simp]
lemma idealGasDiscrim_apply (β D₀ : ℝ) :
    idealGasDiscrim β D₀ = (β + D₀) ^ 2 - 4 * D₀ := by rfl

/-- Strict positivity of `idealGasDiscrim β D₀` whenever `1 < β`. -/
theorem idealGasDiscrim_pos {β D₀ : ℝ} (hβ : 1 < β) : 0 < idealGasDiscrim β D₀ := by
  rw [idealGasDiscrim_apply]; linarith [sq_nonneg (β + D₀ - 2)]

/-- Larger quadratic root `γ_+ = (-(β + D₀) + √idealGasDiscrim) / 2`. -/
noncomputable def idealGasGammaPos (β D₀ : ℝ) : ℝ :=
  (-(β + D₀) + Real.sqrt (idealGasDiscrim β D₀)) / 2

lemma idealGasGammaPos_def :
    idealGasGammaPos = fun β D₀ ↦ (-(β + D₀) + Real.sqrt (idealGasDiscrim β D₀)) / 2 := by rfl

@[simp]
lemma idealGasGammaPos_apply (β D₀ : ℝ) :
    idealGasGammaPos β D₀ = (-(β + D₀) + Real.sqrt (idealGasDiscrim β D₀)) / 2 := by rfl

/-- Smaller quadratic root `γ_- = (-(β + D₀) - √idealGasDiscrim) / 2`. -/
noncomputable def idealGasGammaNeg (β D₀ : ℝ) : ℝ :=
  (-(β + D₀) - Real.sqrt (idealGasDiscrim β D₀)) / 2

lemma idealGasGammaNeg_def :
    idealGasGammaNeg = fun β D₀ ↦ (-(β + D₀) - Real.sqrt (idealGasDiscrim β D₀)) / 2 := by rfl

@[simp]
lemma idealGasGammaNeg_apply (β D₀ : ℝ) :
    idealGasGammaNeg β D₀ = (-(β + D₀) - Real.sqrt (idealGasDiscrim β D₀)) / 2 := by rfl

/-- Sum of the roots `γ_+ + γ_- = -(β + D₀)`. -/
theorem idealGasGammaPos_add_neg (β D₀ : ℝ) :
    idealGasGammaPos β D₀ + idealGasGammaNeg β D₀ = -(β + D₀) := by
  simp only [idealGasGammaPos_apply, idealGasGammaNeg_apply]; ring

/-- Product of the roots `γ_+ * γ_- = D₀` when `1 < β`. -/
theorem idealGasGammaPos_mul_neg {β D₀ : ℝ} (hβ : 1 < β) :
    idealGasGammaPos β D₀ * idealGasGammaNeg β D₀ = D₀ := by
  have hd : 0 ≤ idealGasDiscrim β D₀ := (idealGasDiscrim_pos hβ).le
  calc idealGasGammaPos β D₀ * idealGasGammaNeg β D₀
      = ((β + D₀) ^ 2 - Real.sqrt (idealGasDiscrim β D₀) ^ 2) / 4 := by
        simp only [idealGasGammaPos_apply, idealGasGammaNeg_apply]; ring
    _ = ((β + D₀) ^ 2 - ((β + D₀) ^ 2 - 4 * D₀)) / 4 := by
        rw [Real.sq_sqrt hd, idealGasDiscrim_apply]
    _ = D₀ := by ring

/-- Quadratic equation satisfied by `γ_+`. -/
theorem idealGasGammaPos_sq {β D₀ : ℝ} (hβ : 1 < β) :
    idealGasGammaPos β D₀ ^ 2 + (β + D₀) * idealGasGammaPos β D₀ + D₀ = 0 := by
  have hsum : β + D₀ = -(idealGasGammaPos β D₀ + idealGasGammaNeg β D₀) := by
    linarith [idealGasGammaPos_add_neg β D₀]
  calc idealGasGammaPos β D₀ ^ 2 + (β + D₀) * idealGasGammaPos β D₀ + D₀
      = -(idealGasGammaPos β D₀ * idealGasGammaNeg β D₀) + D₀ := by rw [hsum]; ring
    _ = 0 := by rw [idealGasGammaPos_mul_neg hβ]; ring

/-- Quadratic equation satisfied by `γ_-`. -/
theorem idealGasGammaNeg_sq {β D₀ : ℝ} (hβ : 1 < β) :
    idealGasGammaNeg β D₀ ^ 2 + (β + D₀) * idealGasGammaNeg β D₀ + D₀ = 0 := by
  have hsum : β + D₀ = -(idealGasGammaPos β D₀ + idealGasGammaNeg β D₀) := by
    linarith [idealGasGammaPos_add_neg β D₀]
  calc idealGasGammaNeg β D₀ ^ 2 + (β + D₀) * idealGasGammaNeg β D₀ + D₀
      = -(idealGasGammaPos β D₀ * idealGasGammaNeg β D₀) + D₀ := by rw [hsum]; ring
    _ = 0 := by rw [idealGasGammaPos_mul_neg hβ]; ring

/-- Negativity `γ_+ < 0` for `1 < β` and `0 < D₀`. -/
theorem idealGasGammaPos_neg {β D₀ : ℝ} (hβ : 1 < β) (hD₀ : 0 < D₀) :
    idealGasGammaPos β D₀ < 0 := by
  rw [idealGasGammaPos_apply]
  have hs : Real.sqrt (idealGasDiscrim β D₀) < β + D₀ :=
    (Real.sqrt_lt' (by linarith)).mpr (by rw [idealGasDiscrim_apply]; linarith)
  linarith

/-- Negativity `γ_- < 0` for `1 < β` and `0 < D₀`. -/
theorem idealGasGammaNeg_neg {β D₀ : ℝ} (hβ : 1 < β) (hD₀ : 0 < D₀) :
    idealGasGammaNeg β D₀ < 0 := by
  rw [idealGasGammaNeg_apply]; linarith [Real.sqrt_nonneg (idealGasDiscrim β D₀)]

/-- Positivity `0 < 1 + γ_+` whenever `1 < β`. -/
theorem idealGasGammaPos_add_one_pos {β D₀ : ℝ} (hβ : 1 < β) :
    0 < 1 + idealGasGammaPos β D₀ := by
  rw [idealGasGammaPos_apply]
  have hdisc := idealGasDiscrim_pos (D₀ := D₀) hβ
  have hlt : β + D₀ - 2 < Real.sqrt (idealGasDiscrim β D₀) := by
    by_cases hsign : β + D₀ - 2 < 0
    · exact hsign.trans (Real.sqrt_pos.mpr hdisc)
    · exact Real.lt_sqrt_of_sq_lt (by rw [idealGasDiscrim_apply]; linarith)
  linarith

/-- Negativity `1 + γ_- < 0` whenever `1 < β`. -/
theorem idealGasGammaNeg_add_one_neg {β D₀ : ℝ} (hβ : 1 < β) :
    1 + idealGasGammaNeg β D₀ < 0 := by
  rw [idealGasGammaNeg_apply]
  have hdisc := idealGasDiscrim_pos (D₀ := D₀) hβ
  have hlt : 2 - (β + D₀) < Real.sqrt (idealGasDiscrim β D₀) := by
    by_cases hsign : 2 - (β + D₀) < 0
    · exact hsign.trans (Real.sqrt_pos.mpr hdisc)
    · exact Real.lt_sqrt_of_sq_lt (by rw [idealGasDiscrim_apply]; linarith)
  linarith

/-- Strict separation `0 < γ_+ - γ_-` whenever `1 < β`. -/
theorem idealGasGammaPos_sub_neg_pos {β D₀ : ℝ} (hβ : 1 < β) :
    0 < idealGasGammaPos β D₀ - idealGasGammaNeg β D₀ := by
  rw [idealGasGammaPos_apply, idealGasGammaNeg_apply]
  linarith [Real.sqrt_pos.mpr (idealGasDiscrim_pos (D₀ := D₀) hβ)]

end ConstantsAndRoots

/-! ### General `D(ρ)` PDE Reduction -/

section GeneralReduction

/-- The coefficient `G̃` multiplying `‖∇ₓ θ‖²` in `\eqref{eq:002}` and `\eqref{eq:G}`. -/
noncomputable def idealGasGTilde (β κ₁ : ℝ) (D f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (f r * D r / (deriv f r * r ^ 2)) *
      ((f r * r) ^ 2 * (2 * deriv f r + deriv (deriv f) r * r) /
          (deriv f r * r + f r) ^ 2 -
        2 * (f r * r)) +
    (f r * D r + (β - 2) * κ₁ * f r * r -
      (deriv D r + κ₁ * (3 * β - 2)) * ((f r) ^ 2 * r / (deriv f r * r + f r)))

lemma idealGasGTilde_def (β κ₁ : ℝ) (D f : ℝ → ℝ) :
    idealGasGTilde β κ₁ D f = fun r ↦
      (f r * D r / (deriv f r * r ^ 2)) *
          ((f r * r) ^ 2 * (2 * deriv f r + deriv (deriv f) r * r) /
              (deriv f r * r + f r) ^ 2 -
            2 * (f r * r)) +
        (f r * D r + (β - 2) * κ₁ * f r * r -
          (deriv D r + κ₁ * (3 * β - 2)) * ((f r) ^ 2 * r / (deriv f r * r + f r))) := by
  rfl

@[simp]
lemma idealGasGTilde_apply (β κ₁ : ℝ) (D f : ℝ → ℝ) (r : ℝ) :
    idealGasGTilde β κ₁ D f r =
      (f r * D r / (deriv f r * r ^ 2)) *
          ((f r * r) ^ 2 * (2 * deriv f r + deriv (deriv f) r * r) /
              (deriv f r * r + f r) ^ 2 -
            2 * (f r * r)) +
        (f r * D r + (β - 2) * κ₁ * f r * r -
          (deriv D r + κ₁ * (3 * β - 2)) * ((f r) ^ 2 * r / (deriv f r * r + f r))) := by
  rfl

/-- General critical-point reduction `\eqref{eq:002}` and `\eqref{eq:G}` for the ideal gas
system with conductivity `κ₃ = κ₂ θ D(ρ)` and a weight `f` solving `\eqref{eq:ODE}`. -/
theorem idealGas_weighted_pde_of_ode {n : ℕ} {T κ₁ κ₂ : ℝ} {D f : ℝ → ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hκ₂ : κ₂ ≠ 0) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hpde : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₂ * θ p * D (ρ p)) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x₀)) (hθ_pos : 0 < θ (t, x₀))
    (hD : DifferentiableAt ℝ D (ρ (t, x₀))) (hf : ContDiffAt ℝ 2 f (ρ (t, x₀)))
    (hode : κ₁ * deriv f (ρ (t, x₀)) * ρ (t, x₀) +
        idealGasBeta κ₁ κ₂ * κ₁ * f (ρ (t, x₀)) +
        f (ρ (t, x₀)) * D (ρ (t, x₀)) / ρ (t, x₀) +
        f (ρ (t, x₀)) ^ 2 * D (ρ (t, x₀)) / (deriv f (ρ (t, x₀)) * ρ (t, x₀) ^ 2) = 0)
    (hf'_neg : deriv f (ρ (t, x₀)) < 0)
    (hc : deriv f (ρ (t, x₀)) * ρ (t, x₀) + f (ρ (t, x₀)) ≠ 0)
    (hcrit : spaceGrad (fun p ↦ f (ρ p) * ρ p * θ p) t x₀ = 0) :
    timeDeriv (Ico 0 T) (fun p ↦ f (ρ p) * ρ p * θ p) t x₀ =
      θ (t, x₀) *
          (-(f (ρ (t, x₀)) * D (ρ (t, x₀)) / (deriv f (ρ (t, x₀)) * ρ (t, x₀) ^ 2))) *
          spaceLaplacian (fun p ↦ f (ρ p) * ρ p * θ p) t x₀ +
        idealGasGTilde (idealGasBeta κ₁ κ₂) κ₁ D f (ρ (t, x₀)) * ‖spaceGrad θ t x₀‖ ^ 2 := by
  have hFd : DifferentiableAt ℝ f (ρ (t, x₀)) := hf.differentiableAt (by simp)
  have hρd := hρ.differentiableAt_space ht x₀
  have hθd := hθ.differentiableAt_space ht x₀
  have hcr := spaceGrad_rho_eq_of_weight_crit hρ hθ ht x₀ hFd hcrit hc hθ_pos.ne'
  have hlap_w := spaceLaplacian_weight_mul_of_crit hρ hθ ht x₀ hf hcrit hc hθ_pos.ne'
  have htime_w := timeDeriv_weight_mul hρ hθ ht x₀ hFd
  obtain ⟨hmass, henergy⟩ := (isIdealGasPDE_iff.mp hpde) t ht x₀
  have hρ2 : ContDiffAt ℝ 2 (fun y ↦ ρ (t, y)) x₀ :=
    (hρ.contDiff_space ht).contDiffAt.of_le (by simp)
  have hθ2 : ContDiffAt ℝ 2 (fun y ↦ θ (t, y)) x₀ :=
    (hθ.contDiff_space ht).contDiffAt.of_le (by simp)
  have hlap_prod : spaceLaplacian (fun p ↦ ρ p * θ p) t x₀ =
      ρ (t, x₀) * spaceLaplacian θ t x₀ +
        2 * ⟪spaceGrad ρ t x₀, spaceGrad θ t x₀⟫_ℝ +
        θ (t, x₀) * spaceLaplacian ρ t x₀ := by
    simpa [spaceLaplacian_apply, spaceGrad_apply] using hρ2.laplacian_fun_mul hθ2
  have hgrad_prod : spaceGrad (fun p ↦ ρ p * θ p) t x₀ =
      ρ (t, x₀) • spaceGrad θ t x₀ + θ (t, x₀) • spaceGrad ρ t x₀ := by
    rw [spaceGrad_apply, gradient, fderiv_fun_mul hρd hθd, map_add, map_smul, map_smul]
    simp [gradient, spaceGrad_apply]
  have hdiv1 : spaceDiv (fun p ↦ θ p • spaceGrad (fun q ↦ ρ q * θ q) p.1 p.2) t x₀ =
      ⟪spaceGrad θ t x₀, spaceGrad (fun q ↦ ρ q * θ q) t x₀⟫_ℝ +
        θ (t, x₀) * spaceLaplacian (fun q ↦ ρ q * θ q) t x₀ :=
    spaceDiv_smul_spaceGrad hθd (hρ.mul hθ) ht
  have hDρd : DifferentiableAt ℝ (fun y ↦ D (ρ (t, y))) x₀ := hD.comp x₀ hρd
  have hφd : DifferentiableAt ℝ (fun y ↦ κ₂ * θ (t, y) * D (ρ (t, y))) x₀ :=
    (hθd.const_mul κ₂).mul hDρd
  have hgrad_φ : spaceGrad (fun p ↦ κ₂ * θ p * D (ρ p)) t x₀ =
      (κ₂ * D (ρ (t, x₀))) • spaceGrad θ t x₀ +
        (κ₂ * θ (t, x₀) * deriv D (ρ (t, x₀))) • spaceGrad ρ t x₀ := by
    have hD_grad : ∇ (fun y ↦ D (ρ (t, y))) x₀ =
        deriv D (ρ (t, x₀)) • spaceGrad ρ t x₀ := by
      simpa [spaceGrad_apply, Function.comp_def] using
        (hD.hasDerivAt.comp_hasGradientAt (g := fun y ↦ ρ (t, y)) hρd.hasGradientAt).gradient
    have hκθ_grad : ∇ (fun y ↦ κ₂ * θ (t, y)) x₀ = κ₂ • spaceGrad θ t x₀ := by
      change ∇ (κ₂ • fun y ↦ θ (t, y)) x₀ = κ₂ • spaceGrad θ t x₀
      simpa [spaceGrad_apply] using TauCeti.gradient_const_smul κ₂ (f := fun y ↦ θ (t, y))
    rw [spaceGrad_apply, gradient, fderiv_fun_mul (hθd.const_mul κ₂) hDρd, map_add, map_smul,
      map_smul]
    change (κ₂ * θ (t, x₀)) • ∇ (fun y ↦ D (ρ (t, y))) x₀ +
        D (ρ (t, x₀)) • ∇ (fun y ↦ κ₂ * θ (t, y)) x₀ = _
    rw [hD_grad, hκθ_grad, smul_smul, smul_smul, add_comm, mul_comm (D _)]
  have hdiv2 : spaceDiv (fun p ↦ (κ₂ * θ p * D (ρ p)) • spaceGrad θ p.1 p.2) t x₀ =
      ⟪spaceGrad (fun p ↦ κ₂ * θ p * D (ρ p)) t x₀, spaceGrad θ t x₀⟫_ℝ +
        κ₂ * θ (t, x₀) * D (ρ (t, x₀)) * spaceLaplacian θ t x₀ :=
    spaceDiv_smul_spaceGrad hφd hθ ht
  have hinner_ρθ : ⟪spaceGrad ρ t x₀, spaceGrad θ t x₀⟫_ℝ =
      (-(f (ρ (t, x₀)) * ρ (t, x₀)) /
        ((deriv f (ρ (t, x₀)) * ρ (t, x₀) + f (ρ (t, x₀))) * θ (t, x₀))) *
        ‖spaceGrad θ t x₀‖ ^ 2 := by
    rw [hcr, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hinner_θρ : ⟪spaceGrad θ t x₀, spaceGrad ρ t x₀⟫_ℝ =
      (-(f (ρ (t, x₀)) * ρ (t, x₀)) /
        ((deriv f (ρ (t, x₀)) * ρ (t, x₀) + f (ρ (t, x₀))) * θ (t, x₀))) *
        ‖spaceGrad θ t x₀‖ ^ 2 := by
    rw [real_inner_comm, hinner_ρθ]
  rw [hdiv1, hgrad_prod, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hinner_θρ, hlap_prod, hinner_ρθ] at henergy
  rw [hdiv2, hgrad_φ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hinner_ρθ] at henergy
  rw [hmass, hlap_prod, hinner_ρθ] at htime_w
  set r := ρ (t, x₀); set ϑ := θ (t, x₀); set f₀ := f r; set f' := deriv f r
  set f'' := deriv (deriv f) r; set D₀ := D r; set D' := deriv D r; set c := f' * r + f₀
  set Lr := spaceLaplacian ρ t x₀; set Lt := spaceLaplacian θ t x₀
  set g2 := ‖spaceGrad θ t x₀‖ ^ 2
  have hr_ne : r ≠ 0 := hρ_pos.ne'; have hϑ_ne : ϑ ≠ 0 := hθ_pos.ne'
  have hf'_ne : f' ≠ 0 := hf'_neg.ne; have hc_ne : c ≠ 0 := hc
  have hβ : idealGasBeta κ₁ κ₂ * κ₂ = κ₁ + κ₂ := by
    rw [idealGasBeta_apply]; field_simp; ring
  have hode_mul : κ₁ * f' ^ 2 * r ^ 3 + idealGasBeta κ₁ κ₂ * κ₁ * f₀ * f' * r ^ 2 +
      f₀ * D₀ * f' * r + f₀ ^ 2 * D₀ = 0 := by
    have h0' : (κ₁ * f' * r + idealGasBeta κ₁ κ₂ * κ₁ * f₀ + f₀ * D₀ / r +
        f₀ ^ 2 * D₀ / (f' * r ^ 2)) * (f' * r ^ 2) = 0 := by
      rw [← zero_mul (f' * r ^ 2)]
      exact congr_arg (· * (f' * r ^ 2)) hode
    field_simp [hr_ne, hf'_ne] at h0'
    linarith
  have htime_prod : κ₂ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x₀ =
      κ₁ * (κ₁ + κ₂) * (r * g2 + ϑ * (-(f₀ * r) / (c * ϑ) * g2) +
        ϑ * (r * Lt + 2 * (-(f₀ * r) / (c * ϑ) * g2) + ϑ * Lr)) +
      (κ₂ * D₀ * g2 + κ₂ * ϑ * D' * (-(f₀ * r) / (c * ϑ) * g2) + κ₂ * ϑ * D₀ * Lt) := by
    linarith [henergy]
  apply mul_left_cancel₀ hκ₂
  rw [htime_w, hlap_w, idealGasGTilde_apply]
  change κ₂ * (ϑ * f' * r * (κ₁ * (r * Lt + 2 * (-(f₀ * r) / (c * ϑ) * g2) + ϑ * Lr)) +
      f₀ * timeDeriv (Ico 0 T) (fun p ↦ ρ p * θ p) t x₀) =
    κ₂ * (ϑ * -(f₀ * D₀ / (f' * r ^ 2)) * (g2 / ϑ *
        ((f₀ * r) ^ 2 * (2 * f' + f'' * r) / c ^ 2 - 2 * (f₀ * r)) +
        c * ϑ * Lr + f₀ * r * Lt) +
      ((f₀ * D₀ / (f' * r ^ 2)) * ((f₀ * r) ^ 2 * (2 * f' + f'' * r) / c ^ 2 - 2 * (f₀ * r)) +
        (f₀ * D₀ + (idealGasBeta κ₁ κ₂ - 2) * κ₁ * f₀ * r -
          (D' + κ₁ * (3 * idealGasBeta κ₁ κ₂ - 2)) * (f₀ ^ 2 * r / c))) * g2)
  rw [mul_add, mul_left_comm κ₂ f₀, htime_prod, show κ₁ * (κ₁ + κ₂) =
    idealGasBeta κ₁ κ₂ * κ₁ * κ₂ by rw [← hβ]; ring]
  field_simp [hκ₂, hr_ne, hϑ_ne, hf'_ne, hc_ne]
  linear_combination ϑ * (ϑ * Lr * c ^ 2 + r * Lt * c ^ 2) * hode_mul

end GeneralReduction

/-! ### Explicit Power-Law `G̃_±` Reduction and Signs -/

section PowerLawReduction

/-- On `0 < r`, `f(s) = s^γ` with `D(s) = κ₁ D₀ s` and `γ^2 + (β + D₀) γ + D₀ = 0` simplifies
`idealGasGTilde` to `κ₁ r^γ r ((D₀ (1 + γ) + β γ) / (1 + γ))`. -/
theorem idealGasGTilde_rpow_eq {β κ₁ D₀ γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0) (hγ1 : 1 + γ ≠ 0)
    (hquad : γ ^ 2 + (β + D₀) * γ + D₀ = 0) :
    idealGasGTilde β κ₁ (fun s ↦ κ₁ * D₀ * s) (fun s ↦ s ^ γ) r =
      κ₁ * r ^ γ * r * ((D₀ * (1 + γ) + β * γ) / (1 + γ)) := by
  rw [idealGasGTilde_apply]
  have hf1 : deriv (fun s : ℝ ↦ s ^ γ) r = γ * r ^ (γ - 1) := Real.deriv_rpow_const r γ
  have hf2 : deriv (deriv (fun s : ℝ ↦ s ^ γ)) r = γ * (γ - 1) * r ^ (γ - 2) := by
    rw [Real.deriv_rpow_const' γ,
      deriv_const_mul γ ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt),
      Real.deriv_rpow_const r (γ - 1), show γ - 1 - 1 = γ - 2 by ring]
    ring
  have hD1 : deriv (fun s : ℝ ↦ κ₁ * D₀ * s) r = κ₁ * D₀ := by
    simp
  have hr1 : r ^ (γ - 1) * r = r ^ γ := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hr2 : r ^ (γ - 2) * r ^ 2 = r ^ γ := by
    have hpow2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
    rw [← hpow2, ← Real.rpow_add hr, sub_add_cancel]
  rw [hf1, hf2, hD1]
  have hfr_pos : 0 < r ^ γ := Real.rpow_pos_of_pos hr γ
  have hf'r : γ * r ^ (γ - 1) * r = γ * r ^ γ := by rw [mul_assoc, hr1]
  have hf''r2 : γ * (γ - 1) * r ^ (γ - 2) * r ^ 2 = γ * (γ - 1) * r ^ γ := by
    rw [mul_assoc, hr2]
  have hden : γ * r ^ (γ - 1) * r + r ^ γ = (1 + γ) * r ^ γ := by rw [hf'r]; ring
  have hnum : r * (2 * (γ * r ^ (γ - 1)) + γ * (γ - 1) * r ^ (γ - 2) * r) =
      γ * (1 + γ) * r ^ γ := by
    calc r * (2 * (γ * r ^ (γ - 1)) + γ * (γ - 1) * r ^ (γ - 2) * r)
        = 2 * (γ * r ^ (γ - 1) * r) + γ * (γ - 1) * r ^ (γ - 2) * r ^ 2 := by ring
      _ = 2 * (γ * r ^ γ) + γ * (γ - 1) * r ^ γ := by rw [hf'r, hf''r2]
      _ = γ * (1 + γ) * r ^ γ := by ring
  have hrew : (r ^ γ * r) ^ 2 * (2 * (γ * r ^ (γ - 1)) + γ * (γ - 1) * r ^ (γ - 2) * r) =
      (r ^ γ) ^ 2 * r * (r * (2 * (γ * r ^ (γ - 1)) + γ * (γ - 1) * r ^ (γ - 2) * r)) := by
    ring
  have hden2 : γ * r ^ (γ - 1) * r ^ 2 = γ * r ^ γ * r := by
    calc γ * r ^ (γ - 1) * r ^ 2 = (γ * r ^ (γ - 1) * r) * r := by ring
      _ = γ * r ^ γ * r := by rw [hf'r]
  rw [hden, hden2, hrew, hnum]
  field_simp [hr.ne', hfr_pos.ne', hγ, hγ1]
  linear_combination -2 * κ₁ * hquad

/-- Strict negativity of the `G̃_+` coefficient factor for `1 < β` and `0 < D₀`. -/
theorem idealGasGTildePosFactor_neg {β D₀ : ℝ} (hβ : 1 < β) (hD₀ : 0 < D₀) :
    (D₀ * (1 + idealGasGammaPos β D₀) + β * idealGasGammaPos β D₀) /
      (1 + idealGasGammaPos β D₀) < 0 := by
  have h1 : 0 < 1 + idealGasGammaPos β D₀ := idealGasGammaPos_add_one_pos hβ
  refine div_neg_of_neg_of_pos ?_ h1
  have hdisc := idealGasDiscrim_pos (D₀ := D₀) hβ
  have hrhs_pos : 0 < (D₀ + β) ^ 2 - 2 * D₀ := by nlinarith
  have hsq : ((D₀ + β) * Real.sqrt (idealGasDiscrim β D₀)) ^ 2 <
      ((D₀ + β) ^ 2 - 2 * D₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdisc.le, idealGasDiscrim_apply]
    have h4 : 0 < 4 * D₀ ^ 2 := by positivity
    linarith [show (D₀ + β) ^ 2 * ((β + D₀) ^ 2 - 4 * D₀) =
        ((D₀ + β) ^ 2 - 2 * D₀) ^ 2 - 4 * D₀ ^ 2 by ring]
  have hlt : (D₀ + β) * Real.sqrt (idealGasDiscrim β D₀) < (D₀ + β) ^ 2 - 2 * D₀ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ D₀ + β) (Real.sqrt_nonneg (idealGasDiscrim β D₀))]
  rw [idealGasGammaPos_apply]
  linarith

/-- Strict positivity of the `G̃_-` coefficient factor for `1 < β` and `0 < D₀`. -/
theorem idealGasGTildeNegFactor_pos {β D₀ : ℝ} (hβ : 1 < β) (hD₀ : 0 < D₀) :
    0 < (D₀ * (1 + idealGasGammaNeg β D₀) + β * idealGasGammaNeg β D₀) /
      (1 + idealGasGammaNeg β D₀) := by
  have h1 : 1 + idealGasGammaNeg β D₀ < 0 := idealGasGammaNeg_add_one_neg hβ
  refine div_pos_of_neg_of_neg ?_ h1
  have hdisc := idealGasDiscrim_pos (D₀ := D₀) hβ
  have hsqrt : 0 < (D₀ + β) * Real.sqrt (idealGasDiscrim β D₀) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hdisc)
  have hpos : 0 < (D₀ + β) ^ 2 - 2 * D₀ := by nlinarith
  rw [idealGasGammaNeg_apply]
  linarith

private theorem rpow_ode_of_quad {κ₁ κ₂ D₀ γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0)
    (hquad : γ ^ 2 + (idealGasBeta κ₁ κ₂ + D₀) * γ + D₀ = 0) :
    κ₁ * deriv (fun s : ℝ ↦ s ^ γ) r * r +
        idealGasBeta κ₁ κ₂ * κ₁ * (r ^ γ) +
        (r ^ γ) * (κ₁ * D₀ * r) / r +
        (r ^ γ) ^ 2 * (κ₁ * D₀ * r) / (deriv (fun s : ℝ ↦ s ^ γ) r * r ^ 2) = 0 := by
  rw [Real.deriv_rpow_const r γ]
  have hr1 : r ^ (γ - 1) * r = r ^ γ := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hden : γ * r ^ (γ - 1) * r ^ 2 = γ * r ^ γ * r := by
    calc γ * r ^ (γ - 1) * r ^ 2 = γ * (r ^ (γ - 1) * r) * r := by ring
      _ = γ * r ^ γ * r := by rw [hr1]
  have hr_pos : 0 < r ^ γ := Real.rpow_pos_of_pos hr γ
  rw [show κ₁ * (γ * r ^ (γ - 1)) * r = κ₁ * γ * (r ^ (γ - 1) * r) by ring, hr1, hden]
  field_simp [hr.ne', hr_pos.ne', hγ]
  linear_combination κ₁ * r ^ γ * hquad

private theorem timeDeriv_rpow_weight_eq {n : ℕ} {T κ₁ κ₂ Dtilde γ : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hκ₂ : 0 < κ₂) (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hpde : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x₀)) (hθ_pos : 0 < θ (t, x₀))
    (hγ_neg : γ < 0) (hγ1 : 1 + γ ≠ 0)
    (hquad : γ ^ 2 + (idealGasBeta κ₁ κ₂ + Dtilde / κ₂) * γ + Dtilde / κ₂ = 0)
    (hcrit : spaceGrad (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ = 0) :
    timeDeriv (Ico 0 T) (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ =
      θ (t, x₀) *
          (-(ρ (t, x₀) ^ γ * (κ₁ * (Dtilde / κ₂) * ρ (t, x₀)) /
            (deriv (fun s : ℝ ↦ s ^ γ) (ρ (t, x₀)) * ρ (t, x₀) ^ 2))) *
          spaceLaplacian (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ +
        (κ₁ * ρ (t, x₀) ^ γ * ρ (t, x₀) *
          ((Dtilde / κ₂ * (1 + γ) + idealGasBeta κ₁ κ₂ * γ) / (1 + γ))) *
          ‖spaceGrad θ t x₀‖ ^ 2 := by
  let D : ℝ → ℝ := fun s ↦ κ₁ * (Dtilde / κ₂) * s
  have hpde' : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₂ * θ p * D (ρ p)) ρ θ := by
    convert hpde using 2 with p
    dsimp [D]
    field_simp [hκ₂.ne']
  have hD : DifferentiableAt ℝ D (ρ (t, x₀)) :=
    (differentiableAt_id.const_mul _).comp (ρ (t, x₀)) differentiableAt_id
  have hf : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ γ) (ρ (t, x₀)) :=
    Real.contDiffAt_rpow_const_of_ne hρ_pos.ne'
  have hf'_neg : deriv (fun s : ℝ ↦ s ^ γ) (ρ (t, x₀)) < 0 := by
    rw [Real.deriv_rpow_const (ρ (t, x₀)) γ]
    exact mul_neg_of_neg_of_pos hγ_neg (Real.rpow_pos_of_pos hρ_pos _)
  have hc : deriv (fun s : ℝ ↦ s ^ γ) (ρ (t, x₀)) * ρ (t, x₀) + (ρ (t, x₀)) ^ γ ≠ 0 := by
    rw [Real.deriv_rpow_const (ρ (t, x₀)) γ, mul_assoc,
      ← Real.rpow_add_one hρ_pos.ne', sub_add_cancel]
    have heq : γ * (ρ (t, x₀)) ^ γ + (ρ (t, x₀)) ^ γ = (1 + γ) * (ρ (t, x₀)) ^ γ := by ring
    rw [heq]
    exact mul_ne_zero hγ1 (Real.rpow_pos_of_pos hρ_pos γ).ne'
  have hred := idealGas_weighted_pde_of_ode hκ₂.ne' hρ hθ hpde' ht hρ_pos hθ_pos hD hf
    (rpow_ode_of_quad hρ_pos hγ_neg.ne hquad) hf'_neg hc hcrit
  rw [idealGasGTilde_rpow_eq hρ_pos hγ_neg.ne hγ1 hquad] at hred
  exact hred

end PowerLawReduction

/-! ### Positivity Bootstrap and Theorem 4.1 (`thm:idmodel-maxmin`) -/

section MainTheorem

private theorem rpow_mul_self_eq {r γ : ℝ} (hr : 0 < r) : r ^ γ * r = r ^ (1 + γ) := by
  rw [← Real.rpow_add_one hr.ne', add_comm γ 1]

private theorem rpow_diff_coeff_nonneg {κ₁ κ₂ Dtilde γ r ϑ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hD : 0 < Dtilde) (hr : 0 < r) (hϑ : 0 < ϑ)
    (hγ_neg : γ < 0) :
    0 ≤ ϑ * (-(r ^ γ * (κ₁ * (Dtilde / κ₂) * r) /
      (deriv (fun s : ℝ ↦ s ^ γ) r * r ^ 2))) := by
  have hf'_neg : deriv (fun s : ℝ ↦ s ^ γ) r < 0 := by
    rw [Real.deriv_rpow_const r γ]
    exact mul_neg_of_neg_of_pos hγ_neg (Real.rpow_pos_of_pos hr _)
  refine mul_nonneg hϑ.le (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos ?_ ?_))
  · exact mul_nonneg (Real.rpow_pos_of_pos hr γ).le (by positivity)
  · exact mul_nonpos_of_nonpos_of_nonneg hf'_neg.le (sq_nonneg _)

private theorem timeDeriv_rpow_weight_nonneg {n : ℕ} {T κ₁ κ₂ Dtilde γ : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hD : 0 < Dtilde)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hpde : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x₀)) (hθ_pos : 0 < θ (t, x₀))
    (hγ_neg : γ < 0) (hγ1 : 1 + γ ≠ 0)
    (hquad : γ ^ 2 + (idealGasBeta κ₁ κ₂ + Dtilde / κ₂) * γ + Dtilde / κ₂ = 0)
    (hfac : 0 ≤ (Dtilde / κ₂ * (1 + γ) + idealGasBeta κ₁ κ₂ * γ) / (1 + γ))
    (hcrit : spaceGrad (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ = 0)
    (hlap : 0 ≤ spaceLaplacian (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀) :
    0 ≤ timeDeriv (Ico 0 T) (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ := by
  rw [timeDeriv_rpow_weight_eq hκ₂ hρ hθ hpde ht hρ_pos hθ_pos hγ_neg hγ1 hquad hcrit]
  have hdiff := rpow_diff_coeff_nonneg hκ₁ hκ₂ hD hρ_pos hθ_pos hγ_neg
  have hgtilde : 0 ≤ κ₁ * ρ (t, x₀) ^ γ * ρ (t, x₀) *
      ((Dtilde / κ₂ * (1 + γ) + idealGasBeta κ₁ κ₂ * γ) / (1 + γ)) :=
    mul_nonneg (by positivity) hfac
  exact add_nonneg (mul_nonneg hdiff hlap) (mul_nonneg hgtilde (sq_nonneg _))

private theorem timeDeriv_rpow_weight_nonpos {n : ℕ} {T κ₁ κ₂ Dtilde γ : ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hD : 0 < Dtilde)
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hpde : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ)
    (ht : t ∈ Ico 0 T) (hρ_pos : 0 < ρ (t, x₀)) (hθ_pos : 0 < θ (t, x₀))
    (hγ_neg : γ < 0) (hγ1 : 1 + γ ≠ 0)
    (hquad : γ ^ 2 + (idealGasBeta κ₁ κ₂ + Dtilde / κ₂) * γ + Dtilde / κ₂ = 0)
    (hfac : (Dtilde / κ₂ * (1 + γ) + idealGasBeta κ₁ κ₂ * γ) / (1 + γ) ≤ 0)
    (hcrit : spaceGrad (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ = 0)
    (hlap : spaceLaplacian (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ ≤ 0) :
    timeDeriv (Ico 0 T) (fun p ↦ (ρ p) ^ γ * ρ p * θ p) t x₀ ≤ 0 := by
  rw [timeDeriv_rpow_weight_eq hκ₂ hρ hθ hpde ht hρ_pos hθ_pos hγ_neg hγ1 hquad hcrit]
  have hdiff := rpow_diff_coeff_nonneg hκ₁ hκ₂ hD hρ_pos hθ_pos hγ_neg
  have hgtilde : κ₁ * ρ (t, x₀) ^ γ * ρ (t, x₀) *
      ((Dtilde / κ₂ * (1 + γ) + idealGasBeta κ₁ κ₂ * γ) / (1 + γ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hκ₁.le (Real.rpow_pos_of_pos hρ_pos γ).le) hρ_pos.le) hfac
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdiff hlap)
    (mul_nonpos_of_nonpos_of_nonneg hgtilde (sq_nonneg _))

/-- **Global positivity from initial positivity.** Every smooth periodic solution `(ρ, θ)` of
the ideal gas PDE with `κ₃ = κ₁ Dtilde θ ρ` starting from strictly positive initial data stays
strictly positive on `[0, T) × ℝⁿ`. -/
theorem idealGas_positivity_of_initial_pos {n : ℕ} {T κ₁ κ₂ Dtilde : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hD : 0 < Dtilde)
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : IsSmoothPeriodicField n T ρ) (hθ : IsSmoothPeriodicField n T θ)
    (hpde : IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ)
    (hρ0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (0, x))
    (hθ0 : ∀ x : EuclideanSpace ℝ (Fin n), 0 < θ (0, x)) :
    ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t, x) ∧ 0 < θ (t, x) := by
  refine bootstrap_pos_on_Ico hρ hθ (fun x ↦ ⟨hρ0 x, hθ0 x⟩) fun t₁ ht₁ hpos ↦ ?_
  have ht₁_Ico : t₁ ∈ Ico 0 T := ⟨ht₁.1.le, ht₁.2⟩
  obtain ⟨M₀, _, hM₀⟩ := hθ.exists_bound_spaceLaplacian_on_Icc ht₁_Ico
  have hρ_t₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (t₁, x) := by
    refine hρ.pos_at_endpoint_of_deriv_ge_neg_mul (M := κ₁ * M₀) ht₁ hρ0 fun s hs x hmin ↦ ?_
    have hs_Ico_t₁ : s ∈ Ico 0 t₁ := ⟨hs.1.le, hs.2⟩
    have hs_Ico_T : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans ht₁.2⟩
    have hs_Icc_t₁ : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
    have hρs_pos : 0 < ρ (s, x) := (hpos s hs_Ico_t₁ x).1
    have hθs_pos : 0 < θ (s, x) := (hpos s hs_Ico_t₁ x).2
    have hmass := ((isIdealGasPDE_iff.mp hpde) s hs_Ico_T x).1
    have hρ2 : ContDiffAt ℝ 2 (fun y ↦ ρ (s, y)) x :=
      (hρ.contDiff_space hs_Ico_T).contDiffAt.of_le (by simp)
    have hθ2 : ContDiffAt ℝ 2 (fun y ↦ θ (s, y)) x :=
      (hθ.contDiff_space hs_Ico_T).contDiffAt.of_le (by simp)
    have hlap_prod : spaceLaplacian (fun p ↦ ρ p * θ p) s x =
        ρ (s, x) * spaceLaplacian θ s x +
          2 * ⟪spaceGrad ρ s x, spaceGrad θ s x⟫_ℝ +
          θ (s, x) * spaceLaplacian ρ s x := by
      simpa [spaceLaplacian_apply, spaceGrad_apply] using hρ2.laplacian_fun_mul hθ2
    have hgrad_zero : spaceGrad ρ s x = 0 := spaceGrad_eq_zero_of_isMinOn hmin
    have hlap_nonneg : 0 ≤ spaceLaplacian ρ s x :=
      spaceLaplacian_nonneg_of_isMinOn hρ hs_Ico_T hmin
    have hlap_θ_ge : -M₀ ≤ spaceLaplacian θ s x := (abs_le.mp (hM₀ s hs_Icc_t₁ x)).1
    rw [hmass, hlap_prod, hgrad_zero, inner_zero_left, mul_zero, add_zero]
    have h1 : 0 ≤ κ₁ * (θ (s, x) * spaceLaplacian ρ s x) :=
      mul_nonneg hκ₁.le (mul_nonneg hθs_pos.le hlap_nonneg)
    have h2 : -(κ₁ * M₀) * ρ (s, x) ≤ κ₁ * (ρ (s, x) * spaceLaplacian θ s x) := by
      calc -(κ₁ * M₀) * ρ (s, x) = (κ₁ * ρ (s, x)) * (-M₀) := by ring
        _ ≤ (κ₁ * ρ (s, x)) * spaceLaplacian θ s x :=
          mul_le_mul_of_nonneg_left hlap_θ_ge (mul_nonneg hκ₁.le hρs_pos.le)
        _ = κ₁ * (ρ (s, x) * spaceLaplacian θ s x) := by ring
    linarith
  obtain ⟨δ, _, hρ_open⟩ := isSmoothPeriodicField_pos_open hρ ht₁_Ico hρ_t₁_pos
  let t₂ : ℝ := min T (t₁ + δ / 2)
  have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁.2 (by linarith)
  have ht₂_le_T : t₂ ≤ T := min_le_left _ _
  have hρ_pos_t₂ : ∀ s ∈ Ico 0 t₂, ∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (s, x) := by
    intro s hs x
    by_cases hlt : s < t₁
    · exact (hpos s ⟨hs.1, hlt⟩ x).1
    · have hle : t₁ ≤ s := not_lt.mp hlt
      have hs_lt : s < t₁ + δ / 2 := hs.2.trans_le (min_le_right _ _)
      have hdist : |s - t₁| < δ := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      exact hρ_open s ⟨hs.1, hs.2.trans_le ht₂_le_T⟩ hdist x
  let β := idealGasBeta κ₁ κ₂; let D₀ := Dtilde / κ₂; let γ := idealGasGammaNeg β D₀
  have hβ : 1 < β := one_lt_idealGasBeta hκ₁ hκ₂
  have hD₀ : 0 < D₀ := div_pos hD hκ₂
  let w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (ρ p) ^ γ * ρ p * θ p
  have hw_field : IsSmoothPeriodicField n t₂ w :=
    (hρ.mono ht₂_le_T).weight_mul (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr)
      (hθ.mono ht₂_le_T) hρ_pos_t₂
  have hw_min0_pos : 0 < torusMin w 0 :=
    hw_field.torusMin_pos_of_pos ⟨le_rfl, ht₁.1.trans ht₁_lt_t₂⟩ fun x ↦
      mul_pos (mul_pos (Real.rpow_pos_of_pos (hρ_pos_t₂ 0 ⟨le_rfl, ht₁.1.trans ht₁_lt_t₂⟩ x) γ)
        (hρ0 x)) (hθ0 x)
  have hw_bound : ∀ s₁ ∈ Ioo 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n),
      torusMin w 0 ≤ w (s₁, x) := by
    intro s₁ hs₁ x
    refine parabolic_min_principle_on_Icc hw_field ⟨hs₁.1.le, hs₁.2.trans ht₁_lt_t₂⟩
      (fun s hs y hy _ ↦ ?_) s₁ (right_mem_Icc.mpr hs₁.1.le) x
    have hs_Ioo_t₂ : s ∈ Ioo 0 t₂ := ⟨hs.1, hs.2.trans_lt (hs₁.2.trans ht₁_lt_t₂)⟩
    have hs_Ico_t₁ : s ∈ Ico 0 t₁ := ⟨hs.1.le, hs.2.trans_lt hs₁.2⟩
    have hs_Ico_T : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt (hs₁.2.trans ht₁.2)⟩
    rw [timeDeriv_congr_interval (f := w) ht₂_le_T hs_Ioo_t₂ (x := y)]
    exact timeDeriv_rpow_weight_nonneg hκ₁ hκ₂ hD hρ hθ hpde hs_Ico_T
      (hpos s hs_Ico_t₁ y).1 (hpos s hs_Ico_t₁ y).2 (idealGasGammaNeg_neg hβ hD₀)
      (idealGasGammaNeg_add_one_neg hβ).ne (idealGasGammaNeg_sq hβ)
      (idealGasGTildeNegFactor_pos hβ hD₀).le (spaceGrad_eq_zero_of_isMinOn hy)
      (spaceLaplacian_nonneg_of_isMinOn hw_field (Ioo_subset_Ico_self hs_Ioo_t₂) hy)
  intro x; refine ⟨hρ_t₁_pos x, ?_⟩
  have hlim : Tendsto (fun s ↦ w (s, x)) (𝓝[Ioo 0 t₁] t₁) (𝓝 (w (t₁, x))) :=
    (hw_field.continuousOn_time x t₁ ⟨ht₁.1.le, ht₁_lt_t₂⟩).mono_left
      (nhdsWithin_mono _ (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right ht₁_lt_t₂.le)))
  have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
    rw [show Ioo 0 t₁ = Iio t₁ ∩ Ioi 0 from Set.ext fun _ ↦ and_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁.1))]
    exact nhdsLT_neBot t₁
  have hle_w : torusMin w 0 ≤ w (t₁, x) :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hw_bound s hs x)
  have hpref : 0 < (ρ (t₁, x)) ^ γ * ρ (t₁, x) :=
    mul_pos (Real.rpow_pos_of_pos (hρ_t₁_pos x) γ) (hρ_t₁_pos x)
  exact pos_of_mul_pos_right (hw_min0_pos.trans_le hle_w) hpref.le

/-- **Ideal gas maximum/minimum principle (, `main.tex:531-547`,
repaired).** For fixed positive constants `κ₁, κ₂, Dtilde`, there exist exponents `c₁ > 0` and
`c₂ < 0` depending only on `(κ₁, κ₂, Dtilde)` such that for any dimension `n`, existence time
`T > 0`, and smooth periodic solution `(ρ, θ)` of the ideal gas model with `κ₃ = κ₁ Dtilde θ ρ`
and positive initial data on `[0, T) × 𝕋ⁿ`:
1. **Part I**: `0 < θ(t, x)` on `[0, T) × ℝⁿ`.
2. **Part II**: `ρ(t, x)` is uniformly bounded above on `[0, T) × ℝⁿ`.
3. **Part III (repaired)**: there exists an initial-data-dependent constant `C > 0` such that
   `ρ(t, x) ≤ C * min (θ(t, x) ^ (-c₁)) (θ(t, x) ^ (-c₂))` on `[0, T) × ℝⁿ`; consequently,
   for every `ε > 0`, there exist `Θ_hi > 0` and `Θ_lo > 0` such that `ρ(t, x) < ε` whenever
   `θ(t, x) ≥ Θ_hi` or `θ(t, x) ≤ Θ_lo`. -/
theorem idealGas_maxMin {κ₁ κ₂ Dtilde : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hD : 0 < Dtilde) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₂ < 0 ∧
      ∀ {n : ℕ} {T : ℝ}, 0 < T →
        ∀ {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
          IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
          IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ →
          (∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (0, x)) →
          (∀ x : EuclideanSpace ℝ (Fin n), 0 < θ (0, x)) →
          (∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), 0 < θ (t, x)) ∧
            (∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), ρ (t, x) ≤ B) ∧
            (∃ C : ℝ, 0 < C ∧
              (∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
                ρ (t, x) ≤ C * min (θ (t, x) ^ (-c₁)) (θ (t, x) ^ (-c₂))) ∧
              (∀ ε > 0, ∃ Θ_hi Θ_lo : ℝ, 0 < Θ_hi ∧ 0 < Θ_lo ∧
                ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
                  (Θ_hi ≤ θ (t, x) ∨ θ (t, x) ≤ Θ_lo) → ρ (t, x) < ε)) := by
  let β := idealGasBeta κ₁ κ₂; let D₀ := Dtilde / κ₂
  let γp := idealGasGammaPos β D₀; let γm := idealGasGammaNeg β D₀
  have hβ : 1 < β := one_lt_idealGasBeta hκ₁ hκ₂
  have hD₀ : 0 < D₀ := div_pos hD hκ₂
  have hγp1_pos : 0 < 1 + γp := idealGasGammaPos_add_one_pos hβ
  have hγm1_neg : 1 + γm < 0 := idealGasGammaNeg_add_one_neg hβ
  let c₁ : ℝ := 1 / (1 + γp); let c₂ : ℝ := 1 / (1 + γm)
  have hc₁_pos : 0 < c₁ := one_div_pos.mpr hγp1_pos
  have hc₂_neg : c₂ < 0 := one_div_neg.mpr hγm1_neg
  refine ⟨c₁, c₂, hc₁_pos, hc₂_neg,
    fun {n} {T} hT {ρ θ} hρ hθ hpde hρ0 hθ0 ↦ ?_⟩
  have hpos := idealGas_positivity_of_initial_pos hκ₁ hκ₂ hD hρ hθ hpde hρ0 hθ0
  have hρ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x) := fun t ht x ↦ (hpos t ht x).1
  have hθ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x) := fun t ht x ↦ (hpos t ht x).2
  let wp : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (ρ p) ^ γp * ρ p * θ p
  let wm : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (ρ p) ^ γm * ρ p * θ p
  have hwp_field : IsSmoothPeriodicField n T wp :=
    hρ.weight_mul (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr) hθ hρ_pos
  have hwm_field : IsSmoothPeriodicField n T wm :=
    hρ.weight_mul (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr) hθ hρ_pos
  have h0_mem : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  have hwp_max_bound : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      wp (t, x) ≤ torusMax wp 0 := by
    intro t ht x
    refine parabolic_max_principle_on_Icc hwp_field ht (fun s hs y hy _ ↦ ?_) t
      (right_mem_Icc.mpr ht.1) x
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt ht.2⟩
    exact timeDeriv_rpow_weight_nonpos hκ₁ hκ₂ hD hρ hθ hpde hs_Ico (hρ_pos s hs_Ico y)
      (hθ_pos s hs_Ico y) (idealGasGammaPos_neg hβ hD₀) hγp1_pos.ne' (idealGasGammaPos_sq hβ)
      (idealGasGTildePosFactor_neg hβ hD₀).le (spaceGrad_eq_zero_of_isMaxOn hy)
      (spaceLaplacian_nonpos_of_isMaxOn hwp_field hs_Ico hy)
  have hwm_min_bound : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      torusMin wm 0 ≤ wm (t, x) := by
    intro t ht x
    refine parabolic_min_principle_on_Icc hwm_field ht (fun s hs y hy _ ↦ ?_) t
      (right_mem_Icc.mpr ht.1) x
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt ht.2⟩
    exact timeDeriv_rpow_weight_nonneg hκ₁ hκ₂ hD hρ hθ hpde hs_Ico (hρ_pos s hs_Ico y)
      (hθ_pos s hs_Ico y) (idealGasGammaNeg_neg hβ hD₀) hγm1_neg.ne (idealGasGammaNeg_sq hβ)
      (idealGasGTildeNegFactor_pos hβ hD₀).le (spaceGrad_eq_zero_of_isMinOn hy)
      (spaceLaplacian_nonneg_of_isMinOn hwm_field hs_Ico hy)
  let M₁ := torusMax wp 0; let M₂ := torusMin wm 0
  have hM₁_pos : 0 < M₁ :=
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (hρ0 0) γp) (hρ0 0)) (hθ0 0)).trans_le
      (le_torusMax hwp_field h0_mem 0)
  have hM₂_pos : 0 < M₂ := hwm_field.torusMin_pos_of_pos h0_mem fun x ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hρ0 x) γm) (hρ0 x)) (hθ0 x)
  have hpow_p : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      ρ (t, x) ^ (1 + γp) * θ (t, x) ≤ M₁ := fun t ht x ↦ by
    simpa only [wp, rpow_mul_self_eq (hρ_pos t ht x)] using hwp_max_bound t ht x
  have hpow_m : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      M₂ ≤ ρ (t, x) ^ (1 + γm) * θ (t, x) := fun t ht x ↦ by
    simpa only [wm, rpow_mul_self_eq (hρ_pos t ht x)] using hwm_min_bound t ht x
  have hdiff_pos : 0 < γp - γm := idealGasGammaPos_sub_neg_pos hβ
  let B : ℝ := (M₁ / M₂) ^ (1 / (γp - γm))
  have hB_bound : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n), ρ (t, x) ≤ B := by
    intro t ht x
    have hr := hρ_pos t ht x
    have hϑ := hθ_pos t ht x
    have hdiv : ρ (t, x) ^ (γp - γm) ≤ M₁ / M₂ := by
      rw [show γp - γm = (1 + γp) - (1 + γm) by ring, Real.rpow_sub hr,
        show ρ (t, x) ^ (1 + γp) / ρ (t, x) ^ (1 + γm) =
          (ρ (t, x) ^ (1 + γp) * θ (t, x)) / (ρ (t, x) ^ (1 + γm) * θ (t, x)) by
          field_simp [hϑ.ne']]
      exact div_le_div₀ hM₁_pos.le (hpow_p t ht x) hM₂_pos (hpow_m t ht x)
    have hrpow :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hr _).le hdiv (one_div_pos.mpr hdiff_pos).le
    rwa [← Real.rpow_mul hr.le, mul_one_div_cancel hdiff_pos.ne', Real.rpow_one] at hrpow
  let C₁ : ℝ := M₁ ^ c₁; let C₂ : ℝ := M₂ ^ c₂; let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left (Real.rpow_pos_of_pos hM₁_pos _)
  have hbound1 : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      ρ (t, x) ≤ C₁ * θ (t, x) ^ (-c₁) := by
    intro t ht x
    have hr := hρ_pos t ht x; have hϑ := hθ_pos t ht x
    have hle1 : ρ (t, x) ^ (1 + γp) ≤ M₁ / θ (t, x) := (le_div_iff₀ hϑ).mpr (hpow_p t ht x)
    have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hr _).le hle1 hc₁_pos.le
    rwa [← Real.rpow_mul hr.le, show (1 + γp) * c₁ = 1 from mul_one_div_cancel hγp1_pos.ne',
      Real.rpow_one, Real.div_rpow hM₁_pos.le hϑ.le, div_eq_mul_inv,
      ← Real.rpow_neg hϑ.le] at hrpow
  have hbound2 : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      ρ (t, x) ≤ C₂ * θ (t, x) ^ (-c₂) := by
    intro t ht x
    have hr := hρ_pos t ht x; have hϑ := hθ_pos t ht x
    have hneg_pos : 0 < -(1 + γm) := neg_pos.mpr hγm1_neg
    have hle2 : ρ (t, x) ^ (-(1 + γm)) ≤ θ (t, x) / M₂ := by
      rw [Real.rpow_neg hr.le, le_div_iff₀ hM₂_pos, inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
      nlinarith [hpow_m t ht x]
    have hneg_c₂ : -c₂ = 1 / (-(1 + γm)) := by dsimp [c₂]; field_simp [hγm1_neg.ne]
    have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hr _).le hle2
      (neg_pos.mpr hc₂_neg).le
    rwa [← Real.rpow_mul hr.le, hneg_c₂,
      show -(1 + γm) * (1 / -(1 + γm)) = 1 from mul_one_div_cancel hneg_pos.ne',
      Real.rpow_one, Real.div_rpow hϑ.le hM₂_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hM₂_pos.le, mul_comm, ← hneg_c₂, neg_neg] at hrpow
  have hmin_bound : ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
      ρ (t, x) ≤ C * min (θ (t, x) ^ (-c₁)) (θ (t, x) ^ (-c₂)) := by
    intro t ht x; rw [mul_min_of_nonneg _ _ hC_pos.le]
    exact le_min ((hbound1 t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos (hθ_pos t ht x) _).le)) ((hbound2 t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos (hθ_pos t ht x) _).le))
  refine ⟨hθ_pos, ⟨B, Real.rpow_pos_of_pos (div_pos hM₁_pos hM₂_pos) _, hB_bound⟩,
    ⟨C, hC_pos, hmin_bound, fun ε hε ↦ ?_⟩⟩
  let Θ_hi : ℝ := (2 * C / ε) ^ (1 / c₁)
  let Θ_lo : ℝ := (ε / (2 * C)) ^ (1 / (-c₂))
  have hΘ_hi_pos : 0 < Θ_hi := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Θ_hi, Θ_lo, hΘ_hi_pos, Real.rpow_pos_of_pos (by positivity) _, fun t ht x hcase ↦ ?_⟩
  rcases hcase with hhi | hlo
  · have hrpow : θ (t, x) ^ (-c₁) ≤ Θ_hi ^ (-c₁) :=
      Real.rpow_le_rpow_of_nonpos hΘ_hi_pos hhi (neg_nonpos.mpr hc₁_pos.le)
    have hval : Θ_hi ^ (-c₁) = ε / (2 * C) := by
      dsimp [Θ_hi]
      rw [← Real.rpow_mul (by positivity),
        show (1 / c₁) * (-c₁) = -1 from by field_simp [hc₁_pos.ne'], Real.rpow_neg_one, inv_div]
    have hρ_le : ρ (t, x) ≤ C * θ (t, x) ^ (-c₁) :=
      (hmin_bound t ht x).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_pos.le)
    have hle_half : C * θ (t, x) ^ (-c₁) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hrpow hC_pos.le).trans_eq
        (by rw [hval]; field_simp [hC_pos.ne'])
    linarith
  · have hrpow : θ (t, x) ^ (-c₂) ≤ Θ_lo ^ (-c₂) :=
      Real.rpow_le_rpow (hθ_pos t ht x).le hlo (neg_pos.mpr hc₂_neg).le
    have hval : Θ_lo ^ (-c₂) = ε / (2 * C) := by
      dsimp [Θ_lo]
      rw [← Real.rpow_mul (by positivity),
        show 1 / -c₂ * -c₂ = 1 from one_div_mul_cancel (neg_ne_zero.mpr hc₂_neg.ne),
        Real.rpow_one]
    have hρ_le : ρ (t, x) ≤ C * θ (t, x) ^ (-c₂) :=
      (hmin_bound t ht x).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le)
    have hle_half : C * θ (t, x) ^ (-c₂) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hrpow hC_pos.le).trans_eq
        (by rw [hval]; field_simp [hC_pos.ne'])
    linarith

private theorem isSmoothPeriodicField_const {n : ℕ} {T : ℝ} (c : ℝ) :
    IsSmoothPeriodicField n T (fun _ ↦ c) :=
  isSmoothPeriodicField_iff.mpr ⟨contDiffOn_const, fun _ _ _ _ ↦ rfl⟩

private theorem const_pair_isIdealGasPDE {n : ℕ} {T κ₁ κ₂ Dtilde c₁ c₂ : ℝ} :
    IsIdealGasPDE n T κ₁ κ₂ (fun _ ↦ κ₁ * Dtilde * c₂ * c₁) (fun _ ↦ c₁) (fun _ ↦ c₂) := by
  rw [isIdealGasPDE_iff]
  intro t ht x
  have h1 : timeDeriv (Ico 0 T) (fun _ ↦ c₁) t x = 0 := by
    rw [timeDeriv_apply]
    exact (hasDerivWithinAt_const t (Ico 0 T) c₁).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have h2 : timeDeriv (Ico 0 T) (fun _ ↦ c₁ * c₂) t x = 0 := by
    rw [timeDeriv_apply]
    exact (hasDerivWithinAt_const t (Ico 0 T) (c₁ * c₂)).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have hlap : spaceLaplacian (fun _ ↦ c₁ * c₂) t x = 0 := by
    rw [spaceLaplacian_apply, laplacian_const, Pi.zero_apply]
  have hgrad_const : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ∇ (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) y = 0 := fun a y ↦ by
    rw [TauCeti.gradient_eq_zero_iff]
    change fderiv ℝ (Function.const _ a) y = 0
    simp
  have hdiv1 : spaceDiv (fun p ↦ c₂ • spaceGrad (fun _ ↦ c₁ * c₂) p.1 p.2) t x = 0 := by
    rw [spaceDiv_smul_spaceGrad (differentiableAt_const c₂)
      (isSmoothPeriodicField_const (c₁ * c₂)) ht,
      spaceGrad_apply, hgrad_const, inner_zero_left, hlap, mul_zero, add_zero]
  have hdiv2 : spaceDiv (fun p ↦ (κ₁ * Dtilde * c₂ * c₁) • spaceGrad (fun _ ↦ c₂) p.1 p.2) t x =
      0 := by
    rw [spaceDiv_smul_spaceGrad (differentiableAt_const (κ₁ * Dtilde * c₂ * c₁))
      (isSmoothPeriodicField_const c₂) ht,
      spaceGrad_apply, hgrad_const, inner_zero_left, spaceLaplacian_apply, laplacian_const,
      Pi.zero_apply, mul_zero, add_zero]
  constructor
  · rw [h1, hlap, mul_zero]
  · rw [h2, hdiv1, hdiv2, mul_zero, mul_zero, sub_zero]

/-- Joint non-vacuity witness for the standing and PDE hypotheses of `thm:idmodel-maxmin`. -/
theorem idealGas_hypotheses_nonvacuous (n : ℕ) (T κ₁ κ₂ Dtilde : ℝ) :
    ∃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothPeriodicField n T ρ ∧ IsSmoothPeriodicField n T θ ∧
        IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (0, x)) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), 0 < θ (0, x)) :=
  ⟨fun _ ↦ 2, fun _ ↦ 1, isSmoothPeriodicField_const 2, isSmoothPeriodicField_const 1,
    const_pair_isIdealGasPDE, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Constant-solution counterexample `(ρ, θ) ≡ (2, 1)` refuting the literal bound `\eqref{drate}`
without an initial-data multiplier `C`. -/
theorem not_idealGas_literal_drate {n : ℕ} {T κ₁ κ₂ Dtilde : ℝ} (hT : 0 < T) :
    ¬ (∀ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        IsSmoothPeriodicField n T ρ → IsSmoothPeriodicField n T θ →
        IsIdealGasPDE n T κ₁ κ₂ (fun p ↦ κ₁ * Dtilde * θ p * ρ p) ρ θ →
        (∀ x : EuclideanSpace ℝ (Fin n), 0 < ρ (0, x)) →
        (∀ x : EuclideanSpace ℝ (Fin n), 0 < θ (0, x)) →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₂ < 0 ∧
          ∀ t ∈ Ico 0 T, ∀ x : EuclideanSpace ℝ (Fin n),
            ρ (t, x) ≤ min (θ (t, x) ^ (-c₁)) (θ (t, x) ^ (-c₂))) := by
  intro h
  obtain ⟨c₁, c₂, _, _, hbound⟩ := h (fun _ ↦ 2) (fun _ ↦ 1) (isSmoothPeriodicField_const 2)
    (isSmoothPeriodicField_const 1) const_pair_isIdealGasPDE (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num)
  have h0 := hbound 0 (left_mem_Ico.mpr hT) 0
  simp only [Real.one_rpow, min_self] at h0
  linarith

end MainTheorem

end Papers.arxiv_2011_07192
