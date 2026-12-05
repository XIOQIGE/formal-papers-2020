module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "A Non-Iterative
   Transformation Method for an Extended Blasius Problem", arXiv:2003.06264v1,
   https://arxiv.org/abs/2003.06264, DOI: https://doi.org/10.1002/mma.6902. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Extended Blasius Boundary-Layer Definitions, Scaling Groups, and Non-ITM Operators

Canonical definitions and foundational APIs for R. Fazio, *A Non-Iterative Transformation Method
for an Extended Blasius Problem*, `arXiv:2003.06264v1` (`ExBlasius2020.tex`), formulated on
genuine real functions `ℝ → ℝ` over the physical boundary-layer half-line `Set.Ici (0 : ℝ)`:

1. **Right-sided and interior derivative bridges on `[0, ∞)`**:
   unconditional interior agreement (`0 < η`) and global `C^k` agreement (`ContDiff ℝ k f`) between
   `iteratedDerivWithin` / `derivWithin` on `Set.Ici (0 : ℝ)` and global `iteratedDeriv` / `deriv`,
   together with asymptotic-slope equivalence along `Filter.atTop`.
2. **Classical Blasius problem**:
   differential residual `blasiusResidual`, `C^3([0, ∞))` ODE predicate
   `IsBlasiusODESolution`, origin and free-stream boundary conditions `IsBlasiusOriginBC`
   and `IsBlasiusAsymptoticBC`, semi-infinite boundary value problem `IsBlasiusBVP`,
   shooting initial value problem `IsBlasiusIVP`, `Set.EqOn` congruences on `[0, ∞)`, and
   elementary solution/counterexample witnesses (`0`, constants, and `id`).
3. **Extended power-law Blasius problem (`1 ≤ P ≤ 2`)**:
   differential residual `extendedBlasiusResidual`, `C^3([0, ∞))` ODE predicate
   `IsExtendedBlasiusODESolution` (incorporating the non-negative curvature guard
   `0 ≤ f''(η)` whenever the real exponent `P - 1` is not a natural number), semi-infinite BVP
   `IsExtendedBlasiusBVP`, auxiliary IVP `IsExtendedBlasiusIVP`, truncated finite-interval
   BVP `IsTruncatedExtendedBlasiusBVP`, and piecewise-`C^3` `C^2([0, ∞))` BVP
   `IsPiecewiseExtendedBlasiusBVP` for Liao's critical case `P = 2`, together with exact
   `P = 1`, `1 < P < 2`, and `P = 2` characterizations.
4. **One-parameter scaling groups and Non-ITM operators**:
   repaired and literal-printed classical Blasius coordinate/function scalings
   (`blasiusScaleCoord`, `blasiusLiteralTypoCoord`, `blasiusScaleFun`), extended
   power-law scaling group (`extendedScaleCoord`, `extendedScaleFun`), invariance exponent
   `scalingExponent`, Töpfer–Fazio non-iterative transformation parameters and rescaling
   recovery (`nonItmLambda`, `nonItmMissingInitialCondition`, `nonItmRecoverFun`,
   `nonItmRescaledBoundary`), group action laws, and iterated-derivative chain rules on
   `[0, ∞)`.

## Main declarations

- **Derivative bridges**: `iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff`,
  `derivWithin_Ici_eq_deriv_of_contDiff`, `iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos`,
  `derivWithin_Ici_eq_deriv_of_pos`.
- **Classical Blasius problem**: `blasiusResidual`, `IsBlasiusODESolution`,
  `IsBlasiusOriginBC`, `IsBlasiusAsymptoticBC`, `IsBlasiusBVP`, `IsBlasiusIVP`,
  `isBlasiusAsymptoticBC_iff_tendsto_deriv`, `blasiusResidual_congr_Ici`,
  `IsBlasiusODESolution.congr_Ici`, `IsBlasiusBVP.congr_Ici`,
  `isBlasiusODESolution_zero`, `not_isBlasiusBVP_zero`.
- **Extended Blasius problem**: `extendedBlasiusResidual`, `IsExtendedBlasiusODESolution`,
  `IsExtendedBlasiusBVP`, `IsExtendedBlasiusIVP`, `IsTruncatedExtendedBlasiusBVP`,
  `IsPiecewiseExtendedBlasiusBVP`, `extendedBlasiusResidual_one`,
  `isExtendedBlasiusODESolution_one_iff`, `isExtendedBlasiusBVP_one_iff`,
  `isExtendedBlasiusIVP_one_iff`, `sub_one_ne_natCast_of_mem_Ioo`,
  `isExtendedBlasiusODESolution_iff_of_mem_Ioo`, `extendedBlasiusResidual_two`,
  `isExtendedBlasiusODESolution_two_iff`, `isPiecewiseExtendedBlasiusBVP_two_iff`,
  `extendedBlasiusResidual_congr_Ici`, `IsExtendedBlasiusODESolution.congr_Ici`,
  `IsExtendedBlasiusBVP.congr_Ici`, `IsExtendedBlasiusIVP.congr_Ici`,
  `isPiecewiseExtendedBlasiusBVP_of_isExtendedBlasiusBVP`.
- **Scaling groups and Non-ITM operators**: `blasiusScaleCoord`,
  `blasiusLiteralTypoCoord`, `blasiusScaleFun`, `extendedScaleCoord`,
  `extendedScaleFun`, `scalingExponent`, `nonItmLambda`,
  `nonItmMissingInitialCondition`, `nonItmRecoverFun`, `nonItmRescaledBoundary`,
  `scalingExponent_one`, `scalingExponent_three_halves`, `scalingExponent_two`,
  `one_sub_two_mul_lt_zero`, `one_sub_two_mul_ne_zero`, `scalingExponent_lt_zero`,
  `one_lt_one_sub_scalingExponent`, `two_mul_scalingExponent_sub_one_lt_zero`,
  `scalingExponent_algebraic_iff`, `extendedScaleCoord_neg_one`,
  `extendedScaleFun_neg_one`, `nonItmRecoverFun_eq_extendedScaleFun_inv`,
  `nonItmRescaledBoundary_eq_extendedScaleCoord_inv`,
  `iteratedDerivWithin_extendedScaleFun_Ici`, `iteratedDerivWithin_blasiusScaleFun_Ici`,
  `iteratedDerivWithin_nonItmRecoverFun_Ici`.

## Source correspondence

- `ExBlasius2020.tex`:
  - Equation (1) (lines 68–76): `blasiusResidual`, `IsBlasiusODESolution`,
    `IsBlasiusOriginBC`, `IsBlasiusAsymptoticBC`, `IsBlasiusBVP`, `IsBlasiusIVP`.
  - Equation (2) (lines 80–86): `blasiusScaleCoord`,
    `blasiusLiteralTypoCoord`, `blasiusScaleFun`.
  - Equation (3) (lines 113–124): `extendedBlasiusResidual`,
    `IsExtendedBlasiusODESolution`, `IsExtendedBlasiusBVP`,
    `IsTruncatedExtendedBlasiusBVP`, `IsPiecewiseExtendedBlasiusBVP`.
  - Equation (4) (lines 128–130): `extendedScaleCoord`, `extendedScaleFun`.
  - Equation (5) (lines 132–134): `scalingExponent`,
    `scalingExponent_algebraic_iff`.
  - Equation (6) (lines 136–138): `IsExtendedBlasiusIVP` (specialized to initial second
    derivative `c = 1` in starred variables).
  - Equation (7) (lines 140–142): `nonItmLambda`.
  - Equation (8) (lines 144–148, 170): `nonItmMissingInitialCondition`,
    `nonItmRecoverFun`, `nonItmRescaledBoundary`.

## Formalization notes

1. In Equation (2) (line 81), the printed coordinate rule `η* = λ^{-α}` omits the independent
   variable `η`. Both the mathematically repaired scaling coordinate `blasiusScaleCoord`
   (`η ↦ λ^{-α} η`) and the literal printed constant map `blasiusLiteralTypoCoord`
   (`η ↦ λ^{-α}`) are defined here so downstream modules can pair the repaired invariance theorem
   with a formal disproof of the literal typo.
2. In Equation (9) (line 200), the printed denominator `4 - 1 = 3` in the Richardson
   extrapolation formula differs from the fourth-order step-halving factor `2^4 - 1 = 15`; this
   numerical-scheme discrepancy is formalized in `NumericalScheme.lean`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2003_06264

/-! ## 1. Derivative Bridges on `[0, ∞)` -/

/-- For a globally `C^k` function `f : ℝ → ℝ`, its `k`-th iterated derivative within `[0, ∞)` at
any point `η ∈ [0, ∞)` agrees with its global `k`-th iterated derivative `iteratedDeriv k f η`. -/
theorem iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin k f (Set.Ici 0) η = iteratedDeriv k f η :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hf.contDiffAt hη

/-- For a globally `C^1` function `f : ℝ → ℝ`, its first derivative within `[0, ∞)` at any point
`η ∈ [0, ∞)` agrees with its global derivative `deriv f η`. -/
theorem derivWithin_Ici_eq_deriv_of_contDiff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    derivWithin f (Set.Ici 0) η = deriv f η := by
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hf hη,
    iteratedDeriv_one]

/-- At any strictly positive interior point `0 < η`, the `k`-th iterated derivative of `f : ℝ → ℝ`
within `[0, ∞)` equals the global `k`-th iterated derivative `iteratedDeriv k f η` without any
regularity hypothesis on `f`. -/
theorem iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos (k : ℕ) (f : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) :
    iteratedDerivWithin k f (Set.Ici 0) η = iteratedDeriv k f η := by
  have hset : Set.Ici (0 : ℝ) =ᶠ[𝓝 η] Set.univ :=
    Filter.eventuallyEqSet_univ.mpr (Ici_mem_nhds hη)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDerivWithin_univ,
    iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset k]

/-- At any strictly positive interior point `0 < η`, the first derivative of `f : ℝ → ℝ` within
`[0, ∞)` equals the global derivative `deriv f η` without any regularity hypothesis on `f`. -/
theorem derivWithin_Ici_eq_deriv_of_pos (f : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    derivWithin f (Set.Ici 0) η = deriv f η :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hη)

/-! ## 2. Classical Blasius Problem -/

/-- Differential residual `f'''(η) + (1 / 2) f(η) f''(η)` of the classical Blasius equation on
`[0, ∞)`, evaluated via right-sided iterated derivatives within `Set.Ici 0`. -/
noncomputable def blasiusResidual (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  iteratedDerivWithin 3 f (Set.Ici 0) η + (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η

/-- Classical `C^3` solution predicate on `[0, ∞)` for the third-order Blasius ordinary
differential equation `f''' + (1 / 2) f f'' = 0`. -/
def IsBlasiusODESolution (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 f (Set.Ici 0) ∧ ∀ η ∈ Set.Ici (0 : ℝ), blasiusResidual f η = 0

/-- Homogeneous flat-plate origin boundary conditions `f(0) = 0` and `f'(0) = 0` on `[0, ∞)`. -/
def IsBlasiusOriginBC (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ derivWithin f (Set.Ici 0) 0 = 0

/-- Asymptotic free-stream boundary condition `f'(η) → 1` as `η → ∞` along `[0, ∞)`. -/
def IsBlasiusAsymptoticBC (f : ℝ → ℝ) : Prop :=
  Filter.Tendsto (derivWithin f (Set.Ici 0)) Filter.atTop (nhds 1)

/-- Classical Blasius boundary value problem on `[0, ∞)`: a `C^3([0, ∞))` solution of
`f''' + (1 / 2) f f'' = 0` satisfying `f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
def IsBlasiusBVP (f : ℝ → ℝ) : Prop :=
  IsBlasiusODESolution f ∧ IsBlasiusOriginBC f ∧ IsBlasiusAsymptoticBC f

/-- Classical Blasius initial value problem on `[0, ∞)` with prescribed initial curvature
`f''(0) = c`, homogeneous origin conditions `f(0) = f'(0) = 0`, and `f''' + (1 / 2) f f'' = 0`. -/
def IsBlasiusIVP (c : ℝ) (f : ℝ → ℝ) : Prop :=
  IsBlasiusODESolution f ∧ IsBlasiusOriginBC f ∧ iteratedDerivWithin 2 f (Set.Ici 0) 0 = c

theorem blasiusResidual_def (f : ℝ → ℝ) :
    blasiusResidual f = fun η ↦
      iteratedDerivWithin 3 f (Set.Ici 0) η +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := rfl

@[grind =]
theorem blasiusResidual_apply (f : ℝ → ℝ) (η : ℝ) :
    blasiusResidual f η =
      iteratedDerivWithin 3 f (Set.Ici 0) η +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := rfl

/-- For a globally `C^3` function `f : ℝ → ℝ`, `blasiusResidual f η` on `[0, ∞)` coincides with
`iteratedDeriv 3 f η + (1 / 2) * f η * iteratedDeriv 2 f η`. -/
theorem blasiusResidual_eq_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    blasiusResidual f η = iteratedDeriv 3 f η + (1 / 2 : ℝ) * f η * iteratedDeriv 2 f η := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [blasiusResidual_apply, iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hf hη,
    iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hf₂ hη]

/-- At any interior point `0 < η`, `blasiusResidual f η` coincides with the global derivative
expression `iteratedDeriv 3 f η + (1 / 2) * f η * iteratedDeriv 2 f η`. -/
theorem blasiusResidual_eq_of_pos (f : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    blasiusResidual f η = iteratedDeriv 3 f η + (1 / 2 : ℝ) * f η * iteratedDeriv 2 f η := by
  rw [blasiusResidual_apply, iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos 3 f hη,
    iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos 2 f hη]

/-- Local congruence of `blasiusResidual` under eventual equality within `Set.Ici 0`. -/
theorem blasiusResidual_congr_nhdsWithin {f g : ℝ → ℝ} {η : ℝ}
    (hfg : f =ᶠ[𝓝[Set.Ici 0] η] g) (hη : f η = g η) :
    blasiusResidual f η = blasiusResidual g η := by
  rw [blasiusResidual_apply, blasiusResidual_apply, hfg.iteratedDerivWithin_eq hη,
    hfg.iteratedDerivWithin_eq hη, hη]

/-- Two functions agreeing on `[0, ∞)` have identical classical Blasius residuals at every point
of `[0, ∞)`. -/
theorem blasiusResidual_congr_Ici {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    blasiusResidual f η = blasiusResidual g η :=
  blasiusResidual_congr_nhdsWithin hfg.eventuallyEq_nhdsWithin (hfg hη)

@[simp]
theorem blasiusResidual_const (c η : ℝ) : blasiusResidual (fun _ ↦ c) η = 0 := by
  simp only [blasiusResidual_apply, iteratedDerivWithin_const, OfNat.ofNat_ne_zero, ↓reduceIte,
    mul_zero, add_zero]

@[simp, grind =]
theorem blasiusResidual_zero (η : ℝ) : blasiusResidual 0 η = 0 := blasiusResidual_const 0 η

@[grind =]
theorem isBlasiusODESolution_iff {f : ℝ → ℝ} :
    IsBlasiusODESolution f ↔
      ContDiffOn ℝ 3 f (Set.Ici 0) ∧ ∀ η ∈ Set.Ici (0 : ℝ), blasiusResidual f η = 0 := Iff.rfl

theorem IsBlasiusODESolution.contDiffOn {f : ℝ → ℝ} (hf : IsBlasiusODESolution f) :
    ContDiffOn ℝ 3 f (Set.Ici 0) := hf.1

theorem IsBlasiusODESolution.residual_eq_zero {f : ℝ → ℝ} (hf : IsBlasiusODESolution f) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) : blasiusResidual f η = 0 := hf.2 η hη

/-- On `[0, ∞)`, a classical Blasius ODE solution satisfies `f'''(η) = -(1 / 2) f(η) f''(η)`. -/
theorem IsBlasiusODESolution.iteratedDerivWithin_three_eq {f : ℝ → ℝ}
    (hf : IsBlasiusODESolution f) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin 3 f (Set.Ici 0) η =
      -(1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := by
  have hres := hf.residual_eq_zero hη
  rw [blasiusResidual_apply] at hres
  linarith

/-- Transfer of `IsBlasiusODESolution` across functions agreeing on `[0, ∞)`. -/
theorem IsBlasiusODESolution.congr_Ici {f g : ℝ → ℝ} (hf : IsBlasiusODESolution f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsBlasiusODESolution g :=
  ⟨hf.contDiffOn.congr hfg.symm, fun η hη ↦ by
    rw [← blasiusResidual_congr_Ici hfg hη]
    exact hf.residual_eq_zero hη⟩

theorem isBlasiusODESolution_congr_Ici {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsBlasiusODESolution f ↔ IsBlasiusODESolution g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

@[grind =]
theorem isBlasiusOriginBC_iff {f : ℝ → ℝ} :
    IsBlasiusOriginBC f ↔ f 0 = 0 ∧ derivWithin f (Set.Ici 0) 0 = 0 := Iff.rfl

theorem IsBlasiusOriginBC.eval_zero {f : ℝ → ℝ} (hbc : IsBlasiusOriginBC f) : f 0 = 0 := hbc.1

theorem IsBlasiusOriginBC.derivWithin_zero {f : ℝ → ℝ} (hbc : IsBlasiusOriginBC f) :
    derivWithin f (Set.Ici 0) 0 = 0 := hbc.2

/-- Transfer of `IsBlasiusOriginBC` across functions agreeing on `[0, ∞)`. -/
theorem IsBlasiusOriginBC.congr_Ici {f g : ℝ → ℝ} (hbc : IsBlasiusOriginBC f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsBlasiusOriginBC g := by
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  exact ⟨by rw [← hfg h0, hbc.eval_zero],
    by rw [← derivWithin_congr hfg (hfg h0), hbc.derivWithin_zero]⟩

theorem isBlasiusOriginBC_congr_Ici {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsBlasiusOriginBC f ↔ IsBlasiusOriginBC g :=
  ⟨fun h ↦ h.congr_Ici hfg, fun h ↦ h.congr_Ici hfg.symm⟩

@[grind =]
theorem isBlasiusAsymptoticBC_iff {f : ℝ → ℝ} :
    IsBlasiusAsymptoticBC f ↔ Filter.Tendsto (derivWithin f (Set.Ici 0)) Filter.atTop (nhds 1) :=
  Iff.rfl

theorem IsBlasiusAsymptoticBC.tendsto {f : ℝ → ℝ} (hbc : IsBlasiusAsymptoticBC f) :
    Filter.Tendsto (derivWithin f (Set.Ici 0)) Filter.atTop (nhds 1) := hbc

/-- Because `(0, ∞)` belongs to `Filter.atTop`, the asymptotic slope condition within `[0, ∞)` is
unconditionally equivalent to `Filter.Tendsto (deriv f) Filter.atTop (nhds 1)`. -/
theorem isBlasiusAsymptoticBC_iff_tendsto_deriv {f : ℝ → ℝ} :
    IsBlasiusAsymptoticBC f ↔ Filter.Tendsto (deriv f) Filter.atTop (nhds 1) := by
  rw [isBlasiusAsymptoticBC_iff]
  refine Filter.tendsto_congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with η hη
  exact derivWithin_Ici_eq_deriv_of_pos f hη

/-- Transfer of `IsBlasiusAsymptoticBC` across functions agreeing on `[0, ∞)`. -/
theorem IsBlasiusAsymptoticBC.congr_Ici {f g : ℝ → ℝ} (hbc : IsBlasiusAsymptoticBC f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsBlasiusAsymptoticBC g := by
  refine hbc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
  exact derivWithin_congr hfg (hfg hη)

theorem isBlasiusAsymptoticBC_congr_Ici {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsBlasiusAsymptoticBC f ↔ IsBlasiusAsymptoticBC g :=
  ⟨fun h ↦ h.congr_Ici hfg, fun h ↦ h.congr_Ici hfg.symm⟩

@[grind =]
theorem isBlasiusBVP_iff {f : ℝ → ℝ} :
    IsBlasiusBVP f ↔ IsBlasiusODESolution f ∧ IsBlasiusOriginBC f ∧ IsBlasiusAsymptoticBC f :=
  Iff.rfl

theorem IsBlasiusBVP.odeSolution {f : ℝ → ℝ} (hf : IsBlasiusBVP f) : IsBlasiusODESolution f := hf.1
theorem IsBlasiusBVP.originBC {f : ℝ → ℝ} (hf : IsBlasiusBVP f) : IsBlasiusOriginBC f := hf.2.1
theorem IsBlasiusBVP.asymptoticBC {f : ℝ → ℝ} (hf : IsBlasiusBVP f) : IsBlasiusAsymptoticBC f :=
  hf.2.2

/-- Transfer of `IsBlasiusBVP` across functions agreeing on `[0, ∞)`. -/
theorem IsBlasiusBVP.congr_Ici {f g : ℝ → ℝ} (hf : IsBlasiusBVP f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsBlasiusBVP g :=
  ⟨hf.odeSolution.congr_Ici hfg, hf.originBC.congr_Ici hfg, hf.asymptoticBC.congr_Ici hfg⟩

theorem isBlasiusBVP_congr_Ici {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsBlasiusBVP f ↔ IsBlasiusBVP g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

@[grind =]
theorem isBlasiusIVP_iff {c : ℝ} {f : ℝ → ℝ} :
    IsBlasiusIVP c f ↔
      IsBlasiusODESolution f ∧ IsBlasiusOriginBC f ∧ iteratedDerivWithin 2 f (Set.Ici 0) 0 = c :=
  Iff.rfl

theorem IsBlasiusIVP.odeSolution {c : ℝ} {f : ℝ → ℝ} (hf : IsBlasiusIVP c f) :
    IsBlasiusODESolution f := hf.1
theorem IsBlasiusIVP.originBC {c : ℝ} {f : ℝ → ℝ} (hf : IsBlasiusIVP c f) :
    IsBlasiusOriginBC f := hf.2.1
theorem IsBlasiusIVP.iteratedDerivWithin_two_zero {c : ℝ} {f : ℝ → ℝ} (hf : IsBlasiusIVP c f) :
    iteratedDerivWithin 2 f (Set.Ici 0) 0 = c := hf.2.2

/-- Transfer of `IsBlasiusIVP c` across functions agreeing on `[0, ∞)`. -/
theorem IsBlasiusIVP.congr_Ici {c : ℝ} {f g : ℝ → ℝ} (hf : IsBlasiusIVP c f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsBlasiusIVP c g :=
  ⟨hf.odeSolution.congr_Ici hfg, hf.originBC.congr_Ici hfg, by
    rw [← iteratedDerivWithin_congr hfg (Set.self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)]
    exact hf.iteratedDerivWithin_two_zero⟩

theorem isBlasiusIVP_congr_Ici {c : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsBlasiusIVP c f ↔ IsBlasiusIVP c g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

/-! ## 3. Extended Blasius Problem (`1 ≤ P ≤ 2`) -/

/-- Differential residual `f'''(η) (f''(η))^(P - 1) + (1 / 2) f(η) f''(η)` of the extended
power-law Blasius equation on `[0, ∞)`, evaluated via right-sided iterated derivatives within
`Set.Ici 0`. -/
noncomputable def extendedBlasiusResidual (P : ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  iteratedDerivWithin 3 f (Set.Ici 0) η * (iteratedDerivWithin 2 f (Set.Ici 0) η) ^ (P - 1) +
    (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η

/-- `C^3([0, ∞))` solution predicate for the extended Blasius equation
`f''' (f'')^(P - 1) + (1 / 2) f f'' = 0`, guarding real fractional powers `(f''(η))^(P - 1)` by
requiring `0 ≤ f''(η)` on `[0, ∞)` whenever `P - 1` is not a natural number. -/
def IsExtendedBlasiusODESolution (P : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 f (Set.Ici 0) ∧
    ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
      ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η) ∧
    ∀ η ∈ Set.Ici (0 : ℝ), extendedBlasiusResidual P f η = 0

/-- Extended Blasius boundary value problem on `[0, ∞)` with power-law index `P`: a `C^3([0, ∞))`
extended Blasius ODE solution satisfying `f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
def IsExtendedBlasiusBVP (P : ℝ) (f : ℝ → ℝ) : Prop :=
  IsExtendedBlasiusODESolution P f ∧ IsBlasiusOriginBC f ∧ IsBlasiusAsymptoticBC f

/-- Extended Blasius initial value problem on `[0, ∞)` with power-law index `P` and prescribed
initial second derivative `f''(0) = c`, together with `f(0) = f'(0) = 0`. -/
def IsExtendedBlasiusIVP (P c : ℝ) (f : ℝ → ℝ) : Prop :=
  IsExtendedBlasiusODESolution P f ∧ IsBlasiusOriginBC f ∧ iteratedDerivWithin 2 f (Set.Ici 0) 0 = c

/-- Truncated finite-interval extended Blasius boundary value problem on `[0, ηInf]` (`0 < ηInf`),
imposing `f(0) = f'(0) = 0` and the right-endpoint slope condition `f'(ηInf) = 1`. -/
def IsTruncatedExtendedBlasiusBVP (P ηInf : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ηInf ∧
    ContDiffOn ℝ 3 f (Set.Icc 0 ηInf) ∧
    ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
      ∀ η ∈ Set.Icc 0 ηInf, 0 ≤ iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η) ∧
    (∀ η ∈ Set.Icc 0 ηInf,
      iteratedDerivWithin 3 f (Set.Icc 0 ηInf) η *
          (iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η) ^ (P - 1) +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η = 0) ∧
    f 0 = 0 ∧
    derivWithin f (Set.Icc 0 ηInf) 0 = 0 ∧
    derivWithin f (Set.Icc 0 ηInf) ηInf = 1

/-- Piecewise-`C^3`, globally `C^2([0, ∞))` extended Blasius boundary value problem with interior
junction point `0 < ηJoin`, satisfying the extended Blasius equation on `[0, ηJoin)` and
`(ηJoin, ∞)` together with `f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
def IsPiecewiseExtendedBlasiusBVP (P ηJoin : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ηJoin ∧
    ContDiffOn ℝ 2 f (Set.Ici 0) ∧
    ContDiffOn ℝ 3 f (Set.Icc 0 ηJoin) ∧
    ContDiffOn ℝ 3 f (Set.Ici ηJoin) ∧
    ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
      ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η) ∧
    (∀ η ∈ Set.Ico 0 ηJoin, extendedBlasiusResidual P f η = 0) ∧
    (∀ η ∈ Set.Ioi ηJoin, extendedBlasiusResidual P f η = 0) ∧
    IsBlasiusOriginBC f ∧
    IsBlasiusAsymptoticBC f

theorem extendedBlasiusResidual_def (P : ℝ) (f : ℝ → ℝ) :
    extendedBlasiusResidual P f = fun η ↦
      iteratedDerivWithin 3 f (Set.Ici 0) η * (iteratedDerivWithin 2 f (Set.Ici 0) η) ^ (P - 1) +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := rfl

@[grind =]
theorem extendedBlasiusResidual_apply (P : ℝ) (f : ℝ → ℝ) (η : ℝ) :
    extendedBlasiusResidual P f η =
      iteratedDerivWithin 3 f (Set.Ici 0) η * (iteratedDerivWithin 2 f (Set.Ici 0) η) ^ (P - 1) +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := rfl

/-- For a globally `C^3` function `f : ℝ → ℝ`, `extendedBlasiusResidual P f η` on `[0, ∞)`
coincides with `iteratedDeriv 3 f η * (iteratedDeriv 2 f η) ^ (P - 1) + (1 / 2) * f η *
iteratedDeriv 2 f η`. -/
theorem extendedBlasiusResidual_eq_of_contDiff {P : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    extendedBlasiusResidual P f η =
      iteratedDeriv 3 f η * (iteratedDeriv 2 f η) ^ (P - 1) +
        (1 / 2 : ℝ) * f η * iteratedDeriv 2 f η := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [extendedBlasiusResidual_apply, iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hf hη,
    iteratedDerivWithin_Ici_eq_iteratedDeriv_of_contDiff hf₂ hη]

/-- At any interior point `0 < η`, `extendedBlasiusResidual P f η` coincides with the global
iterated-derivative expression without regularity assumptions on `f`. -/
theorem extendedBlasiusResidual_eq_of_pos (P : ℝ) (f : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    extendedBlasiusResidual P f η =
      iteratedDeriv 3 f η * (iteratedDeriv 2 f η) ^ (P - 1) +
        (1 / 2 : ℝ) * f η * iteratedDeriv 2 f η := by
  rw [extendedBlasiusResidual_apply, iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos 3 f hη,
    iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos 2 f hη]

/-- Local congruence of `extendedBlasiusResidual` under eventual equality within `Set.Ici 0`. -/
theorem extendedBlasiusResidual_congr_nhdsWithin {P : ℝ} {f g : ℝ → ℝ} {η : ℝ}
    (hfg : f =ᶠ[𝓝[Set.Ici 0] η] g) (hη : f η = g η) :
    extendedBlasiusResidual P f η = extendedBlasiusResidual P g η := by
  rw [extendedBlasiusResidual_apply, extendedBlasiusResidual_apply,
    hfg.iteratedDerivWithin_eq hη, hfg.iteratedDerivWithin_eq hη, hη]

/-- Two functions agreeing on `[0, ∞)` have identical extended Blasius residuals at every point of
`[0, ∞)`. -/
theorem extendedBlasiusResidual_congr_Ici {P : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ici 0)) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    extendedBlasiusResidual P f η = extendedBlasiusResidual P g η :=
  extendedBlasiusResidual_congr_nhdsWithin hfg.eventuallyEq_nhdsWithin (hfg hη)

@[simp]
theorem extendedBlasiusResidual_const (P c η : ℝ) :
    extendedBlasiusResidual P (fun _ ↦ c) η = 0 := by
  simp only [extendedBlasiusResidual_apply, iteratedDerivWithin_const, OfNat.ofNat_ne_zero,
    ↓reduceIte, zero_mul, mul_zero, add_zero]

@[simp, grind =]
theorem extendedBlasiusResidual_zero (P η : ℝ) : extendedBlasiusResidual P 0 η = 0 :=
  extendedBlasiusResidual_const P 0 η

@[grind =]
theorem isExtendedBlasiusODESolution_iff {P : ℝ} {f : ℝ → ℝ} :
    IsExtendedBlasiusODESolution P f ↔
      ContDiffOn ℝ 3 f (Set.Ici 0) ∧
        ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
          ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η) ∧
        ∀ η ∈ Set.Ici (0 : ℝ), extendedBlasiusResidual P f η = 0 := Iff.rfl

theorem IsExtendedBlasiusODESolution.contDiffOn {P : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusODESolution P f) : ContDiffOn ℝ 3 f (Set.Ici 0) := hf.1

theorem IsExtendedBlasiusODESolution.iteratedDerivWithin_two_nonneg {P : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusODESolution P f) (hP : ∀ n : ℕ, P - 1 ≠ (n : ℝ)) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) : 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η := hf.2.1 hP η hη

theorem IsExtendedBlasiusODESolution.residual_eq_zero {P : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusODESolution P f) {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    extendedBlasiusResidual P f η = 0 := hf.2.2 η hη

/-- Transfer of `IsExtendedBlasiusODESolution P` across functions agreeing on `[0, ∞)`. -/
theorem IsExtendedBlasiusODESolution.congr_Ici {P : ℝ} {f g : ℝ → ℝ}
    (hf : IsExtendedBlasiusODESolution P f) (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsExtendedBlasiusODESolution P g :=
  ⟨hf.contDiffOn.congr hfg.symm,
    fun hP η hη ↦ by
      rw [← iteratedDerivWithin_congr hfg hη]
      exact hf.iteratedDerivWithin_two_nonneg hP hη,
    fun η hη ↦ by
      rw [← extendedBlasiusResidual_congr_Ici hfg hη]
      exact hf.residual_eq_zero hη⟩

theorem isExtendedBlasiusODESolution_congr_Ici {P : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsExtendedBlasiusODESolution P f ↔ IsExtendedBlasiusODESolution P g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

@[grind =]
theorem isExtendedBlasiusBVP_iff {P : ℝ} {f : ℝ → ℝ} :
    IsExtendedBlasiusBVP P f ↔
      IsExtendedBlasiusODESolution P f ∧ IsBlasiusOriginBC f ∧ IsBlasiusAsymptoticBC f := Iff.rfl

theorem IsExtendedBlasiusBVP.odeSolution {P : ℝ} {f : ℝ → ℝ} (hf : IsExtendedBlasiusBVP P f) :
    IsExtendedBlasiusODESolution P f := hf.1

theorem IsExtendedBlasiusBVP.originBC {P : ℝ} {f : ℝ → ℝ} (hf : IsExtendedBlasiusBVP P f) :
    IsBlasiusOriginBC f := hf.2.1

theorem IsExtendedBlasiusBVP.asymptoticBC {P : ℝ} {f : ℝ → ℝ} (hf : IsExtendedBlasiusBVP P f) :
    IsBlasiusAsymptoticBC f := hf.2.2

/-- Transfer of `IsExtendedBlasiusBVP P` across functions agreeing on `[0, ∞)`. -/
theorem IsExtendedBlasiusBVP.congr_Ici {P : ℝ} {f g : ℝ → ℝ} (hf : IsExtendedBlasiusBVP P f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsExtendedBlasiusBVP P g :=
  ⟨hf.odeSolution.congr_Ici hfg, hf.originBC.congr_Ici hfg, hf.asymptoticBC.congr_Ici hfg⟩

theorem isExtendedBlasiusBVP_congr_Ici {P : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsExtendedBlasiusBVP P f ↔ IsExtendedBlasiusBVP P g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

@[grind =]
theorem isExtendedBlasiusIVP_iff {P c : ℝ} {f : ℝ → ℝ} :
    IsExtendedBlasiusIVP P c f ↔
      IsExtendedBlasiusODESolution P f ∧ IsBlasiusOriginBC f ∧
        iteratedDerivWithin 2 f (Set.Ici 0) 0 = c := Iff.rfl

theorem IsExtendedBlasiusIVP.odeSolution {P c : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusIVP P c f) : IsExtendedBlasiusODESolution P f := hf.1
theorem IsExtendedBlasiusIVP.originBC {P c : ℝ} {f : ℝ → ℝ} (hf : IsExtendedBlasiusIVP P c f) :
    IsBlasiusOriginBC f := hf.2.1
theorem IsExtendedBlasiusIVP.iteratedDerivWithin_two_zero {P c : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusIVP P c f) : iteratedDerivWithin 2 f (Set.Ici 0) 0 = c := hf.2.2

/-- Transfer of `IsExtendedBlasiusIVP P c` across functions agreeing on `[0, ∞)`. -/
theorem IsExtendedBlasiusIVP.congr_Ici {P c : ℝ} {f g : ℝ → ℝ}
    (hf : IsExtendedBlasiusIVP P c f) (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsExtendedBlasiusIVP P c g :=
  ⟨hf.odeSolution.congr_Ici hfg, hf.originBC.congr_Ici hfg, by
    rw [← iteratedDerivWithin_congr hfg (Set.self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)]
    exact hf.iteratedDerivWithin_two_zero⟩

theorem isExtendedBlasiusIVP_congr_Ici {P c : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0)) :
    IsExtendedBlasiusIVP P c f ↔ IsExtendedBlasiusIVP P c g :=
  ⟨fun hf ↦ hf.congr_Ici hfg, fun hg ↦ hg.congr_Ici hfg.symm⟩

@[grind =]
theorem isTruncatedExtendedBlasiusBVP_iff {P ηInf : ℝ} {f : ℝ → ℝ} :
    IsTruncatedExtendedBlasiusBVP P ηInf f ↔
      0 < ηInf ∧ ContDiffOn ℝ 3 f (Set.Icc 0 ηInf) ∧
        ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
          ∀ η ∈ Set.Icc 0 ηInf, 0 ≤ iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η) ∧
        (∀ η ∈ Set.Icc 0 ηInf,
          iteratedDerivWithin 3 f (Set.Icc 0 ηInf) η *
              (iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η) ^ (P - 1) +
            (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Icc 0 ηInf) η = 0) ∧
        f 0 = 0 ∧ derivWithin f (Set.Icc 0 ηInf) 0 = 0 ∧
        derivWithin f (Set.Icc 0 ηInf) ηInf = 1 := Iff.rfl

@[grind =]
theorem isPiecewiseExtendedBlasiusBVP_iff {P ηJoin : ℝ} {f : ℝ → ℝ} :
    IsPiecewiseExtendedBlasiusBVP P ηJoin f ↔
      0 < ηJoin ∧ ContDiffOn ℝ 2 f (Set.Ici 0) ∧
        ContDiffOn ℝ 3 f (Set.Icc 0 ηJoin) ∧ ContDiffOn ℝ 3 f (Set.Ici ηJoin) ∧
        ((∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
          ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η) ∧
        (∀ η ∈ Set.Ico 0 ηJoin, extendedBlasiusResidual P f η = 0) ∧
        (∀ η ∈ Set.Ioi ηJoin, extendedBlasiusResidual P f η = 0) ∧
        IsBlasiusOriginBC f ∧ IsBlasiusAsymptoticBC f := Iff.rfl

/-! ### Specializations at `P = 1`, `1 < P < 2`, and `P = 2` -/

/-- At `P = 1`, the extended Blasius differential residual reduces identically to the classical
Blasius differential residual. -/
@[simp, grind =]
theorem extendedBlasiusResidual_one (f : ℝ → ℝ) (η : ℝ) :
    extendedBlasiusResidual 1 f η = blasiusResidual f η := by
  rw [extendedBlasiusResidual_apply, blasiusResidual_apply, sub_self, Real.rpow_zero, mul_one]

/-- At `P = 1`, `IsExtendedBlasiusODESolution 1 f` is equivalent to `IsBlasiusODESolution f`. -/
@[simp, grind =]
theorem isExtendedBlasiusODESolution_one_iff {f : ℝ → ℝ} :
    IsExtendedBlasiusODESolution 1 f ↔ IsBlasiusODESolution f := by
  rw [isExtendedBlasiusODESolution_iff, isBlasiusODESolution_iff]
  have hfalse : ¬ ∀ n : ℕ, (1 : ℝ) - 1 ≠ (n : ℝ) := fun h ↦ h 0 (by norm_num)
  simp only [hfalse, IsEmpty.forall_iff, true_and, extendedBlasiusResidual_one]

/-- At `P = 1`, `IsExtendedBlasiusBVP 1 f` is equivalent to `IsBlasiusBVP f`. -/
@[simp, grind =]
theorem isExtendedBlasiusBVP_one_iff {f : ℝ → ℝ} :
    IsExtendedBlasiusBVP 1 f ↔ IsBlasiusBVP f := by
  rw [isExtendedBlasiusBVP_iff, isBlasiusBVP_iff, isExtendedBlasiusODESolution_one_iff]

/-- At `P = 1`, `IsExtendedBlasiusIVP 1 c f` is equivalent to `IsBlasiusIVP c f`. -/
@[simp, grind =]
theorem isExtendedBlasiusIVP_one_iff {c : ℝ} {f : ℝ → ℝ} :
    IsExtendedBlasiusIVP 1 c f ↔ IsBlasiusIVP c f := by
  rw [isExtendedBlasiusIVP_iff, isBlasiusIVP_iff, isExtendedBlasiusODESolution_one_iff]

/-- For `1 < P < 2`, the exponent `P - 1` lies strictly in `(0, 1)` and hence never equals a
natural number `(n : ℝ)`. -/
theorem sub_one_ne_natCast_of_mem_Ioo {P : ℝ} (hP₁ : 1 < P) (hP₂ : P < 2) (n : ℕ) :
    P - 1 ≠ (n : ℝ) := by
  rcases n with _ | m
  · push_cast; linarith
  · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith

/-- For `1 < P < 2`, `IsExtendedBlasiusODESolution P f` unconditionally enforces non-negative
second derivative `0 ≤ f''(η)` across `[0, ∞)` alongside `C^3([0, ∞))` regularity and vanishing
extended Blasius residual. -/
theorem isExtendedBlasiusODESolution_iff_of_mem_Ioo {P : ℝ} {f : ℝ → ℝ}
    (hP₁ : 1 < P) (hP₂ : P < 2) :
    IsExtendedBlasiusODESolution P f ↔
      ContDiffOn ℝ 3 f (Set.Ici 0) ∧
        (∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ iteratedDerivWithin 2 f (Set.Ici 0) η) ∧
        ∀ η ∈ Set.Ici (0 : ℝ), extendedBlasiusResidual P f η = 0 := by
  rw [isExtendedBlasiusODESolution_iff]
  have hne : ∀ n : ℕ, P - 1 ≠ (n : ℝ) := sub_one_ne_natCast_of_mem_Ioo hP₁ hP₂
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ h hne, fun h _ ↦ h⟩

/-- At Liao's critical exponent `P = 2`, the extended Blasius residual reduces to the quadratic
product `f'''(η) f''(η) + (1 / 2) f(η) f''(η)`. -/
@[simp, grind =]
theorem extendedBlasiusResidual_two (f : ℝ → ℝ) (η : ℝ) :
    extendedBlasiusResidual 2 f η =
      iteratedDerivWithin 3 f (Set.Ici 0) η * iteratedDerivWithin 2 f (Set.Ici 0) η +
        (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η := by
  rw [extendedBlasiusResidual_apply]
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- At `P = 2`, the exponent `P - 1 = 1` is a natural number, so `IsExtendedBlasiusODESolution 2 f`
reduces directly to `C^3([0, ∞))` regularity and `f''' f'' + (1 / 2) f f'' = 0` on `[0, ∞)`. -/
@[simp, grind =]
theorem isExtendedBlasiusODESolution_two_iff {f : ℝ → ℝ} :
    IsExtendedBlasiusODESolution 2 f ↔
      ContDiffOn ℝ 3 f (Set.Ici 0) ∧
        ∀ η ∈ Set.Ici (0 : ℝ),
          iteratedDerivWithin 3 f (Set.Ici 0) η * iteratedDerivWithin 2 f (Set.Ici 0) η +
            (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η = 0 := by
  rw [isExtendedBlasiusODESolution_iff]
  have hfalse : ¬ ∀ n : ℕ, (2 : ℝ) - 1 ≠ (n : ℝ) := fun h ↦ h 1 (by norm_num)
  simp only [hfalse, IsEmpty.forall_iff, true_and, extendedBlasiusResidual_two]

/-- At `P = 2`, `IsPiecewiseExtendedBlasiusBVP 2 ηJoin f` drops the non-natural-power curvature
sign guard and requires piecewise `C^3` regularity, global `C^2([0, ∞))` regularity, the `P = 2`
ODE on `[0, ηJoin)` and `(ηJoin, ∞)`, and the Blasius boundary conditions. -/
@[simp, grind =]
theorem isPiecewiseExtendedBlasiusBVP_two_iff {ηJoin : ℝ} {f : ℝ → ℝ} :
    IsPiecewiseExtendedBlasiusBVP 2 ηJoin f ↔
      0 < ηJoin ∧
        ContDiffOn ℝ 2 f (Set.Ici 0) ∧
        ContDiffOn ℝ 3 f (Set.Icc 0 ηJoin) ∧
        ContDiffOn ℝ 3 f (Set.Ici ηJoin) ∧
        (∀ η ∈ Set.Ico 0 ηJoin,
          iteratedDerivWithin 3 f (Set.Ici 0) η * iteratedDerivWithin 2 f (Set.Ici 0) η +
            (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η = 0) ∧
        (∀ η ∈ Set.Ioi ηJoin,
          iteratedDerivWithin 3 f (Set.Ici 0) η * iteratedDerivWithin 2 f (Set.Ici 0) η +
            (1 / 2 : ℝ) * f η * iteratedDerivWithin 2 f (Set.Ici 0) η = 0) ∧
        IsBlasiusOriginBC f ∧
        IsBlasiusAsymptoticBC f := by
  rw [isPiecewiseExtendedBlasiusBVP_iff]
  have hfalse : ¬ ∀ n : ℕ, (2 : ℝ) - 1 ≠ (n : ℝ) := fun h ↦ h 1 (by norm_num)
  simp only [hfalse, IsEmpty.forall_iff, true_and, extendedBlasiusResidual_two]

/-! ## 4. Scaling Groups and Non-ITM Operators -/

/-- Repaired classical Blasius similarity coordinate scaling `η* = λ^(-α) η`. -/
noncomputable def blasiusScaleCoord (α lam η : ℝ) : ℝ := lam ^ (-α) * η

/-- Literal printed coordinate map `η ↦ λ^(-α)` omitting the factor `η`, retained for formal
disproof of the Equation (2) literal typo. -/
noncomputable def blasiusLiteralTypoCoord (α lam : ℝ) : ℝ → ℝ := Function.const ℝ (lam ^ (-α))

/-- Classical Blasius function scaling `(f*)(η*) = λ^α f(λ^α η*)`. -/
noncomputable def blasiusScaleFun (α lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) : ℝ :=
  lam ^ α * f (lam ^ α * ηStar)

/-- Extended Blasius similarity coordinate scaling `η* = λ^δ η`. -/
noncomputable def extendedScaleCoord (δ lam η : ℝ) : ℝ := lam ^ δ * η

/-- Extended Blasius function scaling `(f*)(η*) = λ f(λ^(-δ) η*)`. -/
noncomputable def extendedScaleFun (δ lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) : ℝ :=
  lam * f (lam ^ (-δ) * ηStar)

/-- Scaling invariance exponent `δ(P) = (2 - P) / (1 - 2 P)` of the extended Blasius equation. -/
noncomputable def scalingExponent (P : ℝ) : ℝ := (2 - P) / (1 - 2 * P)

/-- Töpfer–Fazio non-iterative transformation parameter `λ = (df*/dη*(η*_∞))^(1 / (1 - δ))`
computed from the asymptotic or truncated slope `slopeStar`. -/
noncomputable def nonItmLambda (δ slopeStar : ℝ) : ℝ := slopeStar ^ (1 / (1 - δ))

/-- Missing initial second derivative `f''(0) = λ^(2 δ - 1) (d^2 f*/dη*^2)(0)` recovered by the
non-iterative transformation method. -/
noncomputable def nonItmMissingInitialCondition (δ lam curvZeroStar : ℝ) : ℝ :=
  lam ^ (2 * δ - 1) * curvZeroStar

/-- Rescaled BVP solution `f(η) = λ⁻¹ f*(λ^δ η)` recovered from the auxiliary starred IVP
solution `f*`. -/
noncomputable def nonItmRecoverFun (δ lam : ℝ) (fStar : ℝ → ℝ) (η : ℝ) : ℝ :=
  lam⁻¹ * fStar (lam ^ δ * η)

/-- Rescaled outer truncation point `η_∞ = λ^(-δ) η*_∞` corresponding to the starred truncated
boundary `η*_∞`. -/
noncomputable def nonItmRescaledBoundary (δ lam ηStarInf : ℝ) : ℝ := lam ^ (-δ) * ηStarInf

theorem blasiusScaleCoord_def (α lam : ℝ) : blasiusScaleCoord α lam = fun η ↦ lam ^ (-α) * η := rfl
@[simp, grind =]
theorem blasiusScaleCoord_apply (α lam η : ℝ) : blasiusScaleCoord α lam η = lam ^ (-α) * η := rfl

theorem blasiusLiteralTypoCoord_def (α lam : ℝ) :
    blasiusLiteralTypoCoord α lam = Function.const ℝ (lam ^ (-α)) := rfl
@[simp, grind =]
theorem blasiusLiteralTypoCoord_apply (α lam η : ℝ) :
    blasiusLiteralTypoCoord α lam η = lam ^ (-α) := rfl

theorem blasiusScaleFun_def (α lam : ℝ) (f : ℝ → ℝ) :
    blasiusScaleFun α lam f = fun ηStar ↦ lam ^ α * f (lam ^ α * ηStar) := rfl
@[simp, grind =]
theorem blasiusScaleFun_apply (α lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) :
    blasiusScaleFun α lam f ηStar = lam ^ α * f (lam ^ α * ηStar) := rfl

theorem extendedScaleCoord_def (δ lam : ℝ) : extendedScaleCoord δ lam = fun η ↦ lam ^ δ * η := rfl
@[simp, grind =]
theorem extendedScaleCoord_apply (δ lam η : ℝ) : extendedScaleCoord δ lam η = lam ^ δ * η := rfl

theorem extendedScaleFun_def (δ lam : ℝ) (f : ℝ → ℝ) :
    extendedScaleFun δ lam f = fun ηStar ↦ lam * f (lam ^ (-δ) * ηStar) := rfl
@[simp, grind =]
theorem extendedScaleFun_apply (δ lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) :
    extendedScaleFun δ lam f ηStar = lam * f (lam ^ (-δ) * ηStar) := rfl

@[grind =]
theorem scalingExponent_def (P : ℝ) : scalingExponent P = (2 - P) / (1 - 2 * P) := rfl

theorem nonItmLambda_def (δ : ℝ) : nonItmLambda δ = fun slopeStar ↦ slopeStar ^ (1 / (1 - δ)) := rfl
@[simp, grind =]
theorem nonItmLambda_apply (δ slopeStar : ℝ) :
    nonItmLambda δ slopeStar = slopeStar ^ (1 / (1 - δ)) := rfl

theorem nonItmMissingInitialCondition_def (δ lam : ℝ) :
    nonItmMissingInitialCondition δ lam = fun curvZeroStar ↦ lam ^ (2 * δ - 1) * curvZeroStar :=
  rfl
@[simp, grind =]
theorem nonItmMissingInitialCondition_apply (δ lam curvZeroStar : ℝ) :
    nonItmMissingInitialCondition δ lam curvZeroStar = lam ^ (2 * δ - 1) * curvZeroStar := rfl

theorem nonItmRecoverFun_def (δ lam : ℝ) (fStar : ℝ → ℝ) :
    nonItmRecoverFun δ lam fStar = fun η ↦ lam⁻¹ * fStar (lam ^ δ * η) := rfl
@[simp, grind =]
theorem nonItmRecoverFun_apply (δ lam : ℝ) (fStar : ℝ → ℝ) (η : ℝ) :
    nonItmRecoverFun δ lam fStar η = lam⁻¹ * fStar (lam ^ δ * η) := rfl

theorem nonItmRescaledBoundary_def (δ lam : ℝ) :
    nonItmRescaledBoundary δ lam = fun ηStarInf ↦ lam ^ (-δ) * ηStarInf := rfl
@[simp, grind =]
theorem nonItmRescaledBoundary_apply (δ lam ηStarInf : ℝ) :
    nonItmRescaledBoundary δ lam ηStarInf = lam ^ (-δ) * ηStarInf := rfl

/-! ### `scalingExponent` Specializations and Sign Bounds -/

/-- At `P = 1` (classical Newtonian Blasius flow), `scalingExponent 1 = -1`. -/
@[simp, grind =]
theorem scalingExponent_one : scalingExponent 1 = -1 := by
  rw [scalingExponent_def]; norm_num

/-- At `P = 3 / 2` (Fazio's shear-thickening benchmark), `scalingExponent (3 / 2) = -1 / 4`. -/
@[simp, grind =]
theorem scalingExponent_three_halves : scalingExponent (3 / 2) = -1 / 4 := by
  rw [scalingExponent_def]; norm_num

/-- At Liao's critical exponent `P = 2`, `scalingExponent 2 = 0`. -/
@[simp, grind =]
theorem scalingExponent_two : scalingExponent 2 = 0 := by
  rw [scalingExponent_def]; norm_num

/-- For `1 ≤ P`, the denominator `1 - 2 P` of `scalingExponent P` is strictly negative. -/
theorem one_sub_two_mul_lt_zero {P : ℝ} (hP : 1 ≤ P) : 1 - 2 * P < 0 := by linarith

/-- For `1 ≤ P`, the denominator `1 - 2 P` of `scalingExponent P` is nonzero. -/
theorem one_sub_two_mul_ne_zero {P : ℝ} (hP : 1 ≤ P) : 1 - 2 * P ≠ 0 :=
  (one_sub_two_mul_lt_zero hP).ne

/-- For `1 ≤ P < 2`, the scaling exponent `δ = (2 - P) / (1 - 2 P)` is strictly negative. -/
theorem scalingExponent_lt_zero {P : ℝ} (hP₁ : 1 ≤ P) (hP₂ : P < 2) :
    scalingExponent P < 0 := by
  rw [scalingExponent_def]
  exact div_neg_of_pos_of_neg (by linarith) (one_sub_two_mul_lt_zero hP₁)

/-- For `1 ≤ P < 2`, `1 < 1 - scalingExponent P`. -/
theorem one_lt_one_sub_scalingExponent {P : ℝ} (hP₁ : 1 ≤ P) (hP₂ : P < 2) :
    1 < 1 - scalingExponent P := by linarith [scalingExponent_lt_zero hP₁ hP₂]

/-- For `1 ≤ P < 2`, `2 * scalingExponent P - 1 < 0`. -/
theorem two_mul_scalingExponent_sub_one_lt_zero {P : ℝ} (hP₁ : 1 ≤ P) (hP₂ : P < 2) :
    2 * scalingExponent P - 1 < 0 := by linarith [scalingExponent_lt_zero hP₁ hP₂]

/-- Algebraic characterization of the scaling invariance exponent: when `1 - 2 P ≠ 0`, the degree
matching equation `(1 - 3 δ) + (1 - 2 δ) (P - 1) = 2 - 2 δ` holds if and only if
`δ = scalingExponent P`. -/
theorem scalingExponent_algebraic_iff {P δ : ℝ} (hP : 1 - 2 * P ≠ 0) :
    (1 - 3 * δ) + (1 - 2 * δ) * (P - 1) = 2 - 2 * δ ↔ δ = scalingExponent P := by
  rw [scalingExponent_def, eq_div_iff hP]
  constructor <;> intro h <;> linarith

/-! ### Classical/Extended Scaling Bridges, Group Action Laws, and Chain Rules -/

/-- At `δ = -1` and `α = 1`, `extendedScaleCoord (-1)` agrees identically with
`blasiusScaleCoord 1`. -/
theorem extendedScaleCoord_neg_one (lam : ℝ) :
    extendedScaleCoord (-1) lam = blasiusScaleCoord 1 lam := rfl
theorem extendedScaleCoord_neg_one_apply (lam η : ℝ) :
    extendedScaleCoord (-1) lam η = blasiusScaleCoord 1 lam η := rfl

/-- At `δ = -1` and `α = 1`, `extendedScaleFun (-1)` agrees identically with
`blasiusScaleFun 1`. -/
theorem extendedScaleFun_neg_one (lam : ℝ) (f : ℝ → ℝ) :
    extendedScaleFun (-1) lam f = blasiusScaleFun 1 lam f := by
  ext ηStar; rw [extendedScaleFun_apply, blasiusScaleFun_apply, neg_neg, Real.rpow_one]
theorem extendedScaleFun_neg_one_apply (lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) :
    extendedScaleFun (-1) lam f ηStar = blasiusScaleFun 1 lam f ηStar :=
  congrFun (extendedScaleFun_neg_one lam f) ηStar

/-- Rescaling recovery `nonItmRecoverFun δ lam` coincides with the inverse-parameter group action
`extendedScaleFun δ lam⁻¹`. -/
theorem nonItmRecoverFun_eq_extendedScaleFun_inv (δ lam : ℝ) (fStar : ℝ → ℝ) :
    nonItmRecoverFun δ lam fStar = extendedScaleFun δ lam⁻¹ fStar := by
  ext η; rw [nonItmRecoverFun_apply, extendedScaleFun_apply, Real.rpow_neg_eq_inv_rpow, inv_inv]
theorem nonItmRecoverFun_eq_extendedScaleFun_inv_apply (δ lam : ℝ) (fStar : ℝ → ℝ) (η : ℝ) :
    nonItmRecoverFun δ lam fStar η = extendedScaleFun δ lam⁻¹ fStar η :=
  congrFun (nonItmRecoverFun_eq_extendedScaleFun_inv δ lam fStar) η

/-- Rescaled outer boundary `nonItmRescaledBoundary δ lam` coincides with the inverse-parameter
coordinate map `extendedScaleCoord δ lam⁻¹`. -/
theorem nonItmRescaledBoundary_eq_extendedScaleCoord_inv (δ lam ηStarInf : ℝ) :
    nonItmRescaledBoundary δ lam ηStarInf = extendedScaleCoord δ lam⁻¹ ηStarInf := by
  rw [nonItmRescaledBoundary_apply, extendedScaleCoord_apply, Real.rpow_neg_eq_inv_rpow]

/-- Multiplicative group action law for `extendedScaleFun` under positive scale parameters. -/
theorem extendedScaleFun_mul {δ lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (f : ℝ → ℝ) :
    extendedScaleFun δ (lam₁ * lam₂) f =
      extendedScaleFun δ lam₁ (extendedScaleFun δ lam₂ f) := by
  ext ηStar
  rw [extendedScaleFun_apply, extendedScaleFun_apply, extendedScaleFun_apply,
    Real.mul_rpow h₁.le h₂.le]
  ring_nf

/-- Left inverse property: `nonItmRecoverFun δ lam` recovers `f` from `extendedScaleFun δ lam f`
for every `0 < lam`. -/
theorem nonItmRecoverFun_extendedScaleFun {δ lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    nonItmRecoverFun δ lam (extendedScaleFun δ lam f) = f := by
  ext η
  have hmul : lam ^ (-δ) * (lam ^ δ * η) = η := by
    rw [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [nonItmRecoverFun_apply, extendedScaleFun_apply, hmul, ← mul_assoc, inv_mul_cancel₀ hlam.ne',
    one_mul]

/-- Right inverse property: `extendedScaleFun δ lam` maps `nonItmRecoverFun δ lam fStar` back to
`fStar` for every `0 < lam`. -/
theorem extendedScaleFun_nonItmRecoverFun {δ lam : ℝ} (hlam : 0 < lam) (fStar : ℝ → ℝ) :
    extendedScaleFun δ lam (nonItmRecoverFun δ lam fStar) = fStar := by
  ext ηStar
  have hmul : lam ^ δ * (lam ^ (-δ) * ηStar) = ηStar := by
    rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [extendedScaleFun_apply, nonItmRecoverFun_apply, hmul, ← mul_assoc, mul_inv_cancel₀ hlam.ne',
    one_mul]

/-- When `δ < 0`, `1 < lam`, and `0 < ηStarInf`, rescaling expands the integration interval:
`ηStarInf < nonItmRescaledBoundary δ lam ηStarInf`. -/
theorem lt_nonItmRescaledBoundary_of_one_lt {δ lam ηStarInf : ℝ} (hδ : δ < 0) (hlam : 1 < lam)
    (hη : 0 < ηStarInf) :
    ηStarInf < nonItmRescaledBoundary δ lam ηStarInf := by
  rw [nonItmRescaledBoundary_apply]
  exact lt_mul_of_one_lt_left hη (Real.one_lt_rpow hlam (neg_pos.mpr hδ))

/-- Iterated right-sided derivative of `extendedScaleFun δ lam f` on `[0, ∞)` for `0 ≤ lam`. -/
theorem iteratedDerivWithin_extendedScaleFun_Ici {k : ℕ} {δ lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ici 0)) (hlam : 0 ≤ lam) {ηStar : ℝ}
    (hη : ηStar ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin k (extendedScaleFun δ lam f) (Set.Ici 0) ηStar =
      lam * (lam ^ (-δ)) ^ k * iteratedDerivWithin k f (Set.Ici 0) (lam ^ (-δ) * ηStar) := by
  have hmaps : Set.MapsTo (lam ^ (-δ) * ·) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx ↦ mul_nonneg (Real.rpow_nonneg hlam (-δ)) hx
  rw [extendedScaleFun_def, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_comp_const_smul hη (uniqueDiffOn_Ici 0) hf (lam ^ (-δ)) hmaps,
    smul_eq_mul, mul_assoc]

/-- First right-sided derivative of `extendedScaleFun δ lam f` on `[0, ∞)` for `0 ≤ lam`. -/
theorem derivWithin_extendedScaleFun_Ici {δ lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hlam : 0 ≤ lam) {ηStar : ℝ}
    (hη : ηStar ∈ Set.Ici (0 : ℝ)) :
    derivWithin (extendedScaleFun δ lam f) (Set.Ici 0) ηStar =
      lam * lam ^ (-δ) * derivWithin f (Set.Ici 0) (lam ^ (-δ) * ηStar) := by
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_extendedScaleFun_Ici hf hlam hη,
    pow_one, iteratedDerivWithin_one]

/-- Iterated right-sided derivative of `blasiusScaleFun α lam f` on `[0, ∞)` for `0 ≤ lam`. -/
theorem iteratedDerivWithin_blasiusScaleFun_Ici {k : ℕ} {α lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ici 0)) (hlam : 0 ≤ lam) {ηStar : ℝ}
    (hη : ηStar ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin k (blasiusScaleFun α lam f) (Set.Ici 0) ηStar =
      lam ^ α * (lam ^ α) ^ k * iteratedDerivWithin k f (Set.Ici 0) (lam ^ α * ηStar) := by
  have hmaps : Set.MapsTo (lam ^ α * ·) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx ↦ mul_nonneg (Real.rpow_nonneg hlam α) hx
  rw [blasiusScaleFun_def, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_comp_const_smul hη (uniqueDiffOn_Ici 0) hf (lam ^ α) hmaps,
    smul_eq_mul, mul_assoc]

/-- First right-sided derivative of `blasiusScaleFun α lam f` on `[0, ∞)` for `0 ≤ lam`. -/
theorem derivWithin_blasiusScaleFun_Ici {α lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hlam : 0 ≤ lam) {ηStar : ℝ}
    (hη : ηStar ∈ Set.Ici (0 : ℝ)) :
    derivWithin (blasiusScaleFun α lam f) (Set.Ici 0) ηStar =
      lam ^ α * lam ^ α * derivWithin f (Set.Ici 0) (lam ^ α * ηStar) := by
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_blasiusScaleFun_Ici hf hlam hη,
    pow_one, iteratedDerivWithin_one]

/-- Iterated right-sided derivative of `nonItmRecoverFun δ lam fStar` on `[0, ∞)` for `0 ≤ lam`. -/
theorem iteratedDerivWithin_nonItmRecoverFun_Ici {k : ℕ} {δ lam : ℝ} {fStar : ℝ → ℝ}
    (hf : ContDiffOn ℝ k fStar (Set.Ici 0)) (hlam : 0 ≤ lam) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    iteratedDerivWithin k (nonItmRecoverFun δ lam fStar) (Set.Ici 0) η =
      lam⁻¹ * (lam ^ δ) ^ k * iteratedDerivWithin k fStar (Set.Ici 0) (lam ^ δ * η) := by
  have hmaps : Set.MapsTo (lam ^ δ * ·) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx ↦ mul_nonneg (Real.rpow_nonneg hlam δ) hx
  rw [nonItmRecoverFun_def, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_comp_const_smul hη (uniqueDiffOn_Ici 0) hf (lam ^ δ) hmaps,
    smul_eq_mul, mul_assoc]

/-- First right-sided derivative of `nonItmRecoverFun δ lam fStar` on `[0, ∞)` for `0 ≤ lam`. -/
theorem derivWithin_nonItmRecoverFun_Ici {δ lam : ℝ} {fStar : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 fStar (Set.Ici 0)) (hlam : 0 ≤ lam) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) :
    derivWithin (nonItmRecoverFun δ lam fStar) (Set.Ici 0) η =
      lam⁻¹ * lam ^ δ * derivWithin fStar (Set.Ici 0) (lam ^ δ * η) := by
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_nonItmRecoverFun_Ici hf hlam hη,
    pow_one, iteratedDerivWithin_one]

/-! ## 5. Base Sanity Witnesses and Smooth-to-Piecewise Embedding -/

/-- Every constant function `η ↦ c` solves the classical Blasius differential equation on
`[0, ∞)`. -/
@[simp]
theorem isBlasiusODESolution_const (c : ℝ) : IsBlasiusODESolution (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun η _ ↦ blasiusResidual_const c η⟩

/-- The zero function `0 : ℝ → ℝ` solves the classical Blasius differential equation on
`[0, ∞)`. -/
@[simp]
theorem isBlasiusODESolution_zero : IsBlasiusODESolution 0 :=
  isBlasiusODESolution_const 0

@[simp]
theorem isBlasiusOriginBC_zero : IsBlasiusOriginBC 0 := by
  refine ⟨Pi.zero_apply 0, ?_⟩
  have h0 : (0 : ℝ → ℝ) = Function.const ℝ (0 : ℝ) := rfl
  rw [h0, derivWithin_const]
  rfl

/-- The zero function fails the asymptotic boundary condition `f'(η) → 1` as `η → ∞`. -/
@[simp]
theorem not_isBlasiusAsymptoticBC_zero : ¬ IsBlasiusAsymptoticBC 0 := by
  rw [isBlasiusAsymptoticBC_iff_tendsto_deriv]
  have hderiv : deriv (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := by
    ext η; exact deriv_const η (0 : ℝ)
  rw [hderiv]
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h01

/-- The zero function is not a solution of the classical Blasius boundary value problem because its
derivative vanishes identically rather than tending to `1`. -/
@[simp]
theorem not_isBlasiusBVP_zero : ¬ IsBlasiusBVP 0 := fun h ↦
  not_isBlasiusAsymptoticBC_zero h.asymptoticBC

/-- Every globally `C^3([0, ∞))` solution of `IsExtendedBlasiusBVP P f` restricts to a valid
solution of `IsPiecewiseExtendedBlasiusBVP P ηJoin f` at any interior junction `0 < ηJoin`. -/
theorem isPiecewiseExtendedBlasiusBVP_of_isExtendedBlasiusBVP {P ηJoin : ℝ} {f : ℝ → ℝ}
    (hf : IsExtendedBlasiusBVP P f) (hη : 0 < ηJoin) :
    IsPiecewiseExtendedBlasiusBVP P ηJoin f := by
  have hc3 : ContDiffOn ℝ 3 f (Set.Ici 0) := hf.odeSolution.contDiffOn
  refine ⟨hη, hc3.of_le (by norm_num), hc3.mono Set.Icc_subset_Ici_self,
    hc3.mono (Set.Ici_subset_Ici.mpr hη.le), hf.odeSolution.iteratedDerivWithin_two_nonneg,
    fun η hmem ↦ hf.odeSolution.residual_eq_zero hmem.1,
    fun η hmem ↦ hf.odeSolution.residual_eq_zero (hη.trans hmem).le,
    hf.originBC, hf.asymptoticBC⟩

end Papers.arxiv_2003_06264
