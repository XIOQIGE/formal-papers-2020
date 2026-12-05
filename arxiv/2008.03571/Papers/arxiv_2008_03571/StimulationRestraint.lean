module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stimulation and Restraint: Frequency Fluctuations, Drift, and Invariance Bounds

Algebraic and analytical foundations of the two-equilibrium differential diffusion model from the
Introduction and Section 1 (together with the drift, conditional mean, and diffusion coefficient
definitions from Sections 2, 4, and 6) of D. Koroliouk and V. S. Koroliuk, "Differential diffusion
model with two equilibrium states" (`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Linear frequency fluctuations, outer equilibria, and linear regression functions of increments
  (RFI): `freqFluctPlus`, `freqFluctMinus`, `outerEquilMinus`, `outerEquilPlus`, `linearRfiPlus`,
  `linearRfiMinus`, together with `freqFluctPlus_eq_sub`, `freqFluctMinus_eq_sub`,
  `prod_freqFluct_symm`, `outerEquilMinus_lt_zero`, `one_lt_outerEquilPlus`, `linearRfiPlus_eq`,
  and `linearRfiMinus_eq`.
- Nonlinear frequency and binary drift, conditional means, and diffusion coefficients:
  `freqDriftPlus`, `freqDriftMinus`, `binaryDrift`, `paperRawBinaryDrift`, `freqCondMeanPlus`,
  `freqCondMeanMinus`, `binaryCondMean`, `binaryDiffCoeffSq`, `binaryDiffCoeff`,
  `freqDiffCoeffSq`, `freqDiffCoeff`.
- Algebraic identities, balance relations, equilibrium root characterizations, zone sign lemmas,
  step-size interval invariance bounds, and continuity results.

## Source correspondence
- Introduction, Eqs. (0.12)–(0.14): `binaryDrift` defined via `V₀(c) = -(V⁺(p₊) - V⁻(p₋))` with
  `p± = (1 ± c) / 2`.
- Section 1, unnumbered displays and Eqs. (1.1)–(1.3): `freqFluctPlus`, `freqFluctMinus`,
  `freqFluctPlus_eq_sub`, `freqFluctMinus_eq_sub`, `prod_freqFluct_symm`, `freqDriftPlus`,
  `freqDriftMinus`, `freqDriftPlus_add_freqDriftMinus`, `outerEquilMinus`, `outerEquilPlus`,
  `outerEquilMinus_lt_zero`, `one_lt_outerEquilPlus`, `linearRfiPlus`, `linearRfiMinus`,
  `linearRfiPlus_eq`, `linearRfiMinus_eq`.
- Sections 2, 4, and 6, Eqs. (2.3)–(2.6), (4.1)–(4.2), (6.3)–(6.6): `paperRawBinaryDrift`,
  `binaryDrift_eq`, `freqCondMeanPlus`, `freqCondMeanMinus`, `binaryCondMean`,
  `binaryDiffCoeffSq`, `binaryDiffCoeff`, `freqDiffCoeffSq`, `freqDiffCoeff`, zone sign lemmas,
  and interval invariance bounds.

## Formalization Notes
- In Eq. (0.14) of `arXiv:2008.03571`, the binary drift `V₀(c)` is defined as
  `-(V⁺((1 + c) / 2) - V⁻((1 - c) / 2))`, which under `π₊ + π₋ = 1` simplifies to
  `(V / 8) * (1 - c^2) * (c + π) * (c - π)` where `π = π₊ - π₋` (`binaryDrift_eq`). By
  contrast, Eq. (2.4) writes `V₀(c) = -(V / 4) * (1 - c^2) * (c + π) * (c - π)`
  (`paperRawBinaryDrift`), differing by both a sign and a factor of `2`. Consequently, for
  `V > 0`, `0 < π₋ < π₊ < 1`, and `-1 < c < -(π₊ - π₋)`, `binaryDrift` is strictly positive
  (`binaryDrift_pos_of_lt_neg_pi`) whereas `paperRawBinaryDrift` is strictly negative.
- In Eq. (4.1), the positive conditional expectation `V₊(p₊)` requires `+V⁺(p₊)` rather than
  `∓V±(p±)` so that `V₊(p₊) + V₋(p₋) = 1` holds whenever `p₊ + p₋ = 1` and `π₊ + π₋ = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03571

/-! ### Linear frequency fluctuations and outer equilibria -/

/-- Positive linear frequency fluctuation `π₊ p₊ - π₋ p₋`. -/
def freqFluctPlus (πPlus πMinus pPlus pMinus : ℝ) : ℝ :=
  πPlus * pPlus - πMinus * pMinus

/-- Definitional unfolding of `freqFluctPlus`. -/
theorem freqFluctPlus_def (πPlus πMinus pPlus pMinus : ℝ) :
    freqFluctPlus πPlus πMinus pPlus pMinus = πPlus * pPlus - πMinus * pMinus :=
  rfl

/-- Simplification rule for `freqFluctPlus`. -/
@[simp, grind =]
theorem freqFluctPlus_apply (πPlus πMinus pPlus pMinus : ℝ) :
    freqFluctPlus πPlus πMinus pPlus pMinus = πPlus * pPlus - πMinus * pMinus :=
  rfl

/-- Negative linear frequency fluctuation `π₋ p₊ - π₊ p₋`. -/
def freqFluctMinus (πPlus πMinus pPlus pMinus : ℝ) : ℝ :=
  πMinus * pPlus - πPlus * pMinus

/-- Definitional unfolding of `freqFluctMinus`. -/
theorem freqFluctMinus_def (πPlus πMinus pPlus pMinus : ℝ) :
    freqFluctMinus πPlus πMinus pPlus pMinus = πMinus * pPlus - πPlus * pMinus :=
  rfl

/-- Simplification rule for `freqFluctMinus`. -/
@[simp, grind =]
theorem freqFluctMinus_apply (πPlus πMinus pPlus pMinus : ℝ) :
    freqFluctMinus πPlus πMinus pPlus pMinus = πMinus * pPlus - πPlus * pMinus :=
  rfl

/-- Lower outer equilibrium `-π₋ / (π₊ - π₋)`. -/
noncomputable def outerEquilMinus (πPlus πMinus : ℝ) : ℝ :=
  -πMinus / (πPlus - πMinus)

/-- Definitional unfolding of `outerEquilMinus`. -/
theorem outerEquilMinus_def (πPlus πMinus : ℝ) :
    outerEquilMinus πPlus πMinus = -πMinus / (πPlus - πMinus) :=
  rfl

/-- Simplification rule for `outerEquilMinus`. -/
@[simp, grind =]
theorem outerEquilMinus_apply (πPlus πMinus : ℝ) :
    outerEquilMinus πPlus πMinus = -πMinus / (πPlus - πMinus) :=
  rfl

/-- Upper outer equilibrium `π₊ / (π₊ - π₋)`. -/
noncomputable def outerEquilPlus (πPlus πMinus : ℝ) : ℝ :=
  πPlus / (πPlus - πMinus)

/-- Definitional unfolding of `outerEquilPlus`. -/
theorem outerEquilPlus_def (πPlus πMinus : ℝ) :
    outerEquilPlus πPlus πMinus = πPlus / (πPlus - πMinus) :=
  rfl

/-- Simplification rule for `outerEquilPlus`. -/
@[simp, grind =]
theorem outerEquilPlus_apply (πPlus πMinus : ℝ) :
    outerEquilPlus πPlus πMinus = πPlus / (πPlus - πMinus) :=
  rfl

/-- Positive linear regression function of increments `π₊ p₊ + π₋ p₋`. -/
def linearRfiPlus (πPlus πMinus pPlus pMinus : ℝ) : ℝ :=
  πPlus * pPlus + πMinus * pMinus

/-- Definitional unfolding of `linearRfiPlus`. -/
theorem linearRfiPlus_def (πPlus πMinus pPlus pMinus : ℝ) :
    linearRfiPlus πPlus πMinus pPlus pMinus = πPlus * pPlus + πMinus * pMinus :=
  rfl

/-- Simplification rule for `linearRfiPlus`. -/
@[simp, grind =]
theorem linearRfiPlus_apply (πPlus πMinus pPlus pMinus : ℝ) :
    linearRfiPlus πPlus πMinus pPlus pMinus = πPlus * pPlus + πMinus * pMinus :=
  rfl

/-- Negative linear regression function of increments `π₋ p₊ + π₊ p₋`. -/
def linearRfiMinus (πPlus πMinus pPlus pMinus : ℝ) : ℝ :=
  πMinus * pPlus + πPlus * pMinus

/-- Definitional unfolding of `linearRfiMinus`. -/
theorem linearRfiMinus_def (πPlus πMinus pPlus pMinus : ℝ) :
    linearRfiMinus πPlus πMinus pPlus pMinus = πMinus * pPlus + πPlus * pMinus :=
  rfl

/-- Simplification rule for `linearRfiMinus`. -/
@[simp, grind =]
theorem linearRfiMinus_apply (πPlus πMinus pPlus pMinus : ℝ) :
    linearRfiMinus πPlus πMinus pPlus pMinus = πMinus * pPlus + πPlus * pMinus :=
  rfl

/-- Under balance conditions `π₊ + π₋ = 1` and `p₊ + p₋ = 1`, the positive frequency fluctuation
equals `p₊ - π₋`. -/
theorem freqFluctPlus_eq_sub {πPlus πMinus pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    freqFluctPlus πPlus πMinus pPlus pMinus = pPlus - πMinus := by
  simp only [freqFluctPlus_apply]
  have h1 : πPlus = 1 - πMinus := eq_sub_of_add_eq hπ
  have h2 : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [h1, h2]
  ring

/-- Under balance conditions `π₊ + π₋ = 1` and `p₊ + p₋ = 1`, the negative frequency fluctuation
equals `p₊ - π₊`. -/
theorem freqFluctMinus_eq_sub {πPlus πMinus pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    freqFluctMinus πPlus πMinus pPlus pMinus = pPlus - πPlus := by
  simp only [freqFluctMinus_apply]
  have h1 : πMinus = 1 - πPlus := eq_sub_of_add_eq' hπ
  have h2 : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [h1, h2]
  ring

/-- Symmetry of the product of the two frequency fluctuations under swapping `+` and `-` when
`π₊ + π₋ = 1` and `p₊ + p₋ = 1`. -/
theorem prod_freqFluct_symm {πPlus πMinus pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    (pPlus - πPlus) * (pPlus - πMinus) = (pMinus - πMinus) * (pMinus - πPlus) := by
  have h1 : πMinus = 1 - πPlus := eq_sub_of_add_eq' hπ
  have h2 : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [h1, h2]
  ring

/-- When `0 < π₋ < π₊`, the lower outer equilibrium `-π₋ / (π₊ - π₋)` is strictly negative. -/
theorem outerEquilMinus_lt_zero {πPlus πMinus : ℝ}
    (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus) :
    outerEquilMinus πPlus πMinus < 0 := by
  rw [outerEquilMinus_apply]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hπMinus) (sub_pos.mpr hπ)

/-- When `0 < π₋ < π₊`, the upper outer equilibrium `π₊ / (π₊ - π₋)` is strictly greater
than `1`. -/
theorem one_lt_outerEquilPlus {πPlus πMinus : ℝ}
    (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus) :
    1 < outerEquilPlus πPlus πMinus := by
  rw [outerEquilPlus_apply, one_lt_div (sub_pos.mpr hπ)]
  linarith

/-- Representation of the positive linear RFI in terms of the lower outer equilibrium when
`p₊ + p₋ = 1` and `π₊ ≠ π₋`. -/
theorem linearRfiPlus_eq {πPlus πMinus pPlus pMinus : ℝ}
    (hp : pPlus + pMinus = 1) (hπ : πPlus ≠ πMinus) :
    linearRfiPlus πPlus πMinus pPlus pMinus =
      (πPlus - πMinus) * (pPlus - outerEquilMinus πPlus πMinus) := by
  simp only [linearRfiPlus_apply, outerEquilMinus_apply]
  have hne : πPlus - πMinus ≠ 0 := sub_ne_zero.mpr hπ
  have hp' : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [hp']
  field_simp
  ring

/-- Representation of the negative linear RFI in terms of the upper outer equilibrium when
`p₊ + p₋ = 1` and `π₊ ≠ π₋`. -/
theorem linearRfiMinus_eq {πPlus πMinus pPlus pMinus : ℝ}
    (hp : pPlus + pMinus = 1) (hπ : πPlus ≠ πMinus) :
    linearRfiMinus πPlus πMinus pPlus pMinus =
      -(πPlus - πMinus) * (pPlus - outerEquilPlus πPlus πMinus) := by
  simp only [linearRfiMinus_apply, outerEquilPlus_apply]
  have hne : πPlus - πMinus ≠ 0 := sub_ne_zero.mpr hπ
  have hp' : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [hp']
  field_simp
  ring

/-! ### Nonlinear regression functions of increments and transition functions -/

/-- Nonlinear frequency drift `V⁺(p) = -V p (1 - p) (p - π₊) (p - π₋)` for positive
frequencies. -/
def freqDriftPlus (πPlus πMinus V p : ℝ) : ℝ :=
  -V * p * (1 - p) * (p - πPlus) * (p - πMinus)

/-- Definitional unfolding of `freqDriftPlus`. -/
theorem freqDriftPlus_def (πPlus πMinus V p : ℝ) :
    freqDriftPlus πPlus πMinus V p = -V * p * (1 - p) * (p - πPlus) * (p - πMinus) :=
  rfl

/-- Simplification rule for `freqDriftPlus`. -/
@[simp, grind =]
theorem freqDriftPlus_apply (πPlus πMinus V p : ℝ) :
    freqDriftPlus πPlus πMinus V p = -V * p * (1 - p) * (p - πPlus) * (p - πMinus) :=
  rfl

/-- Nonlinear frequency drift `V⁻(p) = V p (1 - p) (p - π₋) (p - π₊)` for negative
frequencies. -/
def freqDriftMinus (πPlus πMinus V p : ℝ) : ℝ :=
  V * p * (1 - p) * (p - πMinus) * (p - πPlus)

/-- Definitional unfolding of `freqDriftMinus`. -/
theorem freqDriftMinus_def (πPlus πMinus V p : ℝ) :
    freqDriftMinus πPlus πMinus V p = V * p * (1 - p) * (p - πMinus) * (p - πPlus) :=
  rfl

/-- Simplification rule for `freqDriftMinus`. -/
@[simp, grind =]
theorem freqDriftMinus_apply (πPlus πMinus V p : ℝ) :
    freqDriftMinus πPlus πMinus V p = V * p * (1 - p) * (p - πMinus) * (p - πPlus) :=
  rfl

/-- Binary drift `V₀(c) = -(V⁺((1 + c) / 2) - V⁻((1 - c) / 2))`. -/
noncomputable def binaryDrift (πPlus πMinus V c : ℝ) : ℝ :=
  -(freqDriftPlus πPlus πMinus V ((1 + c) / 2) - freqDriftMinus πPlus πMinus V ((1 - c) / 2))

/-- Definitional unfolding of `binaryDrift`. -/
theorem binaryDrift_def (πPlus πMinus V c : ℝ) :
    binaryDrift πPlus πMinus V c =
      -(freqDriftPlus πPlus πMinus V ((1 + c) / 2) -
        freqDriftMinus πPlus πMinus V ((1 - c) / 2)) :=
  rfl

/-- Simplification rule for `binaryDrift`. -/
@[simp, grind =]
theorem binaryDrift_apply (πPlus πMinus V c : ℝ) :
    binaryDrift πPlus πMinus V c =
      -(freqDriftPlus πPlus πMinus V ((1 + c) / 2) -
        freqDriftMinus πPlus πMinus V ((1 - c) / 2)) :=
  rfl

/-- Verbatim polynomial drift expression `-(V / 4) (1 - c^2) (c + π) (c - π)` for erratum
comparison against `binaryDrift`. -/
noncomputable def paperRawBinaryDrift (π V c : ℝ) : ℝ :=
  -(V / 4) * (1 - c ^ 2) * (c + π) * (c - π)

/-- Definitional unfolding of `paperRawBinaryDrift`. -/
theorem paperRawBinaryDrift_def (π V c : ℝ) :
    paperRawBinaryDrift π V c = -(V / 4) * (1 - c ^ 2) * (c + π) * (c - π) :=
  rfl

/-- Simplification rule for `paperRawBinaryDrift`. -/
@[simp, grind =]
theorem paperRawBinaryDrift_apply (π V c : ℝ) :
    paperRawBinaryDrift π V c = -(V / 4) * (1 - c ^ 2) * (c + π) * (c - π) :=
  rfl

/-- Conditional mean transition function `V₊(p) = p + V⁺(p)` for positive frequencies. -/
def freqCondMeanPlus (πPlus πMinus V p : ℝ) : ℝ :=
  p + freqDriftPlus πPlus πMinus V p

/-- Definitional unfolding of `freqCondMeanPlus`. -/
theorem freqCondMeanPlus_def (πPlus πMinus V p : ℝ) :
    freqCondMeanPlus πPlus πMinus V p = p + freqDriftPlus πPlus πMinus V p :=
  rfl

/-- Simplification rule for `freqCondMeanPlus`. -/
@[simp, grind =]
theorem freqCondMeanPlus_apply (πPlus πMinus V p : ℝ) :
    freqCondMeanPlus πPlus πMinus V p = p + freqDriftPlus πPlus πMinus V p :=
  rfl

/-- Conditional mean transition function `V₋(p) = p + V⁻(p)` for negative frequencies. -/
def freqCondMeanMinus (πPlus πMinus V p : ℝ) : ℝ :=
  p + freqDriftMinus πPlus πMinus V p

/-- Definitional unfolding of `freqCondMeanMinus`. -/
theorem freqCondMeanMinus_def (πPlus πMinus V p : ℝ) :
    freqCondMeanMinus πPlus πMinus V p = p + freqDriftMinus πPlus πMinus V p :=
  rfl

/-- Simplification rule for `freqCondMeanMinus`. -/
@[simp, grind =]
theorem freqCondMeanMinus_apply (πPlus πMinus V p : ℝ) :
    freqCondMeanMinus πPlus πMinus V p = p + freqDriftMinus πPlus πMinus V p :=
  rfl

/-- Binary conditional mean transition function `V(c) = c - V₀(c)`. -/
noncomputable def binaryCondMean (πPlus πMinus V c : ℝ) : ℝ :=
  c - binaryDrift πPlus πMinus V c

/-- Definitional unfolding of `binaryCondMean`. -/
theorem binaryCondMean_def (πPlus πMinus V c : ℝ) :
    binaryCondMean πPlus πMinus V c = c - binaryDrift πPlus πMinus V c :=
  rfl

/-- Simplification rule for `binaryCondMean`. -/
@[simp, grind =]
theorem binaryCondMean_apply (πPlus πMinus V c : ℝ) :
    binaryCondMean πPlus πMinus V c = c - binaryDrift πPlus πMinus V c :=
  rfl

/-- Squared binary diffusion coefficient `σ^2(c) = 1 - V(c)^2`. -/
noncomputable def binaryDiffCoeffSq (πPlus πMinus V c : ℝ) : ℝ :=
  1 - binaryCondMean πPlus πMinus V c ^ 2

/-- Definitional unfolding of `binaryDiffCoeffSq`. -/
theorem binaryDiffCoeffSq_def (πPlus πMinus V c : ℝ) :
    binaryDiffCoeffSq πPlus πMinus V c = 1 - binaryCondMean πPlus πMinus V c ^ 2 :=
  rfl

/-- Simplification rule for `binaryDiffCoeffSq`. -/
@[simp, grind =]
theorem binaryDiffCoeffSq_apply (πPlus πMinus V c : ℝ) :
    binaryDiffCoeffSq πPlus πMinus V c = 1 - binaryCondMean πPlus πMinus V c ^ 2 :=
  rfl

/-- Binary diffusion coefficient `σ(c) = √(1 - V(c)^2)`. -/
noncomputable def binaryDiffCoeff (πPlus πMinus V c : ℝ) : ℝ :=
  Real.sqrt (binaryDiffCoeffSq πPlus πMinus V c)

/-- Definitional unfolding of `binaryDiffCoeff`. -/
theorem binaryDiffCoeff_def (πPlus πMinus V c : ℝ) :
    binaryDiffCoeff πPlus πMinus V c = Real.sqrt (binaryDiffCoeffSq πPlus πMinus V c) :=
  rfl

/-- Simplification rule for `binaryDiffCoeff`. -/
@[simp, grind =]
theorem binaryDiffCoeff_apply (πPlus πMinus V c : ℝ) :
    binaryDiffCoeff πPlus πMinus V c = Real.sqrt (binaryDiffCoeffSq πPlus πMinus V c) :=
  rfl

/-- Squared frequency diffusion coefficient `V₊(p₊) V₋(p₋)`. -/
def freqDiffCoeffSq (πPlus πMinus V pPlus pMinus : ℝ) : ℝ :=
  freqCondMeanPlus πPlus πMinus V pPlus * freqCondMeanMinus πPlus πMinus V pMinus

/-- Definitional unfolding of `freqDiffCoeffSq`. -/
theorem freqDiffCoeffSq_def (πPlus πMinus V pPlus pMinus : ℝ) :
    freqDiffCoeffSq πPlus πMinus V pPlus pMinus =
      freqCondMeanPlus πPlus πMinus V pPlus * freqCondMeanMinus πPlus πMinus V pMinus :=
  rfl

/-- Simplification rule for `freqDiffCoeffSq`. -/
@[simp, grind =]
theorem freqDiffCoeffSq_apply (πPlus πMinus V pPlus pMinus : ℝ) :
    freqDiffCoeffSq πPlus πMinus V pPlus pMinus =
      freqCondMeanPlus πPlus πMinus V pPlus * freqCondMeanMinus πPlus πMinus V pMinus :=
  rfl

/-- Frequency diffusion coefficient `√(V₊(p₊) V₋(p₋))`. -/
noncomputable def freqDiffCoeff (πPlus πMinus V pPlus pMinus : ℝ) : ℝ :=
  Real.sqrt (freqDiffCoeffSq πPlus πMinus V pPlus pMinus)

/-- Definitional unfolding of `freqDiffCoeff`. -/
theorem freqDiffCoeff_def (πPlus πMinus V pPlus pMinus : ℝ) :
    freqDiffCoeff πPlus πMinus V pPlus pMinus =
      Real.sqrt (freqDiffCoeffSq πPlus πMinus V pPlus pMinus) :=
  rfl

/-- Simplification rule for `freqDiffCoeff`. -/
@[simp, grind =]
theorem freqDiffCoeff_apply (πPlus πMinus V pPlus pMinus : ℝ) :
    freqDiffCoeff πPlus πMinus V pPlus pMinus =
      Real.sqrt (freqDiffCoeffSq πPlus πMinus V pPlus pMinus) :=
  rfl

/-! ### Algebraic identities, balance relations, and equilibrium roots -/

/-- Reflection identity `V⁻(1 - p) = -V⁺(p)` when `π₊ + π₋ = 1`. -/
theorem freqDriftMinus_eq_neg_freqDriftPlus {πPlus πMinus V p : ℝ}
    (hπ : πPlus + πMinus = 1) :
    freqDriftMinus πPlus πMinus V (1 - p) = -freqDriftPlus πPlus πMinus V p := by
  simp only [freqDriftMinus_apply, freqDriftPlus_apply]
  have h1 : πMinus = 1 - πPlus := eq_sub_of_add_eq' hπ
  rw [h1]
  ring

/-- Balance condition `V⁺(p₊) + V⁻(p₋) = 0` when `π₊ + π₋ = 1` and `p₊ + p₋ = 1`. -/
theorem freqDriftPlus_add_freqDriftMinus {πPlus πMinus V pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    freqDriftPlus πPlus πMinus V pPlus + freqDriftMinus πPlus πMinus V pMinus = 0 := by
  have hp' : pMinus = 1 - pPlus := eq_sub_of_add_eq' hp
  rw [hp', freqDriftMinus_eq_neg_freqDriftPlus hπ, add_neg_cancel]

/-- Expanded polynomial formula for `binaryDrift` when `π₊ + π₋ = 1`. -/
theorem binaryDrift_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) :
    binaryDrift πPlus πMinus V c =
      (V / 8) * (1 - c ^ 2) * (c + (πPlus - πMinus)) * (c - (πPlus - πMinus)) := by
  simp only [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  have h1 : πMinus = 1 - πPlus := eq_sub_of_add_eq' hπ
  rw [h1]
  ring

/-- Comparison between `binaryDrift` and `paperRawBinaryDrift` when `π₊ + π₋ = 1`. -/
theorem binaryDrift_eq_neg_half_paperRawBinaryDrift {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) :
    binaryDrift πPlus πMinus V c =
      -(1 / 2) * paperRawBinaryDrift (πPlus - πMinus) V c := by
  rw [binaryDrift_eq hπ, paperRawBinaryDrift_apply]
  ring

/-- Relation between `freqDriftPlus` at `(1 + c) / 2` and `binaryDrift` when `π₊ + π₋ = 1`. -/
theorem freqDriftPlus_half_add_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) :
    freqDriftPlus πPlus πMinus V ((1 + c) / 2) =
      -(1 / 2) * binaryDrift πPlus πMinus V c := by
  rw [binaryDrift_eq hπ, freqDriftPlus_apply]
  have h1 : πMinus = 1 - πPlus := eq_sub_of_add_eq' hπ
  rw [h1]
  ring

/-- Balance condition `V₊(p₊) + V₋(p₋) = 1` when `π₊ + π₋ = 1` and `p₊ + p₋ = 1`. -/
theorem freqCondMeanPlus_add_freqCondMeanMinus {πPlus πMinus V pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    freqCondMeanPlus πPlus πMinus V pPlus + freqCondMeanMinus πPlus πMinus V pMinus = 1 := by
  simp only [freqCondMeanPlus_apply, freqCondMeanMinus_apply]
  have hdrift := freqDriftPlus_add_freqDriftMinus (V := V) hπ hp
  linarith

/-- Relation `V₊((1 + c) / 2) = (1 + V(c)) / 2` when `π₊ + π₋ = 1`. -/
theorem freqCondMeanPlus_half_add_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) :
    freqCondMeanPlus πPlus πMinus V ((1 + c) / 2) =
      (1 + binaryCondMean πPlus πMinus V c) / 2 := by
  rw [freqCondMeanPlus_apply, freqDriftPlus_half_add_eq hπ, binaryCondMean_apply]
  ring

/-- Relation `V₋((1 - c) / 2) = (1 - V(c)) / 2` when `π₊ + π₋ = 1`. -/
theorem freqCondMeanMinus_half_sub_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) :
    freqCondMeanMinus πPlus πMinus V ((1 - c) / 2) =
      (1 - binaryCondMean πPlus πMinus V c) / 2 := by
  have hhalf : (1 + c) / 2 + (1 - c) / 2 = 1 := by ring
  have hsum := freqCondMeanPlus_add_freqCondMeanMinus (V := V) hπ hhalf
  rw [freqCondMeanPlus_half_add_eq hπ] at hsum
  linarith

/-- Relation `4 * V₊((1 + c) / 2) * V₋((1 - c) / 2) = σ^2(c)` when `π₊ + π₋ = 1`. -/
theorem four_mul_freqDiffCoeffSq_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) :
    4 * freqDiffCoeffSq πPlus πMinus V ((1 + c) / 2) ((1 - c) / 2) =
      binaryDiffCoeffSq πPlus πMinus V c := by
  rw [freqDiffCoeffSq_apply, freqCondMeanPlus_half_add_eq hπ, freqCondMeanMinus_half_sub_eq hπ,
    binaryDiffCoeffSq_apply]
  ring

/-- Bernoulli variance identity `V₊(p₊) * (1 - V₊(p₊)) = V₊(p₊) * V₋(p₋)` when
`π₊ + π₋ = 1` and `p₊ + p₋ = 1`. -/
theorem freqCondMeanPlus_mul_one_sub_eq {πPlus πMinus V pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : pPlus + pMinus = 1) :
    freqCondMeanPlus πPlus πMinus V pPlus * (1 - freqCondMeanPlus πPlus πMinus V pPlus) =
      freqDiffCoeffSq πPlus πMinus V pPlus pMinus := by
  have hsum := freqCondMeanPlus_add_freqCondMeanMinus (V := V) hπ hp
  have hsub : 1 - freqCondMeanPlus πPlus πMinus V pPlus =
      freqCondMeanMinus πPlus πMinus V pMinus := by linarith
  rw [hsub, freqDiffCoeffSq_apply]

/-- Boundary root of `freqDriftPlus` at `0`. -/
theorem freqDriftPlus_zero (πPlus πMinus V : ℝ) :
    freqDriftPlus πPlus πMinus V 0 = 0 := by
  simp only [freqDriftPlus_apply, mul_zero, zero_mul]

/-- Boundary root of `freqDriftPlus` at `1`. -/
theorem freqDriftPlus_one (πPlus πMinus V : ℝ) :
    freqDriftPlus πPlus πMinus V 1 = 0 := by
  simp only [freqDriftPlus_apply, sub_self, mul_zero, zero_mul]

/-- Interior equilibrium root of `freqDriftPlus` at `π₊`. -/
theorem freqDriftPlus_piPlus (πPlus πMinus V : ℝ) :
    freqDriftPlus πPlus πMinus V πPlus = 0 := by
  simp only [freqDriftPlus_apply, sub_self, mul_zero, zero_mul]

/-- Interior equilibrium root of `freqDriftPlus` at `π₋`. -/
theorem freqDriftPlus_piMinus (πPlus πMinus V : ℝ) :
    freqDriftPlus πPlus πMinus V πMinus = 0 := by
  simp only [freqDriftPlus_apply, sub_self, mul_zero]

/-- Boundary root of `binaryDrift` at `-1`. -/
theorem binaryDrift_neg_one (πPlus πMinus V : ℝ) :
    binaryDrift πPlus πMinus V (-1) = 0 := by
  simp only [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  ring

/-- Boundary root of `binaryDrift` at `1`. -/
theorem binaryDrift_one (πPlus πMinus V : ℝ) :
    binaryDrift πPlus πMinus V 1 = 0 := by
  simp only [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  ring

/-- Interior equilibrium root of `binaryDrift` at `π₊ - π₋` when `π₊ + π₋ = 1`. -/
theorem binaryDrift_sub {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) :
    binaryDrift πPlus πMinus V (πPlus - πMinus) = 0 := by
  rw [binaryDrift_eq hπ, sub_self, mul_zero]

/-- Interior equilibrium root of `binaryDrift` at `-(π₊ - π₋)` when `π₊ + π₋ = 1`. -/
theorem binaryDrift_neg_sub {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) :
    binaryDrift πPlus πMinus V (-(πPlus - πMinus)) = 0 := by
  rw [binaryDrift_eq hπ, neg_add_cancel, mul_zero, zero_mul]

/-- Interior equilibrium root of `binaryDrift` at `π₋ - π₊` when `π₊ + π₋ = 1`. -/
theorem binaryDrift_piMinus_sub_piPlus {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) :
    binaryDrift πPlus πMinus V (πMinus - πPlus) = 0 := by
  simpa only [neg_sub] using binaryDrift_neg_sub (V := V) hπ

/-- Root characterization for `freqDriftPlus` when `V ≠ 0`. -/
theorem freqDriftPlus_eq_zero_iff {πPlus πMinus V p : ℝ} (hV : V ≠ 0) :
    freqDriftPlus πPlus πMinus V p = 0 ↔ p = 0 ∨ p = 1 ∨ p = πPlus ∨ p = πMinus := by
  rw [freqDriftPlus_apply]
  have hnegV : -V ≠ 0 := neg_ne_zero.mpr hV
  simp only [mul_eq_zero, hnegV, false_or, sub_eq_zero]
  constructor
  · rintro (((hp | hp) | hp) | hp)
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp.symm)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr hp))
  · rintro (hp | hp | hp | hp)
    · exact Or.inl (Or.inl (Or.inl hp))
    · exact Or.inl (Or.inl (Or.inr hp.symm))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp

/-- Root characterization for `binaryDrift` when `π₊ + π₋ = 1` and `V ≠ 0`. -/
theorem binaryDrift_eq_zero_iff {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV : V ≠ 0) :
    binaryDrift πPlus πMinus V c = 0 ↔
      c = -1 ∨ c = 1 ∨ c = -(πPlus - πMinus) ∨ c = πPlus - πMinus := by
  rw [binaryDrift_eq hπ]
  have hV8 : V / 8 ≠ 0 := div_ne_zero hV (by norm_num)
  have hsq : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  rw [hsq]
  simp only [mul_eq_zero, hV8, false_or, sub_eq_zero]
  constructor
  · rintro (((hc | hc) | hc) | hc)
    · exact Or.inr (Or.inl hc.symm)
    · exact Or.inl (eq_neg_of_add_eq_zero_right hc)
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hc)))
    · exact Or.inr (Or.inr (Or.inr hc))
  · rintro (hc | hc | hc | hc)
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inl (Or.inl (Or.inl hc.symm))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr hc

/-! ### Zone sign lemmas -/

/-- On the lower zone `0 < p < π₋`, `freqDriftPlus` is strictly negative. -/
theorem freqDriftPlus_neg_of_lt_piMinus {πPlus πMinus V p : ℝ}
    (hV : 0 < V) (hπ : πMinus < πPlus) (hπPlus : πPlus < 1) (hp0 : 0 < p) (hp : p < πMinus) :
    freqDriftPlus πPlus πMinus V p < 0 := by
  have hfac : freqDriftPlus πPlus πMinus V p =
      -(V * p * (1 - p) * (πPlus - p) * (πMinus - p)) := by
    rw [freqDriftPlus_apply]
    ring
  rw [hfac]
  have h1p : 0 < 1 - p := by linarith
  have hπp : 0 < πPlus - p := by linarith
  have hπm : 0 < πMinus - p := sub_pos.mpr hp
  exact neg_neg_of_pos (by positivity)

/-- On the middle zone `π₋ < p < π₊`, `freqDriftPlus` is strictly positive. -/
theorem freqDriftPlus_pos_of_mem_Ioo {πPlus πMinus V p : ℝ}
    (hV : 0 < V) (hπMinus : 0 < πMinus) (hπPlus : πPlus < 1) (hp : p ∈ Set.Ioo πMinus πPlus) :
    0 < freqDriftPlus πPlus πMinus V p := by
  have hfac : freqDriftPlus πPlus πMinus V p =
      V * p * (1 - p) * (πPlus - p) * (p - πMinus) := by
    rw [freqDriftPlus_apply]
    ring
  rw [hfac]
  have hp0 : 0 < p := lt_trans hπMinus hp.1
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hπp : 0 < πPlus - p := sub_pos.mpr hp.2
  have hπm : 0 < p - πMinus := sub_pos.mpr hp.1
  positivity

/-- On the upper zone `π₊ < p < 1`, `freqDriftPlus` is strictly negative. -/
theorem freqDriftPlus_neg_of_piPlus_lt {πPlus πMinus V p : ℝ}
    (hV : 0 < V) (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus) (hp : πPlus < p) (hp1 : p < 1) :
    freqDriftPlus πPlus πMinus V p < 0 := by
  have hfac : freqDriftPlus πPlus πMinus V p =
      -(V * p * (1 - p) * (p - πPlus) * (p - πMinus)) := by
    rw [freqDriftPlus_apply]
    ring
  rw [hfac]
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hπp : 0 < p - πPlus := sub_pos.mpr hp
  have hπm : 0 < p - πMinus := by linarith
  exact neg_neg_of_pos (by positivity)

private lemma one_sub_sq_pos_of_mem_Ioo {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    0 < 1 - x ^ 2 := by
  have h : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [h]
  exact mul_pos (sub_pos.mpr hx2) (by linarith)

private lemma one_sub_sq_mul_sub_sq_pos {c π : ℝ}
    (hπ : 0 < π) (hc1 : -1 < c) (hc2 : c < -π) :
    0 < (1 - c ^ 2) * ((c + π) * (c - π)) := by
  have hc_lt_one : c < 1 := by linarith
  have hsq : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_mem_Ioo hc1 hc_lt_one
  have hprod : 0 < (c + π) * (c - π) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_pos hsq hprod

/-- On the lower binary zone `-1 < c < -(π₊ - π₋)`, `binaryDrift` is strictly positive. -/
theorem binaryDrift_pos_of_lt_neg_pi {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV : 0 < V) (hπ_lt : πMinus < πPlus)
    (hc1 : -1 < c) (hc2 : c < -(πPlus - πMinus)) :
    0 < binaryDrift πPlus πMinus V c := by
  rw [binaryDrift_eq hπ]
  have hpos := one_sub_sq_mul_sub_sq_pos (sub_pos.mpr hπ_lt) hc1 hc2
  have hV8 : 0 < V / 8 := by linarith
  calc
    0 < (V / 8) * ((1 - c ^ 2) * ((c + (πPlus - πMinus)) * (c - (πPlus - πMinus)))) :=
      mul_pos hV8 hpos
    _ = (V / 8) * (1 - c ^ 2) * (c + (πPlus - πMinus)) * (c - (πPlus - πMinus)) := by ring

/-- On the middle binary zone `-(π₊ - π₋) < c < π₊ - π₋`, `binaryDrift` is strictly
negative. -/
theorem binaryDrift_neg_of_mem_Ioo {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV : 0 < V) (hπMinus : 0 < πMinus)
    (hc : c ∈ Set.Ioo (-(πPlus - πMinus)) (πPlus - πMinus)) :
    binaryDrift πPlus πMinus V c < 0 := by
  rw [binaryDrift_eq hπ]
  have hπ_lt_one : πPlus - πMinus < 1 := by linarith
  have hc1 : -1 < c := by linarith [hc.1]
  have hc2 : c < 1 := by linarith [hc.2]
  have hsq : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_mem_Ioo hc1 hc2
  have hadd : 0 < c + (πPlus - πMinus) := by linarith [hc.1]
  have hsub : c - (πPlus - πMinus) < 0 := sub_neg.mpr hc.2
  have hprod : (c + (πPlus - πMinus)) * (c - (πPlus - πMinus)) < 0 :=
    mul_neg_of_pos_of_neg hadd hsub
  have hV8 : 0 < V / 8 := by linarith
  have hleft : 0 < (V / 8) * (1 - c ^ 2) := mul_pos hV8 hsq
  calc
    (V / 8) * (1 - c ^ 2) * (c + (πPlus - πMinus)) * (c - (πPlus - πMinus))
      = (V / 8) * (1 - c ^ 2) * ((c + (πPlus - πMinus)) * (c - (πPlus - πMinus))) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hleft hprod

/-- On the upper binary zone `π₊ - π₋ < c < 1`, `binaryDrift` is strictly positive. -/
theorem binaryDrift_pos_of_pi_lt {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV : 0 < V) (hπ_lt : πMinus < πPlus)
    (hc1 : πPlus - πMinus < c) (hc2 : c < 1) :
    0 < binaryDrift πPlus πMinus V c := by
  rw [binaryDrift_eq hπ]
  have hneg_lt_c : -1 < c := by linarith
  have hsq : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_mem_Ioo hneg_lt_c hc2
  have hadd : 0 < c + (πPlus - πMinus) := by linarith
  have hsub : 0 < c - (πPlus - πMinus) := sub_pos.mpr hc1
  have hV8 : 0 < V / 8 := by linarith
  positivity

/-- On `-1 < c < -π` with `0 < V` and `0 < π`, the raw polynomial expression
`paperRawBinaryDrift` is strictly negative (in contrast to `binaryDrift`, which is positive on
`-1 < c < -(π₊ - π₋)`). -/
theorem paperRawBinaryDrift_neg_of_lt_neg_pi {π V c : ℝ}
    (hV : 0 < V) (hπ : 0 < π) (hc1 : -1 < c) (hc2 : c < -π) :
    paperRawBinaryDrift π V c < 0 := by
  rw [paperRawBinaryDrift_apply]
  have hpos := one_sub_sq_mul_sub_sq_pos hπ hc1 hc2
  have hV4 : 0 < V / 4 := by linarith
  calc
    -(V / 4) * (1 - c ^ 2) * (c + π) * (c - π)
      = -((V / 4) * ((1 - c ^ 2) * ((c + π) * (c - π)))) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos hV4 hpos)

/-! ### Step-size invariance bounds and variance bounds -/

private lemma four_mul_le_one_of_add_eq_one {a b : ℝ} (h : a + b = 1) : 4 * a * b ≤ 1 := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith

private lemma four_mul_self_one_sub_le_one (p : ℝ) : 4 * p * (1 - p) ≤ 1 :=
  four_mul_le_one_of_add_eq_one (add_sub_cancel p 1)

private lemma mul_one_sub_mul_sub_lt_one {V p πMinus : ℝ}
    (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hp0 : πMinus < p) (hp1 : p < 1) :
    V * p * (1 - p) * (p - πMinus) < 1 := by
  have hp_pos : 0 < p := lt_trans hπMinus hp0
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpπ_pos : 0 < p - πMinus := sub_pos.mpr hp0
  have hpπ_lt : p - πMinus < 1 := by linarith
  have h4p : 4 * (p * (1 - p)) ≤ 1 := by
    simpa [mul_assoc] using four_mul_self_one_sub_le_one p
  have h1 : V * (p * (1 - p)) * (p - πMinus) ≤ 4 * (p * (1 - p)) * (p - πMinus) := by
    gcongr
  have h2 : 4 * (p * (1 - p)) * (p - πMinus) < 4 * (p * (1 - p)) * 1 :=
    mul_lt_mul_of_pos_left hpπ_lt (by positivity)
  linarith

/-- Step-size invariance on the lower zone `0 < p < π₋`: for `0 < V ≤ 4` and `π₊ + π₋ = 1`,
`p + V⁺(p)` stays strictly inside `(0, p)`. -/
theorem freqCondMeanPlus_mem_Ioo_zero_piMinus {πPlus πMinus V p : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hp0 : 0 < p) (hp : p < πMinus) :
    0 < p + freqDriftPlus πPlus πMinus V p ∧ p + freqDriftPlus πPlus πMinus V p < p := by
  have hπPlus : πPlus < 1 := by linarith
  have hneg : freqDriftPlus πPlus πMinus V p < 0 :=
    freqDriftPlus_neg_of_lt_piMinus hV0 hπ_lt hπPlus hp0 hp
  refine ⟨?_, by linarith⟩
  have hfac : p + freqDriftPlus πPlus πMinus V p =
      p * (1 - V * ((1 - p) * (πPlus - p) * (πMinus - p))) := by
    rw [freqDriftPlus_apply]
    ring
  rw [hfac]
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have hπp_pos : 0 < πPlus - p := by linarith
  have hπp_lt : πPlus - p < πPlus := sub_lt_self πPlus hp0
  have hπm_pos : 0 < πMinus - p := sub_pos.mpr hp
  have hπm_lt : πMinus - p < πMinus := sub_lt_self πMinus hp0
  have hprod1 : (1 - p) * (πPlus - p) < 1 * πPlus :=
    mul_lt_mul h1p_lt hπp_lt.le hπp_pos zero_le_one
  have hprod2 : (1 - p) * (πPlus - p) * (πMinus - p) < πPlus * πMinus := by
    rw [one_mul] at hprod1
    exact mul_lt_mul hprod1 hπm_lt.le hπm_pos (by linarith)
  have h4 : 4 * (πPlus * πMinus) ≤ 1 := by
    simpa [mul_assoc] using four_mul_le_one_of_add_eq_one hπ
  have hVprod : V * ((1 - p) * (πPlus - p) * (πMinus - p)) < 1 := by
    have h1 : V * ((1 - p) * (πPlus - p) * (πMinus - p)) ≤
        4 * ((1 - p) * (πPlus - p) * (πMinus - p)) :=
      mul_le_mul_of_nonneg_right hV4 (by positivity)
    linarith
  exact mul_pos hp0 (sub_pos.mpr hVprod)

/-- Step-size invariance on the middle zone `π₋ < p < π₊`: for `0 < V ≤ 4`, `p + V⁺(p)` stays
strictly inside `(p, π₊)`. -/
theorem freqCondMeanPlus_mem_Ioo_piMinus_piPlus {πPlus πMinus V p : ℝ}
    (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hπPlus : πPlus < 1)
    (hp1 : πMinus < p) (hp2 : p < πPlus) :
    p < p + freqDriftPlus πPlus πMinus V p ∧ p + freqDriftPlus πPlus πMinus V p < πPlus := by
  have hpos : 0 < freqDriftPlus πPlus πMinus V p :=
    freqDriftPlus_pos_of_mem_Ioo hV0 hπMinus hπPlus ⟨hp1, hp2⟩
  refine ⟨by linarith, ?_⟩
  have hfac : πPlus - (p + freqDriftPlus πPlus πMinus V p) =
      (πPlus - p) * (1 - V * p * (1 - p) * (p - πMinus)) := by
    rw [freqDriftPlus_apply]
    ring
  have hlt := mul_one_sub_mul_sub_lt_one hV4 hπMinus hp1 (lt_trans hp2 hπPlus)
  have hsub_pos : 0 < πPlus - (p + freqDriftPlus πPlus πMinus V p) := by
    rw [hfac]
    exact mul_pos (sub_pos.mpr hp2) (sub_pos.mpr hlt)
  linarith

/-- Step-size invariance on the upper zone `π₊ < p < 1`: for `0 < V ≤ 4`, `p + V⁺(p)` stays
strictly inside `(π₊, p)`. -/
theorem freqCondMeanPlus_mem_Ioo_piPlus_one {πPlus πMinus V p : ℝ}
    (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus)
    (hp1 : πPlus < p) (hp2 : p < 1) :
    πPlus < p + freqDriftPlus πPlus πMinus V p ∧ p + freqDriftPlus πPlus πMinus V p < p := by
  have hneg : freqDriftPlus πPlus πMinus V p < 0 :=
    freqDriftPlus_neg_of_piPlus_lt hV0 hπMinus hπ hp1 hp2
  refine ⟨?_, by linarith⟩
  have hfac : (p + freqDriftPlus πPlus πMinus V p) - πPlus =
      (p - πPlus) * (1 - V * p * (1 - p) * (p - πMinus)) := by
    rw [freqDriftPlus_apply]
    ring
  have hlt := mul_one_sub_mul_sub_lt_one hV4 hπMinus (lt_trans hπ hp1) hp2
  have hsub_pos : 0 < (p + freqDriftPlus πPlus πMinus V p) - πPlus := by
    rw [hfac]
    exact mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hlt)
  linarith

/-- Step-size invariance on the open unit interval `(0, 1)` for `freqCondMeanPlus`. -/
theorem freqCondMeanPlus_mem_Ioo {πPlus πMinus V p : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hp : p ∈ Set.Ioo 0 1) :
    freqCondMeanPlus πPlus πMinus V p ∈ Set.Ioo 0 1 := by
  have hπPlus : πPlus < 1 := by linarith
  rcases lt_trichotomy p πMinus with hp_lt | rfl | hp_gt
  · have h := freqCondMeanPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt hp.1 hp_lt
    rw [freqCondMeanPlus_apply]
    exact ⟨h.1, lt_trans h.2 (lt_trans hp_lt (lt_trans hπ_lt hπPlus))⟩
  · simp only [freqCondMeanPlus_apply, freqDriftPlus_piMinus, add_zero]
    exact ⟨hπMinus, lt_trans hπ_lt hπPlus⟩
  · rcases lt_trichotomy p πPlus with hp_lt2 | rfl | hp_gt2
    · have h := freqCondMeanPlus_mem_Ioo_piMinus_piPlus hV0 hV4 hπMinus hπPlus hp_gt hp_lt2
      rw [freqCondMeanPlus_apply]
      exact ⟨lt_trans hπMinus (lt_trans hp_gt h.1), lt_trans h.2 hπPlus⟩
    · simp only [freqCondMeanPlus_apply, freqDriftPlus_piPlus, add_zero]
      exact ⟨lt_trans hπMinus hπ_lt, hπPlus⟩
    · have h := freqCondMeanPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ_lt hp_gt2 hp.2
      rw [freqCondMeanPlus_apply]
      exact ⟨lt_trans (lt_trans hπMinus hπ_lt) h.1, lt_trans h.2 hp.2⟩

/-- Step-size invariance on `[0, 1]` for `freqCondMeanPlus` when `0 < V ≤ 4`, `π₊ + π₋ = 1`,
and `0 < π₋ < π₊`. -/
theorem freqCondMeanPlus_mem_Icc {πPlus πMinus V p : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hp : p ∈ Set.Icc 0 1) :
    freqCondMeanPlus πPlus πMinus V p ∈ Set.Icc 0 1 := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp only [freqCondMeanPlus_apply, freqDriftPlus_zero, add_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · simp only [freqCondMeanPlus_apply, freqDriftPlus_one, add_zero]
      exact ⟨zero_le_one, le_rfl⟩
    · have h := freqCondMeanPlus_mem_Ioo hπ hV0 hV4 hπMinus hπ_lt ⟨hp0, hp1⟩
      exact ⟨h.1.le, h.2.le⟩

/-- Step-size invariance on `[0, 1]` for `freqCondMeanMinus` when `0 < V ≤ 4`, `π₊ + π₋ = 1`,
and `0 < π₋ < π₊`. -/
theorem freqCondMeanMinus_mem_Icc {πPlus πMinus V q : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hq : q ∈ Set.Icc 0 1) :
    freqCondMeanMinus πPlus πMinus V q ∈ Set.Icc 0 1 := by
  have h1q : 1 - q ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt h1q
  have hsum := freqCondMeanPlus_add_freqCondMeanMinus (V := V) hπ (sub_add_cancel 1 q)
  have heq : freqCondMeanMinus πPlus πMinus V q =
      1 - freqCondMeanPlus πPlus πMinus V (1 - q) := by linarith
  rw [heq]
  exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- Step-size invariance on `[-1, 1]` for `binaryCondMean` when `0 < V ≤ 4`, `π₊ + π₋ = 1`,
and `0 < π₋ < π₊`. -/
theorem binaryCondMean_mem_Icc {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1) :
    binaryCondMean πPlus πMinus V c ∈ Set.Icc (-1) 1 := by
  have hhalf : (1 + c) / 2 ∈ Set.Icc 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hhalf
  rw [freqCondMeanPlus_half_add_eq hπ] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Nonnegativity of `binaryDiffCoeffSq` on `[-1, 1]` when `0 < V ≤ 4`, `π₊ + π₋ = 1`, and
`0 < π₋ < π₊`. -/
theorem binaryDiffCoeffSq_nonneg {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1) :
    0 ≤ binaryDiffCoeffSq πPlus πMinus V c := by
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  rw [binaryDiffCoeffSq_apply]
  have hfac : 1 - binaryCondMean πPlus πMinus V c ^ 2 =
      (1 - binaryCondMean πPlus πMinus V c) * (1 + binaryCondMean πPlus πMinus V c) := by
    ring
  rw [hfac]
  exact mul_nonneg (sub_nonneg.mpr hmem.2) (by linarith [hmem.1])

/-- Strict positivity of `binaryDiffCoeffSq` on `(-1, 1)` when `0 < V ≤ 4`, `π₊ + π₋ = 1`, and
`0 < π₋ < π₊`. -/
theorem binaryDiffCoeffSq_pos {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Ioo (-1) 1) :
    0 < binaryDiffCoeffSq πPlus πMinus V c := by
  have hhalf : (1 + c) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hmem := freqCondMeanPlus_mem_Ioo hπ hV0 hV4 hπMinus hπ_lt hhalf
  rw [freqCondMeanPlus_half_add_eq hπ] at hmem
  have h1 : -1 < binaryCondMean πPlus πMinus V c := by linarith [hmem.1]
  have h2 : binaryCondMean πPlus πMinus V c < 1 := by linarith [hmem.2]
  rw [binaryDiffCoeffSq_apply]
  exact one_sub_sq_pos_of_mem_Ioo h1 h2

/-- Nonnegativity of `freqDiffCoeffSq` on `[0, 1] × [0, 1]` when `0 < V ≤ 4`, `π₊ + π₋ = 1`,
and `0 < π₋ < π₊`. -/
theorem freqDiffCoeffSq_nonneg {πPlus πMinus V pPlus pMinus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (hpPlus : pPlus ∈ Set.Icc 0 1) (hpMinus : pMinus ∈ Set.Icc 0 1) :
    0 ≤ freqDiffCoeffSq πPlus πMinus V pPlus pMinus := by
  have h1 := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  have h2 := freqCondMeanMinus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpMinus
  rw [freqDiffCoeffSq_apply]
  exact mul_nonneg h1.1 h2.1

/-! ### Continuity lemmas -/

/-- Continuity of `freqDriftPlus` in the frequency variable `p`. -/
@[fun_prop]
theorem continuous_freqDriftPlus {πPlus πMinus V : ℝ} :
    Continuous (freqDriftPlus πPlus πMinus V) := by
  change Continuous (fun p ↦ -V * p * (1 - p) * (p - πPlus) * (p - πMinus))
  fun_prop

/-- Continuity of `freqDriftMinus` in the frequency variable `p`. -/
@[fun_prop]
theorem continuous_freqDriftMinus {πPlus πMinus V : ℝ} :
    Continuous (freqDriftMinus πPlus πMinus V) := by
  change Continuous (fun p ↦ V * p * (1 - p) * (p - πMinus) * (p - πPlus))
  fun_prop

/-- Continuity of `binaryDrift` in the binary state variable `c`. -/
@[fun_prop]
theorem continuous_binaryDrift {πPlus πMinus V : ℝ} :
    Continuous (binaryDrift πPlus πMinus V) := by
  change Continuous (fun c ↦
    -(freqDriftPlus πPlus πMinus V ((1 + c) / 2) - freqDriftMinus πPlus πMinus V ((1 - c) / 2)))
  fun_prop

/-- Continuity of `binaryCondMean` in the binary state variable `c`. -/
@[fun_prop]
theorem continuous_binaryCondMean {πPlus πMinus V : ℝ} :
    Continuous (binaryCondMean πPlus πMinus V) := by
  change Continuous (fun c ↦ c - binaryDrift πPlus πMinus V c)
  fun_prop

/-- Continuity of `binaryDiffCoeffSq` in the binary state variable `c`. -/
@[fun_prop]
theorem continuous_binaryDiffCoeffSq {πPlus πMinus V : ℝ} :
    Continuous (binaryDiffCoeffSq πPlus πMinus V) := by
  change Continuous (fun c ↦ 1 - binaryCondMean πPlus πMinus V c ^ 2)
  fun_prop

/-- Continuity of `binaryDiffCoeff` in the binary state variable `c`. -/
@[fun_prop]
theorem continuous_binaryDiffCoeff {πPlus πMinus V : ℝ} :
    Continuous (binaryDiffCoeff πPlus πMinus V) := by
  change Continuous (fun c ↦ Real.sqrt (binaryDiffCoeffSq πPlus πMinus V c))
  fun_prop

end Papers.arxiv_2008_03571
