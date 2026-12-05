module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Jain, "Classical inequalities for
   pseudo-integral", arXiv:2006.06927v1, https://arxiv.org/abs/2006.06927. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Order.OrderClosedExtr

/-!
# Pseudo-Algebraic Setting, $g$-Calculus, and Elementary Pseudo-Functions

This module formalizes Section 2 ("The Pseudo Setting") of Pankaj Jain's preprint
"Classical inequalities for pseudo-integral" (`arXiv:2006.06927v1`):

1. **Pseudo-algebraic operations** (`gInv`, `gZero`, `gOne`, `gAdd`, `gSub`, `gNeg`, `gMul`,
   `gDiv`, `gSmul`, `gLe`, `gNonneg`) induced by a strictly monotone surjective generator
   `g : ℝ → ℝ` on the carrier `ℝ` (`ℝ_g`), together with their defining equations, algebraic
   identities, order equivalence `gLe_iff_le`, and continuity/measurability of `g` and `gInv g`.
2. **Pseudo-differentiation and pseudo-integration** (`gDerivOp`, `gDeriv`, `gIntegralOp`,
   `gIntegral`, `gWeightedIntegral`): the `⊕`- and `g`-derivatives and integrals, linearity and
   monotonicity properties of the `g`-integral (with the direction reversal for strictly
   decreasing generators), and the difference-quotient characterization of `gDeriv`.
3. **Pseudo-exponents, $g$-absolute value, $g$-exponential, and $g$-logarithm** (`gPowNat`,
   `gRpow`, `gAbs`, `gExp`, `gLog`): exponent laws `(i)–(v)`, the $g$-triangle inequality (and
   its reversal for decreasing `g`), Remark 2.3 (`gExp_lt_gZero_of_strictAnti`), and all six
   properties `(i)–(vi)` of `E^(x)` and `Ln x` in Proposition 2.4 (`gDeriv_gExp`, `gIntegral_gExp`,
   `gExp_gAdd`, `gExp_gLog`, `gLog_gExp`, `gLog_gMul`).
4. **Concrete non-degenerate generator instances**: the shifted affine generator `2 * x - 1`
   (with `0_g ≠ 0` and `1_g ≠ 1`), the nonlinear smooth increasing generator `x ^ 3 + x`, and the
   nonlinear smooth decreasing generator `-(x ^ 3 + x)`.

## Main declarations

* `Papers.arxiv_2006_06927.gInv`, `Papers.arxiv_2006_06927.gZero`,
  `Papers.arxiv_2006_06927.gOne`, `Papers.arxiv_2006_06927.gAdd`,
  `Papers.arxiv_2006_06927.gSub`, `Papers.arxiv_2006_06927.gNeg`,
  `Papers.arxiv_2006_06927.gMul`, `Papers.arxiv_2006_06927.gDiv`,
  `Papers.arxiv_2006_06927.gSmul`, `Papers.arxiv_2006_06927.gLe`,
  `Papers.arxiv_2006_06927.gNonneg`: pseudo-algebraic operations and order on `ℝ_g`.
* `Papers.arxiv_2006_06927.gDerivOp`, `Papers.arxiv_2006_06927.gDeriv`,
  `Papers.arxiv_2006_06927.gIntegralOp`, `Papers.arxiv_2006_06927.gIntegral`,
  `Papers.arxiv_2006_06927.gWeightedIntegral`: `g`-differentiation and `g`-integration.
* `Papers.arxiv_2006_06927.gPowNat`, `Papers.arxiv_2006_06927.gRpow`,
  `Papers.arxiv_2006_06927.gAbs`, `Papers.arxiv_2006_06927.gExp`,
  `Papers.arxiv_2006_06927.gLog`: pseudo-exponents, $g$-absolute value, `E^(x)`, and `Ln x`.
* `Papers.arxiv_2006_06927.gExp_lt_gZero_of_strictAnti`,
  `Papers.arxiv_2006_06927.gExp_gLe_gZero_of_strictAnti`: decreasing-generator negativity of
  `E^(x)` (`Remark 2.3`).
* `Papers.arxiv_2006_06927.gExp_gAdd`, `Papers.arxiv_2006_06927.gExp_gLog`,
  `Papers.arxiv_2006_06927.gLog_gExp`, `Papers.arxiv_2006_06927.gLog_gMul`,
  `Papers.arxiv_2006_06927.gDeriv_gExp`: Proposition 2.4.

## Source correspondence

* Section 2.1 (`main.tex` lines 144–175): `gInv` through `gLe_iff_le`.
* Section 2.2 (`main.tex` lines 177–215): `gDerivOp`, `gDeriv`, `gIntegralOp`, `gIntegral`,
  and integral properties `(a)–(d)`.
* Section 2.3 (`main.tex` lines 216–241): `gNonneg`, `gPowNat`, `gRpow`, and exponent laws
  `(i)–(v)`.
* Section 2.4 (`main.tex` lines 243–261): `gAbs` and the $g$-triangle inequality.
* Section 2.5 (`main.tex` lines 263–298, Remark 2.3, Proposition 2.4): `gExp`, `gLog`,
  `gExp_lt_gZero_of_strictAnti`, and Proposition 2.4.
* Section 5 (`main.tex` lines 835–845, Remark 5.1): `gWeightedIntegral`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2006_06927

/-! ### 1. Generator Inverse and Algebraic Operations on `ℝ_g` -/

section Operations

/-- Functional inverse `g⁻¹` of a generator `g : ℝ → ℝ`. -/
noncomputable def gInv (g : ℝ → ℝ) : ℝ → ℝ := Function.invFun g

/-- Definitional expansion of `gInv`. -/
theorem gInv_def (g : ℝ → ℝ) : gInv g = Function.invFun g := rfl

/-- Pseudo-zero element `0_g = g⁻¹(0)`. -/
noncomputable def gZero (g : ℝ → ℝ) : ℝ := gInv g 0

/-- Definitional expansion of `gZero`. -/
theorem gZero_def (g : ℝ → ℝ) : gZero g = gInv g 0 := rfl

/-- Pseudo-unit element `1_g = g⁻¹(1)`. -/
noncomputable def gOne (g : ℝ → ℝ) : ℝ := gInv g 1

/-- Definitional expansion of `gOne`. -/
theorem gOne_def (g : ℝ → ℝ) : gOne g = gInv g 1 := rfl

/-- Pseudo-addition `x ⊕ y = g⁻¹(g(x) + g(y))`. -/
noncomputable def gAdd (g : ℝ → ℝ) (x y : ℝ) : ℝ := gInv g (g x + g y)

/-- Definitional expansion of `gAdd`. -/
theorem gAdd_def (g : ℝ → ℝ) (x y : ℝ) : gAdd g x y = gInv g (g x + g y) := rfl

/-- Pseudo-subtraction `x ⊖ y = g⁻¹(g(x) - g(y))`. -/
noncomputable def gSub (g : ℝ → ℝ) (x y : ℝ) : ℝ := gInv g (g x - g y)

/-- Definitional expansion of `gSub`. -/
theorem gSub_def (g : ℝ → ℝ) (x y : ℝ) : gSub g x y = gInv g (g x - g y) := rfl

/-- Pseudo-negation `⊖ x = g⁻¹(-g(x))`. -/
noncomputable def gNeg (g : ℝ → ℝ) (x : ℝ) : ℝ := gInv g (-g x)

/-- Definitional expansion of `gNeg`. -/
theorem gNeg_def (g : ℝ → ℝ) (x : ℝ) : gNeg g x = gInv g (-g x) := rfl

/-- Pseudo-multiplication `x ⊗ y = g⁻¹(g(x) * g(y))`. -/
noncomputable def gMul (g : ℝ → ℝ) (x y : ℝ) : ℝ := gInv g (g x * g y)

/-- Definitional expansion of `gMul`. -/
theorem gMul_def (g : ℝ → ℝ) (x y : ℝ) : gMul g x y = gInv g (g x * g y) := rfl

/-- Pseudo-division `x ⊘ y = g⁻¹(g(x) / g(y))` (totalized via `Real.div` at `g(y) = 0`). -/
noncomputable def gDiv (g : ℝ → ℝ) (x y : ℝ) : ℝ := gInv g (g x / g y)

/-- Definitional expansion of `gDiv`. -/
theorem gDiv_def (g : ℝ → ℝ) (x y : ℝ) : gDiv g x y = gInv g (g x / g y) := rfl

/-- Pseudo-scalar product `n ⊙ x = g⁻¹(n * g(x))` for `n : ℝ` and `x ∈ ℝ_g`. -/
noncomputable def gSmul (g : ℝ → ℝ) (n x : ℝ) : ℝ := gInv g (n * g x)

/-- Definitional expansion of `gSmul`. -/
theorem gSmul_def (g : ℝ → ℝ) (n x : ℝ) : gSmul g n x = gInv g (n * g x) := rfl

/-- Pseudo-order relation `x ≤_g y` defined by `x ⊖ y ≤ 0_g`. -/
def gLe (g : ℝ → ℝ) (x y : ℝ) : Prop := gSub g x y ≤ gZero g

/-- Definitional expansion of `gLe`. -/
theorem gLe_def (g : ℝ → ℝ) (x y : ℝ) : gLe g x y ↔ gSub g x y ≤ gZero g := Iff.rfl

/-- Nonnegative cone `ℝ_g⁺ = {x ∈ ℝ_g : 0_g ≤_g x}`. -/
def gNonneg (g : ℝ → ℝ) : Set ℝ := {x : ℝ | gLe g (gZero g) x}

/-- Definitional expansion of `gNonneg`. -/
theorem gNonneg_def (g : ℝ → ℝ) (x : ℝ) : x ∈ gNonneg g ↔ gLe g (gZero g) x := Iff.rfl

end Operations

/-! ### 2. Inverse, Monotonicity, and Algebraic Identity API -/

section GeneratorProps

variable {g : ℝ → ℝ}

/-- Right inverse property `g (gInv g y) = y` for surjective `g`. -/
theorem g_gInv (hsurj : Function.Surjective g) (y : ℝ) : g (gInv g y) = y :=
  Function.invFun_eq (hsurj y)

/-- Left inverse property `gInv g (g x) = x` for injective `g`. -/
theorem gInv_g (hinj : Function.Injective g) (x : ℝ) : gInv g (g x) = x :=
  Function.leftInverse_invFun hinj x

/-- Evaluation `g (0_g) = 0` for surjective `g`. -/
theorem g_gZero (hsurj : Function.Surjective g) : g (gZero g) = 0 :=
  g_gInv hsurj 0

/-- Evaluation `g (1_g) = 1` for surjective `g`. -/
theorem g_gOne (hsurj : Function.Surjective g) : g (gOne g) = 1 :=
  g_gInv hsurj 1

/-- Evaluation `g (x ⊕ y) = g x + g y` for surjective `g`. -/
theorem g_gAdd (hsurj : Function.Surjective g) (x y : ℝ) :
    g (gAdd g x y) = g x + g y :=
  g_gInv hsurj (g x + g y)

/-- Evaluation `g (x ⊖ y) = g x - g y` for surjective `g`. -/
theorem g_gSub (hsurj : Function.Surjective g) (x y : ℝ) :
    g (gSub g x y) = g x - g y :=
  g_gInv hsurj (g x - g y)

/-- Evaluation `g (⊖ x) = -g x` for surjective `g`. -/
theorem g_gNeg (hsurj : Function.Surjective g) (x : ℝ) :
    g (gNeg g x) = -g x :=
  g_gInv hsurj (-g x)

/-- Evaluation `g (x ⊗ y) = g x * g y` for surjective `g`. -/
theorem g_gMul (hsurj : Function.Surjective g) (x y : ℝ) :
    g (gMul g x y) = g x * g y :=
  g_gInv hsurj (g x * g y)

/-- Evaluation `g (x ⊘ y) = g x / g y` for surjective `g`. -/
theorem g_gDiv (hsurj : Function.Surjective g) (x y : ℝ) :
    g (gDiv g x y) = g x / g y :=
  g_gInv hsurj (g x / g y)

/-- Evaluation `g (n ⊙ x) = n * g x` for surjective `g`. -/
theorem g_gSmul (hsurj : Function.Surjective g) (n x : ℝ) :
    g (gSmul g n x) = n * g x :=
  g_gInv hsurj (n * g x)

/-- Strictly increasing surjective `g` gives a strictly increasing inverse `gInv g`. -/
theorem gInv_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g) :
    StrictMono (gInv g) := by
  intro a b hab
  rw [← hg.lt_iff_lt, g_gInv hsurj, g_gInv hsurj]
  exact hab

/-- Order equivalence `gInv g a ≤ gInv g b ↔ a ≤ b` for strictly increasing surjective `g`. -/
theorem gInv_le_gInv_iff (hg : StrictMono g) (hsurj : Function.Surjective g) (a b : ℝ) :
    gInv g a ≤ gInv g b ↔ a ≤ b :=
  (gInv_strictMono hg hsurj).le_iff_le

/-- Strict order equivalence `gInv g a < gInv g b ↔ a < b` for strictly increasing surjective
`g`. -/
theorem gInv_lt_gInv_iff (hg : StrictMono g) (hsurj : Function.Surjective g) (a b : ℝ) :
    gInv g a < gInv g b ↔ a < b :=
  (gInv_strictMono hg hsurj).lt_iff_lt

/-- Strictly decreasing surjective `g` gives a strictly decreasing inverse `gInv g`. -/
theorem gInv_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g) :
    StrictAnti (gInv g) := by
  intro a b hab
  rw [← hg.lt_iff_gt, g_gInv hsurj, g_gInv hsurj]
  exact hab

/-- Order reversal `gInv g a ≤ gInv g b ↔ b ≤ a` for strictly decreasing surjective `g`. -/
theorem gInv_le_gInv_iff_anti (hg : StrictAnti g) (hsurj : Function.Surjective g) (a b : ℝ) :
    gInv g a ≤ gInv g b ↔ b ≤ a :=
  (gInv_strictAnti hg hsurj).le_iff_ge

/-- Strict order reversal `gInv g a < gInv g b ↔ b < a` for strictly decreasing surjective `g`. -/
theorem gInv_lt_gInv_iff_anti (hg : StrictAnti g) (hsurj : Function.Surjective g) (a b : ℝ) :
    gInv g a < gInv g b ↔ b < a :=
  (gInv_strictAnti hg hsurj).lt_iff_gt

/-- For any strictly monotone (increasing or decreasing) surjective generator `g`, the pseudo-order
`x ≤_g y` defined by `x ⊖ y ≤ 0_g` coincides with the standard order `x ≤ y` on `ℝ`. -/
theorem gLe_iff_le (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) (x y : ℝ) : gLe g x y ↔ x ≤ y := by
  rw [gLe_def, gSub_def, gZero_def]
  rcases hg with hmono | hanti
  · rw [gInv_le_gInv_iff hmono hsurj, sub_nonpos, hmono.le_iff_le]
  · rw [gInv_le_gInv_iff_anti hanti hsurj, sub_nonneg, hanti.le_iff_ge]

/-- Membership in `ℝ_g⁺` coincides with `0_g ≤ x`. -/
theorem mem_gNonneg_iff (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) (x : ℝ) : x ∈ gNonneg g ↔ gZero g ≤ x := by
  rw [gNonneg_def, gLe_iff_le hg hsurj]

/-- For strictly increasing surjective `g`, `0_g ≤ x ↔ 0 ≤ g x`. -/
theorem gZero_le_iff_nonneg (hg : StrictMono g) (hsurj : Function.Surjective g) (x : ℝ) :
    gZero g ≤ x ↔ 0 ≤ g x := by
  rw [← hg.le_iff_le, g_gZero hsurj]

/-- For strictly increasing surjective `g`, `0_g < x ↔ 0 < g x`. -/
theorem gZero_lt_iff_pos (hg : StrictMono g) (hsurj : Function.Surjective g) (x : ℝ) :
    gZero g < x ↔ 0 < g x := by
  rw [← hg.lt_iff_lt, g_gZero hsurj]

/-- For strictly decreasing surjective `g`, `0_g ≤ x ↔ g x ≤ 0`. -/
theorem gZero_le_iff_nonpos_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    (x : ℝ) : gZero g ≤ x ↔ g x ≤ 0 := by
  rw [← hg.le_iff_ge, g_gZero hsurj]

/-- Continuity of strictly increasing surjective `g` and its inverse `gInv g`. -/
theorem continuous_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g) :
    Continuous g ∧ Continuous (gInv g) := by
  let e : ℝ ≃o ℝ := hg.orderIsoOfSurjective g hsurj
  have he : (e : ℝ → ℝ) = g := rfl
  have he_symm : (e.symm : ℝ → ℝ) = gInv g := by
    ext y
    apply hg.injective
    have h1 : g (e.symm y) = y := e.apply_symm_apply y
    rw [h1, g_gInv hsurj y]
  exact ⟨he ▸ e.continuous, he_symm ▸ e.symm.continuous⟩

/-- Continuity of strictly decreasing surjective `g` and its inverse `gInv g`. -/
theorem continuous_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g) :
    Continuous g ∧ Continuous (gInv g) := by
  let ng : ℝ → ℝ := fun x ↦ -g x
  have hng_mono : StrictMono ng := hg.neg
  have hng_surj : Function.Surjective ng := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (-y)
    exact ⟨x, by simp [ng, hx]⟩
  obtain ⟨hc1, hc2⟩ := continuous_of_strictMono hng_mono hng_surj
  have hg_eq : g = fun x ↦ -ng x := by ext x; simp [ng]
  have hinv_eq : gInv g = fun y ↦ gInv ng (-y) := by
    ext y
    apply hg.injective
    have hy := g_gInv hng_surj (-y)
    simp only [ng] at hy
    rw [g_gInv hsurj]
    linarith
  exact ⟨hg_eq ▸ hc1.neg, hinv_eq ▸ hc2.comp continuous_neg⟩

/-- Continuity of `g` and `gInv g` for any strictly monotone or antitone surjective `g`. -/
theorem continuous_and_continuous_gInv (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) : Continuous g ∧ Continuous (gInv g) := by
  rcases hg with hmono | hanti
  · exact continuous_of_strictMono hmono hsurj
  · exact continuous_of_strictAnti hanti hsurj

/-- Commutativity of pseudo-addition `x ⊕ y = y ⊕ x`. -/
theorem gAdd_comm (g : ℝ → ℝ) (x y : ℝ) : gAdd g x y = gAdd g y x := by
  simp only [gAdd_def, add_comm]

/-- Associativity of pseudo-addition `(x ⊕ y) ⊕ z = x ⊕ (y ⊕ z)`. -/
theorem gAdd_assoc (hsurj : Function.Surjective g) (x y z : ℝ) :
    gAdd g (gAdd g x y) z = gAdd g x (gAdd g y z) := by
  simp only [gAdd_def, g_gInv hsurj, add_assoc]

/-- Left identity `0_g ⊕ x = x` for injective surjective `g`. -/
theorem gZero_gAdd (hinj : Function.Injective g)
    (hsurj : Function.Surjective g) (x : ℝ) : gAdd g (gZero g) x = x := by
  simp [gAdd_def, g_gZero hsurj, gInv_g hinj]

/-- Right identity `x ⊕ 0_g = x` for injective surjective `g`. -/
theorem gAdd_gZero (hinj : Function.Injective g)
    (hsurj : Function.Surjective g) (x : ℝ) : gAdd g x (gZero g) = x := by
  rw [gAdd_comm, gZero_gAdd hinj hsurj]

/-- Commutativity of pseudo-multiplication `x ⊗ y = y ⊗ x`. -/
theorem gMul_comm (g : ℝ → ℝ) (x y : ℝ) : gMul g x y = gMul g y x := by
  simp only [gMul_def, mul_comm]

/-- Associativity of pseudo-multiplication `(x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)`. -/
theorem gMul_assoc (hsurj : Function.Surjective g) (x y z : ℝ) :
    gMul g (gMul g x y) z = gMul g x (gMul g y z) := by
  simp only [gMul_def, g_gInv hsurj, mul_assoc]

/-- Left unit `1_g ⊗ x = x` for injective surjective `g`. -/
theorem gOne_gMul (hinj : Function.Injective g)
    (hsurj : Function.Surjective g) (x : ℝ) : gMul g (gOne g) x = x := by
  simp [gMul_def, g_gOne hsurj, gInv_g hinj]

/-- Right unit `x ⊗ 1_g = x` for injective surjective `g`. -/
theorem gMul_gOne (hinj : Function.Injective g)
    (hsurj : Function.Surjective g) (x : ℝ) : gMul g x (gOne g) = x := by
  rw [gMul_comm, gOne_gMul hinj hsurj]

/-- Distributivity `x ⊗ (y ⊕ z) = (x ⊗ y) ⊕ (x ⊗ z)`. -/
theorem gMul_gAdd (hsurj : Function.Surjective g) (x y z : ℝ) :
    gMul g x (gAdd g y z) = gAdd g (gMul g x y) (gMul g x z) := by
  simp only [gMul_def, gAdd_def, g_gInv hsurj, mul_add]

/-- Scalar multiplication identity `1 ⊙ x = x` for injective `g`. -/
theorem one_gSmul (hinj : Function.Injective g) (x : ℝ) :
    gSmul g 1 x = x := by
  simp [gSmul_def, gInv_g hinj]

/-- Scalar multiplication associativity `a ⊙ (b ⊙ x) = (a * b) ⊙ x`. -/
theorem gSmul_gSmul (hsurj : Function.Surjective g) (a b x : ℝ) :
    gSmul g a (gSmul g b x) = gSmul g (a * b) x := by
  simp [gSmul_def, g_gInv hsurj, mul_assoc]

/-- Scalar distributivity over `⊕`: `a ⊙ (x ⊕ y) = (a ⊙ x) ⊕ (a ⊙ y)`. -/
theorem gSmul_gAdd (hsurj : Function.Surjective g) (a x y : ℝ) :
    gSmul g a (gAdd g x y) = gAdd g (gSmul g a x) (gSmul g a y) := by
  simp [gSmul_def, gAdd_def, g_gInv hsurj, mul_add]

/-- Scalar additivity `(a + b) ⊙ x = (a ⊙ x) ⊕ (b ⊙ x)`. -/
theorem add_gSmul (hsurj : Function.Surjective g) (a b x : ℝ) :
    gSmul g (a + b) x = gAdd g (gSmul g a x) (gSmul g b x) := by
  simp [gSmul_def, gAdd_def, g_gInv hsurj, add_mul]

/-- Cancellation `(x ⊘ y) ⊗ y = x` when `y ≠ 0_g`. -/
theorem gDiv_gMul_cancel (hinj : Function.Injective g) (hsurj : Function.Surjective g)
    {x y : ℝ} (hy : y ≠ gZero g) : gMul g (gDiv g x y) y = x := by
  have hgy : g y ≠ 0 := by
    intro h
    apply hy
    rw [← gInv_g hinj y, h, gZero_def]
  simp [gMul_def, gDiv_def, g_gInv hsurj, div_mul_cancel₀ _ hgy, gInv_g hinj]

/-- Monotonicity of `gAdd` in both arguments for any strictly monotone/antitone surjective `g`. -/
theorem gAdd_le_gAdd (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    gAdd g x₁ y₁ ≤ gAdd g x₂ y₂ := by
  rcases hg with hmono | hanti
  · rw [gAdd_def, gAdd_def, gInv_le_gInv_iff hmono hsurj]
    exact add_le_add (hmono.monotone hx) (hmono.monotone hy)
  · rw [gAdd_def, gAdd_def, gInv_le_gInv_iff_anti hanti hsurj]
    exact add_le_add (hanti.antitone hx) (hanti.antitone hy)

/-- Monotonicity of `gSmul` for `n ≥ 0` and any strictly monotone/antitone surjective `g`. -/
theorem gSmul_le_gSmul (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {n : ℝ} (hn : 0 ≤ n) {x y : ℝ} (hxy : x ≤ y) :
    gSmul g n x ≤ gSmul g n y := by
  rcases hg with hmono | hanti
  · rw [gSmul_def, gSmul_def, gInv_le_gInv_iff hmono hsurj]
    exact mul_le_mul_of_nonneg_left (hmono.monotone hxy) hn
  · rw [gSmul_def, gSmul_def, gInv_le_gInv_iff_anti hanti hsurj]
    exact mul_le_mul_of_nonneg_left (hanti.antitone hxy) hn

end GeneratorProps

/-! ### 3. Pseudo-Derivatives and Pseudo-Integrals -/

section Calculus

/-- The `⊕`-derivative `D^⊕ f(x) = g⁻¹((g ∘ f)'(x))`. -/
noncomputable def gDerivOp (g f : ℝ → ℝ) (x : ℝ) : ℝ := gInv g (deriv (g ∘ f) x)

/-- Definitional expansion of `gDerivOp`. -/
theorem gDerivOp_def (g f : ℝ → ℝ) (x : ℝ) : gDerivOp g f x = gInv g (deriv (g ∘ f) x) := rfl

/-- The `g`-derivative `D_g f(x) = g⁻¹((g ∘ f)'(x) / g'(x))`. -/
noncomputable def gDeriv (g f : ℝ → ℝ) (x : ℝ) : ℝ := gInv g (deriv (g ∘ f) x / deriv g x)

/-- Definitional expansion of `gDeriv`. -/
theorem gDeriv_def (g f : ℝ → ℝ) (x : ℝ) :
    gDeriv g f x = gInv g (deriv (g ∘ f) x / deriv g x) := rfl

/-- The `⊕`-integral `∫^⊕_{[a,b]} f(t) ⊗ dt = g⁻¹(∫_a^b g(f(x)) dx)`. -/
noncomputable def gIntegralOp (g f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  gInv g (∫ x in a..b, g (f x))

/-- Definitional expansion of `gIntegralOp`. -/
theorem gIntegralOp_def (g f : ℝ → ℝ) (a b : ℝ) :
    gIntegralOp g f a b = gInv g (∫ x in a..b, g (f x)) := rfl

/-- The `g`-integral `∫^g_{[a,b]} f(t) ⊗ dt = g⁻¹(∫_a^b g(f(x)) g'(x) dx)`. -/
noncomputable def gIntegral (g f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  gInv g (∫ x in a..b, g (f x) * deriv g x)

/-- Definitional expansion of `gIntegral`. -/
theorem gIntegral_def (g f : ℝ → ℝ) (a b : ℝ) :
    gIntegral g f a b = gInv g (∫ x in a..b, g (f x) * deriv g x) := rfl

/-- Generalized `(g, h)`-integral `∫^{g,h}_{[a,b]} f(x) ⊗ dx = g⁻¹(∫_a^b g(f(x)) h(x) dx)`. -/
noncomputable def gWeightedIntegral (g h f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  gInv g (∫ x in a..b, g (f x) * h x)

/-- Definitional expansion of `gWeightedIntegral`. -/
theorem gWeightedIntegral_def (g h f : ℝ → ℝ) (a b : ℝ) :
    gWeightedIntegral g h f a b = gInv g (∫ x in a..b, g (f x) * h x) := rfl

section CalculusLemmas

variable {g : ℝ → ℝ}

/-- Derivative of `gInv g` at `y` when `g` is continuous-inverse differentiable with nonzero
derivative. -/
theorem hasDerivAt_gInv (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    (hdiff : Differentiable ℝ g) (hderiv : ∀ x, deriv g x ≠ 0) (y : ℝ) :
    HasDerivAt (gInv g) (deriv g (gInv g y))⁻¹ y := by
  have hcont : ContinuousAt (gInv g) y :=
    (continuous_and_continuous_gInv hg hsurj).2.continuousAt
  have hfg : ∀ᶠ z in 𝓝 y, g (gInv g z) = z := Eventually.of_forall (g_gInv hsurj)
  exact (hdiff (gInv g y)).hasDerivAt.of_local_left_inverse hcont (hderiv (gInv g y)) hfg

/-- Difference-quotient characterization of `D_g f(x)`:
`(f(x ⊕ h) ⊖ f(x)) ⊘ h → D_g f(x)` as `h → 0_g` (`h ≠ 0_g`). -/
theorem tendsto_gDeriv_quotient (hg : StrictMono g ∨ StrictAnti g)
    (hsurj : Function.Surjective g) (hdiff_g : Differentiable ℝ g)
    (hderiv_g : ∀ x, deriv g x ≠ 0) {f : ℝ → ℝ} {x : ℝ}
    (hf_diff : DifferentiableAt ℝ f x) :
    Tendsto (fun h ↦ gDiv g (gSub g (f (gAdd g x h)) (f x)) h)
      (𝓝[≠] (gZero g)) (𝓝 (gDeriv g f x)) := by
  have hcont_g : Continuous g := (continuous_and_continuous_gInv hg hsurj).1
  have hcont_inv : Continuous (gInv g) := (continuous_and_continuous_gInv hg hsurj).2
  have hinj_g : Function.Injective g := by
    rcases hg with h1 | h2
    · exact h1.injective
    · exact h2.injective
  have hlim_k : Tendsto g (𝓝[≠] (gZero g)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : g (gZero g) = 0 := g_gZero hsurj
      rw [← h0]
      exact hcont_g.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      intro h0
      apply hh
      simp only [Set.mem_singleton_iff] at h0
      rw [← gInv_g hinj_g h, h0, gZero_def]
      rfl
  have hcomp_deriv : HasDerivAt (g ∘ f) (deriv (g ∘ f) x) x :=
    ((hdiff_g (f x)).comp x hf_diff).hasDerivAt
  have hinv_gx : HasDerivAt (gInv g) (deriv g x)⁻¹ (g x) := by
    simpa [gInv_g hinj_g x] using hasDerivAt_gInv hg hsurj hdiff_g hderiv_g (g x)
  have hparam : HasDerivAt (fun u ↦ (g ∘ f) (gInv g (g x + u)))
      (deriv (g ∘ f) x / deriv g x) 0 := by
    have hid : HasDerivAt (fun u : ℝ ↦ g x + u) 1 0 :=
      (hasDerivAt_id 0).const_add (g x)
    have hinner : HasDerivAt (fun u ↦ gInv g (g x + u)) (deriv g x)⁻¹ 0 := by
      have hcomp0 := HasDerivAt.comp (0 : ℝ) (by simpa [add_zero] using hinv_gx) hid
      simpa [Function.comp_def] using hcomp0
    have hinv0 : gInv g (g x + 0) = x := by rw [add_zero, gInv_g hinj_g x]
    have hcomp_at : HasDerivAt (g ∘ f) (deriv (g ∘ f) x) (gInv g (g x + 0)) := by
      rw [hinv0]; exact hcomp_deriv
    have hcomp1 := hcomp_at.comp (0 : ℝ) hinner
    simpa [Function.comp_def, div_eq_mul_inv] using hcomp1
  have hslope : Tendsto (fun k ↦ (g (f (gInv g (g x + k))) - g (f x)) / k)
      (𝓝[≠] 0) (𝓝 (deriv (g ∘ f) x / deriv g x)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hparam
    have hfn : (fun k ↦ (g (f (gInv g (g x + k))) - g (f x)) / k) =
        slope (fun u ↦ (g ∘ f) (gInv g (g x + u))) 0 := by
      ext k
      simp [slope_def_field, gInv_g hinj_g x]
    rwa [hfn]
  have hquot : Tendsto (fun h ↦ (g (f (gAdd g x h)) - g (f x)) / g h)
      (𝓝[≠] (gZero g)) (𝓝 (deriv (g ∘ f) x / deriv g x)) :=
    hslope.comp hlim_k
  have hfin : Tendsto (fun h ↦ gInv g ((g (f (gAdd g x h)) - g (f x)) / g h))
      (𝓝[≠] (gZero g)) (𝓝 (gInv g (deriv (g ∘ f) x / deriv g x))) :=
    hcont_inv.continuousAt.tendsto.comp hquot
  simpa [gDiv_def, gSub_def, g_gInv hsurj, gDeriv_def] using hfin

/-- Additivity of `gIntegral`: `∫^g (f ⊕ h) = ∫^g f ⊕ ∫^g h`. -/
theorem gIntegral_gAdd (hsurj : Function.Surjective g) {f h : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x ↦ g (f x) * deriv g x) volume a b)
    (hh : IntervalIntegrable (fun x ↦ g (h x) * deriv g x) volume a b) :
    gIntegral g (fun x ↦ gAdd g (f x) (h x)) a b =
      gAdd g (gIntegral g f a b) (gIntegral g h a b) := by
  simp only [gIntegral_def, gAdd_def, g_gInv hsurj, add_mul]
  rw [intervalIntegral.integral_add hf hh]

/-- Pseudo-multiplication homogeneity of `gIntegral`: `∫^g (lam ⊗ f) = lam ⊗ ∫^g f`. -/
theorem gIntegral_gMul_const (hsurj : Function.Surjective g) (lam : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    gIntegral g (fun x ↦ gMul g lam (f x)) a b = gMul g lam (gIntegral g f a b) := by
  simp only [gIntegral_def, gMul_def, g_gInv hsurj, mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- Scalar homogeneity of `gIntegral`: `∫^g (lam ⊙ f) = lam ⊙ ∫^g f`. -/
theorem gIntegral_gSmul_const (hsurj : Function.Surjective g) (lam : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    gIntegral g (fun x ↦ gSmul g lam (f x)) a b = gSmul g lam (gIntegral g f a b) := by
  simp only [gIntegral_def, gSmul_def, g_gInv hsurj, mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- Monotonicity of `gIntegral` for strictly increasing differentiable `g`:
if `f ≤ h` on `[a, b]` (`a ≤ b`) then `∫^g_{[a,b]} f ≤ ∫^g_{[a,b]} h`. -/
theorem gIntegral_mono_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x ↦ g (f x) * deriv g x) volume a b)
    (hh : IntervalIntegrable (fun x ↦ g (h x) * deriv g x) volume a b)
    (hle : ∀ x ∈ Icc a b, f x ≤ h x) :
    gIntegral g f a b ≤ gIntegral g h a b := by
  rw [gIntegral_def, gIntegral_def, gInv_le_gInv_iff hg hsurj]
  refine intervalIntegral.integral_mono_on hab hf hh fun x hx ↦ ?_
  have hd : 0 ≤ deriv g x := hg.monotone.deriv_nonneg (x := x)
  exact mul_le_mul_of_nonneg_right (hg.monotone (hle x hx)) hd

/-- Antitonicity of `gIntegral` for strictly decreasing differentiable `g`:
if `f ≤ h` on `[a, b]` (`a ≤ b`) then `∫^g_{[a,b]} h ≤ ∫^g_{[a,b]} f`. -/
theorem gIntegral_anti_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x ↦ g (f x) * deriv g x) volume a b)
    (hh : IntervalIntegrable (fun x ↦ g (h x) * deriv g x) volume a b)
    (hle : ∀ x ∈ Icc a b, f x ≤ h x) :
    gIntegral g h a b ≤ gIntegral g f a b := by
  rw [gIntegral_def, gIntegral_def, gInv_le_gInv_iff_anti hg hsurj]
  refine intervalIntegral.integral_mono_on hab hf hh fun x hx ↦ ?_
  have hd : deriv g x ≤ 0 := hg.antitone.deriv_nonpos (x := x)
  have hgf : g (h x) ≤ g (f x) := hg.antitone (hle x hx)
  nlinarith

/-- Additivity of `gIntegralOp`: `∫^⊕ (f ⊕ h) = ∫^⊕ f ⊕ ∫^⊕ h`. -/
theorem gIntegralOp_gAdd (hsurj : Function.Surjective g) {f h : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hh : IntervalIntegrable (fun x ↦ g (h x)) volume a b) :
    gIntegralOp g (fun x ↦ gAdd g (f x) (h x)) a b =
      gAdd g (gIntegralOp g f a b) (gIntegralOp g h a b) := by
  simp only [gIntegralOp_def, gAdd_def, g_gInv hsurj]
  rw [intervalIntegral.integral_add hf hh]

/-- Scalar homogeneity of `gIntegralOp`: `∫^⊕ (lam ⊙ f) = lam ⊙ ∫^⊕ f`. -/
theorem gIntegralOp_gSmul_const (hsurj : Function.Surjective g) (lam : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    gIntegralOp g (fun x ↦ gSmul g lam (f x)) a b = gSmul g lam (gIntegralOp g f a b) := by
  simp only [gIntegralOp_def, gSmul_def, g_gInv hsurj]
  rw [intervalIntegral.integral_const_mul]

/-- Monotonicity of `gIntegralOp` holds for BOTH strictly increasing and strictly decreasing `g`.
-/
theorem gIntegralOp_mono (hg : StrictMono g ∨ StrictAnti g) (hsurj : Function.Surjective g)
    {f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x ↦ g (f x)) volume a b)
    (hh : IntervalIntegrable (fun x ↦ g (h x)) volume a b)
    (hle : ∀ x ∈ Icc a b, f x ≤ h x) :
    gIntegralOp g f a b ≤ gIntegralOp g h a b := by
  rw [gIntegralOp_def, gIntegralOp_def]
  rcases hg with hmono | hanti
  · rw [gInv_le_gInv_iff hmono hsurj]
    exact intervalIntegral.integral_mono_on hab hf hh fun x hx ↦ hmono.monotone (hle x hx)
  · rw [gInv_le_gInv_iff_anti hanti hsurj]
    exact intervalIntegral.integral_mono_on hab hh hf fun x hx ↦ hanti.antitone (hle x hx)

end CalculusLemmas

end Calculus

/-! ### 4. Pseudo-Exponents, Absolute Value, Exponential, and Logarithm -/

section Elementary

variable {g : ℝ → ℝ}

/-- Natural-number pseudo-exponent `x^(n) = g⁻¹(g(x) ^ n)`. -/
noncomputable def gPowNat (g : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ := gInv g (g x ^ n)

/-- Definitional expansion of `gPowNat`. -/
theorem gPowNat_def (g : ℝ → ℝ) (x : ℝ) (n : ℕ) : gPowNat g x n = gInv g (g x ^ n) := rfl

/-- Real pseudo-exponent `x^(p) = g⁻¹(g(x) ^ p)` (using `Real.rpow`). -/
noncomputable def gRpow (g : ℝ → ℝ) (x p : ℝ) : ℝ := gInv g (g x ^ p)

/-- Definitional expansion of `gRpow`. -/
theorem gRpow_def (g : ℝ → ℝ) (x p : ℝ) : gRpow g x p = gInv g (g x ^ p) := rfl

/-- Pseudo-absolute value `|x|_g = g⁻¹(|g(x)|)`. -/
noncomputable def gAbs (g : ℝ → ℝ) (x : ℝ) : ℝ := gInv g |g x|

/-- Definitional expansion of `gAbs`. -/
theorem gAbs_def (g : ℝ → ℝ) (x : ℝ) : gAbs g x = gInv g |g x| := rfl

/-- Pseudo-exponential `E^(x) = g⁻¹(exp(g(x)))`. -/
noncomputable def gExp (g : ℝ → ℝ) (x : ℝ) : ℝ := gInv g (Real.exp (g x))

/-- Definitional expansion of `gExp`. -/
theorem gExp_def (g : ℝ → ℝ) (x : ℝ) : gExp g x = gInv g (Real.exp (g x)) := rfl

/-- Pseudo-logarithm `Ln x = g⁻¹(log(g(x)))`. -/
noncomputable def gLog (g : ℝ → ℝ) (x : ℝ) : ℝ := gInv g (Real.log (g x))

/-- Definitional expansion of `gLog`. -/
theorem gLog_def (g : ℝ → ℝ) (x : ℝ) : gLog g x = gInv g (Real.log (g x)) := rfl

/-- Evaluation `g (x^(n)) = g x ^ n` for surjective `g`. -/
theorem g_gPowNat (hsurj : Function.Surjective g) (x : ℝ) (n : ℕ) :
    g (gPowNat g x n) = g x ^ n :=
  g_gInv hsurj (g x ^ n)

/-- Evaluation `g (x^(p)) = g x ^ p` for surjective `g`. -/
theorem g_gRpow (hsurj : Function.Surjective g) (x p : ℝ) :
    g (gRpow g x p) = g x ^ p :=
  g_gInv hsurj (g x ^ p)

/-- Evaluation `g |x|_g = |g x|` for surjective `g`. -/
theorem g_gAbs (hsurj : Function.Surjective g) (x : ℝ) :
    g (gAbs g x) = |g x| :=
  g_gInv hsurj |g x|

/-- Evaluation `g (E^(x)) = exp (g x)` for surjective `g`. -/
theorem g_gExp (hsurj : Function.Surjective g) (x : ℝ) :
    g (gExp g x) = Real.exp (g x) :=
  g_gInv hsurj (Real.exp (g x))

/-- Evaluation `g (Ln x) = log (g x)` for surjective `g`. -/
theorem g_gLog (hsurj : Function.Surjective g) (x : ℝ) :
    g (gLog g x) = Real.log (g x) :=
  g_gInv hsurj (Real.log (g x))

/-- Zero pseudo-exponent `x^(0) = 1_g`. -/
theorem gRpow_zero (g : ℝ → ℝ) (x : ℝ) : gRpow g x 0 = gOne g := by
  simp [gRpow_def, gOne_def]

/-- Negative pseudo-exponent identity `x^(-p) = 1_g ⊘ x^(p)` for `0 < g x`. -/
theorem gRpow_neg (hsurj : Function.Surjective g) {x : ℝ} (hx : 0 < g x) (p : ℝ) :
    gRpow g x (-p) = gDiv g (gOne g) (gRpow g x p) := by
  simp [gRpow_def, gDiv_def, g_gInv hsurj, g_gOne hsurj, Real.rpow_neg hx.le, one_div]

/-- Exponent law: `x^(p) ⊗ x^(q) = x^(p + q)` when `0 < g x`. -/
theorem gRpow_add (hsurj : Function.Surjective g) {x : ℝ} (hx : 0 < g x) (p q : ℝ) :
    gMul g (gRpow g x p) (gRpow g x q) = gRpow g x (p + q) := by
  simp [gMul_def, gRpow_def, g_gInv hsurj, Real.rpow_add hx]

/-- Exponent law: `(x^(p))^(q) = x^(p * q)` when `0 ≤ g x`. -/
theorem gRpow_mul (hsurj : Function.Surjective g) {x : ℝ} (hx : 0 ≤ g x) (p q : ℝ) :
    gRpow g (gRpow g x p) q = gRpow g x (p * q) := by
  simp [gRpow_def, g_gInv hsurj, Real.rpow_mul hx]

/-- Exponent law: `(x ⊗ y)^(p) = x^(p) ⊗ y^(p)` when `0 ≤ g x` and `0 ≤ g y`. -/
theorem gMul_gRpow (hsurj : Function.Surjective g) {x y : ℝ} (hx : 0 ≤ g x) (hy : 0 ≤ g y)
    (p : ℝ) : gRpow g (gMul g x y) p = gMul g (gRpow g x p) (gRpow g y p) := by
  simp [gMul_def, gRpow_def, g_gInv hsurj, Real.mul_rpow hx hy]

/-- Exponent law: `(x ⊘ y)^(p) = x^(p) ⊘ y^(p)` when `0 ≤ g x` and `0 < g y`. -/
theorem gDiv_gRpow (hsurj : Function.Surjective g) {x y : ℝ} (hx : 0 ≤ g x) (hy : 0 < g y)
    (p : ℝ) : gRpow g (gDiv g x y) p = gDiv g (gRpow g x p) (gRpow g y p) := by
  simp [gDiv_def, gRpow_def, g_gInv hsurj, Real.div_rpow hx hy.le]

/-- Exponent law: `(α ⊙ x)^(p) = α^p ⊙ x^(p)` when `0 ≤ α` and `0 ≤ g x`. -/
theorem gSmul_gRpow (hsurj : Function.Surjective g) {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ g x)
    (p : ℝ) : gRpow g (gSmul g α x) p = gSmul g (α ^ p) (gRpow g x p) := by
  simp [gSmul_def, gRpow_def, g_gInv hsurj, Real.mul_rpow hα hx]

/-- Piecewise characterization of `gAbs` for strictly increasing surjective `g`. -/
theorem gAbs_eq_ite_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g) (x : ℝ) :
    gAbs g x = if gZero g ≤ x then x else gNeg g x := by
  rw [gAbs_def, gNeg_def]
  split_ifs with hx
  · have hgx : 0 ≤ g x := (gZero_le_iff_nonneg hg hsurj x).mp hx
    rw [abs_of_nonneg hgx, gInv_g hg.injective]
  · have hgx : g x < 0 := by
      have hnot : ¬(0 ≤ g x) := fun h ↦ hx ((gZero_le_iff_nonneg hg hsurj x).mpr h)
      exact not_le.mp hnot
    rw [abs_of_neg hgx]

/-- Triangle inequality `|x ⊕ y|_g ≤ |x|_g ⊕ |y|_g` for strictly increasing surjective `g`. -/
theorem gAbs_gAdd_le (hg : StrictMono g) (hsurj : Function.Surjective g) (x y : ℝ) :
    gAbs g (gAdd g x y) ≤ gAdd g (gAbs g x) (gAbs g y) := by
  rw [gAbs_def, gAdd_def, g_gInv hsurj, gAdd_def, gInv_le_gInv_iff hg hsurj,
    g_gAbs hsurj, g_gAbs hsurj]
  exact abs_add_le (g x) (g y)

/-- Reversed triangle inequality `|x|_g ⊕ |y|_g ≤ |x ⊕ y|_g` for strictly decreasing surjective
`g`. -/
theorem gAdd_gAbs_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    (x y : ℝ) : gAdd g (gAbs g x) (gAbs g y) ≤ gAbs g (gAdd g x y) := by
  rw [gAdd_def, g_gAbs hsurj, g_gAbs hsurj, gAbs_def, g_gAdd hsurj,
    gInv_le_gInv_iff_anti hg hsurj]
  exact abs_add_le (g x) (g y)

/-- For strictly decreasing surjective `g` and any `x : ℝ`, `E^(x) < 0_g` in the standard order,
since `g(E^(x)) = exp(g x) > 0 = g(0_g)` and `g` is strictly decreasing. -/
theorem gExp_lt_gZero_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    (x : ℝ) : gExp g x < gZero g := by
  rw [← hg.lt_iff_gt, g_gExp hsurj, g_gZero hsurj]
  exact Real.exp_pos (g x)

/-- For strictly decreasing surjective `g` and any `x : ℝ`, `E^(x) ≤_g 0_g`. -/
theorem gExp_gLe_gZero_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    (x : ℝ) : gLe g (gExp g x) (gZero g) := by
  rw [gLe_iff_le (Or.inr hg) hsurj]
  exact (gExp_lt_gZero_of_strictAnti hg hsurj x).le

/-- `D_g(E^(x)) = E^(x)` for differentiable `g` with nonzero derivative. -/
theorem gDeriv_gExp (hsurj : Function.Surjective g)
    (hdiff : Differentiable ℝ g) (hderiv : ∀ t, deriv g t ≠ 0) (x : ℝ) :
    gDeriv g (gExp g) x = gExp g x := by
  have hcomp : g ∘ gExp g = fun t ↦ Real.exp (g t) := by
    ext t
    exact g_gExp hsurj t
  rw [gDeriv_def, hcomp, gExp_def]
  have hd : HasDerivAt (fun t ↦ Real.exp (g t)) (Real.exp (g x) * deriv g x) x :=
    (Real.hasDerivAt_exp (g x)).comp x (hdiff x).hasDerivAt
  rw [hd.deriv, mul_div_cancel_right₀ _ (hderiv x)]

/-- `∫^g_{[a,b]} E^(x) ⊗ dx = E^(b) ⊖ E^(a)` for `C^1` `g`. -/
theorem gIntegral_gExp (hsurj : Function.Surjective g) (hdiff : Differentiable ℝ g)
    (hcont_d : Continuous (deriv g)) (a b : ℝ) :
    gIntegral g (gExp g) a b = gSub g (gExp g b) (gExp g a) := by
  rw [gIntegral_def, gSub_def, g_gExp hsurj, g_gExp hsurj]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ Real.exp (g t))
      (g (gExp g x) * deriv g x) x := fun x _ ↦ by
    rw [g_gExp hsurj]
    exact (Real.hasDerivAt_exp (g x)).comp x (hdiff x).hasDerivAt
  have hint : IntervalIntegrable (fun x ↦ g (gExp g x) * deriv g x) volume a b := by
    have hcont : Continuous (fun x ↦ g (gExp g x) * deriv g x) := by
      simp_rw [g_gExp hsurj]
      exact (Real.continuous_exp.comp hdiff.continuous).mul hcont_d
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- `E^(x) ⊗ E^(y) = E^(x ⊕ y)`. -/
theorem gExp_gAdd (hsurj : Function.Surjective g) (x y : ℝ) :
    gMul g (gExp g x) (gExp g y) = gExp g (gAdd g x y) := by
  simp [gMul_def, gExp_def, gAdd_def, g_gInv hsurj, Real.exp_add]

/-- `E^(Ln x) = x` when `0 < g x`. -/
theorem gExp_gLog (hinj : Function.Injective g) (hsurj : Function.Surjective g)
    {x : ℝ} (hx : 0 < g x) : gExp g (gLog g x) = x := by
  simp [gExp_def, gLog_def, g_gInv hsurj, Real.exp_log hx, gInv_g hinj]

/-- `Ln (E^(x)) = x` for injective surjective `g`. -/
theorem gLog_gExp (hinj : Function.Injective g) (hsurj : Function.Surjective g) (x : ℝ) :
    gLog g (gExp g x) = x := by
  simp [gLog_def, gExp_def, g_gInv hsurj, Real.log_exp, gInv_g hinj]

/-- `Ln (x ⊗ y) = Ln x ⊕ Ln y` when `0 < g x` and `0 < g y`. -/
theorem gLog_gMul (hsurj : Function.Surjective g) {x y : ℝ} (hx : 0 < g x) (hy : 0 < g y) :
    gLog g (gMul g x y) = gAdd g (gLog g x) (gLog g y) := by
  simp [gLog_def, gMul_def, gAdd_def, g_gInv hsurj, Real.log_mul hx.ne' hy.ne']

/-- Logarithmic power identity `Ln (x^(p)) = g⁻¹(p) ⊗ Ln x` for `0 < g x`. -/
theorem gLog_gRpow (hsurj : Function.Surjective g) {x : ℝ} (hx : 0 < g x) (p : ℝ) :
    gLog g (gRpow g x p) = gMul g (gInv g p) (gLog g x) := by
  simp [gLog_def, gRpow_def, gMul_def, g_gInv hsurj, Real.log_rpow hx]

end Elementary

/-! ### 5. Concrete Non-Degenerate Generator Witnesses -/

section Witnesses

/-- Shifted affine generator `g(x) = 2 * x - 1` (with `0_g = 1 / 2 ≠ 0` and `1_g = 1`). -/
def shiftedAffineGen (x : ℝ) : ℝ := 2 * x - 1

/-- Definitional expansion of `shiftedAffineGen`. -/
theorem shiftedAffineGen_def (x : ℝ) : shiftedAffineGen x = 2 * x - 1 := rfl

/-- Nonlinear smooth strictly increasing generator `g(x) = x ^ 3 + x`. -/
def cubicLinearGen (x : ℝ) : ℝ := x ^ 3 + x

/-- Definitional expansion of `cubicLinearGen`. -/
theorem cubicLinearGen_def (x : ℝ) : cubicLinearGen x = x ^ 3 + x := rfl

/-- Nonlinear smooth strictly decreasing generator `g(x) = -(x ^ 3 + x)`. -/
def negCubicLinearGen (x : ℝ) : ℝ := -(x ^ 3 + x)

/-- Definitional expansion of `negCubicLinearGen`. -/
theorem negCubicLinearGen_def (x : ℝ) : negCubicLinearGen x = -(x ^ 3 + x) := rfl

/-- `shiftedAffineGen` is strictly increasing, surjective, and has nonzero derivative `2`. -/
theorem shiftedAffineGen_props :
    StrictMono shiftedAffineGen ∧ Function.Surjective shiftedAffineGen ∧
      Differentiable ℝ shiftedAffineGen ∧ ∀ x, deriv shiftedAffineGen x = 2 := by
  refine ⟨fun a b hab ↦ by unfold shiftedAffineGen; linarith,
    fun y ↦ ⟨(y + 1) / 2, by unfold shiftedAffineGen; ring⟩, ?_, fun x ↦ ?_⟩
  · exact (differentiable_const 2 |>.mul differentiable_id).sub (differentiable_const 1)
  · have h : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    exact h.deriv

/-- `cubicLinearGen` is strictly increasing, surjective, and has derivative `3 * x ^ 2 + 1 ≥ 1`. -/
theorem cubicLinearGen_props :
    StrictMono cubicLinearGen ∧ Function.Surjective cubicLinearGen ∧
      Differentiable ℝ cubicLinearGen ∧ ∀ x, deriv cubicLinearGen x ≠ 0 := by
  have hmono : StrictMono cubicLinearGen := fun a b hab ↦ by
    unfold cubicLinearGen
    have hpow : a ^ 3 < b ^ 3 := by
      have hdiff : b ^ 3 - a ^ 3 = (b - a) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) := by ring
      have hpos : 0 < (b - a) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) := by
        have hba : 0 < b - a := sub_pos.mpr hab
        have hsq : 0 < (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by
          by_cases hb0 : b = 0
          · subst hb0
            have ha0 : a < 0 := hab
            have hsqa : 0 < a ^ 2 := sq_pos_of_neg ha0
            nlinarith
          · have hsqb : 0 < 3 / 4 * b ^ 2 := by positivity
            linarith [sq_nonneg (a + b / 2)]
        exact mul_pos hba hsq
      linarith
    linarith
  have hdiff : Differentiable ℝ cubicLinearGen :=
    (differentiable_pow 3).add differentiable_id
  have hderiv : ∀ x, deriv cubicLinearGen x = 3 * x ^ 2 + 1 := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
      have h1 := hasDerivAt_pow 3 x
      have h2 := hasDerivAt_id x
      simpa [Nat.cast_ofNat] using h1.fun_add h2
    exact h.deriv
  have hsurj : Function.Surjective cubicLinearGen := fun y ↦ by
    have hc : Continuous cubicLinearGen := hdiff.continuous
    have hlo : cubicLinearGen (-(|y| + 1)) ≤ y := by
      unfold cubicLinearGen
      have hcub : (|y| + 1) ^ 3 ≥ 0 := by positivity
      have hneg : (-(|y| + 1)) ^ 3 = -((|y| + 1) ^ 3) := by ring
      have h2 : -|y| ≤ y := neg_abs_le y
      linarith
    have hhi : y ≤ cubicLinearGen (|y| + 1) := by
      unfold cubicLinearGen
      have hcub : (|y| + 1) ^ 3 ≥ 0 := by positivity
      have h2 : y ≤ |y| := le_abs_self y
      linarith
    have hmem : y ∈ Set.Icc (cubicLinearGen (-(|y| + 1))) (cubicLinearGen (|y| + 1)) := ⟨hlo, hhi⟩
    have hivt := intermediate_value_Icc (by linarith [abs_nonneg y] : -(|y| + 1) ≤ |y| + 1)
      hc.continuousOn hmem
    exact ⟨hivt.choose, hivt.choose_spec.2⟩
  exact ⟨hmono, hsurj, hdiff, fun x ↦ by rw [hderiv x]; positivity⟩

/-- `negCubicLinearGen` is strictly decreasing, surjective, and has nonzero derivative. -/
theorem negCubicLinearGen_props :
    StrictAnti negCubicLinearGen ∧ Function.Surjective negCubicLinearGen ∧
      Differentiable ℝ negCubicLinearGen ∧ ∀ x, deriv negCubicLinearGen x ≠ 0 := by
  obtain ⟨hm, hs, hd, hnz⟩ := cubicLinearGen_props
  refine ⟨hm.neg, fun y ↦ ?_, hd.neg, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hs (-y)
    exact ⟨x, by simp [negCubicLinearGen, cubicLinearGen] at hx ⊢; linarith⟩
  · have hder : HasDerivAt negCubicLinearGen (-deriv cubicLinearGen x) x :=
      (hd x).hasDerivAt.neg
    rw [hder.deriv]
    exact neg_ne_zero.mpr (hnz x)

/-- Concrete example illustrating Section 2.2(d)'s monotonicity reversal for strictly decreasing
generators: for `g(x) = -x` on `[0, 1]` with `f(x) = 0 ≤ 1 = h(x)`,
`∫^g_{[0,1]} h ⊗ dt = -1 < 0 = ∫^g_{[0,1]} f ⊗ dt`. -/
theorem gIntegral_decreasing_reversal_example :
    let g : ℝ → ℝ := fun x ↦ -x
    StrictAnti g ∧ Function.Surjective g ∧
      gIntegral g (fun _ ↦ 1) 0 1 = -1 ∧ gIntegral g (fun _ ↦ 0) 0 1 = 0 ∧
      gIntegral g (fun _ ↦ 1) 0 1 < gIntegral g (fun _ ↦ 0) 0 1 := by
  intro g
  have hanti : StrictAnti g := fun _ _ hxy ↦ neg_lt_neg hxy
  have hsurj : Function.Surjective g := fun y ↦ ⟨-y, neg_neg y⟩
  have hinv : ∀ y : ℝ, gInv g y = -y := fun y ↦ neg_injective (by simp [g, g_gInv hsurj])
  have hderiv : ∀ x : ℝ, deriv g x = -1 := fun x ↦ ((hasDerivAt_id x).neg).deriv
  have h1 : gIntegral g (fun _ ↦ 1) 0 1 = -1 := by
    rw [gIntegral_def, hinv]
    simp [g, hderiv]
  have h0 : gIntegral g (fun _ ↦ 0) 0 1 = 0 := by
    rw [gIntegral_def, hinv]
    simp [g]
  exact ⟨hanti, hsurj, h1, h0, by linarith⟩

/-- Concrete example illustrating Section 2.4's piecewise `|x|_g` formula when `0_g ≠ 0`:
for `g(x) = 2 * x - 1` (`0_g = 1/2`), `0 < 0_g` and `|0|_g = g⁻¹(|g 0|) = 1 = gNeg g 0 ≠ -(0 : ℝ)`.
-/
theorem gAbs_shiftedAffine_ne_neg_example :
    gZero shiftedAffineGen = 1 / 2 ∧
      (0 : ℝ) < gZero shiftedAffineGen ∧
      gAbs shiftedAffineGen 0 = 1 ∧
      gNeg shiftedAffineGen 0 = 1 ∧
      gAbs shiftedAffineGen 0 ≠ -(0 : ℝ) := by
  obtain ⟨hm, hs, _, _⟩ := shiftedAffineGen_props
  have hz : gZero shiftedAffineGen = 1 / 2 := by
    apply hm.injective
    rw [g_gZero hs]
    norm_num [shiftedAffineGen]
  have habs : gAbs shiftedAffineGen 0 = 1 := by
    apply hm.injective
    rw [g_gAbs hs]
    norm_num [shiftedAffineGen]
  have hneg : gNeg shiftedAffineGen 0 = 1 := by
    apply hm.injective
    rw [g_gNeg hs]
    norm_num [shiftedAffineGen]
  exact ⟨hz, by linarith, habs, hneg, by linarith⟩

end Witnesses

end Papers.arxiv_2006_06927
