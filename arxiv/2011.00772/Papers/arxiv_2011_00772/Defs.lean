module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Verma, Ravi Dwivedi, Vivek Sahai,
   "Some extended hypergeometric matrix functions and their fractional calculus",
   arXiv:2011.00772, https://arxiv.org/abs/2011.00772. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Definitions for Extended Hypergeometric Matrix Functions and Fractional Calculus

Core definitions on finite complex square matrices `Matrix n n ℂ` (equipped with the operator
C\*-algebra norm from `Mathlib.Analysis.CStarAlgebra.Matrix` and the Riesz–Dunford holomorphic
functional calculus from `PaperLib.Analysis.HolomorphicMatrix.Basic`) for Verma–Dwivedi–Sahai
(arXiv:2011.00772).

## Main declarations

* `IsPositiveStable`: positive stability of a complex matrix (`∀ μ ∈ spectrum ℂ A, 0 < μ.re`).
* `matrixPow`: matrix power `z ^ A = exp (log z • A)`.
* `matrixPochhammer`: matrix Pochhammer symbol `(A)_k` via `ascPochhammer ℂ k`.
* `matrixGamma`, `matrixGammaInv`, `gammaRatio`: matrix Gamma, reciprocal Gamma, and Beta-type
  Gamma ratios via `Matrix.analyticCalc`.
* `matrixBeta`, `extMatrixBeta`: classical and extended Beta matrix functions.
* `extGaussHyp`, `extKummerHyp`: extended Gauss and Kummer hypergeometric matrix functions.
* `extAppellF1`, `extAppellF2`, `extLauricellaFD3`: extended Appell `F₁`, `F₂` and Lauricella
  `F_D^(3)` hypergeometric matrix functions.
* `extRLDerivNeg`, `extRLDeriv`: extended Riemann–Liouville fractional derivative operator.

## Source correspondence

Corresponds to `main.tex` (arXiv:2011.00772):
- Section 2 (–): `IsPositiveStable`, `matrixPow`, `matrixPochhammer`,
  `matrixGamma`, `matrixGammaInv`, `matrixBeta`, `extMatrixBeta`, `extGaussHyp`, `extKummerHyp`.
- Section 3 (–): `gammaRatio`, `extAppellF1`, `extAppellF2`,
  `extLauricellaFD3`.
- Section 4 Definition 4.1: `extRLDerivNeg`, `extRLDeriv`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
open PaperLib

namespace Papers.arxiv_2011_00772

section BasicDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex square matrix `A` is **positive stable** if every eigenvalue `μ ∈ spectrum ℂ A`
has strictly positive real part. -/
def IsPositiveStable (A : Matrix n n ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, 0 < μ.re

/-- Unfolding lemma for `IsPositiveStable`. -/
theorem isPositiveStable_def (A : Matrix n n ℂ) :
    IsPositiveStable A = (∀ μ ∈ spectrum ℂ A, 0 < μ.re) := by
  rw [IsPositiveStable]

@[simp]
theorem isPositiveStable_iff {A : Matrix n n ℂ} :
    IsPositiveStable A ↔ ∀ μ ∈ spectrum ℂ A, 0 < μ.re := by
  rw [isPositiveStable_def]

/-- Matrix power `z ^ A = exp (log z • A)` for `z : ℂ` and `A : Matrix n n ℂ`. -/
noncomputable def matrixPow (z : ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (Complex.log z • A)

/-- Unfolding lemma for `matrixPow`. -/
theorem matrixPow_def (z : ℂ) (A : Matrix n n ℂ) :
    matrixPow z A = NormedSpace.exp (Complex.log z • A) := by
  rw [matrixPow]

/-- Matrix Pochhammer symbol `(A)_k = A (A + I) ⋯ (A + (k - 1) I)` defined via the ascending
Pochhammer polynomial `ascPochhammer ℂ k`. -/
noncomputable def matrixPochhammer (A : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  Polynomial.aeval A (ascPochhammer ℂ k)

/-- Unfolding lemma for `matrixPochhammer`. -/
theorem matrixPochhammer_def (A : Matrix n n ℂ) (k : ℕ) :
    matrixPochhammer A k = Polynomial.aeval A (ascPochhammer ℂ k) := by
  rw [matrixPochhammer]

@[simp]
theorem matrixPochhammer_zero (A : Matrix n n ℂ) : matrixPochhammer A 0 = 1 := by
  rw [matrixPochhammer_def, ascPochhammer_zero, map_one]

@[simp]
theorem matrixPochhammer_one (A : Matrix n n ℂ) : matrixPochhammer A 1 = A := by
  rw [matrixPochhammer_def, ascPochhammer_one, Polynomial.aeval_X]

theorem matrixPochhammer_succ_right (A : Matrix n n ℂ) (k : ℕ) :
    matrixPochhammer A (k + 1) = matrixPochhammer A k * (A + (k : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [matrixPochhammer_def, ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X,
    map_natCast, Algebra.smul_def, mul_one, matrixPochhammer_def]
  simp

theorem matrixPochhammer_succ_left (A : Matrix n n ℂ) (k : ℕ) :
    matrixPochhammer A (k + 1) = A * matrixPochhammer (A + 1) k := by
  rw [matrixPochhammer_def, ascPochhammer_succ_left, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_comp, Polynomial.aeval_add, Polynomial.aeval_X, map_one, matrixPochhammer_def]

/-- Matrix Gamma function `Γ(A)` defined via the Riesz–Dunford analytic functional calculus. -/
noncomputable def matrixGamma (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.analyticCalc Complex.Gamma A

/-- Unfolding lemma for `matrixGamma`. -/
theorem matrixGamma_def (A : Matrix n n ℂ) :
    matrixGamma A = Matrix.analyticCalc Complex.Gamma A := by
  rw [matrixGamma]

/-- Reciprocal matrix Gamma function `Γ⁻¹(A)` defined via the Riesz–Dunford analytic functional
calculus applied to `z ↦ (Complex.Gamma z)⁻¹`. -/
noncomputable def matrixGammaInv (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.analyticCalc (fun z ↦ (Complex.Gamma z)⁻¹) A

/-- Unfolding lemma for `matrixGammaInv`. -/
theorem matrixGammaInv_def (A : Matrix n n ℂ) :
    matrixGammaInv A = Matrix.analyticCalc (fun z ↦ (Complex.Gamma z)⁻¹) A := by
  rw [matrixGammaInv]

/-- Beta-type matrix Gamma ratio `Γ(C) Γ⁻¹(A) Γ⁻¹(C - A)`. -/
noncomputable def gammaRatio (C A : Matrix n n ℂ) : Matrix n n ℂ :=
  matrixGamma C * matrixGammaInv A * matrixGammaInv (C - A)

/-- Unfolding lemma for `gammaRatio`. -/
theorem gammaRatio_def (C A : Matrix n n ℂ) :
    gammaRatio C A = matrixGamma C * matrixGammaInv A * matrixGammaInv (C - A) := by
  rw [gammaRatio]

/-- Classical matrix Beta function `𝔅(A, B) = ∫₀¹ t^(A - I) (1 - t)^(B - I) dt`. -/
noncomputable def matrixBeta (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t in (0 : ℝ)..1,
    matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1)

/-- Unfolding lemma for `matrixBeta`. -/
theorem matrixBeta_def (A B : Matrix n n ℂ) :
    matrixBeta A B =
      ∫ t in (0 : ℝ)..1,
        matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1) := by
  rw [matrixBeta]

/-- Integrand of the extended Beta matrix function `𝔅(A, B; X)`. -/
noncomputable def extMatrixBetaIntegrand (A B X : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1) *
    NormedSpace.exp ((-(t * (1 - t) : ℂ)⁻¹) • X)

/-- Unfolding lemma for `extMatrixBetaIntegrand`. -/
theorem extMatrixBetaIntegrand_def (A B X : Matrix n n ℂ) (t : ℝ) :
    extMatrixBetaIntegrand A B X t =
      matrixPow (t : ℂ) (A - 1) * matrixPow ((1 - t : ℝ) : ℂ) (B - 1) *
        NormedSpace.exp ((-(t * (1 - t) : ℂ)⁻¹) • X) := by
  rw [extMatrixBetaIntegrand]

/-- Extended Beta matrix function
`𝔅(A, B; X) = ∫₀¹ t^(A - I) (1 - t)^(B - I) exp(-X / (t (1 - t))) dt`. -/
noncomputable def extMatrixBeta (A B X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t in (0 : ℝ)..1, extMatrixBetaIntegrand A B X t

/-- Unfolding lemma for `extMatrixBeta`. -/
theorem extMatrixBeta_def (A B X : Matrix n n ℂ) :
    extMatrixBeta A B X = ∫ t in (0 : ℝ)..1, extMatrixBetaIntegrand A B X t := by
  rw [extMatrixBeta]

/-- Setting `X = 0` in the extended Beta matrix function recovers the classical Beta matrix
function. -/
@[simp]
theorem extMatrixBeta_zero (A B : Matrix n n ℂ) :
    extMatrixBeta A B 0 = matrixBeta A B := by
  simp [extMatrixBeta_def, extMatrixBetaIntegrand_def, matrixBeta_def]

/-- Extended Gauss hypergeometric matrix function `F^(X)(A, B; C; z)`. -/
noncomputable def extGaussHyp (A B C X : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
      (matrixPochhammer A m * extMatrixBeta (B + (m : ℂ) • 1) (C - B) X)) *
    gammaRatio C B

/-- Unfolding lemma for `extGaussHyp`. -/
theorem extGaussHyp_def (A B C X : Matrix n n ℂ) (z : ℂ) :
    extGaussHyp A B C X z =
      (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
          (matrixPochhammer A m * extMatrixBeta (B + (m : ℂ) • 1) (C - B) X)) *
        gammaRatio C B := by
  rw [extGaussHyp]

/-- Extended Kummer hypergeometric matrix function `φ^(X)(B; C; z)`. -/
noncomputable def extKummerHyp (B C X : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
      extMatrixBeta (B + (m : ℂ) • 1) (C - B) X) *
    gammaRatio C B

/-- Unfolding lemma for `extKummerHyp`. -/
theorem extKummerHyp_def (B C X : Matrix n n ℂ) (z : ℂ) :
    extKummerHyp B C X z =
      (∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) •
          extMatrixBeta (B + (m : ℂ) • 1) (C - B) X) *
        gammaRatio C B := by
  rw [extKummerHyp]

/-- Extended Appell hypergeometric matrix function `F₁(A, B, B'; C; z, w; X)`. -/
noncomputable def extAppellF1 (A B B' C X : Matrix n n ℂ) (z w : ℂ) : Matrix n n ℂ :=
  gammaRatio C A *
    ∑' p : ℕ × ℕ,
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (extMatrixBeta (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X *
          matrixPochhammer B p.1 * matrixPochhammer B' p.2)

/-- Unfolding lemma for `extAppellF1`. -/
theorem extAppellF1_def (A B B' C X : Matrix n n ℂ) (z w : ℂ) :
    extAppellF1 A B B' C X z w =
      gammaRatio C A *
        ∑' p : ℕ × ℕ,
          (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
            (extMatrixBeta (A + ((p.1 + p.2 : ℕ) : ℂ) • 1) (C - A) X *
              matrixPochhammer B p.1 * matrixPochhammer B' p.2) := by
  rw [extAppellF1]

/-- Extended Appell hypergeometric matrix function `F₂(A, B, B'; C, C'; z, w; X)`. -/
noncomputable def extAppellF2 (A B B' C C' X : Matrix n n ℂ) (z w : ℂ) : Matrix n n ℂ :=
  (∑' p : ℕ × ℕ,
      (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
        (matrixPochhammer A (p.1 + p.2) *
          extMatrixBeta (B + (p.1 : ℂ) • 1) (C - B) X *
          extMatrixBeta (B' + (p.2 : ℂ) • 1) (C' - B') X)) *
    (matrixGamma C * matrixGamma C' * matrixGammaInv B * matrixGammaInv B' *
      matrixGammaInv (C - B) * matrixGammaInv (C' - B'))

/-- Unfolding lemma for `extAppellF2`. -/
theorem extAppellF2_def (A B B' C C' X : Matrix n n ℂ) (z w : ℂ) :
    extAppellF2 A B B' C C' X z w =
      (∑' p : ℕ × ℕ,
          (((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) * (z ^ p.1 * w ^ p.2)) •
            (matrixPochhammer A (p.1 + p.2) *
              extMatrixBeta (B + (p.1 : ℂ) • 1) (C - B) X *
              extMatrixBeta (B' + (p.2 : ℂ) • 1) (C' - B') X)) *
        (matrixGamma C * matrixGamma C' * matrixGammaInv B * matrixGammaInv B' *
          matrixGammaInv (C - B) * matrixGammaInv (C' - B')) := by
  rw [extAppellF2]

/-- Extended Lauricella hypergeometric matrix function of three variables
`F_D^(3)(A, B, B', B''; C; z, w, v; X)`. -/
noncomputable def extLauricellaFD3 (A B B' B'' C X : Matrix n n ℂ) (z w v : ℂ) :
    Matrix n n ℂ :=
  gammaRatio C A *
    ∑' q : ℕ × ℕ × ℕ,
      (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
          (z ^ q.1 * w ^ q.2.1 * v ^ q.2.2)) •
        (extMatrixBeta (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X *
          matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 * matrixPochhammer B'' q.2.2)

/-- Unfolding lemma for `extLauricellaFD3`. -/
theorem extLauricellaFD3_def (A B B' B'' C X : Matrix n n ℂ) (z w v : ℂ) :
    extLauricellaFD3 A B B' B'' C X z w v =
      gammaRatio C A *
        ∑' q : ℕ × ℕ × ℕ,
          (((q.1.factorial : ℂ)⁻¹ * (q.2.1.factorial : ℂ)⁻¹ * (q.2.2.factorial : ℂ)⁻¹) *
              (z ^ q.1 * w ^ q.2.1 * v ^ q.2.2)) •
            (extMatrixBeta (A + ((q.1 + q.2.1 + q.2.2 : ℕ) : ℂ) • 1) (C - A) X *
              matrixPochhammer B q.1 * matrixPochhammer B' q.2.1 *
              matrixPochhammer B'' q.2.2) := by
  rw [extLauricellaFD3]

/-- Integral branch (`Re(μ) < 0`) of the extended Riemann–Liouville fractional derivative
`D_z^(μ, X) {f(z)}` along the straight line segment `t = u z` (`u ∈ [0, 1]`) from `0` to `z`. -/
noncomputable def extRLDerivNeg (μ : ℂ) (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    Matrix n n ℂ :=
  (Complex.Gamma (-μ))⁻¹ •
    ∫ u in (0 : ℝ)..1,
      (z * (z - (u : ℂ) * z) ^ (-μ - 1)) •
        (f ((u : ℂ) * z) *
          NormedSpace.exp ((-(z ^ 2 / (((u : ℂ) * z) * (z - (u : ℂ) * z)))) • X))

/-- Unfolding lemma for `extRLDerivNeg`. -/
theorem extRLDerivNeg_def (μ : ℂ) (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    extRLDerivNeg μ X f z =
      (Complex.Gamma (-μ))⁻¹ •
        ∫ u in (0 : ℝ)..1,
          (z * (z - (u : ℂ) * z) ^ (-μ - 1)) •
            (f ((u : ℂ) * z) *
              NormedSpace.exp ((-(z ^ 2 / (((u : ℂ) * z) * (z - (u : ℂ) * z)))) • X)) := by
  rw [extRLDerivNeg]

/-- Extended Riemann–Liouville fractional derivative operator `D_z^(μ, X) {f(z)}`
(Definition 4.1): given by `extRLDerivNeg μ X f z` when `Re(μ) < 0`, and by the `m`-th complex
derivative `d^m/dz^m D_z^(μ - m, X) {f(z)}` when `m - 1 < Re(μ) < m` (`m = ⌊Re(μ)⌋₊ + 1`). -/
noncomputable def extRLDeriv (μ : ℂ) (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    Matrix n n ℂ :=
  if μ.re < 0 then
    extRLDerivNeg μ X f z
  else
    let m : ℕ := Nat.floor μ.re + 1
    iteratedDeriv m (fun w ↦ extRLDerivNeg (μ - (m : ℂ)) X f w) z

/-- Unfolding lemma for `extRLDeriv`. -/
theorem extRLDeriv_def (μ : ℂ) (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    extRLDeriv μ X f z =
      if μ.re < 0 then
        extRLDerivNeg μ X f z
      else
        let m : ℕ := Nat.floor μ.re + 1
        iteratedDeriv m (fun w ↦ extRLDerivNeg (μ - (m : ℂ)) X f w) z := by
  rw [extRLDeriv]

/-- For `Re(μ) < 0`, `extRLDeriv` agrees with the integral operator `extRLDerivNeg`. -/
@[simp]
theorem extRLDeriv_of_re_neg {μ : ℂ} (hμ : μ.re < 0) (X : Matrix n n ℂ)
    (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    extRLDeriv μ X f z = extRLDerivNeg μ X f z := by
  simp [extRLDeriv_def, hμ]

/-- For `m - 1 < Re(μ) < m` with `m ≥ 1`, `extRLDeriv` equals the `m`-th complex derivative of
`extRLDerivNeg (μ - m) X f`. -/
theorem extRLDeriv_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {μ : ℂ}
    (hlo : (m : ℝ) - 1 < μ.re) (hhi : μ.re < (m : ℝ))
    (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :
    extRLDeriv μ X f z = iteratedDeriv m (fun w ↦ extRLDerivNeg (μ - (m : ℂ)) X f w) z := by
  have hnonneg : 0 ≤ μ.re := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hnot : ¬ μ.re < 0 := not_lt.mpr hnonneg
  have hfl : Nat.floor μ.re + 1 = m := by
    have hfl_eq : Nat.floor μ.re = m - 1 := by
      rw [Nat.floor_eq_iff hnonneg]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hcast]
      constructor <;> linarith
    omega
  simp [extRLDeriv_def, hnot, hfl]

end BasicDefs

end Papers.arxiv_2011_00772
