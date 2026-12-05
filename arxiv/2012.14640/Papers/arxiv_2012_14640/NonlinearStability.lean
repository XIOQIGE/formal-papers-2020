module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corban Harwood and Ethan Jensen, "Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs", arXiv:2012.14640v1 (2020),
https://arxiv.org/abs/2012.14640v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_14640.Toeplitz

import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2012_14640.RationalSchemes

/-!
# Nonlinear Reaction-Diffusion Stability and Comparison Theorems (`arXiv:2012.14640v1`)

This module formalizes Section 4.3, the Appendix positive-definiteness comparison results
(lines 282–337), and Table 2 (lines 375–396) of Corban Harwood and Ethan Jensen, *Eigenvector
decomposition to determine the existence, shape, and location of numerical oscillations in
Parabolic PDEs* (`FinalDraft.tex`, `arXiv:2012.14640v1`, December
2020).

## Main declarations

* Positive-definiteness comparison (Lemma 5, Theorem 6):
  `Papers.arxiv_2012_14640.posDef_of_sub_posDef`,
  `Papers.arxiv_2012_14640.posDef_of_sub_posSemidef`,
  `Papers.arxiv_2012_14640.posSemidef_of_sub_posSemidef`,
  `Papers.arxiv_2012_14640.nonlinear_stepMatrix_posDef`,
  `Papers.arxiv_2012_14640.nonlinear_stepMatrix_posDef_of_posSemidef`.
* Table 2 nonlinear reaction terms and exact linearizations:
  `Papers.arxiv_2012_14640.quadReaction`, `Papers.arxiv_2012_14640.quadReaction_def`,
  `Papers.arxiv_2012_14640.quadReaction_apply`,
  `Papers.arxiv_2012_14640.hasDerivAt_quadReaction`,
  `Papers.arxiv_2012_14640.deriv_quadReaction_zero`,
  `Papers.arxiv_2012_14640.fisherNegReaction`, `Papers.arxiv_2012_14640.fisherNegReaction_def`,
  `Papers.arxiv_2012_14640.fisherNegReaction_apply`,
  `Papers.arxiv_2012_14640.hasDerivAt_fisherNegReaction`,
  `Papers.arxiv_2012_14640.deriv_fisherNegReaction_zero`,
  `Papers.arxiv_2012_14640.deriv_fisherNegReaction_one`,
  `Papers.arxiv_2012_14640.fisherPosReaction`, `Papers.arxiv_2012_14640.fisherPosReaction_def`,
  `Papers.arxiv_2012_14640.fisherPosReaction_apply`,
  `Papers.arxiv_2012_14640.hasDerivAt_fisherPosReaction`,
  `Papers.arxiv_2012_14640.deriv_fisherPosReaction_zero`,
  `Papers.arxiv_2012_14640.deriv_fisherPosReaction_one`,
  `Papers.arxiv_2012_14640.fitzHughNagumoReaction`,
  `Papers.arxiv_2012_14640.fitzHughNagumoReaction_def`,
  `Papers.arxiv_2012_14640.fitzHughNagumoReaction_apply`,
  `Papers.arxiv_2012_14640.hasDerivAt_fitzHughNagumoReaction`,
  `Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_zero`,
  `Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_one`,
  `Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_zero_ne`,
  `Papers.arxiv_2012_14640.deriv_fitzHughNagumoReaction_one_ne`.
* Genuine-carrier counterexamples to Corollary 6.1:
  `Papers.arxiv_2012_14640.erratum_case1_counterexample`,
  `Papers.arxiv_2012_14640.erratum_case3_ineq_counterexample`,
  `Papers.arxiv_2012_14640.erratum_case3_written_lin_counterexample`,
  `Papers.arxiv_2012_14640.erratum_case3_true_u1_lin_counterexample`.
* Sharp repaired nonlinear comparison theorems and Forward Euler / implicit specializations:
  `Papers.arxiv_2012_14640.posDef_smul_one_add_smul_laplacianToeplitz`,
  `Papers.arxiv_2012_14640.posDef_smul_one_add_smul_laplacianToeplitz_of_lt`,
  `Papers.arxiv_2012_14640.posDef_smul_one_add_smul_laplacianToeplitz_of_le`,
  `Papers.arxiv_2012_14640.repaired_case1_upperBound`,
  `Papers.arxiv_2012_14640.repaired_case1_forwardEuler`,
  `Papers.arxiv_2012_14640.repaired_case1_forwardEuler_of_le`,
  `Papers.arxiv_2012_14640.repaired_case1_implicit`,
  `Papers.arxiv_2012_14640.repaired_case2_written`,
  `Papers.arxiv_2012_14640.repaired_case2_fisherKPP`,
  `Papers.arxiv_2012_14640.repaired_case3_about_zero`,
  `Papers.arxiv_2012_14640.repaired_case3_about_one`,
  `Papers.arxiv_2012_14640.exists_repaired_case3_witness`.

## Source correspondence

Corresponds to `FinalDraft.tex`:
* Appendix Lemma 5 (lines 282–292):
  `posDef_of_sub_posDef`, `posDef_of_sub_posSemidef`, `posSemidef_of_sub_posSemidef`.
* Appendix Theorem 6 (lines 294–302):
  `nonlinear_stepMatrix_posDef`, `nonlinear_stepMatrix_posDef_of_posSemidef`.
* Section 4.3 and Table 2 (lines 198–209, 375–396):
  `quadReaction`, `fisherNegReaction`, `fisherPosReaction`, `fitzHughNagumoReaction`, and the
  `hasDerivAt_*` / `deriv_*` theorems.
* Appendix Corollary 6.1 (lines 304–337):
  counterexamples `erratum_case1_counterexample`, `erratum_case3_ineq_counterexample`,
  `erratum_case3_written_lin_counterexample`, `erratum_case3_true_u1_lin_counterexample`; repaired
  theorems `repaired_case1_upperBound`, `repaired_case1_forwardEuler`,
  `repaired_case1_forwardEuler_of_le`, `repaired_case1_implicit`, `repaired_case2_written`,
  `repaired_case2_fisherKPP`, `repaired_case3_about_zero`, `repaired_case3_about_one`.

## Formalization notes

Statement and proof discrepancies in `FinalDraft.tex`
(`arXiv:2012.14640v1`, December 2020):
1. **Appendix Lemma 5 (lines 285–292)**: the statement is valid (and holds
   even when `B - A` is positive semidefinite), though the informal proof writes `x^T A x ≥ 0`
   rather than `> 0` for `x ≠ 0`.
2. **Table 2 linearizations (lines 385, 388, 391) and Proof lines 330, 332**:
   * For `u_t = δ u_{xx} - ρ u(1 - u)` (`fisherNegReaction`), the derivative at `u₀ = 1` is `+ρ`
     (`deriv_fisherNegReaction_one`), so `u₀ = 1` is unstable for `ρ > 0`; Table 2 line 385's
     linearization `u_t = δ u_{xx} - ρ u` at `u₀ = 1` matches instead the standard Fisher–KPP
     reaction `+ρ u(1 - u)` (`deriv_fisherPosReaction_one`).
   * For FitzHugh–Nagumo `u_t = δ u_{xx} - ρ u(1 - u)(a - u)` (`fitzHughNagumoReaction`), the
     exact derivatives at `u₀ = 0` and `u₀ = 1` are `-ρ a` and `-ρ(1 - a)`
     (`deriv_fitzHughNagumoReaction_zero`, `deriv_fitzHughNagumoReaction_one`), whereas Table 2
     (lines 388, 391) and proof lines 330, 332 give `+ρ a` and `+ρ(1 - a)`.
3. **Appendix Corollary 6.1 (lines 304–337)**:
   * In all three cases, the proof checks `(M - N(uHat)) - (M - N(u_n))` instead of
     `(M - N(u_n)) - (M - N(uHat)) = N(uHat) - N(u_n)` required by Theorem 6.
   * Case (1): `M.PosDef` alone does not imply `(M - ρ • Matrix.diagonal u).PosDef` for `u i > 0`
     (`erratum_case1_counterexample`); a uniform upper bound `u i ≤ uHat` with
     `(M - (ρ * uHat) • 1).PosDef` is required (`repaired_case1_upperBound`).
   * Case (2): for `M - ρ • (1 - Matrix.diagonal u)`, the conclusion from `(M - ρ • 1).PosDef`
     is valid for `u i ≥ 0` (`repaired_case2_written`), since `(M - ρ(I - diag u)) - (M - ρ I) =
     ρ diag u` is positive semidefinite; for the standard Fisher–KPP operator
     `M + ρ • (1 - Matrix.diagonal u)`, positivity holds for `u i ≤ 2` (`repaired_case2_fisherKPP`).
   * Case (3): line 328 omits parentheses around `I - diag(u_n)`, line 334's inequality
     `ρ(2a - (1 + a)x + x²) ≥ 0` fails for `a = 1 / 10` or `a = 0` at `x = 1 / 2`
     (`erratum_case3_ineq_counterexample`), and the written linearizations `M + ρ a I` and
     `M + ρ(1 - a) I` fail to yield positive definiteness for either parenthesization
     (`erratum_case3_written_lin_counterexample`). Around `u₀ = 0`, the true linearization
     `M - (ρ * a) • 1` gives `PosDef` for `0 ≤ u i ≤ 1 + a` (`repaired_case3_about_zero`). Around
     `u₀ = 1`, the true linearization `M - (ρ * (1 - a)) • 1` gives `PosDef` for `0 ≤ u i ≤ 1`
     under the sharp threshold `a ≤ 1 / 2` (`repaired_case3_about_one`), which fails at `a = 3 / 4`
     (`erratum_case3_true_u1_lin_counterexample`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_14640

/-! ### 1. Positive-Definiteness Comparison Lemma and Nonlinear Step-Matrix Theorem -/

section ComparisonLemma

/-- If `A` and `B - A` are symmetric positive definite, then `B` is symmetric positive
definite. -/
theorem posDef_of_sub_posDef {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosDef) : B.PosDef := by
  have hsum : A + (B - A) = B := add_sub_cancel A B
  rw [← hsum]
  exact hA.add hBA

/-- If `A` is symmetric positive definite and `B - A` is symmetric positive semidefinite, then `B`
is symmetric positive definite. -/
theorem posDef_of_sub_posSemidef {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : B.PosDef := by
  have hsum : A + (B - A) = B := add_sub_cancel A B
  rw [← hsum]
  exact hA.add_posSemidef hBA

/-- If `A` and `B - A` are symmetric positive semidefinite, then `B` is symmetric positive
semidefinite. -/
theorem posSemidef_of_sub_posSemidef {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) : B.PosSemidef := by
  have hsum : A + (B - A) = B := add_sub_cancel A B
  rw [← hsum]
  exact hA.add hBA

/-- **Nonlinear step-matrix positive-definiteness comparison**: if `M - N uHat` is positive
definite and `N uHat - N (u k)` is positive definite for all `k`, then `M - N (u k)` is positive
definite for all `k`. -/
theorem nonlinear_stepMatrix_posDef {n : Type*}
    {M : Matrix n n ℝ} {N : (n → ℝ) → Matrix n n ℝ} {u : ℕ → (n → ℝ)} {uHat : n → ℝ}
    (hM : (M - N uHat).PosDef) (hN : ∀ k : ℕ, (N uHat - N (u k)).PosDef) :
    ∀ k : ℕ, (M - N (u k)).PosDef := by
  intro k
  refine posDef_of_sub_posDef hM ?_
  have hsub : (M - N (u k)) - (M - N uHat) = N uHat - N (u k) := by abel
  rw [hsub]
  exact hN k

/-- Positive-semidefinite comparison variant of
`Papers.arxiv_2012_14640.nonlinear_stepMatrix_posDef`:
if `M - N uHat` is positive definite and `N uHat - N (u k)` is positive semidefinite for all `k`,
then `M - N (u k)` is positive definite for all `k`. -/
theorem nonlinear_stepMatrix_posDef_of_posSemidef {n : Type*}
    {M : Matrix n n ℝ} {N : (n → ℝ) → Matrix n n ℝ} {u : ℕ → (n → ℝ)} {uHat : n → ℝ}
    (hM : (M - N uHat).PosDef) (hN : ∀ k : ℕ, (N uHat - N (u k)).PosSemidef) :
    ∀ k : ℕ, (M - N (u k)).PosDef := by
  intro k
  refine posDef_of_sub_posSemidef hM ?_
  have hsub : (M - N (u k)) - (M - N uHat) = N uHat - N (u k) := by abel
  rw [hsub]
  exact hN k

end ComparisonLemma

/-! ### 2. Table 2 Nonlinear Reaction Terms and Exact Linearization Derivatives -/

section ReactionTerms

/-- Quadratic nonlinear reaction term `-ρ * u ^ 2` (`u_t = δ u_{xx} - ρ u²`). -/
def quadReaction (ρ u : ℝ) : ℝ :=
  -ρ * u ^ 2

/-- Definitional unfolding of `Papers.arxiv_2012_14640.quadReaction`. -/
theorem quadReaction_def (ρ u : ℝ) : quadReaction ρ u = -ρ * u ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.quadReaction`. -/
@[simp, grind =]
theorem quadReaction_apply (ρ u : ℝ) : quadReaction ρ u = -ρ * u ^ 2 :=
  rfl

/-- Exact derivative of `quadReaction ρ` at any `u : ℝ`: `-2 * ρ * u`. -/
theorem hasDerivAt_quadReaction (ρ u : ℝ) :
    HasDerivAt (quadReaction ρ) (-2 * ρ * u) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ -ρ * x ^ 2) (-ρ * ((2 : ℕ) * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul (-ρ)
  have hfun : (fun x : ℝ ↦ -ρ * x ^ 2) = quadReaction ρ := rfl
  rw [hfun] at hd
  convert hd using 1
  norm_num
  ring

/-- Exact derivative of `quadReaction ρ` at the steady state `u₀ = 0` is `0` (vanishing linear
reaction coefficient). -/
theorem deriv_quadReaction_zero (ρ : ℝ) : deriv (quadReaction ρ) 0 = 0 := by
  rw [(hasDerivAt_quadReaction ρ 0).deriv]
  ring

/-- Negative-sign quadratic logistic reaction term `-ρ * u * (1 - u)`
(`u_t = δ u_{xx} - ρ u(1 - u)`). -/
def fisherNegReaction (ρ u : ℝ) : ℝ :=
  -ρ * u * (1 - u)

/-- Definitional unfolding of `Papers.arxiv_2012_14640.fisherNegReaction`. -/
theorem fisherNegReaction_def (ρ u : ℝ) : fisherNegReaction ρ u = -ρ * u * (1 - u) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.fisherNegReaction`. -/
@[simp, grind =]
theorem fisherNegReaction_apply (ρ u : ℝ) : fisherNegReaction ρ u = -ρ * u * (1 - u) :=
  rfl

/-- Exact derivative of `fisherNegReaction ρ` at any `u : ℝ`: `-ρ + 2 * ρ * u`. -/
theorem hasDerivAt_fisherNegReaction (ρ u : ℝ) :
    HasDerivAt (fisherNegReaction ρ) (-ρ + 2 * ρ * u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -ρ * x) (-ρ) u := hasDerivAt_const_mul (-ρ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u := (hasDerivAt_const u 1).sub (hasDerivAt_id u)
  have hd := h1.fun_mul h2
  have hfun : (fun x : ℝ ↦ (-ρ * x) * (1 - x)) = fisherNegReaction ρ := rfl
  rw [hfun] at hd
  convert hd using 1
  ring

/-- Exact derivative of `fisherNegReaction ρ` at `u₀ = 0` is `-ρ`. -/
theorem deriv_fisherNegReaction_zero (ρ : ℝ) : deriv (fisherNegReaction ρ) 0 = -ρ := by
  rw [(hasDerivAt_fisherNegReaction ρ 0).deriv]
  ring

/-- Exact derivative of `fisherNegReaction ρ` at `u₀ = 1` is `+ρ` (showing `u₀ = 1` is unstable
for `u_t = δ u_{xx} - ρ u(1 - u)` when `ρ > 0`). -/
theorem deriv_fisherNegReaction_one (ρ : ℝ) : deriv (fisherNegReaction ρ) 1 = ρ := by
  rw [(hasDerivAt_fisherNegReaction ρ 1).deriv]
  ring

/-- Standard Fisher–KPP reaction term `ρ * u * (1 - u)` (`u_t = δ u_{xx} + ρ u(1 - u)`). -/
def fisherPosReaction (ρ u : ℝ) : ℝ :=
  ρ * u * (1 - u)

/-- Definitional unfolding of `Papers.arxiv_2012_14640.fisherPosReaction`. -/
theorem fisherPosReaction_def (ρ u : ℝ) : fisherPosReaction ρ u = ρ * u * (1 - u) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.fisherPosReaction`. -/
@[simp, grind =]
theorem fisherPosReaction_apply (ρ u : ℝ) : fisherPosReaction ρ u = ρ * u * (1 - u) :=
  rfl

/-- Exact derivative of `fisherPosReaction ρ` at any `u : ℝ`: `ρ - 2 * ρ * u`. -/
theorem hasDerivAt_fisherPosReaction (ρ u : ℝ) :
    HasDerivAt (fisherPosReaction ρ) (ρ - 2 * ρ * u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ρ * x) ρ u := hasDerivAt_const_mul ρ
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u := (hasDerivAt_const u 1).sub (hasDerivAt_id u)
  have hd := h1.fun_mul h2
  have hfun : (fun x : ℝ ↦ (ρ * x) * (1 - x)) = fisherPosReaction ρ := rfl
  rw [hfun] at hd
  convert hd using 1
  ring

/-- Exact derivative of `fisherPosReaction ρ` at `u₀ = 0` is `ρ`. -/
theorem deriv_fisherPosReaction_zero (ρ : ℝ) : deriv (fisherPosReaction ρ) 0 = ρ := by
  rw [(hasDerivAt_fisherPosReaction ρ 0).deriv]
  ring

/-- Exact derivative of `fisherPosReaction ρ` at `u₀ = 1` is `-ρ` (giving linear reaction
damping `-ρ * u` about `u₀ = 1`). -/
theorem deriv_fisherPosReaction_one (ρ : ℝ) : deriv (fisherPosReaction ρ) 1 = -ρ := by
  rw [(hasDerivAt_fisherPosReaction ρ 1).deriv]
  ring

/-- FitzHugh–Nagumo bistable reaction term `-ρ * u * (1 - u) * (a - u)`
(`u_t = δ u_{xx} - ρ u(1 - u)(a - u)`). -/
def fitzHughNagumoReaction (ρ a u : ℝ) : ℝ :=
  -ρ * u * (1 - u) * (a - u)

/-- Definitional unfolding of `Papers.arxiv_2012_14640.fitzHughNagumoReaction`. -/
theorem fitzHughNagumoReaction_def (ρ a u : ℝ) :
    fitzHughNagumoReaction ρ a u = -ρ * u * (1 - u) * (a - u) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.fitzHughNagumoReaction`. -/
@[simp, grind =]
theorem fitzHughNagumoReaction_apply (ρ a u : ℝ) :
    fitzHughNagumoReaction ρ a u = -ρ * u * (1 - u) * (a - u) :=
  rfl

/-- Exact derivative of `fitzHughNagumoReaction ρ a` at any `u : ℝ`:
`-ρ * (a - 2 * (1 + a) * u + 3 * u ^ 2)`. -/
theorem hasDerivAt_fitzHughNagumoReaction (ρ a u : ℝ) :
    HasDerivAt (fitzHughNagumoReaction ρ a)
      (-ρ * (a - 2 * (1 + a) * u + 3 * u ^ 2)) u := by
  have h1 := hasDerivAt_fisherNegReaction ρ u
  have h2 : HasDerivAt (fun x : ℝ ↦ a - x) (0 - 1) u := (hasDerivAt_const u a).sub (hasDerivAt_id u)
  have hd := h1.fun_mul h2
  have hfun : (fun x : ℝ ↦ fisherNegReaction ρ x * (a - x)) = fitzHughNagumoReaction ρ a := by
    ext x
    simp [fisherNegReaction_apply, fitzHughNagumoReaction_apply]
  rw [hfun] at hd
  convert hd using 1
  rw [fisherNegReaction_apply]
  ring

/-- Exact derivative of `fitzHughNagumoReaction ρ a` at `u₀ = 0` is `-ρ * a`. -/
theorem deriv_fitzHughNagumoReaction_zero (ρ a : ℝ) :
    deriv (fitzHughNagumoReaction ρ a) 0 = -ρ * a := by
  rw [(hasDerivAt_fitzHughNagumoReaction ρ a 0).deriv]
  ring

/-- Exact derivative of `fitzHughNagumoReaction ρ a` at `u₀ = 1` is `-ρ * (1 - a)`. -/
theorem deriv_fitzHughNagumoReaction_one (ρ a : ℝ) :
    deriv (fitzHughNagumoReaction ρ a) 1 = -ρ * (1 - a) := by
  rw [(hasDerivAt_fitzHughNagumoReaction ρ a 1).deriv]
  ring

/-- Whenever `ρ * a ≠ 0`, the derivative of `fitzHughNagumoReaction ρ a` at `u₀ = 0` is not equal
to `+ρ * a`. -/
theorem deriv_fitzHughNagumoReaction_zero_ne {ρ a : ℝ} (h : ρ * a ≠ 0) :
    deriv (fitzHughNagumoReaction ρ a) 0 ≠ ρ * a := by
  rw [deriv_fitzHughNagumoReaction_zero]
  intro heq
  apply h
  linarith

/-- Whenever `ρ * (1 - a) ≠ 0`, the derivative of `fitzHughNagumoReaction ρ a` at `u₀ = 1` is not
equal to `+ρ * (1 - a)`. -/
theorem deriv_fitzHughNagumoReaction_one_ne {ρ a : ℝ} (h : ρ * (1 - a) ≠ 0) :
    deriv (fitzHughNagumoReaction ρ a) 1 ≠ ρ * (1 - a) := by
  rw [deriv_fitzHughNagumoReaction_one]
  intro heq
  apply h
  linarith

end ReactionTerms

/-! ### 3. Spectral Positivity for Shifted Scaled Discrete Laplacians -/

section SpectralLaplacian

/-- The shifted scaled discrete Dirichlet Laplacian `c • 1 + r • laplacianToeplitz k` is symmetric
positive definite whenever `0 < c + r * laplacianToeplitzEig k j` for every mode `j : Fin k`. -/
theorem posDef_smul_one_add_smul_laplacianToeplitz (k : ℕ) {c r : ℝ}
    (hc : ∀ j : Fin k, 0 < c + r * laplacianToeplitzEig k j) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k).PosDef := by
  let S : Matrix (Fin k) (Fin k) ℝ := sineEigMatrix k
  let D : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal (fun j ↦ c + r * laplacianToeplitzEig k j)
  have hS_unit : IsUnit S := isUnit_sineEigMatrix k
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hD_split : D = c • (1 : Matrix (Fin k) (Fin k) ℝ) +
      r • Matrix.diagonal (laplacianToeplitzEig k) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  have hmat : c • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k =
      (2 / ((k : ℝ) + 1)) • (S * D * Sᴴ) := by
    have hconj : S * D * S⁻¹ =
        c • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k := by
      rw [hD_split, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
        Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det, mul_smul_comm, smul_mul_assoc,
        ← laplacianToeplitz_eq_sineEigMatrix_mul_diagonal]
    have hS_symm : Sᴴ = S := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_sineEigMatrix k).eq
    rw [← hconj, sineEigMatrix_inv, hS_symm, mul_smul_comm]
  rw [hmat]
  have hD_pd : D.PosDef := Matrix.PosDef.diagonal hc
  have hSD_pd : (S * D * Sᴴ).PosDef :=
    hD_pd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hS_unit)
  exact hSD_pd.smul (by positivity)

/-- If `0 ≤ r` and `4 * r < c`, then `c • 1 + r • laplacianToeplitz k` is symmetric positive
definite for every dimension `k : ℕ`. -/
theorem posDef_smul_one_add_smul_laplacianToeplitz_of_lt (k : ℕ) {c r : ℝ}
    (hr : 0 ≤ r) (hcr : 4 * r < c) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k).PosDef := by
  refine posDef_smul_one_add_smul_laplacianToeplitz k fun j ↦ ?_
  have hlam : -4 < laplacianToeplitzEig k j := laplacianToeplitzEig_gt_neg_four k j
  nlinarith

/-- If `0 < r` and `4 * r ≤ c`, then `c • 1 + r • laplacianToeplitz k` is symmetric positive
definite for every dimension `k : ℕ` (using the strict spectral bound `-4 < λ_j`). -/
theorem posDef_smul_one_add_smul_laplacianToeplitz_of_le (k : ℕ) {c r : ℝ}
    (hr : 0 < r) (hcr : 4 * r ≤ c) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k).PosDef := by
  refine posDef_smul_one_add_smul_laplacianToeplitz k fun j ↦ ?_
  have hlam : -4 < laplacianToeplitzEig k j := laplacianToeplitzEig_gt_neg_four k j
  nlinarith

end SpectralLaplacian

/-! ### 4. Counterexamples to Corollary 6.1 -/

section Counterexamples

private lemma dotProduct_finTwo_alt_smul_one_add_laplacian (c r : ℝ) :
    let v : Fin 2 → ℝ := ![1, -1]
    v ≠ 0 ∧
      v ⬝ᵥ ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + r • laplacianToeplitz 2) *ᵥ v) =
        2 * c - 6 * r := by
  intro v
  refine ⟨?_, ?_⟩
  · intro hv
    have h0 := congrFun hv 0
    norm_num [v] at h0
  · simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      laplacianToeplitz_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, v]
    norm_num
    ring

private lemma not_posDef_of_dotProduct_neg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {v : n → ℝ} (hv : v ≠ 0) (hneg : v ⬝ᵥ (A *ᵥ v) < 0) : ¬ A.PosDef := by
  intro hpd
  have hpos : 0 < star v ⬝ᵥ (A *ᵥ v) := hpd.dotProduct_mulVec_pos hv
  rw [star_trivial] at hpos
  linarith

/-- **Quadratic-reaction positivity counterexample**: with the Forward Euler diffusion matrix
`M = 1 + (1 / 5) • laplacianToeplitz 2` (`M.PosDef`), `ρ = 1 > 0`, and `u = ![1, 1]`
(`0 < u i ≤ 1`), the nonlinear step matrix `M - ρ • Matrix.diagonal u` fails to be positive
definite (negative Rayleigh quotient on `v = ![1, -1]`). -/
theorem erratum_case1_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 5 : ℝ) • laplacianToeplitz 2
    let ρ : ℝ := 1
    let u : Fin 2 → ℝ := ![1, 1]
    M.PosDef ∧ 0 < ρ ∧ (∀ i, 0 < u i ∧ u i ≤ 1) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ ((M - ρ • Matrix.diagonal u) *ᵥ v) < 0) ∧
      ¬ (M - ρ • Matrix.diagonal u).PosDef := by
  intro M ρ u
  have hM : M.PosDef := by
    simpa only [M, one_smul] using
      posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (c := 1) (r := 1 / 5) (by norm_num)
        (by norm_num)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [u]
  have heq : M - ρ • Matrix.diagonal u =
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 5 : ℝ) • laplacianToeplitz 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, ρ, u]
  obtain ⟨hv, hdot⟩ := dotProduct_finTwo_alt_smul_one_add_laplacian 0 (1 / 5)
  rw [← heq] at hdot
  have hneg : ![1, -1] ⬝ᵥ ((M - ρ • Matrix.diagonal u) *ᵥ ![1, -1]) < 0 := by linarith
  refine ⟨hM, by norm_num [ρ], hu, ⟨![1, -1], hv, hneg⟩, not_posDef_of_dotProduct_neg hv hneg⟩

/-- **Quadratic-polynomial sign counterexample**: for `ρ = 1`, `x = 1 / 2`, and `a = 1 / 10` (as
well as `a = 0`), we have `0 ≤ a ≤ 1` and `0 < x < 1`, yet
`ρ * (2 * a - (1 + a) * x + x ^ 2) < 0`. -/
theorem erratum_case3_ineq_counterexample :
    let ρ : ℝ := 1
    let x : ℝ := 1 / 2
    (0 ≤ (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ 1 ∧ 0 < x ∧ x < 1 ∧
      ρ * (2 * (1 / 10 : ℝ) - (1 + 1 / 10) * x + x ^ 2) < 0) ∧
    (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ 0 < x ∧ x < 1 ∧
      ρ * (2 * (0 : ℝ) - (1 + 0) * x + x ^ 2) < 0) := by
  norm_num

/-- **FitzHugh–Nagumo positive-shift linearization counterexample**: with
`M = 1 + (1 / 5) • laplacianToeplitz 2`, `ρ = 2`, `a = 3 / 4`, and `u = ![1 / 10, 1 / 10]`, `M`,
`M + (ρ * a) • 1`, and `M + (ρ * (1 - a)) • 1` are all positive definite, yet both
`M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))` and
`M - ρ • (1 - Matrix.diagonal u * (a • 1 - Matrix.diagonal u))` fail to be positive definite
(negative Rayleigh quotient on `v = ![1, -1]`). -/
theorem erratum_case3_written_lin_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 5 : ℝ) • laplacianToeplitz 2
    let ρ : ℝ := 2
    let a : ℝ := 3 / 4
    let u : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      M - ρ • (1 - Matrix.diagonal u * (a • 1 - Matrix.diagonal u))
    M.PosDef ∧ (M + (ρ * a) • 1).PosDef ∧ (M + (ρ * (1 - a)) • 1).PosDef ∧
      0 < ρ ∧ (0 < a ∧ a < 1) ∧ (∀ i, 0 < u i ∧ u i < 1) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A₁ *ᵥ v) < 0) ∧ ¬ A₁.PosDef ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A₂ *ᵥ v) < 0) ∧ ¬ A₂.PosDef := by
  intro M ρ a u A₁ A₂
  have hM : M.PosDef := by
    simpa only [M, one_smul] using
      posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (c := 1) (r := 1 / 5) (by norm_num)
        (by norm_num)
  have hLin0 : (M + (ρ * a) • 1).PosDef := by
    have heq : M + (ρ * a) • 1 =
        (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 5 : ℝ) • laplacianToeplitz 2 := by
      ext i j; simp [M, ρ, a]; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (by norm_num) (by norm_num)
  have hLin1 : (M + (ρ * (1 - a)) • 1).PosDef := by
    have heq : M + (ρ * (1 - a)) • 1 =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 5 : ℝ) • laplacianToeplitz 2 := by
      ext i j; simp [M, ρ, a]; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (by norm_num) (by norm_num)
  have hu : ∀ i, 0 < u i ∧ u i < 1 := fun i ↦ by fin_cases i <;> norm_num [u]
  have hA₁ : A₁ =
      (-17 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 5 : ℝ) • laplacianToeplitz 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, M, ρ, a, u, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA₂ : A₂ =
      (-87 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 5 : ℝ) • laplacianToeplitz 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₂, M, ρ, a, u, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hv, hdot1⟩ := dotProduct_finTwo_alt_smul_one_add_laplacian (-17 / 100) (1 / 5)
  obtain ⟨_, hdot2⟩ := dotProduct_finTwo_alt_smul_one_add_laplacian (-87 / 100) (1 / 5)
  rw [← hA₁] at hdot1
  rw [← hA₂] at hdot2
  have hneg1 : ![1, -1] ⬝ᵥ (A₁ *ᵥ ![1, -1]) < 0 := by linarith
  have hneg2 : ![1, -1] ⬝ᵥ (A₂ *ᵥ ![1, -1]) < 0 := by linarith
  refine ⟨hM, hLin0, hLin1, by norm_num [ρ], ⟨by norm_num [a], by norm_num [a]⟩, hu,
    ⟨![1, -1], hv, hneg1⟩, not_posDef_of_dotProduct_neg hv hneg1,
    ⟨![1, -1], hv, hneg2⟩, not_posDef_of_dotProduct_neg hv hneg2⟩

/-- **FitzHugh–Nagumo threshold-sharpness counterexample around `u₀ = 1`**: with
`M = 1 + (1 / 10) • laplacianToeplitz 2`, `ρ = 2`, `a = 3 / 4 > 1 / 2`, and
`u = ![1 / 10, 1 / 10]`, both `M` and `M - (ρ * (1 - a)) • 1` are positive definite, yet
`M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))` fails to be positive definite
(negative Rayleigh quotient on `v = ![1, -1]`). -/
theorem erratum_case3_true_u1_lin_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 10 : ℝ) • laplacianToeplitz 2
    let ρ : ℝ := 2
    let a : ℝ := 3 / 4
    let u : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))
    M.PosDef ∧ (M - (ρ * (1 - a)) • 1).PosDef ∧
      0 < ρ ∧ (0 < a ∧ a < 1) ∧ (∀ i, 0 < u i ∧ u i < 1) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ (A *ᵥ v) < 0) ∧ ¬ A.PosDef := by
  intro M ρ a u A
  have hM : M.PosDef := by
    simpa only [M, one_smul] using
      posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (c := 1) (r := 1 / 10) (by norm_num)
        (by norm_num)
  have hLin1 : (M - (ρ * (1 - a)) • 1).PosDef := by
    have heq : M - (ρ * (1 - a)) • 1 =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • laplacianToeplitz 2 := by
      ext i j; simp [M, ρ, a]; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (by norm_num) (by norm_num)
  have hu : ∀ i, 0 < u i ∧ u i < 1 := fun i ↦ by fin_cases i <;> norm_num [u]
  have hA : A =
      (-17 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • laplacianToeplitz 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, ρ, a, u, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hv, hdot⟩ := dotProduct_finTwo_alt_smul_one_add_laplacian (-17 / 100) (1 / 10)
  rw [← hA] at hdot
  have hneg : ![1, -1] ⬝ᵥ (A *ᵥ ![1, -1]) < 0 := by linarith
  refine ⟨hM, hLin1, by norm_num [ρ], ⟨by norm_num [a], by norm_num [a]⟩, hu,
    ⟨![1, -1], hv, hneg⟩, not_posDef_of_dotProduct_neg hv hneg⟩

end Counterexamples

/-! ### 5. Sharp Repaired Nonlinear Comparison Theorems -/

section RepairedComparison

/-- **Quadratic-reaction comparison**: if `0 ≤ ρ`, `∀ i, u i ≤ uHat`, and `M - (ρ * uHat) • 1` is
positive definite, then `M - ρ • Matrix.diagonal u` is positive definite. -/
theorem repaired_case1_upperBound {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} {ρ uHat : ℝ} {u : n → ℝ}
    (hρ : 0 ≤ ρ) (hu : ∀ i, u i ≤ uHat) (hM : (M - (ρ * uHat) • 1).PosDef) :
    (M - ρ • Matrix.diagonal u).PosDef := by
  refine posDef_of_sub_posSemidef hM ?_
  have hdiff : (M - ρ • Matrix.diagonal u) - (M - (ρ * uHat) • 1) =
      Matrix.diagonal (fun i ↦ ρ * (uHat - u i)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg hρ (sub_nonneg.mpr (hu i))

/-- **Quadratic-reaction Forward Euler comparison (strict bound)**: for `0 ≤ r`, `0 ≤ ρ`, `0 ≤ dt`,
and `∀ i, u i ≤ uHat`, if `r < 1 / 4 - (1 / 4) * (ρ * dt * uHat)`, then the Forward Euler step
matrix `(1 - (ρ * dt) • Matrix.diagonal u) + r • laplacianToeplitz k` is positive definite. -/
theorem repaired_case1_forwardEuler (k : ℕ) {r ρ dt uHat : ℝ} {u : Fin k → ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hu : ∀ i, u i ≤ uHat)
    (hbound : r < 1 / 4 - (1 / 4) * (ρ * dt * uHat)) :
    ((1 - (ρ * dt) • Matrix.diagonal u) + r • laplacianToeplitz k).PosDef := by
  have hM : ((1 + r • laplacianToeplitz k) - ((ρ * dt) * uHat) • 1).PosDef := by
    have heq : (1 + r • laplacianToeplitz k) - ((ρ * dt) * uHat) • 1 =
        (1 - ρ * dt * uHat) • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k := by
      ext i j; simp; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt k hr (by linarith)
  have hres := repaired_case1_upperBound (mul_nonneg hρ hdt) hu hM
  have heq2 : (1 + r • laplacianToeplitz k) - (ρ * dt) • Matrix.diagonal u =
      (1 - (ρ * dt) • Matrix.diagonal u) + r • laplacianToeplitz k := by
    abel
  rwa [← heq2]

/-- **Quadratic-reaction Forward Euler comparison (endpoint bound for `r > 0`)**: for `0 < r`,
`0 ≤ ρ`, `0 ≤ dt`, and `∀ i, u i ≤ uHat`, the non-strict inequality
`r ≤ 1 / 4 - (1 / 4) * (ρ * dt * uHat)` still yields strict positive definiteness because
`laplacianToeplitzEig k j > -4` for every mode `j`. -/
theorem repaired_case1_forwardEuler_of_le (k : ℕ) {r ρ dt uHat : ℝ} {u : Fin k → ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hdt : 0 ≤ dt) (hu : ∀ i, u i ≤ uHat)
    (hbound : r ≤ 1 / 4 - (1 / 4) * (ρ * dt * uHat)) :
    ((1 - (ρ * dt) • Matrix.diagonal u) + r • laplacianToeplitz k).PosDef := by
  have hM : ((1 + r • laplacianToeplitz k) - ((ρ * dt) * uHat) • 1).PosDef := by
    have heq : (1 + r • laplacianToeplitz k) - ((ρ * dt) * uHat) • 1 =
        (1 - ρ * dt * uHat) • (1 : Matrix (Fin k) (Fin k) ℝ) + r • laplacianToeplitz k := by
      ext i j; simp; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_le k hr (by linarith)
  have hres := repaired_case1_upperBound (mul_nonneg hρ hdt) hu hM
  have heq2 : (1 + r • laplacianToeplitz k) - (ρ * dt) • Matrix.diagonal u =
      (1 - (ρ * dt) • Matrix.diagonal u) + r • laplacianToeplitz k := by
    abel
  rwa [← heq2]

/-- **Quadratic-reaction implicit Backward Euler positivity**: for `0 ≤ r`, `0 ≤ ρ`, and
`∀ i, 0 ≤ u i`, the implicit denominator `1 - (r • laplacianToeplitz k - ρ • Matrix.diagonal u)`
and its inverse are both symmetric positive definite. -/
theorem repaired_case1_implicit (k : ℕ) {r ρ : ℝ} {u : Fin k → ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hu : ∀ i, 0 ≤ u i) :
    (1 - (r • laplacianToeplitz k - ρ • Matrix.diagonal u)).PosDef ∧
      (1 - (r • laplacianToeplitz k - ρ • Matrix.diagonal u))⁻¹.PosDef := by
  have hneg : (-(r • laplacianToeplitz k - ρ • Matrix.diagonal u)).PosSemidef := by
    have heq : -(r • laplacianToeplitz k - ρ • Matrix.diagonal u) =
        r • (-laplacianToeplitz k) + ρ • Matrix.diagonal u := by
      rw [neg_sub, sub_eq_add_neg, ← smul_neg, add_comm]
    rw [heq]
    exact ((posDef_neg_laplacianToeplitz k).posSemidef.smul hr).add
      ((Matrix.PosSemidef.diagonal hu).smul hρ)
  have hpd := posDef_one_sub_of_neg_posSemidef hneg
  exact ⟨hpd, hpd.inv⟩

/-- **Negative-sign logistic reaction comparison**: for `0 ≤ ρ` and `∀ i, 0 ≤ u i`, positive
definiteness of `M - ρ • 1` implies positive definiteness of `M - ρ • (1 - Matrix.diagonal u)`. -/
theorem repaired_case2_written {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} {ρ : ℝ} {u : n → ℝ}
    (hρ : 0 ≤ ρ) (hu : ∀ i, 0 ≤ u i) (hM : (M - ρ • 1).PosDef) :
    (M - ρ • (1 - Matrix.diagonal u)).PosDef := by
  refine posDef_of_sub_posSemidef hM ?_
  have hdiff : (M - ρ • (1 - Matrix.diagonal u)) - (M - ρ • 1) =
      Matrix.diagonal (fun i ↦ ρ * u i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg hρ (hu i)

/-- **Standard Fisher–KPP reaction comparison**: for `0 ≤ ρ` and `∀ i, u i ≤ 2`, positive
definiteness of `M - ρ • 1` implies positive definiteness of
`M + ρ • (1 - Matrix.diagonal u)`. -/
theorem repaired_case2_fisherKPP {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} {ρ : ℝ} {u : n → ℝ}
    (hρ : 0 ≤ ρ) (hu : ∀ i, u i ≤ 2) (hM : (M - ρ • 1).PosDef) :
    (M + ρ • (1 - Matrix.diagonal u)).PosDef := by
  refine posDef_of_sub_posSemidef hM ?_
  have hdiff : (M + ρ • (1 - Matrix.diagonal u)) - (M - ρ • 1) =
      Matrix.diagonal (fun i ↦ ρ * (2 - u i)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg hρ (sub_nonneg.mpr (hu i))

private lemma diagonal_one_sub_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (u : n → ℝ) :
    (1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u) =
      Matrix.diagonal (fun i ↦ (1 - u i) * (a - u i)) := by
  have h1 : (1 : Matrix n n ℝ) - Matrix.diagonal u = Matrix.diagonal (fun i ↦ 1 - u i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : a • (1 : Matrix n n ℝ) - Matrix.diagonal u = Matrix.diagonal (fun i ↦ a - u i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1, h2, Matrix.diagonal_mul_diagonal]

/-- **FitzHugh–Nagumo comparison around `u₀ = 0`**: for `0 ≤ ρ` and `∀ i, 0 ≤ u i ∧ u i ≤ 1 + a`,
positive definiteness of `M - (ρ * a) • 1` implies positive definiteness of
`M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))`. -/
theorem repaired_case3_about_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {ρ a : ℝ} {u : n → ℝ}
    (hρ : 0 ≤ ρ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 + a) (hM : (M - (ρ * a) • 1).PosDef) :
    (M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))).PosDef := by
  refine posDef_of_sub_posSemidef hM ?_
  have hdiff : (M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))) -
      (M - (ρ * a) • 1) = Matrix.diagonal (fun i ↦ ρ * u i * (1 + a - u i)) := by
    rw [diagonal_one_sub_mul_sub]
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal fun i ↦
    mul_nonneg (mul_nonneg hρ (hu i).1) (sub_nonneg.mpr (hu i).2)

/-- **FitzHugh–Nagumo comparison around `u₀ = 1`**: for `0 ≤ ρ`, `a ≤ 1 / 2`, and
`∀ i, 0 ≤ u i ∧ u i ≤ 1`, positive definiteness of `M - (ρ * (1 - a)) • 1` implies positive
definiteness of `M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))`. -/
theorem repaired_case3_about_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {ρ a : ℝ} {u : n → ℝ}
    (hρ : 0 ≤ ρ) (ha : a ≤ 1 / 2) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hM : (M - (ρ * (1 - a)) • 1).PosDef) :
    (M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))).PosDef := by
  refine posDef_of_sub_posSemidef hM ?_
  have hdiff : (M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))) -
      (M - (ρ * (1 - a)) • 1) =
      Matrix.diagonal (fun i ↦ ρ * ((1 - 2 * a) * (1 - u i) + u i * (2 - a - u i))) := by
    rw [diagonal_one_sub_mul_sub]
    ext i j
    by_cases hij : i = j <;> simp [hij]
    ring
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg hρ ?_
  have hui0 : 0 ≤ u i := (hu i).1
  have hui1 : u i ≤ 1 := (hu i).2
  have hterm1 : 0 ≤ (1 - 2 * a) * (1 - u i) := mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ u i * (2 - a - u i) := mul_nonneg hui0 (by linarith)
  linarith

/-- Joint non-vacuity witness on `Fin 2` with a non-constant profile `u = ![1 / 3, 2 / 3]` and
Forward Euler diffusion matrix `M = 1 + (1 / 10) • laplacianToeplitz 2`, jointly satisfying both
`repaired_case3_about_zero` and `repaired_case3_about_one`. -/
theorem exists_repaired_case3_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (ρ a : ℝ) (u : Fin 2 → ℝ),
      M.PosDef ∧ 0 < ρ ∧ 0 < a ∧ a ≤ 1 / 2 ∧ (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (M - (ρ * a) • 1).PosDef ∧ (M - (ρ * (1 - a)) • 1).PosDef ∧
      (M - ρ • ((1 - Matrix.diagonal u) * (a • 1 - Matrix.diagonal u))).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 10 : ℝ) • laplacianToeplitz 2
  let ρ : ℝ := 1 / 2
  let a : ℝ := 1 / 4
  let u : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hM : M.PosDef := by
    simpa only [M, one_smul] using
      posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (c := 1) (r := 1 / 10) (by norm_num)
        (by norm_num)
  have hLin0 : (M - (ρ * a) • 1).PosDef := by
    have heq : M - (ρ * a) • 1 =
        (7 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • laplacianToeplitz 2 := by
      ext i j; simp [M, ρ, a]; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (by norm_num) (by norm_num)
  have hLin1 : (M - (ρ * (1 - a)) • 1).PosDef := by
    have heq : M - (ρ * (1 - a)) • 1 =
        (5 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • laplacianToeplitz 2 := by
      ext i j; simp [M, ρ, a]; ring
    rw [heq]
    exact posDef_smul_one_add_smul_laplacianToeplitz_of_lt 2 (by norm_num) (by norm_num)
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [u]
  have hstep := repaired_case3_about_one (by norm_num [ρ]) (by norm_num [a]) hu hLin1
  exact ⟨M, ρ, a, u, hM, by norm_num [ρ], by norm_num [a], by norm_num [a], hu, hLin0, hLin1,
    hstep⟩

end RepairedComparison

end Papers.arxiv_2012_14640
