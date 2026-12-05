module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.CapelliEigenvalues

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2011.08357v1`

Formal counterexamples on genuine carriers for the typographical and indexing discrepancies
documented in `Papers/arxiv-2011.08357/README.md` (`## Formalization Notes`) from Dene Lepine,
*Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `badLaplaceOp`, `erratum_laplace_first_order_y`: counterexample at `n = 1` (satisfying the
  standing hypothesis `n > 0`) showing that replacing `∂_y^2` by `∂_y` in `∇^2`
  (`CdCalculation.tex`, line 211) violates `LapRRel` (line 970).
- `badSymSumTwoVar`, `erratum_symSum_extra_index`: counterexample at `j = 1, μ = (2, 2),
  ν = (2, 0), n = 2` showing that `j + 1 = 2` nested summation indices in `S_{μ, ν, j}`
  (`CdCalculation.tex`, line 504) violate `StoJ1Lemma` (line 518).
- `badMdScalarDetProdFromOne`, `erratum_mdScalarThm_lower_limit`: counterexample at `d = 2, n = 1`
  showing that starting the product in `MdScalarThm` (`CdCalculation.tex`, line 572) at `j = 1`
  yields `1`, whereas `det(M_2') = 4`.
- `erratum_dualBasis_denom_line994`: counterexample at `n = 1, λ = (2, 1)` showing that the
  printed denominator `2 λ_2 (2 λ_2 - 2n - 1)` in the proof of Lemma 5.2 (`CdCalculation.tex`,
  line 994) equals `-2`, whereas the actual factor `2 λ_2 (2 λ_1 - 2n - 1)` from `LapRRel` is `2`.
- `erratum_capEvalRecursive_lambda1_denom`: counterexample at `n = 1, λ = μ = (2, 1)` showing
  that writing `λ_1` instead of `λ_2` in the denominator of `CapEvalRecursive`
  (`CdCalculation.tex`, line 1004) yields `1/2`, whereas the actual eigenvalue
  `capelliEigenvalue 1 (2, 1) (2, 1)` equals `1`.
- `erratum_evalAsPoly_line1054`: counterexample at `n = 1, μ = (1, 0)` showing that writing
  `x + y - n - 1/n` instead of `x + y + n + 1/2` in Eq. (5.2) (`EvalAsPoly`, `CdCalculation.tex`,
  line 1054) yields `-5/2`, whereas the actual Euler eigenvalue `μ_1 + μ_2` equals `1`.

## Source correspondence

- `CdCalculation.tex` (`arXiv:2011.08357v1`), lines 211, 504, 572,
  994, 1004, and 1054.

## Formalization notes

All items are documented with full source citations in `Papers/arxiv-2011.08357/README.md`
under `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2011_08357

/-! ### 1. First-order `∂_y` vs second-order `∂_y^2` in `∇^2` (line 211) -/

/-- Literal operator `∂_y - 2 ∑_{i=1}^n ∂_{i+n} ∂_i` with first-order `∂_y` printed on
line 211 of `CdCalculation.tex`. -/
noncomputable def badLaplaceOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  derivY n - ∑ i : Fin n, (2 : ℂ) • (derivX n (oddCoord₂ i) ∘ₗ derivX n (oddCoord₁ i))

theorem badLaplaceOp_def (n : ℕ) :
    badLaplaceOp n =
      derivY n - ∑ i : Fin n, (2 : ℂ) • (derivX n (oddCoord₂ i) ∘ₗ derivX n (oddCoord₁ i)) := by
  rfl

/-- At `n = 1` (satisfying the paper's standing hypothesis `n > 0`) and `w = 1 ∈ 𝒫^0(ℂ^{1|2})`,
`badLaplaceOp 1 (R^2 · 1)` has `y`-coefficient `2`, whereas `LapRRel` (line 970) requires `-2 · 1`
(whose `y`-coefficient is `0`). -/
theorem erratum_laplace_first_order_y :
    badLaplaceOp 1 (rSqOp 1 (monom 1 0 ∅)) ≠
      (2 * (1 : ℂ) * (2 * 0 + 1 - 2 * 1 + 2 * 0)) • (monom 1 0 ∅) +
        rSqOp 1 (badLaplaceOp 1 (monom 1 0 ∅)) := by
  let c₁ : Fin (2 * 1) := oddCoord₁ (0 : Fin 1)
  let c₂ : Fin (2 * 1) := oddCoord₂ (0 : Fin 1)
  have hlt : c₁ < c₂ := by
    rw [Fin.lt_def]
    simp [c₁, c₂, oddCoord₁_val, oddCoord₂_val]
  have hbad_zero : badLaplaceOp 1 (monom 1 0 ∅) = 0 := by
    rw [badLaplaceOp_def]; simp
  have hr_one : rSqOp 1 (monom 1 0 ∅) =
      monom 1 2 ∅ - (2 : ℂ) • (genX 1 c₂ * genX 1 c₁) := by
    rw [rSqOp_apply_eq_mul, rSqPoly_def, monom_zero_empty, mul_one, ← mulY_apply, genY_eq_monom,
      mulY_monom, Fin.sum_univ_one]
  have hodd_monom :
      genX 1 c₂ * genX 1 c₁ = (-1 : ℂ) • monom 1 0 ({c₁, c₂} : Finset (Fin (2 * 1))) := by
    rw [← mulX_apply, genX_eq_monom, mulX_monom]
    have hnotmem : c₂ ∉ ({c₁} : Finset (Fin (2 * 1))) := by simp [hlt.ne']
    have hcard : (({c₁} : Finset (Fin (2 * 1))).filter (· < c₂)).card = 1 := by
      rw [Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.card_singleton]
    have hins : insert c₂ ({c₁} : Finset (Fin (2 * 1))) = {c₁, c₂} := by
      ext x; simp [or_comm]
    simp [hnotmem, hcard, hins]
  have hbad_two : badLaplaceOp 1 (monom 1 2 ∅) = (2 : ℂ) • monom 1 1 ∅ := by
    rw [badLaplaceOp_def]; simp
  have hbad_odd :
      badLaplaceOp 1 (monom 1 0 ({c₁, c₂} : Finset (Fin (2 * 1)))) = (-2 : ℂ) • monom 1 0 ∅ := by
    rw [badLaplaceOp_def]
    simp only [LinearMap.sub_apply, derivY_monom, Nat.cast_zero, zero_smul, Fin.sum_univ_one,
      LinearMap.smul_apply, LinearMap.comp_apply]
    have hmem1 : c₁ ∈ ({c₁, c₂} : Finset (Fin (2 * 1))) := by simp
    have hcard1 : (({c₁, c₂} : Finset (Fin (2 * 1))).filter (· < c₁)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact lt_irrefl _
      · exact not_lt.mpr hlt.le
    have herase1 : ({c₁, c₂} : Finset (Fin (2 * 1))).erase c₁ = {c₂} := by
      rw [Finset.erase_insert (by simp [hlt.ne])]
    change 0 - (2 : ℂ) • derivX 1 c₂ (derivX 1 c₁ (monom 1 0 ({c₁, c₂} : Finset (Fin (2 * 1))))) = _
    rw [derivX_monom, ite_eq_right_iff.mpr fun h ↦ absurd hmem1 h, hcard1, pow_zero, one_smul,
      herase1, derivX_monom]
    have hcard2 : (({c₂} : Finset (Fin (2 * 1))).filter (· < c₂)).card = 0 := by
      simp
    simp [hcard2]
  rw [hr_one, map_sub, map_smul, hodd_monom, map_smul, hbad_two, hbad_odd, hbad_zero, map_zero,
    add_zero]
  intro h
  have hcoord := congrArg (fun p ↦ (superPolyBasis 1).repr p (1, ∅)) h
  rw [monom_def, monom_def] at hcoord
  simp [Module.Basis.repr_self] at hcoord

/-! ### 2. `j + 1` vs `j` nested summation indices in `S_{μ, ν, j}` (line 504) -/

/-- The literal `j + 1 = 2` nested sum
`∑_{t_0=1}^{μ_2-1} ∑_{t_1=0}^{t_0-1} ℓ_{ν_{(0)}}^{μ_2-1-t_0} ℓ_ν^{t_1}` printed on line 504 of
`CdCalculation.tex` at `j = 1`. -/
def badSymSumTwoVar (n : ℕ) (μ ν : ℕ × ℕ) : ℤ :=
  ∑ t₀ ∈ Finset.Ico 1 μ.2, ∑ t₁ ∈ Finset.range t₀,
    (ellCoeff n (nuProj ν 0) : ℤ) ^ (μ.2 - 1 - t₀) * (ellCoeff n ν : ℤ) ^ t₁

/-- At `n = 2, d = 4, j = 0, μ = (2, 2), ν = (2, 0)`, the literal `j + 1 = 2` nested sum for
`S_{μ, ν, 1}` evaluates to `1`, yielding `(ℓ_ν - ℓ_{ν_{(0)}}) · 1 = 2`, whereas
`S_{μ, ν, 0} - S_{μ, ν_{(0)}, 0} = 4`, violating `StoJ1Lemma` (line 518). -/
theorem erratum_symSum_extra_index :
    (2, 2) ∈ lambdaSub 4 2 0 ∧ (2, 0) ∈ dualLambdaSub 4 2 0 ∧
      ((ellCoeff 2 (2, 0) : ℤ) - (ellCoeff 2 (nuProj (2, 0) 0) : ℤ)) *
        badSymSumTwoVar 2 (2, 2) (2, 0) ≠
      symSumS 2 (2, 2) (2, 0) 0 - symSumS 2 (2, 2) (nuProj (2, 0) 0) 0 := by
  refine ⟨by simp, by simp, by decide⟩

/-! ### 3. Product lower limit `j = 1` vs `j = 0` in `MdScalarThm` (line 572) -/

/-- The formula of `MdScalarThm` (`CdCalculation.tex`, line 572) with the outer product starting at
`j = 1` instead of `j = 0`. -/
def badMdScalarDetProdFromOne (d n : ℕ) : ℤ :=
  (∏ j ∈ Finset.Ico 1 (min (d / 2) n),
    (vandermondeNat (2 * j) d).det *
      ∏ ν ∈ dualLambdaSub d n (j + 1),
        (2 * ((ellCoeff n ν : ℤ) - (ellCoeff n (nuProj ν j) : ℤ)))) *
    (vandermondeNat (2 * min (d / 2) n) d).det

/-- At `d = 2, n = 1`, `badMdScalarDetProdFromOne 2 1 = 1` whereas
`(matrixMdScalar 2 1).det = 4`. -/
theorem erratum_mdScalarThm_lower_limit :
    badMdScalarDetProdFromOne 2 1 ≠ (matrixMdScalar 2 1).det := by
  have hbad : badMdScalarDetProdFromOne 2 1 = 1 := by decide
  have hgood : (matrixMdScalar 2 1).det = 4 := by
    rw [det_matrixMdScalar 2 1]
    decide
  omega

/-! ### 4. Dual-basis denominator `2 λ_2 - 2n - 1` vs `2 λ_1 - 2n - 1` (line 994) -/

/-- At `n = 1, λ = (2, 1) ∈ Λ_1^*`, the literal denominator `2 λ_2 (2 λ_2 - 2n - 1)` printed on
line 994 of `CdCalculation.tex` equals `-2`, whereas the genuine scalar from `LapRRel`
(`2 λ_2 (2 λ_1 - 2n - 1)`, lines 992 and 996) equals `2`. -/
theorem erratum_dualBasis_denom_line994 :
    let n : ℕ := 1
    let lam : ℕ × ℕ := (2, 1)
    IsDualLambda n lam ∧ 1 ≤ lam.2 ∧
      (2 * (lam.2 : ℂ) * (2 * (lam.2 : ℂ) - 2 * (n : ℂ) - 1)) ≠
        2 * (lam.2 : ℂ) * (2 * (lam.1 : ℂ) - 2 * (n : ℂ) - 1) := by
  refine ⟨by rw [isDualLambda_iff]; decide, le_rfl, ?_⟩
  norm_num

/-! ### 5. Denominator factor `λ_1` vs `λ_2` in `CapEvalRecursive` (line 1004) -/

/-- At `n = 1, λ = μ = (2, 1) ∈ Λ_1^*` (`ν = η = (1, 0)`), the genuine Capelli eigenvalues satisfy
`capelliEigenvalue 1 (2, 1) (2, 1) = 1` and `capelliEigenvalue 1 (1, 0) (1, 0) = 1`, whereas the
literal right-hand side of `Proposition 5.3` (`CdCalculation.tex`, line 1004) with `λ_1` in place
of `λ_2` evaluates to `1 / 2 ≠ 1`. -/
theorem erratum_capEvalRecursive_lambda1_denom :
    let n : ℕ := 1
    let lam : ℕ × ℕ := (2, 1)
    let mu : ℕ × ℕ := (2, 1)
    IsDualLambda n lam ∧ IsDualLambda n mu ∧ 1 ≤ lam.2 ∧ 1 ≤ mu.2 ∧
      capelliEigenvalue n lam mu ≠
        (((mu.2 : ℂ) * ((mu.1 : ℂ) - ((n : ℂ) + 1 / 2))) /
          ((lam.1 : ℂ) * ((lam.1 : ℂ) - ((n : ℂ) + 1 / 2)))) *
          capelliEigenvalue n (lam.1 - 1, lam.2 - 1) (mu.1 - 1, mu.2 - 1) := by
  have hlam : IsDualLambda 1 (2, 1) := by rw [isDualLambda_iff]; decide
  have hnu : IsDualLambda 1 (1, 0) := by rw [isDualLambda_iff]; decide
  refine ⟨hlam, hlam, le_rfl, le_rfl, ?_⟩
  dsimp only
  rw [capelliEigenvalue_self hlam, capelliEigenvalue_self hnu]
  norm_num

/-! ### 6. Euler-factor typo `x + y - n - 1/n` in Eq. (5.2) (line 1054) -/

/-- At `n = 1, μ = (1, 0) ∈ Λ_1^*` (`x = μ_1 - n - 1/2 = -1/2, y = μ_2 = 0`), the Euler operator
acts on `V_μ` by `μ_1 + μ_2 = 1 = x + y + n + 1/2`, whereas the factor `x + y - n - 1/n` printed
on line 1054 of `CdCalculation.tex` evaluates to `-5/2 ≠ 1`. -/
theorem erratum_evalAsPoly_line1054 :
    let n : ℕ := 1
    let mu : ℕ × ℕ := (1, 0)
    let x : ℂ := (mu.1 : ℂ) - (n : ℂ) - 1 / 2
    let y : ℂ := (mu.2 : ℂ)
    IsDualLambda n mu ∧
      eulerOp n (irredHwVec n mu) = ((mu.1 + mu.2 : ℕ) : ℂ) • irredHwVec n mu ∧
      x + y - (n : ℂ) - 1 / (n : ℂ) ≠ ((mu.1 + mu.2 : ℕ) : ℂ) := by
  have hmu : IsDualLambda 1 (1, 0) := by rw [isDualLambda_iff]; decide
  refine ⟨hmu, eulerOp_apply_mem_irredSummand hmu.1 (irredHwVec_mem_irredSummand hmu), ?_⟩
  norm_num

end Papers.arxiv_2011_08357
