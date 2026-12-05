module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07591.GalerkinFEM

import Mathlib.Tactic.FinCases

/-!
# Section 4 Matrix & Vector Errata Counterexamples

Genuine-carrier counterexamples on the uniform `P¹` finite element matrices and vectors on `[0, 1]`
verifying two typographical discrepancies in Section 4 of `arXiv:2012.07591v1`:

1. **Advection matrix `K` subdiagonal and interior diagonal signs (`template.tex`, lines 506–514)**:
   - The true entry `K_{i,j} = ∫₀¹ y φ_i(y) φ'_j(y) dy` (`femAdvectionMatrix n i j`) has subdiagonal
     `K_{i,i-1} = -(2k + 3 y_{i-1}) / 6` (`i ≥ 1`) and interior diagonal
     `K_{i,i} = (4k + 3(y_{i-1} - y_{i+1})) / 6` (`1 ≤ i ≤ n`), whereas the displayed matrix in
     Section 4 prints `-(2k - 3 y_{i-1}) / 6` on the subdiagonal and
     `(4k - 3(y_{i-1} + y_{i+1})) / 6` on the interior diagonal.
   - When `N = 2` (`n = 0`), `y_{N-2} = y₀ = 0`, so the `2 × 2` matrices coincide
     (`femAdvectionMatrix_zero_eq_displayed`). For every mesh with `N = n + 2 ≥ 3` (`n ≥ 1`),
     `y_n = n / (n + 1) > 0`, so `femAdvectionMatrix n ≠ displayedAdvectionMatrix n`
     (`femAdvectionMatrix_ne_displayedAdvectionMatrix`), with concrete `n = 1` (`N = 3`)
     counterexample `femAdvectionMatrix 1 2 1 = -5 / 12 ≠ 1 / 12 = displayedAdvectionMatrix 1 2 1`
     and failure of the discrete integration-by-parts identity `K + Kᵀ = e_{n+1}e_{n+1}ᵀ - M`
     (`displayedAdvectionMatrix_fails_integration_by_parts`).
2. **Explicit semi-discrete ODE inflow vector index in Eq. `\eqref{a49}`**:
   - Multiplying `\eqref{a48}` on the left by `M⁻¹` yields the inflow source term
     `(Bi / h(τ)) (b(τ)/m₀ - H α₀(τ)) M⁻¹ e₀` (`e₀ = Pi.single 0 1`), whereas Eq. `\eqref{a49}`
     prints `M⁻¹ e₁` (`e₁ = Pi.single 1 1`).
   - We prove `inv_femMassMatrix_mulVec_single_zero_ne_one` for every `n : ℕ` (`N = n + 2 ≥ 2`) and
     compute the explicit `n = 0` (`2 × 2`) action `M⁻¹ e₀ = (4, -2)ᵀ ≠ (-2, 4)ᵀ = M⁻¹ e₁`.

## Main declarations
- `Papers.arxiv_2012_07591.displayedAdvectionMatrix`
- `Papers.arxiv_2012_07591.femAdvectionMatrix_zero_eq_displayed`
- `Papers.arxiv_2012_07591.femAdvectionMatrix_ne_displayedAdvectionMatrix`
- `Papers.arxiv_2012_07591.femAdvectionMatrix_at_two_two_one`
- `Papers.arxiv_2012_07591.displayedAdvectionMatrix_at_two_two_one`
- `Papers.arxiv_2012_07591.displayedAdvectionMatrix_fails_integration_by_parts`
- `Papers.arxiv_2012_07591.inv_femMassMatrix_mulVec_single_zero_ne_one`
- `Papers.arxiv_2012_07591.femMassMatrix_zero_inv_e0`
- `Papers.arxiv_2012_07591.femMassMatrix_zero_inv_e1`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

/-! ### 1. Displayed Advection Matrix `K` in Section 4 vs. Exact Integral `K_{i,j}` -/

/-- The `(n + 2) × (n + 2)` advection matrix printed in Section 4 of `arXiv:2012.07591v1`
(`template.tex`, lines 506–514), which prints `-(2k - 3 y_{i-1}) / 6` on the subdiagonal and
`(4k - 3(y_{i-1} + y_{i+1})) / 6` on the interior diagonal in place of the true integral entries
`femAdvectionMatrix n i j = ∫₀¹ y φ_i(y) φ'_j(y) dy`. -/
def displayedAdvectionMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then
        (2 * meshStep n - 3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6
      else if j.val = 1 then
        -((2 * meshStep n -
          3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6)
      else 0
    else if i.val = n + 1 then
      if j.val = n then
        -((2 * meshStep n - 3 * unitUniformGrid n ⟨n, by omega⟩) / 6)
      else if j.val = n + 1 then
        (2 * meshStep n - 3 * unitUniformGrid n ⟨n, by omega⟩) / 6
      else 0
    else
      if j.val + 1 = i.val then
        -((2 * meshStep n -
          3 * unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) / 6)
      else if j.val = i.val then
        (4 * meshStep n - 3 * (
          unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ +
          unitUniformGrid n
            ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩)) / 6
      else if j.val = i.val + 1 then
        -((2 * meshStep n - 3 * unitUniformGrid n
          ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) / 6)
      else 0

/-- Definitional expansion of `displayedAdvectionMatrix`. -/
theorem displayedAdvectionMatrix_def (n : ℕ) :
    displayedAdvectionMatrix n =
      Matrix.of (fun i j ↦
        if i.val = 0 then
          if j.val = 0 then
            (2 * meshStep n -
              3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6
          else if j.val = 1 then
            -((2 * meshStep n -
              3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6)
          else 0
        else if i.val = n + 1 then
          if j.val = n then
            -((2 * meshStep n - 3 * unitUniformGrid n ⟨n, by omega⟩) / 6)
          else if j.val = n + 1 then
            (2 * meshStep n - 3 * unitUniformGrid n ⟨n, by omega⟩) / 6
          else 0
        else
          if j.val + 1 = i.val then
            -((2 * meshStep n -
              3 * unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) / 6)
          else if j.val = i.val then
            (4 * meshStep n - 3 * (
              unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ +
              unitUniformGrid n
                ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩)) / 6
          else if j.val = i.val + 1 then
            -((2 * meshStep n - 3 * unitUniformGrid n
              ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) / 6)
          else 0) :=
  rfl

/-- For the coarsest 2-node mesh (`N = 2`, `n = 0`), `y_{N-2} = y₀ = 0`, so the printed `2 × 2`
matrix happens to coincide entrywise with `femAdvectionMatrix 0`. -/
theorem femAdvectionMatrix_zero_eq_displayed :
    femAdvectionMatrix 0 = displayedAdvectionMatrix 0 := by
  ext i j
  rw [femAdvectionMatrix_entry]
  simp only [displayedAdvectionMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [meshStep_apply]

/-- Exact value of the true subdiagonal entry `femAdvectionMatrix 1 2 1 = -5 / 12`
for `N = 3` (`n = 1`, step `k = 1 / 2`, node `y₁ = 1 / 2`). -/
theorem femAdvectionMatrix_at_two_two_one :
    femAdvectionMatrix 1 2 1 = -(5 / 12 : ℝ) := by
  rw [femAdvectionMatrix_entry]
  simp only [Fin.val_two, Fin.val_one, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [unitUniformGrid_eq_mul_meshStep, meshStep_apply]
  norm_num

/-- Exact value of the printed subdiagonal entry `displayedAdvectionMatrix 1 2 1 = 1 / 12`
for `N = 3` (`n = 1`), differing in sign on `3 y₁` (`+3/2` vs `-3/2` inside the numerator). -/
theorem displayedAdvectionMatrix_at_two_two_one :
    displayedAdvectionMatrix 1 2 1 = (1 / 12 : ℝ) := by
  simp only [displayedAdvectionMatrix, Matrix.of_apply, Fin.val_two, Fin.val_one,
    OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [unitUniformGrid_eq_mul_meshStep, meshStep_apply]
  norm_num

/-- For every mesh with `N = n + 2 ≥ 3` (`n ≥ 1`), the true advection matrix
`femAdvectionMatrix n` differs from `displayedAdvectionMatrix n` at the bottom-right entry
`(n + 1, n + 1)`. -/
theorem femAdvectionMatrix_ne_displayedAdvectionMatrix {n : ℕ} (hn : 1 ≤ n) :
    femAdvectionMatrix n ≠ displayedAdvectionMatrix n := by
  intro hEq
  have hent := congrFun (congrFun hEq (Fin.last (n + 1))) (Fin.last (n + 1))
  rw [femAdvectionMatrix_entry] at hent
  simp only [displayedAdvectionMatrix, Matrix.of_apply, Fin.val_last, Nat.succ_ne_zero,
    ↓reduceIte] at hent
  have hne : ¬ (n + 1 = n) := Nat.succ_ne_self n
  simp only [hne, ↓reduceIte] at hent
  have hypos : 0 < unitUniformGrid n ⟨n, by omega⟩ := by
    rw [unitUniformGrid_eq_mul_meshStep]
    exact mul_pos (Nat.cast_pos.mpr hn) (meshStep_pos n)
  linarith

/-- The printed matrix `displayedAdvectionMatrix n` violates the discrete integration-by-parts
identity `K_{i,j} + K_{j,i} = δ_{i,n+1} δ_{j,n+1} - M_{i,j}` for every `n ≥ 1` (`N ≥ 3`)
at `(i, j) = (n + 1, n + 1)`. -/
theorem displayedAdvectionMatrix_fails_integration_by_parts {n : ℕ} (hn : 1 ≤ n) :
    displayedAdvectionMatrix n (Fin.last (n + 1)) (Fin.last (n + 1)) +
      displayedAdvectionMatrix n (Fin.last (n + 1)) (Fin.last (n + 1)) ≠
    (1 : ℝ) - femMassMatrix n (Fin.last (n + 1)) (Fin.last (n + 1)) := by
  have htrue := femAdvectionMatrix_add_transpose n (Fin.last (n + 1)) (Fin.last (n + 1))
  simp only [and_self, ↓reduceIte] at htrue
  rw [← htrue, femAdvectionMatrix_entry]
  simp only [displayedAdvectionMatrix, Matrix.of_apply, Fin.val_last, Nat.succ_ne_zero,
    ↓reduceIte]
  have hne : ¬ (n + 1 = n) := Nat.succ_ne_self n
  simp only [hne, ↓reduceIte]
  have hypos : 0 < unitUniformGrid n ⟨n, by omega⟩ := by
    rw [unitUniformGrid_eq_mul_meshStep]
    exact mul_pos (Nat.cast_pos.mpr hn) (meshStep_pos n)
  linarith

/-! ### 2. Explicit Semi-Discrete ODE Inflow Vector Index in Eq. `\eqref{a49}` -/

/-- For every uniform mesh `N = n + 2 ≥ 2` (`n : ℕ`), multiplying the unit basis vectors
`e₀ = Pi.single 0 1` and `e₁ = Pi.single 1 1` by `(femMassMatrix n)⁻¹` produces distinct vectors,
since `femMassMatrix n` is invertible and `e₀ ≠ e₁` in `ℝ^(n + 2)`. -/
theorem inv_femMassMatrix_mulVec_single_zero_ne_one (n : ℕ) :
    Matrix.mulVec (femMassMatrix n)⁻¹ (Pi.single 0 1 : Fin (n + 2) → ℝ) ≠
      Matrix.mulVec (femMassMatrix n)⁻¹ (Pi.single 1 1 : Fin (n + 2) → ℝ) := by
  intro hEq
  have hdet : IsUnit (femMassMatrix n).det := Ne.isUnit (det_femMassMatrix_ne_zero n)
  have hmul := congrArg (fun v ↦ Matrix.mulVec (femMassMatrix n) v) hEq
  rw [Matrix.mulVec_mulVec _ (femMassMatrix n) (femMassMatrix n)⁻¹,
    Matrix.mulVec_mulVec _ (femMassMatrix n) (femMassMatrix n)⁻¹,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  have h0 := congr_fun hmul 0
  have hne : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  simp [hne] at h0

private lemma femMassMatrix_zero_mulVec (v : Fin 2 → ℝ) :
    Matrix.mulVec (femMassMatrix 0) v = ![v 0 / 3 + v 1 / 6, v 0 / 6 + v 1 / 3] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, femMassMatrix_entry]
  fin_cases i <;>
    simp [meshStep_apply] <;>
    ring

/-- Explicit action of `(femMassMatrix 0)⁻¹` on `e₀ = (1, 0)ᵀ`
(`(femMassMatrix 0)⁻¹ *ᵥ e₀ = (4, -2)ᵀ`), showing how the Robin inflow source at `y = 0`
enters node `0` with weight `4` and node `1` with weight `-2`. -/
theorem femMassMatrix_zero_inv_e0 :
    Matrix.mulVec (femMassMatrix 0)⁻¹ (Pi.single 0 1 : Fin 2 → ℝ) = ![4, -2] := by
  have hdet : IsUnit (femMassMatrix 0).det := Ne.isUnit (det_femMassMatrix_ne_zero 0)
  have hv : Matrix.mulVec (femMassMatrix 0) ![4, -2] = (Pi.single 0 1 : Fin 2 → ℝ) := by
    rw [femMassMatrix_zero_mulVec, funext_iff, Fin.forall_fin_two]
    simp
    norm_num
  have hmul := congrArg (fun u ↦ Matrix.mulVec (femMassMatrix 0)⁻¹ u) hv
  rw [Matrix.mulVec_mulVec _ (femMassMatrix 0)⁻¹ (femMassMatrix 0),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
  exact hmul.symm

/-- Explicit action of `(femMassMatrix 0)⁻¹` on `e₁ = (0, 1)ᵀ`
(`(femMassMatrix 0)⁻¹ *ᵥ e₁ = (-2, 4)ᵀ`), showing that Eq. `\eqref{a49}`'s printed
`M⁻¹ e₁` swaps the weights `(4, -2)ᵀ` and `(-2, 4)ᵀ`. -/
theorem femMassMatrix_zero_inv_e1 :
    Matrix.mulVec (femMassMatrix 0)⁻¹ (Pi.single 1 1 : Fin 2 → ℝ) = ![-2, 4] := by
  have hdet : IsUnit (femMassMatrix 0).det := Ne.isUnit (det_femMassMatrix_ne_zero 0)
  have hv : Matrix.mulVec (femMassMatrix 0) ![-2, 4] = (Pi.single 1 1 : Fin 2 → ℝ) := by
    rw [femMassMatrix_zero_mulVec, funext_iff, Fin.forall_fin_two]
    simp
    norm_num
  have hmul := congrArg (fun u ↦ Matrix.mulVec (femMassMatrix 0)⁻¹ u) hv
  rw [Matrix.mulVec_mulVec _ (femMassMatrix 0)⁻¹ (femMassMatrix 0),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
  exact hmul.symm

end Papers.arxiv_2012_07591
end
