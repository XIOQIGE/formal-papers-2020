module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.Vandermonde
public import Papers.arxiv_2003_09215.JacobiTrudiLGV
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Jacobi Bialternant Formula via LGV (`arXiv:2003.09215`)

Formalization of Section 3 Main Theorem (lines 175–219) of Rui Xiong, *Schur Polynomials through
Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`), proving Jacobi's
bialternant formula
`S_λ = det(x_i^{λ_j + n - j}) / det(x_i^{n - j})`
by combining Steps 1, 2, and 3 via the antidiagonal cut formula and the LGV lemma.

## Main declarations

1. **Step 3 single-path evaluation (`lines 209–211`, Equation `(4)`)**:
   * `latticePathWeightSum_stepThree_entry`: `e(a''_i, b_j) = x_{n - i}^{λ_{n - 1 - j} + j - i}`
     when `x_k = 0` for `k ≥ n + 1` and `i ≤ j` (`0` for `j < i`).
   * `det_stepThreeMatrix_eq_det_beta`: reversing both row and column indices yields Equation `(4)`:
     `det(e(a''_i, b_j)) = det(x_i^{λ_j + n - j})`.
2. **Step 2 matrix factorization (`lines 193–200`, Equation `(2)`)**:
   * `stepTwoMatrix_mul_stepOneMatrix_eq_stepThreeMatrix`: cutting each path from
     `a''_i = (1, n - i)` to `b_j = (j + 1 + λ_{n - 1 - j}, n)` along `u + v = n + 1` gives
     `e(a''_i, b_j) = ∑_{k=0}^{n-1} e(a''_i, a'_k) * e(a'_k, b_j)`, so
     `det(e(a''_i, b_j)) = det(e(a''_i, a'_j)) * det(e(a'_i, b_j))`.
3. **Section 3 Main Theorem (`lines 175–177`, division-free, field-quotient, and `TauCeti` forms)**:
   * `diagramSchurPoly_mul_vandermonde_eq_det`:
     `S_μ(x) * det(x_i^{n - j}) = det(x_i^{μ.rowLen j + n - 1 - j})` over every `[CommRing R]`.
   * `diagramSchurPoly_eq_det_div_vandermonde`:
     `S_μ(x) = det(x_i^{μ.rowLen j + n - 1 - j}) / det(x_i^{n - j})` over every `[Field K]` for
     pairwise distinct nodes `x : Fin n → K`.
   * `diagramSchurPoly_mul_alternant_from_lgv`: equivalence with
     `TauCeti.diagramSchurPoly_mul_alternant` via column reversal (`Fin.revPerm`).

## Source correspondence

* Section 3 (Equation `(1)`, lines 179–192): `det_latticePathWeightSum_mainWeight_step1Source_eq`
  (imported from `JacobiTrudiLGV.lean`).
* Section 3 (Equation `(2)`, lines 193–196): `stepTwoMatrix_mul_stepOneMatrix_eq_stepThreeMatrix`,
  `det_stepThreeMatrix_eq_mul`.
* Section 3 (Equation `(3)`, lines 197–200): `det_stepTwoMatrix_eq_det_vandermonde` (imported from
  `Vandermonde.lean`).
* Section 3 (Equation `(4)`, lines 209–211): `latticePathWeightSum_stepThree_entry`,
  `det_stepThreeMatrix_eq_det_beta`.
* Section 3 (Main Theorem, lines 175–177): `diagramSchurPoly_mul_vandermonde_eq_det`,
  `diagramSchurPoly_eq_det_div_vandermonde`, `diagramSchurPoly_mul_alternant_from_lgv`.

## Formalization Notes

* Section 3 Step 1 (line 191) states weight coincidence on `{(i, j) : i + j ≥ n}` instead of
  `{(i, j) : i + j ≥ n + 1}` (already recorded in `JacobiTrudiLGV.lean` and `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

section StepThreeAndBialternant

/-- **Step 3 single-path formula (`line 209`)**: for `x : ℤ → R` with `x_k = 0` for `k ≥ n + 1`,
the path sum `e(a''_i, b_j)` from `a''_i = (1, n - i)` to `b_j = (j + 1 + λ_{n - 1 - j}, n)`
equals `x_{n - i}^{j + λ_{n - 1 - j}}`. -/
theorem latticePathWeightSum_stepThree_entry {R : Type*} [CommRing R] (x : ℤ → R) (n : ℕ)
    (μ : YoungDiagram) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) (i j : Fin n) :
    latticePathWeightSum (mainWeight x) (stepTwoSource n i) (jtTarget n μ j) =
      x ((n : ℤ) - i) ^ ((j : ℕ) + μ.rowLen (n - 1 - (j : ℕ))) := by
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  have h1 : stepTwoSource n i = (1, (n : ℤ) - i) := rfl
  have h2 : jtTarget n μ j =
      ((((j : ℕ) + μ.rowLen (n - 1 - (j : ℕ)) : ℕ) : ℤ) + 1, (n : ℤ)) := by
    change ((j : ℤ) + 1 + (μ.rowLen (n - 1 - (j : ℕ)) : ℤ), (n : ℤ)) = _
    push_cast
    ring_nf
  rw [h1, h2, latticePathWeightSum_mainWeight_one_t_nat_eq_pow x _ (by omega) hx]

/-- **Step 3 determinant (`line 210`, Equation `(4)`)**: reversing both row and column order via
`Fin.revPerm` gives `det(e(a''_i, b_j)) = det(x_{i + 1}^{μ.rowLen j + n - 1 - j})`. -/
theorem det_stepThreeMatrix_eq_det_beta {R : Type*} [CommRing R] (x : ℤ → R) (n : ℕ)
    (μ : YoungDiagram) (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (jtTarget n μ j)).det =
      (Matrix.of fun i j : Fin n ↦
        x ((i : ℤ) + 1) ^ (μ.rowLen j + (n - 1 - (j : ℕ)))).det := by
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j : Fin n ↦
      latticePathWeightSum (mainWeight x) (stepTwoSource n i) (jtTarget n μ j)
  have hsub : M.submatrix Fin.revPerm Fin.revPerm =
      Matrix.of fun i j : Fin n ↦
        x ((i : ℤ) + 1) ^ (μ.rowLen j + (n - 1 - (j : ℕ))) := by
    ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply,
      latticePathWeightSum_stepThree_entry x n μ hx, Fin.revPerm_apply, Fin.val_rev]
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    have hidx : (n : ℤ) - ((n - ((i : ℕ) + 1) : ℕ) : ℤ) = (i : ℤ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hj_rev : n - 1 - (n - ((j : ℕ) + 1)) = (j : ℕ) := by omega
    have hsub_j : n - ((j : ℕ) + 1) = n - 1 - (j : ℕ) := by omega
    rw [hidx, hj_rev, hsub_j, add_comm (n - 1 - (j : ℕ))]
  rw [← hsub, Matrix.det_submatrix_equiv_self]

/-- **Step 2 matrix factorization (`lines 193–196`, Equation `(2)`)**:
cutting every path from `a''_i = (1, n - i)` to `b_j = (j + 1 + λ_{n - 1 - j}, n)` along the
antidiagonal `u + v = n + 1` gives `e(a''_i, b_j) = ∑_k e(a''_i, a'_k) * e(a'_k, b_j)`. -/
theorem stepTwoMatrix_mul_stepOneMatrix_eq_stepThreeMatrix {R : Type*} [CommRing R] (x : ℤ → R)
    (n : ℕ) (μ : YoungDiagram) :
    (Matrix.of fun i k : Fin n ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (step1Source n k)) *
      (Matrix.of fun k j : Fin n ↦
        latticePathWeightSum (mainWeight x) (step1Source n k) (jtTarget n μ j)) =
      Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (jtTarget n μ j) := by
  ext i j
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hs₂ : stepTwoSource n i = (1, (n : ℤ) - i) := rfl
  have hjt : jtTarget n μ j = ((j : ℤ) + 1 + (μ.rowLen (n - 1 - (j : ℕ)) : ℤ), (n : ℤ)) := rfl
  have hdu : (stepTwoSource n i).1 + (stepTwoSource n i).2 ≤ (n : ℤ) + 1 := by
    rw [hs₂]; omega
  have hdv : (n : ℤ) + 1 ≤ (jtTarget n μ j).1 + (jtTarget n μ j).2 := by
    rw [hjt]; omega
  rw [latticePathWeightSum_eq_sum_cut_antidiag (mainWeight x) (stepTwoSource n i)
    (jtTarget n μ j) hdu hdv]
  have hsub_cut :
      ∑ c ∈ Finset.Icc (stepTwoSource n i).1 (jtTarget n μ j).1,
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
          latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) =
      ∑ c ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
          latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) := by
    let Mmax : ℤ := max (n : ℤ) (jtTarget n μ j).1
    have h1 :
        ∑ c ∈ Finset.Icc (stepTwoSource n i).1 (jtTarget n μ j).1,
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) =
        ∑ c ∈ Finset.Icc (1 : ℤ) Mmax,
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) := by
      refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hc ⊢
        rw [hs₂] at hc
        exact ⟨hc.1, le_trans hc.2 (le_max_right _ _)⟩
      · simp only [Finset.mem_Icc] at hc hnot
        rw [hs₂] at hnot
        have hzero :
            latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) = 0 := by
          apply latticePathWeightSum_eq_zero_of_fst_lt (mainWeight x)
          dsimp only
          omega
        rw [hzero, mul_zero]
    have h2 :
        ∑ c ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) =
        ∑ c ∈ Finset.Icc (1 : ℤ) Mmax,
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (mainWeight x) (c, (n : ℤ) + 1 - c) (jtTarget n μ j) := by
      refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hc ⊢
        exact ⟨hc.1, le_trans hc.2 (le_max_left _ _)⟩
      · simp only [Finset.mem_Icc] at hc hnot
        have hzero :
            latticePathWeightSum (mainWeight x) (stepTwoSource n i) (c, (n : ℤ) + 1 - c) = 0 := by
          apply latticePathWeightSum_eq_zero_of_snd_lt
          rw [hs₂]
          omega
        rw [hzero, zero_mul]
    exact h1.trans h2.symm
  rw [hsub_cut]
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro k _
    have hk : (k : ℕ) < n := k.isLt
    simp only [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by omega)
  · intro c hc
    simp only [Finset.mem_Icc] at hc
    refine ⟨⟨(c - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro k _
    have hpt : ((k : ℤ) + 1, (n : ℤ) + 1 - ((k : ℤ) + 1)) = step1Source n k := by
      change ((k : ℤ) + 1, (n : ℤ) + 1 - ((k : ℤ) + 1)) = ((k : ℤ) + 1, (n : ℤ) - (k : ℕ))
      exact Prod.ext rfl (by ring)
    rw [hpt]

/-- **Section 3 Main Theorem (division-free bialternant form, `lines 175–177`)**:
for any `n : ℕ`, any Young diagram `μ` with `μ.colLen 0 ≤ n`, and any `x : ℤ → R` with
`x k = 0` for `k ≥ n + 1`, writing `v i = x ((i : ℤ) + 1)`,
`S_μ(v) * det(v_i^{n - 1 - j}) = det(v_i^{μ.rowLen j + n - 1 - j})`. -/
theorem diagramSchurPoly_mul_vandermonde_eq_det {R : Type*} [CommRing R] (x : ℤ → R)
    (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    let v : Fin n → R := fun i ↦ x ((i : ℤ) + 1)
    MvPolynomial.aeval v (TauCeti.diagramSchurPoly n R μ) *
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
      (Matrix.of fun i j : Fin n ↦ v i ^ (μ.rowLen j + (n - 1 - (j : ℕ)))).det := by
  intro v
  have h1 := det_latticePathWeightSum_mainWeight_step1Source_eq x n μ hμ hx
  have h2 := congrArg Matrix.det (stepTwoMatrix_mul_stepOneMatrix_eq_stepThreeMatrix x n μ)
  rw [Matrix.det_mul] at h2
  have h3 :
      (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (step1Source n j)).det =
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det :=
    (det_stepTwoMatrix_eq_det_vandermonde x hx).2
  have h4 := det_stepThreeMatrix_eq_det_beta x n μ hx
  calc
    MvPolynomial.aeval v (TauCeti.diagramSchurPoly n R μ) *
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det
        = (Matrix.of fun i j : Fin n ↦
            latticePathWeightSum (mainWeight x) (step1Source n i) (jtTarget n μ j)).det *
          (Matrix.of fun i j : Fin n ↦
            latticePathWeightSum (mainWeight x) (stepTwoSource n i) (step1Source n j)).det := by
          rw [h1, h3]
    _ = (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (step1Source n j)).det *
        (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x) (step1Source n i) (jtTarget n μ j)).det := by
          ring
    _ = (Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight x) (stepTwoSource n i) (jtTarget n μ j)).det := h2
    _ = (Matrix.of fun i j : Fin n ↦ v i ^ (μ.rowLen j + (n - 1 - (j : ℕ)))).det := h4

/-- **Section 3 Main Theorem (field-quotient bialternant form, `lines 175–177`)**:
over a field `K`, for pairwise distinct nodes `v : Fin n → K` and `μ.colLen 0 ≤ n`,
`S_μ(v) = det(v_i^{μ.rowLen j + n - 1 - j}) / det(v_i^{n - 1 - j})`. -/
theorem diagramSchurPoly_eq_det_div_vandermonde {K : Type*} [Field K] {n : ℕ}
    (v : Fin n → K) (hv : Function.Injective v) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.aeval v (TauCeti.diagramSchurPoly n K μ) =
      (Matrix.of fun i j : Fin n ↦ v i ^ (μ.rowLen j + (n - 1 - (j : ℕ)))).det /
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det := by
  let x : ℤ → K := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then v ⟨(k - 1).toNat, by omega⟩ else 0
  have hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0 := by
    intro k hk
    dsimp [x]
    simp [show ¬ (1 ≤ k ∧ k ≤ (n : ℤ)) by omega]
  have hv_eq : (fun i : Fin n ↦ x ((i : ℤ) + 1)) = v := by
    ext i
    have hi : (i : ℕ) < n := i.isLt
    dsimp only [x]
    rw [dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ))]
    congr 1
    ext
    dsimp
    omega
  have hmul := diagramSchurPoly_mul_vandermonde_eq_det x n μ hμ hx
  dsimp only at hmul
  simp_rw [congrFun hv_eq] at hmul
  have hvand :
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) :=
    det_vandermonde_lgv v
  have hne : (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det ≠ 0 := by
    rw [hvand]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun h ↦ hj.ne (hv h)
  rw [← hmul, mul_div_cancel_right₀ _ hne]

/-- **Bridge to `TauCeti.diagramSchurPoly_mul_alternant`**:
column reversal (`Fin.revPerm`) identifies `diagramSchurPoly_mul_vandermonde_eq_det` with the
evaluated `TauCeti` bialternant identity `s_μ(v) * a_δ(v) = a_{μ+δ}(v)`. -/
theorem diagramSchurPoly_mul_alternant_from_lgv {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.aeval v (TauCeti.diagramSchurPoly n R μ *
        TauCeti.alternant (Fin n) R (fun j ↦ n - 1 - (j : ℕ))) =
      MvPolynomial.aeval v
        (TauCeti.alternant (Fin n) R (fun j ↦ μ.rowLen j + (n - 1 - (j : ℕ)))) := by
  let x : ℤ → R := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then v ⟨(k - 1).toNat, by omega⟩ else 0
  have hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0 := by
    intro k hk
    dsimp [x]
    simp [show ¬ (1 ≤ k ∧ k ≤ (n : ℤ)) by omega]
  have hv_eq : (fun i : Fin n ↦ x ((i : ℤ) + 1)) = v := by
    ext i
    have hi : (i : ℕ) < n := i.isLt
    dsimp only [x]
    rw [dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ))]
    congr 1
    ext
    dsimp
    omega
  have hmul := diagramSchurPoly_mul_vandermonde_eq_det x n μ hμ hx
  dsimp only at hmul
  simp_rw [congrFun hv_eq] at hmul
  have halt1 :
      MvPolynomial.aeval v (TauCeti.alternant (Fin n) R (fun j ↦ n - 1 - (j : ℕ))) =
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det := by
    rw [TauCeti.alternant_def, AlgHom.map_det]
    congr 1
    ext i j
    simp
  have halt2 :
      MvPolynomial.aeval v
          (TauCeti.alternant (Fin n) R (fun j ↦ μ.rowLen j + (n - 1 - (j : ℕ)))) =
        (Matrix.of fun i j : Fin n ↦ v i ^ (μ.rowLen j + (n - 1 - (j : ℕ)))).det := by
    rw [TauCeti.alternant_def, AlgHom.map_det]
    congr 1
    ext i j
    simp
  rw [map_mul, halt1, halt2]
  exact hmul

/-- Concrete non-vacuity witness on `Fin 2` over `ℚ` for `diagramSchurPoly_eq_det_div_vandermonde`
at `μ = (2, 1)` and `v = ![2, 1]`, giving `s_{(2, 1)}(2, 1) = 6 / 1 = 6 ≠ 0`. -/
theorem bialternantLGV_witness_fin_two :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    let v : Fin 2 → ℚ := ![2, 1]
    MvPolynomial.aeval v (TauCeti.diagramSchurPoly 2 ℚ μ) =
        (Matrix.of fun i j : Fin 2 ↦ v i ^ (μ.rowLen j + (2 - 1 - (j : ℕ)))).det /
          (Matrix.of fun i j : Fin 2 ↦ v i ^ (2 - 1 - (j : ℕ))).det ∧
      MvPolynomial.aeval v (TauCeti.diagramSchurPoly 2 ℚ μ) = 6 := by
  intro μ v
  have hμ : μ.colLen 0 ≤ 2 := by
    have hlen : μ.rowLens.length = 2 := YoungDiagram.rowLens_length_ofRowLens (by decide)
    rw [YoungDiagram.length_rowLens] at hlen
    exact hlen.le
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (change (2 : ℚ) = 1 at h; norm_num at h) |
        (change (1 : ℚ) = 2 at h; norm_num at h)
  have hdiv := diagramSchurPoly_eq_det_div_vandermonde v hv μ hμ
  have hr0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
  have hval :
      (Matrix.of fun i j : Fin 2 ↦ v i ^ (μ.rowLen j + (2 - 1 - (j : ℕ)))).det /
        (Matrix.of fun i j : Fin 2 ↦ v i ^ (2 - 1 - (j : ℕ))).det = 6 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1]
    change ((2 : ℚ) ^ (2 + (2 - 1 - 0)) * (1 : ℚ) ^ (1 + (2 - 1 - 1)) -
        (2 : ℚ) ^ (1 + (2 - 1 - 1)) * (1 : ℚ) ^ (2 + (2 - 1 - 0))) /
      ((2 : ℚ) ^ (2 - 1 - 0) * (1 : ℚ) ^ (2 - 1 - 1) -
        (2 : ℚ) ^ (2 - 1 - 1) * (1 : ℚ) ^ (2 - 1 - 0)) = 6
    norm_num
  exact ⟨hdiv, hdiv.trans hval⟩

end StepThreeAndBialternant

end Papers.arxiv_2003_09215
