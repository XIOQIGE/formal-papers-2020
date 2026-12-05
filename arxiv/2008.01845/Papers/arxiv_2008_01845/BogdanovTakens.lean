module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell,
   "M-current Induced Bogdanov-Takens Bifurcation and Switching of Neuron Excitability Class",
   arXiv:2008.01845 (v1), https://arxiv.org/abs/2008.01845. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2008_01845.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bogdanov–Takens Bifurcation Analysis for Conductance-Based Neuron Models

Formalizes Section 3 (Theorem 3.1 and Remark 3.1) of `arXiv:2008.01845v1`
(`AC_II__R1.tex`, lines 352–495).

## Main declarations

- `arrowMatrix`, `delta1`, `delta2`, `det_arrowMatrix_sub_smul`, `charpoly_arrowMatrix`:
  block arrowhead matrix structure, Schur complement factorization, and exact characteristic
  polynomial identity.
- `charpoly_arrowMatrix_eval_zero`, `charpoly_arrowMatrix_deriv_eval_zero`,
  `charpoly_arrowMatrix_deriv2_eval_zero`, `rootMultiplicity_zero_pos_iff`,
  `two_le_rootMultiplicity_zero_iff`, `rootMultiplicity_zero_eq_two_iff`:
  root multiplicity characterizations of the zero eigenvalue.
- `q0Arrow`, `q1Arrow`, `p1Arrow`, `p0Arrow`, `arrowMatrix_mulVec_eq_zero_iff`,
  `arrowMatrix_mulVec_eq_q0_iff`, `arrowMatrix_transpose_mulVec_eq_zero_iff`,
  `arrowMatrix_transpose_mulVec_eq_p1_iff`, `finrank_ker_arrowMatrix_eq_one_iff`,
  `exists_isJordanQuadruple_arrowMatrix_iff`: geometric multiplicity and length-2 Jordan chains.
- `exists_biorthogonal_jordanQuadruple_arrowMatrix_iff`,
  `isJordanQuadruple_isBiorthogonal_symmetry`,
  `unique_biorthogonal_jordanQuadruple_of_fixed_coords`:
  existence, two-parameter non-uniqueness, and normalization uniqueness for Remark 3.1.
- `ConductanceModel.jacobianMatrix_equilibriumState`,
  `ConductanceModel.deriv_I_inf_eq_btConA1_alther`,
  `ConductanceModel.two_le_rootMultiplicity_and_finrank_ker_iff`,
  `ConductanceModel.theorem_BTpoint`, `ConductanceModel.btNonDegeneracy_of_unique`:
  Jacobian at equilibrium, repaired Theorem 3.1, and automatic non-degeneracy for
  3-dimensional (`Unique ι`) models with `a₁₁ < 0`.

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 3 (Theorem 3.1, Eqs. (6)–(16), and Remark 3.1).

## Formalization notes

In `arXiv:2008.01845v1`, Theorem 3.1 omits the non-degeneracy condition `btNonDegeneracy`
(`Δ₂''(0) ≠ 0`) needed to rule out algebraic multiplicity `≥ 3` of the zero eigenvalue, and
Remark 3.1 states that biorthogonality uniquely determines `(q₀, q₁, p₀, p₁)`, whereas it leaves
a two-parameter symmetry `(c, d) ∈ ℝˣ × ℝ`. See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2008_01845

open scoped Matrix Polynomial

universe u

public section

/-! ### Part 1: Arrowhead Matrix & Schur Complement Algebra -/

/-- General real arrowhead matrix on `StateIdx ι = Unit ⊕ Option ι` with scalar top-left entry
`a11`, top row `u`, left column `v`, and diagonal bottom-right block `-diag(d)`. -/
def arrowMatrix {ι : Type u} [DecidableEq ι] (a11 : ℝ) (u v d : Option ι → ℝ) :
    Matrix (StateIdx ι) (StateIdx ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a11) (Matrix.of fun _ k ↦ u k)
    (Matrix.of fun k _ ↦ v k) (Matrix.diagonal fun k ↦ -d k)

lemma arrowMatrix_def {ι : Type u} [DecidableEq ι] (a11 : ℝ) (u v d : Option ι → ℝ) :
    arrowMatrix a11 u v d =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ a11) (Matrix.of fun _ k ↦ u k)
        (Matrix.of fun k _ ↦ v k) (Matrix.diagonal fun k ↦ -d k) := by rfl

/-- First Schur factor `Δ₁(λ) = (-1)^{|Option ι|} ∏_k (λ + d_k)`. -/
def delta1 {ι : Type u} [Fintype ι] (d : Option ι → ℝ) (lam : ℝ) : ℝ :=
  (-1 : ℝ) ^ Fintype.card (Option ι) * ∏ k : Option ι, (lam + d k)

lemma delta1_def {ι : Type u} [Fintype ι] (d : Option ι → ℝ) (lam : ℝ) :
    delta1 d lam = (-1 : ℝ) ^ Fintype.card (Option ι) * ∏ k : Option ι, (lam + d k) := by rfl

/-- Second Schur factor `Δ₂(λ) = a₁₁ - λ + ∑_k u_k v_k / (λ + d_k)`. -/
noncomputable def delta2 {ι : Type u} [Fintype ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (lam : ℝ) : ℝ :=
  a11 - lam + ∑ k : Option ι, u k * v k / (lam + d k)

lemma delta2_def {ι : Type u} [Fintype ι] (a11 : ℝ) (u v d : Option ι → ℝ) (lam : ℝ) :
    delta2 a11 u v d lam = a11 - lam + ∑ k : Option ι, u k * v k / (lam + d k) := by rfl

/-- Schur complement factorization `det(A - λ I) = Δ₁(λ) Δ₂(λ)` away from the poles `-d_k`. -/
theorem det_arrowMatrix_sub_smul {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (lam : ℝ) (h : ∀ k, lam + d k ≠ 0) :
    (arrowMatrix a11 u v d - lam • (1 : Matrix (StateIdx ι) (StateIdx ι) ℝ)).det =
      delta1 d lam * delta2 a11 u v d lam := by
  have hD : ∀ k : Option ι, -d k - lam ≠ 0 := fun k hk ↦ h k (by linarith)
  let _ : Invertible (Matrix.diagonal fun k : Option ι ↦ -d k - lam) :=
    ⟨Matrix.diagonal fun k ↦ (-d k - lam)⁻¹, by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [inv_mul_cancel₀ (hD i)]
      · simp [hij], by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (hD i)]
      · simp [hij]⟩
  have hsub : arrowMatrix a11 u v d - lam • (1 : Matrix (StateIdx ι) (StateIdx ι) ℝ) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ a11 - lam) (Matrix.of fun _ k ↦ u k)
        (Matrix.of fun k _ ↦ v k) (Matrix.diagonal fun k ↦ -d k - lam) := by
    ext (i | i) (j | j)
    · simp [arrowMatrix_def]
    · simp [arrowMatrix_def]
    · simp [arrowMatrix_def]
    · by_cases hij : i = j <;> simp [arrowMatrix_def, hij]
  rw [hsub, Matrix.det_fromBlocks₂₂]
  have hdetD : (Matrix.diagonal fun k : Option ι ↦ -d k - lam).det = delta1 d lam := by
    rw [Matrix.det_diagonal, delta1_def]
    have hprod : (∏ k : Option ι, (-d k - lam)) = ∏ k : Option ι, (-1 : ℝ) * (lam + d k) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hinvEq : ⅟(Matrix.diagonal fun k : Option ι ↦ -d k - lam) =
      Matrix.diagonal fun k : Option ι ↦ (-d k - lam)⁻¹ := rfl
  rw [hdetD, hinvEq, Matrix.det_unique]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, delta2_def]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := h k
  have hk' : -d k - lam = -(lam + d k) := by ring
  rw [hk']
  field_simp [hk]

/-- Exact characteristic polynomial of an arrowhead matrix over `ℝ[X]`. -/
theorem charpoly_arrowMatrix {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) :
    (arrowMatrix a11 u v d).charpoly =
      (Polynomial.X - Polynomial.C a11) * ∏ k : Option ι, (Polynomial.X + Polynomial.C (d k)) -
      ∑ k : Option ι, Polynomial.C (u k * v k) *
        ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l)) := by
  let q : ℝ[X] :=
    (Polynomial.X - Polynomial.C a11) * ∏ k : Option ι, (Polynomial.X + Polynomial.C (d k)) -
    ∑ k : Option ι, Polynomial.C (u k * v k) *
      ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l))
  have hinf : Set.Infinite {lam : ℝ | (arrowMatrix a11 u v d).charpoly.eval lam = q.eval lam} := by
    have hsub : (Set.univ \ (Set.range fun k : Option ι ↦ -d k)) ⊆
        {lam : ℝ | (arrowMatrix a11 u v d).charpoly.eval lam = q.eval lam} := by
      intro lam hlam
      have hd : ∀ k : Option ι, lam + d k ≠ 0 := fun k hk ↦
        hlam.2 ⟨k, by linarith⟩
      rw [Set.mem_ofPred_eq, Matrix.eval_charpoly]
      have hsc : Matrix.scalar (StateIdx ι) lam - arrowMatrix a11 u v d =
          -(arrowMatrix a11 u v d - lam • (1 : Matrix (StateIdx ι) (StateIdx ι) ℝ)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsc, Matrix.det_neg, det_arrowMatrix_sub_smul a11 u v d lam hd]
      have hcard : Fintype.card (StateIdx ι) = 1 + Fintype.card (Option ι) := by
        simp
      have hsign : (-1 : ℝ) ^ Fintype.card (StateIdx ι) *
          (-1 : ℝ) ^ Fintype.card (Option ι) = -1 := by
        rw [hcard, pow_add, pow_one, mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      have hprod_mul : (∏ k : Option ι, (lam + d k)) *
          (∑ k : Option ι, u k * v k / (lam + d k)) =
          ∑ k : Option ι, u k * v k * ∏ l ∈ Finset.univ.erase k, (lam + d l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsplit : (∏ l : Option ι, (lam + d l)) =
            (lam + d k) * ∏ l ∈ Finset.univ.erase k, (lam + d l) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        rw [hsplit]
        have hk := hd k
        field_simp [hk]
      have heval_sum :
          Polynomial.eval lam
            (∑ k : Option ι, Polynomial.C (u k * v k) *
              ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l))) =
          ∑ k : Option ι, u k * v k * ∏ l ∈ Finset.univ.erase k, (lam + d l) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Polynomial.eval_prod]
      simp only [q, delta1_def, delta2_def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
        heval_sum]
      calc
        (-1 : ℝ) ^ Fintype.card (StateIdx ι) *
            ((-1 : ℝ) ^ Fintype.card (Option ι) * (∏ k : Option ι, (lam + d k)) *
              (a11 - lam + ∑ k : Option ι, u k * v k / (lam + d k)))
            = (-1 : ℝ) * ((∏ k : Option ι, (lam + d k)) *
                (a11 - lam + ∑ k : Option ι, u k * v k / (lam + d k))) := by
              rw [← mul_assoc, ← mul_assoc, hsign, mul_assoc]
        _ = (lam - a11) * (∏ k : Option ι, (lam + d k)) -
              (∏ k : Option ι, (lam + d k)) * (∑ k : Option ι, u k * v k / (lam + d k)) := by
              ring
        _ = (lam - a11) * (∏ k : Option ι, (lam + d k)) -
              ∑ k : Option ι, u k * v k * ∏ l ∈ Finset.univ.erase k, (lam + d l) := by
              rw [hprod_mul]
    exact (Set.infinite_univ.sdiff (Set.finite_range _)).mono hsub
  exact Polynomial.eq_of_infinite_eval_eq _ _ hinf

private lemma eval_finset_sum_poly {κ : Type*} (s : Finset κ) (f : κ → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma derivative_prod_X_add_C {ι : Type u} [DecidableEq ι]
    (s : Finset (Option ι)) (d : Option ι → ℝ) :
    (∏ k ∈ s, (Polynomial.X + Polynomial.C (d k))).derivative =
      ∑ k ∈ s, ∏ l ∈ s.erase k, (Polynomial.X + Polynomial.C (d l)) := by
  rw [Polynomial.derivative_prod_finset]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private lemma eval_zero_prod_X_add_C {ι : Type u} (s : Finset (Option ι)) (d : Option ι → ℝ) :
    (∏ k ∈ s, (Polynomial.X + Polynomial.C (d k))).eval 0 = ∏ k ∈ s, d k := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

private lemma prod_erase_eq_div {ι : Type u} [DecidableEq ι] {s : Finset (Option ι)}
    (d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) {k : Option ι} (hk : k ∈ s) :
    ∏ l ∈ s.erase k, d l = (∏ l ∈ s, d l) / d k := by
  have h := Finset.mul_prod_erase s d hk
  have hdk := hd k
  field_simp [hdk]
  linarith

private lemma eval_zero_deriv_prod_X_add_C {ι : Type u}
    (s : Finset (Option ι)) (d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (∏ k ∈ s, (Polynomial.X + Polynomial.C (d k))).derivative.eval 0 =
      (∏ k ∈ s, d k) * ∑ k ∈ s, (1 / d k) := by
  classical
  rw [derivative_prod_X_add_C, eval_finset_sum_poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eval_zero_prod_X_add_C, prod_erase_eq_div d hd hk]
  ring

private lemma eval_zero_deriv2_prod_X_add_C {ι : Type u}
    (s : Finset (Option ι)) (d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (∏ k ∈ s, (Polynomial.X + Polynomial.C (d k))).derivative.derivative.eval 0 =
      (∏ k ∈ s, d k) * ((∑ k ∈ s, 1 / d k) ^ 2 - ∑ k ∈ s, 1 / (d k) ^ 2) := by
  classical
  rw [derivative_prod_X_add_C, map_sum, eval_finset_sum_poly]
  have hterm : ∀ k ∈ s, (∏ l ∈ s.erase k, (Polynomial.X + Polynomial.C (d l))).derivative.eval 0 =
      (∏ l ∈ s, d l) * ((∑ m ∈ s, 1 / d m) * (1 / d k) - 1 / (d k) ^ 2) := by
    intro k hk
    rw [eval_zero_deriv_prod_X_add_C _ d hd, prod_erase_eq_div d hd hk]
    have hsum : ∑ m ∈ s.erase k, (1 / d m) = (∑ m ∈ s, 1 / d m) - 1 / d k := by
      linarith [Finset.add_sum_erase s (fun m ↦ 1 / d m) hk]
    rw [hsum]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Evaluation at `0` of the characteristic polynomial of an arrowhead matrix. -/
theorem charpoly_arrowMatrix_eval_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (arrowMatrix a11 u v d).charpoly.eval 0 =
      -(∏ k : Option ι, d k) * (a11 + ∑ k : Option ι, u k * v k / d k) := by
  rw [charpoly_arrowMatrix, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, eval_zero_prod_X_add_C, eval_finset_sum_poly]
  have h2 : (∑ k : Option ι, (Polynomial.C (u k * v k) *
      ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l))).eval 0) =
      (∏ k : Option ι, d k) * ∑ k : Option ι, u k * v k / d k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_zero_prod_X_add_C,
      prod_erase_eq_div d hd (Finset.mem_univ k)]
    ring
  rw [h2]
  ring

/-- First derivative at `0` of the characteristic polynomial of an arrowhead matrix when `0` is a
root. -/
theorem charpoly_arrowMatrix_deriv_eval_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (h1 : a11 + ∑ k : Option ι, u k * v k / d k = 0) :
    (arrowMatrix a11 u v d).charpoly.derivative.eval 0 =
      (∏ k : Option ι, d k) * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) := by
  let P0 : ℝ := ∏ k : Option ι, d k
  let D1 : ℝ := ∑ k : Option ι, 1 / d k
  rw [charpoly_arrowMatrix, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul, map_sum, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    eval_zero_prod_X_add_C, eval_zero_deriv_prod_X_add_C _ d hd, eval_finset_sum_poly]
  have hsum : (∑ k : Option ι, (Polynomial.C (u k * v k) *
      ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l))).derivative.eval 0) =
      P0 * ((∑ k : Option ι, u k * v k / d k) * D1 - ∑ k : Option ι, u k * v k / (d k) ^ 2) := by
    have ht : ∀ k : Option ι, (Polynomial.C (u k * v k) *
        ∏ l ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (d l))).derivative.eval 0 =
        P0 * (u k * v k / d k * D1 - u k * v k / (d k) ^ 2) := by
      intro k
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, eval_zero_deriv_prod_X_add_C _ d hd,
        prod_erase_eq_div d hd (Finset.mem_univ k)]
      have hs : ∑ m ∈ Finset.univ.erase k, (1 / d m) = D1 - 1 / d k := by
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Option ι)) (fun m ↦ 1 / d m)
          (Finset.mem_univ k)]
      rw [hs]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ ht k, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  rw [hsum]
  have hkill : P0 * D1 * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by rw [h1, mul_zero]
  linarith

/-- Second derivative at `0` of the characteristic polynomial of an arrowhead matrix when `0` is at
least a double root. -/
theorem charpoly_arrowMatrix_deriv2_eval_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (h1 : a11 + ∑ k : Option ι, u k * v k / d k = 0)
    (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0) :
    (arrowMatrix a11 u v d).charpoly.derivative.derivative.eval 0 =
      -2 * (∏ k : Option ι, d k) * ∑ k : Option ι, u k * v k / (d k) ^ 3 := by
  let P0 : ℝ := ∏ k : Option ι, d k
  let D1 : ℝ := ∑ k : Option ι, 1 / d k
  let D2 : ℝ := ∑ k : Option ι, 1 / (d k) ^ 2
  rw [charpoly_arrowMatrix, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul, Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, map_sum, map_sum,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    eval_zero_deriv_prod_X_add_C _ d hd, eval_zero_deriv2_prod_X_add_C _ d hd,
    eval_finset_sum_poly]
  have hsum : (∑ k : Option ι, (Polynomial.C (u k * v k) *
      ∏ l ∈ Finset.univ.erase k,
        (Polynomial.X + Polynomial.C (d l))).derivative.derivative.eval 0) =
      P0 * ((∑ k : Option ι, u k * v k / d k) * (D1 ^ 2 - D2) -
        2 * D1 * (∑ k : Option ι, u k * v k / (d k) ^ 2) +
        2 * ∑ k : Option ι, u k * v k / (d k) ^ 3) := by
    have ht : ∀ k : Option ι, (Polynomial.C (u k * v k) *
        ∏ l ∈ Finset.univ.erase k,
          (Polynomial.X + Polynomial.C (d l))).derivative.derivative.eval 0 =
        P0 * (u k * v k / d k * (D1 ^ 2 - D2) - 2 * D1 * (u k * v k / (d k) ^ 2) +
          2 * (u k * v k / (d k) ^ 3)) := by
      intro k
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, eval_zero_deriv2_prod_X_add_C _ d hd,
        prod_erase_eq_div d hd (Finset.mem_univ k)]
      have hs1 : ∑ m ∈ Finset.univ.erase k, (1 / d m) = D1 - 1 / d k := by
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Option ι)) (fun m ↦ 1 / d m)
          (Finset.mem_univ k)]
      have hs2 : ∑ m ∈ Finset.univ.erase k, (1 / (d m) ^ 2) = D2 - 1 / (d k) ^ 2 := by
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Option ι)) (fun m ↦ 1 / (d m) ^ 2)
          (Finset.mem_univ k)]
      rw [hs1, hs2]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ ht k, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  have hkill1 : P0 * (D1 ^ 2 - D2) * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by
    rw [h1, mul_zero]
  have hkill2 : 2 * P0 * D1 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by
    rw [h2, mul_zero]
  linarith

private lemma two_le_rootMultiplicity_zero_poly_iff {p : ℝ[X]} (hp : p ≠ 0) :
    2 ≤ p.rootMultiplicity 0 ↔ p.eval 0 = 0 ∧ p.derivative.eval 0 = 0 := by
  rw [Polynomial.le_rootMultiplicity_iff hp, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
  have hc0 : p.coeff 0 = p.eval 0 := Polynomial.coeff_zero_eq_eval_zero p
  have hc1 : p.coeff 1 = p.derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  constructor
  · intro h
    exact ⟨hc0 ▸ h 0 (by omega), hc1 ▸ h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ d hd
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · rwa [hc0]
    · rwa [hc1]

private lemma three_le_rootMultiplicity_zero_poly_iff {p : ℝ[X]} (hp : p ≠ 0) :
    3 ≤ p.rootMultiplicity 0 ↔
      p.eval 0 = 0 ∧ p.derivative.eval 0 = 0 ∧ p.derivative.derivative.eval 0 = 0 := by
  rw [Polynomial.le_rootMultiplicity_iff hp, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
  have hc0 : p.coeff 0 = p.eval 0 := Polynomial.coeff_zero_eq_eval_zero p
  have hc1 : p.coeff 1 = p.derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  have hc2 : 2 * p.coeff 2 = p.derivative.derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    norm_num
    ring
  constructor
  · intro h
    refine ⟨hc0 ▸ h 0 (by omega), hc1 ▸ h 1 (by omega), ?_⟩
    rw [← hc2, h 2 (by omega), mul_zero]
  · rintro ⟨h0, h1, h2⟩ d hd
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rwa [hc0]
    · rwa [hc1]
    · linarith [hc2]

/-- Zero is an eigenvalue of `arrowMatrix a11 u v d` iff `a₁₁ + ∑ u_k v_k / d_k = 0`. -/
theorem rootMultiplicity_zero_pos_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    0 < (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 := by
  have hp : (arrowMatrix a11 u v d).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP0 : -(∏ k : Option ι, d k) ≠ 0 :=
    neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k)
  rw [Polynomial.rootMultiplicity_pos hp, Polynomial.IsRoot.def,
    charpoly_arrowMatrix_eval_zero a11 u v d hd, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hP0, Or.inr⟩

/-- Algebraic multiplicity of `0` is at least `2` iff `a₁₁ + S₁ = 0` and `1 + S₂ = 0`. -/
theorem two_le_rootMultiplicity_zero_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    2 ≤ (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 ∧
      1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0 := by
  have hp : (arrowMatrix a11 u v d).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP0 : (∏ k : Option ι, d k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k
  rw [two_le_rootMultiplicity_zero_poly_iff hp]
  constructor
  · rintro ⟨h0, h1⟩
    rw [charpoly_arrowMatrix_eval_zero a11 u v d hd, mul_eq_zero] at h0
    have ha1 : a11 + ∑ k : Option ι, u k * v k / d k = 0 := h0.resolve_left (neg_ne_zero.mpr hP0)
    rw [charpoly_arrowMatrix_deriv_eval_zero a11 u v d hd ha1, mul_eq_zero] at h1
    exact ⟨ha1, h1.resolve_left hP0⟩
  · rintro ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · rw [charpoly_arrowMatrix_eval_zero a11 u v d hd, ha1, mul_zero]
    · rw [charpoly_arrowMatrix_deriv_eval_zero a11 u v d hd ha1, ha2, mul_zero]

/-- Algebraic multiplicity of `0` is exactly `2` iff `a₁₁ + S₁ = 0`, `1 + S₂ = 0`, and `S₃ ≠ 0`. -/
theorem rootMultiplicity_zero_eq_two_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 = 2 ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 ∧
      1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0 ∧
      ∑ k : Option ι, u k * v k / (d k) ^ 3 ≠ 0 := by
  have hp : (arrowMatrix a11 u v d).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP0 : (∏ k : Option ι, d k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k
  have hnat : (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 = 2 ↔
      2 ≤ (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 ∧
      ¬ 3 ≤ (arrowMatrix a11 u v d).charpoly.rootMultiplicity 0 := by omega
  rw [hnat, two_le_rootMultiplicity_zero_iff a11 u v d hd,
    three_le_rootMultiplicity_zero_poly_iff hp]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hnot3⟩
    refine ⟨ha1, ha2, fun h3 ↦ hnot3 ⟨?_, ?_, ?_⟩⟩
    · rw [charpoly_arrowMatrix_eval_zero a11 u v d hd, ha1, mul_zero]
    · rw [charpoly_arrowMatrix_deriv_eval_zero a11 u v d hd ha1, ha2, mul_zero]
    · rw [charpoly_arrowMatrix_deriv2_eval_zero a11 u v d hd ha1 ha2, h3, mul_zero]
  · rintro ⟨ha1, ha2, ha3⟩
    refine ⟨⟨ha1, ha2⟩, fun ⟨_, _, h2⟩ ↦ ?_⟩
    rw [charpoly_arrowMatrix_deriv2_eval_zero a11 u v d hd ha1 ha2] at h2
    have hne : -2 * (∏ k : Option ι, d k) ≠ 0 := mul_ne_zero (by norm_num) hP0
    exact ha3 ((mul_eq_zero.mp h2).resolve_left hne)

/-- Right eigenvector candidate `q₀` for the arrowhead matrix (Eqs. (10)–(12)). -/
noncomputable def q0Arrow {ι : Type u} (v d : Option ι → ℝ) (q01 : ℝ) : State ι :=
  mkState q01 (q01 * v none / d none) (fun j ↦ q01 * v (some j) / d (some j))

/-- Right generalized eigenvector candidate `q₁` for the arrowhead matrix (Eq. (14)). -/
noncomputable def q1Arrow {ι : Type u} (v d : Option ι → ℝ) (q01 q11 : ℝ) : State ι :=
  mkState q11 ((q11 - q01 / d none) * (v none / d none))
    (fun j ↦ (q11 - q01 / d (some j)) * (v (some j) / d (some j)))

/-- Left eigenvector candidate `p₁` for the arrowhead matrix (Eq. (15)). -/
noncomputable def p1Arrow {ι : Type u} (u d : Option ι → ℝ) (p11 : ℝ) : State ι :=
  mkState p11 (p11 * u none / d none) (fun j ↦ p11 * u (some j) / d (some j))

/-- Left generalized eigenvector candidate `p₀` for the arrowhead matrix (Eq. (16)). -/
noncomputable def p0Arrow {ι : Type u} (u d : Option ι → ℝ) (p11 p01 : ℝ) : State ι :=
  mkState p01 ((p01 - p11 / d none) * (u none / d none))
    (fun j ↦ (p01 - p11 / d (some j)) * (u (some j) / d (some j)))

lemma q0Arrow_def {ι : Type u} (v d : Option ι → ℝ) (q01 : ℝ) :
    q0Arrow v d q01 =
      mkState q01 (q01 * v none / d none) (fun j ↦ q01 * v (some j) / d (some j)) := by rfl

lemma q1Arrow_def {ι : Type u} (v d : Option ι → ℝ) (q01 q11 : ℝ) :
    q1Arrow v d q01 q11 =
      mkState q11 ((q11 - q01 / d none) * (v none / d none))
        (fun j ↦ (q11 - q01 / d (some j)) * (v (some j) / d (some j))) := by rfl

lemma p1Arrow_def {ι : Type u} (u d : Option ι → ℝ) (p11 : ℝ) :
    p1Arrow u d p11 =
      mkState p11 (p11 * u none / d none) (fun j ↦ p11 * u (some j) / d (some j)) := by rfl

lemma p0Arrow_def {ι : Type u} (u d : Option ι → ℝ) (p11 p01 : ℝ) :
    p0Arrow u d p11 p01 =
      mkState p01 ((p01 - p11 / d none) * (u none / d none))
        (fun j ↦ (p01 - p11 / d (some j)) * (u (some j) / d (some j))) := by rfl

@[simp] lemma stateV_q0Arrow {ι : Type u} (v d : Option ι → ℝ) (q01 : ℝ) :
    stateV (q0Arrow v d q01) = q01 := by simp [q0Arrow_def]

@[simp] lemma stateV_q1Arrow {ι : Type u} (v d : Option ι → ℝ) (q01 q11 : ℝ) :
    stateV (q1Arrow v d q01 q11) = q11 := by simp [q1Arrow_def]

@[simp] lemma stateV_p1Arrow {ι : Type u} (u d : Option ι → ℝ) (p11 : ℝ) :
    stateV (p1Arrow u d p11) = p11 := by simp [p1Arrow_def]

@[simp] lemma stateV_p0Arrow {ι : Type u} (u d : Option ι → ℝ) (p11 p01 : ℝ) :
    stateV (p0Arrow u d p11 p01) = p01 := by simp [p0Arrow_def]

@[simp] lemma q0Arrow_inl {ι : Type u} (v d : Option ι → ℝ) (q01 : ℝ) (u0 : Unit) :
    q0Arrow v d q01 (Sum.inl u0) = q01 := by simp [q0Arrow_def]

@[simp] lemma q1Arrow_inl {ι : Type u} (v d : Option ι → ℝ) (q01 q11 : ℝ) (u0 : Unit) :
    q1Arrow v d q01 q11 (Sum.inl u0) = q11 := by simp [q1Arrow_def]

@[simp] lemma p1Arrow_inl {ι : Type u} (u d : Option ι → ℝ) (p11 : ℝ) (u0 : Unit) :
    p1Arrow u d p11 (Sum.inl u0) = p11 := by simp [p1Arrow_def]

@[simp] lemma p0Arrow_inl {ι : Type u} (u d : Option ι → ℝ) (p11 p01 : ℝ) (u0 : Unit) :
    p0Arrow u d p11 p01 (Sum.inl u0) = p01 := by simp [p0Arrow_def]

@[simp] lemma q0Arrow_inr {ι : Type u} (v d : Option ι → ℝ) (q01 : ℝ) (k : Option ι) :
    q0Arrow v d q01 (Sum.inr k) = q01 * v k / d k := by
  cases k <;> simp [q0Arrow_def]

@[simp] lemma q1Arrow_inr {ι : Type u} (v d : Option ι → ℝ) (q01 q11 : ℝ) (k : Option ι) :
    q1Arrow v d q01 q11 (Sum.inr k) = (q11 - q01 / d k) * (v k / d k) := by
  cases k <;> simp [q1Arrow_def]

@[simp] lemma p1Arrow_inr {ι : Type u} (u d : Option ι → ℝ) (p11 : ℝ) (k : Option ι) :
    p1Arrow u d p11 (Sum.inr k) = p11 * u k / d k := by
  cases k <;> simp [p1Arrow_def]

@[simp] lemma p0Arrow_inr {ι : Type u} (u d : Option ι → ℝ) (p11 p01 : ℝ) (k : Option ι) :
    p0Arrow u d p11 p01 (Sum.inr k) = (p01 - p11 / d k) * (u k / d k) := by
  cases k <;> simp [p0Arrow_def]

private lemma arrowMatrix_mulVec_vIdx {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (x : State ι) :
    (arrowMatrix a11 u v d *ᵥ x) vIdx =
      a11 * stateV x + ∑ k : Option ι, u k * x (Sum.inr k) := by
  simp [arrowMatrix_def, Matrix.mulVec, dotProduct, vIdx_def, stateV_def, Fintype.sum_sum_type]

private lemma arrowMatrix_mulVec_inr {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (x : State ι) (k : Option ι) :
    (arrowMatrix a11 u v d *ᵥ x) (Sum.inr k) = v k * stateV x - d k * x (Sum.inr k) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [arrowMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, PUnit.default_eq_unit, stateV_def, vIdx_def]
  ring

private lemma arrowMatrix_transpose {ι : Type u} [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) :
    (arrowMatrix a11 u v d)ᵀ = arrowMatrix a11 v u d := by
  ext (i | i) (j | j)
  · simp [arrowMatrix_def]
  · simp [arrowMatrix_def]
  · simp [arrowMatrix_def]
  · by_cases hij : i = j <;> simp [arrowMatrix_def, hij, eq_comm]

/-- Kernel characterization `A q = 0` for an arrowhead matrix (Eqs. (10)–(13)). -/
theorem arrowMatrix_mulVec_eq_zero_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) (q : State ι) :
    arrowMatrix a11 u v d *ᵥ q = 0 ↔
      q = q0Arrow v d (stateV q) ∧
      stateV q * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by
  constructor
  · intro hq
    have hV : (arrowMatrix a11 u v d *ᵥ q) vIdx = 0 := congrFun hq vIdx
    have hK : ∀ k : Option ι, q (Sum.inr k) = stateV q * v k / d k := by
      intro k
      have hk : (arrowMatrix a11 u v d *ᵥ q) (Sum.inr k) = 0 := congrFun hq (Sum.inr k)
      rw [arrowMatrix_mulVec_inr] at hk
      have hdk := hd k
      field_simp [hdk]
      linarith
    have hq_eq : q = q0Arrow v d (stateV q) := by
      funext i
      rcases i with ⟨⟩ | k
      · rw [q0Arrow_inl, stateV_def, vIdx_def]
      · rw [q0Arrow_inr, hK k]
    refine ⟨hq_eq, ?_⟩
    rw [arrowMatrix_mulVec_vIdx] at hV
    have hsum : ∑ k : Option ι, u k * q (Sum.inr k) =
        stateV q * ∑ k : Option ι, u k * v k / d k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hK k]
      ring
    rw [hsum] at hV
    linarith
  · rintro ⟨hq_eq, hcond⟩
    funext i
    rcases i with ⟨⟩ | k
    · change (arrowMatrix a11 u v d *ᵥ q) vIdx = 0
      rw [arrowMatrix_mulVec_vIdx, hq_eq, stateV_q0Arrow]
      have hsum : ∑ k : Option ι, u k * q0Arrow v d (stateV q) (Sum.inr k) =
          stateV q * ∑ k : Option ι, u k * v k / d k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [q0Arrow_inr]
        ring
      rw [hsum]
      linarith
    · rw [arrowMatrix_mulVec_inr, hq_eq, stateV_q0Arrow, q0Arrow_inr, Pi.zero_apply]
      have hdk := hd k
      field_simp [hdk]
      ring

/-- Generalized eigenvector characterization `A q = q₀` when `a₁₁ + S₁ = 0` (Eq. (14)). -/
theorem arrowMatrix_mulVec_eq_q0_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (h1 : a11 + ∑ k : Option ι, u k * v k / d k = 0) (q01 : ℝ) (q : State ι) :
    arrowMatrix a11 u v d *ᵥ q = q0Arrow v d q01 ↔
      q = q1Arrow v d q01 (stateV q) ∧
      q01 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by
  constructor
  · intro hq
    have hV : (arrowMatrix a11 u v d *ᵥ q) vIdx = q01 := by
      simpa [vIdx_def] using congrFun hq vIdx
    have hK : ∀ k : Option ι, q (Sum.inr k) = (stateV q - q01 / d k) * (v k / d k) := by
      intro k
      have hk : (arrowMatrix a11 u v d *ᵥ q) (Sum.inr k) = q01 * v k / d k := by
        simpa [q0Arrow_inr] using congrFun hq (Sum.inr k)
      rw [arrowMatrix_mulVec_inr] at hk
      have hdk := hd k
      have hdk2 : d k * q (Sum.inr k) = v k * stateV q - q01 * v k / d k := by linarith
      calc
        q (Sum.inr k) = (d k * q (Sum.inr k)) / d k := by field_simp [hdk]
        _ = (v k * stateV q - q01 * v k / d k) / d k := by rw [hdk2]
        _ = (stateV q - q01 / d k) * (v k / d k) := by field_simp [hdk]
    have hq_eq : q = q1Arrow v d q01 (stateV q) := by
      funext i
      rcases i with ⟨⟩ | k
      · rw [q1Arrow_inl, stateV_def, vIdx_def]
      · rw [q1Arrow_inr, hK k]
    refine ⟨hq_eq, ?_⟩
    rw [arrowMatrix_mulVec_vIdx] at hV
    have hsum : ∑ k : Option ι, u k * q (Sum.inr k) =
        stateV q * (∑ k : Option ι, u k * v k / d k) -
        q01 * (∑ k : Option ι, u k * v k / (d k) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hK k]
      have hdk := hd k
      field_simp [hdk]
    rw [hsum] at hV
    have hkill : stateV q * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by
      rw [h1, mul_zero]
    linarith
  · rintro ⟨hq_eq, hcond⟩
    funext i
    rcases i with ⟨⟩ | k
    · change (arrowMatrix a11 u v d *ᵥ q) vIdx = q0Arrow v d q01 vIdx
      rw [arrowMatrix_mulVec_vIdx, hq_eq, stateV_q1Arrow]
      have hsum : ∑ k : Option ι, u k * q1Arrow v d q01 (stateV q) (Sum.inr k) =
          stateV q * (∑ k : Option ι, u k * v k / d k) -
          q01 * (∑ k : Option ι, u k * v k / (d k) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [q1Arrow_inr]
        have hdk := hd k
        field_simp [hdk]
      rw [hsum, q0Arrow_def, mkState_vIdx]
      have hkill : stateV q * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by
        rw [h1, mul_zero]
      linarith
    · rw [arrowMatrix_mulVec_inr, hq_eq, stateV_q1Arrow, q1Arrow_inr, q0Arrow_inr]
      have hdk := hd k
      field_simp [hdk]
      ring

/-- Left kernel characterization `Aᵀ p = 0` for an arrowhead matrix (Eq. (15)). -/
theorem arrowMatrix_transpose_mulVec_eq_zero_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) (p : State ι) :
    (arrowMatrix a11 u v d)ᵀ *ᵥ p = 0 ↔
      p = p1Arrow u d (stateV p) ∧
      stateV p * (a11 + ∑ k : Option ι, u k * v k / d k) = 0 := by
  have hp1 : p1Arrow u d = q0Arrow u d := by funext x; rfl
  rw [arrowMatrix_transpose, arrowMatrix_mulVec_eq_zero_iff a11 v u d hd p, hp1]
  have hsum : (∑ k : Option ι, v k * u k / d k) = ∑ k : Option ι, u k * v k / d k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]

/-- Left generalized eigenvector characterization `Aᵀ p = p₁` when `a₁₁ + S₁ = 0` (Eq. (16)). -/
theorem arrowMatrix_transpose_mulVec_eq_p1_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (h1 : a11 + ∑ k : Option ι, u k * v k / d k = 0) (p11 : ℝ) (p : State ι) :
    (arrowMatrix a11 u v d)ᵀ *ᵥ p = p1Arrow u d p11 ↔
      p = p0Arrow u d p11 (stateV p) ∧
      p11 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by
  have hp1 : p1Arrow u d p11 = q0Arrow u d p11 := rfl
  have hp0 : p0Arrow u d p11 (stateV p) = q1Arrow u d p11 (stateV p) := rfl
  have hsum1 : (∑ k : Option ι, v k * u k / d k) = ∑ k : Option ι, u k * v k / d k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum2 : (∑ k : Option ι, v k * u k / (d k) ^ 2) =
      ∑ k : Option ι, u k * v k / (d k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [arrowMatrix_transpose, hp1, hp0,
    arrowMatrix_mulVec_eq_q0_iff a11 v u d hd (hsum1 ▸ h1) p11 p, hsum2]

/-- Geometric multiplicity of `0` is `1` iff `a₁₁ + S₁ = 0` (and `0` otherwise). -/
theorem finrank_ker_arrowMatrix_eq_one_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (arrowMatrix a11 u v d).toLin') = 1 ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 := by
  constructor
  · intro hdim
    by_contra hne
    have hbot : LinearMap.ker (arrowMatrix a11 u v d).toLin' = ⊥ := by
      ext q
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_bot]
      constructor
      · intro hq
        obtain ⟨hq_eq, hcond⟩ := (arrowMatrix_mulVec_eq_zero_iff a11 u v d hd q).mp hq
        have hV0 : stateV q = 0 := (mul_eq_zero.mp hcond).resolve_right hne
        rw [hq_eq, hV0]
        funext i
        rcases i with ⟨⟩ | k
        · simp [q0Arrow_inl]
        · simp [q0Arrow_inr]
      · rintro rfl
        simp
    rw [hbot, finrank_bot] at hdim
    omega
  · intro h1
    have hmem : q0Arrow v d 1 ∈ LinearMap.ker (arrowMatrix a11 u v d).toLin' := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply,
        arrowMatrix_mulVec_eq_zero_iff a11 u v d hd]
      exact ⟨by simp, by rw [stateV_q0Arrow, h1, mul_zero]⟩
    have hne0 : (⟨q0Arrow v d 1, hmem⟩ :
        LinearMap.ker (arrowMatrix a11 u v d).toLin') ≠ 0 := by
      intro h0
      have hv : stateV (q0Arrow v d 1) = stateV (0 : State ι) :=
        congrArg (fun z : LinearMap.ker (arrowMatrix a11 u v d).toLin' ↦ stateV z.1) h0
      rw [stateV_q0Arrow, stateV_def, Pi.zero_apply] at hv
      norm_num at hv
    rw [finrank_eq_one_iff_of_ne_zero ⟨q0Arrow v d 1, hmem⟩ hne0, eq_top_iff]
    rintro ⟨q, hq⟩ _
    rw [Submodule.mem_span_singleton]
    refine ⟨stateV q, ?_⟩
    ext i
    have hq_eq : q = q0Arrow v d (stateV q) :=
      ((arrowMatrix_mulVec_eq_zero_iff a11 u v d hd q).mp hq).1
    rcases i with ⟨⟩ | k
    · change stateV q * q0Arrow v d 1 (Sum.inl ()) = q (Sum.inl ())
      rw [q0Arrow_inl, mul_one, stateV_def, vIdx_def]
    · change stateV q * q0Arrow v d 1 (Sum.inr k) = q (Sum.inr k)
      conv_rhs => rw [hq_eq]
      rw [q0Arrow_inr, q0Arrow_inr]
      ring

private lemma isJordanQuadruple_arrow_of_params {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (ha1 : a11 + ∑ k : Option ι, u k * v k / d k = 0)
    (ha2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    {q01 p11 : ℝ} (hq01 : q01 ≠ 0) (hp11 : p11 ≠ 0) (q11 p01 : ℝ) :
    IsJordanQuadruple (arrowMatrix a11 u v d)
      (q0Arrow v d q01) (q1Arrow v d q01 q11) (p0Arrow u d p11 p01) (p1Arrow u d p11) := by
  rw [isJordanQuadruple_iff]
  refine ⟨fun h0 ↦ hq01 (by simpa [q0Arrow_def] using congrFun h0 vIdx),
    fun h0 ↦ hp11 (by simpa [p1Arrow_def] using congrFun h0 vIdx), ?_, ?_, ?_, ?_⟩
  · rw [arrowMatrix_mulVec_eq_zero_iff a11 u v d hd]
    exact ⟨by simp, by rw [stateV_q0Arrow, ha1, mul_zero]⟩
  · rw [arrowMatrix_mulVec_eq_q0_iff a11 u v d hd ha1]
    exact ⟨by simp, by rw [ha2, mul_zero]⟩
  · rw [arrowMatrix_transpose_mulVec_eq_zero_iff a11 u v d hd]
    exact ⟨by simp, by rw [stateV_p1Arrow, ha1, mul_zero]⟩
  · rw [arrowMatrix_transpose_mulVec_eq_p1_iff a11 u v d hd ha1]
    exact ⟨by simp, by rw [ha2, mul_zero]⟩

/-- Existence of a right/left length-2 Jordan quadruple for `arrowMatrix` is equivalent to
`a₁₁ + S₁ = 0 ∧ 1 + S₂ = 0`. -/
theorem exists_isJordanQuadruple_arrowMatrix_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (∃ q0 q1 p0 p1, IsJordanQuadruple (arrowMatrix a11 u v d) q0 q1 p0 p1) ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 ∧
      1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0 := by
  constructor
  · rintro ⟨q0, q1, p0, p1, hJ⟩
    rw [isJordanQuadruple_iff] at hJ
    rcases hJ with ⟨hq0_ne, _, hAq0, hAq1, _, _⟩
    obtain ⟨hq0_eq, hcond1⟩ := (arrowMatrix_mulVec_eq_zero_iff a11 u v d hd q0).mp hAq0
    have hq01_ne : stateV q0 ≠ 0 := by
      intro hV0
      apply hq0_ne
      rw [hq0_eq, hV0]
      funext i; rcases i with ⟨⟩ | k <;> simp
    have ha1 : a11 + ∑ k : Option ι, u k * v k / d k = 0 :=
      (mul_eq_zero.mp hcond1).resolve_left hq01_ne
    rw [hq0_eq] at hAq1
    obtain ⟨_, hcond2⟩ := (arrowMatrix_mulVec_eq_q0_iff a11 u v d hd ha1 (stateV q0) q1).mp hAq1
    exact ⟨ha1, (mul_eq_zero.mp hcond2).resolve_left hq01_ne⟩
  · rintro ⟨ha1, ha2⟩
    exact ⟨q0Arrow v d 1, q1Arrow v d 1 0, p0Arrow u d 1 0, p1Arrow u d 1,
      isJordanQuadruple_arrow_of_params a11 u v d hd ha1 ha2 one_ne_zero one_ne_zero 0 0⟩

private lemma dotProduct_mkState_split {ι : Type u} [Fintype ι] (x y : State ι) :
    dotProduct x y = stateV x * stateV y + ∑ k : Option ι, x (Sum.inr k) * y (Sum.inr k) := by
  simp [dotProduct, stateV_def, vIdx_def, Fintype.sum_sum_type]

/-- Under `1 + S₂ = 0`, `p₁ᵀ q₀ = 0`. -/
theorem dotProduct_p1Arrow_q0Arrow {ι : Type u} [Fintype ι]
    (u v d : Option ι → ℝ) (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    (p11 q01 : ℝ) :
    dotProduct (p1Arrow u d p11) (q0Arrow v d q01) = 0 := by
  rw [dotProduct_mkState_split, stateV_p1Arrow, stateV_q0Arrow]
  have hsum : ∑ k : Option ι, p1Arrow u d p11 (Sum.inr k) * q0Arrow v d q01 (Sum.inr k) =
      p11 * q01 * ∑ k : Option ι, u k * v k / (d k) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p1Arrow_inr, q0Arrow_inr]; ring
  rw [hsum]
  have hkill : p11 * q01 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by rw [h2, mul_zero]
  linarith

/-- Under `1 + S₂ = 0`, `p₁ᵀ q₁ = -p₁₁ q₀₁ S₃`. -/
theorem dotProduct_p1Arrow_q1Arrow {ι : Type u} [Fintype ι]
    (u v d : Option ι → ℝ) (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    (p11 q01 q11 : ℝ) :
    dotProduct (p1Arrow u d p11) (q1Arrow v d q01 q11) =
      -p11 * q01 * ∑ k : Option ι, u k * v k / (d k) ^ 3 := by
  rw [dotProduct_mkState_split, stateV_p1Arrow, stateV_q1Arrow]
  have hsum : ∑ k : Option ι, p1Arrow u d p11 (Sum.inr k) * q1Arrow v d q01 q11 (Sum.inr k) =
      p11 * q11 * (∑ k : Option ι, u k * v k / (d k) ^ 2) -
      p11 * q01 * (∑ k : Option ι, u k * v k / (d k) ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p1Arrow_inr, q1Arrow_inr]; ring
  rw [hsum]
  have hkill : p11 * q11 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by rw [h2, mul_zero]
  linarith

/-- Under `1 + S₂ = 0`, `p₀ᵀ q₀ = -p₁₁ q₀₁ S₃`. -/
theorem dotProduct_p0Arrow_q0Arrow {ι : Type u} [Fintype ι]
    (u v d : Option ι → ℝ) (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    (p11 p01 q01 : ℝ) :
    dotProduct (p0Arrow u d p11 p01) (q0Arrow v d q01) =
      -p11 * q01 * ∑ k : Option ι, u k * v k / (d k) ^ 3 := by
  rw [dotProduct_mkState_split, stateV_p0Arrow, stateV_q0Arrow]
  have hsum : ∑ k : Option ι, p0Arrow u d p11 p01 (Sum.inr k) * q0Arrow v d q01 (Sum.inr k) =
      p01 * q01 * (∑ k : Option ι, u k * v k / (d k) ^ 2) -
      p11 * q01 * (∑ k : Option ι, u k * v k / (d k) ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p0Arrow_inr, q0Arrow_inr]; ring
  rw [hsum]
  have hkill : p01 * q01 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by rw [h2, mul_zero]
  linarith

/-- Under `1 + S₂ = 0`, `p₀ᵀ q₁ = -(p₀₁ q₀₁ + p₁₁ q₁₁) S₃ + p₁₁ q₀₁ S₄`. -/
theorem dotProduct_p0Arrow_q1Arrow {ι : Type u} [Fintype ι]
    (u v d : Option ι → ℝ) (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    (p11 p01 q01 q11 : ℝ) :
    dotProduct (p0Arrow u d p11 p01) (q1Arrow v d q01 q11) =
      -(p01 * q01 + p11 * q11) * (∑ k : Option ι, u k * v k / (d k) ^ 3) +
      p11 * q01 * (∑ k : Option ι, u k * v k / (d k) ^ 4) := by
  rw [dotProduct_mkState_split, stateV_p0Arrow, stateV_q1Arrow]
  have hsum : ∑ k : Option ι, p0Arrow u d p11 p01 (Sum.inr k) * q1Arrow v d q01 q11 (Sum.inr k) =
      p01 * q11 * (∑ k : Option ι, u k * v k / (d k) ^ 2) -
      (p01 * q01 + p11 * q11) * (∑ k : Option ι, u k * v k / (d k) ^ 3) +
      p11 * q01 * (∑ k : Option ι, u k * v k / (d k) ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p0Arrow_inr, q1Arrow_inr]; ring
  rw [hsum]
  have hkill : p01 * q11 * (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2) = 0 := by rw [h2, mul_zero]
  linarith

/-- Two-parameter symmetry `(c, d) ∈ ℝˣ × ℝ` of biorthogonal length-2 Jordan quadruples,
showing that biorthogonality alone does not uniquely fix `(q₀, q₁, p₀, p₁)` (Remark 3.1). -/
theorem isJordanQuadruple_isBiorthogonal_symmetry {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) {q0 q1 p0 p1 : α → ℝ}
    (hJ : IsJordanQuadruple A q0 q1 p0 p1) (hB : IsBiorthogonal q0 q1 p0 p1)
    {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    IsJordanQuadruple A (c • q0) (c • (q1 + s • q0)) (c⁻¹ • (p0 - s • p1)) (c⁻¹ • p1) ∧
    IsBiorthogonal (c • q0) (c • (q1 + s • q0)) (c⁻¹ • (p0 - s • p1)) (c⁻¹ • p1) := by
  rw [isJordanQuadruple_iff] at hJ ⊢
  rw [isBiorthogonal_iff] at hB ⊢
  rcases hJ with ⟨hq0, hp1, hAq0, hAq1, hAp1, hAp0⟩
  rcases hB with ⟨h00, h01, h10, h11⟩
  refine ⟨⟨smul_ne_zero hc hq0, smul_ne_zero (inv_ne_zero hc) hp1, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.mulVec_smul, hAq0, smul_zero]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hAq1, hAq0, smul_zero, add_zero]
  · rw [Matrix.mulVec_smul, hAp1, smul_zero]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hAp0, hAp1, smul_zero, sub_zero]
  · simp [dotProduct_smul, smul_dotProduct, sub_dotProduct, h00, h10, mul_inv_cancel₀ hc]
  · simp [dotProduct_smul, smul_dotProduct, sub_dotProduct, dotProduct_add, h00, h01, h10, h11]
    ring
  · simp [dotProduct_smul, smul_dotProduct, h10]
  · simp [dotProduct_smul, smul_dotProduct, dotProduct_add, h10, h11, mul_inv_cancel₀ hc]

/-- Fixing the voltage entries `stateV q0 = q01 ≠ 0` and `stateV q1 = q11` uniquely determines
the biorthogonal length-2 Jordan quadruple of an arrowhead matrix (repaired Remark 3.1). -/
theorem unique_biorthogonal_jordanQuadruple_of_fixed_coords
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0)
    (ha1 : a11 + ∑ k : Option ι, u k * v k / d k = 0)
    (ha2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0)
    (ha3 : ∑ k : Option ι, u k * v k / (d k) ^ 3 ≠ 0)
    {q01 : ℝ} (hq01 : q01 ≠ 0) (q11 : ℝ) :
    ∃! quad : State ι × State ι × State ι × State ι,
      IsJordanQuadruple (arrowMatrix a11 u v d) quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 ∧
      IsBiorthogonal quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 ∧
      stateV quad.1 = q01 ∧ stateV quad.2.1 = q11 := by
  let S3 := ∑ k : Option ι, u k * v k / (d k) ^ 3
  let S4 := ∑ k : Option ι, u k * v k / (d k) ^ 4
  have hS3 : S3 ≠ 0 := ha3
  let p11 : ℝ := -(1 / (q01 * S3))
  let p01 : ℝ := (p11 * q01 * S4 - p11 * q11 * S3) / (q01 * S3)
  have hqS3 : q01 * S3 ≠ 0 := mul_ne_zero hq01 hS3
  refine ⟨(q0Arrow v d q01, q1Arrow v d q01 q11, p0Arrow u d p11 p01, p1Arrow u d p11),
    ⟨isJordanQuadruple_arrow_of_params a11 u v d hd ha1 ha2 hq01
      (neg_ne_zero.mpr (one_div_ne_zero hqS3)) q11 p01,
    ?_, stateV_q0Arrow v d q01, stateV_q1Arrow v d q01 q11⟩, ?_⟩
  · rw [isBiorthogonal_iff]
    refine ⟨?_, ?_, dotProduct_p1Arrow_q0Arrow u v d ha2 p11 q01, ?_⟩
    · rw [dotProduct_p0Arrow_q0Arrow u v d ha2]
      change -p11 * q01 * S3 = 1; simp only [p11]; field_simp [hq01, hS3]
    · rw [dotProduct_p0Arrow_q1Arrow u v d ha2]
      change -(p01 * q01 + p11 * q11) * S3 + p11 * q01 * S4 = 0
      simp only [p01]; field_simp [hq01, hS3]; ring
    · rw [dotProduct_p1Arrow_q1Arrow u v d ha2]
      change -p11 * q01 * S3 = 1; simp only [p11]; field_simp [hq01, hS3]
  · rintro ⟨q0, q1, p0, p1⟩ ⟨hJ, hB, hq0V, hq1V⟩
    rw [isJordanQuadruple_iff] at hJ; rw [isBiorthogonal_iff] at hB
    rcases hJ with ⟨_, _, hAq0, hAq1, hAp1, hAp0⟩
    have hq0_eq : q0 = q0Arrow v d q01 :=
      hq0V ▸ ((arrowMatrix_mulVec_eq_zero_iff a11 u v d hd q0).mp hAq0).1
    have hq1_eq : q1 = q1Arrow v d q01 q11 := by
      rw [hq0_eq] at hAq1
      exact hq1V ▸ ((arrowMatrix_mulVec_eq_q0_iff a11 u v d hd ha1 q01 q1).mp hAq1).1
    have hp1_eq : p1 = p1Arrow u d (stateV p1) :=
      ((arrowMatrix_transpose_mulVec_eq_zero_iff a11 u v d hd p1).mp hAp1).1
    have hp0_eq : p0 = p0Arrow u d (stateV p1) (stateV p0) := by
      rw [hp1_eq] at hAp0
      exact ((arrowMatrix_transpose_mulVec_eq_p1_iff a11 u v d hd ha1 (stateV p1) p0).mp hAp0).1
    have hp1V : stateV p1 = p11 := by
      have h11 : dotProduct p1 q1 = 1 := hB.2.2.2
      rw [hp1_eq, hq1_eq, dotProduct_p1Arrow_q1Arrow u v d ha2] at h11
      change -stateV p1 * q01 * S3 = 1 at h11
      simp only [p11]; field_simp [hq01, hS3]; linarith
    have hp0V : stateV p0 = p01 := by
      have h01 : dotProduct p0 q1 = 0 := hB.2.1
      rw [hp0_eq, hp1V, hq1_eq, dotProduct_p0Arrow_q1Arrow u v d ha2] at h01
      change -(stateV p0 * q01 + p11 * q11) * S3 + p11 * q01 * S4 = 0 at h01
      simp only [p01]; field_simp [hq01, hS3]; linarith
    have hp1_eq' : p1 = p1Arrow u d p11 := by rwa [hp1V] at hp1_eq
    have hp0_eq' : p0 = p0Arrow u d p11 p01 := by rwa [hp1V, hp0V] at hp0_eq
    exact Prod.ext hq0_eq (Prod.ext hq1_eq (Prod.ext hp0_eq' hp1_eq'))

/-- A biorthogonal length-2 Jordan quadruple exists for `arrowMatrix` iff `a₁₁ + S₁ = 0`,
`1 + S₂ = 0`, and `S₃ ≠ 0`. -/
theorem exists_biorthogonal_jordanQuadruple_arrowMatrix_iff
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, d k ≠ 0) :
    (∃ q0 q1 p0 p1, IsJordanQuadruple (arrowMatrix a11 u v d) q0 q1 p0 p1 ∧
      IsBiorthogonal q0 q1 p0 p1) ↔
      a11 + ∑ k : Option ι, u k * v k / d k = 0 ∧
      1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0 ∧
      ∑ k : Option ι, u k * v k / (d k) ^ 3 ≠ 0 := by
  constructor
  · rintro ⟨q0, q1, p0, p1, hJ, hB⟩
    obtain ⟨ha1, ha2⟩ :=
      (exists_isJordanQuadruple_arrowMatrix_iff a11 u v d hd).mp ⟨q0, q1, p0, p1, hJ⟩
    rw [isJordanQuadruple_iff] at hJ; rw [isBiorthogonal_iff] at hB
    rcases hJ with ⟨_, _, hAq0, hAq1, hAp1, _⟩
    have hq0_eq := ((arrowMatrix_mulVec_eq_zero_iff a11 u v d hd q0).mp hAq0).1
    have hp1_eq := ((arrowMatrix_transpose_mulVec_eq_zero_iff a11 u v d hd p1).mp hAp1).1
    have hq1_eq : q1 = q1Arrow v d (stateV q0) (stateV q1) := by
      rw [hq0_eq] at hAq1
      exact ((arrowMatrix_mulVec_eq_q0_iff a11 u v d hd ha1 (stateV q0) q1).mp hAq1).1
    refine ⟨ha1, ha2, fun h3 ↦ ?_⟩
    have hdot : dotProduct p1 q1 = 1 := hB.2.2.2
    rw [hp1_eq, hq1_eq, dotProduct_p1Arrow_q1Arrow u v d ha2, h3, mul_zero] at hdot
    norm_num at hdot
  · rintro ⟨ha1, ha2, ha3⟩
    obtain ⟨⟨q0, q1, p0, p1⟩, ⟨hJ, hB, _, _⟩, _⟩ :=
      unique_biorthogonal_jordanQuadruple_of_fixed_coords a11 u v d hd ha1 ha2 ha3 one_ne_zero 0
    exact ⟨q0, q1, p0, p1, hJ, hB⟩

/-! ### Part 2: Application to `ConductanceModel` — Jacobian & Theorem 3.1 -/

namespace ConductanceModel

private lemma hasFDerivAt_stateV {ι : Type u} [Finite ι] (x0 : State ι) :
    HasFDerivAt (fun x : State ι ↦ stateV x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx) x0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfn : (fun x : State ι ↦ stateV x) = fun x : State ι ↦ x vIdx := by
    funext x; exact stateV_def x
  rw [hfn]
  exact hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : StateIdx ι ↦ ℝ) vIdx x0

private lemma hasFDerivAt_f1 {ι : Type u} [Finite ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    DifferentiableAt ℝ m.f1 (m.equilibriumState Vstar) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hV : DifferentiableAt ℝ (fun x : State ι ↦ stateV x) (m.equilibriumState Vstar) :=
    (hasFDerivAt_stateV (m.equilibriumState Vstar)).differentiableAt
  have hW : DifferentiableAt ℝ (fun x : State ι ↦ stateW x) (m.equilibriumState Vstar) := by
    have hfn : (fun x : State ι ↦ stateW x) = fun x : State ι ↦ x wIdx := by
      funext x; exact stateW_def x
    rw [hfn]
    exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : StateIdx ι ↦ ℝ) wIdx
      (m.equilibriumState Vstar)).differentiableAt
  have h1 := (differentiableAt_const m.g_L).mul (hV.sub (differentiableAt_const m.V_L))
  have h2 := ((differentiableAt_const m.g_M).mul hW).mul (hV.sub (differentiableAt_const m.V_K))
  have hfn : m.f1 = fun x : State ι ↦ m.I_app - m.g_L * (stateV x - m.V_L) -
      m.g_M * stateW x * (stateV x - m.V_K) + m.I_ion (stateV x) (stateA x) := by
    funext x; exact m.f1_def x
  rw [hfn]
  exact (((differentiableAt_const m.I_app).sub h1).sub h2).add hI

private lemma hasFDerivAt_gate_eq {ι : Type u} [Finite ι]
    (C_M : ℝ) (g_inf tau : ℝ → ℝ) (idx : StateIdx ι) (Vstar : ℝ)
    (x0 : State ι) (hxV : stateV x0 = Vstar) (hxG : x0 idx = g_inf Vstar)
    (h_inf : DifferentiableAt ℝ g_inf Vstar)
    (h_tau : DifferentiableAt ℝ tau Vstar) (htau0 : tau Vstar ≠ 0) :
    HasFDerivAt (fun x : State ι ↦ C_M / tau (stateV x) * (g_inf (stateV x) - x idx))
      ((C_M / tau Vstar) •
        ((deriv g_inf Vstar) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) idx)) x0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have hV := hasFDerivAt_stateV x0
  have hG : HasFDerivAt (fun x : State ι ↦ x idx)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) idx) x0 :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : StateIdx ι ↦ ℝ) idx x0
  have htauV : HasDerivAt (fun V ↦ C_M / tau V)
      (-(C_M * deriv tau Vstar / (tau Vstar) ^ 2)) Vstar := by
    have h1 := (h_tau.hasDerivAt.inv htau0).const_mul C_M
    convert h1 using 1
    · ext V; simp [div_eq_mul_inv]
    · ring
  have hfactor1 : HasFDerivAt (fun x : State ι ↦ C_M / tau (stateV x))
      ((-(C_M * deriv tau Vstar / (tau Vstar) ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx) x0 :=
    htauV.comp_hasFDerivAt_of_eq x0 hV hxV.symm
  have hinfF : HasFDerivAt (fun x : State ι ↦ g_inf (stateV x))
      ((deriv g_inf Vstar) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx) x0 :=
    h_inf.hasDerivAt.comp_hasFDerivAt_of_eq x0 hV hxV.symm
  have hmul := hfactor1.mul (hinfF.sub hG)
  convert hmul using 1
  ext v
  simp [hxV, hxG]

/-- Partial derivative identities Eq. (8) for `f_2` at equilibrium. -/
lemma partialDeriv_f2_equilibriumState {ι : Type u} [Finite ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0) :
    partialDeriv m.f2 vIdx (m.equilibriumState Vstar) =
      m.C_M / m.r Vstar * deriv m.w_inf Vstar ∧
    partialDeriv m.f2 wIdx (m.equilibriumState Vstar) = -(m.C_M / m.r Vstar) ∧
    ∀ j : ι, partialDeriv m.f2 (aIdx j) (m.equilibriumState Vstar) = 0 := by
  have hfn : m.f2 = fun x : State ι ↦ m.C_M / m.r (stateV x) * (m.w_inf (stateV x) - x wIdx) := by
    funext x; rw [m.f2_def, stateW_def]
  have hf := hasFDerivAt_gate_eq m.C_M m.w_inf m.r wIdx Vstar (m.equilibriumState Vstar)
    (stateV_equilibriumState m Vstar) (by simpa [stateW_def] using stateW_equilibriumState m Vstar)
    hw hr hr0
  have hfd : fderiv ℝ m.f2 (m.equilibriumState Vstar) =
      (m.C_M / m.r Vstar) •
        ((deriv m.w_inf Vstar) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) wIdx) := by
    rw [hfn]; exact hf.fderiv
  refine ⟨by simp [partialDeriv_def, hfd], by simp [partialDeriv_def, hfd],
    fun j ↦ by simp [partialDeriv_def, hfd]⟩

/-- Partial derivative identities Eq. (8) for `f_{3,j}` at equilibrium. -/
lemma partialDeriv_f3_equilibriumState {ι : Type u} [Finite ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (j : ι)
    (ha : DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : m.tau j Vstar ≠ 0) :
    partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) =
      m.C_M / m.tau j Vstar * deriv (m.a_inf j) Vstar ∧
    partialDeriv (m.f3 j) wIdx (m.equilibriumState Vstar) = 0 ∧
    ∀ k : ι, partialDeriv (m.f3 j) (aIdx k) (m.equilibriumState Vstar) =
      if k = j then -(m.C_M / m.tau j Vstar) else 0 := by
  have hfn : m.f3 j =
      fun x : State ι ↦ m.C_M / m.tau j (stateV x) * (m.a_inf j (stateV x) - x (aIdx j)) := by
    funext x; rw [m.f3_def, stateA_def]
  have hf := hasFDerivAt_gate_eq m.C_M (m.a_inf j) (m.tau j) (aIdx j) Vstar
    (m.equilibriumState Vstar) (stateV_equilibriumState m Vstar)
    (by simp [equilibriumState_def]) ha ht ht0
  have hfd : fderiv ℝ (m.f3 j) (m.equilibriumState Vstar) =
      (m.C_M / m.tau j Vstar) •
        ((deriv (m.a_inf j) Vstar) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) vIdx -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx ι ↦ ℝ) (aIdx j)) := by
    rw [hfn]; exact hf.fderiv
  refine ⟨by simp [partialDeriv_def, hfd], by simp [partialDeriv_def, hfd], fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; simp [partialDeriv_def, hfd]
  · simp [partialDeriv_def, hfd, hkj, Ne.symm hkj]

/-- The Jacobian matrix at `E^* = (V^*, w_∞(V^*), a_∞(V^*))` has exact arrowhead form. -/
theorem jacobianMatrix_equilibriumState {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    m.jacobianMatrix (m.equilibriumState Vstar) =
      arrowMatrix
        (partialDeriv m.f1 vIdx (m.equilibriumState Vstar))
        (Option.elim'
          (partialDeriv m.f1 wIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar)))
        (Option.elim'
          (partialDeriv m.f2 vIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar)))
        (Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar)) := by
  let E := m.equilibriumState Vstar
  have hfv : (fun x : State ι ↦ m.vectorField x vIdx) = m.f1 := by
    funext x; exact m.vectorField_vIdx x
  have hfw : (fun x : State ι ↦ m.vectorField x wIdx) = m.f2 := by
    funext x; exact m.vectorField_wIdx x
  have hfa : ∀ j : ι, (fun x : State ι ↦ m.vectorField x (aIdx j)) = m.f3 j := fun j ↦ by
    funext x; exact m.vectorField_aIdx x j
  have hcomp : ∀ k : StateIdx ι, DifferentiableAt ℝ (fun x : State ι ↦ m.vectorField x k) E := by
    rintro (⟨⟩ | (_ | j))
    · change DifferentiableAt ℝ (fun x : State ι ↦ m.vectorField x vIdx) E
      rw [hfv]; exact hasFDerivAt_f1 m Vstar hI
    · change DifferentiableAt ℝ (fun x : State ι ↦ m.vectorField x wIdx) E
      rw [hfw]
      have hfn : m.f2 =
          fun x : State ι ↦ m.C_M / m.r (stateV x) * (m.w_inf (stateV x) - x wIdx) := by
        funext x; rw [m.f2_def, stateW_def]
      rw [hfn]
      exact (hasFDerivAt_gate_eq m.C_M m.w_inf m.r wIdx Vstar E (stateV_equilibriumState m Vstar)
        (by simpa [E, stateW_def] using stateW_equilibriumState m Vstar) hw hr hr0).differentiableAt
    · change DifferentiableAt ℝ (fun x : State ι ↦ m.vectorField x (aIdx j)) E
      rw [hfa j]
      have hfn : m.f3 j =
          fun x : State ι ↦ m.C_M / m.tau j (stateV x) * (m.a_inf j (stateV x) - x (aIdx j)) := by
        funext x; rw [m.f3_def, stateA_def]
      rw [hfn]
      exact (hasFDerivAt_gate_eq m.C_M (m.a_inf j) (m.tau j) (aIdx j) Vstar E
        (stateV_equilibriumState m Vstar) (by simp [E, equilibriumState_def])
        (ha j) (ht j) (ht0 j)).differentiableAt
  have hentry : ∀ i j : StateIdx ι,
      m.jacobianMatrix E i j = partialDeriv (fun x ↦ m.vectorField x i) j E := by
    intro i j
    have hmul := congrFun (m.jacobianMatrix_mulVec E (Pi.single j 1)) i
    have hcol : (m.jacobianMatrix E *ᵥ Pi.single j 1) i = m.jacobianMatrix E i j := by
      simp [Matrix.mulVec_single]
    rw [hcol, jacobianCLM_def, fderiv_pi hcomp, ContinuousLinearMap.pi_apply] at hmul
    rw [partialDeriv_def]
    exact hmul
  have hf2 := partialDeriv_f2_equilibriumState m Vstar hw hr hr0
  have hf3 := fun j ↦ partialDeriv_f3_equilibriumState m Vstar j (ha j) (ht j) (ht0 j)
  ext i j
  rw [hentry i j]
  rcases i with ⟨⟩ | (_ | i) <;> rcases j with ⟨⟩ | (_ | j)
  · change partialDeriv (fun x ↦ m.vectorField x vIdx) vIdx E = _
    rw [hfv]; simp [arrowMatrix_def, E]
  · change partialDeriv (fun x ↦ m.vectorField x vIdx) wIdx E = _
    rw [hfv]; simp [arrowMatrix_def, E]
  · change partialDeriv (fun x ↦ m.vectorField x vIdx) (aIdx j) E = _
    rw [hfv]; simp [arrowMatrix_def, E]
  · change partialDeriv (fun x ↦ m.vectorField x wIdx) vIdx E = _
    rw [hfw]; simp [arrowMatrix_def, E]
  · change partialDeriv (fun x ↦ m.vectorField x wIdx) wIdx E = _
    rw [hfw]; simpa [arrowMatrix_def, E] using hf2.2.1
  · change partialDeriv (fun x ↦ m.vectorField x wIdx) (aIdx j) E = _
    rw [hfw]; simpa [arrowMatrix_def, E] using hf2.2.2 j
  · change partialDeriv (fun x ↦ m.vectorField x (aIdx i)) vIdx E = _
    rw [hfa i]; simp [arrowMatrix_def, E]
  · change partialDeriv (fun x ↦ m.vectorField x (aIdx i)) wIdx E = _
    rw [hfa i]; simpa [arrowMatrix_def, E] using (hf3 i).2.1
  · change partialDeriv (fun x ↦ m.vectorField x (aIdx i)) (aIdx j) E = _
    rw [hfa i]
    by_cases hij : i = j
    · subst hij; simpa [arrowMatrix_def, E] using (hf3 i).2.2 i
    · simpa [arrowMatrix_def, E, hij, Ne.symm hij] using (hf3 i).2.2 j

/-- Chain-rule identity relating `I_∞'(V^*)` to the arrowhead sum `a₁₁ + S₁`
(Eq. (9)). -/
theorem deriv_I_inf_eq_btConA1_alther {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : m.C_M ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    deriv m.I_inf Vstar =
      partialDeriv m.f1 vIdx (m.equilibriumState Vstar) +
      m.r Vstar / m.C_M * partialDeriv m.f1 wIdx (m.equilibriumState Vstar) *
        partialDeriv m.f2 vIdx (m.equilibriumState Vstar) +
      (1 / m.C_M) * ∑ j : ι,
        partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) * m.tau j Vstar *
        partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) := by
  let E := m.equilibriumState Vstar
  have hcurve : HasDerivAt m.equilibriumState
      (mkState 1 (deriv m.w_inf Vstar) (fun j ↦ deriv (m.a_inf j) Vstar)) Vstar := by
    rw [hasDerivAt_pi]
    rintro (⟨⟩ | (_ | j))
    · simpa [equilibriumState_def] using hasDerivAt_id' Vstar
    · simpa [equilibriumState_def] using hw.hasDerivAt
    · simpa [equilibriumState_def] using (ha j).hasDerivAt
  have hcomp : HasDerivAt (fun V ↦ m.f1 (m.equilibriumState V))
      (fderiv ℝ m.f1 E (mkState 1 (deriv m.w_inf Vstar) (fun j ↦ deriv (m.a_inf j) Vstar)))
      Vstar := (hasFDerivAt_f1 m Vstar hI).hasFDerivAt.comp_hasDerivAt Vstar hcurve
  have hIeq : (fun V ↦ m.f1 (m.equilibriumState V)) = m.I_inf := funext (f1_equilibriumState m)
  rw [hIeq] at hcomp
  have hv_decomp : mkState 1 (deriv m.w_inf Vstar) (fun j ↦ deriv (m.a_inf j) Vstar) =
      Pi.single vIdx 1 + deriv m.w_inf Vstar • Pi.single wIdx 1 +
        ∑ j : ι, deriv (m.a_inf j) Vstar • Pi.single (aIdx j) 1 := by
    funext k
    rcases k with ⟨⟩ | (_ | j)
    · simp [vIdx_def, wIdx_def, aIdx_def]
    · simp [vIdx_def, wIdx_def, aIdx_def]
    · simp [vIdx_def, wIdx_def, aIdx_def, Pi.single_apply]
  have hderiv : deriv m.I_inf Vstar =
      partialDeriv m.f1 vIdx E +
      partialDeriv m.f1 wIdx E * deriv m.w_inf Vstar +
      ∑ j : ι, partialDeriv m.f1 (aIdx j) E * deriv (m.a_inf j) Vstar := by
    rw [hcomp.deriv, hv_decomp, map_add, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, partialDeriv_def]
    rw [mul_comm (deriv m.w_inf Vstar)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hderiv]
  have hf2 := (partialDeriv_f2_equilibriumState m Vstar hw hr hr0).1
  have hf3 := fun j ↦ (partialDeriv_f3_equilibriumState m Vstar j (ha j) (ht j) (ht0 j)).1
  have hw_term : m.r Vstar / m.C_M * partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E =
      partialDeriv m.f1 wIdx E * deriv m.w_inf Vstar := by
    rw [hf2]; field_simp [hC, hr0]
  have ha_term : (1 / m.C_M) * ∑ j : ι,
      partialDeriv m.f1 (aIdx j) E * m.tau j Vstar * partialDeriv (m.f3 j) vIdx E =
      ∑ j : ι, partialDeriv m.f1 (aIdx j) E * deriv (m.a_inf j) Vstar := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf3 j]
    have htj := ht0 j
    field_simp [hC, htj]
  rw [hw_term, ha_term]

private lemma bt_sums_arrow_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (hC : m.C_M ≠ 0)
    (hr0 : m.r Vstar ≠ 0) (ht0 : ∀ j, m.tau j Vstar ≠ 0) :
    let E := m.equilibriumState Vstar
    let u := Option.elim' (partialDeriv m.f1 wIdx E) (fun j ↦ partialDeriv m.f1 (aIdx j) E)
    let v := Option.elim' (partialDeriv m.f2 vIdx E) (fun j ↦ partialDeriv (m.f3 j) vIdx E)
    let d := Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar)
    (∀ k, d k ≠ 0) ∧
    (∑ k : Option ι, u k * v k / d k =
      m.r Vstar / m.C_M * partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E +
      (1 / m.C_M) * ∑ j : ι,
        partialDeriv m.f1 (aIdx j) E * m.tau j Vstar * partialDeriv (m.f3 j) vIdx E) ∧
    (1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 =
      1 + (m.r Vstar) ^ 2 / m.C_M ^ 2 *
        partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E +
      (1 / m.C_M ^ 2) * ∑ j : ι,
        partialDeriv m.f1 (aIdx j) E * (m.tau j Vstar) ^ 2 * partialDeriv (m.f3 j) vIdx E) ∧
    (∑ k : Option ι, u k * v k / (d k) ^ 3 =
      (m.r Vstar) ^ 3 / m.C_M ^ 3 *
        partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E +
      (1 / m.C_M ^ 3) * ∑ j : ι,
        partialDeriv m.f1 (aIdx j) E * (m.tau j Vstar) ^ 3 * partialDeriv (m.f3 j) vIdx E) := by
  intro E u v d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · exact div_ne_zero hC hr0
    · exact div_ne_zero hC (ht0 j)
  · rw [Fintype.sum_option, Finset.mul_sum]
    simp only [u, v, d, Option.elim'_none, Option.elim'_some]
    congr 1
    · field_simp [hC, hr0]
    · refine Finset.sum_congr rfl fun j _ ↦ by have htj := ht0 j; field_simp [hC, htj]
  · rw [Fintype.sum_option, Finset.mul_sum]
    simp only [u, v, d, Option.elim'_none, Option.elim'_some]
    have h1 : partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E / (m.C_M / m.r Vstar) ^ 2 =
        (m.r Vstar) ^ 2 / m.C_M ^ 2 * partialDeriv m.f1 wIdx E * partialDeriv m.f2 vIdx E := by
      field_simp [hC, hr0]
    have h2 : ∑ j : ι, partialDeriv m.f1 (aIdx j) E * partialDeriv (m.f3 j) vIdx E /
          (m.C_M / m.tau j Vstar) ^ 2 =
        ∑ j : ι, (1 / m.C_M ^ 2) *
          (partialDeriv m.f1 (aIdx j) E * (m.tau j Vstar) ^ 2 * partialDeriv (m.f3 j) vIdx E) :=
      Finset.sum_congr rfl fun j _ ↦ by have htj := ht0 j; field_simp [hC, htj]
    rw [h1, h2]; ring
  · rw [Fintype.sum_option, Finset.mul_sum]
    simp only [u, v, d, Option.elim'_none, Option.elim'_some]
    congr 1
    · field_simp [hC, hr0]
    · refine Finset.sum_congr rfl fun j _ ↦ by have htj := ht0 j; field_simp [hC, htj]

/-- Conditions Eq. (6) and Eq. (7) characterize algebraic multiplicity `≥ 2` with
geometric multiplicity `1`, and equivalently the existence of a length-2 Jordan quadruple. -/
theorem two_le_rootMultiplicity_and_finrank_ker_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : m.C_M ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    (2 ≤ (m.jacobianMatrix (m.equilibriumState Vstar)).charpoly.rootMultiplicity 0 ∧
      Module.finrank ℝ
        (LinearMap.ker (m.jacobianMatrix (m.equilibriumState Vstar)).toLin') = 1 ↔
      m.btConA1 Vstar ∧ m.btConA2 Vstar) ∧
    ((∃ q0 q1 p0 p1, IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar)) q0 q1 p0 p1) ↔
      m.btConA1 Vstar ∧ m.btConA2 Vstar) := by
  rw [jacobianMatrix_equilibriumState m Vstar hw hr hr0 ha ht ht0 hI]
  obtain ⟨hd, hS1, hS2, _⟩ := bt_sums_arrow_eq m Vstar hC hr0 ht0
  have hI' := deriv_I_inf_eq_btConA1_alther m Vstar hC hw hr hr0 ha ht ht0 hI
  have ha1_eq : partialDeriv m.f1 vIdx (m.equilibriumState Vstar) +
      ∑ k : Option ι,
        Option.elim' (partialDeriv m.f1 wIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar)) k *
        Option.elim' (partialDeriv m.f2 vIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar)) k /
        Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar) k =
      deriv m.I_inf Vstar := by rw [hS1, hI']; ring
  rw [two_le_rootMultiplicity_zero_iff _ _ _ _ hd, finrank_ker_arrowMatrix_eq_one_iff _ _ _ _ hd,
    exists_isJordanQuadruple_arrowMatrix_iff _ _ _ _ hd, ha1_eq, hS2, btConA1_def, btConA2_def]
  exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩, Iff.rfl⟩

/-- Repaired Theorem 3.1: `E^*` is an ordinary Bogdanov–Takens point iff `I_∞(V^*) = 0`,
Eq. (6), Eq. (7), and `btNonDegeneracy` (`Δ₂''(0) ≠ 0`) all hold; in that case, fixing
`stateV q0 = q01 ≠ 0` and `stateV q1 = q11` uniquely determines a biorthogonal generalized
eigenvector quadruple. -/
theorem theorem_BTpoint {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : m.C_M ≠ 0)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : m.r Vstar ≠ 0)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, m.tau j Vstar ≠ 0)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar)) :
    (m.IsOrdinaryBTPoint Vstar ↔
      m.I_inf Vstar = 0 ∧ m.btConA1 Vstar ∧ m.btConA2 Vstar ∧ m.btNonDegeneracy Vstar) ∧
    (m.IsOrdinaryBTPoint Vstar → ∀ {q01 : ℝ}, q01 ≠ 0 → ∀ q11 : ℝ,
      ∃! quad : State ι × State ι × State ι × State ι,
        IsJordanQuadruple (m.jacobianMatrix (m.equilibriumState Vstar))
          quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 ∧
        IsBiorthogonal quad.1 quad.2.1 quad.2.2.1 quad.2.2.2 ∧
        stateV quad.1 = q01 ∧ stateV quad.2.1 = q11) := by
  have hJ := jacobianMatrix_equilibriumState m Vstar hw hr hr0 ha ht ht0 hI
  obtain ⟨hd, hS1, hS2, hS3⟩ := bt_sums_arrow_eq m Vstar hC hr0 ht0
  have hI' := deriv_I_inf_eq_btConA1_alther m Vstar hC hw hr hr0 ha ht ht0 hI
  have ha1_eq : partialDeriv m.f1 vIdx (m.equilibriumState Vstar) +
      ∑ k : Option ι,
        Option.elim' (partialDeriv m.f1 wIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar)) k *
        Option.elim' (partialDeriv m.f2 vIdx (m.equilibriumState Vstar))
          (fun j ↦ partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar)) k /
        Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar) k =
      deriv m.I_inf Vstar := by rw [hS1, hI']; ring
  have hiff : m.IsOrdinaryBTPoint Vstar ↔
      m.I_inf Vstar = 0 ∧ m.btConA1 Vstar ∧ m.btConA2 Vstar ∧ m.btNonDegeneracy Vstar := by
    rw [isOrdinaryBTPoint_iff, hJ, rootMultiplicity_zero_eq_two_iff _ _ _ _ hd,
      finrank_ker_arrowMatrix_eq_one_iff _ _ _ _ hd, ha1_eq, hS2, hS3,
      btConA1_def, btConA2_def, btNonDegeneracy_def]
    tauto
  refine ⟨hiff, fun hBT q01 hq01 q11 ↦ ?_⟩
  obtain ⟨_, ha1, ha2, ha3⟩ := hiff.mp hBT
  rw [btConA1_def] at ha1; rw [btConA2_def] at ha2; rw [btNonDegeneracy_def] at ha3
  rw [hJ]
  exact unique_biorthogonal_jordanQuadruple_of_fixed_coords _ _ _ _ hd
    (ha1_eq.trans ha1) (hS2.trans ha2) (hS3.trans_ne ha3) hq01 q11

/-- For a 3-dimensional (`Unique ι`) arrowhead matrix with `a₁₁ < 0` and positive diagonal rates
`d_k > 0`, the double-root conditions `a₁₁ + S₁ = 0` and `1 + S₂ = 0` automatically force
`S₃ ≠ 0`. -/
theorem btNonDegeneracy_arrow_of_unique {ι : Type u} [Unique ι]
    (a11 : ℝ) (u v d : Option ι → ℝ) (hd : ∀ k, 0 < d k) (ha11 : a11 < 0)
    (h1 : a11 + ∑ k : Option ι, u k * v k / d k = 0)
    (h2 : 1 + ∑ k : Option ι, u k * v k / (d k) ^ 2 = 0) :
    ∑ k : Option ι, u k * v k / (d k) ^ 3 ≠ 0 := by
  intro h3
  let j0 : ι := default
  have hsum_opt : ∀ f : Option ι → ℝ, ∑ k : Option ι, f k = f none + f (some j0) := fun f ↦ by
    rw [Fintype.sum_option, Finset.univ_unique, Finset.sum_singleton]
  rw [hsum_opt] at h1 h2 h3
  let x := u none * v none / d none
  let y := u (some j0) * v (some j0) / d (some j0)
  let r1 := 1 / d none
  let r2 := 1 / d (some j0)
  have hxy : x + y = -a11 := by change a11 + (x + y) = 0 at h1; linarith
  have hxr : x * r1 + y * r2 = -1 := by
    have : u none * v none / (d none) ^ 2 + u (some j0) * v (some j0) / (d (some j0)) ^ 2 =
        x * r1 + y * r2 := by simp only [x, y, r1, r2]; ring
    linarith
  have hxr2 : x * r1 ^ 2 + y * r2 ^ 2 = 0 := by
    have : u none * v none / (d none) ^ 3 + u (some j0) * v (some j0) / (d (some j0)) ^ 3 =
        x * r1 ^ 2 + y * r2 ^ 2 := by simp only [x, y, r1, r2]; ring
    linarith
  have hcomb : r1 * r2 * (x + y) - (r1 + r2) * (x * r1 + y * r2) +
      (x * r1 ^ 2 + y * r2 ^ 2) = 0 := by ring
  rw [hxy, hxr, hxr2] at hcomb
  have hr1 : 0 < r1 := div_pos zero_lt_one (hd none)
  have hr2 : 0 < r2 := div_pos zero_lt_one (hd (some j0))
  have hpos : 0 < r1 * r2 * (-a11) := mul_pos (mul_pos hr1 hr2) (by linarith)
  linarith

/-- For a 3-dimensional (`Unique ι`) conductance-based neuron model with `C_M > 0`, positive
time constants `r(V^*) > 0`, `τ(V^*) > 0`, and `∂f₁/∂V(E^*) < 0`, conditions Eq. (6) and
Eq. (7) automatically imply `btNonDegeneracy` (so triple-zero eigenvalues cannot occur in
dimension `3`). -/
theorem btNonDegeneracy_of_unique {ι : Type u} [Unique ι]
    (m : ConductanceModel ι) (Vstar : ℝ)
    (hC : 0 < m.C_M)
    (hw : DifferentiableAt ℝ m.w_inf Vstar)
    (hr : DifferentiableAt ℝ m.r Vstar) (hr0 : 0 < m.r Vstar)
    (ha : ∀ j, DifferentiableAt ℝ (m.a_inf j) Vstar)
    (ht : ∀ j, DifferentiableAt ℝ (m.tau j) Vstar) (ht0 : ∀ j, 0 < m.tau j Vstar)
    (hI : DifferentiableAt ℝ (fun x : State ι ↦ m.I_ion (stateV x) (stateA x))
      (m.equilibriumState Vstar))
    (ha11 : partialDeriv m.f1 vIdx (m.equilibriumState Vstar) < 0)
    (hA1 : m.btConA1 Vstar) (hA2 : m.btConA2 Vstar) :
    m.btNonDegeneracy Vstar := by
  obtain ⟨_, hS1, hS2, hS3⟩ := bt_sums_arrow_eq m Vstar (ne_of_gt hC) (ne_of_gt hr0)
    (fun j ↦ ne_of_gt (ht0 j))
  have hI' := deriv_I_inf_eq_btConA1_alther m Vstar (ne_of_gt hC) hw hr (ne_of_gt hr0)
    ha ht (fun j ↦ ne_of_gt (ht0 j)) hI
  rw [btConA1_def] at hA1; rw [btConA2_def] at hA2; rw [btNonDegeneracy_def, ← hS3]
  have hd_pos : ∀ k : Option ι,
      0 < Option.elim' (m.C_M / m.r Vstar) (fun j ↦ m.C_M / m.tau j Vstar) k := by
    rintro (_ | j)
    · exact div_pos hC hr0
    · exact div_pos hC (ht0 j)
  refine btNonDegeneracy_arrow_of_unique _ _ _ _ hd_pos ha11 ?_ (hS2.trans hA2)
  rw [hS1]
  linarith

end ConductanceModel

end

end Papers.arxiv_2008_01845
