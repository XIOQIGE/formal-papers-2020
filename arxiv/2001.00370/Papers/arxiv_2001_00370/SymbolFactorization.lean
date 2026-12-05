module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2001_00370.Dispersion

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant Factorization of the `(d + 4) × (d + 4)` Poroelastic-Chemical Symbol Matrix

Proves the full arbitrary-dimension dispersion factorization theorem (`det_symbolMatrix_eq`) for
the linearized Fourier–Laplace symbol matrix defined in `Dispersion.lean` (Section 2.1 of
`arXiv:2001.00370`, `z-for-arxiv.tex:413`):

1. Block determinant reduction (`det_four_sparse`, `det_five_sparse`, `det_five_reduced`) for the
   aligned longitudinal-fluid-chemical `5 × 5` core, matching `dispersionEvalP2`.
2. Block-triangular decoupling (`det_symbolMatrix_aligned`) when the wavevector `k` aligns with
   the first coordinate axis, extracting `(shearDispersionEval ...)^n * dispersionEvalP2 ...`.
3. General `1 ≤ d` Householder orthogonal similarity (`det_symbolMatrix_eq`) aligning any
   nonzero wavevector `k : Fin d → ℝ` with `e₀`.

## Main declarations

* `det_symbolMatrix_eq`.

## Source correspondence

- `z-for-arxiv.tex`, Section 2.1 (`eq:la-poly`, line 413:
  `P(φ; k²) = P₁(φ; k²)^(d - 1) P₂(φ; k²)`).

## Formalization Notes

None (Section 2.1 `A₂` isotropic erratum is handled in `Dispersion.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open Matrix
open scoped Matrix

section SymbolDeterminantFactorization

private lemma det_four_sparse {R : Type*} [CommRing R]
    (a00 a01 a02 a03 a10 a11 a20 a22 a23 a30 a32 a33 : R) :
    (Matrix.of fun (i j : Fin 4) ↦ match i, j with
      | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
      | 1, 0 => a10 | 1, 1 => a11
      | 2, 0 => a20 | 2, 2 => a22 | 2, 3 => a23
      | 3, 0 => a30 | 3, 2 => a32 | 3, 3 => a33
      | _, _ => 0).det =
    (a11 * a00 - a01 * a10) * (a22 * a33 - a23 * a32) +
      a11 * (-a02 * (a20 * a33 - a23 * a30) + a03 * (a20 * a32 - a22 * a30)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
  norm_num [Fin.succAbove]
  ring

private lemma det_five_sparse {R : Type*} [CommRing R]
    (m00 m02 m03 m04 m11 m12 m20 m21 m30 m33 m34 m40 m43 m44 : R) :
    (Matrix.of fun (i j : Fin 5) ↦ match i, j with
      | 0, 0 => m00 | 0, 2 => m02 | 0, 3 => m03 | 0, 4 => m04
      | 1, 1 => m11 | 1, 2 => m12
      | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => 1
      | 3, 0 => m30 | 3, 3 => m33 | 3, 4 => m34
      | 4, 0 => m40 | 4, 3 => m43 | 4, 4 => m44
      | _, _ => 0).det =
    ((m11 - m12 * m21) * m00 - m11 * m02 * m20) * (m33 * m44 - m34 * m43) +
      (m11 - m12 * m21) *
        (-m03 * (m30 * m44 - m34 * m40) + m04 * (m30 * m43 - m33 * m40)) := by
  let M : Matrix (Fin 5) (Fin 5) R := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => m00 | 0, 2 => m02 | 0, 3 => m03 | 0, 4 => m04
    | 1, 1 => m11 | 1, 2 => m12
    | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => 1
    | 3, 0 => m30 | 3, 3 => m33 | 3, 4 => m34
    | 4, 0 => m40 | 4, 3 => m43 | 4, 4 => m44
    | _, _ => 0
  let M1 : Matrix (Fin 5) (Fin 5) R := M.updateRow 0 (M 0 + (-m02) • M 2)
  let M2 : Matrix (Fin 5) (Fin 5) R := M1.updateRow 1 (M1 1 + (-m12) • M1 2)
  have hdet1 : M1.det = M.det := Matrix.det_updateRow_add_smul_self M (by decide) (-m02)
  have hdet2 : M2.det = M1.det := Matrix.det_updateRow_add_smul_self M1 (by decide) (-m12)
  let e : Fin 1 ⊕ Fin 4 ≃ Fin 5 :=
    { toFun := fun x ↦ match x with
        | Sum.inl _ => 2
        | Sum.inr 0 => 0
        | Sum.inr 1 => 1
        | Sum.inr 2 => 3
        | Sum.inr 3 => 4
      invFun := fun i ↦ match i with
        | 0 => Sum.inr 0
        | 1 => Sum.inr 1
        | 2 => Sum.inl 0
        | 3 => Sum.inr 2
        | 4 => Sum.inr 3
      left_inv := fun x ↦ by
        rcases x with a | j
        · fin_cases a; rfl
        · fin_cases j <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let N₄ : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun (i j : Fin 4) ↦ match i, j with
      | 0, 0 => m00 - m02 * m20
      | 0, 1 => -(m02 * m21)
      | 0, 2 => m03
      | 0, 3 => m04
      | 1, 0 => -(m12 * m20)
      | 1, 1 => m11 - m12 * m21
      | 2, 0 => m30
      | 2, 2 => m33
      | 2, 3 => m34
      | 3, 0 => m40
      | 3, 2 => m43
      | 3, 3 => m44
      | _, _ => 0
  have hsub : M2.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R)
      (Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦ match j with
        | 0 => m20 | 1 => m21 | _ => 0) 0 N₄ := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [e, M2, M1, M]
    · fin_cases a; fin_cases b <;> simp [e, M2, M1, M]
    · fin_cases b; fin_cases a <;> simp [e, M2, M1, M]
    · fin_cases a <;> fin_cases b <;> simp [e, M2, M1, M, N₄] <;> ring
  have hdet_eq : M.det = N₄.det := by
    rw [← hdet1, ← hdet2, ← Matrix.det_submatrix_equiv_self e M2, hsub,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  change M.det = _
  rw [hdet_eq, det_four_sparse]
  ring

private lemma det_five_reduced (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ) (θ₁ θ₂ : ℂ)
    (r : ℝ) (hatUK φ : ℂ) (hlam : lam ≠ 0) (hη : η ≠ 0) (hbs : β₂ + β₃ ≠ 0) :
    (Matrix.of fun (i j : Fin 5) ↦ match i, j with
      | 0, 0 => (ρ : ℂ) * φ ^ 2 + ((2 * μ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
      | 0, 2 => Complex.I * (r : ℂ)
      | 0, 3 => -(hatUK * θ₁)
      | 0, 4 => -(hatUK * θ₂)
      | 1, 1 => ((c₀ + α ^ 2 / lam : ℝ) : ℂ) * φ + ((κ / η : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
      | 1, 2 => -((α / lam : ℝ) : ℂ) * φ
      | 2, 0 => (lam : ℂ) * Complex.I * (r : ℂ)
      | 2, 1 => -(α : ℂ)
      | 2, 2 => 1
      | 3, 0 => -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
      | 3, 3 => φ + (D₁ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)
      | 3, 4 => -((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
      | 4, 0 => -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
      | 4, 3 => -((-(2 * β₁ * β₃) / (β₂ + β₃) : ℝ) : ℂ)
      | 4, 4 => φ + (D₂ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((-β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
      | _, _ => 0).det =
      dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ (r ^ 2) (hatUK * (r : ℂ)) φ := by
  rw [det_five_sparse]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hbsC : (β₂ : ℂ) + (β₃ : ℂ) ≠ 0 := by exact_mod_cast hbs
  set m11 := ((c₀ + α ^ 2 / lam : ℝ) : ℂ) * φ + ((κ / η : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
  set m12 := -((α / lam : ℝ) : ℂ) * φ
  set m21 := -(α : ℂ)
  set m00 := (ρ : ℂ) * φ ^ 2 + ((2 * μ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
  set m02 := Complex.I * (r : ℂ)
  set m20 := (lam : ℂ) * Complex.I * (r : ℂ)
  set m33 := φ + (D₁ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)
  set m34 := -((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
  set m43 := -((-(2 * β₁ * β₃) / (β₂ + β₃) : ℝ) : ℂ)
  set m44 := φ + (D₂ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((-β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
  set m30 := -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
  set m40 := -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
  set S : ℂ := ((κ / η : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
  set K : ℂ := ((c₀ * (2 * μ + lam) + α ^ 2 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
  set L : ℂ := ((κ / η * (2 * μ + lam) : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ 2
  have hm11_sub : m11 - m12 * m21 = (c₀ : ℂ) * φ + S := by
    dsimp [m11, m12, m21, S]; push_cast; field_simp [hlamC]; ring
  have hm02_20 : m02 * m20 = -((lam : ℂ) * ((r ^ 2 : ℝ) : ℂ)) := by
    dsimp [m02, m20]
    push_cast
    rw [show Complex.I * (r : ℂ) * ((lam : ℂ) * Complex.I * (r : ℂ)) =
        (lam : ℂ) * (r : ℂ) ^ 2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
    ring
  have hporo : (m11 - m12 * m21) * m00 - m11 * m02 * m20 =
      (c₀ : ℂ) * (ρ : ℂ) * φ ^ 3 + (ρ : ℂ) * S * φ ^ 2 + K * φ + L := by
    rw [hm11_sub, mul_assoc m11 m02 m20, hm02_20]
    dsimp [m11, m00, S, K, L]
    push_cast
    field_simp [hlamC, hηC]
    ring
  have hchem : m33 * m44 - m34 * m43 =
      φ ^ 2 + ((D₁ + D₂ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) * φ -
        ((β₁ * betaC β₂ β₃ : ℝ) : ℂ) * φ + ((D₁ * D₂ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ 2 -
        ((β₁ * betaDC D₁ D₂ β₂ β₃ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
        ((β₁ ^ 2 * (β₂ + β₃) ^ 2 : ℝ) : ℂ) := by
    dsimp [m33, m44, m34, m43]
    rw [betaC_def, betaDC_def]
    push_cast
    field_simp [hbsC]
    ring
  have hcoup : (m11 - m12 * m21) *
      (-(-(hatUK * θ₁)) * (m30 * m44 - m34 * m40) +
        (-(hatUK * θ₂)) * (m30 * m43 - m33 * m40)) =
      -Complex.I * (γ : ℂ) * (hatUK * (r : ℂ)) * (c₀ : ℂ) *
        ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ + (steadyStateW2 β₂ β₃ : ℂ) * θ₂) * φ ^ 3 -
      Complex.I * (γ : ℂ) * (hatUK * (r : ℂ)) *
        ((((κ / η : ℝ) : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ +
            (steadyStateW2 β₂ β₃ : ℂ) * θ₂) +
            (c₀ : ℂ) * ((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
              (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ))) * ((r ^ 2 : ℝ) : ℂ) +
          (c₀ : ℂ) * (-(steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
            (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
            (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
            (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ))) * φ ^ 2 -
      Complex.I * ((κ * γ / η : ℝ) : ℂ) * (hatUK * (r : ℂ)) *
        (((steadyStateW1 β₂ β₃ : ℂ) * θ₁ * (D₂ : ℂ) +
            (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * (D₁ : ℂ)) * ((r ^ 2 : ℝ) : ℂ) -
          (steadyStateW1 β₂ β₃ : ℂ) * θ₂ * ((2 * β₁ * β₃ / (β₂ + β₃) : ℝ) : ℂ) +
          (steadyStateW2 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) +
          (steadyStateW1 β₂ β₃ : ℂ) * θ₁ * ((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ) -
          (steadyStateW2 β₂ β₃ : ℂ) * θ₂ * ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)) *
        ((r ^ 2 : ℝ) : ℂ) * φ := by
    rw [hm11_sub]
    dsimp [m30, m40, m44, m34, m43, m33, S]
    push_cast
    ring
  rw [hporo, hchem, hcoup]
  simp only [dispersionEvalP2_def, coeffA5_def, coeffA4_def, coeffA3_def, coeffA2_def, coeffA1_def,
    coeffA0_def]
  dsimp [S, K, L]
  push_cast
  field_simp [hηC]
  ring

private lemma det_symbolMatrix_aligned {n : ℕ} (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ)
    (θ₁ θ₂ : ℂ) (r : ℝ) (hatU : Fin (n + 1) → ℂ) (φ : ℂ)
    (hlam : lam ≠ 0) (hη : η ≠ 0) (hbs : β₂ + β₃ ≠ 0) :
    (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂
      (fun j : Fin (n + 1) ↦ if j = 0 then r else 0) hatU φ).det =
      (shearDispersionEval ρ μ (r ^ 2) φ) ^ n *
        dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ (r ^ 2)
          (hatU 0 * (r : ℂ)) φ := by
  let k : Fin (n + 1) → ℝ := fun j ↦ if j = 0 then r else 0
  have hk_sum : (∑ j : Fin (n + 1), k j ^ 2) = r ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [k]
  let e : Fin n ⊕ Fin 5 ≃ Fin (n + 1) ⊕ Fin 4 :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => Sum.inl i.succ
        | Sum.inr 0 => Sum.inl 0
        | Sum.inr 1 => Sum.inr 0
        | Sum.inr 2 => Sum.inr 1
        | Sum.inr 3 => Sum.inr 2
        | Sum.inr 4 => Sum.inr 3
      invFun := fun y ↦ match y with
        | Sum.inl j => Fin.cases (Sum.inr 0) (fun i ↦ Sum.inl i) j
        | Sum.inr 0 => Sum.inr 1
        | Sum.inr 1 => Sum.inr 2
        | Sum.inr 2 => Sum.inr 3
        | Sum.inr 3 => Sum.inr 4
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp
        · fin_cases j <;> rfl
      right_inv := fun y ↦ by
        rcases y with j | m
        · refine Fin.cases rfl (fun _ ↦ rfl) j
        · fin_cases m <;> rfl }
  let c : ℂ := shearDispersionEval ρ μ (r ^ 2) φ
  let B₅ : Matrix (Fin n) (Fin 5) ℂ :=
    Matrix.of fun i j ↦ match j with
      | 3 => -(hatU i.succ * θ₁)
      | 4 => -(hatU i.succ * θ₂)
      | _ => 0
  let M₅ : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (ρ : ℂ) * φ ^ 2 + ((2 * μ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
      | 0, 2 => Complex.I * (r : ℂ)
      | 0, 3 => -(hatU 0 * θ₁)
      | 0, 4 => -(hatU 0 * θ₂)
      | 1, 1 => ((c₀ + α ^ 2 / lam : ℝ) : ℂ) * φ + ((κ / η : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)
      | 1, 2 => -((α / lam : ℝ) : ℂ) * φ
      | 2, 0 => (lam : ℂ) * Complex.I * (r : ℂ)
      | 2, 1 => -(α : ℂ)
      | 2, 2 => 1
      | 3, 0 => -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
      | 3, 3 => φ + (D₁ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((β₁ * (β₃ - β₂) / (β₂ + β₃) : ℝ) : ℂ)
      | 3, 4 => -((β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
      | 4, 0 => -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (r : ℂ)
      | 4, 3 => -((-(2 * β₁ * β₃) / (β₂ + β₃) : ℝ) : ℂ)
      | 4, 4 => φ + (D₂ : ℂ) * ((r ^ 2 : ℝ) : ℂ) - ((-β₁ * (β₂ + β₃) ^ 2 : ℝ) : ℂ)
      | _, _ => 0
  have he_succ : ∀ j : Fin 4, e (Sum.inr j.succ) = Sum.inr j := fun j ↦ by
    fin_cases j <;> rfl
  have hsub : (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).submatrix e e =
      Matrix.fromBlocks (c • (1 : Matrix (Fin n) (Fin n) ℂ)) B₅ 0 M₅ := by
    ext a b
    rw [symbolMatrix_def]
    rcases a with ia | ja <;> rcases b with ib | jb
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        symbolElasticBlock_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.vecMulVec_apply, c, shearDispersionEval_def]
      rw [hk_sum]
      by_cases hij : ia = ib <;>
        simp [hij, k, Fin.succ_ne_zero, Fin.succ_inj]
    · refine Fin.cases ?_ (fun jb' ↦ ?_) jb
      · dsimp only [Matrix.submatrix_apply, e, B₅]
        simp [symbolElasticBlock_def, Matrix.vecMulVec_apply, k, Fin.succ_ne_zero]
      · rw [Matrix.submatrix_apply, show e (Sum.inl ia) = Sum.inl ia.succ from rfl, he_succ jb',
          Matrix.fromBlocks_apply₁₂, symbolUpperRightBlock_def]
        fin_cases jb' <;> simp [B₅, k, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun ja' ↦ ?_) ja
      · dsimp only [Matrix.submatrix_apply, e]
        simp [symbolElasticBlock_def, Matrix.vecMulVec_apply, k, (Fin.succ_ne_zero _).symm]
      · rw [Matrix.submatrix_apply, he_succ ja', show e (Sum.inl ib) = Sum.inl ib.succ from rfl,
          Matrix.fromBlocks_apply₂₁, symbolLowerLeftBlock_def]
        fin_cases ja' <;> simp [k, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun ja' ↦ Fin.cases ?_ (fun jb' ↦ ?_) jb) ja
      · refine Fin.cases ?_ (fun jb' ↦ ?_) jb
        · dsimp only [Matrix.submatrix_apply, e, M₅]
          simp [symbolElasticBlock_def, Matrix.vecMulVec_apply, k]
          ring
        · rw [Matrix.submatrix_apply, show e (Sum.inr 0) = Sum.inl 0 from rfl, he_succ jb',
            Matrix.fromBlocks_apply₁₂, symbolUpperRightBlock_def]
          fin_cases jb' <;> simp [M₅, k]
      · rw [Matrix.submatrix_apply, he_succ ja', show e (Sum.inr 0) = Sum.inl 0 from rfl,
          Matrix.fromBlocks_apply₂₁, symbolLowerLeftBlock_def]
        fin_cases ja' <;> simp [M₅, k]
      · rw [Matrix.submatrix_apply, he_succ ja', he_succ jb', Matrix.fromBlocks_apply₂₂, hk_sum,
          symbolLowerRightBlock_def]
        fin_cases ja' <;> fin_cases jb' <;> simp [M₅]
  have hsmul_det : (c • (1 : Matrix (Fin n) (Fin n) ℂ)).det = c ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [← Matrix.det_submatrix_equiv_self e
      (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ),
    hsub, Matrix.det_fromBlocks_zero₂₁, hsmul_det]
  congr 1
  exact det_five_reduced ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ r (hatU 0) φ hlam hη hbs

/-- **Dispersion relation factorization theorem** (Section 2.1, `z-for-arxiv.tex:413`):
for every spatial dimension `1 ≤ d`, wavevector `k : Fin d → ℝ`, active-stress divergence
`hatU : Fin d → ℂ`, and admissible nonzero `(lam, η, β₂ + β₃)`, the determinant of the
`(d + 4) × (d + 4)` linearized symbol matrix factors as
`P₁(φ; ‖k‖²) ^ (d - 1) * P₂(φ; ‖k‖², ∑ j, hatU j * k j)`. -/
theorem det_symbolMatrix_eq {d : ℕ} (hd : 1 ≤ d) (ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ : ℝ)
    (θ₁ θ₂ : ℂ) (k : Fin d → ℝ) (hatU : Fin d → ℂ) (φ : ℂ)
    (hlam : lam ≠ 0) (hη : η ≠ 0) (hbs : β₂ + β₃ ≠ 0) :
    (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).det =
      (shearDispersionEval ρ μ (∑ j, k j ^ 2) φ) ^ (d - 1) *
        dispersionEvalP2 ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂
          (∑ j, k j ^ 2) (∑ j, hatU j * (k j : ℂ)) φ := by
  cases d with
  | zero => exact absurd hd (by decide)
  | succ n =>
    simp only [Nat.succ_sub_one]
    set kSq : ℝ := ∑ j : Fin (n + 1), k j ^ 2
    have hkSq_nonneg : 0 ≤ kSq := Finset.sum_nonneg fun j _ ↦ sq_nonneg (k j)
    rcases eq_or_lt_of_le hkSq_nonneg with hk0 | hkpos
    · have hkj : ∀ j : Fin (n + 1), k j = 0 := fun j ↦ by
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (k i)).mp hk0.symm
        exact sq_eq_zero_iff.mp (hsq0 j (Finset.mem_univ j))
      have hk_fun : k = fun j : Fin (n + 1) ↦ if j = 0 then (0 : ℝ) else 0 := by
        ext j; simp [hkj j]
      have hsum_zero : (∑ j : Fin (n + 1), hatU j * (k j : ℂ)) = hatU 0 * ((0 : ℝ) : ℂ) := by
        simp [hkj]
      have hk_sq0 : kSq = (0 : ℝ) ^ 2 := by rw [← hk0]; ring
      rw [hk_sq0, hsum_zero, hk_fun]
      exact det_symbolMatrix_aligned ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ 0 hatU φ
        hlam hη hbs
    · set r : ℝ := Real.sqrt kSq
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hkpos
      have hr_sq : r ^ 2 = kSq := Real.sq_sqrt hkSq_nonneg
      let u : Fin (n + 1) → ℝ := fun j ↦ k j / r
      have hu_sq : (∑ j : Fin (n + 1), u j ^ 2) = 1 := by
        simp only [u, div_pow, ← Finset.sum_div, hr_sq, kSq]
        exact div_self hkpos.ne'
      let e₀ : Fin (n + 1) → ℝ := Pi.single 0 1
      by_cases hue : u = e₀
      · have hk_eq : k = fun j : Fin (n + 1) ↦ if j = 0 then r else 0 := by
          ext j
          have huj : k j / r = e₀ j := congrFun hue j
          have hkj : k j = r * e₀ j := (div_eq_iff hr_pos.ne').mp huj |>.trans (mul_comm _ _)
          rw [hkj]
          by_cases hj : j = 0 <;> simp [e₀, hj]
        have hhat : (∑ j : Fin (n + 1), hatU j * (k j : ℂ)) = hatU 0 * (r : ℂ) := by
          rw [hk_eq, Fin.sum_univ_succ]; simp
        have hk_sq : kSq = r ^ 2 := hr_sq.symm
        rw [hk_sq, hhat, hk_eq]
        exact det_symbolMatrix_aligned ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ r hatU φ
          hlam hη hbs
      · let v : Fin (n + 1) → ℝ := fun j ↦ u j - e₀ j
        let vsq : ℝ := ∑ j : Fin (n + 1), v j ^ 2
        have hvsq_pos : 0 < vsq := by
          have hv_ne : ∃ j, v j ≠ 0 := by
            by_contra hall; push Not at hall
            exact hue (funext fun j ↦ sub_eq_zero.mp (hall j))
          obtain ⟨j₀, hj₀⟩ := hv_ne
          exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j))
            ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
        have hvsq_eq : vsq = 2 * (1 - u 0) := by
          have he₀ : (∑ j : Fin (n + 1), e₀ j ^ 2) = 1 := by
            rw [Fin.sum_univ_succ]; simp [e₀]
          have hue₀ : (∑ j : Fin (n + 1), u j * e₀ j) = u 0 := by
            rw [Fin.sum_univ_succ]; simp [e₀]
          calc vsq = ∑ j : Fin (n + 1), (u j ^ 2 - 2 * (u j * e₀ j) + e₀ j ^ 2) :=
                Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; ring
            _ = (∑ j, u j ^ 2) - 2 * (∑ j, u j * e₀ j) + ∑ j, e₀ j ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = 2 * (1 - u 0) := by rw [hu_sq, hue₀, he₀]; ring
        have hvu : (∑ j : Fin (n + 1), v j * u j) = vsq / 2 := by
          have hue₀ : (∑ j : Fin (n + 1), e₀ j * u j) = u 0 := by
            rw [Fin.sum_univ_succ]; simp [e₀]
          calc ∑ j : Fin (n + 1), v j * u j = ∑ j, (u j ^ 2 - e₀ j * u j) :=
                Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; ring
            _ = (∑ j, u j ^ 2) - ∑ j, e₀ j * u j := Finset.sum_sub_distrib _ _
            _ = 1 - u 0 := by rw [hu_sq, hue₀]
            _ = vsq / 2 := by rw [hvsq_eq]; ring
        let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          1 - (2 / vsq) • Matrix.vecMulVec v v
        have hQ_symm : Qᵀ = Q := by
          ext i j
          simp only [Q, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, eq_comm]
          ring
        have hQQ : Q * Q = 1 := by
          ext i j
          simp only [Q, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
          have hsum_v : ∑ x : Fin (n + 1), v x * ((2 / vsq) * (v x * v j)) = 2 * v j := by
            have h1 : ∑ x : Fin (n + 1), v x * ((2 / vsq) * (v x * v j)) =
                ((2 / vsq) * v j) * (∑ x : Fin (n + 1), v x ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
            rw [h1, show (∑ x, v x ^ 2) = vsq from rfl]
            field_simp [hvsq_pos.ne']
          have hterm : ∑ x : Fin (n + 1),
              ((if i = x then (1 : ℝ) else 0) - 2 / vsq * (v i * v x)) *
                ((if x = j then (1 : ℝ) else 0) - 2 / vsq * (v x * v j)) =
              (if i = j then (1 : ℝ) else 0) - 4 / vsq * (v i * v j) +
                (2 / vsq) * v i * ∑ x : Fin (n + 1), v x * ((2 / vsq) * (v x * v j)) := by
            have hs1 : ∑ x : Fin (n + 1),
                ((if i = x then (1 : ℝ) else 0) - 2 / vsq * (v i * v x)) *
                  ((if x = j then (1 : ℝ) else 0) - 2 / vsq * (v x * v j)) =
                ∑ x : Fin (n + 1),
                  (((if i = x then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0)) -
                    (2 / vsq * (v i * v x) * (if x = j then (1 : ℝ) else 0) +
                      (if i = x then (1 : ℝ) else 0) * (2 / vsq * (v x * v j))) +
                    (2 / vsq) * v i * (v x * ((2 / vsq) * (v x * v j)))) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
            rw [hs1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rw [hterm, hsum_v]
          field_simp [hvsq_pos.ne']
          ring
        have hQu : Q.mulVec u = e₀ := by
          ext i
          rw [Matrix.mulVec, dotProduct]
          have hs : ∑ j : Fin (n + 1), Q i j * u j =
              u i - (2 / vsq) * v i * (∑ j : Fin (n + 1), v j * u j) := by
            have h1 : ∑ j : Fin (n + 1), Q i j * u j =
                ∑ j : Fin (n + 1),
                  ((if i = j then (1 : ℝ) else 0) * u j - (2 / vsq) * v i * (v j * u j)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
                  Matrix.vecMulVec_apply]
                ring
            rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
            simp
          rw [hs, hvu, show (2 / vsq) * v i * (vsq / 2) = v i by field_simp [hvsq_pos.ne']]
          dsimp [v]; ring
        have hQe₀ : Q.mulVec e₀ = u := by
          rw [← hQu, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
        let Qc : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q.map Complex.ofRealHom
        have hQc_symm : Qcᵀ = Qc := by
          ext i j
          simp only [Qc, Matrix.transpose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
          exact congrArg Complex.ofReal (congrFun (congrFun hQ_symm i) j)
        have hQc_sq : Qc * Qc = 1 := by
          rw [← Matrix.map_mul (f := (Complex.ofRealHom : ℝ →+* ℂ)), hQQ]
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        let Qb : Matrix (Fin (n + 1) ⊕ Fin 4) (Fin (n + 1) ⊕ Fin 4) ℂ :=
          Matrix.fromBlocks Qc 0 0 (1 : Matrix (Fin 4) (Fin 4) ℂ)
        have hQb_det_sq : Qb.det ^ 2 = 1 := by
          have hQb_sq : Qb * Qb = 1 := by
            dsimp only [Qb]
            rw [Matrix.fromBlocks_multiply]
            simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hQc_sq,
              Matrix.one_mul]
            exact Matrix.fromBlocks_one
          rw [sq, ← Matrix.det_mul, hQb_sq, Matrix.det_one]
        let k' : Fin (n + 1) → ℝ := fun j ↦ if j = 0 then r else 0
        let hatU' : Fin (n + 1) → ℂ := Qc.mulVec hatU
        have hQk : Qc.mulVec (fun j ↦ (k j : ℂ)) = fun j ↦ (k' j : ℂ) := by
          ext i
          have hku : (fun j ↦ (k j : ℂ)) = fun j ↦ (r : ℂ) * (u j : ℂ) := by
            ext j; simp only [u, ← Complex.ofReal_mul]; congr 1
            rw [mul_div_cancel₀ _ hr_pos.ne']
          rw [hku]
          simp only [Matrix.mulVec, dotProduct, Qc, Matrix.map_apply, Complex.ofRealHom_eq_coe]
          have hlin : (∑ j : Fin (n + 1), (Q i j : ℂ) * ((r : ℂ) * (u j : ℂ))) =
              (r : ℂ) * ((∑ j : Fin (n + 1), Q i j * u j : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hqui : ∑ j : Fin (n + 1), Q i j * u j = e₀ i := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hQu i
          rw [hlin, hqui]
          by_cases hi : i = 0 <;> simp [e₀, k', hi]
        have hkQc : Matrix.vecMul (fun j ↦ (k j : ℂ)) Qc = fun j ↦ (k' j : ℂ) := by
          ext j
          simp only [Matrix.vecMul, dotProduct]
          have hsym : (∑ i : Fin (n + 1), (k i : ℂ) * Qc i j) =
              ∑ i : Fin (n + 1), Qc j i * (k i : ℂ) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [show Qc i j = Qc j i from congrFun (congrFun hQc_symm j) i, mul_comm]
          rw [hsym]
          simpa [Matrix.mulVec, dotProduct] using congrFun hQk j
        have hconj : Qb * symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ * Qb =
            symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k' hatU' φ := by
          have hk_sum' : (∑ j : Fin (n + 1), k' j ^ 2) = kSq := by
            rw [Fin.sum_univ_succ]; simp [k', hr_sq]
          rw [symbolMatrix_def, symbolMatrix_def]
          dsimp only [Qb]
          rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            Matrix.mul_one, Matrix.one_mul]
          congr 1
          · have hmat : Qc * Matrix.vecMulVec (fun i ↦ (k i : ℂ)) (fun j ↦ (k j : ℂ)) * Qc =
                Matrix.vecMulVec (fun i ↦ (k' i : ℂ)) (fun j ↦ (k' j : ℂ)) := by
              ext i j
              simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
              have hrow : ∀ x,
                  (∑ a, Qc i a * ((k a : ℂ) * (k x : ℂ))) = (k' i : ℂ) * (k x : ℂ) :=
                fun x ↦ by
                  have hi := congrFun hQk i
                  simp only [Matrix.mulVec, dotProduct] at hi
                  calc ∑ a, Qc i a * ((k a : ℂ) * (k x : ℂ))
                      = (∑ a, Qc i a * (k a : ℂ)) * (k x : ℂ) := by
                        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
                    _ = (k' i : ℂ) * (k x : ℂ) := by rw [hi]
              simp_rw [hrow]
              have hj := congrFun hkQc j
              simp only [Matrix.vecMul, dotProduct] at hj
              calc ∑ x, (k' i : ℂ) * (k x : ℂ) * Qc x j
                  = (k' i : ℂ) * ∑ x, (k x : ℂ) * Qc x j := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = (k' i : ℂ) * (k' j : ℂ) := by rw [hj]
            rw [symbolElasticBlock_def, symbolElasticBlock_def, hk_sum']
            change Qc * (((ρ : ℂ) * φ ^ 2 + (μ : ℂ) * (kSq : ℂ)) • (1 : Matrix _ _ ℂ) +
                (μ : ℂ) • Matrix.vecMulVec (fun i ↦ (k i : ℂ)) (fun j ↦ (k j : ℂ))) * Qc =
              ((ρ : ℂ) * φ ^ 2 + (μ : ℂ) * (kSq : ℂ)) • (1 : Matrix _ _ ℂ) +
                (μ : ℂ) • Matrix.vecMulVec (fun i ↦ (k' i : ℂ)) (fun j ↦ (k' j : ℂ))
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQc_sq, hmat]
          · ext i j
            fin_cases j <;> simp only [symbolUpperRightBlock_def, Matrix.mul_apply, Matrix.of_apply]
            · simp
            · have hi := congrFun hQk i
              simp only [Matrix.mulVec, dotProduct] at hi
              calc ∑ x, Qc i x * (Complex.I * (k x : ℂ))
                  = Complex.I * ∑ x, Qc i x * (k x : ℂ) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = Complex.I * (k' i : ℂ) := by rw [hi]
            · simp only [hatU', Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib,
                Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
            · simp only [hatU', Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib,
                Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
          · ext i j
            fin_cases i <;> simp only [symbolLowerLeftBlock_def, Matrix.mul_apply, Matrix.of_apply]
            · simp
            · have hq := congrFun hkQc j; simp only [Matrix.vecMul, dotProduct] at hq
              calc ∑ x, ((lam : ℂ) * Complex.I * (k x : ℂ)) * Qc x j
                  = (lam : ℂ) * Complex.I * ∑ x, (k x : ℂ) * Qc x j := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = (lam : ℂ) * Complex.I * (k' j : ℂ) := by rw [hq]
            · have hq := congrFun hkQc j; simp only [Matrix.vecMul, dotProduct] at hq
              calc ∑ x, (-(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (k x : ℂ)) *
                    Qc x j
                  = -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I *
                      ∑ x, (k x : ℂ) * Qc x j := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = -(γ : ℂ) * (steadyStateW1 β₂ β₃ : ℂ) * φ * Complex.I * (k' j : ℂ) := by
                    rw [hq]
            · have hq := congrFun hkQc j; simp only [Matrix.vecMul, dotProduct] at hq
              calc ∑ x, (-(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (k x : ℂ)) *
                    Qc x j
                  = -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I *
                      ∑ x, (k x : ℂ) * Qc x j := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = -(γ : ℂ) * (steadyStateW2 β₂ β₃ : ℂ) * φ * Complex.I * (k' j : ℂ) := by
                    rw [hq]
          · rw [hk_sum']
        have hhat0 : hatU' 0 * (r : ℂ) = ∑ j : Fin (n + 1), hatU j * (k j : ℂ) := by
          have hdot : hatU' 0 = ∑ j : Fin (n + 1), (u j : ℂ) * hatU j := by
            simp only [hatU', Matrix.mulVec, dotProduct, Qc, Matrix.map_apply,
              Complex.ofRealHom_eq_coe]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hq0 : Q 0 j = u j := by
              have h := congrFun hQe₀ j
              rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
              simp only [e₀, Pi.single_apply, ↓reduceIte, Fin.succ_ne_zero,
                mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h
              rw [← hQ_symm, Matrix.transpose_apply] at h
              exact h
            rw [hq0]
          rw [hdot, Finset.sum_mul]
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [u]
          push_cast
          field_simp [hrC]
        have hdet_eq : (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).det =
            (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k' hatU' φ).det := by
          have hdm := congrArg Matrix.det hconj
          rw [Matrix.det_mul, Matrix.det_mul] at hdm
          calc (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).det
              = Qb.det ^ 2 *
                  (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).det := by
                rw [hQb_det_sq, one_mul]
            _ = Qb.det * (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k hatU φ).det *
                  Qb.det := by ring
            _ = (symbolMatrix ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ k' hatU' φ).det := hdm
        rw [hdet_eq, det_symbolMatrix_aligned ρ μ lam α c₀ κ η D₁ D₂ β₁ β₂ β₃ γ θ₁ θ₂ r hatU' φ
          hlam hη hbs, hhat0, hr_sq]

end SymbolDeterminantFactorization

end Papers.arxiv_2001_00370
