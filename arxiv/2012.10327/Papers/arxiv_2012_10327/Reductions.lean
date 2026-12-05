module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2012_10327.Defs

/-!
# Special-Case Reductions of Problem `(Po4)`

This module formalizes all six special-case reductions `(i)–(vi)` from Section 1 of Huu-Quang
Nguyen, Ruey-Lin Sheu, and Yong Xia, *Solving a new type of quadratic optimization problem having
a joint numerical range constraint* (`arXiv:2012.10327`), under standard Lean axioms:

1. **(i) Single quadratic inequality constraint `(QP1QC)`**: `qp1qc_liftedFeasible_iff` and
   `qp1qc_optEReal_eq`.
2. **(ii) Single quadratic equality constraint `(QP1EQC)`**: `qp1eqc_liftedFeasible_iff` and
   `qp1eqc_optEReal_eq`.
3. **(iii) Generalized trust region subproblem `(GTRS)`**: `gtrs_liftedFeasible_iff` and
   `gtrs_optEReal_eq`.
4. **(iv) Double well potential problem `(DWP)`**: `dwpObj`, `dwp_quad_identities`, and
   `dwp_optEReal_eq`.
5. **(v) Quadratic surfaces intersection problem `(QSIC)`**: `qsic_liftedFeasible_iff`,
   `qsic_optEReal_eq`, and `qsic_optEReal_eq_unconstrained`.
6. **(vi) Minimum absolute value of a quadratic function `(AQP)` and `(AQP-Feas)`**:
   `aqp_liftedFeasible_iff`, `aqp_sq_optEReal_eq`, `aqp_isMinOn_abs_iff_sq`,
   `aqp_optVal_eq_sq`, `aqp_optEReal_abs_and_sq_of_nonempty`, `aqp_epigraph_optEReal_eq`, and
   `aqpFeas_optEReal_eq_gtrs`.

## Source correspondence

- Section 1, items (i)–(vi) (`main.tex`, lines 192–274):
  `qp1qc_liftedFeasible_iff`, `qp1qc_optEReal_eq`, `qp1eqc_liftedFeasible_iff`,
  `qp1eqc_optEReal_eq`, `gtrs_liftedFeasible_iff`, `gtrs_optEReal_eq`, `dwpObj`,
  `dwp_quad_identities`, `dwp_optEReal_eq`, `qsic_liftedFeasible_iff`, `qsic_optEReal_eq`,
  `qsic_optEReal_eq_unconstrained`, `aqp_liftedFeasible_iff`, `aqp_sq_optEReal_eq`,
  `aqp_isMinOn_abs_iff_sq`, `aqp_optVal_eq_sq`, `aqp_optEReal_abs_and_sq_of_nonempty`,
  `aqp_epigraph_optEReal_eq`, `aqpFeas_optEReal_eq_gtrs`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 1: Special-Case Reductions `(i)–(vi)` -/

section SpecialCases

/-- Rescaling the linear coefficient by `1 / 2` matches `x ⬝ᵥ P *ᵥ x + p ⬝ᵥ x + p₀`. -/
lemma inhomogQuad_half_linear {n : Type*} [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (x : n → ℝ) :
    Matrix.inhomogQuad P ((1 / 2 : ℝ) • p) p₀ x = x ⬝ᵥ P *ᵥ x + p ⬝ᵥ x + p₀ := by
  simp only [Matrix.inhomogQuad_apply, smul_dotProduct, smul_eq_mul]
  ring

private lemma po4OptEReal_eq_iInf_quad {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ)
    (S : Set (n → ℝ))
    (hS : ∀ x : n → ℝ,
      (∀ i, Matrix.inhomogQuad P p p₀ x * a i + Matrix.inhomogQuad Q q q₀ x * b i ≤ c i) ↔
        x ∈ S) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      ⨅ x ∈ S, (bivarQuad θ₁ θ₂ θ₃ η₁ η₂
        (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x) : EReal) := by
  rw [po4OptEReal_eq_lifted]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    have hmem :
        (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) ∈
          po4LiftedFeasible P p p₀ Q q q₀ a b c :=
      ⟨rfl, rfl, (hS x).mpr hx⟩
    exact iInf₂_le (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) hmem
  · refine le_iInf fun xz ↦ le_iInf fun hxz ↦ ?_
    obtain ⟨hx1, hx2, hlin⟩ := (mem_po4LiftedFeasible_iff).mp hxz
    have hxz_eq : xz.2 = (Matrix.inhomogQuad P p p₀ xz.1, Matrix.inhomogQuad Q q q₀ xz.1) :=
      Prod.ext hx1.symm hx2.symm
    have hle :
        (⨅ x ∈ S, (bivarQuad θ₁ θ₂ θ₃ η₁ η₂
          (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x) : EReal)) ≤
          (bivarQuad θ₁ θ₂ θ₃ η₁ η₂
            (Matrix.inhomogQuad P p p₀ xz.1, Matrix.inhomogQuad Q q q₀ xz.1) : EReal) :=
      iInf₂_le xz.1 ((hS xz.1).mp hlin)
    simpa [hxz_eq] using hle

/-- **(i) `(QP1QC)` lifted feasibility**: minimizing `f(x)` subject to `g(x) ≤ 0` reduces to
`(Po4)` with `θ = 0`, `η = (1, 0)`, `m = 1`, `a = ![0]`, `b = ![1]`, `c = ![0]`. -/
theorem qp1qc_liftedFeasible_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (x : n → ℝ) (z : ℝ × ℝ) :
    (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ ![0] ![1] ![0] ↔
      Matrix.inhomogQuad P p p₀ x = z.1 ∧
        Matrix.inhomogQuad Q q q₀ x = z.2 ∧
        Matrix.inhomogQuad Q q q₀ x ≤ 0 := by
  simp

/-- **(i) `(QP1QC)` optimal value**: exact `EReal` optimal-value equivalence between `(Po4)`
and minimizing `f(x)` over `{x | g(x) ≤ 0}`. -/
theorem qp1qc_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 0 0 0 1 0 ![0] ![1] ![0] =
      ⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
        (Matrix.inhomogQuad P p p₀ x : EReal) := by
  simpa [bivarQuad_apply] using
    po4OptEReal_eq_iInf_quad P p p₀ Q q q₀ 0 0 0 1 0 ![0] ![1] ![0]
      {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} (fun x ↦ by simp)

/-- **(ii) `(QP1EQC)` lifted feasibility**: minimizing `f(x)` subject to `g(x) = 0` reduces to
`(Po4)` with `θ = 0`, `η = (1, 0)`, `m = 2`, `a = ![0, 0]`, `b = ![1, -1]`, `c = ![0, 0]`. -/
theorem qp1eqc_liftedFeasible_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (x : n → ℝ) (z : ℝ × ℝ) :
    (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ ![0, 0] ![1, -1] ![0, 0] ↔
      Matrix.inhomogQuad P p p₀ x = z.1 ∧
        Matrix.inhomogQuad Q q q₀ x = z.2 ∧
        Matrix.inhomogQuad Q q q₀ x = 0 := by
  simp only [mem_po4LiftedFeasible_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, mul_neg, neg_nonpos]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ le_antisymm_iff.symm

/-- **(ii) `(QP1EQC)` optimal value**: exact `EReal` optimal-value equivalence between `(Po4)`
and minimizing `f(x)` over `{x | g(x) = 0}`. -/
theorem qp1eqc_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![0, 0] =
      ⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x = 0},
        (Matrix.inhomogQuad P p p₀ x : EReal) := by
  simpa [bivarQuad_apply] using
    po4OptEReal_eq_iInf_quad P p p₀ Q q q₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![0, 0]
      {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x = 0} (fun x ↦ by
        simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, mul_neg, neg_nonpos]
        exact le_antisymm_iff.symm)

/-- **(iii) `(GTRS)` lifted feasibility**: minimizing `f(x)` subject to `α ≤ g(x) ≤ β` reduces to
`(Po4)` with `θ = 0`, `η = (1, 0)`, `m = 2`, `a = ![0, 0]`, `b = ![1, -1]`, `c = ![β, -α]`. -/
theorem gtrs_liftedFeasible_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (α β : ℝ) (x : n → ℝ) (z : ℝ × ℝ) :
    (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ ![0, 0] ![1, -1] ![β, -α] ↔
      Matrix.inhomogQuad P p p₀ x = z.1 ∧
        Matrix.inhomogQuad Q q q₀ x = z.2 ∧
        α ≤ Matrix.inhomogQuad Q q q₀ x ∧
        Matrix.inhomogQuad Q q q₀ x ≤ β := by
  simp only [mem_po4LiftedFeasible_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, mul_neg,
    neg_le_neg_iff]
  tauto

/-- **(iii) `(GTRS)` optimal value**: exact `EReal` optimal-value equivalence between `(Po4)` and
minimizing `f(x)` over `{x | α ≤ g(x) ∧ g(x) ≤ β}`. -/
theorem gtrs_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (α β : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![β, -α] =
      ⨅ x ∈ {x : n → ℝ | α ≤ Matrix.inhomogQuad Q q q₀ x ∧ Matrix.inhomogQuad Q q q₀ x ≤ β},
        (Matrix.inhomogQuad P p p₀ x : EReal) := by
  simpa [bivarQuad_apply] using
    po4OptEReal_eq_iInf_quad P p p₀ Q q q₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![β, -α]
      {x : n → ℝ | α ≤ Matrix.inhomogQuad Q q q₀ x ∧ Matrix.inhomogQuad Q q q₀ x ≤ β}
      (fun x ↦ by
        simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one, mul_neg, neg_le_neg_iff]
        exact and_comm)

/-- Objective function of the Double Well Potential problem `(DWP)`:
`(1/2) * ((1/2) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 - d) ^ 2 + (1/2) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x`. -/
noncomputable def dwpObj {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (d : ℝ) (A : Matrix n n ℝ) (u : n → ℝ)
    (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 - d) ^ 2 +
    (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x

/-- Definitional expansion of `dwpObj`. -/
lemma dwpObj_def {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (d : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) :
    dwpObj B c d A u = fun x : n → ℝ ↦
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 - d) ^ 2 +
        (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x := rfl

/-- Evaluation formula for `dwpObj`. -/
@[simp, grind =]
lemma dwpObj_apply {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (d : ℝ) (A : Matrix n n ℝ) (u : n → ℝ)
    (x : n → ℝ) :
    dwpObj B c d A u x =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 - d) ^ 2 +
        (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x := rfl

private lemma norm_toLp_sub_sq {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 =
      x ⬝ᵥ (Bᵀ * B) *ᵥ x - 2 * ((Bᵀ *ᵥ c) ⬝ᵥ x) + c ⬝ᵥ c := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum :
      (∑ i : k, ‖(WithLp.toLp 2 (B *ᵥ x - c)) i‖ ^ 2) = (B *ᵥ x - c) ⬝ᵥ (B *ᵥ x - c) := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hsum]
  have hBx : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ * B) *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hBc : (B *ᵥ x) ⬝ᵥ c = (Bᵀ *ᵥ c) ⬝ᵥ x := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcB : c ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ c) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [sub_dotProduct, dotProduct_sub, hBx, hBc, hcB]
  ring

/-- **(iv) `(DWP)` quadratic identities**: choosing
`P = (1 / (2√2)) • (Bᵀ * B)`, `p = -(1 / (2√2)) • (Bᵀ *ᵥ c)`, `p₀ = (1 / (2√2)) * (c ⬝ᵥ c)`,
`Q = -(d / 2) • (Bᵀ * B) + (1 / 2) • A`, `q = (d / 2) • (Bᵀ *ᵥ c) - (1 / 2) • u`,
`q₀ = -(d / 2) * (c ⬝ᵥ c) + d ^ 2 / 2`, and `θ₁ = 1, θ₂ = θ₃ = 0, η₁ = 0, η₂ = 1`
gives symmetric `P`, symmetric `Q` (when `A.IsSymm`), positive semidefinite
`bivarQuadMatrix 1 0 0`, and exact pointwise equality `bivarQuad 1 0 0 0 1 (f x, g x) = dwpObj`. -/
theorem dwp_quad_identities {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (d : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) :
    let P : Matrix n n ℝ := (1 / (2 * Real.sqrt 2)) • (Bᵀ * B)
    let p : n → ℝ := -(1 / (2 * Real.sqrt 2)) • (Bᵀ *ᵥ c)
    let p₀ : ℝ := (1 / (2 * Real.sqrt 2)) * (c ⬝ᵥ c)
    let Q : Matrix n n ℝ := -(d / 2) • (Bᵀ * B) + (1 / 2 : ℝ) • A
    let q : n → ℝ := (d / 2) • (Bᵀ *ᵥ c) - (1 / 2 : ℝ) • u
    let q₀ : ℝ := -(d / 2) * (c ⬝ᵥ c) + d ^ 2 / 2
    P.IsSymm ∧ (A.IsSymm → Q.IsSymm) ∧ (bivarQuadMatrix 1 0 0).PosSemidef ∧
      ∀ x : n → ℝ,
        bivarQuad 1 0 0 0 1 (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x) =
          dwpObj B c d A u x := by
  intro P p p₀ Q q q₀
  have hBTB : (Bᵀ * B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hBTB.smul _, fun hA ↦ (hBTB.smul _).add (hA.smul _), ?_, fun x ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_bivarQuadMatrix 1 0 0, fun v ↦ ?_⟩
    simp only [bivarQuadMatrix_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0)]
  · have hnorm := norm_toLp_sub_sq B c x
    have hf :
        Matrix.inhomogQuad P p p₀ x =
          (1 / (2 * Real.sqrt 2)) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 := by
      rw [hnorm]
      simp only [P, p, p₀, Matrix.inhomogQuad_apply, smul_mulVec, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    have hg :
        Matrix.inhomogQuad Q q q₀ x =
          -(d / 2) * ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) -
            u ⬝ᵥ x + d ^ 2 / 2 := by
      rw [hnorm]
      simp only [Q, q, q₀, Matrix.inhomogQuad_apply, add_mulVec, smul_mulVec, dotProduct_add,
        dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    rw [bivarQuad_apply, hf, hg, dwpObj_apply]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let r : ℝ := ‖WithLp.toLp 2 (B *ᵥ x - c)‖ ^ 2
    change 1 * ((1 / (2 * Real.sqrt 2)) * r) ^ 2 +
        2 * 0 * ((1 / (2 * Real.sqrt 2)) * r) *
          (-(d / 2) * r + (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x + d ^ 2 / 2) +
        0 * (-(d / 2) * r + (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x + d ^ 2 / 2) ^ 2 +
        0 * ((1 / (2 * Real.sqrt 2)) * r) +
        1 * (-(d / 2) * r + (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x + d ^ 2 / 2) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * r - d) ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x
    calc
      _ = (1 / (4 * Real.sqrt 2 ^ 2)) * r ^ 2 - (d / 2) * r + d ^ 2 / 2 +
            (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) - u ⬝ᵥ x := by ring
      _ = _ := by rw [hsq2]; ring

/-- **(iv) `(DWP)` optimal value**: exact `EReal` optimal-value equivalence between `(Po4)`
(with `m = 0`) and minimizing `dwpObj B c d A u x` over `x : n → ℝ`. -/
theorem dwp_optEReal_eq {k n : Type*} [Fintype k] [Fintype n]
    (B : Matrix k n ℝ) (c : k → ℝ) (d : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) :
    let P : Matrix n n ℝ := (1 / (2 * Real.sqrt 2)) • (Bᵀ * B)
    let p : n → ℝ := -(1 / (2 * Real.sqrt 2)) • (Bᵀ *ᵥ c)
    let p₀ : ℝ := (1 / (2 * Real.sqrt 2)) * (c ⬝ᵥ c)
    let Q : Matrix n n ℝ := -(d / 2) • (Bᵀ * B) + (1 / 2 : ℝ) • A
    let q : n → ℝ := (d / 2) • (Bᵀ *ᵥ c) - (1 / 2 : ℝ) • u
    let q₀ : ℝ := -(d / 2) * (c ⬝ᵥ c) + d ^ 2 / 2
    po4OptEReal P p p₀ Q q q₀ 1 0 0 0 1 (0 : Fin 0 → ℝ) 0 0 =
      ⨅ x : n → ℝ, (dwpObj B c d A u x : EReal) := by
  intro P p p₀ Q q q₀
  have hid := (dwp_quad_identities B c d A u).2.2.2
  rw [po4OptEReal_eq_lifted]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    have hmem : (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) ∈
        po4LiftedFeasible P p p₀ Q q q₀ (0 : Fin 0 → ℝ) 0 0 := ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩
    exact iInf₂_le_of_le (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) hmem
      (by rw [hid x])
  · refine le_iInf fun xz ↦ le_iInf fun hxz ↦ ?_
    obtain ⟨hx1, hx2, _⟩ := (mem_po4LiftedFeasible_iff).mp hxz
    have hxz_eq : xz.2 = (Matrix.inhomogQuad P p p₀ xz.1, Matrix.inhomogQuad Q q q₀ xz.1) :=
      Prod.ext hx1.symm hx2.symm
    rw [hxz_eq, hid xz.1]
    exact iInf_le (fun x : n → ℝ ↦ (dwpObj B c d A u x : EReal)) xz.1

/-- **(v) `(QSIC)` lifted feasibility**: minimizing `z₁² + z₂²` subject to `f(x) - z₁ = 0` and
`g(x) - z₂ = 0` matches `po4LiftedFeasible` with `m = 0` and `a = b = c = 0`. -/
theorem qsic_liftedFeasible_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (x : n → ℝ) (z : ℝ × ℝ) :
    (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ (0 : Fin 0 → ℝ) 0 0 ↔
      Matrix.inhomogQuad P p p₀ x - z.1 = 0 ∧
        Matrix.inhomogQuad Q q q₀ x - z.2 = 0 := by
  simp [sub_eq_zero]

/-- **(v) `(QSIC)` optimal value (lifted form)**: exact `EReal` optimal-value equivalence between
`(Po4)` with `θ = (1, 0, 1)`, `η = (0, 0)`, `a = b = c = 0` and `(QSIC)`. -/
theorem qsic_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      ⨅ xz ∈ {xz : (n → ℝ) × (ℝ × ℝ) |
        Matrix.inhomogQuad P p p₀ xz.1 - xz.2.1 = 0 ∧
          Matrix.inhomogQuad Q q q₀ xz.1 - xz.2.2 = 0},
        ((xz.2.1 ^ 2 + xz.2.2 ^ 2 : ℝ) : EReal) := by
  rw [po4OptEReal_eq_lifted]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun xz ↦ le_iInf fun hxz ↦ ?_
    have hmem : xz ∈ po4LiftedFeasible P p p₀ Q q q₀ (0 : Fin 0 → ℝ) 0 0 :=
      (qsic_liftedFeasible_iff P p p₀ Q q q₀ xz.1 xz.2).mpr hxz
    have hobj : (bivarQuad 1 0 1 0 0 xz.2 : EReal) = ((xz.2.1 ^ 2 + xz.2.2 ^ 2 : ℝ) : EReal) := by
      simp [bivarQuad_apply]
    exact hobj ▸ iInf₂_le xz hmem
  · refine le_iInf fun xz ↦ le_iInf fun hxz ↦ ?_
    have hmem : xz ∈ {xz : (n → ℝ) × (ℝ × ℝ) |
        Matrix.inhomogQuad P p p₀ xz.1 - xz.2.1 = 0 ∧
          Matrix.inhomogQuad Q q q₀ xz.1 - xz.2.2 = 0} :=
      (qsic_liftedFeasible_iff P p p₀ Q q q₀ xz.1 xz.2).mp hxz
    have hobj : (bivarQuad 1 0 1 0 0 xz.2 : EReal) = ((xz.2.1 ^ 2 + xz.2.2 ^ 2 : ℝ) : EReal) := by
      simp [bivarQuad_apply]
    exact hobj.symm ▸ iInf₂_le xz hmem

/-- **(v) `(QSIC)` optimal value (unconstrained `x` form)**: `(QSIC)` equals the unconstrained
infimum of `f(x)^2 + g(x)^2` over `x : n → ℝ`. -/
theorem qsic_optEReal_eq_unconstrained {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 1 0 1 0 0 (0 : Fin 0 → ℝ) 0 0 =
      ⨅ x : n → ℝ, ((Matrix.inhomogQuad P p p₀ x ^ 2 +
        Matrix.inhomogQuad Q q q₀ x ^ 2 : ℝ) : EReal) := by
  rw [qsic_optEReal_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    have hmem :
        (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) ∈
          {xz : (n → ℝ) × (ℝ × ℝ) |
            Matrix.inhomogQuad P p p₀ xz.1 - xz.2.1 = 0 ∧
              Matrix.inhomogQuad Q q q₀ xz.1 - xz.2.2 = 0} := by
      simp
    exact iInf₂_le (x, (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)) hmem
  · refine le_iInf fun xz ↦ le_iInf fun ⟨h1, h2⟩ ↦ ?_
    have h1' : Matrix.inhomogQuad P p p₀ xz.1 = xz.2.1 := sub_eq_zero.mp h1
    have h2' : Matrix.inhomogQuad Q q q₀ xz.1 = xz.2.2 := sub_eq_zero.mp h2
    have hle := iInf_le (fun x : n → ℝ ↦ ((Matrix.inhomogQuad P p p₀ x ^ 2 +
      Matrix.inhomogQuad Q q q₀ x ^ 2 : ℝ) : EReal)) xz.1
    rwa [h1', h2'] at hle

/-- **(vi) `(AQP)` lifted feasibility**: squaring the objective `|f(x)|` over `g(x) ≤ 0` reduces
to `(Po4)` with `θ = (1, 0, 0)`, `η = (0, 0)`, `m = 1`, `a = ![0]`, `b = ![1]`, `c = ![0]`. -/
theorem aqp_liftedFeasible_iff {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (x : n → ℝ) (z : ℝ × ℝ) :
    (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ ![0] ![1] ![0] ↔
      Matrix.inhomogQuad P p p₀ x = z.1 ∧
        Matrix.inhomogQuad Q q q₀ x = z.2 ∧
        Matrix.inhomogQuad Q q q₀ x ≤ 0 :=
  qp1qc_liftedFeasible_iff P p p₀ Q q q₀ x z

/-- **(vi) `(AQP)` squared-objective `EReal` equivalence**: exact `EReal` optimal-value equivalence
between `(Po4)` with `θ = (1, 0, 0)`, `η = (0, 0)`, `a = ![0]`, `b = ![1]`, `c = ![0]` and
minimizing `f(x)^2` subject to `g(x) ≤ 0`. -/
theorem aqp_sq_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] =
      ⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
        ((Matrix.inhomogQuad P p p₀ x ^ 2 : ℝ) : EReal) := by
  simpa [bivarQuad_apply] using
    po4OptEReal_eq_iInf_quad P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0]
      {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} (fun x ↦ by simp)

/-- **(vi) `(AQP)` minimizer equivalence**: `x₀` minimizes `|f(x)|` over `{x | g(x) ≤ 0}` if
and only if `x₀` minimizes `f(x)^2` over `{x | g(x) ≤ 0}`. -/
theorem aqp_isMinOn_abs_iff_sq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (x₀ : n → ℝ) :
    IsMinOn (fun x ↦ |Matrix.inhomogQuad P p p₀ x|)
        {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀ ↔
      IsMinOn (fun x ↦ Matrix.inhomogQuad P p p₀ x ^ 2)
        {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} x₀ := by
  constructor
  · intro h x hx
    have hle := h hx
    dsimp at hle ⊢
    rw [← sq_abs (Matrix.inhomogQuad P p p₀ x₀), ← sq_abs (Matrix.inhomogQuad P p p₀ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · intro h x hx
    have hle := h hx
    dsimp at hle ⊢
    rw [← sq_abs (Matrix.inhomogQuad P p p₀ x₀), ← sq_abs (Matrix.inhomogQuad P p p₀ x)] at hle
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hle

private lemma aqp_image_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    bivarQuad 1 0 0 0 0 '' po4FeasibleSet P p p₀ Q q q₀ ![0] ![1] ![0] =
      (fun x : n → ℝ ↦ Matrix.inhomogQuad P p p₀ x ^ 2) ''
        {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0} := by
  ext r
  simp only [mem_image, mem_po4FeasibleSet_iff, mem_jointRange_iff, Fin.forall_fin_one,
    Matrix.cons_val_zero, mul_zero, mul_one, zero_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨x, hx1, hx2⟩, hz2⟩, rfl⟩
    exact ⟨x, by rwa [hx2], by rw [hx1]; simp [bivarQuad_apply]⟩
  · rintro ⟨x, hgx, rfl⟩
    exact ⟨(Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x),
      ⟨⟨x, rfl, rfl⟩, hgx⟩, by simp [bivarQuad_apply]⟩

/-- **(vi) `(AQP)` real infimum relation**: the real infimum `po4OptVal` of the `(Po4)`
formulation equals the square of the real infimum of `|f(x)|` over `{x | g(x) ≤ 0}`. -/
theorem aqp_optVal_eq_sq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    po4OptVal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] =
      (sInf ((fun x ↦ |Matrix.inhomogQuad P p p₀ x|) ''
        {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0})) ^ 2 := by
  let S : Set (n → ℝ) := {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0}
  let A : Set ℝ := (fun x ↦ |Matrix.inhomogQuad P p p₀ x|) '' S
  have himg : (fun x : n → ℝ ↦ Matrix.inhomogQuad P p p₀ x ^ 2) '' S =
      (fun t : ℝ ↦ t ^ 2) '' A := by
    ext r
    simp only [mem_image, A, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨|Matrix.inhomogQuad P p p₀ x|, ⟨x, hx, rfl⟩, sq_abs _⟩
    · rintro ⟨t, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (sq_abs _).symm⟩
  rw [po4OptVal_def, aqp_image_eq, himg]
  change sInf ((fun t : ℝ ↦ t ^ 2) '' A) = sInf A ^ 2
  by_cases hS : S.Nonempty
  · have hA : A.Nonempty := hS.image _
    have hA_nonneg : ∀ y ∈ A, 0 ≤ y := by rintro y ⟨x, _, rfl⟩; exact abs_nonneg _
    have hA_bdd : BddBelow A := ⟨0, hA_nonneg⟩
    have ha_nonneg : 0 ≤ sInf A := le_csInf hA hA_nonneg
    have hsq_bdd : BddBelow ((fun t : ℝ ↦ t ^ 2) '' A) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg y⟩
    refine le_antisymm ?_ (le_csInf (hA.image _) fun r ⟨y, hyA, hyr⟩ ↦
      hyr ▸ pow_le_pow_left₀ ha_nonneg (csInf_le hA_bdd hyA) 2)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (2 * sInf A + 1))
    have hden : 0 < 2 * sInf A + 1 := by linarith
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_mul : δ * (2 * sInf A + 1) ≤ ε := (le_div_iff₀ hden).mp (min_le_right _ _)
    have hquad_le : (sInf A + δ) ^ 2 ≤ sInf A ^ 2 + ε := by nlinarith
    obtain ⟨y, hyA, hy_lt⟩ := exists_lt_of_csInf_lt hA (by linarith : sInf A < sInf A + δ)
    have hy_sq : y ^ 2 ≤ (sInf A + δ) ^ 2 :=
      pow_le_pow_left₀ (hA_nonneg y hyA) (le_of_lt hy_lt) 2
    linarith [csInf_le hsq_bdd (mem_image_of_mem _ hyA)]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [A, hS]

private lemma iInf_coe_eq_coe_sInf {α : Type*} {S : Set α} {h : α → ℝ}
    (hS : S.Nonempty) (hbdd : BddBelow (h '' S)) :
    (⨅ x ∈ S, (h x : EReal)) = ((sInf (h '' S) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun x ↦ le_iInf fun hx ↦
    EReal.coe_le_coe_iff.mpr (csInf_le hbdd (mem_image_of_mem h hx)))
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨b, hb⟩ := hbdd
  have hlt_top : (⨅ x ∈ S, (h x : EReal)) < ⊤ :=
    lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)
  have hbot_lt : (⊥ : EReal) < ⨅ x ∈ S, (h x : EReal) :=
    lt_of_lt_of_le (EReal.bot_lt_coe b)
      (le_iInf fun x ↦ le_iInf fun hx ↦ EReal.coe_le_coe_iff.mpr (hb (mem_image_of_mem h hx)))
  have hcoe : ((⨅ x ∈ S, (h x : EReal)).toReal : EReal) = ⨅ x ∈ S, (h x : EReal) :=
    EReal.coe_toReal hlt_top.ne hbot_lt.ne.symm
  rw [← hcoe, EReal.coe_le_coe_iff]
  refine le_csInf ⟨h x₀, mem_image_of_mem h hx₀⟩ fun r ⟨x, hx, hxr⟩ ↦ EReal.coe_le_coe_iff.mp ?_
  rw [hcoe, ← hxr]
  exact iInf₂_le x hx

/-- **(vi) `(AQP)` `EReal` optimal value (feasible case)**: when `{x | g(x) ≤ 0}` is nonempty,
both the `|f(x)|` `EReal` infimum and the `(Po4)` `EReal` infimum equal the `EReal` coercions of
`v` and `v^2` where `v = sInf {|f(x)| | g(x) ≤ 0}`. -/
theorem aqp_optEReal_abs_and_sq_of_nonempty {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (hFeas : ∃ x : n → ℝ, Matrix.inhomogQuad Q q q₀ x ≤ 0) :
    let S : Set (n → ℝ) := {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0}
    let vAbs : ℝ := sInf ((fun x ↦ |Matrix.inhomogQuad P p p₀ x|) '' S)
    (⨅ x ∈ S, ((|Matrix.inhomogQuad P p p₀ x| : ℝ) : EReal)) = (vAbs : EReal) ∧
      po4OptEReal P p p₀ Q q q₀ 1 0 0 0 0 ![0] ![1] ![0] = ((vAbs ^ 2 : ℝ) : EReal) := by
  intro S vAbs
  have hS : S.Nonempty := hFeas
  have hbdd1 : BddBelow ((fun x ↦ |Matrix.inhomogQuad P p p₀ x|) '' S) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
  have hbdd2 : BddBelow ((fun x ↦ Matrix.inhomogQuad P p p₀ x ^ 2) '' S) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩
  refine ⟨iInf_coe_eq_coe_sInf hS hbdd1, ?_⟩
  rw [aqp_sq_optEReal_eq, iInf_coe_eq_coe_sInf hS hbdd2]
  congr 1
  have hopt := aqp_optVal_eq_sq P p p₀ Q q q₀
  rw [po4OptVal_def, aqp_image_eq] at hopt
  exact hopt

/-- **(vi) Ye--Zhang epigraph reformulation of `(AQP)`**: minimizing `t` over `t ≥ 0` and
`x : n → ℝ` subject to `g(x) ≤ 0` and `-t ≤ f(x) ≤ t` matches the `EReal` infimum of `|f(x)|`
over `{x | g(x) ≤ 0}`. -/
theorem aqp_epigraph_optEReal_eq {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    (⨅ x ∈ {x : n → ℝ | Matrix.inhomogQuad Q q q₀ x ≤ 0},
        ((|Matrix.inhomogQuad P p p₀ x| : ℝ) : EReal)) =
      ⨅ t : ℝ, ⨅ (_ : 0 ≤ t),
        ⨅ (_ : ∃ x : n → ℝ, Matrix.inhomogQuad Q q q₀ x ≤ 0 ∧
          -t ≤ Matrix.inhomogQuad P p p₀ x ∧ Matrix.inhomogQuad P p p₀ x ≤ t), (t : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf fun _ ↦ le_iInf fun ⟨x, hgx, hlo, hhi⟩ ↦ ?_
    have habs : |Matrix.inhomogQuad P p p₀ x| ≤ t := abs_le.mpr ⟨hlo, hhi⟩
    exact (iInf₂_le x hgx).trans (EReal.coe_le_coe_iff.mpr habs)
  · refine le_iInf fun x ↦ le_iInf fun hgx ↦ ?_
    let t : ℝ := |Matrix.inhomogQuad P p p₀ x|
    have hx_feas : ∃ y : n → ℝ, Matrix.inhomogQuad Q q q₀ y ≤ 0 ∧
        -t ≤ Matrix.inhomogQuad P p p₀ y ∧ Matrix.inhomogQuad P p p₀ y ≤ t :=
      ⟨x, hgx, neg_abs_le _, le_abs_self _⟩
    exact ((iInf_le _ t).trans (iInf_le _ (abs_nonneg _))).trans (iInf_le _ hx_feas)

/-- **(vi) `(AQP-Feas)` subproblem as `(GTRS)`**: for fixed `t : ℝ`, checking feasibility of
`g(x) ≤ 0` on `-t ≤ f(x) ≤ t` by minimizing `g(x)` subject to `-t ≤ f(x) ≤ t` equals
`po4OptEReal Q q q₀ P p p₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![t, t]`. -/
theorem aqpFeas_optEReal_eq_gtrs {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (t : ℝ) :
    (⨅ x ∈ {x : n → ℝ | -t ≤ Matrix.inhomogQuad P p p₀ x ∧ Matrix.inhomogQuad P p p₀ x ≤ t},
        (Matrix.inhomogQuad Q q q₀ x : EReal)) =
      po4OptEReal Q q q₀ P p p₀ 0 0 0 1 0 ![0, 0] ![1, -1] ![t, t] := by
  simpa using (gtrs_optEReal_eq Q q q₀ P p p₀ (-t) t).symm

end SpecialCases

end Papers.arxiv_2012_10327
