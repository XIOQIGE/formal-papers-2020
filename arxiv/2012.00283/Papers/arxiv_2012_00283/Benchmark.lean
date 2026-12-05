module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chris Monico and Ayan Mahalanobis, "A remark on MAKE -- a Matrix Action Key Exchange",
arXiv:2012.00283 (v1), https://arxiv.org/abs/2012.00283. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2012_00283.Analysis
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete $k = 3, p = 17$ Benchmark and Joint Non-Vacuity (Sections 3–4)

This module provides a concrete invertible, non-commuting $3 \times 3$ instance over
$\mathbb{F}_{17}$ in the $k = 3, p = 17$ parameter regime of Chris Monico and Ayan Mahalanobis,
"A remark on MAKE -- a Matrix Action Key Exchange" (`arXiv:2012.00283v1`,
`make_paper.tex`, lines 118–124, 162–165).

It explicitly verifies joint non-vacuity of all standing and attack hypotheses:
* `makeBenchM` and `makeBenchH` are invertible and non-commuting in
  $\mathrm{GL}_3(\mathbb{F}_{17})$;
* `makeBenchE` is an invertible $6 \times 6$ matrix row-reducing the flattened $6 \times 9$ system
  matrix `makeFlattenedMatrix makeBenchM makeBenchH 4` to reduced row-echelon form with 5 pivot
  rows and 1 zero row, establishing
  `Module.finrank (ZMod 17) (makeSolutionSubmodule makeBenchM makeBenchH 4) = 1`;
* `(makeBenchF, makeBenchG)` is a nonzero element of `makeSolutionSubmodule makeBenchM makeBenchH 4`
  with $m = 4 > k - 1 = 2$, yielding an invertible `evalTrunc makeBenchH makeBenchG` and exact
  recovery of `makeSharedKey makeBenchM makeBenchH 4 5` via `makeAttackKey`.

## Main declarations

* `Papers.arxiv_2012_00283.makeBenchM`, `Papers.arxiv_2012_00283.makeBenchH`: Concrete
  invertible non-commuting $3 \times 3$ matrices over $\mathbb{F}_{17}$.
* `Papers.arxiv_2012_00283.makeBenchF`, `Papers.arxiv_2012_00283.makeBenchG`: Explicit nonzero
  solution coefficients in $\mathbb{F}_{17}^3 \times \mathbb{F}_{17}^3$ for private exponent
  $m = 4$.
* `Papers.arxiv_2012_00283.makeBenchE`: Invertible $6 \times 6$ row-reducing matrix certifying
  the 5-pivot, 1-zero-row reduced row-echelon form.
* `Papers.arxiv_2012_00283.makeBench_finrank_eq_one`: Proof that the benchmark solution space has
  dimension $1$ over $\mathbb{F}_{17}$.
* `Papers.arxiv_2012_00283.makeBench_attack_recovers_sharedKey`: Joint non-vacuity and concrete
  key-recovery theorem for $(m, n) = (4, 5)$.

## Source correspondence

* Sections 3–4, $k = 3, p = 17$ benchmark regime and 1-dimensional solution-space witness
  (`make_paper.tex` lines 118–124, 162–165): `makeBenchM`, `makeBenchH`, `makeBenchF`,
  `makeBenchG`, `makeBenchE`, `makeBench_finrank_eq_one`, `makeBench_attack_recovers_sharedKey`.
-/

public section

namespace Papers.arxiv_2012_00283

open scoped Matrix

/-- Concrete invertible $3 \times 3$ matrix $M$ over $\mathbb{F}_{17}$ in the $k = 3, p = 17$
benchmark regime of Monico–Mahalanobis (`make_paper.tex` lines 118–120, 162–163):
$$M = \begin{pmatrix} 1 & 2 & 0 \\ 0 & 1 & 3 \\ 1 & 0 & 1 \end{pmatrix},
\qquad \det M = 7 \ne 0.$$ -/
def makeBenchM : Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  Matrix.of ![
    ![1, 2, 0],
    ![0, 1, 3],
    ![1, 0, 1]
  ]

/-- Concrete invertible $3 \times 3$ matrix $H$ over $\mathbb{F}_{17}$ in the $k = 3, p = 17$
benchmark regime (`make_paper.tex` lines 118–120, 162–163):
$$H = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 2 \\ 1 & 1 & 0 \end{pmatrix}, \qquad \det H = 2 \ne 0,$$
with characteristic relation $H^3 = 2 I + 2 H$. -/
def makeBenchH : Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  Matrix.of ![
    ![0, 1, 0],
    ![0, 0, 2],
    ![1, 1, 0]
  ]

/-- Coefficient vector $f = (0, 8, 8) \in \mathbb{F}_{17}^3$ representing
$f(H) = 8 H + 8 H^2 = 4 H^4$ for private exponent $m = 4 > k - 1 = 2$. -/
def makeBenchF : Fin 3 → ZMod 17 :=
  ![0, 8, 8]

/-- Coefficient vector $g = (0, 2, 16) \in \mathbb{F}_{17}^3$ representing
$g(H) = 2 H - H^2$, which satisfies $H^4 g(H) = 4 I$ and $\det g(H) = 4 \ne 0$ in
$\mathbb{F}_{17}$. -/
def makeBenchG : Fin 3 → ZMod 17 :=
  ![0, 2, 16]

/-- Explicit invertible $6 \times 6$ matrix $E$ over $\mathbb{F}_{17}$ row-reducing
`makeFlattenedMatrix makeBenchM makeBenchH 4` to reduced row-echelon form with 5 pivot rows and 1
zero row whose right-hand row is `(makeBenchF, makeBenchG)`. -/
def makeBenchE : Matrix (Fin 6) (Fin 6) (ZMod 17) :=
  Matrix.of ![
    ![1, 1, 11, 11, 12, 0],
    ![7, 8, 12, 1, 12, 0],
    ![13, 12, 3, 11, 0, 0],
    ![11, 4, 15, 0, 11, 0],
    ![3, 0, 16, 4, 15, 0],
    ![0, 8, 8, 0, 2, 16]
  ]

private def makeBenchEInv : Matrix (Fin 6) (Fin 6) (ZMod 17) :=
  Matrix.of ![
    ![1, 2, 0, 0, 1, 0],
    ![0, 1, 3, 2, 0, 0],
    ![2, 0, 2, 2, 6, 0],
    ![6, 12, 4, 5, 8, 0],
    ![4, 10, 7, 9, 14, 0],
    ![7, 11, 3, 16, 8, 16]
  ]

private def makeBenchZ : Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  Matrix.of ![
    ![11, 5, 13],
    ![12, 9, 8],
    ![13, 6, 1]
  ]

private def makeBenchL : Matrix (Fin 6) (Fin 9) (ZMod 17) :=
  Matrix.of ![
    ![1, 2, 0, 0, 1, 3, 1, 0, 1],
    ![0, 1, 3, 2, 0, 2, 1, 3, 3],
    ![2, 0, 2, 2, 6, 6, 2, 1, 5],
    ![6, 12, 4, 5, 8, 9, 4, 11, 16],
    ![4, 10, 7, 9, 14, 16, 16, 3, 5],
    ![7, 11, 3, 16, 8, 11, 5, 4, 6]
  ]

private def makeBenchRREF : Matrix (Fin 6) (Fin 9) (ZMod 17) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 5, 5, 1, 6],
    ![0, 1, 0, 0, 0, 4, 14, 15, 14],
    ![0, 0, 1, 0, 0, 10, 7, 7, 2],
    ![0, 0, 0, 1, 0, 1, 0, 9, 0],
    ![0, 0, 0, 0, 1, 7, 2, 3, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

private theorem makeZ_bench_eq :
    makeZ makeBenchM makeBenchH 4 = makeBenchZ := by
  rw [makeZ_eq_pow_mul_pow]
  decide

private theorem makeFlattenedMatrix_bench_eq :
    makeFlattenedMatrix makeBenchM makeBenchH 4 = makeBenchL := by
  ext r c
  have hZ : makeZ makeBenchM makeBenchH 4 = makeBenchZ := makeZ_bench_eq
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
  · rw [makeFlattenedMatrix_castAdd]
    fin_cases i <;> fin_cases c <;> decide
  · rw [makeFlattenedMatrix_natAdd, hZ]
    fin_cases i <;> fin_cases c <;> decide

private theorem makeBenchE_mul_flattened :
    makeBenchE * makeFlattenedMatrix makeBenchM makeBenchH 4 = makeBenchRREF := by
  rw [makeFlattenedMatrix_bench_eq]
  decide

private theorem prime_17 : Nat.Prime 17 := by decide

private theorem makeBenchRREF_diag :
    ∀ i : Fin 6, i.1 < 5 → makeBenchRREF i ⟨i.1, by omega⟩ = 1 := by
  intro i hi
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hi (by decide)

private theorem makeBenchRREF_isRowEchelon : makeBenchRREF.IsRowEchelon := by
  intro i₁ i₂ hlt j₁ hj₁
  by_cases hi₁ : i₁.1 < 5
  · have hj_le : j₁.1 ≤ i₁.1 := by
      by_contra h
      have hlt' : (⟨i₁.1, by omega⟩ : Fin 9) < j₁ := by
        change i₁.1 < j₁.1
        omega
      have hzero := hj₁ ⟨i₁.1, by omega⟩ hlt'
      have hone := makeBenchRREF_diag i₁ hi₁
      rw [hone] at hzero
      exact (by decide : (1 : ZMod 17) ≠ 0) hzero
    have hji₂ : j₁.1 < i₂.1 := lt_of_le_of_lt hj_le hlt
    fin_cases i₂ <;> fin_cases j₁ <;> dsimp at hji₂ <;> first | omega | decide
  · omega

/-- The benchmark solution space `makeSolutionSubmodule makeBenchM makeBenchH 4` over
$\mathbb{F}_{17}$ has dimension $1$, witnessing joint non-vacuity of the dimension-1 attack
theorems (`make_paper.tex` lines 118–124, 162–165). -/
theorem makeBench_finrank_eq_one :
    Module.finrank (ZMod 17) (makeSolutionSubmodule makeBenchM makeBenchH 4) = 1 := by
  have hE : IsUnit makeBenchE :=
    isUnit_iff_exists.mpr ⟨makeBenchEInv, by decide, by decide⟩
  have hEL : (makeBenchE * makeFlattenedMatrix makeBenchM makeBenchH 4).IsRowEchelon := by
    rw [makeBenchE_mul_flattened]
    exact makeBenchRREF_isRowEchelon
  have huniq : Unique {i : Fin 6 // makeBenchRREF i = 0} :=
    { default := ⟨5, by decide⟩
      uniq := fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact absurd (congrFun hi 0) (by decide)
        · exact absurd (congrFun hi 1) (by decide)
        · exact absurd (congrFun hi 2) (by decide)
        · exact absurd (congrFun hi 3) (by decide)
        · exact absurd (congrFun hi 4) (by decide)
        · rfl }
  have hcard : Nat.card {i : Fin 6 // makeBenchRREF i = 0} = 1 := Nat.card_unique
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  rw [finrank_makeSolutionSubmodule_eq_natCard_zero_rows makeBenchM makeBenchH 4 makeBenchE hE hEL,
    makeBenchE_mul_flattened]
  exact hcard

private theorem makeBench_mem_sol :
    (makeBenchF, makeBenchG) ∈ makeSolutionSubmodule makeBenchM makeBenchH 4 := by
  have hrow : makeCoeffEquiv (ZMod 17) 3 (makeBenchF, makeBenchG) = makeBenchE 5 := by
    ext r
    fin_cases r
    · exact (makeCoeffEquiv_apply_castAdd (makeBenchF, makeBenchG) 0).trans (by decide)
    · exact (makeCoeffEquiv_apply_castAdd (makeBenchF, makeBenchG) 1).trans (by decide)
    · exact (makeCoeffEquiv_apply_castAdd (makeBenchF, makeBenchG) 2).trans (by decide)
    · exact (makeCoeffEquiv_apply_natAdd (makeBenchF, makeBenchG) 0).trans (by decide)
    · exact (makeCoeffEquiv_apply_natAdd (makeBenchF, makeBenchG) 1).trans (by decide)
    · exact (makeCoeffEquiv_apply_natAdd (makeBenchF, makeBenchG) 2).trans (by decide)
  have h5 : makeBenchE 5 ᵥ* makeFlattenedMatrix makeBenchM makeBenchH 4 = 0 := by
    have hmul : makeBenchE 5 ᵥ* makeFlattenedMatrix makeBenchM makeBenchH 4 =
        (makeBenchE * makeFlattenedMatrix makeBenchM makeBenchH 4) 5 := by
      ext c
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [hmul, makeBenchE_mul_flattened]
    decide
  have hmem := (vecMul_makeFlattenedMatrix_eq_zero_iff makeBenchM makeBenchH 4 (makeBenchE 5)).mp h5
  rw [← hrow, LinearEquiv.symm_apply_apply] at hmem
  exact hmem

private theorem makeBench_isUnit_M : IsUnit makeBenchM := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩

private theorem makeBench_isUnit_H : IsUnit makeBenchH := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨9, by decide⟩

private theorem makeBench_noncomm : makeBenchM * makeBenchH ≠ makeBenchH * makeBenchM := by
  decide

private theorem makeBench_sol_ne_zero : (makeBenchF, makeBenchG) ≠ 0 := by
  intro h
  have h1 : makeBenchF 1 = 0 := congrFun (congrArg Prod.fst h) 1
  exact absurd h1 (by decide)

/-- Joint non-vacuity and concrete key-recovery theorem in the paper's $k = 3, p = 17$ benchmark
regime (`make_paper.tex` lines 118–124, 162–165): `makeBenchM` and `makeBenchH` are invertible,
non-commuting $3 \times 3$ matrices over $\mathbb{F}_{17}$, the solution space has dimension $1$,
`(makeBenchF, makeBenchG)` is a nonzero solution to the homogeneous linear system Equation (2)
for private exponent $m = 4 > k - 1$ with $g(H)$ invertible, and the four-step attack formula
`makeAttackKey` recovers the exact shared secret key for $(m, n) = (4, 5)$. -/
theorem makeBench_attack_recovers_sharedKey :
    IsUnit makeBenchM ∧
      IsUnit makeBenchH ∧
      makeBenchM * makeBenchH ≠ makeBenchH * makeBenchM ∧
      Module.finrank (ZMod 17) (makeSolutionSubmodule makeBenchM makeBenchH 4) = 1 ∧
      (makeBenchF, makeBenchG) ∈ makeSolutionSubmodule makeBenchM makeBenchH 4 ∧
      (makeBenchF, makeBenchG) ≠ 0 ∧
      IsUnit (evalTrunc makeBenchH makeBenchG) ∧
      makeAttackKey makeBenchH (makeSum makeBenchM makeBenchH 4)
        (makeSum makeBenchM makeBenchH 5) makeBenchF makeBenchG =
        makeSharedKey makeBenchM makeBenchH 4 5 := by
  have hg : IsUnit (evalTrunc makeBenchH makeBenchG) := by
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    exact isUnit_evalTrunc_of_finrank_makeSolutionSubmodule_eq_one
      makeBenchM makeBenchH 4 makeBench_isUnit_H makeBench_finrank_eq_one
      makeBench_mem_sol makeBench_sol_ne_zero
  have hrec : makeAttackKey makeBenchH (makeSum makeBenchM makeBenchH 4)
      (makeSum makeBenchM makeBenchH 5) makeBenchF makeBenchG =
      makeSharedKey makeBenchM makeBenchH 4 5 :=
    makeAttackKey_eq_makeSharedKey makeBenchM makeBenchH 4 5 makeBenchF makeBenchG
      makeBench_mem_sol hg
  exact ⟨makeBench_isUnit_M, makeBench_isUnit_H, makeBench_noncomm, makeBench_finrank_eq_one,
    makeBench_mem_sol, makeBench_sol_ne_zero, hg, hrec⟩

end Papers.arxiv_2012_00283
