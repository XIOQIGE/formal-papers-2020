module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhao, Hongwei Liu, Zexian Liu, "New
   subspace minimization conjugate gradient methods based on regularization model for
   unconstrained optimization", arXiv:2004.01455 (v1), https://arxiv.org/abs/2004.01455v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Optimization.TrustRegion.RegularizedQuadratic

/-!
# Whole-Space and Two-Dimensional Subspace $p$-Regularized Subproblems

Formalization in Lean 4 under standard Lean axioms of the $p$-regularized quadratic subproblem
theory, two-dimensional subspace reductions, explicit $2 \times 2$ inverse formulas, and
closed-form cubic/quartic radial secular roots from Zhao, Liu, and Liu (`arXiv:2004.01455v1`).

## Main declarations

- **Whole-space optimality bridges and indefinite-curvature counterexamples**:
  `Papers.arxiv_2004_01455.pRegMinimizer_iff`,
  `Papers.arxiv_2004_01455.pRegMinimizer_norm_eq`,
  `Papers.arxiv_2004_01455.scaledPRegMinimizer_iff_symmetric`,
  `Papers.arxiv_2004_01455.scaledPRegMinimizer_norm_eq`,
  `Papers.arxiv_2004_01455.existsUnique_nonneg_secular_root_of_posDef`,
  `Papers.arxiv_2004_01455.scaledPRegMinimizer_iff_posDef_secular`,
  `Papers.arxiv_2004_01455.selfScaledPRegMinimizer_iff`,
  `Papers.arxiv_2004_01455.existsUnique_selfScaledPRegMinimizer`,
  `Papers.arxiv_2004_01455.selfScaledRadial_pos_of_grad_ne_zero`,
  `Papers.arxiv_2004_01455.selfScaledRadial_zero_of_grad_zero`,
  `Papers.arxiv_2004_01455.theorem2_2_hard_case_disproof`,
  `Papers.arxiv_2004_01455.theorem2_2_multiple_roots_disproof`.
- **Two-by-two symmetric positive definite matrices and inverse formulas**:
  `Papers.arxiv_2004_01455.twoByTwoSym`, `Papers.arxiv_2004_01455.isHermitian_twoByTwoSym`,
  `Papers.arxiv_2004_01455.twoByTwoSym_det`, `Papers.arxiv_2004_01455.posDef_twoByTwoSym`,
  `Papers.arxiv_2004_01455.inv_twoByTwoSym`, `Papers.arxiv_2004_01455.inv_twoByTwoSym_mulVec`,
  `Papers.arxiv_2004_01455.neg_inv_twoByTwoSym_mulVec`.
- **Two-dimensional subspace formulation and optimality**:
  `Papers.arxiv_2004_01455.subspaceSpanMat`, `Papers.arxiv_2004_01455.subspaceVec`,
  `Papers.arxiv_2004_01455.subspaceVec_injective`, `Papers.arxiv_2004_01455.subspaceGrad`,
  `Papers.arxiv_2004_01455.subspaceCurvMat`, `Papers.arxiv_2004_01455.subspaceGramMat`,
  `Papers.arxiv_2004_01455.subspaceCurvMat_posDef`,
  `Papers.arxiv_2004_01455.subspaceGramMat_posDef`,
  `Papers.arxiv_2004_01455.scaledPRegObj_self_subspaceVec`,
  `Papers.arxiv_2004_01455.scaledPRegObj_one_subspaceVec`,
  `Papers.arxiv_2004_01455.isMinOn_subspace_self_iff`,
  `Papers.arxiv_2004_01455.existsUnique_isMinOn_subspace_self`,
  `Papers.arxiv_2004_01455.isMinOn_subspace_one_iff`,
  `Papers.arxiv_2004_01455.existsUnique_isMinOn_subspace_one`,
  `Papers.arxiv_2004_01455.subspace_self_minimizer_coords`,
  `Papers.arxiv_2004_01455.subspace_one_minimizer_coords`,
  `Papers.arxiv_2004_01455.subspace_one_smcg_coords`.
- **Closed-form radial roots (`p = 3` and `p = 4` via `Real.signedCbrt`)**:
  `Papers.arxiv_2004_01455.radialRoot`, `Papers.arxiv_2004_01455.radialRootP3`,
  `Papers.arxiv_2004_01455.radialRoot_three_eq`, `Papers.arxiv_2004_01455.radialRootP4`,
  `Papers.arxiv_2004_01455.radialRoot_four_eq`.
- **Concrete subspace witnesses**:
  `Papers.arxiv_2004_01455.subspace2D_self_scaled_witness_p3`,
  `Papers.arxiv_2004_01455.subspace2D_self_scaled_witness_p4`,
  `Papers.arxiv_2004_01455.subspace2D_euclidean_witness_p3`.

## Source correspondence

- `template.tex` (`arXiv:2004.01455v1`):
  - Section 2, Section 2.1: eqs. (2.1)–(2.14), Theorem 2.1,
    Theorem 2.2, Inference 2.3, and Remark 1.
  - Section 2.2: eqs. (2.15)–(2.21) (two-dimensional subspace reduction
    for $A = H$ and $A = I$).
  - Section 3.1: eqs. (3.8)–(3.13) (explicit $2 \times 2$ self-scaled
    step coordinates and closed-form radial roots for $p = 3$ and $p = 4$) and eqs. (3.14)–(3.17)
    (explicit $2 \times 2$ identity-scaled step coordinates).

## Formalization Notes

- **Section 2.1, Theorem 2.2 (`eq:2.10`–`eq:2.12`)**: the source states
  Theorem 2.2 for general symmetric $H$ (assuming only symmetry on $H$ and $A \succ 0$) as an
  "if and only if" with $z^*$ taken to be "the unique non-negative root" of the secular equation
  (`eq:2.12`), and claims in the preceding paragraph that $\beta = 0$ implies $x^* = 0$ is the
  unique global minimizer. When $H$ is indefinite, both claims fail:
  1. **Hard case ($\beta = 0$, $c = 0$)**: for $H = \mathrm{diag}(-1)$, $A = I_1$, $c = 0$,
     $\sigma = 1$, $p = 3$ (`theorem2_2_hard_case_disproof`), $z^* = 0$ is indeed the unique
     nonnegative root of the secular equation, yet $H + \sigma (z^*)^{p-2} A = [-1]$ is not
     positive semidefinite, $x = 0$ is not a global minimizer, and $x = [1]$ (with norm $1 \ne 0$)
     is a global minimizer.
  2. **Non-uniqueness of secular roots ($\beta \ne 0$)**: for $H = \mathrm{diag}(-3)$, $A = I_1$,
     $c = [1]$, $\sigma = 1$, $p = 3$ (`theorem2_2_multiple_roots_disproof`), the secular
     equation admits three distinct positive roots, and the smallest root fails second-order
     positive semidefiniteness.
  The repaired general symmetric statement (`scaledPRegMinimizer_iff_symmetric`) replaces $z^*$
  in (`eq:2.10`–`eq:2.11`) by $\|x^*\|_A$, while the secular characterization
  (`scaledPRegMinimizer_iff_posDef_secular`) holds whenever $H \succ 0$ and $A \succ 0$ (which is
  the setting used in Section 2.2 and Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2004_01455

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Section 1: Whole-Space Bridges and Indefinite-Curvature Counterexamples -/

section Section2_1

variable {m : Type*} [Fintype m]

/-- First- and second-order global optimality characterization for the Euclidean
$p$-regularized quadratic subproblem (`p > 2`, `σ > 0`, symmetric `H`). -/
theorem pRegMinimizer_iff [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) (c : m → ℝ) {σ p : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (x : m → ℝ) :
    IsMinOn (Optimization.pRegObj H c σ p) Set.univ x ↔
      (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).mulVec x = -c ∧
      (H + (σ * ‖WithLp.toLp 2 x‖ ^ (p - 2)) • (1 : Matrix m m ℝ)).PosSemidef :=
  Optimization.isMinOn_pRegObj_iff hH c hσ hp x

/-- Any two global minimizers of the Euclidean $p$-regularized quadratic subproblem have the
same Euclidean norm. -/
theorem pRegMinimizer_norm_eq {H : Matrix m m ℝ} (hH : H.IsHermitian) {c : m → ℝ}
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {x y : m → ℝ}
    (hx : IsMinOn (Optimization.pRegObj H c σ p) Set.univ x)
    (hy : IsMinOn (Optimization.pRegObj H c σ p) Set.univ y) :
    ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ :=
  Optimization.norm_eq_of_isMinOn_pRegObj hH hσ hp hx hy

/-- Repaired global optimality characterization for the scaled-norm $p$-regularized quadratic
subproblem with general symmetric `H` and positive definite scaling `A`: the shift parameter
uses `Optimization.scaledNorm A x` rather than an arbitrary secular root. -/
theorem scaledPRegMinimizer_iff_symmetric {H A : Matrix m m ℝ} (hH : H.IsHermitian)
    (hA : A.PosDef) (c : m → ℝ) {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) (x : m → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ x ↔
      (H + (σ * (Optimization.scaledNorm A x) ^ (p - 2)) • A).mulVec x = -c ∧
      (H + (σ * (Optimization.scaledNorm A x) ^ (p - 2)) • A).PosSemidef :=
  Optimization.isMinOn_scaledPRegObj_iff hH hA c hσ hp x

/-- Any two global minimizers of the scaled-norm $p$-regularized quadratic subproblem have the
same `A`-scaled norm. -/
theorem scaledPRegMinimizer_norm_eq {H A : Matrix m m ℝ} (hH : H.IsHermitian)
    (hA : A.PosDef) {c : m → ℝ} {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {x y : m → ℝ}
    (hx : IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ x)
    (hy : IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ y) :
    Optimization.scaledNorm A x = Optimization.scaledNorm A y :=
  Optimization.scaledNorm_eq_of_isMinOn_scaledPRegObj hH hA hσ hp hx hy

private lemma cfcSqrt_inv_isHermitian [DecidableEq m] (A : Matrix m m ℝ) :
    (CFC.sqrt A)⁻¹.IsHermitian := by
  have hS : (CFC.sqrt A).IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS.eq]

/-- For positive definite `H` and `A`, `(CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹` is positive
definite. -/
theorem posDef_inv_cfcSqrt_conjugate [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.PosDef) (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).PosDef := by
  have hstar : star (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ := (cfcSqrt_inv_isHermitian A).eq
  nth_rewrite 1 [← hstar]
  have hunit : IsUnit (CFC.sqrt A)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hH

/-- When both `H` and `A` are positive definite, `0 ≤ σ`, and `2 < p`, the spectral secular
equation for `(CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹` has a unique nonnegative root. -/
theorem existsUnique_nonneg_secular_root_of_posDef [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.PosDef) (hA : A.PosDef) (c : m → ℝ)
    {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p)
    (hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian :=
      (posDef_inv_cfcSqrt_conjugate hH hA).isHermitian) :
    ∃! z : ℝ, 0 ≤ z ∧
      Optimization.pRegSecularFun hH'.eigenvalues
        ((hH'.eigenvectorUnitary : Matrix m m ℝ)ᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c))
        σ p z = 0 := by
  have hpd : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).PosDef :=
    posDef_inv_cfcSqrt_conjugate hH hA
  have hμ : ∀ i, 0 < hH'.eigenvalues i := fun i ↦ hpd.eigenvalues_pos i
  exact Optimization.existsUnique_nonneg_pRegSecularFun_eq_zero hμ _ hσ hp

/-- Spectral secular characterization of the unique global minimizer of `scaledPRegObj` when
both `H` and `A` are positive definite (`0 < σ`, `2 < p`). -/
theorem scaledPRegMinimizer_iff_posDef_secular [DecidableEq m]
    {H A : Matrix m m ℝ} (hH : H.PosDef) (hA : A.PosDef) (c : m → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) {z : ℝ} (hz : 0 ≤ z)
    (hsec : ∀ hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian,
      Optimization.pRegSecularFun hH'.eigenvalues
        ((hH'.eigenvectorUnitary : Matrix m m ℝ)ᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c))
        σ p z = 0)
    (x : m → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ x ↔
      (H + (σ * z ^ (p - 2)) • A).mulVec x = -c :=
  Optimization.isMinOn_scaledPRegObj_iff_secular hH hA c hσ hp hz hsec x

/-- Closed-form global minimizer characterization for the self-scaled SPD subproblem
(`A = H`, `H.PosDef`, `0 < σ`, `2 < p`). -/
theorem selfScaledPRegMinimizer_iff [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) (c : m → ℝ) {σ p z : ℝ}
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : Optimization.pRegRadialFun σ p (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) z = 0)
    (x : m → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H H c σ p) Set.univ x ↔
      x = -(1 / (1 + σ * z ^ (p - 2))) • H⁻¹.mulVec c :=
  Optimization.isMinOn_scaledPRegObj_self_iff hH c hσ hp hz hrad x

/-- Existence and uniqueness of the global minimizer of the self-scaled SPD subproblem
(`A = H`, `H.PosDef`, `0 < σ`, `2 < p`). -/
theorem existsUnique_selfScaledPRegMinimizer {H : Matrix m m ℝ} (hH : H.PosDef) (c : m → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃! x : m → ℝ, IsMinOn (Optimization.scaledPRegObj H H c σ p) Set.univ x :=
  Optimization.existsUnique_isMinOn_scaledPRegObj_self hH c hσ hp

/-- When `c ≠ 0` and `H.PosDef`, any nonnegative root of the self-scaled radial equation is
strictly positive. -/
theorem selfScaledRadial_pos_of_grad_ne_zero [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) {c : m → ℝ} (hc : c ≠ 0)
    {σ p z : ℝ} (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : Optimization.pRegRadialFun σ p (Real.sqrt (dotProduct c (H⁻¹.mulVec c))) z = 0) :
    0 < z := by
  have hq : 0 < Real.sqrt (dotProduct c (H⁻¹.mulVec c)) :=
    Real.sqrt_pos.mpr (by simpa using hH.inv.dotProduct_mulVec_pos hc)
  exact Optimization.pos_of_pRegRadialFun_eq_zero hp hq hz hrad

/-- When `c = 0`, the unique nonnegative root of the self-scaled radial equation is `0`. -/
theorem selfScaledRadial_zero_of_grad_zero [DecidableEq m]
    (H : Matrix m m ℝ) {σ p z : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : Optimization.pRegRadialFun σ p
      (Real.sqrt (dotProduct (0 : m → ℝ) (H⁻¹.mulVec (0 : m → ℝ)))) z = 0) :
    z = 0 := by
  have hq : Real.sqrt (dotProduct (0 : m → ℝ) (H⁻¹.mulVec (0 : m → ℝ))) = 0 := by simp
  rw [hq] at hrad
  exact (Optimization.pRegRadialFun_eq_zero_iff_zero hσ hp hz).mp hrad

/-- Hard-case indefinite-curvature counterexample on `Fin 1`: for `H = diag(-1)`, `A = 1`,
`c = 0`, `σ = 1`, `p = 3` (all standing assumptions `H.IsHermitian`, `A.PosDef`, `0 < σ`, `2 < p`
hold), `z = 0` is the unique nonnegative root of `Optimization.pRegSecularFun`, yet
`H + (σ * 0 ^ (p - 2)) • A` is not positive semidefinite, `x = 0` is not a global minimizer,
and `x = ![1]` is a global minimizer. -/
theorem theorem2_2_hard_case_disproof :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := 0
    let σ : ℝ := 1
    let p : ℝ := 3
    H.IsHermitian ∧ A.PosDef ∧ 0 < σ ∧ 2 < p ∧
      (∃! z : ℝ, 0 ≤ z ∧ Optimization.pRegSecularFun ![-1] 0 σ p z = 0) ∧
      (∀ hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian,
        ∃! z : ℝ, 0 ≤ z ∧
          Optimization.pRegSecularFun hH'.eigenvalues
            ((hH'.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c))
            σ p z = 0) ∧
      Optimization.pRegSecularFun ![-1] 0 σ p 0 = 0 ∧
      IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ ![1] ∧
      ¬ (H + (σ * (0 : ℝ) ^ (p - 2)) • A).PosSemidef ∧
      ¬ IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ 0 := by
  intro H A c σ p
  have hHerm : H.IsHermitian := isHermitian_diagonal ![-1]
  have hA : A.PosDef := Matrix.PosDef.one
  have hσ : 0 < σ := by norm_num
  have hp : 2 < p := by norm_num
  obtain ⟨huniq, hsec0, _, _, hmin1, _, hnot0⟩ := Optimization.pReg_indefinite_hard_case_witness
  have hspec_uniq : ∀ hH' : ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).IsHermitian,
      ∃! z : ℝ, 0 ≤ z ∧
        Optimization.pRegSecularFun hH'.eigenvalues
          ((hH'.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.mulVec ((CFC.sqrt A)⁻¹.mulVec c))
          σ p z = 0 := by
    intro hH'
    refine ⟨0, ⟨le_rfl, ?_⟩, fun z ⟨_, hz⟩ ↦ ?_⟩
    · simp [c, Optimization.pRegSecularFun_zero_coeff]
    · simp only [c, mulVec_zero, Optimization.pRegSecularFun_zero_coeff, neg_eq_zero,
        sq_eq_zero_iff] at hz
      exact hz
  have hnot_psd : ¬ (H + (σ * (0 : ℝ) ^ (p - 2)) • A).PosSemidef := by
    intro hpsd
    have hdiag := hpsd.diag_nonneg (i := 0)
    have hpow0 : (0 : ℝ) ^ (p - 2) = 0 := Real.zero_rpow (by norm_num [p])
    simp only [hpow0, mul_zero, zero_smul, add_zero, H, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero] at hdiag
    linarith
  exact ⟨hHerm, hA, hσ, hp, huniq, hspec_uniq, hsec0, hmin1, hnot_psd, hnot0⟩

/-- Multiple-roots indefinite-curvature counterexample on `Fin 1`: for `H = diag(-3)`, `A = 1`,
`c = ![1]`, `σ = 1`, `p = 3`, the secular equation admits three distinct strictly positive roots
`z₂ < z₃ < z₁`, and the sub-critical stationary point corresponding to `z₂` fails to be a
global minimizer. -/
theorem theorem2_2_multiple_roots_disproof :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-3]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := ![1]
    let σ : ℝ := 1
    let p : ℝ := 3
    let z₂ : ℝ := (3 - Real.sqrt 5) / 2
    let z₃ : ℝ := (3 + Real.sqrt 5) / 2
    let z₁ : ℝ := (3 + Real.sqrt 13) / 2
    let x₂ : Fin 1 → ℝ := ![-1 / (-3 + z₂)]
    H.IsHermitian ∧ A.PosDef ∧ 0 < σ ∧ 2 < p ∧
      0 < z₂ ∧ z₂ < z₃ ∧ z₃ < z₁ ∧
      Optimization.pRegSecularFun ![-3] c σ p z₂ = 0 ∧
      Optimization.pRegSecularFun ![-3] c σ p z₃ = 0 ∧
      Optimization.pRegSecularFun ![-3] c σ p z₁ = 0 ∧
      (H + (σ * z₂ ^ (p - 2)) • A).mulVec x₂ = -c ∧
      ¬ IsMinOn (Optimization.scaledPRegObj H A c σ p) Set.univ x₂ := by
  intro H A c σ p z₂ z₃ z₁ x₂
  obtain ⟨hz2, hz23, hz31, hs2, hs3, hs1, hstat, hnotmin⟩ :=
    Optimization.pReg_indefinite_multiple_roots_witness
  exact ⟨isHermitian_diagonal ![-3], Matrix.PosDef.one, by norm_num, by norm_num,
    hz2, hz23, hz31, hs2, hs3, hs1, hstat, hnotmin⟩

end Section2_1

/-! ### Section 2: Two-by-Two Symmetric Matrices, Positive Definiteness, and Inverses -/

section TwoByTwo

/-- A real symmetric `2 × 2` matrix with entries `[[a, b], [b, d]]`. -/
def twoByTwoSym (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, b], ![b, d]]

lemma twoByTwoSym_def (a b d : ℝ) :
    twoByTwoSym a b d = Matrix.of ![![a, b], ![b, d]] := rfl

@[simp, grind =]
lemma twoByTwoSym_zero_zero (a b d : ℝ) : twoByTwoSym a b d 0 0 = a := rfl

@[simp, grind =]
lemma twoByTwoSym_zero_one (a b d : ℝ) : twoByTwoSym a b d 0 1 = b := rfl

@[simp, grind =]
lemma twoByTwoSym_one_zero (a b d : ℝ) : twoByTwoSym a b d 1 0 = b := rfl

@[simp, grind =]
lemma twoByTwoSym_one_one (a b d : ℝ) : twoByTwoSym a b d 1 1 = d := rfl

lemma twoByTwoSym_add (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    twoByTwoSym a₁ b₁ d₁ + twoByTwoSym a₂ b₂ d₂ =
      twoByTwoSym (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma twoByTwoSym_smul (t a b d : ℝ) :
    t • twoByTwoSym a b d = twoByTwoSym (t * a) (t * b) (t * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `twoByTwoSym a b d` matrix is symmetric (Hermitian over `ℝ`). -/
lemma isHermitian_twoByTwoSym (a b d : ℝ) : (twoByTwoSym a b d).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit determinant formula `a * d - b ^ 2` for `twoByTwoSym a b d`. -/
lemma twoByTwoSym_det (a b d : ℝ) : (twoByTwoSym a b d).det = a * d - b ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Sylvester's criterion for a `2 × 2` real symmetric matrix: `a > 0` and `a * d - b ^ 2 > 0`
implies positive definiteness. -/
theorem posDef_twoByTwoSym {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (twoByTwoSym a b d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_twoByTwoSym a b d) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ ((twoByTwoSym a b d).mulVec x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, twoByTwoSym_zero_zero,
      twoByTwoSym_zero_one, twoByTwoSym_one_zero, twoByTwoSym_one_one]
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx <| by ext i; fin_cases i <;> assumption
    have hx0_sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    rw [hx1]
    nlinarith
  · have hscale : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
    have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
    have hpos : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) := by
      rw [hscale]
      nlinarith [sq_nonneg (a * x 0 + b * x 1)]
    exact pos_of_mul_pos_right hpos ha.le

/-- Equivalence characterizing positive definiteness of `twoByTwoSym a b d`. -/
theorem posDef_twoByTwoSym_iff {a b d : ℝ} :
    (twoByTwoSym a b d).PosDef ↔ 0 < a ∧ 0 < a * d - b ^ 2 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hdet⟩ ↦ posDef_twoByTwoSym ha hdet⟩
  · simpa using h.diag_pos (i := 0)
  · simpa [twoByTwoSym_det] using h.det_pos

/-- Explicit closed-form inverse of a nonsingular `twoByTwoSym a b d`. -/
theorem inv_twoByTwoSym {a b d : ℝ} (hdet : a * d - b ^ 2 ≠ 0) :
    (twoByTwoSym a b d)⁻¹ = (1 / (a * d - b ^ 2)) • twoByTwoSym d (-b) a := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoSym_smul] <;>
    field_simp [hdet] <;> ring

/-- Explicit matrix-vector product `(twoByTwoSym a b d)⁻¹ *ᵥ v` for `a * d - b ^ 2 ≠ 0`. -/
theorem inv_twoByTwoSym_mulVec {a b d : ℝ} (hdet : a * d - b ^ 2 ≠ 0) (v : Fin 2 → ℝ) :
    (twoByTwoSym a b d)⁻¹.mulVec v =
      (1 / (a * d - b ^ 2)) • ![d * v 0 - b * v 1, a * v 1 - b * v 0] := by
  rw [inv_twoByTwoSym hdet, smul_mulVec]
  congr 1
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Negated explicit inverse matrix-vector product `-(twoByTwoSym a b d)⁻¹ *ᵥ ![c₀, c₁]`. -/
theorem neg_inv_twoByTwoSym_mulVec {a b d : ℝ} (hdet : a * d - b ^ 2 ≠ 0) (c₀ c₁ : ℝ) :
    -((twoByTwoSym a b d)⁻¹.mulVec ![c₀, c₁]) =
      (1 / (a * d - b ^ 2)) • ![b * c₁ - d * c₀, b * c₀ - a * c₁] := by
  rw [inv_twoByTwoSym_mulVec hdet, ← smul_neg]
  congr 1
  ext i
  fin_cases i <;> simp

end TwoByTwo

/-! ### Section 3: Two-Dimensional Subspace Formulation and Optimality -/

section Subspace2D

variable {n : ℕ}

/-- Matrix `[g | s] : Matrix (Fin n) (Fin 2) ℝ` whose columns span the two-dimensional
subspace generated by `g` and `s`. -/
def subspaceSpanMat (g s : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then g i else s i

lemma subspaceSpanMat_def (g s : Fin n → ℝ) :
    subspaceSpanMat g s = Matrix.of fun i j ↦ if j = 0 then g i else s i := rfl

@[simp, grind =]
lemma subspaceSpanMat_apply_zero (g s : Fin n → ℝ) (i : Fin n) :
    subspaceSpanMat g s i 0 = g i := rfl

@[simp, grind =]
lemma subspaceSpanMat_apply_one (g s : Fin n → ℝ) (i : Fin n) :
    subspaceSpanMat g s i 1 = s i := rfl

/-- Vector `u 0 • g + u 1 • s` in the two-dimensional subspace spanned by `g` and `s`. -/
def subspaceVec (g s : Fin n → ℝ) (u : Fin 2 → ℝ) : Fin n → ℝ :=
  u 0 • g + u 1 • s

lemma subspaceVec_def (g s : Fin n → ℝ) (u : Fin 2 → ℝ) :
    subspaceVec g s u = u 0 • g + u 1 • s := rfl

@[simp, grind =]
lemma subspaceSpanMat_mulVec (g s : Fin n → ℝ) (u : Fin 2 → ℝ) :
    (subspaceSpanMat g s).mulVec u = subspaceVec g s u := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, subspaceSpanMat_apply_zero,
    subspaceSpanMat_apply_one, subspaceVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linear independence of `![g, s]` implies injectivity of the subspace parametrization
`subspaceVec g s`. -/
theorem subspaceVec_injective {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) :
    Function.Injective (subspaceVec g s) := by
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hlin
  intro u v huv
  apply hinj
  simpa [Fintype.linearCombination_apply, Fin.sum_univ_two, subspaceVec_def] using huv

/-- Projected two-dimensional gradient `[g ⬝ᵥ c, s ⬝ᵥ c]`. -/
def subspaceGrad (g s c : Fin n → ℝ) : Fin 2 → ℝ :=
  ![dotProduct g c, dotProduct s c]

lemma subspaceGrad_def (g s c : Fin n → ℝ) :
    subspaceGrad g s c = ![dotProduct g c, dotProduct s c] := rfl

@[simp, grind =]
lemma subspaceGrad_zero (g s c : Fin n → ℝ) : subspaceGrad g s c 0 = dotProduct g c := rfl

@[simp, grind =]
lemma subspaceGrad_one (g s c : Fin n → ℝ) : subspaceGrad g s c 1 = dotProduct s c := rfl

@[simp, grind =]
lemma subspaceSpanMat_transpose_mulVec (g s c : Fin n → ℝ) :
    (subspaceSpanMat g s)ᵀ.mulVec c = subspaceGrad g s c := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct]

/-- Projected `2 × 2` curvature matrix
`B = [[g ⬝ᵥ H *ᵥ g, g ⬝ᵥ H *ᵥ s], [g ⬝ᵥ H *ᵥ s, s ⬝ᵥ H *ᵥ s]]`. -/
def subspaceCurvMat (H : Matrix (Fin n) (Fin n) ℝ) (g s : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwoSym (dotProduct g (H.mulVec g)) (dotProduct g (H.mulVec s))
    (dotProduct s (H.mulVec s))

lemma subspaceCurvMat_def (H : Matrix (Fin n) (Fin n) ℝ) (g s : Fin n → ℝ) :
    subspaceCurvMat H g s =
      twoByTwoSym (dotProduct g (H.mulVec g)) (dotProduct g (H.mulVec s))
        (dotProduct s (H.mulVec s)) := rfl

/-- For symmetric `H`, `subspaceCurvMat H g s` equals
`(subspaceSpanMat g s)ᵀ * H * subspaceSpanMat g s`. -/
theorem subspaceCurvMat_eq_conj {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g s : Fin n → ℝ) :
    (subspaceSpanMat g s)ᵀ * H * subspaceSpanMat g s = subspaceCurvMat H g s := by
  have hsym : dotProduct s (H.mulVec g) = dotProduct g (H.mulVec s) := by
    have hHt : Hᵀ = H := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    rw [dotProduct_comm s, ← vecMul_transpose, hHt, dotProduct_mulVec]
  have hentry : ∀ i j : Fin 2, ((subspaceSpanMat g s)ᵀ * H * subspaceSpanMat g s) i j =
      dotProduct (fun k ↦ subspaceSpanMat g s k i)
        (H.mulVec (fun k ↦ subspaceSpanMat g s k j)) := fun i j ↦ by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
  ext i j
  rw [hentry]
  fin_cases i <;> fin_cases j <;> simp [subspaceCurvMat_def, hsym]

/-- Secant identity for `subspaceCurvMat H g s` when `y = H *ᵥ s`. -/
lemma subspaceCurvMat_eq_secant (H : Matrix (Fin n) (Fin n) ℝ)
    (g s y : Fin n → ℝ) (hy : y = H.mulVec s) :
    subspaceCurvMat H g s =
      twoByTwoSym (dotProduct g (H.mulVec g)) (dotProduct g y) (dotProduct y s) := by
  subst hy
  rw [subspaceCurvMat_def, dotProduct_comm (H.mulVec s) s]

/-- Gram matrix `E = [[g ⬝ᵥ g, g ⬝ᵥ s], [g ⬝ᵥ s, s ⬝ᵥ s]]` of `(g, s)`. -/
def subspaceGramMat (g s : Fin n → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwoSym (dotProduct g g) (dotProduct g s) (dotProduct s s)

lemma subspaceGramMat_def (g s : Fin n → ℝ) :
    subspaceGramMat g s = twoByTwoSym (dotProduct g g) (dotProduct g s) (dotProduct s s) := rfl

lemma subspaceGramMat_eq_curv_one (g s : Fin n → ℝ) :
    subspaceGramMat g s = subspaceCurvMat 1 g s := by
  simp [subspaceGramMat_def, subspaceCurvMat_def, one_mulVec]

theorem subspaceGramMat_eq_conj (g s : Fin n → ℝ) :
    (subspaceSpanMat g s)ᵀ * subspaceSpanMat g s = subspaceGramMat g s := by
  simpa [Matrix.mul_one, subspaceGramMat_eq_curv_one] using
    subspaceCurvMat_eq_conj (isHermitian_one (n := Fin n) (α := ℝ)) g s

/-- When `H` is positive definite and `g, s` are linearly independent, `subspaceCurvMat H g s`
is positive definite. -/
theorem subspaceCurvMat_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) :
    (subspaceCurvMat H g s).PosDef := by
  rw [← subspaceCurvMat_eq_conj hH.isHermitian g s]
  have hinj : Function.Injective (subspaceSpanMat g s).mulVec := by
    intro u v huv
    rw [subspaceSpanMat_mulVec, subspaceSpanMat_mulVec] at huv
    exact subspaceVec_injective hlin huv
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.conjTranspose_mul_mul_same (B := subspaceSpanMat g s) hinj

/-- When `g, s` are linearly independent, the Gram matrix `subspaceGramMat g s` is positive
definite. -/
theorem subspaceGramMat_posDef {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) :
    (subspaceGramMat g s).PosDef := by
  rw [subspaceGramMat_eq_curv_one]
  exact subspaceCurvMat_posDef Matrix.PosDef.one hlin

/-- General objective transfer from `Fin n` to `Fin 2` along `subspaceVec g s`. -/
theorem scaledPRegObj_subspaceVec {H A : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hA : A.IsHermitian) (g s c : Fin n → ℝ) (σ p : ℝ) (u : Fin 2 → ℝ) :
    Optimization.scaledPRegObj H A c σ p (subspaceVec g s u) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceCurvMat A g s)
        (subspaceGrad g s c) σ p u := by
  let P : Matrix (Fin n) (Fin 2) ℝ := subspaceSpanMat g s
  have hlin : dotProduct c (subspaceVec g s u) = dotProduct (subspaceGrad g s c) u := by
    rw [← subspaceSpanMat_mulVec, dotProduct_mulVec,
      ← Matrix.transpose_transpose (subspaceSpanMat g s), vecMul_transpose,
      subspaceSpanMat_transpose_mulVec]
  have hquad : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsHermitian →
      dotProduct (subspaceVec g s u) (M.mulVec (subspaceVec g s u)) =
        dotProduct u ((subspaceCurvMat M g s).mulVec u) := fun M hM ↦ by
    calc
      dotProduct (subspaceVec g s u) (M.mulVec (subspaceVec g s u))
          = dotProduct (P.mulVec u) (M.mulVec (P.mulVec u)) := by rw [← subspaceSpanMat_mulVec]
      _ = dotProduct (P.mulVec u) ((M * P).mulVec u) := by rw [mulVec_mulVec]
      _ = dotProduct (u ᵥ* Pᵀ) ((M * P).mulVec u) := by rw [← vecMul_transpose]
      _ = dotProduct u (Pᵀ.mulVec ((M * P).mulVec u)) := by rw [← dotProduct_mulVec]
      _ = dotProduct u ((Pᵀ * M * P).mulVec u) := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u ((subspaceCurvMat M g s).mulVec u) := by
            rw [subspaceCurvMat_eq_conj hM g s]
  rw [Optimization.scaledPRegObj_def, Optimization.scaledPRegObj_def,
    Optimization.scaledNorm_def, Optimization.scaledNorm_def,
    hlin, hquad H hH, hquad A hA]

/-- Exact objective transfer on the two-dimensional subspace for the self-scaled norm (`A = H`). -/
theorem scaledPRegObj_self_subspaceVec {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g s c : Fin n → ℝ) (σ p : ℝ) (u : Fin 2 → ℝ) :
    Optimization.scaledPRegObj H H c σ p (subspaceVec g s u) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceCurvMat H g s)
        (subspaceGrad g s c) σ p u :=
  scaledPRegObj_subspaceVec hH hH g s c σ p u

/-- Exact objective transfer on the two-dimensional subspace for the Euclidean norm (`A = 1`). -/
theorem scaledPRegObj_one_subspaceVec {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g s c : Fin n → ℝ) (σ p : ℝ) (u : Fin 2 → ℝ) :
    Optimization.scaledPRegObj H 1 c σ p (subspaceVec g s u) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceGramMat g s)
        (subspaceGrad g s c) σ p u := by
  rw [subspaceGramMat_eq_curv_one]
  exact scaledPRegObj_subspaceVec hH isHermitian_one g s c σ p u

/-- Equivalence between minimizing `f` over `Set.range (subspaceVec g s)` and minimizing
`f ∘ subspaceVec g s` over `Set.univ`. -/
lemma isMinOn_range_subspaceVec_iff (f : (Fin n → ℝ) → ℝ) (g s : Fin n → ℝ) (u : Fin 2 → ℝ) :
    IsMinOn f (Set.range (subspaceVec g s)) (subspaceVec g s u) ↔
      IsMinOn (fun v ↦ f (subspaceVec g s v)) Set.univ u := by
  refine ⟨fun h v _ ↦ h ⟨v, rfl⟩, fun h d hd ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hd
  exact h (Set.mem_univ v)

/-- Closed-form optimality characterization for the self-scaled $p$-regularized problem over the
two-dimensional subspace `span {g, s}` (`A = H`, `H.PosDef`). -/
theorem isMinOn_subspace_self_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) (c : Fin n → ℝ)
    {σ p z : ℝ} (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : Optimization.pRegRadialFun σ p
      (Real.sqrt (dotProduct (subspaceGrad g s c)
        ((subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c)))) z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H H c σ p) (Set.range (subspaceVec g s))
        (subspaceVec g s u) ↔
      u = -(1 / (1 + σ * z ^ (p - 2))) •
        (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) := by
  rw [isMinOn_range_subspaceVec_iff]
  have hfun : (fun v ↦ Optimization.scaledPRegObj H H c σ p (subspaceVec g s v)) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceCurvMat H g s)
        (subspaceGrad g s c) σ p :=
    funext fun v ↦ scaledPRegObj_self_subspaceVec hH.isHermitian g s c σ p v
  rw [hfun]
  exact Optimization.isMinOn_scaledPRegObj_self_iff
    (subspaceCurvMat_posDef hH hlin) (subspaceGrad g s c) hσ hp hz hrad u

/-- Existence and uniqueness of the minimizer of the self-scaled $p$-regularized problem over
the two-dimensional subspace `span {g, s}`. -/
theorem existsUnique_isMinOn_subspace_self {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) (c : Fin n → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃! d : Fin n → ℝ, d ∈ Set.range (subspaceVec g s) ∧
      IsMinOn (Optimization.scaledPRegObj H H c σ p) (Set.range (subspaceVec g s)) d := by
  obtain ⟨u, hu_min, hu_uniq⟩ := Optimization.existsUnique_isMinOn_scaledPRegObj_self
    (subspaceCurvMat_posDef hH hlin) (subspaceGrad g s c) hσ hp
  have hfun : (fun v ↦ Optimization.scaledPRegObj H H c σ p (subspaceVec g s v)) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceCurvMat H g s)
        (subspaceGrad g s c) σ p :=
    funext fun v ↦ scaledPRegObj_self_subspaceVec hH.isHermitian g s c σ p v
  refine ⟨subspaceVec g s u, ⟨⟨u, rfl⟩, (isMinOn_range_subspaceVec_iff _ g s u).mpr
    (by simpa [hfun] using hu_min)⟩, ?_⟩
  rintro d ⟨⟨v, rfl⟩, hv_min⟩
  rw [isMinOn_range_subspaceVec_iff, hfun] at hv_min
  rw [hu_uniq v hv_min]

/-- Spectral secular optimality characterization for the Euclidean-norm $p$-regularized problem
over the two-dimensional subspace `span {g, s}` (`A = 1`, `H.PosDef`). -/
theorem isMinOn_subspace_one_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) (c : Fin n → ℝ)
    {σ p z : ℝ} (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : ∀ hM : ((CFC.sqrt (subspaceGramMat g s))⁻¹ * subspaceCurvMat H g s *
        (CFC.sqrt (subspaceGramMat g s))⁻¹).IsHermitian,
      Optimization.pRegSecularFun hM.eigenvalues
        ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
          ((CFC.sqrt (subspaceGramMat g s))⁻¹.mulVec (subspaceGrad g s c)))
        σ p z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H 1 c σ p) (Set.range (subspaceVec g s))
        (subspaceVec g s u) ↔
      (subspaceCurvMat H g s + (σ * z ^ (p - 2)) • subspaceGramMat g s).mulVec u =
        -subspaceGrad g s c := by
  rw [isMinOn_range_subspaceVec_iff]
  have hfun : (fun v ↦ Optimization.scaledPRegObj H 1 c σ p (subspaceVec g s v)) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceGramMat g s)
        (subspaceGrad g s c) σ p :=
    funext fun v ↦ scaledPRegObj_one_subspaceVec hH.isHermitian g s c σ p v
  rw [hfun]
  exact Optimization.isMinOn_scaledPRegObj_iff_secular
    (subspaceCurvMat_posDef hH hlin) (subspaceGramMat_posDef hlin)
    (subspaceGrad g s c) hσ hp hz hsec u

/-- Inverted-matrix form of optimality for the Euclidean-norm $p$-regularized problem over the
two-dimensional subspace `span {g, s}`. -/
theorem isMinOn_subspace_one_eq_neg_inv_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) (c : Fin n → ℝ)
    {σ p z : ℝ} (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : ∀ hM : ((CFC.sqrt (subspaceGramMat g s))⁻¹ * subspaceCurvMat H g s *
        (CFC.sqrt (subspaceGramMat g s))⁻¹).IsHermitian,
      Optimization.pRegSecularFun hM.eigenvalues
        ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
          ((CFC.sqrt (subspaceGramMat g s))⁻¹.mulVec (subspaceGrad g s c)))
        σ p z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj H 1 c σ p) (Set.range (subspaceVec g s))
        (subspaceVec g s u) ↔
      u = -(subspaceCurvMat H g s + (σ * z ^ (p - 2)) • subspaceGramMat g s)⁻¹.mulVec
        (subspaceGrad g s c) := by
  rw [isMinOn_subspace_one_iff hH hlin c hσ hp hz hsec u]
  have hpd : (subspaceCurvMat H g s + (σ * z ^ (p - 2)) • subspaceGramMat g s).PosDef :=
    (subspaceCurvMat_posDef hH hlin).add_posSemidef
      ((subspaceGramMat_posDef hlin).posSemidef.smul
        (mul_nonneg hσ.le (Real.rpow_nonneg hz _)))
  have hmul : (subspaceCurvMat H g s + (σ * z ^ (p - 2)) • subspaceGramMat g s) *
      (subspaceCurvMat H g s + (σ * z ^ (p - 2)) • subspaceGramMat g s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  refine ⟨fun h ↦ hpd.mulVec_injective ?_, fun h ↦ ?_⟩
  · rw [h, mulVec_neg, mulVec_mulVec, hmul, one_mulVec]
  · rw [h, mulVec_neg, mulVec_mulVec, hmul, one_mulVec]

/-- Existence and uniqueness of the minimizer of the Euclidean-norm $p$-regularized problem over
the two-dimensional subspace `span {g, s}`. -/
theorem existsUnique_isMinOn_subspace_one {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g s : Fin n → ℝ} (hlin : LinearIndependent ℝ ![g, s]) (c : Fin n → ℝ)
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 < p) :
    ∃! d : Fin n → ℝ, d ∈ Set.range (subspaceVec g s) ∧
      IsMinOn (Optimization.scaledPRegObj H 1 c σ p) (Set.range (subspaceVec g s)) d := by
  obtain ⟨u, hu_min, hu_uniq⟩ := Optimization.existsUnique_isMinOn_scaledPRegObj
    (subspaceCurvMat_posDef hH hlin) (subspaceGramMat_posDef hlin)
    (subspaceGrad g s c) hσ hp
  have hfun : (fun v ↦ Optimization.scaledPRegObj H 1 c σ p (subspaceVec g s v)) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceGramMat g s)
        (subspaceGrad g s c) σ p :=
    funext fun v ↦ scaledPRegObj_one_subspaceVec hH.isHermitian g s c σ p v
  refine ⟨subspaceVec g s u, ⟨⟨u, rfl⟩, (isMinOn_range_subspaceVec_iff _ g s u).mpr
    (hfun.symm ▸ hu_min)⟩, ?_⟩
  rintro d ⟨⟨v, rfl⟩, hv_min⟩
  rw [isMinOn_range_subspaceVec_iff, hfun] at hv_min
  rw [hu_uniq v hv_min]

/-- Explicit closed-form `2 × 2` coordinate formula for the self-scaled subproblem minimizer
with `B = twoByTwoSym a b d` positive definite and `c₂ = ![c₀, c₁]`. -/
theorem subspace_self_minimizer_coords {a b d c₀ c₁ σ p z : ℝ}
    (hB : (twoByTwoSym a b d).PosDef) (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hrad : Optimization.pRegRadialFun σ p
      (Real.sqrt (dotProduct ![c₀, c₁] ((twoByTwoSym a b d)⁻¹.mulVec ![c₀, c₁]))) z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj (twoByTwoSym a b d) (twoByTwoSym a b d)
        ![c₀, c₁] σ p) Set.univ u ↔
      u = (1 / ((1 + σ * z ^ (p - 2)) * (a * d - b ^ 2))) •
        ![b * c₁ - d * c₀, b * c₀ - a * c₁] := by
  rw [Optimization.isMinOn_scaledPRegObj_self_iff hB ![c₀, c₁] hσ hp hz hrad u]
  have hdet : a * d - b ^ 2 ≠ 0 := by
    rw [← twoByTwoSym_det]; exact hB.det_pos.ne'
  rw [neg_smul, ← smul_neg, neg_inv_twoByTwoSym_mulVec hdet c₀ c₁, smul_smul,
    one_div_mul_one_div]

/-- Explicit closed-form `2 × 2` coordinate formula for the general two-matrix subproblem
minimizer with positive definite `B = twoByTwoSym a b d` and `E = twoByTwoSym e₀ e₁ e₂`. -/
theorem subspace_one_minimizer_coords {a b d e₀ e₁ e₂ c₀ c₁ σ p z : ℝ}
    (hB : (twoByTwoSym a b d).PosDef) (hE : (twoByTwoSym e₀ e₁ e₂).PosDef)
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : ∀ hM : ((CFC.sqrt (twoByTwoSym e₀ e₁ e₂))⁻¹ * twoByTwoSym a b d *
        (CFC.sqrt (twoByTwoSym e₀ e₁ e₂))⁻¹).IsHermitian,
      Optimization.pRegSecularFun hM.eigenvalues
        ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
          ((CFC.sqrt (twoByTwoSym e₀ e₁ e₂))⁻¹.mulVec ![c₀, c₁]))
        σ p z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj (twoByTwoSym a b d) (twoByTwoSym e₀ e₁ e₂)
        ![c₀, c₁] σ p) Set.univ u ↔
      let lam : ℝ := σ * z ^ (p - 2)
      let Δbar : ℝ := (a + lam * e₀) * (d + lam * e₂) - (b + lam * e₁) ^ 2
      u = (1 / Δbar) • ![(b + lam * e₁) * c₁ - (d + lam * e₂) * c₀,
        (b + lam * e₁) * c₀ - (a + lam * e₀) * c₁] := by
  dsimp only
  set lam : ℝ := σ * z ^ (p - 2)
  set Δbar : ℝ := (a + lam * e₀) * (d + lam * e₂) - (b + lam * e₁) ^ 2
  rw [Optimization.isMinOn_scaledPRegObj_iff_secular hB hE ![c₀, c₁] hσ hp hz hsec u]
  have hpd : (twoByTwoSym a b d + lam • twoByTwoSym e₀ e₁ e₂).PosDef :=
    hB.add_posSemidef (hE.posSemidef.smul (mul_nonneg hσ.le (Real.rpow_nonneg hz _)))
  have hsum : twoByTwoSym a b d + lam • twoByTwoSym e₀ e₁ e₂ =
      twoByTwoSym (a + lam * e₀) (b + lam * e₁) (d + lam * e₂) := by
    rw [twoByTwoSym_smul, twoByTwoSym_add]
  have hdet : Δbar ≠ 0 := by
    have hdet_pos := hpd.det_pos
    rw [hsum, twoByTwoSym_det] at hdet_pos
    exact hdet_pos.ne'
  rw [hsum] at hpd ⊢
  have hmul : twoByTwoSym (a + lam * e₀) (b + lam * e₁) (d + lam * e₂) *
      (twoByTwoSym (a + lam * e₀) (b + lam * e₁) (d + lam * e₂))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  have hinv_iff :
      (twoByTwoSym (a + lam * e₀) (b + lam * e₁) (d + lam * e₂)).mulVec u = -![c₀, c₁] ↔
        u = -((twoByTwoSym (a + lam * e₀) (b + lam * e₁) (d + lam * e₂))⁻¹.mulVec ![c₀, c₁]) :=
    ⟨fun h ↦ hpd.mulVec_injective (by rw [h, mulVec_neg, mulVec_mulVec, hmul, one_mulVec]),
      fun h ↦ by rw [h, mulVec_neg, mulVec_mulVec, hmul, one_mulVec]⟩
  rw [hinv_iff, neg_inv_twoByTwoSym_mulVec hdet c₀ c₁]

/-- Specialized `2 × 2` coordinate formula for the Euclidean-scaled subspace subproblem when the
linear term is `[g ⬝ᵥ g, s ⬝ᵥ g]` and `E = subspaceGramMat g s`, where the `λ` terms cancel in
the second coordinate. -/
theorem subspace_one_smcg_coords {a b d e₂ c₀ c₁ σ p z : ℝ}
    (hB : (twoByTwoSym a b d).PosDef) (hE : (twoByTwoSym c₀ c₁ e₂).PosDef)
    (hσ : 0 < σ) (hp : 2 < p) (hz : 0 ≤ z)
    (hsec : ∀ hM : ((CFC.sqrt (twoByTwoSym c₀ c₁ e₂))⁻¹ * twoByTwoSym a b d *
        (CFC.sqrt (twoByTwoSym c₀ c₁ e₂))⁻¹).IsHermitian,
      Optimization.pRegSecularFun hM.eigenvalues
        ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
          ((CFC.sqrt (twoByTwoSym c₀ c₁ e₂))⁻¹.mulVec ![c₀, c₁]))
        σ p z = 0)
    (u : Fin 2 → ℝ) :
    IsMinOn (Optimization.scaledPRegObj (twoByTwoSym a b d) (twoByTwoSym c₀ c₁ e₂)
        ![c₀, c₁] σ p) Set.univ u ↔
      let lam : ℝ := σ * z ^ (p - 2)
      let Δbar : ℝ := (a + lam * c₀) * (d + lam * e₂) - (b + lam * c₁) ^ 2
      u = (1 / Δbar) • ![b * c₁ - d * c₀ + lam * c₁ ^ 2 - lam * e₂ * c₀,
        b * c₀ - a * c₁] := by
  dsimp only
  rw [subspace_one_minimizer_coords hB hE hσ hp hz hsec u]
  dsimp only
  have hvec : ![(b + σ * z ^ (p - 2) * c₁) * c₁ - (d + σ * z ^ (p - 2) * e₂) * c₀,
      (b + σ * z ^ (p - 2) * c₁) * c₀ - (a + σ * z ^ (p - 2) * c₀) * c₁] =
      ![b * c₁ - d * c₀ + σ * z ^ (p - 2) * c₁ ^ 2 - σ * z ^ (p - 2) * e₂ * c₀,
        b * c₀ - a * c₁] := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hvec]

end Subspace2D

/-! ### Section 4: Closed-Form Radial Roots (`p = 3` and `p = 4`) -/

section RadialRoots

/-- Canonical unique nonnegative root of `Optimization.pRegRadialFun σ p q z = 0` when
`0 ≤ σ`, `2 < p`, and `0 ≤ q` (defaulting to `0` outside that domain). -/
noncomputable def radialRoot (σ p q : ℝ) : ℝ :=
  if h : 0 ≤ σ ∧ 2 < p ∧ 0 ≤ q then
    Classical.choose
      (Optimization.existsUnique_nonneg_pRegRadialFun_eq_zero h.1 h.2.1 h.2.2).exists
  else 0

theorem radialRoot_nonneg {σ p q : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hq : 0 ≤ q) :
    0 ≤ radialRoot σ p q := by
  rw [radialRoot]
  split_ifs with h
  · exact (Classical.choose_spec
      (Optimization.existsUnique_nonneg_pRegRadialFun_eq_zero h.1 h.2.1 h.2.2).exists).1
  · exact absurd ⟨hσ, hp, hq⟩ h

theorem radialRoot_spec {σ p q : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hq : 0 ≤ q) :
    Optimization.pRegRadialFun σ p q (radialRoot σ p q) = 0 := by
  rw [radialRoot]
  split_ifs with h
  · exact (Classical.choose_spec
      (Optimization.existsUnique_nonneg_pRegRadialFun_eq_zero h.1 h.2.1 h.2.2).exists).2
  · exact absurd ⟨hσ, hp, hq⟩ h

theorem radialRoot_eq_of_eq {σ p q z : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hroot : Optimization.pRegRadialFun σ p q z = 0) :
    radialRoot σ p q = z :=
  (Optimization.existsUnique_nonneg_pRegRadialFun_eq_zero hσ hp hq).unique
    ⟨radialRoot_nonneg hσ hp hq, radialRoot_spec hσ hp hq⟩ ⟨hz, hroot⟩

theorem radialRoot_pos {σ p q : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) (hq : 0 < q) :
    0 < radialRoot σ p q :=
  Optimization.pos_of_pRegRadialFun_eq_zero hp hq
    (radialRoot_nonneg hσ hp hq.le) (radialRoot_spec hσ hp hq.le)

theorem radialRoot_zero_rhs {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 2 < p) :
    radialRoot σ p 0 = 0 :=
  radialRoot_eq_of_eq hσ hp le_rfl le_rfl
    ((Optimization.pRegRadialFun_eq_zero_iff_zero hσ hp le_rfl).mpr rfl)

/-- Closed-form radial root formula `2 * q / (1 + √(1 + 4 * σ * q))` for `p = 3`. -/
noncomputable def radialRootP3 (σ q : ℝ) : ℝ :=
  2 * q / (1 + Real.sqrt (1 + 4 * σ * q))

lemma radialRootP3_def (σ q : ℝ) :
    radialRootP3 σ q = 2 * q / (1 + Real.sqrt (1 + 4 * σ * q)) := rfl

theorem radialRootP3_nonneg (σ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ radialRootP3 σ q := by
  have hden : 0 < 1 + Real.sqrt (1 + 4 * σ * q) := by linarith [Real.sqrt_nonneg (1 + 4 * σ * q)]
  exact div_nonneg (by linarith) hden.le

theorem radialRootP3_pos (σ : ℝ) {q : ℝ} (hq : 0 < q) :
    0 < radialRootP3 σ q := by
  have hden : 0 < 1 + Real.sqrt (1 + 4 * σ * q) := by linarith [Real.sqrt_nonneg (1 + 4 * σ * q)]
  exact div_pos (by linarith) hden

/-- `radialRootP3 σ q` solves `Optimization.pRegRadialFun σ 3 q z = 0` for `0 ≤ σ` and `0 ≤ q`. -/
theorem pRegRadialFun_three_radialRootP3 {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 ≤ q) :
    Optimization.pRegRadialFun σ 3 q (radialRootP3 σ q) = 0 := by
  set s : ℝ := Real.sqrt (1 + 4 * σ * q)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hden : 1 + s ≠ 0 := by linarith
  have hs_sq : s ^ 2 = 1 + 4 * σ * q := Real.sq_sqrt (by nlinarith)
  have hz_pow : radialRootP3 σ q ^ ((3 : ℝ) - 1) = radialRootP3 σ q ^ 2 := by
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Optimization.pRegRadialFun_def, hz_pow, radialRootP3_def]
  change σ * (2 * q / (1 + s)) ^ 2 + 2 * q / (1 + s) - q = 0
  have hnum : σ * (2 * q) ^ 2 + 2 * q * (1 + s) - q * (1 + s) ^ 2 = 0 := by
    calc
      σ * (2 * q) ^ 2 + 2 * q * (1 + s) - q * (1 + s) ^ 2
          = q * (4 * σ * q + 1 - s ^ 2) := by ring
      _ = q * (4 * σ * q + 1 - (1 + 4 * σ * q)) := by rw [hs_sq]
      _ = 0 := by ring
  field_simp [hden]
  rw [mul_zero]
  calc
    q * (2 * (σ * 2 * q + (1 + s)) - (1 + s) ^ 2)
        = σ * (2 * q) ^ 2 + 2 * q * (1 + s) - q * (1 + s) ^ 2 := by ring
    _ = 0 := hnum

/-- Agreement of the canonical radial root `radialRoot σ 3 q` with `radialRootP3 σ q`. -/
theorem radialRoot_three_eq {σ q : ℝ} (hσ : 0 ≤ σ) (hq : 0 ≤ q) :
    radialRoot σ 3 q = radialRootP3 σ q :=
  radialRoot_eq_of_eq hσ (by norm_num) hq (radialRootP3_nonneg σ hq)
    (pRegRadialFun_three_radialRootP3 hσ hq)

/-- Cardano closed-form radial root formula for `p = 4`, expressed via `Real.signedCbrt`. -/
noncomputable def radialRootP4 (σ q : ℝ) : ℝ :=
  Real.signedCbrt (q / (2 * σ) + Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)) +
    Real.signedCbrt (q / (2 * σ) - Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3))

lemma radialRootP4_def (σ q : ℝ) :
    radialRootP4 σ q =
      Real.signedCbrt (q / (2 * σ) + Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)) +
        Real.signedCbrt (q / (2 * σ) - Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)) := rfl

theorem radialRootP4_nonneg {σ q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) :
    0 ≤ radialRootP4 σ q := by
  set A : ℝ := q / (2 * σ)
  set B : ℝ := Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)
  have hA : 0 ≤ A := div_nonneg hq (by linarith)
  have hle : B - A ≤ A + B := by linarith
  have hmono := Real.strictMono_signedCbrt.monotone hle
  rw [show B - A = -(A - B) by ring, Real.signedCbrt_neg] at hmono
  rw [radialRootP4_def]
  change 0 ≤ Real.signedCbrt (A + B) + Real.signedCbrt (A - B)
  linarith

theorem radialRootP4_pos {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    0 < radialRootP4 σ q := by
  set A : ℝ := q / (2 * σ)
  set B : ℝ := Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)
  have hA : 0 < A := div_pos hq (by linarith)
  have hlt : B - A < A + B := by linarith
  have hmono := Real.strictMono_signedCbrt hlt
  rw [show B - A = -(A - B) by ring, Real.signedCbrt_neg] at hmono
  rw [radialRootP4_def]
  change 0 < Real.signedCbrt (A + B) + Real.signedCbrt (A - B)
  linarith

/-- `radialRootP4 σ q` solves `Optimization.pRegRadialFun σ 4 q z = 0` for `0 < σ`. -/
theorem pRegRadialFun_four_radialRootP4 {σ : ℝ} (q : ℝ) (hσ : 0 < σ) :
    Optimization.pRegRadialFun σ 4 q (radialRootP4 σ q) = 0 := by
  set A : ℝ := q / (2 * σ)
  set B : ℝ := Real.sqrt (q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3)
  set u : ℝ := Real.signedCbrt (A + B)
  set v : ℝ := Real.signedCbrt (A - B)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hrad_nonneg : 0 ≤ q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3 :=
    add_nonneg (div_nonneg (sq_nonneg q) (by positivity)) (pow_nonneg (by positivity) 3)
  have hB_sq : B ^ 2 = A ^ 2 + (1 / (3 * σ)) ^ 3 := by
    rw [show B ^ 2 = q ^ 2 / (4 * σ ^ 2) + (1 / (3 * σ)) ^ 3 from Real.sq_sqrt hrad_nonneg]
    dsimp [A]; ring
  have huv_prod : u * v = -1 / (3 * σ) := by
    calc
      u * v = Real.signedCbrt ((A + B) * (A - B)) := (Real.signedCbrt_mul (A + B) (A - B)).symm
      _ = Real.signedCbrt (A ^ 2 - B ^ 2) := by ring_nf
      _ = Real.signedCbrt ((-1 / (3 * σ)) ^ 3) := by
            rw [hB_sq]; congr 1; ring
      _ = -1 / (3 * σ) := Real.signedCbrt_cube _
  have hu3 : u ^ 3 = A + B := Real.signedCbrt_pow_three (A + B)
  have hv3 : v ^ 3 = A - B := Real.signedCbrt_pow_three (A - B)
  have hz_pow : radialRootP4 σ q ^ ((4 : ℝ) - 1) = (u + v) ^ 3 := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, radialRootP4_def]
  rw [Optimization.pRegRadialFun_def, hz_pow]
  change σ * (u + v) ^ 3 + (u + v) - q = 0
  have hcube : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v) := by ring
  rw [hcube, hu3, hv3, huv_prod]
  dsimp [A]
  field_simp [hσ_ne]
  ring

/-- Agreement of the canonical radial root `radialRoot σ 4 q` with `radialRootP4 σ q`. -/
theorem radialRoot_four_eq {σ q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) :
    radialRoot σ 4 q = radialRootP4 σ q :=
  radialRoot_eq_of_eq hσ.le (by norm_num) hq (radialRootP4_nonneg hσ hq)
    (pRegRadialFun_four_radialRootP4 q hσ)

end RadialRoots

/-! ### Section 5: Concrete `Fin 3 → Fin 2` Subspace Witnesses -/

section ConcreteWitnesses

private lemma posDef_diag_2_4_6 :
    (Matrix.diagonal (![(2 : ℝ), 4, 6])).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

private lemma linearIndependent_e1_e2_fin3 :
    LinearIndependent ℝ ![![(1 : ℝ), 0, 0], ![(0 : ℝ), 1, 0]] := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- Concrete `Fin 3 → Fin 2` self-scaled subspace witness for `p = 3`, `σ = 1`:
`H = diag(2, 4, 6)`, `g = e₁`, `s = e₂`, `c = (-8, -4, 5)` yields `B = diag(2, 4)`,
`radialRoot 1 3 6 = radialRootP3 1 6 = 2`, and unique subspace minimizer `d* = (4/3, 1/3, 0)`. -/
theorem subspace2D_self_scaled_witness_p3 :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 6]
    let g : Fin 3 → ℝ := ![1, 0, 0]
    let s : Fin 3 → ℝ := ![0, 1, 0]
    let c : Fin 3 → ℝ := ![-8, -4, 5]
    let d : Fin 3 → ℝ := ![4 / 3, 1 / 3, 0]
    LinearIndependent ℝ ![g, s] ∧
      (subspaceCurvMat H g s).PosDef ∧
      (subspaceGramMat g s).PosDef ∧
      radialRoot 1 3 6 = 2 ∧
      radialRootP3 1 6 = 2 ∧
      IsMinOn (Optimization.scaledPRegObj H H c 1 3) (Set.range (subspaceVec g s)) d ∧
      ∀ d' ∈ Set.range (subspaceVec g s),
        IsMinOn (Optimization.scaledPRegObj H H c 1 3) (Set.range (subspaceVec g s)) d' →
          d' = d := by
  intro H g s c d
  have hlin : LinearIndependent ℝ ![g, s] := linearIndependent_e1_e2_fin3
  have hB : (subspaceCurvMat H g s).PosDef := subspaceCurvMat_posDef posDef_diag_2_4_6 hlin
  have hE : (subspaceGramMat g s).PosDef := subspaceGramMat_posDef hlin
  have hB_eq : subspaceCurvMat H g s = twoByTwoSym 2 0 4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [subspaceCurvMat_def, H, g, s, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  have hc_eq : subspaceGrad g s c = ![-8, -4] := by
    ext i; fin_cases i <;> simp [g, s, c, dotProduct, Fin.sum_univ_three]
  have hBinv : (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) = ![-4, -1] := by
    rw [hB_eq, hc_eq, inv_twoByTwoSym_mulVec (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hq : Real.sqrt (dotProduct (subspaceGrad g s c)
      ((subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c))) = 6 := by
    rw [hBinv, hc_eq]
    have hdot : dotProduct ![-8, -4] ![-4, -1] = (6 : ℝ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
  have hP3 : radialRootP3 1 6 = 2 := by
    rw [radialRootP3_def, show (1 : ℝ) + 4 * 1 * 6 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrad_eq : radialRoot 1 3 6 = 2 := by
    rw [radialRoot_three_eq (by norm_num) (by norm_num), hP3]
  have hrad_2 : Optimization.pRegRadialFun 1 3
      (Real.sqrt (dotProduct (subspaceGrad g s c)
        ((subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c)))) 2 = 0 := by
    rw [hq, Optimization.pRegRadialFun_def]; norm_num
  have hd_vec : d = subspaceVec g s ![4 / 3, 1 / 3] := by
    ext i; fin_cases i <;> simp [d, g, s, subspaceVec_def]
  have hu_eq : ![(4 / 3 : ℝ), 1 / 3] =
      -(1 / (1 + 1 * (2 : ℝ) ^ (3 - 2 : ℝ))) •
        (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) := by
    rw [hBinv]
    ext i; fin_cases i <;> simp <;> norm_num
  have hmin : IsMinOn (Optimization.scaledPRegObj H H c 1 3)
      (Set.range (subspaceVec g s)) d := by
    rw [hd_vec]
    exact (isMinOn_subspace_self_iff posDef_diag_2_4_6 hlin c (by norm_num) (by norm_num)
      (by norm_num) hrad_2 _).mpr hu_eq
  have huniq := existsUnique_isMinOn_subspace_self posDef_diag_2_4_6 hlin c
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 3)
  refine ⟨hlin, hB, hE, hrad_eq, hP3, hmin, fun d' hd'_mem hd'_min ↦ ?_⟩
  exact huniq.unique ⟨hd'_mem, hd'_min⟩ ⟨hd_vec ▸ ⟨_, rfl⟩, hmin⟩

/-- Concrete `Fin 3 → Fin 2` self-scaled subspace witness for `p = 4`:
for `H = diag(2, 4, 6)`, `g = e₁`, `s = e₂`, `c = (-8, -4, 5)` (`q = 6`), both the exact-integer
case `σ = 1/2` (`radialRoot (1/2) 4 6 = radialRootP4 (1/2) 6 = 2`, minimizer `(4/3, 1/3, 0)`)
and the general Cardano case `σ = 1` (`radialRoot 1 4 6 = radialRootP4 1 6 > 0`) hold. -/
theorem subspace2D_self_scaled_witness_p4 :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 6]
    let g : Fin 3 → ℝ := ![1, 0, 0]
    let s : Fin 3 → ℝ := ![0, 1, 0]
    let c : Fin 3 → ℝ := ![-8, -4, 5]
    let d_half : Fin 3 → ℝ := ![4 / 3, 1 / 3, 0]
    let z₁ : ℝ := radialRootP4 1 6
    let d₁ : Fin 3 → ℝ := subspaceVec g s (-(1 / (1 + z₁ ^ 2)) • ![-4, -1])
    LinearIndependent ℝ ![g, s] ∧
      (subspaceCurvMat H g s).PosDef ∧
      (subspaceGramMat g s).PosDef ∧
      radialRoot (1 / 2) 4 6 = 2 ∧
      radialRootP4 (1 / 2) 6 = 2 ∧
      IsMinOn (Optimization.scaledPRegObj H H c (1 / 2) 4) (Set.range (subspaceVec g s)) d_half ∧
      0 < z₁ ∧
      radialRoot 1 4 6 = z₁ ∧
      IsMinOn (Optimization.scaledPRegObj H H c 1 4) (Set.range (subspaceVec g s)) d₁ := by
  intro H g s c d_half z₁ d₁
  have hlin : LinearIndependent ℝ ![g, s] := linearIndependent_e1_e2_fin3
  have hB : (subspaceCurvMat H g s).PosDef := subspaceCurvMat_posDef posDef_diag_2_4_6 hlin
  have hE : (subspaceGramMat g s).PosDef := subspaceGramMat_posDef hlin
  have hB_eq : subspaceCurvMat H g s = twoByTwoSym 2 0 4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [subspaceCurvMat_def, H, g, s, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  have hc_eq : subspaceGrad g s c = ![-8, -4] := by
    ext i; fin_cases i <;> simp [g, s, c, dotProduct, Fin.sum_univ_three]
  have hBinv : (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) = ![-4, -1] := by
    rw [hB_eq, hc_eq, inv_twoByTwoSym_mulVec (by norm_num)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hq : Real.sqrt (dotProduct (subspaceGrad g s c)
      ((subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c))) = 6 := by
    rw [hBinv, hc_eq]
    have hdot : dotProduct ![-8, -4] ![-4, -1] = (6 : ℝ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
  have hrad_half_2 : Optimization.pRegRadialFun (1 / 2) 4 6 2 = 0 := by
    rw [Optimization.pRegRadialFun_def]; norm_num
  have hroot_half : radialRoot (1 / 2) 4 6 = 2 :=
    radialRoot_eq_of_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrad_half_2
  have hP4_half : radialRootP4 (1 / 2) 6 = 2 := by
    rw [← radialRoot_four_eq (by norm_num) (by norm_num), hroot_half]
  have hd_half_vec : d_half = subspaceVec g s ![4 / 3, 1 / 3] := by
    ext i; fin_cases i <;> simp [d_half, g, s, subspaceVec_def]
  have hu_half : ![(4 / 3 : ℝ), 1 / 3] =
      -(1 / (1 + (1 / 2 : ℝ) * (2 : ℝ) ^ (4 - 2 : ℝ))) •
        (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) := by
    rw [hBinv]
    ext i; fin_cases i <;> simp <;> norm_num
  have hmin_half : IsMinOn (Optimization.scaledPRegObj H H c (1 / 2) 4)
      (Set.range (subspaceVec g s)) d_half := by
    rw [hd_half_vec]
    exact (isMinOn_subspace_self_iff posDef_diag_2_4_6 hlin c (by norm_num) (by norm_num)
      (by norm_num) (by rw [hq]; exact hrad_half_2) _).mpr hu_half
  have hz1_pos : 0 < z₁ := radialRootP4_pos (by norm_num) (by norm_num)
  have hroot_one : radialRoot 1 4 6 = z₁ := radialRoot_four_eq (by norm_num) (by norm_num)
  have hrad_one : Optimization.pRegRadialFun 1 4
      (Real.sqrt (dotProduct (subspaceGrad g s c)
        ((subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c)))) z₁ = 0 := by
    rw [hq]; exact pRegRadialFun_four_radialRootP4 6 (by norm_num)
  have hpow_z1 : z₁ ^ (4 - 2 : ℝ) = z₁ ^ 2 := by
    rw [show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hu_one : -(1 / (1 + z₁ ^ 2)) • ![-4, -1] =
      -(1 / (1 + 1 * z₁ ^ (4 - 2 : ℝ))) •
        (subspaceCurvMat H g s)⁻¹.mulVec (subspaceGrad g s c) := by
    rw [hBinv, hpow_z1, one_mul]
  have hmin_one : IsMinOn (Optimization.scaledPRegObj H H c 1 4)
      (Set.range (subspaceVec g s)) d₁ :=
    (isMinOn_subspace_self_iff posDef_diag_2_4_6 hlin c (by norm_num) (by norm_num)
      hz1_pos.le hrad_one _).mpr hu_one
  exact ⟨hlin, hB, hE, hroot_half, hP4_half, hmin_half, hz1_pos, hroot_one, hmin_one⟩

/-- Concrete `Fin 3 → Fin 2` Euclidean-norm subspace witness for `A = 1`, `p = 3`, `σ = 1`:
for `H = diag(2, 4, 6)`, `g = e₁`, `s = e₂`, `c = (-21, -36, 5)`, `z = 5` solves the `2 × 2`
spectral secular equation and `d = (3, 4, 0)` is the unique minimizer on `span {g, s}`. -/
theorem subspace2D_euclidean_witness_p3 :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 6]
    let g : Fin 3 → ℝ := ![1, 0, 0]
    let s : Fin 3 → ℝ := ![0, 1, 0]
    let c : Fin 3 → ℝ := ![-21, -36, 5]
    let d : Fin 3 → ℝ := ![3, 4, 0]
    LinearIndependent ℝ ![g, s] ∧
      (subspaceCurvMat H g s).PosDef ∧
      (subspaceGramMat g s).PosDef ∧
      IsMinOn (Optimization.scaledPRegObj H 1 c 1 3) (Set.range (subspaceVec g s)) d ∧
      ∀ d' ∈ Set.range (subspaceVec g s),
        IsMinOn (Optimization.scaledPRegObj H 1 c 1 3) (Set.range (subspaceVec g s)) d' →
          d' = d := by
  intro H g s c d
  have hlin : LinearIndependent ℝ ![g, s] := linearIndependent_e1_e2_fin3
  have hB : (subspaceCurvMat H g s).PosDef := subspaceCurvMat_posDef posDef_diag_2_4_6 hlin
  have hE : (subspaceGramMat g s).PosDef := subspaceGramMat_posDef hlin
  have hB_eq : subspaceCurvMat H g s = Matrix.diagonal ![2, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [subspaceCurvMat_def, H, g, s, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  have hE_eq : subspaceGramMat g s = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [subspaceGramMat_def, g, s, dotProduct, Fin.sum_univ_three]
  have hc_eq : subspaceGrad g s c = ![-21, -36] := by
    ext i; fin_cases i <;> simp [g, s, c, dotProduct, Fin.sum_univ_three]
  have hd_vec : d = subspaceVec g s ![3, 4] := by
    ext i; fin_cases i <;> simp [d, g, s, subspaceVec_def]
  have h2d_min : IsMinOn (Optimization.scaledPRegObj (subspaceCurvMat H g s)
      (subspaceGramMat g s) (subspaceGrad g s c) 1 3) Set.univ ![3, 4] := by
    rw [hB_eq, hE_eq, hc_eq]
    exact Optimization.pReg_finTwo_euclidean_witness.2.2.1
  have hfun : (fun v ↦ Optimization.scaledPRegObj H 1 c 1 3 (subspaceVec g s v)) =
      Optimization.scaledPRegObj (subspaceCurvMat H g s) (subspaceGramMat g s)
        (subspaceGrad g s c) 1 3 :=
    funext fun v ↦ scaledPRegObj_one_subspaceVec posDef_diag_2_4_6.isHermitian g s c 1 3 v
  have hmin : IsMinOn (Optimization.scaledPRegObj H 1 c 1 3) (Set.range (subspaceVec g s)) d := by
    rw [hd_vec, isMinOn_range_subspaceVec_iff, hfun]
    exact h2d_min
  have huniq := existsUnique_isMinOn_subspace_one posDef_diag_2_4_6 hlin c
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 3)
  refine ⟨hlin, hB, hE, hmin, fun d' hd'_mem hd'_min ↦ ?_⟩
  exact huniq.unique ⟨hd'_mem, hd'_min⟩ ⟨hd_vec ▸ ⟨_, rfl⟩, hmin⟩

end ConcreteWitnesses

end Papers.arxiv_2004_01455
