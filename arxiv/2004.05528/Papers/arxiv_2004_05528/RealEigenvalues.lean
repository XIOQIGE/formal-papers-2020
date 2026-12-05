module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Expression and
   Deconstruction of the Volume of the Controllability Ellipsoid", arXiv:2004.05528 (v1),
   https://arxiv.org/abs/2004.05528. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_05528.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Analytical Volume of the Controllability Ellipsoid for Real Eigenvalues

This module formalizes Section 2 (Eqs. (5)–(21), Theorems 1–2) of `arXiv:2004.05528v1`
(`paper02v2.tex`), establishing exact closed-form expressions for the determinant of the
infinite-horizon controllability Gramian $G_\infty$ and the Lebesgue volume of the controllability
ellipsoid $E_\infty$ for single-input linear discrete-time systems with real eigenvalues in
$(-1, 1)$:

1. **Diagonal canonical form** (Eqs. (5)–(7)): Schur stability of
   $A = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ for $\lambda_i \in (-1, 1)$, closed-form
   entries of the finite-horizon Gramian $G_N$ and infinite-horizon Gramian $G_\infty$, and the
   factorization $G_\infty = \mathrm{diag}(b) \, \mathrm{pickMatrix}(\lambda, \lambda) \,
   \mathrm{diag}(b)$.
2. **Pick determinant formula and Theorem 1 (Eqs. (8)–(15))** (`det_pickMatrix`,
   `det_pickMatrix_self`, `det_pickMatrix_conj`, `theorem1_pickDeterminant`): inductive
   Schur-complement proof of the exact product formula for
   $F_\infty^{\lambda_1, \dots, \lambda_n} = \det[(1 - \lambda_i \lambda_j)^{-1}]$, including
   explicit $n = 1$ (Eq. (9)) and $n = 2$ (Eq. (10)) specializations and strict positivity for
   distinct eigenvalues in $(-1, 1)$.
3. **Diagonal Gramian determinant and ellipsoid volume** (Eqs. (16)–(17)):
   $\det G_\infty = F_\infty^{\lambda_1, \dots, \lambda_n} \prod_{i=1}^n b_i^2$ and
   $\mathrm{vol}(E_\infty) = H_n F_1 \prod_{i=1}^n F_{2, i}$.
4. **Theorem 2 (Eqs. (20)–(21))** (`theorem2_det_infiniteControllabilityGramian`,
   `theorem2_volume_infiniteControllabilityEllipsoid`,
   `theorem2_unit_left_eigenvector_counterexample`): exact determinant and volume formulas for a
   general diagonalizable single-input system $\Sigma(A, B)$ with
   $Q A P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ and $P Q = Q P = I$, together with a
   non-normal $2 \times 2$ counterexample showing why biorthogonality ($Q = P^{-1}$) rather than
   simultaneous unit right and unit left eigenvectors is required.

## Main declarations

* `isSchurStable_diagonal`, `controllabilityGramian_diagonal_apply`,
  `controllabilityGramian_diagonal_apply_of_ne_one`,
  `infiniteControllabilityGramian_diagonal_apply`, `infiniteControllabilityGramian_diagonal_eq`
* `det_pickMatrix`, `det_pickMatrix_self`, `det_pickMatrix_conj`, `theorem1_pickDeterminant`,
  `theorem1_pickDeterminant_finOne`, `theorem1_pickDeterminant_finTwo`, `realPickDetFactor_pos`
* `det_infiniteControllabilityGramian_diagonal`, `volume_infiniteControllabilityEllipsoid_diagonal`
* `leftEigProj`, `leftEigProj_def`, `leftEigProj_eq_dotProduct`,
  `isSchurStable_of_conj_diagonal`, `theorem2_det_infiniteControllabilityGramian`,
  `theorem2_volume_infiniteControllabilityEllipsoid`,
  `theorem2_unit_left_eigenvector_counterexample`

## Source correspondence

* `paper02v2.tex` (`arXiv:2004.05528v1`):
  - Eqs. (5)–(6) -> `controllabilityGramian_diagonal_apply`,
    `controllabilityGramian_diagonal_apply_of_ne_one`
  - Eq. (7) -> `infiniteControllabilityGramian_diagonal_apply`,
    `infiniteControllabilityGramian_diagonal_eq`
  - Theorem 1, Eqs. (8)–(15) -> `det_pickMatrix`, `theorem1_pickDeterminant`,
    `theorem1_pickDeterminant_finOne`, `theorem1_pickDeterminant_finTwo`
  - Eqs. (16)–(17) -> `det_infiniteControllabilityGramian_diagonal`,
    `volume_infiniteControllabilityEllipsoid_diagonal`
  - Theorem 2, Eqs. (20)–(21) -> `theorem2_det_infiniteControllabilityGramian`,
    `theorem2_volume_infiniteControllabilityEllipsoid`,
    `theorem2_unit_left_eigenvector_counterexample`

## Formalization notes

* Theorem 2 (Eqs. (20)–(21)) describes $P$ as formed from unit right eigenvectors and $q_i$ as
  unit left eigenvectors of $A$. On non-normal matrices, the rows of $Q = P^{-1}$ generally do not
  have unit Euclidean norm, and normalizing both right and left eigenvectors changes the determinant
  by $\prod_i \|q_i\|_2^{-2}$ (`theorem2_unit_left_eigenvector_counterexample` proves
  $4/75 \ne 4/3$ on $A = \begin{bmatrix} 0 & 1 \\ 0 & 1/2 \end{bmatrix}$). The formalization
  assumes biorthogonality $P Q = Q P = I$ with $Q A P = \mathrm{diag}(\lambda)$, which holds for
  any invertible eigenvector matrix $P$ (including unit-column $P$ paired with $Q = P^{-1}$).
* Eqs. (16)–(17) and Eq. (20) print the subscript $F_N^{\lambda_1, \dots, \lambda_n}$ where the
  infinite-horizon factor $F_\infty^{\lambda_1, \dots, \lambda_n}$ (`realPickDetFactor lam`) is
  intended; the formalization uses `realPickDetFactor lam`.
-/

public section

namespace Papers.arxiv_2004_05528

open scoped Matrix

/-! ### 1. Diagonal canonical form and closed-form Gramians -/

section DiagonalCanonical

private lemma one_sub_mul_geom_sum (x : ℝ) (N : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range N, x ^ k = 1 - x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma one_sub_prod_pos {a b : ℝ} (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1) :
    0 < 1 - a * b := by
  have ha' : |a| < 1 := abs_lt.mpr ha
  have hb' : |b| < 1 := abs_lt.mpr hb
  have hab : |a * b| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  linarith [(abs_lt.mp hab).2]

/-- A real diagonal matrix `Matrix.diagonal lam` is Schur stable whenever every diagonal entry
satisfies $\lambda_i \in (-1, 1)$. -/
theorem isSchurStable_diagonal {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) :
    IsSchurStable (Matrix.diagonal lam) := by
  rw [isSchurStable_iff]
  have hpow : (fun k : ℕ ↦ (Matrix.diagonal lam) ^ k) =
      fun k : ℕ ↦ Matrix.diagonal (fun i : Fin n ↦ lam i ^ k) := by
    ext k
    rw [Matrix.diagonal_pow]
    rfl
  rw [hpow]
  have hcont : Continuous (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
    fun_prop
  have hzero : (0 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal 0 := Matrix.diagonal_zero.symm
  rw [hzero]
  refine (hcont.tendsto 0).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr (hlam i))

/-- Finite-horizon controllability Gramian entries for the single-input diagonal canonical form
`A = Matrix.diagonal lam`, `B = Matrix.replicateCol (Fin 1) b` (Eq. (6)). -/
theorem controllabilityGramian_diagonal_apply {n : ℕ} (lam b : Fin n → ℝ) (N : ℕ)
    (i j : Fin n) :
    (controllabilityGramian (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b) N) i j =
      b i * b j * ∑ k ∈ Finset.range N, (lam i * lam j) ^ k := by
  rw [controllabilityGramian_def, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diagonal_pow, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.replicateCol_apply, Matrix.transpose_apply,
    Fin.sum_univ_one, Pi.pow_apply, mul_pow]
  ring

/-- Closed-form geometric-series evaluation of the finite-horizon diagonal Gramian entries
$(G_N)_{ij} = b_i b_j \frac{1 - \lambda_i^N \lambda_j^N}{1 - \lambda_i \lambda_j}$ (Eq. (6)). -/
theorem controllabilityGramian_diagonal_apply_of_ne_one {n : ℕ} (lam b : Fin n → ℝ) (N : ℕ)
    {i j : Fin n} (hne : 1 - lam i * lam j ≠ 0) :
    (controllabilityGramian (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b) N) i j =
      b i * b j * (1 - lam i ^ N * lam j ^ N) / (1 - lam i * lam j) := by
  rw [controllabilityGramian_diagonal_apply]
  have hgeom := one_sub_mul_geom_sum (lam i * lam j) N
  rw [mul_pow] at hgeom
  field_simp [hne]
  calc b i * b j * (∑ k ∈ Finset.range N, (lam i * lam j) ^ k) * (1 - lam i * lam j)
      = b i * b j * ((1 - lam i * lam j) * ∑ k ∈ Finset.range N, (lam i * lam j) ^ k) := by ring
    _ = b i * b j * (1 - lam i ^ N * lam j ^ N) := by rw [hgeom]

/-- Infinite-horizon controllability Gramian entries
$(G_\infty)_{ij} = \frac{b_i b_j}{1 - \lambda_i \lambda_j}$ (Eq. (7)) for a diagonal canonical
system with $\lambda_i \in (-1, 1)$. -/
theorem infiniteControllabilityGramian_diagonal_apply {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ) (i j : Fin n) :
    (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) i j =
      b i * b j / (1 - lam i * lam j) := by
  have hlyap := infiniteControllabilityGramian_lyapunov (isSchurStable_diagonal hlam)
    (Matrix.replicateCol (Fin 1) b)
  have hij := congr_fun (congr_fun hlyap i) j
  simp only [Matrix.sub_apply, Matrix.diagonal_transpose, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.replicateCol_apply,
    Matrix.transpose_apply, Fin.sum_univ_one] at hij
  have hpos : 0 < 1 - lam i * lam j := one_sub_prod_pos (hlam i) (hlam j)
  have hne : 1 - lam i * lam j ≠ 0 := hpos.ne'
  field_simp [hne]
  linarith

/-- Matrix factorization $G_\infty = \mathrm{diag}(b) \, \mathrm{pickMatrix}(\lambda, \lambda) \,
\mathrm{diag}(b)$ for a diagonal canonical system with $\lambda_i \in (-1, 1)$. -/
theorem infiniteControllabilityGramian_diagonal_eq {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ) :
    infiniteControllabilityGramian (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b) =
      Matrix.diagonal b * pickMatrix lam lam * Matrix.diagonal b := by
  ext i j
  rw [infiniteControllabilityGramian_diagonal_apply hlam b i j,
    Matrix.mul_diagonal, Matrix.diagonal_mul, pickMatrix_apply, div_eq_mul_inv]
  ring

end DiagonalCanonical

/-! ### 2. Pick determinant formula and Theorem 1 -/

section TheoremOne

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n))

private lemma finOneSumEquiv_inl (n : ℕ) (i : Fin 1) : finOneSumEquiv n (Sum.inl i) = 0 := by
  ext
  simp [finOneSumEquiv, Fin.eq_zero i]

private lemma finOneSumEquiv_inr (n : ℕ) (i : Fin n) : finOneSumEquiv n (Sum.inr i) = i.succ := by
  ext
  simp [finOneSumEquiv]

private lemma prod_Ioi_finSucc {α : Type*} [CommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ j : Fin n, f 0 j.succ) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i.succ j.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun (j : Fin (n + 1)) (hj : j ∈ Finset.Ioi (0 : Fin (n + 1))) ↦
      j.pred (ne_of_gt (Finset.mem_Ioi.mp hj))) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.pred_inj.mp h
    · intro k _
      exact ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k), Fin.pred_succ k⟩
    · intro j hj
      simp only [Fin.succ_pred]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij (fun (j : Fin (n + 1)) (hj : j ∈ Finset.Ioi i.succ) ↦
      j.pred (ne_of_gt (lt_trans (Fin.succ_pos i) (Finset.mem_Ioi.mp hj)))) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioi, Fin.lt_def] at hj ⊢
      exact Nat.lt_pred_iff.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.pred_inj.mp h
    · intro k hk
      refine ⟨k.succ, ?_, Fin.pred_succ k⟩
      rw [Finset.mem_Ioi]
      exact Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hk)
    · intro j hj
      simp only [Fin.succ_pred]

private lemma prod_univ_finSucc {α : Type*} [CommMonoid α] {n : ℕ}
    (g : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), g i j) =
      g 0 0 * (∏ j : Fin n, g 0 j.succ) * (∏ i : Fin n, g i.succ 0) *
        (∏ i : Fin n, ∏ j : Fin n, g i.succ j.succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]
  ac_rfl

private lemma pick_schur_entry {K : Type*} [Field K] (a b c d : K)
    (hb : 1 - a * d ≠ 0) (hc : 1 - b * c ≠ 0) (hd : 1 - b * d ≠ 0) :
    (1 - b * d)⁻¹ - (1 - b * c)⁻¹ * (1 - a * c) * (1 - a * d)⁻¹ =
      (b - a) * (1 - b * c)⁻¹ * (1 - b * d)⁻¹ * ((d - c) * (1 - a * d)⁻¹) := by
  have hb' : 1 - d * a ≠ 0 := by simpa [mul_comm] using hb
  simp only [← one_div]
  field_simp [hb, hb', hc, hd]
  ring

/-- Pick's determinant formula over any field `K` (proved by Schur-complement induction on `n`,
following Eqs. (11)–(15)): if `1 - x i * y j ≠ 0` for all `i, j`, then
$$\det[(1 - x_i y_j)^{-1}] =
  \frac{\prod_{i < j} (x_j - x_i)(y_j - y_i)}{\prod_{i, j} (1 - x_i y_j)}.$$ -/
theorem det_pickMatrix {n : ℕ} {K : Type*} [Field K] (x y : Fin n → K)
    (hxy : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    (pickMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e := finOneSumEquiv n
    let M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
      (pickMatrix x y).reindex e.symm e.symm
    have hdetM : (pickMatrix x y).det = M.det := by
      simp [M]
    let A : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (1 - x 0 * y 0)⁻¹
    let B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ (1 - x 0 * y j.succ)⁻¹
    let C : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ (1 - x i.succ * y 0)⁻¹
    let x' : Fin n → K := fun i ↦ x i.succ
    let y' : Fin n → K := fun j ↦ y j.succ
    let D : Matrix (Fin n) (Fin n) K := pickMatrix x' y'
    have hM_blocks : M = Matrix.fromBlocks A B C D := by
      ext (i | i) (j | j) <;>
        simp [M, A, B, C, D, x', y', e, finOneSumEquiv_inl, finOneSumEquiv_inr, pickMatrix_apply]
    let G : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ 1 - x 0 * y 0
    have h00 : 1 - x 0 * y 0 ≠ 0 := hxy 0 0
    let invA : Invertible A :=
      { invOf := G
        invOf_mul_self := by
          ext i j
          fin_cases i; fin_cases j
          simp [G, A, Matrix.mul_apply, mul_inv_cancel₀ h00]
        mul_invOf_self := by
          ext i j
          fin_cases i; fin_cases j
          simp [G, A, Matrix.mul_apply, inv_mul_cancel₀ h00] }
    let u : Fin n → K := fun i ↦ (x' i - x 0) * (1 - x' i * y 0)⁻¹
    let v : Fin n → K := fun j ↦ (y' j - y 0) * (1 - x 0 * y' j)⁻¹
    have hschur : D - C * G * B = Matrix.diagonal u * pickMatrix x' y' * Matrix.diagonal v := by
      ext i j
      have hi0 : 1 - x' i * y 0 ≠ 0 := hxy i.succ 0
      have h0j : 1 - x 0 * y' j ≠ 0 := hxy 0 j.succ
      have hij : 1 - x' i * y' j ≠ 0 := hxy i.succ j.succ
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, D, C, G, B, u, v, x', y', pickMatrix_apply]
      exact pick_schur_entry (x 0) (x' i) (y 0) (y' j) h0j hi0 hij
    have hdetA : A.det = (1 - x 0 * y 0)⁻¹ := by
      simp [A]
    have hih := ih x' y' (fun i j ↦ hxy i.succ j.succ)
    have hblock_det : (Matrix.fromBlocks A B C D).det = A.det * (D - C * G * B).det := by
      let _ : Invertible A := invA
      have hinv : ⅟A = G := rfl
      rw [← hinv]
      exact Matrix.det_fromBlocks₁₁ A B C D
    rw [hdetM, hM_blocks, hblock_det, hdetA, hschur,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hih,
      prod_Ioi_finSucc, prod_univ_finSucc]
    simp only [u, v, x', y', Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hden00 : 1 - x 0 * y 0 ≠ 0 := hxy 0 0
    have hden0j : (∏ j : Fin n, (1 - x 0 * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy 0 j.succ
    have hdeni0 : (∏ i : Fin n, (1 - y 0 * x i.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa [mul_comm] using hxy i.succ 0
    have hdenij : (∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i.succ j.succ
    field_simp [hden00, hden0j, hdeni0, hdenij]

/-- Symmetric Pick determinant formula over any field `K`. -/
theorem det_pickMatrix_self {n : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (hx : ∀ i j : Fin n, 1 - x i * x j ≠ 0) :
    (pickMatrix x x).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - x i * x j)) := by
  rw [det_pickMatrix x x hx]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring

/-- Complex Hermitian Pick determinant formula on the open unit disk `‖lam i‖ < 1`. -/
theorem det_pickMatrix_conj {n : ℕ} (lam : Fin n → ℂ) (hlam : ∀ i : Fin n, ‖lam i‖ < 1) :
    (pickMatrix lam (star ∘ lam)).det =
      (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) *
        (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)⁻¹)) : ℝ) := by
  have hne : ∀ i j : Fin n, 1 - lam i * star (lam j) ≠ 0 := by
    intro i j h
    have h1 : lam i * star (lam j) = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖lam i‖ * ‖lam j‖ = 1 := by
      calc ‖lam i‖ * ‖lam j‖
          = ‖lam i * star (lam j)‖ := by rw [norm_mul, norm_star]
        _ = 1 := by rw [h1, norm_one]
    have hi : 0 ≤ ‖lam i‖ := norm_nonneg _
    have hj : 0 ≤ ‖lam j‖ := norm_nonneg _
    nlinarith [hlam i, hlam j]
  rw [det_pickMatrix lam (star ∘ lam) hne]
  dsimp only [Function.comp_apply]
  have hnum :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) * (star (lam j) - star (lam i))) =
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖lam j - lam i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← star_sub]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hden_split :
      (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * star (lam j))) =
        (∏ i : Fin n, (1 - lam i * star (lam i))) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (1 - lam i * star (lam j)) * (1 - lam j * star (lam i))) := by
    have hdiag :
        (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * star (lam j))) =
          (∏ i : Fin n, (1 - lam i * star (lam i))) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j),
              (1 - lam i * star (lam j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [eq_comm]
    rw [hdiag]
    congr 1
    let f : Fin n → Fin n → ℂ := fun i j ↦ 1 - lam i * star (lam j)
    have hsplit_lt_gt :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j), f i j) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) *
            (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_union]
      · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ⟨fun hne_ij ↦ lt_or_gt_of_ne hne_ij, fun h ↦ h.elim ne_of_lt ne_of_gt⟩
      · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    have hswap :
        (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
          at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; rfl
    rw [hsplit_lt_gt, hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  have hden_diag :
      (∏ i : Fin n, (1 - lam i * star (lam i))) =
        ((∏ i : Fin n, (1 - ‖lam i‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hden_off :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - lam i * star (lam j)) * (1 - lam j * star (lam i))) =
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖1 - lam i * star (lam j)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hconj_eq : 1 - lam j * star (lam i) = star (1 - lam i * star (lam j)) := by
      simp [mul_comm]
    rw [hconj_eq]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnum, hden_split, hden_diag, hden_off]
  norm_cast
  have hdiag_ne : (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi : 0 ≤ ‖lam i‖ := norm_nonneg _
    have hlt : ‖lam i‖ ^ 2 < 1 := by nlinarith [hlam i]
    exact (sub_pos.mpr hlt).ne'
  have hoff_ne :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖1 - lam i * star (lam j)‖ ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne i j))
  simp only [Finset.prod_div_distrib, ← one_div]
  field_simp [hdiag_ne, hoff_ne]
  simp

private lemma prod_one_sub_split {n : ℕ} (lam : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * lam j)) =
      (∏ i : Fin n, (1 - lam i ^ 2)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - lam i * lam j) ^ 2) := by
  have hdiag :
      (∏ i : Fin n, ∏ j : Fin n, (1 - lam i * lam j)) =
        (∏ i : Fin n, (1 - lam i * lam i)) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j),
            (1 - lam i * lam j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [eq_comm]
  rw [hdiag]
  have hdiag_sq : (∏ i : Fin n, (1 - lam i * lam i)) = ∏ i : Fin n, (1 - lam i ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hdiag_sq]
  congr 1
  let f : Fin n → Fin n → ℝ := fun i j ↦ 1 - lam i * lam j
  have hsplit :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≠ j), f i j) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) *
          (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ⟨fun hne ↦ lt_or_gt_of_ne hne, fun h ↦ h.elim ne_of_lt ne_of_gt⟩
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
  have hswap :
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
        at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
    · intro p _
      simp [f, mul_comm]
  rw [hsplit, hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ by ring

/-- **Theorem 1** (Eq. (8)): for $\lambda_i \in (-1, 1)$ ($i = 1, \dots, n$),
$$F_\infty^{\lambda_1, \dots, \lambda_n} =
\left[\prod_{1 \le i < j \le n}
  \left(\frac{\lambda_j - \lambda_i}{1 - \lambda_i \lambda_j}\right)^2\right]
\prod_{i=1}^n \frac{1}{1 - \lambda_i^2}.$$ -/
theorem theorem1_pickDeterminant {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) :
    realPickDetFactor lam =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((lam j - lam i) / (1 - lam i * lam j)) ^ 2) *
      (∏ i : Fin n, (1 - lam i ^ 2)⁻¹) := by
  have hne : ∀ i j : Fin n, 1 - lam i * lam j ≠ 0 :=
    fun i j ↦ (one_sub_prod_pos (hlam i) (hlam j)).ne'
  rw [realPickDetFactor_def, det_pickMatrix_self lam hne, prod_one_sub_split]
  have hdiag_ne : (∏ i : Fin n, (1 - lam i ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simpa [sq] using hne i i
  have hoff_ne :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - lam i * lam j) ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact pow_ne_zero 2 (hne i j)
  simp only [div_pow, Finset.prod_div_distrib, ← one_div]
  field_simp [hdiag_ne, hoff_ne]
  simp

/-- Base case $n = 1$ of Theorem 1 (Eq. (9)):
$F_\infty^{\lambda_1} = (1 - \lambda_1^2)^{-1}$. -/
theorem theorem1_pickDeterminant_finOne (lam : Fin 1 → ℝ) :
    realPickDetFactor lam = (1 - lam 0 ^ 2)⁻¹ := by
  rw [realPickDetFactor_def, Matrix.det_fin_one, pickMatrix_apply, sq]

/-- Base case $n = 2$ of Theorem 1 (Eq. (10)):
$F_\infty^{\lambda_1, \lambda_2} = \frac{(\lambda_2 - \lambda_1)^2}
{(1 - \lambda_1 \lambda_2)^2 (1 - \lambda_1^2)(1 - \lambda_2^2)}$. -/
theorem theorem1_pickDeterminant_finTwo (lam : Fin 2 → ℝ)
    (hlam : ∀ i : Fin 2, -1 < lam i ∧ lam i < 1) :
    realPickDetFactor lam =
      (lam 1 - lam 0) ^ 2 /
        ((1 - lam 0 * lam 1) ^ 2 * (1 - lam 0 ^ 2) * (1 - lam 1 ^ 2)) := by
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := rfl
  have h1 : 1 - lam 0 ^ 2 ≠ 0 := by
    have := one_sub_prod_pos (hlam 0) (hlam 0)
    linarith [show lam 0 * lam 0 = lam 0 ^ 2 by ring]
  have h2 : 1 - lam 1 ^ 2 ≠ 0 := by
    have := one_sub_prod_pos (hlam 1) (hlam 1)
    linarith [show lam 1 * lam 1 = lam 1 ^ 2 by ring]
  have h12 : 1 - lam 0 * lam 1 ≠ 0 := (one_sub_prod_pos (hlam 0) (hlam 1)).ne'
  rw [theorem1_pickDeterminant lam hlam]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.Ioi_zero_eq_map, hIoi1,
    Finset.prod_map, Finset.prod_empty, mul_one]
  change ((lam 1 - lam 0) / (1 - lam 0 * lam 1)) ^ 2 *
      ((1 - lam 0 ^ 2)⁻¹ * (1 - lam 1 ^ 2)⁻¹) = _
  field_simp [h1, h2, h12]

/-- Strict positivity $F_\infty^{\lambda_1, \dots, \lambda_n} > 0$ when the eigenvalues
$\lambda_1, \dots, \lambda_n \in (-1, 1)$ are pairwise distinct. -/
theorem realPickDetFactor_pos {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (hinj : Function.Injective lam) :
    0 < realPickDetFactor lam := by
  have h1 : ∀ i j : Fin n, 0 < 1 - lam i * lam j := fun i j ↦
    one_sub_prod_pos (hlam i) (hlam j)
  rw [realPickDetFactor_def, det_pickMatrix_self lam fun i j ↦ (h1 i j).ne']
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hij (hinj h).symm)
  · exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ h1 i j

end TheoremOne

/-! ### 3. Diagonal determinant and controllability ellipsoid volume -/

section DiagonalVolume

/-- Determinant of the infinite-horizon controllability Gramian in diagonal canonical form
(Eq. (16)):
$\det G_\infty = F_\infty^{\lambda_1, \dots, \lambda_n} \prod_{i=1}^n b_i^2$. -/
theorem det_infiniteControllabilityGramian_diagonal {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ) :
    (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).det =
      realPickDetFactor lam * ∏ i : Fin n, b i ^ 2 := by
  rw [infiniteControllabilityGramian_diagonal_eq hlam b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, realPickDetFactor_def]
  calc (∏ i : Fin n, b i) * (pickMatrix lam lam).det * (∏ i : Fin n, b i)
      = (pickMatrix lam lam).det * ∏ i : Fin n, (b i * b i) := by
          rw [Finset.prod_mul_distrib]
          ring
    _ = (pickMatrix lam lam).det * ∏ i : Fin n, b i ^ 2 := by
          refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
          ring

/-- Exact volume of the infinite-horizon controllability ellipsoid in diagonal canonical form
(Eq. (17)):
$\mathrm{vol}(E_\infty) = H_n F_1 \prod_{i=1}^n F_{2, i}$. -/
theorem volume_infiniteControllabilityEllipsoid_diagonal {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1) (b : Fin n → ℝ)
    (hG : (infiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).PosSemidef) :
    MeasureTheory.volume.real
        (controllabilityEllipsoid
          (infiniteControllabilityGramian
            (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) hG) =
      hypersphereVolumeCoeff n * ellipsoidShapeFactor lam *
        ∏ i : Fin n, directionalSizeFactor lam b i := by
  have h1 : ∀ i : Fin n, 0 < 1 - lam i ^ 2 := fun i ↦ by
    have := one_sub_prod_pos (hlam i) (hlam i)
    linarith [show lam i * lam i = lam i ^ 2 by ring]
  have hdet :
      (infiniteControllabilityGramian
        (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).det =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)) ^ 2 *
          (∏ i : Fin n, directionalSizeFactor lam b i) ^ 2 := by
    rw [det_infiniteControllabilityGramian_diagonal hlam b, theorem1_pickDeterminant lam hlam]
    have hp1 :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((lam j - lam i) / (1 - lam i * lam j)) ^ 2) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / (1 - lam i * lam j)) ^ 2 := by
      simp only [Finset.prod_pow]
    have hp2 :
        (∏ i : Fin n, (1 - lam i ^ 2)⁻¹) * (∏ i : Fin n, b i ^ 2) =
          (∏ i : Fin n, directionalSizeFactor lam b i) ^ 2 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [directionalSizeFactor_def, div_pow, sq_abs, Real.sq_sqrt (h1 i).le,
        inv_mul_eq_div]
    rw [hp1, mul_assoc, hp2]
  have habs2 :
      |∏ i : Fin n, directionalSizeFactor lam b i| =
        ∏ i : Fin n, directionalSizeFactor lam b i :=
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
      rw [directionalSizeFactor_def]
      exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  rw [volume_controllabilityEllipsoid, hdet, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← ellipsoidShapeFactor_def, habs2, mul_assoc]

end DiagonalVolume

/-! ### 4. Theorem 2: General diagonalizable real-eigenvalue systems -/

section TheoremTwo

/-- The $i$-th left-eigenvector input projection $q_i B = (Q B)_{i, 0}$, where row $i$ of
$Q = P^{-1}$ is the left eigenvector $q_i$. -/
@[expose] def leftEigProj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (i : Fin n) : ℝ :=
  (Q * B) i 0

/-- Definitional equation for `leftEigProj`. -/
theorem leftEigProj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (i : Fin n) :
    leftEigProj Q B i = (Q * B) i 0 :=
  rfl

/-- Expansion of `leftEigProj Q B i` as the dot product $q_i \cdot B$. -/
theorem leftEigProj_eq_dotProduct {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (i : Fin n) :
    leftEigProj Q B i = (fun k : Fin n ↦ Q i k) ⬝ᵥ (fun k : Fin n ↦ B k 0) :=
  rfl

/-- A matrix `A` similar to `Matrix.diagonal lam` (`Q * A * P = Matrix.diagonal lam` with
`P * Q = 1` and `Q * P = 1`) is Schur stable whenever $\lambda_i \in (-1, 1)$. -/
theorem isSchurStable_of_conj_diagonal {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam) :
    IsSchurStable A := by
  have hA_eq : A = P * Matrix.diagonal lam * Q := by
    calc A = (P * Q) * A * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Q * A * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal lam * Q := by rw [hdiag]
  rw [hA_eq, isSchurStable_iff]
  have hpow : ∀ k : ℕ, (P * Matrix.diagonal lam * Q) ^ k =
      P * (Matrix.diagonal lam) ^ k * Q := by
    intro k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      calc (P * Matrix.diagonal lam * Q) ^ (k + 1)
          = (P * Matrix.diagonal lam * Q) ^ k * (P * Matrix.diagonal lam * Q) := pow_succ _ k
        _ = (P * (Matrix.diagonal lam) ^ k * Q) * (P * Matrix.diagonal lam * Q) := by rw [ih]
        _ = P * (Matrix.diagonal lam) ^ k * (Q * P) * Matrix.diagonal lam * Q := by
              simp only [Matrix.mul_assoc]
        _ = P * (Matrix.diagonal lam) ^ (k + 1) * Q := by
              rw [hQP]; simp [pow_succ, Matrix.mul_assoc]
  have hd_lim := isSchurStable_iff.mp (isSchurStable_diagonal hlam)
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ P * M * Q) := by fun_prop
  have hlim : Filter.Tendsto (fun k : ℕ ↦ P * (Matrix.diagonal lam) ^ k * Q)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hd_lim
  exact hlim.congr fun k ↦ (hpow k).symm

/-- **Theorem 2 (Determinant)** (Eq. (20)): for a single-input system $\Sigma(A, B)$ diagonalized
via $Q A P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with $P Q = Q P = I$ and
$\lambda_i \in (-1, 1)$,
$$\det G_\infty = F_\infty^{\lambda_1, \dots, \lambda_n}
\left(\det P \prod_{i=1}^n q_i B\right)^2.$$ -/
theorem theorem2_det_infiniteControllabilityGramian {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam) :
    (infiniteControllabilityGramian A B).det =
      realPickDetFactor lam * (P.det * ∏ i : Fin n, leftEigProj Q B i) ^ 2 := by
  have hA := isSchurStable_of_conj_diagonal hlam hPQ hQP hdiag
  have hconj := infiniteControllabilityGramian_conj hA B hPQ hQP
  have hQB : Q * B = Matrix.replicateCol (Fin 1) (leftEigProj Q B) := by
    ext i j
    fin_cases j
    rfl
  rw [hdiag, hQB] at hconj
  have hdet_bar := congrArg Matrix.det hconj
  rw [det_infiniteControllabilityGramian_diagonal hlam (leftEigProj Q B),
    det_congr_gramian (infiniteControllabilityGramian A B) P Q hPQ] at hdet_bar
  have hP_ne : P.det ≠ 0 := by
    intro h0
    have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  calc (infiniteControllabilityGramian A B).det
      = P.det ^ 2 * (P.det⁻¹ ^ 2 * (infiniteControllabilityGramian A B).det) := by
          field_simp [hP_ne]
    _ = P.det ^ 2 * (realPickDetFactor lam * ∏ i : Fin n, leftEigProj Q B i ^ 2) := by
          rw [hdet_bar]
    _ = realPickDetFactor lam * (P.det * ∏ i : Fin n, leftEigProj Q B i) ^ 2 := by
          rw [mul_pow, Finset.prod_pow]
          ring

/-- **Theorem 2 (Ellipsoid Volume)** (Eq. (21)): for a single-input system $\Sigma(A, B)$
diagonalized via $Q A P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with $P Q = Q P = I$ and
$\lambda_i \in (-1, 1)$,
$$\mathrm{vol}(E_\infty) = H_n \left|\det P \prod_{1 \le i < j \le n}
\frac{\lambda_j - \lambda_i}{1 - \lambda_i \lambda_j}\right|
\prod_{i=1}^n \frac{|q_i B|}{\sqrt{1 - \lambda_i^2}}.$$ -/
theorem theorem2_volume_infiniteControllabilityEllipsoid {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, -1 < lam i ∧ lam i < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam)
    (hG : (infiniteControllabilityGramian A B).PosSemidef) :
    MeasureTheory.volume.real
        (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG) =
      hypersphereVolumeCoeff n * (|P.det| * ellipsoidShapeFactor lam) *
        ∏ i : Fin n, directionalSizeFactor lam (leftEigProj Q B) i := by
  have hA := isSchurStable_of_conj_diagonal hlam hPQ hQP hdiag
  have hconj := infiniteControllabilityGramian_conj hA B hPQ hQP
  have hQB : Q * B = Matrix.replicateCol (Fin 1) (leftEigProj Q B) := by
    ext i j
    fin_cases j
    rfl
  rw [hdiag, hQB] at hconj
  have hG_bar :
      (Q * infiniteControllabilityGramian A B * Qᵀ).PosSemidef := by
    rw [← hconj]
    exact posSemidef_infiniteControllabilityGramian (isSchurStable_diagonal hlam) _
  have hvol_congr := volume_controllabilityEllipsoid_congr
    (infiniteControllabilityGramian A B) P Q hG hG_bar hPQ
  have hP_ne : P.det ≠ 0 := by
    intro h0
    have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have habs_ne : |P.det| ≠ 0 := abs_ne_zero.mpr hP_ne
  have hvol_bar :
      MeasureTheory.volume.real
          (controllabilityEllipsoid (Q * infiniteControllabilityGramian A B * Qᵀ) hG_bar) =
        hypersphereVolumeCoeff n * ellipsoidShapeFactor lam *
          ∏ i : Fin n, directionalSizeFactor lam (leftEigProj Q B) i := by
    have heq := volume_infiniteControllabilityEllipsoid_diagonal hlam (leftEigProj Q B)
      (hconj ▸ hG_bar)
    simpa [hconj] using heq
  rw [hvol_bar] at hvol_congr
  calc MeasureTheory.volume.real
          (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG)
      = |P.det| * (|P.det|⁻¹ * MeasureTheory.volume.real
          (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG)) := by
          field_simp [habs_ne]
    _ = |P.det| * (hypersphereVolumeCoeff n * ellipsoidShapeFactor lam *
          ∏ i : Fin n, directionalSizeFactor lam (leftEigProj Q B) i) := by
          rw [← hvol_congr]
    _ = hypersphereVolumeCoeff n * (|P.det| * ellipsoidShapeFactor lam) *
          ∏ i : Fin n, directionalSizeFactor lam (leftEigProj Q B) i := by
          ring

/-- **Biorthogonality counterexample for Theorem 2** (Eq. (20)): on the non-normal system
$A = \begin{bmatrix} 0 & 1 \\ 0 & 1/2 \end{bmatrix}$, $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$
with eigenvalues $\lambda = (0, 1/2)$, forming $P_{\mathrm{unit}}$ from unit right eigenvectors
and $Q_{\mathrm{unit}}$ from unit left eigenvectors satisfies $A P_{\mathrm{unit}} =
P_{\mathrm{unit}} \mathrm{diag}(\lambda)$ and $Q_{\mathrm{unit}} A = \mathrm{diag}(\lambda)
Q_{\mathrm{unit}}$, yet the literal Eq. (20) product evaluates to $4/75 \ne 4/3 = \det G_\infty$.
Biorthogonality ($Q = P^{-1}$) is required instead. -/
theorem theorem2_unit_left_eigenvector_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1 / 2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let lam : Fin 2 → ℝ := ![0, 1 / 2]
    let Punit : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2 / Real.sqrt 5; 0, 1 / Real.sqrt 5]
    let Qunit : Matrix (Fin 2) (Fin 2) ℝ := !![1 / Real.sqrt 5, -2 / Real.sqrt 5; 0, 1]
    A * Punit = Punit * Matrix.diagonal lam ∧
      Qunit * A = Matrix.diagonal lam * Qunit ∧
      (∀ j : Fin 2, ∑ i : Fin 2, Punit i j ^ 2 = 1) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, Qunit i j ^ 2 = 1) ∧
      (infiniteControllabilityGramian A B).det = 4 / 3 ∧
      realPickDetFactor lam * (Punit.det * ∏ i : Fin 2, leftEigProj Qunit B i) ^ 2 = 4 / 75 ∧
      (infiniteControllabilityGramian A B).det ≠
        realPickDetFactor lam * (Punit.det * ∏ i : Fin 2, leftEigProj Qunit B i) ^ 2 := by
  intro A B lam Punit Qunit
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 0, 1]
  have hlam : ∀ i : Fin 2, -1 < lam i ∧ lam i < 1 := by
    intro i; fin_cases i
    · simp [lam]
    · simp [lam]; norm_num
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : Q * A * P = Matrix.diagonal lam := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, Q, lam, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hAP : A * Punit = Punit * Matrix.diagonal lam := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Punit, lam, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hQA : Qunit * A = Matrix.diagonal lam * Qunit := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Qunit, lam, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hPnorm : ∀ j : Fin 2, ∑ i : Fin 2, Punit i j ^ 2 = 1 := by
    intro j; fin_cases j
    · simp [Punit, Fin.sum_univ_two]
    · simp [Punit, Fin.sum_univ_two]
      field_simp [h5ne]
      linarith
  have hQnorm : ∀ i : Fin 2, ∑ j : Fin 2, Qunit i j ^ 2 = 1 := by
    intro i; fin_cases i
    · simp [Qunit, Fin.sum_univ_two]
      field_simp [h5ne]
      linarith
    · simp [Qunit, Fin.sum_univ_two]
  have hpick : realPickDetFactor lam = 1 / 3 := by
    rw [theorem1_pickDeterminant_finTwo lam hlam]
    simp [lam]
    norm_num
  have hdet_true : (infiniteControllabilityGramian A B).det = 4 / 3 := by
    have hPdet : P.det = 1 := by simp [P, Matrix.det_fin_two]
    have hq0 : leftEigProj Q B 0 = -2 := by
      simp [leftEigProj_def, Q, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hq1 : leftEigProj Q B 1 = 1 := by
      simp [leftEigProj_def, Q, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [theorem2_det_infiniteControllabilityGramian A P Q B hlam hPQ hQP hdiag,
      hpick, hPdet, Fin.prod_univ_two, hq0, hq1]
    norm_num
  have hdet_unit :
      realPickDetFactor lam * (Punit.det * ∏ i : Fin 2, leftEigProj Qunit B i) ^ 2 = 4 / 75 := by
    have hPunit_det : Punit.det = 1 / Real.sqrt 5 := by
      simp [Punit, Matrix.det_fin_two]
    have hqu0 : leftEigProj Qunit B 0 = -2 / Real.sqrt 5 := by
      simp [leftEigProj_def, Qunit, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hqu1 : leftEigProj Qunit B 1 = 1 := by
      simp [leftEigProj_def, Qunit, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hpick, hPunit_det, Fin.prod_univ_two, hqu0, hqu1]
    field_simp [h5ne]
    nlinarith [hsq5]
  refine ⟨hAP, hQA, hPnorm, hQnorm, hdet_true, hdet_unit, ?_⟩
  rw [hdet_true, hdet_unit]
  norm_num

end TheoremTwo

end Papers.arxiv_2004_05528
