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

public import Papers.arxiv_2004_05528.RealEigenvalues

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Complex-Eigenvalue Volume Formula, Counterexample, and Repaired Theorem 3

This module formalizes Section 4 (Theorem 3, Eqs. (27)–(32)) of `arXiv:2004.05528v1`
(`paper02v2.tex`), including both the exact Hermitian repair of Theorem 3 and an explicit
compiling counterexample showing why the literal un-conjugated formula Eq. (27) fails for
non-real eigenvalues:

1. **Complex infinite-horizon controllability Gramian**:
   `complexInfiniteControllabilityGramian A B := ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᴴ`, its
   diagonal entrywise evaluation $\frac{b_i \overline{b_j}}{1 - \lambda_i \overline{\lambda_j}}$,
   the Hermitian Pick matrix factorization
   $G_\infty^{\mathbb{C}} = \mathrm{diag}(b) \, \mathrm{pickMatrix}(\lambda, \overline{\lambda}) \,
   \mathrm{diag}(b)^{\mathrm{H}}$, and Hermitian similarity congruence
   $G_\infty^{\mathbb{C}}(Q A P, Q B) = Q G_\infty^{\mathbb{C}}(A, B) Q^{\mathrm{H}}$.
2. **Repaired Theorem 3 (Eqs. (27)–(28))**:
   - `theorem3_complex_det_infiniteControllabilityGramian`:
     $$\det G_\infty^{\mathbb{C}} = \|\det P\|^2
     \left[\prod_{1 \le i < j \le n}
       \frac{\|\lambda_j - \lambda_i\|^2}{\|1 - \lambda_i \overline{\lambda_j}\|^2}\right]
     \prod_{i=1}^n \frac{\|q_i B\|^2}{1 - \|\lambda_i\|^2}.$$
   - `theorem3_real_system_complex_eigenvalues`: bridge to a real Schur-stable system $(A, B)$
     whose complexification diagonalizes over $\mathbb{C}$, yielding both $\det G_\infty$ and
     $\mathrm{vol}(E_\infty) = H_n \|\det P\| F_1^{\mathbb{C}} \prod_{i=1}^n F_{2, i}^{\mathbb{C}}$.
3. **Counterexample to literal Eq. (27) (`complex_eigenvalue_formula_counterexample`)**:
   for $A = \begin{bmatrix} 0 & -1/2 \\ 1/2 & 0 \end{bmatrix}$ and $B = \begin{bmatrix} 1 \\
   0 \end{bmatrix}$ ($\lambda_{0, 1} = \pm i/2$), the true Gramian determinant is
   $\det G_\infty = 64/225$, whereas the literal un-conjugated expression `paperComplexDetFormula`
   evaluates to $64/81 \ne 64/225$.
4. **Complex conjugate pair 2D section shape factor (Eq. (31)) and Section 4 family (Eq. (32))**:
   $F_{1, i, i+1}^{\mathbb{C}} =
   \frac{2 \, \mathrm{Im}(\lambda_i)}
     {\sqrt{(1 - \|\lambda_i\|^2)^2 + 4 \, (\mathrm{Im}(\lambda_i))^2}}$
   for $\lambda_{i+1} = \overline{\lambda_i}$ with $\mathrm{Im}(\lambda_i) \ge 0$, and strict
   monotonicity in $a \in (0, 3/5)$ for the family $A_a = \begin{bmatrix} 4/5 & -a \\ a &
   4/5 \end{bmatrix}$.

## Main declarations

* `complexInfiniteControllabilityGramian`, `complexInfiniteControllabilityGramian_def`,
  `complexInfiniteControllabilityGramian_diagonal_apply`,
  `complexInfiniteControllabilityGramian_diagonal_eq`,
  `det_complexInfiniteControllabilityGramian_diagonal`
* `complexLeftEigProj`, `complexLeftEigProj_def`,
  `theorem3_complex_det_infiniteControllabilityGramian`,
  `complexInfiniteControllabilityGramian_ofReal`,
  `theorem3_real_system_complex_eigenvalues`
* `complex_eigenvalue_formula_counterexample`
* `complexSectionShapeFactor2D_conj`, `section4_complex_pair_shapeFactor`,
  `section4_complex_pair_strictMono`

## Source correspondence

* `paper02v2.tex` (`arXiv:2004.05528v1`):
  - Theorem 3, Eqs. (27)–(28) -> `theorem3_complex_det_infiniteControllabilityGramian`,
    `theorem3_real_system_complex_eigenvalues`, `complex_eigenvalue_formula_counterexample`
  - Eqs. (29)–(30) -> `complexEllipsoidShapeFactor`, `complexDirectionalSizeFactor`
    (from `Defs.lean`)
  - Eq. (31) -> `complexSectionShapeFactor2D_conj`
  - Eq. (32) -> `section4_complex_pair_shapeFactor`, `section4_complex_pair_strictMono`

## Formalization notes

* Eqs. (27)–(29) omit complex conjugation on $\lambda_j$ in $1 - \lambda_i \lambda_j$ (and
  similarly Eq. (31) omits the term $4 (\mathrm{Im}(\lambda_i))^2$ inside the square root). The
  Hermitian denominator is $\|1 - \lambda_i \overline{\lambda_j}\|$, proved in
  `theorem3_complex_det_infiniteControllabilityGramian` and
  `theorem3_real_system_complex_eigenvalues`, while `complex_eigenvalue_formula_counterexample`
  proves that the literal un-conjugated expression gives $64/81 \ne 64/225 = \det G_\infty$.
* As in Theorem 2, the repaired Theorem 3 uses biorthogonal eigenvector matrices $P Q = Q P = I$
  ($q_i B = (Q B)_{i, 0}$) rather than requiring unit Euclidean norms on both right and left
  eigenvectors simultaneously.
-/

public section

namespace Papers.arxiv_2004_05528

open scoped Matrix ComplexConjugate

/-! ### 1. Complex infinite-horizon controllability Gramian and diagonal formula -/

section ComplexDiagonal

/-- Infinite-horizon Hermitian controllability Gramian
$G_\infty^{\mathbb{C}}(A, B) = \sum_{k=0}^\infty (A^k B)(A^k B)^{\mathrm{H}}$ for a complex
single-input system $(A, B)$. -/
@[expose] noncomputable def complexInfiniteControllabilityGramian {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᴴ

/-- Definitional equation for `complexInfiniteControllabilityGramian`. -/
theorem complexInfiniteControllabilityGramian_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ) :
    complexInfiniteControllabilityGramian A B =
      ∑' k : ℕ, (A ^ k * B) * (A ^ k * B)ᴴ :=
  rfl

private lemma hasSum_complex_diagonal_terms {n : ℕ} {lam : Fin n → ℂ}
    (hlam : ∀ i : Fin n, ‖lam i‖ < 1) (b : Fin n → ℂ) :
    HasSum
      (fun k : ℕ ↦
        ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b) *
          ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b)ᴴ)
      (Matrix.of fun i j : Fin n ↦ b i * star (b j) / (1 - lam i * star (lam j))) := by
  have hentry : ∀ i j : Fin n,
      HasSum
        (fun k : ℕ ↦
          (((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b) *
            ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b)ᴴ) i j)
        (b i * star (b j) / (1 - lam i * star (lam j))) := by
    intro i j
    have hterm :
        (fun k : ℕ ↦
          (((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b) *
            ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b)ᴴ) i j) =
        fun k : ℕ ↦ (b i * star (b j)) * (lam i * star (lam j)) ^ k := by
      ext k
      rw [Matrix.diagonal_pow, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.replicateCol_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_one, Pi.pow_apply, star_mul', star_pow, mul_pow]
      ring
    rw [hterm, div_eq_mul_inv]
    have hnorm : ‖lam i * star (lam j)‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (lam i), norm_nonneg (lam j), hlam i, hlam j]
    exact (hasSum_geometric_of_norm_lt_one hnorm).mul_left (b i * star (b j))
  let singleLin : Fin n → Fin n → ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := fun i j ↦
    { toFun := Matrix.single i j
      map_add' := fun x y ↦ by
        ext a c
        simp only [Matrix.single_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext a c
        simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hsingle_sum : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∑ i : Fin n, ∑ j : Fin n, singleLin i j (M i j)) = M := by
    intro M
    ext a c
    simp only [singleLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsum_ij : ∀ i j : Fin n,
      HasSum
        (fun k : ℕ ↦
          singleLin i j
            ((((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b) *
              ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b)ᴴ) i j))
        (singleLin i j (b i * star (b j) / (1 - lam i * star (lam j)))) := by
    intro i j
    exact (hentry i j).map (singleLin i j)
      (LinearMap.continuous_of_finiteDimensional (singleLin i j))
  have htotal := hasSum_sum (s := Finset.univ) fun i _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ hsum_ij i j
  simp only [hsingle_sum] at htotal
  have hlim := hsingle_sum
    (Matrix.of fun i j : Fin n ↦ b i * star (b j) / (1 - lam i * star (lam j)))
  simp only [Matrix.of_apply] at hlim
  rwa [hlim] at htotal

private lemma summable_complex_diagonal_terms {n : ℕ} {lam : Fin n → ℂ}
    (hlam : ∀ i : Fin n, ‖lam i‖ < 1) (b : Fin n → ℂ) :
    Summable (fun k : ℕ ↦
      ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b) *
        ((Matrix.diagonal lam) ^ k * Matrix.replicateCol (Fin 1) b)ᴴ) :=
  (hasSum_complex_diagonal_terms hlam b).summable

/-- Entrywise closed form of the complex infinite-horizon controllability Gramian for a diagonal
system $A = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with $\|\lambda_i\| < 1$:
$(G_\infty^{\mathbb{C}})_{ij} = \frac{b_i \overline{b_j}}{1 - \lambda_i \overline{\lambda_j}}$. -/
theorem complexInfiniteControllabilityGramian_diagonal_apply {n : ℕ} {lam : Fin n → ℂ}
    (hlam : ∀ i : Fin n, ‖lam i‖ < 1) (b : Fin n → ℂ) (i j : Fin n) :
    (complexInfiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)) i j =
      b i * star (b j) / (1 - lam i * star (lam j)) := by
  rw [complexInfiniteControllabilityGramian_def, (hasSum_complex_diagonal_terms hlam b).tsum_eq]
  rfl

/-- Matrix factorization
$G_\infty^{\mathbb{C}} = \mathrm{diag}(b) \, \mathrm{pickMatrix}(\lambda, \overline{\lambda}) \,
\mathrm{diag}(b)^{\mathrm{H}}$ for a complex diagonal system with $\|\lambda_i\| < 1$. -/
theorem complexInfiniteControllabilityGramian_diagonal_eq {n : ℕ} {lam : Fin n → ℂ}
    (hlam : ∀ i : Fin n, ‖lam i‖ < 1) (b : Fin n → ℂ) :
    complexInfiniteControllabilityGramian (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b) =
      Matrix.diagonal b * pickMatrix lam (star ∘ lam) * (Matrix.diagonal b)ᴴ := by
  ext i j
  rw [complexInfiniteControllabilityGramian_diagonal_apply hlam b i j,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    pickMatrix_apply, Function.comp_apply, Pi.star_apply, div_eq_mul_inv]
  ring

/-- Determinant of the complex diagonal infinite-horizon controllability Gramian:
$$\det G_\infty^{\mathbb{C}} = (F_1^{\mathbb{C}})^2 \prod_{i=1}^n (F_{2, i}^{\mathbb{C}})^2.$$ -/
theorem det_complexInfiniteControllabilityGramian_diagonal {n : ℕ} {lam : Fin n → ℂ}
    (hlam : ∀ i : Fin n, ‖lam i‖ < 1) (b : Fin n → ℂ) :
    (complexInfiniteControllabilityGramian
      (Matrix.diagonal lam) (Matrix.replicateCol (Fin 1) b)).det =
      (((complexEllipsoidShapeFactor lam) ^ 2 *
        ∏ i : Fin n, (complexDirectionalSizeFactor lam b i) ^ 2 : ℝ) : ℂ) := by
  rw [complexInfiniteControllabilityGramian_diagonal_eq hlam b, Matrix.det_mul, Matrix.det_mul,
    Matrix.diagonal_conjTranspose, Matrix.det_diagonal, Matrix.det_diagonal,
    det_pickMatrix_conj lam hlam]
  have hprod_b :
      (∏ i : Fin n, b i) * (∏ i : Fin n, star (b i)) =
        ((∏ i : Fin n, ‖b i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hp1 :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) =
      (complexEllipsoidShapeFactor lam) ^ 2 := by
    simp only [complexEllipsoidShapeFactor_def, complexSectionShapeFactor2D_def, ← Finset.prod_pow,
      div_pow]
  have hp2 :
      (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)⁻¹) * (∏ i : Fin n, ‖b i‖ ^ 2) =
        ∏ i : Fin n, (complexDirectionalSizeFactor lam b i) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : 0 < 1 - ‖lam i‖ ^ 2 := by
      have := hlam i
      have := norm_nonneg (lam i)
      nlinarith
    rw [complexDirectionalSizeFactor_def, div_pow, Real.sq_sqrt h1.le, inv_mul_eq_div]
  calc (∏ i : Fin n, b i) *
        (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) *
          (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)⁻¹) : ℝ) : ℂ) *
        (∏ i : Fin n, star (b i))
      = (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ‖lam j - lam i‖ ^ 2 / ‖1 - lam i * star (lam j)‖ ^ 2) *
          (∏ i : Fin n, (1 - ‖lam i‖ ^ 2)⁻¹) : ℝ) : ℂ) *
        ((∏ i : Fin n, b i) * (∏ i : Fin n, star (b i))) := by ring
    _ = (((complexEllipsoidShapeFactor lam) ^ 2 *
          ∏ i : Fin n, (complexDirectionalSizeFactor lam b i) ^ 2 : ℝ) : ℂ) := by
          rw [hprod_b, ← Complex.ofReal_mul, hp1, mul_assoc, hp2]

end ComplexDiagonal

/-! ### 2. Repaired Theorem 3 for general complex-diagonalizable systems -/

section TheoremThree

/-- Complex left-eigenvector input projection $q_i B = (Q B)_{i, 0}$. -/
@[expose] def complexLeftEigProj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) : ℂ :=
  (Q * B) i 0

/-- Definitional equation for `complexLeftEigProj`. -/
theorem complexLeftEigProj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    complexLeftEigProj Q B i = (Q * B) i 0 :=
  rfl

private lemma complexInfiniteControllabilityGramian_conj {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hsumm : Summable (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᴴ)) :
    complexInfiniteControllabilityGramian (Q * A * P) (Q * B) =
      Q * complexInfiniteControllabilityGramian A B * Qᴴ := by
  have hpow : ∀ k : ℕ, (Q * A * P) ^ k = Q * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [hQP]
    | succ k ih =>
      calc (Q * A * P) ^ (k + 1)
          = (Q * A * P) ^ k * (Q * A * P) := pow_succ _ k
        _ = (Q * A ^ k * P) * (Q * A * P) := by rw [ih]
        _ = Q * A ^ k * (P * Q) * A * P := by simp only [Matrix.mul_assoc]
        _ = Q * A ^ (k + 1) * P := by rw [hPQ]; simp [pow_succ, Matrix.mul_assoc]
  have hterm : ∀ k : ℕ,
      ((Q * A * P) ^ k * (Q * B)) * ((Q * A * P) ^ k * (Q * B))ᴴ =
        Q * ((A ^ k * B) * (A ^ k * B)ᴴ) * Qᴴ := by
    intro k
    have hPB : P * (Q * B) = B := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    have hL : (Q * A * P) ^ k * (Q * B) = Q * (A ^ k * B) := by
      rw [hpow k, Matrix.mul_assoc, Matrix.mul_assoc, hPB]
    rw [hL, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Q * M * Qᴴ) :=
    (continuous_id.mul continuous_const).comp (continuous_const.mul continuous_id)
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.mulRight ℂ Qᴴ ∘ₗ LinearMap.mulLeft ℂ Q
  have hmap := (hsumm.hasSum).map f hcont
  have hmap' :
      HasSum (fun k : ℕ ↦ ((Q * A * P) ^ k * (Q * B)) * ((Q * A * P) ^ k * (Q * B))ᴴ)
        (Q * complexInfiniteControllabilityGramian A B * Qᴴ) := by
    refine hmap.congr_fun fun k ↦ ?_
    exact hterm k
  rw [complexInfiniteControllabilityGramian_def]
  exact hmap'.tsum_eq

private lemma summable_of_conj_complex_diagonal {n : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin 1) ℂ)
    {lam : Fin n → ℂ} (hlam : ∀ i : Fin n, ‖lam i‖ < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam) :
    Summable (fun k : ℕ ↦ (A ^ k * B) * (A ^ k * B)ᴴ) := by
  have hA_eq : A = P * Matrix.diagonal lam * Q := by
    calc A = (P * Q) * A * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Q * A * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal lam * Q := by rw [hdiag]
  have hpow : ∀ k : ℕ, A ^ k = P * (Matrix.diagonal lam) ^ k * Q := by
    intro k
    rw [hA_eq]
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
  have hQB : Q * B = Matrix.replicateCol (Fin 1) (complexLeftEigProj Q B) := by
    ext i j; fin_cases j; rfl
  have hterm : ∀ k : ℕ,
      (A ^ k * B) * (A ^ k * B)ᴴ =
        P * (((Matrix.diagonal lam) ^ k *
            Matrix.replicateCol (Fin 1) (complexLeftEigProj Q B)) *
          ((Matrix.diagonal lam) ^ k *
            Matrix.replicateCol (Fin 1) (complexLeftEigProj Q B))ᴴ) * Pᴴ := by
    intro k
    have hL : A ^ k * B =
        P * ((Matrix.diagonal lam) ^ k *
          Matrix.replicateCol (Fin 1) (complexLeftEigProj Q B)) := by
      rw [hpow k, Matrix.mul_assoc, Matrix.mul_assoc, hQB]
    rw [hL, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ P * M * Pᴴ) :=
    (continuous_id.mul continuous_const).comp (continuous_const.mul continuous_id)
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.mulRight ℂ Pᴴ ∘ₗ LinearMap.mulLeft ℂ P
  have hmap := ((summable_complex_diagonal_terms hlam (complexLeftEigProj Q B)).hasSum).map f hcont
  refine (hmap.congr_fun fun k ↦ ?_).summable
  exact hterm k

/-- **Repaired Theorem 3 (Complex Determinant)** (Eq. (27)):
for a single-input system $\Sigma(A, B)$ diagonalized over $\mathbb{C}$ via
$Q A P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with $P Q = Q P = I$ and $\|\lambda_i\| < 1$,
$$\det G_\infty^{\mathbb{C}} = \|\det P\|^2
\left[\prod_{1 \le i < j \le n}
  \frac{\|\lambda_j - \lambda_i\|^2}{\|1 - \lambda_i \overline{\lambda_j}\|^2}\right]
\prod_{i=1}^n \frac{\|q_i B\|^2}{1 - \|\lambda_i\|^2}.$$ -/
theorem theorem3_complex_det_infiniteControllabilityGramian {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ)
    {lam : Fin n → ℂ} (hlam : ∀ i : Fin n, ‖lam i‖ < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hdiag : Q * A * P = Matrix.diagonal lam) :
    (complexInfiniteControllabilityGramian A B).det =
      (((‖P.det‖ ^ 2 * (complexEllipsoidShapeFactor lam) ^ 2 *
        ∏ i : Fin n,
          (complexDirectionalSizeFactor lam (complexLeftEigProj Q B) i) ^ 2 : ℝ)) : ℂ) := by
  have hsumm := summable_of_conj_complex_diagonal B hlam hPQ hQP hdiag
  have hconj := complexInfiniteControllabilityGramian_conj A P Q B hPQ hQP hsumm
  have hQB : Q * B = Matrix.replicateCol (Fin 1) (complexLeftEigProj Q B) := by
    ext i j; fin_cases j; rfl
  rw [hdiag, hQB] at hconj
  have hdet := congrArg Matrix.det hconj
  rw [det_complexInfiniteControllabilityGramian_diagonal hlam (complexLeftEigProj Q B),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hdetPQ : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hQP_det : (Q.det * star Q.det) * (P.det * star P.det) = 1 := by
    calc (Q.det * star Q.det) * (P.det * star P.det)
        = (P.det * Q.det) * star (P.det * Q.det) := by simp [mul_comm, mul_left_comm, mul_assoc]
      _ = 1 := by rw [hdetPQ, star_one, mul_one]
  have hPP_norm : P.det * star P.det = ((‖P.det‖ ^ 2 : ℝ) : ℂ) := by
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc (complexInfiniteControllabilityGramian A B).det
      = (P.det * star P.det) *
          (Q.det * (complexInfiniteControllabilityGramian A B).det * star Q.det) := by
          have h1 : (P.det * star P.det) * (Q.det * star Q.det) = 1 := by
            simpa [mul_comm] using hQP_det
          calc (complexInfiniteControllabilityGramian A B).det
              = ((P.det * star P.det) * (Q.det * star Q.det)) *
                  (complexInfiniteControllabilityGramian A B).det := by rw [h1, one_mul]
            _ = (P.det * star P.det) *
                  (Q.det * (complexInfiniteControllabilityGramian A B).det * star Q.det) := by ring
    _ = ((‖P.det‖ ^ 2 : ℝ) : ℂ) *
          (((complexEllipsoidShapeFactor lam) ^ 2 *
            ∏ i : Fin n,
              (complexDirectionalSizeFactor lam
                (complexLeftEigProj Q B) i) ^ 2 : ℝ) : ℂ) := by
          rw [hPP_norm, hdet]
    _ = (((‖P.det‖ ^ 2 * (complexEllipsoidShapeFactor lam) ^ 2 *
          ∏ i : Fin n,
            (complexDirectionalSizeFactor lam
              (complexLeftEigProj Q B) i) ^ 2 : ℝ)) : ℂ) := by
          push_cast
          ring

/-- Embedding a real Schur-stable system $(A, B)$ into $\mathbb{C}$ identifies
`complexInfiniteControllabilityGramian (A.map Complex.ofReal) (B.map Complex.ofReal)` with
`(infiniteControllabilityGramian A B).map Complex.ofReal`. -/
theorem complexInfiniteControllabilityGramian_ofReal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin 1) ℝ) :
    complexInfiniteControllabilityGramian (A.map Complex.ofReal) (B.map Complex.ofReal) =
      (infiniteControllabilityGramian A B).map Complex.ofReal := by
  have hsum := hasSum_infiniteControllabilityGramian hA B
  let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }
  have hcont : Continuous f := by
    change Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map Complex.ofReal)
    fun_prop
  have hmap := hsum.map f hcont
  have hpow : ∀ k : ℕ, (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero =>
      ext a b
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext a b
      simp [Matrix.mul_apply]
  have hterm : ∀ k : ℕ,
      f ((A ^ k * B) * (A ^ k * B)ᵀ) =
        ((A.map Complex.ofReal) ^ k * B.map Complex.ofReal) *
          ((A.map Complex.ofReal) ^ k * B.map Complex.ofReal)ᴴ := by
    intro k
    rw [hpow k]
    ext i j
    simp [f, Matrix.mul_apply, Matrix.map_apply, -Matrix.transpose_pow, Matrix.transpose_apply,
      Complex.conj_ofReal]
  have hmap' :
      HasSum
        (fun k : ℕ ↦
          ((A.map Complex.ofReal) ^ k * B.map Complex.ofReal) *
            ((A.map Complex.ofReal) ^ k * B.map Complex.ofReal)ᴴ)
        ((infiniteControllabilityGramian A B).map Complex.ofReal) := by
    refine hmap.congr_fun fun k ↦ ?_
    exact (hterm k).symm
  rw [complexInfiniteControllabilityGramian_def]
  exact hmap'.tsum_eq

/-- **Repaired Theorem 3 for Real Systems with Complex Eigenvalues** (Eqs. (27)–(28)): for a real
Schur-stable system $(A, B)$ whose complexification diagonalizes as
$Q A_{\mathbb{C}} P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with $\|\lambda_i\| < 1$,
1. $\det G_\infty = \|\det P\|^2 (F_1^{\mathbb{C}})^2 \prod_{i=1}^n (F_{2, i}^{\mathbb{C}})^2$,
2. $\mathrm{vol}(E_\infty) = H_n \|\det P\| F_1^{\mathbb{C}}
   \prod_{i=1}^n F_{2, i}^{\mathbb{C}}$. -/
theorem theorem3_real_system_complex_eigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchurStable A) (B : Matrix (Fin n) (Fin 1) ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hlam : ∀ i : Fin n, ‖lam i‖ < 1)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hdiag : Q * A.map Complex.ofReal * P = Matrix.diagonal lam)
    (hG : (infiniteControllabilityGramian A B).PosSemidef) :
    (infiniteControllabilityGramian A B).det =
        ‖P.det‖ ^ 2 * (complexEllipsoidShapeFactor lam) ^ 2 *
          ∏ i : Fin n,
            (complexDirectionalSizeFactor lam (complexLeftEigProj Q (B.map Complex.ofReal)) i) ^ 2 ∧
      MeasureTheory.volume.real
          (controllabilityEllipsoid (infiniteControllabilityGramian A B) hG) =
        hypersphereVolumeCoeff n * ‖P.det‖ * complexEllipsoidShapeFactor lam *
          ∏ i : Fin n,
            complexDirectionalSizeFactor lam (complexLeftEigProj Q (B.map Complex.ofReal)) i := by
  have hC := complexInfiniteControllabilityGramian_ofReal hA B
  have hdetC := congrArg Matrix.det hC
  have hmap_det :
      ((infiniteControllabilityGramian A B).map Complex.ofReal).det =
        ((infiniteControllabilityGramian A B).det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) _).symm
  rw [theorem3_complex_det_infiniteControllabilityGramian
    (A.map Complex.ofReal) P Q (B.map Complex.ofReal) hlam hPQ hQP hdiag,
    hmap_det] at hdetC
  have hdet_real :
      (infiniteControllabilityGramian A B).det =
        ‖P.det‖ ^ 2 * (complexEllipsoidShapeFactor lam) ^ 2 *
          ∏ i : Fin n,
            (complexDirectionalSizeFactor lam
              (complexLeftEigProj Q (B.map Complex.ofReal)) i) ^ 2 :=
    Complex.ofReal_injective hdetC.symm
  have hF1_nonneg : 0 ≤ complexEllipsoidShapeFactor lam := by
    rw [complexEllipsoidShapeFactor_def]
    exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by
      rw [complexSectionShapeFactor2D_def]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF2_nonneg :
      0 ≤ ∏ i : Fin n,
        complexDirectionalSizeFactor lam (complexLeftEigProj Q (B.map Complex.ofReal)) i := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    rw [complexDirectionalSizeFactor_def]
    exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hdet_real, ?_⟩
  rw [volume_controllabilityEllipsoid, hdet_real,
    Finset.prod_pow, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq hF1_nonneg, Real.sqrt_sq hF2_nonneg]
  ring

end TheoremThree

/-! ### 3. Counterexample to literal Eq. (27) -/

section Counterexample

/-- **Counterexample to literal Eq. (27)**: for the real Schur-stable controllable system
$$A = \begin{bmatrix} 0 & -1/2 \\ 1/2 & 0 \end{bmatrix}, \qquad
B = \begin{bmatrix} 1 \\ 0 \end{bmatrix},$$
whose eigenvalues are $\lambda_0 = i/2$ and $\lambda_1 = -i/2$ with eigenvectors
$P = \begin{bmatrix} 1 & 1 \\ -i & i \end{bmatrix}$ and
$Q = P^{-1} = \begin{bmatrix} 1/2 & i/2 \\ 1/2 & -i/2 \end{bmatrix}$:
1. $A$ is Schur stable (`IsSchurStable A`) and $(A, B)$ is controllable,
2. $Q A_{\mathbb{C}} P = \mathrm{diag}(i/2, -i/2)$ with $\|\lambda_j\| = 1/2 < 1$,
3. The true Gramian determinant is $\det G_\infty = 64/225$,
4. The literal un-conjugated expression `paperComplexDetFormula` evaluates to $64/81 \ne 64/225$. -/
theorem complex_eigenvalue_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(1 / 2 : ℝ); 1 / 2, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let lam : Fin 2 → ℂ := ![Complex.I / 2, -Complex.I / 2]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -Complex.I, Complex.I]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, Complex.I / 2; 1 / 2, -Complex.I / 2]
    IsSchurStable A ∧
      (∀ i : Fin 2, ‖lam i‖ < 1) ∧
      P * Q = 1 ∧
      Q * P = 1 ∧
      Q * A.map Complex.ofReal * P = Matrix.diagonal lam ∧
      (infiniteControllabilityGramian A B).det = 64 / 225 ∧
      paperComplexDetFormula lam (complexLeftEigProj Q (B.map Complex.ofReal)) P.det = 64 / 81 ∧
      ((infiniteControllabilityGramian A B).det : ℂ) ≠
        paperComplexDetFormula lam (complexLeftEigProj Q (B.map Complex.ofReal)) P.det := by
  intro A B lam P Q
  have hA2 : A ^ 2 = (-(1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA_stable : IsSchurStable A := by
    rw [isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ Metric.tendsto_atTop.mpr ?_
    intro eps heps
    have hpow_even :
        ∀ m : ℕ, A ^ (2 * m) = ((-(1 / 4 : ℝ)) ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, ih, hA2, smul_mul_assoc, mul_smul_comm, mul_one,
          smul_smul, pow_succ]
    have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) eps heps
    refine ⟨2 * M + 2, fun k hk ↦ ?_⟩
    have hm : M ≤ k / 2 := by omega
    have hbound := hM (k / 2) hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbound
    rw [Real.dist_eq, Matrix.zero_apply, sub_zero]
    have hentry_le : |(A ^ k) i j| ≤ (1 / 4 : ℝ) ^ (k / 2) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2m : (2 * m) / 2 = m := by omega
        rw [← two_mul, hpow_even m, h2m, Matrix.smul_apply, smul_eq_mul, abs_mul,
          abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        fin_cases i <;> fin_cases j <;> simp
      · have h2m1 : (2 * m + 1) / 2 = m := by omega
        rw [pow_succ, hpow_even m, h2m1, smul_mul_assoc, Matrix.one_mul, Matrix.smul_apply,
          smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    linarith
  have hlam : ∀ i : Fin 2, ‖lam i‖ < 1 := by
    intro i
    fin_cases i <;> simp [lam, Complex.norm_I] <;> norm_num
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiag : Q * A.map Complex.ofReal * P = Matrix.diagonal lam := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, P, Q, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hG_exact : infiniteControllabilityGramian A B = !![16 / 15, 0; 0, 4 / 15] := by
    have hlyap := infiniteControllabilityGramian_lyapunov hA_stable B
    have h00 := congr_fun (congr_fun hlyap 0) 0
    have h01 := congr_fun (congr_fun hlyap 0) 1
    have h10 := congr_fun (congr_fun hlyap 1) 0
    have h11 := congr_fun (congr_fun hlyap 1) 1
    norm_num [A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hdet_true : (infiniteControllabilityGramian A B).det = 64 / 225 := by
    rw [hG_exact, Matrix.det_fin_two]
    norm_num
  have hpaper :
      paperComplexDetFormula lam (complexLeftEigProj Q (B.map Complex.ofReal)) P.det = 64 / 81 := by
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := rfl
    have hPdet : P.det = 2 * Complex.I := by
      rw [Matrix.det_fin_two]
      simp [P]
      ring
    have hq0 : complexLeftEigProj Q (B.map Complex.ofReal) 0 = 1 / 2 := by
      simp [complexLeftEigProj_def, Q, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hq1 : complexLeftEigProj Q (B.map Complex.ofReal) 1 = 1 / 2 := by
      simp [complexLeftEigProj_def, Q, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [paperComplexDetFormula_def]
    simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.Ioi_zero_eq_map, hIoi1,
      Finset.prod_map, Finset.prod_empty, mul_one]
    change (P.det * ((lam 1 - lam 0) / (1 - lam 0 * lam 1))) ^ 2 *
        ((complexLeftEigProj Q (B.map Complex.ofReal) 0) ^ 2 / ((1 - ‖lam 0‖ ^ 2 : ℝ) : ℂ) *
          ((complexLeftEigProj Q (B.map Complex.ofReal) 1) ^ 2 / ((1 - ‖lam 1‖ ^ 2 : ℝ) : ℂ))) =
      64 / 81
    have hn0 : ‖lam 0‖ = 1 / 2 := by simp [lam, Complex.norm_I]
    have hn1 : ‖lam 1‖ = 1 / 2 := by simp [lam, Complex.norm_I]
    rw [hPdet, hq0, hq1, hn0, hn1]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  refine ⟨hA_stable, hlam, hPQ, hQP, hdiag, hdet_true, hpaper, ?_⟩
  rw [hdet_true, hpaper]
  norm_num

end Counterexample

/-! ### 4. Conjugate complex eigenvalue pair section shape factor (Eq. (31)) -/

section ConjugatePair

/-- Exact Hermitian 2D section shape factor for a conjugate complex eigenvalue pair
$(\lambda_i, \lambda_j) = (\lambda_i, \overline{\lambda_i})$ with $\mathrm{Im}(\lambda_i) \ge 0$
(repairing Eq. (31)):
$$F_{1, i, j}^{\mathbb{C}} = \frac{2 \, \mathrm{Im}(\lambda_i)}
{\sqrt{(1 - \|\lambda_i\|^2)^2 + 4 \, (\mathrm{Im}(\lambda_i))^2}}.$$
(The paper's un-conjugated expression $\frac{2 \, \mathrm{Im}(\lambda_i)}{1 - \|\lambda_i\|^2}$
in Eq. (31) omits the term $4 \, (\mathrm{Im}(\lambda_i))^2$ inside the square root because it
used $1 - \lambda_i \overline{\lambda_i}$ in place of $1 - \lambda_i^2$.) -/
theorem complexSectionShapeFactor2D_conj {n : ℕ} (lam : Fin n → ℂ) (i j : Fin n)
    (hconj : lam j = star (lam i)) (him : 0 ≤ (lam i).im) :
    complexSectionShapeFactor2D lam i j =
      2 * (lam i).im / Real.sqrt ((1 - ‖lam i‖ ^ 2) ^ 2 + 4 * (lam i).im ^ 2) := by
  rw [complexSectionShapeFactor2D_def, hconj, star_star]
  have hnum : ‖star (lam i) - lam i‖ = 2 * (lam i).im := by
    have hdiff : star (lam i) - lam i = ((-2 * (lam i).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hden :
      ‖1 - lam i * lam i‖ = Real.sqrt ((1 - ‖lam i‖ ^ 2) ^ 2 + 4 * (lam i).im ^ 2) := by
    have hsq_eq :
        ‖1 - lam i * lam i‖ ^ 2 = (1 - ‖lam i‖ ^ 2) ^ 2 + 4 * (lam i).im ^ 2 := by
      have hid :
          ((‖1 - lam i * lam i‖ ^ 2 : ℝ) : ℂ) =
            (((1 - ‖lam i‖ ^ 2) ^ 2 + 4 * (lam i).im ^ 2 : ℝ) : ℂ) := by
        have hre_im : ‖lam i‖ ^ 2 = (lam i).re ^ 2 + (lam i).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        have hsplit : lam i = ((lam i).re : ℂ) + ((lam i).im : ℂ) * Complex.I :=
          (Complex.re_add_im (lam i)).symm
        have hstar : star (lam i) = ((lam i).re : ℂ) - ((lam i).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        calc ((‖1 - lam i * lam i‖ ^ 2 : ℝ) : ℂ)
            = (1 - lam i * lam i) * star (1 - lam i * lam i) := by
                simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_pow]
          _ = (1 - lam i * lam i) * (1 - star (lam i) * star (lam i)) := by
                simp only [star_sub, star_one, star_mul']
          _ = (((1 - ‖lam i‖ ^ 2) ^ 2 + 4 * (lam i).im ^ 2 : ℝ) : ℂ) := by
                rw [hre_im, hstar, hsplit]
                push_cast
                ring_nf
                simp [Complex.I_sq]
                ring
      exact Complex.ofReal_injective hid
    rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnum, hden]

/-- Exact Hermitian shape factor for the complex conjugate eigenvalue family
$\lambda = (4/5 + a i, 4/5 - a i)$ with $0 \le a$ (Eq. (32)):
$$F_1^{\mathbb{C}} = \frac{2 a}{\sqrt{(9/25 - a^2)^2 + 4 a^2}}.$$ -/
theorem section4_complex_pair_shapeFactor {a : ℝ} (ha0 : 0 ≤ a) :
    complexEllipsoidShapeFactor ![(4 / 5 : ℂ) + a * Complex.I, (4 / 5 : ℂ) - a * Complex.I] =
      2 * a / Real.sqrt ((9 / 25 - a ^ 2) ^ 2 + 4 * a ^ 2) := by
  let lam : Fin 2 → ℂ := ![(4 / 5 : ℂ) + a * Complex.I, (4 / 5 : ℂ) - a * Complex.I]
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := rfl
  have hnorm_sq : ‖lam 0‖ ^ 2 = 16 / 25 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [lam]
    ring
  have hconj : lam 1 = star (lam 0) := by
    apply Complex.ext <;> simp [lam]
  have him : (lam 0).im = a := by simp [lam]
  have hF : complexEllipsoidShapeFactor lam = complexSectionShapeFactor2D lam 0 1 := by
    rw [complexEllipsoidShapeFactor_def]
    simp [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, hIoi1]
  rw [hF, complexSectionShapeFactor2D_conj lam 0 1 hconj (him ▸ ha0), him, hnorm_sq]
  ring_nf

/-- Strict monotonicity of the Hermitian shape factor $F_1^{\mathbb{C}}(4/5 \pm a i)$ with
respect to the imaginary part $a \in (0, 3/5)$ (Section 4, Eq. (32)). -/
theorem section4_complex_pair_strictMono {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < 3 / 5) :
    complexEllipsoidShapeFactor ![(4 / 5 : ℂ) + a₁ * Complex.I, (4 / 5 : ℂ) - a₁ * Complex.I] <
      complexEllipsoidShapeFactor
        ![(4 / 5 : ℂ) + a₂ * Complex.I, (4 / 5 : ℂ) - a₂ * Complex.I] := by
  have ha₂_pos : 0 < a₂ := lt_trans ha₁ ha₁₂
  rw [section4_complex_pair_shapeFactor ha₁.le,
    section4_complex_pair_shapeFactor ha₂_pos.le]
  have hs₁ : 0 < Real.sqrt ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs₂ : 0 < Real.sqrt ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hs₁ hs₂]
  have hsq :
      (2 * a₁ * Real.sqrt ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2)) ^ 2 <
        (2 * a₂ * Real.sqrt ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2)) ^ 2 := by
    have hsq1 :
        (Real.sqrt ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2)) ^ 2 =
          (9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 :
        (Real.sqrt ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2)) ^ 2 =
          (9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hlhs :
        (2 * a₁ * Real.sqrt ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2)) ^ 2 =
          (2 * a₁) ^ 2 * ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2) := by
      rw [mul_pow, hsq2]
    have hrhs :
        (2 * a₂ * Real.sqrt ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2)) ^ 2 =
          (2 * a₂) ^ 2 * ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2) := by
      rw [mul_pow, hsq1]
    rw [hlhs, hrhs]
    have hid :
        (2 * a₂) ^ 2 * ((9 / 25 - a₁ ^ 2) ^ 2 + 4 * a₁ ^ 2) -
          (2 * a₁) ^ 2 * ((9 / 25 - a₂ ^ 2) ^ 2 + 4 * a₂ ^ 2) =
        4 * (a₂ ^ 2 - a₁ ^ 2) * ((9 / 25) ^ 2 - a₁ ^ 2 * a₂ ^ 2) := by ring
    have ha1_sq : a₁ ^ 2 < 9 / 25 := by nlinarith
    have ha2_sq : a₂ ^ 2 < 9 / 25 := by nlinarith
    have ha12_sq : a₁ ^ 2 < a₂ ^ 2 := by nlinarith
    have hprod_sq : a₁ ^ 2 * a₂ ^ 2 < (9 / 25) ^ 2 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    nlinarith [sub_pos.mpr ha12_sq, sub_pos.mpr hprod_sq]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * a₁) hs₂.le,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * a₂) hs₁.le]

end ConjugatePair

end Papers.arxiv_2004_05528
