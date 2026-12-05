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

public import Papers.arxiv_2004_05528.Deconstruction

/-!
# Numerical Experiment Verification (Section 5, Example 1)

This module formalizes Section 5 (Example 1, Eqs. (33)–(34), and Table 1) of `arXiv:2004.05528v1`
(`paper02v2.tex`), verifying the analytical formulas on the $3 \times 3$ companion system:
$$A_0 = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0.432 & -1.74 & 2.3 \end{bmatrix}, \qquad
B_0 = \begin{bmatrix} 0 \\ 0 \\ 1 \end{bmatrix}, \qquad
\lambda = (0.6, 0.8, 0.9) = (3/5, 4/5, 9/10).$$

Specifically, we prove:

1. **Exact Vandermonde diagonalization (`example1_diagonalization`)**:
   $Q_0 A_0 P_0 = \mathrm{diag}(3/5, 4/5, 9/10)$ with $P_0 Q_0 = Q_0 P_0 = I$, $\det P_0 = 3/500$,
   and left-eigenvector projections $(q_0 B_0, q_1 B_0, q_2 B_0) = (50/3, -50, 100/3)$.
2. **Exact shape factors (`example1_shape_factors`, Table 1)**:
   $F_{1, 1, 2} = 5/13 \approx 0.3846$, $F_{1, 1, 3} = 15/23 \approx 0.6522$,
   $F_{1, 2, 3} = 5/14 \approx 0.3571$, and $F_1 = 375/4186 \approx 0.0896$.
3. **Exact determinant, volume, and unit-eigenvector directional size factors
   (`example1_exact_gramian_det_and_volume`)**:
   $\det G_\infty(A_0, B_0) = 3814697265625 / 749090979$,
   $\mathrm{vol}(E_\infty(A_0, B_0)) = \frac{4\pi}{3} \sqrt{3814697265625 / 749090979}$, and
   exact Euclidean-normalized directional size factors
   $(\frac{5}{6}\sqrt{931}, \frac{10}{3}\sqrt{1281}, \frac{10}{3}\sqrt{24661/19})$.
4. **Rounded diagonal benchmark system (`example1_rounded_diagonal_system`, Eq. (34), Table 1)**:
   for $(\hat{A}, \hat{b}) = (\mathrm{diag}(0.6, 0.8, 0.9), [2.034, 7.158, 5.235]^{\mathrm{T}})$,
   $F_{2, 1} = 1017/400 = 2.5425$, $F_{2, 2} = 1193/100 = 11.9300$,
   $F_{2, 3} = \frac{1047}{20\sqrt{19}} \approx 12.0099$, and
   $\mathrm{vol}(\hat{E}_\infty) = \frac{1270305207 \pi}{6697600 \sqrt{19}} \approx 136.6979$.

## Main declarations

* `example1A`, `example1B`, `example1Lam`, `example1VandermondeP`, `example1VandermondeQ`,
  `example1RoundedB`
* `example1_diagonalization`, `example1_shape_factors`,
  `example1_exact_gramian_det_and_volume`, `example1_rounded_diagonal_system`

## Source correspondence

* `paper02v2.tex` (`arXiv:2004.05528v1`):
  - Example 1, Eq. (33) -> `example1A`, `example1B`, `example1_diagonalization`,
    `example1_exact_gramian_det_and_volume`
  - Eq. (34), Table 1 -> `example1RoundedB`, `example1_shape_factors`,
    `example1_rounded_diagonal_system`

## Formalization notes

* In Eq. (34) and Table 1, the reported input vector $\hat{b} = [2.034, 7.158, 5.235]^{\mathrm{T}}$
  is $1/10$ of the rounded unit-eigenvector projections
  $(\|p_i\|_2 |q_i B_0|) \approx (20.3415, 71.5821, 52.3460)$ of $(A_0, B_0)$. Both the exact
  unscaled values for $(A_0, B_0)$ (`example1_exact_gramian_det_and_volume`) and the exact
  rational/radical values for the stated $(\hat{A}, \hat{b})$
  (`example1_rounded_diagonal_system`) are verified below.
-/

public section

namespace Papers.arxiv_2004_05528

open scoped Matrix

/-! ### 1. Matrices and parameters for Example 1 -/

section ExampleData

/-- Companion state matrix $A_0$ in Eq. (33). -/
@[expose] noncomputable def example1A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 54 / 125, -87 / 50, 23 / 10]

/-- Single-input vector $B_0 = [0, 0, 1]^{\mathrm{T}}$ in Eq. (33). -/
@[expose] def example1B : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0; 0; 1]

/-- Eigenvalue tuple $\lambda = (3/5, 4/5, 9/10) = (0.6, 0.8, 0.9)$ of $A_0$. -/
@[expose] noncomputable def example1Lam : Fin 3 → ℝ :=
  ![3 / 5, 4 / 5, 9 / 10]

/-- Vandermonde right-eigenvector matrix $P_0$ of $A_0$. -/
@[expose] noncomputable def example1VandermondeP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 3 / 5, 4 / 5, 9 / 10; 9 / 25, 16 / 25, 81 / 100]

/-- Exact inverse $Q_0 = P_0^{-1}$ whose rows are the left eigenvectors of $A_0$. -/
@[expose] noncomputable def example1VandermondeQ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![12, -85 / 3, 50 / 3; -27, 75, -50; 16, -140 / 3, 100 / 3]

/-- Diagonal-form input vector $\hat{b} = [2.034, 7.158, 5.235]^{\mathrm{T}}$ in Eq. (34). -/
@[expose] noncomputable def example1RoundedB : Fin 3 → ℝ :=
  ![1017 / 500, 3579 / 500, 1047 / 200]

end ExampleData

/-! ### 2. Diagonalization and exact analytical verification -/

section Verification

/-- Exact Vandermonde diagonalization of $(A_0, B_0)$ in Example 1:
$P_0 Q_0 = Q_0 P_0 = I$, $Q_0 A_0 P_0 = \mathrm{diag}(3/5, 4/5, 9/10)$, $\det P_0 = 3/500$, and
$(q_0 B_0, q_1 B_0, q_2 B_0) = (50/3, -50, 100/3)$. -/
theorem example1_diagonalization :
    (∀ i : Fin 3, -1 < example1Lam i ∧ example1Lam i < 1) ∧
      example1VandermondeP * example1VandermondeQ = 1 ∧
      example1VandermondeQ * example1VandermondeP = 1 ∧
      example1VandermondeQ * example1A * example1VandermondeP = Matrix.diagonal example1Lam ∧
      example1VandermondeP.det = 3 / 500 ∧
      leftEigProj example1VandermondeQ example1B = ![50 / 3, -50, 100 / 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [example1Lam] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1VandermondeP, example1VandermondeQ, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1VandermondeP, example1VandermondeQ, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1VandermondeP, example1VandermondeQ, example1A, example1Lam,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [example1VandermondeP]
    norm_num
  · ext i
    fin_cases i <;>
      simp [leftEigProj_def, example1VandermondeQ, example1B, Matrix.mul_apply,
        Fin.sum_univ_three]

/-- Exact 2D section shape factors and global shape factor $F_1$ for Example 1 (Table 1):
$F_{1, 1, 2} = 5/13$, $F_{1, 1, 3} = 15/23$, $F_{1, 2, 3} = 5/14$, and $F_1 = 375/4186$. -/
theorem example1_shape_factors :
    sectionShapeFactor2D example1Lam 0 1 = 5 / 13 ∧
      sectionShapeFactor2D example1Lam 0 2 = 15 / 23 ∧
      sectionShapeFactor2D example1Lam 1 2 = 5 / 14 ∧
      ellipsoidShapeFactor example1Lam = 375 / 4186 := by
  have h01 : sectionShapeFactor2D example1Lam 0 1 = 5 / 13 := by
    rw [sectionShapeFactor2D_def]
    simp only [example1Lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h02 : sectionShapeFactor2D example1Lam 0 2 = 15 / 23 := by
    rw [sectionShapeFactor2D_def]
    simp only [example1Lam, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have h12 : sectionShapeFactor2D example1Lam 1 2 = 5 / 14 := by
    rw [sectionShapeFactor2D_def]
    simp only [example1Lam, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have hF1 : ellipsoidShapeFactor example1Lam = 375 / 4186 := by
    have hIoi2 : Finset.Ioi (2 : Fin 3) = ∅ := rfl
    have hIoi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hIoi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    rw [ellipsoidShapeFactor_eq_prod_sectionShapeFactor2D, Fin.prod_univ_three,
      hIoi0, hIoi1, hIoi2]
    simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton, Finset.prod_empty, mul_one, h01, h02, h12]
    norm_num
  exact ⟨h01, h02, h12, hF1⟩

/-- Exact determinant, ellipsoid volume, and Euclidean-normalized directional size factors for
$(A_0, B_0)$ in Example 1:
1. $\det G_\infty(A_0, B_0) = 3814697265625 / 749090979$,
2. $\mathrm{vol}(E_\infty(A_0, B_0)) = \frac{4\pi}{3} \sqrt{3814697265625 / 749090979}$,
3. Unit-eigenvector directional size factors
   $(\frac{5}{6}\sqrt{931}, \frac{10}{3}\sqrt{1281}, \frac{10}{3}\sqrt{24661/19})$. -/
theorem example1_exact_gramian_det_and_volume
    (hG : (infiniteControllabilityGramian example1A example1B).PosSemidef) :
    (infiniteControllabilityGramian example1A example1B).det =
        3814697265625 / 749090979 ∧
      MeasureTheory.volume.real
          (controllabilityEllipsoid
            (infiniteControllabilityGramian example1A example1B) hG) =
        (4 / 3 * Real.pi) * Real.sqrt (3814697265625 / 749090979) ∧
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 0 =
        5 / 6 * Real.sqrt 931 ∧
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 1 =
        10 / 3 * Real.sqrt 1281 ∧
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 2 =
        10 / 3 * Real.sqrt (24661 / 19) := by
  obtain ⟨hlam, hPQ, hQP, hdiag, hdetP, hqB⟩ := example1_diagonalization
  have hpick : realPickDetFactor example1Lam = 244140625 / 1331717296 := by
    have hIoi2 : Finset.Ioi (2 : Fin 3) = ∅ := rfl
    have hIoi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hIoi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    rw [theorem1_pickDeterminant example1Lam hlam, Fin.prod_univ_three, Fin.prod_univ_three,
      hIoi0, hIoi1, hIoi2]
    simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton, Finset.prod_empty, mul_one, example1Lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have hdetG :
      (infiniteControllabilityGramian example1A example1B).det =
        3814697265625 / 749090979 := by
    rw [theorem2_det_infiniteControllabilityGramian example1A example1VandermondeP
      example1VandermondeQ example1B hlam hPQ hQP hdiag, hpick, hdetP, hqB, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have hvolG :
      MeasureTheory.volume.real
          (controllabilityEllipsoid
            (infiniteControllabilityGramian example1A example1B) hG) =
        (4 / 3 * Real.pi) * Real.sqrt (3814697265625 / 749090979) := by
    rw [volume_controllabilityEllipsoid, hdetG, hypersphereVolumeCoeff_three]
  have hn0 : ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r 0)‖ =
      Real.sqrt (931 / 625) := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, example1VandermondeP, Real.norm_eq_abs]
    norm_num
  have hn1 : ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r 1)‖ =
      Real.sqrt (1281 / 625) := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, example1VandermondeP, Real.norm_eq_abs]
    norm_num
  have hn2 : ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r 2)‖ =
      Real.sqrt (24661 / 10000) := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, example1VandermondeP, Real.norm_eq_abs]
    norm_num
  have hF2_0 :
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 0 =
        5 / 6 * Real.sqrt 931 := by
    rw [directionalSizeFactor_def, hn0, hqB]
    simp only [example1Lam, Matrix.cons_val_zero]
    have hsqrt931 : Real.sqrt (931 / 625) = Real.sqrt 931 / 25 := by
      rw [Real.sqrt_div (by norm_num), show (625 : ℝ) = 25 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsqrt16 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt931, hsqrt16, abs_of_pos (by positivity)]
    ring
  have hF2_1 :
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 1 =
        10 / 3 * Real.sqrt 1281 := by
    rw [directionalSizeFactor_def, hn1, hqB]
    simp only [example1Lam, Nat.ofNat_nonneg, Real.sqrt_div, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, abs_neg, abs_mul,
      Nat.abs_ofNat]
    have hsqrt625 : Real.sqrt 625 = 25 := by
      rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt9 : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt625, hsqrt9, abs_of_pos (by positivity)]
    ring
  have hF2_2 :
      directionalSizeFactor example1Lam
          (fun i : Fin 3 ↦
            ‖WithLp.toLp 2 (fun r : Fin 3 ↦ example1VandermondeP r i)‖ *
              leftEigProj example1VandermondeQ example1B i) 2 =
        10 / 3 * Real.sqrt (24661 / 19) := by
    rw [directionalSizeFactor_def, hn2, hqB]
    simp only [example1Lam, Nat.ofNat_nonneg, Real.sqrt_div, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Matrix.cons_val, abs_mul]
    have hsqrt10000 : Real.sqrt 10000 = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_den : Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) = Real.sqrt 19 / 10 := by
      rw [show (1 - (9 / 10 : ℝ) ^ 2) = 19 / 100 by norm_num, Real.sqrt_div (by norm_num),
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt10000, hsqrt_den, abs_of_pos (by positivity)]
    have h19 : Real.sqrt 19 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h19]
    norm_num
  exact ⟨hdetG, hvolG, hF2_0, hF2_1, hF2_2⟩

/-- Exact evaluation of the rounded diagonal system $(\hat{A}, \hat{b})$ in Eq. (34) and Table 1:
1. $F_{2, 1} = 1017/400 = 2.5425$,
2. $F_{2, 2} = 1193/100 = 11.9300$,
3. $F_{2, 3} = \frac{1047}{20 \sqrt{19}}$,
4. $\mathrm{vol}(\hat{E}_\infty) = \frac{1270305207 \pi}{6697600 \sqrt{19}}$. -/
theorem example1_rounded_diagonal_system
    (hG : (infiniteControllabilityGramian
      (Matrix.diagonal example1Lam) (Matrix.replicateCol (Fin 1) example1RoundedB)).PosSemidef) :
    directionalSizeFactor example1Lam example1RoundedB 0 = 1017 / 400 ∧
      directionalSizeFactor example1Lam example1RoundedB 1 = 1193 / 100 ∧
      directionalSizeFactor example1Lam example1RoundedB 2 = 1047 / (20 * Real.sqrt 19) ∧
      MeasureTheory.volume.real
          (controllabilityEllipsoid
            (infiniteControllabilityGramian
              (Matrix.diagonal example1Lam) (Matrix.replicateCol (Fin 1) example1RoundedB)) hG) =
        1270305207 * Real.pi / (6697600 * Real.sqrt 19) := by
  have hlam : ∀ i : Fin 3, -1 < example1Lam i ∧ example1Lam i < 1 :=
    example1_diagonalization.1
  have hF2_0 : directionalSizeFactor example1Lam example1RoundedB 0 = 1017 / 400 := by
    rw [directionalSizeFactor_def]
    simp only [example1Lam, example1RoundedB, Matrix.cons_val_zero]
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hF2_1 : directionalSizeFactor example1Lam example1RoundedB 1 = 1193 / 100 := by
    rw [directionalSizeFactor_def]
    simp only [example1Lam, example1RoundedB, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hF2_2 :
      directionalSizeFactor example1Lam example1RoundedB 2 = 1047 / (20 * Real.sqrt 19) := by
    rw [directionalSizeFactor_def]
    simp only [example1Lam, example1RoundedB, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hsqrt_den : Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) = Real.sqrt 19 / 10 := by
      rw [show (1 - (9 / 10 : ℝ) ^ 2) = 19 / 100 by norm_num, Real.sqrt_div (by norm_num),
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_den, abs_of_pos (by norm_num)]
    have h19 : Real.sqrt 19 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h19]
    norm_num
  have hvol :
      MeasureTheory.volume.real
          (controllabilityEllipsoid
            (infiniteControllabilityGramian
              (Matrix.diagonal example1Lam) (Matrix.replicateCol (Fin 1) example1RoundedB)) hG) =
        1270305207 * Real.pi / (6697600 * Real.sqrt 19) := by
    rw [volume_infiniteControllabilityEllipsoid_diagonal hlam example1RoundedB hG,
      hypersphereVolumeCoeff_three, example1_shape_factors.2.2.2,
      Fin.prod_univ_three, hF2_0, hF2_1, hF2_2]
    have h19 : Real.sqrt 19 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h19]
    ring
  exact ⟨hF2_0, hF2_1, hF2_2, hvol⟩

end Verification

end Papers.arxiv_2004_05528
