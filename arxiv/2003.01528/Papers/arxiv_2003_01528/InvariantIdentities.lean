module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_01528.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bordered Hessian Identities for the $\mathcal{S}_8$ Power-Sum Invariants

Formalizes Proposition 2.2 (`action.tex:106-125`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under
standard Lean axioms.

## Main declarations

- `partialDeriv_phiInv`, `secondPartialDeriv_phiInv_two`: first partial derivatives of $\Phi_k$
  and the constant anti-diagonal Hessian $H(\Phi_2) = 2 R_7$.
- `det_borderedHessian_phiInv_two`, `det_borderedHessian_phiInv`: closed-form evaluation of
  $\det BH(\Phi_2, G, J)(u)$ and $\det BH(\Phi_2, \Phi_a, \Phi_b)(u)$ for all $a, b \ge 1$.
- `invariantG4`, `invariantG5`, `invariantG6`, `invariantG7`, `invariantG8`: the bordered Hessian
  determinants $G_4, \dots, G_8$ of Proposition 2.2.
- `phiInv_four_eq`, `phiInv_five_eq`, `phiInv_six_eq`, `phiInv_six_alt_eq`, `phiInv_seven_eq`,
  `phiInv_eight_eq`, `prop_PhiInG`: algebraic expressions for $\Phi_4, \dots, \Phi_8$ in terms
  of $\Phi_2, \Phi_3$ and bordered Hessians.
- `erratum_prop_PhiInG_six`: explicit counterexample at $u = e_3$ to the printed formula for
  $\Phi_6$ with $G_6 = \det BH(\Phi_2, \Phi_4, \Phi_4)$ in `action.tex:112, 120`.

## Source correspondence

- `action.tex:106-125`: `invariantG4`–`invariantG8`, `phiInv_four_eq`–`phiInv_eight_eq`,
  `prop_PhiInG`.

## Formalization Notes

- `action.tex:112, 120`: defines $G_6 = \det BH(\Phi_2, \Phi_4, \Phi_4)$ and prints
  $\Phi_6 = \frac{1}{960}(120 \Phi_2 \Phi_4 + G_6)$. In fact, $\det BH(\Phi_2, \Phi_4, \Phi_4) =
  1024 \Phi_6 - 128 \Phi_3^2$ (`phiInv_six_eq`), whereas $\det BH(\Phi_2, \Phi_3, \Phi_5) =
  960 \Phi_6 - 120 \Phi_2 \Phi_4$ (`phiInv_six_alt_eq`). At $u = e_3$, $\Phi_6(e_3) = 1/64$
  while $\frac{1}{960}(120 \Phi_2(e_3) \Phi_4(e_3) + G_6(e_3)) = 31/960$
  (`erratum_prop_PhiInG_six`).
-/

namespace Papers.arxiv_2003_01528

public section

/-- First partial derivative of $\Phi_k(u) = \sum_{m=0}^7 (\overline{H^T} u)_m^k$ with respect to
$u_i$. -/
theorem partialDeriv_phiInv (k : ℕ) (i : Fin 7) (u : Fin 7 → ℂ) :
    partialDeriv (phiInv k) i u =
      ∑ m : Fin 8, (k : ℂ) * (matrixH.conjTranspose.mulVec u m) ^ (k - 1) *
        matrixH.conjTranspose m i := by
  let L : Fin 8 → (Fin 7 → ℂ) →L[ℂ] ℂ := fun m ↦
    ∑ r : Fin 7, matrixH.conjTranspose m r •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) r
  have hL_apply : ∀ m (v : Fin 7 → ℂ), L m v = matrixH.conjTranspose.mulVec v m := by
    intro m v
    simp [L, Matrix.mulVec, dotProduct]
  have hL_single : ∀ m, L m (Pi.single i 1) = matrixH.conjTranspose m i := by
    intro m
    simp [L, Pi.single_apply]
  have hfun : phiInv k = ∑ m : Fin 8, fun v : Fin 7 → ℂ ↦ (L m v) ^ k := by
    ext v
    simp [phiInv_apply, powerSum8_apply, hL_apply]
  have hdiff : ∀ m ∈ Finset.univ, DifferentiableAt ℂ (fun v : Fin 7 → ℂ ↦ (L m v) ^ k) u :=
    fun m _ ↦ ((L m).differentiable u).pow k
  rw [partialDeriv_apply, hfun, fderiv_sum hdiff, sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hf : HasFDerivAt (fun v : Fin 7 → ℂ ↦ (L m v) ^ k)
      ((k • (L m u) ^ (k - 1)) • L m) u :=
    ((L m).hasFDerivAt (x := u)).pow k
  rw [hf.fderiv, smul_apply, smul_eq_mul, nsmul_eq_mul, hL_apply, hL_single]

private theorem conjTranspose_rev_eq (n : Fin 8) (i : Fin 7) :
    matrixH.conjTranspose n i.rev = star (matrixH.conjTranspose n i) := by
  have hconj : (matrixH.map star) i n = (revId7 * matrixH) i n :=
    congr_arg (fun M : Matrix (Fin 7) (Fin 8) ℂ ↦ M i n) conj_matrixH_eq
  simp only [Matrix.map_apply, Matrix.mul_apply, revId7_apply] at hconj
  rw [Finset.sum_eq_single i.rev] at hconj
  · simp only [↓reduceIte, one_mul] at hconj
    simp only [Matrix.conjTranspose_apply, ← hconj, star_star]
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

/-- The $7 \times 7$ Hessian matrix of $\Phi_2$ is constant and equal to $2 R_7$. -/
theorem secondPartialDeriv_phiInv_two (i j : Fin 7) (u : Fin 7 → ℂ) :
    secondPartialDeriv (phiInv 2) i j u = if i.rev = j then 2 else 0 := by
  let L : Fin 8 → (Fin 7 → ℂ) →L[ℂ] ℂ := fun m ↦
    ∑ r : Fin 7, matrixH.conjTranspose m r •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) r
  have hL_apply : ∀ m (v : Fin 7 → ℂ), L m v = matrixH.conjTranspose.mulVec v m := by
    intro m v
    simp [L, Matrix.mulVec, dotProduct]
  have hL_single : ∀ m, L m (Pi.single j 1) = matrixH.conjTranspose m j := by
    intro m
    simp [L, Pi.single_apply]
  have hfun : partialDeriv (phiInv 2) i =
      ∑ m : Fin 8, fun v : Fin 7 → ℂ ↦ (2 * matrixH.conjTranspose m i) * L m v := by
    ext v
    rw [partialDeriv_phiInv]
    simp only [Finset.sum_apply, hL_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    norm_num
    ring
  have hdiff : ∀ m ∈ Finset.univ,
      DifferentiableAt ℂ (fun v : Fin 7 → ℂ ↦ (2 * matrixH.conjTranspose m i) * L m v) u :=
    fun m _ ↦ ((L m).differentiable u).const_mul _
  rw [secondPartialDeriv_apply, hfun, partialDeriv_apply, fderiv_sum hdiff, sum_apply]
  have hterm : ∀ m : Fin 8,
      (fderiv ℂ (fun v : Fin 7 → ℂ ↦ (2 * matrixH.conjTranspose m i) * L m v) u)
        (Pi.single j 1) =
      2 * (matrixH.conjTranspose m j * matrixH.conjTranspose m i) := by
    intro m
    rw [fderiv_const_mul ((L m).differentiable u) _, smul_apply, smul_eq_mul, (L m).fderiv,
      hL_single]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∑ m : Fin 8, matrixH.conjTranspose m j * matrixH.conjTranspose m i =
      (matrixH * matrixH.conjTranspose) i.rev j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := congr_arg star (conjTranspose_rev_eq m i)
    rw [star_star, Matrix.conjTranspose_apply, star_star] at hm
    rw [Matrix.conjTranspose_apply, ← hm, mul_comm]
  rw [hinner, matrixH_mul_conjTranspose, Matrix.one_apply]
  split_ifs <;> norm_num

private theorem det_two_revId7 :
    (Matrix.of fun i j : Fin 7 ↦ if i.rev = j then (2 : ℂ) else 0).det = -128 := by
  let A : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun i j : Fin 7 ↦ if i.rev = j then (2 : ℂ) else 0
  let perm : Equiv.Perm (Fin 7) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  change A.det = -128
  rw [Matrix.det_apply, Finset.sum_eq_single perm]
  · have hsign : Equiv.Perm.sign perm = -1 := by decide
    have hprod : (∏ i : Fin 7, A (perm i) i) = 128 := by
      simp only [Fin.prod_univ_seven, A, Matrix.of_apply, perm, Equiv.coe_fn_mk, Fin.rev_rev,
        ↓reduceIte]
      norm_num
    rw [hsign, hprod]
    norm_num
  · intro σ _ hσ
    have hex : ∃ i : Fin 7, (perm i) ≠ σ i := by
      by_contra hall
      push Not at hall
      apply hσ
      ext i
      exact congr_arg Fin.val (hall i).symm
    rcases hex with ⟨i, hi⟩
    have hzero : A (σ i) i = 0 := by
      simp only [A, Matrix.of_apply]
      split_ifs with h
      · have hrev : i.rev = σ i := by conv_lhs => rw [← h, Fin.rev_rev]
        exact False.elim (hi hrev)
      · rfl
    have hprod0 : (∏ j : Fin 7, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0, smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Determinant of any bordered Hessian with top-left block $H(\Phi_2)$:
$\det BH(\Phi_2, G, J)(u) = 64 \sum_{i=0}^6 \frac{\partial J}{\partial u_i}
\frac{\partial G}{\partial u_{6-i}}$. -/
theorem det_borderedHessian_phiInv_two (G J : (Fin 7 → ℂ) → ℂ) (u : Fin 7 → ℂ) :
    (borderedHessian (phiInv 2) G J u).det =
      64 * ∑ i : Fin 7, partialDeriv J i u * partialDeriv G i.rev u := by
  let B := borderedHessian (phiInv 2) G J u
  let U : Matrix (Fin 8) (Fin 8) ℂ :=
    Matrix.of fun a b ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
        (fun i ↦ Fin.lastCases (-(1 / 2 : ℂ) * partialDeriv G i.rev u)
          (fun j ↦ if i = j then 1 else 0) b) a
  have hU_tri : U.IsUpperTriangular := by
    intro a b hab
    simp only [U, Matrix.of_apply]
    revert a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) <;> intro b <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
      intro hab
    · exact absurd rfl (ne_of_lt hab)
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact absurd (Fin.castSucc_lt_last i) (lt_asymm hab)
    · simp only [Fin.lastCases_castSucc]
      split_ifs with hij
      · subst hij; exact absurd rfl (ne_of_lt hab)
      · rfl
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ a : Fin 8, U a a = 1 := by
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simp only [U, Matrix.of_apply, Fin.lastCases_last]
      · simp only [U, Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte]
    simp [hdiag]
  have hBU_lastCol : ∀ i : Fin 7, (B * U) (Fin.castSucc i) (Fin.last 7) = 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [B, U, borderedHessian_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, secondPartialDeriv_phiInv_two]
    rw [Finset.sum_eq_single i.rev]
    · simp only [↓reduceIte, Fin.rev_rev, mul_one]
      ring
    · intro k _ hk
      simp [hk.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  have hBU_corner : (B * U) (Fin.last 7) (Fin.last 7) =
      -(1 / 2 : ℂ) * ∑ i : Fin 7, partialDeriv J i u * partialDeriv G i.rev u := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [B, U, borderedHessian_apply, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hBU_sub : (B * U).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j : Fin 7 ↦ if i.rev = j then (2 : ℂ) else 0 := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [B, U, borderedHessian_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, secondPartialDeriv_phiInv_two, mul_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  have hBU_det : (B * U).det =
      64 * ∑ i : Fin 7, partialDeriv J i u * partialDeriv G i.rev u := by
    rw [Matrix.det_succ_column (B * U) (Fin.last 7), Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin 7,
        (-1 : ℂ) ^ ((Fin.castSucc i : Fin 8).1 + (Fin.last 7 : Fin 8).1) *
          (B * U) (Fin.castSucc i) (Fin.last 7) *
          ((B * U).submatrix (Fin.castSucc i).succAbove (Fin.last 7).succAbove).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hBU_lastCol i]; ring
    rw [hzero, zero_add]
    have hsucc : (Fin.last 7 : Fin 8).succAbove = Fin.castSucc := Fin.succAbove_last
    simp only [Fin.val_last, hsucc, hBU_corner, hBU_sub, det_two_revId7]
    have hsign : (-1 : ℂ) ^ (7 + 7) = 1 := by norm_num
    rw [hsign]
    ring
  calc B.det = B.det * U.det := by rw [hU_det, mul_one]
    _ = (B * U).det := (Matrix.det_mul B U).symm
    _ = 64 * ∑ i : Fin 7, partialDeriv J i u * partialDeriv G i.rev u := hBU_det

/-- Master bordered Hessian identity for power-sum invariants (`action.tex:106-125`):
for all integers $a, b \ge 1$,
$\det BH(\Phi_2, \Phi_a, \Phi_b)(u) = 64 a b \, \Phi_{a+b-2}(u) - 8 a b \, \Phi_{a-1}(u)
\Phi_{b-1}(u)$. -/
theorem det_borderedHessian_phiInv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (u : Fin 7 → ℂ) :
    (borderedHessian (phiInv 2) (phiInv a) (phiInv b) u).det =
      64 * (a : ℂ) * (b : ℂ) * phiInv (a + b - 2) u -
        8 * (a : ℂ) * (b : ℂ) * phiInv (a - 1) u * phiInv (b - 1) u := by
  rw [det_borderedHessian_phiInv_two]
  simp_rw [partialDeriv_phiInv]
  set x : Fin 8 → ℂ := matrixH.conjTranspose.mulVec u
  have hsum : ∑ i : Fin 7,
      (∑ m : Fin 8, (b : ℂ) * x m ^ (b - 1) * matrixH.conjTranspose m i) *
      (∑ n : Fin 8, (a : ℂ) * x n ^ (a - 1) * matrixH.conjTranspose n i.rev) =
      (a : ℂ) * (b : ℂ) * ∑ m : Fin 8, ∑ n : Fin 8,
        x m ^ (b - 1) * x n ^ (a - 1) *
          (∑ i : Fin 7, matrixH.conjTranspose m i * matrixH.conjTranspose n i.rev) := by
    have hL : ∑ i : Fin 7,
        (∑ m : Fin 8, (b : ℂ) * x m ^ (b - 1) * matrixH.conjTranspose m i) *
        (∑ n : Fin 8, (a : ℂ) * x n ^ (a - 1) * matrixH.conjTranspose n i.rev) =
        ∑ i : Fin 7, ∑ m : Fin 8, ∑ n : Fin 8,
          ((b : ℂ) * x m ^ (b - 1) * matrixH.conjTranspose m i) *
            ((a : ℂ) * x n ^ (a - 1) * matrixH.conjTranspose n i.rev) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hL, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hproj : ∀ m n : Fin 8,
      ∑ i : Fin 7, matrixH.conjTranspose m i * matrixH.conjTranspose n i.rev =
        if m = n then (7 / 8 : ℂ) else (-1 / 8 : ℂ) := by
    intro m n
    have h2 : ∑ i : Fin 7, matrixH.conjTranspose m i * matrixH.conjTranspose n i.rev =
        (matrixH.conjTranspose * matrixH) m n := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [conjTranspose_rev_eq]
      simp [Matrix.conjTranspose_apply]
    rw [h2, conjTranspose_mul_matrixH_apply]
  have hdouble : ∑ m : Fin 8, ∑ n : Fin 8,
      x m ^ (b - 1) * x n ^ (a - 1) *
        (if m = n then (7 / 8 : ℂ) else (-1 / 8 : ℂ)) =
      ∑ m : Fin 8, x m ^ (a + b - 2) -
        (1 / 8 : ℂ) * (∑ n : Fin 8, x n ^ (a - 1)) * (∑ m : Fin 8, x m ^ (b - 1)) := by
    have hsplit : ∀ m n : Fin 8,
        x m ^ (b - 1) * x n ^ (a - 1) *
          (if m = n then (7 / 8 : ℂ) else (-1 / 8 : ℂ)) =
        (if m = n then x m ^ (a + b - 2) else 0) -
          (1 / 8 : ℂ) * (x n ^ (a - 1) * x m ^ (b - 1)) := by
      intro m n
      split_ifs with hmn
      · subst hmn
        have hexp : a + b - 2 = (a - 1) + (b - 1) := by omega
        rw [hexp, pow_add]
        ring
      · ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum]
  simp_rw [hproj, hdouble]
  simp only [phiInv_apply, powerSum8_apply]
  change 64 * ((a : ℂ) * (b : ℂ) * _) = _
  ring

/-- The bordered Hessian determinant $G_4 = \det BH(\Phi_2, \Phi_3, \Phi_3)$ (`action.tex:110`). -/
noncomputable def invariantG4 (u : Fin 7 → ℂ) : ℂ :=
  (borderedHessian (phiInv 2) (phiInv 3) (phiInv 3) u).det

theorem invariantG4_def (u : Fin 7 → ℂ) :
    invariantG4 u = (borderedHessian (phiInv 2) (phiInv 3) (phiInv 3) u).det := by
  unfold invariantG4; rfl

/-- The bordered Hessian determinant $G_5 = \det BH(\Phi_2, \Phi_3, \Phi_4)$ (`action.tex:111`). -/
noncomputable def invariantG5 (u : Fin 7 → ℂ) : ℂ :=
  (borderedHessian (phiInv 2) (phiInv 3) (phiInv 4) u).det

theorem invariantG5_def (u : Fin 7 → ℂ) :
    invariantG5 u = (borderedHessian (phiInv 2) (phiInv 3) (phiInv 4) u).det := by
  unfold invariantG5; rfl

/-- The bordered Hessian determinant $G_6 = \det BH(\Phi_2, \Phi_4, \Phi_4)$ (`action.tex:112`). -/
noncomputable def invariantG6 (u : Fin 7 → ℂ) : ℂ :=
  (borderedHessian (phiInv 2) (phiInv 4) (phiInv 4) u).det

theorem invariantG6_def (u : Fin 7 → ℂ) :
    invariantG6 u = (borderedHessian (phiInv 2) (phiInv 4) (phiInv 4) u).det := by
  unfold invariantG6; rfl

/-- The bordered Hessian determinant $G_7 = \det BH(\Phi_2, \Phi_4, \Phi_5)$ (`action.tex:113`). -/
noncomputable def invariantG7 (u : Fin 7 → ℂ) : ℂ :=
  (borderedHessian (phiInv 2) (phiInv 4) (phiInv 5) u).det

theorem invariantG7_def (u : Fin 7 → ℂ) :
    invariantG7 u = (borderedHessian (phiInv 2) (phiInv 4) (phiInv 5) u).det := by
  unfold invariantG7; rfl

/-- The bordered Hessian determinant $G_8 = \det BH(\Phi_2, \Phi_5, \Phi_5)$ (`action.tex:114`). -/
noncomputable def invariantG8 (u : Fin 7 → ℂ) : ℂ :=
  (borderedHessian (phiInv 2) (phiInv 5) (phiInv 5) u).det

theorem invariantG8_def (u : Fin 7 → ℂ) :
    invariantG8 u = (borderedHessian (phiInv 2) (phiInv 5) (phiInv 5) u).det := by
  unfold invariantG8; rfl

/-- Degree-$4$ generator identity $\Phi_4 = \frac{1}{576}(72 \Phi_2^2 + G_4)$ (`action.tex:118`). -/
theorem phiInv_four_eq (u : Fin 7 → ℂ) :
    phiInv 4 u = (1 / 576 : ℂ) * (72 * phiInv 2 u ^ 2 + invariantG4 u) := by
  have h := det_borderedHessian_phiInv 3 3 (by decide) (by decide) u
  change invariantG4 u = _ at h
  rw [h]
  norm_num
  ring

/-- Degree-$5$ generator identity $\Phi_5 = \frac{1}{768}(96 \Phi_2 \Phi_3 + G_5)$
(`action.tex:119`). -/
theorem phiInv_five_eq (u : Fin 7 → ℂ) :
    phiInv 5 u = (1 / 768 : ℂ) * (96 * phiInv 2 u * phiInv 3 u + invariantG5 u) := by
  have h := det_borderedHessian_phiInv 3 4 (by decide) (by decide) u
  change invariantG5 u = _ at h
  rw [h]
  norm_num
  ring

/-- Corrected degree-$6$ generator identity $\Phi_6 = \frac{1}{1024}(128 \Phi_3^2 + G_6)$ for
$G_6 = \det BH(\Phi_2, \Phi_4, \Phi_4)$ (`action.tex:112, 120`). -/
theorem phiInv_six_eq (u : Fin 7 → ℂ) :
    phiInv 6 u = (1 / 1024 : ℂ) * (128 * phiInv 3 u ^ 2 + invariantG6 u) := by
  have h := det_borderedHessian_phiInv 4 4 (by decide) (by decide) u
  change invariantG6 u = _ at h
  rw [h]
  norm_num
  ring

/-- Alternative degree-$6$ identity $\Phi_6 = \frac{1}{960}(120 \Phi_2 \Phi_4 +
\det BH(\Phi_2, \Phi_3, \Phi_5))$ (`action.tex:120`). -/
theorem phiInv_six_alt_eq (u : Fin 7 → ℂ) :
    phiInv 6 u = (1 / 960 : ℂ) * (120 * phiInv 2 u * phiInv 4 u +
      (borderedHessian (phiInv 2) (phiInv 3) (phiInv 5) u).det) := by
  have h := det_borderedHessian_phiInv 3 5 (by decide) (by decide) u
  rw [h]
  norm_num
  ring

/-- Degree-$7$ generator identity $\Phi_7 = \frac{1}{1280}(160 \Phi_3 \Phi_4 + G_7)$
(`action.tex:121`). -/
theorem phiInv_seven_eq (u : Fin 7 → ℂ) :
    phiInv 7 u = (1 / 1280 : ℂ) * (160 * phiInv 3 u * phiInv 4 u + invariantG7 u) := by
  have h := det_borderedHessian_phiInv 4 5 (by decide) (by decide) u
  change invariantG7 u = _ at h
  rw [h]
  norm_num
  ring

/-- Degree-$8$ generator identity $\Phi_8 = \frac{1}{1600}(200 \Phi_4^2 + G_8)$
(`action.tex:122`). -/
theorem phiInv_eight_eq (u : Fin 7 → ℂ) :
    phiInv 8 u = (1 / 1600 : ℂ) * (200 * phiInv 4 u ^ 2 + invariantG8 u) := by
  have h := det_borderedHessian_phiInv 5 5 (by decide) (by decide) u
  change invariantG8 u = _ at h
  rw [h]
  norm_num
  ring

/-- Combined statement of Proposition 2.2 (`action.tex:106-125`). -/
theorem prop_PhiInG (u : Fin 7 → ℂ) :
    phiInv 4 u = (1 / 576 : ℂ) * (72 * phiInv 2 u ^ 2 + invariantG4 u) ∧
    phiInv 5 u = (1 / 768 : ℂ) * (96 * phiInv 2 u * phiInv 3 u + invariantG5 u) ∧
    phiInv 6 u = (1 / 1024 : ℂ) * (128 * phiInv 3 u ^ 2 + invariantG6 u) ∧
    phiInv 7 u = (1 / 1280 : ℂ) * (160 * phiInv 3 u * phiInv 4 u + invariantG7 u) ∧
    phiInv 8 u = (1 / 1600 : ℂ) * (200 * phiInv 4 u ^ 2 + invariantG8 u) :=
  ⟨phiInv_four_eq u, phiInv_five_eq u, phiInv_six_eq u, phiInv_seven_eq u, phiInv_eight_eq u⟩

private theorem conjTranspose_mulVec_single3_sq (m : Fin 8) :
    (matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 2 = 1 / 8 := by
  have hentry : matrixH.conjTranspose.mulVec (Pi.single 3 1) m =
      (1 / (2 * Real.sqrt 2 : ℂ)) * star (omega8 ^ (4 * m.1)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, matrixH_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      star_mul]
    have hreal : star (1 / (2 * Real.sqrt 2 : ℂ)) = 1 / (2 * Real.sqrt 2 : ℂ) := by
      have hr : (1 / (2 * Real.sqrt 2 : ℂ)) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hr, Complex.star_def, Complex.conj_ofReal]
    rw [hreal, mul_comm]
    rfl
  rw [hentry]
  have hpow4 : star (omega8 ^ (4 * m.1)) ^ 2 = 1 := by
    rw [← star_pow, ← pow_mul]
    have hexp : 4 * m.1 * 2 = 8 * m.1 := by ring
    rw [hexp, pow_mul, omega8_pow_eight, one_pow, star_one]
  have hsq2 : (2 * Real.sqrt 2 : ℂ) ^ 2 = 8 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination 4 * hs
  calc ((1 / (2 * Real.sqrt 2 : ℂ)) * star (omega8 ^ (4 * m.1))) ^ 2
      = (1 / ((2 * Real.sqrt 2 : ℂ) ^ 2)) * star (omega8 ^ (4 * m.1)) ^ 2 := by ring
    _ = 1 / 8 := by rw [hsq2, hpow4, mul_one]

/-- Explicit counterexample at $u = e_3$ showing that the printed formula
$\Phi_6 = \frac{1}{960}(120 \Phi_2 \Phi_4 + G_6)$ in `action.tex:112, 120` fails when
$G_6 = \det BH(\Phi_2, \Phi_4, \Phi_4)$. -/
theorem erratum_prop_PhiInG_six :
    phiInv 6 (Pi.single 3 1) ≠
      (1 / 960 : ℂ) * (120 * phiInv 2 (Pi.single 3 1) * phiInv 4 (Pi.single 3 1) +
        invariantG6 (Pi.single 3 1)) := by
  have h2 : phiInv 2 (Pi.single 3 1) = 1 := by
    simp only [phiInv_apply, powerSum8_apply, conjTranspose_mulVec_single3_sq]
    norm_num
  have h3 : phiInv 3 (Pi.single 3 1) = 0 := by
    rw [phiInv_three_eq]
    simp
  have h4 : phiInv 4 (Pi.single 3 1) = 1 / 8 := by
    have hpow : ∀ m : Fin 8,
        (matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 4 = (1 / 8) ^ 2 := by
      intro m
      calc (matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 4
          = ((matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 2) ^ 2 := by ring
        _ = (1 / 8) ^ 2 := by rw [conjTranspose_mulVec_single3_sq]
    simp only [phiInv_apply, powerSum8_apply, hpow]
    norm_num
  have hp6 : phiInv 6 (Pi.single 3 1) = 1 / 64 := by
    have hpow : ∀ m : Fin 8,
        (matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 6 = (1 / 8) ^ 3 := by
      intro m
      calc (matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 6
          = ((matrixH.conjTranspose.mulVec (Pi.single 3 1) m) ^ 2) ^ 3 := by ring
        _ = (1 / 8) ^ 3 := by rw [conjTranspose_mulVec_single3_sq]
    simp only [phiInv_apply, powerSum8_apply, hpow]
    norm_num
  have hg6 : invariantG6 (Pi.single 3 1) = 16 := by
    have h6 := phiInv_six_eq (Pi.single 3 1)
    rw [hp6, h3] at h6
    linear_combination -1024 * h6
  rw [hp6, h2, h4, hg6]
  norm_num

end

end Papers.arxiv_2003_01528
