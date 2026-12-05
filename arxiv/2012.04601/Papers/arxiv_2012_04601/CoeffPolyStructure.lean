module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Thorne, "$\sigma$-Stable Matrices",
   arXiv:2012.04601, https://arxiv.org/abs/2012.04601v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04601.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Coefficient-Polynomial Structure and Diagonal Dominance for $\sigma$-Stable Matrices

Structural properties of the coefficient polynomials $p_i(\sigma)$ of the characteristic polynomial
of $M_\sigma = M - (1 - \sigma) D$ (`arXiv:2012.04601`, lines 70–83) and Gershgorin diagonal
dominance for large $\sigma$:

1. **Principal-minor expansion of $p_i(\sigma)$**: `charpolyCoeffPoly_eq_sum_minors` expresses
   $p_i(\sigma)$ ($i \le n$) as $(-1)^{n - i}$ times the sum of $(n - i) \times (n - i)$ principal
   minors of $M_X$ over $\mathbb{R}[X]$.
2. **Degree bound**: `charpolyCoeffPoly_natDegree_le` proves
   `(charpolyCoeffPoly M i).natDegree ≤ Fintype.card ι - i`.
3. **Vanishing of the $(n - i - 1)$-th term**: `charpolyCoeffPoly_coeff_sub_one_eq_zero` proves
   that for every $i < \mathrm{card}\,\iota$, the coefficient of $\sigma^{n - i - 1}$ in
   $p_i(\sigma)$ is identically `0` (because no non-identity permutation fixes $n - i - 1$ of
   $n - i$ indices).
4. **Top-degree ($\sigma^{n - i}$) coefficient and elementary symmetric positivity**:
   `charpolyCoeffPoly_coeff_top` identifies the coefficient of $\sigma^{n - i}$ in $p_i(\sigma)$
   as the $(n - i)$-th elementary symmetric sum of $(-M_{k,k})$, and
   `forall_diag_neg_iff_coeff_top_pos` proves that all these top coefficients for $i < n$ are
   strictly positive if and only if every diagonal entry satisfies $M_{k,k} < 0$.
5. **Diagonal-dominance Hurwitz stability for large $\sigma$**:
   `isComplexHurwitzStable_diagScale_of_diag_neg_of_gt` and
   `isHurwitzStable_diagScale_of_diag_neg_of_gt` show that when $M_{k,k} < 0$ for all $k$,
   $M_\sigma$ is Hurwitz stable whenever $\mathrm{Re}(\sigma)$ exceeds
   $\max_k \mathrm{offDiagRowSum}(M, k) / (-M_{k,k})$.

## Main declarations

* `Papers.arxiv_2012_04601.charpolyCoeffPoly_eq_sum_minors`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_natDegree_le`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_coeff_sub_one_eq_zero`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_coeff_top`
* `Papers.arxiv_2012_04601.forall_diag_neg_iff_coeff_top_pos`
* `Papers.arxiv_2012_04601.isComplexHurwitzStable_diagScale_of_diag_neg_of_gt`
* `Papers.arxiv_2012_04601.isHurwitzStable_diagScale_of_diag_neg_of_gt`

## Source correspondence

* `main.tex` (lines 72–82): `charpolyCoeffPoly_eq_sum_minors`,
  `charpolyCoeffPoly_natDegree_le`, `charpolyCoeffPoly_coeff_sub_one_eq_zero`,
  `charpolyCoeffPoly_coeff_top`.
* `main.tex` (line 82, citing Gerschgorin [1]):
  `forall_diag_neg_iff_coeff_top_pos`,
  `isComplexHurwitzStable_diagScale_of_diag_neg_of_gt`,
  `isHurwitzStable_diagScale_of_diag_neg_of_gt`.

## Formalization Notes

* Line 82 parenthetically states that the $(n - i)$-th term of $p_i$ is "never" absent;
  `charpolyCoeffPoly_coeff_top` gives its exact value as the $(n - i)$-th elementary symmetric sum
  of $(-M_{k,k})$, which vanishes whenever those symmetric sums vanish (see
  `README.md#formalization-notes`).
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2012_04601

/-! ### 1. Principal-Minor Expansion and Degree Structure of $p_i(\sigma)$ -/

section SubmatrixHelpers

variable {ι : Type*} [DecidableEq ι]

private noncomputable def scaledPolySubmatrix (M : Matrix ι ι ℝ) (s : Finset ι) :
    Matrix s s ℝ[X] :=
  (diagScale (M.map Polynomial.C) Polynomial.X).submatrix
    (Subtype.val : s → ι) (Subtype.val : s → ι)

private lemma scaledPolySubmatrix_apply (M : Matrix ι ι ℝ) (s : Finset ι) (a b : s) :
    scaledPolySubmatrix M s a b =
      if a = b then Polynomial.X * Polynomial.C (M a.1 a.1)
      else Polynomial.C (M a.1 b.1) := by
  dsimp [scaledPolySubmatrix]
  by_cases hab : a = b
  · subst hab
    simp
  · have hval : (a : ι) ≠ (b : ι) := Subtype.coe_ne_coe.mpr hab
    simp [hab, hval]

private lemma natDegree_scaledPolySubmatrix_prod_le (M : Matrix ι ι ℝ) (s : Finset ι)
    (π : Equiv.Perm s) :
    (∏ a : s, scaledPolySubmatrix M s (π a) a).natDegree ≤
      (Finset.univ.filter fun a : s ↦ π a = a).card := by
  refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [scaledPolySubmatrix_apply]
  split_ifs with h
  · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · simp

private lemma prod_scaledPolySubmatrix_one (M : Matrix ι ι ℝ) (s : Finset ι) :
    (∏ a : s, scaledPolySubmatrix M s ((1 : Equiv.Perm s) a) a) =
      Polynomial.X ^ s.card * Polynomial.C (∏ k ∈ s, M k k) := by
  have hterm : ∀ a : s,
      scaledPolySubmatrix M s ((1 : Equiv.Perm s) a) a =
        Polynomial.X * Polynomial.C (M a.1 a.1) := fun a ↦ by
    simp [scaledPolySubmatrix_apply]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← map_prod]
  rw [Finset.prod_coe_sort s (fun k ↦ M k k)]

private lemma det_scaledPolySubmatrix_natDegree_le (M : Matrix ι ι ℝ) (s : Finset ι) :
    (scaledPolySubmatrix M s).det.natDegree ≤ s.card := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun π _ ↦ ?_
  rw [← Polynomial.C_eq_intCast]
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_C, zero_add]
  refine le_trans (natDegree_scaledPolySubmatrix_prod_le M s π) ?_
  simpa using Finset.card_le_univ (Finset.univ.filter fun a : s ↦ π a = a)

private lemma det_scaledPolySubmatrix_coeff_sub_one (M : Matrix ι ι ℝ) (s : Finset ι)
    (hs : 1 ≤ s.card) :
    (scaledPolySubmatrix M s).det.coeff (s.card - 1) = 0 := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  by_cases hπ : π = 1
  · subst hπ
    rw [prod_scaledPolySubmatrix_one, mul_comm (Polynomial.X ^ s.card),
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    have hne : s.card ≠ s.card - 1 := by omega
    simp [hne]
  · have hlt_fix : (Finset.univ.filter fun a : s ↦ π a = a).card < Fintype.card s - 1 :=
      Equiv.Perm.fixed_point_card_lt_of_ne_one hπ
    rw [Fintype.card_coe] at hlt_fix
    have hlt_deg : (∏ a : s, scaledPolySubmatrix M s (π a) a).natDegree < s.card - 1 :=
      lt_of_le_of_lt (natDegree_scaledPolySubmatrix_prod_le M s π) hlt_fix
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg, mul_zero]

private lemma det_scaledPolySubmatrix_coeff_card (M : Matrix ι ι ℝ) (s : Finset ι) :
    (scaledPolySubmatrix M s).det.coeff s.card = ∏ k ∈ s, M k k := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (1 : Equiv.Perm s)]
  · rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, prod_scaledPolySubmatrix_one,
      mul_comm (Polynomial.X ^ s.card), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial]
    simp
  · intro π _ hπ
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    have hlt_fix : (Finset.univ.filter fun a : s ↦ π a = a).card < Fintype.card s - 1 :=
      Equiv.Perm.fixed_point_card_lt_of_ne_one hπ
    rw [Fintype.card_coe] at hlt_fix
    have hlt_deg : (∏ a : s, scaledPolySubmatrix M s (π a) a).natDegree < s.card := by
      have hle := natDegree_scaledPolySubmatrix_prod_le M s π
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end SubmatrixHelpers

section CoeffPolyExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Principal-minor expansion of the coefficient polynomial $p_i(\sigma)$ for $i \le n$:
$p_i = (-1)^{n - i} \sum_{|s| = n - i} \det((M_X)_{s,s})$. -/
theorem charpolyCoeffPoly_eq_sum_minors (M : Matrix ι ι ℝ) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    charpolyCoeffPoly M i =
      (-1 : ℝ[X]) ^ (Fintype.card ι - i) *
        ∑ s ∈ Finset.univ.powersetCard (Fintype.card ι - i),
          ((diagScale (M.map Polynomial.C) Polynomial.X).submatrix
            (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  have hk : Fintype.card ι - i ≤ Fintype.card ι := Nat.sub_le _ _
  have hsub : Fintype.card ι - (Fintype.card ι - i) = i := Nat.sub_sub_self hi
  rw [charpolyCoeffPoly_def]
  conv_lhs => rw [← hsub]
  exact Matrix.charpoly_coeff_eq_sum_minors (diagScale (M.map Polynomial.C) Polynomial.X) _ hk

/-- Each coefficient polynomial $p_i(\sigma)$ has degree at most $\mathrm{card}\,\iota - i$. -/
theorem charpolyCoeffPoly_natDegree_le (M : Matrix ι ι ℝ) (i : ℕ) :
    (charpolyCoeffPoly M i).natDegree ≤ Fintype.card ι - i := by
  by_cases hi : i ≤ Fintype.card ι
  · rw [charpolyCoeffPoly_eq_sum_minors M hi]
    have hsign : (-1 : ℝ[X]) ^ (Fintype.card ι - i) =
        Polynomial.C ((-1 : ℝ) ^ (Fintype.card ι - i)) := by
      simp
    rw [hsign]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [← (Finset.mem_powersetCard.mp hs).2]
    exact det_scaledPolySubmatrix_natDegree_le M s
  · rw [charpolyCoeffPoly_eq_zero_of_gt M (not_le.mp hi), Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- For every $i < \mathrm{card}\,\iota$, the $(\mathrm{card}\,\iota - i - 1)$-th coefficient of
$p_i(\sigma)$ vanishes identically. -/
theorem charpolyCoeffPoly_coeff_sub_one_eq_zero (M : Matrix ι ι ℝ) {i : ℕ}
    (hi : i < Fintype.card ι) :
    (charpolyCoeffPoly M i).coeff (Fintype.card ι - i - 1) = 0 := by
  rw [charpolyCoeffPoly_eq_sum_minors M hi.le]
  have hsign : (-1 : ℝ[X]) ^ (Fintype.card ι - i) =
      Polynomial.C ((-1 : ℝ) ^ (Fintype.card ι - i)) := by
    simp
  rw [hsign, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s hs ↦ ?_)
  have hcard : s.card = Fintype.card ι - i := (Finset.mem_powersetCard.mp hs).2
  rw [← hcard]
  exact det_scaledPolySubmatrix_coeff_sub_one M s (by omega)

/-- For every $i \le \mathrm{card}\,\iota$, the $(\mathrm{card}\,\iota - i)$-th coefficient of
$p_i(\sigma)$ equals the $(\mathrm{card}\,\iota - i)$-th elementary symmetric polynomial in the
negated diagonal entries `(-M k k)`. -/
theorem charpolyCoeffPoly_coeff_top (M : Matrix ι ι ℝ) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (charpolyCoeffPoly M i).coeff (Fintype.card ι - i) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card ι - i), ∏ k ∈ s, (-M k k) := by
  rw [charpolyCoeffPoly_eq_sum_minors M hi]
  have hsign : (-1 : ℝ[X]) ^ (Fintype.card ι - i) =
      Polynomial.C ((-1 : ℝ) ^ (Fintype.card ι - i)) := by
    simp
  rw [hsign, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : s.card = Fintype.card ι - i := (Finset.mem_powersetCard.mp hs).2
  rw [← hcard]
  change (-1 : ℝ) ^ s.card * (scaledPolySubmatrix M s).det.coeff s.card = _
  rw [det_scaledPolySubmatrix_coeff_card]
  symm
  calc (∏ k ∈ s, -M k k)
      = ∏ k ∈ s, (-1 : ℝ) * M k k :=
        Finset.prod_congr rfl fun k _ ↦ neg_eq_neg_one_mul (M k k)
    _ = (-1 : ℝ) ^ s.card * ∏ k ∈ s, M k k := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

end CoeffPolyExpansion

/-! ### 2. Elementary Symmetric Positivity and Diagonal Dominance -/

section DiagonalDominance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every diagonal entry of `M` is strictly negative if and only if for every `i < Fintype.card ι`,
the `(Fintype.card ι - i)`-th coefficient of `charpolyCoeffPoly M i` is strictly positive. -/
theorem forall_diag_neg_iff_coeff_top_pos (M : Matrix ι ι ℝ) :
    (∀ k : ι, M k k < 0) ↔
      ∀ i < Fintype.card ι, 0 < (charpolyCoeffPoly M i).coeff (Fintype.card ι - i) := by
  have hneg : (∀ k : ι, M k k < 0) ↔ ∀ k : ι, 0 < -M k k :=
    forall_congr' fun k ↦ neg_pos.symm
  rw [hneg, Polynomial.forall_pos_iff_esymm_pos]
  constructor
  · intro hesymm i hi
    rw [charpolyCoeffPoly_coeff_top M hi.le]
    exact hesymm (Fintype.card ι - i) (by omega) (Nat.sub_le _ _)
  · intro htop k hk1 hkn
    have hi : Fintype.card ι - k < Fintype.card ι := by omega
    have hsub : Fintype.card ι - (Fintype.card ι - k) = k := Nat.sub_sub_self hkn
    have hpos := htop (Fintype.card ι - k) hi
    rw [charpolyCoeffPoly_coeff_top M hi.le, hsub] at hpos
    exact hpos

/-- **Gershgorin complex Hurwitz stability for large $\sigma$**: if every diagonal entry of `M` is
strictly negative (`∀ k, M k k < 0`), then for any `σ : ℂ` whose real part exceeds
`M.offDiagRowSum k / (-M k k)` for every `k`, `diagScale M.toComplex σ` is complex Hurwitz
stable. -/
theorem isComplexHurwitzStable_diagScale_of_diag_neg_of_gt {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k < 0) {σ : ℂ}
    (hσ : ∀ k : ι, M.offDiagRowSum k / (-M k k) < σ.re) :
    (diagScale M.toComplex σ).IsComplexHurwitzStable := by
  refine Matrix.isComplexHurwitzStable_of_re_diag_add_offDiagRowSum_neg fun k ↦ ?_
  have hneg : 0 < -M k k := neg_pos.mpr (hdiag k)
  have hk_mul : M.offDiagRowSum k < σ.re * (-M k k) := (div_lt_iff₀ hneg).mp (hσ k)
  have hoff : (diagScale M.toComplex σ).offDiagRowSum k = M.offDiagRowSum k := by
    rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [diagScale_apply_of_ne _ _ hne, Matrix.toComplex_real, Matrix.map_apply,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hoff, diagScale_apply_self, Matrix.toComplex_real, Matrix.map_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  linarith

/-- **Gershgorin real Hurwitz stability for large $\sigma$**: if every diagonal entry of `M` is
strictly negative (`∀ k, M k k < 0`), then for any `σ : ℝ` exceeding
`M.offDiagRowSum k / (-M k k)` for every `k`, `diagScale M σ` is Hurwitz stable. -/
theorem isHurwitzStable_diagScale_of_diag_neg_of_gt {M : Matrix ι ι ℝ}
    (hdiag : ∀ k : ι, M k k < 0) {σ : ℝ}
    (hσ : ∀ k : ι, M.offDiagRowSum k / (-M k k) < σ) :
    (diagScale M σ).IsHurwitzStable := by
  rw [← Matrix.isComplexHurwitzStable_map_real_iff]
  have hmap : (diagScale M σ).map (algebraMap ℝ ℂ) = (diagScale M σ).toComplex := by
    rw [Matrix.toComplex_real]
    rfl
  rw [hmap, diagScale_toComplex]
  exact isComplexHurwitzStable_diagScale_of_diag_neg_of_gt hdiag (by simpa using hσ)

end DiagonalDominance

end Papers.arxiv_2012_04601
