module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.Exactness
public import Papers.arxiv_2012_04031.StructureNMinusTwo

import PaperLib.Algebra.Polynomial.QuarticDiscriminant
import PaperLib.Analysis.Matrix.HermitianSpectralCount
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Section 2.3 and Section 8: Boundary Eigenvalues in $\mathcal{S}^{4,2}$

Formalizes the quartic polynomial characterizations and boundary eigenvalue realizability theorem
for $\mathcal{S}^{4,2}$ from Sections 2.3 and 8 of *Hyperbolic Relaxation of $k$-Locally Positive
Semidefinite Matrices* (`arXiv:2012.04031`) under standard Lean axioms, replacing external
quantifier elimination for `lem:good_implies_almost_nonnegative` with a direct closed-form
algebraic factorization.

## Main declarations

- `lem_good_roots_iff_vec`, `lem_good_roots_iff`: Lemma `lem:good_roots`.
- `charpoly_diag_mul_genMat_four_two`, `lem_almost_nonnegative_roots_iff`: characteristic
  polynomial of $D G(4, 2) D$ and repaired Lemma `lem:almost_nonnegative_roots` (with
  counterexamples `counterexample_almost_nonnegative_roots_zero`,
  `counterexample_almost_nonnegative_roots_coeff2`).
- `hasGoodRoots_imp_isAlmostNonnegativeRooted`, `lem_good_iff_almost_nonnegative`: forward
  implication and repaired Lemma `lem:good_implies_almost_nonnegative` (with counterexamples
  `counterexample_good_iff_almost_zero`, `counterexample_good_iff_almost_coeff2`).
- `thm_eigenvalues_s42`: Theorem `thm:eigenvalues_s42`.
- `lem_boundary_four_two_congr`: repaired Section 2.3 Lemma (with counterexamples
  `counterexample_lem_boundary_four_two_one_zero`,
  `counterexample_lem_boundary_four_two_singular`).
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset Set

/-! ### 1. Elementary Symmetric Polynomials on `Fin 4` and Lemma `lem:good_roots` -/

private theorem eval_esymm_fin4_one (v : Fin 4 → ℝ) :
    MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) = v 0 + v 1 + v 2 + v 3 := by
  rw [eval_esymm_eq_sum, Finset.powersetCard_one, Finset.sum_map]; simp [Fin.sum_univ_four]

private theorem eval_esymm_fin4_two (v : Fin 4 → ℝ) :
    MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) =
      v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3 := by
  have hpc : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [eval_esymm_eq_sum, hpc]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]; ring

private theorem eval_esymm_fin4_three (v : Fin 4 → ℝ) :
    MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 3) =
      v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3 := by
  have hpc : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [eval_esymm_eq_sum, hpc]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]; ring

private theorem prod_fin4_X_sub_C_eq_quarticPoly (v : Fin 4 → ℝ) :
    ∏ i : Fin 4, (X - C (v i)) =
      quarticPoly (1 : ℝ) (-MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1))
        (MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2))
        (-MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 3))
        (∏ i : Fin 4, v i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Polynomial.prod_four_X_sub_C_eq,
    eval_esymm_fin4_one, eval_esymm_fin4_two, eval_esymm_fin4_three]

private theorem prod_eq_neg_one_pow_mul_abs {n : ℕ} (v : Fin n → ℝ) :
    ∏ i : Fin n, v i = (-1 : ℝ) ^ #{i : Fin n | v i < 0} * ∏ i : Fin n, |v i| := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i < 0
  have hS : ∏ i ∈ S, v i = (-1 : ℝ) ^ S.card * ∏ i ∈ S, |v i| := by
    calc ∏ i ∈ S, v i
        = ∏ i ∈ S, ((-1 : ℝ) * |v i|) := Finset.prod_congr rfl fun i hi ↦ by
            rw [abs_of_neg (Finset.mem_filter.mp hi).2]; ring
      _ = (-1 : ℝ) ^ S.card * ∏ i ∈ S, |v i| := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hSc : ∏ i ∈ Sᶜ, v i = ∏ i ∈ Sᶜ, |v i| := Finset.prod_congr rfl fun i hi ↦
    (abs_of_nonneg (not_lt.mp (by simpa [S] using hi))).symm
  calc ∏ i : Fin n, v i
      = (∏ i ∈ S, v i) * ∏ i ∈ Sᶜ, v i := (Finset.prod_mul_prod_compl S v).symm
    _ = (-1 : ℝ) ^ S.card * ((∏ i ∈ S, |v i|) * ∏ i ∈ Sᶜ, |v i|) := by rw [hS, hSc]; ring
    _ = (-1 : ℝ) ^ S.card * ∏ i : Fin n, |v i| := by rw [Finset.prod_mul_prod_compl]

private theorem mem_hyperbolicConeEsymm_four_two_iff (v : Fin 4 → ℝ) :
    v ∈ hyperbolicConeEsymm 4 2 ↔
      0 ≤ MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) ∧
        0 ≤ MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) := by
  rw [mem_hyperbolicConeEsymm_iff]
  refine ⟨fun h ↦ ⟨h 1 (by omega), h 2 le_rfl⟩, fun ⟨h1, h2⟩ l hl ↦ ?_⟩
  interval_cases l <;> first | exact h1 | exact h2 | simp

private theorem mem_frontier_hyperbolicConeEsymm_four_two_iff (v : Fin 4 → ℝ) :
    v ∈ frontier (hyperbolicConeEsymm 4 2) ↔
      0 ≤ MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) ∧
        MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
  constructor
  · intro hfr
    have hv := (isClosed_hyperbolicConeEsymm 4 2).frontier_subset hfr
    exact ⟨((mem_hyperbolicConeEsymm_four_two_iff v).mp hv).1,
      (mem_frontier_hyperbolicConeEsymm_iff (by norm_num) (by norm_num) hv).mp hfr⟩
  · rintro ⟨h1, h2⟩
    have hv := (mem_hyperbolicConeEsymm_four_two_iff v).mpr ⟨h1, h2.ge⟩
    exact (mem_frontier_hyperbolicConeEsymm_iff (by norm_num) (by norm_num) hv).mpr h2

/-- **Root-vector characterization of good-rooted quartics (`lem:good_roots`, vector form)**: a
monic degree-$4$ real-rooted polynomial $p = \prod_{i=1}^4 (x - v_i)$ has good roots if and only
if $v$ has no zero entries, exactly one negative entry, and lies on $\partial H(e_2^4)$. -/
theorem lem_good_roots_iff_vec {p : ℝ[X]} {v : Fin 4 → ℝ}
    (hp : p = ∏ i : Fin 4, (X - C (v i))) :
    HasGoodRoots p ↔
      (∀ i : Fin 4, v i ≠ 0) ∧ #{i : Fin 4 | v i < 0} = 1 ∧
        v ∈ frontier (hyperbolicConeEsymm 4 2) := by
  have hpq := hp.trans (prod_fin4_X_sub_C_eq_quarticPoly v)
  have hmon : p.Monic := hpq ▸ Polynomial.monic_quarticPoly_one _ _ _ _
  have hdeg : p.natDegree = 4 := hpq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  have hspl : p.Splits := hp ▸ Splits.prod fun i _ ↦ Splits.X_sub_C (v i)
  have hc0 : p.coeff 0 = ∏ i : Fin 4, v i := hpq ▸ coeff_quarticPoly_zero _ _ _ _ _
  have hc2 : p.coeff 2 = MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) :=
    hpq ▸ coeff_quarticPoly_two _ _ _ _ _
  have hc3 : p.coeff 3 = -MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) :=
    hpq ▸ coeff_quarticPoly_three _ _ _ _ _
  rw [hasGoodRoots_def, hc0, hc2, hc3, mem_frontier_hyperbolicConeEsymm_four_two_iff]
  constructor
  · rintro ⟨_, _, _, hprod_neg, he2, hneg_e1⟩
    have he1 : 0 ≤ MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) := by linarith
    have hv := (mem_hyperbolicConeEsymm_four_two_iff v).mpr ⟨he1, he2.ge⟩
    have hne : ∀ i : Fin 4, v i ≠ 0 := fun i hi ↦
      hprod_neg.ne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hcard_le := card_neg_le_of_mem_hyperbolicConeEsymm (by norm_num : 2 ≤ 4) hv
    have habs_pos : 0 < ∏ i : Fin 4, |v i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hne i)
    rw [prod_eq_neg_one_pow_mul_abs] at hprod_neg
    have hcard1 : #{i : Fin 4 | v i < 0} = 1 := by
      have hlt : #{i : Fin 4 | v i < 0} < 3 := by omega
      interval_cases h : #{i : Fin 4 | v i < 0}
      · simp at hprod_neg; linarith
      · rfl
      · simp at hprod_neg; linarith
    exact ⟨hne, hcard1, he1, he2⟩
  · rintro ⟨hne, hcard1, he1, he2⟩
    refine ⟨hmon, hdeg, hspl, ?_, he2, by linarith⟩
    rw [prod_eq_neg_one_pow_mul_abs, hcard1]
    have habs_pos : 0 < ∏ i : Fin 4, |v i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hne i)
    norm_num; exact habs_pos

/-- **Root characterization of good-rooted quartics (`lem:good_roots`)**: a monic degree-$4$
real-rooted polynomial $p$ has good roots if and only if $p$ has no zero roots, exactly one
negative root, and its root vector lies on $\partial H(e_2^4)$. -/
theorem lem_good_roots_iff {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 4) (hs : p.Splits) :
    HasGoodRoots p ↔
      (∀ r ∈ p.roots, r ≠ 0) ∧ (p.roots.filter (· < 0)).card = 1 ∧
        ∃ v : Fin 4 → ℝ, p = ∏ i : Fin 4, (X - C (v i)) ∧
          v ∈ frontier (hyperbolicConeEsymm 4 2) := by
  obtain ⟨r₁, r₂, r₃, r₄, _, hp_fac⟩ := exists_eq_C_mul_prod_four_roots_of_splits hd hs
  have hc4 : p.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  let v₀ : Fin 4 → ℝ := ![r₁, r₂, r₃, r₄]
  have hpv₀ : p = ∏ i : Fin 4, (X - C (v₀ i)) := by
    rw [Fin.prod_univ_four]; simpa [v₀, hc4] using hp_fac
  have hroots : p.roots = Finset.univ.val.map v₀ := by
    rw [hpv₀, roots_prod_X_sub_C_map]
  have hne_iff : (∀ r ∈ p.roots, r ≠ 0) ↔ ∀ i : Fin 4, v₀ i ≠ 0 := by
    simp only [hroots, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
  have hneg_eq : (p.roots.filter (· < 0)).card = #{i : Fin 4 | v₀ i < 0} := by
    rw [hroots, Multiset.filter_map, Multiset.card_map]; rfl
  rw [lem_good_roots_iff_vec hpv₀, hne_iff, hneg_eq]
  refine ⟨fun ⟨hne, hneg, hfr⟩ ↦ ⟨hne, hneg, v₀, hpv₀, hfr⟩,
    fun ⟨hne, hneg, v, hpv, hfr⟩ ↦ ⟨hne, hneg, ?_⟩⟩
  have hq : quarticPoly (1 : ℝ) (-MvPolynomial.eval v₀ (MvPolynomial.esymm (Fin 4) ℝ 1))
      (MvPolynomial.eval v₀ (MvPolynomial.esymm (Fin 4) ℝ 2))
      (-MvPolynomial.eval v₀ (MvPolynomial.esymm (Fin 4) ℝ 3)) (∏ i : Fin 4, v₀ i) =
      quarticPoly (1 : ℝ) (-MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1))
        (MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2))
        (-MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 3)) (∏ i : Fin 4, v i) :=
    (prod_fin4_X_sub_C_eq_quarticPoly v₀).symm.trans
      (hpv₀.symm.trans (hpv.trans (prod_fin4_X_sub_C_eq_quarticPoly v)))
  obtain ⟨_, h1, h2, _, _⟩ := (Polynomial.quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hq
  rw [mem_frontier_hyperbolicConeEsymm_four_two_iff] at hfr ⊢
  exact ⟨by linarith [hfr.1], by linarith [hfr.2]⟩

/-! ### 2. Characteristic Polynomial of $D G(4, 2) D$ and Lemma `lem:almost_nonnegative_roots` -/

/-- Explicit characteristic polynomial of $D G(4, 2) D$ for any diagonal vector `d : Fin 4 → ℝ`:
$\det(x I - D G(4, 2) D) = x^4 - e_1(d^2) x^3 + 4 e_3(d^2) x - 16 \prod_i d_i^2$. -/
theorem charpoly_diag_mul_genMat_four_two (d : Fin 4 → ℝ) :
    (Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d).charpoly =
      X ^ 4 - C (∑ i : Fin 4, d i ^ 2) * X ^ 3 +
        C (4 * MvPolynomial.eval (fun i ↦ d i ^ 2) (MvPolynomial.esymm (Fin 4) ℝ 3)) * X -
        C (16 * ∏ i : Fin 4, d i ^ 2) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d
  have hM_apply : ∀ i j : Fin 4, M i j = if i = j then d i ^ 2 else -(d i * d j) := fun i j ↦ by
    simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij; rw [genMat_apply_diag le_rfl i]; simp [sq]
    · rw [genMat_apply_ne hij]; simp [hij]; ring
  apply Polynomial.funext; intro t
  have hev : M.charpoly.eval t = (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - M).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hev, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, hM_apply, Fin.succAbove, Fin.isValue, eval_sub, eval_add,
    eval_mul, eval_pow, eval_X, eval_C, Fin.sum_univ_four, Fin.prod_univ_four,
    eval_esymm_fin4_three]
  norm_num [Fin.isValue]
  ring

private theorem charpoly_diag_mul_genMat_four_two_quartic (d : Fin 4 → ℝ) :
    (Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d).charpoly =
      quarticPoly (1 : ℝ) (-∑ i : Fin 4, d i ^ 2) 0
        (4 * MvPolynomial.eval (fun i ↦ d i ^ 2) (MvPolynomial.esymm (Fin 4) ℝ 3))
        (-(16 * ∏ i : Fin 4, d i ^ 2)) := by
  rw [charpoly_diag_mul_genMat_four_two d, quarticPoly_def]
  simp only [map_one, one_mul, map_neg, map_zero, zero_mul, add_zero]; ring

private theorem almostNonnegAuxPoly_eq_quarticPoly (p : ℝ[X]) (k : ℝ) :
    almostNonnegAuxPoly p k =
      quarticPoly (1 : ℝ) (p.coeff 3) k (-p.coeff 1 / 4) (-p.coeff 0 / 16) := by
  rw [almostNonnegAuxPoly_def, quarticPoly_def]; simp only [map_one, one_mul]; ring

/-- **Characteristic-polynomial characterization of $D G(4,2) D$
(`lem:almost_nonnegative_roots`, repaired)**: for a monic degree-$4$ polynomial $p$ with $a_2 =
0$ and $a_0 \ne 0$, $p$ is almost-nonnegative rooted if and only if there exists a nonsingular
diagonal matrix $D$ (`∀ i, d i ≠ 0`) such that $p$ is the characteristic polynomial of $D G(4,
2) D$. -/
theorem lem_almost_nonnegative_roots_iff {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 4)
    (hc2 : p.coeff 2 = 0) (hc0 : p.coeff 0 ≠ 0) :
    IsAlmostNonnegativeRooted p ↔
      ∃ d : Fin 4 → ℝ, (∀ i, d i ≠ 0) ∧
        (Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d).charpoly = p := by
  have hp_form : p = quarticPoly (1 : ℝ) (p.coeff 3) 0 (p.coeff 1) (p.coeff 0) := by
    have hq := eq_quarticPoly_of_natDegree_le_four hd.le
    have hc4 : p.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
    rwa [hc4, hc2] at hq
  constructor
  · intro halm
    rcases (isAlmostNonnegativeRooted_def p).mp halm with ⟨_, _, k, hq_spl, hq_nn⟩
    set q : ℝ[X] := almostNonnegAuxPoly p k
    have hq_poly : q = quarticPoly (1 : ℝ) (p.coeff 3) k (-p.coeff 1 / 4) (-p.coeff 0 / 16) :=
      almostNonnegAuxPoly_eq_quarticPoly p k
    have hq_deg : q.natDegree = 4 :=
      hq_poly ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
    have hq_c4 : q.coeff 4 = 1 := hq_poly ▸ coeff_quarticPoly_four _ _ _ _ _
    obtain ⟨r₁, r₂, r₃, r₄, _, hq_fac⟩ := exists_eq_C_mul_prod_four_roots_of_splits hq_deg hq_spl
    let r : Fin 4 → ℝ := ![r₁, r₂, r₃, r₄]
    have hq_prod : q = ∏ i : Fin 4, (X - C (r i)) := by
      rw [Fin.prod_univ_four]; simpa [r, hq_c4] using hq_fac
    have hr_nn : ∀ i : Fin 4, 0 ≤ r i := fun i ↦
      hq_nn (r i) (by
        rw [hq_prod, roots_prod_X_sub_C_map]
        exact Multiset.mem_map_of_mem r (Finset.mem_univ i))
    have hq_eq := hq_poly.symm.trans (hq_prod.trans (prod_fin4_X_sub_C_eq_quarticPoly r))
    obtain ⟨_, h3, _, h1, h0⟩ := (Polynomial.quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hq_eq
    have hr_pos : ∀ i : Fin 4, 0 < r i := fun i ↦
      lt_of_le_of_ne (hr_nn i) (Ne.symm fun hri ↦ hc0 (by
        have hp0 : ∏ j : Fin 4, r j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hri
        rw [hp0] at h0; linarith))
    let d : Fin 4 → ℝ := fun i ↦ Real.sqrt (r i)
    have hd_sq : (fun i : Fin 4 ↦ d i ^ 2) = r := funext fun i ↦ Real.sq_sqrt (hr_nn i)
    refine ⟨d, fun i ↦ (Real.sqrt_pos.mpr (hr_pos i)).ne', ?_⟩
    rw [charpoly_diag_mul_genMat_four_two_quartic d, hp_form, Polynomial.quarticPoly_eq_iff]
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · simp only [hd_sq]
      have he1 : ∑ i : Fin 4, r i = MvPolynomial.eval r (MvPolynomial.esymm (Fin 4) ℝ 1) := by
        rw [eval_esymm_fin4_one, Fin.sum_univ_four]
      linarith
    · simp only [hd_sq]; linarith
    · simp only [hd_sq]; linarith
  · rintro ⟨d, _, hchar⟩
    rw [isAlmostNonnegativeRooted_def]
    let k : ℝ := MvPolynomial.eval (fun i ↦ d i ^ 2) (MvPolynomial.esymm (Fin 4) ℝ 2)
    have hp_char := hchar.symm.trans (charpoly_diag_mul_genMat_four_two_quartic d)
    have hpc3 : p.coeff 3 = -∑ i : Fin 4, d i ^ 2 :=
      hp_char ▸ Polynomial.coeff_quarticPoly_three _ _ _ _ _
    have hpc1 : p.coeff 1 =
        4 * MvPolynomial.eval (fun i ↦ d i ^ 2) (MvPolynomial.esymm (Fin 4) ℝ 3) :=
      hp_char ▸ Polynomial.coeff_quarticPoly_one _ _ _ _ _
    have hpc0 : p.coeff 0 = -(16 * ∏ i : Fin 4, d i ^ 2) :=
      hp_char ▸ Polynomial.coeff_quarticPoly_zero _ _ _ _ _
    have hq_eq : almostNonnegAuxPoly p k = ∏ i : Fin 4, (X - C (d i ^ 2)) := by
      rw [almostNonnegAuxPoly_eq_quarticPoly, prod_fin4_X_sub_C_eq_quarticPoly,
        Polynomial.quarticPoly_eq_iff]
      refine ⟨rfl, ?_, rfl, ?_, ?_⟩
      · rw [hpc3, eval_esymm_fin4_one, Fin.sum_univ_four]
      · rw [hpc1]; ring
      · rw [hpc0]; ring
    refine ⟨hm, hd, k, hq_eq ▸ Splits.prod fun i _ ↦ Splits.X_sub_C (d i ^ 2), fun r hr ↦ ?_⟩
    rw [hq_eq, Polynomial.roots_prod_X_sub_C_map, Multiset.mem_map] at hr
    rcases hr with ⟨i, _, rfl⟩; exact sq_nonneg (d i)

/-- **Counterexample (`a₀ = 0`)** to un-repaired `lem:almost_nonnegative_roots`:
$p(x) = x^4 - x^3$ is monic of degree $4$ with $a_2 = 0$ and almost-nonnegative rooted, yet is
not the characteristic polynomial of $D G(4, 2) D$ for any nonsingular diagonal $D$. -/
theorem counterexample_almost_nonnegative_roots_zero :
    let p : ℝ[X] := X ^ 4 - X ^ 3
    p.Monic ∧ p.natDegree = 4 ∧ p.coeff 2 = 0 ∧ IsAlmostNonnegativeRooted p ∧
      ¬ ∃ d : Fin 4 → ℝ, (∀ i, d i ≠ 0) ∧
        (Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d).charpoly = p := by
  let p : ℝ[X] := X ^ 4 - X ^ 3
  have hpq : p = quarticPoly (1 : ℝ) (-1) 0 0 0 := by
    simp only [p, quarticPoly_def, map_one, one_mul, map_neg, map_zero, zero_mul, add_zero]
    ring
  have hmon : p.Monic := hpq ▸ monic_quarticPoly_one _ _ _ _
  have hdeg : p.natDegree = 4 := hpq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  have hc0 : p.coeff 0 = 0 := hpq ▸ coeff_quarticPoly_zero _ _ _ _ _
  have hc1 : p.coeff 1 = 0 := hpq ▸ coeff_quarticPoly_one _ _ _ _ _
  have hc2 : p.coeff 2 = 0 := hpq ▸ coeff_quarticPoly_two _ _ _ _ _
  have hc3 : p.coeff 3 = -1 := hpq ▸ coeff_quarticPoly_three _ _ _ _ _
  have halm : IsAlmostNonnegativeRooted p := by
    rw [isAlmostNonnegativeRooted_def]
    have hq : almostNonnegAuxPoly p 0 = (X - C (0 : ℝ)) ^ 3 * (X - C (1 : ℝ)) := by
      rw [almostNonnegAuxPoly_def, hc0, hc1, hc3]
      simp only [neg_zero, zero_div, map_zero, zero_mul, add_zero, zero_add, map_neg, map_one,
        sub_zero]; ring
    refine ⟨hmon, hdeg, 0, hq ▸ ((Splits.X_sub_C 0).pow 3).mul (Splits.X_sub_C 1), fun r hr ↦ ?_⟩
    have hne : (X - C (0 : ℝ)) ^ 3 * (X - C (1 : ℝ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero 0)) (X_sub_C_ne_zero 1)
    have hev := (mem_roots hne).mp (hq ▸ hr)
    simp only [IsRoot, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero] at hev
    rcases mul_eq_zero.mp hev with h1 | h2
    · linarith [eq_zero_of_pow_eq_zero h1]
    · linarith
  refine ⟨hmon, hdeg, hc2, halm, ?_⟩
  rintro ⟨d, hd_ne, hchar⟩
  have hc0_eq := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hchar
  rw [charpoly_diag_mul_genMat_four_two_quartic d, coeff_quarticPoly_zero, hc0] at hc0_eq
  have hprod_pos : 0 < ∏ i : Fin 4, d i ^ 2 :=
    Finset.prod_pos fun i _ ↦ sq_pos_of_ne_zero (hd_ne i)
  linarith

/-- **Counterexample (`a₂ ≠ 0`)** to un-repaired `lem:almost_nonnegative_roots`:
$p(x) = x^4 - x^3 + x^2 + \frac{1}{4} x - \frac{1}{16}$ is almost-nonnegative rooted (with
$k = \frac{3}{8}$), yet has $a_2 = 1 \ne 0$ and cannot equal $(D G(4, 2) D).\mathrm{charpoly}$. -/
theorem counterexample_almost_nonnegative_roots_coeff2 :
    let p : ℝ[X] := X ^ 4 - X ^ 3 + X ^ 2 + C (1 / 4 : ℝ) * X - C (1 / 16 : ℝ)
    p.Monic ∧ p.natDegree = 4 ∧ p.coeff 0 < 0 ∧ p.coeff 2 = 1 ∧ IsAlmostNonnegativeRooted p ∧
      ¬ ∃ d : Fin 4 → ℝ, (∀ i, d i ≠ 0) ∧
        (Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d).charpoly = p := by
  let p : ℝ[X] := X ^ 4 - X ^ 3 + X ^ 2 + C (1 / 4 : ℝ) * X - C (1 / 16 : ℝ)
  have hpq : p = quarticPoly (1 : ℝ) (-1) 1 (1 / 4) (-1 / 16) := by
    rw [quarticPoly_def]; simp only [p, map_one, one_mul, map_neg, neg_div]; ring
  have hmon : p.Monic := hpq ▸ monic_quarticPoly_one _ _ _ _
  have hdeg : p.natDegree = 4 := hpq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  have hc0 : p.coeff 0 = -1 / 16 := hpq ▸ coeff_quarticPoly_zero _ _ _ _ _
  have hc1 : p.coeff 1 = 1 / 4 := hpq ▸ coeff_quarticPoly_one _ _ _ _ _
  have hc2 : p.coeff 2 = 1 := hpq ▸ coeff_quarticPoly_two _ _ _ _ _
  have hc3 : p.coeff 3 = -1 := hpq ▸ coeff_quarticPoly_three _ _ _ _ _
  have halm : IsAlmostNonnegativeRooted p := by
    rw [isAlmostNonnegativeRooted_def]
    have hq : almostNonnegAuxPoly p (3 / 8 : ℝ) = (X - C (1 / 4 : ℝ)) ^ 4 := by
      rw [almostNonnegAuxPoly_def, hc0, hc1, hc3]
      apply Polynomial.funext; intro t
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    refine ⟨hmon, hdeg, 3 / 8, hq ▸ (Splits.X_sub_C (1 / 4 : ℝ)).pow 4, fun r hr ↦ ?_⟩
    have hne : (X - C (1 / 4 : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 (X_sub_C_ne_zero _)
    have hev := (mem_roots hne).mp (hq ▸ hr)
    simp only [IsRoot, eval_pow, eval_sub, eval_X, eval_C] at hev
    linarith [eq_zero_of_pow_eq_zero hev]
  refine ⟨hmon, hdeg, by linarith, hc2, halm, ?_⟩
  rintro ⟨d, _, hchar⟩
  have hc2_eq := congrArg (fun f : ℝ[X] ↦ f.coeff 2) hchar
  rw [charpoly_diag_mul_genMat_four_two_quartic d, coeff_quarticPoly_two, hc2] at hc2_eq
  norm_num at hc2_eq

/-! ### 3. Repaired Lemma `lem:good_implies_almost_nonnegative` -/

/-- **Unconditional forward direction of `lem:good_implies_almost_nonnegative`**: every
good-rooted monic quartic is almost-nonnegative rooted. Proved directly by an explicit
factorization of `almostNonnegAuxPoly p k` with double root $b = r_3 / 2$, where
$r_1 < 0 < r_2 \le r_3 \le r_4$ are the sorted roots of $p$. -/
theorem hasGoodRoots_imp_isAlmostNonnegativeRooted {p : ℝ[X]} (hp : HasGoodRoots p) :
    IsAlmostNonnegativeRooted p := by
  rcases (hasGoodRoots_def p).mp hp with ⟨hmon, hdeg, hspl, hc0_neg, hc2, _⟩
  obtain ⟨u₁, u₂, u₃, u₄, _, hp_fac⟩ :=
    Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hdeg hspl
  have hc4 : p.coeff 4 = 1 := hdeg ▸ hmon.coeff_natDegree
  let u : Fin 4 → ℝ := ![u₁, u₂, u₃, u₄]
  let r : Fin 4 → ℝ := u ∘ Tuple.sort u
  have hr_mono : Monotone r := Tuple.monotone_sort u
  have hp_prod : p = ∏ i : Fin 4, (X - C (r i)) := by
    have hu : p = ∏ i : Fin 4, (X - C (u i)) := by
      rw [Fin.prod_univ_four]; simpa [u, hc4] using hp_fac
    rw [hu]; exact (Equiv.prod_comp (Tuple.sort u) fun i ↦ X - C (u i)).symm
  obtain ⟨hr_ne, hr_neg_card, hr_fr⟩ := (lem_good_roots_iff_vec hp_prod).mp hp
  have hr0_neg : r 0 < 0 := by
    by_contra h0; push Not at h0
    have hemp : Finset.univ.filter (fun i : Fin 4 ↦ r i < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt.mpr (h0.trans (hr_mono (Fin.zero_le i)))
    rw [hemp, Finset.card_empty] at hr_neg_card; omega
  have hr1_pos : 0 < r 1 := by
    refine lt_of_le_of_ne ?_ (Ne.symm (hr_ne 1))
    by_contra h1; push Not at h1
    have hsub : ({(0 : Fin 4), 1} : Finset (Fin 4)) ⊆ Finset.univ.filter fun i ↦ r i < 0 := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl; exacts [hr0_neg, h1]
    have h2 : 2 ≤ #{i : Fin 4 | r i < 0} :=
      (Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)) ▸ Finset.card_le_card hsub
    omega
  have hr12 : r 1 ≤ r 2 := hr_mono (by decide)
  have hr23 : r 2 ≤ r 3 := hr_mono (by decide)
  let r₁ := r 0; let r₂ := r 1; let r₃ := r 2; let r₄ := r 3
  have hr₂_pos : 0 < r₂ := hr1_pos
  have hr₃_pos : 0 < r₃ := lt_of_lt_of_le hr₂_pos hr12
  have hr₄_pos : 0 < r₄ := lt_of_lt_of_le hr₃_pos hr23
  let S : ℝ := r₂ + r₃ + r₄
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hr₁_eq : r₁ = -(r₂ * r₃ + r₂ * r₄ + r₃ * r₄) / S := by
    have h := ((mem_frontier_hyperbolicConeEsymm_four_two_iff r).mp hr_fr).2
    rw [eval_esymm_fin4_two] at h
    rw [eq_div_iff hS_pos.ne']; dsimp [r₁, r₂, r₃, r₄, S]; linarith
  have hpq := hp_prod.trans (prod_fin4_X_sub_C_eq_quarticPoly r)
  have ha3 : p.coeff 3 = -(r₁ + r₂ + r₃ + r₄) := by
    rw [hpq, Polynomial.coeff_quarticPoly_three, eval_esymm_fin4_one]
  have ha0 : p.coeff 0 = r₁ * r₂ * r₃ * r₄ := by
    rw [hpq, Polynomial.coeff_quarticPoly_zero, Fin.prod_univ_four]
  have hp_root_eq : r₃ ^ 4 + p.coeff 3 * r₃ ^ 3 + p.coeff 1 * r₃ + p.coeff 0 = 0 := by
    have hev : p.eval r₃ = 0 := by
      rw [hp_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) (by simp [r₃])
    have hexp := Polynomial.eq_quarticPoly_of_natDegree_le_four hdeg.le
    rw [hc4, hc2, quarticPoly_def] at hexp
    rw [hexp] at hev
    simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using hev
  let b : ℝ := r₃ / 2
  have hb_pos : 0 < b := half_pos hr₃_pos
  let B : ℝ := p.coeff 3 + 2 * b
  let c : ℝ := -p.coeff 0 / (16 * b ^ 2)
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hc0_neg) (by positivity)
  let k : ℝ := c - 2 * p.coeff 3 * b - 3 * b ^ 2
  let Δ : ℝ := B ^ 2 - 4 * c
  have hnegB_eq : -B = (r₂ ^ 2 + r₂ * r₄ + r₄ ^ 2) / S := by
    have hB_def : -B = r₁ + r₂ + r₄ := by dsimp [B, b]; rw [ha3]; ring
    rw [hB_def, hr₁_eq]; field_simp [hS_pos.ne']; dsimp [S]; ring
  have hnegB_pos : 0 < -B := hnegB_eq ▸ div_pos (by nlinarith) hS_pos
  have hΔ_eq : Δ = ((r₂ + r₄) * (r₃ * r₄ - r₂ ^ 2) * (r₄ ^ 2 - r₂ * r₃)) / (r₃ * S ^ 2) := by
    have hB_val : B = -(r₂ ^ 2 + r₂ * r₄ + r₄ ^ 2) / S := by rw [neg_div]; linarith [hnegB_eq]
    have hc_val : c = (r₂ * r₄ * (r₂ * r₃ + r₂ * r₄ + r₃ * r₄)) / (4 * r₃ * S) := by
      dsimp [c, b]; rw [ha0, hr₁_eq]; field_simp [hr₃_pos.ne', hS_pos.ne']; ring
    dsimp [Δ]; rw [hB_val, hc_val]; field_simp [hr₃_pos.ne', hS_pos.ne']; dsimp [S]; ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by nlinarith))
      (by positivity)
  let s₁ : ℝ := (-B - Real.sqrt Δ) / 2
  let s₂ : ℝ := (-B + Real.sqrt Δ) / 2
  have hsqrt_le : Real.sqrt Δ ≤ -B :=
    Real.sqrt_le_iff.mpr ⟨hnegB_pos.le, by dsimp [Δ]; linarith⟩
  have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; linarith
  have hs₂_nn : 0 ≤ s₂ := by dsimp [s₂]; linarith [Real.sqrt_nonneg Δ]
  have hfac_q : almostNonnegAuxPoly p k = (X - C b) * (X - C b) * (X - C s₁) * (X - C s₂) := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
    have hlin : b ^ 2 * B - 2 * b * c = -p.coeff 1 / 4 := by
      dsimp [B, c, b]
      have hsub : (r₃ / 2) ^ 2 * (p.coeff 3 + 2 * (r₃ / 2)) -
          2 * (r₃ / 2) * (-p.coeff 0 / (16 * (r₃ / 2) ^ 2)) - (-p.coeff 1 / 4) =
          (r₃ ^ 4 + p.coeff 3 * r₃ ^ 3 + p.coeff 1 * r₃ + p.coeff 0) / (4 * r₃) := by
        field_simp [hr₃_pos.ne']; ring
      rw [hp_root_eq, zero_div] at hsub; linarith
    have hbc : b ^ 2 * c = -p.coeff 0 / 16 := by dsimp [c]; field_simp [hb_pos.ne']
    apply Polynomial.funext; intro t
    simp only [almostNonnegAuxPoly_def, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have hquad : (t - s₁) * (t - s₂) = t ^ 2 + B * t + c := by
      dsimp [s₁, s₂]
      calc (t - (-B - Real.sqrt Δ) / 2) * (t - (-B + Real.sqrt Δ) / 2)
          = t ^ 2 + B * t + (B ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
        _ = t ^ 2 + B * t + c := by rw [hsq]; dsimp [Δ]; ring
    calc -p.coeff 0 / 16 + -p.coeff 1 / 4 * t + k * t ^ 2 + p.coeff 3 * t ^ 3 + t ^ 4
        = -p.coeff 0 / 16 + (b ^ 2 * B - 2 * b * c) * t +
          (c - 2 * p.coeff 3 * b - 3 * b ^ 2) * t ^ 2 + p.coeff 3 * t ^ 3 + t ^ 4 := by rw [hlin]
      _ = (t - b) * (t - b) * (t ^ 2 + B * t + c) := by dsimp [B]; linear_combination -hbc
      _ = (t - b) * (t - b) * (t - s₁) * (t - s₂) := by rw [← hquad]; ring
  rw [isAlmostNonnegativeRooted_def]
  refine ⟨hmon, hdeg, k, hfac_q ▸ (((Splits.X_sub_C b).mul (Splits.X_sub_C b)).mul
      (Splits.X_sub_C s₁)).mul (Splits.X_sub_C s₂), fun z hz ↦ ?_⟩
  have hne : (X - C b) * (X - C b) * (X - C s₁) * (X - C s₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero b)
      (X_sub_C_ne_zero b)) (X_sub_C_ne_zero s₁)) (X_sub_C_ne_zero s₂)
  have hev := (mem_roots hne).mp (hfac_q ▸ hz)
  simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C] at hev
  rcases mul_eq_zero.mp hev with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2 <;> linarith
    · linarith
  · linarith

private theorem negInertia_genMat_four_two : (isHermitian_genMat 4 2).negInertia = 1 := by
  rw [(isHermitian_genMat 4 2).negInertia_eq_card_eigenvaluesInc]
  have hfilt : Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin 4)) ↦ (isHermitian_genMat 4 2).eigenvaluesInc i < 0) =
      {⟨0, by decide⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      eigenvaluesInc_genMat (by norm_num : 1 ≤ 4) (le_rfl : 2 ≤ 2)]
    fin_cases i <;> simp only [Fin.ext_iff] <;> norm_num
  rw [hfilt, Finset.card_singleton]

private theorem det_eq_prod_eigenvalues_fin4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian) :
    M.det = ∏ i : Fin 4, hM.eigenvalues i := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  calc M.det = (U * Matrix.diagonal hM.eigenvalues * star U).det := congrArg Matrix.det hspec
    _ = (U * star U).det * (Matrix.diagonal hM.eigenvalues).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    _ = ∏ i : Fin 4, hM.eigenvalues i := by
          rw [Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2, Matrix.det_one, one_mul,
            Matrix.det_diagonal]

/-- **Equivalence of good-rooted and almost-nonnegative rooted quartics
(`lem:good_implies_almost_nonnegative`, repaired)**: for a monic degree-$4$ polynomial $p$ with
$a_2 = 0$ and $a_0 \ne 0$, $p$ has good roots if and only if $p$ is almost-nonnegative rooted.
-/
theorem lem_good_iff_almost_nonnegative {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 4)
    (hc2 : p.coeff 2 = 0) (hc0 : p.coeff 0 ≠ 0) :
    HasGoodRoots p ↔ IsAlmostNonnegativeRooted p := by
  refine ⟨hasGoodRoots_imp_isAlmostNonnegativeRooted, fun halm ↦ ?_⟩
  obtain ⟨d, hd_ne, hchar⟩ := (lem_almost_nonnegative_roots_iff hm hd hc2 hc0).mp halm
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d
  have hcongr : IsDiagonallyCongruent M (genMat 4 2) :=
    (isDiagonallyCongruent_def M (genMat 4 2)).mpr ⟨d, hd_ne, rfl⟩
  have hM_nls : IsNLS 2 M :=
    hcongr.isNLS_iff.mpr (isNLS_genMat (by norm_num) le_rfl (by norm_num))
  have hM_ls := ((isNLS_def 2 M).mp hM_nls).1
  have hM_unit := ((isNLS_def 2 M).mp hM_nls).2
  have hM_kpsd := ((isLocallySingular_def 2 M).mp hM_ls).1
  have hM := hM_kpsd.isHermitian
  let v : Fin 4 → ℝ := hM.eigenvalues
  have hv : IsEigenvalueVec M v := (isEigenvalueVec_def M v).mpr ⟨hM, 1, rfl⟩
  have hp_prod : p = ∏ i : Fin 4, (X - C (v i)) :=
    hchar.symm.trans ((isEigenvalueVec_iff_charpoly v).mp hv).2
  rw [lem_good_roots_iff_vec hp_prod]
  refine ⟨fun i hi ↦ hM_unit.ne_zero (by
      rw [det_eq_prod_eigenvalues_fin4 hM]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi),
    ?_, (isLocallySingular_iff_eigenvalueVec_mem_frontier
      (by norm_num) (by norm_num) hM_kpsd hv).mp hM_ls⟩
  have hni : hM.negInertia = 1 :=
    (hcongr.negInertia_eq (isHermitian_genMat 4 2)).trans negInertia_genMat_four_two
  rw [hM.negInertia_eq_card_eigenvaluesInc,
    ← hM.card_eigenvalues_eq_card_eigenvaluesInc (· < 0)] at hni
  exact hni

/-- **Counterexample (`a₀ = 0`)** to the converse of un-repaired
`lem:good_implies_almost_nonnegative`: $p(x) = x^4 - x^3$ is almost-nonnegative rooted yet does
not have good roots. -/
theorem counterexample_good_iff_almost_zero :
    let p : ℝ[X] := X ^ 4 - X ^ 3
    p.Monic ∧ p.natDegree = 4 ∧ p.coeff 2 = 0 ∧
      IsAlmostNonnegativeRooted p ∧ ¬ HasGoodRoots p := by
  obtain ⟨hmon, hdeg, hc2, halm, _⟩ := counterexample_almost_nonnegative_roots_zero
  refine ⟨hmon, hdeg, hc2, halm, fun hgood ↦ ?_⟩
  have hc0 : (X ^ 4 - X ^ 3 : ℝ[X]).coeff 0 = 0 := by simp
  linarith [((hasGoodRoots_def _).mp hgood).2.2.2.1]

/-- **Counterexample (`a₂ ≠ 0`)** to the converse of un-repaired
`lem:good_implies_almost_nonnegative`:
$p(x) = x^4 - x^3 + x^2 + \frac{1}{4} x - \frac{1}{16}$ is almost-nonnegative rooted yet does not
have good roots. -/
theorem counterexample_good_iff_almost_coeff2 :
    let p : ℝ[X] := X ^ 4 - X ^ 3 + X ^ 2 + C (1 / 4 : ℝ) * X - C (1 / 16 : ℝ)
    p.Monic ∧ p.natDegree = 4 ∧ p.coeff 0 < 0 ∧
      IsAlmostNonnegativeRooted p ∧ ¬ HasGoodRoots p := by
  obtain ⟨hmon, hdeg, hc0, hc2, halm, _⟩ := counterexample_almost_nonnegative_roots_coeff2
  refine ⟨hmon, hdeg, hc0, halm, fun hgood ↦ ?_⟩
  linarith [((hasGoodRoots_def _).mp hgood).2.2.2.2.1]

/-! ### 4. Theorem `thm:eigenvalues_s42` & Repaired Section 2.3 Lemma -/

private theorem exists_diag_congr_genMat_four_two_of_good_vec {v : Fin 4 → ℝ}
    (hv_fr : v ∈ frontier (hyperbolicConeEsymm 4 2))
    (hneg : #{i : Fin 4 | v i < 0} = 1) (hne : ∀ i : Fin 4, v i ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      IsDiagonallyCongruent M (genMat 4 2) ∧ IsEigenvalueVec M v := by
  let p : ℝ[X] := ∏ i : Fin 4, (X - C (v i))
  have hgood : HasGoodRoots p := (lem_good_roots_iff_vec rfl).mpr ⟨hne, hneg, hv_fr⟩
  have hgd := (hasGoodRoots_def p).mp hgood
  obtain ⟨d, hd_ne, hchar⟩ :=
    (lem_almost_nonnegative_roots_iff hgd.1 hgd.2.1 hgd.2.2.2.2.1 hgd.2.2.2.1.ne).mp
      (hasGoodRoots_imp_isAlmostNonnegativeRooted hgood)
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d * genMat 4 2 * Matrix.diagonal d
  have hcongr : IsDiagonallyCongruent M (genMat 4 2) :=
    (isDiagonallyCongruent_def M (genMat 4 2)).mpr ⟨d, hd_ne, rfl⟩
  exact ⟨M, hcongr, (isEigenvalueVec_iff_charpoly v).mpr
    ⟨hcongr.isHermitian (isHermitian_genMat 4 2), hchar⟩⟩

private theorem zero_pad_matrix_props {M' : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 4 → ℝ}
    {j : Fin 4} (hj : v j = 0) (hM'_kpsd : isKLocallyPosSemidef 2 M')
    (hM'_eig : IsEigenvalueVec M' (v ∘ j.succAbove)) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, isKLocallyPosSemidef 2 M ∧ IsEigenvalueVec M v := by
  let B : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 M'
  let e : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSuccAboveSumEquiv j
  let M : Matrix (Fin 4) (Fin 4) ℝ := B.submatrix e.symm e.symm
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [B]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hM'_kpsd.isHermitian.eq]
  have hM : M.IsHermitian := hB.submatrix e.symm
  have hM_succ : ∀ a b : Fin 3, M (j.succAbove a) (j.succAbove b) = M' a b := fun a b ↦ by
    have he : ∀ x : Fin 3, e.symm (j.succAbove x) = Sum.inr x := fun x ↦ by
      rw [Equiv.symm_apply_eq]; exact (finSuccAboveSumEquiv_apply_inr j x).symm
    simp [M, B, he]
  have hM_row_j : ∀ y : Fin 4, M j y = 0 := fun y ↦ by
    have hej : e.symm j = Sum.inl 0 := by
      rw [Equiv.symm_apply_eq]; exact (finSuccAboveSumEquiv_apply_inl j 0).symm
    cases hy : e.symm y <;> simp [M, B, hej, hy]
  have hM_col_j : ∀ x : Fin 4, M x j = 0 := fun x ↦ by
    simpa [hM_row_j x] using hM.apply j x
  have hM_kpsd : isKLocallyPosSemidef 2 M := by
    rw [isKLocallyPosSemidef_def]; refine ⟨hM, fun s hs ↦ ?_⟩
    by_cases hjs : j ∈ s
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hjs, hs])
      have his : i ∈ s := Finset.mem_of_mem_erase (hi_eq ▸ Finset.mem_singleton_self i)
      have hij : i ≠ j := Finset.ne_of_mem_erase (hi_eq ▸ Finset.mem_singleton_self i)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij
      have hMii_nn : 0 ≤ M i i := by
        rw [← ha, hM_succ a a]
        exact (isKLocallyPosSemidef_one_iff.mp
          (hM'_kpsd.mono (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 3))).2 a
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM.submatrix Subtype.val, fun w ↦ ?_⟩
      let si : ↥s := ⟨i, his⟩
      have hmem : ∀ x : ↥s, x.1 = j ∨ x = si := fun x ↦ by
        by_cases hxj : x.1 = j
        · exact Or.inl hxj
        · right; exact Subtype.ext (Finset.mem_singleton.mp
            (hi_eq ▸ Finset.mem_erase.mpr ⟨hxj, x.2⟩))
      have hquad : star w ⬝ᵥ (M.submatrix (Subtype.val : s → Fin 4) Subtype.val) *ᵥ w =
          w si * (M i i * w si) := by
        rw [star_trivial, dotProduct]
        refine (Finset.sum_eq_single si (fun x _ hx ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ si) h)).trans ?_
        · rcases hmem x with hxj | rfl
          · simp [mulVec, dotProduct, hxj, hM_row_j]
          · exact absurd rfl hx
        · congr 1
          refine (Finset.sum_eq_single si (fun y _ hy ↦ ?_)
              (fun h ↦ absurd (Finset.mem_univ si) h)).trans rfl
          rcases hmem y with hyj | rfl
          · simp [hyj, hM_col_j]
          · exact absurd rfl hy
      rw [hquad]; nlinarith [sq_nonneg (w si)]
    · let t : Finset (Fin 3) := s.preimage j.succAbove Fin.succAbove_right_injective.injOn
      have hmap : t.map j.succAboveEmb = s := by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.coe_succAboveEmb, t]
        refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (show x ≠ j from fun h ↦ hjs (h ▸ hx))
        exact ⟨a, ha ▸ hx, ha⟩
      have hpsd_t := hM'_kpsd.submatrix_posSemidef
        (by rw [← Finset.card_map j.succAboveEmb, hmap, hs] : t.card = 2)
      have hpre : ∀ x : ↥s, ∃ a : Fin 3, j.succAbove a = x.1 := fun x ↦
        Fin.exists_succAbove_eq fun h ↦ hjs (h ▸ x.2)
      let ψ : ↥s → ↥t := fun x ↦
        ⟨(hpre x).choose, Finset.mem_preimage.mpr ((hpre x).choose_spec.symm ▸ x.2)⟩
      have hsub_eq : M.submatrix (Subtype.val : s → Fin 4) Subtype.val =
          (M'.submatrix (Subtype.val : t → Fin 3) Subtype.val).submatrix ψ ψ := by
        ext x y
        exact (congrArg₂ M (hpre x).choose_spec.symm
          (hpre y).choose_spec.symm).trans (hM_succ _ _)
      rw [hsub_eq]; exact hpsd_t.submatrix ψ
  have hM_char : M.charpoly = ∏ i : Fin 4, (X - C (v i)) := by
    have hre : M = B.reindex e e := by ext x y; simp [M, Matrix.reindex_apply]
    have hB_char : B.charpoly = X * M'.charpoly := by
      rw [Matrix.charpoly, Matrix.charpoly]
      have hcm : B.charmatrix =
          Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ).charmatrix 0 0 M'.charmatrix := by
        ext (a | a) (b | b)
        · simp [B, Subsingleton.elim a b]
        · simp [B]
        · simp [B]
        · by_cases hab : a = b <;> simp [B, hab]
      rw [hcm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]; simp
    have hM'_char := ((isEigenvalueVec_iff_charpoly (v ∘ j.succAbove)).mp hM'_eig).2
    rw [hre, Matrix.charpoly_reindex, hB_char, hM'_char, Fin.prod_univ_succAbove _ j, hj,
      map_zero, sub_zero]
    rfl
  exact ⟨M, hM_kpsd, (isEigenvalueVec_iff_charpoly v).mpr ⟨hM, hM_char⟩⟩

/-- **Boundary eigenvalue realizability in $\mathcal{S}^{4,2}$ (`thm:eigenvalues_s42`)**: if $v
\in \partial H(e_2^4)$ has exactly one negative entry, then $v$ is an eigenvalue vector of some
matrix in $\mathcal{S}^{4,2}$. -/
theorem thm_eigenvalues_s42 {v : Fin 4 → ℝ}
    (hv_fr : v ∈ frontier (hyperbolicConeEsymm 4 2))
    (hneg : #{i : Fin 4 | v i < 0} = 1) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, isKLocallyPosSemidef 2 M ∧ IsEigenvalueVec M v := by
  have hv := (isClosed_hyperbolicConeEsymm 4 2).frontier_subset hv_fr
  by_cases hne : ∀ i : Fin 4, v i ≠ 0
  · obtain ⟨M, hcongr, hMeig⟩ := exists_diag_congr_genMat_four_two_of_good_vec hv_fr hneg hne
    exact ⟨M, hcongr.isKLocallyPosSemidef_iff.mpr (isKLocallyPosSemidef_genMat 4 le_rfl), hMeig⟩
  · push Not at hne
    obtain ⟨j, hj⟩ := hne
    obtain ⟨M', hM'_kpsd, hM'_eig⟩ :=
      thm_exactness_n_sub_one (n := 3) (mem_hyperbolicConeEsymm_comp_succAbove_of_eq_zero hj hv)
    exact zero_pad_matrix_props hj hM'_kpsd hM'_eig

/-- **Diagonal-congruence boundary eigenvalue realizability for $G(4, 2)$ (repaired)**: if $v
\in H(e_2^4)$ satisfies $e_2^4(v) = 0$, has at most one negative entry, and has no zero entries
(`∀ i, v i ≠ 0`), then $v$ is an eigenvalue vector of a matrix diagonally congruent to $G(4,
2)$. -/
theorem lem_boundary_four_two_congr {v : Fin 4 → ℝ}
    (hv : v ∈ hyperbolicConeEsymm 4 2)
    (he2 : MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0)
    (hneg : #{i : Fin 4 | v i < 0} ≤ 1)
    (hne : ∀ i : Fin 4, v i ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      IsDiagonallyCongruent M (genMat 4 2) ∧ IsEigenvalueVec M v := by
  have hv_fr := (mem_frontier_hyperbolicConeEsymm_iff (by norm_num) (by norm_num) hv).mpr he2
  have hneg_eq : #{i : Fin 4 | v i < 0} = 1 := by
    by_contra hne1
    have h0 : #{i : Fin 4 | v i < 0} = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hpos : ∀ i : Fin 4, 0 < v i := fun i ↦
      lt_of_le_of_ne (not_lt.mp (h0 (Finset.mem_univ i))) (Ne.symm (hne i))
    rw [eval_esymm_fin4_two] at he2
    nlinarith [mul_pos (hpos 0) (hpos 1), mul_pos (hpos 0) (hpos 2), mul_pos (hpos 0) (hpos 3),
      mul_pos (hpos 1) (hpos 2), mul_pos (hpos 1) (hpos 3), mul_pos (hpos 2) (hpos 3)]
  exact exists_diag_congr_genMat_four_two_of_good_vec hv_fr hneg_eq hne

private theorem not_exists_diag_congr_genMat_four_two_of_zero {v : Fin 4 → ℝ}
    {i : Fin 4} (hi : v i = 0) :
    ¬ ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      IsDiagonallyCongruent M (genMat 4 2) ∧ IsEigenvalueVec M v := by
  rintro ⟨M, hcongr, hMeig⟩
  have hunit : IsUnit M.det :=
    hcongr.isUnit_det_iff.mpr ((isNLS_def 2 (genMat 4 2)).mp
      (isNLS_genMat (by norm_num) le_rfl (by norm_num))).2
  rcases (isEigenvalueVec_def M v).mp hMeig with ⟨hM, σ, rfl⟩
  exact hunit.ne_zero (by
    rw [det_eq_prod_eigenvalues_fin4 hM, ← Equiv.prod_comp σ hM.eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- **Counterexample (zero negative entries, singular)** to omitting $v_i \ne 0$ in
diagonal-congruence realizability: $v = (1, 0, 0, 0) \in H(e_2^4)$ satisfies $e_2^4(v) = 0$ and
$\#\{i \mid v_i < 0\} = 0 \le 1$, yet is not an eigenvalue vector of any matrix diagonally
congruent to $G(4, 2)$. -/
theorem counterexample_lem_boundary_four_two_one_zero :
    let v : Fin 4 → ℝ := ![1, 0, 0, 0]
    v ∈ hyperbolicConeEsymm 4 2 ∧
      MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 ∧
      #{i : Fin 4 | v i < 0} ≤ 1 ∧
      ¬ ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
        IsDiagonallyCongruent M (genMat 4 2) ∧ IsEigenvalueVec M v := by
  let v : Fin 4 → ℝ := ![1, 0, 0, 0]
  have he1 : MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) = 1 := by
    rw [eval_esymm_fin4_one]; norm_num [v]
  have he2 : MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
    rw [eval_esymm_fin4_two]; norm_num [v]
  have hneg : #{i : Fin 4 | v i < 0} ≤ 1 := by
    have hemp : Finset.univ.filter (fun i : Fin 4 ↦ v i < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by fin_cases i <;> norm_num [v]
    rw [hemp]; simp
  refine ⟨(mem_hyperbolicConeEsymm_four_two_iff v).mpr ⟨by linarith, he2.ge⟩, he2, hneg,
    not_exists_diag_congr_genMat_four_two_of_zero (i := (1 : Fin 4)) (by norm_num [v])⟩

/-- **Counterexample (one negative entry, singular)** to omitting $v_i \ne 0$ in
diagonal-congruence realizability: $v = (-1, 0, 2, 2) \in H(e_2^4)$ satisfies $e_2^4(v) = 0$ and
$\#\{i \mid v_i < 0\} = 1 \le 1$, yet is not an eigenvalue vector of any matrix diagonally
congruent to $G(4, 2)$. -/
theorem counterexample_lem_boundary_four_two_singular :
    let v : Fin 4 → ℝ := ![-1, 0, 2, 2]
    v ∈ hyperbolicConeEsymm 4 2 ∧
      MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 ∧
      #{i : Fin 4 | v i < 0} ≤ 1 ∧
      ¬ ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
        IsDiagonallyCongruent M (genMat 4 2) ∧ IsEigenvalueVec M v := by
  let v : Fin 4 → ℝ := ![-1, 0, 2, 2]
  have he1 : MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 1) = 3 := by
    rw [eval_esymm_fin4_one]; norm_num [v]
  have he2 : MvPolynomial.eval v (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
    rw [eval_esymm_fin4_two]; norm_num [v]
  have hneg : #{i : Fin 4 | v i < 0} ≤ 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ v i < 0) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> norm_num [v]
    rw [hfilt]; simp
  refine ⟨(mem_hyperbolicConeEsymm_four_two_iff v).mpr ⟨by linarith, he2.ge⟩, he2, hneg,
    not_exists_diag_congr_genMat_four_two_of_zero (i := (1 : Fin 4)) (by norm_num [v])⟩

end Papers.arxiv_2012_04031
