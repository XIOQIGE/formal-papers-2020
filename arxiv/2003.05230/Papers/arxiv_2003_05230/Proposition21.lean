/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Huang, Yongtao Li, Lihua Feng,
   Weijun Liu, "Inequalities for generalized matrix function and inner product",
   arXiv:2003.05230 (v2), https://arxiv.org/abs/2003.05230 (Journal of Mathematical Inequalities
   16(1), 143-156, 2022, DOI: 10.7153/jmi-2022-16-11). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_05230.TensorPowers
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Partial Traces and Supporting Tensor-Power Lemmas (`arXiv:2003.05230v2`, Section 2)

This module formalizes the partial-trace constructions of Section 2 ("Partial Generalized Matrix
Functions") of Yang Huang, Yongtao Li, Lihua Feng, and Weijun Liu, *Inequalities for generalized
matrix function and inner product* (`arXiv:2003.05230v2`, 2022), together with additional
supporting lemmas on Kronecker, antisymmetric, and symmetric tensor powers used in Section 2:

1. **Supporting tensor-power lemmas**:
   - Multiplicativity (`tensorPower_mul`, `antisymmPower_mul`, `symmPower_mul`).
   - Trace formulas (`trace_tensorPower`, `trace_antisymmPower`, `trace_symmPower`).
   - Determinant power formulas (`det_tensorPower`, `det_antisymmPower` via Sylvester–Franke with
     exponent $\binom{n-1}{r-1}$, `det_symmPower`, and `det_symmPower_of_isHermitian`), plus a
     concrete `3 × 3` exponent check (`prop21_det_antisymm_exponent_counterexample`).
   - Positive semidefiniteness (`posSemidef_tensorPower`, `posSemidef_antisymmPower`,
     `posSemidef_symmPower`) and Loewner superadditivity (`tensorPower_superadd`,
     `antisymmPower_superadd`, `symmPower_superadd`).
2. **Partial traces ($\mathrm{tr}_1$, $\mathrm{tr}_2$, Section 2, `main.tex:206-262`)**:
   - `firstPartialTrace` and `secondPartialTrace` on block matrices `Matrix (m × n) (m × n) R`,
     their adjoint identities with `1 ⊗ₖ X` and `Y ⊗ₖ 1`, block-sum / block-trace formulas, and
     positive semidefiniteness preservation.

## Main declarations

* `Papers.arxiv_2003_05230.tensorPower_mul`, `Papers.arxiv_2003_05230.antisymmPower_mul`,
  `Papers.arxiv_2003_05230.symmPower_mul`
* `Papers.arxiv_2003_05230.trace_tensorPower`, `Papers.arxiv_2003_05230.trace_antisymmPower`,
  `Papers.arxiv_2003_05230.trace_symmPower`
* `Papers.arxiv_2003_05230.det_tensorPower`, `Papers.arxiv_2003_05230.det_antisymmPower`,
  `Papers.arxiv_2003_05230.det_symmPower`,
  `Papers.arxiv_2003_05230.det_symmPower_of_isHermitian`,
  `Papers.arxiv_2003_05230.prop21_det_antisymm_exponent_counterexample`
* `Papers.arxiv_2003_05230.posSemidef_tensorPower`,
  `Papers.arxiv_2003_05230.posSemidef_antisymmPower`,
  `Papers.arxiv_2003_05230.posSemidef_symmPower`
* `Papers.arxiv_2003_05230.tensorPower_superadd`,
  `Papers.arxiv_2003_05230.antisymmPower_superadd`,
  `Papers.arxiv_2003_05230.symmPower_superadd`
* `Papers.arxiv_2003_05230.firstPartialTrace`, `Papers.arxiv_2003_05230.secondPartialTrace`,
  `Papers.arxiv_2003_05230.firstPartialTrace_eq_sum_diag`,
  `Papers.arxiv_2003_05230.secondPartialTrace_apply_trace`,
  `Papers.arxiv_2003_05230.trace_one_kronecker_mul`,
  `Papers.arxiv_2003_05230.trace_kronecker_one_mul`,
  `Papers.arxiv_2003_05230.posSemidef_firstPartialTrace`,
  `Papers.arxiv_2003_05230.posSemidef_secondPartialTrace`

## Source correspondence

* `arXiv:2003.05230v2` (`main.tex`), Section 2 (lines 206–262):
  - Partial traces $\mathrm{tr}_1$, $\mathrm{tr}_2$ (lines 206–225, 250–258) -> `firstPartialTrace`,
    `secondPartialTrace`, `firstPartialTrace_eq_sum_diag`, `secondPartialTrace_apply_trace`,
    `trace_one_kronecker_mul`, `trace_kronecker_one_mul`, `posSemidef_firstPartialTrace`,
    `posSemidef_secondPartialTrace`
  - Supporting tensor-power properties (used in Lemma 2.1, lines 324–330, and Theorem 2.3) ->
    `tensorPower_mul`, `antisymmPower_mul`, `symmPower_mul`, `trace_tensorPower`,
    `det_tensorPower`, `det_antisymmPower`, `det_symmPower`, `posSemidef_tensorPower`,
    `posSemidef_antisymmPower`, `posSemidef_symmPower`, `tensorPower_superadd`,
    `antisymmPower_superadd`, `symmPower_superadd`
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

namespace Papers.arxiv_2003_05230

/-! ### Supporting Lemmas: Multiplicativity, Traces, Determinants, Positivity, Superadditivity -/

section Proposition21

private lemma exists_unitary_diag_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ),
      U * Uᴴ = 1 ∧ A = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
  let U₀ : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let d : Fin n → ℝ := hA.eigenvalues
  refine ⟨U₀, d, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    exact hspec

private lemma tensorPower_succ_reindex {m n R : Type*} [CommMonoid R] (r : ℕ)
    (A : Matrix m n R) :
    Matrix.reindex (Fin.consEquiv (fun _ : Fin (r + 1) ↦ m)).symm
        (Fin.consEquiv (fun _ : Fin (r + 1) ↦ n)).symm (tensorPower (r + 1) A) =
      A ⊗ₖ tensorPower r A := by
  ext ⟨i, v⟩ ⟨j, u⟩
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Fin.consEquiv_apply, tensorPower_apply, Matrix.kronecker_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

private lemma fin_heq_of_val_eq {a b : ℕ} {x : Fin a} {y : Fin b}
    (hab : a = b) (hval : x.1 = y.1) : x ≍ y := by
  subst hab
  exact heq_of_eq (Fin.ext hval)

/-- Kronecker power is multiplicative: $\otimes^r(AB) = (\otimes^r A)(\otimes^r B)$. -/
theorem tensorPower_mul {l m n R : Type*} [CommSemiring R] [Fintype m] (r : ℕ)
    (A : Matrix l m R) (B : Matrix m n R) :
    tensorPower r (A * B) = tensorPower r A * tensorPower r B := by
  rw [tensorPower_def, tensorPower_def, tensorPower_def, Matrix.kroneckerPower_mul]

/-- Antisymmetric tensor power is multiplicative:
$\wedge^r(AB) = (\wedge^r A)(\wedge^r B)$. -/
theorem antisymmPower_mul {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) :
    antisymmPower r (A * B) = antisymmPower r A * antisymmPower r B := by
  rw [antisymmPower_def, antisymmPower_def, antisymmPower_def, Matrix.compoundMatrix_mul]

/-- Symmetric tensor power is multiplicative:
$\vee^r(AB) = (\vee^r A)(\vee^r B)$. -/
theorem symmPower_mul {n : ℕ} (r : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    symmPower r (A * B) = symmPower r A * symmPower r B := by
  have hcomm := symmProj_commute_tensorPower r B
  calc
    symmPower r (A * B) =
        (symmIsoEmbed r n)ᴴ * (tensorPower r A * tensorPower r B) * symmIsoEmbed r n := by
      rw [symmPower_def, tensorPower_mul]
    _ = (symmIsoEmbed r n)ᴴ * tensorPower r A *
          (symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ) * tensorPower r B * symmIsoEmbed r n := by
      calc
        _ = (symmIsoEmbed r n)ᴴ * (tensorPower r A * tensorPower r B) *
              (symmIsoEmbed r n * (1 : Matrix (Sym (Fin n) r) (Sym (Fin n) r) ℂ)) := by
          rw [Matrix.mul_one]
        _ = (symmIsoEmbed r n)ᴴ * (tensorPower r A * tensorPower r B) *
              (symmIsoEmbed r n * ((symmIsoEmbed r n)ᴴ * symmIsoEmbed r n)) := by
          rw [symmIsoEmbed_conjTranspose_mul_self]
        _ = (symmIsoEmbed r n)ᴴ *
              (tensorPower r A * (tensorPower r B * (symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ))) *
              symmIsoEmbed r n := by simp only [Matrix.mul_assoc]
        _ = (symmIsoEmbed r n)ᴴ *
              (tensorPower r A * ((symmIsoEmbed r n * (symmIsoEmbed r n)ᴴ) * tensorPower r B)) *
              symmIsoEmbed r n := by rw [hcomm.eq]
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = symmPower r A * symmPower r B := by
      simp only [symmPower_def, Matrix.mul_assoc]

/-- Trace of the Kronecker power: $\mathrm{tr}(\otimes^r A) = (\mathrm{tr}\, A)^r = p_r(A)$. -/
theorem trace_tensorPower {m R : Type*} [Fintype m] [CommSemiring R] (r : ℕ) (A : Matrix m m R) :
    (tensorPower r A).trace = powerSumTrace r A := by
  simp only [tensorPower_apply, powerSumTrace_def, Matrix.trace, Matrix.diag]
  exact (Fintype.prod_sum (fun _ : Fin r ↦ fun i : m ↦ A i i)).symm.trans (by simp)

/-- Trace of the antisymmetric power: $\mathrm{tr}(\wedge^r A) = e_r(A)$. -/
theorem trace_antisymmPower {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (antisymmPower r A).trace = elemSymmTrace r A :=
  (elemSymmTrace_def r A).symm

/-- Trace of the symmetric power: $\mathrm{tr}(\vee^r A) = s_r(A)$. -/
theorem trace_symmPower {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (symmPower r A).trace = completeSymmTrace r A :=
  (completeSymmTrace_def r A).symm

/-- Determinant of the Kronecker power: $\det(\otimes^r A) = (\det A)^{r n^{r-1}}$ for an
`n × n` matrix `A` and `1 ≤ r`. -/
theorem det_tensorPower {n : ℕ} {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin n) R) :
    (tensorPower r A).det = A.det ^ (r * n ^ (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  induction k with
  | zero =>
    simp only [Nat.reduceSubDiff, pow_zero, mul_one, pow_one]
    let heq : (Fin 1 → Fin n) ≃ Fin n :=
      { toFun := fun v ↦ v 0
        invFun := fun i _ ↦ i
        left_inv := fun v ↦ by ext x; fin_cases x; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self heq]
    congr 1
    ext i j
    simp [Matrix.reindex_apply, tensorPower_apply, heq]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hreidx :
        (Matrix.reindex (Fin.consEquiv (fun _ : Fin (k + 1 + 1) ↦ Fin n)).symm
          (Fin.consEquiv (fun _ : Fin (k + 1 + 1) ↦ Fin n)).symm
          (tensorPower (k + 1 + 1) A)).det = (tensorPower (k + 1 + 1) A).det :=
      Matrix.det_reindex_self _ _
    rw [← hreidx, tensorPower_succ_reindex, Matrix.det_kronecker, ih hk1]
    simp only [Fintype.card_fin, Fintype.card_fun, ← pow_mul, ← pow_add]
    congr 1
    have hidx : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hidx]
    have hpow : n * n ^ k = n ^ (k + 1) := (pow_succ' n k).symm
    calc
      n ^ (k + 1) + (k + 1) * n ^ k * n = n ^ (k + 1) + (k + 1) * (n * n ^ k) := by ring
      _ = n ^ (k + 1) + (k + 1) * n ^ (k + 1) := by rw [hpow]
      _ = (k + 1 + 1) * n ^ (k + 1) := by ring

/-- Sylvester–Franke compound-matrix determinant identity:
$\det(\wedge^r A) = (\det A)^{\binom{n-1}{r-1}}$ for an `n × n` matrix `A` and `1 ≤ r`. -/
theorem det_antisymmPower {n : ℕ} {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin n) R)
    (instDec : DecidableEq (Fin r ↪o Fin n) := Classical.decEq _) :
    (antisymmPower r A).det = A.det ^ (n - 1).choose (r - 1) := by
  let heq : (Fin r ↪o Fin n) ≃ Fin (n.choose r) :=
    Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n r)
  have hmat : Matrix.reindex heq heq (antisymmPower r A) = Matrix.compound r A := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.compound_apply, antisymmPower_apply, heq]
  have hreidx : (Matrix.reindex heq heq (antisymmPower r A)).det = (antisymmPower r A).det :=
    Matrix.det_reindex_self heq _
  rw [← hreidx, hmat, Matrix.det_compound hr]

/-- Concrete `3 × 3` sanity witness (`n = 3, r = 2, A = 2 • 1`) verifying the Sylvester–Franke
exponent $\binom{n-1}{r-1}$ against $\binom{n-r}{r-1}$:
`(antisymmPower 2 (2 • 1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 64`, which equals
`(det A) ^ ((3 - 1).choose (2 - 1))`, whereas `(det A) ^ ((3 - 2).choose (2 - 1)) = 8 ≠ 64`. -/
theorem prop21_det_antisymm_exponent_counterexample
    (instDec : DecidableEq (Fin 2 ↪o Fin 3) := Classical.decEq _) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • 1
    (antisymmPower 2 A).det = 64 ∧
      (antisymmPower 2 A).det = A.det ^ ((3 - 1).choose (2 - 1)) ∧
      (antisymmPower 2 A).det ≠ A.det ^ ((3 - 2).choose (2 - 1)) := by
  intro A
  have hdetA : A.det = 8 := by
    simp only [A, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  have hdetW : (antisymmPower 2 A).det = 64 := by
    rw [det_antisymmPower (by norm_num : 1 ≤ 2) A instDec, hdetA]
    norm_num
  refine ⟨hdetW, ?_, ?_⟩
  · rw [hdetW, hdetA]; norm_num
  · rw [hdetW, hdetA]; norm_num

private def symSortVec {n r : ℕ} (s : Sym (Fin n) r) : Fin r → Fin n :=
  fun i ↦ (s.1.sort (· ≤ ·))[i.1]'(by
    rw [Multiset.length_sort, s.2]
    exact i.2)

private lemma symSortVec_injective {n r : ℕ} : Function.Injective (@symSortVec n r) := by
  intro s t hst
  apply Subtype.ext
  have hlen_s : (s.1.sort (· ≤ ·)).length = r := by rw [Multiset.length_sort, s.2]
  have hlen_t : (t.1.sort (· ≤ ·)).length = r := by rw [Multiset.length_sort, t.2]
  have hlist : s.1.sort (· ≤ ·) = t.1.sort (· ≤ ·) := by
    refine List.ext_getElem (hlen_s.trans hlen_t.symm) fun i hi1 hi2 ↦ ?_
    exact congrFun hst ⟨i, hlen_s ▸ hi1⟩
  rw [← Multiset.sort_eq s.1 (· ≤ ·), ← Multiset.sort_eq t.1 (· ≤ ·), hlist]

private lemma symSortVec_monotone {n r : ℕ} (s : Sym (Fin n) r) : Monotone (symSortVec s) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s.1 (· ≤ ·)))
      i.1 j.1 (by rw [Multiset.length_sort, s.2]; exact i.2)
      (by rw [Multiset.length_sort, s.2]; exact j.2) hlt

private lemma multiset_ofList_ofFn_symSortVec {n r : ℕ} (s : Sym (Fin n) r) :
    Multiset.ofList (List.ofFn (symSortVec s)) = s.1 := by
  have hlist : List.ofFn (symSortVec s) = s.1.sort (· ≤ ·) := by
    refine List.ext_getElem (by simp [Multiset.length_sort]) fun i hi1 hi2 ↦ ?_
    simp [symSortVec]
  rw [hlist, Multiset.sort_eq]

private lemma sym_val_ofFn {n r : ℕ} (w : Fin r → Fin n) :
    (Sym.ofFn w).1 = ↑(List.ofFn w) :=
  Sym.coe_ofFn w

private lemma symSortVec_le_of_ofFn_le {n r : ℕ} {s t : Sym (Fin n) r}
    {v u : Fin r → Fin n} (hv : Sym.ofFn v = s) (hu : Sym.ofFn u = t)
    (hvu : ∀ k : Fin r, v k ≤ u k) (m : Fin r) :
    symSortVec s m ≤ symSortVec t m := by
  by_contra hlt
  push Not at hlt
  set x := symSortVec t m
  have hcard_t : m.1 + 1 ≤ (Finset.univ.filter (fun i : Fin r ↦ symSortVec t i ≤ x)).card := by
    have hsub : Finset.Iic m ⊆ Finset.univ.filter (fun i : Fin r ↦ symSortVec t i ≤ x) := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact symSortVec_monotone t hi
    have hle := Finset.card_le_card hsub
    simpa [Fin.card_Iic] using hle
  have hcount_eq : ∀ (w : Fin r → Fin n) (q : Sym (Fin n) r), Sym.ofFn w = q →
      (Finset.univ.filter (fun i : Fin r ↦ symSortVec q i ≤ x)).card =
      (Finset.univ.filter (fun k : Fin r ↦ w k ≤ x)).card := by
    intro w q hw
    have hms : (↑(List.ofFn (symSortVec q)) : Multiset (Fin n)) = ↑(List.ofFn w) := by
      rw [multiset_ofList_ofFn_symSortVec, ← hw, sym_val_ofFn]
    have hcp := congrArg (Multiset.countP (fun a : Fin n ↦ decide (a ≤ x))) hms
    simpa [Multiset.coe_countP, List.countP_ofFn] using hcp
  have hcard_u : m.1 + 1 ≤ (Finset.univ.filter (fun k : Fin r ↦ u k ≤ x)).card := by
    rwa [← hcount_eq u t hu]
  have hcard_v : m.1 + 1 ≤ (Finset.univ.filter (fun k : Fin r ↦ v k ≤ x)).card := by
    refine hcard_u.trans (Finset.card_le_card fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hvu k).trans hk
  have hcard_s : m.1 + 1 ≤ (Finset.univ.filter (fun i : Fin r ↦ symSortVec s i ≤ x)).card := by
    rwa [hcount_eq v s hv]
  have hnot_sub : ¬ (Finset.univ.filter (fun i : Fin r ↦ symSortVec s i ≤ x) ⊆ Finset.Iio m) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at hle
    omega
  obtain ⟨i, hi_mem, hi_not_lt⟩ := Finset.not_subset.mp hnot_sub
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
  simp only [Finset.mem_Iio, not_lt] at hi_not_lt
  exact not_le_of_gt hlt ((symSortVec_monotone s hi_not_lt).trans hi_mem)

private lemma symmPower_upperTriangular_of_lt {n r : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {s t : Sym (Fin n) r}
    (hts : toLex (symSortVec t) < toLex (symSortVec s)) :
    (symmPower r T) s t = 0 := by
  simp only [symmPower_def, Matrix.mul_apply, Matrix.conjTranspose_apply, symmIsoEmbed_apply,
    RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hut : Sym.ofFn u = t
  · simp only [hut, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hvs : Sym.ofFn v = s
    · simp only [hvs, ↓reduceIte, tensorPower_apply]
      have hnot_all : ¬ ∀ m : Fin r, symSortVec s m ≤ symSortVec t m := by
        intro hall
        have hle : toLex (symSortVec s) ≤ toLex (symSortVec t) := by
          by_contra hgt
          rw [not_le] at hgt
          rcases hgt with ⟨i, _, hti⟩
          exact not_le_of_gt hti (hall i)
        exact not_le_of_gt hts hle
      have hex_gt : ∃ k : Fin r, u k < v k := by
        by_contra hno
        push Not at hno
        exact hnot_all fun m ↦ symSortVec_le_of_ofFn_le hvs hut hno m
      obtain ⟨k, hkv⟩ := hex_gt
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (hT hkv), mul_zero, zero_mul]
    · simp [hvs]
  · simp [hut]

private lemma symmPower_upperTriangular_diag {n r : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (s : Sym (Fin n) r) :
    (symmPower r T) s s = (s.1.map fun i ↦ T i i).prod := by
  have hdiag_prod : ∀ v : Fin r → Fin n, Sym.ofFn v = s →
      (∏ k : Fin r, T (v k) (v k)) = (s.1.map fun i ↦ T i i).prod := by
    intro v hv
    have hms : (↑(List.ofFn v) : Multiset (Fin n)) = s.1 := by
      rw [← hv, sym_val_ofFn]
    rw [← hms, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have hiso : ∑ v : Fin r → Fin n,
      (starRingEnd ℂ) (symmIsoEmbed r n v s) * symmIsoEmbed r n v s = 1 := by
    have h1 := congrFun (congrFun (symmIsoEmbed_conjTranspose_mul_self r n) s) s
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using h1
  simp only [symmPower_def, Matrix.mul_apply, Matrix.conjTranspose_apply, symmIsoEmbed_apply,
    RCLike.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ v : Fin r → Fin n,
      (∑ u : Fin r → Fin n,
        (starRingEnd ℂ) (if Sym.ofFn v = s then
          ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0) *
        tensorPower r T v u *
        (if Sym.ofFn u = s then
          ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0)) =
      ((starRingEnd ℂ) (symmIsoEmbed r n v s) * symmIsoEmbed r n v s) *
        (s.1.map fun i ↦ T i i).prod := by
    intro v
    simp only [symmIsoEmbed_apply]
    by_cases hvs : Sym.ofFn v = s
    · simp only [hvs, ↓reduceIte]
      have hinner : (∑ u : Fin r → Fin n,
          (starRingEnd ℂ)
            ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ *
          tensorPower r T v u *
          (if Sym.ofFn u = s then
            ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ else 0)) =
          ((starRingEnd ℂ)
            ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹ *
           ((Real.sqrt (Fintype.card {w : Fin r → Fin n // Sym.ofFn w = s}) : ℝ) : ℂ)⁻¹) *
            (∏ k : Fin r, T (v k) (v k)) := by
        rw [Finset.sum_eq_single v]
        · simp only [hvs, ↓reduceIte, tensorPower_apply]
          ring
        · intro u _ huv
          by_cases hus : Sym.ofFn u = s
          · simp only [hus, ↓reduceIte, tensorPower_apply]
            have hnot_le : ¬ ∀ k : Fin r, v k ≤ u k := by
              intro hle
              apply huv
              funext k
              have hms : (↑(List.ofFn v) : Multiset (Fin n)) = ↑(List.ofFn u) := by
                have h1 : (↑(List.ofFn v) : Multiset (Fin n)) = s.1 := by
                  rw [← hvs, sym_val_ofFn]
                have h2 : (↑(List.ofFn u) : Multiset (Fin n)) = s.1 := by
                  rw [← hus, sym_val_ofFn]
                exact h1.trans h2.symm
              have hsum := congrArg
                (fun m : Multiset (Fin n) ↦ (m.map fun i : Fin n ↦ (i : ℕ)).sum) hms
              simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
                List.sum_ofFn] at hsum
              have heq_nat := (Finset.sum_eq_sum_iff_of_le
                (fun i _ ↦ Fin.le_def.mp (hle i))).mp hsum k (Finset.mem_univ k)
              exact (Fin.ext heq_nat).symm
            push Not at hnot_le
            obtain ⟨k, huk⟩ := hnot_le
            rw [Finset.prod_eq_zero (Finset.mem_univ k) (hT huk), mul_zero, zero_mul]
          · simp [hus]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, hdiag_prod v hvs]
    · simp [hvs]
  simp_rw [hterm, ← Finset.sum_mul, hiso, one_mul]

/-- Determinant of the symmetric tensor power:
$\det(\vee^r A) = (\det A)^{\binom{n+r-1}{r-1}}$ (equivalently
$(\det A)^{\frac{r}{n}\binom{n+r-1}{r}}$) for an arbitrary `n × n` complex matrix `A` with
`1 ≤ r`. -/
theorem det_symmPower {n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (symmPower r A).det = A.det ^ (n + r - 1).choose (r - 1) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T := star U * A * U
  have hU_conj : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hT_sym : symmPower r T = symmPower r Uᴴ * symmPower r A * symmPower r U := by
    simp only [T, Matrix.star_eq_conjTranspose, symmPower_mul]
  have hdetU : (symmPower r Uᴴ).det * (symmPower r U).det = 1 := by
    rw [← Matrix.det_mul, ← symmPower_mul, hU_conj, symmPower_def, tensorPower_def,
      Matrix.kroneckerPower_one, Matrix.mul_one, symmIsoEmbed_conjTranspose_mul_self,
      Matrix.det_one]
  have hdet_eq : (symmPower r T).det = (symmPower r A).det := by
    rw [hT_sym, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul]
  let : LinearOrder (Sym (Fin n) r) :=
    LinearOrder.lift' (fun s : Sym (Fin n) r ↦ toLex (symSortVec s))
      (Function.Injective.comp toLex.injective symSortVec_injective)
  have htri : (symmPower r T).IsUpperTriangular :=
    fun s t hts ↦ symmPower_upperTriangular_of_lt hT hts
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular htri,
    Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  refine (Finset.prod_congr rfl fun s _ ↦ symmPower_upperTriangular_diag hT s).trans ?_
  have hcomb : (∏ s : Sym (Fin n) r, (s.1.map fun i ↦ T i i).prod) =
      (∏ i : Fin n, T i i) ^ (n + r - 1).choose (r - 1) := by
    have hcount_sum : ∀ i : Fin n,
        (∑ s : Sym (Fin n) r, Multiset.count i s.1) = (n + r - 1).choose (r - 1) := by
      have hsymm : ∀ i j : Fin n,
          (∑ s : Sym (Fin n) r, Multiset.count i s.1) =
          (∑ s : Sym (Fin n) r, Multiset.count j s.1) := by
        intro i j
        let φ : Sym (Fin n) r ≃ Sym (Fin n) r := Sym.equivCongr (Equiv.swap i j)
        refine Eq.trans ?_ (Equiv.sum_comp φ (fun s ↦ Multiset.count j s.1))
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcnt : ∀ m : Multiset (Fin n),
            Multiset.count j (m.map (Equiv.swap i j)) = Multiset.count i m := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a m ih =>
            simp only [Multiset.map_cons, Multiset.count_cons, ih]
            congr 1
            by_cases hia : a = i <;> by_cases hja : a = j
            · subst hia; simp [hja]
            · subst hia; simp
            · subst hja; simp [hia, Ne.symm hia]
            · simp [Equiv.swap_apply_def, hia, hja, Ne.symm hia, Ne.symm hja]
        simpa [φ] using (hcnt s.1).symm
      have hcard_sum : ∀ m : Multiset (Fin n),
          (∑ j : Fin n, Multiset.count j m) = m.card := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have htot : ∀ i : Fin n,
          (∑ s : Sym (Fin n) r, Multiset.count i s.1) * n =
          (n + r - 1).choose (r - 1) * n := by
        intro i
        have h1 : (∑ s : Sym (Fin n) r, Multiset.count i s.1) * n =
            ∑ j : Fin n, ∑ s : Sym (Fin n) r, Multiset.count j s.1 := by
          rw [Finset.sum_congr rfl (fun j _ ↦ (hsymm i j).symm), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        rw [h1, Finset.sum_comm]
        simp_rw [hcard_sum]
        have hs_card : ∀ s : Sym (Fin n) r, s.1.card = r := fun s ↦ s.2
        simp_rw [hs_card]
        rw [Finset.sum_const, Finset.card_univ, Sym.card_sym_fin_eq_multichoose,
          Nat.multichoose_eq, smul_eq_mul]
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
        have hch := Nat.choose_succ_right_eq (n + (r' + 1) - 1) r'
        have hsub : n + (r' + 1) - 1 - r' = n := by omega
        rw [hsub] at hch
        simpa [Nat.succ_sub_one] using hch
      intro i
      exact Nat.mul_right_cancel i.pos (htot i)
    have hexp : ∀ m : Multiset (Fin n),
        (m.map fun i ↦ T i i).prod = ∏ i : Fin n, T i i ^ Multiset.count i m := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        have herase :
            (∏ i ∈ Finset.univ.erase a, T i i ^ Multiset.count i (a ::ₘ m)) =
            ∏ i ∈ Finset.univ.erase a, T i i ^ Multiset.count i m :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
        calc
          T a a * (T a a ^ Multiset.count a m *
              ∏ i ∈ Finset.univ.erase a, T i i ^ Multiset.count i m) =
            (T a a * T a a ^ Multiset.count a m) *
              ∏ i ∈ Finset.univ.erase a, T i i ^ Multiset.count i (a ::ₘ m) := by
            rw [← mul_assoc, herase]
          _ = T a a ^ (Multiset.count a m + 1) *
              ∏ i ∈ Finset.univ.erase a, T i i ^ Multiset.count i (a ::ₘ m) := by
            rw [pow_succ']
          _ = ∏ i : Fin n, T i i ^ Multiset.count i (a ::ₘ m) := by
            rw [← Multiset.count_cons_self a m]
            exact Finset.mul_prod_erase Finset.univ
              (fun i : Fin n ↦ T i i ^ Multiset.count i (a ::ₘ m)) (Finset.mem_univ a)
    have hprod_comm : ∀ S : Finset (Sym (Fin n) r),
        (∏ s ∈ S, ∏ i : Fin n, T i i ^ Multiset.count i s.1) =
        ∏ i : Fin n, ∏ s ∈ S, T i i ^ Multiset.count i s.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, ih, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_insert ha]
    refine Eq.trans (Finset.prod_congr rfl fun (s : Sym (Fin n) r) _ ↦ hexp ↑s) ?_
    refine Eq.trans (hprod_comm Finset.univ) ?_
    refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
      (Finset.prod_pow Finset.univ ((n + r - 1).choose (r - 1)) (fun i : Fin n ↦ T i i))
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (f := fun s : Sym (Fin n) r ↦ Multiset.count i ↑s) (T i i)).trans
      (congrArg _ (hcount_sum i))
  exact hcomb

/-- Hermitian specialization of `det_symmPower`. -/
theorem det_symmPower_of_isHermitian {n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℂ} (_ : A.IsHermitian) :
    (symmPower r A).det = A.det ^ (n + r - 1).choose (r - 1) :=
  det_symmPower hr A

/-- If `A` is positive semidefinite, then `tensorPower r A` is positive semidefinite. -/
theorem posSemidef_tensorPower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (r : ℕ) : (tensorPower r A).PosSemidef := by
  induction r with
  | zero =>
    have h1 : tensorPower 0 A = 1 := by
      ext v u
      simp [tensorPower_apply, Matrix.one_apply, Subsingleton.elim v u]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ r ih =>
    let e := (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin n)).symm
    have heq : tensorPower (r + 1) A =
        (Matrix.reindex e e (tensorPower (r + 1) A)).submatrix e e := by
      ext i j; simp
    rw [heq, tensorPower_succ_reindex]
    exact (hA.kronecker ih).submatrix e

/-- If `A` is positive semidefinite, then `antisymmPower r A` is positive semidefinite. -/
theorem posSemidef_antisymmPower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (r : ℕ) : (antisymmPower r A).PosSemidef := by
  rw [antisymmPower_def]
  exact hA.compoundMatrix_posSemidef r

/-- If `A` is positive semidefinite, then `symmPower r A` is positive semidefinite. -/
theorem posSemidef_symmPower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (r : ℕ) : (symmPower r A).PosSemidef := by
  rw [symmPower_def]
  exact (posSemidef_tensorPower hA r).conjTranspose_mul_mul_same (symmIsoEmbed r n)

/-- Superadditivity of Kronecker powers for `1 ≤ r` (used in Lemma 2.1, `main.tex:324-330`):
$\otimes^r(A + B) \ge \otimes^r A + \otimes^r B$. -/
theorem tensorPower_superadd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    tensorPower r A + tensorPower r B ≤ tensorPower r (A + B) := by
  rw [Matrix.le_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  induction k with
  | zero =>
    have heq : tensorPower 1 (A + B) - (tensorPower 1 A + tensorPower 1 B) = 0 := by
      ext v u
      simp [tensorPower_apply]
    rw [heq]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    let e := (Fin.consEquiv (fun _ : Fin (k + 1 + 1) ↦ Fin n)).symm
    have hreidx :
        (Matrix.reindex e e (tensorPower (k + 1 + 1) (A + B) -
          (tensorPower (k + 1 + 1) A + tensorPower (k + 1 + 1) B))).PosSemidef := by
      have hsplit : Matrix.reindex e e (tensorPower (k + 1 + 1) (A + B) -
          (tensorPower (k + 1 + 1) A + tensorPower (k + 1 + 1) B)) =
          ((A + B) ⊗ₖ tensorPower (k + 1) (A + B)) -
            (A ⊗ₖ tensorPower (k + 1) A + B ⊗ₖ tensorPower (k + 1) B) := by
        ext ⟨i, v⟩ ⟨j, u⟩
        have h1 := congrFun (congrFun (tensorPower_succ_reindex (k + 1) (A + B)) (i, v)) (j, u)
        have h2 := congrFun (congrFun (tensorPower_succ_reindex (k + 1) A) (i, v)) (j, u)
        have h3 := congrFun (congrFun (tensorPower_succ_reindex (k + 1) B) (i, v)) (j, u)
        simp only [Matrix.reindex_apply, Matrix.sub_apply, Matrix.add_apply] at h1 h2 h3 ⊢
        exact congrArg₂ (fun x y ↦ x - y) h1 (congrArg₂ (fun x y ↦ x + y) h2 h3)
      rw [hsplit]
      have hid : ((A + B) ⊗ₖ tensorPower (k + 1) (A + B)) -
          (A ⊗ₖ tensorPower (k + 1) A + B ⊗ₖ tensorPower (k + 1) B) =
          ((A + B) ⊗ₖ
            (tensorPower (k + 1) (A + B) - (tensorPower (k + 1) A + tensorPower (k + 1) B))) +
          (A ⊗ₖ tensorPower (k + 1) B) + (B ⊗ₖ tensorPower (k + 1) A) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
        ring
      rw [hid]
      exact (((hA.add hB).kronecker (ih hk1)).add
        (hA.kronecker (posSemidef_tensorPower hB (k + 1)))).add
        (hB.kronecker (posSemidef_tensorPower hA (k + 1)))
    have heq : tensorPower (k + 1 + 1) (A + B) -
        (tensorPower (k + 1 + 1) A + tensorPower (k + 1 + 1) B) =
        (Matrix.reindex e e (tensorPower (k + 1 + 1) (A + B) -
          (tensorPower (k + 1 + 1) A + tensorPower (k + 1 + 1) B))).submatrix e e := by
      ext i j; simp
    rw [heq]
    exact hreidx.submatrix e

/-- Superadditivity of antisymmetric powers for `1 ≤ r`:
$\wedge^r(A + B) \ge \wedge^r A + \wedge^r B$. -/
theorem antisymmPower_superadd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    antisymmPower r A + antisymmPower r B ≤ antisymmPower r (A + B) := by
  rw [Matrix.le_iff, antisymmPower_eq_conj, antisymmPower_eq_conj, antisymmPower_eq_conj]
  have hid : (antisymmIsoEmbed r n)ᴴ * tensorPower r (A + B) * antisymmIsoEmbed r n -
      ((antisymmIsoEmbed r n)ᴴ * tensorPower r A * antisymmIsoEmbed r n +
        (antisymmIsoEmbed r n)ᴴ * tensorPower r B * antisymmIsoEmbed r n) =
      (antisymmIsoEmbed r n)ᴴ * (tensorPower r (A + B) - (tensorPower r A + tensorPower r B)) *
        antisymmIsoEmbed r n := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hid]
  exact ((Matrix.le_iff.mp (tensorPower_superadd hA hB hr)).conjTranspose_mul_mul_same
    (antisymmIsoEmbed r n))

/-- Superadditivity of symmetric powers for `1 ≤ r`:
$\vee^r(A + B) \ge \vee^r A + \vee^r B$. -/
theorem symmPower_superadd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    symmPower r A + symmPower r B ≤ symmPower r (A + B) := by
  rw [Matrix.le_iff, symmPower_def, symmPower_def, symmPower_def]
  have hid : (symmIsoEmbed r n)ᴴ * tensorPower r (A + B) * symmIsoEmbed r n -
      ((symmIsoEmbed r n)ᴴ * tensorPower r A * symmIsoEmbed r n +
        (symmIsoEmbed r n)ᴴ * tensorPower r B * symmIsoEmbed r n) =
      (symmIsoEmbed r n)ᴴ * (tensorPower r (A + B) - (tensorPower r A + tensorPower r B)) *
        symmIsoEmbed r n := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hid]
  exact ((Matrix.le_iff.mp (tensorPower_superadd hA hB hr)).conjTranspose_mul_mul_same
    (symmIsoEmbed r n))

end Proposition21

/-! ### Partial traces $\mathrm{tr}_1$ and $\mathrm{tr}_2$ -/

section PartialTraces

/-- The first partial trace $\mathrm{tr}_1(A) \in \mathbb{M}_n$ of a block matrix
$A \in \mathbb{M}_m(\mathbb{M}_n)$, defined via `Matrix.partialTraceLeft`. -/
def firstPartialTrace {m n R : Type*} [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : Matrix n n R :=
  A.partialTraceLeft

/-- Definitional equation for `firstPartialTrace`. -/
theorem firstPartialTrace_def {m n R : Type*} [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    firstPartialTrace A = A.partialTraceLeft := by
  unfold firstPartialTrace; rfl

/-- Entrywise evaluation of `firstPartialTrace`: $(\mathrm{tr}_1(A))_{rs} = \sum_i A_{(i,r),(i,s)}$.
-/
@[simp, grind =]
theorem firstPartialTrace_apply {m n R : Type*} [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) (r s : n) :
    firstPartialTrace A r s = ∑ i : m, A (i, r) (i, s) := by
  rw [firstPartialTrace_def, Matrix.partialTraceLeft_apply]

/-- The second partial trace $\mathrm{tr}_2(A) \in \mathbb{M}_m$ of a block matrix
$A \in \mathbb{M}_m(\mathbb{M}_n)$, defined via `Matrix.partialTraceRight`. -/
def secondPartialTrace {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : Matrix m m R :=
  A.partialTraceRight

/-- Definitional equation for `secondPartialTrace`. -/
theorem secondPartialTrace_def {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    secondPartialTrace A = A.partialTraceRight := by
  unfold secondPartialTrace; rfl

/-- Entrywise evaluation of `secondPartialTrace`:
$(\mathrm{tr}_2(A))_{ij} = \sum_k A_{(i,k),(j,k)}$. -/
@[simp, grind =]
theorem secondPartialTrace_apply {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) (i j : m) :
    secondPartialTrace A i j = ∑ k : n, A (i, k) (j, k) := by
  rw [secondPartialTrace_def, Matrix.partialTraceRight_apply]

/-- Visualized block-sum formula $\mathrm{tr}_1(A) = \sum_{i} A_{ii}$. -/
theorem firstPartialTrace_eq_sum_diag {m n R : Type*} [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    firstPartialTrace A = ∑ i : m, Matrix.of fun r s : n ↦ A (i, r) (i, s) := by
  ext r s
  simp [Matrix.sum_apply]

/-- Visualized block-trace formula $(\mathrm{tr}_2(A))_{ij} = \mathrm{tr}(A_{ij})$. -/
theorem secondPartialTrace_apply_trace {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) (i j : m) :
    secondPartialTrace A i j = (Matrix.of fun r s : n ↦ A (i, r) (j, s)).trace :=
  secondPartialTrace_apply A i j

/-- Adjoint characterization of `firstPartialTrace`:
$\mathrm{tr}((I_m \otimes X) A) = \mathrm{tr}(X \, \mathrm{tr}_1(A))$. -/
theorem trace_one_kronecker_mul {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Semiring R] (X : Matrix n n R) (A : Matrix (m × n) (m × n) R) :
    ((1 : Matrix m m R) ⊗ₖ X * A).trace = (X * firstPartialTrace A).trace := by
  rw [← Matrix.trace_partialTraceLeft ((1 : Matrix m m R) ⊗ₖ X * A),
    Matrix.partialTraceLeft_one_kronecker_mul, firstPartialTrace_def]

/-- Adjoint characterization of `secondPartialTrace`:
$\mathrm{tr}((Y \otimes I_n) A) = \mathrm{tr}(Y \, \mathrm{tr}_2(A))$. -/
theorem trace_kronecker_one_mul {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [CommSemiring R] (Y : Matrix m m R) (A : Matrix (m × n) (m × n) R) :
    (Y ⊗ₖ (1 : Matrix n n R) * A).trace = (Y * secondPartialTrace A).trace := by
  rw [← Matrix.trace_partialTraceRight (Y ⊗ₖ (1 : Matrix n n R) * A),
    Matrix.partialTraceRight_kronecker_one_mul, secondPartialTrace_def]

/-- If `A` is positive semidefinite, then `firstPartialTrace A` is positive semidefinite. -/
theorem posSemidef_firstPartialTrace {m n R : Type*} [Fintype m] [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix (m × n) (m × n) R} (hA : A.PosSemidef) :
    (firstPartialTrace A).PosSemidef :=
  hA.partialTraceLeft

/-- If `A` is positive semidefinite, then `secondPartialTrace A` is positive semidefinite. -/
theorem posSemidef_secondPartialTrace {m n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix (m × n) (m × n) R} (hA : A.PosSemidef) :
    (secondPartialTrace A).PosSemidef :=
  hA.partialTraceRight

end PartialTraces

end Papers.arxiv_2003_05230
