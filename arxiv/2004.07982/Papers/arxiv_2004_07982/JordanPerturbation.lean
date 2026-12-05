module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Factors for
   Describing the Control Ability of Linear Discrete-time Systems", arXiv:2004.07982 (v1),
   https://arxiv.org/abs/2004.07982v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07982.ControlAbilityAndDistinct
public import Papers.arxiv_2004_07982.JordanInvariance

import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Jordan Confluence Perturbation and Single-Block Infinite-Time Volume (Theorem 4)

Formalizes the eigenvalue-confluence perturbation proof and Theorem 4 (`c3bt01`, Eq. `eq:e3d019`,
`paper04.tex:443-592`) of `arXiv:2004.07982v1` using standard Lean axioms:

1. **Negative-binomial series**: `hasSum_choose_add_mul_pow`, `summable_choose_add_mul_pow`.
2. **Confluence perturbation algebra**: `perturbedBlock`, `perturbedDiagP`, `perturbedBeta`,
   explicit similarity `perturbedBlock_mul_perturbedDiagP`, determinant `perturbedDiagP_det`, and
   exact backward-triangular solution `perturbedDiagP_mulVec_perturbedBeta`.
3. **Uniform entrywise domination and `Δ → 0⁺` limit**: `entrywise_le_pow_of_nonneg`,
   `perturbedJordanMatrix`, summability for `upperJordanBlock` and `jordanNormalMatrix`, and
   Tannery dominated convergence `tendsto_toReal_volume_zonotopeInf_perturbedJordanMatrix`.
4. **Theorem 4 (`c3bt01`, Eq. `eq:e3d019`)**: `volume_zonotopeInf_upperJordanBlock`,
   `toReal_volume_zonotopeInf_upperJordanBlock`, `volume_zonotopeInf_upperJordanBlock_eq_zero`,
   `volume_symmZonotopeInf_upperJordanBlock`, and similarity / left-eigenvector forms
   `volume_zonotopeInf_similar_upperJordanBlock`, `volume_symmZonotopeInf_similar_upperJordanBlock`,
   `volume_zonotopeInf_similar_upperJordanBlock_leftEig`, and
   `volume_symmZonotopeInf_similar_upperJordanBlock_leftEig`, plus `theorem4_witness_fin_two`.

## Source correspondence

* Section 3.2 (`paper04.tex:443-592`): Theorem 4 (, Eq. ),
  confluence perturbation (–), and general Jordan similarity
  form (`paper04.tex:589-592`). In Eq. , `b_n^n` is corrected to `|b_n|^n` as
  in `paper04.tex:568`, and `(q_n b_n)^n` in `paper04.tex:590` is formalized as `Q (m - 1) ⬝ᵥ b`.
-/

public section

open scoped ENNReal BigOperators Matrix Topology
open MeasureTheory Set Finset

namespace Papers.arxiv_2004_07982

/-! ### 1. Negative Binomial Series Helpers -/

section NegativeBinomial

/-- Negative-binomial power series: for `0 ≤ lam < 1` and `s : ℕ`,
`∑' m : ℕ, ((m + s).choose s : ℝ) * lam ^ m = (1 - lam)⁻¹ ^ (s + 1)`. -/
theorem hasSum_choose_add_mul_pow (s : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun m : ℕ ↦ ((m + s).choose s : ℝ) * lam ^ m) ((1 - lam)⁻¹ ^ (s + 1)) := by
  induction s with
  | zero => simpa using hasSum_geometric_of_lt_one h0 h1
  | succ s ih =>
    have hf : Summable (fun k : ℕ ↦ ‖((k + s).choose s : ℝ) * lam ^ k‖) :=
      ih.summable.congr fun k ↦
        (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 k))).symm
    have hg : Summable (fun l : ℕ ↦ ‖lam ^ l‖) :=
      (summable_geometric_of_lt_one h0 h1).congr fun l ↦
        (Real.norm_of_nonneg (pow_nonneg h0 l)).symm
    have hmul := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [ih.tsum_eq, tsum_geometric_of_lt_one h0 h1, ← pow_succ] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hsum_eq :
        (∑ k ∈ Finset.range (n + 1), ((k + s).choose s : ℝ) * lam ^ k * lam ^ (n - k)) =
          ∑ k ∈ Finset.range (n + 1), ((k + s).choose s : ℝ) * lam ^ n :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hsum_eq, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose, add_assoc]

/-- Summability of `((m + s).choose s : ℝ) * lam ^ m` for `0 ≤ lam < 1`. -/
theorem summable_choose_add_mul_pow (s : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Summable (fun m : ℕ ↦ ((m + s).choose s : ℝ) * lam ^ m) :=
  (hasSum_choose_add_mul_pow s h0 h1).summable

private lemma summable_choose_mul_pow_sub (d : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Summable (fun m : ℕ ↦ (m.choose d : ℝ) * lam ^ (m - d)) := by
  rw [← summable_nat_add_iff d]
  simpa [Nat.add_sub_cancel] using summable_choose_add_mul_pow d h0 h1

end NegativeBinomial

/-! ### 2. Confluence Perturbation Matrix Algebra -/

section ConfluenceAlgebra

/-- Distinct-eigenvalue Jordan perturbation block (`eq:e3d020`, `paper04.tex:450-458`) with
diagonal `lam + i * Δ` and superdiagonal `1`s. -/
noncomputable def perturbedBlock (m : ℕ) (lam Δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ lam + i.1 * Δ) + TauCeti.superdiagonalShift m

/-- Definitional unfolding of `perturbedBlock`. -/
theorem perturbedBlock_def (m : ℕ) (lam Δ : ℝ) :
    perturbedBlock m lam Δ =
      Matrix.diagonal (fun i : Fin m ↦ lam + i.1 * Δ) + TauCeti.superdiagonalShift m := by
  rfl

/-- Entrywise evaluation of `perturbedBlock`. -/
@[simp]
theorem perturbedBlock_apply (m : ℕ) (lam Δ : ℝ) (i j : Fin m) :
    perturbedBlock m lam Δ i j =
      if i = j then lam + i.1 * Δ else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [perturbedBlock_def, Matrix.add_apply, Matrix.diagonal_apply, TauCeti.superdiagonalShift_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- At `Δ = 0`, `perturbedBlock m lam 0` reduces to `Matrix.upperJordanBlock m lam`. -/
theorem perturbedBlock_zero (m : ℕ) (lam : ℝ) :
    perturbedBlock m lam 0 = Matrix.upperJordanBlock m lam := by
  ext i j; simp [Matrix.upperJordanBlock_apply]

/-- Upper-triangular eigenvector matrix `P` (`paper04.tex:466-480`) diagonalizing
`perturbedBlock m lam Δ` when `Δ ≠ 0`. -/
noncomputable def perturbedDiagP (m : ℕ) (Δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then ((Nat.factorial j.1 : ℝ) / (Nat.factorial (j.1 - i.1) : ℝ)) * Δ ^ i.1 else 0

/-- Definitional unfolding of `perturbedDiagP`. -/
theorem perturbedDiagP_def (m : ℕ) (Δ : ℝ) :
    perturbedDiagP m Δ = Matrix.of fun i j ↦
      if i.1 ≤ j.1 then
        ((Nat.factorial j.1 : ℝ) / (Nat.factorial (j.1 - i.1) : ℝ)) * Δ ^ i.1
      else 0 := by
  rfl

/-- Entrywise evaluation of `perturbedDiagP`. -/
@[simp]
theorem perturbedDiagP_apply (m : ℕ) (Δ : ℝ) (i j : Fin m) :
    perturbedDiagP m Δ i j =
      if i.1 ≤ j.1 then
        ((Nat.factorial j.1 : ℝ) / (Nat.factorial (j.1 - i.1) : ℝ)) * Δ ^ i.1
      else 0 := by
  rfl

/-- Intertwining identity `perturbedBlock m lam Δ * perturbedDiagP m Δ =
perturbedDiagP m Δ * Matrix.diagonal (fun i ↦ lam + i.1 * Δ)` (`paper04.tex:464-488`), valid
for all `Δ : ℝ`. -/
theorem perturbedBlock_mul_perturbedDiagP (m : ℕ) (lam Δ : ℝ) :
    perturbedBlock m lam Δ * perturbedDiagP m Δ =
      perturbedDiagP m Δ * Matrix.diagonal (fun i : Fin m ↦ lam + i.1 * Δ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  by_cases hji : j.1 < i.1
  · have hnot : ¬ i.1 ≤ j.1 := by omega
    conv_rhs => rw [perturbedDiagP_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [perturbedBlock_apply, perturbedDiagP_apply]
    split_ifs with hik hk1 hk2 <;> simp_all; omega
  · have hij : i.1 ≤ j.1 := by omega
    by_cases heq : i = j
    · subst heq
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hki
        rw [perturbedBlock_apply, perturbedDiagP_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hki)]
        split_ifs <;> first | omega | simp
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    · have hilt : i.1 < j.1 := Nat.lt_of_le_of_ne hij fun h ↦ heq (Fin.ext h)
      let i' : Fin m := ⟨i.1 + 1, by have := j.isLt; omega⟩
      have hne_ii' : i ≠ i' := Fin.ne_of_val_ne (by dsimp [i']; omega)
      have hi'j : i'.1 ≤ j.1 := by dsimp [i']; omega
      have hsub : (∑ k : Fin m, perturbedBlock m lam Δ i k * perturbedDiagP m Δ k j) =
          perturbedBlock m lam Δ i i * perturbedDiagP m Δ i j +
            perturbedBlock m lam Δ i i' * perturbedDiagP m Δ i' j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_eq_single i']
        · intro k hk hki'
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hval : (k : ℕ) ≠ i.1 + 1 := fun h ↦ hki' (Fin.ext h)
          simp [perturbedBlock_apply, hki.symm, hval]
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr ⟨hne_ii'.symm, mem_univ i'⟩))
      rw [hsub, perturbedBlock_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        perturbedBlock_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ii'),
        ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : i'.1 = i.1 + 1) h), one_mul,
        perturbedDiagP_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
        perturbedDiagP_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi'j h)]
      have hfac_eq : (Nat.factorial (j.1 - i.1) : ℝ) =
          ((j.1 - i.1 : ℕ) : ℝ) * (Nat.factorial (j.1 - i'.1) : ℝ) := by
        rw [show j.1 - i.1 = (j.1 - i'.1) + 1 by dsimp [i']; omega, Nat.factorial_succ,
          Nat.cast_mul]
      have hpow : Δ ^ i'.1 = Δ * Δ ^ i.1 := by dsimp [i']; rw [pow_succ']
      rw [hpow, hfac_eq, Nat.cast_sub hij]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j.1 - i'.1)),
        sub_ne_zero.mpr (Nat.cast_lt.mpr hilt).ne']
      ring

/-- Determinant formula `(perturbedDiagP m Δ).det = (∏ i : Fin m, i!) * Δ ^ (m * (m - 1) / 2)`
(`paper04.tex:481`). -/
theorem perturbedDiagP_det (m : ℕ) (Δ : ℝ) :
    (perturbedDiagP m Δ).det = (∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * Δ ^ (m * (m - 1) / 2) := by
  have hut : (perturbedDiagP m Δ).IsUpperTriangular := fun i j hij ↦ by
    have hnot : ¬ i.1 ≤ j.1 := by have h : (j : ℕ) < (i : ℕ) := hij; omega
    simp [perturbedDiagP_apply, hnot]
  rw [Matrix.det_of_isUpperTriangular hut]
  have hdiag : (∏ i : Fin m, perturbedDiagP m Δ i i) =
      ∏ i : Fin m, (Nat.factorial i.1 : ℝ) * Δ ^ i.1 :=
    Finset.prod_congr rfl fun i _ ↦ by simp [perturbedDiagP_apply]
  rw [hdiag, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]

/-- When `Δ ≠ 0`, `perturbedDiagP m Δ` is invertible (`IsUnit`). -/
theorem perturbedDiagP_isUnit (m : ℕ) {Δ : ℝ} (hΔ : Δ ≠ 0) : IsUnit (perturbedDiagP m Δ) := by
  rw [Matrix.isUnit_iff_isUnit_det, perturbedDiagP_det]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (IsUnit.pow _ (Ne.isUnit hΔ))

/-- Explicit inverse solution `perturbedBeta = (perturbedDiagP m Δ)⁻¹ *ᵥ singleLastVec m val`
(`eq:e3d025`, `paper04.tex:520`). -/
noncomputable def perturbedBeta (m : ℕ) (Δ val : ℝ) (i : Fin m) : ℝ :=
  (-1 : ℝ) ^ (m - 1 - i.1) * val /
    ((Nat.factorial i.1 : ℝ) * (Nat.factorial (m - 1 - i.1) : ℝ) * Δ ^ (m - 1))

/-- Definitional unfolding of `perturbedBeta`. -/
theorem perturbedBeta_def (m : ℕ) (Δ val : ℝ) :
    perturbedBeta m Δ val = fun i : Fin m ↦
      (-1 : ℝ) ^ (m - 1 - i.1) * val /
        ((Nat.factorial i.1 : ℝ) * (Nat.factorial (m - 1 - i.1) : ℝ) * Δ ^ (m - 1)) := by
  rfl

/-- Entrywise evaluation of `perturbedBeta`. -/
@[simp]
theorem perturbedBeta_apply (m : ℕ) (Δ val : ℝ) (i : Fin m) :
    perturbedBeta m Δ val i =
      (-1 : ℝ) ^ (m - 1 - i.1) * val /
        ((Nat.factorial i.1 : ℝ) * (Nat.factorial (m - 1 - i.1) : ℝ) * Δ ^ (m - 1)) := by
  rfl

/-- Verification that `perturbedDiagP m Δ *ᵥ perturbedBeta m Δ val = singleLastVec m val` for
`0 < m` and `Δ ≠ 0` (`eq:e3d024`–`eq:e3d025`, `paper04.tex:494-558`). -/
theorem perturbedDiagP_mulVec_perturbedBeta {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : Δ ≠ 0) (val : ℝ) :
    perturbedDiagP m Δ *ᵥ perturbedBeta m Δ val = singleLastVec m val := by
  ext i
  rw [Matrix.mulVec, dotProduct, singleLastVec_apply]
  have hi_le : i.1 ≤ m - 1 := by have := i.isLt; omega
  let d : ℕ := m - 1 - i.1
  have hd_add : i.1 + d = m - 1 := by dsimp [d]; omega
  have hfilt : (∑ j : Fin m, perturbedDiagP m Δ i j * perturbedBeta m Δ val j) =
      ∑ j ∈ Finset.Ici i, perturbedDiagP m Δ i j * perturbedBeta m Δ val j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
    intro j _ hj
    rw [perturbedDiagP_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Ici.mpr (Fin.le_def.mpr h)) hj), zero_mul]
  have hsum_range :
      (∑ j ∈ Finset.Ici i, perturbedDiagP m Δ i j * perturbedBeta m Δ val j) =
        (val / ((Nat.factorial d : ℝ) * Δ ^ d)) *
          ∑ s ∈ Finset.range (d + 1), (1 : ℝ) ^ s * (-1 : ℝ) ^ (d - s) * (d.choose s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun j ↦ j.1 - i.1)
      (fun s ↦ if hs : i.1 + s < m then ⟨i.1 + s, hs⟩ else i)
      (fun j hj ↦ Finset.mem_range.mpr (by
        have hij : i ≤ j := Finset.mem_Ici.mp hj
        have := j.isLt; dsimp [d]; omega))
      (fun s hs ↦ by
        have hlt : i.1 + s < m := by have := Finset.mem_range.mp hs; dsimp [d] at this; omega
        simp [hlt, Finset.mem_Ici, Fin.le_def])
      (fun j hj ↦ by
        have hij : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Ici.mp hj)
        have hlt : i.1 + (j.1 - i.1) < m := by have := j.isLt; omega
        simp [hlt, Fin.ext_iff]; omega)
      (fun s hs ↦ by
        have hlt : i.1 + s < m := by have := Finset.mem_range.mp hs; dsimp [d] at this; omega
        simp [hlt])
      (fun j hj ↦ by
        have hij : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Ici.mp hj)
        have hj_le : j.1 ≤ m - 1 := by have := j.isLt; omega
        have hsd : j.1 - i.1 ≤ d := by dsimp [d]; omega
        have hsub_eq : d - (j.1 - i.1) = m - 1 - j.1 := by dsimp [d]; omega
        have hchoose : (d.choose (j.1 - i.1) : ℝ) * (Nat.factorial (j.1 - i.1) : ℝ) *
            (Nat.factorial (m - 1 - j.1) : ℝ) = (Nat.factorial d : ℝ) := by
          rw [← hsub_eq, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hsd]
        have hne : ∀ k : ℕ, (Nat.factorial k : ℝ) ≠ 0 :=
          fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hΔpow : Δ ^ (m - 1) = Δ ^ i.1 * Δ ^ d := by rw [← hd_add, pow_add]
        rw [perturbedDiagP_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h), perturbedBeta_apply,
          one_pow, one_mul, hsub_eq, ← mul_assoc (val / _), hΔpow]
        field_simp [hne j.1, hne (j.1 - i.1), hne (m - 1 - j.1), hne d,
          pow_ne_zero i.1 hΔ, pow_ne_zero d hΔ]
        rw [← hchoose]; ring)
  have hbinom :
      (∑ s ∈ Finset.range (d + 1), (1 : ℝ) ^ s * (-1 : ℝ) ^ (d - s) * (d.choose s : ℝ)) =
        (0 : ℝ) ^ d := by
    rw [← add_pow (1 : ℝ) (-1 : ℝ) d]; norm_num
  rw [hfilt, hsum_range, hbinom]
  by_cases hi : i.1 + 1 = m
  · have hd0 : d = 0 := by dsimp [d]; omega
    simp [hi, hd0]
  · have hd_ne : d ≠ 0 := by dsimp [d]; omega
    simp [hi, zero_pow hd_ne]

end ConfluenceAlgebra

/-! ### 3. Uniform Entrywise Domination and `Δ → 0⁺` Limit -/

section DominationAndLimit

/-- Entrywise nonnegative matrix inequalities are preserved under all natural powers `k`. -/
theorem entrywise_le_pow_of_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) (k : ℕ) (i j : Fin n) :
    0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨Finset.sum_nonneg fun l _ ↦ mul_nonneg (h i l).1 (ih l j).1,
      Finset.sum_le_sum fun l _ ↦
        mul_le_mul (h i l).2 (ih l j).2 (ih l j).1 (le_trans (h i l).1 (h i l).2)⟩

/-- Blockwise eigenvalue-offset perturbation of a Jordan normal matrix. -/
noncomputable def perturbedJordanMatrix {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) (Δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.sigmaBlockDiag r hsum fun i ↦
    Matrix.diagonal (fun a ↦ lam i + offset i a * Δ) + TauCeti.superdiagonalShift (r i)

/-- Definitional unfolding of `perturbedJordanMatrix`. -/
theorem perturbedJordanMatrix_def {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) (Δ : ℝ) :
    perturbedJordanMatrix r hsum lam offset Δ =
      Matrix.sigmaBlockDiag r hsum fun i ↦
        Matrix.diagonal (fun a ↦ lam i + offset i a * Δ) + TauCeti.superdiagonalShift (r i) := by
  rfl

/-- Evaluating `perturbedJordanMatrix` within block `k`. -/
@[simp]
theorem perturbedJordanMatrix_apply_same {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) (Δ : ℝ) (k : Fin q)
    (a b : Fin (r k)) :
    perturbedJordanMatrix r hsum lam offset Δ
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, a⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, b⟩)) =
      (Matrix.diagonal (fun u ↦ lam k + offset k u * Δ) +
        (TauCeti.superdiagonalShift (r k) : Matrix (Fin (r k)) (Fin (r k)) ℝ)) a b := by
  rw [perturbedJordanMatrix_def, Matrix.sigmaBlockDiag_apply_same]

/-- Evaluating `perturbedJordanMatrix` across distinct blocks `k₁ ≠ k₂` gives `0`. -/
@[simp]
theorem perturbedJordanMatrix_apply_ne {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) (Δ : ℝ) {k₁ k₂ : Fin q}
    (hk : k₁ ≠ k₂) (a : Fin (r k₁)) (b : Fin (r k₂)) :
    perturbedJordanMatrix r hsum lam offset Δ
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, a⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, b⟩)) = 0 := by
  rw [perturbedJordanMatrix_def, Matrix.sigmaBlockDiag_apply_ne r hsum _ hk]

/-- At `Δ = 0`, `perturbedJordanMatrix` coincides with `Matrix.jordanNormalMatrix`. -/
theorem perturbedJordanMatrix_zero {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) :
    perturbedJordanMatrix r hsum lam offset 0 = Matrix.jordanNormalMatrix r lam hsum := by
  rw [perturbedJordanMatrix_def, Matrix.jordanNormalMatrix_def]
  refine congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ ?_)
  ext a b
  rw [Matrix.add_apply, Matrix.diagonal_apply, TauCeti.superdiagonalShift_apply,
    Matrix.upperJordanBlock_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private lemma upperJordanBlock_nonneg {n : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (i j : Fin n) :
    0 ≤ Matrix.upperJordanBlock n ρ i j := by
  rw [Matrix.upperJordanBlock_apply]; split_ifs <;> linarith [zero_le_one' ℝ]

private lemma perturbedJordanMatrix_entrywise_le {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) {Δ ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdiag : ∀ i a, 0 ≤ lam i + offset i a * Δ ∧ lam i + offset i a * Δ ≤ ρ) (a b : Fin n) :
    0 ≤ perturbedJordanMatrix r hsum lam offset Δ a b ∧
      perturbedJordanMatrix r hsum lam offset Δ a b ≤ Matrix.upperJordanBlock n ρ a b := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, u⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, v⟩, rfl⟩ := e.surjective b
  change 0 ≤ perturbedJordanMatrix r hsum lam offset Δ
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, v⟩)) ∧
    perturbedJordanMatrix r hsum lam offset Δ
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, v⟩)) ≤
    Matrix.upperJordanBlock n ρ
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, v⟩))
  by_cases hk : k₁ = k₂
  · subst hk
    rw [perturbedJordanMatrix_apply_same, Matrix.add_apply, Matrix.diagonal_apply,
      TauCeti.superdiagonalShift_apply, Matrix.upperJordanBlock_apply]
    have hinj : (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩) =
        Fin.cast hsum (finSigmaFinEquiv ⟨k₁, v⟩)) ↔ u = v :=
      ⟨fun h ↦ Fin.ext (by
        have h' := congrArg (fun x : Fin n ↦ (x : ℕ)) h
        simp only [Fin.val_cast, finSigmaFinEquiv_apply] at h'; omega),
       fun h ↦ by subst h; rfl⟩
    have hstep : ((Fin.cast hsum (finSigmaFinEquiv ⟨k₁, v⟩) : Fin n) : ℕ) =
        ((Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩) : Fin n) : ℕ) + 1 ↔ (v : ℕ) = (u : ℕ) + 1 := by
      simp only [Fin.val_cast, finSigmaFinEquiv_apply]; omega
    by_cases huv : u = v
    · subst huv; simp [hdiag k₁ u]
    · have hne' : Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩) ≠
          Fin.cast hsum (finSigmaFinEquiv ⟨k₁, v⟩) := fun h ↦ huv (hinj.mp h)
      simp only [huv, ↓reduceIte, zero_add, hne', hstep]
      split_ifs <;> norm_num
  · rw [perturbedJordanMatrix_apply_ne r hsum lam offset Δ hk]
    exact ⟨le_rfl, upperJordanBlock_nonneg hρ0 _ _⟩

private noncomputable def upperJordanPowAbsSum {n : ℕ} (ρ : ℝ) (b : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (Matrix.upperJordanBlock n ρ ^ k) i j * |b j|

private lemma summable_upperJordanPowAbsSum {n : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (b : Fin n → ℝ) : Summable (upperJordanPowAbsSum ρ b) := by
  refine summable_sum fun i _ ↦ summable_sum fun j _ ↦ ?_
  by_cases hij : i.1 ≤ j.1
  · have heq : (fun k : ℕ ↦ (Matrix.upperJordanBlock n ρ ^ k) i j * |b j|) =
        fun k ↦ ((k.choose (j.1 - i.1) : ℝ) * ρ ^ (k - (j.1 - i.1))) * |b j| := funext fun k ↦ by
      rw [Matrix.upperJordanBlock_pow_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    rw [heq]; exact (summable_choose_mul_pow_sub (j.1 - i.1) h0 h1).mul_right |b j|
  · have heq : (fun k : ℕ ↦ (Matrix.upperJordanBlock n ρ ^ k) i j * |b j|) = fun _ ↦ 0 :=
      funext fun k ↦ by
        rw [Matrix.upperJordanBlock_pow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          zero_mul]
    rw [heq]; exact summable_zero

private lemma summable_prod_of_summable_nonneg {n : ℕ} {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw : Summable w) : Summable (fun p : Fin n → ℕ ↦ ∏ i : Fin n, w (p i)) := by
  induction n with
  | zero => exact .of_finite
  | succ n ih =>
    have hnorm : Summable (fun k : ℕ ↦ ‖w k‖) :=
      hw.congr fun k ↦ (Real.norm_of_nonneg (hw0 k)).symm
    have hnorm_ih : Summable (fun p : Fin n → ℕ ↦ ‖∏ i : Fin n, w (p i)‖) :=
      ih.congr fun p ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw0 (p i))).symm
    rw [← Equiv.summable_iff (Fin.consEquiv (fun _ ↦ ℕ))]
    exact (summable_mul_of_summable_norm hnorm hnorm_ih).congr fun ⟨_, _⟩ ↦ by
      simp [Fin.prod_univ_succ]

private lemma upperJordanPowAbsSum_nonneg {n : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (b : Fin n → ℝ) (k : ℕ) :
    0 ≤ upperJordanPowAbsSum ρ b k :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (entrywise_le_pow_of_nonneg (fun a c ↦ ⟨upperJordanBlock_nonneg h0 a c, le_rfl⟩)
      k i j).1 (abs_nonneg _)

private lemma abs_pow_mulVec_apply_le_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (h0 : 0 ≤ ρ) (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Matrix.upperJordanBlock n ρ i j)
    (b : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    |((A ^ k) *ᵥ b) i| ≤ upperJordanPowAbsSum ρ b k := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin n, (A ^ k) i j * b j|
      ≤ ∑ j : Fin n, |(A ^ k) i j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (Matrix.upperJordanBlock n ρ ^ k) i j * |b j| :=
        Finset.sum_le_sum fun j _ ↦ by
          have hpow := entrywise_le_pow_of_nonneg hAB k i j
          rw [abs_mul, abs_of_nonneg hpow.1]
          exact mul_le_mul_of_nonneg_right hpow.2 (abs_nonneg _)
    _ ≤ upperJordanPowAbsSum ρ b k :=
        Finset.single_le_sum (f := fun r ↦ ∑ c : Fin n,
          (Matrix.upperJordanBlock n ρ ^ k) r c * |b c|) (fun r _ ↦ Finset.sum_nonneg fun c _ ↦
            mul_nonneg (entrywise_le_pow_of_nonneg
              (fun a c' ↦ ⟨upperJordanBlock_nonneg h0 a c', le_rfl⟩) k r c).1 (abs_nonneg _))
          (Finset.mem_univ i)

private lemma abs_genMinorMatrix_det_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (h0 : 0 ≤ ρ) (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Matrix.upperJordanBlock n ρ i j)
    (b : Fin n → ℝ) (e : Fin n ↪o ℕ) :
    |(genMinorMatrix A b e).det| ≤
      (Nat.factorial n : ℝ) * ∏ j : Fin n, upperJordanPowAbsSum ρ b (e j) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, genMinorMatrix A b e (σ j) j|)
      ≤ ∑ _ : Equiv.Perm (Fin n), ∏ j : Fin n, upperJordanPowAbsSum ρ b (e j) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        rw [genMinorMatrix_apply]
        exact abs_pow_mulVec_apply_le_sum h0 hAB b (e j) (σ j)
    _ = (Nat.factorial n : ℝ) * ∏ j : Fin n, upperJordanPowAbsSum ρ b (e j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Norm summability of `(A ^ k) *ᵥ b` when `0 ≤ A ≤ Matrix.upperJordanBlock n ρ` entrywise
with `0 ≤ ρ < 1`. -/
theorem summable_norm_pow_mulVec_of_entrywise_le_upperJordanBlock {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Matrix.upperJordanBlock n ρ i j) (b : Fin n → ℝ) :
    Summable (fun k : ℕ ↦ ‖(A ^ k) *ᵥ b‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (pi_norm_le_iff_of_nonneg (upperJordanPowAbsSum_nonneg h0 b k)).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact abs_pow_mulVec_apply_le_sum h0 hAB b k i)
    (summable_upperJordanPowAbsSum h0 h1 b)

private lemma summable_upperJordanBound {n : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (b : Fin n → ℝ) :
    Summable (fun e : Fin n ↪o ℕ ↦
      (Nat.factorial n : ℝ) * ∏ j : Fin n, upperJordanPowAbsSum ρ b (e j)) :=
  ((summable_prod_of_summable_nonneg (n := n) (upperJordanPowAbsSum_nonneg h0 b)
    (summable_upperJordanPowAbsSum h0 h1 b)).comp_injective DFunLike.coe_injective).mul_left
    (Nat.factorial n : ℝ)

/-- Absolute summability of minor determinants of `(A, b)` when
`0 ≤ A ≤ Matrix.upperJordanBlock n ρ` entrywise with `0 ≤ ρ < 1`. -/
theorem summable_abs_genMinorMatrix_of_entrywise_le_upperJordanBlock {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Matrix.upperJordanBlock n ρ i j) (b : Fin n → ℝ) :
    Summable (fun e : Fin n ↪o ℕ ↦ |(genMinorMatrix A b e).det|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun e ↦ abs_genMinorMatrix_det_le h0 hAB b e) (summable_upperJordanBound h0 h1 b)

/-- Norm summability of `(Matrix.upperJordanBlock m lam ^ k) *ᵥ b` for `0 ≤ lam < 1`. -/
theorem summable_norm_pow_mulVec_upperJordanBlock {m : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (b : Fin m → ℝ) : Summable (fun k : ℕ ↦ ‖(Matrix.upperJordanBlock m lam ^ k) *ᵥ b‖) :=
  summable_norm_pow_mulVec_of_entrywise_le_upperJordanBlock h0 h1
    (fun i j ↦ ⟨upperJordanBlock_nonneg h0 i j, le_rfl⟩) b

/-- Absolute summability of minor determinants for `Matrix.upperJordanBlock m lam`
(`0 ≤ lam < 1`). -/
theorem summable_abs_genMinorMatrix_upperJordanBlock {m : ℕ} {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) (b : Fin m → ℝ) :
    Summable (fun e : Fin m ↪o ℕ ↦ |(genMinorMatrix (Matrix.upperJordanBlock m lam) b e).det|) :=
  summable_abs_genMinorMatrix_of_entrywise_le_upperJordanBlock h0 h1
    (fun i j ↦ ⟨upperJordanBlock_nonneg h0 i j, le_rfl⟩) b

private lemma exists_sup_lt_one {q : ℕ} {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∀ i, lam i < 1) : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ i, lam i ≤ M := by
  by_cases hq : 0 < q
  · refine ⟨Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ lam,
      le_trans (h0 ⟨0, hq⟩) (Finset.le_sup' lam (Finset.mem_univ _)),
      (Finset.sup'_lt_iff _).mpr fun i _ ↦ h1 i, fun i ↦ Finset.le_sup' lam (Finset.mem_univ i)⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ absurd i.isLt (by omega)⟩

private lemma jordanNormalMatrix_entrywise_le_upperJordanBlock {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ a c : Fin n,
      0 ≤ Matrix.jordanNormalMatrix r lam hsum a c ∧
        Matrix.jordanNormalMatrix r lam hsum a c ≤ Matrix.upperJordanBlock n ρ a c := by
  obtain ⟨ρ, hρ0, hρ1, hle⟩ := exists_sup_lt_one h0 h1
  refine ⟨ρ, hρ0, hρ1, fun a c ↦ ?_⟩
  rw [← perturbedJordanMatrix_zero r hsum lam (fun _ _ ↦ 0)]
  exact perturbedJordanMatrix_entrywise_le r hsum lam (fun _ _ ↦ 0) hρ0
    (fun i _ ↦ by simpa using ⟨h0 i, hle i⟩) a c

/-- Norm summability of `(Matrix.jordanNormalMatrix r lam hsum ^ k) *ᵥ b` for `0 ≤ lam i < 1`. -/
theorem summable_norm_pow_mulVec_jordanNormalMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) : Summable (fun k : ℕ ↦ ‖(Matrix.jordanNormalMatrix r lam hsum ^ k) *ᵥ b‖) :=
  let ⟨_, hρ0, hρ1, hle⟩ := jordanNormalMatrix_entrywise_le_upperJordanBlock r hsum h0 h1
  summable_norm_pow_mulVec_of_entrywise_le_upperJordanBlock hρ0 hρ1 hle b

/-- Absolute summability of minor determinants for `Matrix.jordanNormalMatrix r lam hsum`
(`0 ≤ lam i < 1`). -/
theorem summable_abs_genMinorMatrix_jordanNormalMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) :
    Summable (fun e : Fin n ↪o ℕ ↦
      |(genMinorMatrix (Matrix.jordanNormalMatrix r lam hsum) b e).det|) :=
  let ⟨_, hρ0, hρ1, hle⟩ := jordanNormalMatrix_entrywise_le_upperJordanBlock r hsum h0 h1
  summable_abs_genMinorMatrix_of_entrywise_le_upperJordanBlock hρ0 hρ1 hle b

private lemma continuous_perturbedJordanMatrix {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (lam : Fin q → ℝ) (offset : ∀ i : Fin q, Fin (r i) → ℝ) :
    Continuous (perturbedJordanMatrix r hsum lam offset) := by
  refine continuous_matrix fun a b ↦ ?_
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, u⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, w⟩, rfl⟩ := e.surjective b
  change Continuous fun Δ : ℝ ↦ perturbedJordanMatrix r hsum lam offset Δ
    (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, u⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, w⟩))
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [perturbedJordanMatrix_apply_same, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte]
      exact (continuous_const.add (continuous_const.mul continuous_id)).add continuous_const
    · simp only [huw, ↓reduceIte, zero_add]; exact continuous_const
  · simp only [perturbedJordanMatrix_apply_ne r hsum lam offset _ hk]; exact continuous_const

/-- Dominated-convergence `Δ → 0⁺` volume continuity for blockwise eigenvalue-offset
perturbations of a Jordan normal matrix with eigenvalues in `[0, 1)`. -/
theorem tendsto_toReal_volume_zonotopeInf_perturbedJordanMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    {offset : ∀ i : Fin q, Fin (r i) → ℝ} (hoff : ∀ i a, 0 ≤ offset i a) (v : Fin n → ℝ) :
    Filter.Tendsto
      (fun Δ ↦ (volume (zonotopeInf (perturbedJordanMatrix r hsum lam offset Δ) v)).toReal)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) v)).toReal) := by
  obtain ⟨M_lam, hM0, hM1, hlam_le⟩ := exists_sup_lt_one h0 h1
  let M_off : ℝ := ∑ i : Fin q, ∑ a : Fin (r i), offset i a
  have hMoff0 : 0 ≤ M_off :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ hoff i a
  have hoff_le : ∀ i a, offset i a ≤ M_off := fun i a ↦
    (Finset.single_le_sum (f := fun u ↦ offset i u) (fun u _ ↦ hoff i u)
      (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun j ↦ ∑ u : Fin (r j), offset j u)
      (fun j _ ↦ Finset.sum_nonneg fun u _ ↦ hoff j u) (Finset.mem_univ i))
  let ρ : ℝ := (M_lam + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [hM0]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  let Δ₀ : ℝ := (ρ - M_lam) / (M_off + 1)
  have hΔ₀_pos : 0 < Δ₀ := div_pos (by dsimp [ρ]; linarith) (by linarith)
  have hle_dom : ∀ Δ ∈ Set.Icc (0 : ℝ) Δ₀, ∀ a b,
      0 ≤ perturbedJordanMatrix r hsum lam offset Δ a b ∧
        perturbedJordanMatrix r hsum lam offset Δ a b ≤ Matrix.upperJordanBlock n ρ a b := by
    intro Δ hΔ a b
    refine perturbedJordanMatrix_entrywise_le r hsum lam offset hρ0 (fun i u ↦ ?_) a b
    refine ⟨add_nonneg (h0 i) (mul_nonneg (hoff i u) hΔ.1), ?_⟩
    calc lam i + offset i u * Δ
        ≤ M_lam + M_off * Δ₀ :=
          add_le_add (hlam_le i) (mul_le_mul (hoff_le i u) hΔ.2 hΔ.1 hMoff0)
      _ ≤ M_lam + (M_off + 1) * Δ₀ := by gcongr; linarith
      _ = ρ := by
          dsimp [Δ₀]
          have hne : M_off + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
  let bound : (Fin n ↪o ℕ) → ℝ :=
    fun e ↦ (Nat.factorial n : ℝ) * ∏ j : Fin n, upperJordanPowAbsSum ρ v (e j)
  have hcont_mat := continuous_perturbedJordanMatrix r hsum lam offset
  have hcont_det : ∀ e : Fin n ↪o ℕ, Continuous fun Δ : ℝ ↦
      |(genMinorMatrix (perturbedJordanMatrix r hsum lam offset Δ) v e).det| :=
    fun e ↦ continuous_abs.comp (Continuous.matrix_det (continuous_matrix fun i j ↦ by
      simp_rw [genMinorMatrix_apply, Matrix.mulVec, dotProduct]
      exact continuous_multiset_sum Finset.univ.val fun k _ ↦
        ((continuous_apply_apply i k).comp (hcont_mat.pow (e j))).mul continuous_const))
  have hpoint : ∀ e : Fin n ↪o ℕ, Filter.Tendsto
      (fun Δ ↦ |(genMinorMatrix (perturbedJordanMatrix r hsum lam offset Δ) v e).det|)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds |(genMinorMatrix (Matrix.jordanNormalMatrix r lam hsum) v e).det|) := fun e ↦ by
    have h0' := ((hcont_det e).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [perturbedJordanMatrix_zero] at h0'
  have hev_Ioo : ∀ᶠ Δ : ℝ in nhdsWithin 0 (Set.Ioi 0), Δ ∈ Set.Ioo (0 : ℝ) Δ₀ :=
    Ioo_mem_nhdsGT hΔ₀_pos
  have hdom : ∀ᶠ Δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ e : Fin n ↪o ℕ,
      ‖|(genMinorMatrix (perturbedJordanMatrix r hsum lam offset Δ) v e).det|‖ ≤ bound e := by
    filter_upwards [hev_Ioo] with Δ hΔ e
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_genMinorMatrix_det_le hρ0 (hle_dom Δ ⟨hΔ.1.le, hΔ.2.le⟩) v e
  have htsum := tendsto_tsum_of_dominated_convergence
    (summable_upperJordanBound hρ0 hρ1 v) hpoint hdom
  rw [← toReal_volume_zonotopeInf_eq_tsum
    (summable_abs_genMinorMatrix_jordanNormalMatrix r hsum h0 h1 v)] at htsum
  refine htsum.congr' ?_
  filter_upwards [hev_Ioo] with Δ hΔ
  exact (toReal_volume_zonotopeInf_eq_tsum
    (summable_abs_genMinorMatrix_of_entrywise_le_upperJordanBlock hρ0 hρ1
      (hle_dom Δ ⟨hΔ.1.le, hΔ.2.le⟩) v)).symm

end DominationAndLimit

/-! ### 4. Theorem 4: Single-Block Jordan Infinite-Time Zonotope Volume -/

section Theorem4

private lemma prod_Ioi_nat_sub_eq_factorial {m : ℕ} (i : Fin m) :
    (∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℝ)) = (Nat.factorial (m - 1 - i.1) : ℝ) := by
  have hbij : (∏ j ∈ Finset.Ioi i, (j.1 - i.1)) = ∏ s ∈ Finset.range (m - 1 - i.1), (s + 1) :=
    Finset.prod_nbij' (fun j ↦ j.1 - i.1 - 1)
      (fun s ↦ if hs : i.1 + 1 + s < m then ⟨i.1 + 1 + s, hs⟩ else i)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioi.mp hj; have := j.isLt; omega))
      (fun s hs ↦ by
        have hlt : i.1 + 1 + s < m := by have := Finset.mem_range.mp hs; omega
        simp [hlt, Finset.mem_Ioi, Fin.lt_def]; omega)
      (fun j hj ↦ by
        have := Finset.mem_Ioi.mp hj
        have hlt : i.1 + 1 + (j.1 - i.1 - 1) < m := by have := j.isLt; omega
        simp [hlt, Fin.ext_iff]; omega)
      (fun s hs ↦ by
        have hlt : i.1 + 1 + s < m := by have := Finset.mem_range.mp hs; omega
        simp [hlt]; omega)
      (fun j hj ↦ by have := Finset.mem_Ioi.mp hj; omega)
  rw [← Nat.cast_prod, hbij, Finset.prod_range_add_one_eq_factorial]

private lemma prod_rev_factorial (m : ℕ) :
    (∏ i : Fin m, (Nat.factorial (m - 1 - i.1) : ℝ)) = ∏ i : Fin m, (Nat.factorial i.1 : ℝ) := by
  have h1 : (∏ i : Fin m, (Nat.factorial (m - 1 - i.1) : ℝ)) =
      ∏ i : Fin m, (Nat.factorial (Fin.revPerm i : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm 1 i.1]
  rw [h1]; exact Equiv.prod_comp Fin.revPerm (fun i : Fin m ↦ (Nat.factorial i.1 : ℝ))

private lemma sum_Ioi_card_fin (m : ℕ) :
    (∑ i : Fin m, (Finset.Ioi i).card) = m * (m - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  have h1 : (∑ i : Fin m, (m - 1 - i.1)) = ∑ i : Fin m, (Fin.revPerm i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm 1 i.1]
  rw [h1, Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ i.1),
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]

private lemma tendsto_finset_prod {ι α : Type*} {L : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) L (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) L (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma toReal_volume_zonotopeInf_perturbedBlock {m : ℕ} (hm : 0 < m) {lam Δ : ℝ}
    (h0 : 0 ≤ lam) (hΔ0 : 0 < Δ) (hΔ1 : Δ < (1 - lam) / m) (val : ℝ) :
    (volume (zonotopeInf (perturbedBlock m lam Δ) (singleLastVec m val))).toReal =
      |val| ^ m *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - (lam + i.1 * Δ) * (lam + j.1 * Δ))⁻¹) *
        (∏ i : Fin m, (1 - (lam + i.1 * Δ))⁻¹) := by
  let lamVec : Fin m → ℝ := fun i ↦ lam + i.1 * Δ
  have hmΔ : (m : ℝ) * Δ < 1 - lam := (lt_div_iff₀' (Nat.cast_pos.mpr hm)).mp hΔ1
  have hlam0 : ∀ i : Fin m, 0 ≤ lamVec i := fun i ↦
    add_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) hΔ0.le)
  have hlam1 : ∀ i : Fin m, lamVec i < 1 := fun i ↦ by
    have hiΔ : (i.1 : ℝ) * Δ < (m : ℝ) * Δ :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr i.isLt) hΔ0
    dsimp [lamVec]; linarith
  have hP := perturbedDiagP_isUnit m hΔ0.ne'
  have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hdiag : (perturbedDiagP m Δ)⁻¹ * perturbedBlock m lam Δ * perturbedDiagP m Δ =
      Matrix.diagonal lamVec := by
    rw [Matrix.mul_assoc, perturbedBlock_mul_perturbedDiagP, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
  have hbeta : (perturbedDiagP m Δ)⁻¹ *ᵥ singleLastVec m val = perturbedBeta m Δ val := by
    rw [← perturbedDiagP_mulVec_perturbedBeta hm hΔ0.ne' val, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
  rw [toReal_volume_zonotopeInf_distinct hP hdiag hlam0 hlam1 (singleLastVec m val), hbeta]
  have hdet_abs : |(perturbedDiagP m Δ).det| =
      (∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * Δ ^ (m * (m - 1) / 2) := by
    rw [perturbedDiagP_det]
    exact abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_nonneg hΔ0.le _))
  have hshape : shapeFactorDistinct lamVec =
      (∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * Δ ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - lamVec i * lamVec j)⁻¹ := by
    rw [shapeFactorDistinct_def, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
        Finset.prod_nonneg fun j hj ↦ by
          have hij : (i.1 : ℝ) ≤ j.1 := Nat.cast_le.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)).le
          exact div_nonneg (by dsimp [lamVec]; nlinarith)
            (by nlinarith [hlam0 i, hlam0 j, hlam1 i, hlam1 j]))]
    calc (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (lamVec j - lamVec i) / (1 - lamVec i * lamVec j))
        = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
            (((j.1 - i.1 : ℕ) : ℝ) * Δ) * (1 - lamVec i * lamVec j)⁻¹ :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
            have hij : i.1 < j.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
            dsimp [lamVec]; rw [div_eq_mul_inv, Nat.cast_sub hij.le]; ring
      _ = (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℝ)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, Δ) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - lamVec i * lamVec j)⁻¹) := by
          simp_rw [Finset.prod_mul_distrib]
      _ = (∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * Δ ^ (m * (m - 1) / 2) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - lamVec i * lamVec j)⁻¹ := by
          congr 2
          · simp_rw [prod_Ioi_nat_sub_eq_factorial]; exact prod_rev_factorial m
          · simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_Ioi_card_fin]
  have hside : (∏ i : Fin m, circumscribedSideDistinct (perturbedBeta m Δ val) lamVec i) =
      |val| ^ m * (∏ i : Fin m, (Nat.factorial i.1 : ℝ))⁻¹ *
        (∏ i : Fin m, (Nat.factorial (m - 1 - i.1) : ℝ))⁻¹ *
        (Δ ^ (m * (m - 1)))⁻¹ * (∏ i : Fin m, (1 - lamVec i)⁻¹) := by
    have hterm : ∀ i : Fin m, circumscribedSideDistinct (perturbedBeta m Δ val) lamVec i =
        |val| * (Nat.factorial i.1 : ℝ)⁻¹ * (Nat.factorial (m - 1 - i.1) : ℝ)⁻¹ *
          (Δ ^ (m - 1))⁻¹ * (1 - lamVec i)⁻¹ := fun i ↦ by
      rw [circumscribedSideDistinct_def, perturbedBeta_apply, div_eq_mul_inv, abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos hΔ0 _))]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, ← inv_pow, ← pow_mul, mul_comm (m - 1) m]
  rw [hdet_abs, hshape, hside, prod_rev_factorial m]
  have hfac_ne : (∏ i : Fin m, (Nat.factorial i.1 : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨_, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self m)
  have hhalf : m * (m - 1) / 2 + m * (m - 1) / 2 = m * (m - 1) := by
    rw [ht, Nat.mul_div_right _ (by decide), two_mul]
  have hΔcancel : Δ ^ (m * (m - 1) / 2) * Δ ^ (m * (m - 1) / 2) * (Δ ^ (m * (m - 1)))⁻¹ = 1 := by
    rw [← pow_add, hhalf, mul_inv_cancel₀ (pow_ne_zero _ hΔ0.ne')]
  calc _ = ((∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * (∏ i : Fin m, (Nat.factorial i.1 : ℝ))⁻¹) *
          ((∏ i : Fin m, (Nat.factorial i.1 : ℝ)) * (∏ i : Fin m, (Nat.factorial i.1 : ℝ))⁻¹) *
          (Δ ^ (m * (m - 1) / 2) * Δ ^ (m * (m - 1) / 2) * (Δ ^ (m * (m - 1)))⁻¹) *
          (|val| ^ m * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - lamVec i * lamVec j)⁻¹) *
            (∏ i : Fin m, (1 - lamVec i)⁻¹)) := by ring
    _ = |val| ^ m * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - lamVec i * lamVec j)⁻¹) *
          (∏ i : Fin m, (1 - lamVec i)⁻¹) := by
        rw [mul_inv_cancel₀ hfac_ne, hΔcancel, one_mul, one_mul, one_mul]

/-- **Theorem 4 (`c3bt01`, Eq. `eq:e3d019`, `paper04.tex:443-447`)**: real-valued infinite-time
`[0, 1]`-zonotope Lebesgue volume for `Matrix.upperJordanBlock m lam` (`0 < m`, `0 ≤ lam < 1`). -/
theorem toReal_volume_zonotopeInf_upperJordanBlock {m : ℕ} (hm : 0 < m) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam < 1) (b : Fin m → ℝ) :
    (volume (zonotopeInf (Matrix.upperJordanBlock m lam) b)).toReal =
      |b ⟨m - 1, by omega⟩| ^ m / ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)) := by
  let val : ℝ := b ⟨m - 1, by omega⟩
  rw [volume_zonotopeInf_upperJordanBlock_eq_singleLast hm lam b]
  let r : Fin 1 → ℕ := fun _ ↦ m
  have hsum : ∑ _ : Fin 1, r 0 = m := by simp [r]
  let lam' : Fin 1 → ℝ := fun _ ↦ lam
  let offset : ∀ i : Fin 1, Fin (r i) → ℝ := fun _ a ↦ (a.1 : ℝ)
  have htend_vol : Filter.Tendsto
      (fun Δ ↦ (volume (zonotopeInf (perturbedBlock m lam Δ) (singleLastVec m val))).toReal)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (volume (zonotopeInf (Matrix.upperJordanBlock m lam)
        (singleLastVec m val))).toReal) := by
    have h := tendsto_toReal_volume_zonotopeInf_perturbedJordanMatrix r hsum
      (lam := lam') (fun _ ↦ h0) (fun _ ↦ h1) (offset := offset)
      (fun _ a ↦ Nat.cast_nonneg a.1) (singleLastVec m val)
    have hp : ∀ Δ : ℝ, perturbedJordanMatrix r hsum lam' offset Δ = perturbedBlock m lam Δ := by
      intro Δ; ext i j
      have hcast (u : Fin m) : Fin.cast hsum (finSigmaFinEquiv ⟨0, u⟩) = u := Fin.ext (by simp)
      conv_lhs => rw [← hcast i, ← hcast j]
      rw [perturbedJordanMatrix_apply_same, perturbedBlock_apply, Matrix.add_apply,
        Matrix.diagonal_apply, TauCeti.superdiagonalShift_apply]
      by_cases hij : i = j
      · subst hij; simp [lam', offset]
      · simp [hij]
    simp_rw [hp, Matrix.jordanNormalMatrix_fin_one] at h; exact h
  let rhs : ℝ → ℝ := fun Δ ↦ |val| ^ m *
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - (lam + i.1 * Δ) * (lam + j.1 * Δ))⁻¹) *
    (∏ i : Fin m, (1 - (lam + i.1 * Δ))⁻¹)
  have htend_rhs : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0))
      (nhds (|val| ^ m / ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)))) := by
    have hlim_sub : ∀ i : Fin m,
        Filter.Tendsto (fun Δ : ℝ ↦ (1 - (lam + i.1 * Δ))⁻¹) (nhds 0) (nhds (1 - lam)⁻¹) := fun i ↦
      Filter.Tendsto.inv₀ (by
        have hc : Continuous fun Δ : ℝ ↦ 1 - (lam + i.1 * Δ) :=
          continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id))
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto) (sub_ne_zero.mpr h1.ne')
    have hlim_prod : ∀ i : Fin m, ∀ j ∈ Finset.Ioi i,
        Filter.Tendsto (fun Δ : ℝ ↦ (1 - (lam + i.1 * Δ) * (lam + j.1 * Δ))⁻¹) (nhds 0)
          (nhds (1 - lam ^ 2)⁻¹) := fun i j _ ↦
      Filter.Tendsto.inv₀ (by
        have hc : Continuous fun Δ : ℝ ↦ 1 - (lam + i.1 * Δ) * (lam + j.1 * Δ) :=
          continuous_const.sub ((continuous_const.add (continuous_const.mul continuous_id)).mul
            (continuous_const.add (continuous_const.mul continuous_id)))
        simpa [sq] using (hc.continuousAt (x := (0 : ℝ))).tendsto) (by nlinarith)
    have hfull : Filter.Tendsto rhs (nhds 0)
        (nhds (|val| ^ m * (∏ i : Fin m, ∏ _ ∈ Finset.Ioi i, (1 - lam ^ 2)⁻¹) *
          (∏ _ : Fin m, (1 - lam)⁻¹))) :=
      ((tendsto_const_nhds (x := |val| ^ m)).mul (tendsto_finset_prod Finset.univ _ _ fun i _ ↦
        tendsto_finset_prod (Finset.Ioi i) _ _ fun j hj ↦ hlim_prod i j hj)).mul
        (tendsto_finset_prod Finset.univ _ _ fun i _ ↦ hlim_sub i)
    have hgoal_eq : |val| ^ m * (∏ i : Fin m, ∏ _ ∈ Finset.Ioi i, (1 - lam ^ 2)⁻¹) *
          (∏ _ : Fin m, (1 - lam)⁻¹) =
        |val| ^ m / ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)) := by
      simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
        sum_Ioi_card_fin, inv_pow, div_eq_mul_inv, mul_inv]; ring
    rw [hgoal_eq] at hfull; exact hfull.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique htend_vol (htend_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr h1) (Nat.cast_pos.mpr hm))] with Δ hΔ
  exact (toReal_volume_zonotopeInf_perturbedBlock hm h0 hΔ.1 hΔ.2 val).symm

/-- **Theorem 4 (`c3bt01`, Eq. `eq:e3d019`, `paper04.tex:443-447`)**: infinite-time
`[0, 1]`-zonotope Lebesgue volume for `Matrix.upperJordanBlock m lam` (`0 < m`, `0 ≤ lam < 1`). -/
theorem volume_zonotopeInf_upperJordanBlock {m : ℕ} (hm : 0 < m) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) (b : Fin m → ℝ) :
    volume (zonotopeInf (Matrix.upperJordanBlock m lam) b) =
      ENNReal.ofReal
        (|b ⟨m - 1, by omega⟩| ^ m / ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2))) := by
  have hne : volume (zonotopeInf (Matrix.upperJordanBlock m lam) b) ≠ ⊤ := by
    rw [volume_zonotopeInf_eq_tsum (summable_abs_genMinorMatrix_upperJordanBlock h0 h1 b)]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne, toReal_volume_zonotopeInf_upperJordanBlock hm h0 h1 b]

/-- Degeneration of `volume (zonotopeInf (Matrix.upperJordanBlock m lam) b)` to `0` when the last
entry `b ⟨m - 1, _⟩` vanishes, valid for arbitrary `lam : ℝ`. -/
theorem volume_zonotopeInf_upperJordanBlock_eq_zero {m : ℕ} (hm : 0 < m) (lam : ℝ)
    {b : Fin m → ℝ} (hb : b ⟨m - 1, by omega⟩ = 0) :
    volume (zonotopeInf (Matrix.upperJordanBlock m lam) b) = 0 := by
  let r : Fin 1 → ℕ := fun _ ↦ m
  have hsum : ∑ i : Fin 1, r i = m := by simp [r]
  rw [← Matrix.jordanNormalMatrix_fin_one r (fun _ ↦ lam) hsum]
  exact volume_zonotopeInf_jordan_eq_zero_of_last_zero r (fun _ ↦ lam) hsum 0 hm (by
    have hidx : blockLastIdx r hsum 0 hm = ⟨m - 1, by omega⟩ :=
      Fin.ext (by rw [blockLastIdx_def]; simp [r])
    rwa [hidx])

/-- **Theorem 4** for the `[-1, 1]` symmetric infinite-time zonotope `symmZonotopeInf`, exhibiting
the `2 ^ m` scaling relative to Eq. `eq:e3d019`. -/
theorem volume_symmZonotopeInf_upperJordanBlock {m : ℕ} (hm : 0 < m) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) (b : Fin m → ℝ) :
    volume (symmZonotopeInf (Matrix.upperJordanBlock m lam) b) =
      ENNReal.ofReal ((2 : ℝ) ^ m *
        (|b ⟨m - 1, by omega⟩| ^ m / ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)))) := by
  rw [volume_symmZonotopeInf_eq (summable_norm_pow_mulVec_upperJordanBlock h0 h1 b),
    volume_zonotopeInf_upperJordanBlock hm h0 h1 b, ← ENNReal.ofReal_mul (by positivity)]

private lemma intertwine_of_inv_mul {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (hsim : P⁻¹ * A * P = B) : P * B = A * P := by
  rw [← hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]

/-- **Theorem 4 (`c3bt01`, `paper04.tex:589-592`)** in Jordan-similarity form for
`P_J⁻¹ * A * P_J = Matrix.upperJordanBlock m lam` (`IsUnit P_J`, `0 < m`, `0 ≤ lam < 1`). -/
theorem volume_zonotopeInf_similar_upperJordanBlock {m : ℕ} (hm : 0 < m)
    {A P_J : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} (hP : IsUnit P_J)
    (hsim : P_J⁻¹ * A * P_J = Matrix.upperJordanBlock m lam) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (b : Fin m → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal
      (|P_J.det * ((P_J⁻¹ *ᵥ b) ⟨m - 1, by omega⟩) ^ m| /
        ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2))) := by
  have him := image_mulVecLin_zonotopeInf hP (intertwine_of_inv_mul hP hsim) (P_J⁻¹ *ᵥ b)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P_J ((Matrix.isUnit_iff_isUnit_det P_J).mp hP),
    Matrix.one_mulVec] at him
  rw [← him, volume_image_mulVecLin, volume_zonotopeInf_upperJordanBlock hm h0 h1 (P_J⁻¹ *ᵥ b),
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_div_assoc', ← abs_pow, ← abs_mul]

/-- **Theorem 4** for `symmZonotopeInf` in Jordan-similarity form, exhibiting the `2 ^ m` factor
relative to `paper04.tex:589-592`. -/
theorem volume_symmZonotopeInf_similar_upperJordanBlock {m : ℕ} (hm : 0 < m)
    {A P_J : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} (hP : IsUnit P_J)
    (hsim : P_J⁻¹ * A * P_J = Matrix.upperJordanBlock m lam) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (b : Fin m → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ m *
      (|P_J.det * ((P_J⁻¹ *ᵥ b) ⟨m - 1, by omega⟩) ^ m| /
        ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)))) := by
  have him := image_mulVecLin_symmZonotopeInf hP (intertwine_of_inv_mul hP hsim) (P_J⁻¹ *ᵥ b)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P_J ((Matrix.isUnit_iff_isUnit_det P_J).mp hP),
    Matrix.one_mulVec] at him
  rw [← him, volume_image_mulVecLin, volume_symmZonotopeInf_upperJordanBlock hm h0 h1 (P_J⁻¹ *ᵥ b),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [← mul_assoc, mul_comm |P_J.det| ((2 : ℝ) ^ m), mul_assoc, mul_div_assoc', ← abs_pow,
    ← abs_mul]

private lemma isUnit_inv_of_isUnit' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) :
    IsUnit Q⁻¹ :=
  have h := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  ⟨⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q h, Matrix.mul_nonsing_inv Q h⟩, rfl⟩

private lemma leftEig_inv_jordan {m : ℕ} {A Q : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ}
    (hQ : IsUnit Q) (hQA : Q * A = Matrix.upperJordanBlock m lam * Q) :
    (Q⁻¹)⁻¹ * A * Q⁻¹ = Matrix.upperJordanBlock m lam := by
  have h := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [Matrix.nonsing_inv_nonsing_inv Q h, hQA, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q h,
    Matrix.mul_one]

/-- **Theorem 4 (`c3bt01`, `paper04.tex:589-592`)** in left-eigenvector form for
`Q * A = Matrix.upperJordanBlock m lam * Q` (`IsUnit Q`, `P_J := Q⁻¹`). -/
theorem volume_zonotopeInf_similar_upperJordanBlock_leftEig {m : ℕ} (hm : 0 < m)
    {A Q : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} (hQ : IsUnit Q)
    (hQA : Q * A = Matrix.upperJordanBlock m lam * Q) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (b : Fin m → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal
      (|(Q⁻¹).det * (Q ⟨m - 1, by omega⟩ ⬝ᵥ b) ^ m| /
        ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2))) := by
  rw [volume_zonotopeInf_similar_upperJordanBlock hm (isUnit_inv_of_isUnit' hQ)
      (leftEig_inv_jordan hQ hQA) h0 h1 b,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)]
  rfl

/-- Left-eigenvector `[-1, 1]`-zonotope volume for `Q * A = Matrix.upperJordanBlock m lam * Q` with
`2 ^ m` scaling relative to `paper04.tex:589-592`. -/
theorem volume_symmZonotopeInf_similar_upperJordanBlock_leftEig {m : ℕ} (hm : 0 < m)
    {A Q : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} (hQ : IsUnit Q)
    (hQA : Q * A = Matrix.upperJordanBlock m lam * Q) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (b : Fin m → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ m *
      (|(Q⁻¹).det * (Q ⟨m - 1, by omega⟩ ⬝ᵥ b) ^ m| /
        ((1 - lam) ^ m * (1 - lam ^ 2) ^ (m * (m - 1) / 2)))) := by
  rw [volume_symmZonotopeInf_similar_upperJordanBlock hm (isUnit_inv_of_isUnit' hQ)
      (leftEig_inv_jordan hQ hQA) h0 h1 b,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)]
  rfl

/-- Non-vacuity witness for Theorem 4 (`m = 2`, `lam = 1 / 2`, `b = ![3, 2]`): `[0, 1]` and
`[-1, 1]` infinite-time volumes `64 / 3` and `256 / 3`, strictly positive. -/
theorem theorem4_witness_fin_two :
    let J := Matrix.upperJordanBlock 2 (1 / 2 : ℝ)
    let b : Fin 2 → ℝ := ![3, 2]
    (volume (zonotopeInf J b)).toReal = 64 / 3 ∧
      volume (zonotopeInf J b) = ENNReal.ofReal (64 / 3) ∧
      volume (symmZonotopeInf J b) = ENNReal.ofReal (256 / 3) ∧
      0 < volume (symmZonotopeInf J b) := by
  intro J b
  have hvol : volume (zonotopeInf J b) = ENNReal.ofReal (64 / 3) := by
    rw [volume_zonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b]
    norm_num [b]
  have hsymm : volume (symmZonotopeInf J b) = ENNReal.ofReal (256 / 3) := by
    rw [volume_symmZonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b]
    norm_num [b]
  exact ⟨by rw [hvol, ENNReal.toReal_ofReal (by norm_num)], hvol, hsymm,
    hsymm ▸ ENNReal.ofReal_pos.mpr (by norm_num)⟩

end Theorem4

end Papers.arxiv_2004_07982
