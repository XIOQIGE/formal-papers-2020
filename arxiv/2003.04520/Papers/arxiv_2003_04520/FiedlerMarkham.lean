module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04520.SectorMatrices

import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.Realify

/-!
# Fiedler–Markham, Generalized Pauli Averaging, and Sector-Matrix Partial-Trace Inequalities

Formalization of the first part of Section 3 of Yongtao Li, *Extensions of some matrix inequalities
related to trace and partial traces* (`arXiv:2003.04520v2`,
`main.tex`, lines 406–592), covering complex Minkowski and Fan–Ky
determinant inequalities, Fiedler–Markham and Lin partial-trace determinant inequalities,
generalized Pauli shift and clock matrices with their standard-basis action and quantum-averaging
identity for `tr₁`, and Li's and Kuai's sector-matrix partial-trace determinant bounds.

## Main declarations

* `Papers.arxiv_2003_04520.det_rpow_add_det_rpow_le_complex`,
  `det_le_det_add_of_posSemidef`, `sum_det_le_det_sum`, `prod_det_le_det_mean_pow`,
  `card_pow_mul_prod_det_le_det_sum_pow`: complex Minkowski determinant inequality, determinant
  superadditivity, and Fan–Ky log-concavity.
* `Papers.arxiv_2003_04520.det_le_det_partialTraceLeft_div_pow`,
  `det_le_det_partialTraceLeft_div_pow_complex`, `det_le_det_partialTraceRight_div_pow`,
  `det_le_det_partialTraceRight_div_pow_complex`, `fiedler_markham`, `lin_partialTraceLeft_det`:
  strengthened and classical Fiedler–Markham and Lin partial-trace determinant inequalities.
* `Papers.arxiv_2003_04520.pauliShift`, `pauliClock`, `pauliShift_mulVec_single`,
  `pauliClock_mulVec_single`, `pauliShift_mem_unitaryGroup`, `pauliClock_mem_unitaryGroup`,
  `average_pauli_conj_partialTraceLeft`: generalized Pauli unitaries, standard-basis action, and
  quantum averaging for `tr₁`.
* `Papers.arxiv_2003_04520.IsSectorMatrix.cos_pow_mul_norm_det_le_partialTraceLeft`,
  `IsSectorMatrix.kuai_partialTraceRight_det_bound`,
  `IsSectorMatrix.kuai_partialTraceLeft_det_bound`: Li's and Kuai's sector-matrix partial-trace
  determinant bounds.

## Source correspondence

Corresponds to `main.tex`, Section 3 (,
lines 406–592):
* : `det_rpow_add_det_rpow_le_complex`, `det_le_det_add_of_posSemidef`,
  `sum_det_le_det_sum`, `prod_det_le_det_mean_pow`, `card_pow_mul_prod_det_le_det_sum_pow`.
* , , :
  `det_le_det_partialTraceLeft_div_pow`, `det_le_det_partialTraceLeft_div_pow_complex`,
  `det_le_det_partialTraceRight_div_pow`, `det_le_det_partialTraceRight_div_pow_complex`,
  `fiedler_markham`, `lin_partialTraceLeft_det`.
* , , , :
  `IsSectorMatrix.kuai_partialTraceRight_det_bound`,
  `IsSectorMatrix.kuai_partialTraceLeft_det_bound`, `pauliShift`, `pauliClock`,
  `pauliShift_mulVec_single`, `pauliClock_mulVec_single`, `pauliShift_mem_unitaryGroup`,
  `pauliClock_mem_unitaryGroup`, `average_pauli_conj_partialTraceLeft`,
  `IsSectorMatrix.cos_pow_mul_norm_det_le_partialTraceLeft`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder Kronecker

/-! ### 1. Complex Minkowski, superadditivity, and Fan–Ky determinant inequalities -/

section ComplexMinkowskiAndFanKy

private lemma det_real_smul_re {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ)
    (A : Matrix k k ℂ) : (c • A).det.re = c ^ Fintype.card k * A.det.re := by
  have heq : (c • A : Matrix k k ℂ) = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [heq, det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma complex_ofReal_det_re_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) : ((A.det.re : ℝ) : ℂ) = A.det := by
  have h : star A.det = A.det := by rw [← det_conjTranspose, hA.isHermitian.eq]
  exact Complex.conj_eq_iff_re.mp (by simpa using h)

private lemma det_re_nonneg_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) : 0 ≤ A.det.re :=
  (Complex.le_def.mp hA.det_nonneg).1

private lemma det_im_eq_zero_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) : A.det.im = 0 := by
  simpa using congrArg Complex.im (complex_ofReal_det_re_of_posSemidef hA).symm

private lemma prod_le_sum_div_card_pow {m : Type*} [Fintype m] [Nonempty m] (f : m → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∏ i : m, f i ≤ ((∑ i : m, f i) / Fintype.card m) ^ Fintype.card m := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∑ _i : m, (Fintype.card m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : m ↦ (Fintype.card m : ℝ)⁻¹) f (fun _ _ ↦ by positivity) hw fun i _ ↦ hf i
  rw [← Finset.mul_sum, inv_mul_eq_div,
    Real.finsetProd_rpow Finset.univ f fun i _ ↦ hf i] at hamgm
  have hprod_nn : 0 ≤ ∏ i : m, f i := Finset.prod_nonneg fun i _ ↦ hf i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm (Fintype.card m)
  rwa [Real.rpow_inv_natCast_pow hprod_nn Fintype.card_ne_zero] at hpow

private lemma finset_sum_le_of_superadd {ι k : Type*} (f : Matrix k k ℂ → ℝ) (hf0 : 0 ≤ f 0)
    (hfadd : ∀ {A B : Matrix k k ℂ}, A.PosSemidef → B.PosSemidef → f A + f B ≤ f (A + B))
    (s : Finset ι) {H : ι → Matrix k k ℂ} (hH : ∀ i ∈ s, (H i).PosSemidef) :
    ∑ i ∈ s, f (H i) ≤ f (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hf0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hHa := hH a (Finset.mem_insert_self a s)
      have hHs : (∑ i ∈ s, H i).PosSemidef :=
        posSemidef_sum s fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
      exact (add_le_add le_rfl (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))).trans
        (hfadd hHa hHs)

/-- Complex Minkowski determinant inequality: for complex positive semidefinite matrices
`A, B : Matrix k k ℂ` with `Nonempty k`,
`A.det.re ^ (Fintype.card k : ℝ)⁻¹ + B.det.re ^ (Fintype.card k : ℝ)⁻¹ ≤
  (A + B).det.re ^ (Fintype.card k : ℝ)⁻¹`. -/
theorem det_rpow_add_det_rpow_le_complex {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {A B : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det.re ^ (Fintype.card k : ℝ)⁻¹ + B.det.re ^ (Fintype.card k : ℝ)⁻¹ ≤
      (A + B).det.re ^ (Fintype.card k : ℝ)⁻¹ := by
  have hreal_rpow : ∀ {M : Matrix k k ℂ}, M.PosSemidef →
      M.realify.det ^ (Fintype.card (k ⊕ k) : ℝ)⁻¹ = M.det.re ^ (Fintype.card k : ℝ)⁻¹ := by
    intro M hM
    have hdet : M.realify.det = M.det.re ^ 2 := by
      rw [det_realify, RCLike.normSq_apply, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
        det_im_eq_zero_of_posSemidef hM, mul_zero, add_zero, sq]
    have hcard : (Fintype.card (k ⊕ k) : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (Fintype.card k : ℝ)⁻¹ := by
      rw [Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    rw [hdet, hcard, ← Real.rpow_natCast, ← Real.rpow_mul (det_re_nonneg_of_posSemidef hM)]
    congr 1; push_cast; ring
  have : Nonempty (k ⊕ k) := ⟨Sum.inl (Classical.arbitrary k)⟩
  have hmink := (posSemidef_realify_iff.mpr hA).det_rpow_add_det_rpow_le
    (posSemidef_realify_iff.mpr hB)
  rw [← realify_add] at hmink
  rwa [hreal_rpow hA, hreal_rpow hB, hreal_rpow (hA.add hB)] at hmink

/-- Determinant superadditivity for complex positive semidefinite matrices (`Nonempty k`):
`A.det.re + B.det.re ≤ (A + B).det.re`. -/
theorem det_le_det_add_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {A B : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det.re + B.det.re ≤ (A + B).det.re := by
  have hA_nn := det_re_nonneg_of_posSemidef hA
  have hB_nn := det_re_nonneg_of_posSemidef hB
  have hne : Fintype.card k ≠ 0 := Fintype.card_ne_zero
  have hpow := pow_le_pow_left₀
    (add_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _))
    (det_rpow_add_det_rpow_le_complex hA hB) (Fintype.card k)
  have hadd := pow_add_pow_le (Real.rpow_nonneg hA_nn (Fintype.card k : ℝ)⁻¹)
    (Real.rpow_nonneg hB_nn (Fintype.card k : ℝ)⁻¹) hne
  rw [Real.rpow_inv_natCast_pow hA_nn hne, Real.rpow_inv_natCast_pow hB_nn hne] at hadd
  rw [Real.rpow_inv_natCast_pow (det_re_nonneg_of_posSemidef (hA.add hB)) hne] at hpow
  exact hadd.trans hpow

/-- Finite determinant superadditivity for complex positive semidefinite matrices (`Nonempty k`):
`∑ i : m, (H i).det.re ≤ (∑ i : m, H i).det.re`. -/
theorem sum_det_le_det_sum {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    [Nonempty k] {H : m → Matrix k k ℂ} (hH : ∀ i, (H i).PosSemidef) :
    ∑ i : m, (H i).det.re ≤ (∑ i : m, H i).det.re :=
  finset_sum_le_of_superadd (fun M ↦ M.det.re) (by simp [det_zero])
    (fun hA hB ↦ det_le_det_add_of_posSemidef hA hB) Finset.univ fun i _ ↦ hH i

/-- Fan–Ky determinant inequality: for any nonempty finite family `H` of complex positive
semidefinite matrices,
`∏ i : m, (H i).det.re ≤ ((Fintype.card m : ℝ)⁻¹ • ∑ i : m, H i).det.re ^ Fintype.card m`. -/
theorem prod_det_le_det_mean_pow {m k : Type*} [Fintype m] [Nonempty m] [Fintype k]
    [DecidableEq k] {H : m → Matrix k k ℂ} (hH : ∀ i, (H i).PosSemidef) :
    ∏ i : m, (H i).det.re ≤ ((Fintype.card m : ℝ)⁻¹ • ∑ i : m, H i).det.re ^ Fintype.card m := by
  rcases isEmpty_or_nonempty k with hk | hk
  · simp
  let d := Fintype.card k; let n := Fintype.card m
  have hd_pos : 0 < d := Fintype.card_pos; have hn_pos : 0 < n := Fintype.card_pos
  let S : Matrix k k ℂ := ∑ i : m, H i
  have hS : S.PosSemidef := posSemidef_sum Finset.univ fun i _ ↦ hH i
  have hS_nn := det_re_nonneg_of_posSemidef hS
  have hnn (i : m) : 0 ≤ (H i).det.re := det_re_nonneg_of_posSemidef (hH i)
  have hmink : ∑ i : m, (H i).det.re ^ (d : ℝ)⁻¹ ≤ S.det.re ^ (d : ℝ)⁻¹ :=
    finset_sum_le_of_superadd (fun M ↦ M.det.re ^ (d : ℝ)⁻¹)
      (by simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne'))])
      (fun hA hB ↦ det_rpow_add_det_rpow_le_complex hA hB) Finset.univ fun i _ ↦ hH i
  have hamgm := prod_le_sum_div_card_pow (fun i : m ↦ (H i).det.re ^ (d : ℝ)⁻¹)
    fun i ↦ Real.rpow_nonneg (hnn i) _
  have hprod_nn : 0 ≤ ∏ i : m, (H i).det.re := Finset.prod_nonneg fun i _ ↦ hnn i
  rw [Real.finsetProd_rpow Finset.univ (fun i ↦ (H i).det.re) (fun i _ ↦ hnn i) (d : ℝ)⁻¹]
    at hamgm
  have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hmean_nonneg : 0 ≤ ((n : ℝ)⁻¹ • S).det.re :=
    det_re_nonneg_of_posSemidef (hS.smul hinv)
  have hdiv_le : ((∑ i : m, (H i).det.re ^ (d : ℝ)⁻¹) / n) ^ n ≤
      (((n : ℝ)⁻¹ • S).det.re ^ (d : ℝ)⁻¹) ^ n := pow_le_pow_left₀ (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hnn _) _) (Nat.cast_nonneg n)) (by
    rw [div_eq_inv_mul]
    calc (n : ℝ)⁻¹ * ∑ i : m, (H i).det.re ^ (d : ℝ)⁻¹
        ≤ (n : ℝ)⁻¹ * S.det.re ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hmink hinv
      _ = ((n : ℝ)⁻¹ • S).det.re ^ (d : ℝ)⁻¹ := by
          rw [det_real_smul_re, Real.mul_rpow (pow_nonneg hinv d) hS_nn,
            Real.pow_rpow_inv_natCast hinv hd_pos.ne']) n
  have hcomp := hamgm.trans hdiv_le
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hmean_nonneg, mul_comm (d : ℝ)⁻¹ (n : ℝ),
    Real.rpow_mul hmean_nonneg, Real.rpow_natCast] at hcomp
  have hroot := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hcomp d
  rwa [Real.rpow_inv_natCast_pow hprod_nn hd_pos.ne',
    Real.rpow_inv_natCast_pow (pow_nonneg hmean_nonneg n) hd_pos.ne'] at hroot

/-- Division-free form of the Fan–Ky determinant inequality:
`(Fintype.card m : ℝ) ^ (Fintype.card m * Fintype.card k) * ∏ i : m, (H i).det.re ≤
  (∑ i : m, H i).det.re ^ Fintype.card m`. -/
theorem card_pow_mul_prod_det_le_det_sum_pow {m k : Type*} [Fintype m] [Nonempty m]
    [Fintype k] [DecidableEq k] {H : m → Matrix k k ℂ} (hH : ∀ i, (H i).PosSemidef) :
    (Fintype.card m : ℝ) ^ (Fintype.card m * Fintype.card k) * ∏ i : m, (H i).det.re ≤
      (∑ i : m, H i).det.re ^ Fintype.card m := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfk := prod_det_le_det_mean_pow hH
  simp only [det_real_smul_re, mul_pow, inv_pow, ← pow_mul, mul_comm (Fintype.card k)] at hfk
  have hmul := mul_le_mul_of_nonneg_left hfk
    (pow_nonneg (Nat.cast_nonneg (Fintype.card m)) (Fintype.card m * Fintype.card k))
  rw [← mul_assoc ((Fintype.card m : ℝ) ^ (Fintype.card m * Fintype.card k)),
    mul_inv_cancel₀ (pow_ne_zero _ hm), one_mul] at hmul
  exact hmul

end ComplexMinkowskiAndFanKy

/-! ### 2. Strengthened and classical Fiedler–Markham and Lin inequalities -/

section FiedlerMarkham

private lemma posSemidef_blockMatrix {m k : Type*} {H : Matrix (m × k) (m × k) ℂ}
    (hH : H.PosSemidef) (i : m) : (blockMatrix H i i).PosSemidef :=
  hH.submatrix (i, ·)

private lemma complex_det_le_div_pow {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (c d p : ℕ) (hle : A.det.re ≤ (B.det.re / (c : ℝ) ^ d) ^ p) :
    A.det ≤ (B.det / (c : ℂ) ^ d) ^ p := by
  have h := Complex.real_le_real.mpr hle
  rwa [complex_ofReal_det_re_of_posSemidef hA, Complex.ofReal_pow, Complex.ofReal_div,
    complex_ofReal_det_re_of_posSemidef hB, Complex.ofReal_pow, Complex.ofReal_natCast] at h

/-- Strengthened left-partial-trace determinant inequality: for positive semidefinite
`H : Matrix (m × k) (m × k) ℂ` with `Nonempty m`,
`H.det.re ≤ (H.partialTraceLeft.det.re / (Fintype.card m : ℝ) ^ Fintype.card k) ^ Fintype.card m`.
-/
theorem det_le_det_partialTraceLeft_div_pow {m k : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype k] [DecidableEq k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    H.det.re ≤
      (H.partialTraceLeft.det.re / (Fintype.card m : ℝ) ^ Fintype.card k) ^ Fintype.card m := by
  have hfk := prod_det_le_det_mean_pow (fun i : m ↦ posSemidef_blockMatrix hH i)
  rw [← partialTraceLeft_eq_sum_blockMatrix, det_real_smul_re, inv_pow, inv_mul_eq_div] at hfk
  exact (re_det_le_prod_blockMatrix hH).trans hfk

/-- `ComplexOrder` formulation of `det_le_det_partialTraceLeft_div_pow`. -/
theorem det_le_det_partialTraceLeft_div_pow_complex {m k : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype k] [DecidableEq k] {H : Matrix (m × k) (m × k) ℂ}
    (hH : H.PosSemidef) :
    H.det ≤
      (H.partialTraceLeft.det / (Fintype.card m : ℂ) ^ Fintype.card k) ^ Fintype.card m :=
  complex_det_le_div_pow hH hH.partialTraceLeft (Fintype.card m) (Fintype.card k)
    (Fintype.card m) (det_le_det_partialTraceLeft_div_pow hH)

/-- Strengthened right-partial-trace determinant inequality: for positive semidefinite
`H : Matrix (m × k) (m × k) ℂ` with `Nonempty k`,
`H.det.re ≤ (H.partialTraceRight.det.re / (Fintype.card k : ℝ) ^ Fintype.card m) ^ Fintype.card k`.
-/
theorem det_le_det_partialTraceRight_div_pow {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    H.det.re ≤
      (H.partialTraceRight.det.re / (Fintype.card k : ℝ) ^ Fintype.card m) ^ Fintype.card k := by
  have hswap := det_le_det_partialTraceLeft_div_pow ((posSemidef_blockSwap H).mpr hH)
  rwa [det_blockSwap, ← partialTraceRight_eq_partialTraceLeft_blockSwap] at hswap

/-- `ComplexOrder` formulation of `det_le_det_partialTraceRight_div_pow`. -/
theorem det_le_det_partialTraceRight_div_pow_complex {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ}
    (hH : H.PosSemidef) :
    H.det ≤
      (H.partialTraceRight.det / (Fintype.card k : ℂ) ^ Fintype.card m) ^ Fintype.card k :=
  complex_det_le_div_pow hH hH.partialTraceRight (Fintype.card k) (Fintype.card m)
    (Fintype.card k) (det_le_det_partialTraceRight_div_pow hH)

/-- Fiedler–Markham inequality: for positive semidefinite `H : Matrix (m × k) (m × k) ℂ` with
`Nonempty m` and `Nonempty k`,
`H.det.re ≤ (H.partialTraceRight.det.re / Fintype.card k) ^ Fintype.card k`. -/
theorem fiedler_markham {m k : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    H.det.re ≤ (H.partialTraceRight.det.re / Fintype.card k) ^ Fintype.card k := by
  have hnn := det_re_nonneg_of_posSemidef hH.partialTraceRight
  have hk_ge : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.card_pos (α := k)
  exact (det_le_det_partialTraceRight_div_pow hH).trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hnn (by positivity) (le_self_pow₀ hk_ge Fintype.card_ne_zero)) _)

/-- Lin's left-partial-trace determinant inequality: for positive semidefinite
`H : Matrix (m × k) (m × k) ℂ` with `Nonempty m` and `Nonempty k`,
`H.det.re ≤ (H.partialTraceLeft.det.re / Fintype.card m) ^ Fintype.card m`. -/
theorem lin_partialTraceLeft_det {m k : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ} (hH : H.PosSemidef) :
    H.det.re ≤ (H.partialTraceLeft.det.re / Fintype.card m) ^ Fintype.card m := by
  have hswap := fiedler_markham ((posSemidef_blockSwap H).mpr hH)
  rwa [det_blockSwap, ← partialTraceLeft_eq_partialTraceRight_blockSwap] at hswap

end FiedlerMarkham

/-! ### 3. Generalized Pauli matrices and quantum averaging for `tr₁` -/

section GeneralizedPauli

/-- The `n × n` generalized Pauli shift matrix `X` acting on standard basis vectors by
`X e_b = e_{b + 1}` modulo `n`. -/
def pauliShift (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then 1 else 0

/-- Definitional expansion of `pauliShift`. -/
theorem pauliShift_def (n : ℕ) [NeZero n] :
    pauliShift n = Matrix.of fun a b ↦ if a = b + 1 then 1 else 0 := by rfl
/-- Entrywise evaluation of `pauliShift`. -/
@[simp, grind =] theorem pauliShift_apply (n : ℕ) [NeZero n] (a b : Fin n) :
    pauliShift n a b = if a = b + 1 then 1 else 0 := by rfl

/-- The `j`-th column of `pauliShift n` is the `(j + 1)`-th standard basis vector. -/
@[simp] theorem pauliShift_col (n : ℕ) [NeZero n] (j : Fin n) :
    (pauliShift n).col j = Pi.single (j + 1) 1 := by
  ext i; simp [col_apply, pauliShift_apply, Pi.single_apply]

/-- Action of `pauliShift n` on the `j`-th standard basis vector:
`pauliShift n *ᵥ Pi.single j 1 = Pi.single (j + 1) 1`. -/
theorem pauliShift_mulVec_single (n : ℕ) [NeZero n] (j : Fin n) :
    pauliShift n *ᵥ Pi.single j 1 = Pi.single (j + 1) 1 := by simp

/-- The `n × n` generalized Pauli clock matrix `Y = diag(1, ω, …, ω^{n-1})` where
`ω = exp (2 π i / n)`. -/
def pauliClock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun j : Fin n ↦ Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n)

/-- Definitional expansion of `pauliClock`. -/
theorem pauliClock_def (n : ℕ) :
    pauliClock n =
      diagonal fun j : Fin n ↦ Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n) := by rfl
/-- Diagonal entries of `pauliClock`. -/
@[simp] theorem pauliClock_apply_self (n : ℕ) (j : Fin n) :
    pauliClock n j j = Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n) := by
  rw [pauliClock_def, diagonal_apply_eq]
/-- Off-diagonal entries of `pauliClock` vanish. -/
@[simp] theorem pauliClock_apply_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pauliClock n i j = 0 := by rw [pauliClock_def, diagonal_apply_ne _ hij]

/-- The `j`-th column of `pauliClock n` is `exp (2 π j i / n) • Pi.single j 1`. -/
@[simp] theorem pauliClock_col (n : ℕ) (j : Fin n) :
    (pauliClock n).col j =
      Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n) • Pi.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [col_apply]
  · simp [col_apply, pauliClock_apply_ne n hij, Pi.single_eq_of_ne hij]

/-- Action of `pauliClock n` on the `j`-th standard basis vector:
`pauliClock n *ᵥ Pi.single j 1 = exp (2 π j i / n) • Pi.single j 1`. -/
theorem pauliClock_mulVec_single (n : ℕ) (j : Fin n) :
    pauliClock n *ᵥ Pi.single j 1 =
      Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n) • Pi.single j 1 := by simp

/-- The generalized Pauli shift matrix `pauliShift n` is unitary. -/
theorem pauliShift_mem_unitaryGroup (n : ℕ) [NeZero n] :
    pauliShift n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single (a - 1)]
  · rw [conjTranspose_apply, pauliShift_apply, pauliShift_apply, sub_add_cancel,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · intro x _ hx
    simp [pauliShift_apply, show a ≠ x + 1 from fun h ↦ hx (by rw [h, add_sub_cancel_right])]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma star_pauliClock_root (n : ℕ) (j : Fin n) :
    star (Complex.exp (2 * Real.pi * (j : ℂ) * Complex.I / n)) =
      Complex.exp (-(2 * Real.pi * (j : ℂ) * Complex.I / n)) := by
  have harg : (2 : ℂ) * Real.pi * (j : ℂ) * Complex.I / n =
      ((2 * Real.pi * (j : ℝ) / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp

/-- The generalized Pauli clock matrix `pauliClock n` is unitary. -/
theorem pauliClock_mem_unitaryGroup (n : ℕ) :
    pauliClock n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliClock_def, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext j
  rw [Pi.star_apply, star_pauliClock_root, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma pauliShift_pow_apply (n : ℕ) [NeZero n] (l : ℕ) (a b : Fin n) :
    (pauliShift n ^ l) a b = if a = b + Fin.ofNat n l then 1 else 0 := by
  induction l generalizing a b with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (b + 1)]
      · have hsucc : Fin.ofNat n (l + 1) = Fin.ofNat n l + 1 := by
          ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
        rw [ih, pauliShift_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hsucc]
        congr 1; rw [add_assoc, add_comm (1 : Fin n)]
      · intro x _ hx; simp [pauliShift_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma pauliClock_pow_eq (n : ℕ) (j : ℕ) :
    pauliClock n ^ j =
      diagonal fun r : Fin n ↦ (Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I / n)) ^ j := by
  rw [pauliClock_def, diagonal_pow]; rfl

private lemma sum_pauliClock_root_pow {n : ℕ} [NeZero n] (r s : Fin n) :
    ∑ j : Fin n,
      (Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I / n)) ^ (j : ℕ) *
        star ((Complex.exp (2 * Real.pi * (s : ℂ) * Complex.I / n)) ^ (j : ℕ)) =
      if r = s then (n : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I / n) *
    star (Complex.exp (2 * Real.pi * (s : ℂ) * Complex.I / n))
  have hterm (j : Fin n) :
      (Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I / n)) ^ (j : ℕ) *
        star ((Complex.exp (2 * Real.pi * (s : ℂ) * Complex.I / n)) ^ (j : ℕ)) =
        z ^ (j : ℕ) := by rw [star_pow, ← mul_pow]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j)]
  by_cases hrs : r = s
  · subst hrs; simp [z, star_pauliClock_root, ← Complex.exp_add]
  · have hz_eq :
        z = Complex.exp (2 * Real.pi * ((r.val : ℤ) - (s.val : ℤ) : ℤ) * Complex.I / n) := by
      dsimp only [z]; rw [star_pauliClock_root, ← Complex.exp_add]
      congr 1; push_cast [Int.cast_sub, Int.cast_natCast]; ring
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hz_pow : z ^ n = 1 := by
      rw [hz_eq, ← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * ((r.val : ℤ) -
          (s.val : ℤ) : ℤ) * Complex.I / n) = (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) by field_simp [hn0], Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hz_eq ▸ h1)
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) / (n : ℂ) = m := mul_right_cancel₀ hpi
        (by calc (((r.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * ((r.val : ℤ) - (s.val : ℤ) : ℤ) * Complex.I / n := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm)
      have hint : (r.val : ℤ) - (s.val : ℤ) = m * (n : ℤ) := by
        exact_mod_cast (div_eq_iff hn0).mp hdiv
      have hlt : |(r.val : ℤ) - (s.val : ℤ)| < (n : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have hm0 : m = 0 := by
        by_contra hm_ne
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        have : (n : ℤ) ≤ |(r.val : ℤ) - (s.val : ℤ)| := by
          rw [hint, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]; nlinarith
        omega
      rw [hm0, zero_mul, sub_eq_zero] at hint; exact hrs (Fin.ext (by omega))
    simp only [hrs, ↓reduceIte]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hz_pow, sub_self])).resolve_right
      (sub_ne_zero.mpr hz_ne)

/-- Quantum-averaging identity for the left partial trace: averaging the conjugation of `H` by
`(X^l Y^j) ⊗ₖ I_k` over `l, j : Fin n` and scaling by `n⁻¹` recovers `I_n ⊗ₖ H.partialTraceLeft`. -/
theorem average_pauli_conj_partialTraceLeft {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ}
    [NeZero n] (H : Matrix (Fin n × k) (Fin n × k) ℂ) :
    ((n : ℂ)⁻¹) • ∑ l : Fin n, ∑ j : Fin n,
        (((pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) ⊗ₖ (1 : Matrix k k ℂ)) * H *
          ((pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) ⊗ₖ (1 : Matrix k k ℂ))ᴴ) =
      (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ H.partialTraceLeft := by
  have hterm (l j a b : Fin n) (p q : k) :
      ((((pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) ⊗ₖ (1 : Matrix k k ℂ)) * H *
        ((pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) ⊗ₖ (1 : Matrix k k ℂ))ᴴ)
          (a, p) (b, q)) =
        (Complex.exp (2 * Real.pi * ((a - l : Fin n) : ℂ) * Complex.I / n)) ^ (j : ℕ) *
          star ((Complex.exp (2 * Real.pi * ((b - l : Fin n) : ℂ) * Complex.I / n)) ^ (j : ℕ)) *
          H (a - l, p) (b - l, q) := by
    have hM (x y : Fin n) : (pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) x y =
        (if x = y + l then 1 else 0) *
          (Complex.exp (2 * Real.pi * (y : ℂ) * Complex.I / n)) ^ (j : ℕ) := by
      simp [Matrix.mul_apply, pauliShift_pow_apply, pauliClock_pow_eq, diagonal_apply]
    have hleft : (((pauliShift n ^ (l : ℕ) * pauliClock n ^ (j : ℕ)) ⊗ₖ (1 : Matrix k k ℂ)) * H)
          (a, p) (b - l, q) =
        (Complex.exp (2 * Real.pi * ((a - l : Fin n) : ℂ) * Complex.I / n)) ^ (j : ℕ) *
          H (a - l, p) (b - l, q) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hM]
      rw [Finset.sum_eq_single (a - l)]
      · simp [sub_add_cancel]
      · intro r _ hr; simp [show a ≠ r + l from fun h ↦ hr (by rw [h, add_sub_cancel_right])]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply, hM]
    rw [Finset.sum_eq_single (b - l)]
    · simp only [sub_add_cancel, ↓reduceIte, one_mul, hleft]; ring
    · intro s _ hs; simp [show b ≠ s + l from fun h ↦ hs (by rw [h, add_sub_cancel_right])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  ext ⟨a, p⟩ ⟨b, q⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kronecker_apply, Matrix.one_apply,
    partialTraceLeft_apply]
  simp_rw [hterm _ _ a b p q]; rw [Finset.sum_comm]
  have hinner (l : Fin n) : ∑ j : Fin n,
      (Complex.exp (2 * Real.pi * ((a - l : Fin n) : ℂ) * Complex.I / n)) ^ (j : ℕ) *
        star ((Complex.exp (2 * Real.pi * ((b - l : Fin n) : ℂ) * Complex.I / n)) ^ (j : ℕ)) *
        H (a - l, p) (b - l, q) =
      (if a = b then (n : ℂ) else 0) * H (a - l, p) (b - l, q) := by
    rw [← Finset.sum_mul, sum_pauliClock_root_pow]; simp [sub_eq_iff_eq_add]
  rw [Finset.sum_comm]; simp_rw [hinner, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst hab
    have hbij : ∑ l : Fin n, H (a - l, p) (a - l, q) = ∑ r : Fin n, H (r, p) (r, q) :=
      Equiv.sum_comp ⟨fun l ↦ a - l, fun r ↦ a - r, fun l ↦ sub_sub_cancel a l,
        fun r ↦ sub_sub_cancel a r⟩ fun r ↦ H (r, p) (r, q)
    simp only [↓reduceIte, one_mul, hbij, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]
  · simp [hab]

end GeneralizedPauli

/-! ### 4. Sector-matrix partial-trace determinant inequalities -/

section SectorTraceInequalities

private lemma kronecker_mem_unitaryGroup {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] {A : Matrix m m ℂ} {B : Matrix k k ℂ}
    (hA : A ∈ unitaryGroup m ℂ) (hB : B ∈ unitaryGroup k ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (m × k) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hAA : A * Aᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hA
  have hBB : B * Bᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hB
  rw [hAA, hBB, one_kronecker_one]

private lemma hermitianPart_unitary_conj {n : Type*} [Fintype n] (U H : Matrix n n ℂ) :
    (U * H * Uᴴ).hermitianPart = U * H.hermitianPart * Uᴴ := by
  rw [hermitianPart_def, hermitianPart_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
private lemma partialTraceLeft_hermitianPart {m k : Type*} [Fintype m]
    (H : Matrix (m × k) (m × k) ℂ) :
    H.hermitianPart.partialTraceLeft = H.partialTraceLeft.hermitianPart := by
  rw [hermitianPart_def, hermitianPart_def, partialTraceLeft_smul, partialTraceLeft_add,
    partialTraceLeft_conjTranspose]
private lemma norm_det_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (H : Matrix n n ℂ) : ‖(U * H * Uᴴ).det‖ = ‖H.det‖ := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← det_mul, hUU, det_one]
  rw [det_mul, det_mul, mul_right_comm, hdetU, one_mul]
private lemma cos_pow_mul_norm_det_le_partialTraceLeft_fin {n : ℕ} [NeZero n] {k : Type*}
    [Fintype k] [DecidableEq k] {H : Matrix (Fin n × k) (Fin n × k) ℂ}
    {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2) (hH : IsSectorMatrix H α) :
    Real.cos α ^ (n * Fintype.card k) * ‖H.det‖ ≤
      (‖H.partialTraceLeft.det‖ / (n : ℝ) ^ Fintype.card k) ^ n := by
  let U : Fin n × Fin n → Matrix (Fin n × k) (Fin n × k) ℂ := fun p ↦
    (pauliShift n ^ (p.1 : ℕ) * pauliClock n ^ (p.2 : ℕ)) ⊗ₖ (1 : Matrix k k ℂ)
  have hU_unit (p) : U p ∈ unitaryGroup (Fin n × k) ℂ := kronecker_mem_unitaryGroup
    (Submonoid.mul_mem _ (Submonoid.pow_mem _ (pauliShift_mem_unitaryGroup n) _)
      (Submonoid.pow_mem _ (pauliClock_mem_unitaryGroup n) _)) (one_mem _)
  let M : Fin n × Fin n → Matrix (Fin n × k) (Fin n × k) ℂ :=
    fun p ↦ U p * H.hermitianPart * (U p)ᴴ
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hterm (p) : Real.cos α ^ (n * Fintype.card k) * ‖H.det‖ ≤ (M p).det.re := by
    have hlin := (hH.unitary_conj (hU_unit p)).cos_pow_mul_norm_det_le hα
    rwa [Fintype.card_prod, Fintype.card_fin, norm_det_unitary_conj (hU_unit p),
      hermitianPart_unitary_conj] at hlin
  have hprod_le : (Real.cos α ^ (n * Fintype.card k) * ‖H.det‖) ^ (n * n) ≤
      ∏ p : Fin n × Fin n, (M p).det.re :=
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] :
      (Real.cos α ^ (n * Fintype.card k) * ‖H.det‖) ^ (n * n) =
        ∏ _p : Fin n × Fin n, Real.cos α ^ (n * Fintype.card k) * ‖H.det‖).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ hterm p)
  have hfk := prod_det_le_det_mean_pow fun p ↦
    hH.posDef_hermitianPart.posSemidef.mul_mul_conjTranspose_same (U p)
  rw [Fintype.card_prod, Fintype.card_fin] at hfk
  have havg : (((n * n : ℕ) : ℝ)⁻¹ • ∑ p : Fin n × Fin n, M p) =
      (n : ℝ)⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ H.partialTraceLeft.hermitianPart) := by
    have hn2 : (((n * n : ℕ) : ℝ)⁻¹ • ∑ p : Fin n × Fin n, M p) =
        (n : ℝ)⁻¹ • (((n : ℂ)⁻¹) • ∑ p : Fin n × Fin n, M p) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
    rw [hn2, Fintype.sum_prod_type, average_pauli_conj_partialTraceLeft H.hermitianPart,
      partialTraceLeft_hermitianPart]
  have htr1_pd := hH.partialTraceLeft.posDef_hermitianPart
  have hdet_avg :
      ((n : ℝ)⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ H.partialTraceLeft.hermitianPart)).det.re =
        (H.partialTraceLeft.hermitianPart.det.re / (n : ℝ) ^ Fintype.card k) ^ n := by
    rw [det_real_smul_re, Fintype.card_prod, Fintype.card_fin, det_kronecker, det_one, one_pow,
      one_mul, Fintype.card_fin]
    have hpow_re : (H.partialTraceLeft.hermitianPart.det ^ n).re =
        H.partialTraceLeft.hermitianPart.det.re ^ n := by
      conv_lhs =>
        rw [← complex_ofReal_det_re_of_posSemidef htr1_pd.posSemidef, ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    simp only [hpow_re, inv_pow, pow_mul]
    rw [← pow_mul, mul_comm n (Fintype.card k), pow_mul, ← inv_pow, ← mul_pow, inv_mul_eq_div]
  have hle_pow : (Real.cos α ^ (n * Fintype.card k) * ‖H.det‖) ^ (n * n) ≤
      ((H.partialTraceLeft.hermitianPart.det.re / (n : ℝ) ^ Fintype.card k) ^ n) ^ (n * n) :=
    hprod_le.trans (hfk.trans_eq (by rw [havg, hdet_avg]))
  have hroot := (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (div_nonneg
    (det_re_nonneg_of_posSemidef htr1_pd.posSemidef) (by positivity)) _)
    (mul_ne_zero (NeZero.ne n) (NeZero.ne n))).mp hle_pow
  exact hroot.trans (pow_le_pow_left₀ (div_nonneg (det_re_nonneg_of_posSemidef htr1_pd.posSemidef)
    (by positivity)) (div_le_div_of_nonneg_right (det_hermitianPart_le_norm_det htr1_pd)
    (by positivity)) _)

/-- Li's sector-matrix left-partial-trace determinant inequality: for any sector matrix
`H : Matrix (m × k) (m × k) ℂ` of angle `0 ≤ α < π / 2` with `Nonempty m`,
`Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
  (‖H.partialTraceLeft.det‖ / (Fintype.card m : ℝ) ^ Fintype.card k) ^ Fintype.card m`. -/
theorem IsSectorMatrix.cos_pow_mul_norm_det_le_partialTraceLeft {m k : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype k] [DecidableEq k]
    {H : Matrix (m × k) (m × k) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hH : IsSectorMatrix H α) :
    Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
      (‖H.partialTraceLeft.det‖ / (Fintype.card m : ℝ) ^ Fintype.card k) ^ Fintype.card m := by
  let n := Fintype.card m; have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e := (Fintype.equivFin m).symm; let eprod := e.prodCongr (Equiv.refl k)
  let H' := H.submatrix eprod eprod
  have htr : H'.partialTraceLeft = H.partialTraceLeft := by
    ext i j; simpa [H', eprod] using Equiv.sum_comp e fun y : m ↦ H (y, i) (y, j)
  have hfin := cos_pow_mul_norm_det_le_partialTraceLeft_fin hα (hH.submatrix_inj eprod.injective)
  rwa [det_submatrix_equiv_self eprod H, htr] at hfin

/-- Kuai's sector-matrix right-partial-trace determinant inequality: for any sector matrix
`H : Matrix (m × k) (m × k) ℂ` of angle `0 ≤ α < π / 2` with `Nonempty k`,
`Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
  (‖H.partialTraceRight.det‖ / (Fintype.card k : ℝ) ^ Fintype.card m) ^ Fintype.card k`. -/
theorem IsSectorMatrix.kuai_partialTraceRight_det_bound {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ}
    {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2) (hH : IsSectorMatrix H α) :
    Real.cos α ^ (Fintype.card m * Fintype.card k) * ‖H.det‖ ≤
      (‖H.partialTraceRight.det‖ / (Fintype.card k : ℝ) ^ Fintype.card m) ^ Fintype.card k := by
  have hswap := hH.blockSwap.cos_pow_mul_norm_det_le_partialTraceLeft hα
  rwa [mul_comm (Fintype.card k) (Fintype.card m), det_blockSwap,
    ← partialTraceRight_eq_partialTraceLeft_blockSwap] at hswap

/-- Kuai's sector-matrix left-partial-trace determinant bound with exponent `(3 * card m - 2) *
card k`: for any sector matrix `H : Matrix (m × k) (m × k) ℂ` of angle `0 ≤ α < π / 2` with
`Nonempty m` and `Nonempty k`,
`Real.cos α ^ ((3 * Fintype.card m - 2) * Fintype.card k) * ‖H.det‖ ≤
  (‖H.partialTraceLeft.det‖ / Fintype.card m) ^ Fintype.card m`. -/
theorem IsSectorMatrix.kuai_partialTraceLeft_det_bound {m k : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype k] [DecidableEq k] [Nonempty k] {H : Matrix (m × k) (m × k) ℂ}
    {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2) (hH : IsSectorMatrix H α) :
    Real.cos α ^ ((3 * Fintype.card m - 2) * Fintype.card k) * ‖H.det‖ ≤
      (‖H.partialTraceLeft.det‖ / Fintype.card m) ^ Fintype.card m := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hm_pos : 1 ≤ Fintype.card m := Fintype.card_pos
  have hcos_pow : Real.cos α ^ ((3 * Fintype.card m - 2) * Fintype.card k) ≤
      Real.cos α ^ (Fintype.card m * Fintype.card k) :=
    pow_le_pow_of_le_one hcos_pos.le (Real.cos_le_one α) (Nat.mul_le_mul_right _ (by omega))
  have hm_ge : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm_pos
  have hrhs : (‖H.partialTraceLeft.det‖ / (Fintype.card m : ℝ) ^ Fintype.card k) ^ Fintype.card m ≤
      (‖H.partialTraceLeft.det‖ / Fintype.card m) ^ Fintype.card m :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (le_self_pow₀ hm_ge Fintype.card_ne_zero)) _
  exact ((mul_le_mul_of_nonneg_right hcos_pow (norm_nonneg _)).trans
    (hH.cos_pow_mul_norm_det_le_partialTraceLeft hα)).trans hrhs

end SectorTraceInequalities

end Papers.arxiv_2003_04520
