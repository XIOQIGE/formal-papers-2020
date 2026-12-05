module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2006_02539.OAAAndSimulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Physical Models in Permutation Matrix Representation (Section 4)

This module formalizes Section 4 (Table 3, Section 4.1 Fermi-Hubbard model, Section 4.2 electronic
structure plane-wave dual-basis model, Section 4.3 Schwinger model) of Kalev & Hen
(`arXiv:2006.02539`), built on `Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow`, together
with compiling counterexamples and sharp repairs for the sign/norm discrepancies in Section 4 and
a concrete intended-domain joint-hypothesis witness for the end-to-end simulation pipeline.

## Main definitions

* `Papers.arxiv_2006_02539.bitSingle`, `siteX`, `siteZ`, `siteY`, `zString`: single-site and
  subset Pauli operators on `ι → Bool`.
* `Papers.arxiv_2006_02539.jwString`, `jwAnnihilate`, `jwCreate`: Jordan-Wigner fermionic
  operators on `Fin n → Bool`.
* `Papers.arxiv_2006_02539.spinModel2PMR`, `spinModel3PMR`: Table 3 spin models in PMR form.
* `Papers.arxiv_2006_02539.fhMode`, `fermiHubbardPMR`: Fermi-Hubbard Hamiltonian in PMR form.
* `Papers.arxiv_2006_02539.schwingerHamiltonian`, `schwingerPMR`: `N`-site Schwinger model and
  its exact PMR decomposition.

## Main results

* `siteX_mul_add_siteY_mul`: exact identity `X_i X_j + Y_i Y_j = (1 - Z_i Z_j) X_i X_j` (`i ≠ j`).
* `matrixMaxNorm_diagonal_pauliZ_sum`, `matrixMaxNorm_zString_mul_one_sub_ZZ`: exact max-norms.
* `table3_model2_maxNorm_counterexample`, `spinModel2PMR_hamiltonian_and_maxNorm`,
  `spinModel3PMR_hamiltonian_and_maxNorm`: Table 3 spin-model analysis.
* `jwAnnihilate_anticomm`, `jwCreate_mul_jwAnnihilate_add`, `jwNumberOp_eq`,
  `jwAnnihilate_eq_pmr`, `jwCreate_eq_pmr`, `jwHopping_eq_pmr`, `jwHopping_diag_maxNorm`,
  `fermiHubbardPMR_hamiltonian_and_maxNorm`, `fermiHubbard_jw_sign_counterexample`,
  `fermiHubbard_hopping_counterexample`: Section 4.1.
* `elecStruct_offDiag_eq_pmr`, `elecStruct_sign_counterexample`,
  `elecStruct_T_factor_counterexample`: Section 4.2.
* `schwingerPMR_hamiltonian_eq`, `schwingerPMR_isHermitian`, `schwingerPMR_offDiag_maxNorm`,
  `schwinger_T_counterexample`: Section 4.3.
* `schwinger_2site_simulation_witness`: non-degenerate joint-hypothesis witness for
  `single_step_oaa_simulation_error` and `multi_step_simulation_error`.
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators Cslib.Quantum Cslib.BitString PMRHamiltonian
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Single-site and subset Pauli operators on `ι → Bool` -/

private theorem bool_add_false (b : Bool) : b + false = b := by cases b <;> rfl

private theorem bool_add_true (b : Bool) : b + true = !b := by cases b <;> rfl

/-- Single-bit indicator vector on `ι` equal to `true` at `i` and `false` elsewhere. -/
def bitSingle {ι : Type*} [DecidableEq ι] (i : ι) : ι → Bool :=
  fun k ↦ decide (k = i)

/-- Single-site Pauli-`X` operator `X_i` on `ι → Bool`. -/
noncomputable def siteX {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliXPow (bitSingle i)

/-- Single-site Pauli-`Z` operator `Z_i` on `ι → Bool`. -/
noncomputable def siteZ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliZPow (bitSingle i)

/-- Single-site Pauli-`Y` operator `Y_i = -i Z_i X_i` on `ι → Bool`. -/
noncomputable def siteY {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  (-Complex.I) • (siteZ i * siteX i)

/-- Product of Pauli-`Z` operators `∏_{k ∈ S} Z_k` on a finite subset `S ⊆ ι`,
defined canonically via `Cslib.Quantum.pauliZPow`. -/
noncomputable def zString {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliZPow (fun k ↦ decide (k ∈ S))

/-- Dot product of `bitSingle i` with any bitstring `z` equals `z i`. -/
@[simp]
theorem bitSingle_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (z : ι → Bool) :
    bitSingle i ⬝ᵥ z = z i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [bitSingle, decide_true]; cases z i <;> rfl
  · intro k _ hk; simp only [bitSingle, decide_eq_false hk]; cases z k <;> rfl
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Dot product of two single-bit indicators `bitSingle i ⬝ᵥ bitSingle j = decide (i = j)`. -/
theorem bitSingle_dotProduct_bitSingle {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    bitSingle i ⬝ᵥ bitSingle j = decide (i = j) := by
  rw [bitSingle_dotProduct, bitSingle]

/-- Entry evaluation of `siteZ i`. -/
theorem siteZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (y z : ι → Bool) :
    siteZ i y z = if y = z then (signVal (z i) : ℂ) else 0 := by
  rw [siteZ, pauliZPow_apply, bitSingle_dotProduct]

/-- Entry evaluation of `siteX i`. -/
theorem siteX_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (y z : ι → Bool) :
    siteX i y z = if z = y + bitSingle i then 1 else 0 := by
  rw [siteX, pauliXPow_apply]

/-- Entry evaluation of `siteZ i * siteZ j`. -/
private theorem siteZ_mul_siteZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (y z : ι → Bool) :
    (siteZ i * siteZ j) y z =
      if y = z then (signVal (z i) : ℂ) * (signVal (z j) : ℂ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases hyz : y = z
    · subst hyz; simp [siteZ_apply]
    · simp [siteZ_apply, hyz]
  · intro w _ hwy; rw [siteZ_apply, ite_eq_right (Ne.symm hwy), zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- `Equiv.addRight (bitSingle p + bitSingle q)` is fixed-point-free whenever `p ≠ q`. -/
private theorem addRight_bitSingle_pair_ne {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q)
    (z : ι → Bool) :
    Equiv.addRight (bitSingle p + bitSingle q) z ≠ z := by
  intro h
  have hp := congrFun h p
  simp only [Equiv.coe_addRight, Pi.add_apply, bitSingle, decide_true, decide_eq_false hpq,
    bool_add_false, bool_add_true] at hp
  cases z p <;> simp at hp

/-- Helper for permutation matrices defined by `Equiv.addRight v`. -/
private theorem permMatrix_addRight_eq_pauliXPow {ι : Type*} [Fintype ι]
    {M : ℕ} (H : PMRHamiltonian (ι → Bool) M) (i : Fin M) (v : ι → Bool)
    (hperm : H.perm i = Equiv.addRight v) :
    H.permMatrix i = pauliXPow v := by
  classical
  ext y z
  rw [permMatrix_apply, pauliXPow_apply, hperm]
  simp only [Equiv.coe_addRight]
  have hiff : y = z + v ↔ z = y + v := by
    constructor <;> rintro rfl <;> rw [add_assoc, Cslib.BitString.add_self, add_zero]
  exact if_congr hiff rfl rfl

/-- Helper for collapsing two zero-product branches in CAR proofs. -/
private theorem ite_mul_ite_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℂ)
    (h : ¬ (P ∧ Q)) :
    (if P then a else 0) * (if Q then b else 0) = 0 := by
  by_cases hP : P
  · rw [ite_eq_right (fun hQ ↦ h ⟨hP, hQ⟩), mul_zero]
  · rw [ite_eq_right hP, zero_mul]

/-- `siteX i` is Hermitian. -/
theorem siteX_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (siteX i).IsHermitian := by
  unfold siteX; exact pauliXPow_isHermitian _

/-- `siteZ i` is Hermitian. -/
theorem siteZ_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (siteZ i).IsHermitian := by
  unfold siteZ; exact pauliZPow_isHermitian _

/-- `Z_i * X_i = -(X_i * Z_i)` on the same site. -/
theorem siteZ_mul_siteX_same {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    siteZ i * siteX i = -(siteX i * siteZ i) := by
  unfold siteZ siteX
  rw [pauliZPow_mul_pauliXPow, bitSingle_dotProduct_bitSingle]
  simp [signVal_true]

/-- `Z_i` and `X_j` commute on distinct sites `i ≠ j`. -/
theorem siteZ_mul_siteX_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    siteZ i * siteX j = siteX j * siteZ i := by
  unfold siteZ siteX
  rw [pauliZPow_mul_pauliXPow, bitSingle_dotProduct_bitSingle]
  simp [hij.symm, signVal_false]

/-- `X_i` and `X_j` commute for all sites. -/
theorem siteX_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    siteX i * siteX j = siteX j * siteX i := by
  unfold siteX
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

/-- `Z_i` and `Z_j` commute for all sites. -/
theorem siteZ_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    siteZ i * siteZ j = siteZ j * siteZ i := by
  unfold siteZ
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- `X_i * X_i = 1`. -/
theorem siteX_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    siteX i * siteX i = 1 := by
  unfold siteX; exact pauliXPow_mul_self _

/-- `Z_i * Z_i = 1`. -/
theorem siteZ_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    siteZ i * siteZ i = 1 := by
  unfold siteZ; exact pauliZPow_mul_self _

/-- `Y_i` is Hermitian. -/
theorem siteY_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (siteY i).IsHermitian := by
  rw [Matrix.IsHermitian, siteY, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (siteX_isHermitian i).eq, (siteZ_isHermitian i).eq]
  have hZX : siteX i * siteZ i = -(siteZ i * siteX i) := by
    rw [siteZ_mul_siteX_same, neg_neg]
  change (star (-Complex.I)) • (siteX i * siteZ i) = (-Complex.I) • (siteZ i * siteX i)
  rw [hZX, smul_neg]
  simp [Complex.conj_I]

/-- `Y_i * Y_j = -(Z_i * Z_j) * (X_i * X_j)` for distinct sites `i ≠ j`. -/
theorem siteY_mul_siteY_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    siteY i * siteY j = -(siteZ i * siteZ j * (siteX i * siteX j)) := by
  unfold siteY
  rw [smul_mul_smul_comm]
  have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp [Complex.I_mul_I]
  rw [hI2, neg_one_smul]
  congr 1
  calc
    siteZ i * siteX i * (siteZ j * siteX j)
      = siteZ i * (siteX i * siteZ j) * siteX j := by simp [Matrix.mul_assoc]
    _ = siteZ i * (siteZ j * siteX i) * siteX j := by rw [← siteZ_mul_siteX_ne hij.symm]
    _ = siteZ i * siteZ j * (siteX i * siteX j) := by simp [Matrix.mul_assoc]

/-- Fundamental PMR hopping identity for distinct sites `i ≠ j`:
`X_i X_j + Y_i Y_j = (1 - Z_i Z_j) (X_i X_j)`. -/
theorem siteX_mul_add_siteY_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    siteX i * siteX j + siteY i * siteY j =
      ((1 : Matrix (ι → Bool) (ι → Bool) ℂ) - siteZ i * siteZ j) * (siteX i * siteX j) := by
  rw [siteY_mul_siteY_ne hij, sub_mul, Matrix.one_mul, sub_eq_add_neg]

/-- `zString ∅ = 1`. -/
@[simp]
theorem zString_empty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    zString (∅ : Finset ι) = 1 := by
  ext y z
  unfold zString
  rw [pauliZPow_apply, Matrix.one_apply]
  have hdot : (fun _ : ι ↦ false) ⬝ᵥ z = false := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases z k <;> rfl
  have h0 : (fun k : ι ↦ decide (k ∈ (∅ : Finset ι))) = fun _ ↦ false := by funext _; simp
  rw [h0, hdot, signVal_false]
  simp

/-- `zString S` is Hermitian. -/
theorem zString_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (zString S).IsHermitian := by
  unfold zString; exact pauliZPow_isHermitian _

/-- `zString S * zString S = 1`. -/
theorem zString_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    zString S * zString S = 1 := by
  unfold zString; exact pauliZPow_mul_self _

/-- `zString S` commutes with `siteZ r`. -/
theorem zString_comm_siteZ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (r : ι) :
    zString S * siteZ r = siteZ r * zString S := by
  unfold zString siteZ
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- `zString S` commutes with `siteX r` when `r ∉ S`. -/
theorem zString_comm_siteX {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) {r : ι}
    (hr : r ∉ S) :
    zString S * siteX r = siteX r * zString S := by
  unfold zString siteX
  rw [pauliZPow_mul_pauliXPow]
  have hdot : bitSingle r ⬝ᵥ (fun k ↦ decide (k ∈ S)) = false := by
    rw [bitSingle_dotProduct]; simp [hr]
  rw [hdot, signVal_false]
  simp

/-- `zString S` anticommutes with `siteX r` when `r ∈ S`. -/
theorem zString_anticomm_siteX {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) {r : ι}
    (hr : r ∈ S) :
    zString S * siteX r = -(siteX r * zString S) := by
  unfold zString siteX
  rw [pauliZPow_mul_pauliXPow]
  have hdot : bitSingle r ⬝ᵥ (fun k ↦ decide (k ∈ S)) = true := by
    rw [bitSingle_dotProduct]; simp [hr]
  rw [hdot, signVal_true]
  simp

/-- Entry evaluation of `zString S`: diagonal with entries `∏_{k ∈ S} (-1)^{z_k}`. -/
theorem zString_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (y z : ι → Bool) :
    zString S y z = if y = z then ∏ k ∈ S, (signVal (z k) : ℂ) else 0 := by
  unfold zString
  rw [pauliZPow_apply]
  have hsign : (signVal ((fun k ↦ decide (k ∈ S)) ⬝ᵥ z) : ℂ) = ∏ k ∈ S, (signVal (z k) : ℂ) := by
    have hdot : (fun k ↦ decide (k ∈ S)) ⬝ᵥ z = ∑ k ∈ S, z k := by
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [hk, decide_true]; cases z k <;> rfl
      · intro k _ hk; simp only [hk, decide_false]; cases z k <;> rfl
    rw [hdot]
    refine Finset.induction_on S ?_ fun a s ha ih ↦ ?_
    · simp only [Finset.sum_empty, Finset.prod_empty]
      change (signVal false : ℂ) = 1
      simp [signVal_false]
    · rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
      have hadd : ∀ u v : Bool, (signVal (u + v) : ℂ) = (signVal u : ℂ) * (signVal v : ℂ) := by
        intro u v
        cases u <;> cases v <;>
          simp [bool_add_false, bool_add_true, signVal_false, signVal_true]
      exact hadd (z a) (∑ k ∈ s, z k)
  rw [hsign]

/-- Exact max-norm of a linear combination of single-site Pauli-`Z` operators:
`‖∑_i c_i Z_i‖_max = ∑_i |c_i|`. -/
theorem matrixMaxNorm_diagonal_pauliZ_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    matrixMaxNorm (∑ i : ι, (c i : ℂ) • siteZ i) = ∑ i : ι, |c i| := by
  have hdiag : (∑ i : ι, (c i : ℂ) • siteZ i) =
      Matrix.diagonal fun z : ι → Bool ↦ ∑ i : ι, ((c i * signVal (z i) : ℝ) : ℂ) := by
    ext y z
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, siteZ_apply, Complex.ofReal_mul]
    · simp only [hyz, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [siteZ_apply, hyz]
  rw [hdiag]
  refine le_antisymm ?_ ?_
  · rw [matrixMaxNorm_diagonal_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro z
    calc
      ‖∑ i : ι, ((c i * signVal (z i) : ℝ) : ℂ)‖
        ≤ ∑ i : ι, ‖((c i * signVal (z i) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i : ι, |c i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_signVal, mul_one]
  · let z₀ : ι → Bool := fun i ↦ decide (c i < 0)
    have hval : ∑ i : ι, ((c i * signVal (z₀ i) : ℝ) : ℂ) = ((∑ i : ι, |c i| : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      dsimp only [z₀]
      by_cases hneg : c i < 0
      · simp [hneg, signVal_true, abs_of_neg hneg]
      · simp [hneg, signVal_false, abs_of_nonneg (not_lt.mp hneg)]
    have hle := norm_apply_le_matrixMaxNorm
      (Matrix.diagonal fun z : ι → Bool ↦ ∑ i : ι, ((c i * signVal (z i) : ℝ) : ℂ)) z₀ z₀
    rw [Matrix.diagonal_apply_eq, hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle
    exact hle

/-- Exact max-norm of `c • zString S * (1 - Z_i Z_j)` for `i ≠ j` equals `2 * |c|`. -/
theorem matrixMaxNorm_zString_mul_one_sub_ZZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {i j : ι} (hij : i ≠ j) (c : ℝ) :
    matrixMaxNorm ((c : ℂ) • (zString S * (1 - siteZ i * siteZ j))) = 2 * |c| := by
  have hdiag : (c : ℂ) • (zString S * (1 - siteZ i * siteZ j)) =
      Matrix.diagonal fun z : ι → Bool ↦
        (c : ℂ) * (∏ k ∈ S, (signVal (z k) : ℂ)) *
          (1 - (signVal (z i) : ℂ) * (signVal (z j) : ℂ)) := by
    ext y z
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [zString_apply, ite_eq_left rfl, Matrix.sub_apply, Matrix.one_apply,
        siteZ_mul_siteZ_apply, Matrix.diagonal_apply]
      by_cases hyz : y = z
      · subst hyz; simp [mul_assoc]
      · simp [hyz]
    · intro w _ hwy; rw [zString_apply, ite_eq_right (Ne.symm hwy), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hdiag]
  refine le_antisymm ?_ ?_
  · rw [matrixMaxNorm_diagonal_le_iff (by positivity)]
    intro z
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    have hprod1 : ∏ k ∈ S, ‖(signVal (z k) : ℂ)‖ = 1 :=
      Finset.prod_eq_one fun k _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_signVal]
    rw [hprod1, mul_one]
    have hdiff : ‖(1 : ℂ) - (signVal (z i) : ℂ) * (signVal (z j) : ℂ)‖ ≤ 2 := by
      cases z i <;> cases z j <;> simp [signVal_false, signVal_true] <;> norm_num
    calc
      |c| * ‖(1 : ℂ) - (signVal (z i) : ℂ) * (signVal (z j) : ℂ)‖ ≤ |c| * 2 :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg c)
      _ = 2 * |c| := mul_comm _ _
  · let z₀ : ι → Bool := bitSingle i
    have hzi : z₀ i = true := by simp [z₀, bitSingle]
    have hzj : z₀ j = false := by simp [z₀, bitSingle, hij.symm]
    have hle := norm_apply_le_matrixMaxNorm (Matrix.diagonal fun z : ι → Bool ↦
      (c : ℂ) * (∏ k ∈ S, (signVal (z k) : ℂ)) *
        (1 - (signVal (z i) : ℂ) * (signVal (z j) : ℂ))) z₀ z₀
    rw [Matrix.diagonal_apply_eq, hzi, hzj, signVal_true, signVal_false, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_prod] at hle
    have hprod1 : ∏ k ∈ S, ‖(signVal (z₀ k) : ℂ)‖ = 1 :=
      Finset.prod_eq_one fun k _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_signVal]
    rw [hprod1, mul_one] at hle
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at hle
    have h2 : ‖(1 : ℂ) - (-1 : ℂ) * 1‖ = 2 := by norm_num
    rw [h2, mul_comm] at hle
    exact hle

/-! ### Section 4 Table 3: Spin models and counterexample to lines 392 and 406 -/

/-- Counterexample for Table 3 (`main.tex` lines 392 and 406):
for Model 2 with `N = 2` qubits and `J̃_{0, j} = 1, J̃_{1, j} = -1`, `|∑_i J̃_{i, j}| = 0`, whereas
`‖∑_i J̃_{i, j} Z_i‖_max = 2` (and analogously for Model 3 with `Z_0 Z_0 - Z_0 Z_1`, `|1 - 1| = 0`
whereas `‖Z_0 Z_0 - Z_0 Z_1‖_max = 2`). -/
theorem table3_model2_maxNorm_counterexample :
    let c : Fin 2 → ℝ := ![1, -1]
    |∑ i : Fin 2, c i| = 0 ∧
      matrixMaxNorm (∑ i : Fin 2, (c i : ℂ) • siteZ i) = 2 ∧
      matrixMaxNorm (siteZ (0 : Fin 2) * siteZ 0 - siteZ 0 * siteZ 1) = 2 := by
  let c : Fin 2 → ℝ := ![1, -1]
  have hsum0 : |∑ i : Fin 2, c i| = 0 := by simp [c, Fin.sum_univ_two]
  have hnorm2 : matrixMaxNorm (∑ i : Fin 2, (c i : ℂ) • siteZ i) = 2 := by
    rw [matrixMaxNorm_diagonal_pauliZ_sum]
    simp [c, Fin.sum_univ_two]
    norm_num
  have hm3 : matrixMaxNorm (siteZ (0 : Fin 2) * siteZ 0 - siteZ 0 * siteZ 1) = 2 := by
    rw [siteZ_mul_self]
    have h1 : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) - siteZ 0 * siteZ 1 =
        ((1 : ℝ) : ℂ) • (zString (∅ : Finset (Fin 2)) * (1 - siteZ 0 * siteZ 1)) := by
      simp
    rw [h1, matrixMaxNorm_zString_mul_one_sub_ZZ ∅ (by decide : (0 : Fin 2) ≠ 1) 1]
    norm_num
  exact ⟨hsum0, hnorm2, hm3⟩

/-- Table 3 Model 2 (`H = ∑ J_{ij} Z_i Z_j + ∑ J̃_{ij} Z_i X_j`) in exact `M = N` PMR form
(repaired from `N + 1` in line 391 and `|∑_i J̃_{ij}|` in line 392). -/
noncomputable def spinModel2PMR {N : ℕ} (J Jtilde : Fin N → Fin N → ℝ) :
    PMRHamiltonian (Fin N → Bool) N where
  diagEnergy := fun z ↦ ∑ i : Fin N, ∑ j : Fin N, J i j * signVal (z i) * signVal (z j)
  offDiagCoeff := fun j z ↦ ∑ i : Fin N, ((Jtilde i j * signVal (z i) : ℝ) : ℂ)
  perm := fun j ↦ Equiv.addRight (bitSingle j)
  fixed_point_free := fun j z h ↦ by
    have hj := congrFun h j
    simp only [Equiv.coe_addRight, Pi.add_apply, bitSingle, decide_true, bool_add_true] at hj
    cases z j <;> simp at hj

/-- `spinModel2PMR` reproduces the exact Model 2 Hamiltonian and has exact off-diagonal max-norm
`‖D_j‖_max = ∑_i |J̃_{ij}|`. -/
theorem spinModel2PMR_hamiltonian_and_maxNorm {N : ℕ} (J Jtilde : Fin N → Fin N → ℝ) :
    (spinModel2PMR J Jtilde).hamiltonian =
        (∑ i : Fin N, ∑ j : Fin N, (J i j : ℂ) • (siteZ i * siteZ j)) +
          ∑ j : Fin N, (∑ i : Fin N, (Jtilde i j : ℂ) • siteZ i) * siteX j ∧
      ∀ j : Fin N, matrixMaxNorm ((spinModel2PMR J Jtilde).offDiagMatrix j) =
        ∑ i : Fin N, |Jtilde i j| := by
  have hDj : ∀ j : Fin N, (spinModel2PMR J Jtilde).offDiagMatrix j =
      ∑ i : Fin N, (Jtilde i j : ℂ) • siteZ i := fun j ↦ by
    ext y z
    rw [offDiagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.sum_apply]
    by_cases hyz : y = z
    · subst hyz; simp [spinModel2PMR, siteZ_apply, Complex.ofReal_mul]
    · simp only [hyz, ↓reduceIte]
      symm; exact Finset.sum_eq_zero fun i _ ↦ by simp [siteZ_apply, hyz]
  have hPj : ∀ j : Fin N, (spinModel2PMR J Jtilde).permMatrix j = siteX j := fun j ↦
    permMatrix_addRight_eq_pauliXPow _ j (bitSingle j) rfl
  have hD0 : (spinModel2PMR J Jtilde).diagMatrix =
      ∑ i : Fin N, ∑ j : Fin N, (J i j : ℂ) • (siteZ i * siteZ j) := by
    ext y z
    rw [diagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, siteZ_mul_siteZ_apply]
    by_cases hyz : y = z
    · subst hyz; simp [spinModel2PMR, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
    · simp [hyz]
  refine ⟨?_, fun j ↦ by rw [hDj j, matrixMaxNorm_diagonal_pauliZ_sum]⟩
  rw [hamiltonian_eq, hD0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hDj j, hPj j]

/-- Table 3 Model 3 (`H = ∑ J_{ijk} Z_i Z_j Z_k + ∑ J̃_{ijk} Z_i Z_j X_k`) in exact `M = N` PMR
form (lines 402–408). -/
noncomputable def spinModel3PMR {N : ℕ} (J Jtilde : Fin N → Fin N → Fin N → ℝ) :
    PMRHamiltonian (Fin N → Bool) N where
  diagEnergy := fun z ↦
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      J i j k * signVal (z i) * signVal (z j) * signVal (z k)
  offDiagCoeff := fun k z ↦
    ∑ i : Fin N, ∑ j : Fin N, ((Jtilde i j k * signVal (z i) * signVal (z j) : ℝ) : ℂ)
  perm := fun k ↦ Equiv.addRight (bitSingle k)
  fixed_point_free := fun k z h ↦ by
    have hk := congrFun h k
    simp only [Equiv.coe_addRight, Pi.add_apply, bitSingle, decide_true, bool_add_true] at hk
    cases z k <;> simp at hk

/-- `spinModel3PMR` reproduces the exact Model 3 Hamiltonian with off-diagonal max-norm bound
`‖D_k‖_max ≤ ∑_{i,j} |J̃_{ijk}|`. -/
theorem spinModel3PMR_hamiltonian_and_maxNorm {N : ℕ} (J Jtilde : Fin N → Fin N → Fin N → ℝ) :
    (spinModel3PMR J Jtilde).hamiltonian =
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (J i j k : ℂ) • (siteZ i * siteZ j * siteZ k)) +
          ∑ k : Fin N,
            (∑ i : Fin N, ∑ j : Fin N, (Jtilde i j k : ℂ) • (siteZ i * siteZ j)) * siteX k ∧
      ∀ k : Fin N, matrixMaxNorm ((spinModel3PMR J Jtilde).offDiagMatrix k) ≤
        ∑ i : Fin N, ∑ j : Fin N, |Jtilde i j k| := by
  have hZZZ : ∀ (i j k : Fin N) (y z : Fin N → Bool),
      (siteZ i * siteZ j * siteZ k) y z =
        if y = z then
          (signVal (z i) : ℂ) * (signVal (z j) : ℂ) * (signVal (z k) : ℂ)
        else 0 := fun i j k y z ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · by_cases hyz : y = z
      · subst hyz; simp [siteZ_mul_siteZ_apply, siteZ_apply]
      · simp [siteZ_mul_siteZ_apply, siteZ_apply, hyz]
    · intro w _ hwy; rw [siteZ_mul_siteZ_apply, ite_eq_right (Ne.symm hwy), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hDk : ∀ k : Fin N, (spinModel3PMR J Jtilde).offDiagMatrix k =
      ∑ i : Fin N, ∑ j : Fin N, (Jtilde i j k : ℂ) • (siteZ i * siteZ j) := fun k ↦ by
    ext y z
    rw [offDiagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, siteZ_mul_siteZ_apply]
    by_cases hyz : y = z
    · subst hyz; simp [spinModel3PMR, Complex.ofReal_mul, mul_assoc]
    · simp [hyz]
  have hPk : ∀ k : Fin N, (spinModel3PMR J Jtilde).permMatrix k = siteX k := fun k ↦
    permMatrix_addRight_eq_pauliXPow _ k (bitSingle k) rfl
  have hD0 : (spinModel3PMR J Jtilde).diagMatrix =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (J i j k : ℂ) • (siteZ i * siteZ j * siteZ k) := by
    ext y z
    rw [diagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hZZZ]
    by_cases hyz : y = z
    · subst hyz; simp [spinModel3PMR, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
    · simp [hyz]
  refine ⟨?_, ?_⟩
  · rw [hamiltonian_eq, hD0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hDk k, hPk k]
  · intro k
    rw [offDiagMatrix_eq_diagonal,
      matrixMaxNorm_diagonal_le_iff
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro z
    dsimp only [spinModel3PMR]
    calc
      ‖∑ i : Fin N, ∑ j : Fin N, ((Jtilde i j k * signVal (z i) * signVal (z j) : ℝ) : ℂ)‖
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            ‖((Jtilde i j k * signVal (z i) * signVal (z j) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = ∑ i : Fin N, ∑ j : Fin N, |Jtilde i j k| := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_signVal, abs_signVal,
            mul_one, mul_one]

/-! ### Section 4.1: Jordan-Wigner operators, CAR, and the Fermi-Hubbard model -/

/-- Jordan-Wigner parity string `∏_{k < j} Z_k` on `n` fermionic modes `Fin n → Bool`. -/
noncomputable def jwString {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  zString (Finset.univ.filter fun k : Fin n ↦ k.1 < j.1)

/-- Jordan-Wigner annihilation operator `a_j = (∏_{k < j} Z_k) · (X_j - i Y_j) / 2`
(Section 4.1, line 431). -/
noncomputable def jwAnnihilate {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  jwString j * ((1 / 2 : ℂ) • (siteX j - Complex.I • siteY j))

/-- Jordan-Wigner creation operator `a_j†` (adjoint of `a_j`). -/
noncomputable def jwCreate {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (jwAnnihilate j)ᴴ

/-- Repaired PMR form of `a_j` (repairing line 436):
`a_j = (∏_{k < j} Z_k) · ((1 - Z_j) / 2) · X_j`. -/
theorem jwAnnihilate_eq_pmr {n : ℕ} (j : Fin n) :
    jwAnnihilate j = jwString j * (((1 / 2 : ℂ) • (1 - siteZ j)) * siteX j) := by
  unfold jwAnnihilate siteY
  congr 1
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
  rw [hI, one_smul, smul_mul_assoc, sub_mul, Matrix.one_mul]

/-- Repaired PMR form of `a_j†` (repairing line 438):
`a_j† = (∏_{k < j} Z_k) · ((1 + Z_j) / 2) · X_j`. -/
theorem jwCreate_eq_pmr {n : ℕ} (j : Fin n) :
    jwCreate j = jwString j * (((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j) := by
  have hj_not : j ∉ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) := by simp
  have hstr_herm : (jwString j).IsHermitian := zString_isHermitian _
  have hstr_comm_X : jwString j * siteX j = siteX j * jwString j := zString_comm_siteX _ hj_not
  have hstr_comm_Z : jwString j * siteZ j = siteZ j * jwString j := zString_comm_siteZ _ j
  have hcomm_proj : ((1 / 2 : ℂ) • (1 + siteZ j)) * jwString j =
      jwString j * ((1 / 2 : ℂ) • (1 + siteZ j)) := by
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      ← hstr_comm_Z]
  rw [jwCreate, jwAnnihilate_eq_pmr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (siteX_isHermitian j).eq, (siteZ_isHermitian j).eq, hstr_herm.eq]
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hhalf]
  have hX_flip : siteX j * ((1 / 2 : ℂ) • (1 - siteZ j)) =
      ((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j := by
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul]
    have hXZ : siteX j * siteZ j = -(siteZ j * siteX j) := by rw [siteZ_mul_siteX_same, neg_neg]
    rw [hXZ, sub_neg_eq_add]
  calc
    siteX j * ((1 / 2 : ℂ) • (1 - siteZ j)) * jwString j
      = ((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j * jwString j := by rw [hX_flip]
    _ = ((1 / 2 : ℂ) • (1 + siteZ j)) * (jwString j * siteX j) := by
        rw [Matrix.mul_assoc, ← hstr_comm_X]
    _ = jwString j * (((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j) := by
        rw [← Matrix.mul_assoc, hcomm_proj, Matrix.mul_assoc]

/-- Counterexample for `main.tex` lines 436–438:
on `n = 1` qubit, `(1 + Z_0) / 2 · X_0 ≠ a_0` and `(1 - Z_0) / 2 · X_0 ≠ a_0†`. -/
theorem fermiHubbard_jw_sign_counterexample :
    ((1 / 2 : ℂ) • (1 + siteZ (0 : Fin 1))) * siteX 0 ≠ jwAnnihilate 0 ∧
      ((1 / 2 : ℂ) • (1 - siteZ (0 : Fin 1))) * siteX 0 ≠ jwCreate 0 := by
  have hstr : jwString (0 : Fin 1) = 1 := by
    unfold jwString
    have hemp : Finset.univ.filter (fun k : Fin 1 ↦ k.1 < (0 : Fin 1).1) = ∅ := by
      ext k; simp
    rw [hemp, zString_empty]
  have hne : ((1 / 2 : ℂ) • (1 + siteZ (0 : Fin 1))) * siteX 0 ≠
      ((1 / 2 : ℂ) • (1 - siteZ (0 : Fin 1))) * siteX 0 := by
    intro heq
    have h01 := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ true)
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ false),
      Finset.sum_eq_single (fun _ ↦ false)] at h01
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        siteZ_apply, siteX_apply, signVal_false, ↓reduceIte, smul_eq_mul] at h01
      have htf : (fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false) + bitSingle 0 := by
        funext k; fin_cases k; rfl
      rw [ite_eq_left htf] at h01
      norm_num at h01
    · intro w _ hw
      have hne0 : (fun _ : Fin 1 ↦ false) ≠ w := Ne.symm hw
      simp [siteZ_apply, hne0]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro w _ hw
      have hne0 : (fun _ : Fin 1 ↦ false) ≠ w := Ne.symm hw
      simp [siteZ_apply, hne0]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [jwAnnihilate_eq_pmr, jwCreate_eq_pmr, hstr, Matrix.one_mul, Matrix.one_mul]
  exact ⟨hne, hne.symm⟩

/-- Number operator identity `a_j† a_j = (1 + Z_j) / 2` (Section 4.1, line 433). -/
theorem jwNumberOp_eq {n : ℕ} (j : Fin n) :
    jwCreate j * jwAnnihilate j = (1 / 2 : ℂ) • (1 + siteZ j) := by
  have hj_not : j ∉ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) := by simp
  have hstr_sq : jwString j * jwString j = 1 := zString_mul_self _
  have hstr_comm_X : jwString j * siteX j = siteX j * jwString j := zString_comm_siteX _ hj_not
  have hstr_comm_Z : jwString j * siteZ j = siteZ j * jwString j := zString_comm_siteZ _ j
  have hcomm_proj : ((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j * jwString j =
      jwString j * (((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j) := by
    have h1 : ((1 / 2 : ℂ) • (1 + siteZ j)) * jwString j =
        jwString j * ((1 / 2 : ℂ) • (1 + siteZ j)) := by
      rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
        ← hstr_comm_Z]
    rw [Matrix.mul_assoc, ← hstr_comm_X, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  rw [jwCreate_eq_pmr, jwAnnihilate_eq_pmr]
  calc
    jwString j * (((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j) *
        (jwString j * (((1 / 2 : ℂ) • (1 - siteZ j)) * siteX j))
      = jwString j * ((((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j) * jwString j) *
          (((1 / 2 : ℂ) • (1 - siteZ j)) * siteX j) := by simp [Matrix.mul_assoc]
    _ = (jwString j * jwString j) *
          (((1 / 2 : ℂ) • (1 + siteZ j)) * (siteX j * ((1 / 2 : ℂ) • (1 - siteZ j))) *
            siteX j) := by rw [hcomm_proj]; simp [Matrix.mul_assoc]
    _ = ((1 / 2 : ℂ) • (1 + siteZ j)) * ((1 / 2 : ℂ) • (1 + siteZ j)) *
          (siteX j * siteX j) := by
        rw [hstr_sq, Matrix.one_mul]
        have hX_flip : siteX j * ((1 / 2 : ℂ) • (1 - siteZ j)) =
            ((1 / 2 : ℂ) • (1 + siteZ j)) * siteX j := by
          rw [mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul]
          have hXZ : siteX j * siteZ j = -(siteZ j * siteX j) := by
            rw [siteZ_mul_siteX_same, neg_neg]
          rw [hXZ, sub_neg_eq_add]
        rw [hX_flip]; simp [Matrix.mul_assoc]
    _ = (1 / 2 : ℂ) • (1 + siteZ j) := by
        rw [siteX_mul_self, Matrix.mul_one, smul_mul_smul_comm, mul_add, add_mul, add_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, siteZ_mul_self]
        ext y z
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring

/-- Entrywise evaluation of `jwAnnihilate k`. -/
private theorem jwAnnihilate_apply {n : ℕ} (k : Fin n) (y z : Fin n → Bool) :
    jwAnnihilate k y z =
      if z = y + bitSingle k ∧ y k = true then
        ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k.1), (signVal (y r) : ℂ)
      else 0 := by
  rw [jwAnnihilate_eq_pmr, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [jwString, zString_apply, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, siteZ_apply, ite_eq_left rfl,
        siteX_apply, smul_eq_mul]
      by_cases hz : z = y + bitSingle k
      · cases hyk : y k
        · simp [hz, signVal_false]
        · simp [hz, signVal_true]; ring
      · simp [hz]
    · intro w _ hwy
      simp [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hwy), siteZ_apply, Ne.symm hwy]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro w _ hwy; rw [jwString, zString_apply, ite_eq_right (Ne.symm hwy), zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Entrywise evaluation of `jwCreate k`. -/
private theorem jwCreate_apply {n : ℕ} (k : Fin n) (y z : Fin n → Bool) :
    jwCreate k y z =
      if z = y + bitSingle k ∧ y k = false then
        ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k.1), (signVal (y r) : ℂ)
      else 0 := by
  rw [jwCreate_eq_pmr, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [jwString, zString_apply, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, siteZ_apply, ite_eq_left rfl,
        siteX_apply, smul_eq_mul]
      by_cases hz : z = y + bitSingle k
      · cases hyk : y k
        · simp [hz, signVal_false]; ring
        · simp [hz, signVal_true]
      · simp [hz]
    · intro w _ hwy
      simp [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hwy), siteZ_apply, Ne.symm hwy]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro w _ hwy; rw [jwString, zString_apply, ite_eq_right (Ne.symm hwy), zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Parity-product sign flip under a single bit flip at `a`. -/
private theorem prod_signVal_flip {n : ℕ} (y : Fin n → Bool) {a b : Fin n} :
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < b.1),
        (signVal ((y + bitSingle a) r) : ℂ)) =
      (if a.1 < b.1 then (-1 : ℂ) else 1) *
        ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < b.1), (signVal (y r) : ℂ) := by
  by_cases hlt : a.1 < b.1
  · have ha_mem : a ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < b.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ ha_mem, ite_eq_left hlt]
    have hrest :
        ∏ r ∈ (Finset.univ.filter (fun r : Fin n ↦ r.1 < b.1)).erase a,
            (signVal ((y + bitSingle a) r) : ℂ) =
          ∏ r ∈ (Finset.univ.filter (fun r : Fin n ↦ r.1 < b.1)).erase a,
            (signVal (y r) : ℂ) :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hra : r ≠ a := (Finset.mem_erase.mp hr).1
        simp [bitSingle, hra, bool_add_false]
    rw [hrest]
    have hflip_a : (y + bitSingle a) a = !y a := by
      simp only [Pi.add_apply, bitSingle, decide_true, bool_add_true]
    rw [hflip_a, signVal_not]
    push_cast; ring
  · rw [ite_eq_right hlt, one_mul]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hra : r ≠ a := fun h ↦ hlt (h ▸ (Finset.mem_filter.mp hr).2)
    simp [bitSingle, hra, bool_add_false]

/-- Canonical anticommutation relation `{a_i, a_j} = 0` for the Jordan-Wigner operators. -/
theorem jwAnnihilate_anticomm {n : ℕ} (i j : Fin n) :
    jwAnnihilate i * jwAnnihilate j + jwAnnihilate j * jwAnnihilate i = 0 := by
  ext y z
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ w : Fin n → Bool, jwAnnihilate i y w * jwAnnihilate j w z =
      jwAnnihilate i y (y + bitSingle i) * jwAnnihilate j (y + bitSingle i) z := by
    rw [Finset.sum_eq_single (y + bitSingle i)]
    · intro w _ hw; rw [jwAnnihilate_apply i y w, ite_eq_right (fun h ↦ hw h.1), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h2 : ∑ w : Fin n → Bool, jwAnnihilate j y w * jwAnnihilate i w z =
      jwAnnihilate j y (y + bitSingle j) * jwAnnihilate i (y + bitSingle j) z := by
    rw [Finset.sum_eq_single (y + bitSingle j)]
    · intro w _ hw; rw [jwAnnihilate_apply j y w, ite_eq_right (fun h ↦ hw h.1), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [h1, h2, jwAnnihilate_apply, jwAnnihilate_apply, jwAnnihilate_apply, jwAnnihilate_apply]
  by_cases hij : i = j
  · subst hij
    have hflip : (y + bitSingle i) i = !y i := by
      simp only [Pi.add_apply, bitSingle, decide_true, bool_add_true]
    cases hyi : y i <;> simp [hflip, hyi]
  · have hstep_i : (y + bitSingle i) j = y j := by
      simp [bitSingle, Ne.symm hij, bool_add_false]
    have hstep_j : (y + bitSingle j) i = y i := by
      simp [bitSingle, hij, bool_add_false]
    have hcomm_add : y + bitSingle i + bitSingle j = y + bitSingle j + bitSingle i := by
      rw [add_assoc, add_comm (bitSingle i), ← add_assoc]
    by_cases hcond : z = y + bitSingle i + bitSingle j ∧ y i = true ∧ y j = true
    · rcases hcond with ⟨hz, hyi, hyj⟩
      simp only [hz, hcomm_add, hyi, hyj, hstep_i, hstep_j, and_self, ↓reduceIte]
      rw [prod_signVal_flip y (a := i) (b := j), prod_signVal_flip y (a := j) (b := i)]
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · simp only [hlt, show ¬ (j.1 < i.1) by omega, ↓reduceIte]; ring
      · simp only [hgt, show ¬ (i.1 < j.1) by omega, ↓reduceIte]; ring
    · rw [ite_mul_ite_eq_zero _ _ (fun ⟨h1, h2⟩ ↦ hcond ⟨h2.1, h1.2, hstep_i ▸ h2.2⟩),
        ite_mul_ite_eq_zero _ _ (fun ⟨h1, h2⟩ ↦ hcond ⟨hcomm_add ▸ h2.1, hstep_j ▸ h2.2, h1.2⟩),
        add_zero]

/-- Canonical anticommutation relation `{a_i†, a_j} = δ_{ij} · 1` for Jordan-Wigner operators. -/
theorem jwCreate_mul_jwAnnihilate_add {n : ℕ} (i j : Fin n) :
    jwCreate i * jwAnnihilate j + jwAnnihilate j * jwCreate i =
      if i = j then 1 else 0 := by
  ext y z
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ w : Fin n → Bool, jwCreate i y w * jwAnnihilate j w z =
      jwCreate i y (y + bitSingle i) * jwAnnihilate j (y + bitSingle i) z := by
    rw [Finset.sum_eq_single (y + bitSingle i)]
    · intro w _ hw; rw [jwCreate_apply i y w, ite_eq_right (fun h ↦ hw h.1), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h2 : ∑ w : Fin n → Bool, jwAnnihilate j y w * jwCreate i w z =
      jwAnnihilate j y (y + bitSingle j) * jwCreate i (y + bitSingle j) z := by
    rw [Finset.sum_eq_single (y + bitSingle j)]
    · intro w _ hw; rw [jwAnnihilate_apply j y w, ite_eq_right (fun h ↦ hw h.1), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [h1, h2, jwCreate_apply, jwAnnihilate_apply, jwAnnihilate_apply, jwCreate_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Matrix.one_apply, add_assoc, Cslib.BitString.add_self, add_zero]
    have hflip : (y + bitSingle i) i = !y i := by
      simp only [Pi.add_apply, bitSingle, decide_true, bool_add_true]
    have hprod_same :
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1),
            (signVal ((y + bitSingle i) r) : ℂ)) =
          ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1), (signVal (y r) : ℂ) := by
      rw [prod_signVal_flip y (a := i) (b := i)]; simp
    have hprod_sq :
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1), (signVal (y r) : ℂ)) *
          (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1), (signVal (y r) : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun r _ ↦ by exact_mod_cast signVal_mul_self (y r)
    rw [hprod_same]
    by_cases hyz : y = z
    · subst hyz
      cases hyi : y i
      · simp only [hyi, hflip, Bool.not_false, and_self, ↓reduceIte, Bool.false_eq_true, and_false,
          zero_mul, add_zero]
        exact hprod_sq
      · simp only [hyi, hflip, Bool.not_true, and_self, ↓reduceIte, Bool.true_eq_false, and_false,
          zero_mul, zero_add]
        exact hprod_sq
    · have hzy : z ≠ y := Ne.symm hyz
      simp [hyz, hzy]
  · rw [ite_eq_right hij, Matrix.zero_apply]
    have hstep_i : (y + bitSingle i) j = y j := by
      simp [bitSingle, Ne.symm hij, bool_add_false]
    have hstep_j : (y + bitSingle j) i = y i := by
      simp [bitSingle, hij, bool_add_false]
    have hcomm_add : y + bitSingle i + bitSingle j = y + bitSingle j + bitSingle i := by
      rw [add_assoc, add_comm (bitSingle i), ← add_assoc]
    by_cases hcond : z = y + bitSingle i + bitSingle j ∧ y i = false ∧ y j = true
    · rcases hcond with ⟨hz, hyi, hyj⟩
      simp only [hz, hcomm_add, hyi, hyj, hstep_i, hstep_j, and_self, ↓reduceIte]
      rw [prod_signVal_flip y (a := i) (b := j), prod_signVal_flip y (a := j) (b := i)]
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · simp only [hlt, show ¬ (j.1 < i.1) by omega, ↓reduceIte]; ring
      · simp only [hgt, show ¬ (i.1 < j.1) by omega, ↓reduceIte]; ring
    · rw [ite_mul_ite_eq_zero _ _ (fun ⟨h1, h2⟩ ↦ hcond ⟨h2.1, h1.2, hstep_i ▸ h2.2⟩),
        ite_mul_ite_eq_zero _ _ (fun ⟨h1, h2⟩ ↦ hcond ⟨hcomm_add ▸ h2.1, hstep_j ▸ h2.2, h1.2⟩),
        add_zero]

/-- Repaired exact PMR form of the Jordan-Wigner hopping term `-t_h (a_i† a_j + a_j† a_i)` for
`i < j` (repairing line 448):
`-t_h (a_i† a_j + a_j† a_i) = ((t_h / 2) • zString {i < k < j} * (1 - Z_i Z_j)) * (X_i X_j)`. -/
theorem jwHopping_eq_pmr {n : ℕ} {i j : Fin n} (hij : i.1 < j.1) (th : ℝ) :
    (-(th : ℂ)) • (jwCreate i * jwAnnihilate j + jwCreate j * jwAnnihilate i) =
      (((th / 2 : ℝ) : ℂ) •
        (zString (Finset.univ.filter fun k : Fin n ↦ i.1 < k.1 ∧ k.1 < j.1) *
          (1 - siteZ i * siteZ j))) * (siteX i * siteX j) := by
  set Smid : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i.1 < k.1 ∧ k.1 < j.1
  have hstr_prod : jwString i * jwString j = siteZ i * zString Smid := by
    unfold jwString zString siteZ
    rw [pauliZPow_mul, pauliZPow_mul]
    congr 1
    funext k
    simp only [Pi.add_apply, Smid, Finset.mem_filter, Finset.mem_univ, true_and, bitSingle]
    by_cases hki : k.1 < i.1
    · have hkj : k.1 < j.1 := lt_trans hki hij
      have hne : k ≠ i := fun h ↦ Nat.lt_irrefl _ (h ▸ hki)
      have hnot : ¬ (i.1 < k.1 ∧ k.1 < j.1) := by omega
      rw [decide_eq_true hki, decide_eq_true hkj, decide_eq_false hne, decide_eq_false hnot]
      rfl
    · by_cases hkeq : k = i
      · subst hkeq
        have hnot1 : ¬ (k.1 < k.1) := Nat.lt_irrefl _
        have hnot2 : ¬ (k.1 < k.1 ∧ k.1 < j.1) := fun h ↦ hnot1 h.1
        rw [decide_eq_false hnot1, decide_eq_true hij, decide_eq_true rfl, decide_eq_false hnot2]
        rfl
      · have hgt : i.1 < k.1 := by have : k.1 ≠ i.1 := fun h ↦ hkeq (Fin.ext h); omega
        by_cases hkj : k.1 < j.1
        · rw [decide_eq_false hki, decide_eq_true hkj, decide_eq_false hkeq,
            decide_eq_true ⟨hgt, hkj⟩]
        · have hnot : ¬ (i.1 < k.1 ∧ k.1 < j.1) := fun h ↦ hkj h.2
          rw [decide_eq_false hki, decide_eq_false hkj, decide_eq_false hkeq, decide_eq_false hnot]
  have hi_mid : i ∉ Smid := by simp [Smid]
  have hj_mid : j ∉ Smid := by simp [Smid]
  have hij_ne : i ≠ j := fun h ↦ Nat.lt_irrefl i.1 (h ▸ hij)
  have hterm1 : jwCreate i * jwAnnihilate j =
      -((1 / 4 : ℂ) • (zString Smid * ((1 + siteZ i) * (1 - siteZ j)) *
        (siteX i * siteX j))) := by
    rw [jwCreate_eq_pmr, jwAnnihilate_eq_pmr]
    have hXi_strj : siteX i * jwString j = -(jwString j * siteX i) := by
      have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [jwString, zString_anticomm_siteX _ hi_mem, neg_neg]
    have hZ_abs : (1 + siteZ i) * siteZ i = 1 + siteZ i := by
      rw [add_mul, Matrix.one_mul, siteZ_mul_self, add_comm]
    calc
      jwString i * (((1 / 2 : ℂ) • (1 + siteZ i)) * siteX i) *
          (jwString j * (((1 / 2 : ℂ) • (1 - siteZ j)) * siteX j))
        = (1 / 4 : ℂ) • (jwString i * (1 + siteZ i) * (siteX i * jwString j) *
            (1 - siteZ j) * siteX j) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
          norm_num
      _ = -((1 / 4 : ℂ) • (jwString i * (1 + siteZ i) * jwString j *
            (siteX i * (1 - siteZ j)) * siteX j)) := by
          rw [hXi_strj]
          simp only [mul_neg, neg_mul, smul_neg, Matrix.mul_assoc]
      _ = -((1 / 4 : ℂ) • ((jwString i * jwString j) * (1 + siteZ i) *
            (1 - siteZ j) * (siteX i * siteX j))) := by
          have h1 : (1 + siteZ i) * jwString j = jwString j * (1 + siteZ i) := by
            rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, jwString, ← zString_comm_siteZ]
          have h2 : siteX i * (1 - siteZ j) = (1 - siteZ j) * siteX i := by
            rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, ← siteZ_mul_siteX_ne hij_ne.symm]
          rw [h2, Matrix.mul_assoc (jwString i), h1]
          simp only [Matrix.mul_assoc]
      _ = -((1 / 4 : ℂ) • (zString Smid * ((1 + siteZ i) * (1 - siteZ j)) *
            (siteX i * siteX j))) := by
          rw [hstr_prod]
          have hc : siteZ i * zString Smid * (1 + siteZ i) =
              zString Smid * ((1 + siteZ i) * siteZ i) := by
            rw [← zString_comm_siteZ Smid i, Matrix.mul_assoc,
              show siteZ i * (1 + siteZ i) = (1 + siteZ i) * siteZ i by
                rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul]]
          rw [hc, hZ_abs]
          simp only [Matrix.mul_assoc]
  have hterm2 : jwCreate j * jwAnnihilate i = (jwCreate i * jwAnnihilate j)ᴴ := by
    rw [jwCreate, jwCreate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hterm2_eq : jwCreate j * jwAnnihilate i =
      -((1 / 4 : ℂ) • (zString Smid * ((1 - siteZ i) * (1 + siteZ j)) *
        (siteX i * siteX j))) := by
    rw [hterm2, hterm1, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (siteX_isHermitian _).eq, (siteX_isHermitian _).eq,
      (siteZ_isHermitian _).eq, (siteZ_isHermitian _).eq, (zString_isHermitian Smid).eq]
    have h4 : star (1 / 4 : ℂ) = 1 / 4 := by simp
    rw [h4, siteX_comm j i]
    have hXX_flip : (siteX i * siteX j) * ((1 - siteZ j) * (1 + siteZ i)) =
        ((1 - siteZ i) * (1 + siteZ j)) * (siteX i * siteX j) := by
      have hXj_sub : siteX j * (1 - siteZ j) = (1 + siteZ j) * siteX j := by
        rw [mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul,
          show siteX j * siteZ j = -(siteZ j * siteX j) by rw [siteZ_mul_siteX_same, neg_neg],
          sub_neg_eq_add]
      have hXj_add : siteX j * (1 + siteZ i) = (1 + siteZ i) * siteX j := by
        rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, ← siteZ_mul_siteX_ne hij_ne]
      have hXi_add : siteX i * (1 + siteZ i) = (1 - siteZ i) * siteX i := by
        rw [mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul,
          show siteX i * siteZ i = -(siteZ i * siteX i) by rw [siteZ_mul_siteX_same, neg_neg],
          ← sub_eq_add_neg]
      have hZZ_comm : (1 + siteZ j) * (1 - siteZ i) = (1 - siteZ i) * (1 + siteZ j) := by
        simp only [mul_sub, mul_add, add_mul, sub_mul, one_mul, mul_one, siteZ_comm]
        abel
      calc
        siteX i * siteX j * ((1 - siteZ j) * (1 + siteZ i))
          = siteX i * (siteX j * (1 - siteZ j)) * (1 + siteZ i) := by simp [Matrix.mul_assoc]
        _ = siteX i * ((1 + siteZ j) * siteX j) * (1 + siteZ i) := by rw [hXj_sub]
        _ = siteX i * (1 + siteZ j) * (siteX j * (1 + siteZ i)) := by simp [Matrix.mul_assoc]
        _ = (1 + siteZ j) * (siteX i * (1 + siteZ i)) * siteX j := by
            have hXi_Zj : siteX i * (1 + siteZ j) = (1 + siteZ j) * siteX i := by
              rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
                ← siteZ_mul_siteX_ne hij_ne.symm]
            rw [hXj_add, hXi_Zj]; simp [Matrix.mul_assoc]
        _ = (1 + siteZ j) * (1 - siteZ i) * (siteX i * siteX j) := by
            rw [hXi_add]; simp [Matrix.mul_assoc]
        _ = (1 - siteZ i) * (1 + siteZ j) * (siteX i * siteX j) := by rw [hZZ_comm]
    have hXX_mid : (siteX i * siteX j) * zString Smid =
        zString Smid * (siteX i * siteX j) := by
      rw [Matrix.mul_assoc, ← zString_comm_siteX Smid hj_mid, ← Matrix.mul_assoc,
        ← zString_comm_siteX Smid hi_mid, Matrix.mul_assoc]
    have hmid_diag : ((1 - siteZ i) * (1 + siteZ j)) * zString Smid =
        zString Smid * ((1 - siteZ i) * (1 + siteZ j)) := by
      have h1 : (1 - siteZ i) * zString Smid = zString Smid * (1 - siteZ i) := by
        rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, ← zString_comm_siteZ Smid i]
      have h2 : (1 + siteZ j) * zString Smid = zString Smid * (1 + siteZ j) := by
        rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, ← zString_comm_siteZ Smid j]
      rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    congr 2
    calc
      siteX i * siteX j * ((1 - siteZ j) * (1 + siteZ i) * zString Smid)
        = (siteX i * siteX j * ((1 - siteZ j) * (1 + siteZ i))) * zString Smid := by
            simp [Matrix.mul_assoc]
      _ = ((1 - siteZ i) * (1 + siteZ j)) * ((siteX i * siteX j) * zString Smid) := by
            rw [hXX_flip, Matrix.mul_assoc]
      _ = zString Smid * ((1 - siteZ i) * (1 + siteZ j)) * (siteX i * siteX j) := by
            rw [hXX_mid, ← Matrix.mul_assoc, hmid_diag]
  rw [hterm1, hterm2_eq]
  have hcomb : (1 + siteZ i) * (1 - siteZ j) + (1 - siteZ i) * (1 + siteZ j) =
      (2 : ℂ) • (1 - siteZ i * siteZ j) := by
    rw [mul_sub, mul_add, add_mul, sub_mul, add_mul, sub_mul, Matrix.one_mul, Matrix.mul_one]
    ext y z
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    (-(th : ℂ)) •
        (-((1 / 4 : ℂ) • (zString Smid * ((1 + siteZ i) * (1 - siteZ j)) *
            (siteX i * siteX j))) +
         -((1 / 4 : ℂ) • (zString Smid * ((1 - siteZ i) * (1 + siteZ j)) *
            (siteX i * siteX j))))
      = ((th : ℂ) / 4) •
          (zString Smid * ((1 + siteZ i) * (1 - siteZ j) +
            (1 - siteZ i) * (1 + siteZ j)) * (siteX i * siteX j)) := by
        rw [← neg_add, smul_neg, neg_smul, neg_neg, ← smul_add, smul_smul, ← add_mul, ← mul_add]
        congr 1; ring
    _ = (((th / 2 : ℝ) : ℂ) • (zString Smid * (1 - siteZ i * siteZ j))) *
          (siteX i * siteX j) := by
        rw [hcomb, mul_smul_comm, smul_mul_assoc, smul_smul, smul_mul_assoc]
        congr 1; push_cast; ring

/-- Exact max-norm of the repaired Fermi-Hubbard hopping diagonal `D_{ijσ}` is `|t_h|`
(matching `main.tex` line 450). -/
theorem jwHopping_diag_maxNorm {n : ℕ} {i j : Fin n} (hij : i.1 < j.1) (th : ℝ) :
    matrixMaxNorm (((th / 2 : ℝ) : ℂ) •
      (zString (Finset.univ.filter fun k : Fin n ↦ i.1 < k.1 ∧ k.1 < j.1) *
        (1 - siteZ i * siteZ j))) = |th| := by
  have hij_ne : i ≠ j := fun h ↦ Nat.lt_irrefl i.1 (h ▸ hij)
  rw [matrixMaxNorm_zString_mul_one_sub_ZZ _ hij_ne (th / 2), abs_div, abs_two]
  ring

/-- Counterexample for `main.tex` line 448 (`D_{ij} = -(1/2) t_h ∏_{k=i}^j Z_k`):
on `n = 2` modes with `t_h = 1`, `D_paper = -(1/2) Z_0 Z_1` has max-norm `1 / 2 ≠ 1` and
`D_paper * X_0 * X_1 ≠ -(a_0† a_1 + a_1† a_0)`. -/
theorem fermiHubbard_hopping_counterexample :
    let Dpaper : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
      (-(1 / 2 : ℂ)) • (siteZ 0 * siteZ 1)
    matrixMaxNorm Dpaper = 1 / 2 ∧
      Dpaper * (siteX 0 * siteX 1) ≠
        (-(1 : ℂ)) • (jwCreate (0 : Fin 2) * jwAnnihilate 1 + jwCreate 1 * jwAnnihilate 0) := by
  let Dpaper : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := (-(1 / 2 : ℂ)) • (siteZ 0 * siteZ 1)
  have hdiag : Dpaper = Matrix.diagonal fun z : Fin 2 → Bool ↦
      (-(1 / 2 : ℂ)) * (signVal (z 0) : ℂ) * (signVal (z 1) : ℂ) := by
    ext y z
    dsimp only [Dpaper]
    rw [Matrix.smul_apply, smul_eq_mul, siteZ_mul_siteZ_apply, Matrix.diagonal_apply]
    by_cases hyz : y = z
    · subst hyz; simp [mul_assoc]
    · simp [hyz]
  have hnorm : matrixMaxNorm Dpaper = 1 / 2 := by
    rw [hdiag]
    refine le_antisymm ?_ ?_
    · rw [matrixMaxNorm_diagonal_le_iff (by norm_num)]
      intro z
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_signVal, abs_signVal, mul_one, mul_one]
      norm_num
    · have hle := norm_apply_le_matrixMaxNorm (Matrix.diagonal fun z : Fin 2 → Bool ↦
        (-(1 / 2 : ℂ)) * (signVal (z 0) : ℂ) * (signVal (z 1) : ℂ)) (fun _ ↦ false) (fun _ ↦ false)
      rw [Matrix.diagonal_apply_eq, signVal_false] at hle
      simpa using (show (1 / 2 : ℝ) ≤ ‖(-(1 / 2 : ℂ)) * 1 * 1‖ by norm_num).trans hle
  have hne : Dpaper * (siteX 0 * siteX 1) ≠
      (-(1 : ℂ)) • (jwCreate (0 : Fin 2) * jwAnnihilate 1 + jwCreate 1 * jwAnnihilate 0) := by
    have hhop := jwHopping_eq_pmr (by decide : (0 : Fin 2).1 < (1 : Fin 2).1) (1 : ℝ)
    simp only [Complex.ofReal_one] at hhop
    rw [hhop]
    intro heq
    have h00 := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ true)
    have hemp : Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2).1 < k.1 ∧ k.1 < (1 : Fin 2).1) =
        ∅ := by
      ext k; fin_cases k <;> simp
    rw [hemp, zString_empty, Matrix.one_mul] at h00
    have hXX : (siteX (0 : Fin 2) * siteX (1 : Fin 2)) (fun _ ↦ false) (fun _ ↦ true) = 1 := by
      rw [siteX, siteX, pauliXPow_mul, pauliXPow_apply]
      have ht : (fun _ : Fin 2 ↦ true) =
          (fun _ : Fin 2 ↦ false) + (bitSingle 0 + bitSingle 1) := by
        funext k; fin_cases k <;> decide
      simp [ht]
    rw [hdiag, Matrix.diagonal_mul, hXX, mul_one, signVal_false] at h00
    have hrhs0 : (((((1 / 2 : ℝ) : ℂ) • (1 - siteZ (0 : Fin 2) * siteZ 1)) *
        (siteX (0 : Fin 2) * siteX 1) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
        (fun _ ↦ false) (fun _ ↦ true) = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ false)]
      · simp [Matrix.sub_apply, siteZ_mul_siteZ_apply, signVal_false]
      · intro w _ hw
        simp [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hw), siteZ_mul_siteZ_apply,
          Ne.symm hw]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hrhs0] at h00
    norm_num at h00
  exact ⟨hnorm, hne⟩

/-- Spin-orbital index for the `N`-site Fermi-Hubbard model (`2N` modes: spin-up `0..N-1`,
spin-down `N..2N-1`). -/
def fhMode {N : ℕ} (i : Fin N) (σ : Bool) : Fin (2 * N) :=
  if σ then ⟨N + i.1, by omega⟩ else ⟨i.1, by omega⟩

/-- Full `N`-site Fermi-Hubbard Hamiltonian on `E` hopping edges `(u e, v e)` (`u e < v e`) in
exact PMR form with `M = 2 * E` off-diagonal terms (Section 4.1, Eqs. (26)–(29), lines 424–451). -/
noncomputable def fermiHubbardPMR {N E : ℕ} (U th : ℝ) (u v : Fin E → Fin N)
    (huv : ∀ e, (u e).1 < (v e).1) :
    PMRHamiltonian (Fin (2 * N) → Bool) (2 * E) where
  diagEnergy := fun z ↦
    (U / 4) * ∑ i : Fin N,
      (1 + signVal (z (fhMode i false))) * (1 + signVal (z (fhMode i true)))
  offDiagCoeff := fun idx z ↦
    let σ : Bool := decide (E ≤ idx.1)
    let e : Fin E := ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩
    let p : Fin (2 * N) := fhMode (u e) σ
    let q : Fin (2 * N) := fhMode (v e) σ
    ((th / 2 : ℝ) : ℂ) *
      (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * N) ↦ p.1 < k.1 ∧ k.1 < q.1),
        (signVal (z k) : ℂ)) *
      (1 - (signVal (z p) : ℂ) * (signVal (z q) : ℂ))
  perm := fun idx ↦
    let σ : Bool := decide (E ≤ idx.1)
    let e : Fin E := ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩
    Equiv.addRight (bitSingle (fhMode (u e) σ) + bitSingle (fhMode (v e) σ))
  fixed_point_free := fun idx z ↦ by
    have hlt : (fhMode (u ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩)
        (decide (E ≤ idx.1))).1 <
      (fhMode (v ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩)
        (decide (E ≤ idx.1))).1 := by
      have h := huv ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩
      cases decide (E ≤ idx.1) <;> simp only [fhMode, ↓reduceIte, Bool.false_eq_true] <;> omega
    exact addRight_bitSingle_pair_ne (fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)) z

/-- `fermiHubbardPMR` reproduces the exact Fermi-Hubbard Hamiltonian
`U ∑ n_{i↑} n_{i↓} - t_h ∑_{e, σ} (a†_{u e, σ} a_{v e, σ} + h.c.)` and every off-diagonal term
has exact max-norm `|t_h|` (completely independent of `U`; Section 4.1, lines 446–451). -/
theorem fermiHubbardPMR_hamiltonian_and_maxNorm {N E : ℕ} (U th : ℝ) (u v : Fin E → Fin N)
    (huv : ∀ e, (u e).1 < (v e).1) :
    (fermiHubbardPMR U th u v huv).hamiltonian =
        (U : ℂ) • (∑ i : Fin N,
            (jwCreate (fhMode i false) * jwAnnihilate (fhMode i false)) *
            (jwCreate (fhMode i true) * jwAnnihilate (fhMode i true))) +
          ∑ σ : Bool, ∑ e : Fin E,
            (-(th : ℂ)) •
              (jwCreate (fhMode (u e) σ) * jwAnnihilate (fhMode (v e) σ) +
               jwCreate (fhMode (v e) σ) * jwAnnihilate (fhMode (u e) σ)) ∧
      ∀ idx : Fin (2 * E),
        matrixMaxNorm ((fermiHubbardPMR U th u v huv).offDiagMatrix idx) = |th| := by
  have hDi : ∀ idx : Fin (2 * E),
      let σ : Bool := decide (E ≤ idx.1)
      let e : Fin E := ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩
      let p : Fin (2 * N) := fhMode (u e) σ
      let q : Fin (2 * N) := fhMode (v e) σ
      (fermiHubbardPMR U th u v huv).offDiagMatrix idx =
        ((th / 2 : ℝ) : ℂ) •
          (zString (Finset.univ.filter fun k : Fin (2 * N) ↦ p.1 < k.1 ∧ k.1 < q.1) *
            (1 - siteZ p * siteZ q)) := fun idx ↦ by
    intro σ e p q
    ext y z
    rw [offDiagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [zString_apply, ite_eq_left rfl, Matrix.sub_apply, Matrix.one_apply,
        siteZ_mul_siteZ_apply]
      by_cases hyz : y = z
      · subst hyz; simp [fermiHubbardPMR, σ, e, p, q, mul_assoc]
      · simp [hyz]
    · intro w _ hwy; rw [zString_apply, ite_eq_right (Ne.symm hwy), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hPi : ∀ idx : Fin (2 * E),
      let σ : Bool := decide (E ≤ idx.1)
      let e : Fin E := ⟨idx.1 % E, Nat.mod_lt _ (by have := idx.2; omega)⟩
      (fermiHubbardPMR U th u v huv).permMatrix idx =
        siteX (fhMode (u e) σ) * siteX (fhMode (v e) σ) := fun idx ↦ by
    intro σ e
    rw [siteX, siteX, pauliXPow_mul]
    exact permMatrix_addRight_eq_pauliXPow _ idx _ rfl
  have hD0 : (fermiHubbardPMR U th u v huv).diagMatrix =
      (U : ℂ) • (∑ i : Fin N,
        (jwCreate (fhMode i false) * jwAnnihilate (fhMode i false)) *
        (jwCreate (fhMode i true) * jwAnnihilate (fhMode i true))) := by
    simp_rw [jwNumberOp_eq]
    ext y z
    rw [diagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    have hterm : ∀ i : Fin N,
        (((1 / 2 : ℂ) • (1 + siteZ (fhMode i false))) *
            ((1 / 2 : ℂ) • (1 + siteZ (fhMode i true)))) y z =
          if y = z then
            (1 / 4 : ℂ) * (1 + (signVal (z (fhMode i false)) : ℂ)) *
              (1 + (signVal (z (fhMode i true)) : ℂ))
          else 0 := fun i ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, siteZ_apply,
          smul_eq_mul, ↓reduceIte]
        by_cases hyz : y = z
        · subst hyz; simp; ring
        · simp [hyz]
      · intro w _ hwy
        simp [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hwy), siteZ_apply, Ne.symm hwy]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [hterm]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte, fermiHubbardPMR, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_one,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [hyz]
  refine ⟨?_, ?_⟩
  · rw [hamiltonian_eq, hD0]
    congr 1
    let g : Bool × Fin E → Fin (2 * E) := fun p ↦
      if p.1 then ⟨E + p.2.1, by omega⟩ else ⟨p.2.1, by omega⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨σ₁, e₁⟩ ⟨σ₂, e₂⟩ h
        have hv := congrArg Fin.val h
        cases σ₁ <;> cases σ₂
        · exact Prod.ext rfl (Fin.ext hv)
        · change e₁.1 = E + e₂.1 at hv; omega
        · change E + e₁.1 = e₂.1 at hv; omega
        · change E + e₁.1 = E + e₂.1 at hv
          exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hv))
      · intro idx
        by_cases hE : E ≤ idx.1
        · exact ⟨⟨true, ⟨idx.1 - E, by omega⟩⟩, Fin.ext (by simp [g]; omega)⟩
        · exact ⟨⟨false, ⟨idx.1, by omega⟩⟩, Fin.ext (by simp [g])⟩
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_bijective g hg_bij _ _ fun ⟨σ, e⟩ ↦ ?_
    have hlt : (fhMode (u e) σ).1 < (fhMode (v e) σ).1 := by
      have h := huv e; cases σ <;> simp only [fhMode, ↓reduceIte, Bool.false_eq_true] <;> omega
    rw [hDi (g (σ, e)), hPi (g (σ, e))]
    have hσ_eq : decide (E ≤ (g (σ, e)).1) = σ := by
      cases σ <;> simp [g, Nat.not_le.mpr e.2]
    have he_eq : (⟨(g (σ, e)).1 % E, Nat.mod_lt _ (by have := (g (σ, e)).2; omega)⟩ : Fin E) =
        e := by
      ext; cases σ <;> simp [g, Nat.add_mod_left, Nat.mod_eq_of_lt e.2]
    simp only [hσ_eq, he_eq]
    exact jwHopping_eq_pmr hlt th
  · intro idx
    have hEpos : 0 < E := by have := idx.2; omega
    have hlt :
        (fhMode (u ⟨idx.1 % E, Nat.mod_lt _ hEpos⟩) (decide (E ≤ idx.1))).1 <
          (fhMode (v ⟨idx.1 % E, Nat.mod_lt _ hEpos⟩) (decide (E ≤ idx.1))).1 := by
      have h := huv ⟨idx.1 % E, Nat.mod_lt _ hEpos⟩
      cases decide (E ≤ idx.1) <;> simp only [fhMode, ↓reduceIte, Bool.false_eq_true] <;> omega
    rw [hDi idx, jwHopping_diag_maxNorm hlt th]

/-! ### Section 4.2: Electronic structure plane-wave dual-basis PMR and counterexamples -/

/-- Exact PMR form of an electronic-structure off-diagonal kinetic term (`p < q`, repairing the
`+` sign in `main.tex` line 484):
`c · (X_p Z_{p+1} ⋯ Z_{q-1} X_q + Y_p Z_{p+1} ⋯ Z_{q-1} Y_q) =
c · (zString {p < k < q} · (1 - Z_p Z_q)) · (X_p X_q)`. -/
theorem elecStruct_offDiag_eq_pmr {n : ℕ} {p q : Fin n} (hpq : p.1 < q.1) (c : ℝ) :
    let S := Finset.univ.filter (fun k : Fin n ↦ p.1 < k.1 ∧ k.1 < q.1)
    (c : ℂ) • (siteX p * zString S * siteX q + siteY p * zString S * siteY q) =
      ((c : ℂ) • (zString S * (1 - siteZ p * siteZ q))) * (siteX p * siteX q) := by
  intro S
  have hpq_ne : p ≠ q := fun h ↦ Nat.lt_irrefl p.1 (h ▸ hpq)
  have hp_not : p ∉ S := by simp [S]
  have hZstr_comm_X : zString S * siteX p = siteX p * zString S := zString_comm_siteX S hp_not
  have hZstr_comm_Z : zString S * siteZ p = siteZ p * zString S := zString_comm_siteZ S p
  have hZstr_comm_Y : zString S * siteY p = siteY p * zString S := by
    unfold siteY
    rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, hZstr_comm_Z, Matrix.mul_assoc,
      hZstr_comm_X, Matrix.mul_assoc]
  rw [← hZstr_comm_X, ← hZstr_comm_Y, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_add,
    siteX_mul_add_siteY_mul hpq_ne, ← Matrix.mul_assoc, smul_mul_assoc]

/-- Counterexample for `main.tex` line 484 (`+` vs `-` in `1 ± Z_p Z_q`):
on 2 orbitals, `(1 + Z_0 Z_1) X_0 X_1 ≠ X_0 X_1 + Y_0 Y_1`. -/
theorem elecStruct_sign_counterexample :
    ((1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) + siteZ 0 * siteZ 1) * (siteX 0 * siteX 1) ≠
      siteX 0 * siteX 1 + siteY 0 * siteY 1 := by
  rw [siteX_mul_add_siteY_mul (by decide : (0 : Fin 2) ≠ 1)]
  intro heq
  have hmul := congrArg (· * (siteX (0 : Fin 2) * siteX 1)) heq
  have hXX2 : (siteX (0 : Fin 2) * siteX 1) * (siteX 0 * siteX 1) = 1 := by
    rw [siteX, siteX, pauliXPow_mul, pauliXPow_mul_self]
  rw [Matrix.mul_assoc (1 + siteZ 0 * siteZ 1), Matrix.mul_assoc (1 - siteZ 0 * siteZ 1), hXX2,
    Matrix.mul_one, Matrix.mul_one] at hmul
  have h00 := congrFun (congrFun hmul (fun _ ↦ false)) (fun _ ↦ false)
  simp [Matrix.add_apply, Matrix.sub_apply, siteZ_mul_siteZ_apply, signVal_false] at h00

/-- Counterexample for `main.tex` line 488 (`(N - 1)` vs `1 / N` prefactor in electronic structure
dimensionless time `T`): summing `‖D_{pqσ}‖_max = (1 / (2N)) |a_{pq}|` over both spins `σ ∈ Bool`
and `p ≠ q` gives `(t / N) ∑_{p ≠ q} |a_{pq}|`, which at `N = 2, t = 1, |a_{pq}| = 1` equals `1`
rather than `2` (`t (N - 1) ∑_{p ≠ q} 1`). -/
theorem elecStruct_T_factor_counterexample :
    let N : ℕ := 2
    let t : ℝ := 1
    let a : Fin N → Fin N → ℝ := fun p q ↦ if p ≠ q then 1 else 0
    (t * ∑ _σ : Bool, ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, |a p q| / (2 * (N : ℝ))) = 1 ∧
      (t * ((N - 1 : ℕ) : ℝ) * ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p, |a p q|) = 2 := by
  constructor <;> norm_num [Fin.sum_univ_two, Finset.sum_erase_eq_sub]

/-! ### Section 4.3: The `N`-site Schwinger model in PMR form and counterexample to line 516 -/

/-- Exact `N`-site Schwinger model Hamiltonian (Section 4.3, Eq. (32), line 504). -/
noncomputable def schwingerHamiltonian (N : ℕ) (a g m ε₀ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) •
      ∑ i : Fin (N - 1),
        (siteX (⟨i.1, by omega⟩ : Fin N) * siteX (⟨i.1 + 1, by omega⟩ : Fin N) +
          siteY (⟨i.1, by omega⟩ : Fin N) * siteY (⟨i.1 + 1, by omega⟩ : Fin N))) +
    Matrix.diagonal fun z : Fin N → Bool ↦
      ((m / (a * g ^ 2) * ∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) * signVal (z i) +
        ∑ i : Fin (N - 1),
          (ε₀ + (1 / 2 : ℝ) * ∑ j : Fin (i.1 + 1),
            (signVal (z ⟨j.1, by omega⟩) + (-1 : ℝ) ^ (j.1 + 1))) ^ 2 : ℝ) : ℂ)

/-- Exact PMR of the `N`-site Schwinger model with `M = N - 1` off-diagonal terms
`D_i = (1 / (2 a² g²)) (1 - Z_i Z_{i+1})` and `P_i = X_i X_{i+1}` (Section 4.3, lines 509–515). -/
noncomputable def schwingerPMR (N : ℕ) (a g m ε₀ : ℝ) :
    PMRHamiltonian (Fin N → Bool) (N - 1) where
  diagEnergy := fun z ↦
    m / (a * g ^ 2) * ∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) * signVal (z i) +
      ∑ i : Fin (N - 1),
        (ε₀ + (1 / 2 : ℝ) * ∑ j : Fin (i.1 + 1),
          (signVal (z ⟨j.1, by omega⟩) + (-1 : ℝ) ^ (j.1 + 1))) ^ 2
  offDiagCoeff := fun i z ↦
    (((1 / (2 * a ^ 2 * g ^ 2) : ℝ) *
      (1 - signVal (z ⟨i.1, by omega⟩) * signVal (z ⟨i.1 + 1, by omega⟩)) : ℝ) : ℂ)
  perm := fun i ↦
    Equiv.addRight (bitSingle (⟨i.1, by omega⟩ : Fin N) + bitSingle (⟨i.1 + 1, by omega⟩ : Fin N))
  fixed_point_free := fun i z ↦
    addRight_bitSingle_pair_ne (by intro h; have := congrArg Fin.val h; simp at this) z

/-- `schwingerPMR` reproduces the exact Schwinger Hamiltonian `schwingerHamiltonian`. -/
theorem schwingerPMR_hamiltonian_eq (N : ℕ) (a g m ε₀ : ℝ) :
    (schwingerPMR N a g m ε₀).hamiltonian = schwingerHamiltonian N a g m ε₀ := by
  have hDi : ∀ i : Fin (N - 1),
      (schwingerPMR N a g m ε₀).offDiagMatrix i =
        ((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) •
          (1 - siteZ (⟨i.1, by omega⟩ : Fin N) * siteZ (⟨i.1 + 1, by omega⟩ : Fin N)) := fun i ↦ by
    ext y z
    rw [offDiagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, siteZ_mul_siteZ_apply]
    by_cases hyz : y = z
    · subst hyz; simp [schwingerPMR]
    · simp [hyz]
  have hPi : ∀ i : Fin (N - 1),
      (schwingerPMR N a g m ε₀).permMatrix i =
        siteX (⟨i.1, by omega⟩ : Fin N) * siteX (⟨i.1 + 1, by omega⟩ : Fin N) := fun i ↦ by
    rw [siteX, siteX, pauliXPow_mul]
    exact permMatrix_addRight_eq_pauliXPow _ i _ rfl
  rw [hamiltonian_eq, diagMatrix_eq_diagonal]
  unfold schwingerHamiltonian
  rw [add_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  rw [hDi i, hPi i, siteX_mul_add_siteY_mul hne, smul_mul_assoc]

/-- The Schwinger Hamiltonian is Hermitian for all real parameters `a, g, m, ε₀`. -/
theorem schwingerPMR_isHermitian (N : ℕ) (a g m ε₀ : ℝ) :
    (schwingerPMR N a g m ε₀).hamiltonian.IsHermitian := by
  rw [schwingerPMR_hamiltonian_eq, schwingerHamiltonian]
  have hdiag : (Matrix.diagonal fun z : Fin N → Bool ↦
      ((m / (a * g ^ 2) * ∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) * signVal (z i) +
        ∑ i : Fin (N - 1),
          (ε₀ + (1 / 2 : ℝ) * ∑ j : Fin (i.1 + 1),
            (signVal (z ⟨j.1, by omega⟩) + (-1 : ℝ) ^ (j.1 + 1))) ^ 2 : ℝ) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)
  have hoff : ((((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) •
      ∑ i : Fin (N - 1),
        (siteX (⟨i.1, by omega⟩ : Fin N) * siteX (⟨i.1 + 1, by omega⟩ : Fin N) +
          siteY (⟨i.1, by omega⟩ : Fin N) * siteY (⟨i.1 + 1, by omega⟩ : Fin N)))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hreal : star ((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) = ((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) :=
      by simp
    rw [hreal]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (siteX_isHermitian _).eq, (siteX_isHermitian _).eq,
      (siteY_isHermitian _).eq, (siteY_isHermitian _).eq, siteX_comm]
    congr 1
    rw [siteY_mul_siteY_ne hne.symm, siteY_mul_siteY_ne hne, siteZ_comm, siteX_comm]
  exact hoff.add hdiag

/-- Exact max-norm of each Schwinger off-diagonal diagonal matrix `D_i`:
`‖D_i‖_max = 1 / (a² g²)` (note factor `2` from `1 - Z_i Z_{i+1}`, repairing line 516). -/
theorem schwingerPMR_offDiag_maxNorm (N : ℕ) (a g m ε₀ : ℝ) (i : Fin (N - 1)) :
    matrixMaxNorm ((schwingerPMR N a g m ε₀).offDiagMatrix i) = 1 / (a ^ 2 * g ^ 2) := by
  have hDi : (schwingerPMR N a g m ε₀).offDiagMatrix i =
      ((1 / (2 * a ^ 2 * g ^ 2) : ℝ) : ℂ) •
        (zString (∅ : Finset (Fin N)) *
          (1 - siteZ (⟨i.1, by omega⟩ : Fin N) * siteZ (⟨i.1 + 1, by omega⟩ : Fin N))) := by
    rw [zString_empty, Matrix.one_mul]
    ext y z
    rw [offDiagMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, siteZ_mul_siteZ_apply]
    by_cases hyz : y = z
    · subst hyz; simp [schwingerPMR]
    · simp [hyz]
  have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp at this
  rw [hDi, matrixMaxNorm_zString_mul_one_sub_ZZ ∅ hne,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * a ^ 2 * g ^ 2))]
  ring

/-- Counterexample for `main.tex` line 516 (`M = N` and `T = t N / (2 a² g²)`):
for `N = 3, a = 1, g = 1, t = 1`, the Schwinger model has `M = N - 1 = 2 ≠ 3` off-diagonal terms,
each with max-norm `1`, so `T = t · ∑_i ‖D_i‖_max = 2 ≠ 3 / 2 = t N / (2 a² g²)`. -/
theorem schwinger_T_counterexample :
    let H := schwingerPMR 3 1 1 0 0
    let Γ : Fin 2 → ℝ := fun i ↦ matrixMaxNorm (H.offDiagMatrix i)
    (1 : ℝ) * gammaSum Γ = 2 ∧
      (1 : ℝ) * (3 : ℝ) / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) = 3 / 2 ∧
      (1 : ℝ) * gammaSum Γ ≠ (1 : ℝ) * (3 : ℝ) / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) := by
  let H := schwingerPMR 3 1 1 0 0
  let Γ : Fin 2 → ℝ := fun i ↦ matrixMaxNorm (H.offDiagMatrix i)
  have hgs : gammaSum Γ = 2 := by
    rw [gammaSum_eq_sum]
    have hval : ∀ i : Fin 2, Γ i = 1 := fun i ↦ by
      dsimp only [Γ, H]
      rw [schwingerPMR_offDiag_maxNorm]
      norm_num
    simp [hval]
  refine ⟨by rw [hgs]; norm_num, by norm_num, by rw [hgs]; norm_num⟩

/-! ### Non-degenerate intended-domain joint-hypothesis witness for the full algorithm -/

/-- Concrete intended-domain joint-hypothesis witness (2-site Schwinger model with nontrivial
diagonal `D₀ ≠ 0`, nontrivial off-diagonal `D₁ ≠ 0`, Hermitian `H`, `t = 1`, `r = 2`, `Q = 4`,
`δ = 1 / 10`): jointly inhabits every hypothesis of `single_step_oaa_simulation_error` and
`multi_step_simulation_error`. -/
theorem schwinger_2site_simulation_witness :
    let H := schwingerPMR 2 1 1 1 0
    let Γ : Fin 1 → ℝ := fun _ ↦ 1
    let t : ℝ := 1
    let r : ℕ := 2
    let Q : ℕ := 4
    let Γ' := rescaledGamma Γ t r
    let Δt := t / (r : ℝ)
    let a₀ : AncIdx Q 1 := ((0 : Fin Q → Fin 2), false)
    let stepOp := oaaOp (H.lcuWalkW Γ' Q Δt) a₀ *
      ((1 : Matrix (AncIdx Q 1) (AncIdx Q 1) ℂ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix))
    H.diagMatrix ≠ 0 ∧ H.offDiagMatrix 0 ≠ 0 ∧ H.hamiltonian.IsHermitian ∧
      ‖projectedStepOp stepOp a₀ ^ r -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.hamiltonian)‖ ≤ 2 := by
  let H := schwingerPMR 2 1 1 1 0
  let Γ : Fin 1 → ℝ := fun _ ↦ 1
  have hH : H.hamiltonian.IsHermitian := schwingerPMR_isHermitian 2 1 1 1 0
  have hΓ : ∀ i : Fin 1, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i := fun i ↦ by
    dsimp only [H, Γ]
    rw [schwingerPMR_offDiag_maxNorm]
    norm_num
  have hD0_ne : H.diagMatrix ≠ 0 := by
    intro h0
    have hz := congrFun (congrFun h0 (fun k : Fin 2 ↦ k == 0)) (fun k : Fin 2 ↦ k == 0)
    rw [diagMatrix_eq_diagonal, Matrix.diagonal_apply_eq, Matrix.zero_apply] at hz
    simp only [H, schwingerPMR, Fin.sum_univ_two] at hz
    have hreal : (1 / (1 * (1 : ℝ) ^ 2) * ((-1 : ℝ) ^ (0 + 1) * signVal true +
        (-1 : ℝ) ^ (1 + 1) * signVal false) +
        (0 + (1 / 2 : ℝ) * (signVal true + (-1 : ℝ) ^ (0 + 1))) ^ 2 : ℝ) = 0 := by
      have hval : ((1 / (1 * (1 : ℝ) ^ 2) * ((-1 : ℝ) ^ (0 + 1) * signVal true +
          (-1 : ℝ) ^ (1 + 1) * signVal false) +
          (0 + (1 / 2 : ℝ) * (signVal true + (-1 : ℝ) ^ (0 + 1))) ^ 2 : ℝ) : ℂ) = 0 := by
        simpa using hz
      exact Complex.ofReal_eq_zero.mp hval
    rw [signVal_true, signVal_false] at hreal
    norm_num at hreal
  have hD1_ne : H.offDiagMatrix 0 ≠ 0 := by
    intro h0
    have hnorm := schwingerPMR_offDiag_maxNorm 2 1 1 1 0 0
    have h0' : matrixMaxNorm (H.offDiagMatrix 0) = 0 := by
      rw [h0]
      exact le_antisymm ((matrixMaxNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp)
        (matrixMaxNorm_nonneg _)
    dsimp only [H] at h0'
    rw [hnorm] at h0'
    norm_num at h0'
  have hgs : gammaSum Γ = 1 := by simp [gammaSum_eq_sum, Γ]
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hr : 1 * gammaSum Γ / Real.log 2 ≤ (2 : ℕ) := by
    rw [hgs, mul_one, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    linarith
  have htail : (∑' k : ℕ, (Real.log 2) ^ (k + (4 + 1)) / ((k + (4 + 1)).factorial : ℝ)) ≤
      (1 / 10 : ℝ) := by
    have h1 := tsum_pow_div_factorial_tail_le (Real.log_nonneg (by norm_num)) le_rfl 4
    have hbase : Real.exp 1 * Real.log 2 / ((4 : ℕ) + 1 : ℝ) ≤ 2 / 5 := by
      have hprod : Real.exp 1 * Real.log 2 ≤ 2 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1,
          Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
      have h5 : (0 : ℝ) < ((4 : ℕ) + 1 : ℝ) := by norm_num
      rw [div_le_div_iff₀ h5 (by norm_num)]
      norm_num
      linarith
    have hpow : (Real.exp 1 * Real.log 2 / ((4 : ℕ) + 1 : ℝ)) ^ (4 + 1) ≤ (2 / 5 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hbase 5
    have hnum : 2 * (2 / 5 : ℝ) ^ 5 ≤ 1 / 10 := by norm_num
    linarith
  have hsim := multi_step_simulation_error H hH hΓ (by norm_num : (0 : ℝ) < 1)
    (by rw [hgs]; norm_num) (by decide : (2 : ℕ) ≠ 0) hr
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2) htail
  refine ⟨hD0_ne, hD1_ne, hH, ?_⟩
  exact hsim.trans (by norm_num)

end Papers.arxiv_2006_02539
