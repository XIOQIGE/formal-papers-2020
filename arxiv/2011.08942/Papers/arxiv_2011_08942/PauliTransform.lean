module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gunlycke, Mark C. Palenik, Alex R.
   Emmert, Sean A. Fischer, "Efficient algorithm for generating Pauli coordinates for an
   arbitrary linear operator", arXiv:2011.08942, https://arxiv.org/abs/2011.08942. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_08942.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Basis Transformation, Iterative Algorithm Correctness, and Bit Interlacing

This module proves the mathematical results of Section 2 and the algebraic/bit-level claims of
Section 3.1 of Gunlycke, Palenik, Emmert, and Fischer (`arXiv:2011.08942`):

* Matrix-unit basis `{T_{r_Q}}` and unique expansion `A = ∑ c^{(0)}_{r_Q} T_{r_Q}` (Eqs. 4–6).
* Multi-qubit Pauli basis `{S_{r_Q}}`: Hermiticity, involution, unitarity, trace orthogonality
  `tr(S_r S_{r'}) = 2^Q δ_{r, r'}`, and unique expansion `A = ∑ c_{r_Q} S_{r_Q}` (Eqs. 9–11).
* Properties of the transformation matrices `mMat` (Eq. 14: symmetric, `m^2 = 2I`, `m⁻¹ = m/2`),
  `bigM` (Eq. 13: symmetric, `M^2 = 2^Q I`, `M⁻¹ = 2^{-Q} M`), and `mMatTrue`.
* Separability of the `Q`-step iterative algorithm `iterStep` / `iterCoord` (Eqs. 17–18, Table 1),
  qubit-step commutativity, and the in-place `2 × 2` butterfly pair update (Eq. e.new, L268–283).
* Main correctness theorem (repaired Eqs. 12, 15, 16): `∑ r, pauliCoord Q A r • pauliTensor Q r = A`
  for all `Q : ℕ` and all `A : Matrix (Fin (2^Q)) (Fin (2^Q)) ℂ`, together with the trace formula,
  Hermitian reality, and transpose symmetry corollaries.
* Formalization Note 1 (Case 1 counterexamples and exact transpose law): disproves literal Eq. (12)
  and literal Eq. (15)/(16) at `Q = 1`, proves literal Eq. (15)/(16) recovers `Aᵀ` for all `Q, A`,
  and proves agreement for symmetric matrices `Aᵀ = A`.
* Bit-interlacing and crumb bit-flip identities (Sec. 3.1, L263–265), including the concrete
  `(i, j) = (6, 3) ↦ (101101)_2 = (231)_4 = 45` witness and the bit-index note for `θ_{r_q}`.

## Main results

* `Papers.arxiv_2011_08942.sum_initCoord_smul_tauTensor`
* `Papers.arxiv_2011_08942.trace_pauliTensor_mul`
* `Papers.arxiv_2011_08942.mMat_mul_self`, `Papers.arxiv_2011_08942.bigM_mul_self`
* `Papers.arxiv_2011_08942.iterStep_butterfly`
* `Papers.arxiv_2011_08942.iterCoord_full_eq_bigM_mulVec`
* `Papers.arxiv_2011_08942.pauliTensor_eq_sum_bigM`
* `Papers.arxiv_2011_08942.sum_pauliCoord_smul_pauliTensor`
* `Papers.arxiv_2011_08942.pauliCoord_eq_trace`
* `Papers.arxiv_2011_08942.eq12_literal_counterexample`,
  `Papers.arxiv_2011_08942.sum_pauliCoordLiteral_smul_pauliTensor`,
  `Papers.arxiv_2011_08942.eq15_literal_counterexample`
* `Papers.arxiv_2011_08942.crumbToNat_flipCrumb`,
  `Papers.arxiv_2011_08942.interlace_example_6_3`
-/

public section

namespace Papers.arxiv_2011_08942

open Matrix Complex

/-! ### Matrix-Unit Tensor Basis `{T_{r_Q}}` (Eqs. 4–6) -/

/-- Entry formula for `tauTensor Q r`: `T_{r_Q}` is the standard matrix unit with `1` at the
unique `(i, j)` mapping to `r` under `indexToCrumbEquiv Q` and `0` elsewhere. -/
theorem tauTensor_apply (Q : ℕ) (r : Fin Q → Fin 4) (i j : Fin (2 ^ Q)) :
    tauTensor Q r i j = if indexToCrumbEquiv Q (i, j) = r then 1 else 0 := by
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, tauTensor_eq_qubitTensor, Matrix.qubitTensor_bitsEquiv_apply]
  have hentry : ∀ k : Fin Q,
      tauMat (r k.rev) (ρ k) (σ k) =
        if pairToCrumb (ρ k, σ k) = r k.rev then 1 else 0 := by
    intro k
    rw [tauMat_apply]
    refine if_congr ?_ rfl rfl
    exact Equiv.eq_symm_apply pairToCrumb
  simp_rw [hentry]
  by_cases h : indexToCrumbEquiv Q (Matrix.bitsEquiv Q ρ, Matrix.bitsEquiv Q σ) = r
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk := congr_fun h k.rev
    simp only [indexToCrumbEquiv_apply, qubitBit_eq, Equiv.symm_apply_apply, Fin.rev_rev] at hk
    simp [hk]
  · simp only [h, ↓reduceIte]
    have hne : ∃ k : Fin Q, pairToCrumb (ρ k, σ k) ≠ r k.rev := by
      by_contra hall
      push Not at hall
      apply h
      funext q
      simpa [indexToCrumbEquiv_apply, qubitBit_eq, Equiv.symm_apply_apply, Fin.rev_rev] using
        hall q.rev
    rcases hne with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- Eq. (5)–(6): every `2^Q × 2^Q` matrix `A` expands in the `{T_{r_Q}}` basis with coordinates
`c^{(0)}_{r_Q} = a_{i, j}`. -/
theorem sum_initCoord_smul_tauTensor (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :
    ∑ r : Fin Q → Fin 4, initCoord Q A r • tauTensor Q r = A := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, tauTensor_apply]
  rw [Finset.sum_eq_single (indexToCrumbEquiv Q (i, j))]
  · simp [initCoord_apply, Equiv.symm_apply_apply]
  · intro r _ hne
    simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Uniqueness of coordinates in the `{T_{r_Q}}` basis (Eq. 5). -/
theorem eq_initCoord_of_sum_tauTensor {Q : ℕ} {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ}
    {c : (Fin Q → Fin 4) → ℂ} (h : ∑ r : Fin Q → Fin 4, c r • tauTensor Q r = A) :
    c = initCoord Q A := by
  ext r
  let p := (indexToCrumbEquiv Q).symm r
  have hp : A p.1 p.2 = c r := by
    rw [← h, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, tauTensor_apply]
    rw [Finset.sum_eq_single r]
    · simp [p]
    · intro r' _ hne
      have hpeq : indexToCrumbEquiv Q (p.1, p.2) = r := Equiv.apply_symm_apply _ r
      rw [hpeq]
      simp [hne.symm]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  rw [initCoord_apply]
  exact hp.symm

/-- Linear equivalence giving the `{T_{r_Q}}` coordinate basis of `Matrix (Fin (2^Q)) (Fin (2^Q)) ℂ`
(Sec. 2, L101). -/
noncomputable def tauTensorBasis (Q : ℕ) :
    Module.Basis (Fin Q → Fin 4) ℂ (Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := initCoord Q
      map_add' := fun A B ↦ by ext r; simp [initCoord_apply]
      map_smul' := fun s A ↦ by ext r; simp [initCoord_apply]
      invFun := fun c ↦ ∑ r : Fin Q → Fin 4, c r • tauTensor Q r
      left_inv := fun A ↦ sum_initCoord_smul_tauTensor Q A
      right_inv := fun c ↦ (eq_initCoord_of_sum_tauTensor rfl).symm }

/-! ### Single-Qubit and Multi-Qubit Pauli Properties (Eqs. 8–11) -/

theorem pauliMat_transpose (r : Fin 4) :
    (pauliMat r)ᵀ = (if r = 2 then (-1 : ℂ) else 1) • pauliMat r := by
  fin_cases r <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three]

theorem trace_pauliMat_mul (r r' : Fin 4) :
    (pauliMat r * pauliMat r').trace = if r = r' then 2 else 0 := by
  fin_cases r <;> fin_cases r' <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three,
      Matrix.trace_fin_two] <;> norm_num

/-- Every multi-qubit Pauli tensor `S_{r_Q}` is Hermitian. -/
theorem pauliTensor_isHermitian (Q : ℕ) (r : Fin Q → Fin 4) :
    (pauliTensor Q r).IsHermitian := by
  rw [IsHermitian, pauliTensor_eq_qubitTensor, Matrix.qubitTensor_conjTranspose]
  congr 1
  funext k
  exact pauliMat_isHermitian (r k.rev)

/-- Every multi-qubit Pauli tensor `S_{r_Q}` is involutory (`S_{r_Q}² = I`). -/
theorem pauliTensor_mul_self (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r * pauliTensor Q r = 1 := by
  rw [pauliTensor_eq_qubitTensor, ← Matrix.qubitTensor_mul]
  have h1 : (fun k : Fin Q ↦ pauliMat (r k.rev) * pauliMat (r k.rev)) = fun _ ↦ 1 := by
    funext k; exact pauliMat_mul_self (r k.rev)
  rw [h1, Matrix.qubitTensor_one]

/-- Every multi-qubit Pauli tensor `S_{r_Q}` is unitary. -/
theorem pauliTensor_mem_unitaryGroup (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r ∈ Matrix.unitaryGroup (Fin (2 ^ Q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (pauliTensor_isHermitian Q r).eq, pauliTensor_mul_self]

/-- Transpose of a multi-qubit Pauli tensor: `S_{r_Q}ᵀ = (-1)^{#y(r_Q)} S_{r_Q}`. -/
theorem pauliTensor_transpose (Q : ℕ) (r : Fin Q → Fin 4) :
    (pauliTensor Q r)ᵀ = (-1 : ℂ) ^ yCount Q r • pauliTensor Q r := by
  ext i j
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, pauliTensor_eq_qubitTensor, Matrix.qubitTensor_transpose, Matrix.smul_apply,
    smul_eq_mul, Matrix.qubitTensor_bitsEquiv_apply, Matrix.qubitTensor_bitsEquiv_apply]
  have hfac : ∀ k : Fin Q,
      (pauliMat (r k.rev))ᵀ (ρ k) (σ k) =
        (if r k.rev = 2 then (-1 : ℂ) else 1) * pauliMat (r k.rev) (ρ k) (σ k) := by
    intro k
    rw [pauliMat_transpose, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [yCount_eq]
  congr 1
  refine Finset.card_bij (fun k _ ↦ k.rev) ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
  · intro q hq
    refine ⟨q.rev, ?_, Fin.rev_rev q⟩
    simpa using hq

private lemma trace_qubitTensor (Q : ℕ) (M : Fin Q → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.qubitTensor Q M).trace = ∏ k : Fin Q, (M k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_equiv (Matrix.bitsEquiv Q).symm _
    (fun ρ : Fin Q → Fin 2 ↦ ∏ k : Fin Q, M k (ρ k) (ρ k)) fun i ↦ by
      have hi : i = Matrix.bitsEquiv Q ((Matrix.bitsEquiv Q).symm i) :=
        (Equiv.apply_symm_apply _ _).symm
      conv_lhs => rw [hi]
      exact Matrix.qubitTensor_bitsEquiv_apply Q M _ _]
  exact (Fintype.prod_sum fun k a ↦ M k a a).symm

/-- Trace orthogonality of the multi-qubit Pauli basis:
`tr(S_{r_Q} S_{r'_Q}) = 2^Q δ_{r_Q, r'_Q}`. -/
theorem trace_pauliTensor_mul (Q : ℕ) (r r' : Fin Q → Fin 4) :
    (pauliTensor Q r * pauliTensor Q r').trace =
      if r = r' then (2 : ℂ) ^ Q else 0 := by
  rw [pauliTensor_eq_qubitTensor, pauliTensor_eq_qubitTensor, ← Matrix.qubitTensor_mul,
    trace_qubitTensor]
  simp_rw [trace_pauliMat_mul]
  by_cases h : r = r'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hne : ∃ k : Fin Q, r k.rev ≠ r' k.rev := by
      by_contra hall
      push Not at hall
      apply h
      funext q
      simpa using hall q.rev
    rcases hne with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-! ### Transformation Matrices `m` and `M = ⨂_q m` (Eqs. 12–14) -/

theorem mMat_transpose : mMatᵀ = mMat := by
  ext r r'; rw [transpose_apply, mMat_eq]; fin_cases r <;> fin_cases r' <;> simp

/-- Eq. (14): `m` is involutory up to a factor of `2`, i.e. `m² = 2 I`. -/
theorem mMat_mul_self : mMat * mMat = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext r r'
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mMat_eq]
  fin_cases r <;> fin_cases r' <;> simp <;> norm_num

/-- Eq. (14): the inverse of `m` is `m⁻¹ = m / 2`. -/
theorem mMat_inv : mMat⁻¹ = (2 : ℂ)⁻¹ • mMat := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, mMat_mul_self, smul_smul]
  norm_num

/-- Exact entrywise formula for `mMat` matching Table 1 and Eq. (18b):
`m_{r, r'} = θ_r` if `r' = r`, `1` if `r' = 3 - r`, and `0` otherwise. -/
theorem mMat_apply_eq (r r' : Fin 4) :
    mMat r r' = if r' = r then thetaSign r else if r' = Fin.rev r then 1 else 0 := by
  rw [mMat_eq]
  fin_cases r <;> fin_cases r' <;>
    simp [thetaSign_zero, thetaSign_one, thetaSign_two, thetaSign_three]

/-- Unlike `mMat`, the matrix `mMatTrue` matching Eq. (8)'s `σ₂ = -i σ_y` satisfies
`mMatTrueᵀ * mMatTrue = 2 I` rather than `mMatTrue² = 2 I`. -/
theorem mMatTrue_transpose_mul_self :
    mMatTrueᵀ * mMatTrue = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext r r'
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mMatTrue_eq]
  fin_cases r <;> fin_cases r' <;> simp <;> norm_num

theorem mMatTrue_mul_self_ne :
    mMatTrue * mMatTrue ≠ (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro h
  have h12 := congr_fun (congr_fun h 1) 2
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    mMatTrue_eq] at h12
  simp at h12

theorem bigM_transpose (Q : ℕ) : (bigM Q)ᵀ = bigM Q := by
  ext r r'
  rw [transpose_apply, bigM_apply, bigM_apply]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  exact congr_fun (congr_fun mMat_transpose (r q)) (r' q)

/-- Eq. (13)–(14): `M = ⨂_q m` satisfies `M² = 2^Q I`. -/
theorem bigM_mul_self (Q : ℕ) :
    bigM Q * bigM Q = (2 : ℂ) ^ Q • (1 : Matrix (Fin Q → Fin 4) (Fin Q → Fin 4) ℂ) := by
  ext r r'
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [bigM_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q x ↦ mMat (r q) x * mMat x (r' q))]
  have hfactor : ∀ q : Fin Q,
      (∑ x : Fin 4, mMat (r q) x * mMat x (r' q)) = if r q = r' q then (2 : ℂ) else 0 := by
    intro q
    have hm := congr_fun (congr_fun mMat_mul_self (r q)) (r' q)
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using hm
  simp_rw [hfactor]
  by_cases h : r = r'
  · subst h; simp
  · simp only [h, ↓reduceIte, mul_zero]
    have hne : ∃ q : Fin Q, r q ≠ r' q := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨q₀, hq₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])

/-- Inverse of `bigM Q`: `M⁻¹ = 2^{-Q} M`. -/
theorem bigM_inv (Q : ℕ) : (bigM Q)⁻¹ = ((2 : ℂ) ^ Q)⁻¹ • bigM Q := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, bigM_mul_self, smul_smul, inv_mul_cancel₀ (pow_ne_zero Q two_ne_zero),
    one_smul]

/-- Repaired Eq. (12): expressing `S_{r_Q}` in the `{T_{r'_Q}}` basis using `M = ⨂_q m`
(Eqs. 13–14) requires the phase factor `Θ_{r_Q}⁻¹ = (-i)^{#y(r_Q)}`. -/
theorem pauliTensor_eq_sum_bigM (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r = phaseFactorInv Q r • ∑ r' : Fin Q → Fin 4, bigM Q r r' • tauTensor Q r' := by
  rw [pauliTensor_eq_phaseFactorInv_smul_sigmaTilde]
  congr 1
  ext i j
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, Matrix.qubitTensor_bitsEquiv_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, tauTensor_eq_qubitTensor,
    Matrix.qubitTensor_bitsEquiv_apply, bigM_apply]
  have hrev_prod : ∀ r' : Fin Q → Fin 4,
      (∏ q : Fin Q, mMat (r q) (r' q)) * (∏ k : Fin Q, tauMat (r' k.rev) (ρ k) (σ k)) =
      ∏ k : Fin Q, (mMat (r k.rev) (r' k.rev) * tauMat (r' k.rev) (ρ k) (σ k)) := by
    intro r'
    have h1 : (∏ q : Fin Q, mMat (r q) (r' q)) = ∏ k : Fin Q, mMat (r k.rev) (r' k.rev) :=
      (Fintype.prod_equiv Fin.revPerm (fun k ↦ mMat (r k.rev) (r' k.rev))
        (fun q ↦ mMat (r q) (r' q)) fun k ↦ by simp).symm
    rw [h1, ← Finset.prod_mul_distrib]
  simp_rw [hrev_prod]
  have hstep : ∀ k : Fin Q,
      sigmaMatTilde (r k.rev) (ρ k) (σ k) =
        ∑ x : Fin 4, mMat (r k.rev) x * tauMat x (ρ k) (σ k) := by
    intro k
    have h := congr_fun (congr_fun (sigmaMatTilde_eq_sum_mMat (r k.rev)) (ρ k)) (σ k)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  simp_rw [hstep]
  rw [Fintype.prod_sum (fun k x ↦ mMat (r k.rev) x * tauMat x (ρ k) (σ k))]
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin 4) Fin.revPerm) _ _ fun f ↦
    Finset.prod_congr rfl fun k _ ↦ by
      simp [Equiv.piCongrLeft'_apply, Fin.rev_rev]

/-- Dual repaired Eq. (12) keeping Eq. (8)'s `σ₂ = -i σ_y` and Eq. (10)'s `Θ_{r_Q}` with
`mMatTrue`. -/
theorem pauliTensor_eq_sum_mMatTrue (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r =
      phaseFactor Q r • ∑ r' : Fin Q → Fin 4,
        (∏ q : Fin Q, mMatTrue (r q) (r' q)) • tauTensor Q r' := by
  rw [pauliTensor_eq_phaseFactor_smul_sigma]
  congr 1
  ext i j
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, Matrix.qubitTensor_bitsEquiv_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, tauTensor_eq_qubitTensor,
    Matrix.qubitTensor_bitsEquiv_apply]
  have hrev_prod : ∀ r' : Fin Q → Fin 4,
      (∏ q : Fin Q, mMatTrue (r q) (r' q)) * (∏ k : Fin Q, tauMat (r' k.rev) (ρ k) (σ k)) =
      ∏ k : Fin Q, (mMatTrue (r k.rev) (r' k.rev) * tauMat (r' k.rev) (ρ k) (σ k)) := by
    intro r'
    have h1 : (∏ q : Fin Q, mMatTrue (r q) (r' q)) = ∏ k : Fin Q, mMatTrue (r k.rev) (r' k.rev) :=
      (Fintype.prod_equiv Fin.revPerm (fun k ↦ mMatTrue (r k.rev) (r' k.rev))
        (fun q ↦ mMatTrue (r q) (r' q)) fun k ↦ by simp).symm
    rw [h1, ← Finset.prod_mul_distrib]
  simp_rw [hrev_prod]
  have hstep : ∀ k : Fin Q,
      sigmaMat (r k.rev) (ρ k) (σ k) =
        ∑ x : Fin 4, mMatTrue (r k.rev) x * tauMat x (ρ k) (σ k) := by
    intro k
    have h := congr_fun (congr_fun (sigmaMat_eq_sum_mMatTrue (r k.rev)) (ρ k)) (σ k)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  simp_rw [hstep]
  rw [Fintype.prod_sum (fun k x ↦ mMatTrue (r k.rev) x * tauMat x (ρ k) (σ k))]
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin 4) Fin.revPerm) _ _ fun f ↦
    Finset.prod_congr rfl fun k _ ↦ by
      simp [Equiv.piCongrLeft'_apply, Fin.rev_rev]

/-! ### Separability, Iterative Step (Eqs. 17–18), and Butterfly Pairing (Eq. e.new) -/

/-- Equivalence between Eq. (17) and Eq. (18): the two-term update `iterStep q` equals the
single-qubit contraction against `mMat` with Kronecker deltas on all other qubits `q' ≠ q`. -/
theorem iterStep_eq_sum_mMat {Q : ℕ} (q : Fin Q) (c : (Fin Q → Fin 4) → ℂ) (r : Fin Q → Fin 4) :
    iterStep q c r = ∑ x : Fin 4, mMat (r q) x * c (Function.update r q x) := by
  have hne : Fin.rev (r q) ≠ r q := by
    intro h
    have hv : (Fin.rev (r q) : ℕ) = (r q : ℕ) := congrArg Fin.val h
    rw [Fin.val_rev] at hv
    omega
  simp_rw [mMat_apply_eq]
  rw [Finset.sum_eq_add (r q) (Fin.rev (r q)) hne.symm]
  · simp [iterStep_apply, hne, flipCrumb_eq_update]
  · intro x _ ⟨hxr, hxrev⟩
    simp [hxr, hxrev]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact form of Eq. (17) with explicit Kronecker-delta product over `q' ≠ q`. -/
theorem iterStep_eq_eq17 {Q : ℕ} (q : Fin Q) (c : (Fin Q → Fin 4) → ℂ) (r : Fin Q → Fin 4) :
    iterStep q c r =
      ∑ r' : Fin Q → Fin 4,
        (∏ q' ∈ Finset.univ.erase q, if r q' = r' q' then (1 : ℂ) else 0) *
          mMat (r q) (r' q) * c r' := by
  rw [iterStep_eq_sum_mMat]
  symm
  rw [← Finset.sum_subset
    (s₁ := Finset.univ.filter fun r' : Fin Q → Fin 4 ↦ ∀ q' ≠ q, r q' = r' q')
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun r' _ ↦ r' q) ?_ ?_ ?_ ?_
    · intro r' _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      funext q'
      by_cases hqq' : q' = q
      · subst hqq'; exact hq
      · rw [← h1 q' hqq', ← h2 q' hqq']
    · intro x _
      refine ⟨Function.update r q x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro q' hq'; simp [hq']
    · intro r' hr'
      have hall := (Finset.mem_filter.mp hr').2
      have hprod : (∏ q' ∈ Finset.univ.erase q, if r q' = r' q' then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun q' hq' ↦ by
          simp [hall q' (Finset.ne_of_mem_erase hq')]
      have hupd : Function.update r q (r' q) = r' := by
        ext q'
        by_cases hqq' : q' = q
        · subst hqq'; simp
        · simp [hqq', hall q' hqq']
      rw [hprod, one_mul, hupd]
  · intro r' _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    rcases hnot with ⟨q₀, hq₀ne, hq₀⟩
    have hzero : (∏ q' ∈ Finset.univ.erase q, if r q' = r' q' then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hq₀ne, Finset.mem_univ q₀⟩) (by simp [hq₀])
    rw [hzero, zero_mul, zero_mul]

/-- Distinct qubit steps commute: `iterStep q₁ (iterStep q₂ c) = iterStep q₂ (iterStep q₁ c)`. -/
theorem iterStep_comm {Q : ℕ} {q₁ q₂ : Fin Q} (hne : q₁ ≠ q₂) (c : (Fin Q → Fin 4) → ℂ) :
    iterStep q₁ (iterStep q₂ c) = iterStep q₂ (iterStep q₁ c) := by
  ext r
  have hflip : flipCrumb q₁ (flipCrumb q₂ r) = flipCrumb q₂ (flipCrumb q₁ r) := by
    ext q'
    by_cases h1 : q' = q₁
    · subst h1; simp [flipCrumb_eq_update, hne]
    · by_cases h2 : q' = q₂
      · subst h2; simp [flipCrumb_eq_update, hne.symm]
      · simp [flipCrumb_eq_update, h1, h2]
  simp only [iterStep_apply, flipCrumb_apply_ne hne, flipCrumb_apply_ne hne.symm, hflip]
  ring

/-- In-place `2 × 2` butterfly pair update (Sec. 3.1, Eq. e.new, L268–283):
updating the paired coordinates `(c^{(q)}_{r_Q}, c^{(q)}_{r_Q*})` by the `2 × 2` matrix
`[[(-1)^{i_q}, 1], [1, (-1)^{i_q*}]]` produces `(c^{(q+1)}_{r_Q}, c^{(q+1)}_{r_Q*})`. -/
theorem iterStep_butterfly {Q : ℕ} (q : Fin Q) (c : (Fin Q → Fin 4) → ℂ) (r : Fin Q → Fin 4) :
    ![iterStep q c r, iterStep q c (flipCrumb q r)] =
      !![(-1 : ℂ) ^ (pairToCrumb.symm (r q)).1.val, 1;
         1, (-1 : ℂ) ^ (pairToCrumb.symm (flipCrumb q r q)).1.val] *ᵥ
        ![c r, c (flipCrumb q r)] := by
  ext k
  fin_cases k
  · simp [iterStep_apply, mulVec, dotProduct, Fin.sum_univ_two, thetaSign_eq_pow_fst]
  · simp [iterStep_apply, mulVec, dotProduct, Fin.sum_univ_two, thetaSign_eq_pow_fst,
      flipCrumb_involutive q r, add_comm]

/-- Inductive invariant for `iterCoord`: after `k` iterations (`0 ≤ k ≤ Q`), `c^{(k)}` is the
action of `m` on the first `k` qubits and the identity on the remaining `Q - k` qubits. -/
theorem iterCoord_eq_partial_bigM (Q : ℕ) (k : ℕ) (hk : k ≤ Q) (c0 : (Fin Q → Fin 4) → ℂ)
    (r : Fin Q → Fin 4) :
    iterCoord Q k hk c0 r =
      ∑ r' : Fin Q → Fin 4,
        (∏ q : Fin Q, if q.val < k then mMat (r q) (r' q) else if r q = r' q then 1 else 0) *
          c0 r' := by
  induction k generalizing r with
  | zero =>
    rw [iterCoord_zero]
    symm
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne
      have hdiff : ∃ q : Fin Q, r q ≠ r' q := by
        by_contra hall
        push Not at hall
        exact hne (funext hall).symm
      rcases hdiff with ⟨q₀, hq₀⟩
      have hzero : (∏ q : Fin Q, if r q = r' q then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
      simp [hzero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  | succ k ih =>
    rw [iterCoord_succ, iterStep_eq_sum_mMat]
    set qk : Fin Q := ⟨k, hk⟩
    have ih' : ∀ x : Fin 4,
        iterCoord Q k (Nat.le_of_succ_le hk) c0 (Function.update r qk x) =
          ∑ r' : Fin Q → Fin 4,
            (∏ q : Fin Q,
              if q.val < k then mMat (Function.update r qk x q) (r' q)
              else if Function.update r qk x q = r' q then 1 else 0) * c0 r' :=
      fun x ↦ ih (Nat.le_of_succ_le hk) (Function.update r qk x)
    have hstep1 :
        (∑ x : Fin 4, mMat (r qk) x *
          iterCoord Q k (Nat.le_of_succ_le hk) c0 (Function.update r qk x)) =
        ∑ x : Fin 4, ∑ r' : Fin Q → Fin 4,
          (mMat (r qk) x *
            ∏ q : Fin Q,
              if q.val < k then mMat (Function.update r qk x q) (r' q)
              else if Function.update r qk x q = r' q then 1 else 0) * c0 r' := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ih' x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ by ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single (r' qk)]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ qk)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ qk)]
      have hheadL : (if qk.val < k then mMat (Function.update r qk (r' qk) qk) (r' qk)
          else if Function.update r qk (r' qk) qk = r' qk then (1 : ℂ) else 0) = 1 := by
        simp [qk]
      have hheadR : (if qk.val < k + 1 then mMat (r qk) (r' qk)
          else if r qk = r' qk then (1 : ℂ) else 0) = mMat (r qk) (r' qk) := by
        simp [qk]
      rw [hheadL, one_mul, hheadR]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqne : q ≠ qk := Finset.ne_of_mem_erase hq
      have hqvne : q.val ≠ k := fun h ↦ hqne (Fin.ext h)
      have hlt : (q.val < k + 1) ↔ (q.val < k) := by omega
      simp [hqne, hlt]
    · intro x _ hxr'
      have hzero : (∏ q : Fin Q,
          if q.val < k then mMat (Function.update r qk x q) (r' q)
          else if Function.update r qk x q = r' q then (1 : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ qk) ?_
        simp [qk, hxr']
      rw [hzero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Separability theorem (Eqs. 15–17): after all `Q` iterations, `c^{(Q)} = M *ᵥ c^{(0)}`. -/
theorem iterCoord_full_eq_bigM_mulVec (Q : ℕ) (c0 : (Fin Q → Fin 4) → ℂ) :
    iterCoord Q Q le_rfl c0 = bigM Q *ᵥ c0 := by
  ext r
  rw [iterCoord_eq_partial_bigM Q Q le_rfl c0 r, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  simp [bigM_apply]

/-! ### Main Algorithm Correctness Theorem (Repaired Eqs. 11, 15, 16) -/

/-- **Main Correctness Theorem (repaired Eqs. 11, 15, 16)**: for every `Q : ℕ` and every
`2^Q × 2^Q` complex matrix `A`, the coordinates `pauliCoord Q A` generated by the `Q`-step
algorithm reconstruct `A` identically in the multi-qubit Pauli basis `{S_{r_Q}}`. -/
theorem sum_pauliCoord_smul_pauliTensor (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :
    ∑ r : Fin Q → Fin 4, pauliCoord Q A r • pauliTensor Q r = A := by
  have h1 : ∀ r : Fin Q → Fin 4,
      pauliCoord Q A r • pauliTensor Q r =
        (((2 : ℂ) ^ Q)⁻¹ * (bigM Q *ᵥ initCoord Q A) r) •
          ∑ r' : Fin Q → Fin 4, bigM Q r r' • tauTensor Q r' := by
    intro r
    rw [pauliCoord_apply, iterCoord_full_eq_bigM_mulVec, pauliTensor_eq_sum_bigM, smul_smul]
    congr 1
    calc ((2 : ℂ) ^ Q)⁻¹ * phaseFactor Q r * (bigM Q *ᵥ initCoord Q A) r * phaseFactorInv Q r
        = ((2 : ℂ) ^ Q)⁻¹ * (bigM Q *ᵥ initCoord Q A) r *
            (phaseFactor Q r * phaseFactorInv Q r) := by ring
      _ = ((2 : ℂ) ^ Q)⁻¹ * (bigM Q *ᵥ initCoord Q A) r := by
            rw [phaseFactor_mul_phaseFactorInv, mul_one]
  simp_rw [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoeff : ∀ r' : Fin Q → Fin 4,
      (∑ r : Fin Q → Fin 4,
        (((2 : ℂ) ^ Q)⁻¹ * (bigM Q *ᵥ initCoord Q A) r * bigM Q r r') • tauTensor Q r') =
      initCoord Q A r' • tauTensor Q r' := by
    intro r'
    rw [← Finset.sum_smul]
    congr 1
    have hmul : (∑ r : Fin Q → Fin 4,
        ((2 : ℂ) ^ Q)⁻¹ * (bigM Q *ᵥ initCoord Q A) r * bigM Q r r') =
        ((2 : ℂ) ^ Q)⁻¹ * ((bigM Q * (bigM Q)) *ᵥ initCoord Q A) r' := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r'' _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsym : bigM Q r' r = bigM Q r r' :=
        congr_fun (congr_fun (bigM_transpose Q) r) r'
      rw [hsym]
      ring
    rw [hmul, bigM_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero Q (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]
  simp_rw [hcoeff]
  exact sum_initCoord_smul_tauTensor Q A

/-- Trace formula for Pauli coordinates: `pauliCoord Q A r = 2^{-Q} tr(S_{r_Q} A)`. -/
theorem pauliCoord_eq_trace (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ)
    (r : Fin Q → Fin 4) :
    pauliCoord Q A r = ((2 : ℂ) ^ Q)⁻¹ * (pauliTensor Q r * A).trace := by
  conv_rhs => rw [← sum_pauliCoord_smul_pauliTensor Q A]
  rw [Matrix.mul_sum, trace_sum]
  simp_rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_pauliTensor_mul]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    rw [mul_comm (pauliCoord Q A r), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero Q (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]
  · intro r' _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ r)).elim

/-- Uniqueness of Pauli coordinates (Eq. 11). -/
theorem eq_pauliCoord_of_sum_pauliTensor {Q : ℕ} {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ}
    {c : (Fin Q → Fin 4) → ℂ} (h : ∑ r : Fin Q → Fin 4, c r • pauliTensor Q r = A) :
    c = pauliCoord Q A := by
  ext r
  rw [pauliCoord_eq_trace, ← h, Matrix.mul_sum, trace_sum]
  simp_rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_pauliTensor_mul]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    rw [mul_comm (c r), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero Q (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]
  · intro r' _ hne; simp [Ne.symm hne]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- The linear isomorphism `Matrix (Fin (2^Q)) (Fin (2^Q)) ℂ ≃ₗ[ℂ] ((Fin Q → Fin 4) → ℂ)`
between the matrix representation and the Pauli vector representation (Eq. 11, Eq. 15). -/
noncomputable def pauliCoordEquiv (Q : ℕ) :
    Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ ≃ₗ[ℂ] ((Fin Q → Fin 4) → ℂ) where
  toFun := pauliCoord Q
  map_add' A B := by
    ext r
    simp only [Pi.add_apply, pauliCoord_eq_trace, mul_add, trace_add]
  map_smul' s A := by
    ext r
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, pauliCoord_eq_trace,
      Matrix.mul_smul, trace_smul]
    ring
  invFun c := ∑ r : Fin Q → Fin 4, c r • pauliTensor Q r
  left_inv A := sum_pauliCoord_smul_pauliTensor Q A
  right_inv c := (eq_pauliCoord_of_sum_pauliTensor rfl).symm

/-- The multi-qubit Pauli tensor basis `{S_{r_Q}}` of `Matrix (Fin (2^Q)) (Fin (2^Q)) ℂ`. -/
noncomputable def pauliTensorBasis (Q : ℕ) :
    Module.Basis (Fin Q → Fin 4) ℂ (Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :=
  Module.Basis.ofEquivFun (pauliCoordEquiv Q)

/-- Reality of Pauli coordinates for Hermitian operators: if `Aᴴ = A`, every Pauli coordinate
`pauliCoord Q A r` is real. -/
theorem pauliCoord_isHermitian_im_zero {Q : ℕ} {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ}
    (hA : A.IsHermitian) (r : Fin Q → Fin 4) : (pauliCoord Q A r).im = 0 := by
  have hconj : star (pauliCoord Q A r) = pauliCoord Q A r := by
    rw [pauliCoord_eq_trace, star_mul', star_inv₀, star_pow, show star (2 : ℂ) = 2 by simp,
      ← trace_conjTranspose, conjTranspose_mul, hA.eq, (pauliTensor_isHermitian Q r).eq,
      trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, conj_im] at him
  linarith

/-- Transpose transformation law for Pauli coordinates:
`pauliCoord Q Aᵀ r = (-1)^{#y(r)} pauliCoord Q A r`. -/
theorem pauliCoord_transpose (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ)
    (r : Fin Q → Fin 4) :
    pauliCoord Q Aᵀ r = (-1 : ℂ) ^ yCount Q r * pauliCoord Q A r := by
  rw [pauliCoord_eq_trace, pauliCoord_eq_trace, ← trace_transpose, transpose_mul,
    pauliTensor_transpose, transpose_transpose, Matrix.mul_smul, trace_smul, smul_eq_mul,
    trace_mul_comm]
  ring

/-- For any symmetric matrix `Aᵀ = A`, all Pauli coordinates with an odd number of `σ_y` factors
vanish. -/
theorem pauliCoord_eq_zero_of_transpose_eq_of_odd_yCount {Q : ℕ}
    {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ} (hA : Aᵀ = A) {r : Fin Q → Fin 4}
    (hodd : Odd (yCount Q r)) : pauliCoord Q A r = 0 := by
  have h := pauliCoord_transpose Q A r
  rw [hA, hodd.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : ℂ) * pauliCoord Q A r = 0 := by
    calc (2 : ℂ) * pauliCoord Q A r = pauliCoord Q A r + pauliCoord Q A r := by ring
      _ = pauliCoord Q A r + -pauliCoord Q A r := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Formalization Note 1: Counterexamples & Transpose Law for Literal Eqs. (12), (15)–(16) -/

/-- **Formalization Note 1 (Disproof of literal Eq. 12)**: for `Q = 1` and `r = fun _ ↦ 2`, the
literal Eq. (12) expression `Θ_r • ∑ r', M_{r, r'} T_{r'}` using `Θ` from Eq. (10) and `m` from
Eq. (14) equals `-S_r ≠ S_r` (i.e. `-σ_y ≠ σ_y`). -/
theorem eq12_literal_counterexample :
    let r : Fin 1 → Fin 4 := fun _ ↦ 2
    phaseFactor 1 r • ∑ r' : Fin 1 → Fin 4, bigM 1 r r' • tauTensor 1 r' = -pauliTensor 1 r ∧
      phaseFactor 1 r • ∑ r' : Fin 1 → Fin 4, bigM 1 r r' • tauTensor 1 r' ≠ pauliTensor 1 r := by
  intro r
  have hy : yCount 1 r = 1 := by rw [yCount_eq]; decide
  have hrel : phaseFactor 1 r = -phaseFactorInv 1 r := by
    simp [phaseFactor_eq, phaseFactorInv_eq, hy]
  have heq : phaseFactor 1 r • ∑ r' : Fin 1 → Fin 4, bigM 1 r r' • tauTensor 1 r' =
      -pauliTensor 1 r := by
    rw [pauliTensor_eq_sum_bigM 1 r, hrel, neg_smul]
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hneg
  have h2 : (2 : ℂ) • pauliTensor 1 r = 0 := by
    calc (2 : ℂ) • pauliTensor 1 r = pauliTensor 1 r + pauliTensor 1 r := two_smul ℂ _
      _ = -pauliTensor 1 r + pauliTensor 1 r := by nth_rw 1 [← hneg]
      _ = 0 := neg_add_cancel _
  have h0 : pauliTensor 1 r = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsq := pauliTensor_mul_self 1 r
  rw [h0, Matrix.zero_mul] at hsq
  have h00 := congr_fun (congr_fun hsq 0) 0
  simp at h00

/-- Exact characterization of the literal Eq. (15)–(16) algorithm (`pauliCoordLiteral`):
for EVERY `Q : ℕ` and EVERY `A : Matrix (Fin (2^Q)) (Fin (2^Q)) ℂ`, the literal Eq. (15)–(16)
coordinates equal the exact Pauli coordinates of `Aᵀ`, and hence reconstruct `Aᵀ`. -/
theorem pauliCoordLiteral_eq_pauliCoord_transpose (Q : ℕ)
    (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :
    pauliCoordLiteral Q A = pauliCoord Q Aᵀ := by
  ext r
  rw [pauliCoord_transpose, pauliCoordLiteral_apply, pauliCoord_apply,
    phaseFactorInv_eq_neg_one_pow_mul]
  ring

theorem sum_pauliCoordLiteral_smul_pauliTensor (Q : ℕ)
    (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) :
    ∑ r : Fin Q → Fin 4, pauliCoordLiteral Q A r • pauliTensor Q r = Aᵀ := by
  rw [pauliCoordLiteral_eq_pauliCoord_transpose]
  exact sum_pauliCoord_smul_pauliTensor Q Aᵀ

/-- **Formalization Note 1 (Disproof of literal Eqs. 15–16)**: for `Q = 1` and the Hermitian
operator `A = S_2 = σ_y`, the literal Eq. (15)–(16) algorithm outputs coordinates reconstructing
`-σ_y ≠ σ_y`. -/
theorem eq15_literal_counterexample :
    let A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := pauliTensor 1 (fun _ ↦ 2)
    A.IsHermitian ∧
      ∑ r : Fin 1 → Fin 4, pauliCoordLiteral 1 A r • pauliTensor 1 r = -A ∧
      ∑ r : Fin 1 → Fin 4, pauliCoordLiteral 1 A r • pauliTensor 1 r ≠ A := by
  intro A
  have hy : yCount 1 (fun _ : Fin 1 ↦ (2 : Fin 4)) = 1 := by rw [yCount_eq]; decide
  have htr : Aᵀ = -A := by
    change (pauliTensor 1 (fun _ ↦ 2))ᵀ = -pauliTensor 1 (fun _ ↦ 2)
    rw [pauliTensor_transpose, hy]
    simp only [pow_one, neg_one_smul]
  refine ⟨pauliTensor_isHermitian 1 (fun _ ↦ 2), ?_, ?_⟩
  · rw [sum_pauliCoordLiteral_smul_pauliTensor, htr]
  · rw [sum_pauliCoordLiteral_smul_pauliTensor, htr]
    intro hneg
    have h2 : (2 : ℂ) • A = 0 := by
      calc (2 : ℂ) • A = A + A := two_smul ℂ _
        _ = -A + A := by nth_rw 1 [← hneg]
        _ = 0 := neg_add_cancel _
    have h0 : A = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hsq := pauliTensor_mul_self 1 (fun _ ↦ 2)
    change A * A = 1 at hsq
    rw [h0, Matrix.zero_mul] at hsq
    have h00 := congr_fun (congr_fun hsq 0) 0
    simp at h00

/-- Agreement on symmetric operators: whenever `Aᵀ = A` (such as the real symmetric bosonic
Hamiltonian of Section 4), literal Eq. (15)–(16) agrees with the repaired Pauli coordinates. -/
theorem pauliCoordLiteral_eq_pauliCoord_of_symmetric {Q : ℕ}
    {A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ} (hA : Aᵀ = A) :
    pauliCoordLiteral Q A = pauliCoord Q A := by
  rw [pauliCoordLiteral_eq_pauliCoord_transpose, hA]

/-! ### Bit-Interlacing and Crumb Operations (Sec. 3.1, L263–265) -/

/-- Upper bound `crumbToNat Q r < 4^Q`. -/
theorem crumbToNat_lt (Q : ℕ) (r : Fin Q → Fin 4) : crumbToNat Q r < 4 ^ Q := by
  induction Q with
  | zero => simp [crumbToNat_eq]
  | succ Q ih =>
    rw [crumbToNat_eq, Fin.sum_univ_castSucc]
    have hinit : ∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val < 4 ^ Q := by
      simpa [crumbToNat_eq, Fin.init] using ih (Fin.init r)
    have hlast : (r (Fin.last Q) : ℕ) ≤ 3 := Nat.le_of_lt_succ (r (Fin.last Q)).isLt
    have hpow : 4 ^ (Q + 1) = 4 ^ Q + 3 * 4 ^ Q := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (r (Fin.last Q) : ℕ) * 4 ^ Q ≤ 3 * 4 ^ Q := Nat.mul_le_mul_right _ hlast
    omega

/-- Base-4 digit extraction: `(crumbToNat Q r / 4^q) % 4 = r q`. -/
theorem crumbToNat_div_mod (Q : ℕ) (r : Fin Q → Fin 4) (q : Fin Q) :
    (crumbToNat Q r / 4 ^ q.val) % 4 = (r q : ℕ) := by
  induction Q with
  | zero => exact Fin.elim0 q
  | succ Q ih =>
    rw [crumbToNat_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hinit : ∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val < 4 ^ Q := by
      simpa [crumbToNat_eq, Fin.init] using crumbToNat_lt Q (Fin.init r)
    refine Fin.lastCases ?_ ?_ q
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 4 ^ Q),
        Nat.div_eq_of_lt hinit, zero_add]
      exact Nat.mod_eq_of_lt (r (Fin.last Q)).isLt
    · intro q'
      simp only [Fin.val_castSucc]
      have hpow : 4 ^ Q = 4 ^ q'.val * 4 ^ (Q - q'.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt q'.isLt)]
      have hdiv_ge : 4 ^ (Q - q'.val) = 4 * 4 ^ (Q - 1 - q'.val) := by
        have hsub : Q - q'.val = (Q - 1 - q'.val) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      have hsplit : (∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val) +
            (r (Fin.last Q) : ℕ) * 4 ^ Q =
          (∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val) +
            ((r (Fin.last Q) : ℕ) * 4 ^ (Q - q'.val)) * 4 ^ q'.val := by
        rw [hpow]; ring
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity : 0 < 4 ^ q'.val), hdiv_ge]
      have hmod : ((∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val) / 4 ^ q'.val +
            (r (Fin.last Q) : ℕ) * (4 * 4 ^ (Q - 1 - q'.val))) % 4 =
          ((∑ x : Fin Q, (r x.castSucc : ℕ) * 4 ^ x.val) / 4 ^ q'.val) % 4 := by
        have : (r (Fin.last Q) : ℕ) * (4 * 4 ^ (Q - 1 - q'.val)) =
            4 * ((r (Fin.last Q) : ℕ) * 4 ^ (Q - 1 - q'.val)) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      rw [hmod]
      simpa [crumbToNat_eq, Fin.init] using ih (Fin.init r) q'

/-- `crumbToNat Q` is injective on `Fin Q → Fin 4`. -/
theorem crumbToNat_injective (Q : ℕ) : Function.Injective (crumbToNat Q) := by
  intro r₁ r₂ h
  ext q
  rw [← crumbToNat_div_mod Q r₁ q, ← crumbToNat_div_mod Q r₂ q, h]

/-- Bit extraction from `crumbToNat`: bit `2q` (0-indexed from LSB) is the LSB of crumb `q`,
and bit `2q + 1` is the MSB of crumb `q`. -/
theorem crumbToNat_testBit_even (Q : ℕ) (r : Fin Q → Fin 4) (q : Fin Q) :
    (crumbToNat Q r).testBit (2 * q.val) = decide ((r q : ℕ) % 2 = 1) := by
  have hpow : 2 ^ (2 * q.val) = 4 ^ q.val := by
    rw [pow_mul]; norm_num
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.one_and_eq_mod_two]
  have hmod2 : ((crumbToNat Q r / 4 ^ q.val) % 4) % 2 = (crumbToNat Q r / 4 ^ q.val) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)
  rw [← hmod2, crumbToNat_div_mod]
  have hr := (r q).isLt
  rcases h : (r q : ℕ) with _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem crumbToNat_testBit_odd (Q : ℕ) (r : Fin Q → Fin 4) (q : Fin Q) :
    (crumbToNat Q r).testBit (2 * q.val + 1) = decide ((r q : ℕ) / 2 = 1) := by
  have hpow : 2 ^ (2 * q.val + 1) = 4 ^ q.val * 2 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul,
    Nat.one_and_eq_mod_two]
  have hdiv2 : ((crumbToNat Q r / 4 ^ q.val) % 4) / 2 =
      ((crumbToNat Q r / 4 ^ q.val) / 2) % 2 := by
    omega
  rw [← hdiv2, crumbToNat_div_mod]
  have hr := (r q).isLt
  rcases h : (r q : ℕ) with _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- Bit interlacing theorem (Sec. 3.1, L263): in `interlaceNat Q i j`, bit `2q` (LSB of crumb
`q`) equals `j_q`, and bit `2q + 1` (MSB of crumb `q`) equals `i_q`. -/
theorem interlaceNat_testBit_even (Q : ℕ) (i j : Fin (2 ^ Q)) (q : Fin Q) :
    (interlaceNat Q i j).testBit (2 * q.val) = decide ((qubitBit Q j q : ℕ) = 1) := by
  rw [interlaceNat_eq, crumbToNat_testBit_even, indexToCrumbEquiv_apply_val]
  have hj : (qubitBit Q j q : ℕ) < 2 := (qubitBit Q j q).isLt
  congr 1; apply propext; omega

theorem interlaceNat_testBit_odd (Q : ℕ) (i j : Fin (2 ^ Q)) (q : Fin Q) :
    (interlaceNat Q i j).testBit (2 * q.val + 1) = decide ((qubitBit Q i q : ℕ) = 1) := by
  rw [interlaceNat_eq, crumbToNat_testBit_odd, indexToCrumbEquiv_apply_val]
  have hi : (qubitBit Q i q : ℕ) < 2 := (qubitBit Q i q).isLt
  have hj : (qubitBit Q j q : ℕ) < 2 := (qubitBit Q j q).isLt
  congr 1; apply propext; omega

/-- Bitwise crumb-flipping theorem (Sec. 3.1, L265): `flipCrumb q r` (`r_Q*`) is computed in
binary by XORing `crumbToNat Q r` with `3 <<< (2 * q)`, flipping the two bits of crumb `q`. -/
theorem crumbToNat_flipCrumb {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) :
    crumbToNat Q (flipCrumb q r) = crumbToNat Q r ^^^ (3 <<< (2 * q.val)) := by
  refine Nat.eq_of_testBit_eq fun b ↦ ?_
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hlt : b < 2 * Q
  · let q' : Fin Q := ⟨b / 2, by omega⟩
    have hq'val : q'.val = b / 2 := rfl
    have hparity : b = 2 * q'.val ∨ b = 2 * q'.val + 1 := by omega
    rcases hparity with hb | hb
    · rw [hb, crumbToNat_testBit_even, crumbToNat_testBit_even]
      by_cases hqq' : q' = q
      · subst hqq'
        have h3 : (3 : ℕ).testBit (2 * q'.val - 2 * q'.val) = true := by simp
        simp only [le_refl, decide_true, h3, Bool.and_true, flipCrumb_val_self]
        have hr := (r q').isLt
        rcases h : (r q' : ℕ) with _ | _ | _ | _ | n
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
      · have hzero : (decide (2 * q.val ≤ 2 * q'.val) &&
            (3 : ℕ).testBit (2 * q'.val - 2 * q.val)) = false := by
          by_cases hle : 2 * q.val ≤ 2 * q'.val
          · have : q'.val ≠ q.val := fun h ↦ hqq' (Fin.ext h)
            have hge2 : 2 ≤ 2 * q'.val - 2 * q.val := by omega
            have hbit : (3 : ℕ).testBit (2 * q'.val - 2 * q.val) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hp : 4 ≤ 2 ^ (2 * q'.val - 2 * q.val) :=
                le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hge2)
              have hd : 3 / 2 ^ (2 * q'.val - 2 * q.val) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hd]
            simp [hle, hbit]
          · simp [hle]
        rw [flipCrumb_apply_ne hqq', hzero, Bool.xor_false]
    · rw [hb, crumbToNat_testBit_odd, crumbToNat_testBit_odd]
      by_cases hqq' : q' = q
      · subst hqq'
        have hsub : 2 * q'.val + 1 - 2 * q'.val = 1 := by omega
        have hle : 2 * q'.val ≤ 2 * q'.val + 1 := by omega
        have h3 : (3 : ℕ).testBit 1 = true := by decide
        simp only [hle, decide_true, hsub, h3, Bool.and_true, flipCrumb_val_self]
        have hr := (r q').isLt
        rcases h : (r q' : ℕ) with _ | _ | _ | _ | n
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
      · have hzero : (decide (2 * q.val ≤ 2 * q'.val + 1) &&
            (3 : ℕ).testBit (2 * q'.val + 1 - 2 * q.val)) = false := by
          by_cases hle : 2 * q.val ≤ 2 * q'.val + 1
          · have : q'.val ≠ q.val := fun h ↦ hqq' (Fin.ext h)
            have hge2 : 2 ≤ 2 * q'.val + 1 - 2 * q.val := by omega
            have hbit : (3 : ℕ).testBit (2 * q'.val + 1 - 2 * q.val) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hp : 4 ≤ 2 ^ (2 * q'.val + 1 - 2 * q.val) :=
                le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hge2)
              have hd : 3 / 2 ^ (2 * q'.val + 1 - 2 * q.val) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hd]
            simp [hle, hbit]
          · simp [hle]
        rw [flipCrumb_apply_ne hqq', hzero, Bool.xor_false]
  · have hpow : 4 ^ Q ≤ 2 ^ b := by
      have : 2 * Q ≤ b := not_lt.mp hlt
      calc 4 ^ Q = 2 ^ (2 * Q) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) this
    have hL : (crumbToNat Q (flipCrumb q r)).testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (crumbToNat_lt Q _) hpow)]
      rfl
    have hR : (crumbToNat Q r).testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (crumbToNat_lt Q _) hpow)]
      rfl
    have hge2 : 2 ≤ b - 2 * q.val := by omega
    have h3 : (3 : ℕ).testBit (b - 2 * q.val) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 4 ≤ 2 ^ (b - 2 * q.val) :=
        le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hge2)
      have hd : 3 / 2 ^ (b - 2 * q.val) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hd]
    simp [hL, hR, h3]

/-- Concrete bit-interlacing example from Sec. 3.1 (L263): for `Q = 3`, row `i = 6 = (110)₂`
and column `j = 3 = (011)₂` interlace to `r = (231)₄ = (101101)₂ = 45`. -/
theorem interlace_example_6_3 :
    let i : Fin (2 ^ 3) := ⟨6, by decide⟩
    let j : Fin (2 ^ 3) := ⟨3, by decide⟩
    let r := indexToCrumbEquiv 3 (i, j)
    r 0 = 1 ∧ r 1 = 3 ∧ r 2 = 2 ∧ interlaceNat 3 i j = 45 := by
  intro i j r
  have hi : Matrix.bitsEquiv 3 ![1, 1, 0] = i := by
    apply Fin.ext
    rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def, Fin.sum_univ_three]
    rfl
  have hj : Matrix.bitsEquiv 3 ![0, 1, 1] = j := by
    apply Fin.ext
    rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def, Fin.sum_univ_three]
    rfl
  have hbi : (Matrix.bitsEquiv 3).symm i = ![1, 1, 0] := by
    rw [← hi, Equiv.symm_apply_apply]
  have hbj : (Matrix.bitsEquiv 3).symm j = ![0, 1, 1] := by
    rw [← hj, Equiv.symm_apply_apply]
  have hr0 : r 0 = 1 := by
    apply Fin.ext
    rw [indexToCrumbEquiv_apply_val, qubitBit_eq, qubitBit_eq, hbi, hbj]
    rfl
  have hr1 : r 1 = 3 := by
    apply Fin.ext
    rw [indexToCrumbEquiv_apply_val, qubitBit_eq, qubitBit_eq, hbi, hbj]
    rfl
  have hr2 : r 2 = 2 := by
    apply Fin.ext
    rw [indexToCrumbEquiv_apply_val, qubitBit_eq, qubitBit_eq, hbi, hbj]
    rfl
  refine ⟨hr0, hr1, hr2, ?_⟩
  rw [interlaceNat_eq, crumbToNat_eq, Fin.sum_univ_three]
  change (r 0 : ℕ) * 4 ^ 0 + (r 1 : ℕ) * 4 ^ 1 + (r 2 : ℕ) * 4 ^ 2 = 45
  rw [hr0, hr1, hr2]
  rfl

/-- Concrete witness for the bit-indexing remark in Sec. 3.1 (L265): for `Q = 3`, `i = 6`, `j = 3`,
`q = 0`, we have `r_0 = 1` (`θ_{r_0} = +1`); the MSB of crumb `0` is bit `2*0 + 1 = 1` (`false`),
whereas bit `2*0 = 0` is `j_0 = true` (which would erroneously give `-1`). -/
theorem bit_index_2q_counterexample :
    let i : Fin (2 ^ 3) := ⟨6, by decide⟩
    let j : Fin (2 ^ 3) := ⟨3, by decide⟩
    let r := indexToCrumbEquiv 3 (i, j)
    thetaSign (r 0) = 1 ∧
      (interlaceNat 3 i j).testBit (2 * 0 + 1) = false ∧
      (interlaceNat 3 i j).testBit (2 * 0) = true := by
  intro i j r
  have ⟨hr0, _, _, h45⟩ := interlace_example_6_3
  refine ⟨?_, ?_, ?_⟩
  · change thetaSign (indexToCrumbEquiv 3 (⟨6, _⟩, ⟨3, _⟩) 0) = 1
    rw [hr0, thetaSign_one]
  · change (interlaceNat 3 ⟨6, _⟩ ⟨3, _⟩).testBit (2 * 0 + 1) = false
    rw [h45]; decide
  · change (interlaceNat 3 ⟨6, _⟩ ⟨3, _⟩).testBit (2 * 0) = true
    rw [h45]; decide

end Papers.arxiv_2011_08942
