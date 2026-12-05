module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.BlockPolynomials

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Non-Acyclic Complexes (Theorem 5.3), Running Example, and Excluded Parameters

Formalizes Section 5 (Non-acyclic Complexes, lines 801–941) and the
excluded-parameter non-acyclicity results (`c ∈ {1, -1, -2}`) of Amir Dahari and Nati Linial,
*Hyperpaths* (`arXiv:2011.09936v1`), together with verification of the line 888 running-example
matrix sign typo:

1. **Section 5 — Infinite family of non-acyclic complexes (Theorem 5.3)**:
   - `Papers.arxiv_2011_09936.leftKernelVec`: the left kernel vector
     `v_{n, k}[α] = 1 - ω_k ^ log(x_α)`.
   - `Papers.arxiv_2011_09936.lemma_different_cases_are_equal` and
     `Papers.arxiv_2011_09936.vecMul_reducedSEval_eq_zero`:
     telescoping proof of `v_{n, k} · \underline{S}_{n, c}(ω_k) = 0` including the deleted
     antipodal/star edge cases (`z = -1`, `z = -y`, and `y = 0, z = -c⁻¹`).
   - `Papers.arxiv_2011_09936.singularity_property_T`: non-acyclicity when `n ≡ 1 (mod 4)` and
     `c` is not primitive, or `n ≡ 3 (mod 4)` and `o(c) ∉ {n - 1, (n - 1) / 2}`, with joint
     non-vacuity witnesses (`n = 13, c = 5` and `n = 31, c = 2`).
   - Running Example (`n = 13, c = 5`): verification of
     `v_{13, 3} · \underline{S}_{13, 5}(ω_3) = 0` and the `-1` vs `+1` typo in line 888
     (`erratum_runningExample13_entry_2_4`).
2. **Excluded parameters (`c ∈ {1, -1, -2}`)**:
   - `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_one`,
     `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_neg_two`, and
     `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_neg_one`: `X_{2, n, c}` is not a
     `2`-hypertree for any prime `n ≥ 5` when `c ∈ {1, -1, -2}`.

## Main declarations

- `Papers.arxiv_2011_09936.leftKernelVec`,
  `Papers.arxiv_2011_09936.lemma_different_cases_are_equal`,
  `Papers.arxiv_2011_09936.vecMul_reducedSEval_eq_zero`,
  `Papers.arxiv_2011_09936.singularity_property_T`.
- `Papers.arxiv_2011_09936.nonAcyclic_runningExample13`,
  `Papers.arxiv_2011_09936.nonAcyclic_mod4_eq3_witness`,
  `Papers.arxiv_2011_09936.vec_runningExample13_omega3`,
  `Papers.arxiv_2011_09936.vecMul_reducedSEval_runningExample13_eq_zero`,
  `Papers.arxiv_2011_09936.erratum_runningExample13_entry_2_4`.
- `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_one`,
  `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_neg_two`,
  `Papers.arxiv_2011_09936.not_isHypertree_two_of_c_neg_one`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 5 (Theorem 5.3, Lemma 5.4, Equation (5.3), lines 801–941):
  `leftKernelVec`, `lemma_different_cases_are_equal`, `vecMul_reducedSEval_eq_zero`,
  `singularity_property_T`, `nonAcyclic_runningExample13`, `vec_runningExample13_omega3`,
  `vecMul_reducedSEval_runningExample13_eq_zero`.

## Formalization Notes

- **Line 888 (Running Example matrix typo)**: displays `-1` at row `(1, 8)`, column `(1, 0, 5)`,
  whereas line 773 has `P^9` and line 792 has `1` (`erratum_runningExample13_entry_2_4`).
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 BigOperators Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Left kernel vector and telescoping proof (Theorem 5.3) -/

section Section51

/-- Left kernel candidate `v_{n, k}[α] = 1 - ω_k ^ dlog(rowLeader lam α)` for
`α : Fin ((n - 3) / 2)`. -/
noncomputable def leftKernelVec {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (k : ℕ) : Fin ((n - 3) / 2) → ℂ :=
  fun α ↦ 1 - Matrix.primRootComplex k ^ dlog hlam (rowLeader lam α)

theorem leftKernelVec_def {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (k : ℕ) :
    leftKernelVec hlam k =
      fun α ↦ 1 - Matrix.primRootComplex k ^ dlog hlam (rowLeader lam α) := rfl

@[simp, grind =]
theorem leftKernelVec_apply {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (k : ℕ) (α : Fin ((n - 3) / 2)) :
    leftKernelVec hlam k α = 1 - Matrix.primRootComplex k ^ dlog hlam (rowLeader lam α) := rfl

/-- For `5 ≤ n` and `2 ≤ k`, `leftKernelVec hlam k` is nonzero (its `0`-th entry is `1 - ω_k ≠ 0`).
-/
theorem leftKernelVec_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {k : ℕ} (hk : 2 ≤ k) :
    leftKernelVec hlam k ≠ 0 := by
  intro h0
  have hα : leftKernelVec hlam k ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
  rw [leftKernelVec_apply, dlog_rowLeader] at hα
  simp only [zero_add, pow_one, sub_eq_zero] at hα
  have hprim : IsPrimitiveRoot (Matrix.primRootComplex k) k :=
    Matrix.isPrimitiveRoot_primRootComplex (by omega)
  exact hprim.ne_one (by omega) hα.symm

private lemma primRootComplex_pow_half_eq_one {n : ℕ} {k : ℕ}
    (hk_dvd : k ∣ (n - 1) / 2) :
    Matrix.primRootComplex k ^ ((n - 1) / 2) = 1 := by
  rcases hk_dvd with ⟨m, hm⟩
  rw [hm, pow_mul, Matrix.primRootComplex_pow_self, one_pow]

private lemma primRootComplex_pow_sub_one_eq_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {k : ℕ}
    (hk_dvd : k ∣ (n - 1) / 2) :
    Matrix.primRootComplex k ^ (n - 1) = 1 := by
  have hhalf : n - 1 = 2 * ((n - 1) / 2) := (two_mul_half_sub_one hn5).symm
  rw [hhalf, pow_mul', primRootComplex_pow_half_eq_one hk_dvd, one_pow]

private lemma primRootComplex_pow_mod_sub_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {k : ℕ}
    (hk_dvd : k ∣ (n - 1) / 2) (m : ℕ) :
    Matrix.primRootComplex k ^ (m % (n - 1)) = Matrix.primRootComplex k ^ m := by
  have hw := primRootComplex_pow_sub_one_eq_one hn5 hk_dvd
  conv_rhs => rw [← Nat.div_add_mod m (n - 1), pow_add, pow_mul, hw, one_pow, one_mul]

private lemma primRootComplex_neg_dlog_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {k : ℕ} (hk_dvd : k ∣ (n - 1) / 2)
    (u : (ZMod n)ˣ) :
    Matrix.primRootComplex k ^ (-(dlog hlam u : ℤ)) =
      Matrix.primRootComplex k ^ dlog hlam u⁻¹ := by
  set ω := Matrix.primRootComplex k
  have hω_ne : ω ≠ 0 := Matrix.primRootComplex_ne_zero k
  have hpow : ω ^ (n - 1) = 1 := primRootComplex_pow_sub_one_eq_one hn5 hk_dvd
  have hlt : dlog hlam u < n - 1 := dlog_lt hlam u
  rw [dlog_inv hlam u, primRootComplex_pow_mod_sub_one hn5 hk_dvd]
  calc ω ^ (-(dlog hlam u : ℤ))
      = 1 * ω ^ (-(dlog hlam u : ℤ)) := (one_mul _).symm
    _ = ω ^ ((n - 1 : ℕ) : ℤ) * ω ^ (-(dlog hlam u : ℤ)) := by rw [zpow_natCast, hpow]
    _ = ω ^ (((n - 1 : ℕ) : ℤ) + -(dlog hlam u : ℤ)) := (zpow_add₀ hω_ne _ _).symm
    _ = ω ^ ((n - 1 - dlog hlam u : ℕ) : ℤ) := by congr 1; omega
    _ = ω ^ (n - 1 - dlog hlam u) := zpow_natCast ω _

private lemma primRootComplex_pow_dlog_neg_eq {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {k : ℕ} (hk_dvd : k ∣ (n - 1) / 2)
    (u : (ZMod n)ˣ) :
    Matrix.primRootComplex k ^ dlog hlam (-u) = Matrix.primRootComplex k ^ dlog hlam u := by
  rw [dlog_neg (by omega) hlam u, primRootComplex_pow_mod_sub_one hn5 hk_dvd, pow_add,
    primRootComplex_pow_half_eq_one hk_dvd, mul_one]

/-- **Lemma 5.4 (lines 905–928)**: explicit telescoping identity for
each of the three block-polynomial terms against `leftKernelVec hlam k` whenever `k ∣ (n - 1) / 2`.
Handles regular columns as well as the deleted antipodal (`z = -1`, `z = -y`) and star
(`y = 0, z = -c⁻¹`) edge cases. -/
theorem lemma_different_cases_are_equal {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {k : ℕ} (hk_dvd : k ∣ (n - 1) / 2)
    (β : Fin ((n - 3) / 2)) :
    let ω := Matrix.primRootComplex k
    let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
    let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
    let hz : z ≠ 0 := colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β
    (∑ α : Fin ((n - 3) / 2),
        leftKernelVec hlam k α * blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β) =
      (if hy : y = 0 then 0 else 1 - ω ^ dlogZMod hlam y hy) ∧
    (∑ α : Fin ((n - 3) / 2),
        leftKernelVec hlam k α * blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β) =
      (ω ^ dlogZMod hlam z hz - 1) ∧
    (∑ α : Fin ((n - 3) / 2),
        leftKernelVec hlam k α * blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β) =
      (if hy : y = 0 then 0 else ω ^ dlogZMod hlam y hy - ω ^ dlogZMod hlam z hz) := by
  intro ω y z hz
  have hω_pow : ω ^ (n - 1) = 1 := primRootComplex_pow_sub_one_eq_one hn5 hk_dvd
  have hω_half : ω ^ ((n - 1) / 2) = 1 := primRootComplex_pow_half_eq_one hk_dvd
  have hω_ne : ω ≠ 0 := Matrix.primRootComplex_ne_zero k
  refine ⟨?_, ?_, ?_⟩
  · by_cases hy : y = 0
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [blockTerm1Eval_last_eq_zero hn5 hc0 hc_neg1 hc_neg2 hlam ω α β
        ((colLeader_eq_zero_iff hn5 hc0 hc_neg1 hc_neg2 hlam β).mp hy), mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hy)]
      let yu : (ZMod n)ˣ := Units.mk0 y hy
      have hyu1 : yu ≠ 1 := fun h ↦
        (colLeader_ne_one hn5 hc0 hc_neg1 hc_neg2 hlam β) (congrArg Units.val h)
      have hyuneg : yu ≠ -1 := fun h ↦
        (colLeader_ne_neg_one hn5 hc0 hc_neg1 hc_neg2 hlam β) (congrArg Units.val h)
      obtain ⟨α₁, hα₁, _⟩ := exists_rowLeader_of_unit hn5 hlam hyu1 hyuneg
      rw [Finset.sum_eq_single α₁]
      · rw [leftKernelVec_apply, blockTerm1Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam
          hω_pow α₁ β]
        rcases hα₁ with hyx | hyxinv
        · have hy_eq : y = (rowLeader lam α₁ : ZMod n) := congrArg Units.val hyx
          have hd : dlogZMod hlam y hy = dlog hlam (rowLeader lam α₁) := by
            rw [dlogZMod_def]; exact congrArg (dlog hlam) hyx
          rw [ite_eq_left hy_eq, hd, mul_one]
        · have hy_eq : y = (rowLeader lam α₁ : ZMod n)⁻¹ :=
            (congrArg Units.val hyxinv).trans (Units.val_inv_eq_inv_val _)
          have hne : y ≠ (rowLeader lam α₁ : ZMod n) := by
            rw [hy_eq]
            exact fun h ↦ rowLeader_ne_inv hn5 hlam α₁ α₁
              (Units.ext (h.symm.trans (Units.val_inv_eq_inv_val _).symm))
          have hd : ω ^ dlogZMod hlam y hy = ω ^ (-(dlog hlam (rowLeader lam α₁) : ℤ)) := by
            rw [dlogZMod_def]
            rw [show Units.mk0 y hy = yu from rfl, hyxinv,
              ← primRootComplex_neg_dlog_eq hn5 hlam hk_dvd]
          rw [ite_eq_right hne, ite_eq_left hy_eq, hd]
          have hmul_id : ω ^ dlog hlam (rowLeader lam α₁) *
              ω ^ (-(dlog hlam (rowLeader lam α₁) : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hω_ne, add_neg_cancel, zpow_zero]
          dsimp only [ω] at hmul_id ⊢
          linear_combination hmul_id
      · intro α _ hne
        rw [blockTerm1Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam hω_pow α β]
        have h1 : y ≠ (rowLeader lam α : ZMod n) := fun h ↦ by
          have heq : yu = rowLeader lam α := Units.ext h
          rcases hα₁ with h' | h'
          · exact hne (rowLeader_injective hlam (h'.symm.trans heq)).symm
          · exact rowLeader_ne_inv hn5 hlam α α₁ (heq.symm.trans h')
        have h2 : y ≠ (rowLeader lam α : ZMod n)⁻¹ := fun h ↦ by
          have heq : yu = (rowLeader lam α)⁻¹ :=
            Units.ext (h.trans (Units.val_inv_eq_inv_val _).symm)
          rcases hα₁ with h' | h'
          · exact rowLeader_ne_inv hn5 hlam α₁ α (h'.symm.trans heq)
          · exact hne (inv_injective (h'.symm.trans heq) |> rowLeader_injective hlam).symm
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ α₁) hmem
  · by_cases hzneg : z = -1
    · have hzero : ∀ α : Fin ((n - 3) / 2),
          blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β = 0 :=
        fun α ↦ blockTerm2Eval_eq_zero_of_colLeaderZ_eq_neg_one hn5 hc0 hc_neg1 hc_neg2 hlam ω α β
          hzneg
      simp only [hzero, mul_zero, Finset.sum_const_zero]
      have hdz : dlogZMod hlam z hz = (n - 1) / 2 := by
        rw [dlogZMod_def]
        have hunit : Units.mk0 z hz = -1 := Units.ext hzneg
        rw [hunit, dlog_neg_one (by omega) hlam]
      rw [hdz, hω_half, sub_self]
    · let zu : (ZMod n)ˣ := Units.mk0 z hz
      have hzu1 : zu ≠ 1 := fun h ↦
        (colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β).2.1.symm (congrArg Units.val h)
      have hzuneg : zu ≠ -1 := fun h ↦ hzneg (congrArg Units.val h)
      obtain ⟨α₂, hα₂, _⟩ := exists_rowLeader_of_unit hn5 hlam hzu1 hzuneg
      rw [Finset.sum_eq_single α₂]
      · rw [leftKernelVec_apply, blockTerm2Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam
          hω_pow α₂ β]
        rcases hα₂ with hzx | hzxinv
        · have hz_eq : z = (rowLeader lam α₂ : ZMod n) := congrArg Units.val hzx
          have hd : dlogZMod hlam z hz = dlog hlam (rowLeader lam α₂) := by
            rw [dlogZMod_def]; exact congrArg (dlog hlam) hzx
          rw [ite_eq_left hz_eq, hd]
          ring
        · have hz_eq : z = (rowLeader lam α₂ : ZMod n)⁻¹ :=
            (congrArg Units.val hzxinv).trans (Units.val_inv_eq_inv_val _)
          have hne : z ≠ (rowLeader lam α₂ : ZMod n) := by
            rw [hz_eq]
            exact fun h ↦ rowLeader_ne_inv hn5 hlam α₂ α₂
              (Units.ext (h.symm.trans (Units.val_inv_eq_inv_val _).symm))
          have hd : ω ^ dlogZMod hlam z hz = ω ^ (-(dlog hlam (rowLeader lam α₂) : ℤ)) := by
            rw [dlogZMod_def]
            rw [show Units.mk0 z hz = zu from rfl, hzxinv,
              ← primRootComplex_neg_dlog_eq hn5 hlam hk_dvd]
          rw [ite_eq_right hne, ite_eq_left hz_eq, hd]
          have hmul_id : ω ^ dlog hlam (rowLeader lam α₂) *
              ω ^ (-(dlog hlam (rowLeader lam α₂) : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hω_ne, add_neg_cancel, zpow_zero]
          dsimp only [ω] at hmul_id ⊢
          linear_combination -hmul_id
      · intro α _ hne
        rw [blockTerm2Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam hω_pow α β]
        have h1 : z ≠ (rowLeader lam α : ZMod n) := fun h ↦ by
          have heq : zu = rowLeader lam α := Units.ext h
          rcases hα₂ with h' | h'
          · exact hne (rowLeader_injective hlam (h'.symm.trans heq)).symm
          · exact rowLeader_ne_inv hn5 hlam α α₂ (heq.symm.trans h')
        have h2 : z ≠ (rowLeader lam α : ZMod n)⁻¹ := fun h ↦ by
          have heq : zu = (rowLeader lam α)⁻¹ :=
            Units.ext (h.trans (Units.val_inv_eq_inv_val _).symm)
          rcases hα₂ with h' | h'
          · exact rowLeader_ne_inv hn5 hlam α₂ α (h'.symm.trans heq)
          · exact hne (inv_injective (h'.symm.trans heq) |> rowLeader_injective hlam).symm
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ α₂) hmem
  · by_cases hy : y = 0
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [blockTerm3Eval_last_eq_zero hn5 hc0 hc_neg1 hc_neg2 hlam ω α β
        ((colLeader_eq_zero_iff hn5 hc0 hc_neg1 hc_neg2 hlam β).mp hy), mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hy)]
      let yu : (ZMod n)ˣ := Units.mk0 y hy
      let zu : (ZMod n)ˣ := Units.mk0 z hz
      let r : (ZMod n)ˣ := zu * yu⁻¹
      have hr_val : (r : ZMod n) = z * y⁻¹ := by
        simp [r, zu, yu, Units.val_inv_eq_inv_val]
      have hr1 : r ≠ 1 := fun h ↦ by
        have hzy : z * y⁻¹ = 1 := hr_val.symm.trans (congrArg Units.val h)
        have heq : z = y := by
          calc z = (z * y⁻¹) * y := by rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
            _ = 1 * y := by rw [hzy]
            _ = y := one_mul y
        exact (colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β).2.2 heq.symm
      by_cases hrneg : r = -1
      · have hr_neg_val : z * y⁻¹ = -1 := hr_val.symm.trans (congrArg Units.val hrneg)
        have hzero : ∀ α : Fin ((n - 3) / 2),
            blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β = 0 := fun α ↦ by
          rw [blockTerm3Eval_eq, dite_eq_right_of_eq_false (eq_false hy), hr_neg_val]
          have h1 : (-1 : ZMod n) ≠ (rowLeader lam α : ZMod n) :=
            fun h ↦ rowLeader_ne_neg_one hn5 hlam α (Units.ext h.symm)
          have h2 : (-1 : ZMod n) ≠ (rowLeader lam α : ZMod n)⁻¹ := fun h ↦ by
            have hunit : (rowLeader lam α)⁻¹ = -1 :=
              Units.ext ((Units.val_inv_eq_inv_val _).trans h.symm)
            have heq : rowLeader lam α = -1 := by
              calc rowLeader lam α = ((rowLeader lam α)⁻¹)⁻¹ := (inv_inv _).symm
                _ = (-1 : (ZMod n)ˣ)⁻¹ := by rw [hunit]
                _ = -1 := inv_neg_one
            exact rowLeader_ne_neg_one hn5 hlam α heq
          rw [ite_eq_right h1, ite_eq_right h2]
        simp only [hzero, mul_zero, Finset.sum_const_zero]
        have hzu_neg : zu = -yu := by
          calc zu = r * yu := by simp [r]
            _ = (-1) * yu := by rw [hrneg]
            _ = -yu := neg_one_mul yu
        have hpow_eq : ω ^ dlogZMod hlam z hz = ω ^ dlogZMod hlam y hy := by
          rw [dlogZMod_def, dlogZMod_def]
          exact (congrArg (fun u ↦ ω ^ dlog hlam u) hzu_neg).trans
            (primRootComplex_pow_dlog_neg_eq hn5 hlam hk_dvd yu)
        rw [hpow_eq, sub_self]
      · obtain ⟨α₃, hα₃, _⟩ := exists_rowLeader_of_unit hn5 hlam hr1 hrneg
        rw [Finset.sum_eq_single α₃]
        · rw [leftKernelVec_apply, blockTerm3Eval_eq, dite_eq_right_of_eq_false (eq_false hy)]
          rcases hα₃ with hrx | hrxinv
          · have hzy_eq : z * y⁻¹ = (rowLeader lam α₃ : ZMod n) :=
              hr_val.symm.trans (congrArg Units.val hrx)
            have hzu_mul : zu = rowLeader lam α₃ * yu := by
              calc zu = r * yu := by simp [r]
                _ = rowLeader lam α₃ * yu := by rw [hrx]
            have hpow_z : ω ^ dlogZMod hlam z hz =
                ω ^ dlog hlam (rowLeader lam α₃) * ω ^ dlogZMod hlam y hy := by
              rw [dlogZMod_def, dlogZMod_def]
              rw [show Units.mk0 z hz = zu from rfl, show Units.mk0 y hy = yu from rfl,
                hzu_mul, dlog_mul hlam, primRootComplex_pow_mod_sub_one hn5 hk_dvd, pow_add]
            rw [ite_eq_left hzy_eq, hpow_z]
            ring
          · have hzy_eq : z * y⁻¹ = (rowLeader lam α₃ : ZMod n)⁻¹ :=
              hr_val.symm.trans ((congrArg Units.val hrxinv).trans (Units.val_inv_eq_inv_val _))
            have hne : z * y⁻¹ ≠ (rowLeader lam α₃ : ZMod n) := by
              rw [hzy_eq]
              exact fun h ↦ rowLeader_ne_inv hn5 hlam α₃ α₃
                (Units.ext (h.symm.trans (Units.val_inv_eq_inv_val _).symm))
            have hyu_mul : yu = rowLeader lam α₃ * zu := by
              calc yu = r⁻¹ * zu := by simp [r]
                _ = ((rowLeader lam α₃)⁻¹)⁻¹ * zu := by rw [hrxinv]
                _ = rowLeader lam α₃ * zu := by rw [inv_inv]
            have hpow_y : ω ^ dlogZMod hlam y hy =
                ω ^ dlog hlam (rowLeader lam α₃) * ω ^ dlogZMod hlam z hz := by
              rw [dlogZMod_def, dlogZMod_def]
              rw [show Units.mk0 y hy = yu from rfl, show Units.mk0 z hz = zu from rfl,
                hyu_mul, dlog_mul hlam, primRootComplex_pow_mod_sub_one hn5 hk_dvd, pow_add]
            rw [ite_eq_right hne, ite_eq_left hzy_eq, hpow_y]
            ring
        · intro α _ hne
          rw [blockTerm3Eval_eq, dite_eq_right_of_eq_false (eq_false hy)]
          have h1 : z * y⁻¹ ≠ (rowLeader lam α : ZMod n) := fun h ↦ by
            have heq : r = rowLeader lam α := Units.ext (hr_val.trans h)
            rcases hα₃ with h' | h'
            · exact hne (rowLeader_injective hlam (h'.symm.trans heq)).symm
            · exact rowLeader_ne_inv hn5 hlam α α₃ (heq.symm.trans h')
          have h2 : z * y⁻¹ ≠ (rowLeader lam α : ZMod n)⁻¹ := fun h ↦ by
            have heq : r = (rowLeader lam α)⁻¹ :=
              Units.ext (hr_val.trans (h.trans (Units.val_inv_eq_inv_val _).symm))
            rcases hα₃ with h' | h'
            · exact rowLeader_ne_inv hn5 hlam α₃ α (h'.symm.trans heq)
            · exact hne (inv_injective (h'.symm.trans heq) |> rowLeader_injective hlam).symm
          rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ α₃) hmem

/-- **Left-kernel identity (Equation (5.3))**: if
`k ∣ gcd((n - 1)/o(c), (n - 1)/2)`, then
`leftKernelVec hlam k ᵥ* reducedSEval ... (Matrix.primRootComplex k) = 0`. -/
theorem vecMul_reducedSEval_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {k : ℕ}
    (hk : k ∣ Nat.gcd ((n - 1) / orderOf (Units.mk0 c hc0)) ((n - 1) / 2)) :
    leftKernelVec hlam k ᵥ*
        reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k) = 0 := by
  have hk_half : k ∣ (n - 1) / 2 := dvd_half_of_dvd_gcd_div_orderOf hk
  have hk_neg_c : k ∣ dlog hlam (-Units.mk0 c hc0) :=
    dvd_dlog_neg_of_dvd_gcd_div_orderOf (by omega) hlam hk
  ext β
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  simp_rw [reducedSEval_eq_sum_three, mul_add, Finset.sum_add_distrib]
  obtain ⟨h1, h2, h3⟩ := lemma_different_cases_are_equal hn5 hc0 hc_neg1 hc_neg2 hlam hk_half β
  rw [h1, h2, h3]
  by_cases hy : colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β = 0
  · rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy),
      zero_add, add_zero]
    have hlast : (β : ℕ) + 1 = (n - 3) / 2 :=
      (colLeader_eq_zero_iff hn5 hc0 hc_neg1 hc_neg2 hlam β).mp hy
    have hz_eq : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = -c⁻¹ :=
      colLeaderZ_last hn5 hc0 hc_neg1 hc_neg2 hlam hlast
    have hz_unit : Units.mk0 (colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β)
        (colLeaderZ_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam β) = (-Units.mk0 c hc0)⁻¹ := by
      ext
      simp only [Units.val_mk0, hz_eq, Units.val_inv_eq_inv_val]
      change -c⁻¹ = (-(c : ZMod n))⁻¹
      rw [inv_neg]
    rw [dlogZMod_def, hz_unit, ← primRootComplex_neg_dlog_eq hn5 hlam hk_half]
    rcases hk_neg_c with ⟨m, hm⟩
    have hpow : Matrix.primRootComplex k ^ (-(dlog hlam (-Units.mk0 c hc0) : ℤ)) = 1 := by
      have hexp : -(dlog hlam (-Units.mk0 c hc0) : ℤ) = (k : ℤ) * (-(m : ℤ)) := by
        rw [hm]; push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, Matrix.primRootComplex_pow_self, one_zpow]
    rw [hpow, sub_self]
  · rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hy)]
    ring

/-- **Theorem 5.3 (lines 845–853)**:
for a prime `n` and `c ∉ {0, 1, -1, -2}` in `ZMod n`, `X_{2, n, c}` is non-acyclic (neither a
`2`-hypertree nor a `2`-hyperpath) whenever:
- `n ≡ 1 (mod 4)` and `c` is not primitive (`orderOf c ≠ n - 1`), or
- `n ≡ 3 (mod 4)` and `o(c) ∉ {n - 1, (n - 1) / 2}`. -/
theorem singularity_property_T {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    (hcase : (n % 4 = 1 ∧ orderOf c ≠ n - 1) ∨
      (n % 4 = 3 ∧ orderOf c ≠ n - 1 ∧ orderOf c ≠ (n - 1) / 2)) :
    ¬ (hyperpathComplex 2 n c).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 n c).IsHyperpath 2 := by
  have hn5 : 5 ≤ n := odd_prime_five_le hc0 hc1 hc_neg1 hc_neg2
  obtain ⟨lam, hlam⟩ := exists_generator_zmod_units (n := n)
  let cu : (ZMod n)ˣ := Units.mk0 c hc0
  have hord_cu : orderOf cu = orderOf c := by
    rw [← orderOf_units, Units.val_mk0]
  have hcase_cu : (n % 4 = 1 ∧ orderOf cu ≠ n - 1) ∨
      (n % 4 = 3 ∧ orderOf cu ≠ n - 1 ∧ orderOf cu ≠ (n - 1) / 2) := by
    rwa [hord_cu]
  have hgcd_gt : 1 < Nat.gcd ((n - 1) / orderOf cu) ((n - 1) / 2) :=
    (one_lt_gcd_div_orderOf_half_iff (by omega) cu).mpr hcase_cu
  set k := Nat.gcd ((n - 1) / orderOf cu) ((n - 1) / 2)
  have hk_dvd_half : k ∣ (n - 1) / 2 := Nat.gcd_dvd_right _ _
  have hk_dvd_n1 : k ∣ n - 1 :=
    hk_dvd_half.trans ⟨2, by rw [mul_comm]; exact (two_mul_half_sub_one hn5).symm⟩
  have hk_mem : k ∈ (n - 1).divisors := Nat.mem_divisors.mpr ⟨hk_dvd_n1, by omega⟩
  have hvecMul : leftKernelVec hlam k ᵥ*
      reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k) = 0 :=
    vecMul_reducedSEval_eq_zero hn5 hc0 hc_neg1 hc_neg2 hlam (dvd_refl k)
  have hne0 : leftKernelVec hlam k ≠ 0 := leftKernelVec_ne_zero hn5 hlam hgcd_gt
  have hdet0 :
      (reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k)).det = 0 := by
    rw [← Matrix.det_transpose]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨leftKernelVec hlam k, hne0, ?_⟩
    rw [Matrix.mulVec_transpose]
    exact hvecMul
  exact not_isHypertree_two_of_det_reducedSEval_eq_zero hn5 hc0 hc1 hc_neg1 hc_neg2 hlam
    hk_mem hdet0

/-- Joint intended-domain non-vacuity witness for `singularity_property_T` (`n ≡ 1 (mod 4)`):
the running example `X_{2, 13, 5}` is neither a `2`-hypertree nor a `2`-hyperpath. -/
theorem nonAcyclic_runningExample13 :
    ¬ (hyperpathComplex 2 13 5).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 13 5).IsHyperpath 2 := by
  have hord : orderOf (5 : ZMod 13) = 4 := by
    have h := orderOf_unitFive13
    rwa [← orderOf_units, val_unitFive13] at h
  exact singularity_property_T (by decide) (by decide) (by decide) (by decide)
    (Or.inl ⟨by decide, by rw [hord]; decide⟩)

/-- Joint intended-domain non-vacuity witness for `singularity_property_T` (`n ≡ 3 (mod 4)`):
for `n = 31` (`31 ≡ 3 mod 4`) and `c = 2` (`o(2) = 5 ∉ {30, 15}`), `X_{2, 31, 2}` is neither a
`2`-hypertree nor a `2`-hyperpath. -/
theorem nonAcyclic_mod4_eq3_witness :
    ¬ (hyperpathComplex 2 31 2).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 31 2).IsHyperpath 2 := by
  have hord : orderOf (2 : ZMod 31) = 5 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
    interval_cases m <;> decide
  exact @singularity_property_T 31 ⟨by decide⟩ 2 (by decide) (by decide) (by decide) (by decide)
    (Or.inr ⟨by decide, by rw [hord]; decide, by rw [hord]; decide⟩)

end Section51

/-! ### 2. Running Example (`n = 13, c = 5`) in Section 5 & sign typo check (line 888) -/

section RunningExample51

/-- Running Example (`main_extended.tex:875–879`): explicit coordinates of `v_{13, 3}`. -/
theorem vec_runningExample13_omega3 :
    (fun α : Fin 5 ↦ leftKernelVec orderOf_unitTwo13 3 (α.cast (by decide))) =
      let w := Matrix.primRootComplex 3
      ![1 - w ^ 1, 1 - w ^ 2, 0, 1 - w ^ 1, 1 - w ^ 2] := by
  have hw3 : (Matrix.primRootComplex 3) ^ 3 = 1 := Matrix.primRootComplex_pow_self 3
  have hw4 : (Matrix.primRootComplex 3) ^ 4 = Matrix.primRootComplex 3 ^ 1 := by
    calc (Matrix.primRootComplex 3) ^ 4
        = (Matrix.primRootComplex 3) ^ 3 * Matrix.primRootComplex 3 := by ring
      _ = Matrix.primRootComplex 3 ^ 1 := by rw [hw3, one_mul, pow_one]
  have hw5 : (Matrix.primRootComplex 3) ^ 5 = (Matrix.primRootComplex 3) ^ 2 := by
    calc (Matrix.primRootComplex 3) ^ 5
        = (Matrix.primRootComplex 3) ^ 3 * (Matrix.primRootComplex 3) ^ 2 := by ring
      _ = (Matrix.primRootComplex 3) ^ 2 := by rw [hw3, one_mul]
  ext α
  fin_cases α
  · simp [leftKernelVec_apply, dlog_rowLeader]
  · simp [leftKernelVec_apply, dlog_rowLeader]
  · simp [leftKernelVec_apply, dlog_rowLeader, hw3]
  · simp [leftKernelVec_apply, dlog_rowLeader, hw4]
  · simp [leftKernelVec_apply, dlog_rowLeader, hw5]

/-- Running Example (`main_extended.tex:881–892`): `v_{13, 3} · \underline{S}_{13, 5}(ω_3) = 0`. -/
theorem vecMul_reducedSEval_runningExample13_eq_zero :
    leftKernelVec orderOf_unitTwo13 3 ᵥ*
        reducedSEval (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
          unitFive13_ne_neg_two orderOf_unitTwo13 (Matrix.primRootComplex 3) = 0 := by
  refine vecMul_reducedSEval_eq_zero (by decide) unitFive13_ne_zero unitFive13_ne_neg_one
    unitFive13_ne_neg_two orderOf_unitTwo13 ?_
  have hunit : Units.mk0 (unitFive13 : ZMod 13) unitFive13_ne_zero = unitFive13 := Units.ext rfl
  rw [hunit, orderOf_unitFive13]
  decide

/-- **Running Example matrix sign typo (`main_extended.tex:888`)**: at row `(1, 8)` (`α = 2`)
and column `(1, 0, 5)` (`β = 4`), `\underline{S}_{13, 5}(ω_3)` equals `+1` (matching `P^9` at
line 773 and `+1` at line 792), not `-1` as printed in line 888. -/
theorem erratum_runningExample13_entry_2_4 :
    reducedSEval (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 (Matrix.primRootComplex 3) ⟨2, by decide⟩ ⟨4, by decide⟩ = 1 ∧
      reducedSEval (by decide) unitFive13_ne_zero unitFive13_ne_neg_one unitFive13_ne_neg_two
        orderOf_unitTwo13 (Matrix.primRootComplex 3) ⟨2, by decide⟩ ⟨4, by decide⟩ ≠ -1 := by
  have h := reducedSEval_runningExample13_omega3 ⟨2, by decide⟩ ⟨4, by decide⟩
  simp only [Fin.cast_mk] at h
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

end RunningExample51

/-! ### 3. Excluded parameters `c ∈ {1, -1, -2}` are not `2`-hypertrees -/

section ExcludedParameters

/-- For every prime `n ≥ 5`, `X_{2, n, 1}` has `(n - 1).choose 2 / 3` (or fewer) `2`-faces, hence
is not a `2`-hypertree. -/
theorem not_isHypertree_two_of_c_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    ¬ (hyperpathComplex 2 n 1).IsHypertree 2 := by
  intro ht
  rw [AbstractSimplicialComplex.isHypertree_def] at ht
  have hcard := ht.2.2.2.1
  rw [ZMod.card] at hcard
  have hnot_dvd : ¬ n ∣ 2 + 1 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1 : (1 : ZMod n) ≠ -((2 : ℕ) : ZMod n) := by
    intro heq
    have h3 : ((3 : ℕ) : ZMod n) = 0 := by
      have hcast : ((3 : ℕ) : ZMod n) = (1 : ZMod n) + ((2 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [hcast]
      linear_combination heq
    exact hnot_dvd ((ZMod.natCast_eq_zero_iff 3 n).mp h3)
  have hmul := card_realizationCell_hyperpathComplex_one
    (d := 2) (by decide) h1
  rw [hcard] at hmul
  have hchoose_pos : 0 < (n - 1).choose 2 := Nat.choose_pos (by omega)
  omega

/-- For every prime `n ≥ 5`, `X_{2, n, -2}` has at least `n.choose 2 > (n - 1).choose 2`
`2`-faces, hence is not a `2`-hypertree. -/
theorem not_isHypertree_two_of_c_neg_two {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    ¬ (hyperpathComplex 2 n (-2)).IsHypertree 2 := by
  intro ht
  rw [AbstractSimplicialComplex.isHypertree_def] at ht
  have hcard := ht.2.2.2.1
  rw [ZMod.card] at hcard
  have hnot3 : (3 : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnot2 : (2 : ZMod n) ≠ 0 := two_zmod_ne_zero hn5
  let K := hyperpathComplex 2 n (-2)
  let pairs : Finset (ZMod n × ZMod n) :=
    (Finset.univ.product Finset.univ).filter (fun p ↦ p.1 < p.2)
  let f : ZMod n × ZMod n → Finset (ZMod n) :=
    fun p ↦ {p.1, p.2, (p.1 + p.2) * (2 : ZMod n)⁻¹}
  have hinj : Set.InjOn f (pairs : Set (ZMod n × ZMod n)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hfeq
    replace h₁ := (Finset.mem_filter.mp h₁).2
    replace h₂ := (Finset.mem_filter.mp h₂).2
    set z₁ := (a₁ + b₁) * (2 : ZMod n)⁻¹
    set z₂ := (a₂ + b₂) * (2 : ZMod n)⁻¹
    have hz1_ne : z₁ ≠ a₁ ∧ z₁ ≠ b₁ := by
      constructor
      · intro h
        have h2z : 2 * z₁ = a₁ + b₁ := by
          dsimp only [z₁]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
        have h' : 2 * a₁ = a₁ + b₁ := h ▸ h2z
        exact h₁.ne (by linear_combination h')
      · intro h
        have h2z : 2 * z₁ = a₁ + b₁ := by
          dsimp only [z₁]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
        have h' : 2 * b₁ = a₁ + b₁ := h ▸ h2z
        exact h₁.ne (by linear_combination -h')
    have hz2_ne : z₂ ≠ a₂ ∧ z₂ ≠ b₂ := by
      constructor
      · intro h
        have h2z : 2 * z₂ = a₂ + b₂ := by
          dsimp only [z₂]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
        have h' : 2 * a₂ = a₂ + b₂ := h ▸ h2z
        exact h₂.ne (by linear_combination h')
      · intro h
        have h2z : 2 * z₂ = a₂ + b₂ := by
          dsimp only [z₂]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
        have h' : 2 * b₂ = a₂ + b₂ := h ▸ h2z
        exact h₂.ne (by linear_combination -h')
    have hsum1 : (-2 - 1 : ZMod n) * z₁ + ∑ x ∈ f (a₁, b₁), x = 0 := by
      change (-2 - 1 : ZMod n) * z₁ + ∑ x ∈ ({a₁, b₁, z₁} : Finset (ZMod n)), x = 0
      rw [Finset.sum_insert (by simp [h₁.ne, hz1_ne.1.symm]),
        Finset.sum_pair hz1_ne.2.symm]
      have h2z : 2 * z₁ = a₁ + b₁ := by
        dsimp only [z₁]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
      have hrew : (-2 - 1 : ZMod n) * z₁ + (a₁ + (b₁ + z₁)) = -(2 * z₁) + (a₁ + b₁) := by ring
      rw [hrew, h2z]
      ring
    have hsum2 : (-2 - 1 : ZMod n) * z₂ + ∑ x ∈ f (a₁, b₁), x = 0 := by
      rw [hfeq]
      change (-2 - 1 : ZMod n) * z₂ + ∑ x ∈ ({a₂, b₂, z₂} : Finset (ZMod n)), x = 0
      rw [Finset.sum_insert (by simp [h₂.ne, hz2_ne.1.symm]),
        Finset.sum_pair hz2_ne.2.symm]
      have h2z : 2 * z₂ = a₂ + b₂ := by
        dsimp only [z₂]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
      have hrew : (-2 - 1 : ZMod n) * z₂ + (a₂ + (b₂ + z₂)) = -(2 * z₂) + (a₂ + b₂) := by ring
      rw [hrew, h2z]
      ring
    have hc_ne1 : (-2 : ZMod n) ≠ 1 := by
      intro heq
      exact hnot3 (by linear_combination -heq)
    have hz_eq : z₁ = z₂ :=
      unique_special_vertex_of_ne_one hc_ne1 hsum1 hsum2
    have hpair_eq : ({a₁, b₁} : Finset (ZMod n)) = {a₂, b₂} := by
      have he := congrArg (fun s : Finset (ZMod n) ↦ s.erase z₁) hfeq
      have he1 : ({a₁, b₁, z₁} : Finset (ZMod n)).erase z₁ = {a₁, b₁} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by
            rintro ⟨hne, rfl | rfl | rfl⟩
            exacts [Or.inl rfl, Or.inr rfl, False.elim (hne rfl)],
          by rintro (rfl | rfl); exacts [⟨hz1_ne.1.symm, Or.inl rfl⟩,
            ⟨hz1_ne.2.symm, Or.inr (Or.inl rfl)⟩]⟩
      have he2 : ({a₂, b₂, z₂} : Finset (ZMod n)).erase z₂ = {a₂, b₂} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by
            rintro ⟨hne, rfl | rfl | rfl⟩
            exacts [Or.inl rfl, Or.inr rfl, False.elim (hne rfl)],
          by rintro (rfl | rfl); exacts [⟨hz2_ne.1.symm, Or.inl rfl⟩,
            ⟨hz2_ne.2.symm, Or.inr (Or.inl rfl)⟩]⟩
      change ({a₁, b₁, z₁} : Finset (ZMod n)).erase z₁ =
          ({a₂, b₂, z₂} : Finset (ZMod n)).erase z₁ at he
      rw [he1, hz_eq, he2] at he
      exact he
    have ha1_mem : a₁ ∈ ({a₂, b₂} : Finset (ZMod n)) := hpair_eq ▸ by simp
    have hb1_mem : b₁ ∈ ({a₂, b₂} : Finset (ZMod n)) := hpair_eq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_mem hb1_mem
    rcases ha1_mem with rfl | rfl <;> rcases hb1_mem with rfl | rfl
    · exact False.elim (h₁.ne rfl)
    · rfl
    · exact False.elim (lt_asymm h₁ h₂)
    · exact False.elim (h₁.ne rfl)
  let g : {p // p ∈ pairs} → K.RealizationCell 2 := fun ⟨p, hp⟩ ↦ by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    set z := (p.1 + p.2) * (2 : ZMod n)⁻¹
    have h2z : 2 * z = p.1 + p.2 := by
      dsimp only [z]; rw [mul_comm _ (2⁻¹), ← mul_assoc, mul_inv_cancel₀ hnot2, one_mul]
    have hzp1 : z ≠ p.1 := fun h ↦ hlt.ne (by
      have h' : 2 * p.1 = p.1 + p.2 := h ▸ h2z
      linear_combination h')
    have hzp2 : z ≠ p.2 := fun h ↦ hlt.ne (by
      have h' : 2 * p.2 = p.1 + p.2 := h ▸ h2z
      linear_combination -h')
    have hcard_f : (f p).card = 3 := by
      change ({p.1, p.2, z} : Finset (ZMod n)).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hlt.ne, hzp1.symm]), Finset.card_pair hzp2.symm]
    have hlin : IsLinearHyperpathFace (-2) (f p) :=
      (isLinearHyperpathFace_three_iff hlt.ne hzp1.symm hzp2.symm).mpr
        (Or.inr (Or.inr (by linear_combination -h2z)))
    exact ⟨⟨f p, (mem_hyperpathComplex_iff_of_card_eq (by omega)
      hcard_f).mpr hlin⟩, hcard_f⟩
  have hg_inj : Function.Injective g := fun a b h ↦ by
    have hs : f a.1 = f b.1 :=
      congrArg (fun σ : K.RealizationCell 2 ↦ σ.1.1) h
    exact Subtype.ext (hinj a.2 b.2 hs)
  have hle_card : Fintype.card {p // p ∈ pairs} ≤ Fintype.card (K.RealizationCell 2) :=
    Fintype.card_le_of_injective g hg_inj
  have hpairs_card : pairs.card = n.choose 2 := by
    have he : {p // p ∈ pairs} ≃ {s : Finset (ZMod n) // s ∈ Finset.univ.powersetCard 2} :=
      { toFun := fun ⟨p, hp⟩ ↦
          have hlt := (Finset.mem_filter.mp hp).2
          ⟨{p.1, p.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩⟩
        invFun := fun ⟨s, hs⟩ ↦
          have hcard2 := (Finset.mem_powersetCard.mp hs).2
          let a := s.min' (Finset.card_pos.mp (by omega))
          let b := (s.erase a).min' (Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hcard2]; omega))
          have ha : a ∈ s := Finset.min'_mem _ _
          have hb_er : b ∈ s.erase a := Finset.min'_mem _ _
          have hb : b ∈ s := Finset.erase_subset a s hb_er
          have hab_ne : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
          have hab_lt : a < b := lt_of_le_of_ne (Finset.min'_le s b hb) hab_ne
          ⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab_lt⟩⟩
        left_inv := fun ⟨⟨p1, p2⟩, hp⟩ ↦ by
          have hlt : p1 < p2 := (Finset.mem_filter.mp hp).2
          have hmin1 : ({p1, p2} : Finset (ZMod n)).min' (by simp) = p1 := by
            apply le_antisymm (Finset.min'_le _ _ (by simp))
            refine Finset.le_min' _ _ _ fun y hy ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact le_rfl; exact hlt.le]
          have her : ({p1, p2} : Finset (ZMod n)).erase p1 = {p2} := by
            ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨h, rfl | rfl⟩; exacts [False.elim (h rfl), rfl],
              by rintro rfl; exact ⟨hlt.ne', Or.inr rfl⟩⟩
          apply Subtype.ext; ext <;> simp [hmin1, her]
        right_inv := fun ⟨s, hs⟩ ↦ by
          have hcard2 := (Finset.mem_powersetCard.mp hs).2
          let a := s.min' (Finset.card_pos.mp (by omega))
          let b := (s.erase a).min' (Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hcard2]; omega))
          have ha : a ∈ s := Finset.min'_mem _ _
          have hb_er : b ∈ s.erase a := Finset.min'_mem _ _
          have hb : b ∈ s := Finset.erase_subset a s hb_er
          have hab_ne : a ≠ b := (Finset.mem_erase.mp hb_er).1.symm
          apply Subtype.ext
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair hab_ne, hcard2] }
    rw [← Fintype.card_coe pairs, Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, ZMod.card]
  rw [Fintype.card_coe, hpairs_card, ← Nat.card_eq_fintype_card, hcard] at hle_card
  have hgt : (n - 1).choose 2 < n.choose 2 := by
    have hlt_n : 0 < (n - 1).choose 1 := by rw [Nat.choose_one_right]; omega
    have hc : n = (n - 1) + 1 := by omega
    rw [hc, Nat.choose_succ_succ]
    exact lt_add_of_pos_left _ hlt_n
  omega

/-- For every prime `n ≥ 5`, `X_{2, n, -1}` has nontrivial `H_1(X_{2, n, -1}; ℚ)` (witnessed by
the star `1`-cocycle `1_{{0, 1}} + 1_{{0, -1}}`), hence is not a `2`-hypertree. -/
theorem not_isHypertree_two_of_c_neg_one {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    ¬ (hyperpathComplex 2 n (-1)).IsHypertree 2 := by
  classical
  intro htree
  let K := hyperpathComplex 2 n (-1)
  have hfull := (K.isHypertree_iff_full_acyclic (by omega)).mp htree
  have hb1 : K.bettiNumber ℚ 1 = 0 := hfull.2.2.2.2 1 (le_refl 1)
  have hskel : K.HasFullSkeleton 1 :=
    hasFullSkeleton_hyperpathComplex (by omega) (-1)
  let φ : TauCeti.OrderedSimplicialChain K ℚ 1 →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ (fun τ : K.RealizationCell 1 ↦
      if τ.1.1 = ({0, 1} : Finset (ZMod n)) ∨ τ.1.1 = ({0, -1} : Finset (ZMod n))
      then (1 : ℚ) else 0)
  have hφ_bd : ∀ σ : K.RealizationCell 2,
      φ (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 1 (Finsupp.single σ 1)) = 0 := by
    intro σ
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three, map_add, map_add,
      map_smul, map_smul, map_smul]
    simp only [φ, Finsupp.linearCombination_single, smul_eq_mul]
    by_cases h0 : (0 : ZMod n) ∈ σ.1.1
    · obtain ⟨z, hz_mem, hz_eq⟩ :=
        isLinearHyperpathFace_of_realizationCell (by omega) σ
      have hcard_er : (σ.1.1.erase 0).card = 2 := by
        rw [Finset.card_erase_of_mem h0, σ.2]
      obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hcard_er
      have hσ_eq : σ.1.1 = {0, a, b} := by
        rw [← Finset.insert_erase h0, her_eq]
      have ha0 : a ≠ 0 := fun h ↦ by
        have hm : a ∈ σ.1.1.erase 0 := her_eq ▸ Finset.mem_insert_self a {b}
        exact (Finset.mem_erase.mp hm).1 h
      have hb0 : b ≠ 0 := fun h ↦ by
        have hm : b ∈ σ.1.1.erase 0 :=
          her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        exact (Finset.mem_erase.mp hm).1 h
      have hsum_σ : ∑ x ∈ σ.1.1, x = a + b := by
        rw [hσ_eq, Finset.sum_insert (by simp [ha0.symm, hb0.symm]), Finset.sum_pair hab, zero_add]
      rw [hsum_σ] at hz_eq
      have hz_is_zero : z = 0 := by
        rw [hσ_eq] at hz_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl | rfl
        · rfl
        · exact False.elim (hab (by linear_combination -hz_eq))
        · exact False.elim (hab (by linear_combination hz_eq))
      subst hz_is_zero
      have hba : b = -a := by linear_combination hz_eq
      subst hba
      have hv0_eq : σ.vertexEmbedding 0 = 0 := by
        have h0le : (0 : ZMod n) ≤ σ.vertexEmbedding 0 := by
          rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _
        have hle0 : σ.vertexEmbedding 0 ≤ 0 := by
          have hmem_inv : ∃ j : Fin 3, σ.vertexEmbedding j = 0 := by
            have := σ.image_vertexEmbedding
            rw [← this] at h0
            obtain ⟨j, -, hj⟩ :=
              @Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _ |>.mp h0
            exact ⟨j, hj⟩
          obtain ⟨j, hj⟩ := hmem_inv
          exact hj ▸ σ.strictMono_vertexEmbedding.monotone (Fin.zero_le j)
        exact le_antisymm hle0 h0le
      have hf0 : (0 : ZMod n) ∉ (σ.face 0).1.1 := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val, hv0_eq]
        exact @Finset.notMem_erase _ LinearOrder.toDecidableEq 0 _
      have h0_ite :
          ((σ.face 0).1.1 = ({0, 1} : Finset (ZMod n)) ∨
            (σ.face 0).1.1 = ({0, -1} : Finset (ZMod n))) → False := by
        rintro (h | h) <;> exact hf0 (h ▸ Finset.mem_insert_self 0 _)
      have hv1_ne0 : σ.vertexEmbedding 1 ≠ 0 := by
        rw [← hv0_eq]; exact (σ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)).ne'
      have hv2_ne0 : σ.vertexEmbedding 2 ≠ 0 := by
        rw [← hv0_eq]; exact (σ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 2)).ne'
      have hv12_ne : σ.vertexEmbedding 1 ≠ σ.vertexEmbedding 2 :=
        (σ.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)).ne
      have hv1_mem : σ.vertexEmbedding 1 = a ∨ σ.vertexEmbedding 1 = -a := by
        have hm := σ.vertexEmbedding_mem 1
        rw [hσ_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hv1_ne0
      have hv2_mem : σ.vertexEmbedding 2 = a ∨ σ.vertexEmbedding 2 = -a := by
        have hm := σ.vertexEmbedding_mem 2
        rw [hσ_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hv2_ne0
      have hv2_neg_v1 : σ.vertexEmbedding 2 = -σ.vertexEmbedding 1 := by
        rcases hv1_mem with h1 | h1 <;> rcases hv2_mem with h2 | h2
        · exact False.elim (hv12_ne (h1.trans h2.symm))
        · rw [h1, h2]
        · rw [h1, h2, neg_neg]
        · exact False.elim (hv12_ne (h1.trans h2.symm))
      have hf1 : (σ.face 1).1.1 = {0, σ.vertexEmbedding 2} := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val, hσ_eq]
        ext w
        rw [@Finset.mem_erase _ LinearOrder.toDecidableEq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · rcases hv1_mem with h1 | h1
            · exact False.elim (hw h1.symm)
            · exact Or.inr (hv2_neg_v1.trans (by rw [h1, neg_neg])).symm
          · rcases hv1_mem with h1 | h1
            · exact Or.inr (hv2_neg_v1.trans (by rw [h1])).symm
            · exact False.elim (hw h1.symm)
        · rintro (rfl | rfl)
          · exact ⟨hv1_ne0.symm, Or.inl rfl⟩
          · refine ⟨hv12_ne.symm, ?_⟩
            rcases hv2_mem with h2 | h2 <;> [exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h2)]
      have hf2 : (σ.face 2).1.1 = {0, σ.vertexEmbedding 1} := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val, hσ_eq]
        ext w
        rw [@Finset.mem_erase _ LinearOrder.toDecidableEq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · rcases hv2_mem with h2 | h2
            · exact False.elim (hw h2.symm)
            · exact Or.inr (by
                have hneg := congrArg Neg.neg hv2_neg_v1
                rw [neg_neg] at hneg
                rw [← hneg, h2, neg_neg])
          · rcases hv2_mem with h2 | h2
            · exact Or.inr (by
                have hneg := congrArg Neg.neg hv2_neg_v1
                rw [neg_neg] at hneg
                rw [← hneg, h2])
            · exact False.elim (hw h2.symm)
        · rintro (rfl | rfl)
          · exact ⟨hv2_ne0.symm, Or.inl rfl⟩
          · refine ⟨hv12_ne, ?_⟩
            rcases hv1_mem with h1 | h1 <;> [exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h1)]
      have h12_iff : ((σ.face 1).1.1 = ({0, 1} : Finset (ZMod n)) ∨
            (σ.face 1).1.1 = ({0, -1} : Finset (ZMod n))) ↔
          ((σ.face 2).1.1 = ({0, 1} : Finset (ZMod n)) ∨
            (σ.face 2).1.1 = ({0, -1} : Finset (ZMod n))) := by
        rw [hf1, hf2, hv2_neg_v1]
        have hpair_eq_iff : ∀ u v : ZMod n, u ≠ 0 → v ≠ 0 →
            (({0, u} : Finset (ZMod n)) = {0, v} ↔ u = v) := fun u v hu0 hv0 ↦ by
          constructor
          · intro h
            have hm : u ∈ ({0, v} : Finset (ZMod n)) := h ▸ by simp
            exact (Finset.mem_insert.mp hm).resolve_left hu0 |> Finset.mem_singleton.mp
          · rintro rfl; rfl
        have h1ne0 : (1 : ZMod n) ≠ 0 := one_ne_zero
        have hn1ne0 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        rw [hpair_eq_iff _ 1 (neg_ne_zero.mpr hv1_ne0) h1ne0,
          hpair_eq_iff _ (-1) (neg_ne_zero.mpr hv1_ne0) hn1ne0,
          hpair_eq_iff _ 1 hv1_ne0 h1ne0, hpair_eq_iff _ (-1) hv1_ne0 hn1ne0]
        constructor
        · rintro (h | h)
          · exact Or.inr (by linear_combination -h)
          · exact Or.inl (by linear_combination -h)
        · rintro (h | h)
          · exact Or.inr (by linear_combination -h)
          · exact Or.inl (by linear_combination -h)
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two]
      rw [ite_eq_right h0_ite, zero_add]
      by_cases h1c : (σ.face 1).1.1 = ({0, 1} : Finset (ZMod n)) ∨
          (σ.face 1).1.1 = ({0, -1} : Finset (ZMod n))
      · rw [ite_eq_left h1c, ite_eq_left (h12_iff.mp h1c)]; ring
      · rw [ite_eq_right h1c, ite_eq_right (fun h ↦ h1c (h12_iff.mpr h))]; ring
    · have hj_ne : ∀ j : Fin 3,
          ¬ ((σ.face j).1.1 = ({0, 1} : Finset (ZMod n)) ∨
            (σ.face j).1.1 = ({0, -1} : Finset (ZMod n))) := fun j ↦ by
        rintro (h | h) <;> exact h0 (σ.face_val_subset j (h ▸ Finset.mem_insert_self 0 _))
      rw [ite_eq_right (hj_ne 0), ite_eq_right (hj_ne 1), ite_eq_right (hj_ne 2)]
      simp
  have hrange_le : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 1) ≤
      LinearMap.ker φ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← w.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hφ_bd σ, smul_zero]
  have h01 : (0 : ZMod n) < 1 := by
    rw [zmod_lt_iff_val_lt, ZMod.val_zero, ← Nat.cast_one,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  have h12 : (1 : ZMod n) < 2 := by
    rw [zmod_lt_iff_val_lt, ← Nat.cast_one,
      show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from by norm_num,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  have h02 : (0 : ZMod n) < 2 := lt_trans h01 h12
  let e₀₁ : K.RealizationCell 1 :=
    ⟨⟨{0, 1}, hskel {0, 1} ⟨0, Finset.mem_insert_self _ _⟩
      (by rw [Finset.card_pair h01.ne])⟩, Finset.card_pair h01.ne⟩
  let e₀₂ : K.RealizationCell 1 :=
    ⟨⟨{0, 2}, hskel {0, 2} ⟨0, Finset.mem_insert_self _ _⟩
      (by rw [Finset.card_pair h02.ne])⟩, Finset.card_pair h02.ne⟩
  let e₁₂ : K.RealizationCell 1 :=
    ⟨⟨{1, 2}, hskel {1, 2} ⟨1, Finset.mem_insert_self _ _⟩
      (by rw [Finset.card_pair h12.ne])⟩, Finset.card_pair h12.ne⟩
  have hedge_bd : ∀ (e : K.RealizationCell 1) (u v : ZMod n),
      u < v → e.1.1 = {u, v} →
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0 (Finsupp.single e 1) =
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) 1 -
          Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) 1 := by
    intro e u v huv he
    have h01_lt : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
      e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
    have hv0_mem : e.vertexEmbedding 0 = u ∨ e.vertexEmbedding 0 = v := by
      have hm := e.vertexEmbedding_mem 0
      rw [he] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    have hv1_mem : e.vertexEmbedding 1 = u ∨ e.vertexEmbedding 1 = v := by
      have hm := e.vertexEmbedding_mem 1
      rw [he] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    have hv0 : e.vertexEmbedding 0 = u := by
      rcases hv0_mem with h0 | h0
      · exact h0
      · rcases hv1_mem with h1 | h1
        · exact False.elim (lt_asymm huv (h0 ▸ h1 ▸ h01_lt))
        · exact False.elim (h01_lt.ne (h0.trans h1.symm))
    have hv1 : e.vertexEmbedding 1 = v := by
      rcases hv1_mem with h1 | h1
      · exact False.elim (h01_lt.ne (hv0.trans h1.symm))
      · exact h1
    have hf0 : e.face 0 = AbstractSimplicialComplex.RealizationCell.vertex K v := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val, he, hv0,
        AbstractSimplicialComplex.RealizationCell.vertex_val]
      ext w
      rw [@Finset.mem_erase _ LinearOrder.toDecidableEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hw, rfl | rfl⟩; exacts [False.elim (hw rfl), rfl],
        by rintro rfl; exact ⟨huv.ne', Or.inr rfl⟩⟩
    have hf1 : e.face 1 = AbstractSimplicialComplex.RealizationCell.vertex K u := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val, he, hv1,
        AbstractSimplicialComplex.RealizationCell.vertex_val]
      ext w
      rw [@Finset.mem_erase _ LinearOrder.toDecidableEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hw, rfl | rfl⟩; exacts [rfl, False.elim (hw rfl)],
        by rintro rfl; exact ⟨huv.ne, Or.inl rfl⟩⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]
  let z : TauCeti.OrderedSimplicialChain K ℚ 1 :=
    Finsupp.single e₁₂ 1 - Finsupp.single e₀₂ 1 + Finsupp.single e₀₁ 1
  have hz_ker : z ∈ LinearMap.ker (K.orderedOutBoundary ℚ 1) := by
    rw [LinearMap.mem_ker]
    change TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0 z = 0
    simp only [z, map_add, map_sub, hedge_bd e₁₂ 1 2 h12 rfl, hedge_bd e₀₂ 0 2 h02 rfl,
      hedge_bd e₀₁ 0 1 h01 rfl]
    abel
  have h2_ne_neg1 : (2 : ZMod n) ≠ -1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
    have hdvd := (ZMod.natCast_eq_zero_iff 3 n).mp h3
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h02_ne : ¬ (e₀₂.1.1 = ({0, 1} : Finset (ZMod n)) ∨
      e₀₂.1.1 = ({0, -1} : Finset (ZMod n))) := by
    change ¬ (({0, 2} : Finset (ZMod n)) = {0, 1} ∨ ({0, 2} : Finset (ZMod n)) = {0, -1})
    rintro (h | h)
    · have hm : (2 : ZMod n) ∈ ({0, 1} : Finset (ZMod n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact h02.ne' (hm.resolve_right h12.ne')
    · have hm : (2 : ZMod n) ∈ ({0, -1} : Finset (ZMod n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact h02.ne' (hm.resolve_right h2_ne_neg1)
  have h12_ne : ¬ (e₁₂.1.1 = ({0, 1} : Finset (ZMod n)) ∨
      e₁₂.1.1 = ({0, -1} : Finset (ZMod n))) := by
    change ¬ (({1, 2} : Finset (ZMod n)) = {0, 1} ∨ ({1, 2} : Finset (ZMod n)) = {0, -1})
    rintro (h | h) <;>
      · have hm : (0 : ZMod n) ∈ ({1, 2} : Finset (ZMod n)) := h.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h0 | h0
        · exact h01.ne h0
        · exact h02.ne h0
  have hz_φ : φ z = 1 := by
    simp only [z, map_add, map_sub, φ, Finsupp.linearCombination_single, smul_eq_mul]
    rw [ite_eq_right h12_ne, ite_eq_right h02_ne, ite_eq_left (Or.inl rfl)]
    norm_num
  let ψ : K.SimplicialHomology ℚ 1 →ₗ[ℚ] ℚ :=
    Submodule.liftQ _ (φ.comp (LinearMap.ker (K.orderedOutBoundary ℚ 1)).subtype) (by
      rintro ⟨x, _⟩ hx
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
      exact LinearMap.mem_ker.mp (hrange_le hx))
  have hψ_surj : Function.Surjective ψ := by
    intro a
    refine ⟨a • Submodule.Quotient.mk ⟨z, hz_ker⟩, ?_⟩
    rw [map_smul]
    change a * φ z = a
    rw [hz_φ, mul_one]
  have hle : Module.finrank ℚ ℚ ≤ Module.finrank ℚ (K.SimplicialHomology ℚ 1) :=
    LinearMap.finrank_le_finrank_of_surjective hψ_surj
  rw [Module.finrank_self, ← K.bettiNumber_def ℚ 1, hb1] at hle
  omega

end ExcludedParameters

end Papers.arxiv_2011_09936
