module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Barai, Anuradha S. Garge, "Trace and
   discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices",
   arXiv:2012.13855, https://arxiv.org/abs/2012.13855. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13855.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Errata Counterexamples (`arXiv:2012.13855`)

This module provides self-contained, compiling counterexamples under standard Lean axioms to four
unqualified claims in Rakesh Barai and Anuradha S. Garge, *Trace and discriminant criteria for a
matrix to be a sum of sixth and eighth powers of matrices*, `arXiv:2012.13855`:

* `Papers.arxiv_2012_13855.erratum_trace_criteria_23457_fin_one`: refutes Theorem
   (`main.tex:136-141`) at $n = 1$ for every $k \in \{2, 3, 4, 5, 7\}$.
* `Papers.arxiv_2012_13855.erratum_discr_criteria_23457_fin_one`: refutes Theorem
   (`main.tex:143-147`) at $n = 1$ for $k = 2, 4$ over $\mathbb{Z}$
  (the maximal order of $\mathbb{Q}$) and for $k = 3$ over $\mathbb{Z}[(1 + \sqrt{5})/2]$
  (discriminant $5$).
* `Papers.arxiv_2012_13855.erratum_sixth_pow_fin_two_converse`: refutes the converse of the
  first lemma of Section 3 (`main.tex:220-232`) via
  $M = \mathrm{diag}(2, 0) \in M_2(\mathbb{Z})$.
* `Papers.arxiv_2012_13855.erratum_discr_eight_fin_one`: refutes the Section 5 eighth-power
  discriminant theorem (`main.tex:473-476`) at $n = 1$ over $\mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2012_13855

open Matrix TauCeti.GlobalNumberFields

section Helpers

private lemma finOne_pow_apply {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) (k : ℕ) :
    (A ^ k) 0 0 = (A 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    simp [ih]

private lemma finOne_entry_nonneg_of_mem_powerSum_even {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} {M : Matrix (Fin 1) (Fin 1) R}
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin 1) R (2 * m)) :
    0 ≤ M 0 0 := by
  rw [Matrix.powerSumAddSubmonoid_def] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨A, rfl⟩
    rw [finOne_pow_apply, mul_comm, pow_mul]
    exact sq_nonneg ((A 0 0) ^ m)
  · simp
  · intro X Y _ _ hX hY
    simpa only [Matrix.add_apply] using add_nonneg hX hY

private lemma rat_coe_entry_nonneg_of_mem_powerSum_even {m : ℕ}
    {M : Matrix (Fin 1) (Fin 1) (maximalNumberFieldOrder ℚ).toSubalgebra}
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin 1)
      (maximalNumberFieldOrder ℚ).toSubalgebra (2 * m)) :
    (0 : ℚ) ≤ ((M 0 0 : (maximalNumberFieldOrder ℚ).toSubalgebra) : ℚ) := by
  rw [Matrix.powerSumAddSubmonoid_def] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨A, rfl⟩
    rw [finOne_pow_apply]
    push_cast
    rw [mul_comm, pow_mul]
    exact sq_nonneg (((A 0 0 : (maximalNumberFieldOrder ℚ).toSubalgebra) : ℚ) ^ m)
  · simp
  · intro X Y _ _ hX hY
    rw [Matrix.add_apply, Subalgebra.coe_add]
    exact add_nonneg hX hY

private lemma quadraticAlgebra_zmod2_cube_im (z : QuadraticAlgebra (ZMod 2) 1 1) :
    (z ^ 3).im = 0 := by
  rcases z with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma finOne_quadZMod2_im_zero_of_mem_powerSum_three
    {M : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra (ZMod 2) 1 1)}
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin 1) (QuadraticAlgebra (ZMod 2) 1 1) 3) :
    (M 0 0).im = 0 := by
  rw [Matrix.powerSumAddSubmonoid_def] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨A, rfl⟩
    rw [finOne_pow_apply]
    exact quadraticAlgebra_zmod2_cube_im (A 0 0)
  · simp
  · intro X Y _ _ hX hY
    simp [Matrix.add_apply, hX, hY]

private lemma not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  have hcases : r ≤ -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
  rcases hcases with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith

private lemma discr_maximalNumberFieldOrder_rat :
    (maximalNumberFieldOrder ℚ).discr = 1 := by
  rw [NumberFieldOrder.discr_maximal, Rat.numberField_discr]

private lemma finOne_galoisField_two_four_pow_four_eq_self
    {M : Matrix (Fin 1) (Fin 1) (GaloisField 2 4)}
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin 1) (GaloisField 2 4) 5) :
    (M 0 0) ^ 4 = M 0 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 4) (by norm_num)]
    norm_num
  have hchar : CharP (GaloisField 2 4) 2 := inferInstance
  rw [Matrix.powerSumAddSubmonoid_def] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨A, rfl⟩
    rw [finOne_pow_apply]
    have hpow16 : (A 0 0) ^ 16 = A 0 0 := by
      simpa [hcard] using FiniteField.pow_card (A 0 0)
    calc
      ((A 0 0) ^ 5) ^ 4 = (A 0 0) ^ 16 * (A 0 0) ^ 4 := by ring
      _ = A 0 0 * (A 0 0) ^ 4 := by rw [hpow16]
      _ = (A 0 0) ^ 5 := by ring
  · simp
  · intro X Y _ _ hX hY
    simp only [Matrix.add_apply]
    have hadd : (X 0 0 + Y 0 0) ^ (2 ^ 2) = (X 0 0) ^ (2 ^ 2) + (Y 0 0) ^ (2 ^ 2) :=
      add_pow_char_pow (R := GaloisField 2 4) (p := 2) (n := 2) (x := X 0 0) (y := Y 0 0)
    norm_num at hadd
    rw [hadd, hX, hY]

private lemma exists_galoisField_two_four_pow_four_ne :
    ∃ α : GaloisField 2 4, α ^ 4 ≠ α := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  by_contra h
  push Not at h
  let f : Polynomial (GaloisField 2 4) := Polynomial.X ^ 4 - Polynomial.X
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hcoeff : f.coeff 4 = 0 := by rw [hf0, Polynomial.coeff_zero]
    simp [f, Polynomial.coeff_X] at hcoeff
  have hsub : (Finset.univ : Finset (GaloisField 2 4)) ⊆ f.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, h x]
  have hcard16 : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 4) (by norm_num)]
    norm_num
  have hdeg : f.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [Polynomial.natDegree_X]
  have hle : Fintype.card (GaloisField 2 4) ≤ 4 := by
    calc
      Fintype.card (GaloisField 2 4) = (Finset.univ : Finset (GaloisField 2 4)).card := rfl
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ 4 := hdeg
  omega

private lemma finOne_galoisField_two_three_sq_eq_self
    {M : Matrix (Fin 1) (Fin 1) (GaloisField 2 3)}
    (hM : M ∈ Matrix.powerSumAddSubmonoid (Fin 1) (GaloisField 2 3) 7) :
    (M 0 0) ^ 2 = M 0 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 3) (by norm_num)]
    norm_num
  have hchar : CharP (GaloisField 2 3) 2 := inferInstance
  rw [Matrix.powerSumAddSubmonoid_def] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨A, rfl⟩
    rw [finOne_pow_apply]
    have hpow8 : (A 0 0) ^ 8 = A 0 0 := by
      simpa [hcard] using FiniteField.pow_card (A 0 0)
    calc
      ((A 0 0) ^ 7) ^ 2 = (A 0 0) ^ 8 * (A 0 0) ^ 6 := by ring
      _ = A 0 0 * (A 0 0) ^ 6 := by rw [hpow8]
      _ = (A 0 0) ^ 7 := by ring
  · simp
  · intro X Y _ _ hX hY
    simp only [Matrix.add_apply]
    have hadd : (X 0 0 + Y 0 0) ^ (2 ^ 1) = (X 0 0) ^ (2 ^ 1) + (Y 0 0) ^ (2 ^ 1) :=
      add_pow_char_pow (R := GaloisField 2 3) (p := 2) (n := 1) (x := X 0 0) (y := Y 0 0)
    norm_num at hadd
    rw [hadd, hX, hY]

private lemma exists_galoisField_two_three_sq_ne :
    ∃ α : GaloisField 2 3, α ^ 2 ≠ α := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (GaloisField 2 3)) ⊆ ({0, 1} : Finset (GaloisField 2 3)) := by
    intro x _
    have hx : x * (x - 1) = 0 := by
      calc
        x * (x - 1) = x ^ 2 - x := by ring
        _ = 0 := sub_eq_zero.mpr (h x)
    rcases mul_eq_zero.mp hx with rfl | hx1
    · simp
    · simp [sub_eq_zero.mp hx1]
  have hcard8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 3) (by norm_num)]
    norm_num
  have hle : Fintype.card (GaloisField 2 3) ≤ 2 := by
    calc
      Fintype.card (GaloisField 2 3) = (Finset.univ : Finset (GaloisField 2 3)).card := rfl
      _ ≤ ({0, 1} : Finset (GaloisField 2 3)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

end Helpers

/-- **Erratum counterexample for the `k ∈ {2, 3, 4, 5, 7}` trace criteria at `n = 1`**: without
`2 ≤ n`, the stated trace conditions fail to imply that a
`1 × 1` matrix is a sum of `k`-th powers for every `k ∈ {2, 3, 4, 5, 7}`:
- `k = 2, 4`: `M = ![![-1]]` over `ℤ`;
- `k = 3`: `M = ![![QuadraticAlgebra.omega]]` over `QuadraticAlgebra (ZMod 2) 1 1` (`𝔽₄`);
- `k = 5`: an element of `GaloisField 2 4` (`𝔽₁₆`) outside `𝔽₄`;
- `k = 7`: an element of `GaloisField 2 3` (`𝔽₈`) outside `𝔽₂`. -/
theorem erratum_trace_criteria_23457_fin_one :
    (let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![-1]];
      (∃ x b : ℤ, M.trace = x ^ 2 + 2 * b) ∧
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) ℤ 2) ∧
    (let M : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra (ZMod 2) 1 1) :=
        Matrix.of ![![QuadraticAlgebra.omega]];
      (∃ x b : QuadraticAlgebra (ZMod 2) 1 1, M.trace = x ^ 3 + 3 * b) ∧
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) (QuadraticAlgebra (ZMod 2) 1 1) 3) ∧
    (let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![-1]];
      (∃ x₀ x₁ x₂ : ℤ, M.trace = x₀ ^ 4 + 2 * x₁ ^ 2 + 4 * x₂) ∧
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) ℤ 4) ∧
    (∃ M : Matrix (Fin 1) (Fin 1) (GaloisField 2 4),
      (∃ x b : GaloisField 2 4, M.trace = x ^ 5 + 5 * b) ∧
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) (GaloisField 2 4) 5) ∧
    (∃ M : Matrix (Fin 1) (Fin 1) (GaloisField 2 3),
      (∃ x b : GaloisField 2 3, M.trace = x ^ 7 + 7 * b) ∧
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) (GaloisField 2 3) 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨⟨1, -1, by simp [Matrix.trace]⟩, ?_⟩
    intro hmem
    have hnonneg := finOne_entry_nonneg_of_mem_powerSum_even (m := 1) (by simpa using hmem)
    simp at hnonneg
  · dsimp only
    refine ⟨⟨0, QuadraticAlgebra.omega, ?_⟩, ?_⟩
    · have h3 : (3 : QuadraticAlgebra (ZMod 2) 1 1) = 1 := by decide
      simp [Matrix.trace, h3]
    · intro hmem
      have him := finOne_quadZMod2_im_zero_of_mem_powerSum_three hmem
      simp [QuadraticAlgebra.omega] at him
  · dsimp only
    refine ⟨⟨1, 1, -1, by simp [Matrix.trace]⟩, ?_⟩
    intro hmem
    have hnonneg := finOne_entry_nonneg_of_mem_powerSum_even (m := 2) (by simpa using hmem)
    simp at hnonneg
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨α, hα⟩ := exists_galoisField_two_four_pow_four_ne
    refine ⟨Matrix.of ![![α]], ⟨0, α, ?_⟩, ?_⟩
    · have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero (GaloisField 2 4) 2
      have h5 : (5 : GaloisField 2 4) = 1 := by
        calc
          (5 : GaloisField 2 4) = 2 * 2 + 1 := by norm_num
          _ = 1 := by rw [h2]; ring
      simp [Matrix.trace, h5]
    · intro hmem
      exact hα (by simpa using finOne_galoisField_two_four_pow_four_eq_self hmem)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨α, hα⟩ := exists_galoisField_two_three_sq_ne
    refine ⟨Matrix.of ![![α]], ⟨0, α, ?_⟩, ?_⟩
    · have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
      have h7 : (7 : GaloisField 2 3) = 1 := by
        calc
          (7 : GaloisField 2 3) = 3 * 2 + 1 := by norm_num
          _ = 1 := by rw [h2]; ring
      simp [Matrix.trace, h7]
    · intro hmem
      exact hα (by simpa using finOne_galoisField_two_three_sq_eq_self hmem)

/-- **Erratum counterexample for the `k ∈ {2, 3, 4, 5, 7}` discriminant criteria at `n = 1`**:
without `2 ≤ n`, coprimality with `O.discr` does not imply that every
`1 × 1` matrix over `O` is a sum of `k`-th powers:
- `k = 2, 4`: `O = maximalNumberFieldOrder ℚ` (`discr = 1`) and `M = ![![-1]]`;
- `k = 3`: `O = ℤ[(1 + √5)/2]` in `ℚ(√5)` (`discr = 5`, coprime to `3`) and `M = ![![ω]]`, whose
  reduction modulo `2O` in `QuadraticAlgebra (ZMod 2) 1 1` has nonzero `.im` while every sum of
  cubes in `QuadraticAlgebra (ZMod 2) 1 1` has `.im = 0`. -/
theorem erratum_discr_criteria_23457_fin_one :
    (IsCoprime (2 : ℤ) (maximalNumberFieldOrder ℚ).discr ∧
      Matrix.of ![![(-1 : (maximalNumberFieldOrder ℚ).toSubalgebra)]] ∉
        Matrix.powerSumAddSubmonoid (Fin 1) (maximalNumberFieldOrder ℚ).toSubalgebra 2) ∧
    (IsCoprime (2 : ℤ) (maximalNumberFieldOrder ℚ).discr ∧
      Matrix.of ![![(-1 : (maximalNumberFieldOrder ℚ).toSubalgebra)]] ∉
        Matrix.powerSumAddSubmonoid (Fin 1) (maximalNumberFieldOrder ℚ).toSubalgebra 4) ∧
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (O : NumberFieldOrder K),
      IsCoprime (3 : ℤ) O.discr ∧
      ∃ M : Matrix (Fin 1) (Fin 1) O.toSubalgebra,
        M ∉ Matrix.powerSumAddSubmonoid (Fin 1) O.toSubalgebra 3) := by
  have hcop2 : IsCoprime (2 : ℤ) (maximalNumberFieldOrder ℚ).discr := by
    rw [discr_maximalNumberFieldOrder_rat]
    exact isCoprime_one_right
  refine ⟨⟨hcop2, ?_⟩, ⟨hcop2, ?_⟩, ?_⟩
  · intro hmem
    have hnonneg := rat_coe_entry_nonneg_of_mem_powerSum_even (m := 1) (by simpa using hmem)
    norm_num at hnonneg
  · intro hmem
    have hnonneg := rat_coe_entry_nonneg_of_mem_powerSum_even (m := 2) (by simpa using hmem)
    norm_num at hnonneg
  · have : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five_int⟩
    let h5 : (5 : ℤ) % 4 = 0 ∨ (5 : ℤ) % 4 = 1 := Or.inr (by decide)
    let O := TauCeti.QuadraticOrder.numberFieldOrder 5 h5
    refine ⟨QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0, inferInstance, inferInstance, O, ?_, ?_⟩
    · rw [show O.discr = 5 from TauCeti.QuadraticOrder.numberFieldOrder_discr 5 h5]
      exact ⟨2, -1, by norm_num⟩
    · let eSub : O.toSubalgebra ≃ₐ[ℤ] TauCeti.QuadraticOrder.toSubalgebra 5 h5 :=
        Subalgebra.equivOfEq _ _ (TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra 5 h5)
      let e := TauCeti.QuadraticOrder.equivToSubalgebra 5 h5
      let eO : QuadraticAlgebra ℤ ((5 - 5 ^ 2) / 4) 5 ≃ₐ[ℤ] O.toSubalgebra :=
        e.trans eSub.symm
      let ωO : O.toSubalgebra := eO QuadraticAlgebra.omega
      refine ⟨Matrix.of ![![ωO]], ?_⟩
      intro hmem
      let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
      let φ0 : QuadraticAlgebra ℤ ((5 - 5 ^ 2) / 4) 5 →+*
          QuadraticAlgebra (ZMod 2) (f ((5 - 5 ^ 2) / 4)) (f 5) :=
        QuadraticAlgebra.mapRingHom f ((5 - 5 ^ 2) / 4) 5
      let φ : O.toSubalgebra →+* QuadraticAlgebra (ZMod 2) (f ((5 - 5 ^ 2) / 4)) (f 5) :=
        φ0.comp eO.symm.toRingHom
      have hz : ∀ z : QuadraticAlgebra (ZMod 2) (f ((5 - 5 ^ 2) / 4)) (f 5),
          (z ^ 3).im = 0 := by
        rintro ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> decide
      have him_zero : ∀ M : Matrix (Fin 1) (Fin 1) O.toSubalgebra,
          M ∈ Matrix.powerSumAddSubmonoid (Fin 1) O.toSubalgebra 3 →
            (φ (M 0 0)).im = 0 := by
        intro M hM
        rw [Matrix.powerSumAddSubmonoid_def] at hM
        refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
        · rintro _ ⟨A, rfl⟩
          rw [finOne_pow_apply, map_pow]
          exact hz (φ (A 0 0))
        · simp
        · intro X Y _ _ hX hY
          rw [Matrix.add_apply, RingHom.map_add]
          simp [hX, hY]
      have hω_im := him_zero (Matrix.of ![![ωO]]) hmem
      have hφω : φ ωO = QuadraticAlgebra.omega := by
        change φ0 (eO.symm (eO QuadraticAlgebra.omega)) = QuadraticAlgebra.omega
        rw [AlgEquiv.symm_apply_apply]
        exact QuadraticAlgebra.mapRingHom_omega (f := f) (a := (5 - 5 ^ 2) / 4) (b := 5)
      simp [hφω, QuadraticAlgebra.omega] at hω_im

/-- **Erratum counterexample for the converse of Section 3's first lemma**: the matrix
`M = diag(2, 0) : Matrix (Fin 2) (Fin 2) ℤ` has trace `2 = t^6 - 6t^4δ + 9t^2δ^2 - 2δ^3`
(for `t = 0, δ = -1`), yet `M` is not a sixth power `B ^ 6` for any `B : Matrix (Fin 2) (Fin 2) ℤ`,
since `M.det = 0` forces `B.det = 0`, hence `B ^ 2 = B.trace • B`, `B ^ 6 = B.trace ^ 5 • B`, and
`2 = M.trace = B.trace ^ 6`, which has no integer solution. -/
theorem erratum_sixth_pow_fin_two_converse :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 0]]
    (∃ t δ : ℤ, M.trace = t ^ 6 - 6 * t ^ 4 * δ + 9 * t ^ 2 * δ ^ 2 - 2 * δ ^ 3) ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M = B ^ 6 := by
  dsimp only
  refine ⟨⟨0, -1, by simp [Matrix.trace]⟩, ?_⟩
  rintro ⟨B, hB⟩
  have hdet0 : B.det = 0 := by
    have hdetM : (Matrix.of ![![(2 : ℤ), 0], ![0, 0]]).det = 0 := by
      simp [Matrix.det_fin_two]
    have hpow : B.det ^ 6 = 0 := by
      rw [← Matrix.det_pow, ← hB, hdetM]
    exact eq_zero_of_pow_eq_zero hpow
  have hB2 : B ^ 2 = B.trace • B := by
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two B
    rw [hdet0, zero_smul, sub_zero] at hch
    exact hch
  have hB4 : B ^ 4 = (B.trace ^ 3) • B := by
    calc
      B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
      _ = (B.trace • B) * (B.trace • B) := by rw [hB2]
      _ = (B.trace * B.trace) • (B ^ 2) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      _ = (B.trace ^ 3) • B := by
        rw [hB2, smul_smul]
        congr 1
        ring
  have hB6 : B ^ 6 = (B.trace ^ 5) • B := by
    calc
      B ^ 6 = B ^ 4 * B ^ 2 := by rw [← pow_add]
      _ = ((B.trace ^ 3) • B) * (B.trace • B) := by rw [hB4, hB2]
      _ = (B.trace ^ 3 * B.trace) • (B ^ 2) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      _ = (B.trace ^ 5) • B := by
        rw [hB2, smul_smul]
        congr 1
        ring
  have htr : B.trace ^ 6 = 2 := by
    have hMtr : (Matrix.of ![![(2 : ℤ), 0], ![0, 0]]).trace = 2 := by
      simp [Matrix.trace]
    have htr6 : (B ^ 6).trace = B.trace ^ 6 := by
      rw [hB6, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [← htr6, ← hB, hMtr]
  have hcases : B.trace ≤ -2 ∨ B.trace = -1 ∨ B.trace = 0 ∨ B.trace = 1 ∨ 2 ≤ B.trace := by
    omega
  rcases hcases with h | h | h | h | h
  · have hsq : 4 ≤ B.trace ^ 2 := by nlinarith
    have hsq2 : 16 ≤ (B.trace ^ 2) ^ 2 := by nlinarith
    have h6 : 64 ≤ B.trace ^ 6 := by
      have : B.trace ^ 6 = (B.trace ^ 2) ^ 2 * B.trace ^ 2 := by ring
      rw [this]
      nlinarith
    omega
  · rw [h] at htr; norm_num at htr
  · rw [h] at htr; norm_num at htr
  · rw [h] at htr; norm_num at htr
  · have hsq : 4 ≤ B.trace ^ 2 := by nlinarith
    have hsq2 : 16 ≤ (B.trace ^ 2) ^ 2 := by nlinarith
    have h6 : 64 ≤ B.trace ^ 6 := by
      have : B.trace ^ 6 = (B.trace ^ 2) ^ 2 * B.trace ^ 2 := by ring
      rw [this]
      nlinarith
    omega

/-- **Erratum counterexample for the Section 5 eighth-power discriminant criterion at `n = 1`**:
for `O = maximalNumberFieldOrder ℚ`, `IsCoprime (2 : ℤ) O.discr` holds (since `O.discr = 1`),
yet the `1 × 1` matrix `![![-1]]` is not a sum of eighth powers in `Matrix (Fin 1) (Fin 1) O`. -/
theorem erratum_discr_eight_fin_one :
    let O := maximalNumberFieldOrder ℚ
    IsCoprime (2 : ℤ) O.discr ∧
      Matrix.of ![![(-1 : O.toSubalgebra)]] ∉
        Matrix.powerSumAddSubmonoid (Fin 1) O.toSubalgebra 8 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [discr_maximalNumberFieldOrder_rat]
    exact isCoprime_one_right
  · intro hmem
    have hnonneg := rat_coe_entry_nonneg_of_mem_powerSum_even (m := 4) (by simpa using hmem)
    norm_num at hnonneg

end Papers.arxiv_2012_13855
