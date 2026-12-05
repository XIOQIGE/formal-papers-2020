module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05572.PolyEulerStratification

/-!
# Main Theorems: Compactly Supported Euler Characteristics of `Irr_{d,n}(ℝ)` and `Irr_{d,n}(ℂ)`

This module formalizes the main theorems of Trevor Hyde, *Euler characteristic of the space of
real multivariate irreducible polynomials* (`arXiv:2011.05572v1`, `main.tex`):

1. **Theorem 3.4 (`thm euler char`) & Theorem 1.4 (`thm eval intro`)**:
   `χ_c(Irr_{d, n}(ℝ)) = M_{d, n}(-1)` and `χ_c(Irr_{d, n}(ℂ)) = M_{d, n}(1)`.
2. **Theorem 5.1 (`thm main`) & Theorem 1.1 (`thm main intro`)**:
   For `d, n ≥ 1` and balanced binary expansion `n = ∑_{k=0}^ℓ b_k 2^k`,
   `χ_c(Irr_{d, n}(ℝ)) = b_k` if `d = 2^k`, and `0` otherwise.
3. **Example 1.2 (`n = 13`, Section 1)**:
   `χ_c(Irr_{d, 13}(ℝ))` equals `1` for `d ∈ {2, 16}`, `-1` for `d ∈ {1, 4}`, and `0` otherwise.
4. **Proposition 5.2 (Section 5)**:
   For `d, n ≥ 1`, `χ_c(Irr_{d, n}(ℂ)) = n` if `d = 1`, and `0` otherwise.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2011_05572

private lemma isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℚ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  have h1 : (-1 : ℚ) ^ (l % 2) = 1 := by
    have hl' : (-1 : ℚ) ^ (l % 2 + 2 * (l / 2)) = 1 := (Nat.mod_add_div l 2).symm ▸ hl
    rwa [pow_add, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, mul_one] at hl'
  have hlt : l % 2 < 2 := Nat.mod_lt l (by norm_num)
  interval_cases hmod : l % 2
  · exact Nat.dvd_of_mod_eq_zero hmod
  · norm_num at h1

/-- **Theorem 3.4** (`thm euler char`) and **Theorem 1.4 (first part)** (`thm eval intro`):
for all `d, n : ℕ`, `χ_c(Irr_{d, n}(ℝ)) = M_{d, n}(-1)`. -/
theorem eulerChar_irr_real_eq_eval_higherNecklacePoly (d n : ℕ) :
    (TopCat.compactSupportEulerChar ↥(Irr d n ℝ) : ℚ) =
      (higherNecklacePoly d n).eval (-1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty ↥(Irr 0 n ℝ) := Set.isEmpty_coe_sort.mpr (irr_zero_eq_empty n ℝ)
    rw [TopCat.compactSupportEulerChar_of_isEmpty, higherNecklacePoly_zero]
    simp
  · let b₁ : ℕ → ℚ := fun j ↦ (TopCat.compactSupportEulerChar ↥(Irr j n ℝ) : ℚ)
    let b₂ : ℕ → ℚ := fun j ↦ (higherNecklacePoly j n).eval (-1)
    have heuler : PowerSeries.eulerProdBinomial b₁ = PowerSeries.eulerProdBinomial b₂ := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have h1 : PowerSeries.coeff m (PowerSeries.eulerProdBinomial b₁) =
            (polyCountPoly m n).eval (-1) := by
          rw [PowerSeries.coeff_eulerProdBinomial,
            ← compactSupportEulerChar_poly_real_eq_eval hm n,
            compactSupportEulerChar_poly_real_eq_partition_sum hm n, Int.cast_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [PowerSeries.partitionMultichooseProd_def, Int.cast_prod,
            Fin.prod_univ_eq_prod_range fun j ↦
              ((Ring.multichoose (TopCat.compactSupportEulerChar ↥(Irr (j + 1) n ℝ))
                (μ.parts.count (j + 1)) : ℤ) : ℚ)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact (Ring.map_multichoose (Int.castRingHom ℚ)
            (TopCat.compactSupportEulerChar ↥(Irr (j + 1) n ℝ))
            (μ.parts.count (j + 1))).symm
        have hmap := congrArg (PowerSeries.coeff m)
          (congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : ℚ)))
            (higher_cyclotomic_identity n))
        rw [PowerSeries.map_eulerProdBinomial, PowerSeries.coeff_map, PowerSeries.coeff_mk] at hmap
        exact h1.trans hmap
    exact PowerSeries.eq_of_eulerProdBinomial_eq heuler hd

/-- **Theorem 3.4** (`thm euler char`) and **Theorem 1.4 (second part)** (`thm eval intro`):
for all `d, n : ℕ`, `χ_c(Irr_{d, n}(ℂ)) = M_{d, n}(1)`. -/
theorem eulerChar_irr_complex_eq_eval_higherNecklacePoly (d n : ℕ) :
    (TopCat.compactSupportEulerChar ↥(Irr d n ℂ) : ℚ) =
      (higherNecklacePoly d n).eval 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty ↥(Irr 0 n ℂ) := Set.isEmpty_coe_sort.mpr (irr_zero_eq_empty n ℂ)
    rw [TopCat.compactSupportEulerChar_of_isEmpty, higherNecklacePoly_zero]
    simp
  · let b₁ : ℕ → ℚ := fun j ↦ (TopCat.compactSupportEulerChar ↥(Irr j n ℂ) : ℚ)
    let b₂ : ℕ → ℚ := fun j ↦ (higherNecklacePoly j n).eval 1
    have heuler : PowerSeries.eulerProdBinomial b₁ = PowerSeries.eulerProdBinomial b₂ := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have h1 : PowerSeries.coeff m (PowerSeries.eulerProdBinomial b₁) =
            (polyCountPoly m n).eval 1 := by
          rw [PowerSeries.coeff_eulerProdBinomial,
            ← compactSupportEulerChar_poly_complex_eq_eval hm n,
            compactSupportEulerChar_poly_complex_eq_partition_sum hm n, Int.cast_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [PowerSeries.partitionMultichooseProd_def, Int.cast_prod,
            Fin.prod_univ_eq_prod_range fun j ↦
              ((Ring.multichoose (TopCat.compactSupportEulerChar ↥(Irr (j + 1) n ℂ))
                (μ.parts.count (j + 1)) : ℤ) : ℚ)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact (Ring.map_multichoose (Int.castRingHom ℚ)
            (TopCat.compactSupportEulerChar ↥(Irr (j + 1) n ℂ))
            (μ.parts.count (j + 1))).symm
        have hmap := congrArg (PowerSeries.coeff m)
          (congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℚ)))
            (higher_cyclotomic_identity n))
        rw [PowerSeries.map_eulerProdBinomial, PowerSeries.coeff_map, PowerSeries.coeff_mk] at hmap
        exact h1.trans hmap
    exact PowerSeries.eq_of_eulerProdBinomial_eq heuler hd

/-- **Theorem 5.1 (power-of-two case)** (`thm main`) and **Theorem 1.1** (`thm main intro`):
if `n ≥ 1` has balanced binary expansion `n = ∑_{k=0}^ℓ b_k 2^k`, then for every `e : ℕ`,
`χ_c(Irr_{2^e, n}(ℝ)) = b_e`. -/
theorem eulerChar_irr_real_pow_two {e n : ℕ} (hn : 1 ≤ n)
    {k : List ℕ} (hk : IsBalancedBaseExpansion 2 n k) :
    TopCat.compactSupportEulerChar ↥(Irr (2 ^ e) n ℝ) = balancedCoeff k e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Int.cast_injective (α := ℚ)
  rw [eulerChar_irr_real_eq_eval_higherNecklacePoly]
  have haev := aeval_primitiveRoot_higherNecklacePoly_pow (e := e) hn hk isPrimitiveRoot_neg_one_two
  simpa using haev

/-- **Theorem 5.1 (non-power-of-two case)** (`thm main`) and **Theorem 1.1** (`thm main intro`):
if `d, n ≥ 1` and `d` is not a power of `2`, then `χ_c(Irr_{d, n}(ℝ)) = 0`. -/
theorem eulerChar_irr_real_of_not_pow_two {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnot : ∀ e : ℕ, d ≠ 2 ^ e) :
    TopCat.compactSupportEulerChar ↥(Irr d n ℝ) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk, _⟩ := existsUnique_isBalancedBinaryExpansion n
  apply Int.cast_injective (α := ℚ)
  rw [eulerChar_irr_real_eq_eval_higherNecklacePoly, Int.cast_zero]
  have haev := aeval_primitiveRoot_higherNecklacePoly_of_not_pow hd hn ⟨k, hk⟩ hnot
    isPrimitiveRoot_neg_one_two
  simpa using haev

/-- **Theorem 5.1** (`thm main`) and **Theorem 1.1** (`thm main intro`):
for `d, n ≥ 1` and the balanced binary expansion `n = ∑_{k=0}^ℓ b_k 2^k`,
`χ_c(Irr_{d, n}(ℝ))` equals `b_e` if `d = 2^e` and `0` otherwise. -/
theorem eulerChar_irr_real_eq_balancedCoeff {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {k : List ℕ} (hk : IsBalancedBaseExpansion 2 n k) :
    TopCat.compactSupportEulerChar ↥(Irr d n ℝ) =
      @dite ℤ (∃ e : ℕ, d = 2 ^ e) (Classical.propDecidable _)
        (fun h ↦ balancedCoeff k (Classical.choose h)) (fun _ ↦ 0) := by
  classical
  by_cases hpow : ∃ e : ℕ, d = 2 ^ e
  · simp only [hpow, ↓reduceDIte]
    have he : d = 2 ^ Classical.choose hpow := Classical.choose_spec hpow
    conv_lhs => rw [he]
    exact eulerChar_irr_real_pow_two hn hk
  · simp only [hpow, ↓reduceDIte]
    push Not at hpow
    exact eulerChar_irr_real_of_not_pow_two hd hn hpow

/-- **Example 1.2 (`n = 13`, Section 1)**: for every `d ≥ 1`,
`χ_c(Irr_{d, 13}(ℝ))` equals `1` if `d = 2` or `16`, `-1` if `d = 1` or `4`, and `0` otherwise. -/
theorem eulerChar_irr_13_real {d : ℕ} (hd : 1 ≤ d) :
    TopCat.compactSupportEulerChar ↥(Irr d 13 ℝ) =
      if d = 2 ∨ d = 16 then 1 else if d = 1 ∨ d = 4 then -1 else 0 := by
  have hk := isBalancedBaseExpansion_two_13
  by_cases hle : d ≤ 16
  · interval_cases d
    · exact (eulerChar_irr_real_pow_two (e := 0) (by norm_num) hk).trans (by decide)
    · exact (eulerChar_irr_real_pow_two (e := 1) (by norm_num) hk).trans (by decide)
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 3 with he | he
        · interval_cases e <;> norm_num
        · have : 8 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact (eulerChar_irr_real_pow_two (e := 2) (by norm_num) hk).trans (by decide)
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 3 with he | he
        · interval_cases e <;> norm_num
        · have : 8 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 3 with he | he
        · interval_cases e <;> norm_num
        · have : 8 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 3 with he | he
        · interval_cases e <;> norm_num
        · have : 8 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact (eulerChar_irr_real_pow_two (e := 3) (by norm_num) hk).trans (by decide)
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact eulerChar_irr_real_of_not_pow_two (by norm_num) (by norm_num) fun e ↦ by
        rcases lt_or_ge e 4 with he | he
        · interval_cases e <;> norm_num
        · have : 16 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
          omega
    · exact (eulerChar_irr_real_pow_two (e := 4) (by norm_num) hk).trans (by decide)
  · simp only [show ¬ (d = 2 ∨ d = 16) by omega, show ¬ (d = 1 ∨ d = 4) by omega, ↓reduceIte]
    by_cases hpow : ∃ e : ℕ, d = 2 ^ e
    · obtain ⟨e, rfl⟩ := hpow
      have he : 5 ≤ e := by
        by_contra hlt
        have : 2 ^ e ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [eulerChar_irr_real_pow_two (by norm_num) hk, balancedCoeff_eq_zero_of_not_mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · push Not at hpow
      exact eulerChar_irr_real_of_not_pow_two hd (by norm_num) hpow

/-- **Proposition 5.2** (Section 5) and **Theorem 1.4 (second part)** (`thm eval intro`):
for all `d, n ≥ 1`, `χ_c(Irr_{d, n}(ℂ))` equals `n` if `d = 1`, and `0` otherwise. -/
theorem eulerChar_irr_complex_eq_ite {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    TopCat.compactSupportEulerChar ↥(Irr d n ℂ) = if d = 1 then (n : ℤ) else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [eulerChar_irr_complex_eq_eval_higherNecklacePoly, eval_one_higherNecklacePoly hd hn]
  split_ifs <;> simp

end Papers.arxiv_2011_05572
