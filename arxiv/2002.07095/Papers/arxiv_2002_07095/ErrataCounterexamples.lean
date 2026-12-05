module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Draziotis, V. Martidis, S.
   Tiganourias, "Product Subset Problem : Applications to number theory and cryptography",
   arXiv:2002.07095v3, https://arxiv.org/abs/2002.07095v3. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_07095.SubsetProduct
public import Papers.arxiv_2002_07095.CarmichaelNumbers
public import Papers.arxiv_2002_07095.NaccacheStern
public import Mathlib.Data.ZMod.Units

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counterexamples and Sharp Repaired Bounds

Formalizes concrete counterexamples on canonical algebraic and number-theoretic carriers,
together with sharp repaired statements, for statement discrepancies in K. A. Draziotis,
V. Martidis, and S. Tiganourias, *Product Subset Problem : Applications to number theory and
cryptography* (`arXiv:2002.07095v3`, `product_subset_5.tex`):

1. **Cardinality of fixed-weight half-sets (Section 3, line 183; Section 3.1, line 237)**:
   The paper states $|U_{h_1}(I_1)| = \binom{|I_1|}{h_1}$ and
   $|U_{h_2}(I_2, c)| = \binom{|I_2|}{h_2}$ unconditionally. In general only $\le$ holds
   (`card_weightLeftSet_le`, `card_weightRightSet_le` in `SubsetProduct`), with equality if and
   only if the weight-$h$ subset products are pairwise distinct (`card_weightLeftSet_eq_iff_injOn`,
   `card_weightRightSet_eq_iff_injOn`). Over $(\mathbb{Z}_7)^*$ with
   $\mathcal{P} = (1, 2, 3, 6)$ and $h_1 = h_2 = 2$, both sets have cardinality
   $5 < \binom{4}{2} = 6$ (`erratum1_weightSet_card_lt`).
2. **Cardinality of the hashed half-set union (Section 3.4, line 362)**:
   The paper writes
   $S_b = |U_{h_1}^*(I_1) \cup U_{h_2}^*(I_2, c)| = \binom{|I_1|}{h_1} + \binom{|I_1|}{h_2}$.
   Beyond the index typo $|I_1|$ in the second binomial coefficient, the union satisfies the sharp
   upper bound $\binom{|I_1|}{h_1} + \binom{|I_2|}{h_2}$ (`card_union_hashedWeightSet_le`) and is
   strictly smaller whenever a collision occurs in $U_{h_1}^*(I_1) \cap U_{h_2}^*(I_2, c)$
   (`card_union_hashedWeightSet_lt_of_inter_nonempty`). Even for disjoint $I_1, I_2$ of size $2$,
   $h_1 = h_2 = 1$, and the collision-free identity hash on $(\mathbb{Z}_7)^*$, the union has
   cardinality $2 < 4$ (`erratum2_union_card_lt`, `erratum2_union_card_lt_injective_pool`).
3. **Naccache–Stern large-Hamming-weight reduction (Section 4.2.1, lines 422–432, Lemma 4.1)**:
   For $c = \mathrm{Enc}(m)$ and $c' = c^{-1} u_n^2 \prod_{i=0}^{n-1} u_i$, Lemma 4.1 states
   that $c'$ decrypts to $m' = 2^{n+1} + 2^n - m - 1$ with Hamming weight $H_{m'} = \varepsilon + 1$
   (where $H_m = n + 1 - \varepsilon$), and line 432 concludes that $H_m \ge b$ reduces to
   $H_{m'} < b$. Because the exponent of $u_n$ in $c'$ is $2 - m_n$, this formula holds only when
   the most significant bit $m_n = 1$ (`nskDecrypt_nskTopBitComplementCiphertext_of_topBit` in
   `NaccacheStern`), whereas replacing $c'$ by $c^{-1} \prod_{i=0}^n u_i$
   (`nskComplementCiphertext`) yields the exact $(n+1)$-bit complement
   `complementMsg n m = 2^{n+1} - 1 - m` of weight $\varepsilon$ for all $m < 2^{n+1}$
   (`nskDecrypt_nskComplementCiphertext` and `msgHammingWeight_complementMsg` in `NaccacheStern`).
   Concrete safe-prime NSK counterexamples over $(\mathbb{Z}_7)^*$, $(\mathbb{Z}_{11})^*$, and
   $(\mathbb{Z}_{47})^*$ witness both the $m_n = 0$ case and the threshold boundary
   $H_m \ge b \not\Rightarrow H_{m'} < b$ (`erratum3_safe_prime_7_msb_zero`,
   `erratum3_safe_prime_11_msb_zero`, `erratum3_safe_prime_47_threshold`,
   `erratum3_threshold_boundary`).

## Main declarations

- `Papers.arxiv_2002_07095.mkZModUnit`, `Papers.arxiv_2002_07095.mkZModUnit_val`.
- `Papers.arxiv_2002_07095.card_weightLeftSet_eq_iff_injOn`,
  `Papers.arxiv_2002_07095.card_weightRightSet_eq_iff_injOn`,
  `Papers.arxiv_2002_07095.erratum1_weightSet_card_lt`.
- `Papers.arxiv_2002_07095.card_union_hashedWeightSet_le`,
  `Papers.arxiv_2002_07095.card_union_hashedWeightSet_lt_of_inter_nonempty`,
  `Papers.arxiv_2002_07095.erratum2_union_card_lt`,
  `Papers.arxiv_2002_07095.erratum2_union_card_lt_injective_pool`.
- `Papers.arxiv_2002_07095.erratum3_safe_prime_7_msb_zero`,
  `Papers.arxiv_2002_07095.erratum3_safe_prime_11_msb_zero`,
  `Papers.arxiv_2002_07095.erratum3_safe_prime_47_threshold`,
  `Papers.arxiv_2002_07095.erratum3_threshold_boundary`.

## Source correspondence

- `product_subset_5.tex` (`arXiv:2002.07095v3`):
  - Section 3 (line 183) and Section 3.1 (line 237): `card_weightLeftSet_eq_iff_injOn`,
    `card_weightRightSet_eq_iff_injOn`, `erratum1_weightSet_card_lt`.
  - Section 3.4 (line 362): `card_union_hashedWeightSet_le`,
    `card_union_hashedWeightSet_lt_of_inter_nonempty`, `erratum2_union_card_lt`,
    `erratum2_union_card_lt_injective_pool`.
  - Section 4.2.1 (lines 422–432, Lemma 4.1): `erratum3_safe_prime_7_msb_zero`,
    `erratum3_safe_prime_11_msb_zero`, `erratum3_safe_prime_47_threshold`,
    `erratum3_threshold_boundary`.

## Formalization notes

- See `README.md` (`## Formalization Notes`) for the full summary of all formalization notes,
  including Remark 3.1, Eq. (3.1), Lemma 3.5, and Algorithm 4 Step 8 alongside the counterexamples
  proved in this module.
-/

@[expose] public section

namespace Papers.arxiv_2002_07095

open Finset

/-- Computable unit in `(ZMod p)ˣ` constructed from a residue `a` and its modular inverse `aInv`. -/
def mkZModUnit (p a aInv : ℕ) (h1 : (a : ZMod p) * (aInv : ZMod p) = 1 := by decide)
    (h2 : (aInv : ZMod p) * (a : ZMod p) = 1 := by decide) : (ZMod p)ˣ where
  val := (a : ZMod p)
  inv := (aInv : ZMod p)
  val_inv := h1
  inv_val := h2

theorem mkZModUnit_val (p a aInv : ℕ) (h1 : (a : ZMod p) * (aInv : ZMod p) = 1)
    (h2 : (aInv : ZMod p) * (a : ZMod p) = 1) :
    (mkZModUnit p a aInv h1 h2).val = (a : ZMod p) :=
  rfl

/-! ### 1. Cardinality of Fixed-Weight Half-Sets (Section 3, line 183; Section 3.1, line 237) -/

section Erratum1

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Exact characterization of equality in `|U_{h₁}(I₁)| ≤ C(|I₁|, h₁)`: equality holds if and
only if the weight-`h₁` subset products in `I₁` are pairwise distinct. -/
theorem card_weightLeftSet_eq_iff_injOn {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ) :
    (weightLeftSet u I₁ h₁).card = I₁.card.choose h₁ ↔
      Set.InjOn (fun J ↦ ∏ i ∈ J, u i) (I₁.powersetCard h₁ : Set (Finset (Fin (n + 1)))) := by
  refine ⟨fun h ↦ ?_, fun hinj ↦ card_weightLeftSet_eq_of_injOn u I₁ h₁ hinj⟩
  rw [weightLeftSet_def, ← Finset.card_powersetCard h₁ I₁] at h
  exact Finset.injOn_of_card_image_eq h

/-- Exact characterization of equality in `|U_{h₂}(I₂, c)| ≤ C(|I₂|, h₂)`: equality holds if
and only if the weight-`h₂` subset products in `I₂` are pairwise distinct. -/
theorem card_weightRightSet_eq_iff_injOn {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ) :
    (weightRightSet u c I₂ h₂).card = I₂.card.choose h₂ ↔
      Set.InjOn (fun J ↦ ∏ i ∈ J, u i) (I₂.powersetCard h₂ : Set (Finset (Fin (n + 1)))) := by
  refine ⟨fun h ↦ ?_, fun hinj ↦ card_weightRightSet_eq_of_injOn u c I₂ h₂ hinj⟩
  rw [weightRightSet_def, ← Finset.card_powersetCard h₂ I₂] at h
  have hinj := Finset.injOn_of_card_image_eq h
  intro J₁ hJ₁ J₂ hJ₂ heq
  dsimp only at heq
  exact hinj hJ₁ hJ₂ (by dsimp only; rw [heq])

/-- Counterexample to Section 3 (line 183) and Section 3.1 (line 237): in `(ZMod 7)ˣ` with distinct
units `u = ![1, 2, 3, 6]`, `I₁ = univ`, and `h₁ = h₂ = 2`, both `weightLeftSet u I₁ 2` and
`weightRightSet u 1 I₁ 2` have cardinality `5 < 6 = I₁.card.choose 2` because
`u 0 * u 3 = 1 * 6 = 6 = 2 * 3 = u 1 * u 2` in `(ZMod 7)ˣ`. -/
theorem erratum1_weightSet_card_lt :
    let u : Fin 4 → (ZMod 7)ˣ :=
      ![mkZModUnit 7 1 1, mkZModUnit 7 2 4, mkZModUnit 7 3 5, mkZModUnit 7 6 6]
    let I₁ : Finset (Fin 4) := Finset.univ
    Nat.Prime 7 ∧
      Function.Injective u ∧
      I₁.card.choose 2 = 6 ∧
      (weightLeftSet u I₁ 2).card = 5 ∧
      (weightLeftSet u I₁ 2).card < I₁.card.choose 2 ∧
      (weightRightSet u 1 I₁ 2).card = 5 ∧
      (weightRightSet u 1 I₁ 2).card < I₁.card.choose 2 := by
  decide

end Erratum1

/-! ### 2. Cardinality of the Hashed Half-Set Union (Section 3.4, line 362) -/

section Erratum2

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Sharp repaired upper bound for Section 3.4 (line 362): for any hash map `H_Q : G → α`,
`|U_{h₁}^*(I₁) ∪ U_{h₂}^*(I₂, c)| ≤ C(|I₁|, h₁) + C(|I₂|, h₂)`. -/
theorem card_union_hashedWeightSet_le {α : Type*} [DecidableEq α] {n : ℕ}
    (H_Q : G → α) (u : Fin (n + 1) → G) (c : G)
    (I₁ I₂ : Finset (Fin (n + 1))) (h₁ h₂ : ℕ) :
    (hashedWeightLeftSet H_Q u I₁ h₁ ∪ hashedWeightRightSet H_Q u c I₂ h₂).card ≤
      I₁.card.choose h₁ + I₂.card.choose h₂ := by
  have h1 : (hashedWeightLeftSet H_Q u I₁ h₁).card ≤ I₁.card.choose h₁ :=
    Finset.card_image_le.trans (card_weightLeftSet_le u I₁ h₁)
  have h2 : (hashedWeightRightSet H_Q u c I₂ h₂).card ≤ I₂.card.choose h₂ :=
    Finset.card_image_le.trans (card_weightRightSet_le u c I₂ h₂)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- Whenever a collision exists in `U_{h₁}^*(I₁) ∩ U_{h₂}^*(I₂, c)`, the union cardinality is
strictly smaller than `C(|I₁|, h₁) + C(|I₂|, h₂)`. -/
theorem card_union_hashedWeightSet_lt_of_inter_nonempty {α : Type*} [DecidableEq α] {n : ℕ}
    (H_Q : G → α) (u : Fin (n + 1) → G) (c : G)
    (I₁ I₂ : Finset (Fin (n + 1))) (h₁ h₂ : ℕ)
    (hne : (hashedWeightLeftSet H_Q u I₁ h₁ ∩ hashedWeightRightSet H_Q u c I₂ h₂).Nonempty) :
    (hashedWeightLeftSet H_Q u I₁ h₁ ∪ hashedWeightRightSet H_Q u c I₂ h₂).card <
      I₁.card.choose h₁ + I₂.card.choose h₂ := by
  have h1 : (hashedWeightLeftSet H_Q u I₁ h₁).card ≤ I₁.card.choose h₁ :=
    Finset.card_image_le.trans (card_weightLeftSet_le u I₁ h₁)
  have h2 : (hashedWeightRightSet H_Q u c I₂ h₂).card ≤ I₂.card.choose h₂ :=
    Finset.card_image_le.trans (card_weightRightSet_le u c I₂ h₂)
  have hinter : 0 < (hashedWeightLeftSet H_Q u I₁ h₁ ∩ hashedWeightRightSet H_Q u c I₂ h₂).card :=
    Finset.card_pos.mpr hne
  have hunion := Finset.card_union_add_card_inter
    (hashedWeightLeftSet H_Q u I₁ h₁) (hashedWeightRightSet H_Q u c I₂ h₂)
  omega

/-- Counterexample to Section 3.4 (line 362): even with `I₁ = {0, 1}` and `I₂ = {2, 3}` disjoint
of cardinality `2`, `h₁ = h₂ = 1`, no internal collisions within either half-set, and the
collision-free identity hash `id` on `(ZMod 7)ˣ`, for `u = ![2, 3, 2, 3]` and `c = 6` both
`hashedWeightLeftSet id u I₁ 1` and `hashedWeightRightSet id u c I₂ 1` equal `{2, 3}`, so their
union has cardinality `2 < 2.choose 1 + 2.choose 1 = 4`. -/
theorem erratum2_union_card_lt :
    let u : Fin 4 → (ZMod 7)ˣ :=
      ![mkZModUnit 7 2 4, mkZModUnit 7 3 5, mkZModUnit 7 2 4, mkZModUnit 7 3 5]
    let c : (ZMod 7)ˣ := mkZModUnit 7 6 6
    let I₁ : Finset (Fin 4) := {0, 1}
    let I₂ : Finset (Fin 4) := {2, 3}
    Nat.Prime 7 ∧
      Function.Injective (id : (ZMod 7)ˣ → (ZMod 7)ˣ) ∧
      I₁.card = 2 ∧
      I₂.card = 2 ∧
      Disjoint I₁ I₂ ∧
      (hashedWeightLeftSet id u I₁ 1).card = I₁.card.choose 1 ∧
      (hashedWeightRightSet id u c I₂ 1).card = I₂.card.choose 1 ∧
      (hashedWeightLeftSet id u I₁ 1 ∪ hashedWeightRightSet id u c I₂ 1).card = 2 ∧
      (hashedWeightLeftSet id u I₁ 1 ∪ hashedWeightRightSet id u c I₂ 1).card <
        I₁.card.choose 1 + I₂.card.choose 1 := by
  decide

/-- Counterexample to Section 3.4 (line 362) with pairwise distinct group elements
`u = ![2, 3, 4, 5]` in `(ZMod 7)ˣ` and `c = 1`: `hashedWeightLeftSet id u {0, 1} 1` and
`hashedWeightRightSet id u 1 {2, 3} 1` both equal `{2, 3}`, so their union has cardinality
`2 < 4`. -/
theorem erratum2_union_card_lt_injective_pool :
    let u : Fin 4 → (ZMod 7)ˣ :=
      ![mkZModUnit 7 2 4, mkZModUnit 7 3 5, mkZModUnit 7 4 2, mkZModUnit 7 5 3]
    let c : (ZMod 7)ˣ := 1
    let I₁ : Finset (Fin 4) := {0, 1}
    let I₂ : Finset (Fin 4) := {2, 3}
    Nat.Prime 7 ∧
      Function.Injective u ∧
      Function.Injective (id : (ZMod 7)ˣ → (ZMod 7)ˣ) ∧
      Disjoint I₁ I₂ ∧
      (hashedWeightLeftSet id u I₁ 1 ∪ hashedWeightRightSet id u c I₂ 1).card = 2 ∧
      (hashedWeightLeftSet id u I₁ 1 ∪ hashedWeightRightSet id u c I₂ 1).card <
        I₁.card.choose 1 + I₂.card.choose 1 := by
  decide

end Erratum2

/-! ### 3. Naccache–Stern Large-Hamming-Weight Reduction (Section 4.2.1, Lemma 4.1) -/

section Erratum3

private theorem nthPrime_three : nthPrime 3 = 7 := by
  have h7 : Nat.Prime 7 := by decide
  have hcount : Nat.count Nat.Prime 7 = 3 := by decide
  rw [nthPrime_def, ← hcount]
  exact Nat.nth_count h7

private theorem nskDecrypt_one_eq_sum {p : ℕ} (s : ℕ) (c : (ZMod p)ˣ) :
    nskDecrypt p 1 s c =
      (Nat.gcd 2 ((c ^ s : (ZMod p)ˣ) : ZMod p).val - 1) +
        (Nat.gcd 3 ((c ^ s : (ZMod p)ˣ) : ZMod p).val - 1) := by
  rw [nskDecrypt_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, nthPrime_zero, nthPrime_one, pow_zero, pow_one, one_mul,
    Nat.reduceSubDiff, Nat.div_one]
  congr 1
  have hdvd : Nat.gcd 3 ((c ^ s : (ZMod p)ˣ) : ZMod p).val ∣ 3 := Nat.gcd_dvd_left _ _
  have hle : Nat.gcd 3 ((c ^ s : (ZMod p)ˣ) : ZMod p).val ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.gcd 3 ((c ^ s : (ZMod p)ˣ) : ZMod p).val <;> simp at hdvd ⊢

/-- Counterexample 3a to Section 4.2.1 (Lemma 4.1, lines 425–427): on the genuine
safe-prime NSK instance `p = 7 = 2 * 3 + 1` (`n = 1`, `p_0 * p_1 = 6 < 7 ≤ 30`, `s = 5`,
`u = ![4, 5]` in `(ZMod 7)ˣ`), for the valid message `m = 1` (`01₂`, `H_m = 1`, `ε = 1`),
`c = nskEncrypt u (binaryVecOfMsg 1 1) = 4` and `c' = nskTopBitComplementCiphertext u c = 4`
decrypts to `1 ≠ 4 = 2^2 + 2^1 - 1 - 1` with Hamming weight `1 ≠ 2 = ε + 1`. -/
theorem erratum3_safe_prime_7_msb_zero :
    let u : Fin 2 → (ZMod 7)ˣ := ![mkZModUnit 7 4 2, mkZModUnit 7 5 3]
    let c := nskEncrypt u (binaryVecOfMsg 1 1)
    let c' := nskTopBitComplementCiphertext u c
    let m'Claim := 2 ^ 2 + 2 ^ 1 - 1 - 1
    IsSafePrime 7 ∧
      IsValidNskModulus 7 1 ∧
      7 ≤ ∏ i : Fin 3, nthPrime i.1 ∧
      0 < 5 ∧ 5 < 7 - 1 ∧ Nat.Coprime 5 (7 - 1) ∧
      (∀ i : Fin 2, (u i ^ 5 : (ZMod 7)ˣ).val.val = nthPrime i.1) ∧
      1 < 2 ^ 2 ∧
      msgHammingWeight 1 1 = 1 ∧
      c = mkZModUnit 7 4 2 ∧
      c' = mkZModUnit 7 4 2 ∧
      nskDecrypt 7 1 5 c' = 1 ∧
      nskDecrypt 7 1 5 c' ≠ m'Claim ∧
      msgHammingWeight 1 (nskDecrypt 7 1 5 c') = 1 ∧
      msgHammingWeight 1 (nskDecrypt 7 1 5 c') ≠ (1 + 1 - msgHammingWeight 1 1) + 1 := by
  dsimp only
  have hc' : nskTopBitComplementCiphertext ![mkZModUnit 7 4 2, mkZModUnit 7 5 3]
      (nskEncrypt ![mkZModUnit 7 4 2, mkZModUnit 7 5 3] (binaryVecOfMsg 1 1)) =
      mkZModUnit 7 4 2 := by
    apply Units.ext; decide
  refine ⟨⟨by decide, 3, by decide, rfl⟩, ⟨by decide, ?_⟩, ?_,
    by decide, by decide, by decide, ?_, by decide, by decide,
    by apply Units.ext; decide, hc', ?_, ?_, ?_, ?_⟩
  · rw [Finset.prod_range_succ, Finset.prod_range_one, nthPrime_zero, nthPrime_one]; decide
  · rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, nthPrime_zero, nthPrime_one, nthPrime_two]
    decide
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, nthPrime_zero]; decide
    · simp only [Fin.mk_one, nthPrime_one]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide

/-- Counterexample 3b to Section 4.2.1 (Lemma 4.1, lines 425–427): on the genuine
safe-prime NSK instance `p = 11 = 2 * 5 + 1` (`n = 1`, `p_0 * p_1 = 6 < 11 ≤ 30`, `s = 3`,
`u = ![7, 9]` in `(ZMod 11)ˣ`, where `p_1^2 = 9 < 11` avoids any wraparound modulo `p`), for
the valid message `m = 1` (`01₂`, `H_m = 1`, `ε = 1`), `c = nskEncrypt u (binaryVecOfMsg 1 1) = 7`
and `c' = nskTopBitComplementCiphertext u c = 4` decrypts to `2 ≠ 4 = 2^2 + 2^1 - 1 - 1` with
Hamming weight `1 ≠ 2 = ε + 1`. -/
theorem erratum3_safe_prime_11_msb_zero :
    let u : Fin 2 → (ZMod 11)ˣ := ![mkZModUnit 11 7 8, mkZModUnit 11 9 5]
    let c := nskEncrypt u (binaryVecOfMsg 1 1)
    let c' := nskTopBitComplementCiphertext u c
    let m'Claim := 2 ^ 2 + 2 ^ 1 - 1 - 1
    IsSafePrime 11 ∧
      IsValidNskModulus 11 1 ∧
      11 ≤ ∏ i : Fin 3, nthPrime i.1 ∧
      0 < 3 ∧ 3 < 11 - 1 ∧ Nat.Coprime 3 (11 - 1) ∧
      (∀ i : Fin 2, (u i ^ 3 : (ZMod 11)ˣ).val.val = nthPrime i.1) ∧
      1 < 2 ^ 2 ∧
      msgHammingWeight 1 1 = 1 ∧
      c = mkZModUnit 11 7 8 ∧
      c' = mkZModUnit 11 4 3 ∧
      nskDecrypt 11 1 3 c' = 2 ∧
      nskDecrypt 11 1 3 c' ≠ m'Claim ∧
      msgHammingWeight 1 (nskDecrypt 11 1 3 c') = 1 ∧
      msgHammingWeight 1 (nskDecrypt 11 1 3 c') ≠ (1 + 1 - msgHammingWeight 1 1) + 1 := by
  dsimp only
  have hc' : nskTopBitComplementCiphertext ![mkZModUnit 11 7 8, mkZModUnit 11 9 5]
      (nskEncrypt ![mkZModUnit 11 7 8, mkZModUnit 11 9 5] (binaryVecOfMsg 1 1)) =
      mkZModUnit 11 4 3 := by
    apply Units.ext; decide
  refine ⟨⟨by decide, 5, by decide, rfl⟩, ⟨by decide, ?_⟩, ?_,
    by decide, by decide, by decide, ?_, by decide, by decide,
    by apply Units.ext; decide, hc', ?_, ?_, ?_, ?_⟩
  · rw [Finset.prod_range_succ, Finset.prod_range_one, nthPrime_zero, nthPrime_one]; decide
  · rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, nthPrime_zero, nthPrime_one, nthPrime_two]
    decide
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, nthPrime_zero]; decide
    · simp only [Fin.mk_one, nthPrime_one]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide
  · rw [hc', nskDecrypt_one_eq_sum]; decide

/-- Counterexample 3c(i) to Section 4.2.1 (line 432): on the genuine safe-prime NSK instance
`p = 47 = 2 * 23 + 1` (`n = 2`, `p_0 * p_1 * p_2 = 30 < 47 ≤ 210`, `s = 3`,
`u = ![21, 28, 39]` in `(ZMod 47)ˣ`) with threshold `b = 1` (`1 ≤ b ≤ n / 2`), for `m = 5`
(`101₂`, `H_m = 2 ≥ b`), `c' = nskTopBitComplementCiphertext u (nskEncrypt u (binaryVecOfMsg 2 5))`
decrypts to `6` (`110₂`) whose Hamming weight is `2 ≥ 1 = b`, disproving `H_m ≥ b → H_{m'} < b`. -/
theorem erratum3_safe_prime_47_threshold :
    let u : Fin 3 → (ZMod 47)ˣ := ![mkZModUnit 47 21 9, mkZModUnit 47 28 42, mkZModUnit 47 39 41]
    let b := 1
    let m := 5
    let m' :=
      nskDecrypt 47 2 3 (nskTopBitComplementCiphertext u (nskEncrypt u (binaryVecOfMsg 2 m)))
    IsSafePrime 47 ∧
      IsValidNskModulus 47 2 ∧
      47 ≤ ∏ i : Fin 4, nthPrime i.1 ∧
      0 < 3 ∧ 3 < 47 - 1 ∧ Nat.Coprime 3 (47 - 1) ∧
      (∀ i : Fin 3, (u i ^ 3 : (ZMod 47)ˣ).val.val = nthPrime i.1) ∧
      1 ≤ b ∧
      b ≤ 2 / 2 ∧
      m < 2 ^ 3 ∧
      b ≤ msgHammingWeight 2 m ∧
      m' = 6 ∧
      msgHammingWeight 2 m' = 2 ∧
      ¬ (msgHammingWeight 2 m' < b) := by
  dsimp only
  have hc' : nskTopBitComplementCiphertext
      (![mkZModUnit 47 21 9, mkZModUnit 47 28 42, mkZModUnit 47 39 41] : Fin 3 → (ZMod 47)ˣ)
      (nskEncrypt
        (![mkZModUnit 47 21 9, mkZModUnit 47 28 42, mkZModUnit 47 39 41] : Fin 3 → (ZMod 47)ˣ)
        (binaryVecOfMsg 2 5)) =
      mkZModUnit 47 11 30 := by
    apply Units.ext; decide
  have hdec : nskDecrypt 47 2 3 (nskTopBitComplementCiphertext
      (![mkZModUnit 47 21 9, mkZModUnit 47 28 42, mkZModUnit 47 39 41] : Fin 3 → (ZMod 47)ˣ)
      (nskEncrypt
        (![mkZModUnit 47 21 9, mkZModUnit 47 28 42, mkZModUnit 47 39 41] : Fin 3 → (ZMod 47)ˣ)
        (binaryVecOfMsg 2 5))) =
      6 := by
    rw [hc', nskDecrypt_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, nthPrime_zero, nthPrime_one, nthPrime_two]
    decide
  refine ⟨⟨by decide, 23, by decide, rfl⟩, ⟨by decide, ?_⟩, ?_,
    by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide, hdec, ?_, ?_⟩
  · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      nthPrime_zero, nthPrime_one, nthPrime_two]
    decide
  · rw [Fin.prod_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, nthPrime_zero, nthPrime_one, nthPrime_two]
    have h3 : nthPrime (3 : Fin 4).1 = 7 := nthPrime_three
    rw [h3]
    decide
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, nthPrime_zero]; decide
    · simp only [Fin.mk_one, nthPrime_one]; decide
    · simp only [Fin.reduceFinMk, nthPrime_two]; decide
  · rw [hdec]; decide
  · rw [hdec]; decide

/-- Counterexample 3c(ii) to Section 4.2.1 (line 432): for `n = 2`, `b = 1` (`1 ≤ b ≤ n / 2`), and
`m = 1` (`001₂`), `H_m = 1 ≥ b`, yet the true `(n + 1)`-bit bitwise complement
`complementMsg 2 1 = 6` has Hamming weight `2 ≥ 1 = b` (and the paper's predicted weight
`ε + 1 = 3 ≥ 1 = b`). -/
theorem erratum3_threshold_boundary :
    let n := 2
    let b := 1
    let m := 1
    1 ≤ b ∧
      b ≤ n / 2 ∧
      m < 2 ^ (n + 1) ∧
      b ≤ msgHammingWeight n m ∧
      complementMsg n m = 6 ∧
      msgHammingWeight n (complementMsg n m) = 2 ∧
      ¬ (msgHammingWeight n (complementMsg n m) < b) ∧
      ¬ ((n + 1 - msgHammingWeight n m) + 1 < b) := by
  decide

end Erratum3

end Papers.arxiv_2002_07095
