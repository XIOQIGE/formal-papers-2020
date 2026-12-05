module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Amy Kanne, Ray Li, Mary
   Wootters, "Wedge-Lifted Codes", arXiv:2011.12435 (v1), https://arxiv.org/abs/2011.12435v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2011_12435.MonomialCount
public import Papers.arxiv_2011_12435.WedgeLiftedCode

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-!
# Coset Redundancy Bounds, $q = 4$ Counterexample, and Dense $\alpha \in (0, 1/2)$ Trade-Off

This module formalizes Section 3.2 (Corollaries 3.12 and 3.13, together with a concrete $q = 4$
counterexample to the unadjusted bound in Corollary 3.12) of *Wedge-Lifted Codes* (Hastings, Kanne,
Li, and Wootters, `arXiv:2011.12435v1`) under standard Lean axioms:

1. **Bridge between wedge-bad monomials and coset-bad exponent pairs**:
   equality `badMonomialSet F (unitCosets F H) =
   cosetBadPairFinset (Fintype.card F) (Fintype.card H)`
   over any finite field $F$ of characteristic $2$ and subgroup $H \le F^\times$.
2. **Repaired Corollary 3.12 (`cor:fvy-0`) and $q = 4$ counterexample**:
   for $t = (q - 1) / |H|$, the $(\mathcal{H}, q)$ wedge-lifted code has the $t$-DRGP and
   redundancy at most $(t + 1) q = (t + 1)\sqrt{N}$; for $q = 4$ ($F = \mathbb{F}_4$) and
   $H = \mathbb{F}_4^\times$ ($|H| = 3$, $t = 1$), the exact redundancy is $6 > 4 = t \sqrt{N}$.
3. **Corollary 3.13 (`cor:fvy`, literal $t\sqrt{N}$ bound)**:
   for every $\alpha \in (0, 1/2)$, $\varepsilon > 0$, and $N_0 \in \mathbb{N}$, there exist
   arbitrarily large $q$-ary wedge-lifted codes of length $N = q^2 \ge N_0$ with the $t$-DRGP for
   $N^{\alpha - \varepsilon} \le t \le N^{\alpha + \varepsilon}$ and redundancy at most
   $t q = t\sqrt{N}$, proved by refining the bad-monomial count via slice overlaps for dyadic
   factor subgroups.

## Main declarations

* `Papers.arxiv_2011_12435.badMonomialSet_unitCosets_eq_cosetBadPairFinset`,
  `Papers.arxiv_2011_12435.card_badMonomialSet_unitCosets_eq`.
* `Papers.arxiv_2011_12435.coset_wedgeLiftedCode_drgp_and_codeRedundancy_le`,
  `Papers.arxiv_2011_12435.counterexample_cor_fvy_zero_q_four`,
  `Papers.arxiv_2011_12435.exists_wedgeLiftedCode_fvy_tradeoff`.

## Source correspondence

* `cosets.tex`, lines 61–86 (Corollary 3.12 /
  and Corollary 3.13 / ).

## Formalization Notes

* Corollary 3.12 (, `cosets.tex` lines 62–73)
  states that for $t = (q - 1) / |H|$, the $(\mathcal{H}, q)$ wedge-lifted code has redundancy at
  most $t\sqrt{N}$. Its proof counts $(q - 1) / |H|$ multiples of $|H|$ in $\{0, \dots, q - 1\}$
  instead of $(q - 1) / |H| + 1$ (omitting $0$). For $q = 4$ ($F = \mathbb{F}_4$) and
  $H = \mathbb{F}_4^\times$ ($|H| = 3$, $t = 1$), the true redundancy is $6 > 4 = t\sqrt{N}$
  (`counterexample_cor_fvy_zero_q_four`); the sharp general bound is $(t + 1)\sqrt{N}$
  (`coset_wedgeLiftedCode_drgp_and_codeRedundancy_le`). Corollary 3.13
  nevertheless holds literally as stated with redundancy at most $t\sqrt{N}$
  (`exists_wedgeLiftedCode_fvy_tradeoff`), using `card_cosetBadPairFinset_dyadic_le`.
-/

public section

noncomputable section

open Finset MvPolynomial Polynomial Submodule
open scoped BigOperators

namespace Papers.arxiv_2011_12435

/-! ### 1. Bridge Between Wedge-Bad Monomials and Coset-Bad Exponent Pairs -/

section BadMonomialBridge

/-- Over a finite field $F$ of characteristic $2$ and a subgroup $H \le F^\times$, the set of
$(\mathcal{H}, |F|)$-bad exponent pairs in $\{0, \dots, |F| - 1\}^2$ for
$\mathcal{H} = \{g H : g \in F^\times\}$ coincides with `cosetBadPairFinset |F| |H|`. -/
theorem badMonomialSet_unitCosets_eq_cosetBadPairFinset
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (H : Subgroup Fˣ) [Fintype H] :
    badMonomialSet F (unitCosets F H) =
      cosetBadPairFinset (Fintype.card F) (Fintype.card H) := by
  ext ⟨a, b⟩
  rw [mem_badMonomialSet_iff, mem_cosetBadPairFinset_iff]
  refine and_congr_right fun ha_lt ↦ and_congr_right fun hb_lt ↦ ?_
  have ha : a ≤ Fintype.card F - 1 := Nat.le_sub_one_of_lt ha_lt
  have hb : b ≤ Fintype.card F - 1 := Nat.le_sub_one_of_lt hb_lt
  rw [isWedgeBadMonomial_unitCosets_iff H ha hb, isCosetBadPair_iff]
  exact ⟨fun h ↦ ⟨ha, hb, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- The number of $(\mathcal{H}, |F|)$-bad monomials for $\mathcal{H} = \{g H : g \in F^\times\}$
equals `#(cosetBadPairFinset |F| |H|)`. -/
theorem card_badMonomialSet_unitCosets_eq
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (H : Subgroup Fˣ) [Fintype H] :
    #(badMonomialSet F (unitCosets F H)) =
      #(cosetBadPairFinset (Fintype.card F) (Fintype.card H)) :=
  congrArg Finset.card (badMonomialSet_unitCosets_eq_cosetBadPairFinset H)

end BadMonomialBridge

/-! ### 2. Repaired Corollary 3.12 (`cor:fvy-0`), $q = 4$ Counterexample, and Corollary 3.13 -/

section CosetTradeoffAndCounterexample

private lemma exists_card_eq_two_pow_of_charTwo (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ Fintype.card F = 2 ^ ℓ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  exact ⟨n, n.2, hn⟩

private lemma exists_subgroup_card_eq_of_dvd {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hG_ne : Nat.card G ≠ 0 := Nat.ne_of_gt Nat.card_pos
  refine ⟨Subgroup.zpowers (g ^ (Nat.card G / m)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm_dvd),
    Nat.div_div_self hm_dvd hG_ne]

/-- **Repaired Corollary 3.12 (`cor:fvy-0`)**: let $H \le F^\times$ be a subgroup of a finite field
$F$ of characteristic $2$, $\mathcal{H} = \{g H : g \in F^\times\}$, and
$t = (|F| - 1) / |H|$. Then the $(\mathcal{H}, |F|)$ wedge-lifted code satisfies the $t$-DRGP
and has redundancy at most $(t + 1) |F|$. -/
theorem coset_wedgeLiftedCode_drgp_and_codeRedundancy_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (H : Subgroup Fˣ) [Fintype H] :
    let t := (Fintype.card F - 1) / Fintype.card H
    HasDisjointRepairGroupProperty (wedgeLiftedCode F (unitCosets F H) : Set ((F × F) → F)) t ∧
    codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤ (t + 1) * Fintype.card F := by
  let _ : DecidableEq F := Classical.decEq F
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← card_unitCosets F H]
    exact hasDisjointRepairGroupProperty_wedgeLiftedCode
      (pairwiseDisjoint_unitCosets F H) (fun C hC ↦ odd_card_mem_unitCosets hC)
  · obtain ⟨ℓ, hℓ, hq⟩ := exists_card_eq_two_pow_of_charTwo F
    have hdvd : Fintype.card H ∣ Fintype.card F - 1 := by
      rw [← Fintype.card_units F]
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
    calc
      codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤
          #(badMonomialSet F (unitCosets F H)) :=
        codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet F (unitCosets F H)
      _ = #(cosetBadPairFinset (Fintype.card F) (Fintype.card H)) :=
        card_badMonomialSet_unitCosets_eq H
      _ ≤ ((Fintype.card F - 1) / Fintype.card H + 1) * Fintype.card F :=
        card_cosetBadPairFinset_le hℓ hq Fintype.card_pos hdvd

private lemma sum_univ_pow_f4_table {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : Fintype.card F = 4) :
    (∑ T : F, T) = 0 ∧ (∑ T : F, T ^ 2) = 0 ∧ (∑ T : F, T ^ 3) = 1 ∧
    (∑ T : F, T ^ 4) = 0 ∧ (∑ T : F, T ^ 5) = 0 ∧ (∑ T : F, T ^ 6) = 1 := by
  classical
  have hcard_zero : (Fintype.card F : F) = 0 := by
    have hnsmul : Fintype.card F • (1 : F) = 0 := card_nsmul_eq_zero
    rwa [nsmul_eq_mul, mul_one] at hnsmul
  have hsum1 : (∑ T : F, T) = 0 := by
    obtain ⟨b, hb0, hb1⟩ : ∃ b : F, b ≠ 0 ∧ b ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
        intro x _
        by_cases hx0 : x = 0 <;> simp [hx0, hall]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hq] at hle
      have hle2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_insert_le _ _
      omega
    have hshift : b * ∑ T : F, T = ∑ T : F, T := by
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective (fun T : F ↦ b * T) (MulAction.bijective (Units.mk0 b hb0))
        _ _ fun _ ↦ rfl
    have hmul : (b - 1) * ∑ T : F, T = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hb1)
  have hsum2 : (∑ T : F, T ^ 2) = 0 := by
    have hsq_finset : ∀ s : Finset F, (∑ T ∈ s, T) ^ 2 = ∑ T ∈ s, T ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        have hexp : (a + ∑ T ∈ s, T) ^ 2 =
            a ^ 2 + ((2 : ℕ) : F) * a * (∑ T ∈ s, T) + (∑ T ∈ s, T) ^ 2 := by
          norm_num
          ring
        rw [hexp, CharP.cast_eq_zero F 2]
        ring
    have hsq : (∑ T : F, T ^ 2) = (∑ T : F, T) ^ 2 := (hsq_finset Finset.univ).symm
    rw [hsq, hsum1, zero_pow (by decide)]
  have hsum3 : (∑ T : F, T ^ 3) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow (by decide), zero_add]
    have hterm : ∀ T ∈ (Finset.univ : Finset F).erase 0, T ^ 3 = 1 := fun T hT ↦ by
      have hpow := FiniteField.pow_card_sub_one_eq_one T (Finset.mem_erase.mp hT).1
      rwa [hq] at hpow
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hq, nsmul_eq_mul, mul_one, Nat.cast_sub (by decide : 1 ≤ 4), Nat.cast_one]
    have h4 : ((4 : ℕ) : F) = 0 := by simpa [hq] using hcard_zero
    rw [h4, zero_sub]
    exact CharTwo.neg_eq (1 : F)
  have hpow4 : ∀ T : F, T ^ 4 = T := fun T ↦ by
    have h := FiniteField.pow_card T
    rwa [hq] at h
  have hsum4 : (∑ T : F, T ^ 4) = 0 := by simp_rw [hpow4, hsum1]
  have hsum5 : (∑ T : F, T ^ 5) = 0 := by
    have h5 : ∀ T : F, T ^ 5 = T ^ 2 := fun T ↦ by
      calc
        T ^ 5 = T ^ 4 * T := by ring
        _ = T * T := by rw [hpow4]
        _ = T ^ 2 := by ring
    simp_rw [h5, hsum2]
  have hsum6 : (∑ T : F, T ^ 6) = 1 := by
    have h6 : ∀ T : F, T ^ 6 = T ^ 3 := fun T ↦ by
      calc
        T ^ 6 = T ^ 4 * T ^ 2 := by ring
        _ = T * T ^ 2 := by rw [hpow4]
        _ = T ^ 3 := by ring
    simp_rw [h6, hsum3]
  exact ⟨hsum1, hsum2, hsum3, hsum4, hsum5, hsum6⟩

private lemma sum_unitCoset_eq {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) (f : F → F) :
    (∑ x ∈ unitCoset F H g, f x) = ∑ α : H, f ((g * α.1 : Fˣ) : F) := by
  symm
  refine Finset.sum_bij (fun (α : H) _ ↦ ((g * α.1 : Fˣ) : F)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro α _
    rw [mem_unitCoset_iff]
    exact ⟨α.1, α.2, rfl⟩
  · intro α₁ _ α₂ _ hEq
    exact Subtype.ext (mul_left_cancel (Units.ext hEq))
  · intro x hx
    rw [mem_unitCoset_iff] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    exact ⟨⟨α, hα⟩, Finset.mem_univ _, rfl⟩

private lemma wedgeRestriction_unitCoset_one {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) [Fintype H] (P : MvPolynomial (Fin 2) F) (p : F × F) :
    wedgeRestriction P (unitCoset F H 1) p =
      ∑ α : H, ∑ T : F, evalBivar F P (wedgeLine p ((α.1 : Fˣ) : F) T) := by
  rw [wedgeRestriction_def, sum_unitCoset_eq]
  simp [one_mul]

private lemma sq_add_charTwo {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  calc
    (x + y) ^ 2 = x ^ 2 + ((2 : ℕ) : F) * x * y + y ^ 2 := by
      norm_num
      ring
    _ = x ^ 2 + y ^ 2 := by rw [h2]; ring

private lemma cube_add_charTwo {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
  have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  calc
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 +
        ((2 : ℕ) : F) * (x ^ 2 * y + x * y ^ 2) := by
      norm_num
      ring
    _ = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by rw [h2]; ring

private lemma wedgeRestriction_top_f4_eq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : Fintype.card F = 4) {a b : ℕ} (ha : a < 4) (hb : b < 4) (p : F × F) :
    let H : Subgroup Fˣ := ⊤
    let _ : Fintype H := Fintype.ofFinite H
    wedgeRestriction (bivarMonomial F a b) (unitCoset F H 1) p =
      if (a, b) = (0, 3) ∨ (a, b) = (3, 0) then 1
      else if (a, b) = (1, 3) then p.1
      else if (a, b) = (3, 1) then p.2
      else if (a, b) = (2, 3) then p.1 ^ 2
      else if (a, b) = (3, 2) then p.2 ^ 2
      else if (a, b) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
      else 0 := by
  dsimp only
  let _ : DecidableEq F := Classical.decEq F
  let H : Subgroup Fˣ := ⊤
  let _ : Fintype H := Fintype.ofFinite H
  have hcardH : Fintype.card H = 3 := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Subgroup.topEquiv (G := Fˣ)).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  have h3_cast : (3 : F) = 1 := by
    have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
    calc
      (3 : F) = ((2 : ℕ) : F) + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  have hcardH_cast : (Fintype.card (⊤ : Subgroup Fˣ) : F) = 1 := by
    rw [hcardH, Nat.cast_ofNat, h3_cast]
  have hunitCosets_eq : unitCosets F H = {unitCoset F H 1} := by
    ext C
    simp only [mem_unitCosets_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ⟨1, h.symm⟩⟩
    rintro ⟨g, rfl⟩
    ext x
    simp only [mem_unitCoset_iff]
    exact ⟨fun ⟨α, _, hα⟩ ↦ ⟨g * α, Subgroup.mem_top _, by simpa using hα⟩,
      fun ⟨α, _, hα⟩ ↦ ⟨g⁻¹ * α, Subgroup.mem_top _, by simpa [mul_assoc] using hα⟩⟩
  obtain ⟨hsum1, hsum2, hsum3, hsum4, hsum5, hsum6⟩ := sum_univ_pow_f4_table hq
  have hsum_u1 : (∑ α : (⊤ : Subgroup Fˣ), ((α.1 : Fˣ) : F)) = 0 := by
    have := sum_subgroup_pow_eq (⊤ : Subgroup Fˣ) 1
    rw [hcardH] at this
    simpa using this
  have hsum_u2 : (∑ α : (⊤ : Subgroup Fˣ), ((α.1 : Fˣ) : F) ^ 2) = 0 := by
    have := sum_subgroup_pow_eq (⊤ : Subgroup Fˣ) 2
    rw [hcardH] at this
    simpa using this
  have hcoset43 : ∀ x < 4, ∀ y < 4, (x, y) ∈ cosetBadPairFinset 4 3 ↔
      (x, y) ∈ ({(0, 3), (3, 0), (1, 3), (3, 1), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := by
    have hall : ∀ x ∈ Finset.range 4, ∀ y ∈ Finset.range 4,
        (x ≤ 3 ∧ y ≤ 3 ∧ x ||| y = 3 ∧
          ∀ r < 2, ∀ s < 2, ∀ j < 1,
            ¬(y.testBit (r * 1 + j) = true ∧ x.testBit (s * 1 + j) = true ∧
              x.testBit (r * 1 + j) = false ∧ y.testBit (s * 1 + j) = false)) ↔
        ((x, y) = (0, 3) ∨ (x, y) = (3, 0) ∨ (x, y) = (1, 3) ∨ (x, y) = (3, 1) ∨
          (x, y) = (2, 3) ∨ (x, y) = (3, 2) ∨ (x, y) = (3, 3)) := by
      decide
    intro x hx y hy
    have hblk := isCosetBadPair_block_iff (ℓ' := 1) (d := 2) (q := 4) (m := 3) (a := x) (b := y)
      (by decide) (by decide) (by decide) (by decide)
    rw [mem_cosetBadPairFinset_iff, hblk]
    simpa only [Finset.mem_insert, Finset.mem_singleton, hx, hy, true_and] using
      hall x (Finset.mem_range.mpr hx) y (Finset.mem_range.mpr hy)
  by_cases hbad : IsCosetBadPair 4 3 a b
  · have hcases : (a, b) ∈
        ({(0, 3), (3, 0), (1, 3), (3, 1), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) :=
      (hcoset43 a ha b hb).mp (mem_cosetBadPairFinset_iff.mpr ⟨ha, hb, hbad⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · have hite :
          (if ((0, 3) : ℕ × ℕ) = (0, 3) ∨ ((0, 3) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((0, 3) : ℕ × ℕ) = (1, 3) then p.1
           else if ((0, 3) : ℕ × ℕ) = (3, 1) then p.2
           else if ((0, 3) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((0, 3) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((0, 3) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = 1 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 0 3)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) = 1 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, pow_zero, one_mul, wedgeLine_apply]
        let e : F ≃ F :=
          (Equiv.mulLeft₀ ((α.1 : Fˣ) : F) α.1.ne_zero).trans
            (Equiv.addRight (p.2 - ((α.1 : Fˣ) : F) * p.1))
        have hbij :
            (∑ T : F, (((α.1 : Fˣ) : F) * (T - p.1) + p.2) ^ 3) = ∑ S : F, S ^ 3 :=
          Fintype.sum_bijective e e.bijective _ _ fun T ↦ by
            dsimp [e]
            simp only [Equiv.mulLeft₀_apply]
            congr 1
            ring
        rw [hbij, hsum3]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, mul_one]
    · have hite :
          (if ((3, 0) : ℕ × ℕ) = (0, 3) ∨ ((3, 0) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((3, 0) : ℕ × ℕ) = (1, 3) then p.1
           else if ((3, 0) : ℕ × ℕ) = (3, 1) then p.2
           else if ((3, 0) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((3, 0) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((3, 0) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = 1 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 3 0)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) = 1 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, pow_zero, mul_one, wedgeLine_apply, hsum3]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, mul_one]
    · have hite :
          (if ((1, 3) : ℕ × ℕ) = (0, 3) ∨ ((1, 3) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((1, 3) : ℕ × ℕ) = (1, 3) then p.1
           else if ((1, 3) : ℕ × ℕ) = (3, 1) then p.2
           else if ((1, 3) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((1, 3) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((1, 3) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = p.1 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 1 3)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) = p.1 + ((α.1 : Fˣ) : F) ^ 2 * p.2 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, pow_one, wedgeLine_apply]
        set u : F := ((α.1 : Fˣ) : F)
        have hu3 : u ^ 3 = 1 := by
          have hpow := FiniteField.pow_card_sub_one_eq_one u α.1.ne_zero
          rwa [hq] at hpow
        have hpoly : ∀ T : F,
            T * (u * (T - p.1) + p.2) ^ 3 =
              u ^ 3 * T ^ 4 + (u ^ 3 * p.1 + u ^ 2 * p.2) * T ^ 3 +
                (u ^ 3 * p.1 ^ 2 + u * p.2 ^ 2) * T ^ 2 +
                (u * p.1 + p.2) ^ 3 * T := by
          intro T
          have hlin : u * (T - p.1) + p.2 = u * T + (u * p.1 + p.2) := by
            rw [CharTwo.sub_eq_add]
            ring
          rw [hlin, cube_add_charTwo, sq_add_charTwo]
          ring
        simp only [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum4, hsum2, hsum3, hu3]
        rw [← Finset.mul_sum, hsum1]
        ring
      simp only [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u2, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, one_mul]
    · have hite :
          (if ((3, 1) : ℕ × ℕ) = (0, 3) ∨ ((3, 1) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((3, 1) : ℕ × ℕ) = (1, 3) then p.1
           else if ((3, 1) : ℕ × ℕ) = (3, 1) then p.2
           else if ((3, 1) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((3, 1) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((3, 1) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = p.2 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 3 1)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) = p.2 + ((α.1 : Fˣ) : F) * p.1 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, pow_one, wedgeLine_apply]
        set u : F := ((α.1 : Fˣ) : F)
        have hpoly : ∀ T : F,
            T ^ 3 * (u * (T - p.1) + p.2) = u * T ^ 4 + (p.2 + u * p.1) * T ^ 3 := fun T ↦ by
          rw [CharTwo.sub_eq_add]
          ring
        simp only [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, hsum4, hsum3]
        ring
      simp only [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u1, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, one_mul]
    · have hite :
          (if ((2, 3) : ℕ × ℕ) = (0, 3) ∨ ((2, 3) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((2, 3) : ℕ × ℕ) = (1, 3) then p.1
           else if ((2, 3) : ℕ × ℕ) = (3, 1) then p.2
           else if ((2, 3) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((2, 3) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((2, 3) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = p.1 ^ 2 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 2 3)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) =
              p.1 ^ 2 + ((α.1 : Fˣ) : F) * p.2 ^ 2 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, wedgeLine_apply]
        set u : F := ((α.1 : Fˣ) : F)
        have hu3 : u ^ 3 = 1 := by
          have hpow := FiniteField.pow_card_sub_one_eq_one u α.1.ne_zero
          rwa [hq] at hpow
        have hpoly : ∀ T : F,
            T ^ 2 * (u * (T - p.1) + p.2) ^ 3 =
              u ^ 3 * T ^ 5 + (u ^ 3 * p.1 + u ^ 2 * p.2) * T ^ 4 +
                (u ^ 3 * p.1 ^ 2 + u * p.2 ^ 2) * T ^ 3 +
                (u * p.1 + p.2) ^ 3 * T ^ 2 := by
          intro T
          have hlin : u * (T - p.1) + p.2 = u * T + (u * p.1 + p.2) := by
            rw [CharTwo.sub_eq_add]
            ring
          rw [hlin, cube_add_charTwo, sq_add_charTwo]
          ring
        simp only [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum5, hsum4, hsum2, hsum3, hu3]
        ring
      simp only [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u1, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, one_mul]
    · have hite :
          (if ((3, 2) : ℕ × ℕ) = (0, 3) ∨ ((3, 2) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((3, 2) : ℕ × ℕ) = (1, 3) then p.1
           else if ((3, 2) : ℕ × ℕ) = (3, 1) then p.2
           else if ((3, 2) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((3, 2) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((3, 2) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = p.2 ^ 2 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 3 2)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) =
              p.2 ^ 2 + ((α.1 : Fˣ) : F) ^ 2 * p.1 ^ 2 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, wedgeLine_apply]
        set u : F := ((α.1 : Fˣ) : F)
        have hpoly : ∀ T : F,
            T ^ 3 * (u * (T - p.1) + p.2) ^ 2 =
              u ^ 2 * T ^ 5 + (p.2 ^ 2 + u ^ 2 * p.1 ^ 2) * T ^ 3 := fun T ↦ by
          have hlin : u * (T - p.1) + p.2 = u * T + (u * p.1 + p.2) := by
            rw [CharTwo.sub_eq_add]
            ring
          rw [hlin, sq_add_charTwo, sq_add_charTwo]
          ring
        simp only [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, hsum5, hsum3]
        ring
      simp only [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u2, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, one_mul]
    · have hite :
          (if ((3, 3) : ℕ × ℕ) = (0, 3) ∨ ((3, 3) : ℕ × ℕ) = (3, 0) then (1 : F)
           else if ((3, 3) : ℕ × ℕ) = (1, 3) then p.1
           else if ((3, 3) : ℕ × ℕ) = (3, 1) then p.2
           else if ((3, 3) : ℕ × ℕ) = (2, 3) then p.1 ^ 2
           else if ((3, 3) : ℕ × ℕ) = (3, 2) then p.2 ^ 2
           else if ((3, 3) : ℕ × ℕ) = (3, 3) then 1 + p.1 ^ 3 + p.2 ^ 3
           else 0) = 1 + p.1 ^ 3 + p.2 ^ 3 := by simp
      rw [hite, wedgeRestriction_unitCoset_one]
      have hinner : ∀ α : H,
          (∑ T : F, evalBivar F (bivarMonomial F 3 3)
            (wedgeLine p ((α.1 : Fˣ) : F) T)) =
              1 + (p.2 + ((α.1 : Fˣ) : F) * p.1) ^ 3 := fun α ↦ by
        simp only [evalBivar_bivarMonomial, wedgeLine_apply]
        set u : F := ((α.1 : Fˣ) : F)
        have hu3 : u ^ 3 = 1 := by
          have hpow := FiniteField.pow_card_sub_one_eq_one u α.1.ne_zero
          rwa [hq] at hpow
        have hpoly : ∀ T : F,
            T ^ 3 * (u * (T - p.1) + p.2) ^ 3 =
              u ^ 3 * T ^ 6 + (u ^ 3 * p.1 + u ^ 2 * p.2) * T ^ 5 +
                (u ^ 3 * p.1 ^ 2 + u * p.2 ^ 2) * T ^ 4 +
                (p.2 + u * p.1) ^ 3 * T ^ 3 := by
          intro T
          have hlin : u * (T - p.1) + p.2 = u * T + (u * p.1 + p.2) := by
            rw [CharTwo.sub_eq_add]
            ring
          rw [hlin, cube_add_charTwo, sq_add_charTwo]
          ring
        simp only [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum6, hsum5, hsum4, hsum3, hu3]
        ring
      simp only [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcardH_cast, one_mul]
      by_cases hx0 : p.1 = 0
      · simp only [hx0, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcardH_cast, one_mul, zero_pow (by decide : 3 ≠ 0)]
      · have hbij :
            (∑ α : H, (p.2 + ((α.1 : Fˣ) : F) * p.1) ^ 3) =
              ∑ z ∈ (Finset.univ : Finset F).erase p.2, z ^ 3 := by
          refine Finset.sum_nbij (fun α : H ↦ p.2 + ((α.1 : Fˣ) : F) * p.1) ?_ ?_ ?_
            (fun _ _ ↦ rfl)
          · intro α _
            rw [Finset.mem_erase]
            refine ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
            have hmul : ((α.1 : Fˣ) : F) * p.1 = 0 := by
              have hsub : (p.2 + ((α.1 : Fˣ) : F) * p.1) - p.2 = 0 := sub_eq_zero.mpr hEq
              simpa using hsub
            exact (mul_eq_zero.mp hmul).elim α.1.ne_zero hx0
          · intro α₁ _ α₂ _ hEq
            have hmul : (((α₁.1 : Fˣ) : F) - ((α₂.1 : Fˣ) : F)) * p.1 = 0 := by
              linear_combination hEq
            have hu_eq : ((α₁.1 : Fˣ) : F) = ((α₂.1 : Fˣ) : F) :=
              sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx0)
            exact Subtype.ext (Units.ext hu_eq)
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_erase] at hz
            let u : Fˣ := Units.mk0 ((z - p.2) * p.1⁻¹)
              (mul_ne_zero (sub_ne_zero.mpr hz.1) (inv_ne_zero hx0))
            refine ⟨⟨u, Subgroup.mem_top u⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            dsimp only [u, Units.val_mk0]
            rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one, add_sub_cancel]
        rw [hbij]
        have herase : (∑ z ∈ (Finset.univ : Finset F).erase p.2, z ^ 3) + p.2 ^ 3 = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ p.2), hsum3]
        have hx3 : p.1 ^ 3 = 1 := by
          have hpow := FiniteField.pow_card_sub_one_eq_one p.1 hx0
          rwa [hq] at hpow
        have hgoal : (∑ z ∈ (Finset.univ : Finset F).erase p.2, z ^ 3) = p.2 ^ 3 + 1 := by
          have hchar : p.2 ^ 3 + p.2 ^ 3 = 0 := CharTwo.add_self_eq_zero _
          linear_combination herase - hchar
        rw [hgoal, hx3]
        ring
  · have hnotMem : (a, b) ∉ badMonomialSet F (unitCosets F H) := by
      rw [badMonomialSet_unitCosets_eq_cosetBadPairFinset, hq, hcardH, mem_cosetBadPairFinset_iff]
      tauto
    have hnotBad : ¬ IsWedgeBadMonomial F (unitCosets F H) a b := by
      rw [mem_badMonomialSet_iff, hq] at hnotMem
      tauto
    have hzero : wedgeRestriction (bivarMonomial F a b) (unitCoset F H 1) p = 0 := by
      by_contra hne
      exact hnotBad
        (isWedgeBadMonomial_iff.mpr ⟨unitCoset F H 1, by simp [hunitCosets_eq], p, hne⟩)
    have hnotCases :
        ¬ ((a, b) ∈ ({(0, 3), (3, 0), (1, 3), (3, 1), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ))) :=
      fun hmem ↦ hbad (mem_cosetBadPairFinset_iff.mp ((hcoset43 a ha b hb).mpr hmem)).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnotCases
    push Not at hnotCases
    rcases hnotCases with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [hzero]
    simp [h1, h2, h3, h4, h5, h6, h7]

private lemma coeff_bivarMonomial_eq_ite (F : Type*) [CommSemiring F] (a b a' b' : ℕ) :
    (bivarMonomial F a b).coeff (Finsupp.equivFunOnFinite.symm ![a', b']) =
      if (a, b) = (a', b') then 1 else 0 := by
  rw [bivarMonomial_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have hne : Finsupp.equivFunOnFinite.symm ![a, b] ≠
        (Finsupp.equivFunOnFinite.symm ![a', b'] : Fin 2 →₀ ℕ) := by
      intro hEq
      have ha : a = a' := by simpa using congrFun (congrArg DFunLike.coe hEq) 0
      have hb : b = b' := by simpa using congrFun (congrArg DFunLike.coe hEq) 1
      exact h (Prod.ext ha hb)
    rw [ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq hne),
      ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq h)]

/-- **Counterexample to the unadjusted bound in Corollary 3.12 (`cor:fvy-0`)**:
for $q = 4$ ($F = \mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$) and $H = \mathbb{F}_4^\times$
($|H| = 3$, $t = (q - 1) / |H| = 1$), the $(\mathcal{H}, 4)$ wedge-lifted code has block length
$16$ and exact redundancy $6$, violating $K^\perp \le t\sqrt{N} = 4$. (There are $7$ bad monomials
$Y^3, X^3, X Y^3, X^3 Y, X^2 Y^3, X^3 Y^2, X^3 Y^3$, with $X^3 + Y^3$ lying in the code.) -/
theorem counterexample_cor_fvy_zero_q_four :
    let F := GaloisField 2 2
    let _ : Fintype F := Fintype.ofFinite F
    let H : Subgroup Fˣ := ⊤
    let _ : Fintype H := Fintype.ofFinite H
    let t := (Fintype.card F - 1) / Fintype.card H
    Fintype.card F = 4 ∧
    Fintype.card H = 3 ∧
    t = 1 ∧
    codeRedundancy (wedgeLiftedCode F (unitCosets F H)) = 6 ∧
    ¬ (codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤ t * Fintype.card F) := by
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  let H : Subgroup Fˣ := ⊤
  let _ : Fintype H := Fintype.ofFinite H
  have hq : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcardH : Fintype.card H = 3 := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Subgroup.topEquiv (G := Fˣ)).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  have ht : (Fintype.card F - 1) / Fintype.card H = 1 := by
    rw [hq, hcardH]
  have hunitCosets_eq : unitCosets F H = {unitCoset F H 1} := by
    ext C
    simp only [mem_unitCosets_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ⟨1, h.symm⟩⟩
    rintro ⟨g, rfl⟩
    ext x
    simp only [mem_unitCoset_iff]
    exact ⟨fun ⟨α, _, hα⟩ ↦ ⟨g * α, Subgroup.mem_top _, by simpa using hα⟩,
      fun ⟨α, _, hα⟩ ↦ ⟨g⁻¹ * α, Subgroup.mem_top _, by simpa [mul_assoc] using hα⟩⟩
  let W : TauCeti.reducedMvPolySubmodule F 2 →ₗ[F] ((F × F) → F) :=
    { toFun := fun P p ↦ wedgeRestriction P.1 (unitCoset F H 1) p
      map_add' := fun P Q ↦ by ext p; exact wedgeRestriction_add P.1 Q.1 _ p
      map_smul' := fun c P ↦ by ext p; exact wedgeRestriction_smul c P.1 _ p }
  have hcode_eq :
      wedgeLiftedCode F (unitCosets F H) =
        (LinearMap.ker W).map (reducedBivarEvalEquiv F).toLinearMap := by
    ext c
    rw [mem_wedgeLiftedCode_iff_reduced, Submodule.mem_map]
    constructor
    · rintro ⟨P, hP_red, hP_van, rfl⟩
      refine ⟨⟨P, hP_red⟩, ?_, by ext p; simp⟩
      rw [LinearMap.mem_ker]
      ext p
      exact hP_van (unitCoset F H 1) (by simp [hunitCosets_eq]) p
    · rintro ⟨P, hP_ker, rfl⟩
      refine ⟨P.1, P.2, ?_, by ext p; simp⟩
      intro C hC p
      rw [hunitCosets_eq, Finset.mem_singleton] at hC
      subst hC
      exact congrFun (LinearMap.mem_ker.mp hP_ker) p
  have hfinrank_code :
      Module.finrank F (wedgeLiftedCode F (unitCosets F H)) =
        Module.finrank F (LinearMap.ker W) := by
    rw [hcode_eq]
    exact (Submodule.equivMapOfInjective (reducedBivarEvalEquiv F).toLinearMap
      (reducedBivarEvalEquiv F).injective (LinearMap.ker W)).symm.finrank_eq
  have hfinrank_dom : Module.finrank F (TauCeti.reducedMvPolySubmodule F 2) = 16 := by
    rw [(reducedBivarEvalEquiv F).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, hq]
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker W
  have hmem_deg : ∀ {a b : ℕ}, a < 4 → b < 4 →
      bivarMonomial F a b ∈ TauCeti.reducedMvPolySubmodule F 2 := fun ha hb ↦
    bivarMonomial_mem_reducedMvPolySubmodule (hq ▸ ha) (hq ▸ hb)
  let Q : Fin 6 → TauCeti.reducedMvPolySubmodule F 2
    | 0 => ⟨bivarMonomial F 0 0, hmem_deg (by decide) (by decide)⟩
    | 1 => ⟨bivarMonomial F 1 0, hmem_deg (by decide) (by decide)⟩
    | 2 => ⟨bivarMonomial F 0 1, hmem_deg (by decide) (by decide)⟩
    | 3 => ⟨bivarMonomial F 2 0, hmem_deg (by decide) (by decide)⟩
    | 4 => ⟨bivarMonomial F 0 2, hmem_deg (by decide) (by decide)⟩
    | 5 => ⟨bivarMonomial F 0 0 + bivarMonomial F 3 0 + bivarMonomial F 0 3,
        Submodule.add_mem _ (Submodule.add_mem _
          (hmem_deg (by decide) (by decide)) (hmem_deg (by decide) (by decide)))
          (hmem_deg (by decide) (by decide))⟩
  let v : Fin 6 → ((F × F) → F) := fun k ↦ reducedBivarEvalEquiv F (Q k)
  have hW_mon : ∀ (a b : ℕ) (ha : a < 4) (hb : b < 4),
      W ⟨bivarMonomial F a b, hmem_deg ha hb⟩ ∈ Submodule.span F (Set.range v) := by
    intro a b ha hb
    have hweq :
        W ⟨bivarMonomial F a b, hmem_deg ha hb⟩ =
          if (a, b) = (0, 3) ∨ (a, b) = (3, 0) then v 0
          else if (a, b) = (1, 3) then v 1
          else if (a, b) = (3, 1) then v 2
          else if (a, b) = (2, 3) then v 3
          else if (a, b) = (3, 2) then v 4
          else if (a, b) = (3, 3) then v 5
          else 0 := by
      ext p
      dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
      rw [wedgeRestriction_top_f4_eq hq ha hb p]
      split_ifs <;> simp [v, Q, bivarMonomial_def]
    rw [hweq]
    split_ifs
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.zero_mem _
  have hrange_eq : LinearMap.range W = Submodule.span F (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨P, rfl⟩
      have hP_sum : P.1 =
          ∑ d ∈ P.1.support.attach, P.1.coeff d.1 • bivarMonomial F (d.1 0) (d.1 1) := by
        rw [Finset.sum_attach P.1.support
          (fun d ↦ P.1.coeff d • bivarMonomial F (d 0) (d 1))]
        conv_lhs => rw [P.1.as_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd_eq : Finsupp.equivFunOnFinite.symm ![d 0, d 1] = d := by
          refine Finsupp.ext fun j ↦ ?_
          fin_cases j <;> rfl
        rw [bivarMonomial_eq_monomial, hd_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hWP : W P =
          ∑ d ∈ P.1.support.attach, P.1.coeff d.1 • W ⟨bivarMonomial F (d.1 0) (d.1 1),
            hmem_deg (hq ▸ TauCeti.mem_reducedMvPolySubmodule_iff.mp P.2 d.1 d.2 0)
              (hq ▸ TauCeti.mem_reducedMvPolySubmodule_iff.mp P.2 d.1 d.2 1)⟩ := by
        ext p
        dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        conv_lhs => rw [hP_sum]
        rw [wedgeRestriction_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [wedgeRestriction_smul, Pi.smul_apply, smul_eq_mul]
      rw [hWP]
      refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
      exact hW_mon (d.1 0) (d.1 1)
        (hq ▸ TauCeti.mem_reducedMvPolySubmodule_iff.mp P.2 d.1 d.2 0)
        (hq ▸ TauCeti.mem_reducedMvPolySubmodule_iff.mp P.2 d.1 d.2 1)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · refine ⟨⟨bivarMonomial F 0 3, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
      · refine ⟨⟨bivarMonomial F 1 3, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
      · refine ⟨⟨bivarMonomial F 3 1, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
      · refine ⟨⟨bivarMonomial F 2 3, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
      · refine ⟨⟨bivarMonomial F 3 2, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
      · refine ⟨⟨bivarMonomial F 3 3, hmem_deg (by decide) (by decide)⟩, ?_⟩
        ext p; dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        rw [wedgeRestriction_top_f4_eq hq (by decide) (by decide) p]
        simp [v, Q, bivarMonomial_def]
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly_zero : (∑ k : Fin 6, c k • (Q k).1) = 0 := by
      have hsub_zero : (∑ k : Fin 6, c k • Q k) = 0 := by
        apply (reducedBivarEvalEquiv F).injective
        rw [map_sum, map_zero]
        simpa [v] using hc
      exact congrArg Subtype.val hsub_zero
    have hcoeff : ∀ a' b' : ℕ,
        (∑ k : Fin 6, c k • (Q k).1).coeff (Finsupp.equivFunOnFinite.symm ![a', b']) = 0 :=
      fun a' b' ↦ by rw [hpoly_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hsum6_exp : ∀ a' b' : ℕ,
        (∑ k : Fin 6, c k • (Q k).1).coeff (Finsupp.equivFunOnFinite.symm ![a', b']) =
          c 0 * (if (0, 0) = (a', b') then (1 : F) else 0) +
          c 1 * (if (1, 0) = (a', b') then (1 : F) else 0) +
          c 2 * (if (0, 1) = (a', b') then (1 : F) else 0) +
          c 3 * (if (2, 0) = (a', b') then (1 : F) else 0) +
          c 4 * (if (0, 2) = (a', b') then (1 : F) else 0) +
          c 5 * ((if (0, 0) = (a', b') then (1 : F) else 0) +
            (if (3, 0) = (a', b') then (1 : F) else 0) +
            (if (0, 3) = (a', b') then (1 : F) else 0)) := by
      intro a' b'
      rw [Fin.sum_univ_six]
      dsimp only [Q]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        coeff_bivarMonomial_eq_ite]
    have h5 : c 5 = 0 := by
      have hm := hcoeff 3 0
      rw [hsum6_exp] at hm
      norm_num at hm
      exact hm
    have h4 : c 4 = 0 := by
      have hm := hcoeff 0 2
      rw [hsum6_exp, h5] at hm
      norm_num at hm
      exact hm
    have h3 : c 3 = 0 := by
      have hm := hcoeff 2 0
      rw [hsum6_exp, h5, h4] at hm
      norm_num at hm
      exact hm
    have h2 : c 2 = 0 := by
      have hm := hcoeff 0 1
      rw [hsum6_exp, h5, h4, h3] at hm
      norm_num at hm
      exact hm
    have h1 : c 1 = 0 := by
      have hm := hcoeff 1 0
      rw [hsum6_exp, h5, h4, h3, h2] at hm
      norm_num at hm
      exact hm
    have h0 : c 0 = 0 := by
      have hm := hcoeff 0 0
      rw [hsum6_exp, h5, h4, h3, h2, h1] at hm
      norm_num at hm
      exact hm
    intro k
    fin_cases k <;> assumption
  have hfinrank_range : Module.finrank F (LinearMap.range W) = 6 := by
    rw [hrange_eq, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hred : codeRedundancy (wedgeLiftedCode F (unitCosets F H)) = 6 := by
    rw [codeRedundancy_def, Fintype.card_prod, hq, hfinrank_code]
    omega
  refine ⟨hq, hcardH, ht, hred, ?_⟩
  rw [hred, ht, hq]
  omega

private lemma exists_dyadic_rpow_sandwich
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ a b n : ℕ,
      1 ≤ b ∧ a < 2 ^ b ∧ 1 ≤ n ∧
      let ℓ := 2 ^ b * n
      let N := 2 ^ (2 * ℓ)
      let t := (2 ^ ℓ - 1) / dyadicFactorProd a b n
      N₀ ≤ N ∧
      (N : ℝ) ^ (α - ε) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (N : ℝ) ^ (α + ε) ∧
      2 ^ (2 ^ (2 ^ b) - 1) ≤ t := by
  have hε'_pos : 0 < min (min (ε / 2) (α / 2)) ((1 / 2 - α) / 2) := by
    have : 0 < 1 / 2 - α := by linarith
    positivity
  set ε' : ℝ := min (min (ε / 2) (α / 2)) ((1 / 2 - α) / 2)
  have hε'_le_half : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε'_le_ε : ε' ≤ ε := by linarith
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (1 / ε')
  set b : ℕ := max b₀ 1
  have hb_pos : 1 ≤ b := le_max_right _ _
  have hinv_2b : 1 / (2 : ℝ) ^ b < ε' := by
    have hb_lt_pow : (b : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
    have hb₀_le : (b₀ : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have h2b_gt : 1 / ε' < (2 : ℝ) ^ b := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 < ε' * (2 : ℝ) ^ b := by
      have := (div_lt_iff₀ hε'_pos).mp h2b_gt
      linarith
    linarith
  have hx_pos : 0 < (1 - 2 * α) * (2 : ℝ) ^ b := by
    have : 0 < 1 - 2 * α := by linarith
    positivity
  set a : ℕ := Nat.floor ((1 - 2 * α) * (2 : ℝ) ^ b)
  have ha_le_x : (a : ℝ) ≤ (1 - 2 * α) * (2 : ℝ) ^ b := Nat.floor_le hx_pos.le
  have hx_lt_ha : (1 - 2 * α) * (2 : ℝ) ^ b < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha_lt_2b : a < 2 ^ b := by
    have : (a : ℝ) < (2 : ℝ) ^ b := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) b]
    exact_mod_cast this
  set n : ℕ := max (max (max N₀ (Nat.ceil (((b : ℝ) + 1) / ε'))) (b + 1 + 2 ^ (2 ^ b))) 1
  have hn_pos : 1 ≤ n := le_max_right _ _
  set ℓ : ℕ := 2 ^ b * n
  set N : ℕ := 2 ^ (2 * ℓ)
  set h : ℕ := dyadicFactorProd a b n
  set t : ℕ := (2 ^ ℓ - 1) / h
  have hℓ_pos : 1 ≤ ℓ := Nat.mul_pos Nat.one_le_two_pow hn_pos
  have hn_le_2ℓ : n ≤ 2 * ℓ := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    dsimp only [ℓ]
    nlinarith
  have hN₀_le : N₀ ≤ N := by
    have h1 : N₀ ≤ n :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    exact h1.trans (hn_le_2ℓ.trans (Nat.lt_two_pow_self (n := 2 * ℓ)).le)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := Nat.one_le_two_pow
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_real : (N : ℝ) = (2 : ℝ) ^ (2 * ℓ) := by exact_mod_cast rfl
  have h_exp_lo : α ≤ (1 - (a : ℝ) / (2 : ℝ) ^ b) / 2 := by
    have hdiv : (a : ℝ) / (2 : ℝ) ^ b ≤ 1 - 2 * α := (div_le_iff₀ (by positivity)).mpr ha_le_x
    linarith
  have h_exp_hi : (1 - (a : ℝ) / (2 : ℝ) ^ b) / 2 ≤ α + ε' / 2 := by
    have hdiv : 1 - 2 * α < ((a : ℝ) + 1) / (2 : ℝ) ^ b :=
      (lt_div_iff₀ (by positivity)).mpr hx_lt_ha
    have hsplit : ((a : ℝ) + 1) / (2 : ℝ) ^ b = (a : ℝ) / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b := by ring
    linarith
  have h_pow_rpow :
      (2 : ℝ) ^ ((2 ^ b - a) * n) = (N : ℝ) ^ ((1 - (a : ℝ) / (2 : ℝ) ^ b) / 2) := by
    rw [hN_real, ← Real.rpow_natCast (2 : ℝ) (2 * ℓ),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) ((2 ^ b - a) * n)]
    congr 1
    have hcast_sub : (((2 ^ b - a) * n : ℕ) : ℝ) = ((2 : ℝ) ^ b - (a : ℝ)) * (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub ha_lt_2b.le, Nat.cast_pow]
      norm_num
    have hcast_2ℓ : ((2 * ℓ : ℕ) : ℝ) = 2 * (2 : ℝ) ^ b * (n : ℝ) := by
      dsimp only [ℓ]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      norm_num
      ring
    rw [hcast_sub, hcast_2ℓ]
    have h2b_ne : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2b_ne]
  have ht_le_ε' : (t : ℝ) ≤ (N : ℝ) ^ (α + ε') := by
    have ht_nat : t ≤ 2 ^ ((2 ^ b - a) * n) := div_dyadicFactorProd_le ha_lt_2b
    calc
      (t : ℝ) ≤ (2 : ℝ) ^ ((2 ^ b - a) * n) := by exact_mod_cast ht_nat
      _ = (N : ℝ) ^ ((1 - (a : ℝ) / (2 : ℝ) ^ b) / 2) := h_pow_rpow
      _ ≤ (N : ℝ) ^ (α + ε') := Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith)
  have ht_hi : (t : ℝ) ≤ (N : ℝ) ^ (α + ε) :=
    ht_le_ε'.trans (Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith))
  have hb1_le_2ℓε' : ((b : ℝ) + 1) ≤ ((2 * ℓ : ℕ) : ℝ) * ε' := by
    have hn_ge_nat : Nat.ceil (((b : ℝ) + 1) / ε') ≤ n :=
      ((le_max_right N₀ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hn_ge : (Nat.ceil (((b : ℝ) + 1) / ε') : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge_nat
    have hb1_le_nε : (b : ℝ) + 1 ≤ (n : ℝ) * ε' :=
      (div_le_iff₀ hε'_pos).mp ((Nat.le_ceil _).trans hn_ge)
    have hn_real_le : (n : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast hn_le_2ℓ
    nlinarith
  have hh_dvd : h ∣ 2 ^ ℓ - 1 := dyadicFactorProd_dvd_two_pow_sub_one a b n
  have hmul_eq : t * h = 2 ^ ℓ - 1 := Nat.div_mul_cancel hh_dvd
  have hq_ge_two : 2 ≤ 2 ^ ℓ := by
    have : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ_pos
    simpa using this
  have hh_ub : h ≤ 2 ^ b * 2 ^ (a * n) := dyadicFactorProd_le_two_pow_mul ha_lt_2b
  have hprod_le : 2 ^ ℓ ≤ 2 ^ (b + 1) * t * 2 ^ (a * n) := by
    calc
      2 ^ ℓ ≤ 2 * (t * h) := by rw [hmul_eq]; omega
      _ ≤ 2 * (t * (2 ^ b * 2 ^ (a * n))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t hh_ub)
      _ = (2 ^ (b + 1) * t) * 2 ^ (a * n) := by rw [pow_succ']; ring
  have hsplit_2ℓ : 2 ^ ℓ = 2 ^ ((2 ^ b - a) * n) * 2 ^ (a * n) := by
    rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel ha_lt_2b.le]
  rw [hsplit_2ℓ] at hprod_le
  have hnat_lb : 2 ^ ((2 ^ b - a) * n) ≤ 2 ^ (b + 1) * t :=
    Nat.le_of_mul_le_mul_right hprod_le (Nat.two_pow_pos _)
  have ht_lo : (N : ℝ) ^ (α - ε) ≤ (t : ℝ) := by
    have hreal_lb : (2 : ℝ) ^ ((2 ^ b - a) * n) ≤ (2 : ℝ) ^ (b + 1) * (t : ℝ) := by
      exact_mod_cast hnat_lb
    have h2b1_le_Nε' : (2 : ℝ) ^ (b + 1) ≤ (N : ℝ) ^ ε' := by
      rw [hN_real, ← Real.rpow_natCast (2 : ℝ) (2 * ℓ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) (b + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hb1_le_2ℓε')
    have hN_split : (N : ℝ) ^ α = (N : ℝ) ^ ε' * (N : ℝ) ^ (α - ε') := by
      rw [← Real.rpow_add hN_pos]
      ring_nf
    have h_step :
        (2 : ℝ) ^ (b + 1) * (N : ℝ) ^ (α - ε') ≤ (2 : ℝ) ^ (b + 1) * (t : ℝ) := by
      calc
        (2 : ℝ) ^ (b + 1) * (N : ℝ) ^ (α - ε') ≤ (N : ℝ) ^ ε' * (N : ℝ) ^ (α - ε') :=
          mul_le_mul_of_nonneg_right h2b1_le_Nε' (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ α := hN_split.symm
        _ ≤ (N : ℝ) ^ ((1 - (a : ℝ) / (2 : ℝ) ^ b) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge_one h_exp_lo
        _ = (2 : ℝ) ^ ((2 ^ b - a) * n) := h_pow_rpow.symm
        _ ≤ (2 : ℝ) ^ (b + 1) * (t : ℝ) := hreal_lb
    have ht_ge_ε' : (N : ℝ) ^ (α - ε') ≤ (t : ℝ) :=
      le_of_mul_le_mul_left h_step (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith)).trans ht_ge_ε'
  have ht_ge_thresh : 2 ^ (2 ^ (2 ^ b) - 1) ≤ t := by
    have hn_ge_thresh : b + 1 + 2 ^ (2 ^ b) ≤ n :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hn_le_mul : n ≤ (2 ^ b - a) * n := by
      have hpos_sub : 1 ≤ 2 ^ b - a := by omega
      simpa using Nat.mul_le_mul_right n hpos_sub
    have hmul_le : 2 ^ (b + 1) * 2 ^ (2 ^ (2 ^ b) - 1) ≤ 2 ^ (b + 1) * t := by
      calc
        2 ^ (b + 1) * 2 ^ (2 ^ (2 ^ b) - 1) ≤ 2 ^ (b + 1) * 2 ^ (2 ^ (2 ^ b)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
        _ = 2 ^ (b + 1 + 2 ^ (2 ^ b)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_ge_thresh
        _ ≤ 2 ^ ((2 ^ b - a) * n) := Nat.pow_le_pow_right (by omega) hn_le_mul
        _ ≤ 2 ^ (b + 1) * t := hnat_lb
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.two_pow_pos _)
  exact ⟨a, b, n, hb_pos, ha_lt_2b, hn_pos, hN₀_le, ht_lo, ht_hi, ht_ge_thresh⟩

/-- **Corollary 3.13 (`cor:fvy`)**: for every $\alpha \in (0, 1/2)$, $\varepsilon > 0$, and
$N_0 \in \mathbb{N}$, there exist arbitrarily large $q$-ary wedge-lifted codes of block length
$N = q^2 \ge N_0$ with the $t$-DRGP for
$N^{\alpha - \varepsilon} \le t \le N^{\alpha + \varepsilon}$ and redundancy at most
$t q = t \sqrt{N}$. -/
theorem exists_wedgeLiftedCode_fvy_tradeoff
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ ℓ t : ℕ, 1 ≤ ℓ ∧
      let F := GaloisField 2 ℓ
      let _ : Fintype F := Fintype.ofFinite F
      ∃ H : Subgroup Fˣ,
        let _ : Fintype H := Fintype.ofFinite H
        N₀ ≤ Fintype.card (F × F) ∧
        (Fintype.card (F × F) : ℝ) ^ (α - ε) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (Fintype.card (F × F) : ℝ) ^ (α + ε) ∧
        #(unitCosets F H) = t ∧
        HasDisjointRepairGroupProperty
          (wedgeLiftedCode F (unitCosets F H) : Set ((F × F) → F)) t ∧
        codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤ t * Fintype.card F ∧
        (codeRedundancy (wedgeLiftedCode F (unitCosets F H)) : ℝ) ≤
          (t : ℝ) * Real.sqrt (Fintype.card (F × F) : ℝ) := by
  obtain ⟨a, b, n, _, _, hn_pos, hN₀_le, ht_lo, ht_hi, ht_ge_thresh⟩ :=
    exists_dyadic_rpow_sandwich hα0 hα1 hε N₀
  let ℓ : ℕ := 2 ^ b * n
  have hℓ_pos : 1 ≤ ℓ := Nat.mul_pos Nat.one_le_two_pow hn_pos
  let F := GaloisField 2 ℓ
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hq : Fintype.card F = 2 ^ ℓ := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ (by omega)]
  let h : ℕ := dyadicFactorProd a b n
  have hh_dvd : h ∣ Nat.card Fˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hq]
    exact dyadicFactorProd_dvd_two_pow_sub_one a b n
  obtain ⟨H, hH_nat⟩ := exists_subgroup_card_eq_of_dvd hh_dvd
  let _ : Fintype H := Fintype.ofFinite H
  have hH_card : Fintype.card H = h := by rwa [← Nat.card_eq_fintype_card]
  have ht_eq : (Fintype.card F - 1) / Fintype.card H = (2 ^ ℓ - 1) / h := by
    rw [hq, hH_card]
  have hcosets : #(unitCosets F H) = (2 ^ ℓ - 1) / h := by
    rw [card_unitCosets F H, ht_eq]
  have hN_eq : Fintype.card (F × F) = 2 ^ (2 * ℓ) := by
    rw [Fintype.card_prod, hq, ← pow_add, two_mul]
  have hdrgp :
      HasDisjointRepairGroupProperty
        (wedgeLiftedCode F (unitCosets F H) : Set ((F × F) → F)) ((2 ^ ℓ - 1) / h) := by
    rw [← hcosets]
    exact hasDisjointRepairGroupProperty_wedgeLiftedCode
      (pairwiseDisjoint_unitCosets F H) (fun C hC ↦ odd_card_mem_unitCosets hC)
  have hred_nat :
      codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤
        ((2 ^ ℓ - 1) / h) * Fintype.card F := by
    calc
      codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤
          #(badMonomialSet F (unitCosets F H)) :=
        codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet F (unitCosets F H)
      _ = #(cosetBadPairFinset (Fintype.card F) (Fintype.card H)) :=
        card_badMonomialSet_unitCosets_eq H
      _ = #(cosetBadPairFinset (2 ^ (2 ^ b * n)) (dyadicFactorProd a b n)) := by
        rw [hq, hH_card]
      _ ≤ ((2 ^ (2 ^ b * n) - 1) / dyadicFactorProd a b n) * 2 ^ (2 ^ b * n) :=
        card_cosetBadPairFinset_dyadic_le hn_pos ht_ge_thresh
      _ = ((2 ^ ℓ - 1) / h) * Fintype.card F := by rw [hq]
  have hsqrt : Real.sqrt (Fintype.card (F × F) : ℝ) = (Fintype.card F : ℝ) := by
    have hsq : (Fintype.card (F × F) : ℝ) = (Fintype.card F : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, sq]
    rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hred_real :
      (codeRedundancy (wedgeLiftedCode F (unitCosets F H)) : ℝ) ≤
        (((2 ^ ℓ - 1) / h : ℕ) : ℝ) * Real.sqrt (Fintype.card (F × F) : ℝ) := by
    rw [hsqrt]
    exact_mod_cast hred_nat
  refine ⟨ℓ, (2 ^ ℓ - 1) / h, hℓ_pos, H, ?_, ?_, ?_, hcosets, hdrgp, hred_nat, hred_real⟩
  · rwa [hN_eq]
  · rwa [hN_eq]
  · rwa [hN_eq]

end CosetTradeoffAndCounterexample

end Papers.arxiv_2011_12435
