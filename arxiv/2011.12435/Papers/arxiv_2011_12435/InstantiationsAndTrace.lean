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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2011_12435.CosetTradeoff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-!
# Subfield-Index Instantiations, Trace Codes, and Main Theorem

This module formalizes Sections 3.3 (Lemma 3.16, Corollary 3.17, and Theorem 3.18), 4 (Lemma 4.1
and Theorem 4.2), and 1 (Theorem 1.2) of *Wedge-Lifted Codes* (Hastings, Kanne, Li, and Wootters,
`arXiv:2011.12435v1`) under standard Lean axioms:

1. **Subfield-index instantiations (Lemma 3.16, Corollary 3.17, Theorem 3.18)**:
   for $q = 2^{\ell' d}$ and $|H| = (q - 1) / (2^{\ell'} - 1)$, the bit-block characterization of
   bad monomials, exact bad-monomial count $(2^{d + 1} - 1)^{\ell'}$, and construction of
   $q$-ary wedge-lifted codes of length $q^2$, redundancy at most $(2^{d + 1} - 1)^{\ell'}$, and
   $(2^{\ell'} - 1)$-DRGP.
2. **Trace codes and Main Theorem (Lemma 4.1, Theorem 1.2, Theorem 4.2)**:
   coordinatewise trace codes $\mathrm{tr}_2(\mathcal{C}) \subseteq \mathbb{F}_2^{q^2}$ preserve
   block length and disjoint repair group count without increasing redundancy, yielding binary codes
   of length $N = t^{2d}$ ($t = N^{1/(2d)}$) with the $(t - 1)$-DRGP and redundancy
   $t^{\log_2(2 - 2^{-d})}\sqrt{N}$, as well as binary trace codes achieving the literal
   $t\sqrt{N}$ redundancy bound for the dense $\alpha \in (0, 1/2)$ trade-off.

## Main declarations

* `Papers.arxiv_2011_12435.isWedgeBadMonomial_subfieldIndex_iff`,
  `Papers.arxiv_2011_12435.card_badMonomialSet_subfieldIndex_eq`,
  `Papers.arxiv_2011_12435.qary_wedgeLiftedCode_properties`,
  `Papers.arxiv_2011_12435.exists_qary_wedgeLiftedCode_subfieldIndex`.
* `Papers.arxiv_2011_12435.traceCode_wedgeLiftedCode_properties`,
  `Papers.arxiv_2011_12435.exists_binary_wedgeTraceCode_main_le`,
  `Papers.arxiv_2011_12435.exists_binary_wedgeTraceCode_main`,
  `Papers.arxiv_2011_12435.exists_binary_wedgeTraceCode_fvy`.

## Source correspondence

* `instantiations.tex`, lines 13–51 (Lemma 3.16 /
  , Corollary 3.17 / , and Theorem 3.18 /
  ).
* `trace.tex`, lines 6–42 (Lemma 4.1 / ,
  Theorem 1.2 / , and Theorem 4.2 / ).
* `intro.tex`, lines 21–25 (Theorem 1.2 / ).

## Formalization Notes

None (see `Papers/arxiv_2011_12435/CosetTradeoff.lean` and `README.md#formalization-notes` for
Corollary 3.12; Theorem 4.2 holds literally with redundancy at most $t\sqrt{N}$).
-/

public section

noncomputable section

open Finset MvPolynomial Polynomial Submodule
open scoped BigOperators

namespace Papers.arxiv_2011_12435

/-! ### 1. Subfield-Index Instantiations (Lemma 3.16, Corollary 3.17, Theorem 3.18) -/

section SubfieldIndexInstantiations

private lemma exists_subgroup_card_eq_of_dvd {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hG_ne : Nat.card G ≠ 0 := Nat.ne_of_gt Nat.card_pos
  refine ⟨Subgroup.zpowers (g ^ (Nat.card G / m)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm_dvd),
    Nat.div_div_self hm_dvd hG_ne]

/-- **Lemma 3.16 (`lem:equiv-bad-char`)**: let $|F| = q = 2^{\ell' d}$ with $\ell', d \ge 1$, let
$H \le F^\times$ be a subgroup of order $(q - 1) / (2^{\ell'} - 1)$, and let
$\mathcal{H} = \{g H : g \in F^\times\}$. For $0 \le a, b \le q - 1$, the monomial $X^a Y^b$ is
$(\mathcal{H}, q)$-bad if and only if $a \vee b = q - 1$ and no residue class $j \bmod \ell'$
contains both a block $r$ with $(a, b)$ bits $(0, 1)$ and a block $s$ with bits $(1, 0)$. -/
theorem isWedgeBadMonomial_subfieldIndex_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {ℓ' d : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d)
    (hq : Fintype.card F = 2 ^ (ℓ' * d))
    (H : Subgroup Fˣ) [Fintype H]
    (hH : Fintype.card H = (Fintype.card F - 1) / (2 ^ ℓ' - 1))
    {a b : ℕ} (ha : a ≤ Fintype.card F - 1) (hb : b ≤ Fintype.card F - 1) :
    IsWedgeBadMonomial F (unitCosets F H) a b ↔
      (a ||| b = Fintype.card F - 1) ∧
        ∀ r < d, ∀ s < d, ∀ j < ℓ',
          ¬(b.testBit (r * ℓ' + j) = true ∧ a.testBit (s * ℓ' + j) = true ∧
            a.testBit (r * ℓ' + j) = false ∧ b.testBit (s * ℓ' + j) = false) := by
  have hH' : Fintype.card H = (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1) := by rwa [hq] at hH
  rw [isWedgeBadMonomial_unitCosets_iff H ha hb]
  have hblock := isCosetBadPair_block_iff (a := a) (b := b) hℓ' hd hq hH'
  rw [isCosetBadPair_iff] at hblock
  exact ⟨fun h ↦ (hblock.mp ⟨ha, hb, h⟩).2.2, fun h ↦ (hblock.mpr ⟨ha, hb, h⟩).2.2⟩

/-- **Corollary 3.17 (`cor:exact-count`)**: under the hypotheses of Lemma 3.16, there are exactly
$(2^{d + 1} - 1)^{\ell'}$ $(\mathcal{H}, q)$-bad monomials. -/
theorem card_badMonomialSet_subfieldIndex_eq
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {ℓ' d : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d)
    (hq : Fintype.card F = 2 ^ (ℓ' * d))
    (H : Subgroup Fˣ) [Fintype H]
    (hH : Fintype.card H = (Fintype.card F - 1) / (2 ^ ℓ' - 1)) :
    #(badMonomialSet F (unitCosets F H)) = (2 ^ (d + 1) - 1) ^ ℓ' := by
  have hH' : Fintype.card H = (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1) := by rwa [hq] at hH
  rw [badMonomialSet_unitCosets_eq_cosetBadPairFinset,
    card_cosetBadPairFinset_block_eq hℓ' hd hq hH']

private lemma div_div_two_pow_sub_one_eq {ℓ' d : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d) :
    (2 ^ (ℓ' * d) - 1) / ((2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) = 2 ^ ℓ' - 1 := by
  have hdvd : (2 ^ ℓ' - 1) ∣ (2 ^ (ℓ' * d) - 1) := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ ℓ') 1 d
  have hpos_small : 0 < 2 ^ ℓ' - 1 := by
    have : 2 ≤ 2 ^ ℓ' := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hℓ'
      simpa using this
    omega
  have hpos_quot : 0 < (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1) := by
    have hle : 2 ^ ℓ' - 1 ≤ 2 ^ (ℓ' * d) - 1 := by
      have : ℓ' ≤ ℓ' * d := Nat.le_mul_of_pos_right ℓ' hd
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) this) 1
    exact Nat.div_pos hle hpos_small
  have hmul : ((2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) * (2 ^ ℓ' - 1) = 2 ^ (ℓ' * d) - 1 :=
    Nat.div_mul_cancel hdvd
  exact Nat.div_eq_of_eq_mul_right hpos_quot hmul.symm

/-- **Theorem 3.18 (`thm:q-ary-wedge`, code properties)**: let $|F| = q = 2^{\ell' d}$ with
$\ell', d \ge 1$, let $H \le F^\times$ be a subgroup of order $(q - 1) / (2^{\ell'} - 1)$, and let
$\mathcal{H} = \{g H : g \in F^\times\}$. Then the $(\mathcal{H}, q)$ wedge-lifted code has block
length $q^2$, redundancy at most $(2^{d + 1} - 1)^{\ell'}$, and the $(2^{\ell'} - 1)$-DRGP. -/
theorem qary_wedgeLiftedCode_properties
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {ℓ' d : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d)
    (hq : Fintype.card F = 2 ^ (ℓ' * d))
    (H : Subgroup Fˣ) [Fintype H]
    (hH : Fintype.card H = (Fintype.card F - 1) / (2 ^ ℓ' - 1)) :
    let C := wedgeLiftedCode F (unitCosets F H)
    codeLength C = Fintype.card F ^ 2 ∧
    codeRedundancy C ≤ (2 ^ (d + 1) - 1) ^ ℓ' ∧
    HasDisjointRepairGroupProperty (C : Set ((F × F) → F)) (2 ^ ℓ' - 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [codeLength_def, Fintype.card_prod, sq]
  · calc
      codeRedundancy (wedgeLiftedCode F (unitCosets F H)) ≤
          #(badMonomialSet F (unitCosets F H)) :=
        codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet F (unitCosets F H)
      _ = (2 ^ (d + 1) - 1) ^ ℓ' :=
        card_badMonomialSet_subfieldIndex_eq hℓ' hd hq H hH
  · have hcosets : #(unitCosets F H) = 2 ^ ℓ' - 1 := by
      rw [card_unitCosets, hH, hq]
      exact div_div_two_pow_sub_one_eq hℓ' hd
    rw [← hcosets]
    exact hasDisjointRepairGroupProperty_wedgeLiftedCode
      (pairwiseDisjoint_unitCosets F H) (fun C hC ↦ odd_card_mem_unitCosets hC)

/-- **Theorem 3.18 (`thm:q-ary-wedge`, existence)**: for all positive integers $\ell', d \ge 1$,
over $F = \mathrm{GaloisField}\,2\,(\ell' d)$ ($q = 2^{\ell' d}$) there exists a subgroup
$H \le F^\times$ of order $(q - 1) / (2^{\ell'} - 1)$ whose $(\mathcal{H}, q)$ wedge-lifted code
has block length $q^2$, redundancy at most $(2^{d + 1} - 1)^{\ell'}$, and the
$(2^{\ell'} - 1)$-DRGP. -/
theorem exists_qary_wedgeLiftedCode_subfieldIndex
    {ℓ' d : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d) :
    let F := GaloisField 2 (ℓ' * d)
    let _ : Fintype F := Fintype.ofFinite F
    ∃ H : Subgroup Fˣ,
      let _ : Fintype H := Fintype.ofFinite H
      let C := wedgeLiftedCode F (unitCosets F H)
      Fintype.card H = (Fintype.card F - 1) / (2 ^ ℓ' - 1) ∧
      codeLength C = Fintype.card F ^ 2 ∧
      codeRedundancy C ≤ (2 ^ (d + 1) - 1) ^ ℓ' ∧
      HasDisjointRepairGroupProperty (C : Set ((F × F) → F)) (2 ^ ℓ' - 1) := by
  let F := GaloisField 2 (ℓ' * d)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hq : Fintype.card F = 2 ^ (ℓ' * d) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (ℓ' * d) (by positivity)]
  let m : ℕ := (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)
  have hdvd_small : (2 ^ ℓ' - 1) ∣ (2 ^ (ℓ' * d) - 1) := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ ℓ') 1 d
  have hm_dvd : m ∣ Nat.card Fˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hq]
    exact Nat.div_dvd_of_dvd hdvd_small
  obtain ⟨H, hH_nat⟩ := exists_subgroup_card_eq_of_dvd hm_dvd
  let _ : Fintype H := Fintype.ofFinite H
  have hH_card : Fintype.card H = (Fintype.card F - 1) / (2 ^ ℓ' - 1) := by
    rw [← Nat.card_eq_fintype_card, hH_nat, hq]
  obtain ⟨hlen, hred, hdrgp⟩ := qary_wedgeLiftedCode_properties hℓ' hd hq H hH_card
  exact ⟨H, hH_card, hlen, hred, hdrgp⟩

end SubfieldIndexInstantiations

/-! ### 2. Trace of Wedge-Lifted Codes and Main Theorem (Lemma 4.1, Theorems 1.2 & 4.2) -/

section TraceAndMainTheorem

/-- **Lemma 4.1 (`lem:trace-code`)**: let $F$ be a finite field of characteristic $2$ and let
$\mathcal{H}$ be a collection of pairwise disjoint subsets of $F$ of odd cardinality. For the
$(\mathcal{H}, |F|)$ wedge-lifted code $\mathcal{C} \subseteq F^{F^2}$, the binary trace code
$\mathcal{C}' = \mathrm{tr}_2(\mathcal{C}) \subseteq \mathbb{F}_2^{F^2}$ has block length
$|F|^2$, redundancy at most $\mathrm{codeRedundancy}(\mathcal{C})$, and the
$|\mathcal{H}|$-disjoint repair group property. -/
theorem traceCode_wedgeLiftedCode_properties
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {𝓗 : Finset (Finset F)}
    (hdisj : (𝓗 : Set (Finset F)).PairwiseDisjoint id)
    (hodd : ∀ H ∈ 𝓗, Odd #H) :
    let C := wedgeLiftedCode F 𝓗
    let C' := traceCode 2 C
    codeLength C' = Fintype.card F ^ 2 ∧
    codeRedundancy C' ≤ codeRedundancy C ∧
    HasDisjointRepairGroupProperty (C' : Set ((F × F) → ZMod 2)) #𝓗 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [codeLength_def, Fintype.card_prod, sq]
  · exact codeRedundancy_traceCode_le 2 (wedgeLiftedCode F 𝓗)
  · exact hasDisjointRepairGroupProperty_traceCode_of_finset_sum_repair 2 rfl
      (wedgeLiftedCode_finset_sum_repair hdisj hodd)

private lemma real_subfield_redundancy_formula {d ℓ' : ℕ} :
    (((2 ^ (d + 1) - 1) ^ ℓ' : ℕ) : ℝ) =
      ((2 ^ ℓ' : ℕ) : ℝ) ^ (Real.logb 2 (2 - (2 : ℝ) ^ (-(d : ℤ)))) *
        Real.sqrt (((2 ^ (ℓ' * d)) ^ 2 : ℕ) : ℝ) := by
  have h1_le : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hbase : (((2 ^ (d + 1) - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ d * (2 - (2 : ℝ) ^ (-(d : ℤ))) := by
    rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℝ) d, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    calc
      (2 : ℝ) ^ (d + 1) - 1 = (2 : ℝ) ^ d * 2 - (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℤ)) := by
        rw [pow_succ, h2]
      _ = (2 : ℝ) ^ d * (2 - (2 : ℝ) ^ (-(d : ℤ))) := by ring
  let B : ℝ := 2 - (2 : ℝ) ^ (-(d : ℤ))
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hz : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hB_pow : B ^ ℓ' = ((2 ^ ℓ' : ℕ) : ℝ) ^ (Real.logb 2 B) := by
    have hlog : (2 : ℝ) ^ (Real.logb 2 B) = B :=
      Real.rpow_logb (by norm_num) (by norm_num) hB_pos
    calc
      B ^ ℓ' = B ^ (ℓ' : ℝ) := (Real.rpow_natCast B ℓ').symm
      _ = ((2 : ℝ) ^ (Real.logb 2 B)) ^ (ℓ' : ℝ) := by rw [hlog]
      _ = (2 : ℝ) ^ (Real.logb 2 B * (ℓ' : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ ((ℓ' : ℝ) * Real.logb 2 B) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (ℓ' : ℝ)) ^ (Real.logb 2 B) :=
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
      _ = ((2 ^ ℓ' : ℕ) : ℝ) ^ (Real.logb 2 B) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hsqrt : Real.sqrt (((2 ^ (ℓ' * d)) ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ d) ^ ℓ' := by
    have hcast : (((2 ^ (ℓ' * d)) ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ (ℓ' * d)) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, Real.sqrt_sq (by positivity), pow_mul']
  rw [Nat.cast_pow, hbase, mul_pow, hB_pow, hsqrt]
  ring

private lemma real_t_eq_N_rpow {d ℓ' : ℕ} (hd : 1 ≤ d) :
    ((2 ^ ℓ' : ℕ) : ℝ) =
      (((2 ^ (ℓ' * d)) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN : (((2 ^ (ℓ' * d)) ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ (ℓ' : ℝ)) ^ (2 * (d : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hN, ← Real.rpow_mul (by positivity)]
  have hexp : (2 * (d : ℝ)) * ((1 : ℝ) / (2 * (d : ℝ))) = 1 := by
    field_simp [hd_ne]
  rw [hexp, Real.rpow_one, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- **Theorem 1.2 (`thm:main` / `thm:main-0`, direct trace-code upper bound)**: for every positive
integer $d \ge 1$ and $N_0 \in \mathbb{N}$, there exist arbitrarily large binary trace codes
$\mathcal{C}' = \mathrm{tr}_2(\mathcal{C})$ of length $N = t^{2d} \ge N_0$ ($t = N^{1/(2d)}$)
having the $(t - 1)$-DRGP and redundancy at most $t^{\log_2(2 - 2^{-d})}\sqrt{N}$. -/
theorem exists_binary_wedgeTraceCode_main_le
    {d : ℕ} (hd : 1 ≤ d) (N₀ : ℕ) :
    ∃ ℓ' : ℕ, 1 ≤ ℓ' ∧
      let F := GaloisField 2 (ℓ' * d)
      let _ : Fintype F := Fintype.ofFinite F
      ∃ H : Subgroup Fˣ,
        let _ : Fintype H := Fintype.ofFinite H
        let C' := traceCode 2 (wedgeLiftedCode F (unitCosets F H))
        let N := Fintype.card (F × F)
        let t : ℕ := 2 ^ ℓ'
        N₀ ≤ N ∧
        codeLength C' = N ∧
        (t : ℝ) = (N : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ∧
        HasDisjointRepairGroupProperty (C' : Set ((F × F) → ZMod 2)) (t - 1) ∧
        codeRedundancy C' ≤ (2 ^ (d + 1) - 1) ^ ℓ' ∧
        (codeRedundancy C' : ℝ) ≤
          (t : ℝ) ^ (Real.logb 2 (2 - (2 : ℝ) ^ (-(d : ℤ)))) * Real.sqrt (N : ℝ) := by
  let ℓ' : ℕ := max N₀ 1
  have hℓ' : 1 ≤ ℓ' := le_max_right _ _
  let F := GaloisField 2 (ℓ' * d)
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2 ^ (ℓ' * d) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (ℓ' * d) (by positivity)]
  obtain ⟨H, hH_card, _, hred_qary, _⟩ := exists_qary_wedgeLiftedCode_subfieldIndex hℓ' hd
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨hlen_tr, hred_tr, hdrgp_tr⟩ := traceCode_wedgeLiftedCode_properties
    (pairwiseDisjoint_unitCosets F H) (fun C hC ↦ odd_card_mem_unitCosets hC)
  have hN_eq : Fintype.card (F × F) = (2 ^ (ℓ' * d)) ^ 2 := by
    rw [Fintype.card_prod, hq, sq]
  have hN₀_le : N₀ ≤ Fintype.card (F × F) := by
    rw [hN_eq]
    have h1 : N₀ ≤ ℓ' := le_max_left _ _
    have h2 : ℓ' ≤ ℓ' * d := Nat.le_mul_of_pos_right ℓ' hd
    have h3 : ℓ' * d ≤ 2 ^ (ℓ' * d) := (Nat.lt_two_pow_self (n := ℓ' * d)).le
    have h4 : 2 ^ (ℓ' * d) ≤ (2 ^ (ℓ' * d)) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hcosets : #(unitCosets F H) = 2 ^ ℓ' - 1 := by
    rw [card_unitCosets, hH_card, hq]
    exact div_div_two_pow_sub_one_eq hℓ' hd
  have hred_nat :
      codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) ≤
        (2 ^ (d + 1) - 1) ^ ℓ' :=
    hred_tr.trans hred_qary
  have hred_real :
      (codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) : ℝ) ≤
        ((2 ^ ℓ' : ℕ) : ℝ) ^ (Real.logb 2 (2 - (2 : ℝ) ^ (-(d : ℤ)))) *
          Real.sqrt (Fintype.card (F × F) : ℝ) := by
    have hcast :
        (codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) : ℝ) ≤
          (((2 ^ (d + 1) - 1) ^ ℓ' : ℕ) : ℝ) := by
      exact_mod_cast hred_nat
    rw [real_subfield_redundancy_formula (d := d) (ℓ' := ℓ')] at hcast
    rwa [hN_eq]
  refine ⟨ℓ', hℓ', H, hN₀_le, ?_, ?_, ?_, hred_nat, hred_real⟩
  · rw [hlen_tr, Fintype.card_prod, sq]
  · rw [hN_eq]
    exact real_t_eq_N_rpow (ℓ' := ℓ') hd
  · rwa [hcosets] at hdrgp_tr

/-- **Theorem 1.2 (`thm:main` / `thm:main-0`)**: for every positive integer $d \ge 1$ and
$N_0 \in \mathbb{N}$, there exist arbitrarily large binary linear codes $\mathcal{C}_{\mathrm{bin}}$
of length $N = t^{2d} \ge N_0$ ($t = N^{1/(2d)}$) having the $(t - 1)$-DRGP and exact redundancy
$K^\perp = t^{\log_2(2 - 2^{-d})}\sqrt{N}$. -/
theorem exists_binary_wedgeTraceCode_main
    {d : ℕ} (hd : 1 ≤ d) (N₀ : ℕ) :
    ∃ ℓ' : ℕ, 1 ≤ ℓ' ∧
      let F := GaloisField 2 (ℓ' * d)
      let _ : Fintype F := Fintype.ofFinite F
      ∃ C_bin : TauCeti.LinearCode (ZMod 2) (F × F),
        let N := Fintype.card (F × F)
        let t : ℕ := 2 ^ ℓ'
        N₀ ≤ N ∧
        codeLength C_bin = N ∧
        (t : ℝ) = (N : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ∧
        HasDisjointRepairGroupProperty (C_bin : Set ((F × F) → ZMod 2)) (t - 1) ∧
        (codeRedundancy C_bin : ℝ) =
          (t : ℝ) ^ (Real.logb 2 (2 - (2 : ℝ) ^ (-(d : ℤ)))) * Real.sqrt (N : ℝ) := by
  obtain ⟨ℓ', hℓ', H, hN₀_le, _, ht_eq, hdrgp_tr, hred_nat, _⟩ :=
    exists_binary_wedgeTraceCode_main_le hd N₀
  let F := GaloisField 2 (ℓ' * d)
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2 ^ (ℓ' * d) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (ℓ' * d) (by positivity)]
  have hN_eq : Fintype.card (F × F) = (2 ^ (ℓ' * d)) ^ 2 := by
    rw [Fintype.card_prod, hq, sq]
  let R : ℕ := (2 ^ (d + 1) - 1) ^ ℓ'
  have hR_le_N : R ≤ Fintype.card (F × F) := by
    rw [hN_eq, ← pow_mul]
    calc
      (2 ^ (d + 1) - 1) ^ ℓ' ≤ (2 ^ (d + 1)) ^ ℓ' :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) ℓ'
      _ = 2 ^ ((d + 1) * ℓ') := (pow_mul 2 (d + 1) ℓ').symm
      _ ≤ 2 ^ (ℓ' * d * 2) := by
        apply Nat.pow_le_pow_right (by omega)
        have : d + 1 ≤ d * 2 := by omega
        calc
          (d + 1) * ℓ' ≤ d * 2 * ℓ' := Nat.mul_le_mul_right ℓ' this
          _ = ℓ' * d * 2 := by ring
  obtain ⟨C_bin, _, hred_eq, hdrgp_bin⟩ :=
    exists_subcode_codeRedundancy_eq_of_le hred_nat hR_le_N hdrgp_tr
  refine ⟨ℓ', hℓ', C_bin, hN₀_le, by rw [codeLength_def], ht_eq, hdrgp_bin, ?_⟩
  rw [hred_eq, hN_eq]
  exact real_subfield_redundancy_formula

/-- **Theorem 4.2 (`thm:fvy`)**: for every $\alpha \in (0, 1/2)$, $\varepsilon > 0$, and
$N_0 \in \mathbb{N}$, there exist arbitrarily large binary trace codes
$\mathcal{C}' = \mathrm{tr}_2(\mathcal{C})$ of wedge-lifted codes of length $N \ge N_0$ with the
$t$-DRGP for $N^{\alpha - \varepsilon} \le t \le N^{\alpha + \varepsilon}$ and redundancy at most
$t \sqrt{N}$. -/
theorem exists_binary_wedgeTraceCode_fvy
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ ℓ t : ℕ, 1 ≤ ℓ ∧
      let F := GaloisField 2 ℓ
      let _ : Fintype F := Fintype.ofFinite F
      ∃ H : Subgroup Fˣ,
        let _ : Fintype H := Fintype.ofFinite H
        let C' := traceCode 2 (wedgeLiftedCode F (unitCosets F H))
        N₀ ≤ Fintype.card (F × F) ∧
        (Fintype.card (F × F) : ℝ) ^ (α - ε) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (Fintype.card (F × F) : ℝ) ^ (α + ε) ∧
        HasDisjointRepairGroupProperty (C' : Set ((F × F) → ZMod 2)) t ∧
        codeRedundancy C' ≤ t * Fintype.card F ∧
        (codeRedundancy C' : ℝ) ≤ (t : ℝ) * Real.sqrt (Fintype.card (F × F) : ℝ) := by
  obtain ⟨ℓ, t, hℓ, H, hN₀, ht_lo, ht_hi, hcosets, _, hred_qary_nat, hred_qary_real⟩ :=
    exists_wedgeLiftedCode_fvy_tradeoff hα0 hα1 hε N₀
  let F := GaloisField 2 ℓ
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨_, hred_tr, hdrgp_tr⟩ := traceCode_wedgeLiftedCode_properties
    (pairwiseDisjoint_unitCosets F H) (fun C hC ↦ odd_card_mem_unitCosets hC)
  have hred_nat :
      codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) ≤
        t * Fintype.card F :=
    hred_tr.trans hred_qary_nat
  have hred_real :
      (codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) : ℝ) ≤
        (t : ℝ) * Real.sqrt (Fintype.card (F × F) : ℝ) := by
    have hcast :
        (codeRedundancy (traceCode 2 (wedgeLiftedCode F (unitCosets F H))) : ℝ) ≤
          (codeRedundancy (wedgeLiftedCode F (unitCosets F H)) : ℝ) := by
      exact_mod_cast hred_tr
    exact hcast.trans hred_qary_real
  refine ⟨ℓ, t, hℓ, H, hN₀, ht_lo, ht_hi, ?_, hred_nat, hred_real⟩
  rwa [hcosets] at hdrgp_tr

end TraceAndMainTheorem

end Papers.arxiv_2011_12435
