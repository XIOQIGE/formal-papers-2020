module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Convergent series of integers with missing digits", arXiv:2010.06719v2,
https://arxiv.org/abs/2010.06719v2, DOI: https://doi.org/10.1007/s11139-021-00444-5. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Additive.GAdic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convergence and Divergence Criteria for $\mathcal{G}$-adic Missing-Digit Harmonic Series

This module formalizes Nathanson's convergence and divergence criteria for harmonic series of
positive integers with missing $\mathcal{G}$-adic digits from Melvyn B. Nathanson,
*Convergent series of integers with missing digits* (`arXiv:2010.06719v2`), on top of
`PaperLib.NumberTheory.GAdic.Basic`.

## Main declarations

- **Counting function and missing-digit sets**:
  - `Papers.arxiv_2010_06719.countingFn`, `Papers.arxiv_2010_06719.countingFn_def`,
    `Papers.arxiv_2010_06719.countingFn_empty`, `Papers.arxiv_2010_06719.countingFn_mono`,
    `Papers.arxiv_2010_06719.countingFn_univ`: counting function $I(k) = |I \cap [0, k]|$ and
    basic API.
  - `Papers.arxiv_2010_06719.gAdicMissingDigitSet`,
    `Papers.arxiv_2010_06719.gAdicMissingDigitSet_def`,
    `Papers.arxiv_2010_06719.mem_gAdicMissingDigitSet_iff`,
    `Papers.arxiv_2010_06719.mem_gAdicMissingDigitSet_inter_block_iff`: positive integers avoiding
    forbidden digit sets $U_i$ at positions $i \in I$ within their $\mathcal{G}$-adic length.
- **Harmonic series criteria**:
  - `Papers.arxiv_2010_06719.gAdicMissingDigitSet_summable`: convergence of $\sum_{a \in A} 1/a$
    when $I(k) \ge (1 + \delta) \log k / \log(d / (d - 1))$ eventually.
  - `Papers.arxiv_2010_06719.gAdicMissingDigitSet_not_summable`: divergence of
    $\sum_{a \in A} 1/a$ when $I(k) \le (1 - \delta) \log k / \log d$ eventually.
- **Concrete non-constant-base witnesses**:
  - `Papers.arxiv_2010_06719.exists_alternatingSeq_missingDigitSet_summable_witness` and
    `Papers.arxiv_2010_06719.exists_alternatingSeq_missingDigitSet_not_summable_witness`: joint
    intended-domain witnesses on `Nat.GAdic.alternatingSeq` with `d = 3`.

## Source correspondence

- `arXiv:2010.06719v2` (`main.tex`), Section 1, Theorem 2 (Equations (4)–(5), lines 171–192):
  `Papers.arxiv_2010_06719.countingFn`, `Papers.arxiv_2010_06719.gAdicMissingDigitSet`,
  `Papers.arxiv_2010_06719.gAdicMissingDigitSet_summable`,
  `Papers.arxiv_2010_06719.gAdicMissingDigitSet_not_summable`.

## Formalization Notes

In `gAdicMissingDigitSet`, the forbidden-digit restriction applies only to active digits
`i < Nat.GAdic.len g n`, matching the finite $\mathcal{G}$-adic representation of Theorem 2.
See `README.md`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2010_06719

/-! ### Counting function and missing-digit sets -/

section Definitions

/-- The counting function `I(k) = |{i ∈ I | i ≤ k}|` of a set `I : Set ℕ`. -/
noncomputable def countingFn (I : Set ℕ) (k : ℕ) : ℕ := by
  classical exact ((Finset.range (k + 1)).filter (· ∈ I)).card

/-- Definitional unfolding of `Papers.arxiv_2010_06719.countingFn`. -/
theorem countingFn_def (I : Set ℕ) (k : ℕ) :
    countingFn I k = by classical exact ((Finset.range (k + 1)).filter (· ∈ I)).card :=
  rfl

/-- The counting function of the empty set is identically `0`. -/
@[simp, grind =]
theorem countingFn_empty (k : ℕ) : countingFn (∅ : Set ℕ) k = 0 := by
  classical simp [countingFn_def]

/-- The counting function of `Set.univ` at `k` is `k + 1`. -/
@[simp, grind =]
theorem countingFn_univ (k : ℕ) : countingFn Set.univ k = k + 1 := by
  classical simp [countingFn_def]

/-- Monotonicity of `countingFn I` in the upper cutoff `k`. -/
theorem countingFn_mono {I : Set ℕ} {a b : ℕ} (hab : a ≤ b) :
    countingFn I a ≤ countingFn I b := by
  classical
  rw [countingFn_def, countingFn_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right hab 1)))

/-- The set of positive integers whose $\mathcal{G}$-adic digits at indices `i < len g n` with
`i ∈ I` avoid the forbidden digit sets `U i`. -/
def gAdicMissingDigitSet (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ i, i < Nat.GAdic.len g n → i ∈ I → Nat.GAdic.digit g n i ∉ U i}

/-- Definitional unfolding of `Papers.arxiv_2010_06719.gAdicMissingDigitSet`. -/
theorem gAdicMissingDigitSet_def (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) :
    gAdicMissingDigitSet g I U =
      {n : ℕ | 0 < n ∧ ∀ i, i < Nat.GAdic.len g n → i ∈ I → Nat.GAdic.digit g n i ∉ U i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2010_06719.gAdicMissingDigitSet`. -/
@[simp, grind =]
theorem mem_gAdicMissingDigitSet_iff {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ gAdicMissingDigitSet g I U ↔
      0 < n ∧ ∀ i, i < Nat.GAdic.len g n → i ∈ I → Nat.GAdic.digit g n i ∉ U i :=
  Iff.rfl

/-- Characterization of `gAdicMissingDigitSet g I U` on the `m`-th $\mathcal{G}$-adic block
`Nat.GAdic.block g m`. -/
theorem mem_gAdicMissingDigitSet_inter_block_iff {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} {m n : ℕ} :
    n ∈ gAdicMissingDigitSet g I U ∩ (Nat.GAdic.block g m : Set ℕ) ↔
      n ∈ Nat.GAdic.block g m ∧ ∀ i < m, i ∈ I → Nat.GAdic.digit g n i ∉ U i := by
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_gAdicMissingDigitSet_iff]
  constructor
  · rintro ⟨⟨hnpos, hdig⟩, hnblk⟩
    have hlen : Nat.GAdic.len g n = m := (hg.len_eq_iff hnpos).mpr hnblk
    exact ⟨hnblk, fun i hi ↦ hdig i (hlen ▸ hi)⟩
  · rintro ⟨hnblk, hdig⟩
    have hnpos : 0 < n := lt_of_lt_of_le (hg.pos (m - 1)) (Nat.GAdic.mem_block_iff.mp hnblk).1
    have hlen : Nat.GAdic.len g n = m := (hg.len_eq_iff hnpos).mpr hnblk
    exact ⟨⟨hnpos, fun i hi ↦ hdig i (hlen ▸ hi)⟩, hnblk⟩

end Definitions

/-! ### Block decomposition and digit-cylinder bounds -/

section Helpers

private noncomputable def missingBlockFinset (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ)
    (m : ℕ) : Finset ℕ := by
  classical exact (Nat.GAdic.block g (m + 1)).filter (· ∈ gAdicMissingDigitSet g I U)

private lemma mem_missingBlockFinset_iff {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} {m n : ℕ} :
    n ∈ missingBlockFinset g I U m ↔
      n ∈ Nat.GAdic.block g (m + 1) ∧ n ∈ gAdicMissingDigitSet g I U := by
  classical simp [missingBlockFinset]

private noncomputable def missingBlockEquiv {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (I : Set ℕ)
    (U : ℕ → Finset ℕ) :
    gAdicMissingDigitSet g I U ≃ Σ m : ℕ, {n : ℕ // n ∈ missingBlockFinset g I U m} where
  toFun a :=
    ⟨Nat.GAdic.len g a.1 - 1, ⟨a.1, by
      have hpos : 0 < a.1 := (mem_gAdicMissingDigitSet_iff.mp a.2).1
      have hblk : a.1 ∈ Nat.GAdic.block g (Nat.GAdic.len g a.1 - 1 + 1) := by
        rw [Nat.sub_add_cancel (hg.len_pos_iff.mpr hpos)]
        exact hg.mem_block_len hpos
      exact mem_missingBlockFinset_iff.mpr ⟨hblk, a.2⟩⟩⟩
  invFun p := ⟨p.2.1, (mem_missingBlockFinset_iff.mp p.2.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨m, ⟨n, hn⟩⟩
    obtain ⟨hblk, hA⟩ := mem_missingBlockFinset_iff.mp hn
    have hlen : Nat.GAdic.len g n = m + 1 :=
      (hg.len_eq_iff (mem_gAdicMissingDigitSet_iff.mp hA).1).mpr hblk
    have hm : Nat.GAdic.len g n - 1 = m := by omega
    cases hm
    rfl

private lemma summable_inv_iff_summable_block_sum {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) :
    Summable (fun a : gAdicMissingDigitSet g I U ↦ (a.1 : ℝ)⁻¹) ↔
      Summable (fun m : ℕ ↦ ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹) := by
  have heq :
      Summable (fun a : gAdicMissingDigitSet g I U ↦ (a.1 : ℝ)⁻¹) ↔
        Summable (fun p : Σ m : ℕ, {n : ℕ // n ∈ missingBlockFinset g I U m} ↦ (p.2.1 : ℝ)⁻¹) :=
    (missingBlockEquiv hg I U).summable_iff
      (f := fun p : Σ m : ℕ, {n : ℕ // n ∈ missingBlockFinset g I U m} ↦ (p.2.1 : ℝ)⁻¹)
  rw [heq, summable_sigma_of_nonneg fun p ↦ by positivity]
  have hfin : ∀ m : ℕ, Summable (fun x : {n : ℕ // n ∈ missingBlockFinset g I U m} ↦ (x.1 : ℝ)⁻¹) :=
    fun _ ↦ Summable.of_finite
  simp only [hfin, forall_const, true_and]
  exact summable_congr fun m ↦
    (tsum_fintype _).trans (Finset.sum_attach (missingBlockFinset g I U m) fun n ↦ (n : ℝ)⁻¹)

private noncomputable def allowedDigits (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (i : ℕ) :
    Finset ℕ := by
  classical
  exact if i ∈ I then Finset.range (Nat.GAdic.quotBase g i) \ U i
    else Finset.range (Nat.GAdic.quotBase g i)

private lemma range_inter_allowedDigits_of_mem {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    {i : ℕ} (hi : i ∈ I) :
    Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i =
      Finset.range (Nat.GAdic.quotBase g i) \ U i := by
  classical
  simp only [allowedDigits, hi, ↓reduceIte]
  exact Finset.inter_eq_right.mpr Finset.sdiff_subset

private lemma range_inter_allowedDigits_of_notMem {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    {i : ℕ} (hi : i ∉ I) :
    Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i =
      Finset.range (Nat.GAdic.quotBase g i) := by
  classical simp only [allowedDigits, hi, ↓reduceIte, Finset.inter_self]

private lemma prod_ite_const {M : Type*} [CommMonoid M] (p : ℕ → Prop) [DecidablePred p]
    (m : ℕ) (c : M) :
    (∏ i ∈ Finset.range m, if p i then c else 1) = c ^ ((Finset.range m).filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma missingBlockFinset_sum_inv_le {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) (I : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    (m : ℕ) :
    ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹ ≤
      (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m := by
  classical
  have hg : Nat.GAdic.IsSeq g := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).1
  have hquot : ∀ i, Nat.GAdic.quotBase g i ≤ d := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).2
  have hd2 : 2 ≤ d := hgd.two_le
  have hsum_le :
      ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹ ≤
        ((missingBlockFinset g I U m).card : ℝ) * (g m : ℝ)⁻¹ := by
    calc
      ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹ ≤
          ∑ _n ∈ missingBlockFinset g I U m, (g m : ℝ)⁻¹ :=
        Finset.sum_le_sum fun n hn ↦ inv_anti₀ (by exact_mod_cast hg.pos m) <| by
          exact_mod_cast (by simpa using (Nat.GAdic.mem_block_iff.mp
            (mem_missingBlockFinset_iff.mp hn).1).1 : g m ≤ n)
      _ = ((missingBlockFinset g I U m).card : ℝ) * (g m : ℝ)⁻¹ := by simp
  have hsub :
      missingBlockFinset g I U m ⊆ (Nat.GAdic.prefixFinset g (m + 1)).filter
        (fun n ↦ ∀ i < m + 1, Nat.GAdic.digit g n i ∈ allowedDigits g I U i) := by
    intro n hn
    obtain ⟨hblk, hA⟩ := mem_missingBlockFinset_iff.mp hn
    have hdig := ((mem_gAdicMissingDigitSet_inter_block_iff hg).mp ⟨hA, hblk⟩).2
    refine Finset.mem_filter.mpr ⟨Nat.GAdic.block_subset_prefixFinset g (m + 1) hblk, fun i hi ↦ ?_⟩
    have hlt := Finset.mem_range.mpr (hg.digit_lt n i)
    by_cases hiI : i ∈ I
    · simp only [allowedDigits, hiI, ↓reduceIte, Finset.mem_sdiff]; exact ⟨hlt, hdig i hi hiI⟩
    · simp only [allowedDigits, hiI, ↓reduceIte]; exact hlt
  have hcard_le : (missingBlockFinset g I U m).card ≤ ∏ i ∈ Finset.range (m + 1),
      (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i).card :=
    (Finset.card_le_card hsub).trans
      (hg.card_filter_prefixFinset_nat_eq (m + 1) (allowedDigits g I U)).le
  have hfac : ∀ i : ℕ, ((Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i).card : ℝ)
      ≤ (Nat.GAdic.quotBase g i : ℝ) * (if i ∈ I then ((d : ℝ) - 1) / (d : ℝ) else 1) := by
    intro i
    by_cases hiI : i ∈ I
    · rw [range_inter_allowedDigits_of_mem hiI]; simp only [hiI, ↓reduceIte]
      have hUsub := (hU i hiI).2.subset
      have hUpos : 1 ≤ (U i).card := Finset.Nonempty.card_pos (hU i hiI).1
      have hUle : (U i).card ≤ Nat.GAdic.quotBase g i := by
        simpa [Finset.card_range] using Finset.card_le_card hUsub
      have hcard_nat :
          (Finset.range (Nat.GAdic.quotBase g i) \ U i).card ≤ Nat.GAdic.quotBase g i - 1 := by
        rw [Finset.card_sdiff_of_subset hUsub, Finset.card_range]; omega
      have hcard_real : ((Finset.range (Nat.GAdic.quotBase g i) \ U i).card : ℝ) ≤
          (Nat.GAdic.quotBase g i : ℝ) - 1 := by
        have hcast : ((Nat.GAdic.quotBase g i - 1 : ℕ) : ℝ) = (Nat.GAdic.quotBase g i : ℝ) - 1 := by
          rw [Nat.cast_sub (le_trans hUpos hUle), Nat.cast_one]
        exact le_trans (by exact_mod_cast hcard_nat) hcast.le
      have hqi_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) := by exact_mod_cast hg.quotBase_pos i
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hqi_le_d : (Nat.GAdic.quotBase g i : ℝ) ≤ (d : ℝ) := by exact_mod_cast hquot i
      calc
        ((Finset.range (Nat.GAdic.quotBase g i) \ U i).card : ℝ) ≤
            (Nat.GAdic.quotBase g i : ℝ) - 1 := hcard_real
        _ = (Nat.GAdic.quotBase g i : ℝ) * (1 - (Nat.GAdic.quotBase g i : ℝ)⁻¹) := by field_simp
        _ ≤ (Nat.GAdic.quotBase g i : ℝ) * (1 - (d : ℝ)⁻¹) := by gcongr
        _ = (Nat.GAdic.quotBase g i : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) := by field_simp
    · rw [range_inter_allowedDigits_of_notMem hiI, Finset.card_range]
      simp only [hiI, ↓reduceIte, mul_one, le_refl]
  have hprod : ((missingBlockFinset g I U m).card : ℝ) ≤
      (g (m + 1) : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m := by
    calc
      ((missingBlockFinset g I U m).card : ℝ) ≤ ∏ i ∈ Finset.range (m + 1),
          ((Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i).card : ℝ) := by
        exact_mod_cast hcard_le
      _ ≤ ∏ i ∈ Finset.range (m + 1),
            ((Nat.GAdic.quotBase g i : ℝ) * (if i ∈ I then ((d : ℝ) - 1) / (d : ℝ) else 1)) := by
        gcongr with i _; exact hfac i
      _ = (g (m + 1) : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m := by
        rw [Finset.prod_mul_distrib, prod_ite_const (· ∈ I), countingFn_def,
          ← Nat.cast_prod, ← hg.eq_prod_quotBase (m + 1)]
  have hgm_pos : (0 : ℝ) < (g m : ℝ) := by exact_mod_cast hg.pos m
  have hgm1_le : (g (m + 1) : ℝ) ≤ (d : ℝ) * (g m : ℝ) := by
    exact_mod_cast (by
      rw [← hg.mul_quotBase m, mul_comm d (g m)]
      exact Nat.mul_le_mul_left (g m) (hquot m) : g (m + 1) ≤ d * g m)
  have hp_nonneg : 0 ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    positivity
  calc
    ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹ ≤
        ((missingBlockFinset g I U m).card : ℝ) * (g m : ℝ)⁻¹ := hsum_le
    _ ≤ ((g (m + 1) : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m) * (g m : ℝ)⁻¹ := by gcongr
    _ ≤ (((d : ℝ) * (g m : ℝ)) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m) * (g m : ℝ)⁻¹ := by
      gcongr
    _ = (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ countingFn I m := by field_simp

private lemma missingBlockFinset_sum_inv_ge {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) (I : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {k : ℕ} (hk : k ∉ I) :
    1 / (2 * (d : ℝ) ^ countingFn I k) ≤ ∑ n ∈ missingBlockFinset g I U k, (n : ℝ)⁻¹ := by
  classical
  have hg : Nat.GAdic.IsSeq g := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).1
  have hquot : ∀ i, Nat.GAdic.quotBase g i ≤ d := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).2
  have hd2 : 2 ≤ d := hgd.two_le
  let F : Finset ℕ := (Nat.GAdic.prefixFinset g k).filter
    (fun x ↦ ∀ i < k, Nat.GAdic.digit g x i ∈ allowedDigits g I U i)
  let G : Finset ℕ := F.image (fun x ↦ g k + x)
  have hG_sub : G ⊆ missingBlockFinset g I U k := by
    intro n hn
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hn
    have hx_lt : x < g k := Nat.GAdic.mem_prefixFinset_iff.mp (Finset.mem_filter.mp hxF).1
    have hgk_lt : g k + x < g (k + 1) := by
      have h2 : 2 ≤ Nat.GAdic.quotBase g k := hg.two_le_quotBase k
      calc g k + x < g k * 2 := by omega
        _ ≤ g k * Nat.GAdic.quotBase g k := Nat.mul_le_mul_left (g k) h2
        _ = g (k + 1) := hg.mul_quotBase k
    have hblk := Nat.GAdic.mem_block_iff.mpr ⟨Nat.le_add_right (g k) x, hgk_lt⟩
    have hdig : ∀ i < k + 1, i ∈ I → Nat.GAdic.digit g (g k + x) i ∉ U i := by
      intro i hi hiI
      have hik : i < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        exacts [h, absurd hiI hk]
      rw [show g k + x = x + 1 * g k by ring, hg.digit_add_mul hik x 1]
      have hmem := (Finset.mem_filter.mp hxF).2 i hik
      simp only [allowedDigits, hiI, ↓reduceIte, Finset.mem_sdiff] at hmem
      exact hmem.2
    exact mem_missingBlockFinset_iff.mpr
      ⟨hblk, ((mem_gAdicMissingDigitSet_inter_block_iff hg).mpr ⟨hblk, hdig⟩).1⟩
  have hsum_G_ge : (G.card : ℝ) / (2 * (g k : ℝ)) ≤ ∑ n ∈ G, (n : ℝ)⁻¹ := by
    calc (G.card : ℝ) / (2 * (g k : ℝ)) = ∑ _n ∈ G, (2 * (g k : ℝ))⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ n ∈ G, (n : ℝ)⁻¹ := Finset.sum_le_sum fun n hn ↦ by
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hn
        have hx_lt : x < g k := Nat.GAdic.mem_prefixFinset_iff.mp (Finset.mem_filter.mp hxF).1
        have hpos : 0 < g k := hg.pos k
        exact inv_anti₀ (by exact_mod_cast (by omega : 0 < g k + x))
          (by exact_mod_cast (by omega : g k + x ≤ 2 * g k))
  have hG_card : G.card = F.card := Finset.card_image_of_injective F (add_right_injective (g k))
  have hfac_nat : ∀ i : ℕ, Nat.GAdic.quotBase g i ≤ (if i ∈ I then d else 1) *
      (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U i).card := by
    intro i
    by_cases hiI : i ∈ I
    · rw [range_inter_allowedDigits_of_mem hiI]; simp only [hiI, ↓reduceIte]
      obtain ⟨y, hy_range, hy_not⟩ := Finset.exists_of_ssubset (hU i hiI).2
      have h1 : 1 ≤ (Finset.range (Nat.GAdic.quotBase g i) \ U i).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy_range, hy_not⟩⟩
      exact (hquot i).trans (by simpa using Nat.mul_le_mul_left d h1)
    · rw [range_inter_allowedDigits_of_notMem hiI, Finset.card_range]
      simp only [hiI, ↓reduceIte, one_mul, le_refl]
  have hgk_le : g k ≤ d ^ countingFn I k * F.card := by
    have hprod_nat : g k ≤ (∏ i ∈ Finset.range k, (if i ∈ I then d else 1)) * F.card := by
      rw [hg.eq_prod_quotBase k, hg.card_filter_prefixFinset_nat_eq k (allowedDigits g I U),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ ↦ hfac_nat i
    have hd_prod : (∏ i ∈ Finset.range k, (if i ∈ I then d else 1)) ≤ d ^ countingFn I k := by
      rw [prod_ite_const (· ∈ I), countingFn_def]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ d)
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ k))))
    exact hprod_nat.trans (Nat.mul_le_mul_right F.card hd_prod)
  have hgk_pos : (0 : ℝ) < (g k : ℝ) := by exact_mod_cast hg.pos k
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hgk_real : (g k : ℝ) ≤ (d : ℝ) ^ countingFn I k * (G.card : ℝ) := by
    rw [hG_card]; exact_mod_cast hgk_le
  have hdiv_le : 1 / (2 * (d : ℝ) ^ countingFn I k) ≤ (G.card : ℝ) / (2 * (g k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hgk_real]
  exact hdiv_le.trans (hsum_G_ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun _ _ _ ↦ by positivity))

end Helpers

/-! ### Main convergence and divergence criteria -/

section MainTheorems

/-- **Nathanson's convergence criterion for $\mathcal{G}$-adic missing-digit harmonic series**:
if `g` has `d`-bounded quotients, each `U i` (`i ∈ I`) is a nonempty proper subset of
`Finset.range (Nat.GAdic.quotBase g i)`, and
`countingFn I k ≥ (1 + δ) * log k / log (d / (d - 1))` eventually for some `δ > 0`,
then the harmonic series `∑' a : gAdicMissingDigitSet g I U, (a : ℝ)⁻¹` converges. -/
theorem gAdicMissingDigitSet_summable {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) (I : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {δ : ℝ} (hδ : 0 < δ)
    (hI : ∀ᶠ (k : ℕ) in Filter.atTop,
      (1 + δ) * Real.log (k : ℝ) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        (countingFn I k : ℝ)) :
    Summable (fun a : gAdicMissingDigitSet g I U ↦ (a : ℝ)⁻¹) := by
  have hg : Nat.GAdic.IsSeq g := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).1
  rw [summable_inv_iff_summable_block_sum hg I U]
  have hd2 : 2 ≤ d := hgd.two_le
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  let p : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hp_pos : 0 < p := by simp only [p]; positivity
  have hlog_inv_pos : 0 < Real.log ((d : ℝ) / ((d : ℝ) - 1)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hlog_p : Real.log p = -Real.log ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [show p = ((d : ℝ) / ((d : ℝ) - 1))⁻¹ by simp only [p, inv_div], Real.log_inv]
  have hev :
      ∀ᶠ m : ℕ in Filter.atTop,
        ‖∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹‖ ≤ (d : ℝ) * ((m : ℝ) ^ (1 + δ))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hI] with m hm1 hmI
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hmul : (1 + δ) * Real.log (m : ℝ) ≤
        (countingFn I m : ℝ) * Real.log ((d : ℝ) / ((d : ℝ) - 1)) :=
      (div_le_iff₀ hlog_inv_pos).mp hmI
    have hlog_le : (countingFn I m : ℝ) * Real.log p ≤ -(1 + δ) * Real.log (m : ℝ) := by
      rw [hlog_p]; linarith
    have hp_le : p ^ countingFn I m ≤ ((m : ℝ) ^ (1 + δ))⁻¹ := by
      rw [← Real.rpow_natCast p (countingFn I m), Real.rpow_def_of_pos hp_pos,
        ← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm, neg_mul] using hlog_le)
    exact (missingBlockFinset_sum_inv_le hgd I U hU m).trans
      (mul_le_mul_of_nonneg_left hp_le (by positivity))
  exact Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (d : ℝ)) hev

/-- **Nathanson's divergence criterion for $\mathcal{G}$-adic missing-digit harmonic series**:
if `g` has `d`-bounded quotients, each `U i` (`i ∈ I`) is a nonempty proper subset of
`Finset.range (Nat.GAdic.quotBase g i)`, and
`countingFn I k ≤ (1 - δ) * log k / log d` eventually for some `δ > 0`,
then the harmonic series `∑' a : gAdicMissingDigitSet g I U, (a : ℝ)⁻¹` diverges. -/
theorem gAdicMissingDigitSet_not_summable {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) (I : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {δ : ℝ} (hδ : 0 < δ)
    (hI : ∀ᶠ (k : ℕ) in Filter.atTop,
      (countingFn I k : ℝ) ≤ (1 - δ) * Real.log (k : ℝ) / Real.log (d : ℝ)) :
    ¬ Summable (fun a : gAdicMissingDigitSet g I U ↦ (a : ℝ)⁻¹) := by
  classical
  intro hsum
  have hg : Nat.GAdic.IsSeq g := (Nat.GAdic.isBoundedQuotients_iff.mp hgd).1
  have hsum_blk : Summable (fun m : ℕ ↦ ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹) :=
    (summable_inv_iff_summable_block_sum hg I U).mp hsum
  let L : ℝ := ∑' m : ℕ, ∑ n ∈ missingBlockFinset g I U m, (n : ℝ)⁻¹
  have hd2 : 2 ≤ d := hgd.two_le
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_lt_one : δ' < 1 := lt_of_le_of_lt (min_le_right δ (1 / 2)) (by norm_num)
  have hI' :
      ∀ᶠ (k : ℕ) in Filter.atTop,
        (countingFn I k : ℝ) ≤ (1 - δ') * Real.log (k : ℝ) / Real.log (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hI] with k hk1 hkI
    have hk_log : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    exact hkI.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ (1 / 2)) 1) hk_log)
      hlog_d_pos.le)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hI'
  have hev_log_half : ∀ᶠ N : ℕ in Filter.atTop, (countingFn I (2 * N) : ℝ) ≤ (N : ℝ) / 2 := by
    have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hscale :
        Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
      have h2N := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop
      have hcomp : Filter.Tendsto (fun N : ℕ ↦ 2 * (Real.log (2 * (N : ℝ)) / (2 * (N : ℝ))))
          Filter.atTop (nhds 0) := by simpa using (hlog_div.comp h2N).const_mul (2 : ℝ)
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
      have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp
    have hbound : Filter.Tendsto
        (fun N : ℕ ↦ ((1 - δ') / Real.log (d : ℝ)) * (Real.log (2 * (N : ℝ)) / (N : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hscale.const_mul ((1 - δ') / Real.log (d : ℝ))
    filter_upwards [Filter.eventually_ge_atTop (max K 1),
      hbound.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hNK hN_half
    have hN1 : 1 ≤ N := le_trans (le_max_right K 1) hNK
    have hNK' : K ≤ N := le_trans (le_max_left K 1) hNK
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hcnt := hK (2 * N) (by omega); push_cast at hcnt
    have hmul := mul_le_mul_of_nonneg_right hN_half.le hNpos.le
    calc (countingFn I (2 * N) : ℝ) ≤ (1 - δ') * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) := hcnt
      _ = (((1 - δ') / Real.log (d : ℝ)) * (Real.log (2 * (N : ℝ)) / (N : ℝ))) * (N : ℝ) := by
        field_simp
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) := hmul
      _ = (N : ℝ) / 2 := by ring
  let c : ℝ := 1 / (4 * (2 : ℝ) ^ (1 - δ'))
  have htend : Filter.Tendsto (fun N : ℕ ↦ c * (N : ℝ) ^ δ') Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop hδ'_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hNK, hN_half, hN_gt_L⟩ :=
    ((Filter.eventually_ge_atTop (max K 1)).and
      (hev_log_half.and (htend.eventually_gt_atTop L))).exists
  have hN1 : 1 ≤ N := le_trans (le_max_right K 1) hNK
  have hNK' : K ≤ N := le_trans (le_max_left K 1) hNK
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let KN : Finset ℕ := (Finset.Ioc N (2 * N)).filter (· ∉ I)
  have hKN_sum_le : ∑ k ∈ KN, ∑ n ∈ missingBlockFinset g I U k, (n : ℝ)⁻¹ ≤ L :=
    hsum_blk.sum_le_tsum KN fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hterm_ge : ∀ k ∈ KN,
      1 / (2 * (2 * (N : ℝ)) ^ (1 - δ')) ≤ ∑ n ∈ missingBlockFinset g I U k, (n : ℝ)⁻¹ := by
    intro k hk
    have hk_ioc := (Finset.mem_filter.mp hk).1
    have hk_gt : N < k := (Finset.mem_Ioc.mp hk_ioc).1
    have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log
      (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le N) hk_gt))
      (by exact_mod_cast (Finset.mem_Ioc.mp hk_ioc).2)
    have hcnt_mul :
        (countingFn I k : ℝ) * Real.log (d : ℝ) ≤ (1 - δ') * Real.log (2 * (N : ℝ)) :=
      ((le_div_iff₀ hlog_d_pos).mp (hK k (le_trans hNK' hk_gt.le))).trans
        (mul_le_mul_of_nonneg_left hlog_k_le (sub_nonneg.mpr hδ'_lt_one.le))
    have hpow_le : (d : ℝ) ^ countingFn I k ≤ (2 * (N : ℝ)) ^ (1 - δ') := by
      rw [← Real.rpow_natCast (d : ℝ) (countingFn I k), Real.rpow_def_of_pos (by positivity),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hcnt_mul)
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)).trans
      (missingBlockFinset_sum_inv_ge hgd I U hU (Finset.mem_filter.mp hk).2)
  have hKN_card : (N : ℝ) / 2 ≤ (KN.card : ℝ) := by
    let KI : Finset ℕ := (Finset.Ioc N (2 * N)).filter (· ∈ I)
    have hKI_sub : KI ⊆ (Finset.range (2 * N + 1)).filter (· ∈ I) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2; omega),
        (Finset.mem_filter.mp hk).2⟩
    have hKI_le_cnt : (KI.card : ℝ) ≤ (N : ℝ) / 2 := le_trans (by exact_mod_cast
      (by rw [countingFn_def]; exact Finset.card_le_card hKI_sub : KI.card ≤ countingFn I (2 * N)))
      hN_half
    have hsplit : KN.card + KI.card = (Finset.Ioc N (2 * N)).card := by
      rw [add_comm]; exact Finset.card_filter_add_card_filter_not (· ∈ I)
    have hreal_split : (KN.card : ℝ) + (KI.card : ℝ) = (N : ℝ) := by
      exact_mod_cast (hsplit.trans (by rw [Nat.card_Ioc]; omega))
    linarith
  have hsum_KN_ge : c * (N : ℝ) ^ δ' ≤ ∑ k ∈ KN, ∑ n ∈ missingBlockFinset g I U k, (n : ℝ)⁻¹ := by
    have hc_eq : ((N : ℝ) / 2) * (1 / (2 * (2 * (N : ℝ)) ^ (1 - δ'))) = c * (N : ℝ) ^ δ' := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have hsub : (N : ℝ) / (N : ℝ) ^ (1 - δ') = (N : ℝ) ^ δ' := by
        nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_sub hNpos]; ring_nf
      calc ((N : ℝ) / 2) * (1 / (2 * ((2 : ℝ) ^ (1 - δ') * (N : ℝ) ^ (1 - δ')))) =
            c * ((N : ℝ) / (N : ℝ) ^ (1 - δ')) := by simp only [c]; ring
        _ = c * (N : ℝ) ^ δ' := by rw [hsub]
    calc c * (N : ℝ) ^ δ' = ((N : ℝ) / 2) * (1 / (2 * (2 * (N : ℝ)) ^ (1 - δ'))) := hc_eq.symm
      _ ≤ (KN.card : ℝ) * (1 / (2 * (2 * (N : ℝ)) ^ (1 - δ'))) := by gcongr
      _ = ∑ _k ∈ KN, 1 / (2 * (2 * (N : ℝ)) ^ (1 - δ')) := by simp
      _ ≤ ∑ k ∈ KN, ∑ n ∈ missingBlockFinset g I U k, (n : ℝ)⁻¹ := Finset.sum_le_sum hterm_ge
  linarith

end MainTheorems

/-! ### Concrete non-constant-base intended-domain witnesses -/

section Witnesses

private lemma alternatingSeq_ne_powSeq (b : ℕ) :
    Nat.GAdic.alternatingSeq ≠ Nat.GAdic.powSeq b := by
  intro heq
  have h1 : Nat.GAdic.alternatingSeq 1 = Nat.GAdic.powSeq b 1 := congrFun heq 1
  have h2 : Nat.GAdic.alternatingSeq 2 = Nat.GAdic.powSeq b 2 := congrFun heq 2
  rw [Nat.GAdic.alternatingSeq_succ, Nat.GAdic.alternatingSeq_zero,
    Nat.GAdic.powSeq_def, pow_one] at h1
  simp only [Nat.zero_mod, ↓reduceIte, one_mul] at h1; subst h1
  rw [Nat.GAdic.alternatingSeq_succ, Nat.GAdic.alternatingSeq_succ, Nat.GAdic.alternatingSeq_zero,
    Nat.GAdic.powSeq_def] at h2
  norm_num at h2

private lemma singleton_ssubset_range_of_two_le {c m : ℕ} (hc : c < 2) (hm : 2 ≤ m) :
    ({c} : Finset ℕ) ⊂ Finset.range m := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨1 - c, Finset.mem_range.mpr (by omega), by simp only [Finset.mem_singleton]; omega⟩
  · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_range.mpr (by omega)

/-- Concrete non-constant-base convergent witness: on `Nat.GAdic.alternatingSeq` (`d = 3`),
`I = Set.univ`, `U _ = {0}`, and `δ = 1`, all hypotheses of `gAdicMissingDigitSet_summable` hold,
the missing-digit set is nonempty, and its harmonic series converges. -/
theorem exists_alternatingSeq_missingDigitSet_summable_witness :
    ∃ (g : ℕ → ℕ) (d : ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (δ : ℝ),
      g = Nat.GAdic.alternatingSeq ∧ d = 3 ∧ I = Set.univ ∧
      U = (fun _ ↦ ({0} : Finset ℕ)) ∧ δ = 1 ∧
      (∀ b : ℕ, g ≠ Nat.GAdic.powSeq b) ∧ Nat.GAdic.IsBoundedQuotients g d ∧
      (∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i)) ∧ 0 < δ ∧
      (∀ᶠ (k : ℕ) in Filter.atTop,
        (1 + δ) * Real.log (k : ℝ) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
          (countingFn I k : ℝ)) ∧
      (gAdicMissingDigitSet g I U).Nonempty ∧
      Summable (fun a : gAdicMissingDigitSet g I U ↦ (a : ℝ)⁻¹) := by
  let g : ℕ → ℕ := Nat.GAdic.alternatingSeq
  let d : ℕ := 3
  let I : Set ℕ := Set.univ
  let U : ℕ → Finset ℕ := fun _ ↦ ({0} : Finset ℕ)
  let δ : ℝ := 1
  have hgd : Nat.GAdic.IsBoundedQuotients g d := Nat.GAdic.isBoundedQuotients_alternatingSeq
  have hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i) :=
    fun i _ ↦ ⟨Finset.singleton_nonempty 0, singleton_ssubset_range_of_two_le (by omega)
      (Nat.GAdic.isSeq_alternatingSeq.two_le_quotBase i)⟩
  have hδ : (0 : ℝ) < δ := by norm_num [δ]
  have hI : ∀ᶠ (k : ℕ) in Filter.atTop,
      (1 + δ) * Real.log (k : ℝ) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        (countingFn I k : ℝ) := by
    have hlog32 : (1 / 3 : ℝ) ≤ Real.log ((3 : ℝ) / ((3 : ℝ) - 1)) := by
      have h23 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      rw [show (3 : ℝ) / ((3 : ℝ) - 1) = ((2 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv]; linarith
    filter_upwards [Filter.eventually_ge_atTop (120 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_k12 := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / 12)
    have hlog_12 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    have hlog_k : Real.log (k : ℝ) ≤ (k : ℝ) / 12 + 10 := by
      have hsplit : Real.log (k : ℝ) = Real.log ((k : ℝ) / 12) + Real.log 12 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
      linarith
    have hlog_k_nonneg : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hdiv : (1 + δ) * Real.log (k : ℝ) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        6 * Real.log (k : ℝ) := by
      rw [show (d : ℝ) = 3 by norm_num [d], show (1 + δ) = 2 by norm_num [δ],
        div_le_iff₀ (by linarith)]
      nlinarith
    have hkr : (120 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [I, countingFn_univ, Nat.cast_add, Nat.cast_one]; linarith
  have hne : (gAdicMissingDigitSet g I U).Nonempty := by
    refine ⟨1, ?_⟩
    have hblk : 1 ∈ Nat.GAdic.block g 1 := by
      rw [Nat.GAdic.mem_block_iff]
      simp [g, Nat.GAdic.alternatingSeq_zero, Nat.GAdic.alternatingSeq_succ]
    refine ((mem_gAdicMissingDigitSet_inter_block_iff Nat.GAdic.isSeq_alternatingSeq).mpr
      ⟨hblk, fun i hi _ ↦ ?_⟩).1
    obtain rfl : i = 0 := by omega
    rw [Nat.GAdic.digit_def, Nat.GAdic.quotBase_alternatingSeq_even (by simp)]; simp [U]
  exact ⟨g, d, I, U, δ, rfl, rfl, rfl, rfl, rfl, alternatingSeq_ne_powSeq, hgd, hU, hδ, hI, hne,
    gAdicMissingDigitSet_summable hgd I U hU hδ hI⟩

/-- Concrete non-constant-base divergent witness: on `Nat.GAdic.alternatingSeq` (`d = 3`),
`I = Set.range (fun k : ℕ ↦ 10 ^ k)`, `U _ = {1}`, and `δ = 1 / 4`, all hypotheses of
`gAdicMissingDigitSet_not_summable` hold, the missing-digit set is nonempty, and its harmonic
series diverges. -/
theorem exists_alternatingSeq_missingDigitSet_not_summable_witness :
    ∃ (g : ℕ → ℕ) (d : ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (δ : ℝ),
      g = Nat.GAdic.alternatingSeq ∧ d = 3 ∧ I = Set.range (fun k : ℕ ↦ 10 ^ k) ∧
      U = (fun _ ↦ ({1} : Finset ℕ)) ∧ δ = 1 / 4 ∧
      (∀ b : ℕ, g ≠ Nat.GAdic.powSeq b) ∧ Nat.GAdic.IsBoundedQuotients g d ∧
      (∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i)) ∧ 0 < δ ∧
      (∀ᶠ (k : ℕ) in Filter.atTop,
        (countingFn I k : ℝ) ≤ (1 - δ) * Real.log (k : ℝ) / Real.log (d : ℝ)) ∧
      (gAdicMissingDigitSet g I U).Nonempty ∧
      ¬ Summable (fun a : gAdicMissingDigitSet g I U ↦ (a : ℝ)⁻¹) := by
  classical
  let g : ℕ → ℕ := Nat.GAdic.alternatingSeq
  let d : ℕ := 3
  let I : Set ℕ := Set.range (fun k : ℕ ↦ 10 ^ k)
  let U : ℕ → Finset ℕ := fun _ ↦ ({1} : Finset ℕ)
  let δ : ℝ := 1 / 4
  have hgd : Nat.GAdic.IsBoundedQuotients g d := Nat.GAdic.isBoundedQuotients_alternatingSeq
  have hU : ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i) :=
    fun i _ ↦ ⟨Finset.singleton_nonempty 1, singleton_ssubset_range_of_two_le (by omega)
      (Nat.GAdic.isSeq_alternatingSeq.two_le_quotBase i)⟩
  have hδ : (0 : ℝ) < δ := by norm_num [δ]
  have hI : ∀ᶠ (k : ℕ) in Filter.atTop,
      (countingFn I k : ℝ) ≤ (1 - δ) * Real.log (k : ℝ) / Real.log (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (81 : ℕ)] with k hk
    let J : Finset ℕ := (Finset.range (k + 1)).filter (fun j ↦ 10 ^ j ≤ k)
    have hS_eq : (Finset.range (k + 1)).filter (· ∈ I) = J.image (fun j ↦ 10 ^ j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, J, I, Set.mem_range]
      refine ⟨fun ⟨hx_lt, j, hj⟩ ↦ ⟨j, ⟨?_, hj ▸ by omega⟩, hj⟩,
        fun ⟨j, ⟨_, hj_le⟩, hj⟩ ↦ ⟨hj ▸ by omega, j, hj⟩⟩
      have hj_lt : j < 10 ^ j := Nat.lt_pow_self (by decide : 1 < 10)
      omega
    have hc_pos : 1 ≤ countingFn I k := by
      rw [countingFn_def, hS_eq,
        Finset.card_image_of_injective J (pow_right_strictMono₀ (by decide : 1 < 10)).injective]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by norm_num; omega⟩⟩
    have h10_pow_le : 10 ^ (countingFn I k - 1) ≤ k := by
      by_contra hgt
      push Not at hgt
      have hJ_sub : J ⊆ Finset.range (countingFn I k - 1) := fun j hj ↦
        Finset.mem_range.mpr ((pow_right_strictMono₀ (by decide : 1 < 10)).lt_iff_lt.mp
          (lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hgt))
      have hle_card : J.card ≤ countingFn I k - 1 :=
        (Finset.card_le_card hJ_sub).trans (Finset.card_range _).le
      have hc_eq : countingFn I k = J.card := by
        rw [countingFn_def, hS_eq,
          Finset.card_image_of_injective J (pow_right_strictMono₀ (by decide : 1 < 10)).injective]
      omega
    have hlog_pow : ((countingFn I k : ℝ) - 1) * Real.log 10 ≤ Real.log (k : ℝ) := by
      have hlog_le := Real.log_le_log (by positivity)
        (by exact_mod_cast h10_pow_le : ((10 : ℝ) ^ (countingFn I k - 1)) ≤ (k : ℝ))
      rwa [Real.log_pow, Nat.cast_sub hc_pos, Nat.cast_one] at hlog_le
    have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog_9_10 : 2 * Real.log (3 : ℝ) ≤ Real.log 10 := by
      have hlog := Real.log_le_log (by positivity) (by norm_num : (3 : ℝ) ^ 2 ≤ 10)
      rwa [Real.log_pow] at hlog
    have hlog_81 : 4 * Real.log (3 : ℝ) ≤ Real.log (k : ℝ) := by
      have hlog := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : 81 ≤ k) : (3 : ℝ) ^ 4 ≤ (k : ℝ))
      rwa [Real.log_pow] at hlog
    have h1 : ((countingFn I k : ℝ) - 1) * (2 * Real.log (3 : ℝ)) ≤ Real.log (k : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hlog_9_10
        (sub_nonneg.mpr (by exact_mod_cast hc_pos))) hlog_pow
    rw [show (d : ℝ) = 3 by norm_num [d], show δ = 1 / 4 by norm_num [δ], le_div_iff₀ hlog3_pos]
    linarith
  have hne : (gAdicMissingDigitSet g I U).Nonempty := by
    refine ⟨4, ?_⟩
    have hg1 : g 1 = 2 := by simp [g, Nat.GAdic.alternatingSeq_succ, Nat.GAdic.alternatingSeq_zero]
    have hg2 : g 2 = 6 := by simp [g, Nat.GAdic.alternatingSeq_succ, Nat.GAdic.alternatingSeq_zero]
    have hblk : 4 ∈ Nat.GAdic.block g 2 := by
      rw [Nat.GAdic.mem_block_iff]
      simpa only [Nat.add_one_sub_one, hg1, hg2] using (by omega : 2 ≤ 4 ∧ 4 < 6)
    refine ((mem_gAdicMissingDigitSet_inter_block_iff Nat.GAdic.isSeq_alternatingSeq).mpr
      ⟨hblk, fun i hi _ ↦ ?_⟩).1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Nat.GAdic.digit_def, Nat.GAdic.quotBase_alternatingSeq_even (by simp)]; simp [U]
    · rw [Nat.GAdic.digit_def, Nat.GAdic.quotBase_alternatingSeq_odd (by decide : Odd 1)]; simp [U]
  exact ⟨g, d, I, U, δ, rfl, rfl, rfl, rfl, rfl, alternatingSeq_ne_powSeq, hgd, hU, hδ, hI, hne,
    gAdicMissingDigitSet_not_summable hgd I U hU hδ hI⟩

end Witnesses

end Papers.arxiv_2010_06719
