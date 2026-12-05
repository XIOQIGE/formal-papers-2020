module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Curious convergent
   series of integers with missing digits", arXiv:2006.13345v5, https://arxiv.org/abs/2006.13345.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13345.Defs

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Harmonic Series, Upper Asymptotic Density, and Block-Partition Summability

This module formalizes Lemma 2 and the block-partition harmonic series decomposition from Section 2
of Melvyn B. Nathanson, *"Curious convergent series of integers with missing digits"*
(`arXiv:2006.13345v5`, `main.tex`):

- **Density-zero criterion (Lemma 2, `main.tex` lines 262–301)**:
  `not_summable_recip_of_upperNaturalDensity_pos` (positive upper asymptotic density implies
  divergence of $\sum_{a \in A} 1/a$) and `hasAsymptoticDensity_zero_of_summable_recip`
  (convergence of $\sum_{a \in A} 1/a$ implies asymptotic density $d(A) = 0$).
- **Converse non-equivalence via prime numbers (`main.tex` lines 303–304)**:
  `hasAsymptoticDensity_primes_zero` (Chebyshev upper bound gives $d(\mathbb{P}) = 0$),
  `not_summable_recip_primes` (Euler/Erdős divergence $\sum_p 1/p = \infty$), and
  `exists_hasAsymptoticDensity_zero_and_not_summable_recip`.
- **Block-partition summability infrastructure**:
  `summable_recip_missingDigitsSet_iff_block`, tail invariance
  `summable_recip_missingDigitsSet_iff_tail`, and block reciprocal enclosures
  `sum_missingDigitsBlock_recip_le` and `le_sum_missingDigitsBlock_recip`.

## Main declarations

- `Papers.arxiv_2006_13345.summable_subtype_recip_iff_indicator`
- `Papers.arxiv_2006_13345.not_summable_recip_of_upperNaturalDensity_pos`
- `Papers.arxiv_2006_13345.hasAsymptoticDensity_zero_of_summable_recip`
- `Papers.arxiv_2006_13345.hasAsymptoticDensity_primes_zero`,
  `Papers.arxiv_2006_13345.not_summable_recip_primes`,
  `Papers.arxiv_2006_13345.exists_hasAsymptoticDensity_zero_and_not_summable_recip`
- `Papers.arxiv_2006_13345.summable_recip_missingDigitsSet_iff_block`,
  `Papers.arxiv_2006_13345.summable_recip_missingDigitsSet_iff_tail`,
  `Papers.arxiv_2006_13345.sum_missingDigitsBlock_recip_le`,
  `Papers.arxiv_2006_13345.le_sum_missingDigitsBlock_recip`,
  `Papers.arxiv_2006_13345.not_summable_recip_of_frequently_block_div_ge`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 2, Lemma 2 (Eq. (6), `lines 262–301`):
    `not_summable_recip_of_upperNaturalDensity_pos`,
    `hasAsymptoticDensity_zero_of_summable_recip`.
  - Section 2 (`lines 303–304`): `hasAsymptoticDensity_primes_zero`,
    `not_summable_recip_primes`, `exists_hasAsymptoticDensity_zero_and_not_summable_recip`.
  - Sections 2–3 block sums (`lines 370–379`, `392–401`, `550–558`):
    `summable_recip_missingDigitsSet_iff_block`, `summable_recip_missingDigitsSet_iff_tail`,
    `sum_missingDigitsBlock_recip_le`, `le_sum_missingDigitsBlock_recip`.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2006_13345

/-! ### Subtype vs indicator reciprocal summability and Lemma 2 -/

section DensityLemma

/-- Reciprocal summability over a subtype `A : Set ℕ` is equivalent to summability of the
indicator `A.indicator (fun n : ℕ ↦ (1 : ℝ) / n)` on `ℕ`. -/
theorem summable_subtype_recip_iff_indicator (A : Set ℕ) :
    Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) ↔
      Summable (A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) :=
  summable_subtype_iff_indicator (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))

/-- Every finite subset `A : Set ℕ` has summable reciprocals. -/
theorem finite_summable_recip {A : Set ℕ} (hA : A.Finite) :
    Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) := by
  have : Finite A := hA.to_subtype
  exact Summable.of_finite

private noncomputable def nextUpperStep (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (m : ℕ) : ℕ :=
  (Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (Dynamics.isCoboundedUnder_prefixCardIcc_div A)
      (sub_lt_self (Dynamics.upperNaturalDensity A) hε)) m).choose

private theorem nextUpperStep_spec (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    m ≤ nextUpperStep A ε hε m ∧
      Dynamics.upperNaturalDensity A - ε <
        (Dynamics.prefixCardIcc A (nextUpperStep A ε hε m) : ℝ) /
          (nextUpperStep A ε hε m : ℝ) :=
  (Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (Dynamics.isCoboundedUnder_prefixCardIcc_div A)
      (sub_lt_self (Dynamics.upperNaturalDensity A) hε)) m).choose_spec

private noncomputable def doublingUpperSeq (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) : ℕ → ℕ
  | 0 => nextUpperStep A ε hε (max N₀ 1)
  | k + 1 => nextUpperStep A ε hε (2 * doublingUpperSeq A ε hε N₀ k + 1)

private theorem doublingUpperSeq_spec (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (N₀ k : ℕ) :
    Dynamics.upperNaturalDensity A - ε <
      (Dynamics.prefixCardIcc A (doublingUpperSeq A ε hε N₀ k) : ℝ) /
        (doublingUpperSeq A ε hε N₀ k : ℝ) := by
  cases k with
  | zero => exact (nextUpperStep_spec A ε hε (max N₀ 1)).2
  | succ k => exact (nextUpperStep_spec A ε hε (2 * doublingUpperSeq A ε hε N₀ k + 1)).2

private theorem doublingUpperSeq_step (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (N₀ k : ℕ) :
    2 * doublingUpperSeq A ε hε N₀ k < doublingUpperSeq A ε hε N₀ (k + 1) := by
  have hle := (nextUpperStep_spec A ε hε (2 * doublingUpperSeq A ε hε N₀ k + 1)).1
  change 2 * doublingUpperSeq A ε hε N₀ k + 1 ≤ doublingUpperSeq A ε hε N₀ (k + 1) at hle
  omega

private theorem doublingUpperSeq_ge (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (N₀ k : ℕ) :
    max N₀ 1 ≤ doublingUpperSeq A ε hε N₀ k := by
  induction k with
  | zero => exact (nextUpperStep_spec A ε hε (max N₀ 1)).1
  | succ k ih =>
    have hstep := doublingUpperSeq_step A ε hε N₀ k
    omega

private theorem doublingUpperSeq_mono (A : Set ℕ) (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    Monotone (doublingUpperSeq A ε hε N₀) :=
  monotone_nat_of_le_succ fun k ↦ by
    have hstep := doublingUpperSeq_step A ε hε N₀ k
    omega

/-- Positive upper asymptotic density (`0 < Dynamics.upperNaturalDensity A`) implies divergence of
the harmonic series $\sum_{a \in A} 1/a$. -/
theorem not_summable_recip_of_upperNaturalDensity_pos {A : Set ℕ}
    (hpos : 0 < Dynamics.upperNaturalDensity A) :
    ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) := by
  classical
  intro hsum
  set α : ℝ := Dynamics.upperNaturalDensity A
  set ε : ℝ := α / 6
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ) < α + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right α hε)
      (Dynamics.isBoundedUnder_prefixCardIcc_div A)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let seq : ℕ → ℕ := doublingUpperSeq A ε hε N₀
  have hge : ∀ k, max N₀ 1 ≤ seq k := doublingUpperSeq_ge A ε hε N₀
  have hdouble : ∀ k, 2 * seq k < seq (k + 1) := doublingUpperSeq_step A ε hε N₀
  have hmono : Monotone seq := doublingUpperSeq_mono A ε hε N₀
  have hstep_sum : ∀ i : ℕ,
      (α - 3 * ε) / 2 <
        ∑ a ∈ (Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A), (1 : ℝ) / (a : ℝ) := by
    intro i
    have hlt_2 : 2 * seq i < seq (i + 1) := hdouble i
    have hseq_pos_i : 0 < seq i := lt_of_lt_of_le (by omega : 0 < max N₀ 1) (hge i)
    have hseq_pos_succ : 0 < seq (i + 1) := by omega
    have hlo : α - ε < (Dynamics.prefixCardIcc A (seq (i + 1)) : ℝ) / (seq (i + 1) : ℝ) :=
      doublingUpperSeq_spec A ε hε N₀ (i + 1)
    have hhi : (Dynamics.prefixCardIcc A (seq i) : ℝ) / (seq i : ℝ) < α + ε :=
      hN₀ (seq i) ((le_max_left N₀ 1).trans (hge i))
    have hcard_lo :
        (α - ε) * (seq (i + 1) : ℝ) < (Dynamics.prefixCardIcc A (seq (i + 1)) : ℝ) := by
      rwa [lt_div_iff₀ (Nat.cast_pos.mpr hseq_pos_succ)] at hlo
    have hcard_hi :
        (Dynamics.prefixCardIcc A (seq i) : ℝ) < (α + ε) * (seq i : ℝ) := by
      rwa [div_lt_iff₀ (Nat.cast_pos.mpr hseq_pos_i)] at hhi
    have hsplit_set :
        (Finset.Icc 1 (seq (i + 1))).filter (· ∈ A) =
          (Finset.Icc 1 (seq i)).filter (· ∈ A) ∪
            (Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, ha⟩
        exact (le_or_gt a (seq i)).elim (fun h ↦ Or.inl ⟨⟨h1, h⟩, ha⟩)
          (fun h ↦ Or.inr ⟨⟨h, h2⟩, ha⟩)
      · rintro (⟨⟨h1, _⟩, ha⟩ | ⟨⟨_, h2⟩, ha⟩) <;> exact ⟨⟨by omega, by omega⟩, ha⟩
    have hdisj :
        Disjoint ((Finset.Icc 1 (seq i)).filter (· ∈ A))
          ((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2).1).1
      omega
    have hcard_eq :
        Dynamics.prefixCardIcc A (seq i) +
            ((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)).card =
          Dynamics.prefixCardIcc A (seq (i + 1)) := by
      rw [Dynamics.prefixCardIcc_eq_card_filter, Dynamics.prefixCardIcc_eq_card_filter,
        hsplit_set, Finset.card_union_of_disjoint hdisj]
    have hcard_Ioc_cast :
        (((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)).card : ℝ) =
          (Dynamics.prefixCardIcc A (seq (i + 1)) : ℝ) -
            (Dynamics.prefixCardIcc A (seq i) : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hcard_eq
      push_cast at hcast
      linarith
    have hhalf : (seq i : ℝ) < (seq (i + 1) : ℝ) / 2 := by
      have : (2 : ℝ) * (seq i : ℝ) < (seq (i + 1) : ℝ) := by exact_mod_cast hlt_2
      linarith
    have hα_pos : 0 ≤ α + ε := by positivity
    have hmul_half : (α + ε) * (seq i : ℝ) ≤ (α + ε) * ((seq (i + 1) : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hhalf.le hα_pos
    have hcard_diff_gt :
        (seq (i + 1) : ℝ) * ((α - 3 * ε) / 2) <
          (((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)).card : ℝ) := by
      rw [hcard_Ioc_cast]
      linarith
    have hterm_ge : ∀ a ∈ (Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A),
        (1 : ℝ) / (seq (i + 1) : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
      intro a ha
      have ha_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_le : (a : ℝ) ≤ (seq (i + 1) : ℝ) := Nat.cast_le.mpr ha_ioc.2
      exact div_le_div_of_nonneg_left zero_le_one ha_pos ha_le
    have hsum_ge :
        (((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)).card : ℝ) / (seq (i + 1) : ℝ) ≤
          ∑ a ∈ (Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A), (1 : ℝ) / (a : ℝ) := by
      have hle := Finset.sum_le_sum hterm_ge
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul] at hle ⊢
      exact hle
    have hdiv_gt :
        (α - 3 * ε) / 2 <
          (((Finset.Ioc (seq i) (seq (i + 1))).filter (· ∈ A)).card : ℝ) / (seq (i + 1) : ℝ) := by
      rw [lt_div_iff₀ (Nat.cast_pos.mpr hseq_pos_succ), mul_comm]
      exact hcard_diff_gt
    exact hdiv_gt.trans_le hsum_ge
  let S : ℕ → Finset ℕ := fun k ↦ (Finset.Ioc (seq 0) (seq k)).filter (· ∈ A)
  have hS_bound : ∀ k : ℕ,
      (k : ℝ) * ((α - 3 * ε) / 2) ≤ ∑ a ∈ S k, (1 : ℝ) / (a : ℝ) := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hk_le : seq 0 ≤ seq k := hmono (Nat.zero_le k)
      have hstep_k : 2 * seq k < seq (k + 1) := hdouble k
      have hk_succ_le : seq k ≤ seq (k + 1) := by omega
      have hsplit : S (k + 1) = S k ∪ (Finset.Ioc (seq k) (seq (k + 1))).filter (· ∈ A) := by
        ext a
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, ha⟩
          exact (le_or_gt a (seq k)).elim (fun h ↦ Or.inl ⟨⟨h1, h⟩, ha⟩)
            (fun h ↦ Or.inr ⟨⟨h, h2⟩, ha⟩)
        · rintro (⟨⟨h1, _⟩, ha⟩ | ⟨⟨_, h2⟩, ha⟩) <;> exact ⟨⟨by omega, by omega⟩, ha⟩
      have hdisj : Disjoint (S k) ((Finset.Ioc (seq k) (seq (k + 1))).filter (· ∈ A)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2).1).1
        omega
      rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep_sum k]
  have htsum_ge : ∀ k : ℕ,
      (k : ℝ) * ((α - 3 * ε) / 2) ≤ ∑' a : A, (1 : ℝ) / (a : ℝ) := by
    intro k
    have hind : Summable (A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) :=
      (summable_subtype_recip_iff_indicator A).mp hsum
    have hsum_le : ∑ a ∈ S k, (1 : ℝ) / (a : ℝ) ≤
        ∑' n : ℕ, A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) n := by
      have hfin : ∑ a ∈ S k, (1 : ℝ) / (a : ℝ) =
          ∑ a ∈ S k, A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.indicator_of_mem (Finset.mem_filter.mp ha).2]
      rw [hfin]
      exact hind.sum_le_tsum (S k) fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n
    have htsum_eq :
        ∑' n : ℕ, A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) n =
          ∑' a : A, (1 : ℝ) / (a : ℝ) :=
      (tsum_subtype A (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))).symm
    exact (hS_bound k).trans (hsum_le.trans_eq htsum_eq)
  have hc_pos : 0 < (α - 3 * ε) / 2 := by
    dsimp [ε]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((∑' a : A, (1 : ℝ) / (a : ℝ)) / ((α - 3 * ε) / 2))
  have hcontra := htsum_ge k
  have hk_mul : (∑' a : A, (1 : ℝ) / (a : ℝ)) < (k : ℝ) * ((α - 3 * ε) / 2) :=
    (div_lt_iff₀ hc_pos).mp hk
  linarith

/-- Convergence of the harmonic series $\sum_{a \in A} 1/a$ over `A : Set ℕ` implies that `A` has
asymptotic density zero. -/
theorem hasAsymptoticDensity_zero_of_summable_recip {A : Set ℕ}
    (hsum : Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ))) :
    ProbabilityTheory.HasAsymptoticDensity A 0 := by
  refine (hasAsymptoticDensity_zero_iff_upperNaturalDensity_eq_zero A).mpr ?_
  refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg A)
  by_contra! hgt
  exact not_summable_recip_of_upperNaturalDensity_pos hgt hsum

end DensityLemma

/-! ### Prime numbers: asymptotic density zero with divergent harmonic series -/

section PrimesConverseFailure

/-- The set of prime numbers `{p : ℕ | p.Prime}` has asymptotic natural density zero. -/
theorem hasAsymptoticDensity_primes_zero :
    ProbabilityTheory.HasAsymptoticDensity {p : ℕ | p.Prime} 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  let ub : ℕ → ℝ := fun n ↦ if n ≤ 4 then 1 else Real.log 4 / Real.log √(n : ℝ) + 1 / √(n : ℝ)
  refine squeeze_zero (g := ub) (ProbabilityTheory.natInitialDensity_nonneg _) (fun n ↦ ?_) ?_
  · rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_count]
    change (Nat.primeCounting' n : ℝ) / (n : ℝ) ≤ ub n
    dsimp only [ub]
    split_ifs with hn4
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hle : Nat.primeCounting' n ≤ n := Nat.count_le Nat.Prime
        exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr (Nat.cast_le.mpr hle)
    · have hn_gt : 4 < n := Nat.lt_of_not_ge hn4
      have hnx_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hpi_le : (Nat.primeCounting' n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
        exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ n)
      have hcheb : (Nat.primeCounting n : ℝ) ≤
          Real.log 4 * (n : ℝ) / Real.log √(n : ℝ) + √(n : ℝ) := by
        simpa only [Nat.floor_natCast] using Chebyshev.pi_le_log4_mul_div hnx_gt
      calc (Nat.primeCounting' n : ℝ) / (n : ℝ)
          ≤ (Real.log 4 * (n : ℝ) / Real.log √(n : ℝ) + √(n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hpi_le.trans hcheb) hn_pos.le
        _ = Real.log 4 / Real.log √(n : ℝ) + 1 / √(n : ℝ) := by
            rw [add_div, div_right_comm, mul_div_cancel_right₀ _ hn_pos.ne']
            congr 1
            rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
  · have hlim_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim_log : Tendsto (fun n : ℕ ↦ Real.log √(n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hlim_sqrt
    have h1 : Tendsto (fun n : ℕ ↦ Real.log 4 / Real.log √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlim_log
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlim_sqrt
    have hsum : Tendsto (fun n : ℕ ↦ Real.log 4 / Real.log √(n : ℝ) + 1 / √(n : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 4] with n hn
    simp [ub, Nat.not_le.mpr hn]

/-- The sum of the reciprocals of the primes diverges. -/
theorem not_summable_recip_primes :
    ¬ Summable (fun p : {p : ℕ | p.Prime} ↦ (1 : ℝ) / (p : ℝ)) := by
  rw [summable_subtype_recip_iff_indicator]
  exact not_summable_one_div_on_primes

/-- The set of prime numbers provides a set of positive integers with asymptotic density zero whose
reciprocal series diverges, showing that asymptotic density zero does not imply convergence of the
harmonic series. -/
theorem exists_hasAsymptoticDensity_zero_and_not_summable_recip :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      ProbabilityTheory.HasAsymptoticDensity A 0 ∧
      ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) :=
  ⟨{p : ℕ | p.Prime}, fun _ hp ↦ hp.pos, hasAsymptoticDensity_primes_zero,
    not_summable_recip_primes⟩

end PrimesConverseFailure

/-! ### Block-partition summability for missing-digit sets -/

section BlockSeries

/-- Partition equivalence for harmonic series over `missingDigitsSet g I U`:
$\sum_{a \in A} 1/a < \infty$ if and only if $\sum_{k=0}^\infty \sum_{a \in A_k} 1/a < \infty$. -/
theorem summable_recip_missingDigitsSet_iff_block {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) :
    Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) ↔
      Summable (fun k : ℕ ↦ ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ)) := by
  let s : ℕ → Set (missingDigitsSet g I U) :=
    fun k ↦ {a : missingDigitsSet g I U | (a : ℕ) ∈ missingDigitsBlock g I U k}
  have hs : ∀ a : missingDigitsSet g I U, ∃! k : ℕ, a ∈ s k := by
    intro a
    obtain ⟨k, hk⟩ := (mem_missingDigitsSet_iff_exists_block hg).mp a.2
    refine ⟨k, hk, fun k' hk' ↦ ?_⟩
    by_contra hne
    have hdisj := missingDigitsBlock_pairwiseDisjoint hg I U hne
    exact (Finset.disjoint_left.mp hdisj) hk' hk
  have hpart := summable_partition (f := fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ))
    (fun _ ↦ by positivity) hs
  have hfin : ∀ k : ℕ, Summable (fun a : s k ↦ (1 : ℝ) / ((a : missingDigitsSet g I U) : ℝ)) :=
    fun k ↦ by
      have hfin_set : (s k).Finite := by
        refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
        exact (missingDigitsBlock g I U k).finite_toSet.subset fun y ⟨a, ha, hya⟩ ↦ hya ▸ ha
      have : Finite (s k) := hfin_set.to_subtype
      exact Summable.of_finite
  have htsum_eq : ∀ k : ℕ,
      (∑' a : s k, (1 : ℝ) / ((a : missingDigitsSet g I U) : ℝ)) =
        ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
    intro k
    let e : s k ≃ missingDigitsBlock g I U k :=
      { toFun := fun a ↦ ⟨(a : ℕ), a.2⟩
        invFun := fun b ↦ ⟨⟨b.1, (mem_missingDigitsSet_iff_exists_block hg).mpr ⟨k, b.2⟩⟩, b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.tsum_eq e.symm, tsum_fintype]
    dsimp only [e]
    exact Finset.sum_coe_sort (missingDigitsBlock g I U k) (fun a ↦ (1 : ℝ) / (a : ℝ))
  rw [hpart]
  constructor
  · rintro ⟨_, hsum_k⟩
    simpa only [htsum_eq] using hsum_k
  · intro hsum_k
    exact ⟨hfin, by simpa only [htsum_eq] using hsum_k⟩

/-- Tail-shift equivalence for harmonic series over `missingDigitsSet g I U`:
$\sum_{a \in A} 1/a < \infty$ iff $\sum_{k=0}^\infty \sum_{a \in A_{k + k_0}} 1/a < \infty$. -/
theorem summable_recip_missingDigitsSet_iff_tail {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k₀ : ℕ) :
    Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) ↔
      Summable (fun k : ℕ ↦ ∑ a ∈ missingDigitsBlock g I U (k + k₀), (1 : ℝ) / (a : ℝ)) := by
  rw [summable_recip_missingDigitsSet_iff_block hg I U, ← summable_nat_add_iff k₀]

/-- Upper bound for the block reciprocal sum:
$\sum_{a \in A_k} 1/a \le |A_k| / g_k$. -/
theorem sum_missingDigitsBlock_recip_le {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) ≤
      ((missingDigitsBlock g I U k).card : ℝ) / (g k : ℝ) := by
  have hgk_pos : (0 : ℝ) < (g k : ℝ) := Nat.cast_pos.mpr (hg.pos k)
  have hterm : ∀ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / (g k : ℝ) := by
    intro a ha
    have hmem := Nat.GAdic.mem_block_iff.mp (missingDigitsBlock_subset_block g I U k ha)
    have hle : (g k : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmem.1
    exact div_le_div_of_nonneg_left zero_le_one hgk_pos hle
  calc ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ)
      ≤ ∑ _a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (g k : ℝ) := Finset.sum_le_sum hterm
    _ = ((missingDigitsBlock g I U k).card : ℝ) / (g k : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Lower bound for the block reciprocal sum:
$|A_k| / g_{k+1} \le \sum_{a \in A_k} 1/a$. -/
theorem le_sum_missingDigitsBlock_recip {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ) ≤
      ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
  have hterm : ∀ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (g (k + 1) : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
    intro a ha
    have hmem := Nat.GAdic.mem_block_iff.mp (missingDigitsBlock_subset_block g I U k ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (hg.pos k) hmem.1)
    have hle : (a : ℝ) ≤ (g (k + 1) : ℝ) := by exact_mod_cast hmem.2.le
    exact div_le_div_of_nonneg_left zero_le_one ha_pos hle
  calc ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)
      = ∑ _a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (g (k + 1) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := Finset.sum_le_sum hterm

/-- Divergence criterion from block lower bounds: if there exist `c > 0` and infinitely many `k`
with `c ≤ |A_k| / g_{k+1}`, then $\sum_{a \in A} 1/a$ diverges. -/
theorem not_summable_recip_of_frequently_block_div_ge {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k : ℕ in Filter.atTop,
      c ≤ ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) :
    ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  rw [summable_recip_missingDigitsSet_iff_block hg I U]
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) < c :=
    htend.eventually (gt_mem_nhds hc)
  obtain ⟨k, hk_lt, hk_ge⟩ := (hev.and_frequently hfreq).exists
  exact (hk_ge.trans (le_sum_missingDigitsBlock_recip hg I U k)).not_gt hk_lt

end BlockSeries

end Papers.arxiv_2006_13345
