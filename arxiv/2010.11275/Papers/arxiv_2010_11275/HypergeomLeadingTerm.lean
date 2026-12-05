module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2010_11275.Defs
public import Papers.arxiv_2010_11275.FpGammaBeta
public import Papers.arxiv_2010_11275.HypergeomSolutions
public import Papers.arxiv_2010_11275.LeadingTerm
public import Papers.arxiv_2010_11275.Sl2Representation

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading Terms and Linear Independence of $\mathbb{F}_p$-Hypergeometric Solutions

This module formalizes Section 6 and Theorem 2.2 of Alexander Varchenko,
*Determinant of $\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_11275.existsUnique_leadIndex`, `Papers.arxiv_2010_11275.leadIndex`,
  `Papers.arxiv_2010_11275.hypergeomLeadMon`, `Papers.arxiv_2010_11275.idLeadMon_hypergeomSol`,
  `Papers.arxiv_2010_11275.hypergeomSol_ne_zero`: existence and uniqueness of the threshold index
  $i(l)$ from Eq. (6.1), the $\mathrm{id}$-leading monomial of $I^{[l]}(z)$, and nonvanishing
  of $I^{[l]}(z)$ for $1 \le l \le r$.
- `Papers.arxiv_2010_11275.hypergeomSol_idLeadCoeff_repaired`,
  `Papers.arxiv_2010_11275.hypergeomSol_idLeadTerm_repaired`,
  `Papers.arxiv_2010_11275.coordToWeightMinusTwo_hypergeomSol_idLeadCoeff_repaired`,
  `Papers.arxiv_2010_11275.thm_tle_paper_sign_counterexample`: the repaired explicit
  $\Gamma_{\mathbb{F}_p}$-formula for the $\mathrm{id}$-leading coefficient and leading term of
  $I^{[l]}(z)$ in coordinate form and in $\mathrm{Sing}\,V[-2]$ (Theorem 6.1,
  Eq. (6.2)), together with a counterexample to the paper's sign prefactor
  $(-1)^{\sum_{j=1}^i M_j}$.
- `Papers.arxiv_2010_11275.hypergeomSol_perm`,
  `Papers.arxiv_2010_11275.sigmaLeadMon_hypergeomSol`,
  `Papers.arxiv_2010_11275.hypergeomSol_sigmaLeadCoeff_repaired`,
  `Papers.arxiv_2010_11275.coordToWeightMinusTwo_hypergeomSol_sigmaLeadCoeff_repaired`:
  $S_n$-equivariance of $I^{[l]}(z)$ and the $\sigma$-leading monomial and coefficient formulas
  (Section 6.1 Remark).
- `Papers.arxiv_2010_11275.leadIndex_lt_last`, `Papers.arxiv_2010_11275.leadIndex_strictAnti`,
  `Papers.arxiv_2010_11275.leadIndex_of_ampleReduction`: strict monotonicity and upper bound for
  $i(l)$ (Lemma 6.2, Eq. (6.3)) and exact evaluation $i(l) = n - l$ under ample
  reduction (Corollary 6.3, Eq. (6.4)).
- `Papers.arxiv_2010_11275.linearIndependent_hypergeomSol_idLeadCoeff`,
  `Papers.arxiv_2010_11275.linearIndependent_hypergeomSol_mvPolynomial`,
  `Papers.arxiv_2010_11275.linearIndependent_hypergeomSol_fractionRing`,
  `Papers.arxiv_2010_11275.linearIndependent_hypergeomSol_frobenius`: linear independence of the
  leading coefficients over $\mathbb{F}_p$ and of $I^{[1]}(z), \dots, I^{[r]}(z)$ over
  $\mathbb{F}_p[z]$, $\mathbb{F}_p(z)$ (Section 6.3), and $\mathbb{F}_p[z^p]$
  (Theorem 2.2).
- `Papers.arxiv_2010_11275.example64_parameters`,
  `Papers.arxiv_2010_11275.example64_l1_id`,
  `Papers.arxiv_2010_11275.example64_l1_s34_repaired`,
  `Papers.arxiv_2010_11275.example64_l1_rev`, `Papers.arxiv_2010_11275.example64_l2_id`,
  `Papers.arxiv_2010_11275.example64_l2_s34`, `Papers.arxiv_2010_11275.example64_l2_rev`,
  `Papers.arxiv_2010_11275.example64_s34_l1_paper_typo_counterexample`: the complete $q = 3$,
  $p = 13$, $n = 6$, $m = (2, 2, 2, 1, 1, 1)$ example of Section 6.4 across all six pairs
  $(\sigma, l)$ and a counterexample to the paper's typo in $I^{[1]}_{s_{3,4}}(z)$.

## Source correspondence

- `main.tex` (Section 2.4, Theorem 2.2):
  `linearIndependent_hypergeomSol_frobenius`.
- `main.tex` (Section 6.1, Theorem 6.1, Eq. (6.1),
  Eq. (6.2), and Remark): `existsUnique_leadIndex`, `leadIndex`, `hypergeomLeadMon`,
  `idLeadMon_hypergeomSol`, `hypergeomSol_ne_zero`, `leadIndex_tail_sub_bounds`,
  `hypergeomSol_idLeadCoeff_repaired`, `hypergeomSol_idLeadTerm_repaired`,
  `coordToWeightMinusTwo_hypergeomSol_idLeadCoeff_repaired`, `thm_tle_paper_sign_counterexample`,
  `hypergeomRank_comp_perm`, `hypergeomSol_perm`, `sigmaLeadMon_hypergeomSol`,
  `hypergeomSol_sigmaLeadCoeff_repaired`,
  `coordToWeightMinusTwo_hypergeomSol_sigmaLeadCoeff_repaired`.
- `main.tex` (Section 6.2, Lemma 6.2,
  Eq. (6.3), Corollary 6.3, Eq. (6.4)): `leadIndex_lt_last`,
  `leadIndex_strictAnti`, `leadIndex_of_ampleReduction`.
- `main.tex` (Section 6.3):
  `linearIndependent_hypergeomSol_idLeadCoeff`, `linearIndependent_hypergeomSol_mvPolynomial`,
  `linearIndependent_hypergeomSol_fractionRing`.
- `main.tex` (Section 6.4, Example): `example64M`,
  `example64_parameters`, `example64_l1_id`, `example64_l1_s34_repaired`, `example64_l1_rev`,
  `example64_l2_id`, `example64_l2_s34`, `example64_l2_rev`,
  `example64_s34_l1_paper_typo_counterexample`.

## Formalization notes

- In Theorem 6.1 (Eq. (6.2), `arXiv:2010.11275v1`, Section 6.1, line 1703),
  propagating the repaired sign from Lemma 4.2 (`lem_ga_repaired`) replaces the prefactor
  $(-1)^{\sum_{j=1}^i M_j}$ by $(-1)^{1 + \sum_{j=1}^i M_j}$ (counterexample at $n = 6, p = 13,
  q = 3, m = (2, 2, 2, 1, 1, 1), l = 1$ in `thm_tle_paper_sign_counterexample`).
- In the Section 6.4 Example (`arXiv:2010.11275v1`, lines 1795–1800), for $s_{3,4} = (1, 2, 4, 3,
  5, 6)$ and $l = 1$, the 4th reordered variable is $z_3$ with exponent parameter $M_3 = 8$ rather
  than $M_4 = 4$, so the leading coefficient of $I^{[1]}_{s_{3,4}}(z)$ is
  $-\binom{8}{3}\bigl((1 - \frac{3}{8}) f^{(3)}v + f^{(5)}v + f^{(6)}v\bigr)$ (`![0, 0, 4, 0, 9, 9]`
  in $\mathbb{F}_{13}^6$) rather than $-\binom{4}{3}\bigl((1 - \frac{3}{4}) f^{(3)}v + f^{(5)}v +
  f^{(6)}v\bigr)$ (`![0, 0, 12, 0, 9, 9]` in $\mathbb{F}_{13}^6$; counterexample in
  `example64_s34_l1_paper_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset

/-! ### Private Arithmetic and Finset Helpers -/

private theorem odd_prime_of_bounds {p q n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) : Odd p := by
  have hm0 := hm₀ ⟨0, hn⟩
  have hmq0 := hmq ⟨0, hn⟩
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private theorem hypergeomSolDeg_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (l : ℕ) :
    hypergeomSolDeg p q m l = (∑ j : Fin n, exponentM p q m j) - l * p :=
  rfl

private theorem fpIntegral_of_not_one_le {p l : ℕ} (hl : ¬ 1 ≤ l) {R : Type*} [Semiring R]
    (P : Polynomial R) :
    fpIntegral p l P = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hl

private theorem filter_le_eq_insert_lt' {n : ℕ} (i : Fin n) :
    Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i < ·)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)

private theorem sum_filter_le_eq_add_gt {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin n → M) :
    ∑ j ∈ Finset.univ.filter (i ≤ ·), f j = f i + ∑ j ∈ Finset.univ.filter (i < ·), f j := by
  rw [filter_le_eq_insert_lt' i, Finset.sum_insert (by simp)]

private theorem sum_filter_lt_add_ge {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin n → M) :
    (∑ j ∈ Finset.univ.filter (· < i), f j) + ∑ j ∈ Finset.univ.filter (i ≤ ·), f j =
      ∑ j : Fin n, f j := by
  have hge : Finset.univ.filter (i ≤ ·) = Finset.univ.filter (fun j : Fin n ↦ ¬ j < i) := by
    ext j; simp [not_lt]
  rw [hge, Finset.sum_filter_add_sum_filter_not]

private theorem sum_filter_le_add_gt {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (f : Fin n → M) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), f j) + ∑ j ∈ Finset.univ.filter (i < ·), f j =
      ∑ j : Fin n, f j := by
  have hgt : Finset.univ.filter (i < ·) = Finset.univ.filter (fun j : Fin n ↦ ¬ j ≤ i) := by
    ext j; simp [not_le]
  rw [hgt, Finset.sum_filter_add_sum_filter_not]

/-! ### Section 6.1: Threshold Index $i(l)$ and Leading Monomial of $I^{[l]}(z)$ -/

/-- For $1 \le l \le r$, there exists a unique index $i \in \{0, \dots, n - 1\}$ such that
$l p \le \sum_{j \ge i} M_j$ and $(\sum_{j \ge i} M_j) - l p < M_i$. -/
theorem existsUnique_leadIndex {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    ∃! i : Fin n,
      l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j ∧
        (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p <
          exponentM p q m i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlp_pos : 0 < l * p := Nat.mul_pos hl₁ hp
  have hlp_le : l * p ≤ ∑ j : Fin n, exponentM p q m j := (Nat.le_div_iff_mul_le hp).mp hl₂
  have hn_pos : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    simp at hlp_le; omega
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j
  have h0_mem : (⟨0, hn_pos⟩ : Fin n) ∈ S := by
    rw [Finset.mem_filter]
    have huniv : Finset.univ.filter ((⟨0, hn_pos⟩ : Fin n) ≤ ·) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [Fin.le_def]; exact Nat.zero_le j.1
    refine ⟨Finset.mem_univ _, ?_⟩
    rwa [huniv]
  have hS : S.Nonempty := ⟨⟨0, hn_pos⟩, h0_mem⟩
  let i := S.max' hS
  have hi_ge : l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hi_tail_lt : ∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j < l * p := by
    by_cases hlast : i.1 + 1 < n
    · let i' : Fin n := ⟨i.1 + 1, hlast⟩
      have hi'_not : i' ∉ S := fun hmem ↦ by
        have hle : i' ≤ i := Finset.le_max' S i' hmem
        rw [Fin.le_def] at hle; dsimp only [i'] at hle; omega
      have hnot_le : ¬ l * p ≤ ∑ j ∈ Finset.univ.filter (i' ≤ ·), exponentM p q m j := by
        simpa [S] using hi'_not
      have hfilt : Finset.univ.filter (i < ·) = Finset.univ.filter (i' ≤ ·) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.lt_def, Fin.le_def]; dsimp only [i']; omega
      rw [hfilt]; omega
    · have hempty : Finset.univ.filter (i < ·) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rw [Fin.lt_def]; omega
      rwa [hempty, Finset.sum_empty]
  have hi_lt : (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p <
      exponentM p q m i := by
    have hsplit := sum_filter_le_eq_add_gt i (exponentM p q m); omega
  refine ⟨i, ⟨hi_ge, hi_lt⟩, fun i' ⟨hi'_ge, hi'_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy i' i with hlt | rfl | hgt
  · exfalso
    have hsub : Finset.univ.filter (i ≤ ·) ⊆ Finset.univ.filter (i' < ·) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hlt (Finset.mem_filter.mp hj).2⟩
    have hle_tail := Finset.sum_le_sum_of_subset (f := exponentM p q m) hsub
    have hsplit := sum_filter_le_eq_add_gt i' (exponentM p q m)
    omega
  · rfl
  · exact absurd hgt (not_lt_of_ge
      (Finset.le_max' S i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'_ge⟩)))

/-- The unique threshold index $i(l) \in \mathrm{Fin}\,n$ satisfying
$0 \le \sum_{j \ge i(l)} M_j - l p < M_{i(l)}$ for $1 \le l \le r$. -/
noncomputable def leadIndex (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (l : ℕ) (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) : Fin n :=
  (existsUnique_leadIndex m hl₁ hl₂).choose

theorem leadIndex_spec {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    l * p ≤ ∑ j ∈ Finset.univ.filter (leadIndex p q m l hl₁ hl₂ ≤ ·), exponentM p q m j ∧
      (∑ j ∈ Finset.univ.filter (leadIndex p q m l hl₁ hl₂ ≤ ·), exponentM p q m j) - l * p <
        exponentM p q m (leadIndex p q m l hl₁ hl₂) :=
  (existsUnique_leadIndex m hl₁ hl₂).choose_spec.1

theorem leadIndex_eq_iff {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) (i : Fin n) :
    leadIndex p q m l hl₁ hl₂ = i ↔
      l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j ∧
        (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p <
          exponentM p q m i :=
  ⟨fun h ↦ h ▸ leadIndex_spec m hl₁ hl₂,
    fun hi ↦ ((existsUnique_leadIndex m hl₁ hl₂).choose_spec.2 i hi).symm⟩

/-- The $\mathrm{id}$-leading monomial exponent vector of $I^{[l]}(z)$, equal to $M_j$ for
$j < i(l)$, $(\sum_{k \ge i(l)} M_k) - l p$ at $j = i(l)$, and $0$ for $j > i(l)$ when
$1 \le l \le r$ (and $0$ outside that range). -/
noncomputable def hypergeomLeadMon (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (l : ℕ) : Fin n →₀ ℕ := by
  classical
  exact if h : 1 ≤ l ∧ l ≤ hypergeomRank p q m then
    let i := leadIndex p q m l h.1 h.2
    Finsupp.equivFunOnFinite.symm fun j ↦
      if j < i then exponentM p q m j
      else if j = i then (∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p
      else 0
  else 0

@[simp]
theorem hypergeomLeadMon_apply {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) (j : Fin n) :
    hypergeomLeadMon p q m l j =
      if j < leadIndex p q m l hl₁ hl₂ then exponentM p q m j
      else if j = leadIndex p q m l hl₁ hl₂ then
        (∑ k ∈ Finset.univ.filter (leadIndex p q m l hl₁ hl₂ ≤ ·), exponentM p q m k) - l * p
      else 0 := by
  have heq : hypergeomLeadMon p q m l =
      Finsupp.equivFunOnFinite.symm fun j ↦
        if j < leadIndex p q m l hl₁ hl₂ then exponentM p q m j
        else if j = leadIndex p q m l hl₁ hl₂ then
          (∑ k ∈ Finset.univ.filter (leadIndex p q m l hl₁ hl₂ ≤ ·), exponentM p q m k) - l * p
        else 0 :=
    dite_eq_left_of_eq_true (eq_true ⟨hl₁, hl₂⟩)
  rw [heq]; rfl

theorem hypergeomLeadMon_of_not_range {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl : ¬ (1 ≤ l ∧ l ≤ hypergeomRank p q m)) :
    hypergeomLeadMon p q m l = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hl

private theorem sum_hypergeomLeadMon {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    ∑ j : Fin n, hypergeomLeadMon p q m l j = hypergeomSolDeg p q m l := by
  set i := leadIndex p q m l hl₁ hl₂
  have hi : l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j :=
    (leadIndex_spec m hl₁ hl₂).1
  rw [← sum_filter_lt_add_ge i (fun j ↦ hypergeomLeadMon p q m l j)]
  have hlt : ∑ j ∈ Finset.univ.filter (· < i), hypergeomLeadMon p q m l j =
      ∑ j ∈ Finset.univ.filter (· < i), exponentM p q m j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hl₁, hl₂, i, (Finset.mem_filter.mp hj).2]
  have hge : ∑ j ∈ Finset.univ.filter (i ≤ ·), hypergeomLeadMon p q m l j =
      (∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p := by
    rw [sum_filter_le_eq_add_gt i]
    have hgt : ∑ j ∈ Finset.univ.filter (i < ·), hypergeomLeadMon p q m l j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hij := (Finset.mem_filter.mp hj).2
        simp [hl₁, hl₂, i, not_lt.mpr (le_of_lt hij), ne_of_gt hij]
    rw [hgt, add_zero]; simp [hl₁, hl₂, i]
  rw [hlt, hge]
  have htot := sum_filter_lt_add_ge i (exponentM p q m)
  rw [hypergeomSolDeg_eq]; omega

private theorem hypergeomLeadMon_le_exponentM {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) (j : Fin n) :
    hypergeomLeadMon p q m l j ≤ exponentM p q m j := by
  have hi := (leadIndex_spec m hl₁ hl₂).2
  rw [hypergeomLeadMon_apply m hl₁ hl₂ j]
  split_ifs with hlt heq
  · exact le_rfl
  · subst heq; exact le_of_lt hi
  · exact Nat.zero_le _

/-- For $1 \le l \le r$, the $\mathrm{id}$-leading monomial of $I^{[l]}(z)$ is
`hypergeomLeadMon p q m l`. -/
theorem idLeadMon_hypergeomSol {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    idLeadMon (hypergeomSol p q m l) = hypergeomLeadMon p q m l := by
  set d₀ := hypergeomLeadMon p q m l
  set i := leadIndex p q m l hl₁ hl₂
  have hd₀_ne : (fun j : Fin n ↦ (hypergeomSol p q m l j).coeff d₀) ≠ 0 :=
    (hypergeomSol_coeff_ne_zero_iff hq hqp hm₀ hmq hl₁ hl₂ d₀).mpr
      ⟨sum_hypergeomLeadMon m hl₁ hl₂, hypergeomLeadMon_le_exponentM m hl₁ hl₂⟩
  have hex : ∃ a : Fin n, (hypergeomSol p q m l a).coeff d₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hd₀_ne (funext hall)
  rw [idLeadMon_eq]
  refine sigmaLeadMon_eq_of_max (Equiv.refl (Fin n)) hex fun d hd a ↦ ?_
  by_contra hne
  obtain ⟨hd_sum, hd_le⟩ := (hypergeomSol_coeff_ne_zero_iff hq hqp hm₀ hmq hl₁ hl₂ d).mp
    fun h0 ↦ hne (congr_fun h0 a)
  obtain ⟨k, hpre, hlt⟩ := (sigmaLexLt_iff (Equiv.refl (Fin n)) d₀ d).mp hd
  change (∀ j < k, d₀ j = d j) at hpre
  change d₀ k < d k at hlt
  rcases lt_or_ge k i with hki | hik
  · have hdk₀ : d₀ k = exponentM p q m k := by simp [d₀, hl₁, hl₂, i, hki]
    have hdk_le := hd_le k; omega
  · have hsum_lt_d : ∑ j ∈ Finset.univ.filter (· < i), d j =
        ∑ j ∈ Finset.univ.filter (· < i), exponentM p q m j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji := (Finset.mem_filter.mp hj).2
        rw [← hpre j (lt_of_lt_of_le hji hik)]; simp [d₀, hl₁, hl₂, i, hji]
    have hsum_ge_d : ∑ j ∈ Finset.univ.filter (i ≤ ·), d j = d₀ i := by
      have h1 := sum_filter_lt_add_ge i (fun j ↦ d j)
      have h2 := sum_filter_lt_add_ge i (fun j ↦ d₀ j)
      have hlt_d₀ : ∑ j ∈ Finset.univ.filter (· < i), d₀ j =
          ∑ j ∈ Finset.univ.filter (· < i), exponentM p q m j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [d₀, hl₁, hl₂, i, (Finset.mem_filter.mp hj).2]
      have hge_d₀ : ∑ j ∈ Finset.univ.filter (i ≤ ·), d₀ j = d₀ i := by
        rw [sum_filter_le_eq_add_gt i]
        have hgt0 : ∑ j ∈ Finset.univ.filter (i < ·), d₀ j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hij := (Finset.mem_filter.mp hj).2
            simp [d₀, hl₁, hl₂, i, not_lt.mpr (le_of_lt hij), ne_of_gt hij]
        omega
      have hsum_d₀ := sum_hypergeomLeadMon m hl₁ hl₂
      change ∑ j : Fin n, d₀ j = hypergeomSolDeg p q m l at hsum_d₀; omega
    rcases eq_or_lt_of_le hik with hik_eq | hik_lt
    · rw [← hik_eq] at hlt
      have hdi_le : d i ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), d j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
      omega
    · have hdi_eq : d₀ i = d i := hpre i hik_lt
      have hsub : ({i, k} : Finset (Fin n)) ⊆ Finset.univ.filter (i ≤ ·) := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxk
        · simp
        · exact Finset.mem_singleton.mp hxk ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_of_lt hik_lt⟩
      have hpair_le : d i + d k ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), d j := by
        rw [← Finset.sum_pair (ne_of_lt hik_lt)]; exact Finset.sum_le_sum_of_subset hsub
      have hd₀k : d₀ k = 0 := by
        simp [d₀, hl₁, hl₂, i, not_lt.mpr (le_of_lt hik_lt), ne_of_gt hik_lt]
      omega

/-- For $1 \le l \le r$, the $\mathbb{F}_p$-hypergeometric solution $I^{[l]}(z)$ is nonzero. -/
theorem hypergeomSol_ne_zero {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    hypergeomSol p q m l ≠ 0 := fun h0 ↦
  (hypergeomSol_coeff_ne_zero_iff hq hqp hm₀ hmq hl₁ hl₂ (hypergeomLeadMon p q m l)).mpr
    ⟨sum_hypergeomLeadMon m hl₁ hl₂, hypergeomLeadMon_le_exponentM m hl₁ hl₂⟩
    (funext fun j ↦ by simp [h0])

/-! ### Section 6.1: Repaired $\Gamma_{\mathbb{F}_p}$ Formula for the Leading Term -/

/-- Bounds and modulo-$p$ nonvanishing for the tail parameter
$B = (\sum_{j > i(l)} M_j) - (l - 1) p$ appearing in the leading coefficient of $I^{[l]}(z)$. -/
theorem leadIndex_tail_sub_bounds {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let i := leadIndex p q m l hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j) - (l - 1) * p
    0 < B ∧ B < p ∧
      (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p)) = (B : ZMod p) ∧
      (B : ZMod p) ≠ 0 := by
  intro i B
  have hi := leadIndex_spec m hl₁ hl₂
  change l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j ∧
    (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p < exponentM p q m i at hi
  have hMi_lt : exponentM p q m i < p := exponentM_lt m i
  have hsplit := sum_filter_le_eq_add_gt i (exponentM p q m)
  have hlp_eq : l * p = (l - 1) * p + p := by
    conv_lhs => rw [show l = l - 1 + 1 by omega]
    ring
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hB_lt : B < p := by dsimp only [B]; omega
  have hB_add : B + (l - 1) * p = ∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j := by
    dsimp only [B]; omega
  have hB_cast : (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p)) =
      (B : ZMod p) := by
    rw [← Nat.cast_sum, ← hB_add, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p,
      mul_zero, add_zero]
  exact ⟨hB_pos, hB_lt, hB_cast,
    (ZMod.natCast_eq_zero_iff B p).not.mpr (Nat.not_dvd_of_pos_of_lt hB_pos hB_lt)⟩

/-- Binomial form of the $\mathrm{id}$-leading coefficient of $I^{[l]}(z)$ for $1 \le l \le r$. -/
theorem hypergeomSol_idLeadCoeff_eq_choose {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let i := leadIndex p q m l hl₁ hl₂
    let c := (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p
    idLeadCoeff (hypergeomSol p q m l) = fun k : Fin n ↦
      (-1 : ZMod p) ^ hypergeomSolDeg p q m l *
        (Nat.choose (exponentM p q m i) c : ZMod p) *
        (if k < i then 0
          else if k = i then 1 - (c : ZMod p) / (exponentM p q m i : ZMod p)
          else 1) := by
  intro i c
  ext k
  rw [idLeadCoeff_eq, sigmaLeadCoeff_apply, ← idLeadMon_eq,
    idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂,
    hypergeomSol_coeff_eq hq hqp hm₀ hmq hl₁ hl₂ (sum_hypergeomLeadMon m hl₁ hl₂) k]
  have hprod : (∏ j : Fin n,
      (Nat.choose (exponentM p q m j) (hypergeomLeadMon p q m l j) : ZMod p)) =
      (Nat.choose (exponentM p q m i) c : ZMod p) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_eq : hypergeomLeadMon p q m l i = c := by simp [hl₁, hl₂, i, c]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (Nat.choose (exponentM p q m j) (hypergeomLeadMon p q m l j) : ZMod p) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
        · simp [hl₁, hl₂, i, hlt]
        · simp [hl₁, hl₂, i, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
    rw [hi_eq, hrest, mul_one]
  rw [hprod]; congr 1
  rw [hypergeomLeadMon_apply m hl₁ hl₂ k]
  change (1 - ((if k < i then exponentM p q m k else if k = i then c else 0 : ℕ) : ZMod p) /
      (exponentM p q m k : ZMod p)) =
    if k < i then 0 else if k = i then 1 - (c : ZMod p) / (exponentM p q m i : ZMod p) else 1
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · have hMk_ne : (exponentM p q m k : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ p).not.mpr
        (Nat.not_dvd_of_pos_of_lt (exponentM_pos hq hqp (hm₀ k) (hmq k)) (exponentM_lt m k))
    simp [hlt, div_self hMk_ne]
  · simp
  · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]

/-- Repaired $\Gamma_{\mathbb{F}_p}$ formula for the $\mathrm{id}$-leading coefficient of the
$l$-th $\mathbb{F}_p$-hypergeometric solution $I^{[l]}(z)$ ($1 \le l \le r$), with sign prefactor
$(-1)^{1 + \sum_{j \le i(l)} M_j}$. -/
theorem hypergeomSol_idLeadCoeff_repaired {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let i := leadIndex p q m l hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j) - (l - 1) * p
    idLeadCoeff (hypergeomSol p q m l) = fun k : Fin n ↦
      (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) *
        (fpGamma p ((exponentM p q m i + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p + 1 : ℕ) : ℤ)) *
        (if k < i then 0
          else if k = i then -(exponentM p q m i : ZMod p)⁻¹
          else (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p))⁻¹) := by
  intro i B
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp_odd : Odd p := odd_prime_of_bounds i.pos hqp hm₀ hmq
  set A := exponentM p q m i
  set c := (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p
  have hA_pos : 0 < A := exponentM_pos hq hqp (hm₀ i) (hmq i)
  have hA_lt : A < p := exponentM_lt m i
  obtain ⟨hB_pos, hB_lt, hB_cast, hB_ne⟩ := leadIndex_tail_sub_bounds m hl₁ hl₂
  change 0 < B at hB_pos; change B < p at hB_lt
  change (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p)) = (B : ZMod p) at hB_cast
  change (B : ZMod p) ≠ 0 at hB_ne
  have hi := leadIndex_spec m hl₁ hl₂
  change l * p ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j ∧ c < A at hi
  have hsplit_ge := sum_filter_le_eq_add_gt i (exponentM p q m)
  have hlp_eq : l * p = (l - 1) * p + p := by
    conv_lhs => rw [show l = l - 1 + 1 by omega]
    ring
  have hBA_ge : p ≤ B + A := by dsimp only [B, A] at *; omega
  have hc_eq : B + A - p = c := by dsimp only [B, A, c] at *; omega
  have hlem := lem_ga_repaired hp_odd hB_pos hB_lt hA_pos hA_lt hBA_ge
  have hgamma_id : (A : ZMod p) * ((A - 1).choose c : ZMod p) =
      (-1 : ZMod p) ^ (B + 1) *
        (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p ((c + 1 : ℕ) : ℤ)) := by
    have h13 := hlem.1.trans (hlem.2.1.trans hlem.2.2)
    rw [hc_eq, mul_comm (fpGamma p ((B + 1 : ℕ) : ℤ))] at h13
    exact h13
  have hAc_choose : (A - c) * A.choose c = A * (A - 1).choose c := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hi.2)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (show c ≤ A - 1 by omega)
    have hfac_A : A.factorial = A * (A - 1).factorial := (Nat.mul_factorial_pred hA_pos.ne').symm
    have hfac_sub : (A - c).factorial = (A - c) * (A - 1 - c).factorial := by
      conv_lhs => rw [show A - c = (A - 1 - c) + 1 by omega]
      rw [Nat.factorial_succ, show A - 1 - c + 1 = A - c by omega]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos c) (Nat.factorial_pos _))
    calc
      ((A - c) * A.choose c) * (c.factorial * (A - 1 - c).factorial)
        = A.choose c * c.factorial * ((A - c) * (A - 1 - c).factorial) := by ring
      _ = A.factorial := by rw [← hfac_sub, hf1]
      _ = A * ((A - 1).choose c * c.factorial * (A - 1 - c).factorial) := by rw [hfac_A, ← hf2]
      _ = (A * (A - 1).choose c) * (c.factorial * (A - 1 - c).factorial) := by ring
  have hAc_cast : ((A - c : ℕ) : ZMod p) = -(B : ZMod p) := by
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) (show (A - c) + B = p by omega)
    rw [Nat.cast_add, ZMod.natCast_self] at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hchoose_gamma : (A.choose c : ZMod p) =
      (-1 : ZMod p) ^ B *
        (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p ((c + 1 : ℕ) : ℤ)) * (B : ZMod p)⁻¹ := by
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hAc_choose
    push_cast at hcast
    rw [hAc_cast, hgamma_id, pow_succ] at hcast
    apply mul_left_cancel₀ (neg_ne_zero.mpr hB_ne)
    rw [hcast]; field_simp [hB_ne]
  have hsign : (-1 : ZMod p) ^ hypergeomSolDeg p q m l * (-1 : ZMod p) ^ B =
      (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) := by
    have htot := sum_filter_le_add_gt i (exponentM p q m)
    have hdeg_add : hypergeomSolDeg p q m l + l * p = ∑ j : Fin n, exponentM p q m j := by
      rw [hypergeomSolDeg_eq]
      have := (Nat.le_div_iff_mul_le hp).mp hl₂; omega
    have hnat_id : (hypergeomSolDeg p q m l + B) + (2 * l - 1) * p =
        (∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) +
          2 * ∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j := by
      have h2l : (2 * l - 1) * p = l * p + (l - 1) * p := by
        rw [show 2 * l - 1 = l + (l - 1) by omega, Nat.add_mul]
      dsimp only [B]; omega
    have hp1 : (-1 : ZMod p) ^ ((2 * l - 1) * p) = -1 :=
      (Odd.mul ⟨l - 1, by omega⟩ hp_odd).neg_one_pow
    have hp2 : (-1 : ZMod p) ^ (2 * ∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j) = 1 := by
      rw [pow_mul]; norm_num
    have hpow := congr_arg (fun e : ℕ ↦ (-1 : ZMod p) ^ e) hnat_id
    rw [pow_add, pow_add, pow_add, hp1, hp2, mul_one] at hpow
    calc
      (-1 : ZMod p) ^ hypergeomSolDeg p q m l * (-1 : ZMod p) ^ B
        = -(((-1 : ZMod p) ^ hypergeomSolDeg p q m l * (-1 : ZMod p) ^ B) * -1) := by ring
      _ = (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) := by
        rw [hpow, pow_add, pow_one, neg_one_mul]
  have hA_ne : (A : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff A p).not.mpr (Nat.not_dvd_of_pos_of_lt hA_pos hA_lt)
  have hc_cast : (c : ZMod p) = (A : ZMod p) + (B : ZMod p) := by
    have h1 := congr_arg (Nat.cast : ℕ → ZMod p) (show c + p = A + B by omega)
    rwa [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_add] at h1
  rw [hypergeomSol_idLeadCoeff_eq_choose hq hqp hm₀ hmq hl₁ hl₂]
  ext k
  change (-1 : ZMod p) ^ hypergeomSolDeg p q m l * (A.choose c : ZMod p) *
      (if k < i then 0 else if k = i then 1 - (c : ZMod p) / (A : ZMod p) else 1) =
    (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) *
      (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
        fpGamma p ((c + 1 : ℕ) : ℤ)) *
      (if k < i then 0 else if k = i then -(A : ZMod p)⁻¹
        else (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p))⁻¹)
  rw [hchoose_gamma, hB_cast]
  set G : ZMod p := fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
    fpGamma p ((c + 1 : ℕ) : ℤ)
  have hfront : (-1 : ZMod p) ^ hypergeomSolDeg p q m l * ((-1 : ZMod p) ^ B * G * (B : ZMod p)⁻¹) =
      (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) * G *
        (B : ZMod p)⁻¹ := by
    rw [← hsign]; ring
  rw [hfront]
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · simp [hlt]
  · simp only [lt_irrefl, ↓reduceIte, hc_cast]; field_simp [hA_ne, hB_ne]; ring
  · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]

/-- Repaired $\Gamma_{\mathbb{F}_p}$ formula for the $\mathrm{id}$-leading term vector
$I^{[l]}_{\mathrm{id}}(z)$ ($1 \le l \le r$). -/
theorem hypergeomSol_idLeadTerm_repaired {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let i := leadIndex p q m l hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j) - (l - 1) * p
    idLeadTerm (hypergeomSol p q m l) = fun k : Fin n ↦
      monomial (hypergeomLeadMon p q m l)
        ((-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) *
          (fpGamma p ((exponentM p q m i + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
            fpGamma p
              (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p + 1 : ℕ) : ℤ)) *
          (if k < i then 0
            else if k = i then -(exponentM p q m i : ZMod p)⁻¹
            else (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p))⁻¹)) := by
  intro i B; ext k
  rw [idLeadTerm_eq, sigmaLeadTerm_apply, ← idLeadMon_eq, ← idLeadCoeff_eq,
    idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂,
    congr_fun (hypergeomSol_idLeadCoeff_repaired hq hqp hm₀ hmq hl₁ hl₂) k]

private theorem sum_if_smul_tensorBasisVec {p n : ℕ} (m : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (s invMi invTail : ZMod p) :
    (∑ a : Fin n,
        (s * (if σ.symm a < i then 0 else if σ.symm a = i then -invMi else invTail)) •
          tensorBasisVec p m a) =
      s • (invTail • (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec p m (σ j)) -
        invMi • tensorBasisVec p m (σ i)) := by
  rw [← Equiv.sum_comp σ]
  simp_rw [σ.symm_apply_apply, ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [← sum_filter_lt_add_ge i]
  have hlt0 : ∑ k ∈ Finset.univ.filter (· < i),
      (if k < i then (0 : ZMod p) else if k = i then -invMi else invTail) •
        tensorBasisVec p m (σ k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  rw [hlt0, zero_add, sum_filter_le_eq_add_gt i]
  simp only [lt_irrefl, ↓reduceIte, neg_smul]
  have hgt_eq : ∑ k ∈ Finset.univ.filter (i < ·),
      (if k < i then (0 : ZMod p) else if k = i then -invMi else invTail) •
        tensorBasisVec p m (σ k) =
      invTail • ∑ k ∈ Finset.univ.filter (i < ·), tensorBasisVec p m (σ k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp hk).2
    simp [not_lt.mpr (le_of_lt hik), ne_of_gt hik]
  rw [hgt_eq, sub_eq_add_neg, add_comm]

/-- Realization of the $\mathrm{id}$-leading coefficient of $I^{[l]}(z)$ in the singular subspace
$\mathrm{Sing}\,V[-2] \subset \bigotimes_{j=1}^n V_{m_j}$ via $\iota$, with repaired sign
$(-1)^{1 + \sum_{j \le i(l)} M_j}$. -/
theorem coordToWeightMinusTwo_hypergeomSol_idLeadCoeff_repaired {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let i := leadIndex p q m l hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m j) - (l - 1) * p
    coordToWeightMinusTwo p m (idLeadCoeff (hypergeomSol p q m l)) ∈
      singWeightMinusTwoSubspace p m ∧
    coordToWeightMinusTwo p m (idLeadCoeff (hypergeomSol p q m l)) =
      ((-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m j) *
        (fpGamma p ((exponentM p q m i + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m j) - l * p + 1 : ℕ) : ℤ))) •
        ((∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m j : ZMod p))⁻¹ •
            (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec p m j) -
          (exponentM p q m i : ZMod p)⁻¹ • tensorBasisVec p m i) := by
  intro i B
  refine ⟨?_, ?_⟩
  · have hfun : idLeadCoeff (hypergeomSol p q m l) =
        fun j ↦ (hypergeomSol p q m l j).coeff (idLeadMon (hypergeomSol p q m l)) := by
      ext j; rw [idLeadCoeff_eq, sigmaLeadCoeff_apply, idLeadMon_eq]
    rw [hfun]
    exact hypergeomSol_coeff_mem_singWeightMinusTwoSubspace hq hqp hm₀ hmq hl₁ _
  · rw [hypergeomSol_idLeadCoeff_repaired hq hqp hm₀ hmq hl₁ hl₂]
    exact sum_if_smul_tensorBasisVec m (Equiv.refl (Fin n)) i _ _ _

/-! ### Section 6.1: Permutation Equivariance and $\sigma$-Leading Term -/

/-- Reordering the weight tuple $m$ by a permutation $\sigma \in S_n$ preserves the hypergeometric
rank $r$. -/
@[simp]
theorem hypergeomRank_comp_perm (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    hypergeomRank p q (m ∘ σ) = hypergeomRank p q m := by
  change (∑ i : Fin n, exponentM p q m (σ i)) / p = (∑ i : Fin n, exponentM p q m i) / p
  rw [Equiv.sum_comp σ]

/-- Simultaneous permutation of variables $z$, parameters $m$, and vector coordinates commutes with
`hypergeomSol`. -/
theorem hypergeomSol_perm {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (l : ℕ) (k : Fin n) :
    hypergeomSol p q m l (σ k) =
      MvPolynomial.rename σ (hypergeomSol p q (m ∘ σ) l k) := by
  let φ : MvPolynomial (Fin n) (ZMod p) →+* MvPolynomial (Fin n) (ZMod p) :=
    (MvPolynomial.rename σ).toRingHom
  suffices hint : integrandPoly p q m (σ k) = Polynomial.map φ (integrandPoly p q (m ∘ σ) k) by
    change fpIntegral p l (integrandPoly p q m (σ k)) =
      φ (fpIntegral p l (integrandPoly p q (m ∘ σ) k))
    rw [hint]
    by_cases hl : 1 ≤ l
    · rw [fpIntegral_of_one_le hl, fpIntegral_of_one_le hl, Polynomial.coeff_map]
    · rw [fpIntegral_of_not_one_le hl, fpIntegral_of_not_one_le hl, map_zero]
  change (Polynomial.X - Polynomial.C (X (σ k))) ^ (exponentM p q m (σ k) - 1) *
      (∏ i ∈ Finset.univ.erase (σ k), (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i) =
    Polynomial.map φ ((Polynomial.X - Polynomial.C (X k)) ^ (exponentM p q m (σ k) - 1) *
      ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m (σ i))
  have hlin : ∀ r : Fin n,
      Polynomial.map φ (Polynomial.X - Polynomial.C (X r)) =
        Polynomial.X - Polynomial.C (X (σ r)) := fun r ↦ by simp [φ, Polynomial.map_sub]
  rw [Polynomial.map_mul, Polynomial.map_pow, hlin k, Polynomial.map_prod]
  congr 1; symm
  refine Finset.prod_bij (fun r _ ↦ σ r)
    (fun r hr ↦ Finset.mem_erase.mpr
      ⟨σ.injective.ne (Finset.ne_of_mem_erase hr), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.ne_of_mem_erase hb) (by rw [← h, σ.apply_symm_apply]),
        Finset.mem_univ _⟩, σ.apply_symm_apply b⟩)
    fun r _ ↦ by rw [Polynomial.map_pow, hlin r]

private theorem domCongr_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin n →₀ ℕ) (j : Fin n) :
    (Finsupp.domCongr σ d) j = d (σ.symm j) := by
  simp [Finsupp.domCongr_apply]

private theorem sigmaLexLt_iff_domCongr {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d₁ d₂ : Fin n →₀ ℕ) :
    sigmaLexLt σ d₁ d₂ ↔
      sigmaLexLt (Equiv.refl (Fin n))
        (Finsupp.domCongr σ.symm d₁) (Finsupp.domCongr σ.symm d₂) := by
  simp [sigmaLexLt_iff]

private theorem coeff_rename_perm {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (MvPolynomial.rename σ f).coeff d = f.coeff (Finsupp.domCongr σ.symm d) := by
  have hd : d = (Finsupp.domCongr σ.symm d).mapDomain σ := by
    ext k; simp [Finsupp.domCongr_apply, Finsupp.mapDomain_equiv_apply]
  conv_lhs => rw [hd]
  exact MvPolynomial.coeff_rename_mapDomain _ σ.injective f (Finsupp.domCongr σ.symm d)

private theorem sigmaLead_of_perm_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (I J : Fin n → MvPolynomial (Fin n) R)
    (hIJ : ∀ k : Fin n, I (σ k) = MvPolynomial.rename σ (J k)) :
    sigmaLeadMon σ I = Finsupp.domCongr σ (idLeadMon J) ∧
      ∀ a : Fin n, sigmaLeadCoeff σ I a = idLeadCoeff J (σ.symm a) := by
  have hcoeff : ∀ a : Fin n, ∀ d : Fin n →₀ ℕ,
      (I a).coeff d = (J (σ.symm a)).coeff (Finsupp.domCongr σ.symm d) := fun a d ↦ by
    have h1 := hIJ (σ.symm a); rw [σ.apply_symm_apply] at h1; rw [h1, coeff_rename_perm]
  have hdom : ∀ d : Fin n →₀ ℕ, Finsupp.domCongr σ.symm (Finsupp.domCongr σ d) = d :=
    fun d ↦ by ext r; simp
  have hmon : sigmaLeadMon σ I = Finsupp.domCongr σ (idLeadMon J) := by
    by_cases hJ0 : J = 0
    · have hI0 : I = 0 := funext fun a ↦ by
        have h1 := hIJ (σ.symm a); rw [σ.apply_symm_apply, hJ0] at h1; simpa using h1
      simp [hI0, hJ0, idLeadMon_eq]
    · obtain ⟨k, hk⟩ := (mem_vecSupport_iff J _).mp
        (sigmaLeadMon_mem_vecSupport (Equiv.refl (Fin n)) hJ0)
      refine sigmaLeadMon_eq_of_max σ ⟨σ k, ?_⟩ fun d hd a ↦ ?_
      · rwa [hcoeff (σ k), σ.symm_apply_apply, hdom, idLeadMon_eq]
      · rw [hcoeff a]
        rw [sigmaLexLt_iff_domCongr σ, hdom, idLeadMon_eq] at hd
        exact coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) hd (σ.symm a)
  exact ⟨hmon, fun a ↦ by
    rw [sigmaLeadCoeff_apply, hmon, hcoeff a, hdom, idLeadCoeff_eq, sigmaLeadCoeff_apply,
      idLeadMon_eq]⟩

/-- For $1 \le l \le r$ and $\sigma \in S_n$, the $\sigma$-leading monomial of $I^{[l]}(z)$ is
obtained from `hypergeomLeadMon p q (m ∘ σ) l` by reordering variables via $\sigma$. -/
theorem sigmaLeadMon_hypergeomSol {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (σ : Equiv.Perm (Fin n)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    sigmaLeadMon σ (hypergeomSol p q m l) =
      Finsupp.domCongr σ (hypergeomLeadMon p q (m ∘ σ) l) := by
  have hl₂' : l ≤ hypergeomRank p q (m ∘ σ) := by rwa [hypergeomRank_comp_perm]
  rw [(sigmaLead_of_perm_eq σ _ _ (hypergeomSol_perm m σ l)).1,
    idLeadMon_hypergeomSol hq hqp (m := m ∘ σ) (fun j ↦ hm₀ (σ j)) (fun j ↦ hmq (σ j)) hl₁ hl₂']

/-- Binomial form of the $\sigma$-leading coefficient of $I^{[l]}(z)$ ($1 \le l \le r$). -/
theorem hypergeomSol_sigmaLeadCoeff_eq_choose {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (σ : Equiv.Perm (Fin n)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let hl₂' : l ≤ hypergeomRank p q (m ∘ σ) := (hypergeomRank_comp_perm p q m σ).symm ▸ hl₂
    let i := leadIndex p q (m ∘ σ) l hl₁ hl₂'
    let c := (∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m (σ j)) - l * p
    sigmaLeadCoeff σ (hypergeomSol p q m l) = fun a : Fin n ↦
      (-1 : ZMod p) ^ hypergeomSolDeg p q m l *
        (Nat.choose (exponentM p q m (σ i)) c : ZMod p) *
        (if σ.symm a < i then 0
          else if σ.symm a = i then 1 - (c : ZMod p) / (exponentM p q m (σ i) : ZMod p)
          else 1) := by
  intro hl₂' i c; ext a
  rw [(sigmaLead_of_perm_eq σ _ _ (hypergeomSol_perm m σ l)).2 a,
    congr_fun (hypergeomSol_idLeadCoeff_eq_choose hq hqp (m := m ∘ σ)
      (fun j ↦ hm₀ (σ j)) (fun j ↦ hmq (σ j)) hl₁ hl₂') (σ.symm a)]
  have hdeg : hypergeomSolDeg p q (m ∘ σ) l = hypergeomSolDeg p q m l := by
    rw [hypergeomSolDeg_eq, hypergeomSolDeg_eq]
    change (∑ j : Fin n, exponentM p q m (σ j)) - l * p = _
    rw [Equiv.sum_comp σ]
  rw [hdeg]; rfl

/-- Repaired $\Gamma_{\mathbb{F}_p}$ formula for the $\sigma$-leading coefficient of $I^{[l]}(z)$
($1 \le l \le r$) obtained by simultaneous permutation of variables, parameters, and coordinates. -/
theorem hypergeomSol_sigmaLeadCoeff_repaired {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (σ : Equiv.Perm (Fin n)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let hl₂' : l ≤ hypergeomRank p q (m ∘ σ) := (hypergeomRank_comp_perm p q m σ).symm ▸ hl₂
    let i := leadIndex p q (m ∘ σ) l hl₁ hl₂'
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m (σ j)) - (l - 1) * p
    sigmaLeadCoeff σ (hypergeomSol p q m l) = fun a : Fin n ↦
      (-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m (σ j)) *
        (fpGamma p ((exponentM p q m (σ i) + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m (σ j)) - l * p + 1 : ℕ) : ℤ)) *
        (if σ.symm a < i then 0
          else if σ.symm a = i then -(exponentM p q m (σ i) : ZMod p)⁻¹
          else (∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m (σ j) : ZMod p))⁻¹) := by
  intro hl₂' i B; ext a
  rw [(sigmaLead_of_perm_eq σ _ _ (hypergeomSol_perm m σ l)).2 a]
  exact congr_fun (hypergeomSol_idLeadCoeff_repaired hq hqp (m := m ∘ σ)
    (fun j ↦ hm₀ (σ j)) (fun j ↦ hmq (σ j)) hl₁ hl₂') (σ.symm a)

/-- Realization of the $\sigma$-leading coefficient of $I^{[l]}(z)$ in $\mathrm{Sing}\,V[-2]$ via
$\iota$. -/
theorem coordToWeightMinusTwo_hypergeomSol_sigmaLeadCoeff_repaired {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    (σ : Equiv.Perm (Fin n)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    let hl₂' : l ≤ hypergeomRank p q (m ∘ σ) := (hypergeomRank_comp_perm p q m σ).symm ▸ hl₂
    let i := leadIndex p q (m ∘ σ) l hl₁ hl₂'
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM p q m (σ j)) - (l - 1) * p
    coordToWeightMinusTwo p m (sigmaLeadCoeff σ (hypergeomSol p q m l)) ∈
      singWeightMinusTwoSubspace p m ∧
    coordToWeightMinusTwo p m (sigmaLeadCoeff σ (hypergeomSol p q m l)) =
      ((-1 : ZMod p) ^ (1 + ∑ j ∈ Finset.univ.filter (· ≤ i), exponentM p q m (σ j)) *
        (fpGamma p ((exponentM p q m (σ i) + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM p q m (σ j)) - l * p + 1 : ℕ) : ℤ))) •
        ((∑ j ∈ Finset.univ.filter (i < ·), (exponentM p q m (σ j) : ZMod p))⁻¹ •
            (∑ j ∈ Finset.univ.filter (i < ·), tensorBasisVec p m (σ j)) -
          (exponentM p q m (σ i) : ZMod p)⁻¹ • tensorBasisVec p m (σ i)) := by
  intro hl₂' i B
  refine ⟨?_, ?_⟩
  · have hfun : sigmaLeadCoeff σ (hypergeomSol p q m l) =
        fun j ↦ (hypergeomSol p q m l j).coeff (sigmaLeadMon σ (hypergeomSol p q m l)) :=
      funext (sigmaLeadCoeff_apply σ _)
    rw [hfun]
    exact hypergeomSol_coeff_mem_singWeightMinusTwoSubspace hq hqp hm₀ hmq hl₁ _
  · rw [hypergeomSol_sigmaLeadCoeff_repaired hq hqp hm₀ hmq σ hl₁ hl₂]
    exact sum_if_smul_tensorBasisVec m σ i _ _ _

/-! ### Section 6.2: Properties of the Indices $i(l)$ -/

/-- For $1 \le l \le r$, the threshold index satisfies $i(l) < n - 1$ in $0$-based indexing
(corresponding to $i(l) < n$ in $1$-based indexing). -/
theorem leadIndex_lt_last {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    (leadIndex p q m l hl₁ hl₂).1 < n - 1 := by
  set i := leadIndex p q m l hl₁ hl₂
  have hi_ge := (leadIndex_spec m hl₁ hl₂).1
  have hMi_lt : exponentM p q m i < p := exponentM_lt m i
  by_contra hnot
  have hsingle : Finset.univ.filter (i ≤ ·) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    rw [Fin.le_def]; omega
  rw [hsingle, Finset.sum_singleton] at hi_ge
  have hp_le : p ≤ l * p := Nat.le_mul_of_pos_left p hl₁
  omega

/-- The threshold indices are strictly decreasing in $l$: for $1 \le l_1 < l_2 \le r$,
$i(l_2) < i(l_1)$. -/
theorem leadIndex_strictAnti {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hlt : l₁ < l₂) (hl₂ : l₂ ≤ hypergeomRank p q m) :
    leadIndex p q m l₂ (by omega) hl₂ < leadIndex p q m l₁ hl₁ (by omega) := by
  set i₁ := leadIndex p q m l₁ hl₁ (by omega)
  set i₂ := leadIndex p q m l₂ (by omega) hl₂
  have hs₁ := leadIndex_spec m hl₁ (show l₁ ≤ hypergeomRank p q m by omega)
  have hs₂ := leadIndex_spec m (show 1 ≤ l₂ by omega) hl₂
  change l₁ * p ≤ ∑ j ∈ Finset.univ.filter (i₁ ≤ ·), exponentM p q m j ∧
    (∑ j ∈ Finset.univ.filter (i₁ ≤ ·), exponentM p q m j) - l₁ * p < exponentM p q m i₁ at hs₁
  change l₂ * p ≤ ∑ j ∈ Finset.univ.filter (i₂ ≤ ·), exponentM p q m j ∧ _ at hs₂
  have hmul : l₁ * p + p ≤ l₂ * p := by
    calc l₁ * p + p = (l₁ + 1) * p := by ring
      _ ≤ l₂ * p := Nat.mul_le_mul_right p hlt
  rcases lt_trichotomy i₂ i₁ with h | heq | hgt
  · exact h
  · exfalso; rw [heq] at hs₂; have := exponentM_lt (p := p) (q := q) m i₁; omega
  · exfalso
    have hsub : Finset.univ.filter (i₂ ≤ ·) ⊆ Finset.univ.filter (i₁ < ·) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hgt (Finset.mem_filter.mp hj).2⟩
    have hle_tail := Finset.sum_le_sum_of_subset (f := exponentM p q m) hsub
    have hsplit := sum_filter_le_eq_add_gt i₁ (exponentM p q m)
    omega

/-- Under ample reduction ($r = n - 1$), the $1$-based threshold index satisfies
$i(l) = n - l$ for all $1 \le l \le n - 1$ (so `(leadIndex ... l).1 + 1 = n - l`). -/
theorem leadIndex_of_ampleReduction {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    (hamp : HasAmpleReduction p q m) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ n - 1) :
    (leadIndex p q m l hl₁ (hamp.symm ▸ hl₂)).1 + 1 = n - l := by
  let k : Fin n := ⟨n - 1 - l, by omega⟩
  suffices heq : leadIndex p q m l hl₁ (hamp.symm ▸ hl₂) = k by
    rw [heq]; change (n - 1 - l) + 1 = n - l; omega
  rw [leadIndex_eq_iff]
  have hcard_gt : (Finset.univ.filter (k < ·)).card = l := by
    simpa using Finset.card_bij
      (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (k < ·)) ↦
        (⟨j.1 - (n - l), by
          have hkj : n - 1 - l < j.1 := (Finset.mem_filter.mp hj).2; omega⟩ : Fin l))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 : n - 1 - l < j₁.1 := (Finset.mem_filter.mp hj₁).2
        have h2 : n - 1 - l < j₂.1 := (Finset.mem_filter.mp hj₂).2
        have hv := congr_arg Fin.val h; dsimp only at hv; ext; omega)
      (fun r _ ↦ ⟨⟨(n - l) + r.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Fin.lt_def]; change n - 1 - l < (n - l) + r.1; omega⟩,
        by ext; dsimp only; omega⟩)
  have hgt_bounds := ampleReduction_subset_sum_bounds hamp
    (I := Finset.univ.filter (k < ·)) (by omega) (by omega)
  rw [hcard_gt] at hgt_bounds
  have hge_low : l * p ≤ ∑ j ∈ Finset.univ.filter (k ≤ ·), exponentM p q m j := by
    by_cases hln : l = n - 1
    · subst hln
      have huniv : Finset.univ.filter (k ≤ ·) = Finset.univ := by
        have hk0 : k = ⟨0, by omega⟩ := by ext; dsimp [k]; omega
        rw [hk0]; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; exact Nat.zero_le j.1
      have hr : (∑ j : Fin n, exponentM p q m j) / p = n - 1 := hamp
      rw [huniv, ← hr]; exact Nat.div_mul_le_self _ _
    · have hcard_ge : (Finset.univ.filter (k ≤ ·)).card = l + 1 := by
        rw [filter_le_eq_insert_lt' k, Finset.card_insert_of_notMem (by simp), hcard_gt]
      have hge_bounds := ampleReduction_subset_sum_bounds hamp
        (I := Finset.univ.filter (k ≤ ·)) (by omega) (by omega)
      rw [hcard_ge] at hge_bounds; exact le_of_lt hge_bounds.1
  have hsplit := sum_filter_le_eq_add_gt k (exponentM p q m)
  exact ⟨hge_low, by omega⟩

/-! ### Section 6.3 and Theorem 2.4: Linear Independence of $I^{[1]}(z), \dots, I^{[r]}(z)$ -/

private theorem idLeadCoeff_hypergeomSol_leadIndex_ne_zero {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) :
    idLeadCoeff (hypergeomSol p q m l) (leadIndex p q m l hl₁ hl₂) ≠ 0 := by
  have hne : hypergeomSol p q m l ≠ 0 := hypergeomSol_ne_zero hq hqp hm₀ hmq hl₁ hl₂
  have hC_ne : idLeadCoeff (hypergeomSol p q m l) ≠ 0 := by
    rw [idLeadCoeff_eq]; exact sigmaLeadCoeff_ne_zero (Equiv.refl (Fin n)) hne
  obtain ⟨i₀, ⟨hCi₀, hpre₀⟩, _⟩ := exists_first_nonzero_of_ne_zero hC_ne
  set i := leadIndex p q m l hl₁ hl₂
  rcases lt_trichotomy i₀ i with hlt | rfl | hgt
  · exfalso; apply hCi₀
    rw [congr_fun (hypergeomSol_idLeadCoeff_eq_choose hq hqp hm₀ hmq hl₁ hl₂) i₀]
    simp [i, hlt]
  · exact hCi₀
  · have hsol := kzSolution_idLeadCoeff_omegaMatM hq hqp
      (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl₁) hne
    have hdi_pre := ((isLeadingSystemSol_iff hq hqp hm₀ hmq hCi₀ hpre₀).mp hsol).1 i hgt
    rw [idLeadMon_hypergeomSol hq hqp hm₀ hmq hl₁ hl₂] at hdi_pre
    have hc_eq : hypergeomLeadMon p q m l i =
        (∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p := by
      simp [hl₁, hl₂, i]
    rw [hc_eq] at hdi_pre
    have hc_lt : (∑ k ∈ Finset.univ.filter (i ≤ ·), exponentM p q m k) - l * p <
        exponentM p q m i := (leadIndex_spec m hl₁ hl₂).2
    have hMi_lt := exponentM_lt (p := p) (q := q) m i
    have hval := congr_arg ZMod.val hdi_pre
    rw [ZMod.val_natCast_of_lt (hc_lt.trans hMi_lt), ZMod.val_natCast_of_lt hMi_lt] at hval
    omega

/-- The $\mathrm{id}$-leading coefficient vectors of $I^{[1]}(z), \dots, I^{[r]}(z)$ are linearly
independent over $\mathbb{F}_p$. -/
theorem linearIndependent_hypergeomSol_idLeadCoeff {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    LinearIndependent (ZMod p)
      (fun l : Fin (hypergeomRank p q m) ↦ idLeadCoeff (hypergeomSol p q m (l.1 + 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hnot; push Not at hnot
  classical
  let S : Finset (Fin (hypergeomRank p q m)) := Finset.univ.filter fun l ↦ g l ≠ 0
  have hS : S.Nonempty :=
    let ⟨l₀, hl₀⟩ := hnot; ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
  let lMax := S.max' hS
  have hg_ne : g lMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let iMax := leadIndex p q m (lMax.1 + 1) (Nat.succ_pos _) lMax.2
  have heval := congr_fun hg iMax
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single lMax] at heval
  · exact mul_ne_zero hg_ne
      (idLeadCoeff_hypergeomSol_leadIndex_ne_zero hq hqp hm₀ hmq (Nat.succ_pos _) lMax.2) heval
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi_lt : iMax < leadIndex p q m (l.1 + 1) (Nat.succ_pos _) l.2 :=
        leadIndex_strictAnti m (Nat.succ_pos l.1) (Nat.succ_lt_succ hlt) lMax.2
      rw [congr_fun (hypergeomSol_idLeadCoeff_eq_choose hq hqp hm₀ hmq
        (Nat.succ_pos l.1) l.2) iMax]
      simp [hi_lt]
    · have hg0 : g l = 0 := by
        by_contra hgl
        exact not_lt_of_ge
          (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl⟩)) hgt
      rw [hg0, zero_mul]
  · exact fun hnot_mem ↦ absurd (Finset.mem_univ lMax) hnot_mem

private theorem exists_idLex_max {n : ℕ} (s : Finset (Fin n →₀ ℕ)) (hs : s.Nonempty) :
    ∃ d₀ ∈ s, ∀ d ∈ s, d ≠ d₀ → sigmaLexLt (Equiv.refl (Fin n)) d d₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih ht
      rcases sigmaLexLt_trichotomous (Equiv.refl (Fin n)) a m with hlt | heq | hgt
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun d hd hdm ↦
          (Finset.mem_insert.mp hd).elim (· ▸ hlt) (fun hdt ↦ hmax d hdt hdm)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun d hd hdm ↦
          (Finset.mem_insert.mp hd).elim (fun h ↦ absurd (h.trans heq) hdm)
            (fun hdt ↦ hmax d hdt hdm)⟩
      · refine ⟨a, Finset.mem_insert_self a t, fun d hd hda ↦ ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hdt
        · exact absurd rfl hda
        · exact if hdm : d = m then hdm ▸ hgt
            else sigmaLexLt_trans (Equiv.refl (Fin n)) (hmax d hdt hdm) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      exact ⟨a, Finset.mem_singleton_self a,
        fun d hd hda ↦ absurd (Finset.mem_singleton.mp hd) hda⟩

private theorem linearIndependent_mvPolynomial_of_idLeadCoeff {p n r : ℕ} [Fact p.Prime]
    {v : Fin r → Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hli : LinearIndependent (ZMod p) (fun l : Fin r ↦ idLeadCoeff (v l))) :
    LinearIndependent (MvPolynomial (Fin n) (ZMod p)) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hnot; push Not at hnot
  have hv_ne : ∀ l : Fin r, v l ≠ 0 := fun l h0 ↦
    hli.ne_zero l (by simp [h0, idLeadCoeff_eq])
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun l ↦ g l ≠ 0
  have hS : S.Nonempty :=
    let ⟨l₀, hl₀⟩ := hnot; ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
  obtain ⟨dMax, hdMax_mem, hdMax_max⟩ :=
    exists_idLex_max (S.image fun l ↦ idLeadMon (g l • v l)) (hS.image _)
  obtain ⟨l₀, hl₀_S, hl₀_deg⟩ := Finset.mem_image.mp hdMax_mem
  let c : Fin r → ZMod p := fun l ↦
    if l ∈ S ∧ idLeadMon (g l • v l) = dMax then
      scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (g l)
    else 0
  have hc_sum : ∑ l : Fin r, c l • idLeadCoeff (v l) = 0 := by
    ext a
    have heval := congr_arg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff dMax)
      (congr_fun hg a)
    simp only [Finset.sum_apply, Pi.zero_apply, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Pi.smul_apply, smul_eq_mul] at heval ⊢
    rw [← heval]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlS : l ∈ S
    · have hgl_ne : g l ≠ 0 := (Finset.mem_filter.mp hlS).2
      by_cases hdeg_eq : idLeadMon (g l • v l) = dMax
      · have hc_eq : c l = scalarSigmaLeadCoeff (Equiv.refl (Fin n)) (g l) := by
          simp [c, hlS, hdeg_eq]
        rw [hc_eq, ← hdeg_eq]
        have hsmul := congr_fun (sigmaLeadCoeff_smul (Equiv.refl (Fin n)) hgl_ne (hv_ne l)) a
        simpa [idLeadCoeff_eq, sigmaLeadCoeff_apply, idLeadMon_eq] using hsmul.symm
      · simp only [c, hdeg_eq, and_false, ↓reduceIte, zero_mul]
        have hlt := hdMax_max _ (Finset.mem_image_of_mem _ hlS) hdeg_eq
        rw [idLeadMon_eq] at hlt
        exact (coeff_eq_zero_of_sigmaLexLt (Equiv.refl (Fin n)) hlt a).symm
    · have hgl0 : g l = 0 := by simpa [S] using hlS
      simp [c, hlS, hgl0]
  have hc0 := Fintype.linearIndependent_iff.mp hli c hc_sum l₀
  simp only [c, hl₀_S, hl₀_deg, and_self, ↓reduceIte] at hc0
  exact scalarSigmaLeadCoeff_ne_zero (Equiv.refl (Fin n)) (Finset.mem_filter.mp hl₀_S).2 hc0

/-- The $\mathbb{F}_p$-hypergeometric solutions $I^{[1]}(z), \dots, I^{[r]}(z)$ are linearly
independent over $\mathbb{F}_p[z_1, \dots, z_n]$. -/
theorem linearIndependent_hypergeomSol_mvPolynomial {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    LinearIndependent (MvPolynomial (Fin n) (ZMod p))
      (fun l : Fin (hypergeomRank p q m) ↦ hypergeomSol p q m (l.1 + 1)) :=
  linearIndependent_mvPolynomial_of_idLeadCoeff
    (linearIndependent_hypergeomSol_idLeadCoeff hq hqp hm₀ hmq)

/-- The $\mathbb{F}_p$-hypergeometric solutions $I^{[1]}(z), \dots, I^{[r]}(z)$ are linearly
independent over the rational function field $\mathbb{F}_p(z_1, \dots, z_n)$. -/
theorem linearIndependent_hypergeomSol_fractionRing {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    LinearIndependent (FractionRing (MvPolynomial (Fin n) (ZMod p)))
      (fun (l : Fin (hypergeomRank p q m)) (j : Fin n) ↦
        algebraMap (MvPolynomial (Fin n) (ZMod p))
          (FractionRing (MvPolynomial (Fin n) (ZMod p)))
          (hypergeomSol p q m (l.1 + 1) j)) := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hli_R := linearIndependent_hypergeomSol_mvPolynomial hq hqp hm₀ hmq
  rw [Fintype.linearIndependent_iff]
  intro f hf
  classical
  let pair : Fin (hypergeomRank p q m) → R × nonZeroDivisors R :=
    fun l ↦ (IsLocalization.surj (nonZeroDivisors R) (f l)).choose
  have hpair : ∀ l, f l * algebraMap R K (pair l).2.1 = algebraMap R K (pair l).1 :=
    fun l ↦ (IsLocalization.surj (nonZeroDivisors R) (f l)).choose_spec
  let S : R := ∏ l : Fin (hypergeomRank p q m), (pair l).2.1
  have hS_mem : S ∈ nonZeroDivisors R := Submonoid.prod_mem _ fun l _ ↦ (pair l).2.2
  let g : Fin (hypergeomRank p q m) → R := fun l ↦
    (pair l).1 * ∏ k ∈ Finset.univ.erase l, (pair k).2.1
  have hS_mul : ∀ l, algebraMap R K S * f l = algebraMap R K (g l) := fun l ↦ by
    have hprod : S = (pair l).2.1 * ∏ k ∈ Finset.univ.erase l, (pair k).2.1 :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ (pair k).2.1) (Finset.mem_univ l)).symm
    calc
      algebraMap R K S * f l
        = (f l * algebraMap R K (pair l).2.1) *
            algebraMap R K (∏ k ∈ Finset.univ.erase l, (pair k).2.1) := by
          rw [hprod, map_mul]; ring
      _ = algebraMap R K (g l) := by rw [hpair l, ← map_mul]
  have hg_sum : ∑ l : Fin (hypergeomRank p q m), g l • hypergeomSol p q m (l.1 + 1) = 0 := by
    funext j
    apply hinj
    rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero]
    have hj := congr_arg (algebraMap R K S * ·) (congr_fun hf j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.mul_sum] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hS_mul l, mul_assoc]
  have hSK_ne : algebraMap R K S ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hS_mem (hinj (h0.trans (map_zero _).symm))
  intro l
  have hgl0 : g l = 0 := Fintype.linearIndependent_iff.mp hli_R g hg_sum l
  have hmul0 : algebraMap R K S * f l = 0 := by rw [hS_mul l, hgl0, map_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hSK_ne

/-- The $\mathbb{F}_p$-hypergeometric solutions $I^{[1]}(z), \dots, I^{[r]}(z)$ are linearly
independent over the Frobenius subring $\mathbb{F}_p[z_1^p, \dots, z_n^p]$. -/
theorem linearIndependent_hypergeomSol_frobenius {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    LinearIndependent (frobeniusSubring p n)
      (fun l : Fin (hypergeomRank p q m) ↦ hypergeomSol p q m (l.1 + 1)) := by
  have hli := linearIndependent_hypergeomSol_mvPolynomial hq hqp hm₀ hmq
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  exact Subtype.ext (Fintype.linearIndependent_iff.mp hli (fun k ↦ (c k).1) hc l)

/-! ### Section 6.1 Sign Counterexample and Section 6.4 Complete Example -/

/-- The weight vector $m = (2, 2, 2, 1, 1, 1)$ of the Section 6.4 example ($q = 3, p = 13,
n = 6$). -/
def example64M : Fin 6 → ℕ := ![2, 2, 2, 1, 1, 1]

local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem example64_hm₀ : ∀ j : Fin 6, 0 < example64M j := by
  intro j; fin_cases j <;> decide

private theorem example64_hmq : ∀ j : Fin 6, example64M j < 3 := by
  intro j; fin_cases j <;> decide

/-- For $q = 3, p = 13, n = 6, m = (2, 2, 2, 1, 1, 1)$, we have
$M = (8, 8, 8, 4, 4, 4)$, $r = 2$, $\delta_1 = 23$, and $\delta_2 = 10$. -/
theorem example64_parameters :
    exponentM 13 3 example64M = ![8, 8, 8, 4, 4, 4] ∧
      hypergeomRank 13 3 example64M = 2 ∧
      hypergeomSolDeg 13 3 example64M 1 = 23 ∧
      hypergeomSolDeg 13 3 example64M 2 = 10 := by
  have hM : exponentM 13 3 example64M = ![8, 8, 8, 4, 4, 4] := by
    ext j
    have h3 : (3 : ZMod 13) ≠ 0 := by decide
    fin_cases j <;>
    · symm
      refine exponentM_unique example64M _ (by decide) ?_
      dsimp [example64M]; field_simp [h3]; decide
  have hsum : ∑ j : Fin 6, exponentM 13 3 example64M j = 36 := by rw [hM]; decide
  refine ⟨hM, ?_, ?_, ?_⟩
  · change (∑ j : Fin 6, exponentM 13 3 example64M j) / 13 = 2; rw [hsum]
  · rw [hypergeomSolDeg_eq, hsum]
  · rw [hypergeomSolDeg_eq, hsum]

/-- Counterexample showing that the paper's sign $(-1)^{\sum_{j=1}^i M_j}$ in the
$\Gamma_{\mathbb{F}_p}$ leading-term formula fails at $n = 6, p = 13, q = 3,
m = (2, 2, 2, 1, 1, 1), l = 1$, producing the negative of the true leading coefficient. -/
theorem thm_tle_paper_sign_counterexample :
    let hl₁ : 1 ≤ 1 := le_rfl
    let hl₂ : 1 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]; decide
    let i := leadIndex 13 3 example64M 1 hl₁ hl₂
    let B := (∑ j ∈ Finset.univ.filter (i < ·), exponentM 13 3 example64M j) - (1 - 1) * 13
    let paperFormula : Fin 6 → ZMod 13 := fun k ↦
      (-1 : ZMod 13) ^ (∑ j ∈ Finset.univ.filter (· ≤ i), exponentM 13 3 example64M j) *
        (fpGamma 13 ((exponentM 13 3 example64M i + 1 : ℕ) : ℤ) *
          fpGamma 13 ((B + 1 : ℕ) : ℤ) /
          fpGamma 13
            (((∑ j ∈ Finset.univ.filter (i ≤ ·), exponentM 13 3 example64M j) -
              1 * 13 + 1 : ℕ) : ℤ)) *
        (if k < i then 0
          else if k = i then -(exponentM 13 3 example64M i : ZMod 13)⁻¹
          else (∑ j ∈ Finset.univ.filter (i < ·), (exponentM 13 3 example64M j : ZMod 13))⁻¹)
    paperFormula = -idLeadCoeff (hypergeomSol 13 3 example64M 1) ∧
      paperFormula ≠ idLeadCoeff (hypergeomSol 13 3 example64M 1) := by
  intro hl₁ hl₂ i B paperFormula
  have hrep := hypergeomSol_idLeadCoeff_repaired (p := 13) (q := 3)
    (by decide) (by decide) example64_hm₀ example64_hmq hl₁ hl₂
  have hneg : paperFormula = -idLeadCoeff (hypergeomSol 13 3 example64M 1) := by
    ext k
    rw [Pi.neg_apply, congr_fun hrep k]
    dsimp only [paperFormula, i, B]
    rw [pow_add, pow_one]; ring
  refine ⟨hneg, fun heq ↦ ?_⟩
  have h2 : (2 : ZMod 13) * idLeadCoeff (hypergeomSol 13 3 example64M 1) i = 0 := by
    have hi_eq := congr_fun (hneg.symm.trans heq) i
    rw [Pi.neg_apply] at hi_eq; linear_combination -hi_eq
  exact mul_ne_zero (by decide : (2 : ZMod 13) ≠ 0)
    (idLeadCoeff_hypergeomSol_leadIndex_ne_zero (p := 13) (q := 3)
      (by decide) (by decide) example64_hm₀ example64_hmq hl₁ hl₂) h2

private theorem example64_sigmaLead_eval
    (σ : Equiv.Perm (Fin 6)) (l c : ℕ) (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank 13 3 example64M)
    (idx : Fin 6) (dExp : Fin 6 → ℕ) (cVec : Fin 6 → ZMod 13)
    (hge : l * 13 ≤
      ∑ j ∈ Finset.univ.filter (idx ≤ ·), (![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ j))
    (hc_val : (∑ j ∈ Finset.univ.filter (idx ≤ ·), (![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ j)) -
        l * 13 = c)
    (hlt : c < (![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx))
    (hd : ∀ j : Fin 6,
      (if σ.symm j < idx then (![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ (σ.symm j))
        else if σ.symm j = idx then c else 0) = dExp j)
    (hc : ∀ a : Fin 6,
      (-1 : ZMod 13) ^ (36 - l * 13) *
        (Nat.choose ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx)) c : ZMod 13) *
        (if σ.symm a < idx then 0
          else if σ.symm a = idx then
            ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx) : ZMod 13) - (c : ZMod 13)
          else ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx) : ZMod 13)) =
        cVec a * ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx) : ZMod 13)) :
    (⇑(sigmaLeadMon σ (hypergeomSol 13 3 example64M l)) : Fin 6 → ℕ) = dExp ∧
      sigmaLeadCoeff σ (hypergeomSol 13 3 example64M l) = cVec := by
  have hM := example64_parameters.1
  have hl₂' : l ≤ hypergeomRank 13 3 (example64M ∘ σ) :=
    (hypergeomRank_comp_perm 13 3 example64M σ).symm ▸ hl₂
  have hi : leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂' = idx := by
    rw [leadIndex_eq_iff]
    have hMσ : ∀ r : Fin 6, exponentM 13 3 (example64M ∘ σ) r =
        (![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ r) := fun r ↦ by
      change exponentM 13 3 example64M (σ r) = _; rw [hM]
    simp_rw [hMσ]; exact ⟨hge, hc_val.symm ▸ hlt⟩
  have hdeg : hypergeomSolDeg 13 3 example64M l = 36 - l * 13 := by
    rw [hypergeomSolDeg_eq, hM]; rfl
  have hMi_ne : ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx) : ZMod 13) ≠ 0 :=
    (by decide : ∀ k : Fin 6, ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) k : ZMod 13) ≠ 0) (σ idx)
  refine ⟨funext fun j ↦ ?_, funext fun a ↦ ?_⟩
  · rw [sigmaLeadMon_hypergeomSol (by decide) (by decide) example64_hm₀ example64_hmq σ hl₁ hl₂,
      domCongr_apply_symm, hypergeomLeadMon_apply (example64M ∘ σ) hl₁ hl₂' (σ.symm j), hi]
    change (if σ.symm j < idx then exponentM 13 3 example64M (σ (σ.symm j))
      else if σ.symm j = idx then
        (∑ k ∈ Finset.univ.filter (idx ≤ ·), exponentM 13 3 example64M (σ k)) - l * 13
      else 0) = dExp j
    rw [hM, hc_val]; exact hd j
  · apply mul_right_cancel₀ hMi_ne
    rw [congr_fun (hypergeomSol_sigmaLeadCoeff_eq_choose (by decide) (by decide)
      example64_hm₀ example64_hmq σ hl₁ hl₂) a]
    change (-1 : ZMod 13) ^ hypergeomSolDeg 13 3 example64M l *
        (Nat.choose (exponentM 13 3 example64M (σ (leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂')))
          ((∑ j ∈ Finset.univ.filter (leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂' ≤ ·),
            exponentM 13 3 example64M (σ j)) - l * 13) : ZMod 13) *
        (if σ.symm a < leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂' then 0
          else if σ.symm a = leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂' then
            1 - (((∑ j ∈ Finset.univ.filter (leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂' ≤ ·),
              exponentM 13 3 example64M (σ j)) - l * 13 : ℕ) : ZMod 13) /
              (exponentM 13 3 example64M
                (σ (leadIndex 13 3 (example64M ∘ σ) l hl₁ hl₂')) : ZMod 13)
          else 1) * ((![8, 8, 8, 4, 4, 4] : Fin 6 → ℕ) (σ idx) : ZMod 13) = _
    rw [hi, hM, hdeg, hc_val, ← hc a]
    rcases lt_trichotomy (σ.symm a) idx with h1 | h2 | h3
    · simp [h1]
    · simp only [h2, lt_irrefl, ↓reduceIte]; field_simp [hMi_ne]
    · simp [not_lt.mpr (le_of_lt h3), ne_of_gt h3]

private theorem inv_eight_zmod13 : (8 : ZMod 13)⁻¹ = 5 :=
  mul_left_cancel₀ (by decide : (8 : ZMod 13) ≠ 0) (by rw [mul_inv_cancel₀ (by decide)]; decide)

private theorem inv_four_zmod13 : (4 : ZMod 13)⁻¹ = 10 :=
  mul_left_cancel₀ (by decide : (4 : ZMod 13) ≠ 0) (by rw [mul_inv_cancel₀ (by decide)]; decide)

/-- Leading term $I^{[1]}_{\mathrm{id}}(z) = -\binom{8}{7}((1 - 7/8) f^{(3)}v + f^{(4)}v +
f^{(5)}v + f^{(6)}v) z_1^8 z_2^8 z_3^7$ in Section 6.4. -/
theorem example64_l1_id :
    (⇑(idLeadMon (hypergeomSol 13 3 example64M 1)) : Fin 6 → ℕ) = ![8, 8, 7, 0, 0, 0] ∧
      idLeadCoeff (hypergeomSol 13 3 example64M 1) =
        -(Nat.choose 8 7 : ZMod 13) • ![(0 : ZMod 13), 0, 1 - 7 / 8, 1, 1, 1] ∧
      idLeadCoeff (hypergeomSol 13 3 example64M 1) = ![(0 : ZMod 13), 0, 12, 5, 5, 5] := by
  have hl₂ : 1 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]; decide
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval (Equiv.refl (Fin 6)) 1 7 le_rfl hl₂ 2
    ![8, 8, 7, 0, 0, 0] ![(0 : ZMod 13), 0, 12, 5, 5, 5] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  rw [← idLeadMon_eq] at hmon
  rw [← idLeadCoeff_eq] at hcoeff
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_eight_zmod13]; ext a; revert a; decide

/-- Repaired leading term $I^{[1]}_{s_{3,4}}(z) = -\binom{8}{3}((1 - 3/8) f^{(3)}v + f^{(5)}v +
f^{(6)}v) z_1^8 z_2^8 z_4^4 z_3^3$ in Section 6.4 for $s_{3,4} = \mathrm{swap}(2, 3)$. -/
theorem example64_l1_s34_repaired :
    let s34 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
    (⇑(sigmaLeadMon s34 (hypergeomSol 13 3 example64M 1)) : Fin 6 → ℕ) = ![8, 8, 3, 4, 0, 0] ∧
      sigmaLeadCoeff s34 (hypergeomSol 13 3 example64M 1) =
        -(Nat.choose 8 3 : ZMod 13) • ![(0 : ZMod 13), 0, 1 - 3 / 8, 0, 1, 1] ∧
      sigmaLeadCoeff s34 (hypergeomSol 13 3 example64M 1) = ![(0 : ZMod 13), 0, 4, 0, 9, 9] := by
  intro s34
  have hl₂ : 1 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]; decide
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval s34 1 3 le_rfl hl₂ 3
    ![8, 8, 3, 4, 0, 0] ![(0 : ZMod 13), 0, 4, 0, 9, 9] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_eight_zmod13]; ext a; revert a; decide

/-- Counterexample to the paper's displayed coefficient $-\binom{4}{3}((1 - 3/4) f^{(3)}v +
f^{(5)}v + f^{(6)}v)$ (`![0, 0, 12, 0, 9, 9]`) for $I^{[1]}_{s_{3,4}}(z)$ in Section 6.4. -/
theorem example64_s34_l1_paper_typo_counterexample :
    let s34 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
    let paperVec : Fin 6 → ZMod 13 :=
      -(Nat.choose 4 3 : ZMod 13) • ![(0 : ZMod 13), 0, 1 - 3 / 4, 0, 1, 1]
    paperVec = ![(0 : ZMod 13), 0, 12, 0, 9, 9] ∧
      sigmaLeadCoeff s34 (hypergeomSol 13 3 example64M 1) ≠ paperVec := by
  intro s34 paperVec
  have hpv : paperVec = ![(0 : ZMod 13), 0, 12, 0, 9, 9] := by
    dsimp only [paperVec]; rw [div_eq_mul_inv, inv_four_zmod13]; ext k; revert k; decide
  refine ⟨hpv, ?_⟩
  rw [example64_l1_s34_repaired.2.2, hpv]
  intro h; have h2 := congr_fun h 2; revert h2; decide

/-- Leading term $I^{[1]}_\sigma(z) = -\binom{8}{3}((1 - 3/8) f^{(2)}v + f^{(1)}v)
z_6^4 z_5^4 z_4^4 z_3^8 z_2^3$ in Section 6.4 for $\sigma = (6, 5, 4, 3, 2, 1)$. -/
theorem example64_l1_rev :
    (⇑(sigmaLeadMon Fin.revPerm (hypergeomSol 13 3 example64M 1)) : Fin 6 → ℕ) =
        ![0, 3, 8, 4, 4, 4] ∧
      sigmaLeadCoeff Fin.revPerm (hypergeomSol 13 3 example64M 1) =
        -(Nat.choose 8 3 : ZMod 13) • ![(1 : ZMod 13), 1 - 3 / 8, 0, 0, 0, 0] ∧
      sigmaLeadCoeff Fin.revPerm (hypergeomSol 13 3 example64M 1) =
        ![(9 : ZMod 13), 4, 0, 0, 0, 0] := by
  have hl₂ : 1 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]; decide
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval Fin.revPerm 1 3 le_rfl hl₂ 4
    ![0, 3, 8, 4, 4, 4] ![(9 : ZMod 13), 4, 0, 0, 0, 0] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_eight_zmod13]; ext a; revert a; decide

/-- Leading term $I^{[2]}_{\mathrm{id}}(z) = \binom{8}{2}((1 - 2/8) f^{(2)}v + f^{(3)}v + f^{(4)}v +
f^{(5)}v + f^{(6)}v) z_1^8 z_2^2$ in Section 6.4. -/
theorem example64_l2_id :
    (⇑(idLeadMon (hypergeomSol 13 3 example64M 2)) : Fin 6 → ℕ) = ![8, 2, 0, 0, 0, 0] ∧
      idLeadCoeff (hypergeomSol 13 3 example64M 2) =
        (Nat.choose 8 2 : ZMod 13) • ![(0 : ZMod 13), 1 - 2 / 8, 1, 1, 1, 1] ∧
      idLeadCoeff (hypergeomSol 13 3 example64M 2) = ![(0 : ZMod 13), 8, 2, 2, 2, 2] := by
  have hl₂ : 2 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval (Equiv.refl (Fin 6)) 2 2 (by decide) hl₂ 1
    ![8, 2, 0, 0, 0, 0] ![(0 : ZMod 13), 8, 2, 2, 2, 2] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  rw [← idLeadMon_eq] at hmon
  rw [← idLeadCoeff_eq] at hcoeff
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_eight_zmod13]; ext a; revert a; decide

/-- Leading term $I^{[2]}_{s_{3,4}}(z) = \binom{8}{2}((1 - 2/8) f^{(2)}v + f^{(3)}v + f^{(4)}v +
f^{(5)}v + f^{(6)}v) z_1^8 z_2^2$ in Section 6.4 for $s_{3,4} = \mathrm{swap}(2, 3)$. -/
theorem example64_l2_s34 :
    let s34 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
    (⇑(sigmaLeadMon s34 (hypergeomSol 13 3 example64M 2)) : Fin 6 → ℕ) = ![8, 2, 0, 0, 0, 0] ∧
      sigmaLeadCoeff s34 (hypergeomSol 13 3 example64M 2) =
        (Nat.choose 8 2 : ZMod 13) • ![(0 : ZMod 13), 1 - 2 / 8, 1, 1, 1, 1] ∧
      sigmaLeadCoeff s34 (hypergeomSol 13 3 example64M 2) = ![(0 : ZMod 13), 8, 2, 2, 2, 2] := by
  intro s34
  have hl₂ : 2 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval s34 2 2 (by decide) hl₂ 1
    ![8, 2, 0, 0, 0, 0] ![(0 : ZMod 13), 8, 2, 2, 2, 2] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_eight_zmod13]; ext a; revert a; decide

/-- Leading term $I^{[2]}_\sigma(z) = \binom{4}{2}((1 - 2/4) f^{(4)}v + f^{(3)}v + f^{(2)}v +
f^{(1)}v) z_6^4 z_5^4 z_4^2$ in Section 6.4 for $\sigma = (6, 5, 4, 3, 2, 1)$. -/
theorem example64_l2_rev :
    (⇑(sigmaLeadMon Fin.revPerm (hypergeomSol 13 3 example64M 2)) : Fin 6 → ℕ) =
        ![0, 0, 0, 2, 4, 4] ∧
      sigmaLeadCoeff Fin.revPerm (hypergeomSol 13 3 example64M 2) =
        (Nat.choose 4 2 : ZMod 13) • ![(1 : ZMod 13), 1, 1, 1 - 2 / 4, 0, 0] ∧
      sigmaLeadCoeff Fin.revPerm (hypergeomSol 13 3 example64M 2) =
        ![(6 : ZMod 13), 6, 6, 3, 0, 0] := by
  have hl₂ : 2 ≤ hypergeomRank 13 3 example64M := by rw [example64_parameters.2.1]
  obtain ⟨hmon, hcoeff⟩ := example64_sigmaLead_eval Fin.revPerm 2 2 (by decide) hl₂ 2
    ![0, 0, 0, 2, 4, 4] ![(6 : ZMod 13), 6, 6, 3, 0, 0] (by decide) (by decide) (by decide)
    (fun j ↦ by revert j; decide) (fun a ↦ by revert a; decide)
  refine ⟨hmon, ?_, hcoeff⟩
  rw [hcoeff, div_eq_mul_inv, inv_four_zmod13]; ext a; revert a; decide

end Papers.arxiv_2010_11275
end
