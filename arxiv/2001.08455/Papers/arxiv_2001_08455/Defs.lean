module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Martinez, Steven J. Miller,
   Clayton Mizgerd, Chenyang Sun, "Generalizing Zeckendorf's Theorem to Homogeneous Linear
   Recurrences, I", arXiv:2001.08455v2, https://arxiv.org/abs/2001.08455. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.LucasRepresentation.PositiveRecurrence
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Zero Linear Recurrence Relations, Sequences, and Legal Decompositions

This module formalizes the foundational definitions, sequence growth and monotonicity properties,
and legal decomposition tuples for $s$-deep Zero Linear Recurrence Relations and Sequences from
Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun, *Generalizing
Zeckendorf's Theorem to Homogeneous Linear Recurrences, I* (`arXiv:2001.08455v2`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2001_08455.supportSet`, `Papers.arxiv_2001_08455.IsZLRR`,
  `Papers.arxiv_2001_08455.isZLRR_iff`, `Papers.arxiv_2001_08455.isZLRR_ofPaperCoeffs`,
  `Papers.arxiv_2001_08455.IsZLRR.succ_le_order`,
  `Papers.arxiv_2001_08455.IsZLRR.add_two_le_order`,
  `Papers.arxiv_2001_08455.isZLRR_zero_iff_isPLRR`:
  index support of nonzero coefficients, $s$-deep Zero Linear Recurrence Relations (ZLRRs),
  non-degeneracy order lower bounds, and equivalence with PLRRs at $s = 0$.
* `Papers.arxiv_2001_08455.zlrsSeq`, `Papers.arxiv_2001_08455.IsZLRS`,
  `Papers.arxiv_2001_08455.isZLRS_iff`, `Papers.arxiv_2001_08455.zlrsSeq_isZLRS`,
  `Papers.arxiv_2001_08455.instIsZLRS_zlrsSeq`, `Papers.arxiv_2001_08455.IsZLRS.eq_zlrsSeq`,
  `Papers.arxiv_2001_08455.IsZLRS.eq_on`, `Papers.arxiv_2001_08455.IsZLRS.isPLRS_zero`,
  `Papers.arxiv_2001_08455.zlrsSeq_zero_eq_plrsSeq`, `Papers.arxiv_2001_08455.IsZLRS.pos`,
  `Papers.arxiv_2001_08455.IsZLRS.one_le`:
  canonical 1-indexed $s$-deep Zero Linear Recurrence Sequences (ZLRS), uniqueness, positivity,
  and agreement with `PaperLib.LinearRecurrence.plrsSeq` at $s = 0$.
* `Papers.arxiv_2001_08455.IsZLRS.two_pow_le`, `Papers.arxiv_2001_08455.IsZLRS.unbounded`,
  `Papers.arxiv_2001_08455.firstGtIndex`, `Papers.arxiv_2001_08455.IsZLRS.lt_succ`,
  `Papers.arxiv_2001_08455.IsZLRS.strictMonoOn`, `Papers.arxiv_2001_08455.IsZLRS.le_succ`,
  `Papers.arxiv_2001_08455.IsZLRS.monotoneOn`:
  exponential growth, unboundedness, first strictly-exceeding index cutoff, strict monotonicity
  when $s < c_{s+1}$ (away from the constant sequence $L = 1, c_1 = 1$), and weak monotonicity
  whenever $s \le c_{s+1}$.
* `Papers.arxiv_2001_08455.IsZLRSRep`, `Papers.arxiv_2001_08455.IsZLRSRep.padZeros`,
  `Papers.arxiv_2001_08455.coeffAtIndex`,
  `Papers.arxiv_2001_08455.evalSeq_eq_sum_coeffAtIndex`:
  inductive legal ZLRS decomposition tuples (`nil`, `cond1`, `cond2`, `cond3`), zero-padding,
  and canonical 1-indexed coefficient lookup.

## Source correspondence

* `main.tex` (`arXiv:2001.08455v2`):
  * Definition 1.4 (`main.tex:600-610`) — `Papers.arxiv_2001_08455.supportSet`,
    `Papers.arxiv_2001_08455.IsZLRR`, `Papers.arxiv_2001_08455.isZLRR_iff`,
    `Papers.arxiv_2001_08455.isZLRR_ofPaperCoeffs`,
    `Papers.arxiv_2001_08455.IsZLRR.succ_le_order`,
    `Papers.arxiv_2001_08455.IsZLRR.add_two_le_order`,
    `Papers.arxiv_2001_08455.isZLRR_zero_iff_isPLRR`.
  * Definition 1.5 (`main.tex:617-635`) — `Papers.arxiv_2001_08455.zlrsSeq`,
    `Papers.arxiv_2001_08455.IsZLRS`, `Papers.arxiv_2001_08455.IsZLRSRep`,
    `Papers.arxiv_2001_08455.IsZLRSRep.padZeros`, `Papers.arxiv_2001_08455.coeffAtIndex`.

## Implementation notes

In Definition 1.5 of `main.tex` (`arXiv:2001.08455v2`,
Section 1.1), the recursive tail index in Condition 3 is printed as
$\{a_{s+\ell+i}\}_{i=1}^{m-t-\ell}$ rather than the intended $\{a_{t+\ell+i}\}_{i=1}^{m-t-\ell}$
(and the decomposition display writes $H_{m+1-i}$ for $G_{m+1-i}$);
`Papers.arxiv_2001_08455.IsZLRSRep` formalizes the intended tail index $t + \ell + i$.
-/

public section

namespace Papers.arxiv_2001_08455

open PaperLib.LinearRecurrence

/-! ### Zero Linear Recurrence Relations -/

/-- The finite set of 1-indexed recurrence positions `i ∈ [1, E.order]` where `paperCoeff E i`
is nonzero. -/
def supportSet (E : LinearRecurrence ℕ) : Finset ℕ :=
  (Finset.Icc 1 E.order).filter fun i ↦ paperCoeff E i ≠ 0

/-- Definitional specification of `supportSet`. -/
theorem supportSet_def (E : LinearRecurrence ℕ) :
    supportSet E = (Finset.Icc 1 E.order).filter fun i ↦ paperCoeff E i ≠ 0 := by rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet {E : LinearRecurrence ℕ} {i : ℕ} :
    i ∈ supportSet E ↔ 1 ≤ i ∧ i ≤ E.order ∧ paperCoeff E i ≠ 0 := by
  simp [supportSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Support set of a recurrence built via `ofPaperCoeffs`. -/
@[simp, grind =]
theorem supportSet_ofPaperCoeffs (L : ℕ) (c : ℕ → ℕ) :
    supportSet (ofPaperCoeffs L c) = (Finset.Icc 1 L).filter fun i ↦ c i ≠ 0 := by
  ext i
  simp only [mem_supportSet, ofPaperCoeffs_order, paperCoeff_ofPaperCoeffs, Finset.mem_filter,
    Finset.mem_Icc]
  refine ⟨fun ⟨h1, hL, hne⟩ ↦ ⟨⟨h1, hL⟩, by simpa [h1, hL] using hne⟩,
    fun ⟨⟨h1, hL⟩, hne⟩ ↦ ⟨h1, hL, by simpa [h1, hL] using hne⟩⟩

/-- A `LinearRecurrence ℕ` is an **`s`-deep Zero Linear Recurrence Relation (ZLRR)** if its order
`E.order` is positive, its first `s` paper coefficients `c_1, ..., c_s` vanish, `c_{s+1}` and
`c_{E.order}` are positive, and the greatest common divisor of `supportSet E` is `1`. -/
class IsZLRR (s : ℕ) (E : LinearRecurrence ℕ) : Prop where
  /-- The order `L` of the recurrence is positive. -/
  order_pos : 0 < E.order
  /-- The first `s` coefficients `c_1, ..., c_s` vanish. -/
  zero_prefix : ∀ i, 1 ≤ i → i ≤ s → paperCoeff E i = 0
  /-- The first active coefficient `c_{s+1}` is positive. -/
  lead_pos : 0 < paperCoeff E (s + 1)
  /-- The last coefficient `c_L` is positive. -/
  last_pos : 0 < paperCoeff E E.order
  /-- The indices of nonzero coefficients have greatest common divisor `1`. -/
  gcd_support : (supportSet E).gcd id = 1

/-- Characterization of `IsZLRR`. -/
theorem isZLRR_iff (s : ℕ) (E : LinearRecurrence ℕ) :
    IsZLRR s E ↔
      0 < E.order ∧ (∀ i, 1 ≤ i → i ≤ s → paperCoeff E i = 0) ∧
        0 < paperCoeff E (s + 1) ∧ 0 < paperCoeff E E.order ∧ (supportSet E).gcd id = 1 :=
  ⟨fun h ↦ ⟨h.order_pos, h.zero_prefix, h.lead_pos, h.last_pos, h.gcd_support⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Constructor criterion for `IsZLRR s (ofPaperCoeffs L c)`. -/
theorem isZLRR_ofPaperCoeffs {s L : ℕ} {c : ℕ → ℕ} (hL : 0 < L)
    (hzero : ∀ i, 1 ≤ i → i ≤ s → c i = 0) (hs1 : 0 < c (s + 1)) (hcL : 0 < c L)
    (hgcd : ((Finset.Icc 1 L).filter fun i ↦ c i ≠ 0).gcd id = 1) :
    IsZLRR s (ofPaperCoeffs L c) := by
  have hsL : s + 1 ≤ L := by
    by_contra hle; have := hzero L hL (by omega); omega
  refine ⟨by simpa using hL, fun i hi1 his ↦ ?_, ?_, ?_, by simpa using hgcd⟩
  · simp [hzero i hi1 his]
  · rwa [paperCoeff_ofPaperCoeffs_of_mem c (by omega) hsL]
  · rwa [ofPaperCoeffs_order, paperCoeff_ofPaperCoeffs_of_mem c hL le_rfl]

/-- For any `s`-deep ZLRR, `s + 1 ≤ E.order`. -/
theorem IsZLRR.succ_le_order {s : ℕ} {E : LinearRecurrence ℕ} [h : IsZLRR s E] :
    s + 1 ≤ E.order := by
  by_contra hlt
  have h0 : paperCoeff E (s + 1) = 0 := paperCoeff_eq_zero_of_gt (by omega)
  have := h.lead_pos; omega

/-- For any `s`-deep ZLRR with `1 ≤ s`, the gcd condition forces `s + 2 ≤ E.order`. -/
theorem IsZLRR.add_two_le_order {s : ℕ} {E : LinearRecurrence ℕ} [h : IsZLRR s E] (hs : 1 ≤ s) :
    s + 2 ≤ E.order := by
  have hle : s + 1 ≤ E.order := h.succ_le_order
  by_contra hlt
  have hsub : supportSet E = {s + 1} := by
    ext i; simp only [mem_supportSet, Finset.mem_singleton]
    refine ⟨fun ⟨hi1, _, hne⟩ ↦ ?_, ?_⟩
    · have : ¬ (i ≤ s) := fun his ↦ hne (h.zero_prefix i hi1 his); omega
    · rintro rfl; exact ⟨by omega, by omega, Nat.ne_of_gt h.lead_pos⟩
  have hgcd := h.gcd_support
  rw [hsub, Finset.gcd_singleton] at hgcd
  simp only [id_eq, normalize_eq] at hgcd; omega

/-- A `0`-deep ZLRR is a Positive Linear Recurrence Relation (`IsPLRR`). -/
theorem IsZLRR.isPLRR_zero {E : LinearRecurrence ℕ} (h : IsZLRR 0 E) : IsPLRR E :=
  ⟨h.order_pos, h.lead_pos, h.last_pos⟩

/-- Every Positive Linear Recurrence Relation (`IsPLRR`) is a `0`-deep ZLRR. -/
theorem isZLRR_zero_of_isPLRR {E : LinearRecurrence ℕ} (h : IsPLRR E) : IsZLRR 0 E := by
  refine ⟨h.order_pos, fun _ hi1 hi0 ↦ by omega, h.lead_pos, h.last_pos, ?_⟩
  exact Nat.eq_one_of_dvd_one
    (Finset.gcd_dvd (mem_supportSet.mpr ⟨le_rfl, h.order_pos, Nat.ne_of_gt h.lead_pos⟩))

/-- Equivalence between `0`-deep ZLRRs and Positive Linear Recurrence Relations. -/
theorem isZLRR_zero_iff_isPLRR (E : LinearRecurrence ℕ) : IsZLRR 0 E ↔ IsPLRR E :=
  ⟨IsZLRR.isPLRR_zero, isZLRR_zero_of_isPLRR⟩

/-! ### Canonical Zero Linear Recurrence Sequences -/

/-- The canonical 1-indexed `s`-deep Zero Linear Recurrence Sequence attached to `E`, returning `0`
at `0`, `n` on `1 ≤ n ≤ s + 1`, the initial-range branch on `s + 2 ≤ n ≤ E.order`, and the main
recurrence `∑ i ∈ Finset.Icc 1 E.order, c_i * G (n - i)` for `E.order < n`. -/
def zlrsSeq (s : ℕ) (E : LinearRecurrence ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ s + 1 then n + 1
    else if n + 1 ≤ E.order then
      if paperCoeff E (s + 1) ≤ s then n + 1
      else
        (∑ i ∈ (Finset.Ico (s + 1) (n + 1)).attach,
          paperCoeff E i.1 * zlrsSeq s E (n + 1 - i.1)) + 1
    else
      ∑ i ∈ (Finset.Icc 1 E.order).attach,
        paperCoeff E i.1 * zlrsSeq s E (n + 1 - i.1)
decreasing_by
  · have hi : s + 1 ≤ i.1 := (Finset.mem_Ico.mp i.2).1; omega
  · have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1; omega

/-- `zlrsSeq s E 0 = 0`. -/
@[simp, grind =]
theorem zlrsSeq_zero (s : ℕ) (E : LinearRecurrence ℕ) : zlrsSeq s E 0 = 0 := by simp [zlrsSeq]

/-- `zlrsSeq s E 1 = 1`. -/
@[simp, grind =]
theorem zlrsSeq_one (s : ℕ) (E : LinearRecurrence ℕ) : zlrsSeq s E 1 = 1 := by simp [zlrsSeq]

/-- Step specification of `zlrsSeq` at `n + 1`. -/
theorem zlrsSeq_succ (s : ℕ) (E : LinearRecurrence ℕ) (n : ℕ) :
    zlrsSeq s E (n + 1) =
      if n + 1 ≤ s + 1 then n + 1
      else if n + 1 ≤ E.order then
        if paperCoeff E (s + 1) ≤ s then n + 1
        else (∑ i ∈ Finset.Ico (s + 1) (n + 1), paperCoeff E i * zlrsSeq s E (n + 1 - i)) + 1
      else ∑ i ∈ Finset.Icc 1 E.order, paperCoeff E i * zlrsSeq s E (n + 1 - i) := by
  rw [zlrsSeq]
  split_ifs
  · rfl
  · rfl
  · exact congrArg (· + 1) (Finset.sum_attach (Finset.Ico (s + 1) (n + 1))
      (fun i ↦ paperCoeff E i * zlrsSeq s E (n + 1 - i)))
  · exact Finset.sum_attach (Finset.Icc 1 E.order)
      (fun i ↦ paperCoeff E i * zlrsSeq s E (n + 1 - i))

/-- Small-index normalization `zlrsSeq s E n = n` for `1 ≤ n ≤ s + 1`. -/
theorem zlrsSeq_of_le_succ {s : ℕ} {E : LinearRecurrence ℕ} {n : ℕ} (hn1 : 1 ≤ n)
    (hns : n ≤ s + 1) : zlrsSeq s E n = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  simp [zlrsSeq_succ, hns]

/-- Initial-range formula for `zlrsSeq s E n` when `s + 2 ≤ n ≤ E.order`. -/
theorem zlrsSeq_of_mid {s : ℕ} {E : LinearRecurrence ℕ} {n : ℕ} (hns : s + 2 ≤ n)
    (hnL : n ≤ E.order) :
    zlrsSeq s E n =
      if paperCoeff E (s + 1) ≤ s then n
      else (∑ i ∈ Finset.Ico (s + 1) n, paperCoeff E i * zlrsSeq s E (n - i)) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simp [zlrsSeq_succ, show ¬ (m + 1 ≤ s + 1) by omega, hnL]

/-- Main recurrence for `zlrsSeq s E n` when `s + 2 ≤ n` and `E.order < n`. -/
theorem zlrsSeq_of_order_lt {s : ℕ} {E : LinearRecurrence ℕ} {n : ℕ} (hns : s + 2 ≤ n)
    (hnL : E.order < n) :
    zlrsSeq s E n = ∑ i ∈ Finset.Icc 1 E.order, paperCoeff E i * zlrsSeq s E (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simp [zlrsSeq_succ, show ¬ (m + 1 ≤ s + 1) by omega, not_le.mpr hnL]

/-- Predicate asserting that a 1-indexed sequence `G : ℕ → ℕ` is an `s`-deep Zero Linear
Recurrence Sequence for `E`: `G n = n` for `1 ≤ n ≤ s + 1`, `G` satisfies the `s`-deep initial
condition on `s + 2 ≤ n ≤ E.order`, and `fun n ↦ G (n + 1)` solves `E`. -/
class IsZLRS (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) : Prop where
  /-- Initial normalization `G n = n` for `1 ≤ n ≤ s + 1`. -/
  init_small : ∀ n, 1 ≤ n → n ≤ s + 1 → G n = n
  /-- Initial-range rule on `s + 2 ≤ n ≤ E.order`. -/
  init_mid : ∀ n, s + 2 ≤ n → n ≤ E.order →
    G n =
      if paperCoeff E (s + 1) ≤ s then n
      else (∑ i ∈ Finset.Ico (s + 1) n, paperCoeff E i * G (n - i)) + 1
  /-- Shifted sequence solves `E`. -/
  isSolution : E.IsSolution (fun n ↦ G (n + 1))

/-- Characterization of `IsZLRS s E G`. -/
theorem isZLRS_iff (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) :
    IsZLRS s E G ↔
      (∀ n, 1 ≤ n → n ≤ s + 1 → G n = n) ∧
        (∀ n, s + 2 ≤ n → n ≤ E.order →
          G n =
            if paperCoeff E (s + 1) ≤ s then n
            else (∑ i ∈ Finset.Ico (s + 1) n, paperCoeff E i * G (n - i)) + 1) ∧
        E.IsSolution (fun n ↦ G (n + 1)) :=
  ⟨fun h ↦ ⟨h.init_small, h.init_mid, h.isSolution⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any sequence satisfying `IsZLRS s E G` forces `0 < E.order`. -/
theorem IsZLRS.order_pos {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G) :
    0 < E.order := by
  by_contra h0
  have hord : E.order = 0 := by omega
  have hsol := hG.isSolution 0
  simp only [hord, Nat.zero_add] at hsol
  rw [Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hord ▸ i)] at hsol
  have := hG.init_small 1 le_rfl (by omega); omega

/-- Whenever `s + 1 ≤ E.order`, `zlrsSeq s E` satisfies `IsZLRS s E (zlrsSeq s E)`. -/
theorem zlrsSeq_isZLRS {s : ℕ} {E : LinearRecurrence ℕ} (hsL : s + 1 ≤ E.order) :
    IsZLRS s E (zlrsSeq s E) :=
  ⟨fun _ hn1 hns ↦ zlrsSeq_of_le_succ hn1 hns, fun _ hns hnL ↦ zlrsSeq_of_mid hns hnL,
    (isSolution_iff_sum_paperCoeff E _).mpr fun _ ↦ zlrsSeq_of_order_lt (by omega) (by omega)⟩

/-- Canonical `IsZLRS` instance for `zlrsSeq s E` whenever `IsZLRR s E`. -/
instance instIsZLRS_zlrsSeq (s : ℕ) (E : LinearRecurrence ℕ) [IsZLRR s E] :
    IsZLRS s E (zlrsSeq s E) :=
  zlrsSeq_isZLRS IsZLRR.succ_le_order

/-- Direct recurrence relation for `IsZLRS s E G` whenever `E.order < n`. -/
theorem IsZLRS.eq_rec_of_order_lt {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) {n : ℕ} (hnL : E.order < n) :
    G n = ∑ i ∈ Finset.Icc 1 E.order, paperCoeff E i * G (n - i) := by
  have hsol := (isSolution_iff_sum_paperCoeff E G).mp hG.isSolution (n - E.order - 1)
  rwa [show n - E.order - 1 + E.order + 1 = n by omega] at hsol

/-- Uniqueness of the 1-indexed ZLRS: any `G` satisfying `IsZLRS s E G` agrees with `zlrsSeq s E`
on all `n ≥ 1`. -/
theorem IsZLRS.eq_zlrsSeq {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G) :
    ∀ n, 1 ≤ n → G n = zlrsSeq s E n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n ≤ s + 1 ∨ (s + 2 ≤ n ∧ n ≤ E.order) ∨ (s + 2 ≤ n ∧ E.order < n)) with
      hsmall | ⟨hns, hnL⟩ | ⟨hns, hnL⟩
    · rw [hG.init_small n hn hsmall, zlrsSeq_of_le_succ hn hsmall]
    · rw [hG.init_mid n hns hnL, zlrsSeq_of_mid hns hnL]
      split_ifs
      · rfl
      · refine congrArg (· + 1) (Finset.sum_congr rfl fun i hi ↦ ?_)
        rw [Finset.mem_Ico] at hi; rw [ih (n - i) (by omega) (by omega)]
    · rw [hG.eq_rec_of_order_lt hnL, zlrsSeq_of_order_lt hns hnL]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [ih (n - i) (by omega) (by omega)]

/-- Any two sequences satisfying `IsZLRS s E` agree on all `n ≥ 1`. -/
theorem IsZLRS.eq_on {s : ℕ} {E : LinearRecurrence ℕ} {G₁ G₂ : ℕ → ℕ} (h1 : IsZLRS s E G₁)
    (h2 : IsZLRS s E G₂) {n : ℕ} (hn : 1 ≤ n) : G₁ n = G₂ n := by
  rw [h1.eq_zlrsSeq n hn, h2.eq_zlrsSeq n hn]

/-- When `paperCoeff E (s + 1) ≤ s`, `G n = n` on the entire initial range `1 ≤ n ≤ E.order`. -/
theorem IsZLRS.eq_self_of_le_order {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) (hc : paperCoeff E (s + 1) ≤ s) {n : ℕ} (hn1 : 1 ≤ n)
    (hnL : n ≤ E.order) : G n = n := by
  rcases (by omega : n ≤ s + 1 ∨ s + 2 ≤ n) with hsmall | hmid
  · exact hG.init_small n hn1 hsmall
  · simp [hG.init_mid n hmid hnL, hc]

/-- At `s = 0` with `0 < paperCoeff E 1`, every `IsZLRS 0 E G` is a PLRS (`IsPLRS E G`). -/
theorem IsZLRS.isPLRS_zero {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS 0 E G)
    (hc1 : 0 < paperCoeff E 1) : IsPLRS E G := by
  refine ⟨hG.init_small 1 le_rfl (by omega), fun n hn1 hnL ↦ ?_, hG.isSolution⟩
  have hmid := hG.init_mid (n + 1) (by omega) (by omega)
  simp only [Nat.zero_add, show ¬ (paperCoeff E 1 ≤ 0) by omega, ↓reduceIte] at hmid
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext i; simp
  rw [hmid, hico]

/-- At `s = 0` with `0 < paperCoeff E 1`, `zlrsSeq 0 E` agrees everywhere with `plrsSeq E`. -/
theorem zlrsSeq_zero_eq_plrsSeq {E : LinearRecurrence ℕ} (hc1 : 0 < paperCoeff E 1) (n : ℕ) :
    zlrsSeq 0 E n = plrsSeq E n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ E.order) ∨ (2 ≤ n ∧ E.order < n)) with
      rfl | rfl | ⟨hn2, hnL⟩ | ⟨hn2, hnL⟩
    · simp
    · simp
    · rw [zlrsSeq_of_mid (by omega) hnL, plrsSeq_of_two_le_of_le E hn2 hnL]
      simp only [Nat.zero_add, show ¬ (paperCoeff E 1 ≤ 0) by omega, ↓reduceIte]
      refine congrArg (· + 1) (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [Finset.mem_Ico] at hi; rw [ih (n - i) (by omega)]
    · rw [zlrsSeq_of_order_lt (by omega) hnL, plrsSeq_of_order_lt E hn2 hnL]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [ih (n - i) (by omega)]

/-- Positivity of an `s`-deep ZLRS: `0 < G n` for every `n ≥ 1`. -/
theorem IsZLRS.pos {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] : ∀ n, 1 ≤ n → 0 < G n := by
  have hcL : 0 < paperCoeff E E.order := IsZLRR.last_pos s
  have hord : 0 < E.order := IsZLRR.order_pos s
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n ≤ s + 1 ∨ (s + 2 ≤ n ∧ n ≤ E.order) ∨ E.order < n) with
      hsmall | ⟨hns, hnL⟩ | hnL
    · rw [hG.init_small n hn hsmall]; exact hn
    · rw [hG.init_mid n hns hnL]; split_ifs <;> omega
    · rw [hG.eq_rec_of_order_lt hnL]
      exact lt_of_lt_of_le (Nat.mul_pos hcL (ih (n - E.order) (by omega) (by omega)))
        (Finset.single_le_sum (f := fun k ↦ paperCoeff E k * G (n - k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hord, le_rfl⟩))

/-- Every term `G n` (`1 ≤ n`) of an `s`-deep ZLRS is at least `1`. -/
theorem IsZLRS.one_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] {n : ℕ} (hn : 1 ≤ n) : 1 ≤ G n :=
  hG.pos n hn

/-! ### Growth, Cutoff Index, and Monotonicity -/

private theorem pair_subset_Icc {s L : ℕ} (hs2L : s + 2 ≤ L) :
    ({s + 1, L} : Finset ℕ) ⊆ Finset.Icc 1 L := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem two_pow_le_of_mul_order_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) [IsZLRR s E] (hs : 1 ≤ s) (k : ℕ) :
    ∀ n, k * E.order + 1 ≤ n → 2 ^ k ≤ G n := by
  have hs2L : s + 2 ≤ E.order := IsZLRR.add_two_le_order hs
  have hcs1 : 1 ≤ paperCoeff E (s + 1) := IsZLRR.lead_pos
  have hcL : 1 ≤ paperCoeff E E.order := IsZLRR.last_pos s
  induction k with
  | zero => intro n hn; simpa using hG.one_le (by omega : 1 ≤ n)
  | succ k ih =>
    intro n hn
    have hk_mul : (k + 1) * E.order = k * E.order + E.order := by rw [Nat.add_mul, one_mul]
    have hsum := Finset.sum_le_sum_of_subset
      (f := fun i ↦ paperCoeff E i * G (n - i)) (pair_subset_Icc hs2L)
    rw [Finset.sum_pair (by omega : s + 1 ≠ E.order), ← hG.eq_rec_of_order_lt (by omega)] at hsum
    have := Nat.le_mul_of_pos_left (G (n - (s + 1))) hcs1
    have := Nat.le_mul_of_pos_left (G (n - E.order)) hcL
    have := ih (n - (s + 1)) (by omega)
    have := ih (n - E.order) (by omega)
    rw [pow_succ']; omega

/-- Exponential lower bound `2 ^ k ≤ G (k * E.order + 1)` when `1 ≤ s`. -/
theorem IsZLRS.two_pow_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs : 1 ≤ s) (k : ℕ) : 2 ^ k ≤ G (k * E.order + 1) :=
  two_pow_le_of_mul_order_le hG hs k (k * E.order + 1) le_rfl

/-- Unboundedness of an `s`-deep ZLRS under `1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsZLRS.unbounded {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hdeg : 1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) :
    ∀ N : ℕ, ∃ k, 1 ≤ k ∧ N < G k := by
  intro N
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let _ : IsPLRR E := (inferInstance : IsZLRR 0 E).isPLRR_zero
    have hPLRS : IsPLRS E G := hG.isPLRS_zero IsZLRR.lead_pos
    exact ⟨N + 1, Nat.succ_pos N,
      lt_of_lt_of_le (Nat.lt_succ_self N) (hPLRS.self_le (by omega) (N + 1) (Nat.succ_pos N))⟩
  · exact ⟨N * E.order + 1, by omega, lt_of_lt_of_le Nat.lt_two_pow_self (hG.two_pow_le hs N)⟩

/-- For a sequence `G : ℕ → ℕ` and bound `N : ℕ`, `firstGtIndex G N` is `k₀ - 1` where `k₀ ≥ 1`
is the smallest positive index with `N < G k₀` (and `0` if no such index exists). -/
noncomputable def firstGtIndex (G : ℕ → ℕ) (N : ℕ) : ℕ :=
  sInf {k | 1 ≤ k ∧ N < G k} - 1

/-- Definitional specification of `firstGtIndex`. -/
theorem firstGtIndex_def (G : ℕ → ℕ) (N : ℕ) :
    firstGtIndex G N = sInf {k | 1 ≤ k ∧ N < G k} - 1 := by rfl

/-- For every `j` with `1 ≤ j ≤ firstGtIndex G N`, `G j ≤ N`. -/
theorem le_of_le_firstGtIndex (G : ℕ → ℕ) (N : ℕ) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ firstGtIndex G N) : G j ≤ N := by
  by_contra hlt
  have hmem : j ∈ {k | 1 ≤ k ∧ N < G k} := ⟨hj1, by omega⟩
  have hle : sInf {k | 1 ≤ k ∧ N < G k} ≤ j := Nat.sInf_le hmem
  have hge : 1 ≤ sInf {k | 1 ≤ k ∧ N < G k} := (Nat.sInf_mem ⟨j, hmem⟩).1
  rw [firstGtIndex_def] at hj; omega

/-- Whenever `∃ k, 1 ≤ k ∧ N < G k`, `N < G (firstGtIndex G N + 1)`. -/
theorem lt_succ_firstGtIndex {G : ℕ → ℕ} {N : ℕ} (hex : ∃ k, 1 ≤ k ∧ N < G k) :
    N < G (firstGtIndex G N + 1) := by
  have hmem := Nat.sInf_mem (s := {k | 1 ≤ k ∧ N < G k}) hex
  rw [firstGtIndex_def, Nat.sub_add_cancel hmem.1]
  exact hmem.2

/-- If `G 1 ≤ N` and `∃ k, 1 ≤ k ∧ N < G k`, then `1 ≤ firstGtIndex G N`. -/
theorem one_le_firstGtIndex {G : ℕ → ℕ} {N : ℕ} (hex : ∃ k, 1 ≤ k ∧ N < G k)
    (h1 : G 1 ≤ N) : 1 ≤ firstGtIndex G N := by
  have hmem := Nat.sInf_mem (s := {k | 1 ≤ k ∧ N < G k}) hex
  have hne : sInf {k | 1 ≤ k ∧ N < G k} ≠ 1 := fun h ↦ by have := hmem.2; rw [h] at this; omega
  rw [firstGtIndex_def]; have := hmem.1; omega

/-- If all initial terms `G 1, ..., G E.order` are at most `N` and `∃ k, 1 ≤ k ∧ N < G k`, then
`E.order ≤ firstGtIndex G N`. -/
theorem order_le_firstGtIndex_of_forall_le (E : LinearRecurrence ℕ) {G : ℕ → ℕ} {N : ℕ}
    (hex : ∃ k, 1 ≤ k ∧ N < G k) (hle : ∀ j, 1 ≤ j → j ≤ E.order → G j ≤ N) :
    E.order ≤ firstGtIndex G N := by
  have hmem := Nat.sInf_mem (s := {k | 1 ≤ k ∧ N < G k}) hex
  have : E.order < sInf {k | 1 ≤ k ∧ N < G k} := by
    by_contra hle'; have := hle _ hmem.1 (by omega); have := hmem.2; omega
  rw [firstGtIndex_def]; omega

/-- One-step strict monotonicity `G n < G (n + 1)` (`1 ≤ n`) for an `s`-deep ZLRS satisfying
`s < paperCoeff E (s + 1)` and `1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsZLRS.lt_succ {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs_lt : s < paperCoeff E (s + 1))
    (hdeg : 1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : ∀ n, 1 ≤ n → G n < G (n + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let _ : IsPLRR E := (inferInstance : IsZLRR 0 E).isPLRR_zero
    exact (hG.isPLRS_zero IsZLRR.lead_pos).lt_succ (by omega)
  · have hs2L : s + 2 ≤ E.order := IsZLRR.add_two_le_order hs
    have hcs1 : 0 < paperCoeff E (s + 1) := IsZLRR.lead_pos
    have hcL : 0 < paperCoeff E E.order := IsZLRR.last_pos s
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hico_lt : s + 2 ≤ n →
          ∑ i ∈ Finset.Ico (s + 1) n, paperCoeff E i * G (n - i) <
            ∑ i ∈ Finset.Ico (s + 1) n, paperCoeff E i * G (n + 1 - i) := fun hns ↦ by
        refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨s + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
        · rw [Finset.mem_Ico] at hi
          rw [← show n - i + 1 = n + 1 - i by omega]
          exact Nat.mul_le_mul_left _ (ih (n - i) (by omega) (by omega)).le
        · rw [← show n - (s + 1) + 1 = n + 1 - (s + 1) by omega]
          exact Nat.mul_lt_mul_of_pos_left (ih (n - (s + 1)) (by omega) (by omega)) hcs1
      rcases (by omega : n ≤ s ∨ n = s + 1 ∨ (s + 2 ≤ n ∧ n < E.order) ∨
          n = E.order ∨ E.order < n) with
        hsmall | rfl | ⟨hns, hnL⟩ | rfl | hnL
      · rw [hG.init_small n hn (by omega), hG.init_small (n + 1) (by omega) (by omega)]
        exact Nat.lt_succ_self n
      · rw [hG.init_small (s + 1) (by omega) le_rfl, hG.init_mid (s + 2) le_rfl hs2L]
        simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte,
          Nat.Ico_succ_singleton, Finset.sum_singleton, show s + 2 - (s + 1) = 1 by omega,
          hG.init_small 1 le_rfl (by omega), mul_one]; omega
      · rw [hG.init_mid n hns (by omega), hG.init_mid (n + 1) (by omega) (by omega)]
        simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte]
        have := hico_lt hns
        have := Finset.sum_le_sum_of_subset (f := fun i ↦ paperCoeff E i * G (n + 1 - i))
          (Finset.Ico_subset_Ico_right (a := s + 1) (Nat.le_add_right n 1)); omega
      · rw [hG.init_mid E.order hs2L le_rfl, hG.eq_rec_of_order_lt (by omega)]
        simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte]
        have := hico_lt hs2L
        have hIcc_eq : Finset.Icc 1 E.order = insert E.order (Finset.Ico 1 E.order) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIcc_eq, Finset.sum_insert (by simp), Nat.add_sub_cancel_left]
        have := Finset.sum_le_sum_of_subset (f := fun i ↦ paperCoeff E i * G (E.order + 1 - i))
          (Finset.Ico_subset_Ico_left (b := E.order) (by omega : 1 ≤ s + 1))
        have : 1 ≤ paperCoeff E E.order * G 1 := by
          rw [hG.init_small 1 le_rfl (by omega), mul_one]; exact hcL
        omega
      · rw [hG.eq_rec_of_order_lt hnL, hG.eq_rec_of_order_lt (by omega)]
        refine Finset.sum_lt_sum (fun i hi ↦ ?_)
          ⟨E.order, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        · rw [Finset.mem_Icc] at hi; rw [← show n - i + 1 = n + 1 - i by omega]
          exact Nat.mul_le_mul_left _ (ih (n - i) (by omega) (by omega)).le
        · rw [← show n - E.order + 1 = n + 1 - E.order by omega]
          exact Nat.mul_lt_mul_of_pos_left (ih (n - E.order) (by omega) (by omega)) hcL

/-- Strict monotonicity of an `s`-deep ZLRS on `Set.Ici 1` when `s < paperCoeff E (s + 1)` and
`1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`. -/
theorem IsZLRS.strictMonoOn {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs_lt : s < paperCoeff E (s + 1))
    (hdeg : 1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : StrictMonoOn G (Set.Ici 1) := by
  intro a ha b hb hab; clear hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp only [Set.mem_Ici] at ha
    simpa [Nat.add_assoc] using hG.lt_succ hs_lt hdeg a ha
  | succ k ih =>
    have hak : 1 ≤ a + k + 1 := by simp only [Set.mem_Ici] at ha; omega
    simpa [Nat.add_assoc] using lt_trans (ih (by omega)) (hG.lt_succ hs_lt hdeg (a + k + 1) hak)

/-- One-step weak monotonicity `G n ≤ G (n + 1)` (`1 ≤ n`) for an `s`-deep ZLRS whenever
`s ≤ paperCoeff E (s + 1)`. -/
theorem IsZLRS.le_succ {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs_le : s ≤ paperCoeff E (s + 1)) : ∀ n, 1 ≤ n → G n ≤ G (n + 1) := by
  rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · let _ : IsPLRR E := (inferInstance : IsZLRR 0 E).isPLRR_zero
      exact (hG.isPLRS_zero IsZLRR.lead_pos).le_succ
    · exact fun n hn ↦ (hG.lt_succ hs_lt (Or.inl hs) n hn).le
  · have hcs1 : 0 < paperCoeff E (s + 1) := IsZLRR.lead_pos
    have hs : 1 ≤ s := by omega
    have hs2L : s + 2 ≤ E.order := IsZLRR.add_two_le_order hs
    have hc_le : paperCoeff E (s + 1) ≤ s := hs_eq.symm.le
    have hcL : 1 ≤ paperCoeff E E.order := IsZLRR.last_pos s
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases (by omega : n < E.order ∨ n = E.order ∨ E.order < n) with hnL | rfl | hnL
      · rw [hG.eq_self_of_le_order hc_le hn (by omega),
          hG.eq_self_of_le_order hc_le (by omega) (by omega)]; omega
      · rw [hG.eq_self_of_le_order hc_le (by omega) le_rfl, hG.eq_rec_of_order_lt (by omega)]
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun i ↦ paperCoeff E i * G (E.order + 1 - i)) (pair_subset_Icc hs2L)
        rw [Finset.sum_pair (by omega : s + 1 ≠ E.order)] at hsum
        have : paperCoeff E (s + 1) * G (E.order + 1 - (s + 1)) = s * (E.order - s) := by
          rw [← hs_eq, show E.order + 1 - (s + 1) = E.order - s by omega,
            hG.eq_self_of_le_order hc_le (by omega) (by omega)]
        have : 1 ≤ paperCoeff E E.order * G (E.order + 1 - E.order) := by
          rw [Nat.add_sub_cancel_left, hG.init_small 1 le_rfl (by omega), mul_one]; exact hcL
        have : (s - 1) * 2 + (E.order - s) ≤ s * (E.order - s) := by
          calc (s - 1) * 2 + (E.order - s)
              ≤ (s - 1) * (E.order - s) + 1 * (E.order - s) := by
                rw [one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left (s - 1) (by omega)) _
            _ = s * (E.order - s) := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
        omega
      · rw [hG.eq_rec_of_order_lt hnL, hG.eq_rec_of_order_lt (by omega)]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi; rw [← show n - i + 1 = n + 1 - i by omega]
        exact Nat.mul_le_mul_left _ (ih (n - i) (by omega) (by omega))

/-- Weak monotonicity of an `s`-deep ZLRS on `Set.Ici 1` whenever `s ≤ paperCoeff E (s + 1)`. -/
theorem IsZLRS.monotoneOn {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs_le : s ≤ paperCoeff E (s + 1)) : MonotoneOn G (Set.Ici 1) := by
  intro a ha b hb hab; clear hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Set.mem_Ici] at ha
    refine le_trans (ih (by omega)) ?_
    rw [← Nat.add_assoc]
    exact hG.le_succ hs_le (a + k) (by omega)

/-! ### Legal ZLRS Decompositions and Index-Coefficient Lookup -/

/-- Inductive predicate defining **legal `s`-deep ZLRS decomposition lists** for
`E : LinearRecurrence ℕ`. A list `a : List ℕ` is legal if either `a = []` (`nil`), or `a` is a
unit basis vector `1 :: replicate k 0` (`cond1`), or `a` is a proper prefix `(c_1, ..., c_m)` with
`s < m < E.order` (`cond2`), or `a` matches `(c_1, ..., c_p)` with `s ≤ p < E.order`, has
`b < c_{p+1}` at position `p + 1`, followed by `l` zeros and a legal tail `t` (`cond3`). -/
inductive IsZLRSRep (s : ℕ) (E : LinearRecurrence ℕ) : List ℕ → Prop where
  /-- Empty decomposition representing `0`. -/
  | nil : IsZLRSRep s E []
  /-- Single sequence term `G_{k+1}`, tuple `1 :: List.replicate k 0`. -/
  | cond1 (k : ℕ) : IsZLRSRep s E (1 :: List.replicate k 0)
  /-- Proper maximal prefix `[c_1, ..., c_m]` with `s < m < E.order`. -/
  | cond2 {m : ℕ} (hsm : s < m) (hmL : m < E.order) :
      IsZLRSRep s E ((List.range m).map fun i ↦ paperCoeff E (i + 1))
  /-- Prefix `[c_1, ..., c_p] ++ b :: replicate l 0 ++ t` with `s ≤ p < E.order`,
  `b < c_{p+1}`, and legal tail `t`. -/
  | cond3 {p b l : ℕ} {t : List ℕ} (hs : s ≤ p) (hp : p < E.order)
      (hb : b < paperCoeff E (p + 1)) (ht : IsZLRSRep s E t) :
      IsZLRSRep s E
        ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ b :: List.replicate l 0 ++ t)

/-- The empty list is always a legal `s`-deep ZLRS decomposition. -/
@[simp]
theorem isZLRSRep_nil (s : ℕ) (E : LinearRecurrence ℕ) : IsZLRSRep s E [] := IsZLRSRep.nil

/-- Every unit-basis tuple `1 :: List.replicate k 0` is a legal `s`-deep ZLRS decomposition. -/
@[simp]
theorem IsZLRSRep.one_cons_replicate_zero (s : ℕ) (E : LinearRecurrence ℕ) (k : ℕ) :
    IsZLRSRep s E (1 :: List.replicate k 0) := IsZLRSRep.cond1 k

/-- Prepending `s + 1 + k` leading zeros to a legal decomposition preserves `IsZLRSRep` under
`IsZLRR s E`. -/
theorem IsZLRSRep.padZeros {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E] (k : ℕ)
    {t : List ℕ} (ht : IsZLRSRep s E t) :
    IsZLRSRep s E (List.replicate (s + 1 + k) 0 ++ t) := by
  have hcond := IsZLRSRep.cond3 (s := s) (E := E) (p := s) (b := 0) (l := k) (t := t)
    le_rfl IsZLRR.succ_le_order IsZLRR.lead_pos ht
  have hpref : (List.range s).map (fun i ↦ paperCoeff E (i + 1)) = List.replicate s 0 := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact IsZLRR.zero_prefix (i + 1) (Nat.succ_pos i) hi1
  rw [hpref] at hcond
  have h1 : List.replicate s 0 ++ (0 :: List.replicate k 0) = List.replicate (s + 1 + k) 0 := by
    rw [show (0 :: List.replicate k 0) = List.replicate 1 0 ++ List.replicate k 0 by simp,
      ← List.replicate_add, ← List.replicate_add, Nat.add_assoc]
  rwa [show List.replicate s 0 ++ 0 :: List.replicate k 0 ++ t =
    List.replicate (s + 1 + k) 0 ++ t by simpa [List.append_assoc] using congrArg (· ++ t) h1]
    at hcond

/-- Canonical 1-indexed coefficient lookup for a decomposition tuple `a`: returns the coefficient
multiplying `G k` in `evalSeq G a` (`a[a.length - k]` for `1 ≤ k ≤ a.length`, else `0`). -/
def coeffAtIndex (a : List ℕ) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ a.length then a[a.length - k] else 0

/-- Definitional specification of `coeffAtIndex`. -/
theorem coeffAtIndex_def (a : List ℕ) (k : ℕ) :
    coeffAtIndex a k = if h : 1 ≤ k ∧ k ≤ a.length then a[a.length - k] else 0 := by rfl

/-- `coeffAtIndex [] k = 0`. -/
@[simp, grind =]
theorem coeffAtIndex_nil (k : ℕ) : coeffAtIndex [] k = 0 := by
  rw [coeffAtIndex_def]
  split_ifs with h
  · simp only [List.length_nil] at h; omega
  · rfl

/-- `coeffAtIndex a 0 = 0`. -/
@[simp, grind =]
theorem coeffAtIndex_zero (a : List ℕ) : coeffAtIndex a 0 = 0 := by simp [coeffAtIndex_def]

/-- Coefficients beyond `a.length` vanish. -/
@[simp]
theorem coeffAtIndex_eq_zero_of_gt {a : List ℕ} {k : ℕ} (hk : a.length < k) :
    coeffAtIndex a k = 0 := by
  simp [coeffAtIndex_def, show ¬ (1 ≤ k ∧ k ≤ a.length) by omega]

/-- Cons formula for `coeffAtIndex`. -/
theorem coeffAtIndex_cons (x : ℕ) (xs : List ℕ) (k : ℕ) :
    coeffAtIndex (x :: xs) k = if k = xs.length + 1 then x else coeffAtIndex xs k := by
  rw [coeffAtIndex_def, coeffAtIndex_def]
  by_cases hk : k = xs.length + 1
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    split_ifs with h1 h2 h2
    · simp only [show (x :: xs).length - k = (xs.length - k) + 1 by
        simp only [List.length_cons]; omega, List.getElem_cons_succ]
    · simp only [List.length_cons] at h1 h2; omega
    · simp only [List.length_cons] at h1 h2; omega
    · rfl

/-- Concatenation formula for `coeffAtIndex`. -/
theorem coeffAtIndex_append (a b : List ℕ) (k : ℕ) :
    coeffAtIndex (a ++ b) k =
      if k ≤ b.length then coeffAtIndex b k else coeffAtIndex a (k - b.length) := by
  induction a with
  | nil =>
    simp only [List.nil_append, coeffAtIndex_nil]
    split_ifs with hk
    · rfl
    · exact coeffAtIndex_eq_zero_of_gt (by omega)
  | cons x xs ih =>
    rw [List.cons_append, coeffAtIndex_cons, coeffAtIndex_cons, ih]
    simp only [List.length_append]
    split_ifs <;> first | rfl | omega

/-- A list of zeros has zero coefficient at every index. -/
@[simp, grind =]
theorem coeffAtIndex_replicate_zero (m k : ℕ) :
    coeffAtIndex (List.replicate m 0) k = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, coeffAtIndex_cons, ih]

/-- Prepending leading zeros does not change `coeffAtIndex`. -/
@[simp, grind =]
theorem coeffAtIndex_replicate_zero_append (m : ℕ) (a : List ℕ) (k : ℕ) :
    coeffAtIndex (List.replicate m 0 ++ a) k = coeffAtIndex a k := by
  rw [coeffAtIndex_append]
  split_ifs with hk
  · rfl
  · simp [coeffAtIndex_eq_zero_of_gt (show a.length < k by omega)]

/-- Coefficient lookup on the unit-basis tuple `1 :: List.replicate m 0`. -/
@[simp, grind =]
theorem coeffAtIndex_one_cons_replicate_zero (m k : ℕ) :
    coeffAtIndex (1 :: List.replicate m 0) k = if k = m + 1 then 1 else 0 := by
  simp [coeffAtIndex_cons]

/-- Expressing `evalSeq seq a` as the 1-indexed sum over `Finset.Icc 1 a.length` with
`coeffAtIndex a`. -/
theorem evalSeq_eq_sum_coeffAtIndex (seq : ℕ → ℕ) (a : List ℕ) :
    evalSeq seq a = ∑ k ∈ Finset.Icc 1 a.length, coeffAtIndex a k * seq k := by
  rw [evalSeq_eq_sum_fin]
  refine Finset.sum_bij (fun i _ ↦ a.length - i.1)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_ ?_ ?_
  · intro i₁ _ i₂ _ heq
    have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨a.length - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro i _
    have hi := i.isLt
    have hcond : 1 ≤ a.length - i.1 ∧ a.length - i.1 ≤ a.length := by omega
    simp only [coeffAtIndex_def, hcond, and_self, ↓reduceDIte,
      show a.length - (a.length - i.1) = i.1 by omega]
    rfl

end Papers.arxiv_2001_08455
