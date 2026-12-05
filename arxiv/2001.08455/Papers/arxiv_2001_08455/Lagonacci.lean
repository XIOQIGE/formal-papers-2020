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

public import Papers.arxiv_2001_08455.Defs

/-!
# The Lagonacci Sequence and Uniqueness Analysis for $s$-Deep ZLRS Decompositions

This module formalizes the special Lagonacci sequence $Z_{n+1} = Z_{n-1} + Z_{n-2}$ (with initial
terms $1, 2, 4, 3$), existence of legal decompositions for every non-negative integer in the
Lagonacci sequence, its non-unique decompositions at $N = 10$ despite satisfying $c_{s+1} \le s$,
and the uniqueness analysis of empirical open problems on $s$-deep Zero Linear Recurrence Sequences
from Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun, *Generalizing
Zeckendorf's Theorem to Homogeneous Linear Recurrences, I* (`arXiv:2001.08455v2`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2001_08455.lagonacciRec`, `Papers.arxiv_2001_08455.lagonacciRec_lead_le`,
  `Papers.arxiv_2001_08455.lagonacciSeq`, `Papers.arxiv_2001_08455.lagonacciSeq_isSolution`,
  `Papers.arxiv_2001_08455.lagonacciSeq_values`,
  `Papers.arxiv_2001_08455.lagonacci_ten_decomp_one`,
  `Papers.arxiv_2001_08455.lagonacci_ten_decomp_two`,
  `Papers.arxiv_2001_08455.lagonacci_ten_decomp_ne`,
  `Papers.arxiv_2001_08455.exists_isZLRSRep_lagonacciSeq`.
* `Papers.arxiv_2001_08455.loss_of_uniqueness_at_succ_depth`,
  `Papers.arxiv_2001_08455.exists_nonunique_isZLRSRep_of_lt_lead`.
* `Papers.arxiv_2001_08455.twoDeepOneCRec`, `Papers.arxiv_2001_08455.isZLRR_twoDeepOneCRec`,
  `Papers.arxiv_2001_08455.twoDeepOneCRec_four_nonunique_literal`,
  `Papers.arxiv_2001_08455.IsStrictZLRSRep`,
  `Papers.arxiv_2001_08455.IsStrictZLRSRep.toIsZLRSRep`,
  `Papers.arxiv_2001_08455.twoDeepOneCRec_one_strict_nonunique`,
  `Papers.arxiv_2001_08455.twoDeepOneCRec_two_strict_nonunique`,
  `Papers.arxiv_2001_08455.not_isStrictZLRSRep_twoDeepOneCRec_four`,
  `Papers.arxiv_2001_08455.twoDeepOneCRec_strict_existsUnique`,
  `Papers.arxiv_2001_08455.twoDeepOneCRec_strict_existsUnique_of_four_le`.

## Source correspondence

* `main.tex` (`arXiv:2001.08455v2`):
  * Remark after Definition 1.5 (`main.tex:639-643`), Example 1.6 (`main.tex:645-667`),
    Section 2.1 Case 3 (`main.tex:836`), & Section 3 (`main.tex:972`) — `lagonacciRec`,
    `lagonacciRec_lead_le`, `lagonacciSeq`, `lagonacci_ten_decomp_one`,
    `lagonacci_ten_decomp_two`, `lagonacci_ten_decomp_ne`, `exists_isZLRSRep_lagonacciSeq`.
  * Conjecture 1.9 (`main.tex:678-680`) — `loss_of_uniqueness_at_succ_depth`,
    `exists_nonunique_isZLRSRep_of_lt_lead`.
  * Conjecture 1.10 (`main.tex:682-687`) & Section 1.1 (`main.tex:637-643`) — `twoDeepOneCRec`,
    `twoDeepOneCRec_four_nonunique_literal`, `IsStrictZLRSRep`,
    `twoDeepOneCRec_one_strict_nonunique`, `twoDeepOneCRec_two_strict_nonunique`,
    `not_isStrictZLRSRep_twoDeepOneCRec_four`, `twoDeepOneCRec_strict_existsUnique_of_four_le`.

## Implementation notes

Under literal Definition 1.5 (`IsZLRSRep`), sequence elements $G_m$ can simultaneously satisfy
Condition 1 and Condition 2 or Condition 3: for $1 \le s$ and $s < c_{s+1}$, $N = s + 1$ admits
two distinct decompositions (`loss_of_uniqueness_at_succ_depth`), and for
$G_{n+1} = G_{n-2} + c G_{n-3}$ with $c \ge 4$ (Conjecture 1.10), $N = 4$ admits both
`[1, 0, 0, 0]` and `[0, 0, 1, 2]` (`twoDeepOneCRec_four_nonunique_literal`). Restricting
Conditions 2 and 3 to strict open intervals $(G_m, G_{m+1})$ as described in Section 1.1
(`IsStrictZLRSRep`) excludes `[0, 0, 1, 2]` (`not_isStrictZLRSRep_twoDeepOneCRec_four`) and yields
unique decompositions for every $N \in \mathbb{N}$ whenever $c \ge 3$, and in particular $c \ge 4$
(`twoDeepOneCRec_strict_existsUnique_of_four_le`).
-/

public section

namespace Papers.arxiv_2001_08455

open PaperLib.LinearRecurrence

/-! ### The Lagonacci Recurrence, Sequence, and Legal Decompositions -/

/-- The Lagonacci recurrence relation `Z_{n+1} = Z_{n-1} + Z_{n-2}` (`s = 1, L = 3, c₂ = c₃ = 1`).
-/
def lagonacciRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 3 (fun k ↦ if k = 2 ∨ k = 3 then 1 else 0)

/-- Definitional specification of `lagonacciRec`. -/
theorem lagonacciRec_def :
    lagonacciRec = ofPaperCoeffs 3 (fun k ↦ if k = 2 ∨ k = 3 then 1 else 0) := by rfl

/-- The order of `lagonacciRec` is `3`. -/
@[simp, grind =]
theorem lagonacciRec_order : lagonacciRec.order = 3 := by simp [lagonacciRec_def]

/-- Paper-indexed coefficients of `lagonacciRec`. -/
@[simp, grind =]
theorem paperCoeff_lagonacciRec (k : ℕ) :
    paperCoeff lagonacciRec k = if k = 2 ∨ k = 3 then 1 else 0 := by
  rw [lagonacciRec_def, paperCoeff_ofPaperCoeffs]; split_ifs <;> omega

/-- `lagonacciRec` is a `1`-deep Zero Linear Recurrence Relation. -/
instance instIsZLRR_lagonacciRec : IsZLRR 1 lagonacciRec := by
  rw [lagonacciRec_def]
  exact isZLRR_ofPaperCoeffs (by decide) (fun i hi1 hi2 ↦ by simp [show i = 1 by omega])
    (by decide) (by decide) (by decide)

/-- The leading active coefficient `c₂` of `lagonacciRec` satisfies `c_{1+1} ≤ 1`. -/
theorem lagonacciRec_lead_le : paperCoeff lagonacciRec (1 + 1) ≤ 1 := by simp

/-- The special Lagonacci sequence `1, 2, 4, 3, 6, 7, 9, 13, 16, ...` with initial values
`Z₁ = 1, Z₂ = 2, Z₃ = 4, Z₄ = 3` and recurrence `Z_{n+1} = Z_{n-1} + Z_{n-2}` for `n ≥ 4`. -/
def lagonacciSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | n + 5 => lagonacciSeq (n + 3) + lagonacciSeq (n + 2)

/-- `lagonacciSeq 0 = 0`. -/
@[simp, grind =] theorem lagonacciSeq_zero : lagonacciSeq 0 = 0 := by rfl

/-- `lagonacciSeq 1 = 1`. -/
@[simp, grind =] theorem lagonacciSeq_one : lagonacciSeq 1 = 1 := by rfl

/-- `lagonacciSeq 2 = 2`. -/
@[simp, grind =] theorem lagonacciSeq_two : lagonacciSeq 2 = 2 := by rfl

/-- `lagonacciSeq 3 = 4`. -/
@[simp, grind =] theorem lagonacciSeq_three : lagonacciSeq 3 = 4 := by rfl

/-- `lagonacciSeq 4 = 3`. -/
@[simp, grind =] theorem lagonacciSeq_four : lagonacciSeq 4 = 3 := by rfl

/-- Recurrence step for `lagonacciSeq` at index `n + 5`. -/
theorem lagonacciSeq_add_five (n : ℕ) :
    lagonacciSeq (n + 5) = lagonacciSeq (n + 3) + lagonacciSeq (n + 2) := by rfl

/-- The shifted Lagonacci sequence `fun n ↦ lagonacciSeq (n + 1)` solves `lagonacciRec`. -/
theorem lagonacciSeq_isSolution : lagonacciRec.IsSolution (fun n ↦ lagonacciSeq (n + 1)) := by
  refine (isSolution_iff_sum_paperCoeff lagonacciRec _).mpr fun n ↦ ?_
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [lagonacciRec_order, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [paperCoeff_lagonacciRec, zero_mul, zero_add, one_mul, ↓reduceIte, or_true, true_or,
    OfNat.one_ne_ofNat, or_self]
  cases n with
  | zero => simp
  | succ m => simpa [Nat.add_assoc] using lagonacciSeq_add_five m

/-- The first nine positive terms of `lagonacciSeq` are `[1, 2, 4, 3, 6, 7, 9, 13, 16]`. -/
theorem lagonacciSeq_values :
    (List.range 9).map (fun i ↦ lagonacciSeq (i + 1)) = [1, 2, 4, 3, 6, 7, 9, 13, 16] := by
  decide

private theorem map_range_lagonacci :
    (List.range 2).map (fun i ↦ paperCoeff lagonacciRec (i + 1)) = [0, 1] := by
  simp [List.range_succ]

/-- First legal decomposition of `10` in `lagonacciSeq`: `Z_6 + Z_4 = 7 + 3 = 10`
(`[0, 1, 0, 1, 0, 0, 0]`). -/
theorem lagonacci_ten_decomp_one :
    IsZLRSRep 1 lagonacciRec [0, 1, 0, 1, 0, 0, 0] ∧
      evalSeq lagonacciSeq [0, 1, 0, 1, 0, 0, 0] = 10 := by
  refine ⟨?_, by simp [evalSeq_cons, evalSeq_nil, lagonacciSeq_add_five]⟩
  have hcond := IsZLRSRep.cond3 (s := 1) (E := lagonacciRec) (p := 2) (b := 0) (l := 0)
    (t := [1, 0, 0, 0]) (by omega) (by simp) (by simp) (IsZLRSRep.cond1 3)
  rw [map_range_lagonacci] at hcond; simpa using hcond

/-- Second legal decomposition of `10` in `lagonacciSeq`: `Z_5 + Z_3 = 6 + 4 = 10`
(`[0, 1, 0, 1, 0, 0]`). -/
theorem lagonacci_ten_decomp_two :
    IsZLRSRep 1 lagonacciRec [0, 1, 0, 1, 0, 0] ∧
      evalSeq lagonacciSeq [0, 1, 0, 1, 0, 0] = 10 := by
  refine ⟨?_, by simp [evalSeq_cons, evalSeq_nil, lagonacciSeq_add_five]⟩
  have hcond := IsZLRSRep.cond3 (s := 1) (E := lagonacciRec) (p := 2) (b := 0) (l := 0)
    (t := [1, 0, 0]) (by omega) (by simp) (by simp) (IsZLRSRep.cond1 2)
  rw [map_range_lagonacci] at hcond; simpa using hcond

/-- The two legal decompositions `[0, 1, 0, 1, 0, 0, 0]` and `[0, 1, 0, 1, 0, 0]` of `10` in
`lagonacciSeq` have distinct index-coefficient functions `coeffAtIndex`. -/
theorem lagonacci_ten_decomp_ne :
    coeffAtIndex [0, 1, 0, 1, 0, 0, 0] ≠ coeffAtIndex [0, 1, 0, 1, 0, 0] := by
  intro h; have h6 := congrArg (fun f ↦ f 6) h; simp [coeffAtIndex_cons] at h6

private theorem lagonacciSeq_pos : ∀ n, 1 ≤ n → 0 < lagonacciSeq n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
      rfl | rfl | rfl | rfl | hn5 <;> try simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn5
    rw [lagonacciSeq_add_five]; have := ih (m + 3) (by omega) (by omega); omega

/-- `lagonacciSeq` is strictly increasing from index `4` onward (`Z_n < Z_{n+1}` for `n ≥ 4`). -/
theorem lagonacciSeq_lt_succ_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    lagonacciSeq n < lagonacciSeq (n + 1) := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
  · simp [lagonacciSeq_add_five]
  · simp [lagonacciSeq_add_five]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn6
    rw [show m + 6 + 1 = m + 7 by omega]
    have h6 : lagonacciSeq (m + 6) = lagonacciSeq (m + 4) + lagonacciSeq (m + 3) := by
      simpa [Nat.add_assoc] using lagonacciSeq_add_five (m + 1)
    have h7 : lagonacciSeq (m + 7) = lagonacciSeq (m + 5) + lagonacciSeq (m + 4) := by
      simpa [Nat.add_assoc] using lagonacciSeq_add_five (m + 2)
    have := lagonacciSeq_add_five m; have := lagonacciSeq_pos (m + 2) (by omega); omega

private theorem lt_lagonacciSeq_of_five_le : ∀ k, 5 ≤ k → k < lagonacciSeq k := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => simp [lagonacciSeq_add_five]
  | succ d ih =>
    rw [show d + 1 + 5 = d + 5 + 1 by omega]
    have := lagonacciSeq_lt_succ_of_four_le (n := d + 5) (by omega); have := ih (by omega); omega

private theorem lagonacciSeq_le_seven_of_le_six (j : ℕ) (hj : j ≤ 6) : lagonacciSeq j ≤ 7 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lagonacciSeq_add_five]

private theorem lagonacci_small_bound {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) {N : ℕ}
    (hNk : N < lagonacciSeq k) :
    (1 ≤ N → 2 ≤ k) ∧ (2 ≤ N → 4 ≤ k) ∧ (3 ≤ N → 5 ≤ k) ∧ (6 ≤ N → 6 ≤ k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra!; rw [show k = 1 by omega] at hNk; simp at hNk; omega
  · by_contra!; rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> simp at hNk <;> omega
  · by_contra!
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 4) with rfl | rfl | rfl <;> simp at hNk <;> omega
  · by_contra!
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;>
      simp [lagonacciSeq_add_five] at hNk <;> omega

private theorem exists_isZLRSRep_lagonacciSeq_of_lt :
    ∀ N k : ℕ, 1 ≤ k → k ≠ 3 → N < lagonacciSeq k →
      ∃ a : List ℕ, IsZLRSRep 1 lagonacciRec a ∧ evalSeq lagonacciSeq a = N ∧ a.length ≤ k - 1 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro k hk1 hk3 hNk
    have ⟨hb1, hb2, hb3, hb6⟩ := lagonacci_small_bound hk1 hk3 hNk
    rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ 7 ≤ N) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hN7
    · exact ⟨[], IsZLRSRep.nil, by simp, by simp⟩
    · exact ⟨[1], IsZLRSRep.cond1 0, by simp [evalSeq_cons, evalSeq_nil],
        by have := hb1 le_rfl; simp; omega⟩
    · exact ⟨[1, 0], IsZLRSRep.cond1 1, by simp [evalSeq_cons, evalSeq_nil],
        by have := hb2 le_rfl; simp; omega⟩
    · exact ⟨[1, 0, 0, 0], IsZLRSRep.cond1 3, by simp [evalSeq_cons, evalSeq_nil],
        by have := hb3 le_rfl; simp; omega⟩
    · exact ⟨[1, 0, 0], IsZLRSRep.cond1 2, by simp [evalSeq_cons, evalSeq_nil],
        by have := hb3 (by omega); simp; omega⟩
    · have hcond := IsZLRSRep.cond3 (s := 1) (E := lagonacciRec) (p := 2) (b := 0) (l := 0)
        (t := [1]) (by omega) (by simp) (by simp) (IsZLRSRep.cond1 0)
      rw [map_range_lagonacci] at hcond
      exact ⟨[0, 1, 0, 1], by simpa using hcond, by simp [evalSeq_cons, evalSeq_nil],
        by have := hb3 (by omega); simp; omega⟩
    · exact ⟨[1, 0, 0, 0, 0], IsZLRSRep.cond1 4,
        by simp [evalSeq_cons, evalSeq_nil, lagonacciSeq_add_five],
        by have := hb6 le_rfl; simp; omega⟩
    · have hex : ∃ j, 1 ≤ j ∧ N < lagonacciSeq j := ⟨k, hk1, hNk⟩
      set t := firstGtIndex lagonacciSeq N
      have ht6 : 6 ≤ t := by
        have hmem := Nat.sInf_mem (s := {j | 1 ≤ j ∧ N < lagonacciSeq j}) hex
        have hgt6 : 6 < sInf {j | 1 ≤ j ∧ N < lagonacciSeq j} := by
          by_contra hle
          have := lagonacciSeq_le_seven_of_le_six (sInf {j | 1 ≤ j ∧ N < lagonacciSeq j}) (by omega)
          have := hmem.2; omega
        rw [show t = sInf {j | 1 ≤ j ∧ N < lagonacciSeq j} - 1 from firstGtIndex_def _ _]; omega
      have htk : t + 1 ≤ k := by
        by_contra hgt; have := le_of_le_firstGtIndex lagonacciSeq N hk1 (by omega : k ≤ t); omega
      have ht_le : lagonacciSeq t ≤ N := le_of_le_firstGtIndex lagonacciSeq N (by omega) le_rfl
      have ht_lt : N < lagonacciSeq (t + 1) := lt_succ_firstGtIndex hex
      rcases eq_or_lt_of_le ht_le with heq_t | hlt_t
      · refine ⟨1 :: List.replicate (t - 1) 0, IsZLRSRep.cond1 (t - 1), ?_, by simp; omega⟩
        rw [evalSeq_one_cons_replicate_zero, Nat.sub_add_cancel (by omega), heq_t]
      · have ht_rec : lagonacciSeq (t + 1) = lagonacciSeq (t - 1) + lagonacciSeq (t - 2) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ht6
          rw [hm]; simpa [Nat.add_assoc] using lagonacciSeq_add_five (m + 2)
        have htm1_le : lagonacciSeq (t - 1) ≤ N :=
          le_of_le_firstGtIndex lagonacciSeq N (by omega) (by omega)
        have htm1_pos : 0 < lagonacciSeq (t - 1) := lagonacciSeq_pos (t - 1) (by omega)
        set r := N - lagonacciSeq (t - 1)
        obtain ⟨u, hu_rep, hu_eval, hu_len⟩ :=
          ih r (by omega) (t - 2) (by omega) (by omega) (by omega)
        set l := t - 3 - u.length
        refine ⟨(List.range 2).map (fun i ↦ paperCoeff lagonacciRec (i + 1)) ++
            0 :: List.replicate l 0 ++ u,
          IsZLRSRep.cond3 (by omega) (by simp) (by simp) hu_rep, ?_, by simp; omega⟩
        rw [map_range_lagonacci]
        simp only [List.cons_append, List.nil_append, evalSeq_cons, zero_mul, zero_add, one_mul,
          evalSeq_replicate_zero_append, List.length_cons, List.length_append,
          List.length_replicate, hu_eval, show l + u.length + 1 + 1 = t - 1 by omega]
        omega

/-- Every non-negative integer `N` admits a legal `1`-deep decomposition in the Lagonacci sequence
`lagonacciSeq`. -/
theorem exists_isZLRSRep_lagonacciSeq (N : ℕ) :
    ∃ a : List ℕ, IsZLRSRep 1 lagonacciRec a ∧ evalSeq lagonacciSeq a = N := by
  have hlt : N < lagonacciSeq (N + 5) :=
    lt_of_le_of_lt (by omega : N ≤ N + 5) (lt_lagonacciSeq_of_five_le (N + 5) (by omega))
  obtain ⟨a, ha, heval, _⟩ :=
    exists_isZLRSRep_lagonacciSeq_of_lt N (N + 5) (by omega) (by omega) hlt
  exact ⟨a, ha, heval⟩

/-! ### Uniqueness Analysis: Loss of Uniqueness at `N = s + 1` for `1 ≤ s` -/

/-- For every `s ≥ 1` and every `s`-deep ZLRS with `s < paperCoeff E (s + 1)`, at `N = s + 1`
both `1 :: List.replicate s 0` and `List.replicate s 0 ++ [s + 1]` satisfy `IsZLRSRep s E`,
have length `s + 1`, evaluate to `s + 1`, and have distinct `coeffAtIndex`. -/
theorem loss_of_uniqueness_at_succ_depth {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs : 1 ≤ s) (hs1 : s < paperCoeff E (s + 1)) :
    IsZLRSRep s E (1 :: List.replicate s 0) ∧
      IsZLRSRep s E (List.replicate s 0 ++ [s + 1]) ∧
      (1 :: List.replicate s 0).length = s + 1 ∧
      (List.replicate s 0 ++ [s + 1]).length = s + 1 ∧
      evalSeq G (1 :: List.replicate s 0) = s + 1 ∧
      evalSeq G (List.replicate s 0 ++ [s + 1]) = s + 1 ∧
      coeffAtIndex (1 :: List.replicate s 0) ≠ coeffAtIndex (List.replicate s 0 ++ [s + 1]) := by
  have hpref : (List.range s).map (fun i ↦ paperCoeff E (i + 1)) = List.replicate s 0 := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact IsZLRR.zero_prefix (i + 1) (Nat.succ_pos i) hi1
  have hd2 : IsZLRSRep s E (List.replicate s 0 ++ [s + 1]) := by
    rcases lt_or_eq_of_le (by omega : s + 1 ≤ paperCoeff E (s + 1)) with hlt | heq
    · have hcond := IsZLRSRep.cond3 (s := s) (E := E) (p := s) (b := s + 1) (l := 0) (t := [])
        le_rfl IsZLRR.succ_le_order hlt IsZLRSRep.nil
      rw [hpref] at hcond; simpa using hcond
    · have hs2L : s + 2 ≤ E.order := IsZLRR.add_two_le_order hs
      have hcond := IsZLRSRep.cond2 (s := s) (E := E) (m := s + 1) (Nat.lt_succ_self s) (by omega)
      rw [List.range_succ, List.map_append, hpref] at hcond
      simpa [← heq] using hcond
  refine ⟨IsZLRSRep.cond1 s, hd2, by simp, by simp, ?_, ?_, ?_⟩
  · rw [evalSeq_one_cons_replicate_zero, hG.init_small (s + 1) (by omega) le_rfl]
  · rw [evalSeq_replicate_zero_append, evalSeq_cons, evalSeq_nil]
    simp [hG.init_small 1 le_rfl (by omega)]
  · intro h
    have h1 := congrArg (fun f ↦ f 1) h
    rw [coeffAtIndex_one_cons_replicate_zero, coeffAtIndex_replicate_zero_append,
      coeffAtIndex_cons] at h1
    simp only [List.length_nil, zero_add, ↓reduceIte, show ¬ (1 = s + 1) by omega] at h1
    omega

/-- Existential form of loss of uniqueness under `IsZLRSRep` whenever `1 ≤ s` and
`s < paperCoeff E (s + 1)`. -/
theorem exists_nonunique_isZLRSRep_of_lt_lead {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs : 1 ≤ s) (hs1 : s < paperCoeff E (s + 1)) :
    ∃ N d₁ d₂, 1 ≤ N ∧ IsZLRSRep s E d₁ ∧ IsZLRSRep s E d₂ ∧
      evalSeq G d₁ = N ∧ evalSeq G d₂ = N ∧ coeffAtIndex d₁ ≠ coeffAtIndex d₂ := by
  obtain ⟨hd1, hd2, _, _, he1, he2, hne⟩ := loss_of_uniqueness_at_succ_depth hG hs hs1
  exact ⟨s + 1, 1 :: List.replicate s 0, List.replicate s 0 ++ [s + 1], by omega,
    hd1, hd2, he1, he2, hne⟩

/-! ### The `2`-Deep Family `G_{n+1} = G_{n-2} + c G_{n-3}` and Strict Interval Decompositions -/

/-- The `2`-deep recurrence `G_{n+1} = G_{n-2} + c G_{n-3}` (`s = 2, L = 4, c₃ = 1, c₄ = c`). -/
def twoDeepOneCRec (c : ℕ) : LinearRecurrence ℕ :=
  ofPaperCoeffs 4 (fun k ↦ if k = 3 then 1 else if k = 4 then c else 0)

/-- Definitional specification of `twoDeepOneCRec`. -/
theorem twoDeepOneCRec_def (c : ℕ) :
    twoDeepOneCRec c = ofPaperCoeffs 4 (fun k ↦ if k = 3 then 1 else if k = 4 then c else 0) := by
  rfl

/-- The order of `twoDeepOneCRec c` is `4`. -/
@[simp, grind =]
theorem twoDeepOneCRec_order (c : ℕ) : (twoDeepOneCRec c).order = 4 := by simp [twoDeepOneCRec_def]

/-- Paper-indexed coefficients of `twoDeepOneCRec c`. -/
@[simp, grind =]
theorem paperCoeff_twoDeepOneCRec (c k : ℕ) :
    paperCoeff (twoDeepOneCRec c) k = if k = 3 then 1 else if k = 4 then c else 0 := by
  rw [twoDeepOneCRec_def, paperCoeff_ofPaperCoeffs]; split_ifs <;> omega

/-- For every `c ≥ 1`, `twoDeepOneCRec c` is a `2`-deep ZLRR. -/
theorem isZLRR_twoDeepOneCRec {c : ℕ} (hc : 1 ≤ c) : IsZLRR 2 (twoDeepOneCRec c) := by
  rw [twoDeepOneCRec_def]
  refine isZLRR_ofPaperCoeffs (by decide)
    (fun i hi1 hi2 ↦ by rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp)
    (by simp) (by simp; omega) ?_
  have hset : ((Finset.Icc 1 4).filter
      fun i ↦ (if i = 3 then 1 else if i = 4 then c else 0) ≠ 0) = {3, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  rw [hset]; decide

local notation "G₂[" c "]" => zlrsSeq 2 (twoDeepOneCRec c)

/-- Initial values `zlrsSeq 2 (twoDeepOneCRec c) n = n` for `1 ≤ n ≤ 4`. -/
theorem zlrsSeq_twoDeepOneCRec_of_le_four (c : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    zlrsSeq 2 (twoDeepOneCRec c) n = n := by
  rcases (by omega : n ≤ 3 ∨ n = 4) with hn3 | rfl
  · exact zlrsSeq_of_le_succ hn1 hn3
  · rw [zlrsSeq_of_mid (by omega) (by simp)]; simp

/-- Recurrence equation for `zlrsSeq 2 (twoDeepOneCRec c)` on `n ≥ 5`. -/
theorem zlrsSeq_twoDeepOneCRec_of_five_le (c : ℕ) {n : ℕ} (hn : 5 ≤ n) :
    zlrsSeq 2 (twoDeepOneCRec c) n =
      zlrsSeq 2 (twoDeepOneCRec c) (n - 3) + c * zlrsSeq 2 (twoDeepOneCRec c) (n - 4) := by
  rw [zlrsSeq_of_order_lt (by omega) (by simp; omega)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [twoDeepOneCRec_order, hIcc]; simp [Finset.sum_insert]

/-- Fifth term `zlrsSeq 2 (twoDeepOneCRec c) 5 = 2 + c`. -/
theorem zlrsSeq_twoDeepOneCRec_five (c : ℕ) :
    zlrsSeq 2 (twoDeepOneCRec c) 5 = 2 + c := by
  rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := 5) le_rfl,
    zlrsSeq_twoDeepOneCRec_of_le_four c (n := 2) (by omega) (by omega),
    zlrsSeq_twoDeepOneCRec_of_le_four c (n := 1) le_rfl (by omega), mul_one]

private theorem map_range_twoDeep (c : ℕ) :
    (List.range 3).map (fun i ↦ paperCoeff (twoDeepOneCRec c) (i + 1)) = [0, 0, 1] := by
  simp [List.range_succ]

/-- Under literal `IsZLRSRep`, for every `c ≥ 4`, `N = 4` admits two legal decompositions of
length `4` (`[1, 0, 0, 0]` and `[0, 0, 1, 2]`) with distinct `coeffAtIndex`. -/
theorem twoDeepOneCRec_four_nonunique_literal {c : ℕ} (hc : 4 ≤ c) :
    IsZLRSRep 2 (twoDeepOneCRec c) [1, 0, 0, 0] ∧
      IsZLRSRep 2 (twoDeepOneCRec c) [0, 0, 1, 2] ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec c)) [1, 0, 0, 0] = 4 ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec c)) [0, 0, 1, 2] = 4 ∧
      coeffAtIndex [1, 0, 0, 0] ≠ coeffAtIndex [0, 0, 1, 2] := by
  have hd2 : IsZLRSRep 2 (twoDeepOneCRec c) [0, 0, 1, 2] := by
    have hcond := IsZLRSRep.cond3 (s := 2) (E := twoDeepOneCRec c) (p := 3) (b := 2) (l := 0)
      (t := []) (by omega) (by simp) (by simp; omega) IsZLRSRep.nil
    rw [map_range_twoDeep] at hcond; simpa using hcond
  refine ⟨IsZLRSRep.cond1 3, hd2, ?_, ?_, ?_⟩
  · simpa using (evalSeq_one_cons_replicate_zero G₂[c] 3).trans
      (zlrsSeq_twoDeepOneCRec_of_le_four c (by omega) (by omega))
  · simp [evalSeq_cons, evalSeq_nil,
      zlrsSeq_twoDeepOneCRec_of_le_four c (n := 2) (by omega) (by omega),
      zlrsSeq_twoDeepOneCRec_of_le_four c (n := 1) (by omega) (by omega)]
  · intro h; have h1 := congrArg (fun f ↦ f 1) h; simp [coeffAtIndex_cons] at h1

/-- Strict interval-admissible refinement of `IsZLRSRep`: `cond1` decomposes sequence terms `G_n`,
while `cond2` and `cond3` additionally require the decomposed value of a length-`m` tuple to lie
strictly inside the interval `(G_m, G_{m+1})`. -/
inductive IsStrictZLRSRep (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) : List ℕ → Prop where
  /-- Empty decomposition representing `0`. -/
  | nil : IsStrictZLRSRep s E G []
  /-- Single sequence term `G_{k+1}`, tuple `1 :: List.replicate k 0`. -/
  | cond1 (k : ℕ) : IsStrictZLRSRep s E G (1 :: List.replicate k 0)
  /-- Proper maximal prefix `[c_1, ..., c_m]` with `s < m < E.order` and value strictly in
  `(G m, G (m + 1))`. -/
  | cond2 (m : ℕ) (hsm : s < m) (hmL : m < E.order)
      (hgt : G m < evalSeq G ((List.range m).map fun i ↦ paperCoeff E (i + 1)))
      (hlt : evalSeq G ((List.range m).map fun i ↦ paperCoeff E (i + 1)) < G (m + 1)) :
      IsStrictZLRSRep s E G ((List.range m).map fun i ↦ paperCoeff E (i + 1))
  /-- Prefix `[c_1, ..., c_p] ++ b :: replicate l 0 ++ t` with `s ≤ p < E.order`, `b < c_{p+1}`,
  strict legal tail `t`, and total value strictly in `(G len, G (len + 1))`. -/
  | cond3 (p b l : ℕ) (t : List ℕ) (hs : s ≤ p) (hp : p < E.order)
      (hb : b < paperCoeff E (p + 1)) (ht : IsStrictZLRSRep s E G t)
      (hgt : G (p + 1 + l + t.length) <
        evalSeq G ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
          b :: List.replicate l 0 ++ t))
      (hlt : evalSeq G ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
          b :: List.replicate l 0 ++ t) < G (p + 1 + l + t.length + 1)) :
      IsStrictZLRSRep s E G
        ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ b :: List.replicate l 0 ++ t)

/-- The empty list is strictly legal. -/
@[simp]
theorem isStrictZLRSRep_nil (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) :
    IsStrictZLRSRep s E G [] := IsStrictZLRSRep.nil

/-- Every unit-basis tuple `1 :: List.replicate k 0` is strictly legal. -/
@[simp]
theorem IsStrictZLRSRep.one_cons_replicate_zero (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ)
    (k : ℕ) : IsStrictZLRSRep s E G (1 :: List.replicate k 0) := IsStrictZLRSRep.cond1 k

/-- Every strict interval-admissible decomposition is a legal `IsZLRSRep` decomposition. -/
theorem IsStrictZLRSRep.toIsZLRSRep {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} {a : List ℕ}
    (ha : IsStrictZLRSRep s E G a) : IsZLRSRep s E a := by
  induction ha with
  | nil => exact IsZLRSRep.nil
  | cond1 k => exact IsZLRSRep.cond1 k
  | cond2 _ hsm hmL _ _ => exact IsZLRSRep.cond2 hsm hmL
  | cond3 _ _ _ _ hs hp hb _ _ _ ih => exact IsZLRSRep.cond3 hs hp hb ih

private theorem IsStrictZLRSRep.mk_cond3 {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (p b l : ℕ) (t : List ℕ) {a : List ℕ} (hs : s ≤ p) (hp : p < E.order)
    (hb : b < paperCoeff E (p + 1)) (ht : IsStrictZLRSRep s E G t)
    (ha : (List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++ b :: List.replicate l 0 ++ t = a)
    (hgt : G a.length < evalSeq G a) (hlt : evalSeq G a < G (a.length + 1)) :
    IsStrictZLRSRep s E G a := by
  subst ha
  have hlen : ((List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
      b :: List.replicate l 0 ++ t).length = p + 1 + l + t.length := by simp; omega
  rw [hlen] at hgt hlt
  exact IsStrictZLRSRep.cond3 p b l t hs hp hb ht hgt hlt

private theorem twoDeepOneCRec_terms (c : ℕ) :
    G₂[c] 3 = 3 ∧ G₂[c] 4 = 4 ∧ G₂[c] 5 = 2 + c ∧ G₂[c] 6 = 3 + 2 * c ∧
      G₂[c] 7 = 4 + 3 * c ∧ G₂[c] 9 = 3 + 2 * c + c * (2 + c) ∧
      G₂[c] 10 = 4 + 3 * c + c * (3 + 2 * c) := by
  have h2 := zlrsSeq_twoDeepOneCRec_of_le_four c (n := 2) (by omega) (by omega)
  have h3 := zlrsSeq_twoDeepOneCRec_of_le_four c (n := 3) (by omega) (by omega)
  have h4 := zlrsSeq_twoDeepOneCRec_of_le_four c (n := 4) (by omega) le_rfl
  have h5 := zlrsSeq_twoDeepOneCRec_five c
  have h6 : G₂[c] 6 = 3 + 2 * c := by
    rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := 6) (by omega)]; simp [h3, h2, Nat.mul_comm]
  have h7 : G₂[c] 7 = 4 + 3 * c := by
    rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := 7) (by omega)]; simp [h4, h3, Nat.mul_comm]
  have h9 : G₂[c] 9 = 3 + 2 * c + c * (2 + c) := by
    rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := 9) (by omega)]; simp [h6, h5]
  have h10 : G₂[c] 10 = 4 + 3 * c + c * (3 + 2 * c) := by
    rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := 10) (by omega)]; simp [h7, h6]
  exact ⟨h3, h4, h5, h6, h7, h9, h10⟩

/-- At `c = 1`, `twoDeepOneCRec 1` loses uniqueness even for `IsStrictZLRSRep`: at `N = 10`
(`G_9 = 8 < 10 < 12 = G_{10}`), both `[0, 0, 1, 0, 1, 0, 0, 0, 0]` (`G_7 + G_5 = 7 + 3`) and
`[0, 0, 1, 0, 0, 0, 1, 0, 0]` (`G_7 + G_3 = 7 + 3`) are strictly legal of length `9` with
distinct `coeffAtIndex`. -/
theorem twoDeepOneCRec_one_strict_nonunique :
    IsStrictZLRSRep 2 (twoDeepOneCRec 1) (zlrsSeq 2 (twoDeepOneCRec 1))
        [0, 0, 1, 0, 1, 0, 0, 0, 0] ∧
      IsStrictZLRSRep 2 (twoDeepOneCRec 1) (zlrsSeq 2 (twoDeepOneCRec 1))
        [0, 0, 1, 0, 0, 0, 1, 0, 0] ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec 1)) [0, 0, 1, 0, 1, 0, 0, 0, 0] = 10 ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec 1)) [0, 0, 1, 0, 0, 0, 1, 0, 0] = 10 ∧
      coeffAtIndex [0, 0, 1, 0, 1, 0, 0, 0, 0] ≠ coeffAtIndex [0, 0, 1, 0, 0, 0, 1, 0, 0] := by
  obtain ⟨h3, _, h5, _, h7, h9, h10⟩ := twoDeepOneCRec_terms 1
  have he1 : evalSeq G₂[1] [0, 0, 1, 0, 1, 0, 0, 0, 0] = 10 := by
    simp [evalSeq_cons, evalSeq_nil, h7, h5]
  have he2 : evalSeq G₂[1] [0, 0, 1, 0, 0, 0, 1, 0, 0] = 10 := by
    simp [evalSeq_cons, evalSeq_nil, h7, h3]
  refine ⟨?_, ?_, he1, he2, fun h ↦ ?_⟩
  · exact IsStrictZLRSRep.mk_cond3 3 0 0 [1, 0, 0, 0, 0] (by omega) (by simp) (by simp)
      (IsStrictZLRSRep.cond1 4) (by rw [map_range_twoDeep]; rfl) (by simp [h9, he1])
      (by simp [he1, h10])
  · exact IsStrictZLRSRep.mk_cond3 3 0 2 [1, 0, 0] (by omega) (by simp) (by simp)
      (IsStrictZLRSRep.cond1 2) (by rw [map_range_twoDeep]; rfl) (by simp [h9, he2])
      (by simp [he2, h10])
  · have h5' := congrArg (fun f ↦ f 5) h; simp [coeffAtIndex_cons] at h5'

/-- At `c = 2`, `twoDeepOneCRec 2` loses uniqueness even for `IsStrictZLRSRep`: at `N = 21`
(`G_9 = 15 < 21 < 24 = G_{10}`), both `[0, 0, 1, 1, 1, 0, 0, 0, 0]` (`G_7 + G_6 + G_5`) and
`[0, 0, 1, 1, 0, 1, 0, 0, 0]` (`G_7 + G_6 + G_4`) are strictly legal of length `9` with
distinct `coeffAtIndex`. -/
theorem twoDeepOneCRec_two_strict_nonunique :
    IsStrictZLRSRep 2 (twoDeepOneCRec 2) (zlrsSeq 2 (twoDeepOneCRec 2))
        [0, 0, 1, 1, 1, 0, 0, 0, 0] ∧
      IsStrictZLRSRep 2 (twoDeepOneCRec 2) (zlrsSeq 2 (twoDeepOneCRec 2))
        [0, 0, 1, 1, 0, 1, 0, 0, 0] ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec 2)) [0, 0, 1, 1, 1, 0, 0, 0, 0] = 21 ∧
      evalSeq (zlrsSeq 2 (twoDeepOneCRec 2)) [0, 0, 1, 1, 0, 1, 0, 0, 0] = 21 ∧
      coeffAtIndex [0, 0, 1, 1, 1, 0, 0, 0, 0] ≠ coeffAtIndex [0, 0, 1, 1, 0, 1, 0, 0, 0] := by
  obtain ⟨_, h4, h5, h6, h7, h9, h10⟩ := twoDeepOneCRec_terms 2
  have he1 : evalSeq G₂[2] [0, 0, 1, 1, 1, 0, 0, 0, 0] = 21 := by
    simp [evalSeq_cons, evalSeq_nil, h7, h6, h5]
  have he2 : evalSeq G₂[2] [0, 0, 1, 1, 0, 1, 0, 0, 0] = 21 := by
    simp [evalSeq_cons, evalSeq_nil, h7, h6, h4]
  refine ⟨?_, ?_, he1, he2, fun h ↦ ?_⟩
  · exact IsStrictZLRSRep.mk_cond3 3 1 0 [1, 0, 0, 0, 0] (by omega) (by simp) (by simp)
      (IsStrictZLRSRep.cond1 4) (by rw [map_range_twoDeep]; rfl) (by simp [h9, he1])
      (by simp [he1, h10])
  · exact IsStrictZLRSRep.mk_cond3 3 1 1 [1, 0, 0, 0] (by omega) (by simp) (by simp)
      (IsStrictZLRSRep.cond1 3) (by rw [map_range_twoDeep]; rfl) (by simp [h9, he2])
      (by simp [he2, h10])
  · have h5' := congrArg (fun f ↦ f 5) h; simp [coeffAtIndex_cons] at h5'

private theorem strict_eq_cond1_of_eq {c : ℕ} {a : List ℕ}
    (ha : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a) (hne : a ≠ [])
    (heq : evalSeq G₂[c] a = G₂[c] a.length) :
    a = 1 :: List.replicate (a.length - 1) 0 := by
  cases ha with
  | nil => exact absurd rfl hne
  | cond1 k => simp
  | cond2 m _ _ hgt _ => simp only [List.length_map, List.length_range] at heq; omega
  | cond3 p b l t _ _ _ _ hgt _ =>
    have hlen : ((List.range p).map (fun i ↦ paperCoeff (twoDeepOneCRec c) (i + 1)) ++
        b :: List.replicate l 0 ++ t).length = p + 1 + l + t.length := by simp; omega
    rw [hlen] at heq; omega

/-- At `c = 4`, the tuple `[0, 0, 1, 2]` (evaluating to `4 = G_4`) is excluded by
`IsStrictZLRSRep`. -/
theorem not_isStrictZLRSRep_twoDeepOneCRec_four :
    ¬ IsStrictZLRSRep 2 (twoDeepOneCRec 4) (zlrsSeq 2 (twoDeepOneCRec 4)) [0, 0, 1, 2] := by
  intro h
  have heq := strict_eq_cond1_of_eq h (by simp) (by
    simp [evalSeq_cons, evalSeq_nil,
      zlrsSeq_twoDeepOneCRec_of_le_four 4 (n := 4) (by omega) le_rfl,
      zlrsSeq_twoDeepOneCRec_of_le_four 4 (n := 2) (by omega) (by omega),
      zlrsSeq_twoDeepOneCRec_of_le_four 4 (n := 1) (by omega) (by omega)])
  simp at heq

private theorem twoDeepOneCRec_lt_succ {c : ℕ} (hc : 3 ≤ c) :
    ∀ n, 1 ≤ n → G₂[c] n < G₂[c] (n + 1) := by
  intro n hn; induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n ≤ 3 ∨ n = 4 ∨ 5 ≤ n) with hn3 | rfl | hn5
    · rw [zlrsSeq_twoDeepOneCRec_of_le_four c hn (by omega),
        zlrsSeq_twoDeepOneCRec_of_le_four c (by omega) (by omega)]; omega
    · rw [zlrsSeq_twoDeepOneCRec_of_le_four c (by omega) le_rfl, zlrsSeq_twoDeepOneCRec_five]; omega
    · rw [zlrsSeq_twoDeepOneCRec_of_five_le c (n := n) hn5,
        zlrsSeq_twoDeepOneCRec_of_five_le c (n := n + 1) (by omega),
        show n + 1 - 3 = n - 3 + 1 by omega, show n + 1 - 4 = n - 4 + 1 by omega]
      have := ih (n - 3) (by omega) (by omega)
      have := Nat.mul_lt_mul_of_pos_left (ih (n - 4) (by omega) (by omega)) (show 0 < c by omega)
      omega

private theorem twoDeepOneCRec_strictMono {c : ℕ} (hc : 3 ≤ c) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) : G₂[c] a < G₂[c] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab; clear hab
  induction k with
  | zero => simpa [Nat.add_assoc] using twoDeepOneCRec_lt_succ hc a ha
  | succ k ih =>
    simpa [Nat.add_assoc] using lt_trans ih (twoDeepOneCRec_lt_succ hc (a + k + 1) (by omega))

private theorem twoDeepOneCRec_mono {c : ℕ} (hc : 3 ≤ c) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    G₂[c] a ≤ G₂[c] b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (twoDeepOneCRec_strictMono hc ha hlt).le

private theorem strict_evalSeq_bounds {c : ℕ} (hc : 3 ≤ c) {a : List ℕ}
    (ha : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a) :
    (a ≠ [] → G₂[c] a.length ≤ evalSeq G₂[c] a) ∧ evalSeq G₂[c] a < G₂[c] (a.length + 1) := by
  cases ha with
  | nil =>
    exact ⟨fun h ↦ absurd rfl h,
      by simp [zlrsSeq_twoDeepOneCRec_of_le_four c (n := 1) le_rfl (by omega)]⟩
  | cond1 k =>
    simp only [List.length_cons, List.length_replicate, evalSeq_one_cons_replicate_zero]
    exact ⟨fun _ ↦ le_rfl, twoDeepOneCRec_lt_succ hc (k + 1) (by omega)⟩
  | cond2 m _ _ hgt hlt =>
    simp only [List.length_map, List.length_range]; exact ⟨fun _ ↦ hgt.le, hlt⟩
  | cond3 p b l t _ _ _ _ hgt hlt =>
    have hlen : ((List.range p).map (fun i ↦ paperCoeff (twoDeepOneCRec c) (i + 1)) ++
        b :: List.replicate l 0 ++ t).length = p + 1 + l + t.length := by simp; omega
    rw [hlen]; exact ⟨fun _ ↦ hgt.le, hlt⟩

private theorem strict_structure_of_gt {c : ℕ} (hc : 3 ≤ c) {a : List ℕ}
    (ha : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a)
    (hgt_a : G₂[c] a.length < evalSeq G₂[c] a) :
    ∃ (b l : ℕ) (t : List ℕ), b < c ∧
      IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] t ∧
      a = [0, 0, 1] ++ b :: List.replicate l 0 ++ t := by
  cases ha with
  | nil => simp at hgt_a
  | cond1 k => simp at hgt_a
  | cond2 m _ hmL hgt _ =>
    simp only [twoDeepOneCRec_order] at hmL; obtain rfl : m = 3 := by omega
    rw [map_range_twoDeep, zlrsSeq_twoDeepOneCRec_of_le_four c (n := 3) (by omega) (by omega)]
      at hgt
    simp [evalSeq_cons, evalSeq_nil,
      zlrsSeq_twoDeepOneCRec_of_le_four c (n := 1) le_rfl (by omega)] at hgt
  | cond3 p b l t _ hp hb ht hgt _ =>
    simp only [twoDeepOneCRec_order] at hp
    rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
    · obtain rfl : b = 0 := by simpa using hb
      have hmap : (List.range 2).map (fun i ↦ paperCoeff (twoDeepOneCRec c) (i + 1)) = [0, 0] := by
        simp [List.range_succ]
      have heval : evalSeq G₂[c] ([0, 0] ++ 0 :: List.replicate l 0 ++ t) = evalSeq G₂[c] t := by
        simp [evalSeq_cons, evalSeq_replicate_zero_append]
      rw [hmap, heval] at hgt
      have := (strict_evalSeq_bounds hc ht).2
      have := twoDeepOneCRec_strictMono hc (by omega : 1 ≤ t.length + 1)
        (by omega : t.length + 1 < 2 + 1 + l + t.length); omega
    · exact ⟨b, l, t, by simpa using hb, ht, by rw [map_range_twoDeep]⟩

private theorem evalSeq_twoDeep_cond3 (c b l : ℕ) (t : List ℕ) :
    evalSeq G₂[c] ([0, 0, 1] ++ b :: List.replicate l 0 ++ t) =
      G₂[c] (l + t.length + 2) + b * G₂[c] (l + t.length + 1) + evalSeq G₂[c] t := by
  simp only [List.cons_append, List.nil_append, evalSeq_cons, zero_mul, zero_add, one_mul,
    evalSeq_replicate_zero_append, List.length_cons, List.length_append, List.length_replicate]
  rw [show l + t.length + 1 + 1 = l + t.length + 2 by omega, ← Nat.add_assoc]

private theorem strict_eq_nil_iff {c : ℕ} (hc : 3 ≤ c) {a : List ℕ}
    (ha : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a) : evalSeq G₂[c] a = 0 ↔ a = [] := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  let _ : IsZLRR 2 (twoDeepOneCRec c) := isZLRR_twoDeepOneCRec (by omega)
  have := (instIsZLRS_zlrsSeq 2 (twoDeepOneCRec c)).one_le (List.length_pos_of_ne_nil hne)
  have := (strict_evalSeq_bounds hc ha).1 hne; omega

private theorem twoDeepOneCRec_strict_unique {c : ℕ} (hc : 3 ≤ c) {a b : List ℕ}
    (ha : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a)
    (hb : IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] b)
    (heq : evalSeq G₂[c] a = evalSeq G₂[c] b) : a = b := by
  suffices ∀ n (a b : List ℕ), a.length = n →
      IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a →
      IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] b →
      evalSeq G₂[c] a = evalSeq G₂[c] b → a = b from this a.length a b rfl ha hb heq
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hlen ha hb heq; subst hlen
    by_cases ha0 : a = []
    · subst ha0; exact ((strict_eq_nil_iff hc hb).mp (by simpa using heq.symm)).symm
    · have hb0 : b ≠ [] := fun h ↦ ha0 ((strict_eq_nil_iff hc ha).mp (by simpa [h] using heq))
      have ⟨ha_ge, ha_lt⟩ := strict_evalSeq_bounds hc ha
      have ⟨hb_ge, hb_lt⟩ := strict_evalSeq_bounds hc hb
      have hlen_eq : a.length = b.length := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := twoDeepOneCRec_mono hc (by omega) (show a.length + 1 ≤ b.length by omega)
          have := hb_ge hb0; omega
        · have := twoDeepOneCRec_mono hc (by omega) (show b.length + 1 ≤ a.length by omega)
          have := ha_ge ha0; omega
      rcases eq_or_lt_of_le (ha_ge ha0) with heqG | hgtG
      · rw [strict_eq_cond1_of_eq ha ha0 heqG.symm,
          strict_eq_cond1_of_eq hb hb0 (by rw [← heq, ← heqG, hlen_eq]), hlen_eq]
      · obtain ⟨b₁, l₁, t₁, _, ht₁, rfl⟩ := strict_structure_of_gt hc ha hgtG
        obtain ⟨b₂, l₂, t₂, _, ht₂, rfl⟩ :=
          strict_structure_of_gt hc hb (by rwa [← hlen_eq, ← heq])
        have hm : l₁ + t₁.length = l₂ + t₂.length := by simp at hlen_eq; omega
        rw [evalSeq_twoDeep_cond3, evalSeq_twoDeep_cond3, hm] at heq
        have := lt_of_lt_of_le (strict_evalSeq_bounds hc ht₁).2
          (twoDeepOneCRec_mono hc (by omega) (by omega : t₁.length + 1 ≤ l₂ + t₂.length + 1))
        have := lt_of_lt_of_le (strict_evalSeq_bounds hc ht₂).2
          (twoDeepOneCRec_mono hc (by omega) (by omega : t₂.length + 1 ≤ l₂ + t₂.length + 1))
        have hb_eq : b₁ = b₂ := by
          by_contra hb_ne; rcases lt_or_gt_of_ne hb_ne with hlt | hgt
          · have := Nat.mul_le_mul_right (G₂[c] (l₂ + t₂.length + 1)) hlt
            rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right (G₂[c] (l₂ + t₂.length + 1)) hgt
            rw [Nat.succ_mul] at this; omega
        subst hb_eq
        obtain rfl : t₁ = t₂ := ih t₁.length (by simp; omega) t₁ t₂ rfl ht₁ ht₂ (by omega)
        obtain rfl : l₁ = l₂ := by omega
        rfl

private theorem twoDeepOneCRec_strict_exists {c : ℕ} (hc : 3 ≤ c) :
    ∀ N : ℕ, ∃ a : List ℕ, IsStrictZLRSRep 2 (twoDeepOneCRec c) G₂[c] a ∧ evalSeq G₂[c] a = N := by
  let _ : IsZLRR 2 (twoDeepOneCRec c) := isZLRR_twoDeepOneCRec (by omega)
  have hG : IsZLRS 2 (twoDeepOneCRec c) G₂[c] := instIsZLRS_zlrsSeq 2 (twoDeepOneCRec c)
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨[], IsStrictZLRSRep.nil, by simp⟩
    · have hex : ∃ k, 1 ≤ k ∧ N < G₂[c] k := hG.unbounded (Or.inl (by omega)) N
      set m := firstGtIndex G₂[c] N
      have hm1 : 1 ≤ m := one_le_firstGtIndex hex
        (by rw [zlrsSeq_twoDeepOneCRec_of_le_four c (n := 1) le_rfl (by omega)]; omega)
      have hm_le : G₂[c] m ≤ N := le_of_le_firstGtIndex G₂[c] N hm1 le_rfl
      have hm_lt : N < G₂[c] (m + 1) := lt_succ_firstGtIndex hex
      rcases eq_or_lt_of_le hm_le with heq_m | hgt_m
      · refine ⟨1 :: List.replicate (m - 1) 0, IsStrictZLRSRep.cond1 (m - 1), ?_⟩
        rw [evalSeq_one_cons_replicate_zero, Nat.sub_add_cancel hm1, heq_m]
      · have hm4 : 4 ≤ m := by
          by_contra hlt4
          have := zlrsSeq_twoDeepOneCRec_of_le_four c (n := m) hm1 (by omega)
          have := zlrsSeq_twoDeepOneCRec_of_le_four c (n := m + 1) (by omega) (by omega); omega
        have hrec : G₂[c] (m + 1) = G₂[c] (m - 2) + c * G₂[c] (m - 3) := by
          simpa [show m + 1 - 3 = m - 2 by omega, show m + 1 - 4 = m - 3 by omega] using
            zlrsSeq_twoDeepOneCRec_of_five_le c (n := m + 1) (by omega)
        have := twoDeepOneCRec_strictMono hc (show 1 ≤ m - 2 by omega) (by omega : m - 2 < m)
        have := twoDeepOneCRec_strictMono hc (show 1 ≤ m - 3 by omega) (by omega : m - 3 < m)
        set D := N - G₂[c] (m - 2); set b := D / G₂[c] (m - 3); set r := D % G₂[c] (m - 3)
        have hb_lt : b < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hr_lt_gm3 : r < G₂[c] (m - 3) := Nat.mod_lt D (hG.pos (m - 3) (by omega))
        have hdiv : G₂[c] (m - 3) * b + r = D := Nat.div_add_mod D (G₂[c] (m - 3))
        obtain ⟨t, ht_rep, ht_eval⟩ := ih r (by omega)
        have ht_len : t.length ≤ m - 4 := by
          by_cases ht0 : t = []
          · simp [ht0]
          · have := (strict_evalSeq_bounds hc ht_rep).1 ht0; by_contra hge
            have := twoDeepOneCRec_mono hc (by omega) (show m - 3 ≤ t.length by omega); omega
        set l := m - 4 - t.length
        have heval_cand : evalSeq G₂[c] ([0, 0, 1] ++ b :: List.replicate l 0 ++ t) = N := by
          rw [evalSeq_twoDeep_cond3, show l + t.length + 2 = m - 2 by omega,
            show l + t.length + 1 = m - 3 by omega, ht_eval, Nat.mul_comm b]; omega
        have hlen_cand : ([0, 0, 1] ++ b :: List.replicate l 0 ++ t).length = m := by simp; omega
        refine ⟨[0, 0, 1] ++ b :: List.replicate l 0 ++ t, ?_, heval_cand⟩
        exact IsStrictZLRSRep.mk_cond3 3 b l t (by omega) (by simp) (by simp [hb_lt]) ht_rep
          (by rw [map_range_twoDeep]) (by rwa [hlen_cand, heval_cand])
          (by rwa [hlen_cand, heval_cand])

/-- For every `c ≥ 3` and every non-negative integer `N`, there exists a unique strict
interval-admissible decomposition `a` of `N` in `zlrsSeq 2 (twoDeepOneCRec c)`. -/
theorem twoDeepOneCRec_strict_existsUnique {c : ℕ} (hc : 3 ≤ c) (N : ℕ) :
    ∃! a : List ℕ,
      IsStrictZLRSRep 2 (twoDeepOneCRec c) (zlrsSeq 2 (twoDeepOneCRec c)) a ∧
        evalSeq (zlrsSeq 2 (twoDeepOneCRec c)) a = N := by
  obtain ⟨a, ha, heval⟩ := twoDeepOneCRec_strict_exists hc N
  exact ⟨a, ⟨ha, heval⟩, fun b ⟨hb, heval_b⟩ ↦
    twoDeepOneCRec_strict_unique hc hb ha (heval_b.trans heval.symm)⟩

/-- Resolution of the `G_{n+1} = G_{n-2} + c G_{n-3}` (`c ≥ 4`) uniqueness question under
`IsStrictZLRSRep`: every non-negative integer `N` admits a unique strict decomposition. -/
theorem twoDeepOneCRec_strict_existsUnique_of_four_le {c : ℕ} (hc : 4 ≤ c) (N : ℕ) :
    ∃! a : List ℕ,
      IsStrictZLRSRep 2 (twoDeepOneCRec c) (zlrsSeq 2 (twoDeepOneCRec c)) a ∧
        evalSeq (zlrsSeq 2 (twoDeepOneCRec c)) a = N :=
  twoDeepOneCRec_strict_existsUnique (by omega) N

end Papers.arxiv_2001_08455
