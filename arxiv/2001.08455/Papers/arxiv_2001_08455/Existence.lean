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
import PaperLib.NumberTheory.Additive.LucasRepresentation.GeneralizedZeckendorf

/-!
# Existence of Legal Decompositions for Zero Linear Recurrence Sequences

This module formalizes the background Positive Linear Recurrence Sequence (PLRS) theorems and
examples, the degenerate recurrence remark, and the greedy strong-induction existence proof of
legal decompositions for $s$-deep Zero Linear Recurrence Sequences (ZLRSes) from Thomas C.
Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun, *Generalizing Zeckendorf's Theorem
to Homogeneous Linear Recurrences, I* (`arXiv:2001.08455v2`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2001_08455.generalized_zeckendorf_plrs`,
  `Papers.arxiv_2001_08455.plrs_interval_equiv`:
  generalized Zeckendorf existence/uniqueness for non-constant Positive Linear Recurrence Sequences
  and the unconditional levelwise interval bijection for every Positive Linear Recurrence Sequence.
* `Papers.arxiv_2001_08455.remarkPLRSRec`, `Papers.arxiv_2001_08455.remarkPLRS_legal`,
  `Papers.arxiv_2001_08455.remarkPLRS_illegal_rec`,
  `Papers.arxiv_2001_08455.remarkPLRS_illegal_coeff`:
  concrete legality and illegality witnesses for $H_{n+1} = 3 H_n + 2 H_{n-1} + 4 H_{n-2}$.
* `Papers.arxiv_2001_08455.degenerateEvenOddRec`,
  `Papers.arxiv_2001_08455.gcd_supportSet_degenerateEvenOddRec`,
  `Papers.arxiv_2001_08455.not_isZLRR_degenerateEvenOddRec`:
  even/odd non-interacting recurrence $G_{n+1} = G_{n-1} + G_{n-3}$ excluded by $\gcd(S) = 1$.
* `Papers.arxiv_2001_08455.IsZLRS.init_eq_self_of_lead_le`,
  `Papers.arxiv_2001_08455.exists_isZLRSRep_of_le_order_of_lead_le`,
  `Papers.arxiv_2001_08455.oneDeepGenRec`, `Papers.arxiv_2001_08455.isZLRR_oneDeepGenRec`,
  `Papers.arxiv_2001_08455.exTwoTwoRec`, `Papers.arxiv_2001_08455.exTwoTwoRec_zlrsSeq_values`,
  `Papers.arxiv_2001_08455.exTwoTwoRec_164_decomp`:
  initial-range base cases and concrete $1$-deep greedy decomposition examples.
* `Papers.arxiv_2001_08455.IsZLRS.exists_isZLRSRep_of_lt`,
  `Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs`,
  `Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs_of_pos`,
  `Papers.arxiv_2001_08455.not_exists_isZLRSRep_zero_ofPaperCoeffs_one_two`:
  length-bounded greedy strong induction, existence of legal $s$-deep ZLRS decompositions (holding
  unconditionally for all $s \ge 1$ and away from $L = 1, c_1 = 1$ at $s = 0$), and the $s = 0,
  L = 1, c_1 = 1$ sharpness counterexample at $N = 2$.

## Source correspondence

* `main.tex` (`arXiv:2001.08455v2`):
  * Section 1.1 PLRS remark (`main.tex:582-584`) — `Papers.arxiv_2001_08455.remarkPLRSRec`,
    `Papers.arxiv_2001_08455.remarkPLRS_legal`,
    `Papers.arxiv_2001_08455.remarkPLRS_illegal_rec`,
    `Papers.arxiv_2001_08455.remarkPLRS_illegal_coeff`.
  * Theorem 1.3 (`main.tex:588-594`) — `Papers.arxiv_2001_08455.generalized_zeckendorf_plrs`,
    `Papers.arxiv_2001_08455.plrs_interval_equiv`.
  * Section 1.1 ZLRR remark (`main.tex:612-614`) —
    `Papers.arxiv_2001_08455.degenerateEvenOddRec`,
    `Papers.arxiv_2001_08455.gcd_supportSet_degenerateEvenOddRec`,
    `Papers.arxiv_2001_08455.not_isZLRR_degenerateEvenOddRec`.
  * Example 2.1 (`main.tex:820-824`) —
    `Papers.arxiv_2001_08455.exTwoTwoRec`,
    `Papers.arxiv_2001_08455.exTwoTwoRec_zlrsSeq_values`,
    `Papers.arxiv_2001_08455.exTwoTwoRec_20_decomp`,
    `Papers.arxiv_2001_08455.exTwoTwoRec_164_decomp`.
  * Theorem 1.7 (`main.tex:668-670`, `main.tex:826-860`) —
    `Papers.arxiv_2001_08455.IsZLRS.init_eq_self_of_lead_le`,
    `Papers.arxiv_2001_08455.exists_isZLRSRep_of_le_order_of_lead_le`,
    `Papers.arxiv_2001_08455.oneDeepGenRec`,
    `Papers.arxiv_2001_08455.IsZLRS.exists_isZLRSRep_of_lt`,
    `Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs`,
    `Papers.arxiv_2001_08455.generalized_zeckendorf_zlrs_of_pos`.

## Implementation notes

1. At $s = 0, L = 1, c_1 = 1$ ($G_{n+1} = G_n$), the recurrence is a valid $0$-deep ZLRR (and PLRR)
   with constant sequence $G_n = 1$ for all $n \ge 1$; every legal $0$-deep ZLRS decomposition
   evaluates to at most $1$ (`evalSeq_zlrsSeq_zero_ofPaperCoeffs_one_le_one`), so $N = 2$ has no
   legal $0$-deep ZLRS decomposition (`not_exists_isZLRSRep_zero_ofPaperCoeffs_one_two`), and
   $N = 1$ has no legal PLRS decomposition (`not_exists_isPLRSRep_ofPaperCoeffs_one`). Part (1) of
   Theorem 1.3 (`generalized_zeckendorf_plrs`) and Theorem 1.7 (`generalized_zeckendorf_zlrs`) hold
   under `2 ≤ E.order ∨ 2 ≤ paperCoeff E 1` at $s = 0$, while part (2) of Theorem 1.3
   (`plrs_interval_equiv`) holds unconditionally for every PLRS and Theorem 1.7 holds
   unconditionally whenever $1 \le s$ (`generalized_zeckendorf_zlrs_of_pos`).
2. In Example 2.2 inside Case 2 of the proof of Theorem 1.7 (`main.tex:832-834`), for the
   $1$-deep order-$3$ recurrence $G_{n+1} = c_1 G_{n-1} + c_2 G_{n-2}$ ($c_1 > 1, c_2 > 0$),
   $n = 4 > L = 3$ already lies in the main recurrence regime rather than the initial-condition
   regime, so $G_4 = 2 c_1 + c_2$ (`zlrsSeq_oneDeepGenRec_four`, matching $G_4 = 6$ for
   $c_1 = c_2 = 2$ in Example 2.1) rather than $2 c_1 + c_2 + 1$ (`zlrsSeq_oneDeepGenRec_four_ne`);
   indeed $2 c_1 + c_2$ is already the smallest integer without a length-$\le 3$ legal
   decomposition (`evalSeq_oneDeepGenRec_lt_of_length_le_three`) because Condition 2 requires strict
   inequality $m < L = 3$.
-/

public section

namespace Papers.arxiv_2001_08455

open PaperLib.LinearRecurrence

/-! ### Generalized Zeckendorf Theorem for PLRSes and Introductory Remarks -/

/-- Generalized Zeckendorf's theorem for a non-constant Positive Linear Recurrence Sequence: every
non-negative integer `N` admits a unique legal PLRS decomposition. -/
theorem generalized_zeckendorf_plrs {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) (hdeg : 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (N : ℕ) :
    ∃! a : List ℕ, IsPLRSRep E a ∧ evalSeq H a = N :=
  hH.existsUnique_isPLRSRep hdeg N

/-- Bijection between length-`n` legal PLRS decompositions (`n ≥ 1`) and the integer interval
`[H_n, H_{n+1})` for any Positive Linear Recurrence Sequence. -/
theorem plrs_interval_equiv {E : LinearRecurrence ℕ} [IsPLRR E] {H : ℕ → ℕ}
    (hH : IsPLRS E H) {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ({a : List ℕ // IsPLRSRep E a ∧ a.length = n} ≃ Set.Ico (H n) (H (n + 1))) :=
  ⟨hH.intervalEquiv hn⟩

/-- The order-`3` Positive Linear Recurrence Relation `H_{n+1} = 3 H_n + 2 H_{n-1} + 4 H_{n-2}`. -/
def remarkPLRSRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 3 (fun k ↦ match k with | 1 => 3 | 2 => 2 | 3 => 4 | _ => 0)

/-- Definitional specification of `remarkPLRSRec`. -/
theorem remarkPLRSRec_def :
    remarkPLRSRec =
      ofPaperCoeffs 3 (fun k ↦ match k with | 1 => 3 | 2 => 2 | 3 => 4 | _ => 0) := by rfl

/-- `remarkPLRSRec` has order `3`. -/
@[simp]
theorem remarkPLRSRec_order : remarkPLRSRec.order = 3 := by
  rw [remarkPLRSRec_def, ofPaperCoeffs_order]

/-- First paper coefficient `c_1 = 3` of `remarkPLRSRec`. -/
@[simp]
theorem paperCoeff_remarkPLRSRec_one : paperCoeff remarkPLRSRec 1 = 3 := by
  rw [remarkPLRSRec_def, paperCoeff_ofPaperCoeffs]; decide

/-- Second paper coefficient `c_2 = 2` of `remarkPLRSRec`. -/
@[simp]
theorem paperCoeff_remarkPLRSRec_two : paperCoeff remarkPLRSRec 2 = 2 := by
  rw [remarkPLRSRec_def, paperCoeff_ofPaperCoeffs]; decide

/-- Third paper coefficient `c_3 = 4` of `remarkPLRSRec`. -/
@[simp]
theorem paperCoeff_remarkPLRSRec_three : paperCoeff remarkPLRSRec 3 = 4 := by
  rw [remarkPLRSRec_def, paperCoeff_ofPaperCoeffs]; decide

/-- `remarkPLRSRec` is a Positive Linear Recurrence Relation. -/
instance instIsPLRR_remarkPLRSRec : IsPLRR remarkPLRSRec := by
  rw [remarkPLRSRec_def]
  exact isPLRR_ofPaperCoeffs (by decide) (by decide) (by decide)

/-- The decomposition `H_5 + 3 H_4 + 2 H_3 + 3 H_2` (`[1, 3, 2, 3, 0]`) is legal for
`remarkPLRSRec`. -/
theorem remarkPLRS_legal : IsPLRSRep remarkPLRSRec [1, 3, 2, 3, 0] := by
  have htail : IsPLRSRep remarkPLRSRec [3, 2, 3, 0] := by
    have h := IsPLRSRep.cond2_of_isPLRR (E := remarkPLRSRec) (p := 2) (b := 3) (l := 1)
      (t := []) (by simp) (by simp) (by simp) (isPLRSRep_nil _)
    have hmap : (List.range 2).map (fun i ↦ paperCoeff remarkPLRSRec (i + 1)) = [3, 2] := by
      simp [List.range_succ]
    simpa [hmap] using h
  have h := IsPLRSRep.cond2_of_isPLRR (E := remarkPLRSRec) (p := 0) (b := 1) (l := 0)
    (t := [3, 2, 3, 0]) (by simp) (by simp) (by simp) htail
  simpa using h

/-- Replacing `3 H_4 + 2 H_3 + 4 H_2` by `H_5` identifies `H_5 + 3 H_4 + 2 H_3 + 4 H_2` with the
legal decomposition `2 H_5`, so `[1, 3, 2, 4, 0]` is not a legal PLRS decomposition for
`remarkPLRSRec`. -/
theorem remarkPLRS_illegal_rec : ¬ IsPLRSRep remarkPLRSRec [1, 3, 2, 4, 0] := by
  intro ha
  have h2 : IsPLRSRep remarkPLRSRec [2, 0, 0, 0, 0] := by
    have h := IsPLRSRep.cond2_of_isPLRR (E := remarkPLRSRec) (p := 0) (b := 2) (l := 4)
      (t := []) (by simp) (by simp) (by simp) (isPLRSRep_nil _)
    simpa using h
  have hrec : plrsSeq remarkPLRSRec 5 =
      3 * plrsSeq remarkPLRSRec 4 + 2 * plrsSeq remarkPLRSRec 3 +
        4 * plrsSeq remarkPLRSRec 2 := by
    rw [plrsSeq_of_order_lt remarkPLRSRec (by omega) (by simp), remarkPLRSRec_order]
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [Nat.add_assoc]
  have heval : evalSeq (plrsSeq remarkPLRSRec) [1, 3, 2, 4, 0] =
      evalSeq (plrsSeq remarkPLRSRec) [2, 0, 0, 0, 0] := by
    simp only [evalSeq_cons, evalSeq_nil, List.length_cons, List.length_nil, Nat.reduceAdd]
    omega
  have heq := IsPLRSRep.eq_of_evalSeq_eq (instIsPLRS_plrsSeq remarkPLRSRec) rfl ha h2 heval
  simp at heq

/-- The decomposition `6 H_5 + 2 H_4` (`[6, 2, 0, 0, 0]`) is not legal for `remarkPLRSRec` because
its leading coefficient `6` exceeds `c_1 = 3`. -/
theorem remarkPLRS_illegal_coeff : ¬ IsPLRSRep remarkPLRSRec [6, 2, 0, 0, 0] := by
  intro h
  generalize heq : ([6, 2, 0, 0, 0] : List ℕ) = xs at h
  cases h with
  | nil => simp at heq
  | @cond1 m hm1 hmL _ =>
    have hlen := congrArg List.length heq.symm
    simp only [List.length_map, List.length_range, List.length_cons, List.length_nil,
      remarkPLRSRec_order] at hlen hmL
    omega
  | @cond2 p b l t hp hb _ _ =>
    rw [remarkPLRSRec_order] at hp
    have h0 := congrArg (fun ys ↦ ys[0]?) heq.symm
    (rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
      simp [List.range_succ] at h0 hb); omega

/-- The order-`4` recurrence `G_{n+1} = G_{n-1} + G_{n-3}` whose even- and odd-indexed terms do not
interact. -/
def degenerateEvenOddRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 4 (fun k ↦ if k = 2 ∨ k = 4 then 1 else 0)

/-- Definitional specification of `degenerateEvenOddRec`. -/
theorem degenerateEvenOddRec_def :
    degenerateEvenOddRec = ofPaperCoeffs 4 (fun k ↦ if k = 2 ∨ k = 4 then 1 else 0) := by rfl

/-- The support of nonzero coefficient indices of `degenerateEvenOddRec` is `{2, 4}`, which has
greatest common divisor `2`. -/
theorem gcd_supportSet_degenerateEvenOddRec : (supportSet degenerateEvenOddRec).gcd id = 2 := by
  rw [degenerateEvenOddRec_def, supportSet_ofPaperCoeffs]; decide

/-- `degenerateEvenOddRec` fails the `gcd = 1` non-degeneracy condition for every depth `s`. -/
theorem not_isZLRR_degenerateEvenOddRec (s : ℕ) : ¬ IsZLRR s degenerateEvenOddRec := by
  intro h
  have hgcd := h.gcd_support
  rw [gcd_supportSet_degenerateEvenOddRec] at hgcd
  omega

/-! ### Base Cases and Concrete 1-Deep Greedy Examples -/

/-- When `c_{s+1} ≤ s`, the initial terms `G_1, ..., G_L` of an `s`-deep ZLRS are the first `L`
positive integers `G n = n`. -/
theorem IsZLRS.init_eq_self_of_lead_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) (hc : paperCoeff E (s + 1) ≤ s) :
    ∀ n, 1 ≤ n → n ≤ E.order → G n = n :=
  fun _ hn1 hnL ↦ hG.eq_self_of_le_order hc hn1 hnL

/-- When `c_{s+1} ≤ s`, every `N` in the initial range `1 ≤ N ≤ E.order` is legally decomposed by
the unit-basis tuple `1 :: List.replicate (N - 1) 0`. -/
theorem isZLRSRep_unit_of_le_order_of_lead_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) (hc : paperCoeff E (s + 1) ≤ s) {N : ℕ} (hN1 : 1 ≤ N)
    (hNL : N ≤ E.order) :
    IsZLRSRep s E (1 :: List.replicate (N - 1) 0) ∧
      evalSeq G (1 :: List.replicate (N - 1) 0) = N := by
  refine ⟨IsZLRSRep.cond1 (N - 1), ?_⟩
  rw [evalSeq_one_cons_replicate_zero, Nat.sub_add_cancel hN1,
    hG.eq_self_of_le_order hc hN1 hNL]

/-- Existence of a legal decomposition on `1 ≤ N ≤ E.order` when `c_{s+1} ≤ s`. -/
theorem exists_isZLRSRep_of_le_order_of_lead_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    (hG : IsZLRS s E G) (hc : paperCoeff E (s + 1) ≤ s) {N : ℕ} (hN1 : 1 ≤ N)
    (hNL : N ≤ E.order) :
    ∃ a : List ℕ, IsZLRSRep s E a ∧ evalSeq G a = N :=
  ⟨1 :: List.replicate (N - 1) 0, isZLRSRep_unit_of_le_order_of_lead_le hG hc hN1 hNL⟩

/-- The general `1`-deep order-`3` recurrence `G_{n+1} = c₁ G_{n-1} + c₂ G_{n-2}`. -/
def oneDeepGenRec (c₁ c₂ : ℕ) : LinearRecurrence ℕ :=
  ofPaperCoeffs 3 (fun k ↦ if k = 2 then c₁ else if k = 3 then c₂ else 0)

/-- Definitional specification of `oneDeepGenRec`. -/
theorem oneDeepGenRec_def (c₁ c₂ : ℕ) :
    oneDeepGenRec c₁ c₂ =
      ofPaperCoeffs 3 (fun k ↦ if k = 2 then c₁ else if k = 3 then c₂ else 0) := by rfl

/-- `oneDeepGenRec c₁ c₂` has order `3`. -/
@[simp]
theorem oneDeepGenRec_order (c₁ c₂ : ℕ) : (oneDeepGenRec c₁ c₂).order = 3 := by
  rw [oneDeepGenRec_def, ofPaperCoeffs_order]

/-- First paper coefficient of `oneDeepGenRec c₁ c₂` vanishes. -/
@[simp]
theorem paperCoeff_oneDeepGenRec_one (c₁ c₂ : ℕ) : paperCoeff (oneDeepGenRec c₁ c₂) 1 = 0 := by
  rw [oneDeepGenRec_def, paperCoeff_ofPaperCoeffs]; simp

/-- Second paper coefficient of `oneDeepGenRec c₁ c₂` equals `c₁`. -/
@[simp]
theorem paperCoeff_oneDeepGenRec_two (c₁ c₂ : ℕ) : paperCoeff (oneDeepGenRec c₁ c₂) 2 = c₁ := by
  rw [oneDeepGenRec_def, paperCoeff_ofPaperCoeffs]; simp

/-- Third paper coefficient of `oneDeepGenRec c₁ c₂` equals `c₂`. -/
@[simp]
theorem paperCoeff_oneDeepGenRec_three (c₁ c₂ : ℕ) : paperCoeff (oneDeepGenRec c₁ c₂) 3 = c₂ := by
  rw [oneDeepGenRec_def, paperCoeff_ofPaperCoeffs]; simp

/-- Whenever `0 < c₁` and `0 < c₂`, `oneDeepGenRec c₁ c₂` is a `1`-deep ZLRR. -/
theorem isZLRR_oneDeepGenRec {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsZLRR 1 (oneDeepGenRec c₁ c₂) := by
  rw [oneDeepGenRec_def]
  refine isZLRR_ofPaperCoeffs (by decide)
    (fun i hi1 hi2 ↦ by simp [show i = 1 by omega])
    (by simp; omega) (by simp; omega) ?_
  have hsupp :
      ((Finset.Icc 1 3).filter fun i ↦
        (if i = 2 then c₁ else if i = 3 then c₂ else 0) ≠ 0) = ({2, 3} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with
      rfl | rfl | rfl | rfl | hi <;> simp <;> omega
  rw [hsupp]
  decide

/-- `zlrsSeq 1 (oneDeepGenRec c₁ c₂) 1 = 1`. -/
theorem zlrsSeq_oneDeepGenRec_one (c₁ c₂ : ℕ) : zlrsSeq 1 (oneDeepGenRec c₁ c₂) 1 = 1 :=
  zlrsSeq_one 1 (oneDeepGenRec c₁ c₂)

/-- `zlrsSeq 1 (oneDeepGenRec c₁ c₂) 2 = 2`. -/
theorem zlrsSeq_oneDeepGenRec_two (c₁ c₂ : ℕ) : zlrsSeq 1 (oneDeepGenRec c₁ c₂) 2 = 2 :=
  zlrsSeq_of_le_succ (by omega) le_rfl

/-- For `1 < c₁`, the third term of `zlrsSeq 1 (oneDeepGenRec c₁ c₂)` is `c₁ + 1`. -/
theorem zlrsSeq_oneDeepGenRec_three {c₁ c₂ : ℕ} (hc₁ : 1 < c₁) :
    zlrsSeq 1 (oneDeepGenRec c₁ c₂) 3 = c₁ + 1 := by
  rw [zlrsSeq_of_mid le_rfl (by simp)]
  simp [show ¬ (c₁ ≤ 1) by omega]

/-- Because `oneDeepGenRec c₁ c₂` has order `3`, index `n = 4` already follows the homogeneous
recurrence `G_4 = c₁ G_2 + c₂ G_1 = 2 * c₁ + c₂`. -/
theorem zlrsSeq_oneDeepGenRec_four (c₁ c₂ : ℕ) :
    zlrsSeq 1 (oneDeepGenRec c₁ c₂) 4 = 2 * c₁ + c₂ := by
  rw [zlrsSeq_of_order_lt (by omega) (by simp), oneDeepGenRec_order]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [zlrsSeq_oneDeepGenRec_two, mul_comm]

/-- Discrepancy witness for `oneDeepGenRec c₁ c₂`: `G_4 = 2 * c₁ + c₂ ≠ 2 * c₁ + c₂ + 1`. -/
theorem zlrsSeq_oneDeepGenRec_four_ne (c₁ c₂ : ℕ) :
    zlrsSeq 1 (oneDeepGenRec c₁ c₂) 4 ≠ 2 * c₁ + c₂ + 1 := by
  rw [zlrsSeq_oneDeepGenRec_four]; omega

/-- Every legal `1`-deep decomposition of length at most `2` for `oneDeepGenRec c₁ c₂` (`1 < c₁`)
evaluates to strictly less than `G_3 = c₁ + 1`, confirming that `c₁ + 1` is the smallest positive
integer that cannot be legally decomposed using only `G_1` and `G_2`. -/
theorem evalSeq_oneDeepGenRec_lt_of_length_le_two {c₁ : ℕ} (hc₁ : 1 < c₁) (c₂ : ℕ)
    {a : List ℕ} (ha : IsZLRSRep 1 (oneDeepGenRec c₁ c₂) a) (hlen : a.length ≤ 2) :
    evalSeq (zlrsSeq 1 (oneDeepGenRec c₁ c₂)) a < c₁ + 1 := by
  have hG2 : zlrsSeq 1 (oneDeepGenRec c₁ c₂) 2 = 2 := zlrsSeq_oneDeepGenRec_two c₁ c₂
  cases ha with
  | nil => simp
  | cond1 k =>
    simp only [List.length_cons, List.length_replicate] at hlen
    rw [evalSeq_one_cons_replicate_zero]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hG2] <;> omega
  | @cond2 m hsm hmL =>
    rw [oneDeepGenRec_order] at hmL
    obtain rfl : m = 2 := by omega
    simp [List.range_succ, hG2]
  | @cond3 p b l t hs hp hb _ =>
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_replicate] at hlen
    obtain ⟨rfl, rfl, ht0⟩ : p = 1 ∧ l = 0 ∧ t.length = 0 := by omega
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht0
    simp only [Nat.reduceAdd, paperCoeff_oneDeepGenRec_two] at hb
    simp [List.range_succ, hG2]; omega

/-- Every legal `1`-deep decomposition of length at most `3` for `oneDeepGenRec c₁ c₂` (`1 < c₁`)
evaluates to strictly less than `G_4 = 2 * c₁ + c₂`, confirming that `2 * c₁ + c₂` cannot be
legally decomposed using only `G_1, G_2, G_3`. -/
theorem evalSeq_oneDeepGenRec_lt_of_length_le_three {c₁ : ℕ} (hc₁ : 1 < c₁) (c₂ : ℕ)
    {a : List ℕ} (ha : IsZLRSRep 1 (oneDeepGenRec c₁ c₂) a) (hlen : a.length ≤ 3) :
    evalSeq (zlrsSeq 1 (oneDeepGenRec c₁ c₂)) a < 2 * c₁ + c₂ := by
  have hG2 : zlrsSeq 1 (oneDeepGenRec c₁ c₂) 2 = 2 := zlrsSeq_oneDeepGenRec_two c₁ c₂
  have hG3 : zlrsSeq 1 (oneDeepGenRec c₁ c₂) 3 = c₁ + 1 := zlrsSeq_oneDeepGenRec_three hc₁
  induction ha with
  | nil => simp; omega
  | cond1 k =>
    simp only [List.length_cons, List.length_replicate] at hlen
    rw [evalSeq_one_cons_replicate_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp; omega
    · simp [hG2]; omega
    · simp [hG3]; omega
  | @cond2 m hsm hmL =>
    rw [oneDeepGenRec_order] at hmL
    obtain rfl : m = 2 := by omega
    simp [List.range_succ, hG2]; omega
  | @cond3 p b l t hs hp hb ht _ =>
    rw [oneDeepGenRec_order] at hp
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_replicate] at hlen
    rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
    · simp only [Nat.reduceAdd, paperCoeff_oneDeepGenRec_two] at hb
      rcases (by omega : l + t.length = 0 ∨ l + t.length = 1) with hlt0 | hlt1
      · obtain ⟨rfl, ht0⟩ : l = 0 ∧ t.length = 0 := by omega
        obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht0
        simp [List.range_succ, hG2]; omega
      · rcases (by omega : l = 1 ∧ t.length = 0 ∨ l = 0 ∧ t.length = 1) with
          ⟨rfl, ht0⟩ | ⟨rfl, ht1⟩
        · obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht0
          simp [List.range_succ, hG2, hG3]; omega
        · have ht_val : evalSeq (zlrsSeq 1 (oneDeepGenRec c₁ c₂)) t ≤ 1 := by
            cases ht with
            | nil => simp at ht1
            | cond1 k =>
              simp only [List.length_cons, List.length_replicate] at ht1
              obtain rfl : k = 0 := by omega
              simp
            | cond2 hsm _ => simp only [List.length_map, List.length_range] at ht1; omega
            | cond3 hs' _ _ _ =>
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_cons] at ht1
              omega
          simp only [List.range_one, List.map_cons, paperCoeff_oneDeepGenRec_one, List.map_nil,
            List.replicate_zero, List.cons_append, List.nil_append, evalSeq_cons,
            List.length_cons, ht1, zero_mul, zero_add]
          rw [hG2]; omega
    · simp only [Nat.reduceAdd, paperCoeff_oneDeepGenRec_three] at hb
      obtain ⟨rfl, ht0⟩ : l = 0 ∧ t.length = 0 := by omega
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht0
      simp [List.range_succ, hG2, hG3]; omega

/-- The `1`-deep ZLRR `G_{n+1} = 2 G_{n-1} + 2 G_{n-2}` (`s = 1, L = 3, c_2 = c_3 = 2`). -/
def exTwoTwoRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 3 (fun k ↦ if k = 2 ∨ k = 3 then 2 else 0)

/-- Definitional specification of `exTwoTwoRec`. -/
theorem exTwoTwoRec_def :
    exTwoTwoRec = ofPaperCoeffs 3 (fun k ↦ if k = 2 ∨ k = 3 then 2 else 0) := by rfl

/-- `exTwoTwoRec` has order `3`. -/
@[simp]
theorem exTwoTwoRec_order : exTwoTwoRec.order = 3 := by
  rw [exTwoTwoRec_def, ofPaperCoeffs_order]

/-- `exTwoTwoRec` is a `1`-deep ZLRR. -/
instance instIsZLRR_exTwoTwoRec : IsZLRR 1 exTwoTwoRec := by
  rw [exTwoTwoRec_def]
  exact isZLRR_ofPaperCoeffs (by decide) (fun i hi1 hi2 ↦ by simp [show i = 1 by omega])
    (by decide) (by decide) (by decide)

/-- The first ten terms of `zlrsSeq 1 exTwoTwoRec` are `[1, 2, 3, 6, 10, 18, 32, 56, 100, 176]`. -/
theorem exTwoTwoRec_zlrsSeq_values :
    (List.range 10).map (fun i ↦ zlrsSeq 1 exTwoTwoRec (i + 1)) =
      [1, 2, 3, 6, 10, 18, 32, 56, 100, 176] := by
  have h1 : zlrsSeq 1 exTwoTwoRec 1 = 1 := zlrsSeq_one 1 exTwoTwoRec
  have h2 : zlrsSeq 1 exTwoTwoRec 2 = 2 := zlrsSeq_of_le_succ (by omega) le_rfl
  have hc1 : paperCoeff exTwoTwoRec 1 = 0 := by
    rw [exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]; decide
  have hc2 : paperCoeff exTwoTwoRec 2 = 2 := by
    rw [exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]; decide
  have hc3 : paperCoeff exTwoTwoRec 3 = 2 := by
    rw [exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]; decide
  have h3 : zlrsSeq 1 exTwoTwoRec 3 = 3 := by
    rw [zlrsSeq_of_mid (by omega) (by simp)]
    simp [hc2, h1]
  have hstep : ∀ n, 4 ≤ n →
      zlrsSeq 1 exTwoTwoRec n =
        2 * zlrsSeq 1 exTwoTwoRec (n - 2) + 2 * zlrsSeq 1 exTwoTwoRec (n - 3) := by
    intro n hn
    rw [zlrsSeq_of_order_lt (by omega) (by simp; omega)]
    have hIcc : Finset.Icc 1 exTwoTwoRec.order = ({1, 2, 3} : Finset ℕ) := by
      rw [exTwoTwoRec_order]; decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hc1, hc2, hc3, zero_mul, zero_add]
  have h4 : zlrsSeq 1 exTwoTwoRec 4 = 6 := by rw [hstep 4 (by omega), h2, h1]
  have h5 : zlrsSeq 1 exTwoTwoRec 5 = 10 := by rw [hstep 5 (by omega), h3, h2]
  have h6 : zlrsSeq 1 exTwoTwoRec 6 = 18 := by rw [hstep 6 (by omega), h4, h3]
  have h7 : zlrsSeq 1 exTwoTwoRec 7 = 32 := by rw [hstep 7 (by omega), h5, h4]
  have h8 : zlrsSeq 1 exTwoTwoRec 8 = 56 := by rw [hstep 8 (by omega), h6, h5]
  have h9 : zlrsSeq 1 exTwoTwoRec 9 = 100 := by rw [hstep 9 (by omega), h7, h6]
  have h10 : zlrsSeq 1 exTwoTwoRec 10 = 176 := by rw [hstep 10 (by omega), h8, h7]
  simp [List.range_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Intermediate greedy remainder `20 = 2 * G_5` (`[0, 2, 0, 0, 0, 0]`) for `exTwoTwoRec`. -/
theorem exTwoTwoRec_20_decomp :
    IsZLRSRep 1 exTwoTwoRec [0, 2, 0, 0, 0, 0] ∧
      evalSeq (zlrsSeq 1 exTwoTwoRec) [0, 2, 0, 0, 0, 0] = 20 := by
  have hmap : (List.range 2).map (fun i ↦ paperCoeff exTwoTwoRec (i + 1)) = [0, 2] := by
    simp [List.range_succ, exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]
  have hc3 : paperCoeff exTwoTwoRec 3 = 2 := by
    rw [exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]; decide
  constructor
  · have htail := IsZLRSRep.cond3 (s := 1) (E := exTwoTwoRec) (p := 2) (b := 0) (l := 3)
      (t := []) (by omega) (by simp) (by rw [hc3]; omega) IsZLRSRep.nil
    rw [hmap] at htail
    simpa using htail
  · have hvals := exTwoTwoRec_zlrsSeq_values
    have h5 : zlrsSeq 1 exTwoTwoRec 5 = 10 := by
      have := congrArg (fun l ↦ l[4]?) hvals; simpa using this
    simp [h5]

/-- Legal greedy decomposition `164 = 2 * G_8 + G_7 + 2 * G_5` (`[0, 2, 1, 0, 2, 0, 0, 0, 0]`) for
`exTwoTwoRec`. -/
theorem exTwoTwoRec_164_decomp :
    IsZLRSRep 1 exTwoTwoRec [0, 2, 1, 0, 2, 0, 0, 0, 0] ∧
      evalSeq (zlrsSeq 1 exTwoTwoRec) [0, 2, 1, 0, 2, 0, 0, 0, 0] = 164 := by
  have hmap : (List.range 2).map (fun i ↦ paperCoeff exTwoTwoRec (i + 1)) = [0, 2] := by
    simp [List.range_succ, exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]
  have hc3 : paperCoeff exTwoTwoRec 3 = 2 := by
    rw [exTwoTwoRec_def, paperCoeff_ofPaperCoeffs]; decide
  constructor
  · have h20 := exTwoTwoRec_20_decomp.1
    have hfull := IsZLRSRep.cond3 (s := 1) (E := exTwoTwoRec) (p := 2) (b := 1) (l := 0)
      (t := [0, 2, 0, 0, 0, 0]) (by omega) (by simp) (by rw [hc3]; omega) h20
    rw [hmap] at hfull
    simpa using hfull
  · have hvals := exTwoTwoRec_zlrsSeq_values
    have h8 : zlrsSeq 1 exTwoTwoRec 8 = 56 := by
      have := congrArg (fun l ↦ l[7]?) hvals; simpa using this
    have h7 : zlrsSeq 1 exTwoTwoRec 7 = 32 := by
      have := congrArg (fun l ↦ l[6]?) hvals; simpa using this
    have h5 : zlrsSeq 1 exTwoTwoRec 5 = 10 := by
      have := congrArg (fun l ↦ l[4]?) hvals; simpa using this
    simp [h8, h7, h5]

/-! ### Length-Bounded Greedy Strong Induction and Generalized Zeckendorf for ZLRSes -/

private def prefixEval (E : LinearRecurrence ℕ) (G : ℕ → ℕ) (t q : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 q, paperCoeff E i * G (t + 1 - i)

private theorem prefixEval_eq_zero_of_le {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E]
    (G : ℕ → ℕ) (t : ℕ) {q : ℕ} (hq : q ≤ s) : prefixEval E G t q = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [IsZLRR.zero_prefix i hi.1 (le_trans hi.2 hq), zero_mul]

private theorem prefixEval_succ (E : LinearRecurrence ℕ) (G : ℕ → ℕ) (t q : ℕ) :
    prefixEval E G t (q + 1) = prefixEval E G t q + paperCoeff E (q + 1) * G (t - q) := by
  rw [prefixEval, prefixEval, Finset.sum_Icc_succ_top (Nat.le_add_left 1 q),
    show t + 1 - (q + 1) = t - q by omega]

private theorem sum_Ico_eq_prefixEval {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E]
    (G : ℕ → ℕ) {t : ℕ} (hst : s ≤ t) :
    ∑ i ∈ Finset.Ico (s + 1) (t + 1), paperCoeff E i * G (t + 1 - i) = prefixEval E G t t := by
  have hunion : Finset.Icc 1 t = Finset.Icc 1 s ∪ Finset.Ico (s + 1) (t + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Ico (s + 1) (t + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_Icc] at hi1; rw [Finset.mem_Ico] at hi2; omega
  rw [prefixEval, hunion, Finset.sum_union hdisj, ← prefixEval,
    prefixEval_eq_zero_of_le G t le_rfl, zero_add]

/-- Core length-bounded greedy strong induction for `s`-deep Zero Linear Recurrence Sequences:
for every `k ≥ 1` and `N < G k`, there exists a legal `s`-deep ZLRS decomposition `a` of `N` with
`a.length ≤ k - 1`. -/
theorem IsZLRS.exists_isZLRSRep_of_lt {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E]
    {G : ℕ → ℕ} (hG : IsZLRS s E G) :
    ∀ {N k : ℕ}, 1 ≤ k → N < G k →
      ∃ a : List ℕ, IsZLRSRep s E a ∧ evalSeq G a = N ∧ a.length ≤ k - 1 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro k hk1 hNk
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact ⟨[], IsZLRSRep.nil, evalSeq_nil G, Nat.zero_le _⟩
    · have hex : ∃ j, 1 ≤ j ∧ N < G j := ⟨k, hk1, hNk⟩
      have hG1 : G 1 ≤ N := by rw [hG.init_small 1 le_rfl (Nat.le_add_left 1 s)]; exact hNpos
      let t := firstGtIndex G N
      have ht1 : 1 ≤ t := one_le_firstGtIndex hex hG1
      have hGt_le : G t ≤ N := le_of_le_firstGtIndex G N ht1 le_rfl
      have htk : t ≤ k - 1 := by
        have hlt : t < k := by
          by_contra hle
          have := le_of_le_firstGtIndex G N hk1 (by omega)
          omega
        omega
      have hN_lt_succ : N < G (t + 1) := lt_succ_firstGtIndex hex
      rcases eq_or_lt_of_le hGt_le with hGt_eq | hGt_lt
      · refine ⟨1 :: List.replicate (t - 1) 0, IsZLRSRep.cond1 (t - 1), ?_, by simp; omega⟩
        rw [evalSeq_one_cons_replicate_zero, Nat.sub_add_cancel ht1, hGt_eq]
      · have hst : s + 1 ≤ t := by
          by_contra hts
          have h1 := hG.init_small t ht1 (by omega)
          have h2 := hG.init_small (t + 1) (by omega) (by omega)
          omega
        suffices hmain : N < prefixEval E G t (min t E.order) →
            ∃ a : List ℕ, IsZLRSRep s E a ∧ evalSeq G a = N ∧ a.length ≤ k - 1 by
          rcases lt_or_ge t E.order with htL | hLt
          · have hs_lt : ¬ (paperCoeff E (s + 1) ≤ s) := fun hc ↦ by
              have h1 : G t = t := hG.eq_self_of_le_order hc (n := t) ht1 (by omega)
              have h2 : G (t + 1) = t + 1 :=
                hG.eq_self_of_le_order hc (n := t + 1) (by omega) (by omega)
              omega
            have hmid := hG.init_mid (t + 1) (by omega) (by omega)
            simp only [hs_lt, ↓reduceIte, sum_Ico_eq_prefixEval G (by omega : s ≤ t)] at hmid
            rcases eq_or_lt_of_le (by omega : N ≤ prefixEval E G t t) with hN_eq | hN_lt_Pt
            · refine ⟨(List.range t).map (fun i ↦ paperCoeff E (i + 1)),
                IsZLRSRep.cond2 (by omega) htL, ?_, by simp [htk]⟩
              rw [evalSeq_prefixCoeffs, ← prefixEval, hN_eq]
            · exact hmain (by rwa [Nat.min_eq_left htL.le])
          · have hrec := hG.eq_rec_of_order_lt (by omega : E.order < t + 1)
            exact hmain (by rw [Nat.min_eq_right hLt, prefixEval, ← hrec]; exact hN_lt_succ)
        intro hN_lt_Pm
        let m := min t E.order
        change N < prefixEval E G t m at hN_lt_Pm
        have hsm : s + 1 ≤ m := le_min hst IsZLRR.succ_le_order
        have hPs : prefixEval E G t s ≤ N := by
          rw [prefixEval_eq_zero_of_le G t le_rfl]; exact Nat.zero_le N
        let p := Nat.findGreatest (fun q ↦ prefixEval E G t q ≤ N) m
        have hsp : s ≤ p := Nat.le_findGreatest (by omega : s ≤ m) hPs
        have hpm_le : p ≤ m := Nat.findGreatest_le m
        have hPp_le : prefixEval E G t p ≤ N :=
          Nat.findGreatest_spec (P := fun q ↦ prefixEval E G t q ≤ N) (by omega : s ≤ m) hPs
        have hpm : p < m := lt_of_le_of_ne hpm_le fun heq ↦ by rw [heq] at hPp_le; omega
        have hpL : p < E.order := lt_of_lt_of_le hpm (min_le_right t E.order)
        have hpt : p < t := lt_of_lt_of_le hpm (min_le_left t E.order)
        have hN_lt_Pp1 : N < prefixEval E G t (p + 1) := by
          have hnot := Nat.findGreatest_is_greatest (P := fun q ↦ prefixEval E G t q ≤ N)
            (lt_add_one p) (by omega : p + 1 ≤ m)
          omega
        rw [prefixEval_succ] at hN_lt_Pp1
        let D := N - prefixEval E G t p
        have hGtp_pos : 0 < G (t - p) := hG.pos (t - p) (by omega)
        let b := D / G (t - p)
        let r := D % G (t - p)
        have hb : b < paperCoeff E (p + 1) := by
          rw [Nat.div_lt_iff_lt_mul hGtp_pos]; omega
        have hr_lt_G : r < G (t - p) := Nat.mod_lt D hGtp_pos
        have hGtp_le_N : G (t - p) ≤ N := le_of_le_firstGtIndex G N (by omega) (by omega)
        obtain ⟨u, hu_rep, hu_eval, hu_len⟩ :=
          ih r (lt_of_lt_of_le hr_lt_G hGtp_le_N) (by omega : 1 ≤ t - p) hr_lt_G
        let l := t - p - 1 - u.length
        refine ⟨(List.range p).map (fun i ↦ paperCoeff E (i + 1)) ++
            b :: List.replicate l 0 ++ u,
          IsZLRSRep.cond3 hsp hpL hb hu_rep, ?_, ?_⟩
        · have hv_len : (b :: (List.replicate l 0 ++ u)).length = t - p := by
            simp only [List.length_cons, List.length_append, List.length_replicate]; omega
          have hv_eval : evalSeq G (b :: (List.replicate l 0 ++ u)) = D := by
            rw [evalSeq_cons, evalSeq_replicate_zero_append, hu_eval]
            simp only [List.length_append, List.length_replicate]
            rw [show l + u.length + 1 = t - p by omega]
            have hdiv := Nat.div_add_mod D (G (t - p))
            rw [mul_comm] at hdiv; exact hdiv
          rw [List.append_assoc, List.cons_append, evalSeq_prefixCoeffs_append, hv_len,
            show p + (t - p) = t by omega, ← prefixEval, hv_eval]
          omega
        · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
            List.length_replicate]
          omega

/-- Generalized Zeckendorf's theorem for `s`-deep Zero Linear Recurrence Sequences: under the
non-constancy condition `1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1`, every non-negative integer `N`
admits a legal `s`-deep ZLRS decomposition. -/
theorem generalized_zeckendorf_zlrs {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E]
    {G : ℕ → ℕ} (hG : IsZLRS s E G)
    (hdeg : 1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) (N : ℕ) :
    ∃ a : List ℕ, IsZLRSRep s E a ∧ evalSeq G a = N := by
  obtain ⟨k, hk1, hNk⟩ := hG.unbounded hdeg N
  obtain ⟨a, ha, heval, _⟩ := hG.exists_isZLRSRep_of_lt hk1 hNk
  exact ⟨a, ha, heval⟩

/-- Unconditional Generalized Zeckendorf's theorem for strictly zero-leading (`1 ≤ s`) Zero Linear
Recurrence Sequences: for every `s ≥ 1`, every non-negative integer `N` admits a legal `s`-deep
ZLRS decomposition with no auxiliary non-degeneracy hypothesis. -/
theorem generalized_zeckendorf_zlrs_of_pos {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E]
    {G : ℕ → ℕ} (hG : IsZLRS s E G) (hs : 1 ≤ s) (N : ℕ) :
    ∃ a : List ℕ, IsZLRSRep s E a ∧ evalSeq G a = N :=
  generalized_zeckendorf_zlrs hG (Or.inl hs) N

/-- For `1 < c₁` and `0 < c₂`, a non-negative integer `N` admits a legal `1`-deep decomposition of
length at most `2` for `oneDeepGenRec c₁ c₂` if and only if `N < c₁ + 1` (`= G_3`). -/
theorem exists_isZLRSRep_oneDeepGenRec_length_le_two_iff {c₁ c₂ : ℕ} (hc₁ : 1 < c₁)
    (hc₂ : 0 < c₂) (N : ℕ) :
    (∃ a : List ℕ, IsZLRSRep 1 (oneDeepGenRec c₁ c₂) a ∧
        evalSeq (zlrsSeq 1 (oneDeepGenRec c₁ c₂)) a = N ∧ a.length ≤ 2) ↔
      N < c₁ + 1 := by
  refine ⟨fun ⟨a, ha, heval, hlen⟩ ↦
      heval ▸ evalSeq_oneDeepGenRec_lt_of_length_le_two hc₁ c₂ ha hlen,
    fun hN ↦ ?_⟩
  let _ : IsZLRR 1 (oneDeepGenRec c₁ c₂) := isZLRR_oneDeepGenRec (by omega) hc₂
  rw [← zlrsSeq_oneDeepGenRec_three (c₂ := c₂) hc₁] at hN
  exact (instIsZLRS_zlrsSeq 1 (oneDeepGenRec c₁ c₂)).exists_isZLRSRep_of_lt (by omega : 1 ≤ 3) hN

/-- For `1 < c₁` and `0 < c₂`, a non-negative integer `N` admits a legal `1`-deep decomposition of
length at most `3` for `oneDeepGenRec c₁ c₂` if and only if `N < 2 * c₁ + c₂` (`= G_4`). -/
theorem exists_isZLRSRep_oneDeepGenRec_length_le_three_iff {c₁ c₂ : ℕ} (hc₁ : 1 < c₁)
    (hc₂ : 0 < c₂) (N : ℕ) :
    (∃ a : List ℕ, IsZLRSRep 1 (oneDeepGenRec c₁ c₂) a ∧
        evalSeq (zlrsSeq 1 (oneDeepGenRec c₁ c₂)) a = N ∧ a.length ≤ 3) ↔
      N < 2 * c₁ + c₂ := by
  refine ⟨fun ⟨a, ha, heval, hlen⟩ ↦
      heval ▸ evalSeq_oneDeepGenRec_lt_of_length_le_three hc₁ c₂ ha hlen,
    fun hN ↦ ?_⟩
  let _ : IsZLRR 1 (oneDeepGenRec c₁ c₂) := isZLRR_oneDeepGenRec (by omega) hc₂
  rw [← zlrsSeq_oneDeepGenRec_four c₁ c₂] at hN
  exact (instIsZLRS_zlrsSeq 1 (oneDeepGenRec c₁ c₂)).exists_isZLRSRep_of_lt (by omega : 1 ≤ 4) hN

/-! ### Sharpness at the Degenerate `s = 0, L = 1, c_1 = 1` Boundary -/

/-- The constant recurrence `G_{n+1} = G_n` (`L = 1, c_1 = 1`) is a valid `0`-deep ZLRR. -/
instance instIsZLRR_zero_ofPaperCoeffs_one : IsZLRR 0 (ofPaperCoeffs 1 (fun _ ↦ 1)) :=
  isZLRR_zero_of_isPLRR isPLRR_ofPaperCoeffs_one

/-- Every legal `0`-deep ZLRS decomposition for `ofPaperCoeffs 1 (fun _ ↦ 1)` evaluates to at most
`1` under any `0`-deep ZLRS `G` for `ofPaperCoeffs 1 (fun _ ↦ 1)`. -/
theorem IsZLRS.evalSeq_ofPaperCoeffs_one_le_one {G : ℕ → ℕ}
    (hG : IsZLRS 0 (ofPaperCoeffs 1 (fun _ ↦ 1)) G) {a : List ℕ}
    (ha : IsZLRSRep 0 (ofPaperCoeffs 1 (fun _ ↦ 1)) a) : evalSeq G a ≤ 1 := by
  have hG_eq : ∀ n, 1 ≤ n → G n = 1 := fun n hn ↦ by
    rw [hG.eq_zlrsSeq n hn, zlrsSeq_zero_eq_plrsSeq (by simp), plrsSeq_ofPaperCoeffs_one hn]
  induction ha with
  | nil => simp
  | cond1 k => rw [evalSeq_one_cons_replicate_zero, hG_eq (k + 1) (Nat.succ_pos k)]
  | cond2 hsm hmL => simp only [ofPaperCoeffs_order] at hmL; omega
  | @cond3 p b l t _ hp hb _ ih =>
    simp only [ofPaperCoeffs_order] at hp
    obtain rfl : p = 0 := by omega
    simp only [Nat.zero_add, paperCoeff_ofPaperCoeffs_of_mem _ le_rfl le_rfl] at hb
    obtain rfl : b = 0 := by omega
    simpa [List.cons_append, evalSeq_cons, evalSeq_replicate_zero_append] using ih

/-- Every legal `0`-deep ZLRS decomposition for `ofPaperCoeffs 1 (fun _ ↦ 1)` evaluates to at most
`1` on `zlrsSeq 0 (ofPaperCoeffs 1 (fun _ ↦ 1))`. -/
theorem evalSeq_zlrsSeq_zero_ofPaperCoeffs_one_le_one {a : List ℕ}
    (ha : IsZLRSRep 0 (ofPaperCoeffs 1 (fun _ ↦ 1)) a) :
    evalSeq (zlrsSeq 0 (ofPaperCoeffs 1 (fun _ ↦ 1))) a ≤ 1 :=
  (instIsZLRS_zlrsSeq 0 (ofPaperCoeffs 1 (fun _ ↦ 1))).evalSeq_ofPaperCoeffs_one_le_one ha

/-- Sharpness counterexample at `s = 0, L = 1, c_1 = 1`: `N = 2` has no legal `0`-deep ZLRS
decomposition for `ofPaperCoeffs 1 (fun _ ↦ 1)`. -/
theorem not_exists_isZLRSRep_zero_ofPaperCoeffs_one_two :
    ¬ ∃ a : List ℕ, IsZLRSRep 0 (ofPaperCoeffs 1 (fun _ ↦ 1)) a ∧
      evalSeq (zlrsSeq 0 (ofPaperCoeffs 1 (fun _ ↦ 1))) a = 2 := by
  rintro ⟨a, ha, heval⟩
  have hle := evalSeq_zlrsSeq_zero_ofPaperCoeffs_one_le_one ha
  omega

end Papers.arxiv_2001_08455
