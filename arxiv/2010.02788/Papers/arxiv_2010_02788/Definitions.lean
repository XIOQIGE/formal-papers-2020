module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Tactic.Linarith

/-!
# Definitions and Counting Functions for Multiplicity-Bounded Partitions

This module introduces the partition counting functions and combinatorial sets studied in
Herden, Sepanski, Stanfill, Hammon, Henningsen, Ickes, Marchena Menendez, Poe, Ruiz, and Smith,
*Counting the parts divisible by $k$ in all the partitions of $n$ whose parts have multiplicity
less than $k$* (`arXiv:2010.02788`, Sections 2–3.1).

## Main declarations

* `Papers.arxiv_2010_02788.divisiblePartCount` ($a_k(n)$): total number (with multiplicity) of
  parts divisible by $k$ across all partitions of $n$ in which each part has multiplicity strictly
  less than $k$.
* `Papers.arxiv_2010_02788.oneDivisibleBaseMultDiv` ($b_{k,0}(n)$) and
  `Papers.arxiv_2010_02788.oneDivisibleBaseMultNotDiv` ($b_{k,1}(n)$): counts of partitions of $n$
  having exactly one distinct part divisible by $k$, whose multiplicity is respectively divisible
  or not divisible by $k$.
* `Papers.arxiv_2010_02788.oneHighMultBaseDiv` ($c_{k,0}(n)$) and
  `Papers.arxiv_2010_02788.oneHighMultBaseNotDiv` ($c_{k,1}(n)$): counts of partitions of $n$
  having exactly one distinct part with multiplicity at least $k$, whose base is respectively
  divisible or not divisible by $k$.
* `Papers.arxiv_2010_02788.divisiblePartTriples` ($A_k(n)$),
  `Papers.arxiv_2010_02788.highMultDivisibleTriples` ($A'_k(n)$),
  `Papers.arxiv_2010_02788.oneDivisibleBaseMultDivSet` ($B_{k,0}(n)$),
  `Papers.arxiv_2010_02788.oneDivisibleBaseMultNotDivSet` ($B_{k,1}(n)$),
  `Papers.arxiv_2010_02788.oneHighMultBaseDivSet` ($C_{k,0}(n)$),
  `Papers.arxiv_2010_02788.oneHighMultBaseNotDivSet` ($C_{k,1}(n)$): finite sets realizing the
  counting functions, together with their cardinality identities.
* `Papers.arxiv_2010_02788.divisiblePartCount_eq_zero_of_lt`,
  `Papers.arxiv_2010_02788.divisiblePartCount_eq_card_partition_sub`,
  `Papers.arxiv_2010_02788.divisiblePartCount_two_mul`: explicit small-value formulas for $a_k(n)$
  when $n < k$, $k \le n < 2k$, and $n = 2k$ ($k \ge 3$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788`):
* Section 2 (Definitions 2.1–2.3):
  `divisiblePartCount`, `oneDivisibleBaseMultDiv`, `oneDivisibleBaseMultNotDiv`,
  `oneHighMultBaseDiv`, `oneHighMultBaseNotDiv`.
* Section 3.1 (Definitions 3.1–3.3 and cardinality identities):
  `divisiblePartTriples`, `highMultDivisibleTriples`, `oneDivisibleBaseMultDivSet`,
  `oneDivisibleBaseMultNotDivSet`, `oneHighMultBaseDivSet`, `oneHighMultBaseNotDivSet`,
  `card_divisiblePartTriples`, `card_highMultDivisibleTriples`,
  `card_oneDivisibleBaseMultDivSet`, `card_oneDivisibleBaseMultNotDivSet`,
  `card_oneHighMultBaseDivSet`, `card_oneHighMultBaseNotDivSet`.
* Section 5 (Remark 5.1): `divisiblePartCount_eq_zero_of_lt`,
  `divisiblePartCount_eq_card_partition_sub`, `divisiblePartCount_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2010_02788

open Finset Multiset Nat.Partition

/-! ### Partition Statistics and Counting Functions (Section 2) -/

/-- The finset of distinct parts of a partition `p` that are divisible by `k`. -/
def divisibleBases {n : ℕ} (k : ℕ) (p : n.Partition) : Finset ℕ :=
  p.parts.toFinset.filter (k ∣ ·)

lemma divisibleBases_def {n : ℕ} (k : ℕ) (p : n.Partition) :
    divisibleBases k p = p.parts.toFinset.filter (k ∣ ·) := rfl

@[simp, grind =]
lemma mem_divisibleBases {n k a : ℕ} {p : n.Partition} :
    a ∈ divisibleBases k p ↔ a ∈ p.parts ∧ k ∣ a := by
  simp [divisibleBases_def]

/-- The finset of distinct parts of a partition `p` whose multiplicity is at least `k`. -/
def highMultBases {n : ℕ} (k : ℕ) (p : n.Partition) : Finset ℕ :=
  p.parts.toFinset.filter (fun a ↦ k ≤ p.parts.count a)

lemma highMultBases_def {n : ℕ} (k : ℕ) (p : n.Partition) :
    highMultBases k p = p.parts.toFinset.filter (fun a ↦ k ≤ p.parts.count a) := rfl

@[simp, grind =]
lemma mem_highMultBases {n k a : ℕ} {p : n.Partition} :
    a ∈ highMultBases k p ↔ a ∈ p.parts ∧ k ≤ p.parts.count a := by
  simp [highMultBases_def]

/-- The number $a_k(n)$ of parts (counted with multiplicity) divisible by `k` across all
partitions of `n` in which each part has multiplicity strictly less than `k`. -/
def divisiblePartCount (k n : ℕ) : ℕ :=
  ∑ p ∈ countRestricted n k, (p.parts.filter (k ∣ ·)).card

lemma divisiblePartCount_def (k n : ℕ) :
    divisiblePartCount k n = ∑ p ∈ countRestricted n k, (p.parts.filter (k ∣ ·)).card := rfl

/-- The finset $B_{k,0}(n)$ of partitions of `n` with exactly one distinct part divisible by `k`,
whose multiplicity is also divisible by `k`. -/
def oneDivisibleBaseMultDivSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    ∃ a ∈ p.parts.toFinset, k ∣ a ∧ (∀ x ∈ p.parts.toFinset, x ≠ a → ¬ k ∣ x) ∧ k ∣ p.parts.count a

lemma oneDivisibleBaseMultDivSet_def (k n : ℕ) :
    oneDivisibleBaseMultDivSet k n =
      Finset.univ.filter fun p ↦
        ∃ a ∈ p.parts.toFinset, k ∣ a ∧
          (∀ x ∈ p.parts.toFinset, x ≠ a → ¬ k ∣ x) ∧ k ∣ p.parts.count a := rfl

@[simp, grind =]
lemma mem_oneDivisibleBaseMultDivSet {k n : ℕ} {p : n.Partition} :
    p ∈ oneDivisibleBaseMultDivSet k n ↔
      ∃ a ∈ p.parts, k ∣ a ∧ (∀ x ∈ p.parts, x ≠ a → ¬ k ∣ x) ∧ k ∣ p.parts.count a := by
  simp [oneDivisibleBaseMultDivSet_def]

/-- The finset $B_{k,1}(n)$ of partitions of `n` with exactly one distinct part divisible by `k`,
whose multiplicity is not divisible by `k`. -/
def oneDivisibleBaseMultNotDivSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    ∃ a ∈ p.parts.toFinset, k ∣ a ∧
      (∀ x ∈ p.parts.toFinset, x ≠ a → ¬ k ∣ x) ∧ ¬ k ∣ p.parts.count a

lemma oneDivisibleBaseMultNotDivSet_def (k n : ℕ) :
    oneDivisibleBaseMultNotDivSet k n =
      Finset.univ.filter fun p ↦
        ∃ a ∈ p.parts.toFinset, k ∣ a ∧
          (∀ x ∈ p.parts.toFinset, x ≠ a → ¬ k ∣ x) ∧ ¬ k ∣ p.parts.count a := rfl

@[simp, grind =]
lemma mem_oneDivisibleBaseMultNotDivSet {k n : ℕ} {p : n.Partition} :
    p ∈ oneDivisibleBaseMultNotDivSet k n ↔
      ∃ a ∈ p.parts, k ∣ a ∧ (∀ x ∈ p.parts, x ≠ a → ¬ k ∣ x) ∧ ¬ k ∣ p.parts.count a := by
  simp [oneDivisibleBaseMultNotDivSet_def]

/-- The finset $C_{k,0}(n)$ of partitions of `n` with exactly one distinct part having multiplicity
at least `k`, and that part is divisible by `k`. -/
def oneHighMultBaseDivSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    ∃ a ∈ p.parts.toFinset, k ≤ p.parts.count a ∧
      (∀ x ∈ p.parts.toFinset, x ≠ a → p.parts.count x < k) ∧ k ∣ a

lemma oneHighMultBaseDivSet_def (k n : ℕ) :
    oneHighMultBaseDivSet k n =
      Finset.univ.filter fun p ↦
        ∃ a ∈ p.parts.toFinset, k ≤ p.parts.count a ∧
          (∀ x ∈ p.parts.toFinset, x ≠ a → p.parts.count x < k) ∧ k ∣ a := rfl

@[simp, grind =]
lemma mem_oneHighMultBaseDivSet {k n : ℕ} {p : n.Partition} :
    p ∈ oneHighMultBaseDivSet k n ↔
      ∃ a ∈ p.parts, k ≤ p.parts.count a ∧
        (∀ x ∈ p.parts, x ≠ a → p.parts.count x < k) ∧ k ∣ a := by
  simp [oneHighMultBaseDivSet_def]

/-- The finset $C_{k,1}(n)$ of partitions of `n` with exactly one distinct part having multiplicity
at least `k`, and that part is not divisible by `k`. -/
def oneHighMultBaseNotDivSet (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    ∃ a ∈ p.parts.toFinset, k ≤ p.parts.count a ∧
      (∀ x ∈ p.parts.toFinset, x ≠ a → p.parts.count x < k) ∧ ¬ k ∣ a

lemma oneHighMultBaseNotDivSet_def (k n : ℕ) :
    oneHighMultBaseNotDivSet k n =
      Finset.univ.filter fun p ↦
        ∃ a ∈ p.parts.toFinset, k ≤ p.parts.count a ∧
          (∀ x ∈ p.parts.toFinset, x ≠ a → p.parts.count x < k) ∧ ¬ k ∣ a := rfl

@[simp, grind =]
lemma mem_oneHighMultBaseNotDivSet {k n : ℕ} {p : n.Partition} :
    p ∈ oneHighMultBaseNotDivSet k n ↔
      ∃ a ∈ p.parts, k ≤ p.parts.count a ∧
        (∀ x ∈ p.parts, x ≠ a → p.parts.count x < k) ∧ ¬ k ∣ a := by
  simp [oneHighMultBaseNotDivSet_def]

/-- The count $b_{k,0}(n) = |B_{k,0}(n)|$. -/
def oneDivisibleBaseMultDiv (k n : ℕ) : ℕ :=
  (oneDivisibleBaseMultDivSet k n).card

lemma oneDivisibleBaseMultDiv_def (k n : ℕ) :
    oneDivisibleBaseMultDiv k n = (oneDivisibleBaseMultDivSet k n).card := rfl

/-- The count $b_{k,1}(n) = |B_{k,1}(n)|$. -/
def oneDivisibleBaseMultNotDiv (k n : ℕ) : ℕ :=
  (oneDivisibleBaseMultNotDivSet k n).card

lemma oneDivisibleBaseMultNotDiv_def (k n : ℕ) :
    oneDivisibleBaseMultNotDiv k n = (oneDivisibleBaseMultNotDivSet k n).card := rfl

/-- The count $c_{k,0}(n) = |C_{k,0}(n)|$. -/
def oneHighMultBaseDiv (k n : ℕ) : ℕ :=
  (oneHighMultBaseDivSet k n).card

lemma oneHighMultBaseDiv_def (k n : ℕ) :
    oneHighMultBaseDiv k n = (oneHighMultBaseDivSet k n).card := rfl

/-- The count $c_{k,1}(n) = |C_{k,1}(n)|$. -/
def oneHighMultBaseNotDiv (k n : ℕ) : ℕ :=
  (oneHighMultBaseNotDivSet k n).card

lemma oneHighMultBaseNotDiv_def (k n : ℕ) :
    oneHighMultBaseNotDiv k n = (oneHighMultBaseNotDivSet k n).card := rfl

lemma card_oneDivisibleBaseMultDivSet (k n : ℕ) :
    (oneDivisibleBaseMultDivSet k n).card = oneDivisibleBaseMultDiv k n := rfl

lemma card_oneDivisibleBaseMultNotDivSet (k n : ℕ) :
    (oneDivisibleBaseMultNotDivSet k n).card = oneDivisibleBaseMultNotDiv k n := rfl

lemma card_oneHighMultBaseDivSet (k n : ℕ) :
    (oneHighMultBaseDivSet k n).card = oneHighMultBaseDiv k n := rfl

lemma card_oneHighMultBaseNotDivSet (k n : ℕ) :
    (oneHighMultBaseNotDivSet k n).card = oneHighMultBaseNotDiv k n := rfl

/-- Equivalence between the existential characterization of $B_{k,0}(n)$ and the
`divisibleBases` singleton formulation. -/
lemma mem_oneDivisibleBaseMultDivSet_iff_divisibleBases {k n : ℕ} {p : n.Partition} :
    p ∈ oneDivisibleBaseMultDivSet k n ↔
      ∃ a, divisibleBases k p = {a} ∧ k ∣ p.parts.count a := by
  rw [mem_oneDivisibleBaseMultDivSet]
  constructor
  · rintro ⟨a, ha, hka, huniq, hkm⟩
    refine ⟨a, ?_, hkm⟩
    ext x
    simp only [mem_divisibleBases, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ by by_contra hne; exact huniq x hx hne hkx, fun h ↦ h ▸ ⟨ha, hka⟩⟩
  · rintro ⟨a, hsing, hkm⟩
    have ha : a ∈ divisibleBases k p := hsing ▸ Finset.mem_singleton_self a
    rw [mem_divisibleBases] at ha
    refine ⟨a, ha.1, ha.2, fun x hx hne hkx ↦ ?_, hkm⟩
    have hxmem : x ∈ divisibleBases k p := mem_divisibleBases.mpr ⟨hx, hkx⟩
    rw [hsing, Finset.mem_singleton] at hxmem
    exact hne hxmem

/-- Equivalence between the existential characterization of $B_{k,1}(n)$ and the
`divisibleBases` singleton formulation. -/
lemma mem_oneDivisibleBaseMultNotDivSet_iff_divisibleBases {k n : ℕ} {p : n.Partition} :
    p ∈ oneDivisibleBaseMultNotDivSet k n ↔
      ∃ a, divisibleBases k p = {a} ∧ ¬ k ∣ p.parts.count a := by
  rw [mem_oneDivisibleBaseMultNotDivSet]
  constructor
  · rintro ⟨a, ha, hka, huniq, hkm⟩
    refine ⟨a, ?_, hkm⟩
    ext x
    simp only [mem_divisibleBases, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ by by_contra hne; exact huniq x hx hne hkx, fun h ↦ h ▸ ⟨ha, hka⟩⟩
  · rintro ⟨a, hsing, hkm⟩
    have ha : a ∈ divisibleBases k p := hsing ▸ Finset.mem_singleton_self a
    rw [mem_divisibleBases] at ha
    refine ⟨a, ha.1, ha.2, fun x hx hne hkx ↦ ?_, hkm⟩
    have hxmem : x ∈ divisibleBases k p := mem_divisibleBases.mpr ⟨hx, hkx⟩
    rw [hsing, Finset.mem_singleton] at hxmem
    exact hne hxmem

/-- Equivalence between the existential characterization of $C_{k,0}(n)$ and the
`highMultBases` singleton formulation. -/
lemma mem_oneHighMultBaseDivSet_iff_highMultBases {k n : ℕ} {p : n.Partition} :
    p ∈ oneHighMultBaseDivSet k n ↔
      ∃ a, highMultBases k p = {a} ∧ k ∣ a := by
  rw [mem_oneHighMultBaseDivSet]
  constructor
  · rintro ⟨a, ha, hge, hlt, hka⟩
    refine ⟨a, ?_, hka⟩
    ext x
    simp only [mem_highMultBases, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ by by_contra hne; exact absurd (hlt x hx hne) (not_lt.mpr hkx),
      fun h ↦ h ▸ ⟨ha, hge⟩⟩
  · rintro ⟨a, hsing, hka⟩
    have ha : a ∈ highMultBases k p := hsing ▸ Finset.mem_singleton_self a
    rw [mem_highMultBases] at ha
    refine ⟨a, ha.1, ha.2, fun x hx hne ↦ ?_, hka⟩
    by_contra hnotlt
    have hxmem : x ∈ highMultBases k p := mem_highMultBases.mpr ⟨hx, not_lt.mp hnotlt⟩
    rw [hsing, Finset.mem_singleton] at hxmem
    exact hne hxmem

/-- Equivalence between the existential characterization of $C_{k,1}(n)$ and the
`highMultBases` singleton formulation. -/
lemma mem_oneHighMultBaseNotDivSet_iff_highMultBases {k n : ℕ} {p : n.Partition} :
    p ∈ oneHighMultBaseNotDivSet k n ↔
      ∃ a, highMultBases k p = {a} ∧ ¬ k ∣ a := by
  rw [mem_oneHighMultBaseNotDivSet]
  constructor
  · rintro ⟨a, ha, hge, hlt, hka⟩
    refine ⟨a, ?_, hka⟩
    ext x
    simp only [mem_highMultBases, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ by by_contra hne; exact absurd (hlt x hx hne) (not_lt.mpr hkx),
      fun h ↦ h ▸ ⟨ha, hge⟩⟩
  · rintro ⟨a, hsing, hka⟩
    have ha : a ∈ highMultBases k p := hsing ▸ Finset.mem_singleton_self a
    rw [mem_highMultBases] at ha
    refine ⟨a, ha.1, ha.2, fun x hx hne ↦ ?_, hka⟩
    by_contra hnotlt
    have hxmem : x ∈ highMultBases k p := mem_highMultBases.mpr ⟨hx, not_lt.mp hnotlt⟩
    rw [hsing, Finset.mem_singleton] at hxmem
    exact hne hxmem

lemma disjoint_oneDivisibleBaseMultDivSet_notDiv (k n : ℕ) :
    Disjoint (oneDivisibleBaseMultDivSet k n) (oneDivisibleBaseMultNotDivSet k n) := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  rw [mem_oneDivisibleBaseMultDivSet_iff_divisibleBases] at hp0
  rw [mem_oneDivisibleBaseMultNotDivSet_iff_divisibleBases] at hp1
  obtain ⟨a, ha, hda⟩ := hp0
  obtain ⟨b, hb, hdb⟩ := hp1
  have hab : a = b := Finset.singleton_injective (ha.symm.trans hb)
  exact hdb (hab ▸ hda)

lemma disjoint_oneHighMultBaseDivSet_notDiv (k n : ℕ) :
    Disjoint (oneHighMultBaseDivSet k n) (oneHighMultBaseNotDivSet k n) := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  rw [mem_oneHighMultBaseDivSet_iff_highMultBases] at hp0
  rw [mem_oneHighMultBaseNotDivSet_iff_highMultBases] at hp1
  obtain ⟨a, ha, hda⟩ := hp0
  obtain ⟨b, hb, hdb⟩ := hp1
  have hab : a = b := Finset.singleton_injective (ha.symm.trans hb)
  exact hdb (hab ▸ hda)

/-! ### Marked Partition Triples $A_k(n)$ and $A'_k(n)$ (Section 3.1) -/

/-- Embedding `m ↦ (p, a, m)` used to construct `divisiblePartTriples` and
`highMultDivisibleTriples`. -/
def tripleEmb {n : ℕ} (p : n.Partition) (a : ℕ) : ℕ ↪ n.Partition × ℕ × ℕ where
  toFun m := (p, a, m)
  inj' _ _ h := (Prod.mk.inj (Prod.mk.inj h).2).2

@[simp]
lemma tripleEmb_apply {n : ℕ} (p : n.Partition) (a m : ℕ) :
    tripleEmb p a m = (p, a, m) := rfl

/-- The finset $A_k(n)$ of triples `(p, a, m)` where `p` is a partition of `n` with all
multiplicities strictly less than `k`, `a` is a part of `p` divisible by `k`, and
`0 ≤ m < p.parts.count a`. -/
def divisiblePartTriples (k n : ℕ) : Finset (n.Partition × ℕ × ℕ) :=
  (countRestricted n k).biUnion fun p ↦
    (divisibleBases k p).biUnion fun a ↦
      (Finset.range (p.parts.count a)).map (tripleEmb p a)

lemma divisiblePartTriples_def (k n : ℕ) :
    divisiblePartTriples k n =
      (countRestricted n k).biUnion fun p ↦
        (divisibleBases k p).biUnion fun a ↦
          (Finset.range (p.parts.count a)).map (tripleEmb p a) := rfl

@[simp, grind =]
lemma mem_divisiblePartTriples {k n : ℕ} {t : n.Partition × ℕ × ℕ} :
    t ∈ divisiblePartTriples k n ↔
      t.1 ∈ countRestricted n k ∧ t.2.1 ∈ t.1.parts ∧ k ∣ t.2.1 ∧
        t.2.2 < t.1.parts.count t.2.1 := by
  rcases t with ⟨p, a, m⟩
  simp only [divisiblePartTriples_def, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range,
    mem_divisibleBases, tripleEmb_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp', a', ⟨ha', hka'⟩, m', hm', rfl, rfl, rfl⟩
    exact ⟨hp', ha', hka', hm'⟩
  · rintro ⟨hp, ha, hka, hm⟩
    exact ⟨p, hp, a, ⟨ha, hka⟩, m, hm, rfl, rfl, rfl⟩

/-- Cardinality identity $|A_k(n)| = a_k(n)$. -/
theorem card_divisiblePartTriples (k n : ℕ) :
    (divisiblePartTriples k n).card = divisiblePartCount k n := by
  rw [divisiblePartTriples_def, divisiblePartCount_def]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_map, Finset.card_range]
      rw [divisibleBases_def]
      have hfilt : (p.parts.filter (k ∣ ·)).card =
          ∑ a ∈ p.parts.toFinset.filter (k ∣ ·), p.parts.count a := by
        rw [← Multiset.toFinset_sum_count_eq (p.parts.filter (k ∣ ·))]
        have htf : (p.parts.filter (k ∣ ·)).toFinset = p.parts.toFinset.filter (k ∣ ·) := by
          ext a; simp
        rw [htf]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_filter] at ha
        exact Multiset.count_filter_of_pos ha.2
      exact hfilt.symm
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_map, tripleEmb_apply] at ht1 ht2
      obtain ⟨_, _, rfl⟩ := ht1
      obtain ⟨_, _, h2⟩ := ht2
      exact hab (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_map, tripleEmb_apply] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h2⟩ := ht2
    exact hpq (Prod.mk.inj h2).1.symm

/-- The finset $A'_k(n)$ of triples `(p, a, m)` where `p ∈ C_{k,0}(n)`, `a` is the unique part
with multiplicity at least `k` (so `k ∣ a`), and `0 ≤ m < k`. -/
def highMultDivisibleTriples (k n : ℕ) : Finset (n.Partition × ℕ × ℕ) :=
  (oneHighMultBaseDivSet k n).biUnion fun p ↦
    (highMultBases k p).biUnion fun a ↦
      (Finset.range k).map (tripleEmb p a)

lemma highMultDivisibleTriples_def (k n : ℕ) :
    highMultDivisibleTriples k n =
      (oneHighMultBaseDivSet k n).biUnion fun p ↦
        (highMultBases k p).biUnion fun a ↦
          (Finset.range k).map (tripleEmb p a) := rfl

@[simp, grind =]
lemma mem_highMultDivisibleTriples {k n : ℕ} {t : n.Partition × ℕ × ℕ} :
    t ∈ highMultDivisibleTriples k n ↔
      t.2.1 ∈ t.1.parts ∧ k ≤ t.1.parts.count t.2.1 ∧
        (∀ x ∈ t.1.parts, x ≠ t.2.1 → t.1.parts.count x < k) ∧
        k ∣ t.2.1 ∧ t.2.2 < k := by
  rcases t with ⟨p, a, m⟩
  simp only [highMultDivisibleTriples_def, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range,
    mem_highMultBases, mem_oneHighMultBaseDivSet_iff_highMultBases, tripleEmb_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨p', ⟨b, hb, hkb⟩, a', ⟨ha', hge'⟩, m', hm', rfl, rfl, rfl⟩
    have hab : a' = b := by
      have hmem : a' ∈ highMultBases k p' := mem_highMultBases.mpr ⟨ha', hge'⟩
      rw [hb, Finset.mem_singleton] at hmem
      exact hmem
    subst hab
    have hlt : ∀ x ∈ p'.parts, x ≠ a' → p'.parts.count x < k := by
      intro x hx hne
      by_contra hnot
      have hmem : x ∈ highMultBases k p' := mem_highMultBases.mpr ⟨hx, not_lt.mp hnot⟩
      rw [hb, Finset.mem_singleton] at hmem
      exact hne hmem
    exact ⟨ha', hge', hlt, hkb, hm'⟩
  · rintro ⟨ha, hge, hlt, hka, hm⟩
    have hsing : highMultBases k p = {a} := by
      ext x
      simp only [mem_highMultBases, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hkx⟩ ↦ by by_contra hne; exact absurd (hlt x hx hne) (not_lt.mpr hkx),
        fun h ↦ h ▸ ⟨ha, hge⟩⟩
    exact ⟨p, ⟨a, hsing, hka⟩, a, ⟨ha, hge⟩, m, hm, rfl, rfl, rfl⟩

/-- Cardinality identity $|A'_k(n)| = k \cdot c_{k,0}(n)$. -/
theorem card_highMultDivisibleTriples (k n : ℕ) :
    (highMultDivisibleTriples k n).card = k * oneHighMultBaseDiv k n := by
  rw [highMultDivisibleTriples_def, oneHighMultBaseDiv_def]
  rw [Finset.card_biUnion]
  · trans ∑ _p ∈ oneHighMultBaseDivSet k n, k
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_oneHighMultBaseDivSet_iff_highMultBases] at hp
      obtain ⟨a, ha, _⟩ := hp
      rw [ha, Finset.singleton_biUnion, Finset.card_map, Finset.card_range]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_map, tripleEmb_apply] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h2⟩ := ht2
    exact hpq (Prod.mk.inj h2).1.symm

lemma disjoint_divisiblePartTriples_highMult (k n : ℕ) :
    Disjoint (divisiblePartTriples k n) (highMultDivisibleTriples k n) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [mem_divisiblePartTriples] at ht1
  rw [mem_highMultDivisibleTriples] at ht2
  have hlt : t.1.parts.count t.2.1 < k := by
    have hcr := ht1.1
    rw [countRestricted, Finset.mem_filter] at hcr
    exact hcr.2 t.2.1 ht2.1
  omega

/-! ### Small-Value Formulas for $a_k(n)$ (Section 5, Remark 5.1) -/

private lemma count_mul_le_sum (s : Multiset ℕ) (a : ℕ) : s.count a * a ≤ s.sum := by
  have hsub : Multiset.replicate (s.count a) a ≤ s :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
  have hs := congrArg Multiset.sum hr
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

/-- For $n < k$, no partition of $n$ can contain a positive part divisible by $k$, so
$a_k(n) = 0$. -/
theorem divisiblePartCount_eq_zero_of_lt {k n : ℕ} (hn : n < k) :
    divisiblePartCount k n = 0 := by
  rw [divisiblePartCount_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha hka
  have hpos : 0 < a := p.parts_pos ha
  have hle : k ≤ a := Nat.le_of_dvd hpos hka
  have hlen : a ≤ n := p.le_of_mem_parts ha
  omega

/-- For $k \ge 3$ and $k \le n < 2k$, we have $a_k(n) = p(n - k)$. -/
theorem divisiblePartCount_eq_card_partition_sub {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hn2k : n < 2 * k) :
    divisiblePartCount k n = Fintype.card (n - k).Partition := by
  rw [divisiblePartCount_def]
  have hterm : ∀ p ∈ countRestricted n k,
      (p.parts.filter (k ∣ ·)).card = if k ∈ p.parts then 1 else 0 := by
    intro p _
    by_cases hmem : k ∈ p.parts
    · rw [ite_eq_left hmem]
      have hcount1 : p.parts.count k = 1 := by
        have hge : 1 ≤ p.parts.count k := Multiset.one_le_count_iff_mem.mpr hmem
        have hle : p.parts.count k * k ≤ n := by
          have := count_mul_le_sum p.parts k
          rwa [p.parts_sum] at this
        nlinarith
      have hfilt : p.parts.filter (k ∣ ·) = {k} := by
        ext a
        rw [Multiset.count_filter, Multiset.count_singleton]
        by_cases hka : k ∣ a
        · rw [ite_eq_left hka]
          by_cases ha : a = k
          · subst ha; simp [hcount1]
          · rw [ite_eq_right ha]
            by_contra hne
            have hmem' : a ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
            have hpos' : 0 < a := p.parts_pos hmem'
            obtain ⟨q, rfl⟩ := hka
            have hq2 : 2 ≤ q := by
              rcases q with _ | _ | q
              · omega
              · exact absurd (by omega) ha
              · omega
            have hle' : k * q ≤ n := p.le_of_mem_parts hmem'
            nlinarith
        · rw [ite_eq_right hka, ite_eq_right]
          intro h; subst h; exact hka (dvd_refl a)
      rw [hfilt, Multiset.card_singleton]
    · rw [ite_eq_right hmem, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro a ha hka
      have hpos : 0 < a := p.parts_pos ha
      obtain ⟨q, rfl⟩ := hka
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · simp at hpos
        · exact Nat.succ_pos q
      have hle : k * q ≤ n := p.le_of_mem_parts ha
      have hqeq : q = 1 := by nlinarith
      subst hqeq
      rw [mul_one] at ha
      exact hmem ha
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  have hsub_eq : (countRestricted n k).filter (fun p ↦ k ∈ p.parts) =
      Finset.univ.filter (fun p : n.Partition ↦ k ∈ p.parts) := by
    ext p
    simp only [Finset.mem_filter, countRestricted, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hmem a ha
    have hsum_erase : (p.parts.erase k).sum = n - k := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    by_cases hak : a = k
    · subst hak
      have hle : p.parts.count a * a ≤ n := by
        have := count_mul_le_sum p.parts a
        rwa [p.parts_sum] at this
      nlinarith
    · have hc_eq : p.parts.count a = (p.parts.erase k).count a :=
        (Multiset.count_erase_of_ne hak p.parts).symm
      have hle : (p.parts.erase k).count a * a ≤ n - k := by
        have := count_mul_le_sum (p.parts.erase k) a
        rwa [hsum_erase] at this
      have hapos : 1 ≤ a := p.parts_pos ha
      have hnk : n - k < k := by omega
      nlinarith
  rw [hsub_eq, ← Fintype.card_subtype]
  exact Fintype.card_congr (partitionWithPartEquiv (by omega) hkn)

/-- For $k \ge 3$, we have $a_k(2k) = p(k) + 1$. -/
theorem divisiblePartCount_two_mul {k : ℕ} (hk : 3 ≤ k) :
    divisiblePartCount k (2 * k) = Fintype.card k.Partition + 1 := by
  rw [divisiblePartCount_def]
  have hind_mem : indiscrete (2 * k) ∈ countRestricted (2 * k) k := by
    rw [countRestricted, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
    rw [indiscrete_parts (by omega)] at ha ⊢
    rw [Multiset.mem_singleton] at ha
    subst ha
    simp only [Multiset.count_singleton_self]
    omega
  have hind_val : ((indiscrete (2 * k)).parts.filter (k ∣ ·)).card = 1 := by
    rw [indiscrete_parts (by omega), Multiset.filter_singleton, ite_eq_left (dvd_mul_left k 2),
      Multiset.card_singleton]
  rw [← Finset.add_sum_erase _ _ hind_mem, hind_val, add_comm]
  congr 1
  have hterm : ∀ p ∈ (countRestricted (2 * k) k).erase (indiscrete (2 * k)),
      (p.parts.filter (k ∣ ·)).card = p.parts.count k := by
    intro p hp
    rw [Finset.mem_erase] at hp
    have hne : p ≠ indiscrete (2 * k) := hp.1
    have hfilt : p.parts.filter (k ∣ ·) = Multiset.replicate (p.parts.count k) k := by
      ext a
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hak : a = k
      · subst hak; simp
      · rw [ite_eq_right (Ne.symm hak)]
        by_cases hka : k ∣ a
        · rw [ite_eq_left hka]
          by_contra hne0
          have ha : a ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne0)
          have hpos : 0 < a := p.parts_pos ha
          obtain ⟨q, rfl⟩ := hka
          have hle : k * q ≤ 2 * k := p.le_of_mem_parts ha
          have hq2 : q = 2 := by
            rcases q with _ | _ | q
            · omega
            · exact absurd (by omega) hak
            · nlinarith
          subst hq2
          have hparts : p.parts = {2 * k} := by
            have heq := Multiset.cons_erase ha
            have hsum := congrArg Multiset.sum heq
            rw [Multiset.sum_cons, p.parts_sum, mul_comm k 2] at hsum
            have hzero : (p.parts.erase (2 * k)).sum = 0 := by omega
            have hempty : p.parts.erase (2 * k) = 0 :=
              Multiset.eq_zero_of_forall_notMem fun x hx ↦
                (p.parts_pos (Multiset.mem_of_mem_erase hx)).ne'
                  (Multiset.sum_eq_zero_iff.mp hzero x hx)
            rw [← heq, mul_comm k 2, hempty, Multiset.cons_zero]
          exact hne (Nat.Partition.ext (by rw [hparts, indiscrete_parts (by omega)]))
        · rw [ite_eq_right hka]
    rw [hfilt, Multiset.card_replicate]
  rw [Finset.sum_congr rfl hterm]
  let pkk : (2 * k).Partition := ofSums (2 * k) (k ::ₘ {k}) (by simp; omega)
  let pones : (2 * k).Partition :=
    ofSums (2 * k) (k ::ₘ Multiset.replicate k 1) (by simp; omega)
  have hpkk_parts : pkk.parts = k ::ₘ {k} := by
    simp only [pkk, ofSums_parts]
    rw [Multiset.filter_eq_self]
    intro a ha
    rw [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  have hpones_parts : pones.parts = k ::ₘ Multiset.replicate k 1 := by
    simp only [pones, ofSums_parts]
    rw [Multiset.filter_eq_self]
    intro a ha
    rw [Multiset.mem_cons, Multiset.mem_replicate] at ha
    rcases ha with rfl | ⟨_, rfl⟩ <;> omega
  have hpones_not_cr : pones ∉ countRestricted (2 * k) k := by
    rw [countRestricted, Finset.mem_filter]
    intro h
    have h1mem : 1 ∈ pones.parts := by
      rw [hpones_parts]
      exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hlt := h.2 1 h1mem
    rw [hpones_parts, Multiset.count_cons_of_ne (by omega), Multiset.count_replicate_self] at hlt
    omega
  have hpkk_cr : pkk ∈ (countRestricted (2 * k) k).erase (indiscrete (2 * k)) := by
    rw [Finset.mem_erase, countRestricted, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ _, fun a ha ↦ ?_⟩
    · intro heq
      have hcard := congrArg (fun q : (2 * k).Partition ↦ q.parts.card) heq
      rw [hpkk_parts, indiscrete_parts (by omega)] at hcard
      simp at hcard
    · rw [hpkk_parts] at ha ⊢
      rw [Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;>
        · rw [Multiset.count_cons_self, Multiset.count_singleton_self]; omega
  have hpkk_count : pkk.parts.count k = 2 := by
    rw [hpkk_parts, Multiset.count_cons_self, Multiset.count_singleton_self]
  have hcount_other : ∀ p ∈ ((countRestricted (2 * k) k).erase (indiscrete (2 * k))).erase pkk,
      p.parts.count k = if k ∈ p.parts then 1 else 0 := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_erase] at hp
    by_cases hmem : k ∈ p.parts
    · rw [ite_eq_left hmem]
      have hge1 : 1 ≤ p.parts.count k := Multiset.one_le_count_iff_mem.mpr hmem
      have hle2 : p.parts.count k * k ≤ 2 * k := by
        have := count_mul_le_sum p.parts k
        rwa [p.parts_sum] at this
      have hle2' : p.parts.count k ≤ 2 := by nlinarith
      by_contra hne1
      have hc2 : p.parts.count k = 2 := by omega
      have hsub : (k ::ₘ {k}) ≤ p.parts := by
        rw [show (k ::ₘ ({k} : Multiset ℕ)) = Multiset.replicate 2 k from rfl,
          ← Multiset.le_count_iff_replicate_le]
        omega
      have heq_parts : p.parts = k ::ₘ {k} := by
        obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
        have hsum := congrArg Multiset.sum hr
        rw [p.parts_sum, Multiset.sum_add] at hsum
        have hrsum : r.sum = 0 := by simp at hsum; omega
        have hr0 : r = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
          (p.parts_pos (hr ▸ Multiset.mem_add.mpr (Or.inr hx))).ne'
            (Multiset.sum_eq_zero_iff.mp hrsum x hx)
        rw [hr, hr0, add_zero]
      exact hp.1 (Nat.Partition.ext (heq_parts.trans hpkk_parts.symm))
    · rw [ite_eq_right hmem, Multiset.count_eq_zero_of_notMem hmem]
  rw [← Finset.add_sum_erase _ _ hpkk_cr, hpkk_count,
    Finset.sum_congr rfl hcount_other, Finset.sum_boole, Nat.cast_id]
  have hS_eq : (((countRestricted (2 * k) k).erase (indiscrete (2 * k))).erase pkk).filter
      (fun p ↦ k ∈ p.parts) =
      ((Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts)).erase pkk).erase pones := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, countRestricted, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne_pkk, hne_ind, hcr⟩, hmem⟩
      refine ⟨fun h ↦ hpones_not_cr
        (h ▸ by rw [countRestricted, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcr⟩),
        hne_pkk, hmem⟩
    · rintro ⟨hne_pones, hne_pkk, hmem⟩
      refine ⟨⟨hne_pkk, ?_, ?_⟩, hmem⟩
      · intro hind
        have hm := hind ▸ hmem
        rw [indiscrete_parts (by omega), Multiset.mem_singleton] at hm
        omega
      · intro a ha
        have hsum_erase : (p.parts.erase k).sum = k := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
          rw [Multiset.sum_cons, p.parts_sum] at hs
          omega
        by_cases hak : a = k
        · subst hak
          have hle2 : p.parts.count a * a ≤ 2 * a := by
            have := count_mul_le_sum p.parts a
            rwa [p.parts_sum] at this
          nlinarith
        · have hc_eq : p.parts.count a = (p.parts.erase k).count a :=
            (Multiset.count_erase_of_ne hak p.parts).symm
          have hle : (p.parts.erase k).count a * a ≤ k := by
            have := count_mul_le_sum (p.parts.erase k) a
            rwa [hsum_erase] at this
          by_cases ha1 : a = 1
          · subst ha1
            by_contra hge
            have hck : (p.parts.erase k).count 1 = k := by omega
            have hsub : Multiset.replicate k 1 ≤ p.parts.erase k :=
              Multiset.le_count_iff_replicate_le.mp hck.ge
            obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
            have hsum := congrArg Multiset.sum hr
            rw [hsum_erase, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
            have hr0 : r = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
              (p.parts_pos (Multiset.mem_of_mem_erase
                (hr ▸ Multiset.mem_add.mpr (Or.inr hx)))).ne'
                (Multiset.sum_eq_zero_iff.mp (by omega) x hx)
            have hp_eq : p.parts = k ::ₘ Multiset.replicate k 1 := by
              rw [← Multiset.cons_erase hmem, hr, hr0, add_zero]
            exact hne_pones (Nat.Partition.ext (hp_eq.trans hpones_parts.symm))
          · have ha2 : 2 ≤ a := by have := p.parts_pos ha; omega
            nlinarith
  rw [hS_eq]
  have hpkk_mem : pkk ∈ Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts) := by
    rw [Finset.mem_filter, hpkk_parts]; simp
  have hpones_mem : pones ∈
      (Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts)).erase pkk := by
    rw [Finset.mem_erase, Finset.mem_filter, hpones_parts]
    refine ⟨?_, Finset.mem_univ _, Multiset.mem_cons_self _ _⟩
    intro heq
    have hcard := congrArg (fun q : (2 * k).Partition ↦ q.parts.card) heq
    rw [hpones_parts, hpkk_parts] at hcard
    simp at hcard
    omega
  have hcard_filt : (Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts)).card =
      Fintype.card k.Partition := by
    rw [← Fintype.card_subtype]
    have hsub : 2 * k - k = k := by omega
    exact (Fintype.card_congr (partitionWithPartEquiv (by omega) (by omega))).trans (by rw [hsub])
  have hcard_ge2 : 2 ≤ (Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts)).card := by
    have hsub : ({pkk, pones} : Finset (2 * k).Partition) ⊆
        Finset.univ.filter (fun p : (2 * k).Partition ↦ k ∈ p.parts) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpkk_mem
      · exact (Finset.mem_erase.mp hpones_mem).2
    have hne : pkk ≠ pones := (Finset.mem_erase.mp hpones_mem).1.symm
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpones_mem, Finset.card_erase_of_mem hpkk_mem]
  omega

end Papers.arxiv_2010_02788
