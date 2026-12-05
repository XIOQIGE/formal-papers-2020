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

public import Papers.arxiv_2010_02788.CombinatorialIdentities

/-!
# Combinatorial Proof of the Main Partition Identity

This module completes the combinatorial proof of the main theorem of Herden, Sepanski, Stanfill,
Hammon, Henningsen, Ickes, Marchena Menendez, Poe, Ruiz, and Smith, *Counting the parts divisible
by $k$ in all the partitions of $n$ whose parts have multiplicity less than $k$*
(`arXiv:2010.02788`, Sections 2, 3.3, and 3.4):

1. An explicit bijection between $A_k(n) \cup A'_k(n)$ and $C_{k,0}(n) \cup C_{k,1}(n)$
   (`Papers.arxiv_2010_02788.divisibleTriplesEquivOneHighMult`).
2. The main counting identities equating $b_{k,m}(n) = c_{k,m}(n)$ ($m \in \{0, 1\}$) and
   $a_k(n) = b_{k,1}(n) - (k - 1) b_{k,0}(n) = c_{k,1}(n) - (k - 1) c_{k,0}(n)$ for all
   $k \ge 2$ and $n \ge 0$ (`Papers.arxiv_2010_02788.main_theorem`), together with the
   corresponding additive and integer-subtraction forms.
3. Concrete verification of the $n = 9$, $k = 3$ example (`a_3(9) = 10`, `b_{3,0}(9) = 1`,
   `b_{3,1}(9) = 12`, `c_{3,0}(9) = 1`, `c_{3,1}(9) = 12`).

## Main declarations

* `Papers.arxiv_2010_02788.divisibleTriplesEquivOneHighMult`: explicit bijection
  $A_k(n) \cup A'_k(n) \simeq C_{k,0}(n) \cup C_{k,1}(n)$ for $k \ge 2$.
* `Papers.arxiv_2010_02788.card_divisiblePartTriples_union_highMult`: cardinality identity
  $|A_k(n) \cup A'_k(n)| = a_k(n) + k \cdot c_{k,0}(n)$.
* `Papers.arxiv_2010_02788.oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv` and
  `Papers.arxiv_2010_02788.oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv`:
  $b_{k,0}(n) = c_{k,0}(n)$ and $b_{k,1}(n) = c_{k,1}(n)$.
* `Papers.arxiv_2010_02788.divisiblePartCount_add_mul_oneHighMultBaseDiv` and
  `Papers.arxiv_2010_02788.divisiblePartCount_add_mul_oneDivisibleBaseMultDiv`:
  additive identities $a_k(n) + (k - 1) c_{k,0}(n) = c_{k,1}(n)$ and
  $a_k(n) + (k - 1) b_{k,0}(n) = b_{k,1}(n)$.
* `Papers.arxiv_2010_02788.main_theorem` and
  `Papers.arxiv_2010_02788.divisiblePartCount_eq_sub_int`: full statement of the main theorem
  in $\mathbb{N}$ and $\mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788`):
* Section 2 (Example for $n = 9, k = 3$ and Main Theorem ):
  `main_theorem`, `divisiblePartCount_eq_sub_int`, `example_three_nine`.
* Section 3.3 (Theorem on $A_k(n) \dot{\cup} A'_k(n) \leftrightarrow C_{k,0}(n) \dot{\cup}
  C_{k,1}(n)$): `divisibleTriplesEquivOneHighMult`, `coe_divisibleTriplesEquivOneHighMult_apply`.
* Section 3.4 (Combinatorial proof of Theorem ):
  `card_divisiblePartTriples_union_highMult`,
  `oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv`,
  `oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv`,
  `divisiblePartCount_add_mul_oneHighMultBaseDiv`,
  `divisiblePartCount_add_mul_oneDivisibleBaseMultDiv`,
  `mul_oneHighMultBaseDiv_le`, `mul_oneDivisibleBaseMultDiv_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_02788

open Finset Multiset Nat.Partition

/-! ### Bijection Between $A_k(n) \cup A'_k(n)$ and $C_{k,0}(n) \cup C_{k,1}(n)$ -/

private lemma filter_ne_add_replicate_count (s : Multiset ℕ) (a : ℕ) :
    s.filter (· ≠ a) + Multiset.replicate (s.count a) a = s := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa, Ne.symm hxa]

private lemma mem_divisibleTriples_union_iff {k n : ℕ} {t : n.Partition × ℕ × ℕ} :
    t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n ↔
      t.2.1 ∈ t.1.parts ∧ k ∣ t.2.1 ∧ t.2.2 < t.1.parts.count t.2.1 ∧
      t.2.2 < k ∧ (∀ x ∈ t.1.parts, x ≠ t.2.1 → t.1.parts.count x < k) := by
  rw [Finset.mem_union, mem_divisiblePartTriples, mem_highMultDivisibleTriples]
  constructor
  · rintro (⟨hcr, ha, hka, hm⟩ | ⟨ha, hge, hlt, hka, hm⟩)
    · rw [countRestricted, Finset.mem_filter] at hcr
      exact ⟨ha, hka, hm, lt_trans hm (hcr.2 t.2.1 ha), fun x hx _ ↦ hcr.2 x hx⟩
    · exact ⟨ha, hka, lt_of_lt_of_le hm hge, hm, hlt⟩
  · rintro ⟨ha, hka, hm_cnt, hm_k, hlt⟩
    by_cases hlt_a : t.1.parts.count t.2.1 < k
    · refine Or.inl ⟨?_, ha, hka, hm_cnt⟩
      rw [countRestricted, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      by_cases hxa : x = t.2.1
      · rwa [hxa]
      · exact hlt x hx hxa
    · exact Or.inr ⟨ha, not_lt.mp hlt_a, hlt, hka, hm_k⟩

private lemma mem_oneHighMult_union_iff {k n : ℕ} {q : n.Partition} :
    q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n ↔
      ∃ b ∈ q.parts, k ≤ q.parts.count b ∧ (∀ x ∈ q.parts, x ≠ b → q.parts.count x < k) := by
  rw [Finset.mem_union, mem_oneHighMultBaseDivSet, mem_oneHighMultBaseNotDivSet]
  constructor
  · rintro (⟨b, hb, hge, hlt, _⟩ | ⟨b, hb, hge, hlt, _⟩) <;> exact ⟨b, hb, hge, hlt⟩
  · rintro ⟨b, hb, hge, hlt⟩
    by_cases hkb : k ∣ b
    · exact Or.inl ⟨b, hb, hge, hlt, hkb⟩
    · exact Or.inr ⟨b, hb, hge, hlt, hkb⟩

private noncomputable def highMultDecomp {k n : ℕ} (q : n.Partition)
    (hq : q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n) :
    {b : ℕ // b ∈ q.parts ∧ k ≤ q.parts.count b ∧
      (∀ x ∈ q.parts, x ≠ b → q.parts.count x < k)} := by
  classical
  have hex := mem_oneHighMult_union_iff.mp hq
  exact ⟨hex.choose, hex.choose_spec⟩

private def triplesToOneHighMult {k n : ℕ} (hk : 2 ≤ k)
    (t : {t // t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n}) :
    {q // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n} := by
  have ht := mem_divisibleTriples_union_iff.mp t.2
  let p := t.1.1
  let a := t.1.2.1
  let m := t.1.2.2
  let b := p.parts.count a - m
  let T : Multiset ℕ := p.parts.filter (· ≠ a) + Multiset.replicate m a
  let parts' : Multiset ℕ :=
    (p.parts.filter (· ≠ a)) + Multiset.replicate m a + Multiset.replicate a b
  have ha_pos : 0 < a := p.parts_pos ht.1
  have hb_pos : 0 < b := Nat.sub_pos_of_lt ht.2.2.1
  have hpos' : ∀ {x}, x ∈ parts' → 0 < x := by
    intro x hx
    simp only [parts', Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_filter] at hx
    rcases hx with (⟨hx, _⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact p.parts_pos hx
    · exact ha_pos
    · exact hb_pos
  have hsum' : parts'.sum = n := by
    change ((p.parts.filter (· ≠ a)) + Multiset.replicate m a + Multiset.replicate a b).sum = n
    rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul, mul_comm a b]
    have hmul : m * a + b * a = p.parts.count a * a := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ht.2.2.1.le]
    rw [add_assoc, hmul]
    have hs := congrArg Multiset.sum (filter_ne_add_replicate_count p.parts a)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
    exact hs
  let q : n.Partition := ⟨parts', hpos', hsum'⟩
  have hT_lt : ∀ x, T.count x < k := by
    intro x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hxa : x = a
    · subst hxa
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact ht.2.2.2.1
    · rw [ite_eq_right (Ne.symm hxa), add_zero, ite_eq_left hxa]
      by_cases hx : x ∈ p.parts
      · exact ht.2.2.2.2 x hx hxa
      · rw [Multiset.count_eq_zero.mpr hx]; omega
  have hka_le : k ≤ a := Nat.le_of_dvd ha_pos ht.2.1
  have hq_parts : q.parts = T + Multiset.replicate a b := rfl
  have hge_b : k ≤ q.parts.count b := by
    rw [hq_parts, Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hb_mem : b ∈ q.parts := Multiset.count_pos.mp (by omega)
  have hlt_other : ∀ x ∈ q.parts, x ≠ b → q.parts.count x < k := by
    intro x _ hne
    rw [hq_parts, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne),
      add_zero]
    exact hT_lt x
  exact ⟨q, mem_oneHighMult_union_iff.mpr ⟨b, hb_mem, hge_b, hlt_other⟩⟩

private noncomputable def oneHighMultToTriples {k n : ℕ} (hk : 2 ≤ k)
    (q : {q // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n}) :
    {t // t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n} := by
  let db := highMultDecomp q.1 q.2
  let b := db.1
  have hb_mem : b ∈ q.1.parts := db.2.1
  have hα_ge : k ≤ q.1.parts.count b := db.2.2.1
  have hq_lt : ∀ x ∈ q.1.parts, x ≠ b → q.1.parts.count x < k := db.2.2.2
  have hb_pos : 0 < b := q.1.parts_pos hb_mem
  let α := q.1.parts.count b
  let a := k * (α / k)
  let r := α % k
  have hα_split : a + r = α := by simpa [a, r] using Nat.div_add_mod α k
  have ha_pos : 0 < a := Nat.mul_pos (by omega) (Nat.div_pos hα_ge (by omega))
  have hka : k ∣ a := dvd_mul_right k (α / k)
  have hrep_le : Multiset.replicate a b ≤ q.1.parts :=
    Multiset.le_count_iff_replicate_le.mp (by omega)
  let S : Multiset ℕ := q.1.parts - Multiset.replicate a b
  have hS_add : S + Multiset.replicate a b = q.1.parts := tsub_add_cancel_of_le hrep_le
  have hS_lt : ∀ x, S.count x < k := by
    intro x
    rw [Multiset.count_sub, Multiset.count_replicate]
    by_cases hxb : x = b
    · subst hxb
      rw [ite_eq_left rfl]
      change α - a < k
      have hr : r < k := Nat.mod_lt α (by omega)
      omega
    · rw [ite_eq_right (Ne.symm hxb), Nat.sub_zero]
      by_cases hx : x ∈ q.1.parts
      · exact hq_lt x hx hxb
      · rw [Multiset.count_eq_zero.mpr hx]; omega
  let m := S.count a
  let parts' : Multiset ℕ := S + Multiset.replicate b a
  have hpos' : ∀ {x}, x ∈ parts' → 0 < x := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · have hcnt_pos : 0 < S.count x := Multiset.count_pos.mpr hx
      rw [Multiset.count_sub] at hcnt_pos
      exact q.1.parts_pos (Multiset.count_pos.mp (by omega))
    · rw [(Multiset.mem_replicate.mp hx).2]; exact ha_pos
  have hsum' : parts'.sum = n := by
    change (S + Multiset.replicate b a).sum = n
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm b a]
    have hs := congrArg Multiset.sum hS_add
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum] at hs
    exact hs
  let p : n.Partition := ⟨parts', hpos', hsum'⟩
  have ha_mem : a ∈ p.parts := by
    change a ∈ S + Multiset.replicate b a
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hb_pos.ne', rfl⟩))
  have hm_cnt : m < p.parts.count a := by
    change m < (S + Multiset.replicate b a).count a
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hp_lt : ∀ x ∈ p.parts, x ≠ a → p.parts.count x < k := by
    intro x _ hne
    change (S + Multiset.replicate b a).count x < k
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne), add_zero]
    exact hS_lt x
  exact ⟨(p, a, m), mem_divisibleTriples_union_iff.mpr ⟨ha_mem, hka, hm_cnt, hS_lt a, hp_lt⟩⟩

private lemma oneHighMultToTriples_triplesToOneHighMult {k n : ℕ} (hk : 2 ≤ k)
    (t : {t // t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n}) :
    oneHighMultToTriples hk (triplesToOneHighMult hk t) = t := by
  have ht := mem_divisibleTriples_union_iff.mp t.2
  let p := t.1.1
  let a := t.1.2.1
  let m := t.1.2.2
  let b := p.parts.count a - m
  let T : Multiset ℕ := p.parts.filter (· ≠ a) + Multiset.replicate m a
  let q := triplesToOneHighMult hk t
  have hq_parts : q.1.parts = T + Multiset.replicate a b := rfl
  have hT_lt : ∀ x, T.count x < k := by
    intro x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hxa : x = a
    · subst hxa
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact ht.2.2.2.1
    · rw [ite_eq_right (Ne.symm hxa), add_zero, ite_eq_left hxa]
      by_cases hx : x ∈ p.parts
      · exact ht.2.2.2.2 x hx hxa
      · rw [Multiset.count_eq_zero.mpr hx]; omega
  let db := highMultDecomp q.1 q.2
  let b' := db.1
  have hα_ge : k ≤ q.1.parts.count b' := db.2.2.1
  have hb_eq : b' = b := by
    by_contra hne
    have hcnt : q.1.parts.count b' < k := by
      rw [hq_parts, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne),
        add_zero]
      exact hT_lt b'
    omega
  have hα_eq : q.1.parts.count b' = T.count b + a := by
    rw [hb_eq, hq_parts, Multiset.count_add, Multiset.count_replicate_self]
  have hTb_lt : T.count b < k := hT_lt b
  obtain ⟨u, hu⟩ := ht.2.1
  have hu' : a = k * u := hu
  have ha_eq : k * (q.1.parts.count b' / k) = a := by
    rw [hα_eq, hu', Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hTb_lt, zero_add]
  have hS_eq : q.1.parts - Multiset.replicate (k * (q.1.parts.count b' / k)) b' = T := by
    rw [ha_eq, hb_eq, hq_parts, add_tsub_cancel_right]
  have hm_eq : (q.1.parts - Multiset.replicate (k * (q.1.parts.count b' / k)) b').count
      (k * (q.1.parts.count b' / k)) = m := by
    rw [hS_eq, ha_eq]
    simp [T]
  have hp_eq : (q.1.parts - Multiset.replicate (k * (q.1.parts.count b' / k)) b') +
      Multiset.replicate b' (k * (q.1.parts.count b' / k)) = p.parts := by
    rw [hS_eq, ha_eq, hb_eq]
    change (p.parts.filter (· ≠ a) + Multiset.replicate m a) + Multiset.replicate b a = p.parts
    rw [add_assoc, ← Multiset.replicate_add, Nat.add_sub_of_le ht.2.2.1.le]
    exact filter_ne_add_replicate_count p.parts a
  apply Subtype.ext
  apply Prod.ext
  · exact Nat.Partition.ext hp_eq
  · exact Prod.ext ha_eq hm_eq

private lemma triplesToOneHighMult_oneHighMultToTriples {k n : ℕ} (hk : 2 ≤ k)
    (q : {q // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n}) :
    triplesToOneHighMult hk (oneHighMultToTriples hk q) = q := by
  let db := highMultDecomp q.1 q.2
  let b := db.1
  let α := q.1.parts.count b
  let a := k * (α / k)
  have hrep_le : Multiset.replicate a b ≤ q.1.parts := by
    have hα_split : a + α % k = α := by simpa [a] using Nat.div_add_mod α k
    exact Multiset.le_count_iff_replicate_le.mp (by omega)
  let S : Multiset ℕ := q.1.parts - Multiset.replicate a b
  let m := S.count a
  let t := oneHighMultToTriples hk q
  have hp_parts : t.1.1.parts = S + Multiset.replicate b a := rfl
  have ha_eq : t.1.2.1 = a := rfl
  have hm_eq : t.1.2.2 = m := rfl
  have hfilt_eq : t.1.1.parts.filter (· ≠ a) = S.filter (· ≠ a) := by
    rw [hp_parts, Multiset.filter_add]
    have hzero : (Multiset.replicate b a).filter (· ≠ a) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx hne
      exact hne (Multiset.mem_replicate.mp hx).2
    rw [hzero, add_zero]
  have hsub_eq : t.1.1.parts.count a - m = b := by
    rw [hp_parts, Multiset.count_add, Multiset.count_replicate_self]
    exact Nat.add_sub_cancel_left (S.count a) b
  apply Subtype.ext
  apply Nat.Partition.ext
  change t.1.1.parts.filter (· ≠ t.1.2.1) + Multiset.replicate t.1.2.2 t.1.2.1 +
    Multiset.replicate t.1.2.1 (t.1.1.parts.count t.1.2.1 - t.1.2.2) = q.1.parts
  rw [ha_eq, hm_eq, hfilt_eq, hsub_eq, filter_ne_add_replicate_count S a]
  exact tsub_add_cancel_of_le hrep_le

/-- Explicit bijection between $A_k(n) \cup A'_k(n)$ and $C_{k,0}(n) \cup C_{k,1}(n)$ for all
$k \ge 2$ and $n \ge 0$. -/
noncomputable def divisibleTriplesEquivOneHighMult {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {t // t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n} ≃
    {q // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n} where
  toFun := triplesToOneHighMult hk
  invFun := oneHighMultToTriples hk
  left_inv := oneHighMultToTriples_triplesToOneHighMult hk
  right_inv := triplesToOneHighMult_oneHighMultToTriples hk

@[simp]
lemma coe_divisibleTriplesEquivOneHighMult_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (t : {t // t ∈ divisiblePartTriples k n ∪ highMultDivisibleTriples k n}) :
    (divisibleTriplesEquivOneHighMult hk n t).1.parts =
      (t.1.1.parts.filter (· ≠ t.1.2.1)) + Multiset.replicate t.1.2.2 t.1.2.1 +
        Multiset.replicate t.1.2.1 (t.1.1.parts.count t.1.2.1 - t.1.2.2) := by
  rfl

/-- Cardinality of the disjoint union $A_k(n) \cup A'_k(n)$ expressed in terms of $a_k(n)$ and
$c_{k,0}(n)$. -/
theorem card_divisiblePartTriples_union_highMult (k n : ℕ) :
    (divisiblePartTriples k n ∪ highMultDivisibleTriples k n).card =
      divisiblePartCount k n + k * oneHighMultBaseDiv k n := by
  rw [Finset.card_union_of_disjoint (disjoint_divisiblePartTriples_highMult k n),
    card_divisiblePartTriples, card_highMultDivisibleTriples]

/-- Cardinality of the disjoint union $C_{k,0}(n) \cup C_{k,1}(n)$ expressed in terms of
$c_{k,0}(n)$ and $c_{k,1}(n)$. -/
theorem card_oneHighMultBaseDivSet_union_notDiv (k n : ℕ) :
    (oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n).card =
      oneHighMultBaseDiv k n + oneHighMultBaseNotDiv k n := by
  rw [Finset.card_union_of_disjoint (disjoint_oneHighMultBaseDivSet_notDiv k n),
    card_oneHighMultBaseDivSet, card_oneHighMultBaseNotDivSet]

/-! ### Main Theorem (Sections 2 and 3.4) -/

/-- For all $k \ge 2$ and $n \ge 0$, $b_{k,0}(n) = c_{k,0}(n)$. -/
theorem oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    oneDivisibleBaseMultDiv k n = oneHighMultBaseDiv k n := by
  rw [oneDivisibleBaseMultDiv_def, oneHighMultBaseDiv_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oneDivisibleBaseMultDivEquiv hk n)

/-- For all $k \ge 2$ and $n \ge 0$, $b_{k,1}(n) = c_{k,1}(n)$. -/
theorem oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    oneDivisibleBaseMultNotDiv k n = oneHighMultBaseNotDiv k n := by
  rw [oneDivisibleBaseMultNotDiv_def, oneHighMultBaseNotDiv_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oneDivisibleBaseMultNotDivEquiv hk n)

/-- Additive identity $a_k(n) + (k - 1) c_{k,0}(n) = c_{k,1}(n)$ for all $k \ge 2$ and
$n \ge 0$. -/
theorem divisiblePartCount_add_mul_oneHighMultBaseDiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    divisiblePartCount k n + (k - 1) * oneHighMultBaseDiv k n = oneHighMultBaseNotDiv k n := by
  have hcard : (divisiblePartTriples k n ∪ highMultDivisibleTriples k n).card =
      (oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (divisibleTriplesEquivOneHighMult hk n)
  rw [card_divisiblePartTriples_union_highMult, card_oneHighMultBaseDivSet_union_notDiv] at hcard
  have hmul : k * oneHighMultBaseDiv k n =
      (k - 1) * oneHighMultBaseDiv k n + oneHighMultBaseDiv k n := by
    calc k * oneHighMultBaseDiv k n
        = ((k - 1) + 1) * oneHighMultBaseDiv k n := by rw [Nat.sub_add_cancel (by omega)]
      _ = (k - 1) * oneHighMultBaseDiv k n + oneHighMultBaseDiv k n := by
        rw [Nat.add_mul, one_mul]
  omega

/-- Additive identity $a_k(n) + (k - 1) b_{k,0}(n) = b_{k,1}(n)$ for all $k \ge 2$ and
$n \ge 0$. -/
theorem divisiblePartCount_add_mul_oneDivisibleBaseMultDiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    divisiblePartCount k n + (k - 1) * oneDivisibleBaseMultDiv k n =
      oneDivisibleBaseMultNotDiv k n := by
  rw [oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv hk n,
    oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv hk n]
  exact divisiblePartCount_add_mul_oneHighMultBaseDiv hk n

/-- Lower bound $(k - 1) c_{k,0}(n) \le c_{k,1}(n)$ ensuring exact $\mathbb{N}$ subtraction. -/
theorem mul_oneHighMultBaseDiv_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (k - 1) * oneHighMultBaseDiv k n ≤ oneHighMultBaseNotDiv k n := by
  have h := divisiblePartCount_add_mul_oneHighMultBaseDiv hk n
  omega

/-- Lower bound $(k - 1) b_{k,0}(n) \le b_{k,1}(n)$ ensuring exact $\mathbb{N}$ subtraction. -/
theorem mul_oneDivisibleBaseMultDiv_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (k - 1) * oneDivisibleBaseMultDiv k n ≤ oneDivisibleBaseMultNotDiv k n := by
  have h := divisiblePartCount_add_mul_oneDivisibleBaseMultDiv hk n
  omega

/-- Subtraction formula $a_k(n) = c_{k,1}(n) - (k - 1) c_{k,0}(n)$ in $\mathbb{N}$. -/
theorem divisiblePartCount_eq_sub_oneHighMult {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    divisiblePartCount k n =
      oneHighMultBaseNotDiv k n - (k - 1) * oneHighMultBaseDiv k n := by
  have h := divisiblePartCount_add_mul_oneHighMultBaseDiv hk n
  omega

/-- Subtraction formula $a_k(n) = b_{k,1}(n) - (k - 1) b_{k,0}(n)$ in $\mathbb{N}$. -/
theorem divisiblePartCount_eq_sub_oneDivisibleBase {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    divisiblePartCount k n =
      oneDivisibleBaseMultNotDiv k n - (k - 1) * oneDivisibleBaseMultDiv k n := by
  have h := divisiblePartCount_add_mul_oneDivisibleBaseMultDiv hk n
  omega

/-- Main theorem of Herden–Sepanski–Stanfill et al. (`arXiv:2010.02788`): for all $k \ge 2$ and
$n \ge 0$, $b_{k,0}(n) = c_{k,0}(n)$, $b_{k,1}(n) = c_{k,1}(n)$, and
$a_k(n) = b_{k,1}(n) - (k - 1) b_{k,0}(n) = c_{k,1}(n) - (k - 1) c_{k,0}(n)$. -/
theorem main_theorem {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (oneDivisibleBaseMultDiv k n = oneHighMultBaseDiv k n ∧
      oneDivisibleBaseMultNotDiv k n = oneHighMultBaseNotDiv k n) ∧
    (divisiblePartCount k n =
      oneDivisibleBaseMultNotDiv k n - (k - 1) * oneDivisibleBaseMultDiv k n ∧
      divisiblePartCount k n =
      oneHighMultBaseNotDiv k n - (k - 1) * oneHighMultBaseDiv k n) :=
  ⟨⟨oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv hk n,
    oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv hk n⟩,
   ⟨divisiblePartCount_eq_sub_oneDivisibleBase hk n,
    divisiblePartCount_eq_sub_oneHighMult hk n⟩⟩

/-- Integer-valued form of the main identity:
$a_k(n) = b_{k,1}(n) - (k - 1) b_{k,0}(n) = c_{k,1}(n) - (k - 1) c_{k,0}(n)$ in $\mathbb{Z}$. -/
theorem divisiblePartCount_eq_sub_int {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (divisiblePartCount k n : ℤ) =
      (oneDivisibleBaseMultNotDiv k n : ℤ) - ((k : ℤ) - 1) * (oneDivisibleBaseMultDiv k n : ℤ) ∧
    (divisiblePartCount k n : ℤ) =
      (oneHighMultBaseNotDiv k n : ℤ) - ((k : ℤ) - 1) * (oneHighMultBaseDiv k n : ℤ) := by
  have hb := congrArg (Nat.cast : ℕ → ℤ)
    (divisiblePartCount_add_mul_oneDivisibleBaseMultDiv hk n)
  have hc := congrArg (Nat.cast : ℕ → ℤ)
    (divisiblePartCount_add_mul_oneHighMultBaseDiv hk n)
  push_cast at hb hc
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1] at hb hc
  exact ⟨by omega, by omega⟩

/-! ### Section 2 Example Sanity Check ($n = 9$, $k = 3$) -/

private lemma count_mul_le_sum (s : Multiset ℕ) (a : ℕ) : s.count a * a ≤ s.sum := by
  have hsub : Multiset.replicate (s.count a) a ≤ s :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
  have hs := congrArg Multiset.sum hr
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

private lemma card_mul_le_sum {c : ℕ} (s : Multiset ℕ) (hc : ∀ x ∈ s, c ≤ x) :
    s.card * c ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    have hx := hc x (Multiset.mem_cons_self x s)
    have ih' := ih fun y hy ↦ hc y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]
    omega

private lemma all_eq_of_card_mul_eq_sum {c : ℕ} (s : Multiset ℕ) (hc : ∀ x ∈ s, c ≤ x)
    (hsum : s.sum = s.card * c) : ∀ x ∈ s, x = c := by
  intro x hx
  have hxc := hc x hx
  have hce := Multiset.cons_erase hx
  have hcard_e := congrArg Multiset.card hce
  rw [Multiset.card_cons] at hcard_e
  have hle_e := card_mul_le_sum (s.erase x) (fun y hy ↦ hc y (Multiset.mem_of_mem_erase hy))
  have hsum_e := congrArg Multiset.sum hce
  rw [Multiset.sum_cons, hsum, ← hcard_e, Nat.add_mul, one_mul] at hsum_e
  omega

private def c31Pairs9 : List (Multiset ℕ × ℕ) :=
  [ ({6, 1, 1, 1}, 1), ({5, 1, 1, 1, 1}, 1), ({4, 2, 1, 1, 1}, 1),
    ({4, 1, 1, 1, 1, 1}, 1), ({3, 3, 1, 1, 1}, 1), ({3, 2, 2, 2}, 2),
    ({3, 2, 1, 1, 1, 1}, 1), ({3, 1, 1, 1, 1, 1, 1}, 1), ({2, 2, 2, 2, 1}, 2),
    ({2, 2, 1, 1, 1, 1, 1}, 1), ({2, 1, 1, 1, 1, 1, 1, 1}, 1),
    ({1, 1, 1, 1, 1, 1, 1, 1, 1}, 1) ]

private def c31Parts9 : Finset (Multiset ℕ) :=
  (c31Pairs9.map Prod.fst).toFinset

private lemma oneHighMultBaseDiv_three_nine : oneHighMultBaseDiv 3 9 = 1 := by
  let p333 : (9 : ℕ).Partition := ofSums 9 (Multiset.replicate 3 3) (by decide)
  have hp333 : p333.parts = Multiset.replicate 3 3 := by
    simp only [p333, ofSums_parts]
    rw [Multiset.filter_eq_self]
    intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]
    omega
  have hset : oneHighMultBaseDivSet 3 9 = {p333} := by
    ext p
    rw [mem_oneHighMultBaseDivSet, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, hge, _, h3a⟩
      have h3_le : 3 ≤ a := Nat.le_of_dvd (p.parts_pos ha) h3a
      have hsum : p.parts.count a * a ≤ 9 := by
        simpa [p.parts_sum] using count_mul_le_sum p.parts a
      have hmul : 3 * a ≤ 9 := Nat.le_trans (Nat.mul_le_mul_right a hge) hsum
      have ha3 : a = 3 := by omega
      subst ha3
      have hc3 : p.parts.count 3 = 3 := by omega
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
        (Multiset.le_count_iff_replicate_le.mp hc3.ge)
      have hsum_r := congrArg Multiset.sum hr
      rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum_r
      have hr0 : r = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
        (p.parts_pos (hr ▸ Multiset.mem_add.mpr (Or.inr hx))).ne'
          (Multiset.sum_eq_zero_iff.mp (by omega) x hx)
      exact Nat.Partition.ext (by rw [hr, hr0, add_zero, hp333])
    · rintro rfl
      refine ⟨3, by rw [hp333]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩,
        by rw [hp333, Multiset.count_replicate_self], ?_, dvd_refl 3⟩
      intro x hx hne
      rw [hp333] at hx
      exact absurd (Multiset.mem_replicate.mp hx).2 hne
  rw [oneHighMultBaseDiv_def, hset, Finset.card_singleton]

private lemma mem_c31Parts9_of_one {p : (9 : ℕ).Partition} (hge : 3 ≤ p.parts.count 1)
    (hlt : ∀ x ∈ p.parts, x ≠ 1 → p.parts.count x < 3) : p.parts ∈ c31Parts9 := by
  set c := p.parts.count 1
  set R := p.parts.filter (· ≠ 1)
  have hsplit : R + Multiset.replicate c 1 = p.parts :=
    filter_ne_add_replicate_count p.parts 1
  have hR_sum : R.sum + c = 9 := by
    have hs := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum] at hs
    exact hs
  have hR_ge2 : ∀ x ∈ R, 2 ≤ x := fun x hx ↦ by
    have hx' := Multiset.mem_filter.mp hx
    have := p.parts_pos hx'.1
    omega
  have hR_card : R.card * 2 ≤ 6 := by
    have := card_mul_le_sum R hR_ge2
    omega
  rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3) with
    hcard | hcard | hcard | hcard
  · have hR0 : R = 0 := Multiset.card_eq_zero.mp hcard
    have hc9 : c = 9 := by rw [hR0, Multiset.sum_zero, zero_add] at hR_sum; exact hR_sum
    rw [← hsplit, hR0, hc9, zero_add]; decide
  · obtain ⟨x, hxR⟩ := Multiset.card_eq_one.mp hcard
    have hx_ge : 2 ≤ x := hR_ge2 x (hxR ▸ Multiset.mem_singleton_self x)
    have hsum_x : R.sum = x := by rw [hxR, Multiset.sum_singleton]
    have hc_eq : c = 9 - x := by omega
    rw [← hsplit, hxR, hc_eq]
    rcases (by omega : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨x, y, hxyR⟩ := Multiset.card_eq_two.mp hcard
    have hx_ge : 2 ≤ x := hR_ge2 x (hxyR ▸ Multiset.mem_cons_self x {y})
    have hy_ge : 2 ≤ y :=
      hR_ge2 y (hxyR ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y))
    have hsum_xy : R.sum = x + y := by simp [hxyR]
    have hc_eq : c = 9 - (x + y) := by omega
    rw [← hsplit, hxyR, hc_eq]
    rcases (by omega : x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl <;>
      rcases (by omega : y = 2 ∨ y = 3 ∨ y = 4) with rfl | rfl | rfl <;>
        first | omega | decide
  · have hR_sum6 : R.sum = R.card * 2 := by
      have := card_mul_le_sum R hR_ge2
      omega
    have hR_rep : R = Multiset.replicate 3 2 := by
      rw [← hcard]
      exact Multiset.eq_replicate_card.mpr (all_eq_of_card_mul_eq_sum R hR_ge2 hR_sum6)
    have h2_cnt : p.parts.count 2 = 3 := by
      rw [← hsplit, Multiset.count_add, hR_rep, Multiset.count_replicate_self,
        Multiset.count_replicate, ite_eq_right (by omega), add_zero]
    exact absurd (hlt 2 (Multiset.count_pos.mp (by omega)) (by omega)) (by omega)

private lemma mem_c31Parts9_of_two {p : (9 : ℕ).Partition} (hge : 3 ≤ p.parts.count 2)
    (hlt : ∀ x ∈ p.parts, x ≠ 2 → p.parts.count x < 3) : p.parts ∈ c31Parts9 := by
  have hsum_le : p.parts.count 2 * 2 ≤ 9 := by
    simpa [p.parts_sum] using count_mul_le_sum p.parts 2
  set c := p.parts.count 2
  set R := p.parts.filter (· ≠ 2)
  have hsplit : R + Multiset.replicate c 2 = p.parts :=
    filter_ne_add_replicate_count p.parts 2
  have hR_sum : R.sum + 2 * c = 9 := by
    have hs := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm c 2, p.parts_sum] at hs
    exact hs
  have hR_pos : ∀ x ∈ R, 1 ≤ x := fun x hx ↦ p.parts_pos (Multiset.mem_filter.mp hx).1
  have hR_ne2 : ∀ x ∈ R, x ≠ 2 := fun x hx ↦ (Multiset.mem_filter.mp hx).2
  rcases (by omega : c = 3 ∨ c = 4) with hc3 | hc4
  · have hR_sum3 : R.sum = 3 := by omega
    have hR_card := card_mul_le_sum R hR_pos
    rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3) with
      hcard | hcard | hcard | hcard
    · have hR0 := Multiset.card_eq_zero.mp hcard
      rw [hR0, Multiset.sum_zero] at hR_sum3; omega
    · obtain ⟨x, hxR⟩ := Multiset.card_eq_one.mp hcard
      have hx3 : x = 3 := by rw [hxR, Multiset.sum_singleton] at hR_sum3; exact hR_sum3
      rw [← hsplit, hxR, hx3, hc3]; decide
    · obtain ⟨x, y, hxyR⟩ := Multiset.card_eq_two.mp hcard
      have hx1 := hR_pos x (hxyR ▸ Multiset.mem_cons_self x {y})
      have hy1 := hR_pos y (hxyR ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y))
      have hx2 := hR_ne2 x (hxyR ▸ Multiset.mem_cons_self x {y})
      have hy2 := hR_ne2 y (hxyR ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y))
      have hsum_xy : R.sum = x + y := by simp [hxyR]
      omega
    · have hR_sum_eq : R.sum = R.card * 1 := by omega
      have hR_rep : R = Multiset.replicate 3 1 := by
        rw [← hcard]
        exact Multiset.eq_replicate_card.mpr (all_eq_of_card_mul_eq_sum R hR_pos hR_sum_eq)
      have h1_cnt : p.parts.count 1 = 3 := by
        rw [← hsplit, Multiset.count_add, hR_rep, Multiset.count_replicate_self,
          Multiset.count_replicate, ite_eq_right (by omega), add_zero]
      exact absurd (hlt 1 (Multiset.count_pos.mp (by omega)) (by omega)) (by omega)
  · have hR_sum1 : R.sum = 1 := by omega
    have hR_card := card_mul_le_sum R hR_pos
    rcases (by omega : R.card = 0 ∨ R.card = 1) with hcard | hcard
    · have hR0 := Multiset.card_eq_zero.mp hcard
      rw [hR0, Multiset.sum_zero] at hR_sum1; omega
    · obtain ⟨x, hxR⟩ := Multiset.card_eq_one.mp hcard
      have hx1 : x = 1 := by rw [hxR, Multiset.sum_singleton] at hR_sum1; exact hR_sum1
      rw [← hsplit, hxR, hx1, hc4]; decide

private lemma oneHighMultBaseNotDiv_three_nine : oneHighMultBaseNotDiv 3 9 = 12 := by
  have hall : c31Pairs9.all (fun pa ↦
      pa.1.sum == 9 && pa.1.count 0 == 0 && 3 ≤ pa.1.count pa.2 && !(3 ∣ pa.2) &&
        (pa.1.filter (fun x ↦ x != pa.2 && 3 ≤ pa.1.count x)).card == 0) = true := by
    decide
  have himg : (oneHighMultBaseNotDivSet 3 9).image Nat.Partition.parts = c31Parts9 := by
    ext m
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_oneHighMultBaseNotDivSet] at hp
      obtain ⟨a, ha, hge, hlt, hnd⟩ := hp
      have ha_pos : 0 < a := p.parts_pos ha
      have hsum_le : p.parts.count a * a ≤ 9 := by
        simpa [p.parts_sum] using count_mul_le_sum p.parts a
      have h3a : 3 * a ≤ 9 := Nat.le_trans (Nat.mul_le_mul_right a hge) hsum_le
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
      · exact mem_c31Parts9_of_one hge hlt
      · exact mem_c31Parts9_of_two hge hlt
      · exact absurd (dvd_refl 3) hnd
    · intro hm
      rw [c31Parts9, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨pa, hpa_mem, hpa_eq⟩ := hm
      subst hpa_eq
      have hpa := List.all_eq_true.mp hall pa hpa_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
        decide_eq_false_iff_not] at hpa
      obtain ⟨⟨⟨⟨hsum, hcnt0⟩, hge⟩, hnd⟩, hfilt0⟩ := hpa
      have hpos : ∀ {x}, x ∈ pa.1 → 0 < x := fun hx ↦
        Nat.pos_of_ne_zero (fun h0 ↦ absurd (h0 ▸ hx) (Multiset.count_eq_zero.mp hcnt0))
      have hfilt_empty :
          pa.1.filter (fun y ↦ y != pa.2 && decide (3 ≤ pa.1.count y)) = 0 :=
        Multiset.card_eq_zero.mp hfilt0
      have hlt : ∀ x ∈ pa.1, x ≠ pa.2 → pa.1.count x < 3 := by
        intro x hx hne
        by_contra hnot
        have hmem_f : x ∈ pa.1.filter (fun y ↦ y != pa.2 && decide (3 ≤ pa.1.count y)) :=
          Multiset.mem_filter.mpr ⟨hx, by simp [hne, Nat.not_lt.mp hnot]⟩
        rw [hfilt_empty] at hmem_f
        exact Multiset.notMem_zero x hmem_f
      have hpa2_mem : pa.2 ∈ pa.1 := Multiset.count_pos.mp (by omega)
      refine ⟨⟨pa.1, hpos, hsum⟩, ?_, rfl⟩
      rw [mem_oneHighMultBaseNotDivSet]
      exact ⟨pa.2, hpa2_mem, hge, hlt, hnd⟩
  have hcard12 : c31Parts9.card = 12 := by decide
  rw [oneHighMultBaseNotDiv_def, ← Finset.card_image_of_injective (oneHighMultBaseNotDivSet 3 9)
    (fun _ _ h ↦ Nat.Partition.ext h), himg, hcard12]

/-- Concrete verification for $n = 9$ and $k = 3$:
$a_3(9) = 10$, $b_{3,0}(9) = c_{3,0}(9) = 1$, and $b_{3,1}(9) = c_{3,1}(9) = 12$. -/
theorem example_three_nine :
    divisiblePartCount 3 9 = 10 ∧
    oneDivisibleBaseMultDiv 3 9 = 1 ∧
    oneDivisibleBaseMultNotDiv 3 9 = 12 ∧
    oneHighMultBaseDiv 3 9 = 1 ∧
    oneHighMultBaseNotDiv 3 9 = 12 := by
  have hc0 : oneHighMultBaseDiv 3 9 = 1 := oneHighMultBaseDiv_three_nine
  have hc1 : oneHighMultBaseNotDiv 3 9 = 12 := oneHighMultBaseNotDiv_three_nine
  have hb0 : oneDivisibleBaseMultDiv 3 9 = 1 :=
    (oneDivisibleBaseMultDiv_eq_oneHighMultBaseDiv (by omega : 2 ≤ 3) 9).trans hc0
  have hb1 : oneDivisibleBaseMultNotDiv 3 9 = 12 :=
    (oneDivisibleBaseMultNotDiv_eq_oneHighMultBaseNotDiv (by omega : 2 ≤ 3) 9).trans hc1
  have ha : divisiblePartCount 3 9 = 10 := by
    have h := divisiblePartCount_add_mul_oneHighMultBaseDiv (by omega : 2 ≤ 3) 9
    rw [hc0, hc1] at h
    omega
  exact ⟨ha, hb0, hb1, hc0, hc1⟩

end Papers.arxiv_2010_02788
