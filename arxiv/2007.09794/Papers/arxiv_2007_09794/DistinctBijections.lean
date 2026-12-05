module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Andersen, "A Bijection Between Two
   Different Classes of Partitions Enumerated by $p_\nu(n)$", arXiv:2007.09794 (v1),
   https://arxiv.org/abs/2007.09794v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09794.Bijection
public import Papers.arxiv_2007_09794.Defs
public import Papers.arxiv_2007_09794.MockTheta

/-!
# Distinct-Part Partition Classes and Induced Hook Bijections

This module formalizes under standard Lean axioms the distinct-part partition classes, principal
hook bijections, literal-versus-paired alternating-odd comparison, and induced distinct-part
bijection from Section 3 of A. S. Andersen, *A Bijection Between Two Different Classes of
Partitions Enumerated by $p_\nu(n)$* (`arXiv:2007.09794v1`):

1. **Classical self-conjugate to distinct-odd bijection**: `selfConjParts` and
   `selfConjEquivOddDistincts` equate self-conjugate partitions of `m` with
   `Nat.Partition.oddDistincts m` via `YoungDiagram.mainDiagHooks` and `ofMainDiagHooks`.
2. **Class $\mathcal{D}_{2n+1}$ and bijection $\mathcal{O}_{2n+1} \simeq \mathcal{D}_{2n+1}$**:
   `distinctOddEvenParts` ($\mathcal{D}_m$) consists of distinct-part partitions with one odd part,
   even parts congruent to `2` modulo `4`, and the odd part exceeding half of every even part
   (verified equivalent to `Finset.max'` and `Finset.sup` formulations), in bijection with
   `selfConjOddFerrers (2 * n + 1)` via `distinctOddEvenEquiv`.
3. **Literal class $\mathcal{DO}_{4n+1}$, agreement for $n \le 3$, and strict inequality for
   $n \ge 4$**: `distinctAlternatingOddParts` ($\mathcal{DO}_m$) formalizes the literal alternating
   mod-`4` class. While $|\mathcal{S}_{4n+1}| = |\mathcal{DO}_{4n+1}|$ for $n \le 3$, at $n = 4$
   `9 + 7 + 1` (`exampleNineSevenOne`) lies in $\mathcal{DO}_{17}$ (`card = 3`) vs
   $|\mathcal{S}_{17}| = 2$, and for all $n \ge 4$ `(4 * n - 7) + 7 + 1` (`unpairedCounterexample`)
   has row `3` of even length `2`, yielding $|\mathcal{S}_{4n+1}| < |\mathcal{DO}_{4n+1}|$.
4. **Paired refinement $\mathcal{DO}^{\mathrm{paired}}_{4n+1}$ and induced bijection**: adding the
   hook-pairing condition `l[2 * k + 1] = l[2 * k + 2] + 2` defines `distinctPairedOddParts`, giving
   `distinctPairedOddEquiv : selfConjOddParts (4 * n + 1) ≃ distinctPairedOddParts (4 * n + 1)` and
   `inducedDistinctBij : distinctOddEvenParts (2 * n + 1) ≃ distinctPairedOddParts (4 * n + 1)`
   (`o ↦ 2 * o - 1`, `e ↦ {e + 1, e - 1}`), `partitionNu_eq_all_classes`, and the $n = 5$ example.

## Main declarations

- `selfConjParts`, `selfConjEquivOddDistincts`, `card_selfConjParts_eq_card_oddDistincts`:
  fixed-size self-conjugate to distinct-odd-parts bijection.
- `IsDistinctOddOneEvenFourModTwo`, `distinctOddEvenParts`, `mem_distinctOddEvenParts_max_iff`,
  `mem_distinctOddEvenParts_sup_iff`, `distinctOddEvenEquiv`,
  `card_selfConjOddFerrers_eq_card_distinctOddEvenParts`: class $\mathcal{D}_m$ and bijection.
- `IsDistinctAlternatingOdd`, `distinctAlternatingOddParts`, `exampleNineSevenOne`,
  `card_distinctAlternatingOddParts_seventeen`, `card_selfConjOddParts_seventeen`,
  `unpairedCounterexample`, `selfConjOddParts_card_lt_distinctAlternatingOddParts`,
  `card_selfConjOddParts_eq_card_distinctAlternatingOddParts_of_le_three`: literal class
  $\mathcal{DO}_m$, agreement for $n \le 3$, and strict cardinality gap for $n \ge 4$.
- `IsDistinctPairedOdd`, `distinctPairedOddParts`, `distinctPairedOddEquiv`, `inducedDistinctBij`,
  `parts_inducedDistinctBij`, `partitionNu_eq_all_classes`,
  `parts_distinctOddEvenEquiv_exampleThreeFiveThree`,
  `parts_inducedDistinctBij_exampleThreeFiveThree`: paired class, bijections, explicit part formula,
  equinumerosity with $p_\nu(n)$, and $n = 5$ worked evaluation.

## Source correspondence

Source file: `main.tex` (`arXiv:2007.09794v1`):

- Section 1 (`p_\nu(n)` enumerating both $\mathcal{O}_{2n+1}$ and $\mathcal{S}_{4n+1}$):
  `partitionNu_eq_card_selfConjOddParts`, `partitionNu_eq_all_classes`.
- Section 3, line 56 (classical self-conjugate to distinct-odd bijection, $\mathcal{D}_{2n+1}$,
  $\mathcal{O}_{2n+1} \simeq \mathcal{D}_{2n+1}$, $\mathcal{DO}_{4n+1}$, paired refinement
  $\mathcal{DO}^{\mathrm{paired}}_{4n+1}$, $\mathcal{S}_{4n+1} \simeq
  \mathcal{DO}^{\mathrm{paired}}_{4n+1}$, and induced bijection
  $\mathcal{D}_{2n+1} \simeq \mathcal{DO}^{\mathrm{paired}}_{4n+1}$):
  `selfConjParts`, `selfConjEquivOddDistincts`, `distinctOddEvenParts`, `distinctOddEvenEquiv`,
  `distinctAlternatingOddParts`, `distinctPairedOddParts`, `distinctPairedOddEquiv`,
  `inducedDistinctBij`, `parts_inducedDistinctBij`.

## Formalization Notes

In Section 3 (`arXiv:2007.09794v1`, line 56), the literal definition of $\mathcal{DO}_{4n+1}$
omits the additional hook-pairing condition that each `(4k + 3, 4k + 1)` pair at indices
`(2j + 1, 2j + 2)` in descending order must satisfy `l[2j + 1] = l[2j + 2] + 2` (sharing the same
parameter `k`). Without this pairing condition, $|\mathcal{S}_{4n+1}| = |\mathcal{DO}_{4n+1}|$
holds for $n \le 3$ (`card_selfConjOddParts_eq_card_distinctAlternatingOddParts_of_le_three`) but
fails for every $n \ge 4$ (`selfConjOddParts_card_lt_distinctAlternatingOddParts`), starting at
$n = 4$ where `9 + 7 + 1` (`exampleNineSevenOne`) belongs to $\mathcal{DO}_{17}$ while its
corresponding self-conjugate partition `5 + 5 + 3 + 2 + 2` has even parts
(`rowLen_three_unpaired`). Adding the pairing condition (`distinctPairedOddParts`) restores the
exact bijection with $\mathcal{S}_{4n+1}$ (`distinctPairedOddEquiv`) and the induced bijection from
$\mathcal{D}_{2n+1}$ (`inducedDistinctBij`) for all $n \in \mathbb{N}$.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2007_09794

/-! ### 1. Classical Self-Conjugate ↔ Distinct Odd Parts Bijection -/

private theorem mem_distincts_iff {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ Nat.Partition.distincts m ↔ ν.parts.Nodup := by simp [Nat.Partition.distincts]

private theorem mem_oddDistincts_iff {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ Nat.Partition.oddDistincts m ↔ (∀ p ∈ ν.parts, Odd p) ∧ ν.parts.Nodup := by
  simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
    Nat.Partition.distincts, Nat.not_even_iff_odd]

private theorem sum_finset_eq_sum_val (S : Finset ℕ) : (∑ x ∈ S, x) = S.val.sum :=
  congrArg Multiset.sum (Multiset.map_id S.val)

private theorem toFinset_val_eq (S : Finset ℕ) : S.val.toFinset = S := by ext x; simp

private theorem getElem_eq_of_eq {l₁ l₂ : List ℕ} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i] = l₂[i] := by subst h; rfl

private theorem eq_of_perm_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hp => hp.nil_eq
  | _ :: _, [], _, _, hp => hp.eq_nil
  | a :: t₁, b :: t₂, h₁, h₂, hp => by
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hmem
      exacts [le_rfl, (List.pairwise_cons.mp h₂).1 a hmem]
    have hba : b ≤ a := by
      rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hmem
      exacts [le_rfl, (List.pairwise_cons.mp h₁).1 b hmem]
    have heq : a = b := le_antisymm hab hba; subst heq
    exact congrArg (a :: ·)
      (eq_of_perm_of_pairwise_ge (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
        hp.cons_inv)

private theorem sort_ge_eq_of_coe_eq {s : Multiset ℕ} {l : List ℕ} (hcoe : (l : Multiset ℕ) = s)
    (hsort : l.Pairwise (· ≥ ·)) : s.sort (· ≥ ·) = l :=
  eq_of_perm_of_pairwise_ge (Multiset.pairwise_sort s (· ≥ ·)) hsort
    (Multiset.coe_eq_coe.mp ((Multiset.sort_eq (r := (· ≥ ·)) s).trans hcoe.symm))

/-- Finite set of all self-conjugate integer partitions of `m`. -/
def selfConjParts (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter Nat.Partition.IsSelfConjugate

/-- Definitional formula for `selfConjParts`. -/
theorem selfConjParts_def (m : ℕ) :
    selfConjParts m = Finset.univ.filter Nat.Partition.IsSelfConjugate := by rfl

@[simp, grind =] theorem mem_selfConjParts {m : ℕ} {μ : Nat.Partition m} :
    μ ∈ selfConjParts m ↔ μ.IsSelfConjugate := by simp [selfConjParts_def]

private def selfConjToOddDistincts (m : ℕ) (μ : selfConjParts m) :
    Nat.Partition.oddDistincts m :=
  ⟨⟨(YoungDiagram.ofPartition μ.1).mainDiagHooks.val,
    fun hh ↦ YoungDiagram.pos_of_mem_mainDiagHooks (Finset.mem_def.mpr hh),
    by rw [← sum_finset_eq_sum_val, Nat.Partition.sum_mainDiagHooks_eq]⟩, by
    have hsc := Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjParts.mp μ.2)
    exact mem_oddDistincts_iff.mpr
      ⟨fun _ hh ↦ hsc.odd_of_mem_mainDiagHooks (Finset.mem_def.mpr hh),
        (YoungDiagram.ofPartition μ.1).mainDiagHooks.nodup⟩⟩

private theorem card_ofMainDiagHooks_toFinset_of_oddDistincts {m : ℕ}
    (ν : Nat.Partition.oddDistincts m) :
    (YoungDiagram.ofMainDiagHooks ν.1.parts.toFinset).card = m := by
  obtain ⟨hodd, hnodup⟩ := mem_oddDistincts_iff.mp ν.2
  rw [YoungDiagram.card_ofMainDiagHooks (fun h hh ↦ hodd h (Multiset.mem_toFinset.mp hh)),
    sum_finset_eq_sum_val, (Multiset.toFinset_val ν.1.parts).trans hnodup.dedup, ν.1.parts_sum]

private def oddDistinctsToSelfConj (m : ℕ) (ν : Nat.Partition.oddDistincts m) :
    selfConjParts m :=
  ⟨(YoungDiagram.ofMainDiagHooks ν.1.parts.toFinset).toPartition
      (card_ofMainDiagHooks_toFinset_of_oddDistincts ν), by
    rw [mem_selfConjParts, Nat.Partition.isSelfConjugate_iff_ofPartition,
      YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.isSelfConjugate_ofMainDiagHooks _⟩

/-- Classical fixed-size bijection between self-conjugate partitions of `m` and partitions of `m`
into distinct odd parts, sending `μ` to the multiset of its main-diagonal hook lengths. -/
def selfConjEquivOddDistincts (m : ℕ) : selfConjParts m ≃ Nat.Partition.oddDistincts m where
  toFun := selfConjToOddDistincts m
  invFun := oddDistinctsToSelfConj m
  left_inv μ := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    dsimp only [oddDistinctsToSelfConj, selfConjToOddDistincts]
    rw [YoungDiagram.ofPartition_toPartition, toFinset_val_eq]
    exact YoungDiagram.ofMainDiagHooks_mainDiagHooks
      (Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjParts.mp μ.2))
  right_inv ν := by
    obtain ⟨hodd, hnodup⟩ := mem_oddDistincts_iff.mp ν.2
    apply Subtype.ext; apply Nat.Partition.ext
    dsimp only [oddDistinctsToSelfConj, selfConjToOddDistincts]
    rw [YoungDiagram.ofPartition_toPartition,
      YoungDiagram.mainDiagHooks_ofMainDiagHooks
        (fun h hh ↦ hodd h (Multiset.mem_toFinset.mp hh)),
      Multiset.toFinset_val, hnodup.dedup]

@[simp] theorem parts_selfConjEquivOddDistincts (m : ℕ) (μ : selfConjParts m) :
    (selfConjEquivOddDistincts m μ).1.parts =
      (YoungDiagram.ofPartition μ.1).mainDiagHooks.val := by rfl

/-- The support finset of `selfConjEquivOddDistincts m μ` equals
`(YoungDiagram.ofPartition μ.1).mainDiagHooks`. -/
theorem toFinset_parts_selfConjEquivOddDistincts (m : ℕ) (μ : selfConjParts m) :
    (selfConjEquivOddDistincts m μ).1.parts.toFinset =
      (YoungDiagram.ofPartition μ.1).mainDiagHooks := toFinset_val_eq _

@[simp] theorem ofPartition_selfConjEquivOddDistincts_symm (m : ℕ)
    (ν : Nat.Partition.oddDistincts m) :
    YoungDiagram.ofPartition ((selfConjEquivOddDistincts m).symm ν).1 =
      YoungDiagram.ofMainDiagHooks ν.1.parts.toFinset :=
  YoungDiagram.ofPartition_toPartition (card_ofMainDiagHooks_toFinset_of_oddDistincts ν)

/-- Equinumerosity of self-conjugate partitions of `m` and partitions of `m` into distinct odd
parts. -/
theorem card_selfConjParts_eq_card_oddDistincts (m : ℕ) :
    (selfConjParts m).card = (Nat.Partition.oddDistincts m).card := by
  rw [← Fintype.card_coe (selfConjParts m), ← Fintype.card_coe (Nat.Partition.oddDistincts m)]
  exact Fintype.card_congr (selfConjEquivOddDistincts m)

/-! ### 2. Class $\mathcal{D}_{2n+1}$ and Bijection with $\mathcal{O}_{2n+1}$ -/

/-- Predicate characterizing partitions in $\mathcal{D}_m$: distinct parts, exactly one odd part,
every even part congruent to `2` modulo `4`, and the odd part strictly exceeding half of every even
part. -/
def IsDistinctOddOneEvenFourModTwo {m : ℕ} (ν : Nat.Partition m) : Prop :=
  ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter Odd).card = 1 ∧
    (∀ e ∈ ν.parts, Even e → e % 4 = 2) ∧
    (∀ o ∈ ν.parts, Odd o → ∀ e ∈ ν.parts, Even e → e / 2 < o)

/-- Definitional formula for `IsDistinctOddOneEvenFourModTwo`. -/
theorem isDistinctOddOneEvenFourModTwo_def {m : ℕ} (ν : Nat.Partition m) :
    IsDistinctOddOneEvenFourModTwo ν ↔
      ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter Odd).card = 1 ∧
        (∀ e ∈ ν.parts, Even e → e % 4 = 2) ∧
        (∀ o ∈ ν.parts, Odd o → ∀ e ∈ ν.parts, Even e → e / 2 < o) := Iff.rfl

/-- Constructive decidability of `IsDistinctOddOneEvenFourModTwo`. -/
instance instDecidableIsDistinctOddOneEvenFourModTwo {m : ℕ} (ν : Nat.Partition m) :
    Decidable (IsDistinctOddOneEvenFourModTwo ν) :=
  decidable_of_iff
    (ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter (fun p ↦ p % 2 = 1)).card = 1 ∧
      (∀ e ∈ ν.parts, e % 2 = 0 → e % 4 = 2) ∧
      (∀ o ∈ ν.parts, o % 2 = 1 → ∀ e ∈ ν.parts, e % 2 = 0 → e / 2 < o))
    (by
      have hfun : (Odd : ℕ → Prop) = fun p ↦ p % 2 = 1 := funext fun _ ↦ propext Nat.odd_iff
      simp [isDistinctOddOneEvenFourModTwo_def, hfun, Nat.even_iff])

/-- Finite set $\mathcal{D}_m$ of partitions of `m` into distinct parts with one odd part, all even
parts congruent to `2` modulo `4`, and the odd part strictly greater than half of every even
part. -/
def distinctOddEvenParts (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter IsDistinctOddOneEvenFourModTwo

/-- Definitional formula for `distinctOddEvenParts`. -/
theorem distinctOddEvenParts_def (m : ℕ) :
    distinctOddEvenParts m = Finset.univ.filter IsDistinctOddOneEvenFourModTwo := by rfl

@[simp, grind =] theorem mem_distinctOddEvenParts {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ distinctOddEvenParts m ↔
      ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter Odd).card = 1 ∧
        (∀ e ∈ ν.parts, Even e → e % 4 = 2) ∧
        (∀ o ∈ ν.parts, Odd o → ∀ e ∈ ν.parts, Even e → e / 2 < o) := by
  simp [distinctOddEvenParts_def, isDistinctOddOneEvenFourModTwo_def]

/-- Equivalence of `mem_distinctOddEvenParts` with the explicit `Finset.max'` bound over the
greatest even part whenever at least one even part is present. -/
theorem mem_distinctOddEvenParts_max_iff {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ distinctOddEvenParts m ↔
      ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter Odd).card = 1 ∧
        (∀ e ∈ ν.parts, Even e → e % 4 = 2) ∧
        (∀ o ∈ ν.parts, Odd o → ∀ hE : (ν.parts.toFinset.filter Even).Nonempty,
          ((ν.parts.toFinset.filter Even).max' hE) / 2 < o) := by
  rw [mem_distinctOddEvenParts]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun o _ ↦ imp_congr_right fun _ ↦ ⟨fun hall hE ↦ ?_, fun hmax e he hev ↦ ?_⟩
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hE)
    exact hall _ (Multiset.mem_toFinset.mp hmem.1) hmem.2
  · have he_mem : e ∈ ν.parts.toFinset.filter Even :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr he, hev⟩
    exact (Nat.div_le_div_right (Finset.le_max' _ e he_mem)).trans_lt (hmax ⟨e, he_mem⟩)

/-- Equivalence of `mem_distinctOddEvenParts` with the unconditional `Finset.sup` bound over the
even parts. -/
theorem mem_distinctOddEvenParts_sup_iff {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ distinctOddEvenParts m ↔
      ν ∈ Nat.Partition.distincts m ∧ (ν.parts.filter Odd).card = 1 ∧
        (∀ e ∈ ν.parts, Even e → e % 4 = 2) ∧
        (∀ o ∈ ν.parts, Odd o → ((ν.parts.toFinset.filter Even).sup id) / 2 < o) := by
  rw [mem_distinctOddEvenParts_max_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun o _ ↦ imp_congr_right fun ⟨k, hk⟩ ↦ ?_
  rcases (ν.parts.toFinset.filter Even).eq_empty_or_nonempty with hemp | hE
  · simp [hemp, hk]
  · have hsup : (ν.parts.toFinset.filter Even).sup id =
        (ν.parts.toFinset.filter Even).max' hE :=
      le_antisymm (Finset.sup_le fun e he ↦ Finset.le_max' _ e he)
        (Finset.le_sup (f := id) (Finset.max'_mem _ hE))
    rw [hsup]; exact ⟨fun h ↦ h hE, fun h _ ↦ h⟩

private theorem injOn_oddFerrersHookWeight {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : Set.InjOn (oddFerrersHookWeight D) (Finset.range D.durfee : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i < D.durfee := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < D.durfee := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · have h0 := oddFerrersHookWeight_zero_eq_frobeniusArm hD hne
    have h1 := oddFerrersHookWeight_succ_eq_frobeniusArm hD hj'; omega
  · have h0 := oddFerrersHookWeight_zero_eq_frobeniusArm hD hne
    have h1 := oddFerrersHookWeight_succ_eq_frobeniusArm hD hi'; omega
  · have h1 := oddFerrersHookWeight_succ_eq_frobeniusArm hD hi'
    have h2 := oddFerrersHookWeight_succ_eq_frobeniusArm hD hj'
    exact D.strictAntiOn_frobeniusArm.injOn hi' hj' (by omega)

private theorem pos_oddFerrersHookWeight {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) {k : ℕ} (hk : k < D.durfee) : 0 < oddFerrersHookWeight D k := by
  rcases k with _ | k
  · have := oddFerrersHookWeight_zero_eq_frobeniusArm hD hne; omega
  · have := oddFerrersHookWeight_succ_eq_frobeniusArm hD hk; omega

private def oddFerrersToDistinctOddEven (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    distinctOddEvenParts (2 * n + 1) :=
  let hsc := (mem_selfConjOddFerrers.mp D.2).1
  let hw := (mem_selfConjOddFerrers.mp D.2).2
  let hne := ne_bot_of_mem_selfConjOddFerrers (by omega) D.2
  let S := (Finset.range D.1.durfee).image (oddFerrersHookWeight D.1)
  ⟨⟨S.val, fun hp ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hp)
      exact pos_oddFerrersHookWeight hsc hne (Finset.mem_range.mp hk), by
      rw [← sum_finset_eq_sum_val,
        Finset.sum_image (fun i hi j hj ↦ injOn_oddFerrersHookWeight hsc hne hi hj),
        sum_oddFerrersHookWeight, hw]⟩, by
    rw [mem_distinctOddEvenParts, mem_distincts_iff]
    have hd_pos : 0 < D.1.durfee :=
      Nat.pos_of_ne_zero (mt YoungDiagram.durfee_eq_zero_iff.mp hne)
    have hfilt : S.filter Odd = {oddFerrersHookWeight D.1 0} := by
      ext w
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, hd_pos, rfl⟩, odd_oddFerrersHookWeight_zero hsc hne⟩⟩
      rintro ⟨⟨_ | k, hk, rfl⟩, ⟨r, hr⟩⟩
      · rfl
      · have hev := oddFerrersHookWeight_succ_eq_frobeniusArm hsc hk; omega
    refine ⟨S.nodup, ?_, ?_, ?_⟩
    · change (S.filter Odd).card = 1; rw [hfilt, Finset.card_singleton]
    · intro e he hev; dsimp only at he
      obtain ⟨_ | k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr he)
      · obtain ⟨r, hr⟩ := hev; have := oddFerrersHookWeight_zero_eq_frobeniusArm hsc hne; omega
      · rw [oddFerrersHookWeight_succ_eq_frobeniusArm hsc (Finset.mem_range.mp hk)]; omega
    · intro o ho hodd e he hev; dsimp only at ho he
      have ho_eq : o = oddFerrersHookWeight D.1 0 :=
        Finset.mem_singleton.mp (hfilt ▸ Finset.mem_filter.mpr ⟨Finset.mem_def.mpr ho, hodd⟩)
      obtain ⟨_ | k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr he)
      · obtain ⟨r, hr⟩ := hev; have := oddFerrersHookWeight_zero_eq_frobeniusArm hsc hne; omega
      · have hklt := Finset.mem_range.mp hk
        have harm := D.1.frobeniusArm_lt_frobeniusArm (by omega : 0 < k + 1) hklt
        rw [ho_eq, oddFerrersHookWeight_zero_eq_frobeniusArm hsc hne,
          oddFerrersHookWeight_succ_eq_frobeniusArm hsc hklt]; omega⟩

private def armOfDistinctPart (p : ℕ) : ℕ :=
  if p % 2 = 1 then (p - 1) / 2 else (p - 2) / 4

private def diagramOfDistinctOddEven {m : ℕ} (ν : Nat.Partition m) : YoungDiagram :=
  YoungDiagram.ofFrobeniusSets (ν.parts.toFinset.image armOfDistinctPart)
    (ν.parts.toFinset.image armOfDistinctPart) rfl

private theorem hookWeights_diagramOfDistinctOddEven {n : ℕ}
    (ν : distinctOddEvenParts (2 * n + 1)) :
    (Finset.range (diagramOfDistinctOddEven ν.1).durfee).image
        (oddFerrersHookWeight (diagramOfDistinctOddEven ν.1)) =
      ν.1.parts.toFinset := by
  obtain ⟨hdist, hodd_card, heven_mod, hlt_odd⟩ := mem_distinctOddEvenParts.mp ν.2
  have hnodup : ν.1.parts.Nodup := mem_distincts_iff.mp hdist
  let P := ν.1.parts.toFinset
  have hPval : P.val = ν.1.parts := (Multiset.toFinset_val ν.1.parts).trans hnodup.dedup
  have hPfilt : (P.filter Odd).card = 1 := by
    change (P.val.filter Odd).card = 1; rw [hPval, hodd_card]
  obtain ⟨o₀, ho₀_eq⟩ := Finset.card_eq_one.mp hPfilt
  obtain ⟨ho₀P, ho₀_odd⟩ := Finset.mem_filter.mp (ho₀_eq ▸ Finset.mem_singleton_self o₀)
  have ho₀_parts : o₀ ∈ ν.1.parts := Multiset.mem_toFinset.mp ho₀P
  have ⟨a₀, ha₀⟩ := ho₀_odd
  have harm_o₀ : armOfDistinctPart o₀ = a₀ := by
    simp only [armOfDistinctPart, ha₀]; split_ifs <;> omega
  have heven_of_ne : ∀ {p : ℕ}, p ∈ P → p ≠ o₀ →
      Even p ∧ p = 4 * armOfDistinctPart p + 2 ∧ armOfDistinctPart p < a₀ := by
    intro p hp hne
    have hev : Even p := Nat.not_odd_iff_even.mp fun hp_odd ↦
      hne (Finset.mem_singleton.mp (ho₀_eq ▸ Finset.mem_filter.mpr ⟨hp, hp_odd⟩))
    have hp_parts : p ∈ ν.1.parts := Multiset.mem_toFinset.mp hp
    have hmod := heven_mod p hp_parts hev
    have hlt := hlt_odd o₀ ho₀_parts ho₀_odd p hp_parts hev
    have hp_eq : p = 4 * armOfDistinctPart p + 2 := by
      simp only [armOfDistinctPart]; split_ifs <;> omega
    exact ⟨hev, hp_eq, by omega⟩
  have hinj : Set.InjOn armOfDistinctPart (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ P := Finset.mem_coe.mp hp₁; have hp₂' : p₂ ∈ P := Finset.mem_coe.mp hp₂
    by_cases h1 : p₁ = o₀ <;> by_cases h2 : p₂ = o₀
    · exact h1.trans h2.symm
    · have := (heven_of_ne hp₂' h2).2.2; rw [h1, harm_o₀] at heq; omega
    · have := (heven_of_ne hp₁' h1).2.2; rw [h2, harm_o₀] at heq; omega
    · have := (heven_of_ne hp₁' h1).2.1; have := (heven_of_ne hp₂' h2).2.1; omega
  let D := diagramOfDistinctOddEven ν.1
  have hsc : D.IsSelfConjugate := (YoungDiagram.isSelfConjugate_ofFrobeniusSets_iff rfl).mpr rfl
  have htop : D.frobeniusTop = P.image armOfDistinctPart :=
    YoungDiagram.frobeniusTop_ofFrobeniusSets _ _ _
  have hdur : D.durfee = P.card :=
    (YoungDiagram.durfee_ofFrobeniusSets _ _ rfl).trans (Finset.card_image_of_injOn hinj)
  have hd_pos : 0 < D.durfee := hdur ▸ Finset.card_pos.mpr ⟨o₀, ho₀P⟩
  have hneD : D ≠ ⊥ := fun hbot ↦ by rw [YoungDiagram.durfee_eq_zero_iff.mpr hbot] at hd_pos; omega
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := YoungDiagram.mem_frobeniusTop_iff.mp
    (htop ▸ Finset.mem_image.mpr ⟨o₀, ho₀P, harm_o₀⟩)
  have harm0_ge : a₀ ≤ D.frobeniusArm 0 := by
    rcases eq_or_ne i₀ 0 with rfl | hpos
    · exact hi₀_eq.ge
    · exact (D.frobeniusArm_lt_frobeniusArm (Nat.pos_of_ne_zero hpos) hi₀).le.trans' hi₀_eq.ge
  obtain ⟨p₀, hp₀P, hp₀_eq⟩ := Finset.mem_image.mp
    (htop ▸ YoungDiagram.mem_frobeniusTop_iff.mpr ⟨0, hd_pos, rfl⟩)
  have harm0 : D.frobeniusArm 0 = a₀ := le_antisymm
    (by by_cases hp₀ : p₀ = o₀
        · rw [← hp₀_eq, hp₀, harm_o₀]
        · have := (heven_of_ne hp₀P hp₀).2.2; omega)
    harm0_ge
  change (Finset.range D.durfee).image (oddFerrersHookWeight D) = P
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · obtain ⟨_ | k, hk, rfl⟩ := Finset.mem_image.mp hw
    · rw [oddFerrersHookWeight_zero_eq_frobeniusArm hsc hneD, harm0, ← ha₀]; exact ho₀P
    · have hklt := Finset.mem_range.mp hk
      rw [oddFerrersHookWeight_succ_eq_frobeniusArm hsc hklt]
      obtain ⟨p, hpP, hp_arm⟩ := Finset.mem_image.mp
        (htop ▸ YoungDiagram.mem_frobeniusTop_iff.mpr ⟨k + 1, hklt, rfl⟩)
      have hp_ne : p ≠ o₀ := fun hp_eq ↦ by
        have := D.frobeniusArm_lt_frobeniusArm (by omega : 0 < k + 1) hklt
        rw [hp_eq, harm_o₀, ← harm0] at hp_arm; omega
      rwa [← hp_arm, ← (heven_of_ne hpP hp_ne).2.1]
  · rw [Finset.card_image_of_injOn (injOn_oddFerrersHookWeight hsc hneD), Finset.card_range, hdur]

private def distinctOddEvenToOddFerrers (n : ℕ) (ν : distinctOddEvenParts (2 * n + 1)) :
    selfConjOddFerrers (2 * n + 1) :=
  ⟨diagramOfDistinctOddEven ν.1, by
    let D := diagramOfDistinctOddEven ν.1
    have hsc : D.IsSelfConjugate := (YoungDiagram.isSelfConjugate_ofFrobeniusSets_iff rfl).mpr rfl
    have hnodup : ν.1.parts.Nodup := mem_distincts_iff.mp (mem_distinctOddEvenParts.mp ν.2).1
    have hPval : ν.1.parts.toFinset.val = ν.1.parts :=
      (Multiset.toFinset_val ν.1.parts).trans hnodup.dedup
    have hhooks : (Finset.range D.durfee).image (oddFerrersHookWeight D) = ν.1.parts.toFinset :=
      hookWeights_diagramOfDistinctOddEven ν
    have hd_pos : 0 < D.durfee := by
      by_contra h0; have hd0 : D.durfee = 0 := by omega
      rw [hd0, Finset.range_zero, Finset.image_empty] at hhooks
      have hsum : ν.1.parts.sum = 0 := by rw [← hPval, ← hhooks]; rfl
      have := ν.1.parts_sum; omega
    have hneD : D ≠ ⊥ := fun hbot ↦ by
      rw [YoungDiagram.durfee_eq_zero_iff.mpr hbot] at hd_pos; omega
    refine mem_selfConjOddFerrers.mpr ⟨hsc, ?_⟩
    have hsum_eq : ∑ x ∈ ν.1.parts.toFinset, x =
        ∑ k ∈ Finset.range D.durfee, oddFerrersHookWeight D k := by
      rw [← hhooks]
      exact Finset.sum_image (fun i hi j hj ↦ injOn_oddFerrersHookWeight hsc hneD hi hj)
    rw [← sum_oddFerrersHookWeight D, ← hsum_eq, sum_finset_eq_sum_val, hPval, ν.1.parts_sum]⟩

/-- Bijection $\mathcal{O}_{2n+1} \simeq \mathcal{D}_{2n+1}$ sending a self-conjugate odd Ferrers
graph `D` of weight `2 * n + 1` to the partition whose parts are its principal hook odd-Ferrers
weights `oddFerrersHookWeight D k` (`k < D.durfee`). -/
def distinctOddEvenEquiv (n : ℕ) :
    selfConjOddFerrers (2 * n + 1) ≃ distinctOddEvenParts (2 * n + 1) where
  toFun := oddFerrersToDistinctOddEven n
  invFun := distinctOddEvenToOddFerrers n
  left_inv D := by
    obtain ⟨hsc, _⟩ := mem_selfConjOddFerrers.mp D.2
    have hne := ne_bot_of_mem_selfConjOddFerrers (by omega) D.2
    apply Subtype.ext
    change diagramOfDistinctOddEven (oddFerrersToDistinctOddEven n D).1 = D.1
    have htoFin : (oddFerrersToDistinctOddEven n D).1.parts.toFinset =
        (Finset.range D.1.durfee).image (oddFerrersHookWeight D.1) := toFinset_val_eq _
    have hA : (oddFerrersToDistinctOddEven n D).1.parts.toFinset.image armOfDistinctPart =
        D.1.frobeniusTop := by
      rw [htoFin, Finset.image_image, YoungDiagram.frobeniusTop_def]
      refine Finset.image_congr fun k hk ↦ ?_
      rcases k with _ | k
      · simp only [Function.comp_apply, armOfDistinctPart,
          oddFerrersHookWeight_zero_eq_frobeniusArm hsc hne]; split_ifs <;> omega
      · simp only [Function.comp_apply, armOfDistinctPart,
          oddFerrersHookWeight_succ_eq_frobeniusArm hsc (Finset.mem_range.mp hk)]
        split_ifs <;> omega
    apply YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq
    · dsimp only [diagramOfDistinctOddEven]; rw [YoungDiagram.frobeniusTop_ofFrobeniusSets, hA]
    · dsimp only [diagramOfDistinctOddEven]
      rw [YoungDiagram.frobeniusBot_ofFrobeniusSets, hA, hsc.frobeniusBot_eq_frobeniusTop]
  right_inv ν := by
    have hnodup : ν.1.parts.Nodup := mem_distincts_iff.mp (mem_distinctOddEvenParts.mp ν.2).1
    apply Subtype.ext; apply Nat.Partition.ext
    change ((Finset.range (diagramOfDistinctOddEven ν.1).durfee).image
      (oddFerrersHookWeight (diagramOfDistinctOddEven ν.1))).val = ν.1.parts
    rw [hookWeights_diagramOfDistinctOddEven ν, Multiset.toFinset_val, hnodup.dedup]

@[simp] theorem parts_distinctOddEvenEquiv (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    (distinctOddEvenEquiv n D).1.parts =
      ((Finset.range D.1.durfee).image (oddFerrersHookWeight D.1)).val := by rfl

/-- The support finset of `distinctOddEvenEquiv n D` equals the image of `oddFerrersHookWeight D.1`
over `Finset.range D.1.durfee`. -/
theorem toFinset_parts_distinctOddEvenEquiv (n : ℕ) (D : selfConjOddFerrers (2 * n + 1)) :
    (distinctOddEvenEquiv n D).1.parts.toFinset =
      (Finset.range D.1.durfee).image (oddFerrersHookWeight D.1) := toFinset_val_eq _

/-- Equinumerosity $|\mathcal{O}_{2n+1}| = |\mathcal{D}_{2n+1}|$ for every `n : ℕ`. -/
theorem card_selfConjOddFerrers_eq_card_distinctOddEvenParts (n : ℕ) :
    (selfConjOddFerrers (2 * n + 1)).card = (distinctOddEvenParts (2 * n + 1)).card := by
  rw [← Fintype.card_coe (selfConjOddFerrers (2 * n + 1)),
    ← Fintype.card_coe (distinctOddEvenParts (2 * n + 1))]
  exact Fintype.card_congr (distinctOddEvenEquiv n)

/-! ### 3. Literal Class $\mathcal{DO}_{4n+1}$ and Counterexample Family for $n \ge 4$ -/

/-- Literal predicate for $\mathcal{DO}_m$: partitions of `m` into an odd number of distinct odd
parts whose descending list `ν.parts.sort (· ≥ ·)` alternates between `4 * k + 1` (at even indices
`2 * j`) and `4 * k + 3` (at odd indices `2 * j + 1`). -/
def IsDistinctAlternatingOdd {m : ℕ} (ν : Nat.Partition m) : Prop :=
  ν ∈ Nat.Partition.oddDistincts m ∧ Odd (ν.parts.sort (· ≥ ·)).length ∧
    (∀ j (hj : 2 * j < (ν.parts.sort (· ≥ ·)).length), (ν.parts.sort (· ≥ ·))[2 * j] % 4 = 1) ∧
    (∀ j (hj : 2 * j + 1 < (ν.parts.sort (· ≥ ·)).length),
      (ν.parts.sort (· ≥ ·))[2 * j + 1] % 4 = 3)

/-- Definitional formula for `IsDistinctAlternatingOdd`. -/
theorem isDistinctAlternatingOdd_def {m : ℕ} (ν : Nat.Partition m) :
    IsDistinctAlternatingOdd ν ↔
      ν ∈ Nat.Partition.oddDistincts m ∧ Odd (ν.parts.sort (· ≥ ·)).length ∧
        (∀ j (hj : 2 * j < (ν.parts.sort (· ≥ ·)).length), (ν.parts.sort (· ≥ ·))[2 * j] % 4 = 1) ∧
        (∀ j (hj : 2 * j + 1 < (ν.parts.sort (· ≥ ·)).length),
          (ν.parts.sort (· ≥ ·))[2 * j + 1] % 4 = 3) := Iff.rfl

/-- Constructive decidability of `IsDistinctAlternatingOdd`. -/
instance instDecidableIsDistinctAlternatingOdd {m : ℕ} (ν : Nat.Partition m) :
    Decidable (IsDistinctAlternatingOdd ν) :=
  let l := ν.parts.sort (· ≥ ·)
  decidable_of_iff
    (ν ∈ Nat.Partition.oddDistincts m ∧ l.length % 2 = 1 ∧
      ∀ i : Fin l.length, l[i.1] % 4 = if i.1 % 2 = 0 then 1 else 3)
    (by
      dsimp only [l]; rw [isDistinctAlternatingOdd_def, Nat.odd_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨fun j hj ↦ by simpa using h ⟨2 * j, hj⟩, fun j hj ↦ ?_⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
      · simpa [show (2 * j + 1) % 2 ≠ 0 by omega] using h ⟨2 * j + 1, hj⟩
      · rcases Nat.even_or_odd' i.1 with ⟨j, hj | hj⟩
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : i.1 % 2 = 0) hc]
          simpa [hj] using h0 j (hj ▸ i.2)
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega : i.1 % 2 ≠ 0)]
          simpa [hj] using h1 j (hj ▸ i.2))

/-- Literal finite set $\mathcal{DO}_m$ of partitions of `m` into an odd number of distinct odd
parts alternating between `4 * k + 1` and `4 * k + 3` in descending order. -/
def distinctAlternatingOddParts (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter IsDistinctAlternatingOdd

/-- Definitional formula for `distinctAlternatingOddParts`. -/
theorem distinctAlternatingOddParts_def (m : ℕ) :
    distinctAlternatingOddParts m = Finset.univ.filter IsDistinctAlternatingOdd := by rfl

@[simp, grind =] theorem mem_distinctAlternatingOddParts {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ distinctAlternatingOddParts m ↔
      ν ∈ Nat.Partition.oddDistincts m ∧ Odd (ν.parts.sort (· ≥ ·)).length ∧
        (∀ j (hj : 2 * j < (ν.parts.sort (· ≥ ·)).length), (ν.parts.sort (· ≥ ·))[2 * j] % 4 = 1) ∧
        (∀ j (hj : 2 * j + 1 < (ν.parts.sort (· ≥ ·)).length),
          (ν.parts.sort (· ≥ ·))[2 * j + 1] % 4 = 3) := by
  simp [distinctAlternatingOddParts_def, isDistinctAlternatingOdd_def]

private theorem mem_distinctAlternatingOddParts_of_sort_three {m a b c : ℕ}
    {ν : Nat.Partition m} (hs : ν.parts.sort (· ≥ ·) = [a, b, c]) (hab : b < a) (hbc : c < b)
    (ha : a % 4 = 1) (hb : b % 4 = 3) (hc : c % 4 = 1) :
    ν ∈ distinctAlternatingOddParts m := by
  have hparts : ν.parts = ([a, b, c] : Multiset ℕ) := by
    rw [← Multiset.sort_eq (r := (· ≥ ·)) ν.parts, hs]
  rw [mem_distinctAlternatingOddParts, mem_oddDistincts_iff]
  refine ⟨⟨fun p hp ↦ ?_, ?_⟩, by rw [hs]; exact ⟨1, rfl⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hparts, Multiset.mem_coe] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨p / 2, by omega⟩
  · rw [hparts, Multiset.coe_nodup]; simp; omega
  · have hj' : 2 * j < [a, b, c].length := hs ▸ hj
    rw [getElem_eq_of_eq hs hj hj']
    rcases j with _ | _ | j
    · simpa using ha
    · simpa using hc
    · simp only [List.length_cons, List.length_nil] at hj'; omega
  · have hj' : 2 * j + 1 < [a, b, c].length := hs ▸ hj
    rw [getElem_eq_of_eq hs hj hj']
    rcases j with _ | j
    · simpa using hb
    · simp only [List.length_cons, List.length_nil] at hj'; omega

/-- Minimal counterexample partition `9 + 7 + 1` of `17 = 4 * 4 + 1` at `n = 4`. -/
def exampleNineSevenOne : Nat.Partition 17 where
  parts := {9, 7, 1}
  parts_pos hp := by simp at hp; omega
  parts_sum := by decide

/-- Definitional formula for `exampleNineSevenOne.parts`. -/
theorem parts_exampleNineSevenOne : exampleNineSevenOne.parts = ({9, 7, 1} : Multiset ℕ) := by rfl

private theorem sort_parts_exampleNineSevenOne :
    exampleNineSevenOne.parts.sort (· ≥ ·) = [9, 7, 1] := sort_ge_eq_of_coe_eq (by rfl) (by decide)

/-- The partition `9 + 7 + 1` belongs to `distinctAlternatingOddParts 17`. -/
theorem exampleNineSevenOne_mem_distinctAlternatingOddParts :
    exampleNineSevenOne ∈ distinctAlternatingOddParts 17 :=
  mem_distinctAlternatingOddParts_of_sort_three sort_parts_exampleNineSevenOne
    (by decide) (by decide) rfl rfl rfl

/-- Infinite family of unpaired alternating-odd partitions `(4 * n - 7) + 7 + 1` of `4 * n + 1`
for all `n ≥ 4`. -/
def unpairedCounterexample {n : ℕ} (hn : 4 ≤ n) : Nat.Partition (4 * n + 1) where
  parts := (4 * n - 7) ::ₘ 7 ::ₘ {1}
  parts_pos hp := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  parts_sum := by simp only [Multiset.sum_cons, Multiset.sum_singleton]; omega

/-- Definitional formula for `(unpairedCounterexample hn).parts`. -/
theorem parts_unpairedCounterexample {n : ℕ} (hn : 4 ≤ n) :
    (unpairedCounterexample hn).parts = ({4 * n - 7, 7, 1} : Multiset ℕ) := by rfl

private theorem sort_parts_unpairedCounterexample {n : ℕ} (hn : 4 ≤ n) :
    (unpairedCounterexample hn).parts.sort (· ≥ ·) = [4 * n - 7, 7, 1] :=
  sort_ge_eq_of_coe_eq (by rfl) (by simp; omega)

/-- For every `n ≥ 4`, `unpairedCounterexample hn` belongs to
`distinctAlternatingOddParts (4 * n + 1)`. -/
theorem unpairedCounterexample_mem_distinctAlternatingOddParts {n : ℕ} (hn : 4 ≤ n) :
    unpairedCounterexample hn ∈ distinctAlternatingOddParts (4 * n + 1) :=
  mem_distinctAlternatingOddParts_of_sort_three (sort_parts_unpairedCounterexample hn)
    (by omega) (by decide) (by omega) rfl rfl

/-- The self-conjugate Young diagram reconstructed from `{4 * n - 7, 7, 1}` (`n ≥ 4`) has row `3`
of even length `2`, witnessing why `(4 * n - 7) + 7 + 1` does not correspond to a partition into
odd parts. -/
theorem rowLen_three_unpaired {n : ℕ} (hn : 4 ≤ n) :
    (YoungDiagram.ofMainDiagHooks ({4 * n - 7, 7, 1} : Finset ℕ)).rowLen 3 = 2 := by
  let S : Finset ℕ := {4 * n - 7, 7, 1}
  have hodd : ∀ h ∈ S, Odd h := by
    intro h hh; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    exacts [⟨2 * n - 4, by omega⟩, ⟨3, rfl⟩, ⟨0, rfl⟩]
  have hnot1 : 4 * n - 7 ∉ ({7, 1} : Finset ℕ) := by simp; omega
  have hcard : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  let D := YoungDiagram.ofMainDiagHooks S
  have hsc : D.IsSelfConjugate := YoungDiagram.isSelfConjugate_ofMainDiagHooks S
  have hdur : D.durfee = 3 := (YoungDiagram.durfee_ofMainDiagHooks hodd).trans hcard
  have hmd : D.mainDiagHooks = S := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hd0 : 0 < D.durfee := by omega
  have hd1 : 1 < D.durfee := by omega
  have hd2 : 2 < D.durfee := by omega
  have hmem0 : D.mainDiagHook 0 ∈ S := hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨0, hd0, rfl⟩
  have hmem1 : D.mainDiagHook 1 ∈ S := hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨1, hd1, rfl⟩
  have hmem2 : D.mainDiagHook 2 ∈ S := hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨2, hd2, rfl⟩
  have hlt01 := D.strictAntiOn_mainDiagHook hd0 hd1 (by decide)
  have hlt12 := D.strictAntiOn_mainDiagHook hd1 hd2 (by decide)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1 hmem2
  have hr1 := hsc.mainDiagHook_add_two_mul_add_one hd1
  have hr2 := hsc.mainDiagHook_add_two_mul_add_one hd2
  have hge : 2 ≤ D.rowLen 3 := by
    have h13 : (1, 3) ∈ D := D.mem_iff_lt_rowLen.mpr (by omega)
    have := D.mem_iff_lt_rowLen.mp ((hsc.mem_swap_iff (c := (3, 1))).mp h13); omega
  have hle : D.rowLen 3 ≤ 2 := by
    by_contra! hgt
    have := D.mem_iff_lt_rowLen.mp
      ((hsc.mem_swap_iff (c := (2, 3))).mp (D.mem_iff_lt_rowLen.mpr hgt)); omega
  exact le_antisymm hle hge

private theorem strictAnti_sort_parts_of_nodup {m : ℕ} {ν : Nat.Partition m}
    (hnodup : ν.parts.Nodup) : (ν.parts.sort (· ≥ ·)).Pairwise (· > ·) :=
  List.Pairwise.imp₂ (fun _ _ hle hne ↦ lt_of_le_of_ne hle hne.symm)
    (Multiset.pairwise_sort ν.parts (· ≥ ·))
    (Multiset.coe_nodup.mp ((Multiset.sort_eq (r := (· ≥ ·)) ν.parts).symm ▸ hnodup))

private theorem sum_ge_twenty_five_of_len_ge_five :
    ∀ {l : List ℕ}, l.Pairwise (· > ·) → (∀ x ∈ l, Odd x) → 5 ≤ l.length → 25 ≤ l.sum
  | a :: b :: c :: d :: e :: _, hp, hodd, _ => by
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨⟨hab, _, _, _⟩, ⟨hbc, _, _⟩, ⟨hcd, _⟩, ⟨hde, _⟩, _⟩ := hp
    obtain ⟨_, hka⟩ := hodd a (by simp); obtain ⟨_, hkb⟩ := hodd b (by simp)
    obtain ⟨_, hkc⟩ := hodd c (by simp); obtain ⟨_, hkd⟩ := hodd d (by simp)
    obtain ⟨_, hke⟩ := hodd e (by simp); simp only [List.sum_cons]; omega
  | [], _, _, hlen | [_], _, _, hlen | [_, _], _, _, hlen
  | [_, _, _], _, _, hlen | [_, _, _, _], _, _, hlen => by simp at hlen

private theorem eq_single_or_triple_of_le_seventeen {m : ℕ} {ν : Nat.Partition m} (hm : m ≤ 17)
    (hν : ν ∈ distinctAlternatingOddParts m) :
    ν.parts.sort (· ≥ ·) = [m] ∨
      ∃ a b : ℕ, b < a ∧ 1 < b ∧ a % 4 = 1 ∧ b % 4 = 3 ∧ a + b + 1 = m ∧
        ν.parts.sort (· ≥ ·) = [a, b, 1] := by
  obtain ⟨hod, hlen_odd, hmod0, hmod1⟩ := mem_distinctAlternatingOddParts.mp hν
  obtain ⟨hodd, hnodup⟩ := mem_oddDistincts_iff.mp hod
  have hgt := strictAnti_sort_parts_of_nodup hnodup
  have hsum : (ν.parts.sort (· ≥ ·)).sum = m := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, ν.parts_sum]
  have hl_odd : ∀ x ∈ ν.parts.sort (· ≥ ·), Odd x :=
    fun x hx ↦ hodd x ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hlt5 : (ν.parts.sort (· ≥ ·)).length < 5 := by
    by_contra! hge5; have := sum_ge_twenty_five_of_len_ge_five hgt hl_odd hge5; omega
  obtain ⟨r, hr⟩ := hlen_odd
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hlen1 : (ν.parts.sort (· ≥ ·)).length = 1 := by omega
    rcases hs : ν.parts.sort (· ≥ ·) with _ | ⟨a, _ | _⟩
    · simp [hs] at hlen1
    · rw [hs] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      exact Or.inl (hsum ▸ rfl)
    · simp [hs] at hlen1
  · have hlen3 : (ν.parts.sort (· ≥ ·)).length = 3 := by omega
    rcases hs : ν.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp [hs] at hlen3
    · simp [hs] at hlen3
    · simp [hs] at hlen3
    · rw [hs] at hgt hsum
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hgt
      have h0lt : 2 * 0 < (ν.parts.sort (· ≥ ·)).length := by omega
      have h1lt : 2 * 0 + 1 < (ν.parts.sort (· ≥ ·)).length := by omega
      have h2lt : 2 * 1 < (ν.parts.sort (· ≥ ·)).length := by omega
      have ha4 : a % 4 = 1 := by
        have := hmod0 0 h0lt; rwa [getElem_eq_of_eq hs h0lt (by simp)] at this
      have hb4 : b % 4 = 3 := by
        have := hmod1 0 h1lt; rwa [getElem_eq_of_eq hs h1lt (by simp)] at this
      have hc4 : c % 4 = 1 := by
        have := hmod0 1 h2lt; rwa [getElem_eq_of_eq hs h2lt (by simp)] at this
      obtain ⟨_, hc_odd⟩ := hl_odd c (by rw [hs]; simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have hc1 : c = 1 := by omega
      subst hc1; exact Or.inr ⟨a, b, hgt.1.1, hgt.2.1, ha4, hb4, by omega, rfl⟩
    · simp [hs] at hlen3

/-- At `n = 4` (`4 * n + 1 = 17`), `(selfConjOddParts 17).card = 2`. -/
theorem card_selfConjOddParts_seventeen : (selfConjOddParts 17).card = 2 := by
  change (selfConjOddParts (4 * 4 + 1)).card = 2
  rw [← card_selfConjOddFerrers_eq_card_selfConjOddParts 4,
    ← partitionNu_eq_card_selfConjOddFerrers 4, partitionNu_four]

/-- At `n = 4` (`4 * n + 1 = 17`), `(distinctAlternatingOddParts 17).card = 3`, consisting of
`17`, `13 + 3 + 1`, and `9 + 7 + 1`. -/
theorem card_distinctAlternatingOddParts_seventeen :
    (distinctAlternatingOddParts 17).card = 3 := by
  let p17 : Nat.Partition 17 := ⟨{17}, fun hp ↦ by simp at hp; omega, by decide⟩
  let p13 : Nat.Partition 17 := ⟨13 ::ₘ 3 ::ₘ {1}, fun hp ↦ by simp at hp; omega, by decide⟩
  have hp17_sort : p17.parts.sort (· ≥ ·) = [17] := sort_ge_eq_of_coe_eq (by rfl) (by decide)
  have hp13_sort : p13.parts.sort (· ≥ ·) = [13, 3, 1] := sort_ge_eq_of_coe_eq (by rfl) (by decide)
  have hp17_mem : p17 ∈ distinctAlternatingOddParts 17 := by
    rw [mem_distinctAlternatingOddParts, mem_oddDistincts_iff]
    refine ⟨⟨fun p hp ↦ ?_, by decide⟩,
      by rw [hp17_sort]; exact ⟨0, rfl⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Multiset.mem_singleton.mp hp with rfl; exact ⟨8, rfl⟩
    · have hj' : 2 * j < [17].length := hp17_sort ▸ hj
      rw [getElem_eq_of_eq hp17_sort hj hj']
      rcases j with _ | j
      · simp
      · simp only [List.length_cons, List.length_nil] at hj'; omega
    · have hj' : 2 * j + 1 < [17].length := hp17_sort ▸ hj
      simp only [List.length_cons, List.length_nil] at hj'; omega
  have hp13_mem : p13 ∈ distinctAlternatingOddParts 17 :=
    mem_distinctAlternatingOddParts_of_sort_three hp13_sort (by decide) (by decide) rfl rfl rfl
  have heq : distinctAlternatingOddParts 17 = {p17, p13, exampleNineSevenOne} := by
    ext ν; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hν ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_single_or_triple_of_le_seventeen le_rfl hν with hs | ⟨a, b, hab, hb1, ha4, hb4,
          hsum, hs⟩
      · left; apply Nat.Partition.ext; rw [← Multiset.sort_eq (r := (· ≥ ·)) ν.parts, hs]; rfl
      · rcases (by omega : (a = 13 ∧ b = 3) ∨ (a = 9 ∧ b = 7)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; left; apply Nat.Partition.ext
          rw [← Multiset.sort_eq (r := (· ≥ ·)) ν.parts, hs]; rfl
        · right; right; apply Nat.Partition.ext
          rw [← Multiset.sort_eq (r := (· ≥ ·)) ν.parts, hs]; rfl
    · rcases h with rfl | rfl | rfl
      exacts [hp17_mem, hp13_mem, exampleNineSevenOne_mem_distinctAlternatingOddParts]
  have hne12 : p17 ≠ p13 := fun h ↦ by
    have hc := congrArg (fun q : Nat.Partition 17 ↦ q.parts.card) h; simp [p17, p13] at hc
  have hne13 : p17 ≠ exampleNineSevenOne := fun h ↦ by
    have hc := congrArg (fun q : Nat.Partition 17 ↦ q.parts.card) h
    simp [p17, parts_exampleNineSevenOne] at hc
  have hne23 : p13 ≠ exampleNineSevenOne := fun h ↦ by
    have hc := congrArg (fun q : Nat.Partition 17 ↦ (q.parts.sort (· ≥ ·))[0]?) h
    rw [hp13_sort, sort_parts_exampleNineSevenOne] at hc; simp at hc
  rw [heq, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Explicit cardinality inequality $|\mathcal{S}_{17}| \ne |\mathcal{DO}_{17}|$ at `n = 4`. -/
theorem card_selfConjOddParts_ne_card_distinctAlternatingOddParts_four :
    (selfConjOddParts (4 * 4 + 1)).card ≠ (distinctAlternatingOddParts (4 * 4 + 1)).card := by
  change (selfConjOddParts 17).card ≠ (distinctAlternatingOddParts 17).card
  rw [card_selfConjOddParts_seventeen, card_distinctAlternatingOddParts_seventeen]; decide

/-! ### 4. Repaired Class $\mathcal{DO}^{\mathrm{paired}}_{4n+1}$ and Induced Bijections -/

/-- Paired alternating-odd predicate: `ν ∈ distinctAlternatingOddParts m` whose descending list
`l = ν.parts.sort (· ≥ ·)` satisfies the hook-pairing identity `l[2 * k + 1] = l[2 * k + 2] + 2`
for every `2 * k + 2 < l.length`. -/
def IsDistinctPairedOdd {m : ℕ} (ν : Nat.Partition m) : Prop :=
  ν ∈ distinctAlternatingOddParts m ∧
    ∀ k (hk : 2 * k + 2 < (ν.parts.sort (· ≥ ·)).length),
      (ν.parts.sort (· ≥ ·))[2 * k + 1] = (ν.parts.sort (· ≥ ·))[2 * k + 2] + 2

/-- Definitional formula for `IsDistinctPairedOdd`. -/
theorem isDistinctPairedOdd_def {m : ℕ} (ν : Nat.Partition m) :
    IsDistinctPairedOdd ν ↔
      ν ∈ distinctAlternatingOddParts m ∧
        ∀ k (hk : 2 * k + 2 < (ν.parts.sort (· ≥ ·)).length),
          (ν.parts.sort (· ≥ ·))[2 * k + 1] = (ν.parts.sort (· ≥ ·))[2 * k + 2] + 2 := Iff.rfl

/-- Constructive decidability of `IsDistinctPairedOdd`. -/
instance instDecidableIsDistinctPairedOdd {m : ℕ} (ν : Nat.Partition m) :
    Decidable (IsDistinctPairedOdd ν) :=
  let l := ν.parts.sort (· ≥ ·)
  decidable_of_iff
    (ν ∈ distinctAlternatingOddParts m ∧
      ∀ i : Fin l.length, (hi : 2 * i.1 + 2 < l.length) → l[2 * i.1 + 1] = l[2 * i.1 + 2] + 2)
    (by
      dsimp only [l]; rw [isDistinctPairedOdd_def]
      exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ h ⟨k, by omega⟩ hk, fun h i hi ↦ h i.1 hi⟩)

/-- Repaired finite set $\mathcal{DO}^{\mathrm{paired}}_m$ of paired alternating distinct-odd
partitions of `m`. -/
def distinctPairedOddParts (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter IsDistinctPairedOdd

/-- Definitional formula for `distinctPairedOddParts`. -/
theorem distinctPairedOddParts_def (m : ℕ) :
    distinctPairedOddParts m = Finset.univ.filter IsDistinctPairedOdd := by rfl

@[simp, grind =] theorem mem_distinctPairedOddParts {m : ℕ} {ν : Nat.Partition m} :
    ν ∈ distinctPairedOddParts m ↔
      ν ∈ distinctAlternatingOddParts m ∧
        ∀ k (hk : 2 * k + 2 < (ν.parts.sort (· ≥ ·)).length),
          (ν.parts.sort (· ≥ ·))[2 * k + 1] = (ν.parts.sort (· ≥ ·))[2 * k + 2] + 2 := by
  simp [distinctPairedOddParts_def, isDistinctPairedOdd_def]

/-- Inclusion $\mathcal{DO}^{\mathrm{paired}}_m \subseteq \mathcal{DO}_m$. -/
theorem distinctPairedOddParts_subset_distinctAlternatingOddParts (m : ℕ) :
    distinctPairedOddParts m ⊆ distinctAlternatingOddParts m :=
  fun _ h ↦ (mem_distinctPairedOddParts.mp h).1

/-- For `n ≤ 3`, every partition in `distinctAlternatingOddParts (4 * n + 1)` automatically
satisfies the pairing condition, yielding equality of the two classes. -/
theorem distinctPairedOddParts_eq_distinctAlternatingOddParts_of_le_three {n : ℕ} (hn : n ≤ 3) :
    distinctPairedOddParts (4 * n + 1) = distinctAlternatingOddParts (4 * n + 1) := by
  ext ν; simp only [mem_distinctPairedOddParts, and_iff_left_iff_imp]; intro hν k hk
  rcases eq_single_or_triple_of_le_seventeen (by omega) hν with hs | ⟨a, b, hab, hb1, ha4, hb4,
      hsum, hs⟩
  · simp [hs] at hk
  · have hk3 : 2 * k + 2 < 3 := by rw [hs] at hk; exact hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [getElem_eq_of_eq hs (Nat.lt_of_succ_lt hk) (by simp), getElem_eq_of_eq hs hk (by simp)]
    simp; omega

private theorem sort_mainDiagHooks_val (M : YoungDiagram) :
    M.mainDiagHooks.val.sort (· ≥ ·) = (List.range M.durfee).map M.mainDiagHook := by
  refine sort_ge_eq_of_coe_eq ?_ ?_
  · rw [YoungDiagram.mainDiagHooks_def]
    have hinj : Set.InjOn M.mainDiagHook (Finset.range M.durfee : Set ℕ) :=
      fun a ha b hb h ↦ M.strictAntiOn_mainDiagHook.injOn
        (Finset.mem_range.mp (Finset.mem_coe.mp ha))
        (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h
    rw [Finset.image_val_of_injOn hinj]; rfl
  · rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun {i j} hi hj hlt ↦ (M.strictAntiOn_mainDiagHook
        (List.mem_range.mp hi) (List.mem_range.mp hj) hlt).le)
      List.pairwise_lt_range

private theorem selfConjEquiv_mem_paired_of_mem_selfConjOddParts (n : ℕ)
    (μ : selfConjOddParts (4 * n + 1)) :
    (selfConjEquivOddDistincts (4 * n + 1)
      ⟨μ.1, mem_selfConjParts.mpr (mem_selfConjOddParts.mp μ.2).1⟩).1 ∈
      distinctPairedOddParts (4 * n + 1) := by
  obtain ⟨hsc_part, hodd_parts⟩ := mem_selfConjOddParts_iff_parts.mp μ.2
  let M := YoungDiagram.ofPartition μ.1
  have hsc : M.IsSelfConjugate := Nat.Partition.isSelfConjugate_iff_ofPartition.mp hsc_part
  have hcard : M.card = 4 * n + 1 := YoungDiagram.card_ofPartition μ.1
  have hne : M ≠ ⊥ := fun hbot ↦ by have h0 : M.card = 0 := by rw [hbot]; rfl
                                    omega
  have hodd_row : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i) := by
    intro i hi
    have hlt : i < M.rowLens.length :=
      M.length_rowLens.symm ▸ M.lt_colLen_zero_of_mem (M.mem_iff_lt_rowLen.mpr hi)
    have hmem : M.rowLen i ∈ M.rowLens := M.get_rowLens (h := hlt) ▸ List.getElem_mem hlt
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hmem
    exact hodd_parts _ ((Multiset.mem_sort (· ≥ ·)).mp hmem)
  let ν := selfConjEquivOddDistincts (4 * n + 1) ⟨μ.1, mem_selfConjParts.mpr hsc_part⟩
  have hsort : ν.1.parts.sort (· ≥ ·) = (List.range M.durfee).map M.mainDiagHook := by
    rw [parts_selfConjEquivOddDistincts]; exact sort_mainDiagHooks_val M
  rw [mem_distinctPairedOddParts, mem_distinctAlternatingOddParts]
  refine ⟨⟨ν.2, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsort, List.length_map, List.length_range]
    exact odd_durfee_of_odd_rows hsc hne hodd_row
  · intro j hj
    have hj_map : 2 * j < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hj
    have hj_dur : 2 * j < M.durfee := by
      simpa only [List.length_map, List.length_range] using hj_map
    rw [getElem_eq_of_eq hsort hj hj_map, List.getElem_map, List.getElem_range]
    have hr := hsc.mainDiagHook_add_two_mul_add_one hj_dur
    have hpos : 0 < M.rowLen (2 * j) :=
      (Nat.zero_le _).trans_lt (M.mem_iff_lt_rowLen.mp (M.lt_durfee_iff.mp hj_dur))
    obtain ⟨q, hq⟩ := hodd_row (2 * j) hpos; omega
  · intro j hj
    have hj_map : 2 * j + 1 < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hj
    have hj_dur : 2 * j + 1 < M.durfee := by
      simpa only [List.length_map, List.length_range] using hj_map
    rw [getElem_eq_of_eq hsort hj hj_map, List.getElem_map, List.getElem_range]
    have hr := hsc.mainDiagHook_add_two_mul_add_one hj_dur
    have hpos : 0 < M.rowLen (2 * j + 1) :=
      (Nat.zero_le _).trans_lt (M.mem_iff_lt_rowLen.mp (M.lt_durfee_iff.mp hj_dur))
    obtain ⟨q, hq⟩ := hodd_row (2 * j + 1) hpos; omega
  · intro k hk
    have hk_map : 2 * k + 2 < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hk
    have hk_dur : 2 * k + 2 < M.durfee := by
      simpa only [List.length_map, List.length_range] using hk_map
    have hk1 : 2 * k + 1 < (ν.1.parts.sort (· ≥ ·)).length := Nat.lt_of_succ_lt hk
    have hk1_map : 2 * k + 1 < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hk1
    rw [getElem_eq_of_eq hsort hk1 hk1_map, getElem_eq_of_eq hsort hk hk_map,
      List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
    exact mainDiagHook_pair_of_odd_rows hsc hodd_row hk_dur

private theorem selfConjEquiv_symm_mem_selfConjOddParts_of_mem_paired (n : ℕ)
    (ν : distinctPairedOddParts (4 * n + 1)) :
    ((selfConjEquivOddDistincts (4 * n + 1)).symm
      ⟨ν.1, (mem_distinctAlternatingOddParts.mp
        (mem_distinctPairedOddParts.mp ν.2).1).1⟩).1 ∈ selfConjOddParts (4 * n + 1) := by
  obtain ⟨halt, hpair⟩ := mem_distinctPairedOddParts.mp ν.2
  obtain ⟨hod, hlen_odd, hmod0, hmod1⟩ := mem_distinctAlternatingOddParts.mp halt
  let μ := (selfConjEquivOddDistincts (4 * n + 1)).symm ⟨ν.1, hod⟩
  have hsc_part : μ.1.IsSelfConjugate := mem_selfConjParts.mp μ.2
  let M := YoungDiagram.ofPartition μ.1
  have hsc : M.IsSelfConjugate := Nat.Partition.isSelfConjugate_iff_ofPartition.mp hsc_part
  have hparts_eq : M.mainDiagHooks.val = ν.1.parts :=
    congrArg (fun x : Nat.Partition.oddDistincts (4 * n + 1) ↦ x.1.parts)
      ((selfConjEquivOddDistincts (4 * n + 1)).apply_symm_apply ⟨ν.1, hod⟩)
  have hsort : ν.1.parts.sort (· ≥ ·) = (List.range M.durfee).map M.mainDiagHook := by
    rw [← hparts_eq]; exact sort_mainDiagHooks_val M
  rw [hsort, List.length_map, List.length_range] at hlen_odd
  have hodd_row : ∀ i, 0 < M.rowLen i → Odd (M.rowLen i) := by
    intro i hi
    rcases lt_or_ge i M.durfee with hilt | hige
    · have hr := hsc.mainDiagHook_add_two_mul_add_one hilt
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · have hj_len : 2 * j < (ν.1.parts.sort (· ≥ ·)).length := by
          rw [hsort, List.length_map, List.length_range]; exact hilt
        have hj_map : 2 * j < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hj_len
        have hj := hmod0 j hj_len
        rw [getElem_eq_of_eq hsort hj_len hj_map, List.getElem_map, List.getElem_range] at hj
        exact ⟨(M.rowLen (2 * j) - 1) / 2, by omega⟩
      · have hj_len : 2 * j + 1 < (ν.1.parts.sort (· ≥ ·)).length := by
          rw [hsort, List.length_map, List.length_range]; exact hilt
        have hj_map : 2 * j + 1 < ((List.range M.durfee).map M.mainDiagHook).length :=
          hsort ▸ hj_len
        have hj := hmod1 j hj_len
        rw [getElem_eq_of_eq hsort hj_len hj_map, List.getElem_map, List.getElem_range] at hj
        exact ⟨(M.rowLen (2 * j + 1) - 1) / 2, by omega⟩
    · have hle_dur : M.rowLen i ≤ M.durfee := by
        by_contra! hgt
        exact (lt_irrefl M.durfee)
          (M.lt_durfee_iff.mpr (M.up_left_mem hige le_rfl (M.mem_iff_lt_rowLen.mpr hgt)))
      by_contra hnot_odd
      obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot_odd
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨d, hd_eq⟩ := hlen_odd
      have hklt : 2 * k + 2 < M.durfee := by omega
      have hk_len : 2 * k + 2 < (ν.1.parts.sort (· ≥ ·)).length := by
        rw [hsort, List.length_map, List.length_range]; exact hklt
      have hk1_len : 2 * k + 1 < (ν.1.parts.sort (· ≥ ·)).length := Nat.lt_of_succ_lt hk_len
      have hk_map : 2 * k + 2 < ((List.range M.durfee).map M.mainDiagHook).length := hsort ▸ hk_len
      have hk1_map : 2 * k + 1 < ((List.range M.durfee).map M.mainDiagHook).length :=
        hsort ▸ hk1_len
      have hhk := hpair k hk_len
      rw [getElem_eq_of_eq hsort hk1_len hk1_map, getElem_eq_of_eq hsort hk_len hk_map,
        List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range] at hhk
      have hr1 := hsc.mainDiagHook_add_two_mul_add_one (by omega : 2 * k + 1 < M.durfee)
      have hr2 := hsc.mainDiagHook_add_two_mul_add_one hklt
      have hcell1 : (i, 2 * k + 1) ∈ M := M.mem_iff_lt_rowLen.mpr (by omega)
      have hlt_r : i < M.rowLen (2 * k + 1) :=
        M.mem_iff_lt_rowLen.mp ((hsc.mem_swap_iff (c := (2 * k + 1, i))).mp hcell1)
      have hge_r : M.rowLen (2 * k + 2) ≤ i := by
        by_contra! hlt'
        have := M.mem_iff_lt_rowLen.mp
          ((hsc.mem_swap_iff (c := (i, 2 * k + 2))).mp (M.mem_iff_lt_rowLen.mpr hlt')); omega
      omega
  refine mem_selfConjOddParts_iff_parts.mpr ⟨hsc_part, fun p hp ↦ ?_⟩
  have hmem_sort : p ∈ (YoungDiagram.ofPartition μ.1).rowLens := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]; exact (Multiset.mem_sort (· ≥ ·)).mpr hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem_sort
  rw [M.get_rowLens]
  exact hodd_row i (M.get_rowLens (h := hi) ▸ M.pos_of_mem_rowLens _ (List.getElem_mem hi))

/-- Bijection $\mathcal{S}_{4n+1} \simeq \mathcal{DO}^{\mathrm{paired}}_{4n+1}$ obtained by
restricting `selfConjEquivOddDistincts (4 * n + 1)` to self-conjugate partitions into odd parts. -/
def distinctPairedOddEquiv (n : ℕ) :
    selfConjOddParts (4 * n + 1) ≃ distinctPairedOddParts (4 * n + 1) where
  toFun μ := ⟨(selfConjEquivOddDistincts (4 * n + 1)
    ⟨μ.1, mem_selfConjParts.mpr (mem_selfConjOddParts.mp μ.2).1⟩).1,
    selfConjEquiv_mem_paired_of_mem_selfConjOddParts n μ⟩
  invFun ν := ⟨((selfConjEquivOddDistincts (4 * n + 1)).symm
    ⟨ν.1, (mem_distinctAlternatingOddParts.mp (mem_distinctPairedOddParts.mp ν.2).1).1⟩).1,
    selfConjEquiv_symm_mem_selfConjOddParts_of_mem_paired n ν⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((selfConjEquivOddDistincts (4 * n + 1)).symm_apply_apply
      ⟨μ.1, mem_selfConjParts.mpr (mem_selfConjOddParts.mp μ.2).1⟩)
  right_inv ν := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((selfConjEquivOddDistincts (4 * n + 1)).apply_symm_apply
      ⟨ν.1, (mem_distinctAlternatingOddParts.mp (mem_distinctPairedOddParts.mp ν.2).1).1⟩)

@[simp] theorem parts_distinctPairedOddEquiv (n : ℕ) (μ : selfConjOddParts (4 * n + 1)) :
    (distinctPairedOddEquiv n μ).1.parts =
      (YoungDiagram.ofPartition μ.1).mainDiagHooks.val := by rfl

/-- Equinumerosity $|\mathcal{S}_{4n+1}| = |\mathcal{DO}^{\mathrm{paired}}_{4n+1}|$ for every
`n : ℕ`. -/
theorem card_selfConjOddParts_eq_card_distinctPairedOddParts (n : ℕ) :
    (selfConjOddParts (4 * n + 1)).card = (distinctPairedOddParts (4 * n + 1)).card := by
  rw [← Fintype.card_coe (selfConjOddParts (4 * n + 1)),
    ← Fintype.card_coe (distinctPairedOddParts (4 * n + 1))]
  exact Fintype.card_congr (distinctPairedOddEquiv n)

/-- Agreement $|\mathcal{S}_{4n+1}| = |\mathcal{DO}_{4n+1}|$ for all `n ≤ 3`. -/
theorem card_selfConjOddParts_eq_card_distinctAlternatingOddParts_of_le_three {n : ℕ}
    (hn : n ≤ 3) :
    (selfConjOddParts (4 * n + 1)).card = (distinctAlternatingOddParts (4 * n + 1)).card := by
  rw [card_selfConjOddParts_eq_card_distinctPairedOddParts,
    distinctPairedOddParts_eq_distinctAlternatingOddParts_of_le_three hn]

/-- For every `n ≥ 4`, `unpairedCounterexample hn` does not belong to
`distinctPairedOddParts (4 * n + 1)`. -/
theorem unpairedCounterexample_notMem_distinctPairedOddParts {n : ℕ} (hn : 4 ≤ n) :
    unpairedCounterexample hn ∉ distinctPairedOddParts (4 * n + 1) := by
  rw [mem_distinctPairedOddParts]; rintro ⟨_, hpair⟩
  have hs := sort_parts_unpairedCounterexample hn
  have h2lt : 2 * 0 + 2 < ((unpairedCounterexample hn).parts.sort (· ≥ ·)).length := by
    rw [hs]; simp
  have h0 := hpair 0 h2lt
  rw [getElem_eq_of_eq hs (Nat.lt_of_succ_lt h2lt) (by simp),
    getElem_eq_of_eq hs h2lt (by simp)] at h0; simp at h0

/-- Universal strict inequality $|\mathcal{S}_{4n+1}| < |\mathcal{DO}_{4n+1}|$ for all `n ≥ 4`. -/
theorem selfConjOddParts_card_lt_distinctAlternatingOddParts {n : ℕ} (hn : 4 ≤ n) :
    (selfConjOddParts (4 * n + 1)).card < (distinctAlternatingOddParts (4 * n + 1)).card := by
  rw [card_selfConjOddParts_eq_card_distinctPairedOddParts]
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (distinctPairedOddParts_subset_distinctAlternatingOddParts (4 * n + 1)) |>.mpr
    ⟨unpairedCounterexample hn, unpairedCounterexample_mem_distinctAlternatingOddParts hn,
      unpairedCounterexample_notMem_distinctPairedOddParts hn⟩)

/-- Induced bijection $\mathcal{D}_{2n+1} \simeq \mathcal{DO}^{\mathrm{paired}}_{4n+1}$ obtained by
conjugating Andersen's bijection `andersenBij n` by `distinctOddEvenEquiv n` and
`distinctPairedOddEquiv n`. -/
def inducedDistinctBij (n : ℕ) :
    distinctOddEvenParts (2 * n + 1) ≃ distinctPairedOddParts (4 * n + 1) :=
  (distinctOddEvenEquiv n).symm.trans ((andersenBij n).trans (distinctPairedOddEquiv n))

/-- Definitional formula for `inducedDistinctBij`. -/
theorem inducedDistinctBij_def (n : ℕ) :
    inducedDistinctBij n =
      (distinctOddEvenEquiv n).symm.trans ((andersenBij n).trans (distinctPairedOddEquiv n)) := by
  rfl

private theorem multiset_map_range_succ (g : ℕ → ℕ) (m : ℕ) :
    (Multiset.range (m + 1)).map g = g 0 ::ₘ ((Multiset.range m).map fun k ↦ g (k + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Multiset.range_succ, Multiset.map_cons, ih, Multiset.range_succ, Multiset.map_cons,
      Multiset.cons_swap]

private theorem multiset_map_range_two_mul_add_one (f : ℕ → ℕ) (m : ℕ) :
    (Multiset.range (2 * m + 1)).map f =
      f 0 ::ₘ ((Multiset.range m).bind fun k ↦ {f (2 * k + 1), f (2 * k + 2)}) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hr : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hr, Multiset.range_succ, Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, ih,
      Multiset.range_succ, Multiset.cons_bind, show (2 * m + 1) + 1 = 2 * m + 2 by omega,
      Multiset.cons_swap (f (2 * m + 1)) (f 0), Multiset.cons_swap (f (2 * m + 2)) (f 0),
      Multiset.pair_comm (f (2 * m + 1)) (f (2 * m + 2))]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Direct combinatorial part evaluation of `inducedDistinctBij`: given
`ν ∈ distinctOddEvenParts (2 * n + 1)` with unique odd part `o` and even-part multiset
`ν.1.parts.filter Even`, `inducedDistinctBij n ν` replaces `o` by `2 * o - 1` and splits each even
part `e` into `{e + 1, e - 1}`. -/
theorem parts_inducedDistinctBij {n : ℕ} (ν : distinctOddEvenParts (2 * n + 1)) {o : ℕ}
    (ho : o ∈ ν.1.parts) (hodd : Odd o) :
    (inducedDistinctBij n ν).1.parts =
      (2 * o - 1) ::ₘ ((ν.1.parts.filter Even).bind fun e ↦ {e + 1, e - 1}) := by
  let Dsub := (distinctOddEvenEquiv n).symm ν
  have hsc : Dsub.1.IsSelfConjugate := (mem_selfConjOddFerrers.mp Dsub.2).1
  have hne : Dsub.1 ≠ ⊥ := ne_bot_of_mem_selfConjOddFerrers (by omega) Dsub.2
  have hd_pos : 0 < Dsub.1.durfee := Nat.pos_of_ne_zero (mt YoungDiagram.durfee_eq_zero_iff.mp hne)
  obtain ⟨m, hm⟩ : ∃ m, Dsub.1.durfee = m + 1 := ⟨Dsub.1.durfee - 1, by omega⟩
  have hν_parts : ν.1.parts =
      ((Finset.range Dsub.1.durfee).image (oddFerrersHookWeight Dsub.1)).val :=
    (congrArg (fun x : distinctOddEvenParts (2 * n + 1) ↦ x.1.parts)
      ((distinctOddEvenEquiv n).apply_symm_apply ν)).symm
  have hν_split : ν.1.parts = oddFerrersHookWeight Dsub.1 0 ::ₘ
      ((Multiset.range m).map fun k ↦ oddFerrersHookWeight Dsub.1 (k + 1)) := by
    rw [hν_parts, Finset.image_val_of_injOn (injOn_oddFerrersHookWeight hsc hne), hm,
      Finset.range_val, multiset_map_range_succ]
  have hw0_odd : Odd (oddFerrersHookWeight Dsub.1 0) := odd_oddFerrersHookWeight_zero hsc hne
  have hwk_even : ∀ k ∈ Multiset.range m, Even (oddFerrersHookWeight Dsub.1 (k + 1)) := by
    intro k hk; have hklt : k + 1 < Dsub.1.durfee := by have := Multiset.mem_range.mp hk; omega
    rw [oddFerrersHookWeight_succ_eq_frobeniusArm hsc hklt]
    exact ⟨2 * Dsub.1.frobeniusArm (k + 1) + 1, by omega⟩
  have ho_eq : o = oddFerrersHookWeight Dsub.1 0 := by
    rw [hν_split, Multiset.mem_cons] at ho
    rcases ho with rfl | hmem
    · rfl
    · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hmem
      obtain ⟨r₁, hr₁⟩ := hodd; obtain ⟨r₂, hr₂⟩ := hwk_even k hk; omega
  have heven_eq : ν.1.parts.filter Even =
      (Multiset.range m).map fun k ↦ oddFerrersHookWeight Dsub.1 (k + 1) := by
    rw [hν_split, Multiset.filter_cons_of_neg _ (Nat.not_even_iff_odd.mpr hw0_odd),
      Multiset.filter_eq_self.mpr]
    intro e he; obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp he; exact hwk_even k hk
  change (distinctPairedOddEquiv n (andersenBij n Dsub)).1.parts = _
  rw [parts_distinctPairedOddEquiv, andersenBij_apply, ofPartition_andersenMap,
    mainDiagHooks_andersenDiagram hsc, andersenTargetHooks_of_ne_bot hne]
  have hinj_t : Set.InjOn (andersenTargetHook Dsub.1)
      (Finset.range (2 * Dsub.1.durfee - 1) : Set ℕ) :=
    fun a ha b hb h ↦ (strictAntiOn_andersenTargetHook hsc hne).injOn
      (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h
  rw [Finset.image_val_of_injOn hinj_t, hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    Finset.range_val, multiset_map_range_two_mul_add_one, andersenTargetHook_zero, ← ho_eq,
    heven_eq, Multiset.bind_map]
  simp only [andersenTargetHook_two_mul_add_one, andersenTargetHook_two_mul_add_two]

/-! ### 5. Unified Equinumerosity with $p_\nu(n)$ and Worked Example ($n = 5$) -/

/-- Combinatorial identity $p_\nu(n) = |\mathcal{S}_{4n+1}|$ for every `n : ℕ`. -/
theorem partitionNu_eq_card_selfConjOddParts (n : ℕ) :
    partitionNu n = (selfConjOddParts (4 * n + 1)).card := by
  rw [partitionNu_eq_card_selfConjOddFerrers, card_selfConjOddFerrers_eq_card_selfConjOddParts]

/-- Equinumerosity $|\mathcal{D}_{2n+1}| = |\mathcal{DO}^{\mathrm{paired}}_{4n+1}|$ induced by
`inducedDistinctBij`. -/
theorem card_distinctOddEvenParts_eq_card_distinctPairedOddParts (n : ℕ) :
    (distinctOddEvenParts (2 * n + 1)).card = (distinctPairedOddParts (4 * n + 1)).card := by
  rw [← Fintype.card_coe (distinctOddEvenParts (2 * n + 1)),
    ← Fintype.card_coe (distinctPairedOddParts (4 * n + 1))]
  exact Fintype.card_congr (inducedDistinctBij n)

/-- Unified equinumerosity of `partitionNu n` across all four partition and diagram classes
$\mathcal{O}_{2n+1}$, $\mathcal{S}_{4n+1}$, $\mathcal{D}_{2n+1}$, and
$\mathcal{DO}^{\mathrm{paired}}_{4n+1}$. -/
theorem partitionNu_eq_all_classes (n : ℕ) :
    partitionNu n = (selfConjOddFerrers (2 * n + 1)).card ∧
      (selfConjOddFerrers (2 * n + 1)).card = (selfConjOddParts (4 * n + 1)).card ∧
      (selfConjOddParts (4 * n + 1)).card = (distinctOddEvenParts (2 * n + 1)).card ∧
      (distinctOddEvenParts (2 * n + 1)).card = (distinctPairedOddParts (4 * n + 1)).card :=
  ⟨partitionNu_eq_card_selfConjOddFerrers n, card_selfConjOddFerrers_eq_card_selfConjOddParts n,
    (card_selfConjOddFerrers_eq_card_selfConjOddParts n).symm.trans
      (card_selfConjOddFerrers_eq_card_distinctOddEvenParts n),
    card_distinctOddEvenParts_eq_card_distinctPairedOddParts n⟩

/-- Worked evaluation at `n = 5`: `distinctOddEvenEquiv 5` maps `exampleThreeFiveThree`
(`3 + 5 + 3` in $\mathcal{O}_{11}$) to the partition `6 + 5` in $\mathcal{D}_{11}$. -/
theorem parts_distinctOddEvenEquiv_exampleThreeFiveThree :
    (distinctOddEvenEquiv 5
      ⟨exampleThreeFiveThree, exampleThreeFiveThree_mem_selfConjOddFerrers⟩).1.parts =
      ({6, 5} : Multiset ℕ) := by
  have hset : (Finset.range exampleThreeFiveThree.durfee).image
      (oddFerrersHookWeight exampleThreeFiveThree) = {6, 5} := by
    rw [durfee_exampleThreeFiveThree, show Finset.range 2 = ({1, 0} : Finset ℕ) by decide]
    simp [oddFerrersHookWeight_exampleThreeFiveThree_one,
      oddFerrersHookWeight_exampleThreeFiveThree_zero]
  have hnd : ({6, 5} : Multiset ℕ).Nodup := by decide
  rw [parts_distinctOddEvenEquiv, hset]
  change (({6, 5} : Multiset ℕ).toFinset).val = {6, 5}
  rw [Multiset.toFinset_val, hnd.dedup]

/-- Worked evaluation at `n = 5`: `inducedDistinctBij 5` maps the image `6 + 5` of
`exampleThreeFiveThree` in $\mathcal{D}_{11}$ to `9 + 7 + 5` in
$\mathcal{DO}^{\mathrm{paired}}_{21}$. -/
theorem parts_inducedDistinctBij_exampleThreeFiveThree :
    (inducedDistinctBij 5
      (distinctOddEvenEquiv 5
        ⟨exampleThreeFiveThree, exampleThreeFiveThree_mem_selfConjOddFerrers⟩)).1.parts =
      ({9, 7, 5} : Multiset ℕ) := by
  let ν := distinctOddEvenEquiv 5
    ⟨exampleThreeFiveThree, exampleThreeFiveThree_mem_selfConjOddFerrers⟩
  have hparts : ν.1.parts = ({6, 5} : Multiset ℕ) :=
    parts_distinctOddEvenEquiv_exampleThreeFiveThree
  rw [parts_inducedDistinctBij ν (by rw [hparts]; simp) ⟨2, rfl⟩, hparts]
  have hfilt : (({6, 5} : Multiset ℕ).filter Even) = {6} := by
    rw [show ({6, 5} : Multiset ℕ) = 6 ::ₘ {5} from rfl,
      Multiset.filter_cons_of_pos _ ⟨3, rfl⟩,
      Multiset.filter_singleton, ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega]
    rfl
  rw [hfilt]; decide

end Papers.arxiv_2007_09794
