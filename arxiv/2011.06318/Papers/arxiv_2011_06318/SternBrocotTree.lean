module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Alba and Nathan Hill (listed as Nathan Roy in arXiv metadata), "The Farey Sequence,
Stern-Brocot Tree and Euclid's Theorem", arXiv:2011.06318v1 (2020-11-12),
https://arxiv.org/abs/2011.06318. Original paper copyright (c) 2020 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or licensor is implied. See README.md. -/

public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.UnitTree

/-!
# The Stern–Brocot Tree, Ancestors, and Child Mediants

This module formalizes Section 3 (`lines 145–181`) of Charles Alba and Nathan Hill (listed as
Nathan Roy in arXiv metadata), *"The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem"*,
`arXiv:2011.06318v1` (`paper_template.tex`), under standard Lean axioms:

1. **Level sets and Stern–Brocot tree graphs (Definition 3.1)**:
   the recursive rational level sets $S_n$ (`Papers.arxiv_2011_06318.sbLevelSet`) starting from
   $S_0 = \{0, 1\}$, the newly inserted mediant sets $S_n'$ (`Papers.arxiv_2011_06318.sbNewSet`),
   disjointness $S_n \cap S_n' = \emptyset$, cardinalities $|S_n| = 2^n + 1$ and $|S_n'| = 2^n$,
   exhaustion $\bigcup_{n=0}^\infty S_n = [0, 1] \cap \mathbb{Q}$, concrete low-order evaluations,
   the rooted Stern–Brocot tree graphs `Rat.unitSternBrocotGraph` on $(0, 1) \cap \mathbb{Q}$ and
   `Rat.sternBrocotGraph` on $\mathbb{Q}_{>0}$ with explicit adjacency witnesses, and the literal
   edge condition `Papers.arxiv_2011_06318.literalSternBrocotAdj` with counterexample witnesses.
2. **Ancestors and children (Definitions 3.2 and 3.3)**:
   left and right tree ancestors (`Papers.arxiv_2011_06318.UnitLeftAncestor`,
   `Papers.arxiv_2011_06318.UnitRightAncestor`, `Papers.arxiv_2011_06318.FullLeftAncestor`,
   `Papers.arxiv_2011_06318.FullRightAncestor`) with binary-word suffix characterizations, together
   with left and right child maps (`Papers.arxiv_2011_06318.unitLeftChild`,
   `Papers.arxiv_2011_06318.unitRightChild`, `Papers.arxiv_2011_06318.fullLeftChild`,
   `Papers.arxiv_2011_06318.fullRightChild`) and rooted-child characterizations.
3. **Closest-ancestor mediant formulas for children (Lemma 3.4)**:
   sharp boundary-and-closest-ancestor mediant characterizations for left and right children in both
   the unit-interval tree (`Papers.arxiv_2011_06318.unitLeftChild_eq_mediant_leftAncestor`,
   `Papers.arxiv_2011_06318.unitRightChild_eq_mediant_rightAncestor`) and the full
   positive-rational tree (`Papers.arxiv_2011_06318.fullLeftChild_eq_mediant_leftAncestor`,
   `Papers.arxiv_2011_06318.fullRightChild_eq_mediant_rightAncestor`), accompanied by boundary and
   non-closest ancestor witnesses.
4. **Worked tree evaluations (Example 3.1)**:
   explicit evaluations of children at $1 / 2$ and $1 / 3$ in the unit-interval tree and at $1$ in
   the full positive-rational tree.

## Main declarations

- **Level sets (`S_n`, `S_n'`)**: `Papers.arxiv_2011_06318.sbLevelSet`,
  `Papers.arxiv_2011_06318.sbLevelSet_def`, `Papers.arxiv_2011_06318.sbLevelSet_zero`,
  `Papers.arxiv_2011_06318.sbNewSet`, `Papers.arxiv_2011_06318.sbNewSet_def`,
  `Papers.arxiv_2011_06318.sbLevelSet_succ`,
  `Papers.arxiv_2011_06318.disjoint_sbLevelSet_sbNewSet`,
  `Papers.arxiv_2011_06318.sbNewSet_eq_sdiff`, `Papers.arxiv_2011_06318.card_sbLevelSet`,
  `Papers.arxiv_2011_06318.card_sbNewSet`, `Papers.arxiv_2011_06318.mem_sbLevelSet_iff`,
  `Papers.arxiv_2011_06318.mem_sbNewSet_iff`,
  `Papers.arxiv_2011_06318.mem_sbNewSet_iff_exists_adjacent_sbLevelSet`,
  `Papers.arxiv_2011_06318.iUnion_sbLevelSet`, `Papers.arxiv_2011_06318.sbNewSet_zero`,
  `Papers.arxiv_2011_06318.sbLevelSet_one`, `Papers.arxiv_2011_06318.sbNewSet_one`,
  `Papers.arxiv_2011_06318.sbLevelSet_two`, `Papers.arxiv_2011_06318.sbNewSet_two`.
- **Tree adjacency & literal edge analysis**:
  `Papers.arxiv_2011_06318.unitTree_adj_one_half_one_third`,
  `Papers.arxiv_2011_06318.unitTree_adj_one_half_two_thirds`,
  `Papers.arxiv_2011_06318.not_unitTree_adj_one_third_two_thirds`,
  `Papers.arxiv_2011_06318.not_unitTree_adj_one_fourth_two_fifths`,
  `Papers.arxiv_2011_06318.fullTree_adj_one_one_half`,
  `Papers.arxiv_2011_06318.fullTree_adj_one_two`,
  `Papers.arxiv_2011_06318.literalSternBrocotAdj`,
  `Papers.arxiv_2011_06318.literalSternBrocotAdj_def`,
  `Papers.arxiv_2011_06318.literalSternBrocotAdj_iff`,
  `Papers.arxiv_2011_06318.errata_not_literalSternBrocotAdj_one_half_one_third`,
  `Papers.arxiv_2011_06318.errata_not_literalSternBrocotAdj_one_half_two_thirds`,
  `Papers.arxiv_2011_06318.errata_literalSternBrocotAdj_one_third_one_half`,
  `Papers.arxiv_2011_06318.errata_literalSternBrocotAdj_one_fourth_two_fifths`.
- **Ancestors & children**: `Papers.arxiv_2011_06318.UnitLeftAncestor`,
  `Papers.arxiv_2011_06318.unitLeftAncestor_def`,
  `Papers.arxiv_2011_06318.unitLeftAncestor_iff`,
  `Papers.arxiv_2011_06318.unitLeftAncestor_iff_suffix`,
  `Papers.arxiv_2011_06318.unitLeftAncestor_iff_exists_append_true`,
  `Papers.arxiv_2011_06318.UnitRightAncestor`, `Papers.arxiv_2011_06318.unitRightAncestor_def`,
  `Papers.arxiv_2011_06318.unitRightAncestor_iff`,
  `Papers.arxiv_2011_06318.unitRightAncestor_iff_suffix`,
  `Papers.arxiv_2011_06318.unitRightAncestor_iff_exists_append_false`,
  `Papers.arxiv_2011_06318.FullLeftAncestor`, `Papers.arxiv_2011_06318.fullLeftAncestor_def`,
  `Papers.arxiv_2011_06318.fullLeftAncestor_iff`,
  `Papers.arxiv_2011_06318.fullLeftAncestor_iff_suffix`,
  `Papers.arxiv_2011_06318.fullLeftAncestor_iff_exists_append_true`,
  `Papers.arxiv_2011_06318.FullRightAncestor`, `Papers.arxiv_2011_06318.fullRightAncestor_def`,
  `Papers.arxiv_2011_06318.fullRightAncestor_iff`,
  `Papers.arxiv_2011_06318.fullRightAncestor_iff_suffix`,
  `Papers.arxiv_2011_06318.fullRightAncestor_iff_exists_append_false`,
  `Papers.arxiv_2011_06318.isAncestor_unitTree_ne_iff`,
  `Papers.arxiv_2011_06318.isAncestor_fullTree_ne_iff`,
  `Papers.arxiv_2011_06318.unitLeftChild`, `Papers.arxiv_2011_06318.unitLeftChild_def`,
  `Papers.arxiv_2011_06318.unitRightChild`, `Papers.arxiv_2011_06318.unitRightChild_def`,
  `Papers.arxiv_2011_06318.fullLeftChild`, `Papers.arxiv_2011_06318.fullLeftChild_def`,
  `Papers.arxiv_2011_06318.fullRightChild`, `Papers.arxiv_2011_06318.fullRightChild_def`,
  `Papers.arxiv_2011_06318.isChild_unitLeftChild`,
  `Papers.arxiv_2011_06318.isChild_unitRightChild`,
  `Papers.arxiv_2011_06318.unitLeftChild_lt`, `Papers.arxiv_2011_06318.lt_unitRightChild`,
  `Papers.arxiv_2011_06318.isChild_unitTree_iff`,
  `Papers.arxiv_2011_06318.isChild_fullLeftChild`,
  `Papers.arxiv_2011_06318.isChild_fullRightChild`, `Papers.arxiv_2011_06318.fullLeftChild_lt`,
  `Papers.arxiv_2011_06318.lt_fullRightChild`, `Papers.arxiv_2011_06318.isChild_fullTree_iff`.
- **Child-mediant theorems & concrete witnesses**:
  `Papers.arxiv_2011_06318.unique_closest_unitLeftAncestor`,
  `Papers.arxiv_2011_06318.unique_closest_unitRightAncestor`,
  `Papers.arxiv_2011_06318.unique_closest_fullLeftAncestor`,
  `Papers.arxiv_2011_06318.unique_closest_fullRightAncestor`,
  `Papers.arxiv_2011_06318.unitLeftChild_eq_mediant_leftAncestor`,
  `Papers.arxiv_2011_06318.unitRightChild_eq_mediant_rightAncestor`,
  `Papers.arxiv_2011_06318.fullLeftChild_eq_mediant_leftAncestor`,
  `Papers.arxiv_2011_06318.fullRightChild_eq_mediant_rightAncestor`,
  `Papers.arxiv_2011_06318.errata_not_exists_unitLeftAncestor_one_third`,
  `Papers.arxiv_2011_06318.errata_unitLeftAncestor_one_half_three_fourths_ne_mediant`,
  `Papers.arxiv_2011_06318.unitSternBrocotLeftChild_one_half`,
  `Papers.arxiv_2011_06318.unitSternBrocotRightChild_one_half`,
  `Papers.arxiv_2011_06318.unitSternBrocotLeftChild_one_third`,
  `Papers.arxiv_2011_06318.unitSternBrocotRightChild_one_third`,
  `Papers.arxiv_2011_06318.unitSternBrocotLeftChild_two_thirds`,
  `Papers.arxiv_2011_06318.unitSternBrocotRightChild_two_thirds`,
  `Papers.arxiv_2011_06318.sternBrocotLeftChild_one`,
  `Papers.arxiv_2011_06318.sternBrocotRightChild_one`,
  `Papers.arxiv_2011_06318.unitLeftChild_one_half`,
  `Papers.arxiv_2011_06318.unitRightChild_one_half`,
  `Papers.arxiv_2011_06318.unitLeftChild_one_third`,
  `Papers.arxiv_2011_06318.unitRightChild_one_third`,
  `Papers.arxiv_2011_06318.unitLeftChild_two_thirds`,
  `Papers.arxiv_2011_06318.unitRightChild_two_thirds`,
  `Papers.arxiv_2011_06318.fullLeftChild_one`, `Papers.arxiv_2011_06318.fullRightChild_one`.

## Source correspondence

- `paper_template.tex` (`arXiv:2011.06318v1`, Section 3, lines 145–181):
  - Definition 3.1 (Stern-Brocot Tree, lines 152–157):
    `Papers.arxiv_2011_06318.sbLevelSet`, `Papers.arxiv_2011_06318.sbNewSet`,
    `Papers.arxiv_2011_06318.sbLevelSet_zero`, `Papers.arxiv_2011_06318.sbLevelSet_succ`,
    `Papers.arxiv_2011_06318.disjoint_sbLevelSet_sbNewSet`,
    `Papers.arxiv_2011_06318.mem_sbNewSet_iff_exists_adjacent_sbLevelSet`,
    `Papers.arxiv_2011_06318.iUnion_sbLevelSet`, `Rat.unitSternBrocotGraph`,
    `Rat.isTree_unitSternBrocotGraph`, `Rat.sternBrocotGraph`, `Rat.isTree_sternBrocotGraph`,
    `Papers.arxiv_2011_06318.literalSternBrocotAdj`.
  - Definition 3.2 (Ancestor, lines 159–162):
    `Papers.arxiv_2011_06318.UnitLeftAncestor`, `Papers.arxiv_2011_06318.UnitRightAncestor`,
    `Papers.arxiv_2011_06318.FullLeftAncestor`, `Papers.arxiv_2011_06318.FullRightAncestor`,
    `Papers.arxiv_2011_06318.isAncestor_unitTree_ne_iff`,
    `Papers.arxiv_2011_06318.isAncestor_fullTree_ne_iff`.
  - Definition 3.3 (Child, lines 164–168): `Papers.arxiv_2011_06318.unitLeftChild`,
    `Papers.arxiv_2011_06318.unitRightChild`, `Papers.arxiv_2011_06318.fullLeftChild`,
    `Papers.arxiv_2011_06318.fullRightChild`, `Papers.arxiv_2011_06318.isChild_unitLeftChild`,
    `Papers.arxiv_2011_06318.isChild_unitRightChild`,
    `Papers.arxiv_2011_06318.isChild_unitTree_iff`,
    `Papers.arxiv_2011_06318.isChild_fullTree_iff`.
  - Lemma 3.4 (unlabelled, lines 170–172):
    `Papers.arxiv_2011_06318.unitLeftChild_eq_mediant_leftAncestor`,
    `Papers.arxiv_2011_06318.unitRightChild_eq_mediant_rightAncestor`,
    `Papers.arxiv_2011_06318.fullLeftChild_eq_mediant_leftAncestor`,
    `Papers.arxiv_2011_06318.fullRightChild_eq_mediant_rightAncestor`.
  - Example 3.1 (lines 174–180): `Papers.arxiv_2011_06318.sbNewSet_zero`,
    `Papers.arxiv_2011_06318.sbLevelSet_one`, `Papers.arxiv_2011_06318.sbNewSet_one`,
    `Papers.arxiv_2011_06318.sbLevelSet_two`, `Papers.arxiv_2011_06318.sbNewSet_two`,
    `Papers.arxiv_2011_06318.unitSternBrocotLeftChild_one_half`,
    `Papers.arxiv_2011_06318.unitSternBrocotRightChild_one_half`,
    `Papers.arxiv_2011_06318.unitSternBrocotRightChild_one_third`,
    `Papers.arxiv_2011_06318.sternBrocotLeftChild_one`,
    `Papers.arxiv_2011_06318.sternBrocotRightChild_one`.

## Formalization notes

1. **Definition 3.1 (`arXiv:2011.06318v1`, lines 152–157)**:
   - The literal edge clause (`literalSternBrocotAdj`) places an edge between $v$ and $w$ when
     $v \in S_n'$, $w \in S_{n+1}$, and $w$ is the mediant of $v$ and an element of $S_n$. Since
     $1 / 2 \in S_n'$ holds only at $n = 0$ while $S_1 = \{0, 1 / 2, 1\}$, neither $1 / 3$ nor
     $2 / 3$ is related to $1 / 2$ in the forward direction
     (`errata_not_literalSternBrocotAdj_one_half_one_third`,
     `errata_not_literalSternBrocotAdj_one_half_two_thirds`), whereas unreduced non-neighbor
     mediants yield asymmetric relations such as `literalSternBrocotAdj (1 / 3) (1 / 2)` at $n = 1$
     via $u = 1 \in S_1$ (`errata_literalSternBrocotAdj_one_third_one_half`) and even spurious edges
     between siblings such as `literalSternBrocotAdj (1 / 4) (2 / 5)` at $n = 2$ via $u = 1 \in S_2$
     (`errata_literalSternBrocotAdj_one_fourth_two_fifths`,
     `not_unitTree_adj_one_fourth_two_fifths`). Moreover, $S_0 = \{0, 1\}$ generates
     $[0, 1] \cap \mathbb{Q}$ (whose interior $(0, 1) \cap \mathbb{Q}$ forms the binary tree
     `Rat.unitSternBrocotGraph` rooted at $1 / 2$), while Section 4 later invokes Stern–Brocot
     membership for arbitrary positive reduced fractions $a / b$ (`Rat.sternBrocotGraph` on
     $\mathbb{Q}_{>0}$ rooted at $1$); both trees are formalized here.
2. **Definition 3.3 (`arXiv:2011.06318v1`, lines 164–168)**:
   - The prose "any number that appears below it" describes all strict descendants, whereas the
     second sentence ("Each number has a Right Child ($R$) and a Left Child ($L$)") specifies
     direct children (`SimpleGraph.IsTree.IsChild`, characterized by `isChild_unitTree_iff` and
     `isChild_fullTree_iff`).
3. **Lemma 3.4 (unlabelled, `arXiv:2011.06318v1`, lines 170–172)**:
   - Along the leftmost branch (for example $1 / 3$ in the unit-interval tree), no tree vertex lies
     above and to the left of the number (`errata_not_exists_unitLeftAncestor_one_third`), so the
     left child is formed as the mediant with the lower boundary $0 / 1$; when multiple left
     ancestors exist (for example $1 / 2$ and $2 / 3$ above $3 / 4$), "its Ancestor to the left"
     must be read as the *closest* left ancestor
     (`errata_unitLeftAncestor_one_half_three_fourths_ne_mediant`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06318

open PaperLib

/-! ### Section 3.1: Level Sets $S_n$ and Newly Inserted Mediants $S_n'$ -/

/-- The $n$-th Stern–Brocot level set $S_n \subseteq [0, 1] \cap \mathbb{Q}$, starting from
$S_0 = \{0, 1\}$ and inserting mediants of consecutive elements at each step. -/
def sbLevelSet (n : ℕ) : Finset ℚ :=
  Rat.unitSternBrocotSet n

/-- Definitional unfolding of `Papers.arxiv_2011_06318.sbLevelSet` as `Rat.unitSternBrocotSet`. -/
lemma sbLevelSet_def (n : ℕ) : sbLevelSet n = Rat.unitSternBrocotSet n :=
  rfl

/-- Base level evaluation $S_0 = \{0, 1\}$. -/
@[simp, grind =]
theorem sbLevelSet_zero : sbLevelSet 0 = {0, 1} :=
  Rat.unitSternBrocotSet_zero

/-- The set $S_n' \subseteq (0, 1) \cap \mathbb{Q}$ of newly inserted mediants of adjacent elements
of $S_n$. -/
def sbNewSet (n : ℕ) : Finset ℚ :=
  Rat.unitSternBrocotNewSet n

/-- Definitional unfolding of `Papers.arxiv_2011_06318.sbNewSet` as `Rat.unitSternBrocotNewSet`.
-/
lemma sbNewSet_def (n : ℕ) : sbNewSet n = Rat.unitSternBrocotNewSet n :=
  rfl

/-- Recursive union identity $S_{n+1} = S_n \cup S_n'$. -/
theorem sbLevelSet_succ (n : ℕ) : sbLevelSet (n + 1) = sbLevelSet n ∪ sbNewSet n :=
  Rat.unitSternBrocotSet_succ n

/-- Disjointness $S_n \cap S_n' = \emptyset$ between each level set and its newly inserted
mediants. -/
theorem disjoint_sbLevelSet_sbNewSet (n : ℕ) : Disjoint (sbLevelSet n) (sbNewSet n) :=
  Rat.disjoint_unitSternBrocotSet_newSet n

/-- Set-difference characterization $S_n' = S_{n+1} \setminus S_n$. -/
theorem sbNewSet_eq_sdiff (n : ℕ) : sbNewSet n = sbLevelSet (n + 1) \ sbLevelSet n :=
  Rat.unitSternBrocotNewSet_eq_sdiff n

/-- Exact cardinality $|S_n| = 2^n + 1$. -/
@[simp, grind =]
theorem card_sbLevelSet (n : ℕ) : (sbLevelSet n).card = 2 ^ n + 1 :=
  Rat.card_unitSternBrocotSet n

/-- Exact cardinality $|S_n'| = 2^n$. -/
@[simp, grind =]
theorem card_sbNewSet (n : ℕ) : (sbNewSet n).card = 2 ^ n :=
  Rat.card_unitSternBrocotNewSet n

/-- Membership characterization for $S_n$ via $\{0, 1\}$ and unit Stern–Brocot words of length
$< n$. -/
theorem mem_sbLevelSet_iff {n : ℕ} {r : ℚ} :
    r ∈ sbLevelSet n ↔
      r = 0 ∨ r = 1 ∨ ∃ w : List Bool, w.length < n ∧ (Rat.unitSternBrocotVal w : ℚ) = r :=
  Rat.mem_unitSternBrocotSet_iff

/-- Membership characterization for $S_n'$ via unit Stern–Brocot words of length $n$. -/
theorem mem_sbNewSet_iff {n : ℕ} {r : ℚ} :
    r ∈ sbNewSet n ↔ ∃ w : List Bool, w.length = n ∧ (Rat.unitSternBrocotVal w : ℚ) = r :=
  Rat.mem_unitSternBrocotNewSet_iff

/-- Exhaustion $\bigcup_{n=0}^\infty S_n = [0, 1] \cap \mathbb{Q}$ of all rational numbers in the
closed unit interval. -/
theorem iUnion_sbLevelSet : (⋃ n : ℕ, (sbLevelSet n : Set ℚ)) = Set.Icc (0 : ℚ) 1 :=
  Rat.iUnion_unitSternBrocotSet

private lemma unitSternBrocotLevel_pairToRat_strictMono (n : ℕ) :
    StrictMono (fun i : Fin (2 ^ n + 1) ↦
      Int.pairToRat ((Rat.unitSternBrocotLevel n)[i.1]'(by
        rw [Rat.length_unitSternBrocotLevel]; omega))) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h1 : Int.IsUnitReducedPair ((Rat.unitSternBrocotLevel n)[i.1]'(by
      rw [Rat.length_unitSternBrocotLevel]; omega)) :=
    Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem _)
  have h2 : Int.IsUnitReducedPair ((Rat.unitSternBrocotLevel n)[i.1 + 1]'(by
      rw [Rat.length_unitSternBrocotLevel]; omega)) :=
    Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem _)
  exact Int.pairToRat_lt_of_areFareyNeighbors
    (Rat.areFareyNeighbors_unitSternBrocotLevel n i.1 i.2
      (by rw [Rat.length_unitSternBrocotLevel]; omega)
      (by rw [Rat.length_unitSternBrocotLevel]; omega))
    h1.denom_pos h2.denom_pos

private lemma mem_sbLevelSet_iff_exists_fin {n : ℕ} {r : ℚ} :
    r ∈ sbLevelSet n ↔ ∃ i : Fin (2 ^ n + 1),
      Int.pairToRat ((Rat.unitSternBrocotLevel n)[i.1]'(by
        rw [Rat.length_unitSternBrocotLevel]; omega)) = r := by
  rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    exact ⟨⟨i, by rwa [Rat.length_unitSternBrocotLevel] at hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

private lemma mediant_pairToRat_of_unitReduced {u v : ℤ × ℤ}
    (hu : Int.IsUnitReducedPair u) (hv : Int.IsUnitReducedPair v) :
    Rat.mediant (Int.pairToRat u) (Int.pairToRat v) = Int.pairToRat (Int.fareyMediant u v) := by
  have hru := hu.reducedPair_pairToRat
  have hrv := hv.reducedPair_pairToRat
  have hdu : ((Int.pairToRat u).den : ℚ) = u.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hru : ((Int.pairToRat u).den : ℤ) = u.2)
  have hdv : ((Int.pairToRat v).den : ℚ) = v.2 := by
    exact_mod_cast (by simpa using congrArg Prod.snd hrv : ((Int.pairToRat v).den : ℤ) = v.2)
  rw [Rat.mediant_def, show (Int.pairToRat u).num = u.1 by simpa using congrArg Prod.fst hru,
    show (Int.pairToRat v).num = v.1 by simpa using congrArg Prod.fst hrv,
    Nat.cast_add, hdu, hdv, Int.pairToRat_def, Int.fareyMediant_fst, Int.fareyMediant_snd]
  push_cast; rfl

/-- Characterization of $S_n'$ directly as the set of mediants of consecutive elements of $S_n$:
$r \in S_n'$ if and only if $r = \mathrm{mediant}(p, q)$ for two elements $p < q$ of $S_n$ with no
element of $S_n$ strictly between them. -/
theorem mem_sbNewSet_iff_exists_adjacent_sbLevelSet {n : ℕ} {r : ℚ} :
    r ∈ sbNewSet n ↔
      ∃ p ∈ sbLevelSet n, ∃ q ∈ sbLevelSet n,
        p < q ∧ (∀ x ∈ sbLevelSet n, ¬ (p < x ∧ x < q)) ∧ r = Rat.mediant p q := by
  let f : Fin (2 ^ n + 1) → ℚ := fun i ↦
    Int.pairToRat ((Rat.unitSternBrocotLevel n)[i.1]'(by
      rw [Rat.length_unitSternBrocotLevel]; omega))
  have hf_strict : StrictMono f := unitSternBrocotLevel_pairToRat_strictMono n
  constructor
  · intro hr
    rcases mem_sbNewSet_iff.mp hr with ⟨w, hw, rfl⟩
    let k := Nat.sternWordIdx w
    have hk_w : k < 2 ^ w.length := Nat.sternWordIdx_lt_two_pow w
    have hk : k < 2 ^ n := hw ▸ hk_w
    have hint : Int.unitSternBrocotInterval w =
        ((Rat.unitSternBrocotLevel n)[k]'(by rw [Rat.length_unitSternBrocotLevel]; omega),
         (Rat.unitSternBrocotLevel n)[k + 1]'(by rw [Rat.length_unitSternBrocotLevel]; omega)) := by
      have hraw := Nat.unitSternBrocotInterval_eq_sternRowGen w
        (by rw [length_sternRowGen]; exact Nat.lt_succ_of_lt hk_w)
        (by rw [length_sternRowGen]; omega)
      simpa [Rat.unitSternBrocotLevel_def, hw] using hraw
    have hno : ∀ x ∈ sbLevelSet n, ¬ (f ⟨k, by omega⟩ < x ∧ x < f ⟨k + 1, by omega⟩) := by
      rintro x hx ⟨hpx, hxq⟩
      rcases mem_sbLevelSet_iff_exists_fin.mp hx with ⟨j, rfl⟩
      have h1 : (⟨k, by omega⟩ : Fin (2 ^ n + 1)) < j := hf_strict.lt_iff_lt.mp hpx
      have h2 : j < (⟨k + 1, by omega⟩ : Fin (2 ^ n + 1)) := hf_strict.lt_iff_lt.mp hxq
      simp only [Fin.lt_def] at h1 h2
      omega
    have heq : (Rat.unitSternBrocotVal w : ℚ) =
        Rat.mediant (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩) := by
      have h1 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
        (by rw [Rat.length_unitSternBrocotLevel]; omega : k < (Rat.unitSternBrocotLevel n).length))
      have h2 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
        (by rw [Rat.length_unitSternBrocotLevel]; omega :
          k + 1 < (Rat.unitSternBrocotLevel n).length))
      have hf1 : f ⟨k, by omega⟩ = Int.pairToRat (Int.unitSternBrocotInterval w).1 := by
        dsimp only [f]; rw [hint]
      have hf2 : f ⟨k + 1, by omega⟩ = Int.pairToRat (Int.unitSternBrocotInterval w).2 := by
        dsimp only [f]; rw [hint]
      rw [hf1, hf2, mediant_pairToRat_of_unitReduced (by rw [hint]; exact h1)
          (by rw [hint]; exact h2), ← Int.unitSternBrocotPair_def, Rat.coe_unitSternBrocotVal]
    exact ⟨f ⟨k, by omega⟩, mem_sbLevelSet_iff_exists_fin.mpr ⟨⟨k, by omega⟩, rfl⟩,
      f ⟨k + 1, by omega⟩, mem_sbLevelSet_iff_exists_fin.mpr ⟨⟨k + 1, by omega⟩, rfl⟩,
      hf_strict (show (⟨k, by omega⟩ : Fin (2 ^ n + 1)) < ⟨k + 1, by omega⟩ by simp [Fin.lt_def]),
      hno, heq⟩
  · rintro ⟨p, hp, q, hq, hpq, hno, rfl⟩
    rcases mem_sbLevelSet_iff_exists_fin.mp hp with ⟨i, rfl⟩
    rcases mem_sbLevelSet_iff_exists_fin.mp hq with ⟨j, rfl⟩
    have hij : i < j := hf_strict.lt_iff_lt.mp hpq
    have hj_eq : j.1 = i.1 + 1 := by
      by_contra hne
      have hlt : i.1 + 1 < j.1 := by simp only [Fin.lt_def] at hij; omega
      let mid : Fin (2 ^ n + 1) := ⟨i.1 + 1, by omega⟩
      have hmid_mem : f mid ∈ sbLevelSet n := mem_sbLevelSet_iff_exists_fin.mpr ⟨mid, rfl⟩
      exact hno (f mid) hmid_mem
        ⟨hf_strict (show i < mid by simp [Fin.lt_def, mid]),
         hf_strict (show mid < j by simp [Fin.lt_def, mid, hlt])⟩
    have hi_lt : i.1 < 2 ^ n := by omega
    let w := (sternBinaryWord n i.1).reverse
    have hw_len : w.length = n := by simp [w]
    have hw_idx : Nat.sternWordIdx w = i.1 :=
      Nat.sternWordIdx_reverse_sternBinaryWord n i.1 hi_lt
    have hk_w : Nat.sternWordIdx w < 2 ^ w.length := Nat.sternWordIdx_lt_two_pow w
    have hint : Int.unitSternBrocotInterval w =
        ((Rat.unitSternBrocotLevel n)[i.1]'(by rw [Rat.length_unitSternBrocotLevel]; omega),
         (Rat.unitSternBrocotLevel n)[j.1]'(by rw [Rat.length_unitSternBrocotLevel]; omega)) := by
      have hraw := Nat.unitSternBrocotInterval_eq_sternRowGen w
        (by rw [length_sternRowGen]; exact Nat.lt_succ_of_lt hk_w)
        (by rw [length_sternRowGen]; omega)
      simpa [Rat.unitSternBrocotLevel_def, hw_len, hw_idx, hj_eq] using hraw
    have h1 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
      (by rw [Rat.length_unitSternBrocotLevel]; omega : i.1 < (Rat.unitSternBrocotLevel n).length))
    have h2 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
      (by rw [Rat.length_unitSternBrocotLevel]; omega : j.1 < (Rat.unitSternBrocotLevel n).length))
    refine mem_sbNewSet_iff.mpr ⟨w, hw_len, ?_⟩
    rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def, hint,
      mediant_pairToRat_of_unitReduced h1 h2]

/-- Concrete evaluation $S_0' = \{1 / 2\}$. -/
@[simp, grind =]
theorem sbNewSet_zero : sbNewSet 0 = {1 / 2} := by
  ext r
  rw [mem_sbNewSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [List.length_eq_zero_iff.mp hw, Rat.unitSternBrocotVal_nil]
  · rintro rfl
    exact ⟨[], rfl, by rw [Rat.unitSternBrocotVal_nil]⟩

/-- Concrete evaluation $S_1 = \{0, 1 / 2, 1\}$. -/
theorem sbLevelSet_one : sbLevelSet 1 = {0, 1 / 2, 1} := by
  ext r
  rw [sbLevelSet_succ, Finset.mem_union, sbLevelSet_zero, sbNewSet_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Concrete evaluation $S_1' = \{1 / 3, 2 / 3\}$. -/
theorem sbNewSet_one : sbNewSet 1 = {1 / 3, 2 / 3} := by
  ext r
  rw [mem_sbNewSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases List.length_eq_one_iff.mp hw with ⟨b, rfl⟩
    cases b
    · left; rw [Rat.unitSternBrocotVal_singleton_false]
    · right; rw [Rat.unitSternBrocotVal_singleton_true]
  · rintro (rfl | rfl)
    · exact ⟨[false], rfl, by rw [Rat.unitSternBrocotVal_singleton_false]⟩
    · exact ⟨[true], rfl, by rw [Rat.unitSternBrocotVal_singleton_true]⟩

/-- Concrete evaluation $S_2 = \{0, 1 / 3, 1 / 2, 2 / 3, 1\}$. -/
theorem sbLevelSet_two : sbLevelSet 2 = {0, 1 / 3, 1 / 2, 2 / 3, 1} := by
  ext r
  rw [sbLevelSet_succ, Finset.mem_union, sbLevelSet_one, sbNewSet_one]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-! ### Section 3.2: Repaired Stern–Brocot Tree Adjacency and Literal Edge Counterexamples -/

private lemma unitSternBrocotInterval_singleton_false :
    Int.unitSternBrocotInterval [false] = ((0, 1), (1, 2)) := by
  simp only [Int.unitSternBrocotInterval_false_cons, Int.unitSternBrocotInterval_nil,
    Int.fareyLeftSubinterval_def, Int.unitFareyInterval_fst, Int.unitFareyInterval_snd,
    Int.fareyMediant_mk]
  norm_num

private lemma unitSternBrocotInterval_singleton_true :
    Int.unitSternBrocotInterval [true] = ((1, 2), (1, 1)) := by
  simp only [Int.unitSternBrocotInterval_true_cons, Int.unitSternBrocotInterval_nil,
    Int.fareyRightSubinterval_def, Int.unitFareyInterval_fst, Int.unitFareyInterval_snd,
    Int.fareyMediant_mk]
  norm_num

private lemma unitSternBrocotVal_false_false :
    Rat.unitSternBrocotVal [false, false] = ⟨1 / 4, by norm_num⟩ := by
  ext
  rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_false_cons, unitSternBrocotInterval_singleton_false,
    Int.fareyLeftSubinterval_fst, Int.fareyLeftSubinterval_snd, Int.fareyMediant_mk,
    Int.pairToRat_mk]
  norm_num

private lemma unitSternBrocotVal_true_false :
    Rat.unitSternBrocotVal [true, false] = ⟨2 / 5, by norm_num⟩ := by
  ext
  rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_true_cons, unitSternBrocotInterval_singleton_false,
    Int.fareyRightSubinterval_fst, Int.fareyRightSubinterval_snd, Int.fareyMediant_mk,
    Int.pairToRat_mk]
  norm_num

private lemma unitSternBrocotVal_false_true :
    Rat.unitSternBrocotVal [false, true] = ⟨3 / 5, by norm_num⟩ := by
  ext
  rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_false_cons, unitSternBrocotInterval_singleton_true,
    Int.fareyLeftSubinterval_fst, Int.fareyLeftSubinterval_snd, Int.fareyMediant_mk,
    Int.pairToRat_mk]
  norm_num

private lemma unitSternBrocotVal_true_true :
    Rat.unitSternBrocotVal [true, true] = ⟨3 / 4, by norm_num⟩ := by
  ext
  rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_true_cons, unitSternBrocotInterval_singleton_true,
    Int.fareyRightSubinterval_fst, Int.fareyRightSubinterval_snd, Int.fareyMediant_mk,
    Int.pairToRat_mk]
  norm_num

/-- Concrete evaluation $S_2' = \{1 / 4, 2 / 5, 3 / 5, 3 / 4\}$. -/
theorem sbNewSet_two : sbNewSet 2 = {1 / 4, 2 / 5, 3 / 5, 3 / 4} := by
  ext r
  rw [mem_sbNewSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases List.length_eq_two.mp hw with ⟨b₁, b₂, rfl⟩
    cases b₁ <;> cases b₂
    · left; rw [unitSternBrocotVal_false_false]
    · right; right; left; rw [unitSternBrocotVal_false_true]
    · right; left; rw [unitSternBrocotVal_true_false]
    · right; right; right; rw [unitSternBrocotVal_true_true]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[false, false], rfl, by rw [unitSternBrocotVal_false_false]⟩
    · exact ⟨[true, false], rfl, by rw [unitSternBrocotVal_true_false]⟩
    · exact ⟨[false, true], rfl, by rw [unitSternBrocotVal_false_true]⟩
    · exact ⟨[true, true], rfl, by rw [unitSternBrocotVal_true_true]⟩

/-- In `Rat.unitSternBrocotGraph`, the root $1 / 2$ is adjacent to its left child $1 / 3$. -/
theorem unitTree_adj_one_half_one_third :
    Rat.unitSternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨1 / 3, by norm_num⟩ :=
  Rat.unitSternBrocotGraph_adj_one_half_one_third

/-- In `Rat.unitSternBrocotGraph`, the root $1 / 2$ is adjacent to its right child $2 / 3$. -/
theorem unitTree_adj_one_half_two_thirds :
    Rat.unitSternBrocotGraph.Adj ⟨1 / 2, by norm_num⟩ ⟨2 / 3, by norm_num⟩ := by
  rw [Rat.unitSternBrocotGraph_adj_iff,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← Rat.unitSternBrocotVal_nil, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = [true] by
      rw [← Rat.unitSternBrocotVal_singleton_true,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  exact Or.inr ⟨true, rfl⟩

/-- Siblings $1 / 3$ and $2 / 3$ are not adjacent in `Rat.unitSternBrocotGraph`. -/
theorem not_unitTree_adj_one_third_two_thirds :
    ¬ Rat.unitSternBrocotGraph.Adj ⟨1 / 3, by norm_num⟩ ⟨2 / 3, by norm_num⟩ := by
  rw [Rat.unitSternBrocotGraph_adj_iff,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false] by
      rw [← Rat.unitSternBrocotVal_singleton_false,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = [true] by
      rw [← Rat.unitSternBrocotVal_singleton_true,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp at hb

/-- Siblings $1 / 4$ and $2 / 5$ are not adjacent in `Rat.unitSternBrocotGraph`. -/
theorem not_unitTree_adj_one_fourth_two_fifths :
    ¬ Rat.unitSternBrocotGraph.Adj ⟨1 / 4, by norm_num⟩ ⟨2 / 5, by norm_num⟩ := by
  rw [Rat.unitSternBrocotGraph_adj_iff,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 4, by norm_num⟩ = [false, false] by
      rw [← unitSternBrocotVal_false_false, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 5, by norm_num⟩ = [true, false] by
      rw [← unitSternBrocotVal_true_false, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp at hb

/-- In `Rat.sternBrocotGraph`, the root $1$ is adjacent to its left child $1 / 2$. -/
theorem fullTree_adj_one_one_half :
    Rat.sternBrocotGraph.Adj ⟨1, one_pos⟩ ⟨1 / 2, by norm_num⟩ :=
  Rat.sternBrocotGraph_adj_one_one_half

/-- In `Rat.sternBrocotGraph`, the root $1$ is adjacent to its right child $2$. -/
theorem fullTree_adj_one_two :
    Rat.sternBrocotGraph.Adj ⟨1, one_pos⟩ ⟨2, by norm_num⟩ := by
  rw [Rat.sternBrocotGraph_adj_iff,
    show Rat.sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] by
      rw [← Rat.sternBrocotVal_nil, Rat.sternBrocotEquiv_symm_sternBrocotVal],
    show Rat.sternBrocotEquiv.symm ⟨2, by norm_num⟩ = [true] by
      rw [← Rat.sternBrocotVal_singleton_true, Rat.sternBrocotEquiv_symm_sternBrocotVal]]
  exact Or.inr ⟨true, rfl⟩

/-- The literal edge condition on $\mathbb{Q}$ holding when for some $n \in \mathbb{N}$,
$v \in S_n'$, $w \in S_{n+1}$, and $w = \mathrm{mediant}(v, u)$ for some $u \in S_n$. -/
def literalSternBrocotAdj (v w : ℚ) : Prop :=
  ∃ n : ℕ, v ∈ Rat.unitSternBrocotNewSet n ∧ w ∈ Rat.unitSternBrocotSet (n + 1) ∧
    ∃ u ∈ Rat.unitSternBrocotSet n, w = Rat.mediant v u

/-- Definitional characterization of `Papers.arxiv_2011_06318.literalSternBrocotAdj`. -/
lemma literalSternBrocotAdj_def (v w : ℚ) :
    literalSternBrocotAdj v w ↔
      ∃ n : ℕ, v ∈ Rat.unitSternBrocotNewSet n ∧ w ∈ Rat.unitSternBrocotSet (n + 1) ∧
        ∃ u ∈ Rat.unitSternBrocotSet n, w = Rat.mediant v u :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.literalSternBrocotAdj`. -/
@[simp, grind =]
lemma literalSternBrocotAdj_iff {v w : ℚ} :
    literalSternBrocotAdj v w ↔
      ∃ n : ℕ, v ∈ Rat.unitSternBrocotNewSet n ∧ w ∈ Rat.unitSternBrocotSet (n + 1) ∧
        ∃ u ∈ Rat.unitSternBrocotSet n, w = Rat.mediant v u :=
  Iff.rfl

private lemma mem_unitSternBrocotNewSet_one_half_iff {n : ℕ} :
    (1 / 2 : ℚ) ∈ Rat.unitSternBrocotNewSet n ↔ n = 0 := by
  rw [Rat.mem_unitSternBrocotNewSet_iff]
  constructor
  · rintro ⟨w, rfl, hw⟩
    have hval : Rat.unitSternBrocotVal w = Rat.unitSternBrocotVal [] := by
      ext
      rw [hw, Rat.unitSternBrocotVal_nil]
    rw [Rat.unitSternBrocotVal_injective hval, List.length_nil]
  · rintro rfl
    exact ⟨[], rfl, by rw [Rat.unitSternBrocotVal_nil]⟩

/-- Under `Papers.arxiv_2011_06318.literalSternBrocotAdj`, the root $1 / 2$ is not related to its
left
child $1 / 3$ because $1 / 2 \in S_n'$ forces $n = 0$ while $1 / 3 \notin S_1 = \{0, 1 / 2, 1\}$. -/
theorem errata_not_literalSternBrocotAdj_one_half_one_third :
    ¬ literalSternBrocotAdj (1 / 2) (1 / 3) := by
  rintro ⟨n, hv, hw, -⟩
  rw [mem_unitSternBrocotNewSet_one_half_iff] at hv
  subst hv
  rw [← sbLevelSet_def, sbLevelSet_one] at hw
  norm_num [Finset.mem_insert, Finset.mem_singleton] at hw

/-- Under `Papers.arxiv_2011_06318.literalSternBrocotAdj`, the root $1 / 2$ is not related to its
right
child $2 / 3$ because $1 / 2 \in S_n'$ forces $n = 0$ while $2 / 3 \notin S_1 = \{0, 1 / 2, 1\}$. -/
theorem errata_not_literalSternBrocotAdj_one_half_two_thirds :
    ¬ literalSternBrocotAdj (1 / 2) (2 / 3) := by
  rintro ⟨n, hv, hw, -⟩
  rw [mem_unitSternBrocotNewSet_one_half_iff] at hv
  subst hv
  rw [← sbLevelSet_def, sbLevelSet_one] at hw
  norm_num [Finset.mem_insert, Finset.mem_singleton] at hw

/-- At $n = 1$, $1 / 3 \in S_1'$, $1 \in S_1$, $1 / 2 \in S_2$, and
$\mathrm{mediant}(1 / 3, 1) = 2 / 4 = 1 / 2$, so `literalSternBrocotAdj (1 / 3) (1 / 2)` holds via
an unreduced non-neighbor mediant despite the failure of the reverse pair. -/
theorem errata_literalSternBrocotAdj_one_third_one_half :
    literalSternBrocotAdj (1 / 3) (1 / 2) := by
  rw [literalSternBrocotAdj_iff]
  refine ⟨1, ?_, ?_, 1, ?_, ?_⟩
  · rw [← sbNewSet_def, sbNewSet_one]
    simp only [Finset.mem_insert, true_or]
  · rw [← sbLevelSet_def, sbLevelSet_two]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num
  · rw [← sbLevelSet_def, sbLevelSet_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  · rw [Rat.mediant_def]
    norm_num

/-- At $n = 2$, the siblings $1 / 4 \in S_2'$ and $2 / 5 \in S_3$ satisfy
`literalSternBrocotAdj (1 / 4) (2 / 5)` via $u = 1 \in S_2$ since
$\mathrm{mediant}(1 / 4, 1) = 2 / 5$, even though $1 / 4$ and $2 / 5$ are non-adjacent in
`Rat.unitSternBrocotGraph`. -/
theorem errata_literalSternBrocotAdj_one_fourth_two_fifths :
    literalSternBrocotAdj (1 / 4) (2 / 5) := by
  rw [literalSternBrocotAdj_iff]
  refine ⟨2, ?_, ?_, 1, ?_, ?_⟩
  · rw [Rat.mem_unitSternBrocotNewSet_iff]
    exact ⟨[false, false], rfl, by rw [unitSternBrocotVal_false_false]⟩
  · rw [Rat.mem_unitSternBrocotSet_iff]
    exact Or.inr (Or.inr ⟨[true, false], by decide, by rw [unitSternBrocotVal_true_false]⟩)
  · rw [Rat.mem_unitSternBrocotSet_iff]
    exact Or.inr (Or.inl rfl)
  · rw [Rat.mediant_def]
    norm_num

/-! ### Section 3.3: Ancestors and Children in the Unit and Full Stern–Brocot Trees -/

/-- Left ancestor relation on `(0, 1) ∩ ℚ`: `a` is an ancestor of `r` in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` satisfying `a < r`. -/
def UnitLeftAncestor (a r : {x : ℚ // 0 < x ∧ x < 1}) : Prop :=
  Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ a < r

/-- Definitional characterization of `Papers.arxiv_2011_06318.UnitLeftAncestor`. -/
lemma unitLeftAncestor_def (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitLeftAncestor a r ↔
      Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ a < r :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.UnitLeftAncestor`. -/
@[simp, grind =]
lemma unitLeftAncestor_iff {a r : {x : ℚ // 0 < x ∧ x < 1}} :
    UnitLeftAncestor a r ↔
      Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ a < r :=
  Iff.rfl

/-- Right ancestor relation on `(0, 1) ∩ ℚ`: `a` is an ancestor of `r` in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` satisfying `r < a`. -/
def UnitRightAncestor (a r : {x : ℚ // 0 < x ∧ x < 1}) : Prop :=
  Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ r < a

/-- Definitional characterization of `Papers.arxiv_2011_06318.UnitRightAncestor`. -/
lemma unitRightAncestor_def (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitRightAncestor a r ↔
      Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ r < a :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.UnitRightAncestor`. -/
@[simp, grind =]
lemma unitRightAncestor_iff {a r : {x : ℚ // 0 < x ∧ x < 1}} :
    UnitRightAncestor a r ↔
      Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ r < a :=
  Iff.rfl

/-- Left ancestor relation on `ℚ_{>0}`: `a` is an ancestor of `q` in
`(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` satisfying `a < q`. -/
def FullLeftAncestor (a q : {x : ℚ // 0 < x}) : Prop :=
  Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ a < q

/-- Definitional characterization of `Papers.arxiv_2011_06318.FullLeftAncestor`. -/
lemma fullLeftAncestor_def (a q : {x : ℚ // 0 < x}) :
    FullLeftAncestor a q ↔ Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ a < q :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.FullLeftAncestor`. -/
@[simp, grind =]
lemma fullLeftAncestor_iff {a q : {x : ℚ // 0 < x}} :
    FullLeftAncestor a q ↔ Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ a < q :=
  Iff.rfl

/-- Right ancestor relation on `ℚ_{>0}`: `a` is an ancestor of `q` in
`(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` satisfying `q < a`. -/
def FullRightAncestor (a q : {x : ℚ // 0 < x}) : Prop :=
  Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ q < a

/-- Definitional characterization of `Papers.arxiv_2011_06318.FullRightAncestor`. -/
lemma fullRightAncestor_def (a q : {x : ℚ // 0 < x}) :
    FullRightAncestor a q ↔ Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ q < a :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.FullRightAncestor`. -/
@[simp, grind =]
lemma fullRightAncestor_iff {a q : {x : ℚ // 0 < x}} :
    FullRightAncestor a q ↔ Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ q < a :=
  Iff.rfl

/-- Suffix-and-order characterization of `Papers.arxiv_2011_06318.UnitLeftAncestor`. -/
theorem unitLeftAncestor_iff_suffix (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitLeftAncestor a r ↔
      Rat.unitSternBrocotEquiv.symm a <:+ Rat.unitSternBrocotEquiv.symm r ∧ a < r := by
  rw [unitLeftAncestor_iff, Rat.isAncestor_unitSternBrocotGraph_iff_suffix]

/-- Suffix-and-order characterization of `Papers.arxiv_2011_06318.UnitRightAncestor`. -/
theorem unitRightAncestor_iff_suffix (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitRightAncestor a r ↔
      Rat.unitSternBrocotEquiv.symm a <:+ Rat.unitSternBrocotEquiv.symm r ∧ r < a := by
  rw [unitRightAncestor_iff, Rat.isAncestor_unitSternBrocotGraph_iff_suffix]

/-- Suffix-and-order characterization of `Papers.arxiv_2011_06318.FullLeftAncestor`. -/
theorem fullLeftAncestor_iff_suffix (a q : {x : ℚ // 0 < x}) :
    FullLeftAncestor a q ↔
      Rat.sternBrocotEquiv.symm a <:+ Rat.sternBrocotEquiv.symm q ∧ a < q := by
  rw [fullLeftAncestor_iff, Rat.isAncestor_sternBrocotGraph_iff_suffix]

/-- Suffix-and-order characterization of `Papers.arxiv_2011_06318.FullRightAncestor`. -/
theorem fullRightAncestor_iff_suffix (a q : {x : ℚ // 0 < x}) :
    FullRightAncestor a q ↔
      Rat.sternBrocotEquiv.symm a <:+ Rat.sternBrocotEquiv.symm q ∧ q < a := by
  rw [fullRightAncestor_iff, Rat.isAncestor_sternBrocotGraph_iff_suffix]

/-- Exact binary-word characterization of `Papers.arxiv_2011_06318.FullLeftAncestor`: `a` is a
left
ancestor of `q` iff `q` lies in the right subtree of `a` (`wq = p ++ true :: wa`). -/
theorem fullLeftAncestor_iff_exists_append_true (a q : {x : ℚ // 0 < x}) :
    FullLeftAncestor a q ↔
      ∃ p : List Bool,
        Rat.sternBrocotEquiv.symm q = p ++ true :: Rat.sternBrocotEquiv.symm a := by
  rw [fullLeftAncestor_iff_suffix]
  set wa := Rat.sternBrocotEquiv.symm a
  set wq := Rat.sternBrocotEquiv.symm q
  constructor
  · rintro ⟨⟨p, hp⟩, hlt⟩
    cases p using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append] at hp
      exact absurd (Rat.sternBrocotEquiv.symm.injective hp) hlt.ne
    | append_singleton p' b =>
      have hwq : wq = p' ++ b :: wa := by simpa only [List.append_assoc, List.singleton_append]
        using hp.symm
      cases b
      · have hgt : q < a := by
          rw [← Rat.sternBrocotEquiv_symm_apply_eq q, ← Rat.sternBrocotEquiv_symm_apply_eq a,
            show Rat.sternBrocotEquiv.symm q = p' ++ false :: wa from hwq]
          exact Rat.sternBrocotVal_append_false_lt p' wa
        exact absurd hlt hgt.asymm
      · exact ⟨p', hwq⟩
  · rintro ⟨p, hp⟩
    refine ⟨⟨p ++ [true], by simpa only [List.append_assoc, List.singleton_append] using hp.symm⟩,
      ?_⟩
    rw [← Rat.sternBrocotEquiv_symm_apply_eq a, ← Rat.sternBrocotEquiv_symm_apply_eq q,
      show Rat.sternBrocotEquiv.symm q = p ++ true :: wa from hp]
    exact Rat.lt_sternBrocotVal_append_true p wa

/-- Exact binary-word characterization of `Papers.arxiv_2011_06318.FullRightAncestor`: `a` is a
right
ancestor of `q` iff `q` lies in the left subtree of `a` (`wq = p ++ false :: wa`). -/
theorem fullRightAncestor_iff_exists_append_false (a q : {x : ℚ // 0 < x}) :
    FullRightAncestor a q ↔
      ∃ p : List Bool,
        Rat.sternBrocotEquiv.symm q = p ++ false :: Rat.sternBrocotEquiv.symm a := by
  rw [fullRightAncestor_iff_suffix]
  set wa := Rat.sternBrocotEquiv.symm a
  set wq := Rat.sternBrocotEquiv.symm q
  constructor
  · rintro ⟨⟨p, hp⟩, hlt⟩
    cases p using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append] at hp
      exact absurd (Rat.sternBrocotEquiv.symm.injective hp) hlt.ne'
    | append_singleton p' b =>
      have hwq : wq = p' ++ b :: wa := by simpa only [List.append_assoc, List.singleton_append]
        using hp.symm
      cases b
      · exact ⟨p', hwq⟩
      · have hgt : a < q := by
          rw [← Rat.sternBrocotEquiv_symm_apply_eq a, ← Rat.sternBrocotEquiv_symm_apply_eq q,
            show Rat.sternBrocotEquiv.symm q = p' ++ true :: wa from hwq]
          exact Rat.lt_sternBrocotVal_append_true p' wa
        exact absurd hlt hgt.asymm
  · rintro ⟨p, hp⟩
    refine ⟨⟨p ++ [false], by simpa only [List.append_assoc, List.singleton_append] using hp.symm⟩,
      ?_⟩
    rw [← Rat.sternBrocotEquiv_symm_apply_eq q, ← Rat.sternBrocotEquiv_symm_apply_eq a,
      show Rat.sternBrocotEquiv.symm q = p ++ false :: wa from hp]
    exact Rat.sternBrocotVal_append_false_lt p wa

private lemma unitLeftAncestor_iff_cayley (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitLeftAncestor a r ↔
      FullLeftAncestor (Rat.cayleyUnitEquiv.symm a) (Rat.cayleyUnitEquiv.symm r) := by
  rw [unitLeftAncestor_iff_suffix, fullLeftAncestor_iff_suffix,
    Rat.unitSternBrocotEquiv_symm_eq, Rat.unitSternBrocotEquiv_symm_eq, OrderIso.lt_iff_lt]

private lemma unitRightAncestor_iff_cayley (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitRightAncestor a r ↔
      FullRightAncestor (Rat.cayleyUnitEquiv.symm a) (Rat.cayleyUnitEquiv.symm r) := by
  rw [unitRightAncestor_iff_suffix, fullRightAncestor_iff_suffix,
    Rat.unitSternBrocotEquiv_symm_eq, Rat.unitSternBrocotEquiv_symm_eq, OrderIso.lt_iff_lt]

/-- Exact binary-word characterization of `Papers.arxiv_2011_06318.UnitLeftAncestor`: `a` is a
left
ancestor of `r` iff `r` lies in the right subtree of `a` (`wr = p ++ true :: wa`). -/
theorem unitLeftAncestor_iff_exists_append_true (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitLeftAncestor a r ↔
      ∃ p : List Bool,
        Rat.unitSternBrocotEquiv.symm r = p ++ true :: Rat.unitSternBrocotEquiv.symm a := by
  rw [unitLeftAncestor_iff_cayley, fullLeftAncestor_iff_exists_append_true,
    ← Rat.unitSternBrocotEquiv_symm_eq, ← Rat.unitSternBrocotEquiv_symm_eq]

/-- Exact binary-word characterization of `Papers.arxiv_2011_06318.UnitRightAncestor`: `a` is a
right
ancestor of `r` iff `r` lies in the left subtree of `a` (`wr = p ++ false :: wa`). -/
theorem unitRightAncestor_iff_exists_append_false (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    UnitRightAncestor a r ↔
      ∃ p : List Bool,
        Rat.unitSternBrocotEquiv.symm r = p ++ false :: Rat.unitSternBrocotEquiv.symm a := by
  rw [unitRightAncestor_iff_cayley, fullRightAncestor_iff_exists_append_false,
    ← Rat.unitSternBrocotEquiv_symm_eq, ← Rat.unitSternBrocotEquiv_symm_eq]

/-- Every strict ancestor in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` is either a left ancestor or
a right ancestor. -/
theorem isAncestor_unitTree_ne_iff (a r : {x : ℚ // 0 < x ∧ x < 1}) :
    Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r ∧ a ≠ r ↔
      UnitLeftAncestor a r ∨ UnitRightAncestor a r := by
  rw [unitLeftAncestor_iff, unitRightAncestor_iff]
  constructor
  · rintro ⟨ha, hne⟩
    exact hne.lt_or_gt.elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr ⟨ha, h⟩)
  · rintro (⟨ha, hlt⟩ | ⟨ha, hgt⟩)
    · exact ⟨ha, hlt.ne⟩
    · exact ⟨ha, hgt.ne'⟩

/-- Every strict ancestor in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` is either a left ancestor or a
right ancestor. -/
theorem isAncestor_fullTree_ne_iff (a q : {x : ℚ // 0 < x}) :
    Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q ∧ a ≠ q ↔
      FullLeftAncestor a q ∨ FullRightAncestor a q := by
  rw [fullLeftAncestor_iff, fullRightAncestor_iff]
  constructor
  · rintro ⟨ha, hne⟩
    exact hne.lt_or_gt.elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr ⟨ha, h⟩)
  · rintro (⟨ha, hlt⟩ | ⟨ha, hgt⟩)
    · exact ⟨ha, hlt.ne⟩
    · exact ⟨ha, hgt.ne'⟩

/-- The left child ($L$) of a rational number $r \in (0, 1) \cap \mathbb{Q}$ in the unit-interval
Stern–Brocot tree. -/
noncomputable def unitLeftChild (r : {x : ℚ // 0 < x ∧ x < 1}) : {x : ℚ // 0 < x ∧ x < 1} :=
  Rat.unitSternBrocotLeftChild r

/-- Definitional unfolding of `Papers.arxiv_2011_06318.unitLeftChild`. -/
lemma unitLeftChild_def (r : {x : ℚ // 0 < x ∧ x < 1}) :
    unitLeftChild r = Rat.unitSternBrocotLeftChild r :=
  rfl

/-- The right child ($R$) of a rational number $r \in (0, 1) \cap \mathbb{Q}$ in the unit-interval
Stern–Brocot tree. -/
noncomputable def unitRightChild (r : {x : ℚ // 0 < x ∧ x < 1}) : {x : ℚ // 0 < x ∧ x < 1} :=
  Rat.unitSternBrocotRightChild r

/-- Definitional unfolding of `Papers.arxiv_2011_06318.unitRightChild`. -/
lemma unitRightChild_def (r : {x : ℚ // 0 < x ∧ x < 1}) :
    unitRightChild r = Rat.unitSternBrocotRightChild r :=
  rfl

/-- The left child ($L$) of a positive rational $q \in \mathbb{Q}_{>0}$ in the full Stern–Brocot
tree. -/
noncomputable def fullLeftChild (q : {x : ℚ // 0 < x}) : {x : ℚ // 0 < x} :=
  Rat.sternBrocotLeftChild q

/-- Definitional unfolding of `Papers.arxiv_2011_06318.fullLeftChild`. -/
lemma fullLeftChild_def (q : {x : ℚ // 0 < x}) :
    fullLeftChild q = Rat.sternBrocotLeftChild q :=
  rfl

/-- The right child ($R$) of a positive rational $q \in \mathbb{Q}_{>0}$ in the full Stern–Brocot
tree. -/
noncomputable def fullRightChild (q : {x : ℚ // 0 < x}) : {x : ℚ // 0 < x} :=
  Rat.sternBrocotRightChild q

/-- Definitional unfolding of `Papers.arxiv_2011_06318.fullRightChild`. -/
lemma fullRightChild_def (q : {x : ℚ // 0 < x}) :
    fullRightChild q = Rat.sternBrocotRightChild q :=
  rfl

/-- `Papers.arxiv_2011_06318.unitLeftChild r` is a child of `r` in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
theorem isChild_unitLeftChild (r : {x : ℚ // 0 < x ∧ x < 1}) :
    Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r (unitLeftChild r) :=
  Rat.isChild_unitSternBrocotLeftChild r

/-- `Papers.arxiv_2011_06318.unitRightChild r` is a child of `r` in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
theorem isChild_unitRightChild (r : {x : ℚ // 0 < x ∧ x < 1}) :
    Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r (unitRightChild r) :=
  Rat.isChild_unitSternBrocotRightChild r

/-- Strict ordering `unitLeftChild r < r` for every `r` in `(0, 1) ∩ ℚ`. -/
theorem unitLeftChild_lt (r : {x : ℚ // 0 < x ∧ x < 1}) : unitLeftChild r < r :=
  Rat.unitSternBrocotLeftChild_lt r

/-- Strict ordering `r < unitRightChild r` for every `r` in `(0, 1) ∩ ℚ`. -/
theorem lt_unitRightChild (r : {x : ℚ // 0 < x ∧ x < 1}) : r < unitRightChild r :=
  Rat.lt_unitSternBrocotRightChild r

/-- The children of `r` in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` are precisely `unitLeftChild r`
and `unitRightChild r`. -/
theorem isChild_unitTree_iff (r s : {x : ℚ // 0 < x ∧ x < 1}) :
    Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ r s ↔
      s = unitLeftChild r ∨ s = unitRightChild r :=
  Rat.isChild_unitSternBrocotGraph_iff r s

/-- `Papers.arxiv_2011_06318.fullLeftChild q` is a child of `q` in `(Rat.sternBrocotGraph, ⟨1,
one_pos⟩)`.
-/
theorem isChild_fullLeftChild (q : {x : ℚ // 0 < x}) :
    Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q (fullLeftChild q) :=
  Rat.isChild_sternBrocotLeftChild q

/-- `Papers.arxiv_2011_06318.fullRightChild q` is a child of `q` in
`(Rat.sternBrocotGraph, ⟨1, one_pos⟩)`. -/
theorem isChild_fullRightChild (q : {x : ℚ // 0 < x}) :
    Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q (fullRightChild q) :=
  Rat.isChild_sternBrocotRightChild q

/-- Strict ordering `fullLeftChild q < q` for every `q` in `ℚ_{>0}`. -/
theorem fullLeftChild_lt (q : {x : ℚ // 0 < x}) : fullLeftChild q < q :=
  Rat.sternBrocotLeftChild_lt q

/-- Strict ordering `q < fullRightChild q` for every `q` in `ℚ_{>0}`. -/
theorem lt_fullRightChild (q : {x : ℚ // 0 < x}) : q < fullRightChild q :=
  Rat.lt_sternBrocotRightChild q

/-- The children of `q` in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` are precisely `fullLeftChild q`
and `fullRightChild q`. -/
theorem isChild_fullTree_iff (p q : {x : ℚ // 0 < x}) :
    Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ p q ↔
      q = fullLeftChild p ∨ q = fullRightChild p :=
  Rat.isChild_sternBrocotGraph_iff p q

/-! ### Section 3.4: Closest-Ancestor Mediant Formulas for Left and Right Children -/

private lemma sternBrocotInterval_fst_eq_zero_one_iff (w : List Bool) :
    (Int.sternBrocotInterval w).1 = (0, 1) ↔ ∀ b ∈ w, b = false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp [ih]
    · simp only [Int.sternBrocotInterval_true_cons, Int.fareyRightSubinterval_fst,
        ← Int.sternBrocotPair_def, List.mem_cons, forall_eq_or_imp, Bool.true_eq_false, false_and,
        iff_false]
      intro h
      have hpos := Int.sternBrocotPair_fst_pos w
      rw [h] at hpos
      omega

private lemma sternBrocotInterval_snd_eq_one_zero_iff (w : List Bool) :
    (Int.sternBrocotInterval w).2 = (1, 0) ↔ ∀ b ∈ w, b = true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp only [Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_snd,
        ← Int.sternBrocotPair_def, List.mem_cons, forall_eq_or_imp, Bool.false_eq_true, false_and,
        iff_false]
      intro h
      have hpos := Int.sternBrocotPair_snd_pos w
      rw [h] at hpos
      omega
    · simp [ih]

private lemma unitSternBrocotInterval_fst_eq_zero_one_iff (w : List Bool) :
    (Int.unitSternBrocotInterval w).1 = (0, 1) ↔ ∀ b ∈ w, b = false := by
  rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval,
    show ((0, 1) : ℤ × ℤ) = Int.sternUnitMap (0, 1) by simp,
    Int.sternUnitMap_injective.eq_iff, sternBrocotInterval_fst_eq_zero_one_iff]

private lemma unitSternBrocotInterval_snd_eq_one_one_iff (w : List Bool) :
    (Int.unitSternBrocotInterval w).2 = (1, 1) ↔ ∀ b ∈ w, b = true := by
  rw [Int.unitSternBrocotInterval_eq_map_sternBrocotInterval,
    show ((1, 1) : ℤ × ℤ) = Int.sternUnitMap (1, 0) by simp,
    Int.sternUnitMap_injective.eq_iff, sternBrocotInterval_snd_eq_one_zero_iff]

private lemma unique_closest_left_of_linearOrder {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsTree) {o x l₁ l₂ : V} (hl₁ : hG.IsAncestor o l₁ x ∧ l₁ < x)
    (hc₁ : ∀ a, hG.IsAncestor o a x → ¬ (l₁ < a ∧ a < x))
    (hl₂ : hG.IsAncestor o l₂ x ∧ l₂ < x)
    (hc₂ : ∀ a, hG.IsAncestor o a x → ¬ (l₂ < a ∧ a < x)) : l₁ = l₂ :=
  le_antisymm (not_lt.mp fun h ↦ hc₂ l₁ hl₁.1 ⟨h, hl₁.2⟩)
    (not_lt.mp fun h ↦ hc₁ l₂ hl₂.1 ⟨h, hl₂.2⟩)

private lemma unique_closest_right_of_linearOrder {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsTree) {o x r₁ r₂ : V} (hr₁ : hG.IsAncestor o r₁ x ∧ x < r₁)
    (hc₁ : ∀ a, hG.IsAncestor o a x → ¬ (x < a ∧ a < r₁))
    (hr₂ : hG.IsAncestor o r₂ x ∧ x < r₂)
    (hc₂ : ∀ a, hG.IsAncestor o a x → ¬ (x < a ∧ a < r₂)) : r₁ = r₂ :=
  le_antisymm (not_lt.mp fun h ↦ hc₁ r₂ hr₂.1 ⟨hr₂.2, h⟩)
    (not_lt.mp fun h ↦ hc₂ r₁ hr₁.1 ⟨hr₁.2, h⟩)

/-- At most one left ancestor of `r` in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` has no ancestor of
`r` strictly between itself and `r`. -/
theorem unique_closest_unitLeftAncestor {r l₁ l₂ : {x : ℚ // 0 < x ∧ x < 1}}
    (hl₁ : UnitLeftAncestor l₁ r)
    (hc₁ : ∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
      ¬ (l₁ < a ∧ a < r))
    (hl₂ : UnitLeftAncestor l₂ r)
    (hc₂ : ∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
      ¬ (l₂ < a ∧ a < r)) : l₁ = l₂ :=
  unique_closest_left_of_linearOrder Rat.isTree_unitSternBrocotGraph hl₁ hc₁ hl₂ hc₂

/-- At most one right ancestor of `r` in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` has no ancestor
of `r` strictly between `r` and itself. -/
theorem unique_closest_unitRightAncestor {r s₁ s₂ : {x : ℚ // 0 < x ∧ x < 1}}
    (hs₁ : UnitRightAncestor s₁ r)
    (hc₁ : ∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
      ¬ (r < a ∧ a < s₁))
    (hs₂ : UnitRightAncestor s₂ r)
    (hc₂ : ∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
      ¬ (r < a ∧ a < s₂)) : s₁ = s₂ :=
  unique_closest_right_of_linearOrder Rat.isTree_unitSternBrocotGraph hs₁ hc₁ hs₂ hc₂

/-- At most one left ancestor of `q` in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` has no ancestor of
`q` strictly between itself and `q`. -/
theorem unique_closest_fullLeftAncestor {q l₁ l₂ : {x : ℚ // 0 < x}}
    (hl₁ : FullLeftAncestor l₁ q)
    (hc₁ : ∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (l₁ < a ∧ a < q))
    (hl₂ : FullLeftAncestor l₂ q)
    (hc₂ : ∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (l₂ < a ∧ a < q)) :
    l₁ = l₂ :=
  unique_closest_left_of_linearOrder Rat.isTree_sternBrocotGraph hl₁ hc₁ hl₂ hc₂

/-- At most one right ancestor of `q` in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` has no ancestor of
`q` strictly between `q` and itself. -/
theorem unique_closest_fullRightAncestor {q s₁ s₂ : {x : ℚ // 0 < x}}
    (hs₁ : FullRightAncestor s₁ q)
    (hc₁ : ∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (q < a ∧ a < s₁))
    (hs₂ : FullRightAncestor s₂ q)
    (hc₂ : ∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (q < a ∧ a < s₂)) :
    s₁ = s₂ :=
  unique_closest_right_of_linearOrder Rat.isTree_sternBrocotGraph hs₁ hc₁ hs₂ hc₂

/-- For every $r \in (0, 1) \cap \mathbb{Q}$, either its left Farey bracket endpoint is $(0, 1)$
(so $r$ has no left ancestor in the tree and its left child is $\mathrm{mediant}(0, r)$), or there
exists a unique closest left ancestor $l$ of $r$ in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` and
the left child of $r$ equals $\mathrm{mediant}(l, r)$. -/
theorem unitLeftChild_eq_mediant_leftAncestor (r : {x : ℚ // 0 < x ∧ x < 1}) :
    ((Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).1 = (0, 1) ∧
        (∀ a, ¬ UnitLeftAncestor a r) ∧
        (Rat.unitSternBrocotLeftChild r : ℚ) = Rat.mediant 0 r.1) ∨
      ∃! l : {x : ℚ // 0 < x ∧ x < 1},
        UnitLeftAncestor l r ∧
          (∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
            ¬ (l < a ∧ a < r)) ∧
          (Rat.unitSternBrocotLeftChild r : ℚ) = Rat.mediant l.1 r.1 := by
  by_cases h0 : (Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).1 = (0, 1)
  · left
    refine ⟨h0, fun a ha ↦ ?_, ?_⟩
    · rcases (unitLeftAncestor_iff_exists_append_true a r).mp ha with ⟨p, hp⟩
      have hall := (unitSternBrocotInterval_fst_eq_zero_one_iff _).mp h0
      have hmem : true ∈ Rat.unitSternBrocotEquiv.symm r := by
        rw [hp]
        exact List.mem_append_right p (List.mem_cons_self)
      exact Bool.noConfusion (hall true hmem)
    · rw [Rat.unitSternBrocotLeftChild_eq_mediant_leftBracket, h0, Int.pairToRat_zero_left]
  · right
    have hcl := Rat.isAncestor_unitLeftBracket_closest r h0
    dsimp only at hcl
    let l : {x : ℚ // 0 < x ∧ x < 1} :=
      ⟨Int.pairToRat (Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).1,
        (Int.isStandardFareyInterval_unitSternBrocotInterval _).pairToRat_left_pos_lt_one_of_ne h0⟩
    refine ⟨l, ⟨⟨hcl.1, hcl.2.1⟩, hcl.2.2, Rat.unitSternBrocotLeftChild_eq_mediant_leftBracket r⟩,
      fun l' ⟨hl', hcl', _⟩ ↦ unique_closest_unitLeftAncestor hl' hcl' ⟨hcl.1, hcl.2.1⟩ hcl.2.2⟩

/-- For every $r \in (0, 1) \cap \mathbb{Q}$, either its right Farey bracket endpoint is $(1, 1)$
(so $r$ has no right ancestor in the tree and its right child is $\mathrm{mediant}(r, 1)$), or
there exists a unique closest right ancestor $s$ of $r$ in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`
and the right child of $r$ equals $\mathrm{mediant}(r, s)$. -/
theorem unitRightChild_eq_mediant_rightAncestor (r : {x : ℚ // 0 < x ∧ x < 1}) :
    ((Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).2 = (1, 1) ∧
        (∀ a, ¬ UnitRightAncestor a r) ∧
        (Rat.unitSternBrocotRightChild r : ℚ) = Rat.mediant r.1 1) ∨
      ∃! s : {x : ℚ // 0 < x ∧ x < 1},
        UnitRightAncestor s r ∧
          (∀ a, Rat.isTree_unitSternBrocotGraph.IsAncestor ⟨1 / 2, by norm_num⟩ a r →
            ¬ (r < a ∧ a < s)) ∧
          (Rat.unitSternBrocotRightChild r : ℚ) = Rat.mediant r.1 s.1 := by
  by_cases h1 : (Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).2 = (1, 1)
  · left
    refine ⟨h1, fun a ha ↦ ?_, ?_⟩
    · rcases (unitRightAncestor_iff_exists_append_false a r).mp ha with ⟨p, hp⟩
      have hall := (unitSternBrocotInterval_snd_eq_one_one_iff _).mp h1
      have hmem : false ∈ Rat.unitSternBrocotEquiv.symm r := by
        rw [hp]
        exact List.mem_append_right p (List.mem_cons_self)
      exact Bool.noConfusion (hall false hmem)
    · rw [Rat.unitSternBrocotRightChild_eq_mediant_rightBracket, h1, Int.pairToRat_one_right,
        Int.cast_one]
  · right
    have hcl := Rat.isAncestor_unitRightBracket_closest r h1
    dsimp only at hcl
    let s : {x : ℚ // 0 < x ∧ x < 1} :=
      ⟨Int.pairToRat (Int.unitSternBrocotInterval (Rat.unitSternBrocotEquiv.symm r)).2,
        (Int.isStandardFareyInterval_unitSternBrocotInterval _).pairToRat_right_pos_lt_one_of_ne
          h1⟩
    refine ⟨s, ⟨⟨hcl.1, hcl.2.1⟩, hcl.2.2, Rat.unitSternBrocotRightChild_eq_mediant_rightBracket r⟩,
      fun s' ⟨hs', hcl', _⟩ ↦ unique_closest_unitRightAncestor hs' hcl' ⟨hcl.1, hcl.2.1⟩ hcl.2.2⟩

/-- For every $q \in \mathbb{Q}_{>0}$, either its left Stern–Brocot bracket endpoint is $(0, 1)$
(so $q$ has no left ancestor in the tree and its left child is $\mathrm{mediant}(0, q)$), or there
exists a unique closest left ancestor $l$ of $q$ in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` and the
left child of $q$ equals $\mathrm{mediant}(l, q)$. -/
theorem fullLeftChild_eq_mediant_leftAncestor (q : {x : ℚ // 0 < x}) :
    ((Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).1 = (0, 1) ∧
        (∀ a, ¬ FullLeftAncestor a q) ∧
        (Rat.sternBrocotLeftChild q : ℚ) = Rat.mediant 0 q.1) ∨
      ∃! l : {x : ℚ // 0 < x},
        FullLeftAncestor l q ∧
          (∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (l < a ∧ a < q)) ∧
          (Rat.sternBrocotLeftChild q : ℚ) = Rat.mediant l.1 q.1 := by
  by_cases h0 : (Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).1 = (0, 1)
  · left
    refine ⟨h0, fun a ha ↦ ?_, ?_⟩
    · rcases (fullLeftAncestor_iff_exists_append_true a q).mp ha with ⟨p, hp⟩
      have hall := (sternBrocotInterval_fst_eq_zero_one_iff _).mp h0
      have hmem : true ∈ Rat.sternBrocotEquiv.symm q := by
        rw [hp]
        exact List.mem_append_right p (List.mem_cons_self)
      exact Bool.noConfusion (hall true hmem)
    · rw [Rat.sternBrocotLeftChild_eq_mediant_leftBracket, h0, Int.pairToRat_zero_left]
  · right
    have hcl := Rat.isAncestor_leftBracket_closest q h0
    dsimp only at hcl
    let l : {x : ℚ // 0 < x} :=
      ⟨Int.pairToRat (Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).1,
        (Int.isPosRatBracket_sternBrocotInterval _).pairToRat_left_pos_of_ne h0⟩
    refine ⟨l, ⟨⟨hcl.1, hcl.2.1⟩, hcl.2.2, Rat.sternBrocotLeftChild_eq_mediant_leftBracket q⟩,
      fun l' ⟨hl', hcl', _⟩ ↦ unique_closest_fullLeftAncestor hl' hcl' ⟨hcl.1, hcl.2.1⟩ hcl.2.2⟩

/-- For every $q \in \mathbb{Q}_{>0}$, either its right Stern–Brocot bracket endpoint is $(1, 0)$
(so $q$ has no right ancestor in the tree and its right child equals $q + 1$), or there exists a
unique closest right ancestor $s$ of $q$ in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)` and the right
child of $q$ equals $\mathrm{mediant}(q, s)$. -/
theorem fullRightChild_eq_mediant_rightAncestor (q : {x : ℚ // 0 < x}) :
    ((Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).2 = (1, 0) ∧
        (∀ a, ¬ FullRightAncestor a q) ∧
        (Rat.sternBrocotRightChild q : ℚ) = q.1 + 1) ∨
      ∃! s : {x : ℚ // 0 < x},
        FullRightAncestor s q ∧
          (∀ a, Rat.isTree_sternBrocotGraph.IsAncestor ⟨1, one_pos⟩ a q → ¬ (q < a ∧ a < s)) ∧
          (Rat.sternBrocotRightChild q : ℚ) = Rat.mediant q.1 s.1 := by
  by_cases h1 : (Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).2 = (1, 0)
  · left
    refine ⟨h1, fun a ha ↦ ?_, Rat.sternBrocotRightChild_eq_add_one_of_rightBracket_eq q h1⟩
    rcases (fullRightAncestor_iff_exists_append_false a q).mp ha with ⟨p, hp⟩
    have hall := (sternBrocotInterval_snd_eq_one_zero_iff _).mp h1
    have hmem : false ∈ Rat.sternBrocotEquiv.symm q := by
      rw [hp]
      exact List.mem_append_right p (List.mem_cons_self)
    exact Bool.noConfusion (hall false hmem)
  · right
    have hcl := Rat.isAncestor_rightBracket_closest q h1
    dsimp only at hcl
    let s : {x : ℚ // 0 < x} :=
      ⟨Int.pairToRat (Int.sternBrocotInterval (Rat.sternBrocotEquiv.symm q)).2,
        (Int.isPosRatBracket_sternBrocotInterval _).pairToRat_right_pos_of_ne h1⟩
    refine ⟨s, ⟨⟨hcl.1, hcl.2.1⟩, hcl.2.2, Rat.sternBrocotRightChild_eq_mediant_rightBracket q h1⟩,
      fun s' ⟨hs', hcl', _⟩ ↦ unique_closest_fullRightAncestor hs' hcl' ⟨hcl.1, hcl.2.1⟩ hcl.2.2⟩

/-! ### Section 3.5: Concrete Child Evaluations and Child-Mediant Sharpness Witnesses -/

/-- Evaluation of the left child of $1 / 2$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotLeftChild ⟨1 / 2, _⟩ = ⟨1 / 3, _⟩`. -/
theorem unitSternBrocotLeftChild_one_half :
    Rat.unitSternBrocotLeftChild ⟨1 / 2, by norm_num⟩ = ⟨1 / 3, by norm_num⟩ := by
  rw [Rat.unitSternBrocotLeftChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← Rat.unitSternBrocotVal_nil, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    Rat.unitSternBrocotVal_singleton_false]

/-- Evaluation of the right child of $1 / 2$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotRightChild ⟨1 / 2, _⟩ = ⟨2 / 3, _⟩`. -/
theorem unitSternBrocotRightChild_one_half :
    Rat.unitSternBrocotRightChild ⟨1 / 2, by norm_num⟩ = ⟨2 / 3, by norm_num⟩ := by
  rw [Rat.unitSternBrocotRightChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← Rat.unitSternBrocotVal_nil, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    Rat.unitSternBrocotVal_singleton_true]

/-- Evaluation of the left child of $1 / 3$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotLeftChild ⟨1 / 3, _⟩ = ⟨1 / 4, _⟩`. -/
theorem unitSternBrocotLeftChild_one_third :
    Rat.unitSternBrocotLeftChild ⟨1 / 3, by norm_num⟩ = ⟨1 / 4, by norm_num⟩ := by
  rw [Rat.unitSternBrocotLeftChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false] by
      rw [← Rat.unitSternBrocotVal_singleton_false,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    unitSternBrocotVal_false_false]

/-- Evaluation of the right child of $1 / 3$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotRightChild ⟨1 / 3, _⟩ = ⟨2 / 5, _⟩`. -/
theorem unitSternBrocotRightChild_one_third :
    Rat.unitSternBrocotRightChild ⟨1 / 3, by norm_num⟩ = ⟨2 / 5, by norm_num⟩ := by
  rw [Rat.unitSternBrocotRightChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false] by
      rw [← Rat.unitSternBrocotVal_singleton_false,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    unitSternBrocotVal_true_false]

/-- Evaluation of the left child of $2 / 3$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotLeftChild ⟨2 / 3, _⟩ = ⟨3 / 5, _⟩`. -/
theorem unitSternBrocotLeftChild_two_thirds :
    Rat.unitSternBrocotLeftChild ⟨2 / 3, by norm_num⟩ = ⟨3 / 5, by norm_num⟩ := by
  rw [Rat.unitSternBrocotLeftChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = [true] by
      rw [← Rat.unitSternBrocotVal_singleton_true,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    unitSternBrocotVal_false_true]

/-- Evaluation of the right child of $2 / 3$ in the unit-interval Stern–Brocot tree:
`Rat.unitSternBrocotRightChild ⟨2 / 3, _⟩ = ⟨3 / 4, _⟩`. -/
theorem unitSternBrocotRightChild_two_thirds :
    Rat.unitSternBrocotRightChild ⟨2 / 3, by norm_num⟩ = ⟨3 / 4, by norm_num⟩ := by
  rw [Rat.unitSternBrocotRightChild_def,
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 3, by norm_num⟩ = [true] by
      rw [← Rat.unitSternBrocotVal_singleton_true,
        Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    unitSternBrocotVal_true_true]

/-- Evaluation of the left child of $1$ in the full Stern–Brocot tree:
`Rat.sternBrocotLeftChild ⟨1, one_pos⟩ = ⟨1 / 2, _⟩`. -/
theorem sternBrocotLeftChild_one :
    Rat.sternBrocotLeftChild ⟨1, one_pos⟩ = ⟨1 / 2, by norm_num⟩ := by
  rw [Rat.sternBrocotLeftChild_def,
    show Rat.sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] by
      rw [← Rat.sternBrocotVal_nil, Rat.sternBrocotEquiv_symm_sternBrocotVal],
    Rat.sternBrocotVal_singleton_false]

/-- Evaluation of the right child of $1$ in the full Stern–Brocot tree:
`Rat.sternBrocotRightChild ⟨1, one_pos⟩ = ⟨2, _⟩`. -/
theorem sternBrocotRightChild_one :
    Rat.sternBrocotRightChild ⟨1, one_pos⟩ = ⟨2, by norm_num⟩ := by
  rw [Rat.sternBrocotRightChild_def,
    show Rat.sternBrocotEquiv.symm ⟨1, one_pos⟩ = [] by
      rw [← Rat.sternBrocotVal_nil, Rat.sternBrocotEquiv_symm_sternBrocotVal],
    Rat.sternBrocotVal_singleton_true]

/-- Evaluation `unitLeftChild ⟨1 / 2, _⟩ = ⟨1 / 3, _⟩`. -/
theorem unitLeftChild_one_half :
    unitLeftChild ⟨1 / 2, by norm_num⟩ = ⟨1 / 3, by norm_num⟩ :=
  unitSternBrocotLeftChild_one_half

/-- Evaluation `unitRightChild ⟨1 / 2, _⟩ = ⟨2 / 3, _⟩`. -/
theorem unitRightChild_one_half :
    unitRightChild ⟨1 / 2, by norm_num⟩ = ⟨2 / 3, by norm_num⟩ :=
  unitSternBrocotRightChild_one_half

/-- Evaluation `unitLeftChild ⟨1 / 3, _⟩ = ⟨1 / 4, _⟩`. -/
theorem unitLeftChild_one_third :
    unitLeftChild ⟨1 / 3, by norm_num⟩ = ⟨1 / 4, by norm_num⟩ :=
  unitSternBrocotLeftChild_one_third

/-- Evaluation `unitRightChild ⟨1 / 3, _⟩ = ⟨2 / 5, _⟩`. -/
theorem unitRightChild_one_third :
    unitRightChild ⟨1 / 3, by norm_num⟩ = ⟨2 / 5, by norm_num⟩ :=
  unitSternBrocotRightChild_one_third

/-- Evaluation `unitLeftChild ⟨2 / 3, _⟩ = ⟨3 / 5, _⟩`. -/
theorem unitLeftChild_two_thirds :
    unitLeftChild ⟨2 / 3, by norm_num⟩ = ⟨3 / 5, by norm_num⟩ :=
  unitSternBrocotLeftChild_two_thirds

/-- Evaluation `unitRightChild ⟨2 / 3, _⟩ = ⟨3 / 4, _⟩`. -/
theorem unitRightChild_two_thirds :
    unitRightChild ⟨2 / 3, by norm_num⟩ = ⟨3 / 4, by norm_num⟩ :=
  unitSternBrocotRightChild_two_thirds

/-- Evaluation `fullLeftChild ⟨1, one_pos⟩ = ⟨1 / 2, _⟩`. -/
theorem fullLeftChild_one :
    fullLeftChild ⟨1, one_pos⟩ = ⟨1 / 2, by norm_num⟩ :=
  sternBrocotLeftChild_one

/-- Evaluation `fullRightChild ⟨1, one_pos⟩ = ⟨2, _⟩`. -/
theorem fullRightChild_one :
    fullRightChild ⟨1, one_pos⟩ = ⟨2, by norm_num⟩ :=
  sternBrocotRightChild_one

/-- Boundary witness along the leftmost branch: $1 / 3$ has no left ancestor in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`, so its left child $1 / 4$ arises from the lower boundary
endpoint $0 / 1$ rather than a tree vertex ancestor. -/
theorem errata_not_exists_unitLeftAncestor_one_third :
    ¬ ∃ a, UnitLeftAncestor a ⟨1 / 3, by norm_num⟩ := by
  rintro ⟨a, ha⟩
  rcases (unitLeftAncestor_iff_exists_append_true a ⟨1 / 3, by norm_num⟩).mp ha with ⟨p, hp⟩
  rw [show Rat.unitSternBrocotEquiv.symm ⟨1 / 3, by norm_num⟩ = [false] by
    rw [← Rat.unitSternBrocotVal_singleton_false,
      Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]] at hp
  have hmem : true ∈ ([false] : List Bool) := by
    rw [hp]
    exact List.mem_append_right p List.mem_cons_self
  simp at hmem

/-- Non-closest left ancestor witness: $1 / 2$ is a left ancestor of $3 / 4$ in
`(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`, yet the left child $5 / 7$ of $3 / 4$ is the mediant of
$3 / 4$ with its *closest* left ancestor $2 / 3$ rather than with $1 / 2$
($\mathrm{mediant}(1 / 2, 3 / 4) = 2 / 3 \ne 5 / 7$). -/
theorem errata_unitLeftAncestor_one_half_three_fourths_ne_mediant :
    UnitLeftAncestor ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩ ∧
      (unitLeftChild ⟨3 / 4, by norm_num⟩ : ℚ) ≠ Rat.mediant (1 / 2) (3 / 4) := by
  have hw34 : Rat.unitSternBrocotEquiv.symm ⟨3 / 4, by norm_num⟩ = [true, true] := by
    rw [← unitSternBrocotVal_true_true, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]
  refine ⟨?_, ?_⟩
  · rw [unitLeftAncestor_iff_exists_append_true, hw34,
      show Rat.unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
        rw [← Rat.unitSternBrocotVal_nil, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]]
    exact ⟨[true], rfl⟩
  · rw [unitLeftChild_def, Rat.unitSternBrocotLeftChild_eq_mediant_leftBracket, hw34,
      Int.unitSternBrocotInterval_true_cons, unitSternBrocotInterval_singleton_true,
      Int.fareyRightSubinterval_fst, Int.fareyMediant_mk, Int.pairToRat_mk,
      Rat.mediant_def, Rat.mediant_def]
    norm_num

end Papers.arxiv_2011_06318
