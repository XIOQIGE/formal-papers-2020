# Formalization of *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem* (`arXiv:2011.06318v1`)

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Charles Alba and Nathan Hill
(listed as Nathan Roy in arXiv metadata), *The Farey Sequence, Stern-Brocot Tree and Euclid's
Theorem* (`arXiv:2011.06318v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `0` `sorry`s, `0` external megatheorems, and `0` open conjectures.

## Source & Attribution

- **Title**: *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*
- **Author(s)**: Charles Alba and Nathan Hill (listed as Nathan Roy in arXiv metadata)
- **Copyright**: Copyright © 2020 Charles Alba and Nathan Hill (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2011.06318> (`arXiv:2011.06318v1`, submitted 2020-11-12;
  manuscript `paper_template.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source preprint and adapted formalization are provided without
  warranties as stated in CC BY 4.0 Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_2011_06318/FareySequence.lean`, `Papers/arxiv_2011_06318/SternBrocotTree.lean`,
  `Papers/arxiv_2011_06318/EuclidTheorem.lean`) and companion `README.md` are an AI-generated
  Lean 4 formalization adapted from the source preprint (building on reusable Farey,
  Stern-diatomic, and Stern–Brocot modules under `PaperLib.NumberTheory.SternBrocot`).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Notes

The notes below record statement discrepancies and domain/proof clarifications encountered when
formalizing the compiled source `paper_template.tex` of Charles Alba and Nathan Hill (listed as
Nathan Roy in arXiv metadata), *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*
(`arXiv:2011.06318v1`, submitted 2020-11-12). All line numbers refer directly to
`paper_template.tex`.

---

### 1. Subscript Shift in Examples 1.1 and 1.2

- **Source location**: Example 1.1 (lines 60–65) and Example 1.2 (lines 72–75), contrasted with
  Definition 1.1 (lines 54–58) and Section 2 (lines 136–139).
- **Note**: Definition 1.1 defines $F_n = \{a / b \in \mathbb{Q} : 0 \le a \le b \le n\}$
  (requiring $b > 0$), and Section 2 explicitly sets $F_1 = \{0/1, 1/1\}$ and
  $F_2 = \{0/1, 1/2, 1/1\}$. However, Example 1.1 lists $F_1 = \{0/1, 1/2, 1/1\}$,
  $F_2 = \{0/1, 1/3, 1/2, 2/3, 1/1\}$, and $F_3 = \{0/1, 1/4, 1/3, 1/2, 2/3, 3/4, 1/1\}$, and
  Example 1.2 assigns them orders $2, 3, 4$, shifting subscripts by $1$ relative to Definition 1.1.
- **Lean counterexamples** (`Papers/arxiv_2011_06318/FareySequence.lean`):
  - `Papers.arxiv_2011_06318.errata_one_half_notMem_fareyFinset_one` (`(1 / 2 : ℚ) ∉ Rat.fareyFinset 1`)
  - `Papers.arxiv_2011_06318.errata_one_half_notMem_fareySubset_one` (`(1 / 2 : ℚ) ∉ fareySubset 1`)
  - `Papers.arxiv_2011_06318.errata_one_third_notMem_fareyFinset_two` (`(1 / 3 : ℚ) ∉ Rat.fareyFinset 2`)
  - `Papers.arxiv_2011_06318.errata_one_fourth_notMem_fareyFinset_three`
    (`(1 / 4 : ℚ) ∉ Rat.fareyFinset 3`)
  - `Papers.arxiv_2011_06318.errata_fareySeriesOrder_fareyFinset_one`
    (`fareySeriesOrder (Rat.fareyFinset 1) = 1`)
- **Amended statements**: `Rat.fareyFinset_one`, `Rat.fareyFinset_two`, `Rat.fareyFinset_three`,
  `Papers.arxiv_2011_06318.fareyFinset_four`, `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset`,
  and `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_{two,three,four}` prove the exact
  elements and orders under Definition 1.1.

---

### 2. Literal Edge Clause in Definition 3.1

- **Source location**: Definition 3.1 (lines 152–157).
- **Note**: The definition starts from $S_0 = \{0, 1\}$, defines $S_{n+1} = S_n \cup S_n'$,
  and states that there is an edge between $v$ and $w$ iff $v \in S_n'$, $w \in S_{n+1}$, and $w$
  is the mediant of $v$ and some element of $S_n$. Under this literal condition
  (`Papers.arxiv_2011_06318.literalSternBrocotAdj`), $1/2 \in S_n'$ holds only at $n = 0$ while
  $S_1 = \{0, 1/2, 1\}$, so $1/2$ has no edges to $1/3$ or $2/3$. Meanwhile, non-neighbor mediants
  in unreduced form introduce asymmetric edges such as $(1/3, 1/2)$ at $n = 1$ (via $u = 1 \in S_1$
  since $(1+1)/(3+1) = 1/2$) and spurious non-tree edges between siblings such as $(1/4, 2/5)$ at
  $n = 2$ (via $u = 1 \in S_2$ since $(1+1)/(4+1) = 2/5$).
- **Lean counterexamples** (`Papers/arxiv_2011_06318/SternBrocotTree.lean`):
  - `Papers.arxiv_2011_06318.errata_not_literalSternBrocotAdj_one_half_one_third`
  - `Papers.arxiv_2011_06318.errata_not_literalSternBrocotAdj_one_half_two_thirds`
  - `Papers.arxiv_2011_06318.errata_literalSternBrocotAdj_one_third_one_half`
  - `Papers.arxiv_2011_06318.errata_literalSternBrocotAdj_one_fourth_two_fifths` (alongside
    `Papers.arxiv_2011_06318.not_unitTree_adj_one_fourth_two_fifths`)
- **Amended statements**: `Rat.unitSternBrocotGraph` (`Rat.isTree_unitSternBrocotGraph`) and
  `Rat.sternBrocotGraph` (`Rat.isTree_sternBrocotGraph`), where edges connect each vertex to its
  mediant children formed with its bracket endpoints (`Papers.arxiv_2011_06318.unitLeftChild`,
  `Papers.arxiv_2011_06318.unitRightChild`, `Papers.arxiv_2011_06318.fullLeftChild`,
  `Papers.arxiv_2011_06318.fullRightChild`).

---

### 3. Leftmost Boundary and Closest Ancestor in Lemma 3.4

- **Source location**: Lemma 3.4 (unlabelled, lines 170–172), together with Definition 3.3
  (lines 164–168).
- **Note**: Lemma 3.4 states that the left child of any number is the mediant of that
  number and "its Ancestor to the left." On the leftmost branch (such as $1/3$ in the
  unit-interval tree), no tree vertex is a left ancestor, so the left child $1/4$ is formed with
  the lower boundary $0/1$. Moreover, vertices with multiple left ancestors (such as $3/4$, which
  has left ancestors $1/2$ and $2/3$) form their left child using the *closest* left ancestor
  ($2/3$, giving $5/7$), not an arbitrary left ancestor ($1/2$, which yields $\mathrm{mediant}(1/2,
  3/4) = 2/3 \ne 5/7$). In Definition 3.3, the prose "any number that appears below it" refers
  to descendants, whereas "Right Child ($R$) and Left Child ($L$)" specifies direct children.
- **Lean counterexamples** (`Papers/arxiv_2011_06318/SternBrocotTree.lean`):
  - `Papers.arxiv_2011_06318.errata_not_exists_unitLeftAncestor_one_third`
  - `Papers.arxiv_2011_06318.errata_unitLeftAncestor_one_half_three_fourths_ne_mediant`
- **Amended statements**: `Papers.arxiv_2011_06318.unitLeftChild_eq_mediant_leftAncestor`,
  `Papers.arxiv_2011_06318.unitRightChild_eq_mediant_rightAncestor`,
  `Papers.arxiv_2011_06318.fullLeftChild_eq_mediant_leftAncestor`, and
  `Papers.arxiv_2011_06318.fullRightChild_eq_mediant_rightAncestor`, proving existence and uniqueness
  of the closest ancestor away from the boundary brackets.

---

### 4. Unimodular Determinant Step in Theorem 4.2 and Consecutive vs. Level-Adjacent Pairs

- **Source location**: Proof of Theorem 4.2 (line 203) and Definition 4.3 (lines 207–210) vs. Proof
  of Theorem 4.4 (lines 218–226).
- **Discrepancies**:
  1. Line 203 writes that $0 \le \frac{m_1}{n_1} \le \frac{m_2}{n_2} \le 1$ yields
     $0 \le n_1 m_2 - m_1 n_2 \le 1$. Arbitrary reduced positive-denominator fractions in $[0, 1]$
     (even elements of $S_2$ such as $1/3 < 1/1$) satisfy $n_1 m_2 - m_1 n_2 = 2 > 1$. The valid
     inductive step preserves $n_1 m_2 - m_1 n_2 = 1$ along *level-adjacent* pairs in $S_k$.
  2. Definition 4.3 defines two fractions as *consecutive* when one is a direct child of the other
     (`Papers.arxiv_2011_06318.AreConsecutiveChildPair`), whereas level-insertion steps apply to
     adjacent elements within a level set $S_k$ (`Papers.arxiv_2011_06318.AreLevelAdjacent`). Both
     relations imply unimodular adjacency (`Rat.AreFareyNeighbors`) when ordered appropriately, and
     every direct parent–child pair is level-adjacent at the child's insertion depth, yet the two
     relations diverge at $S_3$: $(2/5, 1/2)$ are level-adjacent in $S_3$ without being parent and
     child, while $(1/3, 1/2)$ are parent and child without remaining level-adjacent in $S_3$.
- **Lean counterexamples** (`Papers/arxiv_2011_06318/EuclidTheorem.lean`):
  - `Papers.arxiv_2011_06318.errata_not_farey_det_le_one_of_ordered` ($1/3, 1/1 \in S_2$ with
    $3 \cdot 1 - 1 \cdot 1 = 2 > 1$)
  - `Papers.arxiv_2011_06318.errata_areLevelAdjacent_not_areConsecutiveChildPair` (`AreLevelAdjacent 3
    (2 / 5) (1 / 2)` yet `¬ AreConsecutiveChildPair ⟨2 / 5, _⟩ ⟨1 / 2, _⟩`)
  - `Papers.arxiv_2011_06318.errata_areConsecutiveChildPair_not_areLevelAdjacent`
    (`AreConsecutiveChildPair ⟨1 / 2, _⟩ ⟨1 / 3, _⟩` yet `¬ AreLevelAdjacent 3 (1 / 3) (1 / 2)`)
- **Amended statements**: `Papers.arxiv_2011_06318.areFareyNeighbors_mediant_step`,
  `Papers.arxiv_2011_06318.theorem_1_unitLevel_pair`,
  `Papers.arxiv_2011_06318.theorem_1_unitSternBrocot`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areLevelAdjacent`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_of_isChild_unitTree`, and
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areConsecutiveChildPair`.

---

### 5. Domain Scope of Theorems 4.4 and 4.5 (`[0, 1]` vs. `(0, ∞)` and Signed Integers)

- **Source location**: Definition 3.1 (line 154) vs. Theorem 4.4 (lines 213–249) and Theorem 4.5
  (lines 252–259).
- **Note**: Definition 3.1 initializes $S_0 = \{0, 1\}$, so $\bigcup_{n=0}^\infty S_n =
  [0, 1] \cap \mathbb{Q}$ (`Papers.arxiv_2011_06318.iUnion_sbLevelSet`). However, line 230 of
  Theorem 4.4's proof treats arbitrary reduced positive fractions $a/b$ with $a, b > 0$ — such as
  $2/1$, which never appears in any $S_n$ — requiring the full positive-rational Stern–Brocot tree
  rooted at $((0, 1), (1, 0))$. Likewise, Theorem 4.5 applies Theorem 4.4 to $\frac{m}{n}$ for
  general coprime $m, n \in \mathbb{Z}$; negative coprime fractions such as $-3/5$ and
  zero-denominator pairs such as $(1, 0)$ lie outside both the $[0, 1]$ and $(0, \infty)$ trees
  and require sign and zero reduction first.
- **Lean counterexamples** (`Papers/arxiv_2011_06318/EuclidTheorem.lean`):
  - `Papers.arxiv_2011_06318.errata_two_notMem_sbLevelSet` (`∀ n, (2 : ℚ) / 1 ∉ sbLevelSet n`)
  - `Papers.arxiv_2011_06318.errata_neg_three_fifths_notMem_trees`
- **Amended statements**:
  - `Papers.arxiv_2011_06318.theorem_2_unitSternBrocot` (`[0, 1] ∩ ℚ` appearance and uniqueness for
    $S_n$);
  - `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot` and
    `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot_rat` (repaired $(0, \infty)$ appearance and
    uniqueness with bound `w.length + 2 ≤ a.natAbs + b.natAbs`);
  - `Papers.arxiv_2011_06318.theorem_3_pos_via_unitSternBrocot`,
    `Papers.arxiv_2011_06318.theorem_3_euclid_gcd`, and
    `Papers.arxiv_2011_06318.gcdTheorem_of_sternBrocot`.

---

### Additional Formalization Notes

- **Positive denominators in Theorem 1.4 (lines 87–90, 120–129)**:
  In keeping with standard Farey-fraction conventions, the Mediant Property for integer pairs `(a, b)`
  and `(c, d)` assumes positive denominators `0 < b` and `0 < d`
  (`Papers.arxiv_2011_06318.mediant_property_pairs`, with
  `Papers.arxiv_2011_06318.not_mediant_property_of_neg_den` documenting why sign matters if
  negative denominators are permitted).
- **Minor source typos in proofs**: Line 138 prints `b + d'` for `b + d`; line 204 prints
  `n_1(m_1 + n_2)` for `n_1(m_1 + m_2)`; lines 233–240 print `m_1 n_2 b < a n_1 n_2` (which holds
  by cross-multiplication `m_1 * b < a * n_1` and `a * n_2 < m_2 * b` even at the root boundary
  `n_2 = 0`), `a n_1 m_2` for `a n_1 n_2`, `n_1 a - m_1 n` for `n_1 a - m_1 b`, and
  `(m_2 + n_2)(m_1 a - m_1 b)` for `(m_2 + n_2)(n_1 a - m_1 b)` (`theorem_2_descent_bound` proves
  the corrected identity and step bound).

## Scope & Overview

- **Covered material**: Every definition, theorem, lemma, proof invariant, and concrete numerical
  example in Sections 1–4 (`lines 50–259`) of `paper_template.tex` (`arXiv:2011.06318v1`) is
  formalized under standard Lean axioms.
- **Graphical figures**: The two image inclusions in the source (`img2` showing the Farey table up
  to $F_6$ on line 142 and `img1` showing the Stern–Brocot tree diagram on line 178) are replaced
  with explicit algebraic and tree evaluations (`fareyRecList_five`, `fareyRecList_six`,
  `card_fareyFinset_six`, `sbLevelSet_one`, `sbLevelSet_two`, `unitLeftChild_*`,
  `unitRightChild_*`, `fullLeftChild_one`, `fullRightChild_one`).
- **Discrepancies & repairs**: Where statements or proof steps in `arXiv:2011.06318v1` require
  subscript, edge-definition, boundary/closest-ancestor, or $[0, 1]$ vs. $(0, \infty)$ domain
  clarifications, both compiling Lean witnesses and the exact amended theorems are documented in
  `## Formalization Notes`.

## Section-to-Module Map

| Source section / topic | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sections 1–2 (`lines 50–144`): Farey subsets, order, mediants, Euclidean algorithm, rows $F_1$–$F_6$ | [`FareySequence.lean`](Papers/arxiv_2011_06318/FareySequence.lean) | `fareySubset_eq_coe_fareyFinset`, `fareySeriesOrder_fareyFinset`, `mediant_property_pairs`, `mediant_property_rat`, `euclidGcd_eq_gcd`, `euclidTrace_last_eq_zero`, `gcdTheorem_of_euclidGcd`, `fareyRecList_five`, `fareyRecList_six`, `card_fareyFinset_six` |
| Section 3 (`lines 145–181`): Level sets $S_n, S_n'$, rooted trees, ancestors, closest-ancestor child mediants | [`SternBrocotTree.lean`](Papers/arxiv_2011_06318/SternBrocotTree.lean) | `sbLevelSet`, `sbNewSet`, `sbLevelSet_succ`, `disjoint_sbLevelSet_sbNewSet`, `iUnion_sbLevelSet`, `UnitLeftAncestor`, `UnitRightAncestor`, `FullLeftAncestor`, `FullRightAncestor`, `unitLeftChild_eq_mediant_leftAncestor`, `unitRightChild_eq_mediant_rightAncestor`, `fullLeftChild_eq_mediant_leftAncestor`, `fullRightChild_eq_mediant_rightAncestor` |
| Section 4 (`lines 182–259`): Reduced form, unimodularity, consecutive vs. adjacent pairs, uniqueness, Stern–Brocot proof of Euclid's GCD theorem | [`EuclidTheorem.lean`](Papers/arxiv_2011_06318/EuclidTheorem.lean) | `IsReducedForm`, `theorem_1_unitLevel_pair`, `theorem_1_unitSternBrocot`, `theorem_1_fullSternBrocot`, `AreConsecutiveChildPair`, `AreLevelAdjacent`, `areFareyNeighbors_of_areLevelAdjacent`, `areFareyNeighbors_of_areConsecutiveChildPair`, `theorem_2_mediant_equations`, `theorem_2_descent_bound`, `theorem_2_unitSternBrocot`, `theorem_2_fullSternBrocot`, `theorem_3_pos_via_unitSternBrocot`, `theorem_3_euclid_gcd`, `gcdTheorem_of_sternBrocot` |
| Supporting Stern–Brocot theory on $\mathbb{Q}_{>0}$, $(0, 1) \cap \mathbb{Q}$, and recursive Farey insertion | `PaperLib.NumberTheory.SternBrocot.Tree`, `PaperLib.NumberTheory.SternBrocot.UnitTree`, `PaperLib.NumberTheory.SternBrocot.MediantInsert` | `Rat.sternBrocotEquiv`, `Rat.isTree_sternBrocotGraph`, `Rat.cayleyUnitEquiv`, `Rat.unitSternBrocotEquiv`, `Rat.unitSternBrocotLevel`, `Rat.fareyFinset_subset_unitSternBrocotSet`, `Rat.fareyRecList_eq_fareyList` |

## Verification

- Package target: `Papers_arxiv_2011_06318` (`Papers.arxiv_2011_06318.*`)
- Axioms used by all exported declarations: strictly standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`)
- Build & lint verification: `lake build`, `lake exe runLinter --no-build`,
  `lake exe module-system`, and `lake exe axioms --module`
