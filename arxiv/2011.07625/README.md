# Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson

Lean 4 formalization of the identities and proofs from Shalosh B. Ekhad and Doron Zeilberger,
*Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
(`arXiv:2011.07625`).

## Formalization Notes

Source evaluated: `main.tex` (*Two Quick Proofs of a Catalan Lemma
Needed by Lisa Sauermann and Yuval Wigderson*, Shalosh B. Ekhad and Doron Zeilberger,
`arXiv:2011.07625v1`, dated `2020-11-15`).

### 1. Note

#### 1.1 Missing lower bound `s ≥ 1` in Identity `(1)` (`main.tex`, lines 40–43 and 50–61)

- **Source text (`main.tex`, lines 40–43)**: Identity `(1)` is stated without restriction on `s` as
  $$\sum_{i=0}^{s} (-1)^i \, C_i \binom{i+1}{s-i} = 0.$$
- **Note**: At `s = 0`, the single summand `i = 0` is $(-1)^0 C_0 \binom{1}{0} = 1 \ne 0$.
  In Proof 2 (`main.tex`, lines 50–61), the set of $\{1, 2\}$-labeled full binary trees with at most
  `s + 1 = 1` leaf and leaf sum `s + 1 = 1` consists exclusively of the one-leaf tree labeled `1`,
  which contains neither a leaf labeled `2` nor a pair of sister leaves labeled `1` and is
  therefore a fixed point of Zeilberger's involution. (In Sauermann–Wigderson Claim 3.8, `s ≥ 1` is
  assumed.)
- **Lean counterexamples & amended statements** (in `namespace Papers.arxiv_2011_07625`):
  - `identity1_counterexample_zero`: proves that at `s = 0` the alternating sum equals `1 ≠ 0`.
  - `dzToggle_fixed_point_zero`: proves `allOneTwoTreesOfSum 0 = {.leaf 1}` and
    `dzToggle (.leaf 1) = .leaf 1`.
  - Amended identities: `catalan_choose_alt_sum_eq_zero_of_gosper` (`1 ≤ s`),
    `catalan_choose_alt_sum_eq_zero_of_involution` (`1 ≤ s`),
    `catalan_choose_alt_sum_eq_ite_of_gosper`, `catalan_choose_alt_sum_eq_ite_of_involution`
    (exact evaluation `if s = 0 then 1 else 0` for all `s : ℕ`), and
    `catalan_choose_alt_sum_eq_zero_iff` (vanishing if and only if `1 ≤ s`).

### 2. Routine Formalization Notes

- **Tacit index bounds on `(2)` and `(2')` (`main.tex`, lines 65–91)**: The composition summand
  `(-1)^t \binom{l - m_1}{m_1 - 1} \cdots \binom{l - m_t}{m_t}` and right-hand side
  `(-1)^m C_{m-1}` require at least one part (`1 ≤ m` in `(2')`, `1 ≤ l` in `(2)`), which are
  made explicit in `Papers.arxiv_2011_07625.catalan_composition_identity2'_int`,
  `Papers.arxiv_2011_07625.catalan_composition_identity2'_nat`, and
  `Papers.arxiv_2011_07625.catalan_composition_identity2`.
- **Upper parameter range and division in `(3)` (`main.tex`, lines 100–126)**: Over `ℤ` via
  `Ring.choose`, Identity `(3)` holds unconditionally for all `l : ℤ` and `m : ℕ`
  (`Papers.arxiv_2011_07625.catalan_choose_identity3_int_of_rec`,
  `Papers.arxiv_2011_07625.catalan_choose_identity3_int`), while the natural-number `Nat.choose`
  form and Proof 2's prefix/suffix length decomposition (`l - m - 1`) take the explicit hypothesis
  `m + 1 ≤ l` (`Papers.arxiv_2011_07625.catalan_choose_identity3_nat_of_rec`,
  `Papers.arxiv_2011_07625.catalan_choose_identity3_of_involution`). In Proof 1, for fixed
  integer `l` with `m ≥ 1` and `m + 1 ≤ l ≤ 2 * m`, the denominator $\binom{l - m - 1}{m}$
  vanishes; working symbolically in `RatFunc ℚ` (`Papers.arxiv_2011_07625.sbeRatioRatFunc`) keeps
  the polynomial denominator nonzero (`Papers.arxiv_2011_07625.ringChoose_poly_X_sub_ne_zero`),
  allowing denominator-clearing to establish `(3)` for all `l : ℤ`, while the integer-parameter
  ratio `Papers.arxiv_2011_07625.sbeRatio` in `ℚ` carries explicit nonvanishing denominator guards
  (`Papers.arxiv_2011_07625.sbeRatio_eq_one_of_ne_zero`,
  `Papers.arxiv_2011_07625.sbeRatio_rec`).

## Source & Attribution

- **Title**: *Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
- **Authors**: Shalosh B. Ekhad and Doron Zeilberger
- **Copyright**: Copyright © 2020 Shalosh B. Ekhad and Doron Zeilberger (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2011.07625](https://arxiv.org/abs/2011.07625) (`arXiv:2011.07625v1`,
  `math.CO`, dated `2020-11-15`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of the
  CC BY 4.0 Legal Code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2011.07625.lean`
  and the modules and documentation under `Papers/arxiv-2011.07625/`) is an AI-generated adaptation
  translated from the source preprint. Mathematical statements, proofs, and auxiliary notes
  (`README.md`) were authored in Lean 4; no endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: All formalizable compiled identities and proofs in `main.tex`:
  - Identity `(1)` (with the `s ≥ 1` lower bound documented in `## Formalization Notes`), proved
    both via Ekhad's Gosper telescoping certificate (Proof 1) and via Zeilberger's leaf-labeled
    binary-tree involution (Proof 2).
  - Identity `(3)`, proved via Ekhad's divided rational-function ratio
    $f(m) \in \mathbb{Q}(X)$ satisfying $-(m+1)f(m) + (m+2)f(m+1) = 1$ using an explicit
    Zeilberger creative-telescoping certificate (Proof 1), via the functional equation
    $C(-X(1 + X)) = (1 + X)^{-1}$ in formal power series over any commutative binomial ring
    (covering all $l \in \mathbb{Z}$ via `Ring.choose` and $l \in \mathbb{Q}[X]$), and via
    Zeilberger's involution on tree–word pairs $(T, v)$ for $m + 1 \le l$ (Proof 2).
  - Identities `(2')` and `(2)` over `Composition m` and `Combinatorics.posCompositions m`, proved
    via the tail recurrence for $A(l, m)$ and its equivalence with `(3)` (from both Proof 1 and
    Proof 2, covering `Ring.choose` with $l \in \mathbb{Z}$, $1 \le m$ and `Nat.choose` with
    $1 \le m \le l$).

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2011_07625`.

| Source (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| `(1)` Proof 1 (lines 40–48) | `AlgebraicAndGosper.lean` | `gosperCertOne`, `gosperCertOne_succ_sub`, `catalan_choose_alt_sum_eq_zero_of_gosper`, `centralBinom_div_choose_alt_sum_eq_zero_of_gosper` |
| `(3)` Generating function (lines 100–103) | `AlgebraicAndGosper.lean` | `catalan_choose_identity3_general`, `catalan_choose_identity3_int`, `catalan_choose_identity3_nat`, `catalan_choose_identity3_poly` |
| `(3)` Proof 1 (lines 100–119) | `ZeilbergerIdentity3.lean` | `sbeRatioRatFunc`, `sbeZCertRatFunc`, `sbeRatioRatFunc_rec`, `sbeRatioRatFunc_eq_one_of_rec`, `catalan_choose_identity3_poly_of_rec`, `catalan_choose_identity3_int_of_rec`, `sbeRatio` |
| `(1)`, `(3)` Proof 2 carriers (lines 50–56, 120–126) | `LeafBinaryTree.lean` | `wordsOfAlphabetOneTwo`, `oneTwoWords`, `card_oneTwoWords`, `LeafBinaryTree`, `leafBinaryTreeEquiv`, `leafOneTwoTrees`, `card_leafOneTwoTrees` |
| `(1)` & `(3)` Proof 2 involutions (lines 50–61, 120–126) | `LeafTreeInvolution.lean` | `dzToggle`, `allOneTwoTreesOfSum`, `even_numLeaves_card_eq_odd_numLeaves_card`, `catalan_choose_alt_sum_eq_zero_of_involution`, `oneTwoTreeWordPairs`, `catalan_choose_identity3_of_involution` |
| `(2)`, `(2')`, and `A(l, m)` recurrence (lines 65–103) | `RecurrenceAndMain.lean` | `altCompositionSum`, `altCompositionSumNat`, `altCompositionSum_rec`, `catalan_recurrence_iff_identity3`, `catalan_composition_identity2'_nat`, `catalan_composition_identity2'_of_involution`, `catalan_composition_identity2` |
| `s = 0` counterexample & witnesses | `RecurrenceAndMain.lean` | `identity1_counterexample_zero`, `dzToggle_fixed_point_zero`, `catalan_choose_alt_sum_eq_zero_iff`, `ekhadZeilberger_witnesses` |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2011_07625'
lake exe axioms --module 'Papers.arxiv_2011_07625'
```
