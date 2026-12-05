# Square-free reducts of words (`arXiv:2011.12822v1`)

Lean 4 formalization of *Square-free reducts of words* by Jarosław Grytczuk and Szymon Stankiewicz (`arXiv:2011.12822v1` / `arXiv:2011.12822v1`, 2020-11-25), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom or `megatheorem` axioms.

## Formalization Notes

### 1. `Theorem Ternary Exponential` — Missing Prefactor or Length Threshold (`Section 2.1`)

- **Source location**: `main.tex`, lines 207–212 (, `arXiv:2011.12822v1` / `arXiv:2011.12822v1`, 2020-11-25).
- **Preprint statement**: "There exists a constant $\alpha > 1$ such that $f_3(n) \geqslant \alpha^n$." (No quantifier restriction on $n \in \mathbb{N}$ or multiplicative constant $c > 0$ is stated.)
- **Note**:
  1. For every $\alpha > 1$, the inequality $f_3(n) \ge \alpha^n$ fails at $n = 1$, because every single-letter word over a ternary alphabet is already square-free and therefore $f_3(1) = 1 < \alpha^1$. Thus neither $\exists \alpha > 1,\; \forall n \in \mathbb{N},\; f_3(n) \ge \alpha^n$ nor $\exists \alpha > 1,\; \forall n \ge 1,\; f_3(n) \ge \alpha^n$ holds literally.
  2. Additionally, in the proof at line 211, the word $W_m = (CDDD)^m$ is described as having length at most $36m$, whereas $|C| = 18$ and $|D| = 36$, so $|CDDD| = 18 + 3 \cdot 36 = 126$ and $|(CDDD)^m| = 126m$. (The proof also leaves implicit the coding ensuring that every square-free word over $\{A, B, C\}$ with $m$ occurrences of $C$ arises from reducing the blocks $DDD$ in $W_m$.)
- **Lean counterexample**: Proved under standard Lean axioms in [`TernaryReducts.lean`](Papers/arxiv_2011_12822/TernaryReducts.lean) on the canonical `List.maxSquareReductCount` carrier (which gives `List.maxSquareReductCount 3 1 = 1`):
  - `Papers.arxiv_2011_12822.not_theorem_ternary_exponential_literal`:
    `¬ ∃ α : ℝ, 1 < α ∧ ∀ n : ℕ, α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ)`
  - `Papers.arxiv_2011_12822.not_theorem_ternary_exponential_literal_pos`:
    `¬ ∃ α : ℝ, 1 < α ∧ ∀ n : ℕ, 1 ≤ n → α ^ n ≤ (List.maxSquareReductCount 3 n : ℝ)`
- **Amended formalized statements**:
  - `Papers.arxiv_2011_12822.theorem_ternary_exponential` proves under standard Lean axioms the global constant-prefactor bound $\exists \alpha > 1,\; \exists c > 0,\; \forall n \in \mathbb{N},\; c\,\alpha^n \le f_3(n)$ (with $\alpha = 1.032^{1/504}$ and $c = 1.032^{-1}$ via the $12$-uniform square-free morphism `mu` and `4m` blocks of `CDDD`, length `504m`).
  - `Papers.arxiv_2011_12822.theorem_ternary_exponential_eventually` proves under standard Lean axioms the asymptotic bound without prefactor $\exists \alpha > 1,\; \exists N \in \mathbb{N},\; \forall n \ge N,\; \alpha^n \le f_3(n)$ (with $N = 1512$).

## Source & Attribution

- **Title**: *Square-free reducts of words*
- **Author(s)**: Jarosław Grytczuk, Szymon Stankiewicz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.12822 (`arXiv:2011.12822v1`, `arXiv:2011.12822v1`, submitted 2020-11-25); arXiv math.CO (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Limitations

Every theorem, proposition, lemma, witness construction, and open-problem predicate in Sections 2 and 3 of `main.tex` is formalized under standard Lean axioms, with the following explicit boundaries and notes:

1. **Statement discrepancy in `Theorem Ternary Exponential` (Section 2.1)**: The literal preprint statement asserts $\exists \alpha > 1,\; \forall n,\; f_3(n) \ge \alpha^n$ without a prefactor $c > 0$ or threshold $n \ge N$, which fails at $n = 1$ since $f_3(1) = 1 < \alpha^1$; the proof also writes $|(CDDD)^m| \le 36m$ whereas $|CDDD| = 126$. Both the counterexample at $n = 1$ and repaired global ($c \alpha^n \le f_3(n)$) and eventual ($\alpha^n \le f_3(n)$ for $n \ge 1512$) lower bounds are proved in [`TernaryReducts.lean`](Papers/arxiv_2011_12822/TernaryReducts.lean). See `## Formalization Notes`.
2. **Table 1 bounded computer search (Section 3)**: Rows 1–4 of Table 1 (`abcbabcbc`, `abcbabcbcacbcabcb`, `abcbabcbcacbca`, `abcbabcbcacbcabacbcabcb`) are fully verified in Lean to have `2, 3, 4, 5` distinct square-free reducts via explicit step-DAG expansions (`table_reducts_row1` through `table_reducts_row4`). For rows 5 and 6 (`tableRow5`, `tableRow6`), Lean verifies the exact words and lengths (`54` and `49`), while their reported reduct counts (`79` and `81`) and the bounded computer search realizing `6 ≤ m ≤ 79` are not re-executed inside Lean.
3. **Section 3 open problems and literature bounds**: The five open problems and conjectures in Section 3 (`80` reducts, infinitely many missing ternary reduct counts, existence of $\lim_{n\to\infty} d_k(n)/n$, $\deg_k^+(n) \le n$, and finite components of $\mathcal{G}_k$) are formalized as canonical `Prop` predicates in `PaperLib/Combinatorics/Words/SquareReduction.lean` (`List.TernaryReductMissingCountProblem80`, `List.TernaryReductMissingValuesConjecture`, `List.MaxSquareReductDistLimitConjecture`, `List.MaxSquareReductOutDegConjecture`, `List.SquareReductGraphFiniteComponentsConjecture`). Positivity of any normalized distance limit is proved for $k \ge 3$ (`1 / 2 ≤ L` via `limit_ge_half_of_maxSquareReductDistLimitConjecture`), whereas the cited binary duplication-distance bounds $0.045 \le \lim_{n\to\infty} d_2(n)/n \le 0.4$ of Alon, Bruck, Farnoud, and Jain (2017) are not formalized here.

## Section-to-Module Mapping

| Paper section / result | Source reference | Lean module & main declarations |
|:--- |:--- |:--- |
| Reusable word-reduction theory, graphs, distances, out-degrees, and open conjectures | `main.tex` §§1–3 | `PaperLib/Combinatorics/Words/SquareReduction.lean` (`List.SquareStep`, `List.SquareReduces`, `List.squareReducts`, `List.squareReductCount`, `List.maxSquareReductCount`, `List.squareReductCount_eq_one_of_card_le_two`, `List.isSquare_of_infix_expandRuns`, `List.squareReductDigraph`, `List.squareReductGraph`, `List.card_connectedComponent_squareReductGraph_two`, `List.squareReductDist`, `List.maxSquareReductDist`, `List.squareReductOutDeg`, `List.maxSquareReductOutDeg`, `List.TernaryReductMissingCountProblem80`, `List.TernaryReductMissingValuesConjecture`, `List.MaxSquareReductDistLimitConjecture`, `List.MaxSquareReductOutDegConjecture`, `List.SquareReductGraphFiniteComponentsConjecture`) |
| Section 2 (`Proposition Binary`) & Section 2.3 ($\mathcal{G}_2$ components) | `main.tex` lines 97–105, 277 | [`Binary.lean`](Papers/arxiv_2011_12822/Binary.lean): `binarySquareFree_classification`, `proposition_binary_fin_two`, `proposition_binary`, `maxSquareReductCount_binary`, `maxSquareReductCount_two`, `card_connectedComponent_binary_graph` |
| Section 2.1 (`Lemma Morphism phi`, `Lemma D reduces to A,B`, `Theorem Ternary`, `Lemma Shur`, `Theorem Ternary Exponential`) | `main.tex` lines 107–215 | [`TernaryReducts.lean`](Papers/arxiv_2011_12822/TernaryReducts.lean): `wordA`..`wordD`, `phi`, `phiAlt`, `psi`, `mu`, `lemma_morphism_phi`, `lemma_D_reduces_to_A_B`, `inequality_psi_reducts`, `theorem_ternary`, `lemma_shur`, `not_theorem_ternary_exponential_literal`, `not_theorem_ternary_exponential_literal_pos`, `theorem_ternary_exponential`, `theorem_ternary_exponential_eventually` |
| Section 2.2 part 1 (`Theorem 4 letters k`, infinite family remark, `Lemma Form of Squares`) | `main.tex` lines 216–257 | [`Quaternary.lean`](Papers/arxiv_2011_12822/Quaternary.lean): `wordF`, `wordQ`, `wordP`, `wordM`, `wInf`, `yIndex`, `wordW`, `wordSFrom`, `wordS`, `eq_reducts_wordSFrom`, `eq_reducts_S`, `squareReductCount_S`, `theorem_four_letters_k`, `theorem_four_letters_k_infinite`, `lemma_form_of_squares` |
| Section 2.2 part 2 (`Theorem 4-letters exponential`, $4^{1/19}$ witness) | `main.tex` lines 259–271 | [`QuaternaryExponential.lean`](Papers/arxiv_2011_12822/QuaternaryExponential.lean): `midT`, `wordT`, `evalV`, `wordV`, `length_wordV_le`, `squareReductCount_wordV`, `theorem_four_letters_exponential`, `wordU4`, `wordU4_length_eq`, `wordU4_squareReductCount_eq`, `wordU4_exponential_lower_bound` |
| Section 2.3 (`Theorem Number of Components` for $\mathcal{G}_3$) & Section 3 (`Table Reducts`, open problems) | `main.tex` lines 273–369 | [`Components.lean`](Papers/arxiv_2011_12822/Components.lean): `reduceStepAt`, `checkReductionSeq`, `squareReduces_of_checkReductionSeq`, `X1`..`X5`, `Y1`..`Y5`, `S1`..`S5`, `exists_infix_perm_X_of_length_nine`, `reachable_le_eight_squareReductGraph_three`, `theorem_number_of_components`, `card_connectedComponent_squareReductGraph_three_le`, `tableRow1`..`tableRow6`, `table_reducts_row1`..`table_reducts_row4`, `row5_length`, `row6_length`, `not_mem_missingValues_of_le_five`, `maxSquareReductDist_mono_left`, `half_le_maxSquareReductDist_of_three_le`, `limit_ge_half_of_maxSquareReductDistLimitConjecture`, `maxSquareReductOutDeg_mono_left`, `maxSquareReductOutDeg_le_self_of_le_one`, `conjecture_number_of_components_le_three` |
| Top-level paper umbrella | — | [`../arxiv-2011.12822.lean`](Papers/arxiv_2011_12822/) (`Papers.arxiv_2011_12822`) |
