# Formalization of *On matrices potentially useful for tree codes* (`arXiv:2012.03013v1`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of Pavel Pudlák's preprint *On matrices potentially useful for tree codes* (`arXiv:2012.03013v1`, compiled source `matrices.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `matrices.tex` (`arXiv:2012.03013v1`) of Pavel Pudlák, *On matrices potentially useful for tree codes*. Every discrepancy is verified with an explicit counterexample witness in [`Errata.lean`](Papers/arxiv_2012_03013/Errata.lean) on canonical carriers under standard Lean axioms, and each main proposition in the paper remains valid under the intended formulation formalized in the corresponding Lean modules.

### Summary of Notes

1. **Reducibility index range (`k = n` boundary, Section 5, `matrices.tex:266`)**
   - **Compiled source**: Defines an $n \times n$ left-bottom pattern $P$ as *reducible* if $P[1, \dots, k \mid k + 1, \dots, n]$ is an all-zero pattern for some $k$ with $1 \le k \le n$, and states that $P$ is irreducible iff $P_{i, i+1} = *$ for all $i = 1, \dots, n - 1$.
   - **Observation**: When $k = n$, the column range $\{n + 1, \dots, n\}$ is empty, so $P[1, \dots, n \mid \emptyset]$ is vacuously an all-zero pattern for every $n \times n$ pattern (`n ≥ 1`), including the all-star pattern.
   - **Formalization & witness**: `IsReducible` uses the proper cut condition `1 ≤ k < n`, while `IsReducibleLiteral` preserves the literal `1 ≤ k ≤ n` phrasing. `errata_reducible_k_eq_n_counterexample` shows that `allStarPattern 2 2` is an lb-pattern with `*` on its superdiagonal and satisfies `IsIrreducible`, yet also satisfies `IsReducibleLiteral`.

2. **Admissibility at `n = 1` in the superdiagonal irreducibility criterion (Section 5, `matrices.tex:266, 292`)**
   - **Compiled source**: States that an lb-pattern $P$ is irreducible iff $P_{i, i+1} = *$ for all $i = 1, \dots, n - 1$ (and treats $1 \times 1$ subpatterns in Case 1 at `L292` as single nonzero entries).
   - **Observation**: At $n = 1$, the superdiagonal index range $i \in \{1, \dots, 0\}$ is empty, so any $1 \times 1$ lb-pattern vacuously satisfies the superdiagonal `*` condition—including the $1 \times 1$ all-zero pattern, which is not admissible ($P_{1,1} = 0$) and has $\det [0] = 0$.
   - **Formalization & witness**: `IsIrreducible` explicitly pairs `IsAdmissible` (requiring `*` on the main diagonal) with `¬ IsReducible`, matching the intended equivalence (`isIrreducible_iff_superdiag`) for all `n` and `isIrreducible_of_two_le_iff` for `2 ≤ n`. `errata_n_eq_one_superdiag_vacuous_counterexample` verifies that `allZeroPattern 1 1` satisfies the superdiagonal condition vacuously while failing `IsAdmissible` and `IsIrreducible`, and admits `[0]` of determinant `0`.

3. **Top-block dimensions in normal form (Section 4, `matrices.tex:211`)**
   - **Compiled source**: States that in the normal form of an $(s, t)$-block lower-triangular matrix ($s > t \ge 1$), blocks on the main diagonal start with the $s \times s$ identity matrix and off-diagonal blocks start with the $s \times s$ zero matrix.
   - **Observation**: Each $(s, t)$-block has dimensions $s \times t$ with $t < s$, so it has only $t$ columns and cannot contain an $s \times s$ identity block. As confirmed by the proofs of Proposition 3 (`L233`) and Proposition 4 (`L246`, "$N^\flat$ has $tl$ rows of zeros"), the top blocks have dimension $t \times t$.
   - **Formalization & witness**: `IsNormalFormBlockMatrix` uses `t × t` identity and zero top submatrices. `errata_normal_form_block_size_counterexample` proves for `(s, t) = (3, 1)` that no `3 × 1` matrix over `ZMod 2` has rank `> 1` or contains a `3 × 3` identity submatrix, while `interleaveIdentity 0` satisfies `IsNormalFormBlockMatrix` and generates a linear `(3, 1)`-tree code.

4. **Event polarity in the Proposition 3 conditional rank estimate (Section 4, `matrices.tex:225–231`)**
   - **Compiled source**: States that the probability that a random $(t + 1) \times t$ matrix is *nonsingular* is $< q^{-1}$, and that the conditional probability $\Pr[M \text{ nonsingular} \mid M[t+2 \dots (t+1)k \mid t+1 \dots tk] \text{ nonsingular}]$ is $< q^{-k}$.
   - **Observation**: Consistent with Claim 1 in Section 3 (`L167`), the upper bounds $< q^{-1}$ and $< q^{-k}$ apply to the complementary *failure-to-have-full-rank* events ($\neg\phi(M)$), whereas the full-rank events have probability $\ge 1 - q^{-1}$ and $\ge 1 - q^{-k}$.
   - **Formalization & witness**: `blockProb_succ_elementary_not_fullRank_lt` and `blockCondProb_succ_not_fullRank_lt` prove the `< q^{-1}` and `< q^{-k}` bounds on the failure-to-have-full-rank events (`¬ Function.Injective ...`). `errata_prop3_conditional_sense_counterexample` exhibits the exact counts over `ZMod 2` at `t = 1, k = 2`: of `64` consistent `(2, 1)`-block lower-triangular matrices, `48` have full-rank trailing `2 × 1` block, of which `42` have full rank (`42 / 48 = 7 / 8 ≥ 2^(-2)`) and `6` fail full rank (`6 / 48 = 1 / 8 < 2^(-2)`).

5. **Intermediate inequality direction in the Singleton-bound calculation (Section 4, Proposition 4, `matrices.tex:248–254`)**
   - **Compiled source**: From $(s - t)l < kt \iff (s - t)l \le kt - 1$, writes
     $\delta_{\vec y} \le \frac{k}{k + \frac{kt - 1}{s - t}} = \frac{s - t}{s - 1/k}$ and $r + \delta \le 1 + \frac{1 - t/s}{sk - 1}$.
   - **Observation**: $(s - t)l \le kt - 1$ bounds $l$ from *above* ($l \le \frac{kt - 1}{s - t}$), which goes the opposite way when substituted into the denominator of $\frac{k}{k + l}$. Using maximality of $l$ ($(s - t)(l + 1) \ge kt$, or the elementary bound $\frac{k}{k + l}$ directly) yields $r + \delta \le 1 + \frac{s}{n}$ and preserves the statement of Proposition 4 ($r + \delta \le 1 + 1/(c_{s,t} n)$).
   - **Formalization & witness**: `linearTreeCode_singleton_bound` proves Proposition 4 cleanly using $(s - t)(l + 1) \ge kt$. `errata_singleton_intermediate_bound_counterexample` constructs an explicit normal-form `(3, 1)`-tree code of block length `n = 2` over `ZMod 2` (for which `k = 2, l = 0` satisfies maximality $(3 - 1)\cdot 0 < 2 \cdot 1$ and $k + l = 2 \le n$) having `r = 1 / 3` and `δ = 1`, exceeding `(3 - 1) / (3 - 1 / 2) = 4 / 5` and `1 + (1 - 1 / 3) / (3 * 2 - 1) = 17 / 15`.

## Source & Attribution

- **Title**: *On matrices potentially useful for tree codes*
- **Author(s)**: Pavel Pudlák
- **Copyright**: Copyright © 2020 Pavel Pudlák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03013 (`arXiv:2012.03013v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Assumptions

- **Axiom profile**: Every declaration across all modules in `Papers.arxiv_2012_03013` and the supporting `PaperLib.Analysis.TotalPositivity.PascalMatrix` library module depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatizations.
- **Unconditional results (Sections 2–4)**: Facts 1–2, the Section 5 pattern decomposition (Fact 3 and the irreducible characterization of triangular total nonsingularity), Propositions 1–4, Claims 1–2, and the total positivity / admissible-minor nonvanishing of lower-triangular Pascal matrices are all proved unconditionally under standard Lean axioms.
- **Conditional Section 5 result (Proposition 5)**: In accordance with the paper, `exists_triangularTotallyNonsingular_int_of_conjecture`, `exists_int_triangular_admissible_det_ne_zero_of_conjecture`, `prob_triangularTotallyNonsingular_int_tendsto_one_of_conjecture`, and `prob_triangularTotallyNonsingular_int_pow_tendsto_one_of_conjecture` are proved conditionally under standard Lean axioms given an explicit hypothesis `(hConj : PudlakRandomMatrixConjecture)` formalizing Pudlák's Section 5 random integer matrix conjecture.
- **Statement discrepancies**: Five minor statement discrepancies in `arXiv:2012.03013v1` are documented in `## Formalization Notes` and witnessed by machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2012_03013/Errata.lean); all main propositions remain valid under their intended mathematical interpretations.

## Module Organization

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Analysis.TotalPositivity.PascalMatrix` | Bidiagonal factorization of lower-triangular Pascal matrices into elementary steps and sweeps, `IsTotallyNonneg`, strict positivity of admissible minors over linearly strictly ordered rings, and nonvanishing in characteristic zero |
| `Papers.arxiv_2012_03013.Patterns` | `{0, *}`-patterns, consistency, left-bottom patterns, admissibility (Facts 1–2), triangular total nonsingularity, irreducibility, shifted pattern `starSubpattern` (`P^*`), and irreducible decompositions (Fact 3) |
| `Papers.arxiv_2012_03013.BlockMatrices` | `(a, b)`-block matrices, flattening `flattenBlockMatrix` (`M^♭`), `IsBlockTriangularTotallyFullRank`, linear `(s, t)`-tree codes on `TauCeti.LinearCode`, prefix-injectivity via diagonal blocks, normal form reduction, rate, block relative weight, and minimum relative distance |
| `Papers.arxiv_2012_03013.TreeCodeConstruction` | Normal-form extension `normalFormExtend` (`interleaveIdentity`), Proposition 1 (`(3, 1)`-tree code with rate `1/3` and `δ > 1/2`), Proposition 3 deterministic distance bound (`(2t + 1, t)`-tree code), and Proposition 4 (asymptotic Singleton bound) |
| `Papers.arxiv_2012_03013.RandomFullRank` | Characteristic-0 `(2, 1)`-block Pascal matrix `pascalBlockMatrix`, uniform consistent block matrix PMF, subspace-counting lemmas, Claim 1, Claim 2, Proposition 2, and Proposition 3 finite-field / finite-subset existence and conditional bounds |
| `Papers.arxiv_2012_03013.TreeCodeExistence` | End-to-end Proposition 3 (`proposition_three_treeCode`), combined Propositions 1–2 (`exists_linearTreeCode_three_one_of_card`), Pascal total nonsingularity bridge, and concrete finite-field and characteristic-0 witnesses |
| `Papers.arxiv_2012_03013.IntegerConjecture` | Uniform integer pattern PMF over `[-m, m]`, `PudlakRandomMatrixConjecture`, and Proposition 5 (conditional existence and asymptotic probability `→ 1`) |
| `Papers.arxiv_2012_03013.Errata` | Machine-checked counterexamples witnessing the five formalization notes in `## Formalization Notes` |

## Source-to-Lean Theorem Map

| Source (`matrices.tex`, `arXiv:2012.03013v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Fact 1 (`L51–L53`) | `Papers.arxiv_2012_03013.isAdmissible_submatrix_triangularPattern_iff` |
| Section 2.1, Fact 2 (, `L55–L72`) | `Papers.arxiv_2012_03013.exists_leading_admissible_and_zero_block_of_not_isAdmissible` |
| Section 2.2, Triangular total nonsingularity (`L78–L90`) | `Papers.arxiv_2012_03013.IsTriangularTotallyNonsingular`, `IsBlockTriangularTotallyFullRank` |
| Section 2.3, Tree codes & distance (`L96–L104`, `L208–L211`) | `Papers.arxiv_2012_03013.IsLinearTreeCode`, `isPrefixInjectiveBlockMatrix_iff_diag`, `exists_normalForm_of_isPrefixInjective`, `treeCodeRate`, `blockRelWeight`, `treeCodeMinRelDist` |
| Section 3, Proposition 1 (, `L110–L145`) | `Papers.arxiv_2012_03013.proposition_one_treeCode` |
| Section 3, Proposition 2 Claim 1 (, `L166–L171`) | `Papers.arxiv_2012_03013.claim_one_condProb_not_fullRank` |
| Section 3, Proposition 2 Claim 2 (`L173–L183`) | `Papers.arxiv_2012_03013.claim_two_union_bound` |
| Section 3, Proposition 2 (, `L151–L198`) | `Papers.arxiv_2012_03013.isBlockTriangularTotallyFullRank_pascalBlockMatrix`, `exists_isBlockTriangularTotallyFullRank_two_one`, `prob_isBlockTriangularTotallyFullRank_two_one_tendsto_one`, `Matrix.det_submatrix_lowerPascal_ne_zero` |
| Section 4, Proposition 3 (`L213–L234`) | `Papers.arxiv_2012_03013.proposition_three_treeCode`, `exists_isBlockTriangularTotallyFullRank_succ`, `exists_linearTreeCode_two_mul_add_one`, `blockProb_succ_elementary_not_fullRank_lt`, `blockCondProb_succ_not_fullRank_lt` |
| Section 4, Proposition 4 (`L238–L257`) | `Papers.arxiv_2012_03013.linearTreeCode_singleton_bound` |
| Section 5, Fact 3 (, `L279–L282`, `L290`) | `Papers.arxiv_2012_03013.det_ne_zero_iff_of_isIrreducibleDecomposition`, `isTriangularTotallyNonsingular_iff_forall_irreducible` |
| Section 5, Conjecture (`L268–L273`) | `Papers.arxiv_2012_03013.PudlakRandomMatrixConjecture` |
| Section 5, Proposition 5 (`L284–L301`) | `Papers.arxiv_2012_03013.exists_triangularTotallyNonsingular_int_of_conjecture`, `exists_int_triangular_admissible_det_ne_zero_of_conjecture`, `prob_triangularTotallyNonsingular_int_pow_tendsto_one_of_conjecture` |
