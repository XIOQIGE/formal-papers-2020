# Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$ (`arXiv:2011.12500v1`)

Formalization in Lean 4 of Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$* (`arXiv:2011.12500v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time Independent of $r$* (`arXiv:2011.12500v1`, compiled source `r-pseudoforest_deletion.tex`), together with machine-checked counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean) and repaired formalizations in [`Lemma3.lean`](Papers/arxiv_2011_12500/Lemma3.lean), [`Branching.lean`](Papers/arxiv_2011_12500/Branching.lean), and [`Algorithm.lean`](Papers/arxiv_2011_12500/Algorithm.lean).

---

### 1. Lemma 3, Statement 2 (line 305 of `r-pseudoforest_deletion.tex`, `arXiv:2011.12500v1`)

#### Preprint Statement
For a reduced instance `(G, k)` of `r`-pseudoforest deletion with `n = |V(G)|`, `m = |E(G)|`, and `X ⊆ V(G)` such that `F = G - X` is an `r`-pseudoforest having `t₁` `r`-loops, `t'₁` components of `1` vertex and at least `(r + 2)/3` loops, `t₂` `(r + 1)`-edges, and `t'₂` components of `2` vertices and at least `2(r + 2)/3` edges, Statement 2 of Lemma 3 asserts:
$$2m \geq 3n + (2r + 1)t_1 + \left(\frac{2(r + 2)}{3} + 1\right)t'_1 + (r + 2)t_2 + \left(\frac{2(r + 2)}{3} + 1\right)t'_2.$$

#### Note
In the handshaking identity $2m = \sum_{v \in V(G)} d(v)$, the $3n$ term already accounts for degree $3$ at every vertex in $V(G)$, including the $t_1 + t'_1 + 2t_2 + 2t'_2$ vertices belonging to the four component classes of $F$. Adding the full vertex degrees $(2r + 1)$, $2(r + 2)/3 + 1$, $(r + 2)$, and $2(r + 2)/3 + 1$ on top of $3n$ double-counts the baseline $3$ per vertex (and, for $2$-vertex components when $r = 1$, overlooks that $2r + 3 = 5 < 6$, whereas Property `(P2)` gives degree sum at least $3 + 3 = 6$):

1. **`r`-loops (`t₁`)**: the unique vertex $v$ has $2r$ loop incidences in $F$ and at least $1$ edge to $X$ (by Reduction Rule 1, no component of $G$ is an $r$-pseudoforest), so $d_G(v) \geq 2r + 1 = 3 + (2r - 2)$, giving excess $2r - 2$ rather than $2r + 1$.
2. **Heavy `1`-vertex components (`t'₁`)**: the unique vertex $v$ has $\ell \geq (r + 2)/3$ loops in $F$ and at least $1$ edge to $X$, so $d_G(v) \geq 2\ell + 1 \geq 3 + \frac{2r - 2}{3}$, giving excess $\frac{2r - 2}{3}$ rather than $\frac{2(r + 2)}{3} + 1$.
3. **`(r + 1)`-edges (`t₂`)**: the two vertices $u, w$ have degree sum $2r + 2$ in $F$ and at least $1$ edge to $X$, while Property `(P2)` ensures $d_G(u) + d_G(w) \geq 6$, so $d_G(u) + d_G(w) \geq \max(2r + 3, 6) = 6 + \max(2r - 3, 0)$, giving excess $\max(2r - 3, 0)$ rather than $r + 2$.
4. **Heavy `2`-vertex components (`t'₂`)**: the two vertices $u, w$ have $e_C \geq \frac{2(r + 2)}{3}$ edges in $F$, giving degree sum $2e_C + 1 \geq \frac{4(r + 2)}{3} + 1$ plus the floor $6$ from `(P2)`, so $d_G(u) + d_G(w) \geq 6 + \max\!\left(\frac{4r - 7}{3}, 0\right)$, giving excess $\max\!\left(\frac{4r - 7}{3}, 0\right)$ rather than $\frac{2(r + 2)}{3} + 1$.

#### Counterexamples and Repair
All four component-class coefficients are refuted on genuine reduced multigraphs in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean):
- `errata_lemma3_part2_t1`: `starRLoopGraph 1 3` (`r = 1, k = 1, n = 4, m = 6`) with `X = {none}` (`t₁ = 3`), where `2m = 12 < 21 = 3n + 3t₁`.
- `errata_lemma3_part2_t1_prime`: `finMultigraph heavyOneEnds` (`r = 4, k = 1, n = 4, m = 9`) with `X = {0}` (`t'₁ = 3`), where `2m = 18 < 27 = 3n + 5t'₁`.
- `errata_lemma3_part2_t2`: `finMultigraph rPlusOneEnds` (`r = 1, k = 1, n = 5, m = 8`) with `X = {0}` (`t₂ = 2`), where `2m = 16 < 21 = 3n + 3t₂`.
- `errata_lemma3_part2_t2_prime`: `finMultigraph heavyTwoEnds` (`r = 4, k = 1, n = 5, m = 12`) with `X = {0}` (`t'₂ = 2`), where `2m = 24 < 25 = 3n + 5t'₂`.

The sharp inequality is proved in `Papers.arxiv_2011_12500.lemma3_part2_repaired` in [`Lemma3.lean`](Papers/arxiv_2011_12500/Lemma3.lean).

---

### 2. Lemma 4 (line 375) and Equation `(4)` (line 391 of `r-pseudoforest_deletion.tex`, `arXiv:2011.12500v1`)

#### Preprint Statements
For a reduced instance `(G, k)` of `r`-pseudoforest deletion, Lemma 4 asserts that every solution `X` intersects `V_{10k}`, a set of `10k` vertices of largest degree in `G`. In the proof (under `n ≥ 51k`), Equation `(4)` asserts that when `X ∩ V_{10k} = ∅` (so `X ⊆ {v_{10k+1}, ..., v_n}`), for `c = 10r`:
$$\sum_{i > 10k}^{n} (d(v_i) - c) \geq \sum_{v \in X} (d(v) - c).$$

#### Discrepancies
1. **Equation `(4)`**: Although `X ⊆ {v_{10k+1}, ..., v_n}`, the terms $d(v_i) - 10r$ are negative whenever $d(v_i) < 10r$. Summing over the larger set $\{v_{10k+1}, \dots, v_n\} \supseteq X$ adds non-positive terms and therefore makes the left-hand side smaller rather than larger than the right-hand side.
2. **Lemma 4 for `r ≥ 2`**: Consider the reduced instance `(starRLoopGraph r N, r, 1)` consisting of a center vertex `none` of degree `N` adjacent to `N` satellite vertices `some i`, each carrying `r` self-loops and thus having degree `2r + 1`. Whenever `max(3, 10) ≤ N < 2r + 1`, every satellite has strictly larger degree than the center `none`, so `V_{10}` consists exclusively of `10` satellites. However, `X = {none}` is a valid `r`-pseudoforest deletion set of size `1` (leaving `N` isolated vertices with `r` loops each) that is disjoint from `V_{10}`, even when `n = N + 1 > 51k`.

#### Counterexample and Formalization
- `errata_lemma5_and_ineq3` in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean) instantiates `(starRLoopGraph 26 51, 26, 1)` (`r = 26, k = 1, n = 52 > 51k`), proving `IsReduced G 26 1`, `IsRPseudoforestDeletionSet G 26 1 {none}`, and that for every `10`-element top-degree subset `S`, `{none} ∩ S = ∅` while $\sum_{v \in V(G) \setminus S} (d(v) - 260) \leq -8694 < -209 = \sum_{v \in \{none\}} (d(v) - 260)$.
- In [`Branching.lean`](Papers/arxiv_2011_12500/Branching.lean), `lemma5_repaired_r_one` establishes the `V_{10k}` intersection property for `r = 1` (Pseudoforest Deletion) without using Equation `(4)`, and `lemma5_repaired_general` proves that for arbitrary `r ≥ 1` and `k ≥ 1`, if `(G, r, k)` is reduced and `6rk ≤ |V(G)|`, then every `r`-pseudoforest deletion set intersects every top-`(2r + 1)k` degree subset `S`.

---

### 3. Algorithm 1 Step 4 (lines 440–442) and Theorem 1 (lines 445–447 of `r-pseudoforest_deletion.tex`, `arXiv:2011.12500v1`)

#### Preprint Statements
When `|V(G')| > 51k`, Step 4 of Algorithm 1 branches recursively only on the `10k` largest-degree vertices `V'_{10k}`, and Theorem 1 states that `r`-Pseudoforest Deletion can be solved in time `O^*((10k)^k)`, independent of `r`.

#### Note
Because Lemma 4 fails for large `r` even when `|V(G')| > 51k`, branching solely on `V'_{10k}` can omit every valid solution of `(G', r, k)` and return `no` on a yes-instance. Consequently, Step 4 of Algorithm 1 is incomplete for general `r ≥ 1`, which invalidates the preprint's proof of Theorem 1 (whether an `r`-independent `O^*((10k)^k)` algorithm exists via another method is not resolved here, though both the `10k`-branching rule and the `(10k)^k` search-tree size bound hold for `r = 1`).

#### Counterexample and Formalization
- `errata_algorithm1_step4` in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean) shows that on the reduced yes-instance `(starRLoopGraph 26 51, 26, 1)` (`n = 52 > 51k`), `IsYesInstance G 26 1` holds, yet for every `10`-element top-degree subset `S` and every `u ∈ S`, `(G - u, 26, 0)` is a no-instance.
- In [`Algorithm.lean`](Papers/arxiv_2011_12500/Algorithm.lean), `solvePseudoforestDeletion_iff` and `pseudoforestSearchTreeLeaves_le` formalize the exact `10k`-branching algorithm and `(10k)^k` search-tree leaf bound for `r = 1`, while `solveRPseudoforestDeletion_iff` and `rPseudoforestSearchTreeLeaves_le` formalize the repaired algorithm for arbitrary `r ≥ 1` using threshold `6rk` and branching set `V'_{(2r + 1)k}` (with search-tree leaf bound `((2r + 1)k)^k`).

## Source & Attribution

- **Title**: *Solving the r-pseudoforest Deletion Problem in Time Independent of r*
- **Author(s)**: Bin Sheng
- **Copyright**: Copyright © 2020 Bin Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12500 (`arXiv:2011.12500v1`); arXiv cs.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

The formalization covers all definitions, reduction rules, lemmas, and algorithmic theorems in the compiled source `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`), modeled over finite multigraphs (`Graph α β`).

Three statement discrepancies in `arXiv:2011.12500v1` are documented in `## Formalization Notes`, refuted on concrete reduced multigraphs in [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean), and accompanied by amended theorems:

1. **Lemma 3, Statement 2** (`lemma3_part2_repaired` in [`Lemma3.lean`](Papers/arxiv_2011_12500/Lemma3.lean)): the preprint omits the baseline degree `3` per vertex already counted in `3n` (and the minimum-degree floor `6` on `2`-vertex components for `r = 1`), giving coefficients `(2r + 1)`, `2(r + 2)/3 + 1`, `(r + 2)`, and `2(r + 2)/3 + 1` instead of the sharp excesses `(2r - 2)`, `(2r - 2)/3`, `max(2r - 3, 0)`, and `max((4r - 7)/3, 0)`. All four terms have counterexamples formalized in `errata_lemma3_part2_t1`, `errata_lemma3_part2_t1_prime`, `errata_lemma3_part2_t2`, and `errata_lemma3_part2_t2_prime`.
2. **Lemma 4 and Equation `(4)`** (`lemma5_repaired_r_one` and `lemma5_repaired_general` in [`Branching.lean`](Papers/arxiv_2011_12500/Branching.lean)): for `r = 1` (Pseudoforest Deletion), every solution of a reduced instance intersects every top-`10k` degree subset `V_{10k}`. For general `r ≥ 1`, both Equation `(4)` (which sums negative terms `d(v) - 10r` over a superset) and Lemma 4 fail for large `r` even when `n > 51k` (`errata_lemma5_and_ineq3` for `r = 26, k = 1, n = 52`). The repaired general theorem `lemma5_repaired_general` proves intersection with any top-`(2r + 1)k` degree subset whenever `n ≥ 6rk`.
3. **Algorithm 1 Step 4 and Theorem 1** ([`Algorithm.lean`](Papers/arxiv_2011_12500/Algorithm.lean)): because Lemma 4 fails for large `r`, branching solely on `V'_{10k}` when `|V(G')| > 51k` can miss all valid deletion sets (`errata_algorithm1_step4` for `r = 26, k = 1, n = 52`), invalidating the preprint's proof of Theorem 1. For `r = 1`, `solvePseudoforestDeletion_iff` and `pseudoforestSearchTreeLeaves_le` verify the exact `10k`-branching algorithm and its `(10k)^k` search-tree leaf bound. For general `r ≥ 1`, `solveRPseudoforestDeletion_iff` and `rPseudoforestSearchTreeLeaves_le` verify the repaired branching algorithm with threshold `6rk` and branching set `V'_{(2r + 1)k}`, achieving at most `((2r + 1)k)^k` search-tree leaves.

In [`Algorithm.lean`](Papers/arxiv_2011_12500/Algorithm.lean), the decision procedures (`solvePseudoforestDeletion`, `solveRPseudoforestDeletion`) are defined as `noncomputable` specifications in Lean 4 using classical decidability, and Theorem 1's complexity bound is formalized via explicit search-tree leaf counts (`pseudoforestSearchTreeLeaves`, `rPseudoforestSearchTreeLeaves`) rather than a formal RAM or Turing-machine time model.

## Module Overview & Source Correspondence

| Module | Source (`r-pseudoforest_deletion.tex`, `arXiv:2011.12500v1`) | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv-2011.12500.lean`](Papers/arxiv_2011_12500/) | Umbrella export | Exports all six modules |
| [`Basic.lean`](Papers/arxiv_2011_12500/Basic.lean) | Sections 1–2; Section 3 Problem Def. & Lemma 2 | `IsAlmostRForest`, `IsRPseudoforest`, `IsPseudoforest`, `IsRPseudoforestDeletionSet`, `IsYesInstance`, `ncard_edgeSet_le_of_isRPseudoforest` |
| [`Reductions.lean`](Papers/arxiv_2011_12500/Reductions.lean) | Section 3 Reduction Rules 1–6, Lemma 1, `(P1)`–`(P3)` | `reductionRule1_safe`–`reductionRule6_safe`, `bypassVertex`, `bypassVertex_safe`, `IsReduced`, `IsReduced.edgeMultiplicity_le`, `IsReduced.three_le_degree`, `IsReduced.ncard_loopSet_le` |
| [`Lemma3.lean`](Papers/arxiv_2011_12500/Lemma3.lean) | Section 3 Definition 1 & Lemma 3 | `IsRLoop`, `IsRPlusOneEdge`, `lemma3_vertex_partition`, `lemma3_part1`, `lemma3_part2_repaired`, `lemma3_part3` |
| [`Branching.lean`](Papers/arxiv_2011_12500/Branching.lean) | Section 3 `V_q`, Lemma 4, Algorithm 1 Steps 2–3 | `IsTopDegreeSubset`, `topDegreeVerts`, `lemma5_repaired_r_one`, `lemma5_repaired_general`, `reduceInstance`, `reduceInstance_spec`, `decideSmallInstance` |
| [`Algorithm.lean`](Papers/arxiv_2011_12500/Algorithm.lean) | Section 3 Algorithm 1 & Theorem 1 | `solveRPseudoforestDeletion`, `solveRPseudoforestDeletion_iff`, `rPseudoforestSearchTreeLeaves_le`, `solvePseudoforestDeletion`, `solvePseudoforestDeletion_iff`, `pseudoforestSearchTreeLeaves_le` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2011_12500/ErrataCounterexamples.lean) | Counterexamples to Lemma 3(2), Lemma 4, Eq. `(4)`, and Alg. 1 Step 4 (invalidating the preprint's proof of Thm. 1) | `starRLoopGraph`, `finMultigraph`, `errata_lemma3_part2_*`, `errata_lemma5_and_ineq3`, `errata_algorithm1_step4` |
