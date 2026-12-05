# Fractional 0–1 Programming and Submodularity

Lean 4 formalization of the compiled theorems, propositions, corollaries, examples, and applications from *Fractional 0--1 programming and Submodularity* (`arXiv:2012.07235v1`).

## Formalization Notes

Source: Shaoning Han, Andrés Gómez, and Oleg A. Prokopyev, *Fractional 0--1 programming and Submodularity*, `arXiv:2012.07235v1` (`2020-12-13`, staged source `0-1fractional_programming-FINAL.tex`).

Three statement discrepancies were identified in the compiled source during formalization. Each entry below cites the exact compiled location, summarizes the mathematical discrepancy, points to the compiling Lean counterexample satisfying all standing assumptions (**A1**, **A2**, **A3**), and references the proved amended theorem.

---

### 1. Proposition 2(ii) (Section 3.3, `0-1fractional_programming-FINAL.tex`, lines 308–321)

- **Compiled statement**: Assuming $a_1/b_1 \ge \dots \ge a_n/b_n$ and setting $\mathcal{F}_2 := \{S \in \mathcal{F} : n \notin S\}$, if $h(\cdot; a, b)$ is submodular over $\mathcal{F}$, then for any $S \in \mathcal{F}_2$ and any $j \neq n$ such that $S \cup \{j\} \in \mathcal{F}$ and $S \cup \{n\} \in \mathcal{F}$, one has $h(S \cup \{j\}; a, b) \ge h(S; a, b)$.
- **Note**: In the proof (line 320), the inequality $h(S \cup \{j\}; a, b) + h(S \cup \{n\}; a, b) > a_j/b_j + a_n/b_n$ is asserted to contradict submodularity of $h$ over $\mathcal{F}$ via Theorem 1. However, Theorem 1 requires the joint feasibility hypothesis $S \cup \{j, n\} \in \mathcal{F}$, which does not follow from downward closure and $S \cup \{j\}, S \cup \{n\} \in \mathcal{F}$.
- **Counterexample**: [`counterexample_prop_nonMonotone_ii`](Papers/arxiv_2012_07235/Submodularity.lean) takes $N = \{0, 1, 2\}$, $a = (10, 1, 1/2)$, $b_0 = 1$, $b = (1, 1, 1)$, and $\mathcal{F} = \{S \subseteq N : |S| \le 2\}$. All standing assumptions (**A1**, **A2**, **A3**), the ratio ordering $a_0/b_0 \ge a_1/b_1 \ge a_2/b_2$, and submodularity of $h(\cdot; a, b)$ over $\mathcal{F}$ hold. Yet for $S = \{0\} \in \mathcal{F}_2$ and $j = 1 \neq 2$, both $S \cup \{1\} = \{0, 1\} \in \mathcal{F}$ and $S \cup \{2\} = \{0, 2\} \in \mathcal{F}$ hold while
  $$h(\{0, 1\}; a, b) = \frac{11}{3} < 5 = h(\{0\}; a, b).$$
- **Formalized statement**: [`singleRatio_le_insert_of_notMem_of_isSubmodularOver`](Papers/arxiv_2012_07235/Submodularity.lean) establishes $h(S; a, b) \le h(S \cup \{j\}; a, b)$ upon adding the hypothesis $S \cup \{j, n_0\} \in \mathcal{F}$.

---

### 2. Corollary 2 (Section 3.3, `0-1fractional_programming-FINAL.tex`, lines 322–324)

- **Compiled statement**: If either $\mathcal{F} = 2^N$ or $\mathcal{F} = \{S \subseteq N : |S| \le p\}$ for $p \in \{1, \dots, n - 1\}$, then submodularity of $h(\cdot; a, b)$ over $\mathcal{F}$ implies that $h(\cdot; a, b)$ is monotone nondecreasing over both $\mathcal{F}_1$ and $\mathcal{F}_2$.
- **Note**: Monotonicity over $\mathcal{F}_1$ holds for every downward-closed $\mathcal{F}$, and monotonicity over $\mathcal{F}_2$ holds when $\mathcal{F} = 2^N$ or when $p = 1$. However, for $\mathcal{F} = \{S \subseteq N : |S| \le p\}$ with $2 \le p \le n - 1$, subsets $S \in \mathcal{F}_2$ with $|S| = p - 1$ have $S \cup \{j\} \in \mathcal{F}$ and $S \cup \{n\} \in \mathcal{F}$ while $S \cup \{j, n\} \notin \mathcal{F}$, so Proposition 2(ii) does not apply.
- **Counterexample**: [`counterexample_cor_nearmonotonicity1`](Papers/arxiv_2012_07235/Submodularity.lean) uses the same instance on $N = \{0, 1, 2\}$ with $p = 2 \in \{1, 2\}$, where $h$ is submodular over $\mathcal{F} = \{S : |S| \le 2\}$ and monotone over $\mathcal{F}_1$, yet fails monotonicity over $\mathcal{F}_2$ at $\{0\} \subseteq \{0, 1\}$.
- **Amended statements**: [`singleRatio_isMonotoneOver_univ_split`](Papers/arxiv_2012_07235/Submodularity.lean) ($\mathcal{F} = 2^N$), [`singleRatio_isMonotoneOver_cardFamily_mem`](Papers/arxiv_2012_07235/Submodularity.lean) ($\mathcal{F}_1$ for all $p$), [`singleRatio_isMonotoneOver_cardFamily_one_notMem`](Papers/arxiv_2012_07235/Submodularity.lean) ($\mathcal{F}_2$ for $p = 1$), [`singleRatio_isMonotoneOver_cardFamily_pred_notMem`](Papers/arxiv_2012_07235/Submodularity.lean) ($\{S \in \mathcal{F}_2 : |S| \le p - 1\}$), and [`singleRatio_isMonotoneOver_cardFamily_notMem_of_succ`](Papers/arxiv_2012_07235/Submodularity.lean) ($\mathcal{F}_2$ under submodularity over $\{S : |S| \le p + 1\}$).

---

### 3. Terminal Output of Algorithm 1 for Value-Conscious Customers (Section 4.1.3, `0-1fractional_programming-FINAL.tex`, lines 418–419, and Algorithm 1, lines 197–206)

- **Compiled statement**: Lines 418–419 state that when customers are value-conscious ($v_1 \le \dots \le v_n$ and $r_1 v_1 \ge \dots \ge r_n v_n$), the solutions obtained from the greedy algorithm correspond precisely with the revenue-ordered assortments, and "Thus, Algorithm 1 delivers optimal solutions as well."
- **Note**: In Algorithm 1 (lines 201–205), Step 3 adjoins $\ell^* \in \arg\max_{\ell \in A} f(S \cup \{\ell\})$ and repeats whenever $A = \{\ell \in N \setminus S : S \cup \{\ell\} \in \mathcal{F}\}$ is nonempty, without halting on negative marginal returns. Thus the intermediate iterates of Algorithm 1 enumerate the revenue-ordered prefixes and include an optimal assortment, but when the MMNL expected revenue is not monotone over $\mathcal{F}$, the final returned set (of cardinality $\min(q, |N|)$ under $\{S : |S| \le q\}$) can be strictly suboptimal.
- **Counterexample**: [`counterexample_valueConscious_greedyOut_not_optimal`](Papers/arxiv_2012_07235/Assortment.lean) exhibits a single-segment, two-product value-conscious MMNL instance ($p_0 = 1$, $r = (10, 1/2)$, $v_0 = 1$, $v = (1, 2)$, cap $q = 2$) where every trajectory of Algorithm 1 passes through the optimal assortment $\{0\}$ (expected revenue $5$) and must continue to terminate at $\{0, 1\}$ (expected revenue $11/4 < 5$).
- **Amended statements**: [`mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious`](Papers/arxiv_2012_07235/Assortment.lean) proves that the prefix trajectory is a valid greedy run whose best iterate is unconditionally optimal over $\mathcal{F}$, and [`mmnlRevenue_greedy_optimal_of_strict_valueConscious`](Papers/arxiv_2012_07235/Assortment.lean) proves terminal optimality under `IsMonotoneOver`.

## Source & Attribution

- **Title**: Fractional 0–1 programming and submodularity (*Fractional 0--1 programming and Submodularity* in TeX source)
- **Authors**: Shaoning Han, Andrés Gómez, and Oleg A. Prokopyev
- **Copyright**: Original paper copyright © 2020 the authors (no separate copyright notice appears in the TeX source; copyright retained by the authors under the CC BY 4.0 license).
- **Source**: `arXiv:2012.07235v1` (publication date `2020-12-13`; staged TeX source `0-1fractional_programming-FINAL.tex`), https://arxiv.org/abs/2012.07235v1
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this formalization are provided "as is" without warranties of any kind (see Section 5 of the CC BY 4.0 legalcode at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2012_07235.lean`, `Papers/arxiv_2012_07235/*.lean`, `Papers/arxiv_2012_07235/README.md`, and the supporting constrained-submodularity module `PaperLib/Optimization/SubmodularityRatio/Constrained.lean`) is an AI-generated adaptation derived from the source preprint. Mathematical definitions, statements, and proofs were translated and formalized in Lean 4, with explicit counterexamples and repaired statements recorded for the statement discrepancies detailed in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable results in the compiled text of `0-1fractional_programming-FINAL.tex` (excluding `%`-comments and uncompiled `\ignore{...}` blocks discarded by `bcol.sty`'s `\newcommand\ignore[1]{}`) are proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external pillar axioms, and zero open-conjecture assumptions. In particular, the cited $1/(1 + \log(r_{\max}/r_{\min}))$ approximation bound of Berbeglia and Joret (2017) for revenue-ordered assortments under the MMNL choice model and the $(1 - e^{-1})$ cardinality-constrained greedy guarantee of Nemhauser, Wolsey, and Fisher (1978) are proved in full inside standard Lean axioms.

Three compiled-source statement discrepancies are documented with compiling Lean counterexamples and proved amended theorems in `## Formalization Notes`.

## Module Overview

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2 | [`Basic.lean`](Papers/arxiv_2012_07235/Basic.lean) | Characteristic vector correspondence, downward-closed feasible families (`polytopeSetFamily`, `cardFamily`, `capacityFamily`), `singleRatio`, `multiRatioObj`, convex-combination ratio comparisons, greedy contraction |
| Section 3 | [`Submodularity.lean`](Papers/arxiv_2012_07235/Submodularity.lean) | Pairwise submodularity certificate (Theorem 1), monotonicity implies submodularity (Proposition 1, Corollary 1), near-monotonicity (Proposition 2, Corollary 2, repaired variants, counterexamples), benchmark (Example 1), homogeneous non-submodularity (Proposition 3) |
| Section 4.1 | [`Assortment.lean`](Papers/arxiv_2012_07235/Assortment.lean) | MNL/MMNL choice & expected revenue, cannibalization corollaries (Corollaries 3–4), dispersion conditions (Proposition 4), Berbeglia–Joret revenue-ordered approximation (Proposition 5), $(1 - e^{-1})$ greedy bound (Proposition 6), value-conscious customers |
| Sections 4.2–4.3 | [`FacilityLocation.lean`](Papers/arxiv_2012_07235/FacilityLocation.lean) | $p$-choice facility location market share & $\delta$-shifted reformulation, cardinality relaxation, uniform & spread sufficiency (Proposition 7), $(1 - e^{-1})$ greedy bound, Lovász extension epigraph cutting planes & submodular ratio decomposition |
| Umbrella export | [`arxiv_2012_07235.lean`](Papers/arxiv_2012_07235/) | Re-exports all four paper modules |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2012_07235
```
