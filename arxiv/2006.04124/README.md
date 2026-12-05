# On the Complexity of Branching Proofs (`arXiv:2006.04124v1`)

Formalization in Lean 4 of Daniel Dadush and Samarth Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`).

## Summary & Scope

Every compiled definition, algorithm, lemma, proposition, theorem, corollary, and proof in `branching-arxiv.tex` (`arXiv:2006.04124v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conditional conjectures, inside `namespace Papers.arxiv_2006_04124`.

Main results formalized:

1. **Small-coefficient recompilation of branching proofs** (Theorem 1.1, Sections 1.4 and 3.3): every branching proof $\mathcal{T}$ of integer infeasibility for a compact convex set $K \subseteq R \mathbb{B}_1^n$ ($n \ge 1, R \ge 1$) can be recompiled into a valid branching proof $\mathcal{T}'$ with $|\mathcal{T}'| \le 9 n |\mathcal{T}|$, all edge labels satisfying $\max\{\|a'_e\|_\infty, |b'_e|\} \le (10 n R)^{(n+2)^2}$, and $\langle \mathcal{T}' \rangle \le 1512 n^3 \log_2(2 n R) |\mathcal{T}|$ (`branchingProof_coef_bound`). Includes the two-dimensional constant-radius example requiring $\|a\|_\infty > M/2$ in any 1-step proof (`thinSegmentFinTwo_oneStep_lower_bound`).
2. **Certified branching proof recompilation for rational polytopes** (Corollary 1.2, Sections 1.4 and 3.4): every branching proof $\mathcal{T}$ for a rational polytope $K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$, bit-size $L = \langle C, d \rangle$) admits a certified branching proof $\mathcal{T}'$ with $|\mathcal{T}'| \le 9 n |\mathcal{T}|$, sparse certificate bit-size $\langle \mathcal{T}' \rangle_{\mathrm{sparse}} \le 230000 n^6 L |\mathcal{T}|$, and explicit dense-encoding bound (`certifiedBranchingProof_polytope_bound`, plus caterpillar-tree dense-encoding lower bound `caterpillar_denseBitSize_lower_bound`).
3. **Cutting-plane simulation of enumerative branching proofs** (Theorem 1.4, Sections 1.4 and 4): every enumerative branching proof $\mathcal{T}$ for a compact convex set $K \subseteq \mathbb{R}^n$ yields a sequence of at most $2|\mathcal{T}| - 1$ Chvátal–Gomory cuts refuting $K$ (`exists_cgCutList_of_enumBranchingTree`), as well as a standard binary branching proof of size at most $4|\mathcal{T}|$ (`EnumBranchingTree.size_toBranchingTree_le`, `EnumBranchingTree.isProofFor_toBranchingTree`).
4. **Quasi-polynomial cutting-plane proofs for Tseitin formulas** (Theorem 1.3, Sections 1.4 and 4.1): for any $n$-vertex finite simple graph $G$ of maximum degree $\Delta$ with odd total vertex parity, the Tseitin LP relaxation admits a Chvátal–Gomory cutting-plane refutation of length at most $2^\Delta (n \Delta)^{6(\lfloor \log_2 n \rfloor + 1)}$ (`tseitin_cp_refutation_upper_bound`).
5. **Exponential branching lower bounds** (Theorem 1.5 and Corollary 1.6, Section 1.4): for every $n \ge 2$, every branching proof of the integer-free SAT polytope $P_n$ has size at least $2^n / n$ (`satPolytope_branching_lower_bound`), and every mixed-integer branching proof of the compact $O(n)$-constraint extended formulation $Q_n \subseteq [0,1]^{2n}$ has size at least $2^n / n$ (`extSatPolytope_mixedBranching_lower_bound`), while $n$ mixed-integer split cuts refute $Q_n$ (`extSatPolytope_inter_splitCuts_eq_empty`). Both $n = 1$ boundary counterexamples are proved (`satPolytope_one_counterexample`, `extSatPolytope_one_counterexample`; see `## Formalization Notes`).

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2006_04124.Defs` | Sections 2, 2.1, 2.2, 2.5 | `realL1Norm`, `intLinfNorm`, `l1Ball`, `supportFun`, `supportFace`, `ratBitSize`, `vecBitSize`, `matBitSize`, `BranchingTree`, `CertifiedBranchingTree`, `EnumBranchingTree`, `cgHalfspace`, `cgCut`, `cgCutList` |
| `Papers.arxiv_2006_04124.DiophantineCore` | Sections 2.3, 3 | `exists_diophantineApprox`, `IsDiophantineApprox`, `RDom`, `RNonDom`, `approxRHS`, `approxRHS_spec`, `rDom_implications`, `approxRHS_neg` |
| `Papers.arxiv_2006_04124.FarkasAndLifting` | Sections 2.4, 2.5, 4 | `polyhedronSet`, `IsGenFarkasCert`, `exists_sparse_isGenFarkasCert`, `exists_isGenFarkasCert_iff`, `exists_perturbedPolyhedron_inter_eq_empty`, `tendsto_supportFace_l1Ball`, `cgHalfspace_lift`, `cgCutList_lift` |
| `Papers.arxiv_2006_04124.DiophantineApprox` | Section 3.1 | `SubSeq`, `flipSubSeq`, `IsValidSubSeq`, `monotoneGammaSubSeq`, `longToShort`, `longToShort_flip`, `isValidSubSeq_longToShort`, `isValidSubSeq_flipSubSeq_longToShort` |
| `Papers.arxiv_2006_04124.LeafTrimming` | Sections 3.2, 3.3 | `subPolyhedron`, `genCGCuts`, `exists_cgCutList_subSeq_eq_empty`, `trimLeafBranchingTree`, `exists_trimLeafBranchingTree` |
| `Papers.arxiv_2006_04124.BranchingRecompilation` | Sections 1.4, 3.3 | `recompileTree`, `branchingProof_coef_bound`, `thinSegmentFinTwo`, `isProofFor_thinSegmentFinTwo_oneStep`, `thinSegmentFinTwo_oneStep_lower_bound` |
| `Papers.arxiv_2006_04124.LPBitSize` | Section 3.4 | `lp_max_ratBitSize_le`, `exists_small_farkas_ray` |
| `Papers.arxiv_2006_04124.CertifiedRecompilation` | Sections 1.4, 3.4 | `CertifiedBranchingTree.isProofFor_toBranchingTree`, `polytope_subset_l1Ball_of_bounded`, `exists_sparse_leaf_farkas`, `certifiedBranchingProof_polytope_bound`, `caterpillar_denseBitSize_lower_bound` |
| `Papers.arxiv_2006_04124.EnumerativeSimulation` | Sections 1.4, 4 | `EnumBranchingTree.toBranchingTree`, `enumToCP`, `enumToCP_spec`, `exists_cgCutList_of_enumBranchingTree`, `iteratedCGClosure_eq_empty_of_enumBranchingTree` |
| `Papers.arxiv_2006_04124.Tseitin` | Sections 1.4, 4.1 | `tseitinPolytope`, `disjoint_tseitinPolytope_intPoints`, `tseitinEnumTree`, `tseitin_cp_refutation_upper_bound` |
| `Papers.arxiv_2006_04124.LowerBounds` | Section 1.4 | `satPolytope`, `mem_satPolytope_iff_l1`, `satPolytope_branching_lower_bound`, `extSatPolytope`, `extSatPolytope_mixedBranching_lower_bound`, `extSatPolytope_inter_splitCuts_eq_empty` |

## Formalization Notes

The notes below record mathematical edge-case discrepancies identified in `branching-arxiv.tex` (`arXiv:2006.04124v1`, Daniel Dadush and Samarth Tiwari, *"On the Complexity of Branching Proofs"*) together with formal counterexamples and adjusted formulations.

### 1. Boundary case $n = 1$ in Theorem 1.5 and Corollary 1.6

- **Location**: `branching-arxiv.tex`, Section 1.4, Theorem 1.5 (lines 878–885) and Corollary 1.6 (lines 925–930).
- **Issue**: Both statements assert a branching-proof size lower bound of $2^n / n$ for the SAT polytope
  $$P_n = \left\{x \in [0, 1]^n : \sum_{i \in S} x_i + \sum_{i \notin S} (1 - x_i) \ge 1 \text{ for all } S \subseteq [n]\right\}$$
  and its extended formulation
  $$Q_n = \left\{(x, y) \in [0, 1]^{2n} : \sum_{i=1}^n y_i \le n/2 - 1,\; \pm(x_i - 1/2) \le y_i\right\}$$
  without explicitly stating $n \ge 2$. When $n = 1$, $P_1 = \{x \in [0, 1] : x_1 \ge 1 \land 1 - x_1 \ge 1\} = \emptyset$ and $Q_1 = \emptyset$ (since $0 \le y_1 \le -1/2$ is infeasible). Consequently, the single-node tree `BranchingTree.leaf` is a valid (mixed-integer) branching proof of size $1 < 2^1 / 1 = 2$.
- **Formal Counterexamples**: `satPolytope_one_counterexample` and `extSatPolytope_one_counterexample` in `Papers/arxiv_2006_04124/LowerBounds.lean`.
- **Formalization**: Requiring `2 ≤ n` ensures $(1/2, \dots, 1/2) \in P_n$ (`halfVec_mem_satPolytope`), and both lower bounds hold verbatim for all $n \ge 2$ (`satPolytope_branching_lower_bound`, `extSatPolytope_mixedBranching_lower_bound`).

### 2. Bit-size of $\{-1, 1\}^n$ and sparse vs. dense leaf Farkas encoding in Section 3.4

- **Location**: `branching-arxiv.tex`, Section 3.4, Proof of Corollary 1.2 (lines 2321 and 2344–2352).
- **Issue (a) — Bit-size of sign vectors**: Line 2321 writes $\langle y \rangle \le 2 n$ for $y \in \{-1, 1\}^n$. Under Definition 2.3 (lines 1046–1058), $\langle r \rangle = 1 + \lceil \log_2(|p| + 1) \rceil + \lceil \log_2(q + 1) \rceil$, which gives $\langle \pm 1 \rangle = 1 + 1 + 1 = 3$ and therefore $\langle y \rangle = n + \sum_{i=1}^n 3 = 4 n$.
  - **Formalization**: Using $\langle y \rangle = 4 n$ gives $R = 2^{4 L + 16 n}$ (`polytope_subset_l1Ball_of_bounded` in `Papers/arxiv_2006_04124/CertifiedRecompilation.lean`), which affects only the constant factor and leaves Corollary 1.2 valid.
- **Issue (b) — Sparse vs. dense leaf Farkas certificate bit-size**: In Definition 2.5 (Certified Branching Proof, lines 1080–1094), each leaf $v$ at depth $m_v$ is labeled by a full vector $\lambda_v \in \mathbb{Q}^{r + m_v}$, whose dense vector bit-size under Definition 2.3 is $\langle \lambda_v \rangle \ge 3(r + m_v)$ because $\langle 0 \rangle = 2$. However, lines 2344–2352 bound the bit-size of $\lambda_{v'}$ by summing only over its $\le n + 1$ nonzero entries ($O(n^5 L)$ per leaf, totaling $O(n^6 L |\mathcal{T}|)$). Under dense encoding, any certified branching tree whose underlying tree is a right-skewed caterpillar of $k$ internal nodes (size $2k + 1$) has leaf-depth sum $k(k + 3)/2$, forcing `2 * denseBitSize ≥ 3 * k * (k + 3)` ($\Omega(|\mathcal{T}|^2)$, independent of $r$ and $L$).
- **Formal Witness & Repair**: `caterpillar_denseBitSize_lower_bound` in `Papers/arxiv_2006_04124/CertifiedRecompilation.lean` exhibits the $\Omega(|\mathcal{T}|^2)$ dense lower bound on `caterpillarTree k`, while `certifiedBranchingProof_polytope_bound` proves both the exact $O(n^6 L |\mathcal{T}|)$ bound under active-entry (`sparseBitSize`) encoding and the explicit dense bound `T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`.

## Source & Attribution

- **Title**: *On the Complexity of Branching Proofs*
- **Author(s)**: Daniel Dadush, Samarth Tiwari
- **Copyright**: Copyright © 2020 Daniel Dadush, Samarth Tiwari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.04124 (`arXiv:2006.04124v1`); arXiv cs.CC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
