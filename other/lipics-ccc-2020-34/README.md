# On the Complexity of Branching Proofs

Lean 4 formalization of Daniel Dadush and Samarth Tiwari, **"On the Complexity of Branching Proofs"** (LIPIcs CCC 2020, DOI: [10.4230/LIPIcs.CCC.2020.34](https://doi.org/10.4230/LIPIcs.CCC.2020.34)), built on `Mathlib` and `PaperLib` convex, polyhedral, Chvátal–Gomory, and split-branching carriers inside `namespace Papers.lipics_ccc_2020_34`.

## Source & Attribution

- **Title:** On the Complexity of Branching Proofs
- **Authors:** Daniel Dadush, Samarth Tiwari
- **Venue / Identifier:** 35th Computational Complexity Conference (CCC 2020), LIPIcs, Vol. 169, Article No. 34; DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.34
- **Source URL:** https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.34
- **Copyright:** Original paper copyright (c) the author(s).
- **License:** Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legalcode: https://creativecommons.org/licenses/by/3.0/legalcode).
- **Warranty Disclaimer (CC BY 3.0 §5):** Provided without warranties or representations of any kind.
- **Adaptation Notice:** AI-generated Lean 4 formalization and translation of the mathematical definitions, statements, and proofs; no endorsement by the original authors is implied.

## Modules

- [`Papers.lipics_ccc_2020_34`](Papers/lipics_ccc_2020_34/) — Umbrella re-export module.
- [`Defs`](Papers/lipics_ccc_2020_34/Defs.lean) — Norms, bit-sizes, halfspaces/hyperplanes, support functions, branching / certified / enumerative branching proofs, Diophantine approximation, generalized Farkas certificates, CG cuts, substitution sequences, `pPolytope`, `qPolytope`, and `tseitinPolytope` (Definitions 7–12, 15, 16, 19, 24).
- [`DiophantineFarkas`](Papers/lipics_ccc_2020_34/DiophantineFarkas.lean) — Simultaneous Diophantine approximation (Lemma 13, Remark 14), generalized Farkas duality and perturbation (Lemmas 17–18), and $R$-dominating / $R$-non-dominating trichotomy and flip symmetry (Lemma 22, Remark 23).
- [`CGLifting`](Papers/lipics_ccc_2020_34/CGLifting.lean) — Support function attainment/continuity, maximizing-face convergence (Lemma 21), single and sequential CG-cut lifting (Lemmas 20 and 30), and enumerative-to-CP conversion (Algorithm 3, Claim 31, Theorem 4).
- [`LPBitSize`](Papers/lipics_ccc_2020_34/LPBitSize.lean) — Determinant bit-size bounds and Lemma 28 part 1 (rational LP optimum bit-size bound under `BddAbove`, plus `ℓ₁` circumradius bound for bounded rational polytopes).
- [`FarkasBitSize`](Papers/lipics_ccc_2020_34/FarkasBitSize.lean) — Sparse and dense rational Farkas certificate bit-size bounds (Lemma 28 part 2, Remark 29).
- [`LowerBounds`](Papers/lipics_ccc_2020_34/LowerBounds.lean) — Exponential $2^n / n$ lower bounds for branching and mixed branching proofs on $P_n$ and $Q_n$ (Theorem 5, Corollary 6), plus $n = 1$ boundary counterexamples and $n = 2$ non-vacuity witnesses.
- [`SubstitutionSeq`](Papers/lipics_ccc_2020_34/SubstitutionSeq.lean) — Monotone $\gamma$ normalization (Remark 25) and Algorithm 1 (`LongToShort`) termination, validity, and flip-symmetry (Lemma 26).
- [`LeafTrimming`](Papers/lipics_ccc_2020_34/LeafTrimming.lean) — Affine-dimension-descent leaf trimming via Algorithm 2 (`Generate CG Cuts`) producing $O(n)$ low-weight CG cuts (Theorem 27).
- [`TseitinCP`](Papers/lipics_ccc_2020_34/TseitinCP.lean) — Enumerative branching proof and $2^\Delta (n\Delta)^{O(\log n)}$ cutting-planes refutation for Tseitin formulas (Theorem 3) with a `K₃` non-vacuity witness.
- [`BranchingRecompile`](Papers/lipics_ccc_2020_34/BranchingRecompile.lean) — Full tree recompilation with bounded edge coefficients and bit-size (Theorem 1), certified rational-polytope recompilation in both sparse and dense encodings (Corollary 2), and an unconditional non-vacuity witness on $[1/4, 3/4]^2$.

## Formalization Notes

1. **Boundary case $n = 1$ in Theorem 5 and Corollary 6 (`paper.md` lines 176, 200):**
   In dimension $n = 1$, every $x \in [0, 1]$ fails the $P_1$ inequality $\sum_{i \in S} x_i + \sum_{i \notin S} (1 - x_i) \ge 1$ on $S = \{0\}$ (when $x_0 < 1$) or $S = \emptyset$ (when $x_0 > 0$), and $x_0 = 0, 1$ fail on $S = \{0\}$ and $S = \emptyset$ respectively; thus `pPolytope 1 = ∅` (`Papers.lipics_ccc_2020_34.pPolytope_one_empty`). Likewise, the $Q_1$ constraint $y_0 \le 1/2 - 1 = -1/2$ contradicts $y_0 \ge 0$, so `qPolytope 1 = ∅` (`Papers.lipics_ccc_2020_34.qPolytope_one_empty`). Consequently, the single-leaf tree `SplitBranchTree.leaf` is a valid branching proof of size $1 < 2^1 / 1$ for both $P_1$ and $Q_1$ (`pPolytope_one_counterexample`, `qPolytope_one_counterexample`). Under the sharp condition `2 ≤ n`, both polytopes are nonempty (`pPolytope_nonempty`, `pPolytope_two_nonempty_witness`, `qPolytope_image_fst`) and satisfy the claimed $2^n / n$ lower bounds (`pPolytope_branchingProof_lower_bound`, `qPolytope_mixedBranchingProof_lower_bound`).

2. **Sparse vs. dense Farkas certificate bit-size in Corollary 2 (`paper.md` lines 117, 920–930):**
   In Section 3.4 (`paper.md` line 928), the bit-size analysis of a certified branching tree charges only the nonzero entries of each sparse Carathéodory Farkas certificate $\lambda_{v'} = (\lambda_{v',1}, \lambda_{v',2})$. Under the sparse certificate encoding `bitSizeCertifiedTreeSparse`, `recompile_certified_branching_proof` establishes the unconditional bound `bitSizeCertifiedTreeSparse Tc ≤ 22500 * n ^ 6 * L * T.nodeCount` for every bounded rational polytope (`1 ≤ n`). Under the dense encoding `bitSizeCertifiedTree` (which assigns at least 2 bits to every zero entry across all $r + d$ rows at depth $d$), `recompile_certified_branching_proof` proves `bitSizeCertifiedTree Tc ≤ 23000 * n ^ 6 * L * T.nodeCount + 27 * n * treeDepth T * T.nodeCount`, and `recompile_certified_branching_proof_dense` gives the literal `23027 * n ^ 6 * L * T.nodeCount` bound whenever `treeDepth T ≤ n ^ 5 * L`.

## Claim-by-Claim Fidelity Table

| # / Label | Source (`paper.md:line`) | Formal Declaration | Status | Hypotheses Match | Conclusion Match | Notes / Deviations |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1 | `paper.md:110`, `882` | `recompile_branching_proof` | Verified | Exact (`1 ≤ n`, `1 ≤ R`, compact convex $K \subseteq R \mathbb{B}_1^n$) | Exact explicit constants: `≤ (4n+5)\|T\|`, `≤ (10nR)^((n+2)^2)`, `≤ 950 n^3 (⌊log₂(nR)⌋+1) \|T\|` | Also exports `treeDepth T' ≤ treeDepth T + 2(n+1)` and witness `recompile_nonvacuity` |
| Corollary 2 | `paper.md:117`, `920` | `recompile_certified_branching_proof`, `recompile_certified_branching_proof_dense` | Verified | Exact (`1 ≤ n`, bounded rational polytope); dense literal adds `treeDepth T ≤ n^5 L` | Exact explicit constants: `≤ (4n+5)\|T\|`, sparse `≤ 22500 n^6 L \|T\|`, dense `≤ 23027 n^6 L \|T\|` | See Formalization Note 2 on sparse vs. dense certificate size |
| Theorem 3 | `paper.md:154`, `1072` | `tseitin_enumerative_branching_proof`, `tseitin_cp_upper_bound`, `tseitin_cp_upper_bound_fin` | Verified | Exact (`TseitinInstance V` with odd-parity count) | Exact explicit bound `2^(Δ + 2) * (|V| * Δ + 2)^(2 * Nat.clog 2 |V|)` | Witnessed by `tseitin_nonvacuity` on `K₃` |
| Theorem 4 | `paper.md:168`, `999` | `enumBranching_to_cgCutList` | Verified | Exact (compact convex $K$, enumerative proof $T$) | Exact (`cgCutList K L = ∅` and `L.length ≤ 2 * T.nodeCount - 1`) | Proved via Algorithm 3 / Claim 31 |
| Theorem 5 | `paper.md:176` | `pPolytope_branchingProof_lower_bound` | Verified (sharp repair `2 ≤ n`) | `2 ≤ n` (see Note 1 for `n = 1`) | Exact (`2^n ≤ n * T.leafCount` and `2^n / n ≤ T.nodeCount`) | `pPolytope_one_counterexample` exhibits `n = 1` failure; `pPolytope_two_branchingProof_witness` witnesses `n = 2` |
| Corollary 6 | `paper.md:200` | `qPolytope_mixedBranchingProof_lower_bound`, `qPolytope_inter_splitCuts_empty` | Verified (sharp repair `2 ≤ n`) | `2 ≤ n` (see Note 1 for `n = 1`) | Exact (`2^n / n ≤ T.nodeCount` and `n` split cuts refute $Q_n$) | `qPolytope_one_counterexample` exhibits `n = 1` failure; `qPolytope_two_mixedBranchingProof_witness` witnesses `n = 2`; `qPolytope_isSplitCut` verifies split validity |
| Defs 7–8 | `paper.md:226–229` | `halfspace`, `hyperplane`, `supportFun`, `supportingHyperplane`, `maximizingFace` | Verified | Exact | Exact | Built on `Fin n → ℝ` dot product and `sSup` |
| Def 9 | `paper.md:233–237` | `bitSizeRat`, `bitSizeVec`, `bitSizeMat`, `bitSizeIntVec`, `bitSizeIneq`, `bitSizeBranchingTree`, `bitSizeCertifiedTree`, `bitSizeCertifiedTreeSparse` | Verified | Exact | Exact | Includes both dense and sparse leaf-certificate bit-sizes |
| Defs 10–12 | `paper.md:241–263` | `IsBranchingProof`, `IsMixedBranchingProof`, `CertifiedBranchingTree`, `IsCertifiedBranchingProof`, `EnumerativeBranchingTree`, `IsEnumerativeBranchingProof` | Verified | Exact | Exact | Extends `PaperLib.Optimization.IntegerProgramming.SplitBranchBound` (`Optimization.SplitBranchTree`) |
| Lemma 13 | `paper.md:269` | `simultaneous_diophantine_approx`, `exists_diophantineApprox` | Verified | Exact (`‖a‖_∞ = 1`, `1 ≤ N`) | Exact (`1 ≤ l ≤ N^n`, `‖l a - a'‖_∞ < 1/N`, `‖a'‖_∞ = l`) | Pigeonhole proof in `DiophantineFarkas.lean` |
| Remark 14 & Def 15 | `paper.md:283–284` | `diophantineApprox_zero_coord`, `diophantineApprox_norm_le`, `IsDiophantineApprox` | Verified | Exact | Exact | Zero-coordinate preservation and `1 ≤ ‖a'‖_∞ ≤ N^n` |
| Def 16 & Lemma 17 | `paper.md:292–298` | `IsGenFarkasCert`, `empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert`, `exists_sparse_genFarkasCert` | Verified | Exact (`K` compact convex) | Exact (iff + Carathéodory `≤ n + 1` support) | Uses `Matrix.exists_mulVec_le_iff_not_exists_dual` and Hahn–Banach separation |
| Lemma 18 | `paper.md:312` | `genFarkas_perturbed_empty` | Verified | Exact (`K ∩ P = ∅`, any `ε`) | Exact (`K ∩ P_ε = ∅` or `∃ j, 0 < ε j` and `K ∩ P_{ε-(n+1)ε_j e_j} = ∅`) | Core engine of Algorithm 2 |
| Def 19 & Lemma 20 | `paper.md:338`, `346` | `cgHalfspace`, `cgCut`, `cgCutList`, `cgHalfspace_lift_single` | Verified | Exact (`K` nonempty compact, `h_K(c) ∈ ℤ`) | Exact (`∃ N₀, ∀ i ≥ N₀, cgHalfspace K (a + i•c) ∩ H_K^=(c) = cgHalfspace F a ∩ H_K^=(c)`) | Handles `a = 0` separately; `c = 0` is handled uniformly |
| Lemma 21 | `paper.md:354` | `maximizingFace_tendsto_neighborhood` | Verified | Exact (`K` nonempty compact, `aSeq → aInf`) | Exact (`∀ ε > 0, ∃ N₀, ∀ i ≥ N₀, F_i ⊆ F_∞ + ε • B₁`) | Compactness + `continuous_supportFun` |
| Lemma 22 & Remark 23 | `paper.md:414`, `494` | `diophantine_approx_impl`, `IsRNonDominating`, `IsRDominating`, `isRDominating_impl`, `diophantine_approx_cases`, `diophantine_flip_symmetry` | Verified | Exact | Exact | Captures all cases including `R/N < 1/4` and flip symmetry |
| Def 24 & Remark 25 | `paper.md:504`, `544` | `SubstitutionSeq`, `IsValidSubstitutionSeq`, `isValidSubstitutionSeq_monotoneGamma` | Verified | Exact | Exact | Prefix-min normalization `withMonotoneGamma` |
| Algorithm 1 & Lemma 26 | `paper.md:547`, `570` | `longToShort_valid`, `exists_substitutionSeq_pair` | Verified | Exact (`1 ≤ n`, `1 ≤ R`, `N = 10nR`, `M = (10nR)^(n+2)`) | Exact (termination in `≤ n + 1` steps + dual validity for `(-a, -b-1)`) | Joint construction proving flip-symmetry |
| Algorithm 2 & Theorem 27 | `paper.md:751`, `758` | `exists_cgCutPairs_of_substitutionSeqs`, `exists_cgCutList_of_substitutionSeqs` | Verified | Exact | Exact (`cgCutList (K ∩ P') L = ∅` with `pairs.length ≤ n + 1` pairs of `(a_{j,p}, -a_{j,p})` and `L.length ≤ 2 * (n + 1)` cuts) | Affine-dimension descent measure |
| Lemma 28 & Remark 29 | `paper.md:913`, `918` | `lp_max_bitSize_le`, `rational_polytope_l1Ball_subset`, `farkas_cert_support_bitSize_le`, `farkas_cert_bitSize_le` | Verified | Exact (`1 ≤ n`, nonempty rational polyhedron with bounded objective / feasible Farkas dual) | Exact explicit bit-size bounds (`≤ 2*(n+1)*bitSizeMat + ...`) | Proved via Minkowski–Weyl, affine Farkas duality, Cramer's rule, and Hadamard determinant bound |
| Lemma 30 & Claim 31 (Alg. 3) | `paper.md:938`, `1000`, `1014` | `cgCutList_lift_seq`, `enumBranching_to_cgCutList` | Verified | Exact | Exact (`N ≤ 2\|T\| - 1` and lifting preserves emptiness on `F`) | Inlined inside `CGLifting.lean` |

## Verification

Verified in Lean 4 with `lake build` with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
