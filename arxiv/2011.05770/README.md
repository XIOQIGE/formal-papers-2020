# Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees (`arXiv:2011.05770v1`)

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2011.05770v1`) during formalization. Each item is accompanied by a formal counterexample satisfying the paper's standing assumptions and the corresponding amended statement in [`Errata.lean`](Papers/arxiv_2011_05770/Errata.lean).

### 1. Branching-to-Ball Ratio and Equation `(2.3)` in the Proof of Proposition 2.1

- **Source location**: Section 2, proof of Proposition 2.1 (`main.tex:363–366`).
- **Note**:
  1. Using `(2.1)` (`n_r = (\ell M_r - 1)/(\ell - 1)`), the text states $\lim_{r\to\infty} M_r / n_r = (2\ell - 1)/(2\ell)$. In fact, $M_r / n_r \to (\ell - 1)/\ell$, whereas $(2\ell - 1)/(2\ell)$ is the inverse of $\#(\partial\Lambda_r) / M_r = 2\ell / (2\ell - 1)$.
  2. Equation `(2.3)` gives the limiting second moment under the antipodal pairing $q_0$ as
     $$\frac{2\ell - 1}{\ell} \sum_{m=1}^{\ell} a_m^2 + c \sum_{m \ne n} a_m a_n + \int \lambda^2\, dk(\lambda)$$
     with $c = \lim_{r\to\infty} C_r / n_r \ne 0$. Counting the extra length-2 walks at each boundary vertex $\alpha \in \partial\Lambda_r$ carefully—since one of the $2\ell$ edge labels connects $\alpha$ to the interior of $\Lambda_r$, only the $(\ell - 1)/\ell$ fraction of $\partial\Lambda_r$ (namely $2(\ell - 1) M_{r-1}$ vertices, whose ratio to $n_r$ converges to $2(\ell - 1)^2 / (\ell(2\ell - 1))$) contributes a pair of antipodal links for a fixed generator index $m$—yields the exact finite-$r$ and limiting formula proved in [`AntipodalBC.lean`](Papers/arxiv_2011_05770/AntipodalBC.lean) (`integral_sq_eigenvalueCountingMeasure_invPairing`, `tendsto_integral_sq_eigenvalueCountingMeasure_invPairing`):
     $$\int \lambda^2\, dk(\lambda) + \frac{4(\ell - 1)^2}{\ell (2\ell - 1)} \left(\sum_{m=1}^{\ell} a_m^2 + 2 \sum_{m \ne n} a_m a_n\right).$$
- **Formal verification**:
  - `tendsto_mVal_div_card_ballTree`, `not_tendsto_mVal_div_card_ballTree_paper`, `tendsto_mVal_div_card_ballTree_two` (`Errata.lean`): proves $M_r / n_r \to (\ell - 1)/\ell \ne (2\ell - 1)/(2\ell)$ for all $\ell \ge 2$ (specifically $1/2 \ne 3/4$ for $\ell = 2$).
  - `disproof_eq_2_3_strictly_positive` (`Errata.lean`): for $\ell = 2$, $b = 0$, and $a = (4, 1)$ (strictly positive on every edge, satisfying the standing positivity assumption of Section 1), the tree DOS second moment is $34$ and the true antipodal second-moment limit is $56$, whereas `(2.3)` evaluates to $59.5 + 8c \ne 56$ for every $c \ge 0$. Note that Proposition 2.1 (`prop_2_1` in `AntipodalBC.lean`) remains true whenever $0 < a_m$ on all edges.

### 2. Local Tree-Ball Hypothesis in Step 2 of Theorem 2.2

- **Source location**: Section 2, Theorem 2.2 Step 2 (`main.tex:391, 481`).
- **Note**: Step 2 states that if a pairing $q \in \mathcal{Q}_r$ is not $(m, \alpha)$-bad—defined in `(2.4)` as having no simple closed loop of length at most $2m$ within $\mathcal{G}_q$-distance $m$ of $\alpha$—then the $\mathcal{G}_q$-ball of radius $m$ around $\alpha$ is a truncated degree-$2\ell$ tree centered at $\alpha$ (and the proof explicitly invokes the absence of loops of lengths $1, 2, 3, 4$, even though for $m = 1$ only loops of length $\le 2$ are excluded). In fact, forbidding loops of length $\le 2m$ within distance $m$ does not prevent odd cycles of length $2m + 1$ whose vertices lie at distance $m$ from $\alpha$.
- **Formal verification**:
  - `k5Pairing`, `not_isBad_k5Pairing`, `exists_triangle_in_unit_ball_k5Pairing` (`Errata.lean`): constructs an explicit boundary pairing `k5Pairing : Pairing 2 1` whose cover $\mathcal{G}_q$ is $K_5$ (decomposed into two edge-disjoint Hamiltonian 5-cycles). It has no simple closed loop of length $\le 2$, so `¬ IsBad 2 1 1 1 k5Pairing` holds, yet its $1$-ball around $1$ contains length-$3$ triangles and is not a tree.
  - `isAcyclic_ball_of_no_simpleLoop_le_two_mul_succ` (`Errata.lean`): proves that strengthening the exclusion hypothesis to forbid simple closed loops of length $\le 2m + 1$ within $\mathcal{G}_q$-distance $m$ of $\alpha$ makes every closed reduced path inside the $m$-ball trivial (while `(2.6)` itself, `sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad` in [`RandomBC.lean`](Papers/arxiv_2011_05770/RandomBC.lean), remains true under the original `¬ IsBad` hypothesis).

### 3. $\Lambda_r$-Distance Bound in `(2.10)` (Step 1 of Theorem 2.2)

- **Source location**: Section 2, Theorem 2.2 Step 1 (`main.tex:413, 428`).
- **Note**: In deriving `(2.10)`, the proof states that if a simple closed loop of length $\le 2m$ lies within $\mathcal{G}_q$-distance $m$ of $\alpha$, then its first and last boundary intersections $p, s \in \partial\Lambda_r$ lie at $\Lambda_r$-distance at most $2m$ from $\alpha$ (and from each other), reasoning that they are linked to $\alpha$ inside $\Lambda_r$. However, a shortest path of length $\le m$ in $\mathcal{G}_q$ from $\alpha$ to $p$ or $s$ can traverse boundary pairing edges, allowing $p$ or $s$ to sit at $\Lambda_r$-distance up to $2r$ from $\alpha$ when $\alpha$ itself lies on or near $\partial\Lambda_r$.
- **Formal verification**:
  - `exists_bad_pairing_boundary_cayley_dist_gt` (`Errata.lean`): for any $\ell \ge 2$ and $r \ge 2$, taking $\alpha = e_0^r \in \partial\Lambda_r$, $s = e_0^{-r} \in \partial\Lambda_r$, and $q = q_0$ (`invPairing ℓ r`), there is a simple closed loop $\alpha \to s \to \alpha$ of length $2 \le 2 \cdot 1$ within $\mathcal{G}_q$-distance $1$ of $\alpha$ (so `IsBad ℓ r 1 α q` holds), while the $\Lambda_r$-distance (`cayleyTree` distance) between $\alpha$ and $s$ is $2r > 2$.
  - `forall_dist_le_two_mul_of_isBad` (`Errata.lean`) and `probPairing_isBad_le` ([`RandomBC.lean`](Papers/arxiv_2011_05770/RandomBC.lean)): replacing $\Lambda_r$-distance by $\mathcal{G}_q$-distance bounds the pair distances by $2m$ via the triangle inequality and yields `(2.5)` uniformly via `card_ball_pairingGraph_le`.

### 4. Subgroup Inclusion Direction for Nested Towers in Section 3

- **Source location**: Section 3 (`main.tex:521`).
- **Note**: In characterizing when a sequence of finite covers $\{\mathcal{C}_n\}$ forms a tower ($\mathcal{C}_{n+1}$ covering $\mathcal{C}_n$), the text writes $H_n \subset H_{n+1}$ rather than $H_{n+1} \subset H_n$. Under $H_n \le H_{n+1}$ (`Monotone H`), the intersection $\bigcap_n H_n$ equals $H_0$, which is nontrivial whenever $\ell \ge 1$ and $H_0$ has finite index, so Condition K fails.
- **Formal verification**:
  - `exists_pow_mem_ne_one_of_finiteIndex`, `not_convergesToInfinity_of_monotone_finiteIndex` (`Errata.lean`): proves that for $\ell \ge 1$ and any `Monotone` sequence with $(H_0).\mathrm{FiniteIndex}$, $\bigcap_n H_n = H_0 \ne \{1\}$ and `¬ ConvergesToInfinity H`. Using decreasing towers (`Antitone H`, as in Proposition 3.5 and `cosetCoverIncl`) restores `ConvergesToInfinity H ↔ ⨅ n, H n = ⊥` ([`HomogeneousBC.lean`](Papers/arxiv_2011_05770/HomogeneousBC.lean)).

## Source & Attribution

- **Title**: *Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees*
- **Author(s)**: Nir Avni, Jonathan Breuer, Gil Kalai, Barry Simon
- **Copyright**: Copyright © 2020 Nir Avni, Jonathan Breuer, Gil Kalai, Barry Simon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05770 (`arXiv:2011.05770v1`); arXiv math.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a complete Lean 4 (`v4.36.0`) formalization of all definitions, constructions, propositions, and theorems in Sections 1–3 of `arXiv:2011.05770v1` (submitted 2020-11-11), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. (The brief expository remarks citing external literature or future directions—Bordenave–Collins random degree-$k$ lifts and Sy–Sunada in Section 1, the alternative McKay-based proof sketch for Step 1 in Section 2, and expander/Alon–Boppana extensions in Section 2—are expository commentary outside the formal claims, whereas the Section 3 $\mathcal{H}_2$ free-generators remark is formalized in full.)

The formalization develops:

1. **Covers, Cayley Trees, and Lego Block Representation (Section 1)**: Serre covering graphs over the $\ell$-petal rose (`coverOfPerm`), locally injective morphisms and `PathGroup` injectivity, simple closed loops, exact cardinalities `(2.1)` of tree balls $\Lambda_r$, spheres $\partial\Lambda_r$, and dangling half-edges, bounded self-adjoint scalar and matrix-valued period-1 Jacobi operators, graphical walk-moment expansions `(1.2)`–`(1.6)`, the tree density of states `dosMeasure` `(1.1)`, finite-cover normalized eigenvalue counting measures `eigenvalueCountingMeasure`, and the general lego block unitary equivalence (`legoL2Equiv`) lifting convergence on $\ell$-petal rose covers to arbitrary finite connected leafless graphs (`Examples.lean`).
2. **Antipodal Counterexample and Random Centered Boundary Conditions (Section 2)**:
   - **Proposition 2.1**: Exact finite-$r$ and limiting second moments for the antipodal pairing $q_0$ (`invPairing`), proving strict excess over the tree DOS second moment when all edge weights satisfy $0 < a_m$ (`prop_2_1`), alongside formal disproofs and corrections of the reported $M_r / n_r$ ratio and `(2.3)` excess formula (`Errata.lean`).
   - **Theorem 2.2**: Complete four-step proof of almost-sure weak convergence of normalized eigenvalue counting measures to `dosMeasure` (for both scalar and matrix-valued block Jacobi operators) under the product uniform measure on boundary pairings, using an explicit edge-switching injection bypassing the $\Lambda_r$-distance bound in `(2.10)`.
3. **Homogeneous Boundary Conditions and Congruence Towers (Section 3)**: Condition K (`ConvergesToInfinity`), weak convergence for finite-index normal subgroups (**Theorem 3.1**), embeddings $\mathbb{F}_\ell \hookrightarrow \mathbb{F}_2$ for $\ell > 2$ via $\mathcal{K}_{\ell-1}$ (**Proposition 3.3**) and $\mathcal{H}_2$, Sanov's embedding into $\mathrm{SL}(2, \mathbb{Z})$ (**Proposition 3.4**), the decreasing principal $2^n$-congruence tower (**Proposition 3.5**), and existence of finite-index normal towers converging to infinity with eigenvalue counting measure convergence (**Theorem 3.2**), together with lego transfer corollaries for arbitrary finite leafless graphs.

Four statement/proof discrepancies found in the compiled LaTeX source (`main.tex`) are documented with explicit counterexamples on genuine carriers and sharp amended theorems in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2011_05770/Errata.lean).

## Module Architecture and Section Mapping

| Module | Source Section(s) | Main Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2011_05770/Basic.lean) | Sections 1–2 | `coverOfPerm`, `IsLocallyInjective`, `pathGroupMap`, `injective_pathGroupMap`, `walkEnd`, `walkWord`, `IsSimpleLoop`, `exists_simpleLoop_of_isReduced`, `cayleyTree`, `isTree_cayleyTree`, `M_val`, `ballTree`, `sphereTree`, `Dangling`, `card_dangling`, `card_sphereTree`, `card_ballTree` `(2.1)`, `card_ball_coverOfPerm_le` |
| [`Covers.lean`](Papers/arxiv_2011_05770/Covers.lean) | Sections 1–3 | `Pairing`, `card_pairing`, `pairingPerm`, `pairingGraph`, `pairingGraph_connected`, `flipGen`, `invPairing`, `cosetPerm`, `cosetCover`, `cosetCover_connected`, `card_cosetCover`, `cosetCoverIncl`, `cosetCoverAut`, `cosetCover_transitive` |
| [`Operators.lean`](Papers/arxiv_2011_05770/Operators.lean) | Sections 1–2 | `BlockJacobiParams`, `scalarJacobiParams`, `VecL2`, `blockJacobiOp`, `blockJacobiOp_isSelfAdjoint`, `norm_blockJacobiOp_le`, `inner_blockJacobiOp_pow_single_eq` `(1.2)`–`(1.5)`, `spectralMeasureAt`, `dosMeasure`, `integral_sq_dosMeasure_scalar`, `blockJacobiMatrix`, `eigenvalueCountingMeasure`, `integral_pow_eigenvalueCountingMeasure` `(1.6)`, `tendsto_of_tendsto_moments` |
| [`GraphJacobi.lean`](Papers/arxiv_2011_05770/GraphJacobi.lean) | Section 1 | `IsCovering`, `IsLeafless`, `IsCovering.isLeafless`, `isCovering_coverOfPermHom`, `GraphJacobiParams`, `graphJacobiOp`, `graphJacobiOp_isSelfAdjoint`, `graphSpectralMeasureAt`, `graphJacobiMatrix`, `graphL2EquivEuclideanSpace`, `graphEigenvalueCountingMeasure` |
| [`Lego.lean`](Papers/arxiv_2011_05770/Lego.lean) | Section 1 | `dartStep`, `chordShift`, `legoCover`, `legoCoverProj`, `isCovering_legoCoverProj`, `connected_legoCover`, `isTree_legoCover_cayleyPerm`, `legoBlockParams`, `legoL2Equiv`, `legoL2Equiv_graphJacobiOp`, `graphDOSMeasure`, `graphDOSMeasure_eq_average` `(1.1)`, `graphDOSMeasure_eq_dosMeasure`, `graphEigenvalueCountingMeasure_legoCover`, `tendsto_graphEigenvalueCountingMeasure_of_tendsto_block` |
| [`AntipodalBC.lean`](Papers/arxiv_2011_05770/AntipodalBC.lean) | Section 2 (Proposition 2.1) | `integral_sq_eigenvalueCountingMeasure_invPairing`, `tendsto_integral_sq_eigenvalueCountingMeasure_invPairing`, `prop_2_1` (Proposition 2.1) |
| [`RandomBC.lean`](Papers/arxiv_2011_05770/RandomBC.lean) | Section 2 (Theorem 2.2) | `IsBad` `(2.4)`, `switchPairing`, `probPairing`, `probPairing_isBad_le` `(2.5)`, `sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad` `(2.6)`, `integral_abs_sub_moment_le` `(2.7)`, `pairingSeqMeasure`, `tendsto_moment_ae_pairingSeqMeasure` `(2.8)`, `tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure`, `tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure_scalar` (Theorem 2.2) |
| [`HomogeneousBC.lean`](Papers/arxiv_2011_05770/HomogeneousBC.lean) | Section 3 (Theorems 3.1–3.2, Propositions 3.3–3.5) | `ConvergesToInfinity` (Condition K), `tendsto_eigenvalueCountingMeasure_cosetPerm`, `tendsto_cosetEigenvalueCountingMeasure` (Theorem 3.1), `knGraph`, `knEmbedding`, `exists_injective_freeGroup_two` (Prop 3.3), `h2Graph`, `injective_freeGroup_lift_h2Generators` ($\calH_2$ remark), `sanovHom`, `sanovHom_range_eq`, `exists_injective_freeGroup_SL2Z` (Prop 3.4), `congSubgroup`, `congSubgroup_convergesToInfinity` (Prop 3.5), `exists_tower_normal_finiteIndex_tendsto_dosMeasure` (Theorem 3.2) |
| [`Examples.lean`](Papers/arxiv_2011_05770/Examples.lean) | Sections 1–3 | `tendsto_graphEigenvalueCountingMeasure_ae_pairingSeqMeasure`, `tendsto_graphEigenvalueCountingMeasure_cosetPerm`, `exists_lego_tower_tendsto_graphDOSMeasure`, `isCovering_cosetCoverIncl`, asymmetric non-regular leafless graph `asymGraph` and $2 \times 2$ block Jacobi `sampleBlockParams` benchmarks |
| [`Errata.lean`](Papers/arxiv_2011_05770/Errata.lean) | Sections 2–3 | Counterexamples and amended theorems for `(2.1)`/`(2.3)` (`disproof_eq_2_3_strictly_positive`), Step 2 `m`-ball tree claim (`k5Pairing`, `isAcyclic_ball_of_no_simpleLoop_le_two_mul_succ`), `(2.10)` boundary distance (`exists_bad_pairing_boundary_cayley_dist_gt`), and Section 3 tower monotonicity (`not_convergesToInfinity_of_monotone_finiteIndex`) |

Lean module root: `Papers.arxiv_2011_05770`.
