# $\lambda$-Core Distance Partitions (`arXiv:2012.04020v2`)

## Formalization Notes

Source: Xandru Mifsud, *$\lambda$--Core Distance Partitions* (`arXiv:2012.04020v2`; published in *Linear Algebra and its Applications*, `doi:10.1016/j.laa.2020.12.012`), `main.tex` (updated 2020-12-22).

### 1. Coalescence Entropy Betweenness in Section 4.2 (`Example`, `main.tex`, lines 362–364)

- **Source location**: Section 4.2 (`Chemical Considerations`), `Example` (Example 4.5 in the compiled numbering), `main.tex`, lines 362–364.
- **Note**: Suppose $H_1$ and $H_2$ are slim graphs on $n_1$ and $n_2$ vertices with $0$-core vertex counts $k_1 = |CV_0(H_1)|$ and $k_2 = |CV_0(H_2)|$, coalesced at non-cut $0$-core vertices $v_1 \in CV_0(H_1)$ and $v_2 \in CV_0(H_2)$ to form $H_1 \circ H_2$. The example establishes that $H_1 \circ H_2$ is a slim graph with $n_1 + n_2 - 1$ vertices and $k_1 + k_2 - 1$ $0$-core vertices, assumes without loss of generality that
  $$\frac{k_1}{n_1} < \frac{k_2 - 1}{n_2 - 1},$$
  correctly deduces the strict mediant inequality
  $$\frac{k_1}{n_1} < \frac{k_1 + k_2 - 1}{n_1 + n_2 - 1} < \frac{k_2}{n_2},$$
  and concludes: *"It follows that $I_0(H_1 \circ H_2)$ is some value between $I_0(H_1)$ and $I_0(H_2)$."*

  Because every slim graph attains the two-block minimum entropy $I_0(H) = h(|CV_0(H)| / |V(H)|)$, where $h(p) = -p \log p - (1 - p) \log(1 - p)$ is the binary entropy function, $h$ is strictly increasing on $[0, 1/2]$ and strictly decreasing on $[1/2, 1]$ with $h(p) = h(1 - p)$. When $\frac{k_1}{n_1} < \frac{1}{2} < \frac{k_2}{n_2}$, the intermediate density $p = \frac{k_1 + k_2 - 1}{n_1 + n_2 - 1}$ can lie strictly closer to $1/2$ than both $\frac{k_1}{n_1}$ and $\frac{k_2}{n_2}$, so $I_0(H_1 \circ H_2)$ strictly exceeds $\max(I_0(H_1), I_0(H_2))$ (and is therefore not between $I_0(H_1)$ and $I_0(H_2)$ in any logarithm base $b > 1$).
- **Lean counterexample**: `Papers.arxiv_2012_04020.coalesce_slimFive_pathThree_counterexample` in `Papers/arxiv_2012_04020/ChemicalCoalescence.lean`.
  - $H_1 = \text{slimFiveGraph} = K_5 - \{0, 1\}$ on `Fin 5` ($n_1 = 5$): connected, singular of nullity $1$ (`Papers.arxiv_2012_04020.nullity_slimFiveGraph`), $CV_0(H_1) = \{0, 1\}$ ($k_1 = 2$, `Papers.arxiv_2012_04020.coreVertices_slimFiveGraph`), slim (`Papers.arxiv_2012_04020.isSlimGraph_slimFiveGraph`), and $v_1 = 0$ is a non-cut $0$-core vertex (`Papers.arxiv_2012_04020.not_cutVertex_slimFiveGraph_zero`).
  - $H_2 = P_3 = \text{pathGraph } 3$ on `Fin 3` ($n_2 = 3$): connected bipartite minimal configuration (`Papers.arxiv_2012_04020.isMinimalConfig_pathGraph_three`), slim (`Papers.arxiv_2012_04020.isSlimGraph_pathGraph_three`), $CV_0(H_2) = \{0, 2\}$ ($k_2 = 2$), and $v_2 = 0$ is a non-cut $0$-core vertex (`Papers.arxiv_2012_04020.not_cutVertex_pathGraph_three_zero`).
  - All standing and local assumptions hold, including $\frac{k_1}{n_1} = \frac{2}{5} < \frac{1}{2} = \frac{k_2 - 1}{n_2 - 1}$ and $\frac{2}{5} < \frac{3}{7} < \frac{2}{3}$, yet
    $$I_0(H_2) = h\!\left(\frac{2}{3}\right) = h\!\left(\frac{1}{3}\right) < I_0(H_1) = h\!\left(\frac{2}{5}\right) < h\!\left(\frac{3}{7}\right) = I_0(H_1 \circ H_2).$$
- **Sharp amended statements**: In `Papers/arxiv_2012_04020/ChemicalCoalescence.lean`, all structural claims of the example are proved unconditionally (`nullity_vertexCoalesce`, `coreVertices_vertexCoalesce`, `ncard_coreVertices_vertexCoalesce`, `isSlimGraph_vertexCoalesce`, `cdpEntropy_vertexCoalesce_eq_lowerBound`, `mediant_lt_coalesce`), and the entropy comparison is formalized in three sharp forms inside `namespace Papers.arxiv_2012_04020`:
  1. `min_cdpEntropy_lt_vertexCoalesce`: unconditionally under $\frac{k_1}{n_1} < \frac{k_1 + k_2 - 1}{n_1 + n_2 - 1} < \frac{k_2}{n_2}$, strict concavity of binary entropy gives $\min(I_0(H_1), I_0(H_2)) < I_0(H_1 \circ H_2)$.
  2. `cdpEntropy_vertexCoalesce_between_of_le_half`: if additionally $\frac{k_2}{n_2} \le \frac{1}{2}$, then $I_0(H_1) < I_0(H_1 \circ H_2) < I_0(H_2)$.
  3. `cdpEntropy_vertexCoalesce_between_of_half_le`: if additionally $\frac{1}{2} \le \frac{k_1}{n_1}$, then $I_0(H_2) < I_0(H_1 \circ H_2) < I_0(H_1)$.

## Source & Attribution

- **Title**: *λ–Core distance partitions*
- **Author(s)**: Xandru Mifsud (University of Malta)
- **Copyright**: Copyright © 2021 Xandru Mifsud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04020v2 (`arXiv:2012.04020v2`, staged from `main.tex`, updated 2020-12-22); DOI: https://doi.org/10.1016/j.laa.2020.12.012; published in *Linear Algebra and its Applications* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory provides a formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all four sections of `arXiv:2012.04020v2`, including every definition, proposition, theorem, corollary, remark, worked example, and application in the compiled TeX source. No `megatheorem` axioms, open-conjecture hypotheses, or unproved external assumptions are used. All declarations live strictly inside `namespace Papers.arxiv_2012_04020` (exported via `Papers/arxiv_2012_04020.lean`).

Graphs are modeled on `SimpleGraph V` over finite vertex types `[Fintype V]`, matrices on `Matrix V V ℝ`, partitions on `Finpartition (Finset.univ : Finset V)`, discrete probability schemes on `PMF`, Shannon entropy on `Real.negMulLog` / `Real.binEntropy` / `Real.logb` (and `InformationTheory.pmfShannonEntropyReal`), and single-vertex graph coalescence via quotient gluing `SimpleGraph.glue`.

## Module Structure

| Module | Paper Sections | Mathematical Contents |
|:--- |:--- |:--- |
| `CoreDistance.lean` | §1.1, §2 | Real symmetric eigenspace–root multiplicity identity; universal adjacency matrix $\mathbf{U} = \gamma_A \mathbf{A} + \gamma_D \mathbf{D} + \gamma_I \mathbf{I} + \gamma_J \mathbf{J}$; $\lambda$-core and $\lambda$-core-forbidden vertices ($CV_\lambda$, $CFV_\lambda$); $\lambda$-core distance $d_\lambda$, maximum $D_\lambda \le \mathrm{diam}(G)$, layers $V_{\lambda, i}$, equivalence relation, and $\lambda$-CDP `cdpFinpartition` (Eq. (2.1), Proposition 2.1, Remark 2.2). |
| `OrbitStructure.lean` | §2.1 | Commutation of permutation matrices $\mathbf{P}_\sigma$ ($\sigma \in \mathrm{Aut}(G)$) with $\mathbf{A}, \mathbf{D}, \mathbf{I}, \mathbf{J}, \mathbf{U}$; orbital partition $\Pi$; vertex-transitive core theorem (Proposition 2.3); orbit invariance of $CV_\lambda$ (Proposition 2.4, Remark 2.5); orbit decomposition of every $\lambda$-CDP layer $V_{\lambda, i}$ (Theorem 2.6). |
| `EquitableReconstruction.lean` | §2.2 | Partition constructibility (Problem 2.7) as refinement in `Finpartition`; characteristic and divisor matrices ($\mathbf{U}\mathbf{C} = \mathbf{C}\mathbf{B}$); eigenvector lifting (Remark 2.8); characteristic polynomial divisibility $\chi_{\mathbf{B}} \mid \chi_{\mathbf{U}}$ (Theorem 2.9); active-block inclusion in $CV_\mu$, equality when $m_{\mathbf{U}}(\mu) = m_{\mathbf{B}}(\mu)$, recursive layer indices $X_B^d$, and $\mu$-CDP reconstruction (Remark 2.10, Theorem 2.11). |
| `EntropyBounds.lean` | §3.1–§3.3 | Finite probability scheme and Shannon entropy $I_\lambda$ (natural log and general base $b > 1$); weighted mean $W_\lambda$; log-sum inequality with proportionality equality condition (Theorem 3.2); refinement, constructibility, and equitable-partition bounds $I_\lambda \le I_\mu + W_\mu(\{\log k_i\})$; sharp minimum–maximum bounds on $I_\lambda$ (Proposition 3.6); attainment characterizations ($D_\lambda = 1$ / $2$ blocks vs. $D_\lambda = n - k$ / $n - k + 1$ blocks) and maximization of the lower bound at $k = n / 2$ (Remark 3.7, Figure 2). |
| `WorkedExample.lean` | Fig. 1, §2.1, §2.2.1, §3.2 | Complete verification of the 12-vertex cubic graph $G$ (Figure 1, §2.2.1): $3$-regularity, connectedness, exact $6$-block orbital partition $\Pi$, $1$-CDP, $3 \times 3$ divisor matrix $\mathbf{B}$ with spectrum $\{3, 2, -1\}$, multiplicity $m_{\mathbf{A}}(2) = 1 = m_{\mathbf{B}}(2)$, reconstruction of the $2$-CDP from the $1$-CDP, and exact entropy comparison $I_1 \le I_2 + W_2(\log 2, \log 1)$. |
| `SingularGraphs.lean` | §4.1 | Nullity $\eta(G)$, singular graphs, Sciriha minimal configurations (including connectedness and slimness), slim graphs and minimum-entropy characterization (Proposition 4.3), and bipartite minimal configurations (including independence of $CV_0$). |
| `ChemicalCoalescence.lean` | §4.2 | Hückel Hamiltonians $\mathbf{H}(\alpha, \beta) = \alpha \mathbf{I} + \beta \mathbf{A}$, core-vertex deletion nullity drop, single-vertex coalescence $H_1 \circ H_2$ (nullity $\eta(H_1) + \eta(H_2) - 1$, $0$-core preservation, slimness), mediant inequality, counterexample to unrestricted entropy betweenness, and sharp amended bounds. |

## Theorem and Declaration Map

All declarations below are inside `namespace Papers.arxiv_2012_04020`:

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2012_04020` |
|:--- |:--- |
| §1.1 Universal adjacency matrix $\mathbf{U}$, $CV_\lambda$, $CFV_\lambda$, $\eta(G)$ | `univAdjMatrix`, `IsCoreVertex`, `coreVertices`, `coreForbiddenVertices`, `nullity` |
| §2 Eq. (2.1), $D_\lambda \le \mathrm{diam}(G)$, $V_{\lambda, 0} = CV_\lambda$ | `coreDist`, `maxCoreDist`, `maxCoreDist_le_diam`, `coreDistLayer_zero_eq` |
| §2 Proposition 2.1 & Remark 2.2 | `cdpFinpartition`, `mem_cdpFinpartition_parts_iff`, `card_cdpFinpartition_parts`, `coreDistSetoid` |
| §2.1 Proposition 2.3 | `IsVertexTransitive.coreVertices_adj_eq_univ`, `IsVertexTransitive.coreVertices_eq_univ` |
| §2.1 Proposition 2.4 & Remark 2.5 | `orbsCoreVert`, `exists_orbitParts_coreVertices` |
| §2.1 Theorem 2.6 | `orbitFinpartition_le_cdpFinpartition`, `decompThm`, `decompThm_finset` |
| §2.2 Problem 2.7 (Constructibility) | `IsConstructibleFrom`, `isConstructibleFrom_iff_le` |
| §2.2 Remark 2.8 (Equitable eigenvector lifting) | `isCoreVertex_of_mul_partitionCharMatrix_eq` |
| §2.2 Theorem 2.9 | `charpoly_dvd_univAdjMatrix_of_finpartition_eq`, `charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq` |
| §2.2 Remark 2.10 & Theorem 2.11 | `eqCVThm_subset`, `eqCVThm_eq_coreVertices`, `eqCVThm_layer_eq`, `eqCVThm_reconstruct`, `eqCVThm` |
| §2.2.1 Worked Example (Fig. 1) | `cubicExampleGraph`, `orbitFinpartition_parts_cubicExampleGraph`, `mul_cdpCharMatrix_cubicExampleGraph_one`, `isConstructibleFrom_cdp_cubicExampleGraph_two` |
| §3.1 Theorem 3.1 ($I_\lambda$ probability scheme & entropy) | `cdpPMF`, `cdpEntropy`, `cdpEntropyBase`, `cdpEntropy_eq_pmfShannonEntropyReal` |
| §3.2 Theorem 3.2 (Log-sum inequality) | `logSumInequality`, `logSumInequality_eq_iff_const`, `logSumInequalityBase` |
| §3.2 Propositions 3.3, 3.4 & Corollary 3.5 | `entropy_le_cdpEntropy_add_cdpWeightedMean`, `cdpEntropy_le_of_isConstructibleFrom`, `cdpEntropy_le_of_equitable`, `cdpEntropy_cubicExampleGraph_one_le_two_add_weightedMean` |
| §3.3 Proposition 3.6 & Remark 3.7 | `minmaxBdds`, `minmaxBdds_unshifted`, `cdpEntropy_eq_lowerBound_iff_card_parts_eq_two`, `cdpEntropy_eq_upperBound_iff_card_parts_eq`, `cdpEntropyLowerBound_le_half` |
| §4.1 Definitions 4.1, 4.2 & Propositions 4.3, 4.4 | `IsMinimalConfig`, `IsMinimalConfig.connected`, `IsSlimGraph`, `isSlimGraph_iff_cdpEntropy_eq_lowerBound`, `IsMinimalConfig.cdpEntropy_eq_lowerBound`, `IsMinimalConfig.cdpEntropyBase_eq_lowerBound`, `IsMinimalConfig.isIndepSet_coreVertices_of_colorable` |
| §4.2 Hückel Hamiltonian & Example 4.5 (coalescence) | `huckelMatrix`, `cdpEntropy_huckelMatrix_eq`, `vertexCoalesce`, `nullity_vertexCoalesce`, `isSlimGraph_vertexCoalesce`, `mediant_lt_coalesce`, `min_cdpEntropy_lt_vertexCoalesce`, `cdpEntropy_vertexCoalesce_between_of_le_half`, `cdpEntropy_vertexCoalesce_between_of_half_le` |
