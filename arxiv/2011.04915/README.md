# Correlation Decay and the Absence of Zeros Property of Partition Functions (`arXiv:2011.04915`)

Lean 4 (`v4.36.0`) formalization of David Gamarnik, *"Correlation decay and the absence of zeros property of partition functions"* (`arXiv:2011.04915`, *Random Structures & Algorithms*, 2022). All definitions, lemmas, theorems, corollaries, concrete model realizations, non-vacuity witnesses, and formalization notes disproofs/repairs are proved under **standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

The items below document mathematical statement and algebraic discrepancies observed in the compiled source `main.tex` (`arXiv:2011.04915`), together with compiling Lean counterexamples and amended formulations in `Papers.arxiv_2011_04915` under standard Lean axioms.

### 1. Edge-Pinning on Isolated Vertices (`eq:ASsigma`, `eq:marginal-ratio-part-f`, lines 530–550)

* **Source statement**: `main.tex:531-549` defines reduced decorations $\mathcal{A}_{S,\sigma}$ solely by modifying edge matrices $A^{S,\sigma;(u,v)}_{i,j} = A^{(u,v)}_{i,j} \mathbf{1}(i = \sigma(u))$ for edges incident to $S$ while keeping $a^{S,\sigma;u} = a^u$ unchanged, and asserts $\mu(G, S, \sigma) = Z(G_{S,\sigma}) / Z(G)$ and $\mu(G, S, \sigma \mid T, \tau) = Z(G_{S \cup T, \sigma \cup \tau}) / Z(G_{T,\tau})$.
* **Issue**: Whenever $S$ contains an isolated vertex $u \in V$, $u$ is incident to no edges of $E(G)$, so edge-pinning leaves all weights of colorings $\phi$ with $\phi(u) \neq \sigma(u)$ unchanged.
* **Lean counterexample**: `DecoratedGraph.edgePin_partitionFun_div_ne_marginalProb` (`GibbsPinning.lean`) exhibits the edgeless $1$-vertex graph with $K = 2$ and unit node weights ($Z(G) = 2 > 0$, $S = V$, $\sigma \equiv 0$), where `Z(G.edgePin S σ) / Z(G) = 1 ≠ 1 / 2 = G.marginalProb S σ`.
* **Formalization**: Require non-isolation of all vertices in $S$ (and $T$) for `edgePin` (`DecoratedGraph.marginalProb_eq_div_edgePin`, `DecoratedGraph.condMarginalProb_eq_div_edgePin`), factor isolated target vertices into unconditional marginals (`DecoratedGraph.condMarginalProb_eq_marginalProb_mul_nonIsolated`), and provide unconditional node-pinning `DecoratedGraph.nodePin` (`DecoratedGraph.marginalProb_eq_div_nodePin`).

### 2. Ising Model Node Weights (`subsection:examples`, lines 613–624)

* **Source statement**: `main.tex:614-621` states that $K = 2$ with $a^u = (1, e^h)$ and $A^{(u,v)} = \begin{pmatrix} e^\beta & e^{-\beta} \\ e^{-\beta} & e^\beta \end{pmatrix}$ yields the spin partition function $\sum_{\sigma : V \to \{-1, 1\}} \exp(h \sum_u \sigma_u + \beta \sum_{uv \in E} \sigma_u \sigma_v)$.
* **Issue**: Under the transformation $\phi \mapsto 2\phi - 3 \in \{-1, 1\}$, $\phi(u) = 1$ must receive node factor $e^{-h}$ rather than $1$.
* **Lean counterexample**: `DecoratedGraph.isingPaperDecorated_partitionFun_ne_isingPartition` (`ConcreteModels.lean`) proves that for every $h > 0$ and $\beta \in \mathbb{R}$ on the $1$-vertex graph, `isingPaperDecorated` yields $1 + e^h \neq e^{-h} + e^h$.
* **Formalization**: Setting $a^u = (e^{-h}, e^h)$ in `DecoratedGraph.isingDecorated` matches `ProbabilityTheory.isingPartition` identically (`DecoratedGraph.partitionFun_isingDecorated`).

### 3. List-Coloring Type II Display (Interpolation method, lines 700–716)

* **Source statement**: For list-coloring under $A^{(u,v)}(z) = J + (A^{(u,v)} - J) z$, `main.tex:713` writes $Z(G(z)) = \sum_{\phi : V \to [K]} z^{e(\phi)}$, where $e(\phi)$ is described as the number of color violations (nodes with $\phi(u) \notin C(u)$ plus monochromatic edges).
* **Issue**: With `a^u(z) = a^u` fixed and `A^{(u,v)}(z) = J + (A^{(u,v)} - J) z`, each monochromatic edge contributes $(1 - z)$ rather than $z$, and node list violations contribute $0$ via $a^u_{\phi(u)}$ (whereas at $z = 0$ the source expression $\sum_\phi 0^{e(\phi)}$ counts proper $K$-colorings rather than $L(G)$).
* **Lean counterexample**: `DecoratedGraph.eval_zero_nodeListColoringDecorated_ne_paperRaw` (`TypeIIPolynomial.lean`) verifies on $K_2$ with $K = 2$ and full lists at $z = 0$ that $\sum_\phi 0^{e(\phi)} = 2 \neq 4 = L(K_2)$.
* **Formalization**: `DecoratedGraph.eval_typeIIPartitionPoly_nodeListColoringDecorated` establishes the exact identity $Z(G(z)) = \sum_{\phi \in \prod_u C(u)} (1 - z)^{e_E(\phi)}$.

### 4. Boundary Pseudo-Independence (`theorem:main-result`, lines 855–866, 1208–1263, 1462–1468)

* **Source statement**: `main.tex:855-862` states $\nu(G, S, \sigma, z, (1/2) R \mid \partial B(S, R), \tau) = \nu(G, S, \sigma, z, R)$ (and prose at `main.tex:864-866` describes order $R/2$ for Type II and $R$ for Type I). Section 5 additionally states $R \ge m$ for Type I (`main.tex:1249`) without noting forced-in neighborhood deletion or boundary feasibility, and leaves Type I pinned interpolation implicit (`main.tex:589`, `654`).
* **Issues and Lean counterexamples**:
  1. *Mismatched truncation order*: Comparing order $R / 2$ on the conditional side against order $R$ on the unconditional side fails on $K_2$ at $R = 2, S = \{0\}, \sigma \equiv 0, z = 1$, even when $\partial B(S, 2) = \emptyset$: `DecoratedGraph.typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_mismatched_order` (`TypeIIPseudoMarginal.lean`, $e^{-1/4} \neq e^{-13/32}$) and `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_mismatched_order` (`TypeIPseudoMarginal.lean`, $e^{-1} \neq e^{1/2}$).
  2. *Type II radius factor sharpness ($2 m \le R$)*: `DecoratedGraph.typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_radius_one_order_one` (`TypeIIPseudoMarginal.lean`) disproves $m = 1, R = 1$ on $K_2$ proper $2$-coloring ($1 \neq e^{-1/4}$), showing $2 m \le R$ is sharp.
  3. *Type I pinned polynomial at $z = 0$*: Substituting $\lambda z$ for $\lambda$ on vertices forced into the independent set ($\sigma(u) = 1$) gives a factor $(\lambda z)^{|\sigma^{-1}(1)|}$ vanishing at $z = 0$ (`DecoratedGraph.eval_zero_naiveTypeIPinnedPoly_eq_zero`, `TypeIPolynomial.lean`).
  4. *Type I deletion radius shift ($m + 2 \le R$ vs. $m \le R$ or $2 m \le R$)*: Forcing $\sigma(u) = 1$ and $\tau(v) = 1$ deletes closed $1$-balls $B(S, 1)$ and $B(\partial B(S, R), 1)$ rather than just $S$ and $\partial B(S, R)$, so connected induced subgraphs on $\le m$ vertices can intersect both balls whenever $m + 2 > R$. On $P_4$ at $R = 2, m = 1, \lambda = 1$ (where $m \le R$ and $2 m \le R$ hold and all three pinnings are feasible), `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_radius_two_order_one` (`TypeIPseudoMarginal.lean`) gives $e^{-1} \neq e^{-2}$.
  5. *Infeasible boundary coloring $\tau$ in Type I*: When $\tau^{-1}(1)$ is not independent in $G$, $\partial B(S, R)$ cannot extend to an independent set, making the conditional pseudo-marginal $0$ while the unconditional one is positive; witnessed on $C_5$ at $R = 2, m = 0$ in `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_infeasible_boundary` (`TypeIPseudoMarginal.lean`).
* **Repairs**: Use the same truncation order $m$ on both sides, require $L(G) \neq 0$ and $2 m \le R$ for Type II (`DecoratedGraph.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal`), factor out $\lambda^{|\sigma^{-1}(1)|}$ in `typeIPinnedPoly` before substituting $\lambda \mapsto \lambda z$, and require $m + 2 \le R$ together with independence of $\tau^{-1}(1)$ for Type I (`DecoratedGraph.typeICondPseudoMarginal_eq_typeIPseudoMarginal`).

### 5. Asymptotic SSM Corollary (`coro:Main-corollary`, lines 873–889, 928–969)

* **Source statement**: `main.tex:873-889` assumes only $Z(G_n) \neq 0$ and the log-Taylor approximation (`T_m-approx-II`) for every sequence $(\Lambda_n, \eta_n)$, and `main.tex:966` bounds $\frac{1+\varepsilon}{1-\varepsilon} - \frac{1-\varepsilon}{1+\varepsilon}$ by $\frac{2\varepsilon}{1-\varepsilon^2}$.
* **Issues and Lean counterexamples**:
  1. *Unrestricted pinning vs. infeasible pinnings*: `T_m-approx-II` cannot hold for every $(\Lambda_n, \eta_n)$ on models admitting zero-weight pinnings (such as proper colorings or hard-core), because $Z(G_{\Lambda,\eta}) = 0 < \exp(T_m(G_{\Lambda,\eta}, 1))$ for every $m \ge 0$ and $\varepsilon > 0$; witnessed on $K_2$ in `coro_approx_unrestricted_false_properColoring` and `coro_approx_unrestricted_false_hardCore` (`TypeIISpatialMixing.lean`).
  2. *Individual feasibility vs. joint feasibility in Type II*: Restricting `T_m-approx-II` merely to individually feasible pinnings does not guarantee joint feasibility of $(\Lambda \cup S \cup \partial B(S, R), \eta \cup \sigma \cup \tau)$ across arbitrary distances $R$. On proper $2$-coloring of $P_{R+2}$ for any $R \ge 1$ (and concretely on $P_3$ at $R = 2$), `σ ≡ 0` on $S = \{0\}$ and `τ ≡ (R + 1) mod 2` on $\partial B(S, R) = \{R\}$ are individually feasible ($\tau \in \mathrm{feasibleBoundarySet}(G, S, R)$) while $Z(G_{S \cup T, \sigma \cup \tau}) = 0$ and $\rho_R(G, \{0\}) = 1$ (`typeII_individual_feasible_not_jointFeasible`, `typeII_individual_feasible_not_jointFeasible_pathGraph_three`, `TypeIISpatialMixing.lean`).
  3. *Factor-$2$ algebraic bound in proof*: For all $0 < \varepsilon < 1$, $\frac{1+\varepsilon}{1-\varepsilon} - \frac{1-\varepsilon}{1+\varepsilon} = \frac{4\varepsilon}{1-\varepsilon^2} > \frac{2\varepsilon}{1-\varepsilon^2}$ (`coro_ratio_diff_gt_two_mul`, `TypeIISpatialMixing.lean`, giving $8/3 > 4/3$ at $\varepsilon = 1/2$).
* **Repairs**: Restrict Type I (`exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox` in `SpatialMixing.lean`) to independent forced-in sets (where joint independence at distance $m + 2 \le R$ follows automatically), and state Type II (`exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible` and `exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted` in `TypeIISpatialMixing.lean`) either with explicit joint feasibility `hJoint` or for soft-interaction models where every pinning is positive, using the exact constant $4\varepsilon / (1 - \varepsilon^2)$.

### 6. Girard's Formula, Log-Derivatives, and Taylor Polynomial (`eq:roots-in-c`, `eq:f-in-roots`, `eq:T-taylor`, lines 985–1005)

* **Source statement**: `main.tex:985-1004` places an extra $(-1)^k$ factor in Girard's formula (`eq:roots-in-c`), gives $f^{(k)}(0) = k! (-1)^k \mathrm{Roots}(p, k)$ (`eq:f-in-roots`), and gives $T_m(p, z) = \sum_{k=0}^m z^k (-1)^k \mathrm{Roots}(p, k)$ (`eq:T-taylor`).
* **Issues and Lean counterexamples**:
  1. `rawGirardFormula_ne_recipRootSum` (`RootPowerSums.lean`) witnesses on $p(z) = 1 - z$ at $k = 1$ that the extra $(-1)^k$ factor produces $-1 \neq +1 = \mathrm{Roots}(p, 1)$.
  2. `iteratedDeriv_polyAnalyticLog_zero_ne_paperFormula` (`LogTaylorBounds.lean`) witnesses on $p(z) = 1 + z / 2$ at $k = 2$ that $f''(0) = -1 / 4 \neq 1 / 2 = 2! (-1)^2 \mathrm{Roots}(p, 2)$ (and $f(0) = \log p(0)$ rather than $\mathrm{Roots}(p, 0) = \deg p$).
  3. `paperRawTaylor_ne_log_eval` (`LogTaylorBounds.lean`) witnesses on $p(z) = 1 + z / 2$ (zero-free on $|z| \le 3 / 2$) that $\exp$ of the raw `eq:T-taylor` sum at $z = 1$ strictly exceeds $(1 + 1 / 2) p(1)$ for every $m \ge 1$.
* **Repairs**: Drop the extra $(-1)^k$ in Girard's formula (`recipRootSum_eq_girard`), use $f^{(k)}(0) = -(k - 1)! \mathrm{Roots}(p, k)$ for $k \ge 1$ (`iteratedDeriv_polyAnalyticLog_zero`), and define $T_m(p, z) = \log p(0) - \sum_{k=1}^m \frac{\mathrm{Roots}(p, k)}{k} z^k$ (`truncLogTaylor`, `realTruncLogTaylor`).

### 7. Type II Spanning-Edge Series (`lemma:Z-power-series`, lines 1289–1341)

* **Source statement**: `main.tex:1291, 1309` writes $\bar{Z}(G(z)) = \sum_{0 \le i \le |V|} z^i \sum_{H \in \mathcal{G}_{i,\mathrm{edge}}} Z_i(H) \mathrm{Ind}(H, \bar{G})$, while defining $Z_i(H)$ in terms of renormalized $\bar{a}^{H,u}, \bar{A}^{H,(u,v)}$ rather than $H$'s own weights.
* **Issues and Lean counterexamples**:
  1. *Degree upper limit $|E(G)|$ vs. $|V(G)|$*: The interpolating polynomial $\bar{Z}(G(z))$ has degree up to $|E(G)|$, not $|V(G)|$. On $K_4$ ($|V| = 4 < 6 = |E|$) with proper $2$-coloring, `DecoratedGraph.coeff_typeIIBarPoly_completeGraph_four_six_ne_zero` (`TypeIIConnectedExpansion.lean`) proves $\mathrm{coeff}_6(\bar{Z}(K_4(z))) \neq 0$.
  2. *Double-bar inside $Z_i(H)$*: Because $\mathrm{Ind}(H, \bar{G})$ already counts subgraphs of $\bar{G}$, re-applying the bar operation inside $Z_i(H)$ subtracts $1$ from $\bar{A}$ a second time; `DecoratedGraph.doubleBarSpanEdgeSum_ne_coeff_typeIIBarPoly` (`TypeIIConnectedExpansion.lean`) witnesses $-3/2 \neq -1/2 = \mathrm{coeff}_1(\bar{Z}(K_2(z)))$ on $K_2$.
  3. *Product-over-coloring index typo*: Lines `1291`, `1325`, `1328`, `1332` print $a^u_i$ in place of $a^u_{\phi(u)}$.
* **Formalization**: Sum $0 \le i \le |E(G)|$ and evaluate `spanEdgeSum i H` directly on $H$ (`DecoratedGraph.typeIIBarPoly_eq_sum_finsum`, `DecoratedGraph.coeff_typeIIBarPoly`).

## Source & Attribution

- **Title**: *Correlation decay and the absence of zeros property of partition functions*
- **Author(s)**: David Gamarnik
- **Copyright**: Copyright © 2022 David Gamarnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.04915 (`arXiv:2011.04915`); DOI: https://doi.org/10.1002/rsa.21083; Random Structures & Algorithms
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every formalizable definition, lemma, theorem, corollary, concrete statistical-mechanics example, and proof in `main.tex` is formalized in `namespace Papers.arxiv_2011_04915`:

1. **Graph homomorphism models & self-reducibility (`DecoratedGraph`, `GibbsPinning`, `ConcreteModels`)**:
   - Set metric neighborhoods $B(S, R)$ and spheres $\partial B(S, R)$, together with shell separation lemmas (`disjoint_of_connected_induce_le_radius`, `disjoint_setMetricBall_one_of_connected_induce`).
   - Decorated graphs $(V, E, \mathcal{A})$, partition functions $Z(G)$ with disjoint-union factorization (`partitionFun_sum`, `partitionFun_sigma`), Gibbs marginals $\mu(G, S, \sigma)$ and conditional marginals $\mu(G, S, \sigma \mid T, \tau)$.
   - Both node-pinning (`nodePin`) and non-isolated edge-pinning (`edgePin`) self-reducibility identities, plus direct bridges from `hardCoreDecorated`, `properColoringDecorated`, `nodeListColoringDecorated`, `listColoringDecorated`, and `isingDecorated` to upstream `SimpleGraph.indepSetCount`, `SimpleGraph.independencePolynomial`, `SimpleGraph.hardCorePartition`, and `ProbabilityTheory.isingPartition`.
2. **Analytic log-polynomials & Barvinok zero-free disk bounds (`RootPowerSums`, `LogTaylorBounds`)**:
   - Reciprocal root power sums $\mathrm{Roots}(p, k)$, Vieta's formula, Newton's recurrence, and Girard's explicit multinomial formula (`recipRootSum_eq_girard`, `realRecipRootSum_eq_girard`).
   - Canonical analytic logarithm near $z = 0$ (`polyAnalyticLog`), origin derivative identity $f^{(k)}(0) = -(k - 1)! \mathrm{Roots}(p, k)$, truncated log-Taylor polynomial $T_m(p, z)$, and multiplicative $(1 \pm \varepsilon)$ approximation guarantees on zero-free disks $|z| \le R_0$ ($R_0 > 1$) (`exp_realTruncLogTaylor_one_bounds`).
3. **Connected subgraph expansions (`GraphIsomorphism`, `DecoratedGraphClass`, `InducedCounting`, `TypeIPolynomial`, `TypeIIPolynomial`, `TypeIIConnectedExpansion`)**:
   - Quotient isomorphism classes `DecoratedGraphClass`, class families ($\mathcal{G}_i, \bar{\mathcal{G}}_i, \mathcal{G}_{i,\mathrm{conn}}, \bar{\mathcal{G}}_{i,\mathrm{conn}}, \mathcal{G}_{i,\mathrm{edge}}$), and Lemma 4.1 (`prod_indCount_eq_finsum`, `prod_finsum_mul_indCount_eq_finsum`).
   - Type I interpolating partition and pinned polynomials, Lemma 5.1 (`typeIRootBeta_eq_zero_of_not_isConnected`), and connected expansion of $T_m(Z(G(\cdot)), z)$.
   - Type II edge-interpolating partition polynomials, repaired list-coloring specialization $\sum_{\phi} (1 - z)^{e_E(\phi)}$, bar normalization $\bar{G}$, spanning-edge power series (Lemma 5.2, `typeIIBarPoly_eq_sum_finsum`), and Lemma 5.3 (`typeIIRootBeta_eq_zero_of_not_isConnected`).
4. **Boundary pseudo-independence & Strong Spatial Mixing (`TypeIPseudoMarginal`, `TypeIIPseudoMarginal`, `SpatialMixing`, `TypeIISpatialMixing`)**:
   - Theorem 3.1 (Type I) for $m + 2 \le R$ (`typeICondPseudoMarginal_eq_typeIPseudoMarginal`) and Type II for $2 m \le R$ (`typeIICondPseudoMarginal_eq_typeIIPseudoMarginal`), including non-degenerate $P_5$ and $P_3$ instantiations and sharpness witnesses.
   - Section 1 clique-union converse counterexample (`cliqueUnionGraph_not_zeroFree_and_exhibitsSSM`) showing that uniform SSM does not imply unit-disk zero-freeness on $d$-regular graphs for $d \ge 3$ and $\lambda > \lambda_c(d)$.
   - Corollary 3.2 for Type I (`rangeDependence_nodePin_hardCoreDecorated_le`, `exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox`) and Type II under both joint feasibility and unrestricted approximation (`rangeDependence_edgePin_le_of_jointFeasible`, `exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible`, `exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted`).
   - Non-vacuous intended-domain witnesses: $1$-dimensional paths $P_{n+2}$ at $\lambda = 1/10$ for Type I (`exhibitsAsymptoticSSM_pathGraph_hardCore`) and disjoint edges $M_{n+1} = \mathrm{cliqueUnionGraph}\,(n+1)\,1$ for proper $2$-coloring (feasible Type II) and soft-interaction models (unrestricted Type II) at $R_n = \lfloor (\log n)^3 \rfloor$ (`exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring`, `exhibitsEdgeAsymptoticSSM_cliqueUnion_softInteraction`).

Verified statement and algebraic notes in `main.tex` (with Lean counterexamples and repaired formalizations) are cataloged in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2011_04915.lean](Papers/arxiv_2011_04915/) | Root umbrella importing all 15 leaf modules |
| [DecoratedGraph.lean](Papers/arxiv_2011_04915/DecoratedGraph.lean) | Metric balls/spheres, shell separation, `DecoratedGraph`, `partitionFun`, `sum`, `sigma`, `induce` |
| [GibbsPinning.lean](Papers/arxiv_2011_04915/GibbsPinning.lean) | `ColoringsAgree`, Gibbs marginals, `nodePin`/`edgePin`, Note 1 witness, isolated-vertex factorization |
| [ConcreteModels.lean](Papers/arxiv_2011_04915/ConcreteModels.lean) | Hard-core, proper/list-coloring, and Ising bridges (`treeThreshold`, `isingDecorated`, Note 2 witness) |
| [RootPowerSums.lean](Papers/arxiv_2011_04915/RootPowerSums.lean) | `recipRootSum`, Vieta, Newton identity, Girard formula (`recipRootSum_eq_girard`, Note 6 witness) |
| [LogTaylorBounds.lean](Papers/arxiv_2011_04915/LogTaylorBounds.lean) | `polyAnalyticLog`, `truncLogTaylor`, Note 6 witnesses, Barvinok disk bounds |
| [GraphIsomorphism.lean](Papers/arxiv_2011_04915/GraphIsomorphism.lean) | Color-respecting `Iso`, `Embedding`, `IsSpannedByEdges`, finite decomposition |
| [DecoratedGraphClass.lean](Papers/arxiv_2011_04915/DecoratedGraphClass.lean) | `DecoratedGraphClass`, class families, `unitDecorated`, `punitDecorated` |
| [InducedCounting.lean](Papers/arxiv_2011_04915/InducedCounting.lean) | `indCount`, Lemma 4.1 (`prod_indCount_eq_finsum`), `spanningTupleWeight` |
| [TypeIPolynomial.lean](Papers/arxiv_2011_04915/TypeIPolynomial.lean) | `typeIPartitionPoly`, `typeIPinnedPoly`, Note 4 witness, Lemma 5.1 |
| [TypeIPseudoMarginal.lean](Papers/arxiv_2011_04915/TypeIPseudoMarginal.lean) | Type I pseudo-marginals, Theorem 3.1 (Type I, `m + 2 ≤ R`), Note 4 witnesses |
| [TypeIIPolynomial.lean](Papers/arxiv_2011_04915/TypeIIPolynomial.lean) | `typeIINodeTotal`, `typeIIPartitionPoly`, list-coloring $(1-z)$ formula (Note 3 witness), `barDecorated`, `spanEdgeSum` |
| [TypeIIConnectedExpansion.lean](Papers/arxiv_2011_04915/TypeIIConnectedExpansion.lean) | Lemma 5.2 (`typeIIBarPoly_eq_sum_finsum`), Note 7 witnesses, Lemma 5.3 (`typeIIRootBeta`) |
| [TypeIIPseudoMarginal.lean](Papers/arxiv_2011_04915/TypeIIPseudoMarginal.lean) | Type II pseudo-marginals, Theorem 3.1 (Type II, `2 * m ≤ R`), Note 4 & sharpness witnesses |
| [SpatialMixing.lean](Papers/arxiv_2011_04915/SpatialMixing.lean) | `rangeDependence`, SM/SSM/asymptotic SSM, clique-union converse, Type I Corollary 3.2 & $P_{n+2}$ witness |
| [TypeIISpatialMixing.lean](Papers/arxiv_2011_04915/TypeIISpatialMixing.lean) | Type II Corollary 3.2 (feasible & unrestricted), Note 5 disproofs, $M_{n+1}$ Type II witnesses |
