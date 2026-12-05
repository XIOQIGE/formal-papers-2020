# Probabilistic Dependency Graphs (`arXiv:2012.10800v1`)

Lean 4 formalization of *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Formalization Notes

These formalization notes document six boundary-hypothesis and statement clarifications for
Oliver Richardson and Joseph Y. Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`,
`pdg-arXiv-stripped.tex`), together with compiling counterexamples in
`Papers/arxiv_2012_10800/ErrataCounterexamples.lean` under standard Lean axioms.

### 1. Missing Finite-Incompatibility Hypothesis in Propositions 3.2 and 3.3

- **Source location**: `pdg-arXiv-stripped.tex`, lines 1074–1077 and 1754–1802
  (, Proposition 3.2), and lines 1091–1095 and 1847–1921
  (, Proposition 3.3) (`arXiv:2012.10800v1`).
- **Note**: Propositions 3.2 and 3.3 state unconditionally that for every PDG
  $\mathcal{M}$, $[\![\mathcal{M}]\!]_\gamma^*$ is a singleton for
  $0 < \gamma \le \min_L \beta_L / \alpha_L$, and $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$
  is a singleton. However, whenever every joint distribution $\mu \in \Delta\mathcal{V}(\mathcal{M})$
  assigns positive mass to an event excluded by some CPD with $\beta_L > 0$,
  $\mathrm{Inc}_{\mathcal{M}}(\mu) = +\infty$ identically and hence
  $[\![\mathcal{M}]\!]_\gamma(\mu) = +\infty$ for every $\mu \in \Delta\mathcal{V}(\mathcal{M})$.
  Every distribution then attains the global minimum $+\infty$, so
  $[\![\mathcal{M}]\!]_\gamma^* = \lim_{\gamma \to 0^+} [\![\mathcal{M}]\!]_\gamma^* =
  \Delta\mathcal{V}(\mathcal{M})$ fails to be a singleton whenever $|\mathcal{V}(\mathcal{M})| \ge 2$
  — even on loopless acyclic multigraphs.
- **Compiling counterexamples** (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2012_10800.cex_optimalDists_not_singleton_of_incompatibility_top` and
    `Papers.arxiv_2012_10800.cex_limitOptimalDists_not_singleton_of_incompatibility_top` (using
    `contradictionSelfLoopPDG`, two deterministic self-loops assigning $1$ to $\mathrm{true}$ and
    $\mathrm{false}$).
  - `Papers.arxiv_2012_10800.cex_conflictingPriorPDG_optimalDists_not_singleton` (using
    `conflictingPriorPDG`, a loopless acyclic multigraph with contradictory parallel priors
    $\delta_{\mathrm{true}}, \delta_{\mathrm{false}} : \mathbf{1} \to X$).
- **Resolution**: Include the explicit finite-incompatibility hypothesis
  `(hfin : ∃ μ, M.incompatibility μ ≠ ⊤)` in `PDG.existsUnique_mem_optimalDists`,
  `PDG.optimalDists_eq_singleton`, `PDG.existsUnique_mem_limitOptimalDists`, and
  `PDG.limitOptimalDists_eq_singleton` (together with unconditional corollaries
  `PDG.optimalDists_eq_singleton_of_cpd_ne_zero` and
  `PDG.limitOptimalDists_eq_singleton_of_cpd_ne_zero` when all CPD entries are strictly positive).

### 2. Positivity $\gamma_i > 0$ in `seqZeroLimit` for Proposition 3.3

- **Source location**: `pdg-arXiv-stripped.tex`, lines 1084–1095 (,
  Proposition 3.3) and line 1852 (`arXiv:2012.10800v1`).
- **Note**: The definition of $\lim_{\gamma \to 0} S_\gamma$ at lines 1084–1088
  takes sequences $(\gamma_i, \mu_i)_{i \in \mathbb{N}}$ with $\gamma_i \in [0, 1]$ and
  $\gamma_i \to 0$, whereas the proof at line 1852 takes positive reals $\gamma_n > 0$. Allowing
  $\gamma_i = 0$ includes the entire zero-temperature minimizer set $[\![\mathcal{M}]\!]_0^*$ via
  the constant sequence $\gamma_i = 0$, so the limit fails to be a singleton whenever
  $[\![\mathcal{M}]\!]_0^*$ has at least two elements (for instance, on an edgeless binary PDG,
  where $[\![\mathcal{M}]\!]_0^* = \Delta\mathcal{V}(\mathcal{M})$ while the $\gamma_i > 0$ limit
  is the unique maximum-entropy uniform distribution).
- **Compiling counterexample** (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`):
  `Papers.arxiv_2012_10800.cex_seqZeroLimit_allowing_zero_not_singleton` (using `edgelessBoolPDG`
  and `seqZeroLimitNonneg`), contrasted with `edgelessBoolPDG_limitOptimalDists_singleton`.
- **Resolution**: Restrict `seqZeroLimit` to positive sequences $0 < \gamma_i \le 1$, matching line
  1852 of the proof.

### 3. Positivity of Factor-Graph Partition Functions in Subsections 4.2–4.3

- **Source location**: `pdg-arXiv-stripped.tex`, lines 1151–1158 (Definition 4.1), 1183–1194
  (Definition 4.3, ), 1284–1292 (Theorems 4.2 and 4.3, ,
  ), 1326–1329, 1384–1413 (Theorem 4.4, Corollary 4.4.1, and Theorem 4.5,
  , ), and 2163–2271 (`arXiv:2012.10800v1`).
- **Note**: Factor graphs permit arbitrary nonnegative potentials
  $\phi_J : \mathcal{V}(X_J) \to \mathbb{R}_{\ge 0}$, yet the text defines
  $\Pr_\Phi(\vec{x}) = \frac{1}{Z_\Phi}\prod_J \phi_J(\vec{x}_J)$,
  $\Pr_\Psi(\vec{x}) = \frac{1}{Z_\Psi}\prod_J \phi_J(\vec{x}_J)^{\theta_J}$, and
  $\mathbf{p}_J = \frac{1}{Z_J}\phi_J$ without assuming $Z_\Phi > 0$, $Z_\Psi > 0$, or $Z_J > 0$.
  Moreover, strictly positive local partition functions ($Z_J > 0$ for all $J$) do not guarantee
  $Z_\Phi > 0$, and translating a loopless consistent-CPD PDG via `pdgToFG` can still produce
  $Z_\Phi = 0$.
- **Compiling counterexamples** (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2012_10800.cex_fg_zero_partitionFunction` (using `zeroFactorGraph`, where
    $Z_\Phi = 0$ and $Z_J = 0$).
  - `Papers.arxiv_2012_10800.cex_conflictingFG_zero_partitionFunction` (using `conflictingFG`,
    where $Z_J = 1 > 0$ for every factor $J$ yet $Z_\Phi = 0$).
  - `Papers.arxiv_2012_10800.cex_pdgToFG_zero_partitionFunction` (showing
    `(pdgToFG conflictingPriorPDG.toUnweightedPDG).partitionFunction = 0`).
- **Resolution**: Include explicit positivity hypotheses `∀ j, 0 < Φ.factorPartition j` and
  `0 < Φ.partitionFunction` (or `0 < Ψ.partitionFunction`) in `FactorGraph.toPMF`,
  `WeightedFactorGraph.toPMF`, `fgToUnweightedPDG`, `wfgToNonnegPDG`, `wfgToPDG`, and Theorems
  4.2–4.5 / Corollary 4.4.1.

### 4. Nonnegative Edge Weights $\beta_L \ge 0$ in Subsection 4.3 vs. Strictly Positive $\beta_L > 0$ in Definition 2.1 and Proposition 3.1

- **Source location**: `pdg-arXiv-stripped.tex`, lines 752 (, Definition 2.1),
  1044–1047 (, Proposition 3.1), 1314, 1354–1362
  (, Definition 4.4), and 1406–1413 (, Theorem 4.5)
  (`arXiv:2012.10800v1`).
- **Note**: Definition 2.1 requires strictly positive reliability weights
  $\beta : \mathcal{E} \to \mathbb{R}^+$, which is essential for Proposition 3.1
  ($[\![\mathcal{M}]\!]_{\mathrm{sd}} = \{\mu \mid [\![\mathcal{M}]\!]_0(\mu) = 0\}$), whereas
  Definition 4.4 takes $\beta_J = k\theta_J$ for nonnegative weights $\theta_J \ge 0$ and Theorem 4.5
  takes a nonnegative vector $\mathbf{v} \ge 0$ with $\beta = \gamma\mathbf{v}$. Whenever some
  $\theta_J = 0$ or $v_L = 0$, the resulting weight $\beta_L = 0$ violates $\beta_L > 0$ (and if
  allowed in Definition 2.1, provides a counterexample to Proposition 3.1).
- **Compiling counterexample** (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`):
  `Papers.arxiv_2012_10800.cex_nonnegPDG_beta_zero_prop31` (using `zeroBetaNonnegPDG`, where
  $\beta = 0$ produces $\mu \notin \mathcal{M}.\mathrm{setSemantics}$ with $\mathcal{M}.\mathrm{score}\ 0\ \mu = 0$).
- **Resolution**: Formalize both `NonnegPDG` ($\beta_L \ge 0$, used in `wfgToNonnegPDG`, Theorem 4.4,
  Corollary 4.4.1, and Theorem 4.5) and `PDG` ($\beta_L > 0$, used in Proposition 3.1 and `wfgToPDG`
  when $\theta_J > 0$).

### 5. Arithmetic Value in Example 5

- **Source location**: `pdg-arXiv-stripped.tex`, lines 1471–1489 (, Example 5,
  `arXiv:2012.10800v1`).
- **Note**: For two parallel edges $p, q : \mathbf{1} \to X$ on binary $X$, both
  carrying $\mu_{0.7}$ with $\beta_p = \beta_q = 1$, line 1488 claims
  $\Pr_{\Psi_{\mathcal{M}}} = \mu_{0.85}$ and $[\![\mathcal{M}]\!]_1^* = \{\mu_{0.85}\}$.
  Evaluating the normalized factor product directly gives
  $\Pr_{\Psi_{\mathcal{M}}}(x_1) = \frac{0.7^2}{0.7^2 + 0.3^2} = \frac{49}{58} \approx 0.8448 \ne
  0.85$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2012_10800.overdetPDG_optimalDists_one_eq`
    (`Papers/arxiv_2012_10800/Examples.lean`) proves
    `overdetPDG.optimalDists 1 = {overdetWFGTargetPMF}` ($\mu_{49/58}$).
  - `Papers.arxiv_2012_10800.cex_overdetPDG_optimalDists_one_ne_pointEightFive`
    (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`) formally proves
    `overdetPDG.optimalDists 1 ≠ {(boolPMF (85 / 100) ...).map mkOverdetWorld}`.

### 6. Swapped Variables $Y \leftrightarrow Z$ in Fact A.4(1) and Fact A.4(3)

- **Source location**: `pdg-arXiv-stripped.tex`, lines 1955–1964 (,
  Definition A.1) and lines 1982–1993 (, Fact A.4) (`arXiv:2012.10800v1`).
- **Note**: Definition A.1 defines $X \perp_\mu Z \mid Y$ as conditional
  independence of $X$ and $Z$ given $Y$ ($\mu(x \mid y)\mu(z \mid y) = \mu(x, z \mid y)$).
  In Fact A.4, item (1) states
  $\mathrm{I}_\mu(X ; Y \mid Z) = \mathrm{H}_\mu(X \mid Y) - \mathrm{H}_\mu(X \mid Y, Z)$
  (writing $\mathrm{H}_\mu(X \mid Y)$ in place of $\mathrm{H}_\mu(X \mid Z)$), and item (3)
  states $\mathrm{I}_\mu(X ; Y \mid Z) = 0 \iff X \perp_\mu Z \mid Y$ (conditioning on $Y$ rather
  than $Z$). Both literal statements fail whenever $X = Y$ is a non-degenerate binary random
  variable and $Z$ is constant (for `uniformBoolPMF` on `Bool` with $X = Y = \mathrm{id}$ and
  $Z = \mathrm{const}\ ()$, $\mathrm{I}_\mu(X ; Y \mid Z) \ne 0$, whereas
  $\mathrm{H}_\mu(X \mid Y) - \mathrm{H}_\mu(X \mid Y, Z) = 0$ and $X \perp_\mu Z \mid Y$ holds).
- **Compiling counterexamples** (`Papers/arxiv_2012_10800/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2012_10800.cex_factA4_condSub_literal_false`: proves
    `condMutualInfoPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) ≠ condEntropyPMF uniformBoolPMF id id - condEntropyPMF uniformBoolPMF id (fun b : Bool ↦ (b, ()))`.
  - `Papers.arxiv_2012_10800.cex_factA4_indep_literal_false`: proves
    `¬ (condMutualInfoPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) = 0 ↔ CondIndepPMF uniformBoolPMF id (fun _ : Bool ↦ ()) id)`.
- **Resolution**: `Papers/arxiv_2012_10800/CondMutualInfo.lean` formalizes the corrected
  identities `condMutualInfoPMF_eq_cond_sub`
  ($\mathrm{I}_\mu(X ; Y \mid Z) = \mathrm{H}_\mu(X \mid Z) - \mathrm{H}_\mu(X \mid Y, Z)$) and
  `condMutualInfoPMF_eq_zero_iff` ($\mathrm{I}_\mu(X ; Y \mid Z) = 0 \iff X \perp_\mu Y \mid Z$).

## Source & Attribution

- **Title**: *Probabilistic Dependency Graphs*
- **Author(s)**: Oliver Richardson, Joseph Y Halpern
- **Copyright**: Copyright © 2020 Oliver Richardson, Joseph Y Halpern (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10800 (`arXiv:2012.10800v1`); arXiv cs.AI (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, worked examples,
and Appendix proofs in `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom
axioms or `sorry`:

1. **Syntax & Set-of-Distributions Semantics (`Defs.lean`)**: finite variable-typed directed
   multigraphs $\mathcal{G} = (\mathcal{N}, \mathcal{E}, \mathcal{V})$, unweighted and weighted
   PDGs $\mathcal{M} = (\mathcal{G}, \mathbf{p}, \alpha, \beta)$ (both strictly positive
   $\beta_L > 0$ in `PDG` and nonnegative $\beta_L \ge 0$ in `NonnegPDG`), double-headed
   deterministic edges, hyperedge reduction via product nodes (Construction 2.2), and the
   set-of-distributions semantics $[\![\mathcal{M}]\!]_{\mathrm{sd}}$ (Definition 3.1).
2. **Scoring & Optimal-Distribution Semantics (`ScoringDefs.lean`, `IncompatibilityProps.lean`, `ScoringConvexity.lean`, `LimitUniqueness.lean`)**:
   extended-real incompatibility $\mathrm{Inc}_{\mathcal{M}}(\mu)$ via discrete Kullback–Leibler
   divergence, information deficiency $\mathrm{IDef}_{\mathcal{M}}(\mu)$, the scoring functional
   $[\![\mathcal{M}]\!]_\gamma(\mu) = \mathrm{Inc}_{\mathcal{M}}(\mu) + \gamma\,\mathrm{IDef}_{\mathcal{M}}(\mu)$,
   identification of $[\![\mathcal{M}]\!]_{\mathrm{sd}}$ with the zero set of $[\![\mathcal{M}]\!]_0$
   (Proposition 3.1), convexity of $\mathrm{Inc}_{\mathcal{M}}$ (Lemma A.1), expectation breakdown
   of $[\![\mathcal{M}]\!]_\gamma$ (Proposition 4.6, Equation (6)), strict convexity and unique
   minimization of $[\![\mathcal{M}]\!]_\gamma^*$ for
   $0 < \gamma \le \min_L \beta_L / \alpha_L$ (Proposition 3.2), sequential $\gamma \to 0^+$ limit
   inclusion (Lemma A.2) and uniqueness of $[\![\mathcal{M}]\!]^*$ (Proposition 3.3), and
   consistency preservation $[\![\mathcal{M}]\!]^* \in [\![\mathcal{M}]\!]_{\mathrm{sd}}$
   (Proposition 3.4).
3. **Bayesian Networks (`CondMutualInfo.lean`, `BayesianNetworks.lean`)**: discrete conditional
   independence, entropy chain rules, and conditional mutual information identities (Appendix A:
   Definitions A.1–A.2 and Facts A.3–A.4), conversion $\mathrm{PDG}(\mathcal{B}, \beta)$ of a
   discrete Bayesian network on a finite acyclic digraph (Definition A.3), and Theorem 4.1
   establishing $[\![\mathrm{PDG}(\mathcal{B}, \beta)]\!]_\gamma^* = \{\Pr_{\mathcal{B}}\}$ for
   all $\gamma > 0$ and $\beta > 0$ as well as $[\![\mathrm{PDG}(\mathcal{B}, \beta)]\!]^* =
   \Pr_{\mathcal{B}}$.
4. **Factor Graphs & Factored Exponential Families (`FactorGraphDefs.lean`, `FactorGraphs.lean`)**:
   factor graphs $\Phi$, weighted factor graphs $\Psi = (\Phi, \theta)$, variational Gibbs free
   energy $\mathrm{GFE}_\Psi$ (Equation (4)), translations between (weighted) PDGs and (weighted)
   factor graphs (Definitions 4.1–4.5), and the free-energy and optimal-distribution equivalences at
   $\beta_L = \gamma \alpha_L$ (Theorems 4.2, 4.3, 4.4, Corollary 4.4.1, and Theorem 4.5).
5. **Worked Examples & Counterexamples (`Examples.lean`, `ErrataCounterexamples.lean`, `## Formalization Notes`)**:
   Example 1 (consistent and inconsistent two-variable belief states), Examples 2–4 (smoking BN as
   a PDG and inconsistency on adding $T \to C$, edge restriction, and Grok's union), Subsection 3.2
   two-node information deficiency identities, Example 5 (overdetermined parallel priors contrasting
   $\gamma = 0$ and $\gamma = 1$, plus Factor Graph / Weighted Factor Graph witness instantiations),
   and compiling counterexamples for the boundary hypotheses, Example 5 arithmetic, and Fact
   A.4(1),(3) variable swaps documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2012_10800.lean` — Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2012_10800/Defs.lean` — PDG syntax, hyperedge reduction, and set-of-distributions semantics.
- `Papers/arxiv_2012_10800/ScoringDefs.lean` — Incompatibility, information deficiency, score, $\arg\min$, and $\gamma \to 0^+$ limit definitions.
- `Papers/arxiv_2012_10800/IncompatibilityProps.lean` — Proposition 3.1, Lemma A.1, and Proposition 4.6.
- `Papers/arxiv_2012_10800/ScoringConvexity.lean` — Strict convexity of score, simplex compactness, lower semicontinuity, and Proposition 3.2.
- `Papers/arxiv_2012_10800/LimitUniqueness.lean` — Lemma A.2, Proposition 3.3, and Proposition 3.4.
- `Papers/arxiv_2012_10800/CondMutualInfo.lean` — Conditional independence, entropy chain rule, and conditional mutual information (Appendix A).
- `Papers/arxiv_2012_10800/BayesianNetworks.lean` — BN-to-PDG translation (Definition A.3) and Theorem 4.1.
- `Papers/arxiv_2012_10800/FactorGraphDefs.lean` — Factor graphs, weighted factor graphs, Gibbs free energy, and PDG/WFG translations (Definitions 4.1–4.5).
- `Papers/arxiv_2012_10800/FactorGraphs.lean` — Theorems 4.2, 4.3, 4.4, Corollary 4.4.1, and Theorem 4.5.
- `Papers/arxiv_2012_10800/Examples.lean` — Examples 1–5, Subsection 3.2 calculations, and Theorem 4.1/4.2/4.4/Corollary 4.4.1 witnesses.
- `Papers/arxiv_2012_10800/ErrataCounterexamples.lean` — Compiling counterexamples for `## Formalization Notes`.
- `## Formalization Notes` — Statement discrepancies and boundary hypotheses with compiling counterexamples.

## Key Formalized Statements

| Source Reference (`arXiv:2012.10800v1`) | Lean Declaration(s) |
|:--- |:--- |
| Example 1 | `gunsFloompsPriorPDG_isConsistent`, `gunsFloompsInconsistentPDG_isInconsistent` |
| Examples 2–4 | `smokingBNPDG_optimalDists_eq_singleton`, `smokingContradictionPDG_isInconsistent`, `smokingRestrictedPDG_isConsistent`, `UnweightedPDG.setSemantics_union`, `grokUnionPDG_isInconsistent` |
| Definition 2.1 | `PDGMultigraph`, `UnweightedPDG`, `PDG`, `NonnegPDG`, `UnweightedPDG.IsDeterministicEdge` |
| Construction 2.2 | `hyperedgeReduction`, `isDeterministicEdge_hyperedgeReduction_projFst`, `isDeterministicEdge_hyperedgeReduction_projSnd` |
| Definition 3.1 | `MatchesEdgeCPD`, `UnweightedPDG.setSemantics`, `PDG.setSemantics`, `PDG.IsConsistent` |
| Definition 3.2 | `pmfRelEntropy`, `edgeIncompatibility`, `NonnegPDG.incompatibility`, `PDG.incompatibility`, `PDG.inconsistency` |
| Definition 3.3 | `PDGMultigraph.infoDeficiency`, `NonnegPDG.infoDeficiency`, `PDG.infoDeficiency` |
| Proposition 3.1 | `NonnegPDG.setSemantics_eq_score_zero_zero_set`, `PDG.setSemantics_eq_score_zero_zero_set` |
| Proposition 3.2 | `PDG.existsUnique_mem_optimalDists`, `PDG.optimalDists_eq_singleton`, `PDG.optimalDists_eq_singleton_of_alpha_eq_one` |
| Proposition 3.3 | `PDG.existsUnique_mem_limitOptimalDists`, `PDG.optimalDist`, `PDG.limitOptimalDists_eq_singleton` |
| Proposition 3.4 | `PDG.optimalDist_mem_optimalDists_zero`, `PDG.optimalDist_mem_setSemantics_of_isConsistent` |
| Theorem 4.1 | `bnToPDG_optimalDists_eq_singleton`, `bnToPDG_limitOptimalDists_eq_singleton` |
| Definitions 4.1–4.3 | `FactorGraph`, `pdgToFG`, `fgToUnweightedPDG` |
| Theorems 4.2 & 4.3 | `fgToUnweightedPDG_optimalDists_one_eq_singleton`, `pdgToFG_optimalDists_one_eq_singleton` |
| Definitions 4.4–4.5 | `WeightedFactorGraph`, `WeightedFactorGraph.gibbsFreeEnergy`, `wfgToNonnegPDG`, `wfgToPDG`, `pdgToWFG` |
| Theorem 4.4 & Corollary 4.4.1 | `wfgToNonnegPDG_gibbsFreeEnergy_eq`, `wfgToNonnegPDG_optimalDists_eq_singleton`, `wfgToNonnegPDG_one_optimalDists_eq_singleton`, `wfgToPDG_one_optimalDists_eq_singleton` |
| Theorem 4.5 | `pdgToWFG_score_eq_mul_gibbsFreeEnergy`, `pdgToWFG_optimalDists_eq_singleton` |
| Proposition 4.6 | `NonnegPDG.toReal_score_eq_expectation_breakdown`, `PDG.toReal_score_eq_expectation_breakdown` |
| Example 5 | `overdetPDG_optimalDists_zero_eq`, `overdetPDG_optimalDists_one_eq`, `overdetFG_toPDG_optimalDists_one_eq`, `overdetNonnegWFG_optimalDists_one_eq` |
| Appendix A | `PDG.incompatibility_mix_le`, `PDG.limitOptimalDists_subset_optimalDists_zero`, `CondIndepPMF`, `entropy_chain_rule_fin`, `condMutualInfoPMF_eq_cond_sub`, `condMutualInfoPMF_nonneg`, `condMutualInfoPMF_eq_zero_iff`, `bnToPDG` |
