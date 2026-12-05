# Relay Selection & Power Allocation for Maximizing Sum-Throughput of a Buffered Relay Network (`arXiv:2011.12918v1`)

## Formalization Notes

The following statement discrepancies were identified in `document.tex` (`arXiv:2011.12918v1`) during formalization:

### 1. Global Convexity Claim for $\mathcal{C}(P_j)$ (`document.tex:275`, Section III)

- **Source statement**: In Section III (`document.tex:275`), after writing $\uptau_{i,j}(P_j) = \log_2(\mathcal{C}(P_j))$ with
  $$\mathcal{C}(P_j) = \frac{(1 + \alpha_1) + (\alpha_2 + \alpha_3 + \alpha_1\alpha_3)P_j + \alpha_2\alpha_3 P_j^2}{P_j\alpha_2 + 1},$$
  the text states that $\mathcal{C}(P_j)$ is convex for all network parameters.
- **Note**: Expanding $\mathcal{C}(P)$ yields
  $$\mathcal{C}''(P) = \frac{2\alpha_1\alpha_2(\alpha_2 - \alpha_3)}{(\alpha_2 P + 1)^3},$$
  so $\mathcal{C}$ is convex on $\{P \mid 0 < P\alpha_2 + 1\}$ only when $\alpha_3 \le \alpha_2$, and is strictly concave whenever $\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$ (i.e., when the relay-to-destination channel gain exceeds the inter-relay interference gain).
- **Counterexample and formalization**:
  - `Papers.arxiv_2011_12918.quadOverLinear_strictConcaveOn_of_gt` proves strict concavity on $\{P \mid 0 < P\alpha_2 + 1\}$ whenever $\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$.
  - `Papers.arxiv_2011_12918.not_convexOn_quadOverLinear_example` gives the concrete witness $(\alpha_1, \alpha_2, \alpha_3) = (1, 1, 2)$ on $P \in \{0, 2\}$, where $\mathcal{C}(1) = 9/2 > 13/3 = \frac{1}{2}\mathcal{C}(0) + \frac{1}{2}\mathcal{C}(2)$.
  - When $\alpha_3 \ge \alpha_2 \ge 0$, $\mathcal{C}'(P) = \alpha_3 + \frac{\alpha_1(\alpha_3 - \alpha_2)}{(\alpha_2 P + 1)^2} \ge 0$, so $\mathcal{C}$ is monotonically non-decreasing (`Papers.arxiv_2011_12918.quadOverLinear_mono_of_le`). Combining both regimes yields the unconditional boundary optimality theorem Eq. (4) (`Papers.arxiv_2011_12918.sumThroughput_le_max_endpoints`).

### 2. Unattained Strict-Inequality Maximum in JPASS Step 2 (`document.tex:314-317`, Section III-A)

- **Source statement**: Step 2 of JPASS (`document.tex:314-317`) defines the conventional half-duplex (HD) fallback candidates using strict inequalities:
  $\hat{i} = \arg\max_{i,\; Q_i + \mathcal{R}_{ij}^{SR}(0)t < Q_{\max}} \mathcal{R}_{ij}^{SR}(0)$ and
  $\hat{j} = \arg\max_{j,\; P_j < P_{\max},\; \mathcal{R}_j^{RD}(P_j)t < Q_j} \mathcal{R}_j^{RD}(P_j)$.
- **Note**: For any relay $j$ with $Q_j > 0$ and $P_{\max} > 0$, the power $P_j$ ranges over the half-open interval $[0, P_j^{\mathrm{HD},\max})$ with $P_j^{\mathrm{HD},\max} = \min\{P_{\max}, N_0(2^{Q_j/t} - 1)/|h_j|^2\} > 0$. Because $\mathcal{R}_j^{RD}(P_j) = \log_2(1 + P_j|h_j|^2/N_0)$ is strictly increasing in $P_j$, its supremum over $[0, P_j^{\mathrm{HD},\max})$ is never attained under the strict inequalities $P_j < P_{\max}$ and $\mathcal{R}_j^{RD}(P_j)t < Q_j$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2011_12918.not_exists_max_rateRD_strict` proves for any network with $N_0, t > 0$ and $h_j \neq 0$ that no $P_j$ satisfying $0 \le P_j < P_{\max}$ and $\mathcal{R}_j^{RD}(P_j)t < Q_j$ can maximize $\mathcal{R}_j^{RD}$ (any such $P_j$ forces $0 < P_j^{\mathrm{HD},\max}$ and is strictly exceeded by $(P_j + P_j^{\mathrm{HD},\max})/2$).
  - Replacing strict inequalities with non-strict inequalities ($\le$, matching Eq. (1)) makes the HD optimization well-posed and attained at `hdMaxPower net j`, proved in `Papers.arxiv_2011_12918.hdModeThroughput_achievable`.

### 3. Unconstrained Pair Domain and Complex Ratio in RSS (`document.tex:368, 375`, Section III-B)

- **Source statement**: Eq. (5) (`document.tex:368`) writes $\arg\max_{i \neq j}(g_i h_j / e_{ij})$ for complex channel gains $g_i, h_j, e_{ij}$, and Step 3 of the Ratio Selection Scheme (`document.tex:375`) specifies that when $\mathfrak{F}_R \neq \emptyset$, RSS selects $(\hat{i}, \hat{j}) = \arg\max_{i \neq j} \frac{g_i h_j}{e_{ij}}$ over all distinct relay pairs $i \neq j$, then evaluates $\uptau_{\hat{i},\hat{j}}(P_{\hat{j}})$ at $\{P_{\hat{j}}^{\min}, P_{\hat{i},\hat{j}}^{\max}\}$.
- **Note**:
  1. Complex channel ratios $g_i h_j / e_{ij}$ are not real-ordered; the intended link-quality metric is the magnitude ratio $\frac{|g_i||h_j|}{|e_{ij}|}$ (`rssRatio`, strictly positive for $i \neq j$ under `IsNonDegenerate`, ensuring `e i j ≠ 0` via `rssRatio_pos` / `rssRatio_le_rssPair`).
  2. Because $\frac{|g_i||h_j|}{|e_{ij}|}$ does not depend on the buffer occupancies $Q_i, Q_j$, the unconstrained maximizer $(\hat{i}, \hat{j})$ over $i \neq j$ can lie outside $\mathfrak{F}_R$ (e.g. violating $P_{\hat{j}}^{\min} \le P_{\hat{i},\hat{j}}^{\max}$ or $Q_{\hat{i}} < Q_{\max}$) even when $\mathfrak{F}_R \neq \emptyset$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2011_12918.exists_rssPair_infeasible_when_feasiblePairs_nonempty` constructs a non-degenerate 3-relay network where $(0, 1) \in \mathfrak{F}_R$, whereas the unconstrained ratio maximizer $(\hat{i}, \hat{j}) = (0, 2)$ has $Q_2 = 0$ and fails $P_2^{\min} \le P_{0,2}^{\max}$.
  - `Papers.arxiv_2011_12918.rss_le_jpass_of_mem_feasiblePairs` proves feasibility and throughput suboptimality $\uptau_{\mathrm{RSS}} \le \uptau_{\mathrm{JPASS}}$ whenever $(\hat{i}, \hat{j}) \in \mathfrak{F}_R$ (and `rssThroughput_eq_hdMode_of_no_feasible` establishes the HD fallback when $\mathfrak{F}_R = \emptyset$), while `Papers.arxiv_2011_12918.rssFeasiblePair`, `rssFeasible_feasible_and_le_jpass`, and `rssFeasibleThroughputCombined_le_jpassThroughput` formalize the buffer-feasible restriction $(\hat{i}, \hat{j}) = \arg\max_{(i, j) \in \mathfrak{F}_R} \frac{|g_i||h_j|}{|e_{ij}|}$, which is unconditionally feasible whenever $\mathfrak{F}_R \neq \emptyset$.

## Source & Attribution

- **Title**: *Relay Selection & Power Allocation for Maximizing Sum-Throughput of a Buffered Relay Network*
- **Author(s)**: F. A. Khan, Z. A. Malik, A. A. Nasir, M. Masood
- **Copyright**: Copyright © 2020 F. A. Khan, Z. A. Malik, A. A. Nasir, M. Masood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12918 (`arXiv:2011.12918v1`); DOI: https://doi.org/10.1109/LCOMM.2020.2981882; IEEE Communications Letters, vol. 24, no. 6, pp. 1318-1322, June   2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the analytical formulations, optimization reductions, selection algorithms, and operation-count bounds of `arXiv:2011.12918v1` (`document.tex`, compiled lines 1–555) in Lean 4 inside `namespace Papers.arxiv_2011_12918`. All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized Results

- **Two-Hop Buffered Relay Model & Box-Constraint Reformulation** (`SystemModel.lean`):
  - Models an `n`-relay decode-and-forward half-duplex network (`RelayNetwork n`) with source-to-relay gains $g_k$, relay-to-destination gains $h_k$, reciprocal inter-relay interference gains $e_{ij} = e_{ji}$, power budgets $P_s, P_{\max}$, noise power $N_0$, slot duration $t$, buffer capacities $Q_{\max}$, buffer states $Q_k$, and rate thresholds $R_1, R_2$ ($\phi_r = 2^{R_r} - 1$).
  - Proves unconditional exact equivalence (`isFeasiblePower_iff_mem_feasibleRange`) between the five nonlinear SINR, SNR, power, and buffer constraints of Eq. (1) and membership in `feasibleRange` ($[P_j^{\min}, P_{i,j}^{\max}]$ with $i \neq j$ and $Q_i < Q_{\max}$), exact characterization of $\mathfrak{F}_R$ (`mem_feasiblePairs_iff_exists_isFeasiblePower`), and infeasibility when the receiving buffer is full (`not_isFeasiblePower_of_buffer_full`) or the transmitting buffer is empty (`not_isFeasiblePower_of_buffer_empty`).
- **Rational Factorization & Boundary Optimality** (`BoundaryOptimality.lean`):
  - Proves the rational factorization $\uptau_{i,j}(P_j) = \log_2(\mathcal{C}(P_j))$ (`sumThroughput_eq_logb_quadOverLinear`) in terms of normalized coefficients $\alpha_1, \alpha_2, \alpha_3$.
  - Establishes the exact regime dichotomy for $\mathcal{C}(P)$: $\mathcal{C}$ is monotonically non-decreasing when $\alpha_3 \ge \alpha_2$ (`quadOverLinear_mono_of_le`) and convex when $\alpha_3 \le \alpha_2$ (`quadOverLinear_convexOn_of_le`), while strictly concave when $\alpha_1, \alpha_2 > 0$ and $\alpha_3 > \alpha_2$ (`quadOverLinear_strictConcaveOn_of_gt`).
  - Proves unconditional endpoint optimality (`sumThroughput_le_max_endpoints`, Eq. (4)): $\uptau_{i,j}(P_j) \le \max\{\uptau_{i,j}(P_j^{\min}), \uptau_{i,j}(P_{i,j}^{\max})\}$ for every $P_j \in [P_j^{\min}, P_{i,j}^{\max}]$, and `isFeasiblePower_sumThroughput_le_endpoint_max`.
- **JPASS, RSS, Complexity Counts & Reciprocity/CSI Identities** (`Schemes.lean`):
  - Formalizes the Joint Relay Power Allocation and Selection Scheme (JPASS, Section III-A) in both full-duplex-mimicking mode ($\mathfrak{F}_R \neq \emptyset$) and conventional half-duplex fallback mode ($\mathfrak{F}_R = \emptyset$), proving unconditional feasibility and global optimality over all feasible triples `(i, j, Pj)` (`jpassFullDuplex_optimal`, `jpassThroughput_optimal`), single-hop optimality and achievability in HD fallback (`hdModeThroughput_ge_sr`, `hdModeThroughput_ge_rd`, `hdModeThroughput_achievable`, `jpassThroughput_eq_hdMode_of_no_feasible`), and non-attainment under strict Step 2 inequalities (`not_exists_max_rateRD_strict`).
  - Formalizes the Ratio Selection Scheme (RSS, Section III-B) using $\frac{|g_i||h_j|}{|e_{ij}|}$ (`rssRatio`, `rssPair`, `rssThroughput`), proves feasibility and suboptimality relative to JPASS whenever the chosen pair lies in $\mathfrak{F}_R$ (`rss_le_jpass_of_mem_feasiblePairs`), and provides the buffer-feasible variant over $\mathfrak{F}_R$ (`rssFeasiblePair`, `rssFeasibleThroughputCombined`, `rssFeasible_feasible_and_le_jpass`, `rssFeasibleThroughputCombined_le_jpassThroughput`).
  - Proves strict arithmetic operation reductions from Table 1 (`rssFlops_lt_jpassFlops` and `rssComparisons_lt_jpassComparisons` for all $n \ge 2$), inter-relay reciprocity symmetry (`alpha2_symm`), the uncorrelated imperfect-CSI variance identity $\sigma_h^2 = \sigma_{\hat{h}}^2 + \sigma_\eta^2$ (`normSq_add_integral_eq`), and joint satisfiability on a concrete 3-relay network (`benchmarkNetwork_isNonDegenerate`, `benchmarkNetwork_feasiblePairs_nonempty`).

### Scope Notes

- Section IV (Figs. 1–4) presents empirical Monte-Carlo simulation plots (average sum-throughput, minimum mean hop-throughput, and imperfect-CSI curves generated in MATLAB over $5 \times 10^4$ Rayleigh realizations) rather than mathematical theorems; the analytical variance identity $\sigma_h^2 = \sigma_{\hat{h}}^2 + \sigma_\eta^2$ stated in Section IV is formalized in `Schemes.lean`, while empirical plot values are not formalized.
- Three statement discrepancies in Section III (`document.tex:275`, `document.tex:314-317`, and `document.tex:368, 375`) are documented with Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2011_12918.lean` | Top-level umbrella importing all modules |
| `Papers/arxiv_2011_12918/SystemModel.lean` | `RelayNetwork`, SINR/SNR/rates, Eq. (1) feasibility, and Eq. (2)–(3) box-bound equivalence |
| `Papers/arxiv_2011_12918/BoundaryOptimality.lean` | Rational factorization $\mathcal{C}(P_j)$, convexity/monotonicity dichotomy, and Eq. (4) endpoint optimality |
| `Papers/arxiv_2011_12918/Schemes.lean` | JPASS, HD fallback, RSS, Table 1 complexity bounds, reciprocity, CSI variance identity, and benchmark witness |
