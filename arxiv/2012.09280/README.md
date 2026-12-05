# Deviation Probabilities for Arithmetic Progressions and Irregular Discrete Structures

## Source & Attribution

- **Title**: *Deviation probabilities for arithmetic progressions and irregular discrete structures*
- **Author(s)**: Simon Griffiths, Christoph Koch, Matheus Secco
- **Copyright**: Copyright © 2023 Simon Griffiths, Christoph Koch, Matheus Secco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09280 (`arXiv:2012.09280`); DOI: https://doi.org/10.1214/23-ejp1012; Electronic Journal of Probability (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every compiled theorem, proposition,
lemma, and corollary in `irreg.tex` (`arXiv:2012.09280`):

- **Uniform and binomial moderate deviations** (`thm:main`, `thm:pworld`) for the count of edges of
  a sequence of weighted $k$-uniform irregular hypergraphs $\mathcal{H}_N$ on $[N]$ induced by a
  uniform $m$-element subset $B_m$ or a $p$-random subset $B_p$.
- **Central limit theorems** (`thm:clt`, `thm:pworldclt`) in both the uniform $B_m$ and binomial
  $B_p$ models via martingale Lindeberg–Feller convergence and Lévy continuity.
- **Complete proof machinery**: sequential permutation-exposure martingale representation
  (`lem:Mart`), Hoeffding–Azuma (`lem:HA`), Freedman (`lem:Freedman`), converse Freedman
  (`lem:Freedman_converse`), moment and large-deviation bounds for hypergraphs and link/shadow
  hypergraphs (`lem:moment`, `prop:known`, `cor:link`), degree-process approximation
  (`prop:Ysmall`, `lem:kappadiff`, `prop:approx`), and predictable quadratic variation concentration
  (`lem:var`, `prop:var`).
- **Arithmetic applications** (Section 9 and Corollary 1.3): sharp moderate-deviation asymptotics
  for increasing $k$-term arithmetic progressions ($k \ge 3$) in $B_m$ and $B_p$ (`lem:var_ap`,
  `thm:kAPnonregm`, `thm:kAPnonregp`, `cor:3APnonreg`, plus $k = 2$ regularity vanishing) and for
  solutions of the Sidon equation $x + y = z + w$ (`lem:var_sidon`, `thm:sidon_m`, `thm:sidon_p`).

All theorems in `Papers.arxiv_2012_09280` and its supporting `PaperLib` modules are proved
completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
`sorry`s and no external axiomatized theorems. Two minor missing hypotheses in intermediate source
statements (`lem:Freedman_converse` and `prop:approx`) are documented with verified counterexamples
and repaired statements in [Formalization Notes](#formalization-notes). The single inline TikZ figure in
`irreg.tex:288–392` is a purely illustrative schematic of the $3$-AP phase regimes and does not
enter any definition or proof.

## Module Structure

### Paper modules (`namespace Papers.arxiv_2012_09280`, exported via `Papers/arxiv-2012.09280.lean`)

| Module | Contents |
| --- | --- |
| `HypergraphDefs.lean` | `WeightedUniformHypergraph`, `ofUniform` (from `TauCeti.UniformHypergraph`), degrees, degree variance, codegree bounds, link/shadow/degree hypergraphs |
| `ExposureDefs.lean` | `uniformSubsetMeasure`, `inducedCount`, `bernoulliDev`, `uniformDev`, binomial mixture identity (`eq:mtop`), `VertexOrdering`, `orderingFiltration`, `degreeProcess`, `degreeQuadVar` |
| `Martingale.lean` | Section 2: `lem:Mart`, `lem:HA`, `lem:Freedman`, `lem:Freedman_converse`, converse Freedman counterexamples, `Fin 4` witness |
| `LargeDeviations.lean` | Section 3: `lem:moment`, `prop:known`, `cor:link` |
| `ApproximationBase.lean` | Sections 4–5: link/shadow decomposition, `prop:Ysmall`, `lem:kappadiff` |
| `Approximation.lean` | Section 5: `prop:approx` (`approximation_tail_bound`) and small-$\alpha$ counterexample |
| `QuadraticVariation.lean` | Section 6: conditional increment variance (`lem:var`) and quadratic variation (`prop:var`) |
| `UniformDeviations.lean` | Section 7: moderate deviations for the degree process (`prop:main`) |
| `UniformMain.lean` | Theorems 1.2 and 1.4: uniform-model moderate deviations (`thm:main`) and CLT (`thm:clt`) |
| `BinomialTail.lean` | Section 8 preliminaries: binomial monotonicity, method-of-types / Bennett KL bounds (`eq:ourbin`), `uniformMean` asymptotics (`eq:mdev`), binomial CLT |
| `BinomialDeviationsBase.lean` | Section 8 helpers: optimal shift $\eta^*$, cutoff $\eta^\circ$, $m_\eta$-sequence asymptotics |
| `BinomialDeviations.lean` | Theorem 1.1 / Section 8: three-regime decomposition and binomial-model moderate deviations (`thm:pworld`) |
| `BinomialCLT.lean` | Theorem 1.5: binomial-model central limit theorem (`thm:pworldclt`) |
| `ArithmeticHypergraphs.lean` | Section 9.1: $k$-AP hypergraph $\mathcal{H}^k$ (bridged to `ThreeAPFree` for $k = 3$), constants $\theta_k, \gamma_k$, `lem:var_ap` |
| `SidonHypergraph.lean` | Section 9.2: $4$-uniform Sidon hypergraph $\mathcal{H}^S$, `lem:var_sidon` |
| `Applications.lean` | Corollary 1.3 & Section 9: `thm:kAPnonregm`, `thm:kAPnonregp`, `cor:3APnonreg`, `thm:sidon_m`, `thm:sidon_p`, $k = 2$ boundary, joint non-vacuity witness |

### Reusable prerequisites added in `PaperLib`

- `PaperLib.Probability.Martingale.ConverseFreedman`: finite- and infinite-horizon converse
  Freedman inequalities and sharpness counterexamples (Freedman 1975; Fan–Grama–Liu 2015).
- `PaperLib.Probability.Combinatorics.SetBernoulli.WeightedJanson`: weighted
  Janson–Riordan–Warnke lower-tail inequalities for hypergraph counts under `setBernoulli`.

## Statement Correspondence

| Paper Reference (`irreg.tex`) | Lean Declaration (`Papers.arxiv_2012_09280`) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:pworld`, L439–449) | `bernoulliDev_tail`, `bernoulliDev_tail_upper`, `bernoulliDev_tail_lower` | `BinomialDeviations` |
| Theorem 1.2 (`thm:main`, L469–479) | `uniformDev_tail`, `uniformDev_tail_upper`, `uniformDev_tail_lower` | `UniformMain` |
| Corollary 1.3 (`cor:3APnonreg`, L513–522) | `threeAP_bernoulliDev_tail`, `threeAP_bernoulliDev_tail_upper`, `threeAP_bernoulliDev_tail_lower` | `Applications` |
| Theorem 1.4 (`thm:clt`, L532–539) | `uniformDev_clt`, `uniformDev_clt_nat` | `UniformMain` |
| Theorem 1.5 (`thm:pworldclt`, L548–563) | `bernoulliDev_clt` | `BinomialCLT` |
| Lemma 2.1 (`lem:Mart`, L627–632) | `WeightedUniformHypergraph.martingale_representation` | `Martingale` |
| Lemma 2.2 (`lem:HA`, L662–669) | `hoeffding_azuma_upper`, `hoeffding_azuma_lower`, `hoeffding_azuma_abs` | `Martingale` |
| Lemma 2.3 (`lem:Freedman`, L673–683) | `freedman_upper`, `freedman_abs` | `Martingale` |
| Lemma 2.4 (`lem:Freedman_converse`, L689–695) | `converse_freedman_finite`, `converse_freedman_finite_sub`, `converse_freedman` | `Martingale` |
| Proposition 3.1 (`prop:known`, L704–708) | `large_deviation_uniformSubset` | `LargeDeviations` |
| Lemma 3.2 (`lem:moment`, L715–720) | `moment_bound_setBernoulli` | `LargeDeviations` |
| Corollary 3.3 (`cor:link`, L821–834) | `link_shadow_large_deviation` | `LargeDeviations` |
| Proposition 4.1 (`prop:Ysmall`, L878–883) | `approxErrorTerm_small_event` | `ApproximationBase` |
| Proposition 5.1 (`prop:approx`, L932–938) | `approximation_tail_bound`, `approximation_tail_bound_finite` | `Approximation` |
| Lemma 5.2 (`lem:kappadiff`, L971–976) | `abs_kappaCoeff_sub_kappaApproxCoeff_le` | `ApproximationBase` |
| Proposition 6.1 (`prop:var`, L1049–1054) | `degreeQuadVar_close` | `QuadraticVariation` |
| Lemma 6.2 (`lem:var`, L1058–1064) | `condExp_centeredIncrement_one_sq_close` | `QuadraticVariation` |
| Proposition 7.1 (`prop:main`, L1150–1159) | `degreeProcess_tail`, `degreeProcess_tail_upper`, `degreeProcess_tail_lower` | `UniformDeviations` |
| Lemma 9.1 (`lem:var_ap`, L1343–1356) | `avgDegree_apHypergraph_tendsto`, `degreeVariance_apHypergraph_tendsto`, `avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto` | `ArithmeticHypergraphs` |
| Theorem 9.2 (`thm:kAPnonregm`, L1362–1372) | `apHypergraph_uniformDev_tail`, `apHypergraph_uniformDev_tail_upper`, `apHypergraph_uniformDev_tail_lower` | `Applications` |
| Theorem 9.3 (`thm:kAPnonregp`, L1384–1393) | `apHypergraph_bernoulliDev_tail`, `apHypergraph_bernoulliDev_tail_upper`, `apHypergraph_bernoulliDev_tail_lower` | `Applications` |
| Lemma 9.4 (`lem:var_sidon`, L1410–1419) | `avgDegree_sidonHypergraph_tendsto`, `degreeVariance_sidonHypergraph_tendsto`, `avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto` | `SidonHypergraph` |
| Theorem 9.5 (`thm:sidon_m`, L1451–1460) | `sidonHypergraph_uniformDev_tail`, `sidonHypergraph_uniformDev_tail_upper`, `sidonHypergraph_uniformDev_tail_lower` | `Applications` |
| Theorem 9.6 (`thm:sidon_p`, L1465–1474) | `sidonHypergraph_bernoulliDev_tail`, `sidonHypergraph_bernoulliDev_tail_upper`, `sidonHypergraph_bernoulliDev_tail_lower` | `Applications` |

## Non-Vacuity & Sharpness Witnesses

- `WeightedUniformHypergraph.exists_nontrivial_degreeVariance_fin_three` (`HypergraphDefs`)
- `WeightedUniformHypergraph.starFinFour_active_witness` (`ExposureDefs`)
- `WeightedUniformHypergraph.starFinFour_martingale_witness` (`Martingale`)
- `starFinFour_degreeQuadVar_witness` (`QuadraticVariation`)
- `uniformDev_tail_nonvacuous_witness` (`UniformMain`)
- `bernoulliDev_tail_nonvacuous_witness` (`BinomialDeviations`)
- `bernoulliDev_clt_nonvacuous_witness` (`BinomialCLT`)
- `apHypergraph_two_uniformDev_eq_zero`, `applications_nonvacuous_witness` (`Applications`)
- Sharpness and boundary counterexamples: `exists_converse_freedman_counterexample_delta_gt_one`,
  `exists_converse_freedman_counterexample_quadVar_le` (`Martingale`),
  `exists_prop_approx_counterexample_small_alpha` (`Approximation`).

## Formalization Notes

This note records statement discrepancies, domain guards, and minor display-formula typos
identified while formalizing Simon Griffiths, Christoph Koch, and Matheus Secco, *Deviation
probabilities for arithmetic progressions and irregular discrete structures* (`arXiv:2012.09280`,
compiled source `irreg.tex`, DOI `10.1214/23-ejp1012`). Each substantive adjustment is backed by a
verified witness or counterexample and a repaired statement under standard Lean axioms; all
downstream main theorems in the paper remain unaffected because their hypotheses satisfy the
repaired conditions.

### 1. Martingale Representation Domain Guard (Lemma 2.1, `irreg.tex:627–632`)

- **Compiled statement**: Lemma 2.1 (`irreg.tex:627–632`) states the martingale representation
  $D^{\mathcal{H}}(B_m) = \sum_{i=1}^m \sum_{\ell=1}^k \frac{(N-m)_\ell (m-i)_{k-\ell}}{(N-i)_k} X_\ell^{\mathcal{H}}(B_i)$
  for any $k$-uniform hypergraph $\mathcal{H}$ on $[N]$.
- **Issue**: At $i = m$, the denominator $(N - m)_k$ vanishes unless $m + k \le N$. In particular,
  on a $2$-uniform path of $3$ vertices (`N = 3, k = 2, m = 2`), the unguarded right-hand side
  evaluates to $-1/6$ whereas $D^{\mathcal{H}}(B_2) = -2/3$.
- **Repair**: `Papers.arxiv_2012_09280.WeightedUniformHypergraph.martingale_representation` adds
  the finite-domain guard `hmk : m + k ≤ Fintype.card V` (automatically satisfied throughout the
  paper's asymptotic regime $2m \le N$ and $N \ge 2k$).

### 2. Converse Freedman Inequality (Lemma 2.4, `irreg.tex:689–695`)

- **Compiled statement**: Lemma 2.4 (`irreg.tex:689–695`) states that for a finite-horizon
  martingale $(S_i)_{i=0}^m$ with increments bounded by $R$ and positive parameters
  $\alpha, \beta, \delta > 0$ satisfying $9R/\delta^2 \le \beta/\alpha$ and
  $(16/\delta^2)\log(64/\delta^2) \le \alpha^2/\beta$, one has
  $$\mathbb{P}\!\left(\exists j \le m : S_j - S_0 > \alpha \text{ and } V(j) \le \beta\right)
    \ge \tfrac{1}{2}\exp\!\left(-\frac{\alpha^2(1 + 4\delta)}{2\beta}\right).$$
- **Issue**: Two hypotheses are missing from the finite-horizon statement:
  1. The parameter restriction $\delta \le 1$ (needed in the tilting / stopping-time estimate);
     without $\delta \le 1$, taking $\delta = 4$, $R = 16$, $\alpha = 20$, $\beta = 180$ on a
     one-step symmetric martingale on `Bool` gives probability $0$ even when adding the residual
     event $\{V(m) \le \beta\}$.
  2. A guarantee that the predictable quadratic variation actually exceeds $\beta$ (in the
     infinite-horizon formulation, $\exists n,\; V(n) > \beta$ a.s.), or equivalently adding the
     uncrossed residual event $\{V(m) \le \beta\}$ to the left-hand side of the $\ge$ inequality
     (corresponding to subtracting $\mathbb{P}(V(m) \le \beta)$ from the right-hand side). Without
     this, a bounded martingale whose quadratic variation stays strictly below $\beta$ up to time
     $m$ (for instance with increments bounded by $R = 1$ and $\alpha = 900$, $\beta = 8100$,
     $\delta = 1$) never crosses $\alpha$ so the strict-crossing event has probability $0$.
- **Verified counterexamples**:
  - `Papers.arxiv_2012_09280.exists_converse_freedman_counterexample_delta_gt_one`
    (`Papers/arxiv-2012.09280/Martingale.lean`, re-exported from
    `PaperLib.Probability.Martingale.ConverseFreedman`).
  - `Papers.arxiv_2012_09280.exists_converse_freedman_counterexample_quadVar_le`
    (`Papers/arxiv-2012.09280/Martingale.lean`, re-exported from
    `PaperLib.Probability.Martingale.ConverseFreedman`).
- **Sharp repair**:
  - `Papers.arxiv_2012_09280.converse_freedman_finite` and `converse_freedman_finite_sub`
    (finite horizon with $\delta \le 1$ and the uncrossed residual event $\{V(m) \le \beta\}$).
  - `Papers.arxiv_2012_09280.converse_freedman` (infinite horizon with $\delta \le 1$ and
    $\forall^{\mathrm{m}} \omega,\; \exists n,\; \beta < V(n)(\omega)$).
  In Section 7 (Proposition 7.1), the paper invokes the converse Freedman bound with $\delta \to 0$
  and $V^{\mathcal{H}}(m)$ concentrated strictly above $\beta$, so all downstream proofs go through
  verbatim using `converse_freedman_finite_sub`.

### 3. Degree-Process Approximation Lower Bound on $\alpha_N$ (Proposition 5.1, `irreg.tex:932–938`)

- **Compiled statement**: Proposition 5.1 (`irreg.tex:932–938`) states that for $2 \le r \le k$,
  $\Delta_r(\mathcal{H}_N) \le C$, $(\log N / N)^{(r-1)/(k-1)} \ll t = m/N \le 1/2$, and any
  sequence $\alpha_N \ll t^{k - 1/2 + (k-1)/(2(r-1))} N^r$, there exists $\omega_N \to \infty$ such
  that
  $$\mathbb{P}\!\left(|D^{\mathcal{H}_N}(B_m) - \Lambda^{\mathcal{H}_N}(B_m)| \ge \alpha_N\right)
    \le \exp\!\left(-\frac{\omega_N \alpha_N^2}{t^{2k-1} N^{2r-1}}\right).$$
- **Issue**: The statement omits a lower bound of the form $c_0 t^{k-1/2} N^{r-1/2} \le \alpha_N$
  (or $\alpha_N$ not asymptotically negligible relative to $t^{k-1/2} N^{r-1/2}$). When
  $\alpha_N \ll t^{k-1/2} N^{r-1/2}$, the exponent $\omega_N \alpha_N^2 / (t^{2k-1} N^{2r-1})$ can
  still be made arbitrarily small or bounded only if $\omega_N$ grows fast enough, whereas the
  discrete fluctuation of $D^{\mathcal{H}_N} - \Lambda^{\mathcal{H}_N}$ can exceed $\alpha_N$ with
  probability $1$. Concretely, taking the $2$-regular cycle graph $C_N$ ($k = r = 2$, $C = 1$),
  $m_N = 6q + 1$ along $N = 12q + 4$, and $\alpha_N = 1/5$, regularity forces
  $\Lambda^{C_N} \equiv 0$, while the non-integer mean $m_N(m_N - 1)/(N - 1)$ lies at distance at
  least $1/5$ from every integer, giving $|D^{C_N}(B_{m_N}) - \Lambda^{C_N}(B_{m_N})| \ge 1/5$
  surely. Thus the left-hand probability equals $1$ infinitely often, contradicting any upper bound
  $\exp(-\omega_N \alpha_N^2 / (t^3 N^3)) < 1$ with $\omega_N \to \infty$.
- **Verified counterexample**:
  - `Papers.arxiv_2012_09280.exists_prop_approx_counterexample_small_alpha`
    (`Papers/arxiv-2012.09280/Approximation.lean`).
- **Sharp repair**:
  - `Papers.arxiv_2012_09280.approximation_tail_bound`
    (`Papers/arxiv-2012.09280/Approximation.lean`) adds the minimal lower bound
    $\exists c_0 > 0,\; \forall^{\infty} N,\; c_0 t^{k-1/2} N^{r-1/2} \le \alpha_N$ (which holds
    with room to spare in Theorem 1.2 and all downstream applications, where
    $t^{k-1/2} N^{r-1/2} \sqrt{\log N} \ll a_N$).

### 4. Quadratic Variation Formula Typo (Proposition 6.1, `irreg.tex:1045`)

- **Issue**: The display formula for $V^{\mathcal{H}}(m)$ at `irreg.tex:1045` writes
  $\mathbb{E}[X^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$ inside a sum already multiplied by
  $(t^{k-1}(1-t)/(1-s))^2$, omitting the subscript $1$ on $X_1^{\mathcal{H}}(B_i)$. Both
  Proposition 6.1 (`irreg.tex:1129`) and Proposition 7.1 (`irreg.tex:1167`) confirm the intended
  expression $V^{\mathcal{H}}(m) = \sum_{i=1}^m (t^{k-1}(1-t)/(1-s))^2 \mathbb{E}[X_1^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$.
- **Formalization**: `Papers.arxiv_2012_09280.WeightedUniformHypergraph.degreeQuadVar` uses
  $X_1^{\mathcal{H}}(B_i)^2$, matching `predictableQuadVariation (degreeMartingale H m)` identically
  (`degreeQuadVar_eq_predictableQuadVariation_degreeProcess`).
