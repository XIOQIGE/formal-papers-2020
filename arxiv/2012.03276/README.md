# Formalization of `arXiv:2012.03276v1`: Short proof of the sharpness of the phase transition for the random-cluster model with $q=2$

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `Short_proof_RCM.tex` (`arXiv:2012.03276v1`) during formalization and explains how each statement is repaired and verified in `Papers.arxiv_2012_03276`.

### 1. Missing Single-Edge Variance Weight in Lemma 3 (`Short_proof_RCM.tex`, lines 95–100)

- **Source statement**: For an increasing event $A$ depending on edges of $\Lambda_n$, Equation (6) asserts
  $$\frac{d}{dp}\mu_{\Lambda_n, p, q}(A) = \sum_{e \in E(\Lambda_n)} \bigl(\mu_{\Lambda_n, p, q}(A \mid \omega_e = 1) - \mu_{\Lambda_n, p, q}(A \mid \omega_e = 0)\bigr).$$
- **Mathematical issue**: Differentiating $\mu_{S, p, q}(A) = \frac{1}{Z} \sum_{\omega \in A} q^{k(\omega)} p^{o(\omega)}(1 - p)^{f(\omega)}$ with respect to $p$ yields
  $$\frac{d}{dp}\mu_{S, p, q}(A) = \sum_{e \in E(S)} \frac{\mathrm{Cov}_{S, p, q}(\mathbf{1}_A, \omega_e)}{p(1 - p)} = \sum_{e \in E(S)} \frac{\mu_{S, p, q}(\omega_e = 1)\,\mu_{S, p, q}(\omega_e = 0)}{p(1 - p)}\bigl(\mu_{S, p, q}(A \mid \omega_e = 1) - \mu_{S, p, q}(A \mid \omega_e = 0)\bigr).$$
  The unweighted difference formula holds only for independent Bernoulli percolation ($q = 1$), where $\mu(\omega_e = 1) = p$ and $\mu(\omega_e = 0) = 1 - p$ cancel the denominator $p(1 - p)$. For $q \ne 1$, the single-edge variance prefactor $\frac{\mu(\omega_e = 1)\mu(\omega_e = 0)}{p(1 - p)}$ does not cancel.
- **Explicit counterexample (`not_deriv_rcBoxMeasure_eq_unweighted_sum_cond`)**: Take $d = 1$, $n = 1$ ($\Lambda_1 = \{-1, 0, 1\}$ with two edges $e_L = \{-1, 0\}$ and $e_R = \{0, 1\}$), $q = 2$, $p = 1/2$, and the increasing event $A = \{\omega_{e_L} = 1\}$. Exact evaluation gives $\mu_{\Lambda_1, r, 2}(A) = \frac{r}{2 - r}$, so
  $$\left.\frac{d}{dr}\mu_{\Lambda_1, r, 2}(A)\right|_{r = 1/2} = \frac{2}{(2 - 1/2)^2} = \frac{8}{9},$$
  whereas the source's unweighted conditional-probability sum evaluates to $(1 - 0) + (1/3 - 1/3) = 1 \ne 8/9$.
- **Formalization**: `Papers.arxiv_2012_03276.hasDerivAt_rcSetMeasure_real` and `Papers.arxiv_2012_03276.deriv_rcSetMeasure_real_eq` establish the exact weighted formula for all $q > 0$, $p \in (0, 1)$, and arbitrary events $A$ on any finite subset $S \subseteq \mathbb{Z}^d$.

### 2. Missing Factor of $1/q$ in Lemma 2 (`Short_proof_RCM.tex`, lines 88–93 and 108–140)

- **Source statement**: For $p > \tilde{p}_c$, Equation (5) asserts
  $$\frac{d}{dp}\mu_{\Lambda_n, p}(0 \leftrightarrow \partial \Lambda_n) \ge \frac{1}{p}\bigl(1 - \mu_{\Lambda_n, p}(0 \leftrightarrow \partial \Lambda_n)\bigr).$$
- **Mathematical issue**: Combining the exact derivative from Lemma 3 with FKG positive correlation ($\mu(\omega_e = 1 \mid A) \ge \mu(\omega_e = 1)$ for increasing $A$) and the finite-energy bound $\mu_{S, p, q}(\omega_e = 1)\,\mu_{S, p, q}(\omega_e = 0) \ge \frac{1}{q} p(1 - p)$ for $q \ge 1$ gives
  $$\frac{d}{dp}\mu_{\Lambda_n, p, q}(A) \ge \frac{1}{q} \sum_{e \in E(\Lambda_n)} \mu_{\Lambda_n, p, q}(e \text{ is pivotal for } A).$$
  Applying the exterior exploration decomposition with $A = \{0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n\}$ therefore yields a factor of $\frac{1}{qp}$ rather than $\frac{1}{p}$:
  $$\frac{d}{dp}\mu_{\Lambda_n, p, q}(0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n) \ge \frac{1}{qp}\bigl(1 - \mu_{\Lambda_n, p, q}(0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n)\bigr).$$
  (Note also that in dimension $d = 1$, $\tilde{p}_c(2) = 1$, so the hypothesis $p > \tilde{p}_c(q)$ in Lemma 2 is non-vacuous for $d \ge 2$.)
- **Numerical test of the unscaled inequality (`not_box_crossing_deriv_ge_unscaled`)**: On $d = 1$, $n = 1$, $q = 2$, $p = 1/3$ (note that here $p = 1/3 < \tilde{p}_c(1, 2) = 1$, so this tests the unscaled inequality itself rather than providing a counterexample satisfying the $p > \tilde{p}_c$ hypothesis), exact evaluation gives $\mu_{\Lambda_1, r, 2}(0 \leftrightarrow \partial \Lambda_1) = 1 - \frac{4(1 - r)^2}{(2 - r)^2}$, so at $r = 1/3$:
  $$\left.\frac{d}{dr}\mu_{\Lambda_1, r, 2}(0 \leftrightarrow \partial \Lambda_1)\right|_{r = 1/3} = \frac{144}{125} = 1.152,$$
  which is strictly smaller than the source's unscaled lower bound $\frac{1}{1/3}\bigl(1 - \frac{9}{25}\bigr) = \frac{48}{25} = 1.92$, while satisfying the amended bound $\frac{1}{2 \cdot (1/3)}\bigl(1 - \frac{9}{25}\bigr) = \frac{24}{25} = 0.96 \le \frac{144}{125}$.
- **Formalization**: `Papers.arxiv_2012_03276.box_crossing_deriv_ge` establishes the repaired differential inequality with prefactor $\frac{1}{qp}$ for all $q \ge 1$ and $p \in (\tilde{p}_c(q), 1)$.

### 3. Exponent $1/2$ in the Supercritical Lower Bound of Theorem 1(1) (`Short_proof_RCM.tex`, line 50)

- **Source statement**: For $p > \tilde{p}_c$, Theorem 1(1) states $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge \frac{p - \tilde{p}_c}{p}$.
- **Mathematical issue**: Integrating the amended Lemma 2 differential inequality $\frac{d}{dr}\mu_{\Lambda_n, r, 2}(0 \leftrightarrow \partial \Lambda_n) \ge \frac{1}{2r}\bigl(1 - \mu_{\Lambda_n, r, 2}(0 \leftrightarrow \partial \Lambda_n)\bigr)$ from $\tilde{p}_c$ to $p$ yields
  $$\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge 1 - \left(\frac{\tilde{p}_c}{p}\right)^{1/2} \ge \frac{p - \tilde{p}_c}{2p} > 0,$$
  with exponent $1/q = 1/2$ (and linear lower bound $\frac{p - \tilde{p}_c}{2p}$) in place of $1 - \tilde{p}_c / p = \frac{p - \tilde{p}_c}{p}$.
- **Formalization**: `Papers.arxiv_2012_03276.supercritical_inf_cluster_ge` and `Papers.arxiv_2012_03276.sharpness_rcm_q_two` establish both the sharp integrated bound $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge 1 - \sqrt{\tilde{p}_c(2) / p}$ and the explicit linear lower bound $\frac{p - \tilde{p}_c(2)}{2p} > 0$, preserving Corollary 1 ($p_c(2) = \tilde{p}_c(2)$) unchanged.

## Source & Attribution

- **Title**: *Short proof of the sharpness of the phase transition for the random-cluster model with $q=2$*
- **Author(s)**: Yacine Aoun
- **Copyright**: Copyright © 2020 Yacine Aoun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03276 (`arXiv:2012.03276v1`); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes every formalizable definition, lemma, theorem, and corollary from `Short_proof_RCM.tex` (`arXiv:2012.03276v1`) inside `namespace Papers.arxiv_2012_03276` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

The development is built directly on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Integer lattice $\mathbb{Z}^d = \mathrm{Fin}\,d \to \mathbb{Z}$, $\ell_1$ and $\ell_\infty$ norms/balls/spheres, nearest-neighbor graph `SimpleGraph.intLatticeGraph`, and oriented edge boundaries `SimpleGraph.intLatticeOrientedBoundary` (`PaperLib.Combinatorics.Grid.IntLattice`, `PaperLib.Probability.Percolation.Sharpness`).
- Edge-weighted multigraph Fortuin–Kasteleyn random-cluster measures `ProbabilityTheory.weightedFKMeasure`, FKG/Holley lattice comparison `ProbabilityTheory.holley_integral_weightedFKMeasure`, and the Edwards–Sokal two-point identity `ProbabilityTheory.fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable` (`PaperLib.Probability.StatisticalMechanics.WeightedFK`).
- Random-current weights, partition functions, and the switching lemma `ProbabilityTheory.switching_lemma` (`PaperLib.Probability.StatisticalMechanics.RandomCurrent`).
- Weak-$*$ sequential compactness of probability measures `ProbabilityTheory.exists_mapClusterPt_probabilityMeasure` (`PaperLib.Probability.StatisticalMechanics.GibbsExistence`).

## Formalization Fidelity Table

| Source Item | Source Location | Lean Declaration | Status | Carriers / Hypotheses | Proof Fidelity | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| `Theorem 1` | `Short_proof_RCM.tex`, Sec. 1, lines 48–56 | `Papers.arxiv_2012_03276.sharpness_rcm_q_two`, `supercritical_inf_cluster_ge`, `subcritical_exp_decay` | Formalized (amended bound) | `d : ℕ`, `p : ℝ`, `rcInfMeasure d p 2`, `rcInfClusterEvent d`, `rcInfConnEvent d 0 x`, `intL1Norm x` | Faithful | Part (1) proves $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow \infty) \ge 1 - \sqrt{\tilde{p}_c/p} \ge \frac{p - \tilde{p}_c}{2p} > 0$ (reflecting the $1/q = 1/2$ factor in Lemma 2; see `## Formalization Notes`). Part (2) proves $\mu_{\mathbb{Z}^d, p, 2}(0 \leftrightarrow x) \le \exp(-c\|x\|_1)$ for $p < \tilde{p}_c$. |
| `Corollary 1` | `Short_proof_RCM.tex`, Sec. 1, lines 58–60 | `Papers.arxiv_2012_03276.critProb_eq_tildeCritProb` | Formalized | `d : ℕ`, `rcCritProb d 2 = rcTildeCritProb d 2` | Faithful | Deduces $p_c(2) = \tilde{p}_c(2)$ in all dimensions $d \in \mathbb{N}$ via supercritical positivity (`Theorem 1(1)`) and subcritical summability over $\partial \Lambda_n$ (`Theorem 1(2)`). |
| `Corollary 2` | `Short_proof_RCM.tex`, Sec. 1, lines 61–63 | `Papers.arxiv_2012_03276.ising_twoPoint_exp_decay`, `ising_twoPoint_exp_decay_set` | Formalized | `d : ℕ`, `β ≥ 0`, `1 - exp(-2β) < rcTildeCritProb d 2`, `fkMultiIsingExpect` | Faithful | Uses `fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable`, domain monotonicity, and `subcritical_exp_decay` to obtain uniform exponential decay $\langle \sigma_0 \sigma_x \rangle_{\Lambda_n, \beta} \le \exp(-c\|x\|_1)$. |
| `Lemma 1` (Modified Simon's inequality) | `Short_proof_RCM.tex`, Sec. 2, lines 69–74 | `Papers.arxiv_2012_03276.modified_simons_inequality_finite`, `modified_simons_inequality` | Formalized | Finite `S : Finset (Fin d → ℤ)` with `0 ∈ S`, `z ∉ S`, `p ∈ [0, 1]` | Faithful | Proves the multigraph Simon inequality via the random-current switching lemma (`simon_inequality_multigraph`), transfers to $q = 2$ FK measures via Edwards–Sokal using $\tanh(-\frac{1}{2}\log(1-p)) \le p$, and takes the weak limit $T = \Lambda_m \uparrow \mathbb{Z}^d$. |
| `Lemma 2` (Differential inequality) | `Short_proof_RCM.tex`, Sec. 2, lines 88–93 | `Papers.arxiv_2012_03276.box_crossing_deriv_ge`, `not_box_crossing_deriv_ge_unscaled` | Formalized (repaired) | `d n : ℕ`, `1 ≤ q`, `p ∈ (0, 1)`, `rcTildeCritProb d q < p` | Faithful (repaired) | Proves $\frac{1}{qp}(1 - \mu_{\Lambda_n, p, q}(0 \leftrightarrow \partial\Lambda_n)) \le \frac{d}{dp}\mu_{\Lambda_n, p, q}(0 \leftrightarrow \partial\Lambda_n)$ via the exterior exploration set $\gamma$ and domain Markov factorization; includes explicit $d = 1, n = 1, q = 2, p = 1/3$ counterexample to the missing $1/q$ factor (`## Formalization Notes`). |
| `Lemma 3` (Derivative formula) | `Short_proof_RCM.tex`, Sec. 2, lines 95–100 | `Papers.arxiv_2012_03276.hasDerivAt_rcSetMeasure_real`, `deriv_rcSetMeasure_real_eq`, `not_deriv_rcBoxMeasure_eq_unweighted_sum_cond` | Formalized (repaired) | `d : ℕ`, finite `S`, `0 < q`, `p ∈ (0, 1)`, arbitrary event `A` | Faithful (repaired) | Proves the exact derivative with single-edge variance weight $\frac{\mu(\omega_e = 1)\mu(\omega_e = 0)}{p(1-p)}$; includes explicit $d = 1, n = 1, q = 2, p = 1/2$ counterexample to the unweighted sum (`## Formalization Notes`). |

## Module Structure

- `Papers/arxiv-2012.03276.lean`: Root re-export module for `Papers.arxiv_2012_03276`.
- `Papers/arxiv-2012.03276/Defs.lean`: Boxes $\Lambda_n$, boundaries $\partial \Lambda_n$, finite-volume measures $\mu_{S, p, q}$ and $\mu_{\Lambda_n, p, q}$, connectivity events, $\varphi_{p, q}(S)$, and $\tilde{p}_c(q)$.
- `Papers/arxiv-2012.03276/DomainMonotonicity.lean`: Subgraph Holley/FKG monotonicity ($q \ge 1$) and finite-volume translation invariance.
- `Papers/arxiv-2012.03276/InfiniteVolume.lean`: Weak-$*$ cluster-point construction of $\mu_{\mathbb{Z}^d, p, q}$, cylinder domination, translation invariance, $\{0 \leftrightarrow \infty\}$, and $p_c(q)$.
- `Papers/arxiv-2012.03276/SimonInequality.lean`: Random-current proof of Simon's inequality on finite ferromagnetic multigraphs and finite-volume Lemma 1.
- `Papers/arxiv-2012.03276/DifferentialInequality.lean`: Amended Lemmas 2 and 3, exterior exploration Markov factorization, and explicit counterexamples.
- `Papers/arxiv-2012.03276/SubcriticalSharpness.lean`: Infinite-volume Lemma 1 (`modified_simons_inequality`) and subcritical exponential decay (`Theorem 1(2)`).
- `Papers/arxiv-2012.03276/MainTheorem.lean`: Grönwall/MVT integration of Lemma 2 (`Theorem 1(1)`), `Theorem 1`, `Corollary 1`, `Corollary 2`, and non-vacuity witnesses on $\mathbb{Z}^2$.
