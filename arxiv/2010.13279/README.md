# Self-Switching Markov Chains: Emerging Dominance Phenomena (`arXiv:2010.13279v2`)

Lean 4 formalization of *Self-Switching Markov Chains: Emerging dominance phenomena* by Sandro
Gallo, Giulio Iacobelli, Guilherme Ost, and Daniel Y. Takahashi.

## Source & Attribution

- **Title**: *Self-Switching Markov Chains: Emerging dominance phenomena*
- **Author(s)**: S. Gallo, G. Iacobelli, G. Ost, D.Y. Takahashi
- **Copyright**: Copyright © 2022 S. Gallo, G. Iacobelli, G. Ost, D.Y. Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.13279 (`arXiv:2010.13279v2`, revised July 2021; initial preprint October 2020); DOI: https://doi.org/10.1016/j.spa.2021.10.001; *Stochastic Processes and their Applications* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All compiled mathematical definitions, assumptions, lemmas, propositions, theorems, remarks, and
model instantiations in `SSCM_Revised_version.tex` (`arXiv:2010.13279v2`)
are formally proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` placeholders and zero custom axioms:

- **SSMC Model & Renewal Law of Large Numbers (Section 2.1)**: coupled transition dynamics
  (`ssmcKernel`), stopping/inter-switching times, Remark 1 (i.i.d. renewal blocks), Assumption 1
  integrability, and Proposition 1 (almost-sure strong law of large numbers for the empirical
  environment occupation measure).
- **Emerging Dominance & Metastability Framework (Section 2.2 & Appendix A)**: weak convergence of
  $\widehat{P}_N$ to Dirac mixtures, bounded-mean exclusion, Lemma 1 (Key Lemma) and Remark 6
  (Condition (A')), finite-support dominance (Theorem 1), generalized Laplace principle (Remark 2)
  and unique exponential peak (Theorem 2), one-dimensional boundary and interior two-point Laplace
  criteria (Theorem 3 and Remark 3), monotone rescaling non-dominance (Theorem 4),
  divergent-integral concentration, and Theorem 5 (the Fernández–Manzo–Nardi–Scoppola 2015
  non-reversible metastability theorem, Theorem 2.7 in FMNS 2015, proved unconditionally from
  Markov-kernel pathwise approximate memorylessness).
- **SSERW Models (Section 3 & Appendices A–B)**: discrete nearest-neighbor potentials (Section 3.1),
  closed-form expected switching times, uniform logarithmic scaling (Lemma 2, Lemma 3), full
  classification of emerging dominance vs. non-dominance, Remark 4 (optimality of Condition (1) of
  Theorem 1), Remark 5 (single-well exit probabilities), metastability, and hitting-time cut-off
  for the **flat-potential** (Proposition 2), **single-well** (Proposition 3, Theorem 6), and
  **alternating-wells** (Proposition 4, Theorem 7) models.
- **Discrepancies and non-theorem prose boundaries**: Six local statement/proof discrepancies
  (1-step reset timing in Section 2.1, continuity hypothesis in Remark 2, peak-density positivity
  $g_\mu(\theta^*_i) > 0$ in Theorem 3 and Remark 3, $N=1$ non-monotonicity of $h_N$ in Section
  3.5/Appendix B, swapped $\theta \leftrightarrow 1-\theta$ parameter in the Appendix A.3 Claim bound,
  and endpoint trapping at $\theta \in \{0, 1\}$ in Theorem 7) plus the non-$C^1$ cusp of $h$ at
  $1/2$ in the symmetric two-point case of Section 3.5 are documented with compiling counterexamples
  and repaired theorems under `## Formalization Notes` below. Prose references in Section 3 (lines
  730, 960, 1147) mentioning the classical Erdős–Kac (1946) scaling limit at $\theta = 1/2$ and
  open future directions in Section 4 are outside the paper's numbered theorems and are not
  formalized.

## Formalization Notes

The notes below record minor local discrepancies identified while formalizing
`SSCM_Revised_version.tex` (`arXiv:2010.13279v2`, DOI `https://doi.org/10.1016/j.spa.2021.10.001`).
Every item (together with a non-differentiability witness for the $C^1$ regularity note on line
1111) includes a compiling Lean 4 counterexample on the paper's intended carriers satisfying all
standing assumptions, alongside the repaired theorem proved in `Papers/arxiv_2010_13279/`.

1. **Reset timing in coupled SSMC transition law vs. Remark 1 and Proposition 1
   (`SSCM_Revised_version.tex:189-197`, `SSCM_Revised_version.tex:253-264`)**: Literally reading
   the transition specification sets
   $(X_i, \eta_i) \mid (X_{<i}, \eta_{<i}) \sim \delta_{x_0} \otimes \mu$ whenever $x_{i-1} \in T$.
   Under $S_0 := 0$ and $S_i := \inf\{n > S_{i-1} : X_n \in T\}$, after hitting $T$ at time $S_1$,
   the chain stays deterministically at $X_{S_1+1} = x_0 \notin T$ and only takes its first
   $Q^{(\eta_{S_1+1})}(x_0, \cdot)$ step at time $S_1 + 2$, forcing $\tau_2 \ge 2$ almost surely
   while $\tau_1 = 1$ is possible. `Papers.arxiv_2010_13279.erratum1_ssmcDelayedKernel_not_identDistrib`
   (`Papers/arxiv_2010_13279/OccupationLLN.lean`) exhibits a 3-state irreducible chain on
   `Fin 3 × Bool` under `ssmcDelayedLaw` proving
   `¬ IdentDistrib (interSwitchingTime {2} 2) (interSwitchingTime {2} 1)` and
   `∫⁻ τ_2 ≥ 2 ≠ 3/2 = ∫⁻ τ_1`. The repaired formalization `ssmcKernel` and `ssmcLaw`
   (`Papers/arxiv_2010_13279/Defs.lean`) resamples $\theta' \sim \mu$ and immediately advances one
   step from $x_0$ via $Q^{(\theta')}(x_0, \cdot)$, yielding i.i.d. renewal blocks
   (`iIndepFun_blockPair_ssmcLaw`, `identDistrib_blockPair_ssmcLaw`) and Proposition 1
   (`ssmc_ae_tendsto_empiricalOccupation_of_continuous`).

2. **Continuity hypothesis in Remark 2 (`SSCM_Revised_version.tex:461-472`)**: Remark 2 states the
   generalized Laplace principle assuming only that $\theta^*$ is the unique global maximizer of
   $g$ in $\mathrm{supp}(\mu)$ and $g$ is continuous at $\theta^*$. Without continuity of $g$
   elsewhere on $\mathrm{supp}(\mu)$, $g$ can approach $g(\theta^*)$ away from $\theta^*$.
   `Papers.arxiv_2010_13279.erratum2_laplace_discontinuous_counterexample`
   (`Papers/arxiv_2010_13279/LaplaceDominance.lean`) constructs measurable $g : [0,1] \to \mathbb{R}$
   with unique global maximum at $0$ and `ContinuousAt g 0` for which the Laplace ratio for
   $f(\theta) = \theta$ does not converge to $0$. The repaired theorem
   `generalized_laplace_principle` assumes `ContinuousOn g (Measure.support μ)`.

3. **Peak-density positivity in Theorem 3 (`SSCM_Revised_version.tex:478-496`) and Remark 3
   (`SSCM_Revised_version.tex:506-519`)**: Neither Theorem 3 nor Remark 3 explicitly states
   $g_\mu(\theta^*_i) > 0$, assuming only that $\mu$ has continuous Lebesgue density $g_\mu$ on
   $[a, b]$ and $\{\theta^*_1, \theta^*_2\} \subseteq \mathrm{supp}(\mu)$. However, continuous
   $g_\mu \ge 0$ with $\mathrm{supp}(\mu) = [a, b]$ allows $g_\mu(\theta^*_1) = 0$ (e.g.,
   $g_\mu(\theta) = 3\theta^2$ on $[0, 1]$ with peaks $\{0, 1\}$, or
   $g_\mu(\theta) = \frac{3}{28}(\theta + 1)^2$ on $[-2, 2]$ with interior peaks $\{-1, 1\}$), in
   which case $\widehat{P}_N \Rightarrow \delta_{\theta^*_2}$ rather than a positive-weight mixture
   at $\{\theta^*_1, \theta^*_2\}$.
   `Papers.arxiv_2010_13279.two_point_boundary_zero_density_counterexample`
   (`Papers/arxiv_2010_13279/TwoPointBoundaryLaplace.lean`) and
   `Papers.arxiv_2010_13279.two_point_interior_zero_density_counterexample`
   (`Papers/arxiv_2010_13279/TwoPointInteriorLaplace.lean`) formalize both counterexamples under
   every literal hypothesis of Theorem 3 and Remark 3, while `emergingDominance_two_point_boundary`
   and `emergingDominance_two_point_interior` prove the repaired criteria with `0 < g_μ a, 0 < g_μ b`
   and `0 < g_μ θ₁, 0 < g_μ θ₂`.

4. **Non-monotonicity of `h_N` at `N = 1` in Section 3.5 (`SSCM_Revised_version.tex:1097`) and
   Appendix B Lemma 3 (`SSCM_Revised_version.tex:2314-2324`)**: Line 1097 states that
   $h_N(\theta) = N^{-1}\log m_N(\theta)$ is decreasing on $(0, 1/2]$ and increasing on $[1/2, 1)$
   for every $N \ge 1$. At $N = 1$, $m_1(\theta) = \frac{2}{1 - 2\theta(1-\theta)}$ increases from
   $2$ to $4$ on $(0, 1/2]$. `Papers.arxiv_2010_13279.erratum_aw_monotone_N1`
   (`Papers/arxiv_2010_13279/AlternatingWellsMetastability.lean`) proves
   `awMean 1 ⟨1 / 4, _⟩ < awMean 1 ⟨1 / 2, _⟩` ($16/5 < 4$). The repaired proof
   `tendstoUniformlyOn_aw_scaledLogMean` (`AlternatingWellsLimit.lean`) establishes Appendix Lemma 3
   for all $N \ge 1$ directly from two-sided polynomial bounds (`awMean_two_sided_bound`).

5. **Failure of $C^1$ regularity at $1/2$ in Section 3.5 Case $a^* = 1 - b^*$
   (`SSCM_Revised_version.tex:1111`)**: When $0 < a^* < 1/2 < b^* < 1$ with $a^* = 1 - b^*$, line
   1111 invokes Theorem 3 on $[a^*, b^*]$, even though $h(\theta) = |\log((1-\theta)/\theta)|$ has
   left derivative $-4$ and right derivative $+4$ at $1/2$.
   `Papers.arxiv_2010_13279.awLimitPotentialReal_not_differentiableAt_half`
   (`Papers/arxiv_2010_13279/AlternatingWellsDominance.lean`) proves
   `¬ DifferentiableAt ℝ awLimitPotentialReal (1 / 2)`, while `aw_emergingDominance_two_point`
   proves the Section 3.5 two-point dominance result directly from
   `emergingDominance_Icc_of_two_maxima` and reflection symmetry `awMeanReal_symm`.

6. **Swapped parameter in Appendix A.3 Claim upper bound
   (`SSCM_Revised_version.tex:2214-2244`)**: Lines 2234–2244 interchange $\theta$ and $1 - \theta$
   relative to the Claim on lines 2214–2233 and conclude
   $\max_x \mathbb{E}^{\mathrm{aw}}_{x,\delta_\theta}[\tau_{\{-2N,0,2N\}}] \le N / |2\theta - 1|$
   globally across $[-2N, 2N]$, whereas on the well half the expectation grows exponentially in $N$.
   `Papers.arxiv_2010_13279.erratum_aw_claim_bound`
   (`Papers/arxiv_2010_13279/AlternatingWellsMetastability.lean`) proves at $N = 2$, $\theta = 3/4$,
   and $x = -2$ that $\mathbb{E}^{\mathrm{aw}}_{-2,\delta_{3/4}}[\tau_{\{-4,0,4\}}] = 8 > 4$.
   `AlternatingWellsLimit.lean` proves the $N/|2\theta - 1|$ bound on the peak half
   (`aw_toReal_meanSetHittingTime_union_origin_le_of_mul_pos`) and uniformly across $[-2N, 2N]$ for
   hitting $\{-2N, -N, 0, N, 2N\}$ (`aw_toReal_meanSetHittingTime_union_wells_le`).

7. **Endpoint failure of alternating-wells metastability in Theorem 7
   (`SSCM_Revised_version.tex:1140-1145`)**: Theorem 7 is stated for
   $\theta \in [0, 1] \setminus \{1/2\}$, including $\theta = 0$ and $\theta = 1$, where the walk
   traps forever between $N$ and $N+1$ (resp. $-N-1$ and $-N$) and never hits $\{-2M, 2M\}$.
   `Papers.arxiv_2010_13279.erratum_aw_endpoint_not_metastable`
   (`Papers/arxiv_2010_13279/AlternatingWellsMetastability.lean`) proves both
   `¬ IsMetastableState ... 0` and `¬ IsMetastableState ... 1`, while `aw_isMetastableState` proves
   Theorem 7 for all $\theta \in (0, 1) \setminus \{1/2\}$ (consistent with line 630 and
   Proposition 4).

## Module Map

### Reusable Library Prerequisites (`PaperLib/`)

- `PaperLib/Probability/MarkovChain/Metastability/Basic.lean`: `IsAsymptoticallyExponential`,
  `HasAsymptoticCutoff`, weak convergence to `expMeasure 1`, mutual exclusivity, and Markov-kernel
  entrance specializations (`Kernel.IsMetastableSeq`, `Kernel.HasHittingCutoffSeq`).
- `PaperLib/Probability/MarkovChain/Metastability/Pathwise.lean`: unconditional proof of the
  Fernández–Manzo–Nardi–Scoppola (2015) pathwise approximate memorylessness and non-reversible
  metastability criteria (`Kernel.isMetastableSeq_of_return_or_hit_tail`,
  `Kernel.isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero`).

### Paper Formalization (`Papers/arxiv_2010_13279/`)

- `Defs.lean`: `envKernel`, `ssmcDelayedKernel`, `ssmcKernel`, `ssmcLaw`, `switchingTime`,
  `interSwitchingTime`, `meanSwitchingTime`, `empiricalOccupation`, `occupationMeasure`,
  `occupationProbMeasure`, `IsEmergingDominance`, `scaledLogMean`, `IsMetastableState`,
  `HasCutoffState`, `nearestNeighborPotential`, `sserwBox`, `flatPotentialKernel`,
  `singleWellKernel`, `singleWellZKernel`, and `alternatingWellsKernel`.
- `RenewalBlocks.lean`: finite irreducible hitting finiteness, Assumption 1 integrability, renewal
  block measurability, and first-cycle expectation factorization (Remark 1).
- `RenewalOccupation.lean`: almost-sure block constancy, mutual independence and identical
  distribution of renewal blocks (Remark 1), and Theorem 5 (FMNS metastability bridges).
- `OccupationLLN.lean`: Proposition 1 (`ssmc_ae_tendsto_empiricalOccupation_of_continuous`) and
  delayed-reset counterexample (`erratum1_ssmcDelayedKernel_not_identDistrib`).
- `KeyLemma.lean`: bounded-mean exclusion, Lemma 1 (`keyLemma`, `keyLemma_of_liminf_limsup`), and
  Remark 6 (`conditionA_of_sup_inf_ratio`).
- `LaplaceDominance.lean`: Theorem 1 (`emergingDominance_of_finite_support`), Remark 2
  (`generalized_laplace_principle`), Theorem 2 (`emergingDominance_of_unique_max`), Theorem 4
  (`not_isEmergingDominance_of_monotone_div`), divergent-integral concentration, and discontinuous
  Laplace counterexample (`erratum2_laplace_discontinuous_counterexample`).
- `TwoPointBoundaryLaplace.lean`: two-point `Icc a b` Laplace wrapper, Theorem 3
  (`emergingDominance_two_point_boundary`), and zero-density boundary counterexample
  (`two_point_boundary_zero_density_counterexample`).
- `TwoPointInteriorLaplace.lean`: Remark 3 (`emergingDominance_two_point_interior`) and
  zero-density interior counterexample (`two_point_interior_zero_density_counterexample`).
- `FlatPotentialHitting.lean`: discrete potentials (Section 3.1), finite-box Poisson/superharmonic
  uniqueness helpers, and flat-potential expected hitting time (Section 3.3) and exit probability.
- `FlatPotentialDominance.lean`: flat-potential emerging dominance, non-dominance, Remark 4
  (`flatPotential_remark4_ratio_tendsto`, `flatPotential_remark4_not_isEmergingDominance`),
  Bernoulli-coupling cut-off infrastructure, and Proposition 2 (`flatPotential_hasCutoffState`,
  `flatPotential_ae_hittingAfter_div_tendsto_one`).
- `SingleWellHitting.lean`: Proposition 3 (`singleWell_meanSwitchingTime_eq`), Remark 5
  (`singleWell_hitBeforeProb_right`, `singleWell_hitBeforeProb_left`), radial symmetry, origin
  maximality, and Appendix Lemma 2 (`tendstoUniformlyOn_singleWell_scaledLogMean`).
- `SingleWellDominance.lean`: single-well dominance/non-dominance regimes, Theorem 6(i)
  metastability (`singleWell_isMetastableState`), and Theorem 6(ii) cut-off
  (`singleWell_hasCutoffState`, `singleWell_ae_hittingAfter_div_tendsto_one`).
- `AlternatingWellsHitting.lean`: Proposition 4 (`aw_meanSwitchingTime_eq`) and reflection symmetry.
- `AlternatingWellsLimit.lean`: return-or-hit comparisons (Appendix A.3 Claim and repaired
  five-point well bound), and Appendix Lemma 3 (`tendstoUniformlyOn_aw_scaledLogMean`).
- `AlternatingWellsDominance.lean`: alternating-wells dominance regimes for $a^* \neq 1 - b^*$ and
  $a^* = 1 - b^*$ (`aw_emergingDominance_two_point`, `aw_emergingDominance_uniform`), plus
  `awLimitPotentialReal_not_differentiableAt_half`.
- `AlternatingWellsMetastability.lean`: Theorem 7 (`aw_isMetastableState`) on $(0, 1) \setminus \{1/2\}$
  and counterexamples (`erratum_aw_monotone_N1`, `erratum_aw_claim_bound`,
  `erratum_aw_endpoint_not_metastable`).

## Building and Checking

```bash
lake build Papers_arxiv_2010_13279
```
