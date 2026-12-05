# The Wasserstein Proximal Gradient Algorithm

Lean 4 formalization of *"The Wasserstein Proximal Gradient Algorithm"* (`arXiv:2002.03035v3`) in
`namespace Papers.arxiv_2002_03035`, proved under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Formalization Notes

Companion formalization notes for Adil Salim, Anna Korba, and Giulia Luise, *"The Wasserstein
Proximal Gradient Algorithm"*, `arXiv:2002.03035v3` (2020), formalized under standard Lean axioms.

### 1. Extended-Real Codomain of the Brenier Potential in Theorem 1(1)

- **Source location**: `Preliminaries.tex`, line 31, Theorem 1(1), in `arXiv:2002.03035v3`.
- **Source statement**: For $\mu \in \mathcal{P}_2^r(\mathcal{X})$ and $\nu \in \mathcal{P}_2(\mathcal{X})$
  on $\mathcal{X} = \mathbb{R}^d$, item 1 states that *"there exists a convex function
  $f : \mathcal{X} \to \mathbb{R}$ such that $T_\mu^\nu = \nabla f$ $\mu$-a.e."*
- **Mathematical note**: In the cited reference (Ambrosio, Gigli, and Savaré, *Gradient Flows: In
  Metric Spaces and in the Space of Probability Measures*, 2008, Section 6.2.3, Theorem 6.2.4), the
  Brenier potential takes values in the extended real line $(-\infty, +\infty]$ and is proper,
  lower semicontinuous, convex, and finite (hence differentiable) $\mu$-almost everywhere. When
  $\mu \in \mathcal{P}_2^r(\mathbb{R}^d)$ has bounded support and $\nu \in \mathcal{P}_2(\mathbb{R}^d)$
  has unbounded support with divergent transport slope at the boundary of $\mathrm{supp}(\mu)$, the
  potential cannot be extended to a finite convex function on all of $\mathbb{R}^d$: every globally
  finite convex function on $\mathbb{R}^d$ is locally Lipschitz on compact sets, so its gradient is
  bounded on bounded subsets, whereas $T_\mu^\nu$ can be unbounded on $\mathrm{supp}(\mu)$ while
  remaining square-integrable with respect to $\mu$. For instance, on $\mathcal{X} = \mathbb{R}^1$,
  let $\mu \in \mathcal{P}_2^r(\mathbb{R}^1)$ be the uniform distribution on $(0, 1)$ and let
  $\nu = T_\# \mu \in \mathcal{P}_2(\mathbb{R}^1)$ be the pushforward of $\mu$ by
  $T(t) = -t^{-1/3}$ (the derivative on $(0, 1)$ of the convex function
  $u(t) = -\frac{3}{2} t^{2/3}$ on $[0, \infty)$, extended by $+\infty$ for $t < 0$). Since
  $\int_0^1 t^{-2/3}\,dt = 3 < \infty$, $\nu$ has finite second moment and $T_\mu^\nu(t) = -t^{-1/3}$
  for $\mu$-almost every $t \in (0, 1)$, yet $\lim_{t \downarrow 0} T_\mu^\nu(t) = -\infty$
  precludes any globally finite convex $f : \mathbb{R}^1 \to \mathbb{R}$ from satisfying
  $\nabla f = T_\mu^\nu$ $\mu$-almost everywhere (since monotonicity of convex slopes would force
  $f'_{-}(0) \le -t^{-1/3}$ for arbitrarily small $t > 0$). None of the downstream results in
  Sections 3–5 require $f$ to be finite outside $\mathrm{supp}(\mu)$.
- **Formalized counterexample and amended statements** (`Papers/arxiv_2002_03035/Preliminaries.lean`):
  - Counterexample under all standing assumptions of Theorem 1:
    `Papers.arxiv_2002_03035.not_exists_real_convex_brenier_potential`.
  - General extended-real Brenier potential (`f : EuclideanSpace ℝ (Fin d) → EReal`, proper, lower
    semicontinuous, convex, finite and differentiable `μ`-almost everywhere):
    `Papers.arxiv_2002_03035.brenier_theorem`.
  - Globally finite real potential (`f : EuclideanSpace ℝ (Fin d) → ℝ`) when `ν` has bounded
    support: `Papers.arxiv_2002_03035.brenier_potential_real_of_bounded_support`.

## Source & Attribution

- **Title**: *The Wasserstein Proximal Gradient Algorithm*
- **Author(s)**: Adil Salim, Anna Korba, Giulia Luise
- **Copyright**: Copyright © 2020 Adil Salim, Anna Korba, Giulia Luise (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.03035 (`arXiv:2002.03035v3`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the variational definitions, standing assumptions, discrete forward-backward
operators, non-asymptotic descent and Evolution Variational Inequality (EVI) convergence theorems,
and multidimensional Gaussian–Boltzmann sampling instantiation of `arXiv:2002.03035v3` on the
quadratic Wasserstein space `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` (`P₂(ℝᵈ)`):

- **Axiomatic foundation**: All declarations in `Papers/arxiv_2002_03035/` are proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axiomatized megatheorems.
- **Discrete vs. continuous-time motivation (Section 2.3)**: Section 2.3 of `Preliminaries.tex`
  informally recalls continuous-time Euclidean differential inclusions $\dot{x}(t) \in -\partial G(x(t))$
  and Wasserstein continuity-equation gradient flows to motivate time discretizations. All
  mathematical definitions and discrete variational schemes used in the paper's results—Euclidean
  subdifferentials and proximity operators (`euclidProx`), generalized geodesic convexity
  (`IsGenGeodesicallyConvex`), strong Fréchet subdifferentials (`strongSubdiff`), the
  Jordan–Kinderlehrer–Otto (JKO) operator (`jko`), and the equivalence of forward-backward Euler
  steps with proximal-gradient updates (`forward_backward_iff_euclidProx`)—are formalized in full.
- **Analytical vs. empirical simulation figures (Section 5 & Appendices A–B)**: Section 5 (`Exp.tex`)
  and Appendix A (`proofs.tex`, Section A) illustrate convergence empirically via particle
  histograms and Wasserstein decay plots (bundled under `Simulations/` in the arXiv LaTeX archive),
  while Appendix B (`proofs.tex`, Section B) provides informal motivational examples of internal
  energies and infinite-width neural network objectives. The complete analytical Gaussian–Boltzmann
  composite optimization problem underlying Section 5 and Appendix A—quadratic potential
  $F(x) = \frac{1}{2}\lVert x\rVert^2$, Boltzmann negative entropy
  $\mathcal{H}(\mu) = \mathrm{Ent}_{\mathrm{Leb}}(\mu)$, Kullback–Leibler decomposition
  $\mathcal{G}(\mu) = \mathrm{KL}(\mu \mid \mathcal{N}(0, I_d)) - \frac{d}{2}\log(2\pi)$,
  verification of Assumptions A1–A2 ($L = \lambda = 1$) and B1–B3, unique global optimality of
  $\mu_\star = \mathcal{N}(0, I_d)$, and non-asymptotic $\mathcal{O}(1/n)$ KL and $(1 - \gamma)^n$
  quadratic Wasserstein convergence from isotropic Gaussian initializations
  $\mathcal{N}(m_0, \sigma_0^2 I_d)$ in arbitrary dimension $d$—is formalized in
  `Papers/arxiv_2002_03035/Examples.lean`.
- **Source statement note (`## Formalization Notes`)**: In Theorem 1(1) (`Preliminaries.tex`, line 31), the
  Brenier potential is written with codomain $\mathbb{R}$ rather than the extended real line
  $(-\infty, +\infty]$ (finite and differentiable $\mu$-almost everywhere, as in Ambrosio, Gigli,
  and Savaré, Section 6.2.3). Both the general extended-real statement (`brenier_theorem`), a
  one-dimensional counterexample to global real-valuedness on unbounded-support targets
  (`not_exists_real_convex_brenier_potential`), and global real-valuedness for bounded-support
  targets (`brenier_potential_real_of_bounded_support`) are formalized in
  `Papers/arxiv_2002_03035/Preliminaries.lean` and documented in `## Formalization Notes`.

## Module Overview

| File | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2002_03035/Preliminaries.lean` | Section 2 (`Preliminaries.tex`) | Regular measures $\mathcal{P}_2^r(\mathbb{R}^d)$ (`IsRegularWasserstein`), $L^2(\mu)$ inner product and pushforward transfer lemmas (`l2Inner`, `l2NormSq`, `pushforwardL2`), Kantorovich coupling infimum (`dist_sq_eq_sInf_couplings`), Brenier's Theorem 1 (`otMap`, `brenier_theorem`, `brenier_formula`, `otMap_ae_eq_gradient_of_convex`, `otMap_comp_otMap_ae_eq_id`), Euclidean proximity calculus (`euclidProx`, `forward_backward_iff_euclidProx`), generalized geodesic convexity (`IsGenGeodesicallyConvex`), strong Fréchet subdifferentials (`strongSubdiff`), and the JKO operator (`jko`). |
| `Papers/arxiv_2002_03035/Algorithm.lean` | Sections 1 & 3 (`Introduction.tex`, `Algorithm.tex`) | Potential energy $\mathcal{E}_F$ (`potentialObj`), composite objective $\mathcal{G} = \mathcal{E}_F + \mathcal{H}$ (`compositeObj`), standing potential assumptions (`AssumptionA1`, `AssumptionA2`), standing regularizer assumptions (`AssumptionB1`, `AssumptionB2`, `AssumptionB3`), forward gradient pushforward (`forwardMap`, `forwardStep`), and Forward-Backward Euler trajectories (`IsFBSequence`, `AssumptionB2.exists_isFBSequence`). |
| `Papers/arxiv_2002_03035/Analysis.lean` | Section 4 & Appendices C–K (`Analysis.tex`, `proofs.tex`) | Forward optimal-transport characterization (Lemma 2, `lem_forward`), JKO domain/regularity/subgradient optimality and trajectory uniqueness (Lemma 3, `lem_jko`, `unique_isFBSequence`, `existsUnique_isFBSequence_of_assumptionB2`), generalized geodesic subgradient inequality (Lemma 4, `lem_general_geo_cvx`), nonconvex descent inequality (Theorem 5, `thm_descent`, `compositeObj_mu_succ_le`), proximal and gradient EVIs (Lemmas 6–7, `lem_evi_prox`, `lem_evi_grad`), composite discrete EVI (Proposition 8, `prop_evi`), EVI at global minimizers (Theorem 9, `thm_evi`), $\mathcal{O}(1/n)$ convex convergence rate (Corollary 10, `cor_cvx`), and $(1 - \gamma\lambda)^n$ linear Wasserstein contraction (Corollary 11, `cor_scvx`). |
| `Papers/arxiv_2002_03035/Examples.lean` | Section 5 & Appendix A (`Exp.tex`, `proofs.tex`) | Quadratic potential $F(x) = \frac{1}{2}\lVert x\rVert^2$ (`quadPotential`), Boltzmann negative entropy (`negEntropyObj`), isotropic Gaussians $\mathcal{N}(m, \sigma^2 I_d)$ and standard Gaussian $\mu_\star = \mathcal{N}(0, I_d)$ (`gaussianWasserstein`, `stdGaussianWasserstein`), proofs of Assumptions A1–A2 and B1–B3, KL divergence identity (`compositeObj_quadPotential_negEntropyObj_eq_klDiv_add`), unique global optimality of $\mu_\star$ (`isMinOn_stdGaussianWasserstein`, `compositeObj_eq_min_iff_eq_stdGaussianWasserstein`), joint non-vacuity (`sampling_problem_assumptions_satisfied`), and end-to-end KL and Wasserstein convergence rates (`existsUnique_isFBSequence_quadPotential_negEntropyObj`, `sampling_fb_convergence`, `gaussian_sampling_fb_convergence`). |
| `## Formalization Notes` | Theorem 1(1) note | Documents the extended-real codomain of the Brenier potential in Theorem 1(1) (`Preliminaries.tex:31`) alongside `not_exists_real_convex_brenier_potential`, `brenier_theorem`, and `brenier_potential_real_of_bounded_support`. |
