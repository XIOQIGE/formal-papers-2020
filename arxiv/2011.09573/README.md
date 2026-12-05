# Learning Recurrent Neural Net Models of Nonlinear Systems (`arXiv:2011.09573v4`)

Lean 4 formalization of the sound definitions, examples, and technical lemmas of Joshua Hanson,
Maxim Raginsky, and Eduardo Sontag, *Learning Recurrent Neural Net Models of Nonlinear Systems*
(`arXiv:2011.09573v4`), together with formal disproofs of Theorem 3.1 (`thm:riskbound`),
Theorem 3.2 (`thm:main`), and two remaining invalid bounds in the Section 4 proofs.

All results in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

> **Scope note (Refuted Main Results):** Both main theorems in `arXiv:2011.09573v4`
> (`RNN_PAC_arxiv_corr.tex`) — Theorem 3.1 (`thm:riskbound`) and Theorem 3.2 (`thm:main`) —
> still do not hold as stated under all standing and local hypotheses, because the second term
> $2|c||b|e^{\|A\|T}\omega_{\mathcal{U}}(2T/\sqrt{k})$ (respectively
> $2M^2 e^{MT}\omega_{\mathcal{U}}(2T/\sqrt{k})$) omits the factor $T$ from Lemma 4.3
> (`eq:HLip`), and the proof of Theorem 3.2 additionally relies on an unproved/false range bound
> on the empirical loss $g_{\Sigma,\xi}$. All sound definitions, Section 2 input/system examples,
> Lemmas 4.1–4.4, the `v4` Taylor $k$-jet identity and grid discretization bound, a repaired
> Theorem 3.1 risk bound with $T$ restored, joint non-vacuity witnesses, and explicit disproofs
> of Theorems 3.1 and 3.2 are formalized below; see `## Refuted Key Results` and
> `## Formalization Notes`.

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`RNN_PAC_arxiv_corr.tex` of Joshua Hanson, Maxim Raginsky, and Eduardo Sontag, *Learning
Recurrent Neural Net Models of Nonlinear Systems* (`arXiv:2011.09573v4`). All refutations and
non-vacuity witnesses below are formally verified in Lean 4 under standard Lean axioms.

### Joint Non-Vacuity of Standing Hypotheses

- `Papers.arxiv_2011_09573.exists_standing_assumptions_witness` proves that for every horizon
  $T > 0$ and Borel measurable structure on $C([0, T])$, Assumptions 2.1, 2.2, and 2.3
  (`as:equicontinuous`, `as:outputs`, `as:bibo`), Borel probability support $\mu(\mathcal{U}^c)
  = 0$, nontriviality ($R > 0$ and $\exists u \in \mathcal{U},\, \mathsf{F} u \neq 0$), and the
  sample-size condition $N \ge k(6 n^6 + 10 n^3 \log_2 k)$ hold jointly on a concrete Fourier
  input class and nonzero RNN input-output map.
- `Papers.arxiv_2011_09573.stateSpace_nontrivial_witness` verifies the Section 2 affine
  state-space example ($\dot{x} = f(x) + g(x) u$, $y = h(x)$) satisfies Assumptions 2.2 and 2.3
  on `fourierInputClass`.

### Verified Discrepancies (`arXiv:2011.09573v4`)

### 1. Proof Lipschitz bound $\|\mathsf{F}_{\Sigma,\xi}\|_{\mathrm{Lip}} \le |c||b|e^{\|A\|T}$ (`RNN_PAC_arxiv_corr.tex:451`, `arXiv:2011.09573v4`)

- **Compiled statement**: Section 4.2 (`RNN_PAC_arxiv_corr.tex:451`) asserts
  $\|\mathsf{F}_{\Sigma,\xi}\|_{\mathrm{Lip}} \le |c||b|e^{\|A\|T}$ from Lemma 4.3 (`eq:HLip`).
- **Mathematical reason**: Lemma 4.3 (`eq:HLip`) yields
  $\|\mathsf{F}_{\Sigma,\xi}\|_{\mathrm{Lip}} \le \frac{|c||b|}{\|A\|}(e^{\|A\|T} - 1) \le
  |c||b| T e^{\|A\|T}$, which carries an essential factor of $T$ when $T > 1$. For $T = 3$,
  $n = 1$, $\Sigma = (0, 1, 1)$, $\xi = 0$, $u_1 \equiv 0$, and $u_2 \equiv 1$, we have
  $\|u_2 - u_1\|_\infty = 1$ and $\|\mathsf{F}_{\Sigma,\xi} u_2 - \mathsf{F}_{\Sigma,\xi} u_1\|_\infty
  = 3 \tanh 1 \ge 3/2 > 1 = |c||b|e^{\|A\|T}$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2011_09573.refute_rnn_lip_without_T`.

### 2. Claimed range bound on the ERM loss $g_{\Sigma,\xi}$ (`RNN_PAC_arxiv_corr.tex:489-497`, `arXiv:2011.09573v4`)

- **Compiled statement**: Section 4.3 (`RNN_PAC_arxiv_corr.tex:489-497`) claims that without loss
  of generality $0 \le g_{\Sigma,\xi}(\cdot) \le M(M + \sqrt{n} T) + \gamma_{\mathsf{F}}(R)$,
  invoking $\|B_k \mathsf{F}_{\Sigma,\xi} v\|_\infty \le \|\mathsf{F}_{\Sigma,\xi} v\|_\infty \le
  M(M + \sqrt{n} T)$.
- **Mathematical reason**: Because $g_{\Sigma,\xi}$ evaluates the Taylor $k$-jet
  $(\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi})(\mathsf{S}_k u)$ rather than the Bernstein
  polynomial $B_k \mathsf{F}_{\Sigma,\xi} B_{k-1} u$, it is not bounded by
  $\|\mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty$. Already at $T = 1$, $n = 1$, $k = 2$,
  $M = 10$, $\Sigma = (0, 10, 10)$, $\xi = 0$, $u(t) = 10 t$, $\mathsf{F} \equiv 0$, we have
  $g_{\Sigma,\xi} = 500 > 110 = M(M + \sqrt{n} T) + \gamma_{\mathsf{F}}(R)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2011_09573.refute_erm_loss_range_bound`.

### 3. Theorem 3.1 (`thm:riskbound`, `RNN_PAC_arxiv_corr.tex:223-231`, `arXiv:2011.09573v4`)

- **Compiled statement**: Under Assumptions 2.1 and 2.2, for any $\Sigma = (A, b, c)$, $\xi$,
  and $k \ge 2$,
  $$\mathcal{L}(\mathsf{F}_{\Sigma,\xi}) \le 2\omega_{\mathcal{Y}}\!\left(\frac{T}{\sqrt{k}}\right)
  + 2|c||b|e^{\|A\|T}\omega_{\mathcal{U}}\!\left(\frac{2T}{\sqrt{k}}\right)
  + 4|c| T e^{\|A\|T} \sqrt{\frac{n}{k}}
  + \mathbf{E}_\mu\!\left[\|J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u -
  \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty\right]
  + \mathbf{E}_\mu\!\left[\|(\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi} \circ \mathsf{S}_k) u
  - (\mathsf{S}^*_{k+1} \circ \mathsf{S}_{k+1} \circ \mathsf{F}) u\|_\infty\right].$$
- **Mathematical reason**: Although `v4` supplies the factor $4$ and the Taylor-jet remainder
  term $\mathbf{E}_\mu[\|J^k_0 \mathsf{F}_{\Sigma,\xi} B_{k-1} u - \mathsf{F}_{\Sigma,\xi}
  B_{k-1} u\|_\infty]$, the second term $2|c||b|e^{\|A\|T}\omega_{\mathcal{U}}(2T/\sqrt{k})$
  still omits the factor $T$ from Lemma 4.3 (`eq:HLip`). On $T = 20$, $n = 1$, $k = 10000$,
  $\mathcal{U} = \{u_0\}$ with $u_0(t) = \sin^2(9999\pi t / 20)$, $\mu = \delta_{u_0}$,
  $\mathsf{F} \equiv 0$, and $\Sigma = (0, 1, 1)$, $\xi = 0$, all of Assumptions 2.1, 2.2, and
  2.3 hold, $B_{9999}(u_0) = 0$ so the fourth and fifth terms vanish,
  $\mathcal{L}(\mathsf{F}_{\Sigma,\xi}) \ge 5$, while the right-hand side is at most
  $2 + 0.8 = 2.8$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2011_09573.refute_thm_riskbound`.
- **Sound repaired analogue**: `Papers.arxiv_2011_09573.sound_thm_riskbound` proves the
  `v4` decomposition with the factor $T$ restored in the $\omega_{\mathcal{U}}$ term.

### 4. Theorem 3.2 (`thm:main`, `RNN_PAC_arxiv_corr.tex:241-254`, `arXiv:2011.09573v4`)

- **Compiled statement**: Under Assumptions 2.1–2.3 and $N \ge k(6 n^6 + 10 n^3 \log_2 k)$,
  for an ERM minimizer $(\hat{\Sigma}, \hat{\xi}) \in \mathcal{F}(M)$ of `eq:RNN_ERM`, with
  probability at least $1 - \delta$,
  $$\mathcal{L}(\hat{\mathsf{F}}) \le 4\omega_{\mathcal{Y}}\!\left(\frac{T}{\sqrt{k}}\right)
  + 2 M^2 e^{MT} \omega_{\mathcal{U}}\!\left(\frac{2T}{\sqrt{k}}\right)
  + 6 M T e^{MT}\sqrt{\frac{n}{k}}
  + 2 \sup_{(\Sigma,\xi)\in\mathcal{F}(M)} \mathbf{E}_\mu\!\left[\|J^k_0 \mathsf{F}_{\Sigma,\xi}
  B_{k-1} u - \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty\right] + \bar{\mathcal{L}}^*
  + c(M(M + \sqrt{n} T) + \gamma_{\mathsf{F}}(R))
  \sqrt{\frac{k(n^6 + n^3 \log_2 k)\log N + \log(1/\delta)}{N}}.$$
- **Mathematical reason**: The theorem still omits the factor $T$ in the $\omega_{\mathcal{U}}$
  term (and its proof relies on the false range bound in Section 4.3, `RNN_PAC_arxiv_corr.tex:489-497`).
  For any candidate constant $c > 0$, taking $T = 200$, $n = 1$, $M = 1/80000$, $k = 40000$,
  $\mathcal{U} = \{u_0\}$ with $u_0(t) = 80000 \sin^2(39999\pi t/200)$, $\mu = \delta_{u_0}$,
  $\mathsf{F} \equiv 0$, $\delta = 1/2$, and constant ERM minimizer $p_0 = ((0, M, M), 0) \in
  \mathcal{F}(M)$ (which gives $\bar{\mathcal{L}}^* = 0$ and zero empirical risk), the uniform
  Taylor remainder $\sup_{(\Sigma,\xi)\in\mathcal{F}(M)} \|J^k_0 \mathsf{F}_{\Sigma,\xi}(0) -
  \mathsf{F}_{\Sigma,\xi}(0)\|_\infty$ is at most $1/100000$, so for $N$ sufficiently large the
  right-hand side is strictly below $1/1600 \le \mathcal{L}(\hat{\mathsf{F}})$ deterministically,
  giving failure probability $1$ (event probability $0 < 1 - \delta$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2011_09573.refute_thm_main`.

### 5. Lemma 4.4 (`lm:Rademacher`, `RNN_PAC_arxiv_corr.tex:417-426`, `arXiv:2011.09573v4`)

- **Compiled statement**: Lemma 4.4 states $R_N(\mathcal{G}; \boldsymbol{x}) \le c B
  \sqrt{\mathrm{vc}(\mathcal{G}) \log N / N}$ for all $N \ge \mathrm{vc}(\mathcal{G})$.
- **Mathematical reason**: At $\mathrm{vc}(\mathcal{G}) = 0$ (e.g., singleton $\mathcal{G} = \{1\}$
  with $N = 2$) or $N = 1$ (e.g., $\mathcal{G} = \{0, 1\}$ with $\mathrm{vc}(\mathcal{G}) \le 1$,
  where $\log 1 = 0$), the right-hand side vanishes while $R_N(\mathcal{G}; \boldsymbol{x}) > 0$.
  Restoring the mild boundary conditions $d \ge 1$ and $N \ge 2$ (both satisfied in Theorem 3.2,
  where $N \ge k(6 n^6 + 10 n^3 \log_2 k) \ge 12$) makes Lemma 4.4 hold.
- **Lean 4 counterexamples and repaired lemma**:
  `Papers.arxiv_2011_09573.rademacherAverage_vcDim_zero_counterexample`,
  `Papers.arxiv_2011_09573.rademacherAverage_sample_one_counterexample`, and
  `Papers.arxiv_2011_09573.lemma_Rademacher`.

## Source & Attribution

- **Title**: *Learning Recurrent Neural Net Models of Nonlinear Systems*
- **Author(s)**: Joshua Hanson, Maxim Raginsky, Eduardo Sontag
- **Copyright**: Copyright © 2020 Joshua Hanson, Maxim Raginsky, Eduardo Sontag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09573 (`arXiv:2011.09573v4`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutations below are proved under standard Lean axioms under every standing and local
hypothesis of the paper; joint non-vacuity of the standing hypotheses is verified by
`Papers.arxiv_2011_09573.exists_standing_assumptions_witness`. See `## Formalization Notes`
for full mathematical details.

- **Theorem 3.1 (`thm:riskbound`)** (`RNN_PAC_arxiv_corr.tex:223-231`, `arXiv:2011.09573v4`):
  formally disproved by `Papers.arxiv_2011_09573.refute_thm_riskbound` (see `## Formalization Notes`).
  A repaired analogue with the factor $T$ restored is proved as
  `Papers.arxiv_2011_09573.sound_thm_riskbound`.
- **Theorem 3.2 (`thm:main`)** (`RNN_PAC_arxiv_corr.tex:241-254`, `arXiv:2011.09573v4`):
  formally disproved by `Papers.arxiv_2011_09573.refute_thm_main` (see `## Formalization Notes`).
- **Proof Lipschitz bound without $T$** (`RNN_PAC_arxiv_corr.tex:451`, `arXiv:2011.09573v4`):
  formally disproved by `Papers.arxiv_2011_09573.refute_rnn_lip_without_T`
  (see `## Formalization Notes`).
- **Claimed ERM loss range bound** (`RNN_PAC_arxiv_corr.tex:489-497`, `arXiv:2011.09573v4`):
  formally disproved by `Papers.arxiv_2011_09573.refute_erm_loss_range_bound`
  (see `## Formalization Notes`).
**Downstream claims:** `arXiv:2011.09573v4` contains no further theorems or corollaries
depending on Theorem 3.1 (`thm:riskbound`) or Theorem 3.2 (`thm:main`), and no conditional
`(hFalse : ...) → ...` wrappers are included; every compiled assumption, lemma, example,
and refuted claim in the paper is formalized.

## Module Map

- `Papers/arxiv_2011_09573.lean`: public umbrella exporting all submodules.
- `Papers/arxiv_2011_09573/Defs.lean`: moduli of continuity, Assumptions 2.1–2.3
  (`Assumption21`, `Assumption22`, `Assumption23`), $\mathcal{L}^\infty$ risk (`supRisk`),
  Lipschitz seminorm (`lipNorm`), RNN parameters and model class (`RNNParams`, `spectralNorm`,
  `tanhVec`, `rnnModelClass`), Bernstein operators (`bernsteinOp`), sample maps (`SMap`,
  `SStarMap`), and $k$-jet polynomials (`jetPoly`, `jetPolyIcc`).
- `Papers/arxiv_2011_09573/Bernstein.lean`: $\mathsf{S}^*_k \circ \mathsf{S}_k = B_{k-1}$
  (`SStarPolyFun_SMap_eq_bernsteinPolyFun`, `SStarMap_comp_SMap_eq_bernsteinOp`), Lemma 4.1
  (`bernsteinOp_modulusOfContinuity_le`, `norm_sub_bernsteinOp_le`), Lemma 4.2 (`lemma_SS_apx`),
  and the separation note `refute_S_comp_SStar`.
- `Papers/arxiv_2011_09573/ODEFlow.lean`: global ODE existence, uniqueness, and semigroup
  property (`odeFlow`, `odeFlow_semigroup`, `isRNNFullSol_unique`), Lemma 4.3 (`lemma_Hmap_sup`,
  `lemma_Hmap_modulus`, `lemma_Hmap_lip`, `lemma_Hmap_lip_exp`), RNN i/o map (`rnnIOMap`,
  `rnnIOMap_sup`, `rnnIOMap_modulus`, `rnnIOMap_lip_exp`), and the $k$-jet map (`jetMap`).
- `Papers/arxiv_2011_09573/InputClasses.lean`: Section 2 Fourier (`eq:Fourier`) and polynomial
  (`eq:poly`) input-class examples (`fourierInputClass_equicontinuous`,
  `polyInputClass_equicontinuous`).
- `Papers/arxiv_2011_09573/Jets.lean`: exact `v4` jet identity (`SStarMap_jetMap_SMap_eq_jetPolyIcc`)
  and scalar RNN Taylor remainder bound (`jetPolyIcc_rnnIOMap_zero_sub_le`).
- `Papers/arxiv_2011_09573/StateSpace.lean`: Section 2 affine-in-control state-space example
  (`stateSpaceFlow`, `stateSpaceIOMap`, `stateSpaceIOMap_assumption22`,
  `stateSpaceIOMap_assumption23`, `stateSpace_nontrivial_witness`).
- `Papers/arxiv_2011_09573/Rademacher.lean`: VC-subgraph dimension (`IsVCSubgraphDimLe`),
  Rademacher average (`rademacherAverage`), Lemma 4.4 (`lemma_Rademacher`), boundary
  counterexamples (`rademacherAverage_vcDim_zero_counterexample`,
  `rademacherAverage_sample_one_counterexample`), non-degeneracy witness
  (`exists_vcSubgraph_rademacher_witness`), and re-export of `InputClasses`.
- `Papers/arxiv_2011_09573/ERM.lean`: sound Bernstein-polynomial and repaired `v4` Theorem 3.1
  risk bounds (`sound_bernstein_riskbound`, `sound_thm_riskbound`), `v4` grid discretization
  bounds (`sound_grid_discretization_bound`, `sound_expected_grid_discretization_bound`), ERM
  objective definitions (`ermGrid`, `ermLoss`, `ermEmpiricalRisk`, `IsERMMinimizer`,
  `ermExpectedRisk`, `ermMinRisk`), and joint non-vacuity witness
  (`exists_standing_assumptions_witness`).
- `Papers/arxiv_2011_09573/Refutations.lean`: formal `v4` disproofs (`refute_rnn_lip_without_T`,
  `refute_erm_loss_range_bound`, `refute_thm_riskbound`, `refute_thm_main`) and separation /
  sharpness lemmas (`jet_ne_bernstein_separation`,
  `sharpness_grid_discretization_bound_needs_jet_error`).
