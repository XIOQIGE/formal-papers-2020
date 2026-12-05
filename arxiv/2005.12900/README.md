# Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems of
`arXiv:2005.12900v8`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

The notes below record one logarithmic-factor discrepancy in the final algebraic substitution steps
of the proofs of Theorem 1 and Theorem 2 in `arXiv:2005.12900v8`, together with the compiling
Lean 4 counterexamples and amended statements in `Papers/arxiv_2005_12900/MainTheorem.lean` and
`Papers/arxiv_2005_12900/ConservativePlanning.lean`.

---

### 1. Effective-Horizon Exponent Inside the Logarithm of Theorems 1 and 2 at Near-Horizon Accuracy

#### Source Location (`arXiv:2005.12900v8`)

- **Statements**: `main-results.tex`, lines 84–105 (Theorem 1, Eq. (12)) and lines 117–129
  (Theorem 2, which inherits Theorem 1's sample-size condition and threshold parameter $\xi$),
  claiming sample-size threshold
  $$N \geq \frac{c_0 \log\!\left(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\right)}{(1-\gamma)^3 \varepsilon^2}$$
  and, for Theorem 1, empirical Q-value iteration / policy iteration count
  $$k = O\!\left(\frac{1}{1-\gamma}\log\!\left(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\right)\right)$$
  over the full accuracy range $0 < \varepsilon \leq \frac{1}{1-\gamma}$.
- **Proof deductions**: `analysis_planning.tex`, lines 344–351 (perturbed value-error step) and
  lines 371–395 (QVI/PI contraction step, Eq. (56)), plus `decouple-no-perturb.tex`, lines 109–140
  (conservative planning covering-net step, Eqs. (61) and (63)).

#### Note

1. **Sample-complexity deduction (`analysis_planning.tex`, lines 344–351)**: Line 344 bounds the
   value suboptimality by
   $$\frac{2}{1-\gamma}\xi + 12\sqrt{\frac{2\log\!\left(\frac{96\lvert \mathcal{S}\rvert^2\lvert \mathcal{A}\rvert^3}{\xi(1-\gamma)^4\delta^2}\right)}{N(1-\gamma)^3}},$$
   and lines 348–351 substitute $\xi = \frac{(1-\gamma)\varepsilon}{3\lvert \mathcal{S}\rvert^5\lvert \mathcal{A}\rvert^5}$ together with
   $N \geq \frac{c_0 \log(\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert / ((1-\gamma)\delta\varepsilon))}{(1-\gamma)^3 \varepsilon^2}$
   to conclude that this expression is at most $\varepsilon$ for a universal constant $c_0 > 0$.
   However, substituting $\xi = \frac{(1-\gamma)\varepsilon}{3\lvert \mathcal{S}\rvert^5\lvert \mathcal{A}\rvert^5}$ into the logarithm of line 344 gives
   $$\log\!\left(\frac{288\lvert \mathcal{S}\rvert^7\lvert \mathcal{A}\rvert^8}{(1-\gamma)^5 \varepsilon \delta^2}\right).$$
   At the near-horizon accuracy $\varepsilon = \frac{1}{2(1-\gamma)} \in \bigl(0, \frac{1}{1-\gamma}\bigr]$
   and $\delta = \frac{1}{2}$ on $\lvert \mathcal{S}\rvert = \lvert \mathcal{A}\rvert = 2$, the
   product $(1-\gamma)\varepsilon = \frac{1}{2}$ cancels the $(1-\gamma)$ factor inside the stated
   logarithm $\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr) = \log 16$,
   which stays bounded as $\gamma \to 1^-$, whereas the proof's numerator logarithm retains
   $4\log\!\bigl(\frac{1}{1-\gamma}\bigr) \to \infty$. Consequently, for every universal constant
   $c_0 > 0$, choosing $\gamma \in (0, 1)$ sufficiently close to $1$ and
   $N = \bigl\lceil \frac{4 c_0 \log 16}{1-\gamma}\bigr\rceil$ satisfies the stated lower bound
   Eq. (12) while making the right-hand side of line 344 strictly larger than $\varepsilon$.

2. **QVI/PI iteration-count deduction (`analysis_planning.tex`, lines 371–395)**: Lines 372 (Eq. (56))
   and 389 require the contraction bound $\frac{2\gamma^{k+1}}{(1-\gamma)^2}$ to be strictly less
   than the perturbation gap threshold $\frac{\xi\delta(1-\gamma)}{8\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert^2}$.
   With $\xi = \frac{c_1(1-\gamma)\varepsilon}{\lvert \mathcal{S}\rvert^5\lvert \mathcal{A}\rvert^5}$
   at $\varepsilon = \frac{1}{2(1-\gamma)}$ and $\delta = \frac{1}{2}$, the required ratio scales as
   $\Theta\!\bigl(\frac{1}{(1-\gamma)^3}\bigr)$, so $k$ must grow at least on the order of
   $\frac{1}{1-\gamma}\log\!\bigl(\frac{1}{1-\gamma}\bigr)$, whereas
   $\frac{c_2}{1-\gamma}\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr) = \frac{c_2 \log 16}{1-\gamma}$
   makes $\gamma^{k+1}$ bounded away from $0$ as $\gamma \to 1^-$.

3. **Conservative planning deduction (`decouple-no-perturb.tex`, lines 109–140)**: Theorem 2
   adopts the same $\xi = \frac{c_1(1-\gamma)\varepsilon}{\lvert \mathcal{S}\rvert^5\lvert \mathcal{A}\rvert^5}$,
   sets $\omega = \frac{\xi\delta}{8\lvert \mathcal{S}\rvert\lvert \mathcal{A}\rvert}$ (Eq. (61)),
   and covers the absorbing-MDP parameter interval at resolution $(1-\gamma)\omega$ (net size
   $\Theta\!\bigl(\frac{1}{(1-\gamma)^2 \omega}\bigr)$) before invoking the same multi-order
   Bernstein union bound as Theorem 1. The resulting logarithmic factor again retains an extra
   power of $\frac{1}{1-\gamma}$ that is not dominated by
   $\log\!\bigl(\frac{\lvert \mathcal{S}\rvert\lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr)$
   at $\varepsilon = \frac{1}{2(1-\gamma)}$.

#### Compiling Counterexamples on Genuine Carriers

In `Papers/arxiv_2005_12900/MainTheorem.lean` (`namespace Papers.arxiv_2005_12900`):

- `counterexample_planning_log_step`: for every $c_0 > 0$, constructs $\gamma \in (0, 1)$,
  $\delta = \frac{1}{2}$, $\varepsilon = \frac{1}{2(1-\gamma)} \leq \frac{1}{1-\gamma}$, and integer
  $N > 0$ on $\mathcal{S} = \mathrm{Fin}\,2$, $\mathcal{A} = \mathrm{Fin}\,2$ satisfying
  Eq. (12) for which the right-hand side of `analysis_planning.tex:344` strictly exceeds
  $\varepsilon$.
- `counterexample_qvi_iteration_step`: for every $c_1, c_2 > 0$, constructs $\gamma \in (0, 1)$,
  $\delta = \frac{1}{2}$, $\varepsilon = \frac{1}{2(1-\gamma)} \leq \frac{1}{1-\gamma}$, and
  $k = \bigl\lceil \frac{c_2}{1-\gamma}\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr)\bigr\rceil$
  on $\mathcal{S} = \mathrm{Fin}\,2$, $\mathcal{A} = \mathrm{Fin}\,2$ for which
  $\frac{2\gamma^{k+1}}{(1-\gamma)^2} > \frac{\xi\delta(1-\gamma)}{8\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert^2}$,
  violating `analysis_planning.tex:372` (Eq. (56)).

#### Amended Statements

- **Full-horizon regime $0 < \varepsilon \leq \frac{1}{1-\gamma}$ (`thm_sample_compl_main_alpha`,
  `thm_sample_compl_main`, `thm_sample_compl_conservative_alpha`, `thm_sample_compl_conservative`)**:
  replacing $(1-\gamma)$ by $(1-\gamma)^2$ inside the logarithm — i.e.,
  $\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)^2 \varepsilon\delta}\bigr)$
  in the sample-size condition and iteration-count threshold — retains a non-canceling factor of
  $\frac{1}{1-\gamma}$ even at $\varepsilon = \frac{1}{1-\gamma}$, making the deductions of both
  Theorem 1 and Theorem 2 hold uniformly for all $0 < \varepsilon \leq \frac{1}{1-\gamma}$ and all
  exponents $\alpha \geq 1$.
- **Sub-horizon regime $0 < \varepsilon \leq \frac{1}{\sqrt{1-\gamma}}$
  (`thm_sample_compl_main_subhorizon`, `thm_sample_compl_conservative_subhorizon`)**: whenever
  $\varepsilon \leq \frac{1}{\sqrt{1-\gamma}}$,
  $\frac{1}{1-\gamma} \leq \bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr)^2$
  for $\delta < 1$, so
  $\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)^2\varepsilon\delta}\bigr) \leq 3\log\!\bigl(\frac{\lvert \mathcal{S}\rvert \lvert \mathcal{A}\rvert}{(1-\gamma)\varepsilon\delta}\bigr)$
  and the paper's verbatim logarithmic factor holds unchanged after absorbing the factor of $3$ into
  $c_0$ and $c_2$.

## Source & Attribution

- **Title**: *Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative Model*
- **Author(s)**: Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen
- **Copyright**: Copyright © 2023 Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.12900 (`arXiv:2005.12900v8`); Operations Research, vol. 72, no. 1, pp. 203-221, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2005_12900/` are formalized inside `namespace Papers.arxiv_2005_12900`
on canonical finite-state discounted Markov decision process carriers
(`PaperLib.Probability.Control.MarkovDecisionProcess`) and empirical probability mass function
concentration bounds (`PaperLib.Probability.Concentration.EmpiricalPMF`), proved under standard
Lean axioms:

- **Plug-in model-based policy evaluation** (Theorem 3, Eq. (16), and Lemma 1): instance-level and
  minimax plug-in value estimation error bounds over the full accuracy range
  $0 < \varepsilon \leq \frac{1}{1-\gamma}$ without reward perturbation.
- **Higher-order variance recursion and multi-order Bernstein value estimation** (Lemma 2,
  Lemma 10, and Lemma 11, including Eq. (80)): Neumann resolvent monotonicity and entrywise
  square/square-root inequalities, Bellman variance telescoping, and deterministic value-error
  recursion across $K = \lfloor \log(e/(1-\gamma))\rfloor$ higher-order iterates.
- **Leave-one-row-out absorbing MDPs and gap-separated planning** (Lemma 3, Lemma 4, and Lemma 5):
  exact correspondence between the original MDP and the $(s, a)$-absorbing surrogate
  $\mathcal{M}_{s,a,u^\star}$, optimal-policy agreement under separation event $\mathcal{B}_\omega$,
  covering-net Bernstein concentration, and planning error bounds under gap separation.
- **Reward perturbation tie-breaking and perturbed model-based planning** (Lemma 6 with
  denominator $3$, Theorem 1, Eq. (12), and Remarks 1–2): piecewise-linear optimal-action phase
  transitions, uniform perturbation Q-gap separation, sample-complexity guarantees for
  $\varepsilon$-optimal planning and $\gamma\varepsilon$-optimal Q-estimation, and exact
  finite-iteration recovery of the empirical perturbed optimal policy $\widehat{\pi}_{\mathrm{p}}^{\star}$
  by both empirical Q-value iteration and policy iteration.
- **Conservative model-based planning without reward perturbation** (Lemma 7, Lemma 8, and
  Theorem 2): deterministic suboptimality decomposition for the random-threshold conservative policy
  $\widehat{\pi}_{\mathrm{c}}$, stability of the near-optimal action set
  $\{a : \widehat{Q}(s, a) > \widehat{V}(s) - \varsigma\}$ under uniform threshold $\varsigma \sim \mathrm{Unif}(0, \xi)$,
  and sample-complexity guarantees over $0 < \varepsilon \leq \frac{1}{1-\gamma}$ (with verbatim
  logarithmic factor recovered on $0 < \varepsilon \leq \frac{1}{\sqrt{1-\gamma}}$).
- **Time-inhomogeneous finite-horizon model-based planning** (Lemma 12, Lemma 9, and Theorem 4,
  Eq. (20)): backward dynamic programming on non-stationary $H$-step MDPs, higher-order variance
  iterate bounds $\lVert V_h^{(l)}\rVert_\infty \leq (\sqrt{3H})^l H$, deterministic finite-horizon
  multi-order Bernstein evaluation error bound, and minimax-optimal sample complexity
  $N \geq \frac{c_0 H^3 \log(H\lvert\mathcal{S}\rvert\lvert\mathcal{A}\rvert/\delta)}{\varepsilon^2}$
  across the full accuracy range $0 < \varepsilon \leq H$.

## Section-to-Module Mapping

| Paper Section / Statement (`arXiv:2005.12900v8`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 & §6.1: Problem formulation, matrix notation, generative model, and uniform reward perturbation (`models.tex`, `matrix_notation.tex`, `analysis_planning.tex`) | `Papers/arxiv_2005_12900/Defs.lean` | `vecInfNorm`, `varVec`, `logCutoff`, `iterReward`, `iterValue`, `absKernel`, `absReward`, `coverNet`, `separationEvent`, `genModelMeasure`, `empKernel`, `perturbedRewardMeasure`, `perturbedReward`, `jointMeasure` |
| Appendix A & Appendix B.1: Preliminary resolvent facts (Lemma 10) and variance recursion (Lemma 11, Eq. (80)) | `Papers/arxiv_2005_12900/ResolventBounds.lean` | `lemma_basic_properties_resolvent`, `lemma_basic_properties_I_gammaP_state`, `lemma_basic_properties_I_gammaP_stateAction`, `lemma_varP_V_bound`, `neumannSeriesMatrix_sq_mulVec_varVec_le`, `azar_varP_V_bound` |
| §3.2 (Theorem 3, Eq. (16)), §6.2 (Lemma 1), and §6.3.1 (Lemma 2) | `Papers/arxiv_2005_12900/PolicyEvaluation.lean` | `lemma_dependent_policy_error_of_bound`, `lemma_dependent_policy_error`, `lemma_fixed_policy_error`, `thm_very_wise_evaluation` |
| §6.3.2 & Appendices B.2–B.3: $(s, a)$-absorbing MDP correspondence (Lemma 3) and policy agreement (Lemma 4) | `Papers/arxiv_2005_12900/AbsorbingMDP.lean` | `lem_abs_to_normal_QV`, `abs_optQFn_sub_abs_le`, `lem_unique`, `lem_unique_of_bound`, `genModelMeasure_absNet_bernstein_bound`, `genModelMeasure_absNet_bernstein_bound_of_selector` |
| §6.3.3 & Appendix B.5: Tie-breaking via uniform reward perturbation (Lemma 6) | `Papers/arxiv_2005_12900/TieBreaking.lean` | `phaseTransition_threshold`, `lem_tie_breaking_single`, `lem_tie_breaking`, `lem_tie_breaking_empirical`, `lem_tie_breaking_joint` |
| §6.3.2 & Appendix B.4: Planning error under optimal-gap separation (Lemma 5) | `Papers/arxiv_2005_12900/GapSeparation.lean` | `optValueFn_sub_valueFn_optPolicy_le`, `genModelMeasure_gap_bad_le_of_bound`, `lem_gap_separation_condition_of_bound`, `lem_gap_separation_condition` |
| §3.2 (Theorem 1, Eq. (12), Remarks 1–2) & §6.3.4: Perturbed model-based planning, QVI/PI exact recovery, counterexamples, and concrete witness | `Papers/arxiv_2005_12900/MainTheorem.lean` | `thm_sample_compl_main_alpha`, `thm_sample_compl_main`, `thm_sample_compl_main_subhorizon`, `counterexample_planning_log_step`, `counterexample_qvi_iteration_step`, `exists_nontrivial_planning_witness` |
| §3.2 (Theorem 2), §6.4 (Lemmas 7–8), & Appendix B.6: Conservative model-based planning without reward perturbation | `Papers/arxiv_2005_12900/ConservativePlanning.lean` | `approxOptActions`, `conservativePolicy`, `conservativeJointMeasure`, `lem_upper_bound_picon_Vhat_Vstar`, `lem_picon_is_stable`, `thm_sample_compl_conservative_alpha`, `thm_sample_compl_conservative`, `thm_sample_compl_conservative_subhorizon` |
| §2.2, §4 (Theorem 4, Eq. (20)), §7 (Lemma 9), & Appendix C (Lemma 12): Time-inhomogeneous finite-horizon model-based planning | `Papers/arxiv_2005_12900/FiniteHorizon.lean` | `fhValueFn`, `fhQFn`, `fhOptValueFn`, `fhOptQFn`, `fhOptPolicy`, `fhIterValue`, `FHGenSample`, `fhGenModelMeasure`, `fhEmpKernel`, `lem_Vhl_inf_norm_UB_finite`, `lemma_dependent_policy_error_finite`, `thm_sample_compl_finite` |
