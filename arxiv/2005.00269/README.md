# Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces

Lean 4 formalization of `arXiv:2005.00269v1` (`RIS_EE_version3.tex`).

## Source & Attribution

- **Title**: *Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
- **Author(s)**: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui
- **Copyright**: Copyright © 2020 Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.00269 (`arXiv:2005.00269v1`); arXiv eess.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Verified under standard Lean axioms**: Every declaration in `Papers.arxiv_2005_00269` (and its imported library modules `PaperLib.Analysis.SpecialFunctions.PrincipalLambertW` and `PaperLib.Optimization.Fractional.Dinkelbach`) depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero custom axioms and zero unproved conjecture or preprint hypotheses are used.
- **Coverage of `arXiv:2005.00269v1`**:
  - **Sections II–IV (`RIS_EE_version3.tex:192–1180`)**: All system-model definitions, problem formulations, equivalent reformulations, Lemma 1, Algorithm 1, Lemma 2, Theorem 1, Theorem 2, Algorithm 2, Algorithm 3, multi-user phase and beamforming SCA reformulations, Algorithm 4, and Algorithm 5 are formalized inside `namespace Papers.arxiv_2005_00269`.
  - **Statement discrepancies & algorithmic clarifications (`## Formalization Notes`)**: Six compiled mathematical discrepancies and algorithmic adjustments in `arXiv:2005.00269v1`—the phase-alignment sign/quadrant formula in Lemma 1 / Algorithm 1 / Lemma 2 (Eq. (15)), the removable $0/0$ singularity in Theorem 1 (Eq. (17)), the continuous `[0, 1]` McCormick integrality gap and switch-tie infeasibility in Theorem 2 / Algorithm 2 (Eqs. (28)–(34)), the exact finite binary subproblem replacement in Algorithm 3 Step 5 (`algo3OnOffUpdate`), the Section IV-A multi-user phase SCA equations (Eqs. (41b), (42), (45), (48), (49)), and the monotonicity fallback guard for Algorithm 4 restarts in Algorithm 5 Step 5 (`algo5GreedyOnOffUpdate`)—are documented under `## Formalization Notes` below alongside sharp repaired theorems and compiling counterexamples.
  - **Empirical simulation boundary**: Section V (*Simulation Results and Analysis*, `RIS_EE_version3.tex:1182–1368`, Figures 2–9) reports numerical Monte Carlo benchmarks comparing distributed RIS, central RIS, and amplify-and-forward relay deployments and contains no formal theorems.

## Shared Upstream & `PaperLib` Foundations

- **Euclidean spaces, matrices, complex analysis, and calculus**: `EuclideanSpace ℂ (Fin M)`, `Matrix.diagonal`, `Matrix.conjTranspose`, `Complex.arg`, `Complex.exp`, `Real.logb`, `fderiv`, and `LinearIndependent` (`Mathlib`).
- **Principal Lambert $W$ branch**: `PaperLib.Real.lambertW0` (`PaperLib/Analysis/SpecialFunctions/PrincipalLambertW.lean`).
- **Dinkelbach parametric fractional programming**: `PaperLib.Optimization.Dinkelbach.dinkelbachGap`, `PaperLib.Optimization.Dinkelbach.fractionalRatio`, `PaperLib.Optimization.Dinkelbach.dinkelbachValue`, `PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap_eq`, `PaperLib.Optimization.Dinkelbach.dinkelbachValue_eq_zero_iff`, `PaperLib.Optimization.Dinkelbach.concaveOn_dinkelbachGap`, `PaperLib.Optimization.Dinkelbach.dinkelbachIter_monotone`, and `PaperLib.Optimization.Dinkelbach.dinkelbachIter_tendsto` (`PaperLib/Optimization/Fractional/Dinkelbach.lean`).

## Module Structure & Source Correspondence

| Module | Source Location (`RIS_EE_version3.tex`) | Key Declarations (`namespace Papers.arxiv_2005_00269`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2005_00269/Defs.lean` | Sec. II (Eqs. (1)–(6)), Sec. III intro (Eqs. (7)–(10)) | `RISNetwork`, `risPhaseMatrix`, `effectiveChannel`, `receivedSignal`, `userSINR`, `sumRate`, `totalPower`, `energyEfficiency`, `FeasibleMultiUser`, `singleUserChannelGain`, `singleUserEE`, `FeasibleSingleUser`, `mrtBeamformer`, `isMaxOn_singleUser_mrt_iff`, `isMaxOn_singleUserEE_of_two_stage`, `exists_feasibleMultiUser_pos_energyEfficiency` |
| `Papers/arxiv_2005_00269/SingleUserPhase.lean` | Sec. III-A-1 (Eqs. (11)–(15), Lemma 1, Alg. 1, Lemma 2) | `stackedCascadedMatrix`, `phaseChannelGain`, `isMaxOn_singleUserChannelGain_iff_phaseChannelGain`, `scaPhaseSurrogate`, `concaveOn_scaPhaseSurrogate`, `scaPhaseStep`, `lemma1_isMaxOn_scaPhaseSurrogate`, `lemma1_eq_scaPhaseStep_iff`, `scaPhaseSeq`, `HasPhaseLICQ`, `IsPhaseKKTPoint`, `phaseOptNLP_hasLICQ`, `lemma2_sca_monotonicity_and_kkt`, `errata_lemma1_literal_not_isMaxOn`, `errata_lemma2_literal_not_monotone`, `errata_alg1_literal_not_convergent` |
| `Papers/arxiv_2005_00269/SingleUserPower.lean` | Sec. III-A-2 (Eqs. (16)–(21), Theorem 1) | `normalizedGain`, `staticPower`, `minPower`, `powerSubproblemObj`, `powerDerivNum`, `hasDerivAt_powerSubproblemObj`, `hasDerivAt_powerDerivNum`, `tendsto_powerDerivNum_atTop`, `stationaryPower`, `paperStationaryPower`, `paperStationaryPower_eq_stationaryPower`, `theorem1_optimal_transmit_power`, `theorem1_optimal_transmit_power_paper_form`, `theorem1_singleUserEE_optimal` |
| `Papers/arxiv_2005_00269/SingleUserOnOff.lean` | Sec. III-B (Eqs. (22)–(28)) | `FeasibleOnOff`, `FeasibleOnOffAux`, `eq_singleUserChannelGain_of_isMaxOn_onOffAuxEE`, `isMaxOn_singleUserEE_iff_isMaxOn_onOffAuxEE`, `onOffDinkelbachObj`, `onOffDinkelbachH`, `isMaxOn_onOffAuxEE_iff_dinkelbach`, `onOffDinkelbachH_eq_zero_iff`, `singleUserChannelGain_eq_quadExpansion`, `IsMcCormickPair`, `isMcCormickPair_iff_eq_mul`, `FeasibleLinearizedOnOff`, `FeasibleRelaxedOnOff`, `convex_feasibleRelaxedOnOff`, `concaveOn_onOffDinkelbachObj_feasibleRelaxedOnOff` |
| `Papers/arxiv_2005_00269/SingleUserDual.lean` | Sec. III-B–C (Theorem 2, Eqs. (29)–(40), Alg. 2, Alg. 3) | `onOffLagrangian`, `onOffDualFunc`, `switchCoeffC`, `dualPrimalX`, `dualPrimalY`, `dualPrimalZ`, `theorem2_lagrangian_maximizer`, `theorem2_lagrangian_maximizer_unique`, `theorem2_integer_optimal_of_complementarySlackness`, `theorem2_integer_optimal_of_saddle`, `counterexample_strict_integrality_gap_and_dual_infeasible`, `dualSubgradientStep`, `algo2_dinkelbach_monotone_and_tendsto`, `algo3OnOffUpdate`, `algo3_feasible_monotone_and_tendsto`, `algo3_concrete_isAlgo3Sequence_and_tendsto` |
| `Papers/arxiv_2005_00269/MultiUserPhase.lean` | Sec. IV-A (Eqs. (41)–(49)) | `FeasibleMultiUserPhaseSlack`, `isMaxOn_multiUserPhaseSlack_iff_energyEfficiency`, `FeasibleMuUnitModulus`, `isMaxOn_feasibleMuUnitModulus_iff`, `FeasibleMuPenalty`, `muPenaltyObj`, `le_muSINRFromUnitVec_iff_dc_quad`, `muSinrNumMinorant`, `muPhaseSCAObj`, `muBilMajorant`, `FeasibleMuPhaseSCA`, `convex_feasibleMuPhaseSCA`, `concaveOn_muPhaseSCAObj`, `muPenaltyObj_mono_of_sca_step`, `errata_muPhase_unweighted_cascaded_mismatch`, `errata_muPhase_printed_penalty_not_real_minorant`, `errata_muPhase_printed_sinr_sca_not_self_feasible` |
| `Papers/arxiv_2005_00269/MultiUserBeamforming.lean` | Sec. IV-B (Eqs. (50)–(54)) | `FeasibleBeamformingSlack`, `isMaxOn_beamformingSlack_iff_energyEfficiency`, `rotateBeamformer`, `geomMeanTaylorUpper`, `sqrt_mul_le_geomMeanTaylorUpper`, `FeasibleBeamformingSCA`, `convex_feasibleBeamformingSCA`, `concaveOn_beamformingSCANum`, `convexOn_beamformingSCADenom`, `isMaxOn_beamformingSCA_iff_dinkelbach`, `energyEfficiency_mono_of_beamformingSCA_step` |
| `Papers/arxiv_2005_00269/MultiUserGreedy.lean` | Sec. IV-C–D (Alg. 4, Alg. 5) | `greedyOnOffStep`, `greedyOnOffRun`, `greedyOnOffActiveSet`, `greedyOnOffVec`, `greedyOnOff_spec`, `greedyOnOff_preserves_feasible_and_improves`, `algo5GreedyOnOffUpdate`, `algo5GreedyOnOffUpdate_spec`, `multiUserEEUpperBound`, `energyEfficiency_le_multiUserEEUpperBound`, `tendsto_energyEfficiency_alternating`, `tendsto_energyEfficiency_algo5_concrete`, `exists_multiUser_greedyOnOff_strict_improvement` |

## Formalization Notes

This section records six compiled mathematical statement discrepancies and algorithmic adjustments
identified while formalizing Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei Xu, Mohammad Shikh-Bahaei,
H. Vincent Poor, and Shuguang Cui, *"Energy-Efficient Wireless Communications with Distributed
Reconfigurable Intelligent Surfaces"*, `arXiv:2005.00269v1` (`RIS_EE_version3.tex`). Each item
cites the exact compiled numbering and line span in `arXiv:2005.00269v1`, explains the discrepancy
or boundary behavior on genuine `RISNetwork` carriers satisfying all standing positive network
assumptions, and summarizes the repaired statement proved under standard Lean axioms.

---

### 1. Phase-Alignment Sign and Quadrant Convention in Lemma 1, Algorithm 1, and Lemma 2

- **Compiled location**: Section III-A-1, Lemma 1 (Eq. (15), `RIS_EE_version3.tex:449–455`),
  Algorithm 1 (`RIS_EE_version3.tex:464–474`), and Lemma 2 (`RIS_EE_version3.tex:480–483`, citing
  `[Proposition 3]{7862919}`).
- **Compiled statement**: Lemma 1 states that the optimal solution to the relaxed first-order
  Taylor surrogate problem Eq. (14),
  $$\max_{|v_q| \le 1} \; 2 \mathcal{R}\!\left((\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)})^H \boldsymbol{U}_1^H \boldsymbol{v}\right) - \left|\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)}\right|^2,$$
  is given by
  $$\boldsymbol{v} = e^{-j \angle(\boldsymbol{U}_1 (\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)}))}, \qquad [\angle(\boldsymbol{y})]_q = \arctan\frac{\mathcal{I}([\boldsymbol{y}]_q)}{\mathcal{R}([\boldsymbol{y}]_q)},$$
  and Lemma 2 states that iterating this update in Algorithm 1 yields a monotonically
  non-decreasing channel-gain sequence converging to a KKT point of Eq. (12).
- **Analysis**: Writing $\boldsymbol{y} = \boldsymbol{U}_1 (\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)})$, the linear term in Eq. (14) equals
  $(\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)})^H \boldsymbol{U}_1^H \boldsymbol{v} = \boldsymbol{y}^H \boldsymbol{v} = \sum_{q=1}^Q y_q^* v_q$.
  Maximizing $\mathrm{Re}(y_q^* v_q)$ over $|v_q| \le 1$ requires aligning $v_q$ with $+j \arg(y_q)$
  using the four-quadrant principal argument $\arg(y_q) \in (-\pi, \pi]$ so that
  $y_q^* e^{j \arg(y_q)} = |y_q|$ (note that in the stacked parametrization
  $\boldsymbol{v} = [\boldsymbol{\theta}_1^*; \dots; \boldsymbol{\theta}_L^*]$, the physical RIS
  phase $e^{j\theta_{ln}} = v_q^*$ carries the conjugate $-j$ sign, whereas $\boldsymbol{v}$ itself
  carries $+j$). Under the printed $-j \arctan(\mathrm{Im}/\mathrm{Re})$ formula:
  1. On a $K = L = M = N_1 = 1$ network with $\boldsymbol{g}_1 = [j]$, $\boldsymbol{G}_1 = [1]$,
     $\boldsymbol{h}_{11} = [1]$, $x_1 = 1$, and $\boldsymbol{v}^{(0)} = [1]$, we have
     $y_1 = 1 + j$ and printed $v_1^{(1)} = e^{-j\pi/4} = \frac{\sqrt{2}}{2}(1 - j)$, which fails
     to maximize Eq. (14) and strictly decreases the channel gain from $2$ to $2 - \sqrt{2}$.
  2. When $\boldsymbol{g}_1 = [0]$ and $\boldsymbol{v}^{(0)} = [e^{j\pi/4}]$, the printed iteration
     alternates indefinitely in a $2$-cycle $e^{j\pi/4} \leftrightarrow e^{-j\pi/4}$ and does not
     converge.
  3. In addition, when $y_q = 0$ (for example, whenever RIS $l$ is turned off with $x_l = 0$), any
     $|v_q| \le 1$ attains the same surrogate value, so surrogate maximizer uniqueness and
     single-point iterate convergence require $y_q \ne 0$.
- **Compiling genuine-carrier counterexamples & repaired theorems**
  (`Papers/arxiv_2005_00269/SingleUserPhase.lean`):
  - Counterexamples: `errata_lemma1_literal_not_isMaxOn`, `errata_lemma2_literal_not_monotone`,
    `errata_alg1_literal_not_convergent`.
  - Repaired theorems: `scaPhaseStep` ($e^{+j \mathrm{arg}(y_q)}$),
    `lemma1_isMaxOn_scaPhaseSurrogate`, `lemma1_eq_scaPhaseStep_iff` (uniqueness iff
    $\forall q,\, y_q \ne 0$), `phaseChannelGain_scaPhaseStep_sub`, `phaseOptNLP_hasLICQ`
    (`HasPhaseLICQ`), and `lemma2_sca_monotonicity_and_kkt` (monotone objective convergence,
    existence of cluster points, KKT stationarity `IsPhaseKKTPoint` at every cluster point, and
    full iterate convergence to isolated cluster points with nonzero alignment field).

```lean
import Papers.arxiv_2005_00269.SingleUserPhase

open Filter Topology Papers.arxiv_2005_00269

example :
    (∃ (net : RISNetwork 1 1 1 (fun _ ↦ 1)) (x : Fin 1 → ℝ)
        (v₀ : EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))),
        0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
        0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v₀ ∧
        phaseChannelGain (net.g 0) (stackedCascadedMatrix net x)
            (paperLiteralPhaseStep (net.g 0) (stackedCascadedMatrix net x) v₀) <
          phaseChannelGain (net.g 0) (stackedCascadedMatrix net x) v₀) ∧
    (∃ (net : RISNetwork 1 1 1 (fun _ ↦ 1)) (x : Fin 1 → ℝ)
        (v₀ : EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))),
        0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
        0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v₀ ∧
        ¬ ∃ vStar, Tendsto
            (fun n ↦ (paperLiteralPhaseStep (net.g 0) (stackedCascadedMatrix net x))^[n] v₀)
            atTop (𝓝 vStar)) :=
  ⟨errata_lemma2_literal_not_monotone, errata_alg1_literal_not_convergent⟩
```

---

### 2. Removable Singularity in Theorem 1 (Eq. (17))

- **Compiled location**: Section III-A-2, Theorem 1 (Eq. (17), `RIS_EE_version3.tex:580–626`,
  and Eq. (21), `RIS_EE_version3.tex:620–623`).
- **Compiled statement**: Theorem 1 writes the unconstrained stationary transmit power in Eq. (17)
  and Eq. (21) as
  $$\bar{p}_1 = \frac{\bar{g}_1 P_0 - \mu}{\mu \bar{g}_1 W_0\!\left(\frac{\bar{g}_1 P_0 - \mu}{\mu e}\right)} - \frac{1}{\bar{g}_1}.$$
- **Analysis**: When $\bar{g}_1 P_0 = \mu$, the argument of $W_0$ vanishes, so $W_0(0) = 0$ and the
  printed ratio takes the indeterminate form $0 / 0$ (in Lean's totalized real division,
  `paperStationaryPower 1 2 2 = -1`, whereas the smooth limit and true maximizer is $e - 1$).
  Using the defining identity $W_0(z) e^{W_0(z)} = z$ gives the globally smooth equivalent form
  $$\bar{p}_1 = \frac{\exp\!\left(W_0\!\left(\frac{\bar{g}_1 P_0 - \mu}{\mu e}\right) + 1\right) - 1}{\bar{g}_1}.$$
- **Repaired theorems** (`Papers/arxiv_2005_00269/SingleUserPower.lean`):
  - `stationaryPower` implements the smooth exponential form, proved unconditionally positive and
    uniquely globally optimal after clamping to $[P_{\min}, P_{\max}]$ for all
    $\bar{g}_1, \mu, P_0 > 0$ (`theorem1_optimal_transmit_power`, `theorem1_singleUserEE_optimal`).
  - Whenever $\bar{g}_1 P_0 \ne \mu$, `paperStationaryPower` coincides identically with
    `stationaryPower` (`paperStationaryPower_eq_stationaryPower`,
    `theorem1_optimal_transmit_power_paper_form`).

---

### 3. Continuous `[0, 1]` McCormick Relaxation Gap in Theorem 2 and Algorithm 2

- **Compiled location**: Section III-B, continuous relaxation discussion
  (`RIS_EE_version3.tex:709–713`), Theorem 2 (Eqs. (29)–(32), `RIS_EE_version3.tex:714–742`), and
  Algorithm 2 (`RIS_EE_version3.tex:807–827`).
- **Compiled statement**: After linearizing the binary quadratic channel gain via the
  Fortet/McCormick inequalities $z_{lm} \ge x_l + x_m - 1$, $0 \le z_{lm} \le 1$,
  $z_{lm} \le x_l$, $z_{lm} \le x_m$ in problem Eq. (28), the text relaxes
  $x_l \in \{0, 1\}$ to $x_l \in [0, 1]$ and states that solving its Lagrangian dual via the
  threshold rule Eqs. (29)–(31) yields a binary vector that guarantees both primal feasibility and
  global optimality for the integer problem Eq. (28).
- **Analysis**: While the Fortet/McCormick inequalities enforce $z_{lm} = x_l x_m$ exactly on
  $\{0, 1\}^L$ (`isMcCormickPair_iff_eq_mul`), on the continuous cube $[0, 1]^L$ they allow
  $z_{lm} = \max(x_l + x_m - 1, 0) < x_l x_m$ whenever $0 < x_l, x_m < 1$. When cross-RIS
  coefficients $D_{lm}$ are negative (destructive interference between reflected paths), the
  continuous relaxation exhibits a strict integrality gap:
  - On a $3$-RIS network (`counterexampleNet`, $K = 1, L = 3, M = 1, N_l = 1$) with zero direct
    channel and three $120^\circ$-separated unit reflected channels $1, e^{j 2\pi/3}, e^{j 4\pi/3}$,
    we have $D_0 = 0$, $D_l = 1$, and $D_{lm} = -1$. Every integer feasible point satisfies
    $y \le 1$ and objective $\le 3/5$ at $\lambda = 1/10$, whereas the fractional point
    $x = (1/2, 1/2, 1/2),\, z = 0,\, y = 3/2$ is feasible for the $[0, 1]$ relaxation with
    objective $> 4/5$.
  - At the unique dual-optimal multipliers $(\alpha^\star, \boldsymbol{\kappa}^\star)$, all primal
    switch coefficients tie at $C_l = 0$, so the threshold rule Eqs. (29)–(31) outputs
    $x^\star = 0, z^\star = 0, y^\star = 3/2$, which violates the primal channel-gain constraint
    $y \le D_0 + \sum_l D_l x_l + \sum_{l > m} D_{lm} z_{lm} = 0$; moreover, no dual multipliers
    $(\alpha > 0, \boldsymbol{\kappa} \ge 0)$ can simultaneously yield primal feasibility and
    complementary slackness on this instance.
- **Compiling genuine-carrier counterexample & repaired theorems**
  (`Papers/arxiv_2005_00269/SingleUserDual.lean`):
  - Counterexample: `counterexampleNet`, `counterexample_strict_integrality_gap_and_dual_infeasible`.
  - Repaired theorems: `theorem2_lagrangian_maximizer` and `theorem2_lagrangian_maximizer_unique`
    (exact maximization of the inner Lagrangian Eq. (34) over the box domain for all $\alpha > 0$),
    `onOffDinkelbachObj_le_onOffDualFunc` (weak duality),
    `theorem2_integer_optimal_of_complementarySlackness` (global integer optimality whenever the
    dual-primal candidate is primal feasible and satisfies complementary slackness), and
    `theorem2_integer_optimal_of_saddle` (automatic binary feasibility, complementary slackness,
    and global integer optimality at any zero-duality-gap relaxed solution with nonzero switch
    coefficients, inhabited on `RISNetwork 1 2 2` by `exists_saddle_witness_L2_M2`).

```lean
import Papers.arxiv_2005_00269.SingleUserDual

open Papers.arxiv_2005_00269

example :
    let net := counterexampleNet
    let θ₀ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 0
    let lam₀ : ℝ := 1 / 10
    let xHalf : Fin 3 → ℝ := fun _ ↦ 1 / 2
    (∀ x y z, FeasibleLinearizedOnOff net θ₀ 1 x y z →
        y ≤ 1 ∧ onOffDinkelbachObj net 1 lam₀ (x, y) ≤ 3 / 5) ∧
      FeasibleRelaxedOnOff net θ₀ 1 xHalf (3 / 2) 0 ∧
      4 / 5 < onOffDinkelbachObj net 1 lam₀ (xHalf, 3 / 2) := by
  obtain ⟨h1, h2, h3, _⟩ := counterexample_strict_integrality_gap_and_dual_infeasible
  exact ⟨h1, h2, h3⟩
```

---

### 4. Exact Binary Subproblem Replacement in Algorithm 3 Step 5

- **Compiled location**: Section III-C, Algorithm 3 Step 5 (`RIS_EE_version3.tex:875–886`),
  calling Algorithm 2 to solve Eq. (23).
- **Compiled statement**: Step 5 of Algorithm 3 invokes Algorithm 2 (the continuous-relaxation dual
  solver) to obtain the globally optimal binary RIS on-off vector $\boldsymbol{x}^{(n)}$ for
  problem Eq. (23) at fixed $(\boldsymbol{\theta}^{(n)}, p_1^{(n)})$.
- **Analysis & formalization adjustment**: As shown in Note 3 above, Algorithm 2's inner dual
  solver cannot unconditionally guarantee primal feasibility or integer optimality for Eq. (28) on
  instances with a strict McCormick integrality gap. In `SingleUserDual.lean`, the outer Dinkelbach
  convergence of Algorithm 2 is proved conditional on exact inner maximizers
  (`algo2_dinkelbach_monotone_and_tendsto`), and the concrete alternating iteration
  `algo3ConcreteIter` implements Step 5 via `algo3OnOffUpdate`, which maximizes `singleUserEE`
  directly over the finite feasible binary set `feasibleOnOffFinset` ($\subseteq \{0, 1\}^L$). This
  adjustment preserves exact global optimality of Step 5 (`isMaxOn_algo3OnOffUpdate`) and yields
  unconditional feasibility, monotonicity, and energy-efficiency convergence for Algorithm 3
  (`algo3_feasible_monotone_and_tendsto`, `algo3_concrete_isAlgo3Sequence_and_tendsto`).

---

### 5. Multi-User Phase-Shift SCA Equations in Subsection IV-A

- **Compiled location**: Section IV-A, Eq. (42) (`RIS_EE_version3.tex:935–941`), Eq. (45)
  (`RIS_EE_version3.tex:965–967`), Eq. (48) (`RIS_EE_version3.tex:978–982`), and Eq. (49)
  (`RIS_EE_version3.tex:986–994`).
- **Compiled statements**:
  1. Below Eq. (42) (line 940), the stacked cascaded vector is written
     $\boldsymbol{t}_{ki} = [\boldsymbol{t}_{k1i}; \dots; \boldsymbol{t}_{kLi}]$ without the binary
     RIS activation weights $x_l$ appearing in Eq. (41a).
  2. Eqs. (45) and (49) write the first-order Taylor approximation of
     $C \sum_{l,n} (|s_{ln}|^2 - 1)$ on $\boldsymbol{s} \in \mathbb{C}^Q$ as
     $2 C \sum_{l,n} s_{ln}^{(n-1)} (s_{ln} - s_{ln}^{(n-1)})$ without complex conjugation or
     $\mathrm{Re}(\cdot)$ (and omitting $C \sum_{l,n} (|s_{ln}^{(n-1)}|^2 - 1)$).
  3. Eq. (48) writes
     $$2 \mathcal{R}\!\left((\boldsymbol{t}_{kk}^H \boldsymbol{s}^{(n-1)} + \bar{g}_{kk})^H \boldsymbol{t}_{kk}^H \boldsymbol{s}\right) - |\boldsymbol{t}_{kk}^H \boldsymbol{s}^{(n-1)} + \bar{g}_{kk}|^2 \ge \frac{1}{4}\!\left((\beta_k + \eta_k)^2 - (\beta_k^{(n-1)} - \eta_k^{(n-1)})(\beta_k - \eta_k) + (\beta_k^{(n-1)} - \eta_k^{(n-1)})^2\right),$$
     omitting $+\bar{g}_{kk}$ in the second factor on the left-hand side and the factor $2$ on
     $(\beta_k^{(n-1)} - \eta_k^{(n-1)})(\beta_k - \eta_k)$ on the right-hand side; problem
     Eq. (49) also omits the rate-floor constraint Eq. (41b).
- **Analysis**:
  1. When RIS $l$ is off ($x_l = 0$) and has nonzero BS-RIS-user channel, omitting $x_l$ from
     $\boldsymbol{t}_{ki}$ includes inactive RIS reflections in the SINR expression.
  2. For unit-modulus complex phases $s_{ln}^{(n-1)}, s_{ln} \in \mathbb{C}$, the unconjugated sum
     $\sum s_{ln}^{(n-1)} (s_{ln} - s_{ln}^{(n-1)})$ is generally non-real, and even its real part
     fails to minorize $C \sum (|s_{ln}|^2 - 1)$ (for example at $s^{(n-1)} = j$ and $s = 1$, where
     $|s|^2 - 1 = 0$ while $2 C \,\mathrm{Re}(j(1 - j)) = 2C > 0$).
  3. Without $+\bar{g}_{kk}$ in the second factor of the Taylor expansion and the factor $2$ in the
     DC linearization of $-(\beta_k - \eta_k)^2$, tightness fails at the expansion point
     $(\boldsymbol{s}^{(n-1)}, \boldsymbol{\eta}^{(n-1)}, \boldsymbol{\beta}^{(n-1)})$ itself,
     rendering the current feasible iterate infeasible for printed Eq. (48).
- **Compiling genuine-carrier counterexamples & repaired theorems**
  (`Papers/arxiv_2005_00269/MultiUserPhase.lean`):
  - Counterexamples on `RISNetwork 2 2 2 (fun _ ↦ 1)`:
    `errata_muPhase_unweighted_cascaded_mismatch`,
    `errata_muPhase_printed_penalty_not_real_minorant`, and
    `errata_muPhase_printed_sinr_sca_not_self_feasible`.
  - Repaired definitions & theorems: `muStackedCascadedVec` (`muSINRFromUnitVec_muPhaseUnitVec`),
    `muPhaseSCAObj` (`muPhaseSCAObj_self`, `muPhaseSCAObj_le_muPenaltyObj`), `muSinrNumMinorant`
    (`muSinrNumMinorant_self`, `muSinrNumMinorant_le_norm_sq`), `muBilMajorant`
    (`muBilMajorant_self`, `mul_le_muBilMajorant`), and `FeasibleMuPhaseSCA`
    (`feasibleMuPhaseSCA_self`, `feasibleMuPhaseSCA_imp_nonlinear`, `convex_feasibleMuPhaseSCA`,
    `concaveOn_muPhaseSCAObj`, `muPenaltyObj_mono_of_sca_step`).

```lean
import Papers.arxiv_2005_00269.MultiUserPhase

open Papers.arxiv_2005_00269

example :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 1)) (θ : MUPhaseAngles 2 (fun _ ↦ 1))
      (w : MUBeamformer 2 2) (x : Fin 2 → ℝ),
      let sPrev := muPhaseUnitVec θ
      let ηPrev := userSINR net θ x w
      let βPrev := interferencePlusNoise net θ x w
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ (∀ k, 0 < net.P_user k) ∧
      0 < net.P_R ∧ (∀ k, 0 ≤ net.R_req k) ∧ 0 < net.P_max ∧ FeasibleMultiUser net θ w x ∧
      FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev sPrev ηPrev βPrev ∧
      ∀ k, paperPrintedSinrLHS net x w sPrev sPrev k <
        paperPrintedBilRHS (βPrev k) (ηPrev k) (βPrev k) (ηPrev k) :=
  errata_muPhase_printed_sinr_sca_not_self_feasible
```

---

### 6. Greedy RIS On-Off Monotonicity Guard in Algorithm 5 Step 5

- **Compiled location**: Section IV-C–D, Algorithm 4 (`RIS_EE_version3.tex:1100–1121`) and
  Algorithm 5 Step 5 (`RIS_EE_version3.tex:1168–1179`), optimizing problem Eq. (6).
- **Compiled statement**: Algorithm 4 always initializes the active RIS set to all RISs
  $\mathcal{A} = \{1, \dots, L\}$ (`Finset.univ`) and greedily removes one RIS at a time while
  single-RIS deactivation strictly improves feasible energy efficiency. Step 5 of Algorithm 5 calls
  Algorithm 4 at fixed $(\boldsymbol{\theta}^{(n)}, \boldsymbol{w}^{(n)})$ to update
  $\boldsymbol{x}^{(n)}$ inside the alternating loop.
- **Analysis & formalization adjustment**: While literal Algorithm 4 (`greedyOnOffVec`) is
  unconditionally monotone relative to the all-active initialization `Finset.univ`
  (`greedyOnOff_spec`, `greedyOnOff_preserves_feasible_and_improves`), restarting from
  `Finset.univ` at Step 5 of Algorithm 5 can strictly decrease energy efficiency relative to a
  previously feasible iterate $\boldsymbol{x}^{(n-1)}$ when destructive interference traps
  single-RIS deactivation at a suboptimal configuration. For example, on a $K = 1, L = 2, M = 1,
  N_l = 1$ network with $g_1 = 3$, $G_l = 1$, $h_{1l} = -3$, $\theta = 0$, $w_1 = 1$,
  $B = \sigma = \nu = P_B = P_R = 1$, $P_1 = 0$, $R_1 = 2$, $P_{\max} = 2$:
  - Both $\mathcal{A} = \{0, 1\}$ and $\mathcal{A} = \emptyset$ achieve effective channel magnitude
    $|3 - 3|\mathcal{A}|| = 3$ (gain $9$, rate $\log_2(10) \ge 2$), with energy efficiencies
    $\log_2(10)/4$ and $\log_2(10)/2$, respectively.
  - Every singleton subset $\{0\}$ or $\{1\}$ cancels the direct channel ($3 - 3 = 0$), violating
    $R_1 = 2$. Thus literal Algorithm 4 restarted from `Finset.univ` halts at `{0, 1}` with
    $\mathrm{EE} = \log_2(10)/4 < \log_2(10)/2 = \mathrm{EE}(\emptyset)$.
- **Repaired definition & theorems** (`Papers/arxiv_2005_00269/MultiUserGreedy.lean`):
  - `algo5GreedyOnOffUpdate` evaluates `greedyOnOffVec` (restarted from `Finset.univ`) and adopts
    it whenever its candidate energy efficiency is at least that of `activeSetOfBinary xPrev`, and
    otherwise runs greedy single-RIS deactivation starting from `activeSetOfBinary xPrev`.
  - `algo5GreedyOnOffUpdate_spec` and `tendsto_energyEfficiency_algo5_concrete` prove unconditional
    feasibility preservation, 1-opt deactivation stationarity, monotonic energy-efficiency ascent,
    and convergence of the concrete Algorithm 5 alternating sequence.
