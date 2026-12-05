# A Hybrid Control Framework for an Optimal Visiting Problem (`arXiv:2012.07705v1`)

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) —
with zero `sorry`s and zero custom axioms — of the mathematical definitions, lemmas, propositions,
and theorems in Fabio Bagagiolo, Adriano Festa, and Luciano Marzufero, *"A hybrid control framework
for an optimal visiting problem"*, `arXiv:2012.07705v1` (`2020-12-14`, *IFAC-PapersOnLine* 54(5),
241–246 (2021), DOI `https://doi.org/10.1016/j.ifacol.2021.08.505`).

In Section 2.1 (`IFACProc_definitiva.tex:267–273`), the switching cost `C(x, p, p')` is assumed
nonnegative and uniformly continuous in `x` without boundedness, and is exemplified at line 268 by
the unbounded target-distance switching cost `C(x, p, p') = \sum_{j=1}^N \chi_j(p, p') d(x, \mathcal{T}_j)`.
This package proves Proposition 4 (`V(x, t, p) = V_p(x, t)`) for general nonnegative `C` without
boundedness (including `targetDistanceSwitchingCost`), proves formal counterexamples showing that
for `targetDistanceSwitchingCost` neither `V` nor `V_p` lies in `\mathrm{BUC}(\mathbb{R}^d \times [0, T])`
and no `\mathrm{BUC}` solution exists for Eq. (25) or Eq. (26), and proves Proposition 3 and
Theorems 2.4–2.5 under the sharp added spatial boundedness hypothesis `hC_bdd` on `C` (see
`## Formalization Notes`).

## Formalization Notes

Reference source: LaTeX source (`IFACProc_definitiva.tex`) of `arXiv:2012.07705v1`
(`2020-12-14`, Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, *"A hybrid control framework for
an optimal visiting problem"*, *IFAC-PapersOnLine* 54(5), 241–246 (2021),
DOI `https://doi.org/10.1016/j.ifacol.2021.08.505`).

### Formalization notes

1. **Omitted spatial boundedness of the switching cost `C` in Proposition 3
   (`IFACProc_definitiva.tex:1026–1047`), Theorem 2.4 (Eq. (25),
   `IFACProc_definitiva.tex:1115–1128`), and Theorem 2.5 (Eq. (26),
   `IFACProc_definitiva.tex:1130–1148`) (`arXiv:2012.07705v1`)**:
   In Section 2.1 (`IFACProc_definitiva.tex:267–273`), the running cost
   `\ell : \mathbb{R}^d \times A \times \mathcal{I} \times [0, T] \to [0, +\infty[` is assumed
   bounded, continuous, and uniformly continuous in `x`, whereas the switching cost
   `C : \mathbb{R}^d \times \mathcal{I} \times \mathcal{I} \to [0, +\infty[` is only assumed
   uniformly continuous in `x \in \mathbb{R}^d` (without boundedness), and is illustrated at
   `IFACProc_definitiva.tex:268` by the unbounded target-distance switching cost
   `C(x, p, p') = \sum_{j=1}^N \chi_j(p, p') d(x, \mathcal{T}_j)`.
   - **Formal counterexample under the stated Section 2.1 hypotheses**: For any `d \ge 1`, `N \ge 1`,
     nonempty compact targets `\mathcal{T}_j \subset \mathbb{R}^d`, bounded Lipschitz drift
     `\|f\| \le M`, `\ell \ge 0`, `\lambda \ge 0`, and non-terminal mode `p \neq \bar{p}` with
     `p^l = 0`, any controlled trajectory satisfies `\|y(\tau) - x\| \le M(\tau - t)`, giving the
     coercive lower bound
     `V(x, t, p) = V_p(x, t) \ge e^{-\lambda(T - t)}(d(x, \mathcal{T}_l) - M(T - t))`
     (`Papers.arxiv_2012_07705.switchingValue_targetDistanceSwitchingCost_ge`) and terminal
     obstacle growth `\psi_p(x, T) \ge d(x, \mathcal{T}_l)`
     (`Papers.arxiv_2012_07705.infDist_le_switchingObstacle_terminal`). Consequently, neither
     `V(\cdot, \cdot, p)` nor `V_p` belongs to `\mathrm{BUC}(\mathbb{R}^d \times [0, T])`
     (`Papers.arxiv_2012_07705.not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost`,
     `Papers.arxiv_2012_07705.not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost`),
     and no `\mathrm{BUC}(\mathbb{R}^d \times [0, T])` viscosity solution exists for Eq. (25) or
     Eq. (26)
     (`Papers.arxiv_2012_07705.not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost`,
     `Papers.arxiv_2012_07705.not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost`).
     Joint non-vacuity of all Section 2.1 hypotheses together with these refutations on the concrete
     planar two-target problem (`d = 2, m = 2, N = 2`) is proved in
     `Papers.arxiv_2012_07705.planarTwoTargets_disjoint_compact_nonempty`,
     `Papers.arxiv_2012_07705.planarTwoTargets_untruncated_cost_hypotheses`, and
     `Papers.arxiv_2012_07705.planarTwoTargets_counterexample_not_buc`.
   - **Sharp amended statements and unbounded-cost Proposition 4**:
     - **Proposition 4 (`IFACProc_definitiva.tex:1049–1107`)** requires neither
       boundedness nor uniform continuity of `C`: both the one-step Bellman identity and the
       equivalence `V(x, t, p) = V_p(x, t)` hold for arbitrary nonnegative `\ell` and `C`
       (`Papers.arxiv_2012_07705.switchingValue_eq_sInf_step`,
       `Papers.arxiv_2012_07705.switchingValue_eq_hierarchicalStoppingValue`), applying directly to
       the un-truncated `targetDistanceSwitchingCost`
       (`Papers.arxiv_2012_07705.planarTwoTargets_prop4_untruncated`).
     - **Proposition 3, Theorem 2.4 (Eq. (25)), and Theorem 2.5 (Eq. (26))**
       hold in `\mathrm{BUC}(\mathbb{R}^d \times [0, T])` once spatial boundedness of `C(\cdot, p, p')`
       on `\mathbb{R}^d` (`hC_bdd`, mirroring the boundedness assumed on `\ell` at line 267) is added
       (`Papers.arxiv_2012_07705.isBoundedUniformContinuousOn_hierarchicalStoppingValue`,
       `Papers.arxiv_2012_07705.isBoundedUniformContinuousOn_switchingValue`,
       `Papers.arxiv_2012_07705.isStoppingHJViscositySolution_hierarchicalStoppingValue`,
       `Papers.arxiv_2012_07705.eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution`,
       `Papers.arxiv_2012_07705.isCoupledHJViscositySolution_hierarchicalStoppingValue`,
       `Papers.arxiv_2012_07705.eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution`, and
       `Papers.arxiv_2012_07705.planarTwoTargetWitness_main`).

### Formalized Boundary Nuances

1. **Initial-time boundary `t = 0` in Lemma 2.2 (lines 913–931)**:
   Lemma 2.2 states that along trajectories remaining in an open spatial set `\Omega \subseteq \mathbb{R}^d`,
   the dynamic programming inequality `(i)` is equivalent to the drift Hamilton–Jacobi viscosity
   subsolution inequality `(ii)` on `\Omega \times [0, T)`, and pairs `(ii)` with the drift
   supersolution inequality `(iii)`. At `t = 0` on `\Omega \times [0, T)`, lower-touching one-sided
   test functions (`IsLocalMinOn (u - \phi)`, e.g. `\phi(x, t) = -t`) can have arbitrarily negative
   time derivatives `\phi_t(x_0, 0)`, violating the supersolution inequality `(iii)`
   `\phi_t - \lambda u - H \ge 0` (whereas arbitrarily positive `\phi_t` corresponds to upper-touching
   subsolution test functions and still satisfies `(ii)`). Thus `(i) \iff (ii)` holds on
   `\Omega \times [0, T)` (`dppInequalityOn_iff_isDriftHJSubsolutionOn`), while the three-way
   equivalence `(i) \iff (ii) \iff (iii)` holds on the interior time interval `\Omega \times (0, T)`
   (`tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn`), as witnessed at `t = 0`
   by `not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn`.
2. **Weakly vs. strictly increasing switching times at `t = T` (line 251 vs. Eq. (24), line 1076)**:
   Section 2.1 (line 251) writes switching instants as `t \le t_1 < t_2 < \dots < t_m \le T`,
   whereas Proposition 4 (Eq. (24), line 1076) writes `t \le t_1 \le t_2 \le T` so that
   simultaneous switches are permitted at the terminal horizon `t = T`. Both `SwitchingSchedule`
   (weakly increasing instants) and `SwitchingSchedule.IsStrict` (strictly increasing instants)
   are formalized in `HybridSwitching.lean`, together with `not_exists_strictSchedule_terminal_two`
   recording that at `t = T` with `N = 2` and `p = (0, 0)` no strict two-switch schedule exists.

## Source & Attribution

- **Title**: *A hybrid control framework for an optimal visiting problem*
- **Authors**: Fabio Bagagiolo, Adriano Festa, Luciano Marzufero
- **Copyright**: Copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero
- **Archive & Publication**: `arXiv:2012.07705v1` (`2020-12-14`,
  <https://arxiv.org/abs/2012.07705>); published in *IFAC-PapersOnLine*, 54(5), 241–246 (2021),
  DOI <https://doi.org/10.1016/j.ifacol.2021.08.505>
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set
  forth in the CC BY 4.0 legal code.
- **Adaptation Notice**: This Lean 4 formalization is an adapted work translating the mathematical
  definitions, statements, and proofs from the LaTeX source (`IFACProc_definitiva.tex`) of
  `arXiv:2012.07705v1` into Lean 4 under `namespace Papers.arxiv_2012_07705`. No endorsement by
  the original authors is implied.

## Formalized Results (`namespace Papers.arxiv_2012_07705`)

| Paper Item (`IFACProc_definitiva.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Controlled ODE & visiting memory (Eq. (1), Eq. (8), lines 208–229, 312–335) | `ControlledTrajectory.lean` | `admissibleControls`, `trajectory`, `norm_trajectory_sub_le`, `norm_trajectory_sub_trajectory_le`, `visitingMemory`, `visitingTrajectory` |
| Optimal-stopping HJB variational inequality & comparison (Eq. (10), Eq. (19)–(21), lines 485–510, 947–960) | `ViscosityComparison.lean` | `stoppingHamiltonian`, `IsStoppingHJViscositySolution`, `le_obstacle_of_isStoppingHJSubsolution`, `isSpaceTimeDriftHJSolutionOn_continuationSet`, `eq_of_isStoppingHJViscositySolution` |
| Lemma 2.2 (lines 913–931) | `TrajectoryMonotonicity.lean`, `DriftChattering.lean`, `DriftSubsolutionDPP.lean`, `TrajectoryViscosityEquivalence.lean` | `exitTime`, `SatisfiesDriftDPPOn`, `dppInequalityOn_iff_isDriftHJSubsolutionOn`, `tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn` |
| Proposition 1 (lines 354–382) | `OptimalStopping.lean` | `stoppingCost`, `stoppingValue`, `isBoundedUniformContinuousOn_stoppingValue` |
| Proposition 2 (lines 385–483) | `OptimalStopping.lean` | `stoppingValue_le_obstacle`, `stoppingValue_le_integral_add_stoppingValue`, `exists_pos_forall_stoppingValue_eq_sInf` |
| Theorem 2.1 (lines 490–587) | `OptimalStopping.lean` | `isStoppingHJViscositySolution_stoppingValue` |
| Theorem 2.3 (Eq. (18), lines 933–1013) | `OptimalStoppingUniqueness.lean` | `optimalStoppingTime`, `eq_stoppingValue_of_isStoppingHJViscositySolution`, `stoppingValue_eq_sInf_optimalStoppingTime`, `isStoppingHJViscositySolution_eq_sInf_optimalStoppingTime` |
| Discrete switching relaxation & hierarchical stopping (Eq. (2), Eq. (3)–(5), lines 240–305) | `HybridSwitching.lean` | `terminalMode`, `switchingSuccessors`, `targetDistanceSwitchingCost`, `SwitchingSchedule`, `switchingCost`, `switchingValue`, `hierarchicalStoppingValue`, `switchingObstacle` |
| Proposition 3 (lines 1026–1047): counterexample for unbounded `C` & repaired `BUC` under bounded `C` | `HybridSwitching.lean` | `switchingValue_targetDistanceSwitchingCost_ge`, `not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost`, `not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost`, `isBoundedUniformContinuousOn_hierarchicalStoppingValue`, `isBoundedUniformContinuousOn_switchingValue` |
| Proposition 4 (lines 1049–1107, without `C`-boundedness) | `HybridSwitching.lean`, `CoupledHJB.lean` | `switchingValue_eq_sInf_step`, `switchingValue_eq_hierarchicalStoppingValue`, `planarTwoTargets_prop4_untruncated` |
| Theorem 2.4 (Eq. (25), lines 1115–1128) | `CoupledHJB.lean` | `modeHamiltonian`, `not_exists_buc_isStoppingHJViscositySolution_targetDistanceSwitchingCost`, `isStoppingHJViscositySolution_hierarchicalStoppingValue`, `eq_hierarchicalStoppingValue_of_isStoppingHJViscositySolution` |
| Theorem 2.5 (Eq. (26), lines 1130–1148) & 2D two-target witnesses | `CoupledHJB.lean` | `coupledObstacle`, `not_exists_buc_isCoupledHJViscositySolution_targetDistanceSwitchingCost`, `planarTwoTargets_counterexample_not_buc`, `isCoupledHJViscositySolution_hierarchicalStoppingValue`, `eq_hierarchicalStoppingValue_of_isCoupledHJViscositySolution`, `planarTwoTargetWitness_main` |
