/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2012_07705.ControlledTrajectory
public import «Papers».arxiv_2012_07705.ViscosityComparison
public import «Papers».arxiv_2012_07705.TrajectoryMonotonicity
public import «Papers».arxiv_2012_07705.DriftChattering
public import «Papers».arxiv_2012_07705.DriftSubsolutionDPP
public import «Papers».arxiv_2012_07705.TrajectoryViscosityEquivalence
public import «Papers».arxiv_2012_07705.OptimalStopping
public import «Papers».arxiv_2012_07705.OptimalStoppingUniqueness
public import «Papers».arxiv_2012_07705.HybridSwitching
public import «Papers».arxiv_2012_07705.CoupledHJB

/-!
# A Hybrid Control Framework for an Optimal Visiting Problem (`arXiv:2012.07705v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Fabio Bagagiolo, Adriano Festa, and Luciano Marzufero, *"A hybrid control framework for an optimal
visiting problem"*, `arXiv:2012.07705v1` (`2020-12-14`, *IFAC-PapersOnLine* 54(5), 241–246 (2021),
DOI `10.1016/j.ifacol.2021.08.505`).

## Module structure

* `Papers.arxiv_2012_07705.ControlledTrajectory`: Carathéodory controlled ODE trajectories
  `trajectory` (`ODE.IsCaratheodoryLipschitzOn.forwardSol`), Grönwall displacement and initial-data
  perturbation bounds (`\eqref{firstest}`), piecewise-constant control approximation, and visiting
  memory dynamics (`\eqref{eq_stato}`).
* `Papers.arxiv_2012_07705.ViscosityComparison`: Discounted finite-horizon optimal-stopping
  Hamilton–Jacobi variational inequality (`\eqref{VIOT}`), obstacle inequality (`\eqref{tr1}`),
  continuation-set PDE (`\eqref{tr2}`, `\eqref{tr3}`), and Crandall–Ishii–Lions
  doubling-of-variables comparison and uniqueness on `\mathbb{R}^d \times [0, T]`.
* `Papers.arxiv_2012_07705.TrajectoryMonotonicity`: Domain exit time `exitTime`, dynamic
  programming monotonicity `SatisfiesDriftDPPOn`, and the necessity directions `(i) → (ii)` and
  `(i) → (iii)` of Lemma 2.2.
* `Papers.arxiv_2012_07705.DriftChattering`: Compact tubular neighborhood extraction, two-sided
  `C^1` constant-control trajectory extension, and piecewise-constant chattering reduction
  (`satisfiesDriftDPPOn_of_constControl_dpp`) for Lemma 2.2.
* `Papers.arxiv_2012_07705.DriftSubsolutionDPP`: Viscosity subsolution sufficiency `(ii) → (i)`
  (`satisfiesDriftDPPOn_of_isDriftHJSubsolutionOn`) and half-open equivalence
  (`dppInequalityOn_iff_isDriftHJSubsolutionOn`) on `\Omega \times [0, T)`.
* `Papers.arxiv_2012_07705.TrajectoryViscosityEquivalence`: Viscosity supersolution sufficiency
  `(iii) → (i)` (`satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn`), full three-way equivalence
  `tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn` on `\Omega \times (0, T)`,
  and the `t = 0` boundary counterexample `not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn`.
* `Papers.arxiv_2012_07705.OptimalStopping`: Finite-horizon optimal stopping cost `stoppingCost`,
  value function `stoppingValue`, first hitting time `optimalStoppingTime` (`\eqref{star}`),
  Proposition 1, Proposition 2, and Theorem 2.1.
* `Papers.arxiv_2012_07705.OptimalStoppingUniqueness`: Theorem 2.3 proving
  uniqueness in `\mathrm{BUC}(\mathbb{R}^d \times [0, T])` and optimal stopping realization at
  `\tau^*_{(x, t)}(\alpha)`, plus 1D intended-domain viscosity benchmarks.
* `Papers.arxiv_2012_07705.HybridSwitching`: Discrete switching modes `Fin N → Fin 2`,
  admissible successors `switchingSuccessors` (`\mathcal{I}_p`), `targetDistanceSwitchingCost`,
  hybrid schedules `SwitchingSchedule`, switching value `switchingValue` (`\eqref{eq:V-switching}`),
  hierarchical optimal stopping family `hierarchicalStoppingValue` (`V_p`), Proposition 4
  without `C`-boundedness, formal unbounded-cost counterexamples to
  Proposition 3, and repaired Proposition 3 under bounded `C` (see
  `README.md#formalization-notes`).
* `Papers.arxiv_2012_07705.CoupledHJB`: Mode Hamiltonian `modeHamiltonian` (`H^p`),
  unbounded-cost `\mathrm{BUC}` nonexistence for `\eqref{V}` and `\eqref{P}`, repaired Theorem
  2.4 and Theorem 2.5 under bounded `C`, and planar two-target
  (`d = 2, m = 2, N = 2`) witnesses for both un-truncated `targetDistanceSwitchingCost` and
  bounded `C`.
-/

namespace Papers.arxiv_2012_07705

end Papers.arxiv_2012_07705
