# Sharp Weak Bounds for $p$-adic Hardy Operators on $p$-adic Linear Spaces (`arXiv:2002.08045v1`)

Complete Lean 4 formalization of Amjad Hussain, Naqash Sarfraz, and Ferit Gürbüz, *Sharp Weak Bounds for $p$-adic Hardy operators on $p$-adic Linear Spaces* (`arXiv:2002.08045v1`, `math.CA`, 2020).

Every compiled definition, structural observation, and theorem in `arXiv:2002.08045v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Formalization Notes

Source: Amjad Hussain, Naqash Sarfraz, and Ferit Gürbüz, *Sharp Weak Bounds for $p$-adic Hardy operators on $p$-adic Linear Spaces*, `arXiv:2002.08045v1` (`main.tex`).

- **Definition 1.2 (`main.tex:83`, weak-$L^q(B_\gamma)$ display typo):** The display equation for $\|f\|_{WL^q(B_\gamma)}$ omits the leading threshold factor $\lambda$ inside $\sup_{\lambda>0} \lambda \, |\{\mathbf{x}\in B_\gamma : |f(\mathbf{x})|>\lambda\}|^{1/q}$, whereas Section 3 (`main.tex:214`, `main.tex:251`, `main.tex:259`) uses the standard weak-$L^q(B_\gamma)$ quasinorm with the threshold factor $t$ present. `padicWeakCentralMorreyBallTerm` uses the standard weak-$L^q(B_\gamma)$ quasinorm via `MeasureTheory.eLorentzNorm`, matching Section 3.
- **Standing dimension convention $n \ge 1$ (`main.tex:53`, `[NeZero n]`):** Section 1 introduces $\mathbb{Q}_p^n$ via coordinate tuples $(x_1, \dots, x_n)$ with $n \ge 1$. Because `n : ℕ` admits $n = 0$ in Lean (where $\mathbb{Q}_p^0 = \{\mathbf{0}\}$ and $H^p f \equiv 0$), the standing convention $n \ge 1$ is stated explicitly via `[NeZero n]` where needed (for example, in the Definition 1.1 subcritical collapse for $\lambda < -1/q$ and in Theorem 3.1).

## Source & Attribution

- **Title**: *Sharp Weak Bounds for p-adic Hardy operators on p-adic Linear Spaces*
- **Author(s)**: Amjad Hussain, Naqash Sarfraz, Ferit Gürbüz
- **Copyright**: Copyright © 2020 Amjad Hussain, Naqash Sarfraz, Ferit Gürbüz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.08045v1 (`arXiv:2002.08045v1`); arXiv math.CA (2020-02-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `PaperLib.NumberTheory.Padics.HaarVolume` (upstream `PaperLib`): normalized additive Haar measure on $\mathbb{Q}_p^n$ (`Padic.padicHaarMeasure`, `Padic.padicHaarMeasure_closedBall_zero_one`), closed ball and sphere volumes (`Padic.addHaar_closedBall_zpow`, `Padic.padicHaarMeasure_closedBall_zpow`, `Padic.addHaar_sphere_zpow`, `Padic.padicHaarMeasure_sphere_zpow`), and countable sphere decomposition (`Padic.lintegral_eq_tsum_sphere_zpow`).
- `PaperLib.MeasureTheory.Function.LorentzSpace` (upstream `PaperLib`): Lorentz weak-$L^q$ quasinorm `MeasureTheory.eLorentzNorm` and membership `MeasureTheory.MemLorentz`.
- [`Papers/arxiv_2002_08045/Defs.lean`](Papers/arxiv_2002_08045/Defs.lean): weighted $p$-adic weak Lebesgue spaces (`weightedPadicMeasure`, `weightedWeakLpENorm`, `MemWeightedWeakLp`), strong and weak $p$-adic central Morrey spaces (`padicCentralMorreyENorm`, `MemPadicCentralMorrey`, `padicWeakCentralMorreyENorm`, `MemPadicWeakCentralMorrey`), the $p$-adic fractional and classical Hardy operators (`padicFractionalHardyOp`, `padicHardyOp`), and the unit-ball extremal indicator (`unitBallIndicator`).
- [`Papers/arxiv_2002_08045/FractionalHardyWeak.lean`](Papers/arxiv_2002_08045/FractionalHardyWeak.lean): power weight `padicPowerWeight`, pointwise radial bound (2.1) (`norm_padicFractionalHardyOp_le`), weighted weak endpoint estimate (2.2) (`padicFractionalHardyOp_weak_bound`), extremal evaluation (2.3) (`padicFractionalHardyOp_unitBallIndicator_eq`, `padicFractionalHardyOp_unitBallIndicator_weak_eq`), and Theorem 2.1 (`padicFractionalHardyOp_weak_optimal_const`, `padicFractionalHardyOp_sharp_weak_bound`).
- [`Papers/arxiv_2002_08045/HardyMorrey.lean`](Papers/arxiv_2002_08045/HardyMorrey.lean): pointwise central Morrey bound (`norm_padicHardyOp_le_centralMorrey`), weak central Morrey inequality (3.1) (`padicHardyOp_weakCentralMorrey_le`), extremal evaluation (3.2) (`padicCentralMorreyENorm_unitBallIndicator`, `padicHardyOp_unitBallIndicator_eq`, `padicWeakCentralMorreyBallTerm_padicHardyOp_unitBallIndicator_of_nonpos`, `padicHardyOp_unitBallIndicator_weakCentralMorrey_eq`), and Theorem 3.1 (`padicHardyOp_weakCentralMorrey_optimal_const`, `padicHardyOp_sharp_weakCentralMorrey_bound`).

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, lines 53–64 | $\mathbb{Q}_p^n$, balls $B_k(\mathbf{a})$, spheres $S_k(\mathbf{a})$, and Haar volumes | `Padic.padicHaarMeasure`, `Padic.padicHaarMeasure_closedBall_zpow`, `Padic.padicHaarMeasure_sphere_zpow` |
| Section 1, lines 67–73 | Weighted weak Lebesgue space $L^{q,\infty}(w;\mathbb{Q}_p^n)$ | `weightedPadicMeasure`, `weightedWeakLpENorm`, `MemWeightedWeakLp` |
| Section 1, Definition 1.1 (lines 74–78) | Central Morrey space $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ and boundary cases $\lambda = -1/q$, $\lambda < -1/q$ | `padicCentralMorreyENorm`, `MemPadicCentralMorrey`, `padicCentralMorreyENorm_neg_inv_eq_eLpNorm`, `ae_eq_zero_of_padicCentralMorreyENorm_lt_top_of_lt` |
| Section 1, Definition 1.2 (lines 79–86) | Weak central Morrey space $W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ and embedding $\dot{B}^{q,\lambda} \subseteq W\dot{B}^{q,\lambda}$ | `padicWeakCentralMorreyENorm`, `MemPadicWeakCentralMorrey`, `padicWeakCentralMorreyENorm_neg_inv_eq_weakLp`, `padicWeakCentralMorreyENorm_le_centralMorreyENorm`, `MemPadicCentralMorrey.toWeak` |
| Section 1, lines 100–102 | $p$-adic fractional Hardy operator $H_\alpha^p$ and Hardy operator $H^p$ | `padicFractionalHardyOp`, `padicHardyOp` |
| Section 2, Theorem 2.1 (lines 112–197) | Sharp weighted weak endpoint estimate for $H_\alpha^p$ ($0 < \alpha < n$, $n + \gamma > 0$) | `padicPowerWeight`, `norm_padicFractionalHardyOp_le`, `padicFractionalHardyOp_weak_bound`, `padicFractionalHardyOp_unitBallIndicator_eq`, `padicFractionalHardyOp_unitBallIndicator_weak_eq`, `padicFractionalHardyOp_weak_optimal_const`, `padicFractionalHardyOp_sharp_weak_bound` |
| Section 3, Theorem 3.1 (lines 203–276) | Sharp weak central Morrey estimate for $H^p$ ($1 \le q < \infty$, $-1/q \le \lambda < 0$) | `norm_padicHardyOp_le_centralMorrey`, `padicHardyOp_weakCentralMorrey_le`, `padicCentralMorreyENorm_unitBallIndicator`, `padicHardyOp_unitBallIndicator_eq`, `padicWeakCentralMorreyBallTerm_padicHardyOp_unitBallIndicator_of_nonpos`, `padicHardyOp_unitBallIndicator_weakCentralMorrey_eq`, `padicHardyOp_weakCentralMorrey_optimal_const`, `padicHardyOp_sharp_weakCentralMorrey_bound` |
