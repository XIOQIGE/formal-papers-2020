# Formalization of `arXiv:2007.09132v1`: Nonlinear ABC Fractional Differential Equations

Lean 4 (`v4.36.0`, `module` system) formalization of **all** compiled definitions, lemmas, propositions, theorems, corollaries, and remarks (Sections 1–6) of Kishor D. Kucche and Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative* (`arXiv:2007.09132v1`, `main.tex`).

## Source & Attribution

- **Title**: *Analysis of Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*
- **Author(s)**: Kishor D. Kucche, Sagar T. Sutar
- **Copyright**: Copyright © 2020 Kishor D. Kucche, Sagar T. Sutar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.09132 (`arXiv:2007.09132`, `arXiv:2007.09132v1`); DOI: https://doi.org/10.1016/j.chaos.2020.110556
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Namespace & completeness**: All paper declarations live inside `namespace Papers.arxiv_2007_09132` across the modules in `Papers/arxiv_2007_09132/`. Every compiled mathematical result in Sections 1–6 of `main.tex` is formalized. Where literal statements in the source preprint are overly broad or omit required hypotheses (Lemma 2.2, Corollary 4.3, Theorem 4.4, Lemma 5.1, Theorem 5.3, Theorem 5.4, Theorem 6.1, Theorem 6.2), we prove **both** explicit counterexamples under standard Lean axioms and the **sharp repaired theorems** carrying the required hypotheses, together with non-constant intended-domain witnesses (see [Formalization Notes](#formalization-notes)).
- **Canonical carriers reused**:
  - Sobolev space $H^p(\Omega) = W^{p, 2}(\Omega)$ via `TauCeti.Wkp volume Ω 2 p` (`SobolevH`), `TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` (`TauCeti.Analysis.Sobolev.W1p.Basic`, `TauCeti.Analysis.Sobolev.Wkp.Basic`, `TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous`), bridged to `AbsolutelyContinuousOnInterval` (`TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`) via `Papers.arxiv_2007_09132.MemSobolevH1Icc`.
  - Mittag-Leffler, Prabhakar, Riemann–Liouville, and Atangana–Baleanu operators via `Real.mittagLefflerOne`, `Real.mittagLeffler`, `Real.prabhakar`, `Complex.prabhakar`, `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.atanganaBaleanuIntegral`, `MeasureTheory.atanganaBaleanuCaputoDeriv`, and `MeasureTheory.atanganaBaleanuRLDeriv` (`PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu`), together with the Pollard branch-cut integral representation (`PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay`), Mittag-Leffler bounds (`PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds`), upper incomplete gamma estimates (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`), and scalar integration by parts, Kato, and Grönwall inequalities (`PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall`).
  - Banach fixed-point engine via `ContractingWith` (`Mathlib.Topology.MetricSpace.Contracting`).

## Module Map

| Module | Mathematical scope |
| :--- | :--- |
| `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu` | Paper-independent Banach-valued Atangana–Baleanu integral, Caputo and RL fractional derivatives, Prabhakar kernel action, left/right inversion, and Lipschitz preservation |
| `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall` | Paper-independent scalar integration by parts, kernel positivity, extremum principles, fractional Kato inequality, and sub-critical Atangana–Baleanu Grönwall inequality |
| [Preliminaries.lean](Papers/arxiv_2007_09132/Preliminaries.lean) | Sections 1–2: `SobolevH`, `MemSobolevH1Icc` API, `IsABNormalization`, inversion at $0$, Lemma 2.2 counterexamples & repairs, and IVP/Volterra/extremal/global solution predicates |
| [ExtremumEstimates.lean](Papers/arxiv_2007_09132/ExtremumEstimates.lean) | Section 3 (Theorems 3.1–3.4): Pollard spectral kernel integral, integration by parts at zeros, extremum estimates, and strict witnesses |
| [Comparison.lean](Papers/arxiv_2007_09132/Comparison.lean) | Section 4 (Theorems 4.1–4.5, Corollaries 4.3 & 4.6, Remark 4.7): strict & sub-critical Lipschitz comparison, Grönwall counterexamples & repairs, periodic comparison counterexample & repairs, $E_{\alpha, 2}$ bound, and consistency $f(0, \omega_0) = 0$ |
| [BieleckiEngine.lean](Papers/arxiv_2007_09132/BieleckiEngine.lean) | Reusable Section 5–6 analytic engine: `abCylinder`, `localExistenceHorizon`, clamping `abClamp`, Bielecki exponential rate selection, and weighted integral bounds |
| [VolterraEquivalence.lean](Papers/arxiv_2007_09132/VolterraEquivalence.lean) | Section 5 (Lemma 5.1): Bielecki contraction uniqueness & existence, forward implication, non-consistency & non-Lipschitz counterexamples, and repaired Volterra equivalence |
| [LocalExistence.lean](Papers/arxiv_2007_09132/LocalExistence.lean) | Section 5 (Theorems 5.2–5.3): quantitative fractional Hölder-Lipschitz bound, family equicontinuity, inconsistency counterexample, sharp local existence & uniqueness, and trigonometric witness |
| [ExtremalSolutions.lean](Papers/arxiv_2007_09132/ExtremalSolutions.lean) | Section 5 (Theorem 5.4): `extremalExistenceHorizon`, inconsistency & $\varepsilon$-perturbation counterexamples, strict cylinder invariance, extremal solution existence, and trigonometric witness |
| [GlobalComparison.lean](Papers/arxiv_2007_09132/GlobalComparison.lean) | Section 6 (Theorem 6.1): strict crossing positivity, $\varepsilon$-perturbation & critical-rate counterexamples, sharp global comparison repairs, modulus comparison helper, and witness |
| [GlobalExistence.lean](Papers/arxiv_2007_09132/GlobalExistence.lean) | Section 6 (Theorem 6.2): finite-time fold-singularity counterexample without sub-critical local Lipschitz regularity, sharp global existence & uniqueness on $[0, \infty)$, and global witness |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declarations (`Papers.arxiv_2007_09132.*`) | Notes |
| :--- | :--- | :--- |
| Sec. 1, Eqs. (1.1)–(1.2) (lines 79–84) | `IsABCFDESolutionOn` (+ `_def`, `_iff`, `.mono`, `.congr`) | IVP in $H^1(0, T) \cap C([0, T])$ |
| Sec. 2, Def. 2.1 (lines 92–95) | `SobolevH`, `sobolevHOneToW1p`, `MemSobolevH1Icc`, `memSobolevH1Icc_iff_absolutelyContinuousOnInterval` | Integer Sobolev order $p \in \mathbb{N}$ on `TauCeti.Wkp` ([Formalization Notes](#formalization-notes)) |
| Sec. 2, Def. 2.2 (lines 96–113) | `IsABNormalization`, `MeasureTheory.atanganaBaleanuCaputoDeriv`, `atanganaBaleanuIntegral`, `Real.mittagLefflerOne`, `riemannLiouvilleIntegral`, `MemSobolevH1Icc.continuousOn_atanganaBaleanuCaputoDeriv` | Canonical Banach-valued operators |
| Sec. 2, Lem. 2.1 (lines 114–118) | `atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero` | Left inversion on `MemSobolevH1Icc 0 T` |
| Sec. 2, Def. 2.3 (lines 121–134) | `Complex.prabhakar`, `Real.prabhakar`, `prabhakar_one_gamma`, `mittagLefflerOne_def` | Generalized three-parameter Mittag-Leffler |
| Sec. 2, Lem. 2.2 (lines 135–140) | `abCaputo_prabhakar_counterexample_beta_one`, `abCaputo_complex_prabhakar_counterexample_beta_one`, `abCaputo_prabhakar_counterexample_arbitrary_lambda`, `atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero`, `atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero`, `atanganaBaleanuRLDeriv_rpow_prabhakar_zero`, `memSobolevH1Icc_rpow_prabhakar_zero` | Counterexamples & sharp repairs for $\mathrm{Re}(\beta) > 1$ and $\lambda = -\frac{\alpha}{1 - \alpha}$ on $[0, T]$ ([Formalization Notes](#formalization-notes)) |
| Sec. 3, Thm. 3.1 (lines 143–196) | `pollardSpectralKernel`, `mittagLefflerOne_neg_rpow_eq_pollardIntegral`, `mittagLefflerOne_abKernel_eq_pollardIntegral`, `abCaputo_eq_neg_mul_add_integral_of_apply_eq_zero`, `abCaputo_nonneg_of_zero_of_nonpos`, `abCaputo_nonneg_of_differentiableOn_zero_of_nonpos`, `abCaputo_strict_pos_witness_sub` | Sobolev and differentiable-$L^2$ variants + strict witness |
| Sec. 3, Thm. 3.2 (lines 199–209) | `abCaputo_nonpos_of_zero_of_nonneg`, `abCaputo_nonpos_of_differentiableOn_zero_of_nonneg`, `abCaputo_strict_neg_witness_sub` | Dual nonpositivity estimate + strict witness |
| Sec. 3, Thm. 3.3 (lines 212–231) | `abCaputo_nonneg_of_isMaxOn`, `abCaputo_nonneg_of_differentiableOn_isMaxOn`, `abCaputo_interior_max_witness` | Handles $\tau_0 = 0$ directly ([Formalization Notes](#formalization-notes)) |
| Sec. 3, Thm. 3.4 (lines 234–241) | `abCaputo_nonpos_of_isMinOn`, `abCaputo_nonpos_of_differentiableOn_isMinOn`, `abCaputo_interior_min_witness` | Dual minimum estimate + interior witness |
| Sec. 4, Thm. 4.1 (lines 244–256) | `abCaputo_strict_comparison`, `abCaputo_strict_comparison_witness` | Strict comparison principle on $[0, T]$ |
| Sec. 4, Thm. 4.2 (lines 286–295) | `abCaputo_lipschitz_comparison`, `IsABCFDESolutionOn.eqOn_of_oneSidedLipschitz`, `abCaputo_mittagLefflerOne_rpow_zero_lt`, `abCaputo_lipschitz_comparison_witness` | Proved for all $L < B(\alpha) / (1 - \alpha)$ via stepwise IBP ([Formalization Notes](#formalization-notes)) |
| Sec. 4, Cor. 4.3 (lines 349–354) | `abCaputo_linear_critical_counterexample`, `abCaputo_linear_subcritical_prefactor_counterexample`, `abCaputo_linear_comparison_of_nonpos`, `abCaputo_linear_gronwall_of_nonneg` | Counterexamples at critical/sub-critical rates & sharp Grönwall repair ([Formalization Notes](#formalization-notes)) |
| Sec. 4, Thm. 4.4 (lines 373–383) | `abCaputo_periodic_antitone_counterexample`, `abCaputo_periodic_comparison_Ioc`, `abCaputo_strictAnti_comparison`, `abCaputo_periodic_comparison_witness` | Counterexample under `Antitone` & sharp repairs under `StrictAnti` ([Formalization Notes](#formalization-notes)) |
| Sec. 4, Thm. 4.5 (lines 389–401) | `integral_mittagLefflerOne_abRate_eq`, `abCaputo_abs_le_mittagLeffler_mul`, `abCaputo_exists_mittagLeffler_bound_of_contDiffOn`, `MeasureTheory.atanganaBaleanuCaputoDeriv_same` | Quantitative $E_{\alpha, 2}$ bound and vanishing at $0$ |
| Sec. 4, Cor. 4.6 (lines 403–408) & Rem. 4.7 (lines 409–411) | `abCaputo_rhs_eval_zero`, `IsABCFDESolutionOn.consistent_at_zero`, `IsABVolterraSolutionOn.apply_zero_eq_iff` | Initial-value consistency criterion $f(0, \omega_0) = 0$ |
| Sec. 5, Lem. 5.1 (lines 420–436) | `IsABVolterraSolutionOn`, `IsABVolterraSolutionOn.eqOn_of_lipschitz`, `exists_unique_isABVolterraSolutionOn_of_lipschitz`, `IsABCFDESolutionOn.isABVolterraSolutionOn`, `abVolterra_not_abcFDE_of_inconsistent`, `abVolterra_not_abcFDE_of_nonLipschitz`, `isABCFDESolutionOn_iff_isABVolterraSolutionOn`, `isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder` | Counterexamples without $f(0, \omega_0) = 0$ or sub-critical Lipschitz & sharp equivalence ([Formalization Notes](#formalization-notes)) |
| Sec. 5, Thm. 5.2 (lines 438–470) | `abCylinder`, `abVolterra_sub_le`, `IsABCFDESolutionOn.abs_sub_le`, `equicontinuous_abVolterraSolution_family`, `equicontinuous_abCFDESolution_family` | Cylinder containment & $\alpha$-Hölder modulus repair ([Formalization Notes](#formalization-notes)) |
| Sec. 5, Thm. 5.3 (lines 473–548) | `localExistenceHorizon`, `not_exists_abCFDESolutionOn_of_inconsistent`, `exists_local_abCFDESolutionOn`, `IsABCFDESolutionOn.eqOn_of_mem_abCylinder`, `exists_abCFDESolutionOn_of_bounded_lipschitz`, `exists_local_abCFDESolutionOn_witness` | Inconsistency counterexample, sharp local existence & uniqueness, and witness ([Formalization Notes](#formalization-notes)) |
| Sec. 5, Thm. 5.4 (lines 551–623) | `IsMaximalABCFDESolutionOn`, `IsMinimalABCFDESolutionOn`, `IsExtremalABCFDESolutionOn`, `extremalExistenceHorizon`, `not_exists_extremal_abCFDESolutionOn_of_inconsistent`, `not_exists_perturbed_abCFDESolutionOn_of_zero_rhs`, `IsABCFDESolutionOn.abs_sub_lt_of_extremalExistenceHorizon`, `IsABCFDESolutionOn.eqOn_of_extremalExistenceHorizon`, `exists_extremal_abCFDESolutionOn`, `exists_extremal_abCFDESolutionOn_witness` | Inconsistency & $\varepsilon$-perturbation counterexamples, strict cylinder invariance, extremal existence, and witness ([Formalization Notes](#formalization-notes)) |
| Sec. 6, Thm. 6.1 (lines 627–666) | `abCaputo_pos_of_zero_of_neg_zero`, `not_exists_perturbed_abCFDESolutionOn_of_nonneg`, `abCaputo_globalComparison_counterexample`, `abCaputo_comparison_of_lt_zero`, `abCaputo_comparison_of_le_of_oneSidedLipschitz`, `IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero`, `abCaputo_globalComparison_witness` | Counterexamples & sharp repairs for $m(0) < \eta(0)$ and one-sided Lipschitz $g$ ([Formalization Notes](#formalization-notes)) |
| Sec. 6, Thm. 6.2 (lines 668–730) | `IsGlobalABCFDESolution`, `IsGlobalMaximalABCFDESolution`, `not_global_abCFDESolution_of_comparison_without_lipschitz`, `exists_global_abCFDESolution_of_comparison`, `exists_global_abCFDESolution_of_comparison_witness` | Fold-singularity counterexample without sub-critical Lipschitz & sharp global existence ([Formalization Notes](#formalization-notes)) |

## Formalization Notes

This section records mathematical statement discrepancies and proof notes identified while formalizing Kishor D. Kucche and Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative* (`arXiv:2007.09132v1`, `main.tex`). Each counterexample and sharp repair below is formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2007_09132`.

### 1. Definition 2.1 — Sobolev Order Parameter (`main.tex:92–95`)

**Source statement**: Definition 2.1 writes $p \in [1, \infty)$ for the Sobolev space
$$H^p(\Omega) = \{f \in L^2(\Omega) : D^\beta f \in L^2(\Omega),\ \text{for all } |\beta| \le p\}$$
with integer multi-index derivatives $D^\beta$.

**Formalization note**: The defining condition $|\beta| \le p$ with integer derivatives corresponds to integer differentiability orders $p \in \mathbb{N}$ (`TauCeti.Wkp volume Ω 2 p`). Only the first-order space $H^1(0, T) = W^{1, 2}(0, T)$ (`TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2`, bridged via `Papers.arxiv_2007_09132.MemSobolevH1Icc`) is used in Definition 2.2 and all subsequent sections.

### 2. Lemma 2.2 (`main.tex:135–140`) — Prabhakar Parameter-Shift Formula

**Source statement**: For all $0 < \alpha < 1$ and $\beta, \sigma, \lambda \in \mathbb{C}$ with $\mathrm{Re}(\beta) > 0$,
$${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \bigl[\tau^{\beta - 1} \mathbb{E}_{\alpha, \beta}^\sigma(\lambda \tau^\alpha)\bigr] = \frac{B(\alpha)}{1 - \alpha} \tau^{\beta - 1} \mathbb{E}_{\alpha, \beta}^{1 + \sigma}(\lambda \tau^\alpha).$$

**Discrepancies & counterexamples**:
1. **Boundary vanishing for the Caputo operator ($\mathrm{Re}(\beta) > 1$, not $\mathrm{Re}(\beta) > 0$)**: At $\beta = 1$, $\sigma = 0$, $\lambda = 0$, the constant function $\omega(\tau) = \tau^{1 - 1} \mathbb{E}_{\alpha, 1}^0(0 \cdot \tau^\alpha) = 1$ lies in $H^1(0, T) \cap C([0, T])$ and satisfies ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = 0$ on $[0, T]$, whereas the stated right-hand side equals $\frac{B(\alpha)}{1 - \alpha} > 0$. Formalized in `Papers.arxiv_2007_09132.abCaputo_prabhakar_counterexample_beta_one` and `Papers.arxiv_2007_09132.abCaputo_complex_prabhakar_counterexample_beta_one`.
2. **Kernel-matched rate ($\lambda = -\frac{\alpha}{1 - \alpha}$)**: Even when $\beta = 2 > 1$ and $\sigma = 0$, taking $\lambda = 0$ gives $\omega(\tau) = \tau$, whose Atangana–Baleanu–Caputo derivative is $\frac{B(\alpha)}{1 - \alpha} \tau \mathbb{E}_{\alpha, 2}\bigl(-\frac{\alpha}{1 - \alpha}\tau^\alpha\bigr) < \frac{B(\alpha)}{1 - \alpha} \tau$ for every $\tau \in (0, T]$. Formalized in `Papers.arxiv_2007_09132.abCaputo_prabhakar_counterexample_arbitrary_lambda`.

**Sharp repairs**: At the kernel-matched rate $\lambda = -\frac{\alpha}{1 - \alpha}$:
- The $\mathrm{Re}(\beta) > 0$ formula holds for the Riemann–Liouville Atangana–Baleanu derivative (`Papers.arxiv_2007_09132.atanganaBaleanuRLDeriv_rpow_prabhakar_zero`).
- The Caputo formula holds for $\beta > 1$ and $\mathrm{Re}(\beta) > 1$ (`Papers.arxiv_2007_09132.atanganaBaleanuCaputoDeriv_rpow_prabhakar_zero`, `Papers.arxiv_2007_09132.atanganaBaleanuCaputoDeriv_cpow_prabhakar_zero`), with $H^1(0, T) \cap C([0, T])$ regularity verified for $\beta > 3 / 2$ (`Papers.arxiv_2007_09132.memSobolevH1Icc_rpow_prabhakar_zero`).

### 3. Theorems 3.1–3.4 (`main.tex:143–241`) — Regularity and Left-Endpoint Handling

**Formalization notes**:
1. **Ambient $H^1(0, T)$ regularity**: Theorems 3.1–3.4 assume pointwise differentiability on $J = [0, T]$ together with ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m \in C(J)$, whereas Definition 2.2 defines ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha$ on $H^1(0, T)$ and the proof of Theorem 3.1 integrates $m'$ by parts on $[0, \tau_0]$. Because pointwise differentiability alone does not force $m'$ to be Lebesgue integrable on $(0, T)$, each theorem is proved both on the Sobolev carrier `MemSobolevH1Icc 0 T` and on classically differentiable functions with $L^2(0, T)$ derivative (deriving continuity of ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ rather than assuming it).
2. **Left endpoint $\tau_0 = 0$ in Theorems 3.3–3.4 (`main.tex:217–241`)**: The proof of Theorem 3.3 applies Theorem 3.1 (stated for $\tau_0 \in (0, T]$) to an arbitrary maximizer $\tau_0 \in [0, T]$ and writes $m(\tau) < 0$ on $J \setminus \{\tau_0\}$. At $\tau_0 = 0$, ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha f(0) = 0$ holds directly (`MeasureTheory.atanganaBaleanuCaputoDeriv_same`), and on $[0, \tau_0)$ non-strict $m(\tau) \le 0$ suffices; thus Theorems 3.3–3.4 hold for all extremizers $\tau_0 \in [0, T]$ (`Papers.arxiv_2007_09132.abCaputo_nonneg_of_isMaxOn`, `Papers.arxiv_2007_09132.abCaputo_nonpos_of_isMinOn`).

### 4. Theorem 4.2 and Corollary 4.3 (`main.tex:286–369`) — Proof Gap and Linear Grönwall Bound

**Discrepancies & counterexamples**:
1. **Proof of Theorem 4.2 (`main.tex:314–338`)**: Equations (4.3)–(4.5) invoke Lemma 2.2 at $\beta = 1$, $\sigma = 1$, $\lambda = 1$ to assert ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha(\mathbb{E}_\alpha(\tau^\alpha)) \ge \frac{B(\alpha)}{1 - \alpha} \mathbb{E}_\alpha(\tau^\alpha)$ for all $\tau \in [0, T]$, which fails at $\tau = 0$ where the left-hand side is $0$ and the right-hand side is $\frac{B(\alpha)}{1 - \alpha} > 0$ (`Papers.arxiv_2007_09132.abCaputo_mittagLefflerOne_rpow_zero_lt`). Theorem 4.2 itself is true for all $L < \frac{B(\alpha)}{1 - \alpha}$ (without requiring $0 < L$) and is proved directly via the stepwise integration-by-parts lower bound (`Papers.arxiv_2007_09132.abCaputo_lipschitz_comparison`).
2. **Critical-rate failure in Corollary 4.3 (`main.tex:349–354`)**: Corollary 4.3 asserts that ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le \frac{B(\alpha)}{1 - \alpha} m(\tau)$ on $[0, T]$ with $m(0) = m_0$ implies $m(\tau) \le m_0 \mathbb{E}_\alpha(\tau^\alpha)$. At the critical coefficient $L = \frac{B(\alpha)}{1 - \alpha}$ with $m_0 = 0$, the smooth function $m(\tau) = \tau^2$ satisfies all hypotheses yet $m(T) = T^2 > 0$. Formalized in `Papers.arxiv_2007_09132.abCaputo_linear_critical_counterexample`.
3. **Unadjusted prefactor failure at sub-critical rates**: Even when $0 < L < \frac{B(\alpha)}{1 - \alpha}$, the inequality $m(\tau) \le m_0 \mathbb{E}_\alpha(\tau^\alpha)$ can fail because the Volterra inversion introduces the prefactor $\frac{B(\alpha)}{B(\alpha) - (1 - \alpha) L} > 1$. Specifically, for $\alpha = 1 / 2$, $B \equiv 1$, $T = 1$, $L = 1 < 2 = \frac{B(\alpha)}{1 - \alpha}$, and $m_0 = 1$, the smooth function $m(\tau) = 2 - e^{-100\tau}$ satisfies ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^{1 / 2} m(\tau) \le m(\tau)$ on $[0, 1]$ yet $m(\tau) > \mathbb{E}_{1 / 2}(\tau^{1 / 2})$ at $\tau = 1 / 100$. Formalized in `Papers.arxiv_2007_09132.abCaputo_linear_subcritical_prefactor_counterexample`.

**Sharp repairs**: For $L < \frac{B(\alpha)}{1 - \alpha}$, $m(0) \le 0$ implies $m(\tau) \le 0$ (`Papers.arxiv_2007_09132.abCaputo_linear_comparison_of_nonpos`), and for $0 \le L < \frac{B(\alpha)}{1 - \alpha}$ with $m_0 \ge 0$, the sharp Grönwall bound
$$m(\tau) \le \frac{B(\alpha) m_0}{B(\alpha) - (1 - \alpha) L} \mathbb{E}_\alpha\!\left(\frac{\alpha L}{B(\alpha) - (1 - \alpha) L} \tau^\alpha\right)$$
holds across $[0, T]$ (`Papers.arxiv_2007_09132.abCaputo_linear_gronwall_of_nonneg`).

### 5. Theorem 4.4 (`main.tex:373–383`) — Periodic Comparison Principle

**Source statement**: Theorem 4.4 states that if $v(0) \le v(T)$, $w(0) \ge w(T)$, ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v \le f(\tau, v)$, ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w \ge f(\tau, w)$ on $[0, T]$, and $f(\tau, \cdot)$ is non-increasing for each $\tau$, then $v \le w$ on $[0, T]$.

**Discrepancy & counterexample**: Under weak antitonicity (`Antitone (f τ)`), constant functions $f \equiv 0$, $v \equiv 1$, and $w \equiv 0$ satisfy all hypotheses on $[0, T]$ while $v(\tau) = 1 > 0 = w(\tau)$ everywhere. Formalized in `Papers.arxiv_2007_09132.abCaputo_periodic_antitone_counterexample`.

**Sharp repairs**: Replacing non-increasing by strictly decreasing (`StrictAnti (f τ)`) on $(0, T]$ restores periodic comparison (`Papers.arxiv_2007_09132.abCaputo_periodic_comparison_Ioc`); if `StrictAnti (f τ)` and the differential inequalities also hold at $\tau = 0$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v(0) = {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w(0) = 0$ already forces $v(0) \le w(0)$ unconditionally (`Papers.arxiv_2007_09132.abCaputo_strictAnti_comparison`).

### 6. Lemma 5.1 (`main.tex:420–425`) — Volterra Equivalence

**Source statement**: Lemma 5.1 states an unqualified equivalence between the ABC initial value problem (1.1)–(1.2) and the Volterra integral equation
$$\omega(\tau) = \omega_0 + \frac{1 - \alpha}{B(\alpha)} f(\tau, \omega(\tau)) + \frac{\alpha}{B(\alpha)\Gamma(\alpha)} \int_0^\tau (\tau - \sigma)^{\alpha - 1} f(\sigma, \omega(\sigma))\,\mathrm{d}\sigma.$$

**Discrepancies & counterexamples**:
1. **Missing initial-value consistency $f(0, \omega_0) = 0$**: Every solution of (1.1)–(1.2) satisfies the Volterra equation and forces $f(0, \omega_0) = 0$ (`Papers.arxiv_2007_09132.IsABCFDESolutionOn.isABVolterraSolutionOn`), as noted in Remark 4.7. Conversely, when $f(0, \omega_0) \ne 0$ (e.g., $f \equiv 1$, $\omega_0 = 0$), the smooth Volterra solution has $\omega(0) = \frac{1 - \alpha}{B(\alpha)} \ne 0$ and fails (1.1)–(1.2) (`Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_inconsistent`).
2. **Missing sub-critical Lipschitz regularity for $H^1(0, T)$ membership**: Even when $f \in C([0, T] \times \mathbb{R}, \mathbb{R})$ and $f(0, \omega_0) = 0$, a continuous Volterra solution need not lie in $H^1(0, T)$. At $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, and $f(\tau, x) = \max(\tau, 0)^{1 / 4}$, the continuous Volterra solution satisfies $\omega(\tau) = \frac{1}{2} \tau^{1 / 4} + \frac{\Gamma(5 / 4)}{2\Gamma(7 / 4)} \tau^{3 / 4}$ on $(0, 1]$, whose derivative fails $L^2(0, 1)$ integrability (`Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_nonLipschitz`).

**Sharp repairs**: Under $f(0, \omega_0) = 0$ and the sub-critical joint Lipschitz condition $|f(\tau_1, x) - f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$ with $L_2 < \frac{B(\alpha)}{1 - \alpha}$ (globally in state or on the cylinder `abCylinder T ω₀ b` for cylinder-bounded trajectories), every continuous Volterra solution is Lipschitz on $[0, T]$ and hence lies in $H^1(0, T) \cap C([0, T])$, restoring exact equivalence (`Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn`, `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder`).

### 7. Theorem 5.2 (`main.tex:438–470`) — Equicontinuity Modulus and Cylinder Containment

**Formalization notes**:
1. **Cylinder containment and domain hypotheses**: Lines 454–455 bound $|f(\sigma, \omega_\epsilon(\sigma))| \le M$ using $|f| \le M$ on $R_0 = [0, T] \times [\omega_0 - b, \omega_0 + b]$, which requires each family member $\omega_\epsilon$ to remain inside $R_0$ (`∀ τ ∈ Icc 0 T, |ω i τ - ω₀| ≤ b`, as verified in Theorems 5.3 and 5.4). Also $L_1 \ge 0$ suffices (strict $L_1 > 0$ is unnecessary), and the Lipschitz bound is only needed on $R_0$.
2. **Hölder exponent step in proof (`main.tex:461–465`)**: Line 461 writes $(\tau_2 - \tau_1)^\alpha \le \tau_2 - \tau_1$ for $0 < \alpha < 1$, which reverses when $0 < \tau_2 - \tau_1 < 1$. However, the preceding Volterra increment inequality at line 459 (`Papers.arxiv_2007_09132.abVolterra_sub_le`, `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le`) is valid across the full closed interval $0 \le \tau_1 \le \tau_2 \le T$ and directly yields equicontinuity via its $\alpha$-Hölder modulus (`Papers.arxiv_2007_09132.equicontinuous_abCFDESolution_family`).

### 8. Theorem 5.3 (`main.tex:473–548`) — Local Existence Consistency and Horizon

**Discrepancy & counterexample**: Theorem 5.3 omits the initial-value consistency condition $f(0, \omega_0) = 0$ from its statement (though its proof explicitly invokes consistency at Eq. (5.6), `main.tex:496–498`) and omits $M > 0$ in the denominator of $\beta$. For $f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$, $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, $b = 2$, $M = 1$, and $L_1 = L_2 = 1 / 10$, all stated hypotheses hold and $\beta > 0$, yet no solution exists on $[0, \beta]$ (`Papers.arxiv_2007_09132.not_exists_abCFDESolutionOn_of_inconsistent`).

**Minor proof typos**: Line 503 drops the factor $\frac{1 - \alpha}{B(\alpha)}$ before $f(0, \omega_0(-\epsilon))$ (harmless since the value is $0$), line 512 writes $t - \sigma$ for $\tau - \sigma$, line 517 includes an extra $M / B(\alpha)$ factor inside Eq. (5.9), and line 543 cites Lemma 5.1 where Theorem 5.2 was intended.

**Sharp repair**: Adding $f(0, \omega_0) = 0$ (and $M > 0$ so `localExistenceHorizon` is positive and well-defined) yields a unique solution in $H^1(0, \beta) \cap C([0, \beta])$ staying inside $R_0$ (`Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn`, `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_mem_abCylinder`).

### 9. Theorem 5.4 (`main.tex:551–623`) — Extremal Solutions and Perturbed IVPs

**Discrepancies & counterexamples**:
1. **Missing initial-value consistency**: Inheriting the hypotheses of Theorems 5.2–5.3 without $f(0, \omega_0) = 0$, Theorem 5.4 fails for $f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$ with $b = 4$, $M = 1$, $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, $L_1 = L_2 = 1 / 10$ (`Papers.arxiv_2007_09132.not_exists_extremal_abCFDESolutionOn_of_inconsistent`).
2. **Nonexistence of the $\varepsilon$-perturbed solution in the proof (`main.tex:557–622`)**: Equations (5.12)–(5.13) consider ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = f(\tau, \omega(\tau)) + \varepsilon$ with $\omega(0) = \omega_0 + \varepsilon$ for $0 < \varepsilon \le b / 2$. Whenever $f(0, \omega_0 + \varepsilon) = 0$ (e.g., $f \equiv 0$ or $f(\tau, x) = \tau g(x)$), the perturbed right-hand side evaluates to $\varepsilon > 0$ at $\tau = 0$, violating consistency; hence no $H^1(0, \beta_0) \cap C([0, \beta_0])$ solution of the perturbed problem exists (`Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_zero_rhs`).

**Sharp repair**: Under $f(0, \omega_0) = 0$, $0 \le b$, $(2M + b)(1 - \alpha) < b B(\alpha)$, and Theorem 5.2's sub-critical Lipschitz bound $L_2 < \frac{B(\alpha)}{1 - \alpha}$ on `abCylinder T ω₀ b`, a first-exit-time Volterra argument proves that **every** solution on $[0, \beta_0]$ stays strictly inside the cylinder $|\omega(\tau) - \omega_0| < b$ (`Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_lt_of_extremalExistenceHorizon`), whence uniqueness on $[0, \beta_0]$ makes the local solution both maximal and minimal (`Papers.arxiv_2007_09132.exists_extremal_abCFDESolutionOn`).

### 10. Theorems 6.1–6.2 (`main.tex:627–730`) — Global Comparison and Continuation

(Note also an editorial typo in the Introduction at `main.tex:88`, referring to Section 6 as "section 5".)

#### Theorem 6.1 (`main.tex:627–666`)
- **Non-strict initial comparison failure**: Literal Theorem 6.1 claims that for continuous $g \in C(J \times \mathbb{R}_+, \mathbb{R}_+)$ with maximal solution $\eta$ starting at $u_0$, ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le g(\tau, m(\tau))$ and $m(0) \le \eta(0)$ imply $m \le \eta$ on $[0, T]$. Taking $g(\tau, x) = \frac{B(\alpha)}{1 - \alpha} \max(x, 0)$, $u_0 = 0$, $\eta \equiv 0$, and $m(\tau) = \tau^2$ gives a smooth counterexample with $\eta(T) = 0 < T^2 = m(T)$ (`Papers.arxiv_2007_09132.abCaputo_globalComparison_counterexample`).
- **Perturbed auxiliary problem nonexistence (`main.tex:640–649`)**: The proof invokes a solution $u(\tau, \varepsilon)$ of ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha u(\tau) = g(\tau, u(\tau)) + \varepsilon$ with $u(0) = u_0 + \varepsilon$ for $\varepsilon > 0$. Since $g \ge 0$, the right-hand side at $\tau = 0$ is at least $\varepsilon > 0$, contradicting initial consistency (`Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_nonneg`).
- **Sharp repairs**: Strict initial inequality $m(0) < \eta(0)$ yields $m(\tau) < \eta(\tau)$ on $[0, T]$ unconditionally (`Papers.arxiv_2007_09132.abCaputo_comparison_of_lt_zero`, via strict boundary crossing positivity `abCaputo_pos_of_zero_of_neg_zero`), and non-strict $m(0) \le \eta(0)$ holds when $g$ satisfies the sub-critical one-sided Lipschitz bound $L < \frac{B(\alpha)}{1 - \alpha}$ (`Papers.arxiv_2007_09132.abCaputo_comparison_of_le_of_oneSidedLipschitz`).

#### Theorem 6.2 (`main.tex:668–730`)
- **Finite-time fold singularity without sub-critical local Lipschitz regularity**: Literal Theorem 6.2 assumes only continuity of $f$ and $g \ge 0$ with $|f(\tau, \omega)| \le g(\tau, |\omega|)$, local existence for $f$, and a global maximal solution $\eta$ for $g$ with $|\omega_0| < u_0$, asserting global existence on $[0, \infty)$. With $B \equiv 1$, $\alpha = 1 / 2$, $\omega_0 = 0$, $u_0 = 2$,
  $$f(\tau, \omega) = (2\omega^2 + \max(\tau, 0))\max(0, \min(1, 2 - |\omega|)), \qquad g(\tau, u) = (2 u^2 + \max(\tau, 0))\max(2 - u, 0) + 2\max(u - 2, 0),$$
  and $\eta \equiv 2$, all stated hypotheses hold (including local existence on $[0, \beta]$ for some $\beta > 0$ and global maximality of $\eta$), yet the equivalent Volterra equation hits a fold singularity before $\tau = 1$ and admits no solution on $[0, 1]$ or $[0, \infty)$ (`Papers.arxiv_2007_09132.not_global_abCFDESolution_of_comparison_without_lipschitz`).
- **Proof gaps (`main.tex:701–728`)**: Line 701 literally cites Theorem 4.1 with the non-strict initial inequality $m(0) = |\omega_0| \le u_0$ where Theorem 6.1 was intended (in fact strict $|\omega_0| < u_0$ is assumed in Theorem 6.2 and suffices for Theorem 6.1's strict-initial repair), line 711 likewise cites Theorem 4.1 where Theorem 5.2 was intended, line 713 invokes unstated sub-critical Lipschitz constants $L_1, L_2$ with $L_2 < \frac{B(\alpha)}{1 - \alpha}$, and lines 724–728 attempt to extend beyond $\beta$ by restarting an initial value problem anchored at $\tau = \beta$, ignoring the nonlocal memory integral from $0$.
- **Sharp repair**: Assuming $f(0, \omega_0) = 0$, $|f(\tau, x)| \le g(\tau, |x|)$, $|\omega_0| < u_0$, a global comparison solution $\eta$ on $[0, \infty)$, and sub-critical local joint Lipschitz bounds $L_2 < \frac{B(\alpha)}{1 - \alpha}$ on every cylinder `abCylinder T 0 b`, clamping $f$ to compact cylinders $[0, n + 1] \times [-R_n, R_n]$ yields unique solutions remaining strictly inside $|\omega(\tau)| < \eta(\tau)$ (`IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero`) that glue coherently to a unique global solution on $[0, \infty)$ (`Papers.arxiv_2007_09132.exists_global_abCFDESolution_of_comparison`).
