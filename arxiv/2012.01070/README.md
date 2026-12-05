# Formalization of `arXiv:2012.01070v1`

This directory contains a complete Lean 4 formalization of Leonid Zelenko's paper *Criterion of
holomorphy with respect to a coupling constant of continuous functions of a perturbed self-adjoint
operator* (`arXiv:2012.01070v1`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Three local statement discrepancies in Section 4 of the preprint (Remark 4.5 (`rBrtr`) sign,
Proposition 4.6 (`solRplmn` / `solRmn`) and Proposition 4.9 (`invUpl` / `frmUmn`) complex
conjugation of the coupling constant, and Lemma 4.8 (`prpGm` / `mainprp1`) operator product order)
are formally disproved under standard Lean axioms on an explicit infinite-dimensional compactly
supported BTB probability measure (`tentMeasure`) and amended; all downstream theorems
(Proposition 4.9 (`invUpl`), Theorem 4.10 (`tuneq`), Corollary 4.11 (`cntfnct`), Corollary 4.12
(`crholom`), and the four-way equivalence Theorem 4.14 (`tfin`)) are proved in full from the
amended statements. See `## Formalization Notes` for details.

## Formalization Notes

The notes below record three local statement discrepancies identified while formalizing Section 4 of
Leonid Zelenko, *Criterion of holomorphy with respect to a coupling constant of continuous functions
of a perturbed self-adjoint operator* (`arXiv:2012.01070v1`, compiled source
`holomor1.tex`). Each discrepancy is disproved under standard Lean
axioms on the infinite-dimensional, compactly supported BTB probability measure
`Papers.arxiv_2012_01070.tentMeasure` (supported on `[-1, 1]` with `1`-Lipschitz density
`tentFun t = max (1 - |t|) 0`) and amended; all downstream theorems in Section 4 (Proposition 4.9
(`invUpl`), Theorem 4.10 (`tuneq`), Corollary 4.11 (`cntfnct`), Corollary 4.12 (`crholom`), and
Theorem 4.14 (`tfin`)) are proved using the amended formulations.

---

### 1. Sign in the Stieltjes Inversion Formula (Remark 4.5 (`rBrtr`), `holomor1.tex:873`)

- **Compiled source statement (`holomor1.tex:868-879`, `arXiv:2012.01070v1`)**:
  Defining the Borel transform in Definition 4.4 (`dfBBT` / `dfBortr`, `holomor1.tex:861`) as
  $$
  \mathrm{B}\rho(\lambda) := \int_{\mathbb{R}} \frac{\rho(\mathrm{d}t)}{t - \lambda},
  $$
  Remark 4.5 (`rBrtr`, `holomor1.tex:873`) writes the Stieltjes inversion formula with a minus sign:
  $$
  \rho(b) - \rho(a) = -\frac{1}{\pi}\lim_{\tau\downarrow 0}\int_a^b
  \operatorname{Im}(\mathrm{B}\rho(t+\mathrm{i}\tau))\,\mathrm{d}t.
  $$
- **Reason for discrepancy**:
  For $\lambda = x + \mathrm{i}\tau$ with $\tau > 0$ and $t \in \mathbb{R}$,
  $\operatorname{Im}\bigl((t - x - \mathrm{i}\tau)^{-1}\bigr) = \tau / ((t - x)^2 + \tau^2) > 0$,
  so $\lim_{\tau\downarrow 0} \frac{1}{\pi}\int_a^b \operatorname{Im}(\mathrm{B}\rho(t + \mathrm{i}\tau))\,\mathrm{d}t = +\rho((a, b])$ at continuity points $a \le b$ of $\rho$. The printed minus sign arises from the convention $(t - \lambda)^{-1}$ vs $(\lambda - t)^{-1}$.
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2012_01070.erratum_stieltjes_sign_counterexample` (`ErrataCounterexamples.lean`)
  proves that for `ρ = tentMeasure`, `a = -2`, and `b = 2`:
  $$
  \left(-\frac{1}{\pi}\right) \int_{-2}^{2}
  \operatorname{Im}\bigl(\mathrm{B}\,\mathrm{tentMeasure}(t + \mathrm{i}\tau)\bigr)\,\mathrm{d}t
  \xrightarrow[\tau\downarrow 0]{} -1 \neq 1 = \mathrm{tentMeasure}((-2, 2]).
  $$
- **Amended formalization**:
  `Papers.arxiv_2012_01070.tendsto_stieltjes_inversion` (`BorelBTB.lean`) proves the positive-sign
  Stieltjes inversion limit with `+Real.pi⁻¹`, yielding absolute continuity and the `L∞` density
  bound in `HasBTBProperty.absolutelyContinuous_and_memLp_rnDeriv_top`.

---

### 2. Complex Conjugation in `R⁻` and `U_γ⁻` (Proposition 4.6 (`solRplmn` / `solRmn`, `holomor1.tex:897`) and Proposition 4.9 (`invUpl` / `frmUmn`, `holomor1.tex:1000`))

- **Compiled source statement (`holomor1.tex:886-903, 988-1003`, `arXiv:2012.01070v1`)**:
  Proposition 4.6 (`solRplmn`) states that for sufficiently small $\gamma \in \mathbb{C}$, the Friedrichs
  equations `eqRpl` ($R^+ = \gamma (I + \Gamma R^+) B$) and `eqRmn` ($R^- = \gamma B (I - \Gamma R^-)$)
  have solutions (`solRpl`, `solRmn`)
  $$
  R^+ = \gamma (\cdot, g) M_{\psi_\gamma} g, \qquad
  R^- = \gamma (\cdot, M_{\psi_\gamma} g) g,
  $$
  where $\psi_\gamma(x) = (1 + 2\pi\mathrm{i}\gamma P_+ \tilde{\rho}(x))^{-1}$ (`dfps`,
  `holomor1.tex:901`), and `frmUmn` (`holomor1.tex:1000`) accordingly writes
  $$
  U_\gamma^- = I + 2\pi\mathrm{i}\gamma J M_g P_+ M_{\bar{\psi}_\gamma \cdot \bar{g} \cdot \tilde{\rho}}.
  $$
- **Reason for discrepancy**:
  In Zelenko's notation (`holomor1.tex:607, 745-750`), the Hilbert-space inner product $(u, v)$ is
  linear in its left argument $u$ and conjugate-linear in its right argument $v$. Starting from
  `eqRmn1` ($R^- = \gamma (\cdot, (I - \Gamma R^-)^\star g) g$, `holomor1.tex:912`) and the ansatz
  $R^- = (\cdot, r^-) g$ (`ans2`, `holomor1.tex:919`), moving the scalar $\gamma$ into the
  conjugate-linear right slot gives $r^- = \bar{\gamma} (I - \Gamma R^-)^\star g$. Substituting the
  adjoint $(\Gamma R^-)^\star = 2\pi\mathrm{i} J M_{r^-} P_+ M_{\bar{g}\tilde{\rho}}$
  (`holomor1.tex:934`) yields
  $$
  r^- = \bar{\gamma} \bigl(g - 2\pi\mathrm{i} J M_{r^-} P_+(|g|^2\tilde{\rho})\bigr).
  $$
  Using $|g|^2 \tilde{\rho} = \tilde{\rho}$ (`holomor1.tex:958`) and rearranging directly (without
  taking any complex conjugate) gives
  $$
  \bigl(1 + 2\pi\mathrm{i}\bar{\gamma} P_+ \tilde{\rho}\bigr) r^- = \bar{\gamma} g,
  $$
  hence $r^- = \bar{\gamma}\psi_{\bar{\gamma}} g$ and $R^- = (\cdot, r^-) g = \gamma (\cdot, M_{\psi_{\bar{\gamma}}} g) g$
  (equivalently `γ • rankOne ℂ (unitConstLp ρ) (embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)))`
  in Mathlib's left-conjugate-linear convention), while substituting $\bar{r}^- = \gamma \bar{\psi}_{\bar{\gamma}} \bar{g}$
  into `GmRmn` gives $U_\gamma^- = I + 2\pi\mathrm{i}\gamma J M_g P_+ M_{\bar{\psi}_{\bar{\gamma}} \cdot \bar{g} \cdot \tilde{\rho}}$.
  Dropping the conjugation on $\gamma$ at `holomor1.tex:955` and `973` breaks `solRmn` and `frmUmn`
  whenever $\operatorname{Im}\gamma \neq 0$, though the printed and amended formulas coincide along
  the real axis $\gamma \in \mathbb{R}$ (so `tuneq` on $(-\delta, \delta)$ is unaffected).
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2012_01070.paperRMinus` and `Papers.arxiv_2012_01070.paperUMinus` formalize
  the literal printed operators with $\psi_\gamma$. Theorem
  `Papers.arxiv_2012_01070.erratum_solRmn_and_frmUmn_counterexample` (`ErrataCounterexamples.lean`)
  proves that for **every** non-real $\gamma$ in the unitary disk
  `Metric.ball 0 (friedrichsUnitaryRadius tentMeasure hasBTBProperty_tentMeasure)` (including the
  explicit imaginary witness $\gamma_0 = \frac{1}{2} r_U \mathrm{i}$):
  1. `paperRMinus` fails `eqRmn`: `paperRMinus ≠ γ • (rankOneUnitPerturb * (1 - gammaLim A paperRMinus))`;
  2. `paperUMinus` fails `invUpl`: `friedrichsUPlus * paperUMinus ≠ 1`.
- **Amended formalization**:
  `Papers.arxiv_2012_01070.friedrichsRMinus`, `friedrichsRMinus_eq`, `friedrichsRMinus_unique`
  (`FriedrichsEquations.lean`) replace `ψ_γ` with `ψ_{γ⋆}`, and `friedrichsUMinus` /
  `friedrichsUMinus_eq` (`FriedrichsInverses.lean`) replace `star (ψ_γ)` with `psiGammaConjStar`,
  i.e. `star (psiGamma ρ hBTB (starRingEnd ℂ γ))`. This restores full complex-disk invertibility
  (`friedrichsUPlus_and_UMinus_mul_eq_one`), holomorphy of `U_γ⁻` in $\gamma$
  (`differentiableOn_friedrichsUMinus`), and `(U_γ⁺)⋆ = U_γ⁻` on $\mathbb{R}$
  (`adjoint_friedrichsUPlus_of_real`).

---

### 3. Product Order in the Multiplicative `Γ` Identity (Lemma 4.8 (`prpGm` / `mainprp1`), `holomor1.tex:1051`)

- **Compiled source statement (`holomor1.tex:1044-1053`, `arXiv:2012.01070v1`)**:
  Lemma 4.8 (`prpGm` / `mainprp1`, `holomor1.tex:1051`) prints
  $$
  \Gamma R^+ \cdot \Gamma R^- = \Gamma\bigl(\Gamma R^+ \cdot R^- + R^- \cdot \Gamma R^+\bigr),
  $$
  and the first equation of its proof (`holomor1.tex:1059`) similarly prints
  $R^- \cdot \Gamma_\epsilon R^+$ for the second term.
- **Reason for discrepancy**:
  In the underlying regularized identity Lemma 4.7 (`prpGmep` / `mainprp`, `holomor1.tex:1010`),
  $\Gamma_\epsilon R_1 \cdot \Gamma_\epsilon R_2 = \Gamma_{2\epsilon}(\Gamma_\epsilon R_1 \cdot R_2 + R_1 \cdot \Gamma_\epsilon R_2)$
  with $R_1 = R^+$ and $R_2 = R^-$, the second term is $R^+ \cdot \Gamma_\epsilon R^-$, not
  $R^- \cdot \Gamma_\epsilon R^+$. Indeed, the remainder of Zelenko's own proof (`holomor1.tex:1073-1152`)
  and its application in `invUpl` (`holomor1.tex:1171-1172`) immediately switch to the correct order
  $R^+ \cdot \Gamma R^-$.
- **Formal counterexample (standard Lean axioms)**:
  Theorem `Papers.arxiv_2012_01070.memDomGamma_RMinus_mul_gammaLim_RPlus_tentMeasure`
  (`PrpGmCounterexample.lean`) proves that $R^- \cdot \Gamma R^+ \in \operatorname{Dom}(\Gamma)$ on
  `tentMeasure` for all small $\gamma$ (establishing $H^1(\mathbb{R}) \subseteq L_\infty(\mathbb{R})$
  regularity via `TranslationLinf.lean` so that both $\Gamma(\Gamma R^+ \cdot R^- + R^- \cdot \Gamma R^+)$
  and the individual terms evaluate true strong-operator limits rather than default values).
  Theorem `Papers.arxiv_2012_01070.erratum_prpGm_counterexample` (`PrpGmCounterexample.lean`)
  then proves that for **every** nonzero $\gamma \in B(0, r_{\mathrm{BTB}})$ (including positive real
  $\gamma_0 = r_U / 2 > 0$):
  1. `R⁻ * Γ R⁺ ≠ R⁺ * Γ R⁻`;
  2. `Γ (Γ R⁺ * R⁻ + R⁻ * Γ R⁺) ≠ Γ R⁺ * Γ R⁻`.
- **Amended formalization**:
  `Papers.arxiv_2012_01070.gammaLim_friedrichsRPlus_mul_friedrichsRMinus` (`FriedrichsInverses.lean`)
  proves the corrected identity
  $$
  \Gamma R^+ \cdot \Gamma R^- = \Gamma\bigl(\Gamma R^+ \cdot R^- + R^+ \cdot \Gamma R^-\bigr),
  $$
  which yields `friedrichsUPlus_mul_friedrichsUMinus`, `friedrichsUMinus_mul_friedrichsUPlus`, and
  all final results (`tuneq`, `cntfnct`, `crholom`, `tfin`).

## Source & Attribution

- **Title**: *Criterion of holomorphy with respect to a coupling constant of continuous functions of a perturbed self-adjoint operator*
- **Author(s)**: Leonid Zelenko
- **Copyright**: Copyright © 2020 Leonid Zelenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01070v1 (`arXiv:2012.01070v1`); arXiv math.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Source coverage**: All definitions, lemmas, propositions, theorems, corollaries, and Remark 4.5
  (`rBrtr`) in Sections 3 and 4 of `holomor1.tex` (up to `\end{document}`
  at line 1376) are formalized inside `namespace Papers.arxiv_2012_01070` with zero `sorry`s.
- **Canonical carriers**: Bounded Hilbert-space operators `H →L[ℂ] H`, `Lp ℂ 2 ρ` / `Lp ℂ ∞ volume`,
  Mathlib's `ℂ`-valued continuous functional calculus `cfc`, essential spectrum and Weyl stability
  (`PaperLib.Analysis.Fredholm.EssentialSpectrum`), Riesz spectral projections and holomorphic
  perturbation (`PaperLib.Analysis.Spectral.*`), Sylvester operator equations
  (`TauCeti.Analysis.InnerProductSpace.Sylvester`), Fourier multipliers and `L^2` Riesz/Hilbert
  transforms (`TauCeti.Analysis.Fourier.*`, `PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund`),
  and Cauchy/Stieltjes transforms (`PaperLib.Analysis.Complex.*`).

## Module Architecture

- `Papers/arxiv-2012.01070.lean`: Umbrella export for all 12 modules.
- `Papers/arxiv-2012.01070/Defs.lean`: `cfcC`, Section 3 predicates (`HasHUEProperty`,
  `HasFHProperty`, `HasCLIProperty`), and Section 4 rank-one setup (`multIdOp`, `unitConstLp`,
  `rankOneUnitPerturb`, `borelTransform`, `HasBTBProperty`).
- `Papers/arxiv-2012.01070/Section3.lean`: Proofs of Proposition 3.4 (`pHUEimpl`), Lemma 3.5
  (`linc`), and Theorem 3.6 (`tFHLSC`).
- `Papers/arxiv-2012.01070/GammaTransformer.lean`: Regularized Sylvester transformer `Γ_ε`
  (`gammaReg`, `dfGmep1`), strong-operator-topology domain `Dom(Γ)` (`MemDomGamma`), limit
  transformer `Γ` (`gammaLim`, `commeq`), Lemma 4.7 (`prpGmep`), Hardy Riesz projection `P_+`
  (`hardyRieszProj`), regularized `P_{+,ε}` (`hardyRieszReg`, `pepl`), SOT convergence
  `P_{+,ε} → P_+`, and the bridge between `zelenkoHilbertTransform` and
  `MeasureTheory.hilbertTransform`.
- `Papers/arxiv-2012.01070/BorelBTB.lean`: Stieltjes inversion (`tendsto_stieltjes_inversion`,
  repaired Remark 4.5 (`rBrtr`)), absolute continuity and `L∞` density
  (`HasBTBProperty.absolutelyContinuous_and_memLp_rnDeriv_top`), rank-one perturbation spectral
  criterion, and Theorem 4.13 (`tHrd`, `hasBTBProperty_of_hasCLIProperty`).
- `Papers/arxiv-2012.01070/RankOneGamma.lean`: Condition `(A)` measure-change bounds, embedding `J`
  (`embedL2ToRho`), adjoint `M_{\tilde{\rho}}` (`mulDensityToL2`), Lemma 4.1 (`lGmep`,
  `gammaReg_rankOne_ae`), Corollary 4.2 (`rprGmep`, `gammaReg_rankOne_eq`), and Proposition 4.3
  (`prGmR`, `memDomGamma_rankOne`, `gammaLim_rankOne_eq`).
- `Papers/arxiv-2012.01070/FriedrichsEquations.lean`: Boundedness `P_+ \tilde{\rho} ∈ L∞(ℝ)`
  (`hardyProjBtbLinf`), holomorphic multipliers `psiGamma` (`ψ_γ`) and `psiGammaConjStar` (`(ψ_{γ⋆})⋆`),
  and existence/uniqueness of `friedrichsRPlus` / `friedrichsRMinus` (repaired Proposition 4.6 (`solRplmn`)).
- `Papers/arxiv-2012.01070/FriedrichsInverses.lean`: `friedrichsUPlus`, `friedrichsUMinus`
  (repaired `frmUmn`), multiplicative identity `gammaLim_friedrichsRPlus_mul_friedrichsRMinus`
  (repaired Lemma 4.8 (`prpGm`)), and Proposition 4.9 (`invUpl`, `friedrichsUPlus_and_UMinus_mul_eq_one`).
- `Papers/arxiv-2012.01070/MainResults.lean`: Holomorphy and real-axis unitarity of `U_γ⁺`,
  Theorem 4.10 (`tuneq`), Corollary 4.11 (`cntfnct`), Corollary 4.12 (`crholom` / `frmdf`), and
  the four-way equivalence Theorem 4.14 (`tfin`).
- `Papers/arxiv-2012.01070/TranslationLinf.lean`: Fourier translation commutation and the
  `H¹(ℝ) → L∞(ℝ)` regularity lemma `memLp_top_of_translateLp_bound`.
- `Papers/arxiv-2012.01070/TentWitness.lean`: Infinite-dimensional compactly supported BTB
  probability measure `tentMeasure` with density `tentFun t = max (1 - |t|) 0`, plus non-constancy
  of `P_+ \tilde{\rho}`.
- `Papers/arxiv-2012.01070/ErrataCounterexamples.lean`: Disproofs `erratum_stieltjes_sign_counterexample`
  and `erratum_solRmn_and_frmUmn_counterexample`, plus joint `HUE`/`FH`/`CLI` witnesses on `tentMeasure`.
- `Papers/arxiv-2012.01070/PrpGmCounterexample.lean`: Domain membership proof
  `memDomGamma_RMinus_mul_gammaLim_RPlus_tentMeasure` and disproof `erratum_prpGm_counterexample`.

## Correspondence with Source Paper

| Source statement / label (`holomor1.tex`) | Lean declaration(s) in `Papers.arxiv_2012_01070` | Notes |
|:--- |:--- |:--- |
| Definition 3.1 (`dfhlunt`, `uneq`, L291) | `HasHUEProperty`, `hasHUEProperty_iff` | `Defs.lean` |
| Definition 3.2 (`dfFH`, L307) | `HasFHProperty`, `hasFHProperty_iff` | `Defs.lean` |
| Definition 3.3 (`dfLSS`, `spceq`, L322) | `HasCLIProperty`, `hasCLIProperty_iff` | `Defs.lean` |
| Proposition 3.4 (`pHUEimpl`, L333) | `HasHUEProperty.hasFHProperty_and_hasCLIProperty` | `Section3.lean` |
| Lemma 3.5 (`linc`, `spcinc`, L355) | `spectrum_eq_of_spectrum_subset_of_isCompactOperator`, `hasCLIProperty_of_spectrum_subset_of_isCompactOperator` | `Section3.lean` |
| Theorem 3.6 (`tFHLSC`, L404) | `HasFHProperty.hasCLIProperty_of_isCompactOperator` | `Section3.lean` |
| `dfGmep1`, `commeq` (L641–730) | `gammaReg`, `MemDomGamma`, `gammaLim`, `gammaReg_eq_contourIntegral`, `commutator_gammaLim` | `GammaTransformer.lean` |
| Lemma 4.1 (`lGmep`, `frmGmep`, L741) | `gammaReg_rankOne_ae_rho`, `gammaReg_rankOne_ae` | `RankOneGamma.lean` |
| Corollary 4.2 (`rprGmep`, L802) | `gammaReg_rankOne_eq` | `RankOneGamma.lean` |
| Proposition 4.3 (`prGmR`, `rprGmR`, L824) | `memDomGamma_rankOne`, `gammaLim_rankOne_eq` | `RankOneGamma.lean` |
| Definition 4.4 (`dfBBT`, `dfBortr`, L856) | `borelTransform`, `HasBTBProperty` | `Defs.lean` |
| Remark 4.5 (`rBrtr`, L868) | `tendsto_stieltjes_inversion`, `HasBTBProperty.absolutelyContinuous_and_memLp_rnDeriv_top` | Repaired `+π⁻¹` sign; `erratum_stieltjes_sign_counterexample` |
| Proposition 4.6 (`solRplmn`, `solRpl`, `solRmn`, `dfps`, L886) | `psiGamma`, `psiGammaConjStar`, `friedrichsRPlus`, `friedrichsRMinus`, `friedrichsRPlus_eq`, `friedrichsRMinus_eq`, `friedrichsRPlus_unique`, `friedrichsRMinus_unique` | Repaired `ψ_{γ⋆}` in `R⁻`; `erratum_solRmn_and_frmUmn_counterexample` |
| `frmUpl`, `frmUmn` (L995) | `friedrichsUPlus`, `friedrichsUPlus_eq`, `friedrichsUMinus`, `friedrichsUMinus_eq` | Repaired `(ψ_{γ⋆})⋆` in `U⁻`; `erratum_solRmn_and_frmUmn_counterexample` |
| Lemma 4.7 (`prpGmep`, `mainprp`, L1006) | `gammaReg_mul_gammaReg` | `GammaTransformer.lean` |
| Lemma 4.8 (`prpGm`, `mainprp1`, L1044) | `gammaLim_friedrichsRPlus_mul_friedrichsRMinus` | Repaired `R⁺ * Γ R⁻` order; `erratum_prpGm_counterexample` |
| Proposition 4.9 (`invUpl`, L1158) | `friedrichsUPlus_mul_friedrichsUMinus`, `friedrichsUMinus_mul_friedrichsUPlus`, `friedrichsUPlus_and_UMinus_mul_eq_one` | `FriedrichsInverses.lean` |
| Theorem 4.10 (`tuneq`, `uniteq`, L1200) | `differentiableOn_friedrichsUPlus`, `friedrichsUPlus_mem_unitary`, `tuneq_of_hasBTBProperty`, `hasHUEProperty_of_hasBTBProperty` | `MainResults.lean` |
| Corollary 4.11 (`cntfnct`, `rprphiAgm`, L1232) | `cfcC_clampExt_add_smul_eq`, `cfcC_clampExt_add_smul_expanded` | `MainResults.lean` |
| Corollary 4.12 (`crholom`, `frmdf`, L1262) | `hasFHProperty_of_hasBTBProperty`, `hasDerivAt_cfcC_clampExt_zero`, `hasDerivAt_cfcC_clampExt_zero_hilbertTransform` | `MainResults.lean` |
| Theorem 4.13 (`tHrd`, `roots`, L1293) | `mem_spectrum_rankOneUnitPerturb_iff`, `exists_eigenvector_rankOneUnitPerturb_iff`, `hasBTBProperty_of_hasCLIProperty` | `BorelBTB.lean` |
| Theorem 4.14 (`tfin`, L1329) | `tfin` and six pairwise equivalences | `MainResults.lean` |

## Intended-Domain Non-Vacuity & Counterexample Witnesses

The concrete measure `tentMeasure` on `ℝ` (`tentFun t = max (1 - |t|) 0` on `[-1, 1]`) shows that
the Section 3 and Section 4 hypotheses are jointly inhabited on an infinite-dimensional Hilbert
space:

- `isCompact_support_tentMeasure`: `tentMeasure.support = [-1, 1]` is compact.
- `not_finiteDimensional_Lp_tentMeasure`: `L²(ℝ, tentMeasure)` is infinite-dimensional.
- `rankOneUnitPerturb_tentMeasure_ne_zero`: the rank-one perturbation `B` is nonzero.
- `hasBTBProperty_tentMeasure`, `hasHUEProperty_tentMeasure`, `hasFHProperty_tentMeasure`,
  `hasCLIProperty_tentMeasure`: all four equivalent properties hold on `(multIdOp tentMeasure, rankOneUnitPerturb tentMeasure)`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_01070'
lake exe axioms --module 'Papers.arxiv_2012_01070'
```
