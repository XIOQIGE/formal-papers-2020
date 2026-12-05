# A Sequential View of Self-Similar Measures (`arXiv:2011.10722v1`)

Lean 4 formalization of Michael Coons and James Evans, *"A sequential view of self--similar
measures, or, What the ghosts of Mahler and Cantor can teach us about dimension"*
(`arXiv:2011.10722v1`, `CoonsEvansIFSghostarXiv.tex`).

## Formalization Notes

The notes below record the mathematical statement discrepancies found while formalizing Michael Coons
and James Evans, *"A sequential view of self--similar measures, or, What the ghosts of Mahler and
Cantor can teach us about dimension"* (`arXiv:2011.10722v1`,
`CoonsEvansIFSghostarXiv.tex`). Both items leave the main theorems
(Theorem 1.1 and Theorem 1.2) intact once the natural hypotheses or consistent conventions are
made explicit.

### 1. Positivity Hypothesis in the Degree-One Radial Asymptotic Formula `\eqref{fos}`

- **Compiled location**: `CoonsEvansIFSghostarXiv.tex`
  (`arXiv:2011.10722v1`), Section 2, lines 184–185, Eq. `\eqref{fos}`.
- **Compiled statement**: For a degree-one $q$-Mahler function $M(z) = \prod_{j \ge 0} p(z^{q^j})$
  with $p(z) \in \mathbb{Z}[z]$ satisfying $p(0) = 1$ and $p(1) \ne 0$, it is stated that
  $\lambda_M = p(1)$ and, as $z \to 1^-$,
  $$M(z) \asymp \frac{1}{(1 - z)^{\log_q p(1)}}(1 + o(1)).$$
- **Note**: The hypotheses $p(0) = 1$ and $p(1) \ne 0$ alone do not preclude zeros of $p(z)$
  inside $(0, 1)$ (nor negative values of $p(1)$, for which $\log_q p(1)$ is undefined over
  $\mathbb{R}$). If $p(r) = 0$ for some $r \in (0, 1)$, then every $z_k = r^{q^{-k}} \in (0, 1)$
  is a zero of $M(z) = \prod_{j \ge 0} p(z^{q^j})$ with $z_k \to 1^-$ as $k \to \infty$, so
  $M(z)$ cannot satisfy a two-sided positive asymptotic bound $M(z) = \Theta((1 - z)^{-\log_q p(1)})$
  as $z \to 1^-$.
- **Compiling counterexample**: For $q = 2$ and $p(X) = 1 - 5X + 6X^2 = (1 - 2X)(1 - 3X) \in
  \mathbb{Z}[X]$, all stated hypotheses hold ($p(0) = 1$ and $p(1) = 2 > 0$, so $p(1) \ne 0$),
  yet $p(1/2) = 0$ yields $M(2^{-2^{-k}}) = 0$ for every $k \ge 0$ as $2^{-2^{-k}} \to 1^-$,
  disproving Eq. `\eqref{fos}`:
  - [`PowerSeries.not_isTheta_mahlerRootCounterexamplePoly`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/MahlerFunction/RadialAsymptotics.lean)
  - [`Papers.arxiv_2011_10722.not_isTheta_mahlerRootCounterexample`](Papers/arxiv_2011_10722/MahlerDimension.lean)
- **Adjusted formulation and impact on Theorem 1.1**: Requiring $p(x) > 0$ for all $x \in [0, 1]$ ensures
  positivity and uniform two-sided radial $\Theta$-bounds for $M(z)$ as $z \to 1^-$
  (`PowerSeries.evalMahlerProd_bounds_of_lipschitz`, `PowerSeries.isTheta_evalMahlerProd`).
  For every missing-digit generating polynomial $p_f(X) = \sum_{a \in A} X^a$ with $0 \in A$, we
  have $p_f(x) \ge 1 > 0$ on $[0, 1]$ (`pos_eval_map_digitPoly`), so `\eqref{fos}` holds
  unconditionally for $M_f(z)$ (`isTheta_evalDigitGenSeries`) and Section 2's proof of Theorem 1.1
  is unaffected.

### 2. Opposite Exponential Signs in the Section 3 Fourier--Stieltjes Calculation

- **Compiled location**: `CoonsEvansIFSghostarXiv.tex`
  (`arXiv:2011.10722v1`), Section 3, lines 215–225, Eq. `\eqref{hatnu}`.
- **Compiled statement**: Line 215 defines the Fourier--Stieltjes coefficients of $\nu_{F,k}$ with
  a positive complex exponential,
  $$\widehat{\nu_{F,k}}(n) := \int_0^1 \mathrm{e}^{2\pi\mathrm{i} n x}\,\mathrm{d}\nu_{F,k}(x),$$
  obtaining Eq. `\eqref{hatnu}`:
  $$\widehat{\nu_F}(n) = \prod_{\ell \ge 1} \left(\frac{1}{m}\cdot p_f\bigl(\mathrm{e}^{2\pi\mathrm{i} n / q^\ell}\bigr)\right).$$
  Line 224 defines $\widehat{\mu_{f,k}}(n)$ with the opposite exponential sign,
  $$\widehat{\mu_{f,k}}(n) := m^{-k} \sum_{j=0}^{q^k-1} f(j)\,\mathrm{e}^{-2\pi\mathrm{i} n j / q^k}
    = \prod_{\ell=1}^k \left(\frac{1}{m}\cdot p_f\bigl(\mathrm{e}^{-2\pi\mathrm{i} n / q^\ell}\bigr)\right),$$
  and line 225 concludes that taking $k \to \infty$ gives equality between $\widehat{\mu_f}(n)$,
  the right-hand side of `\eqref{hatnu}`, and $\widehat{\nu_F}(n)$.
- **Note**: Because the two definitions use opposite signs ($+2\pi\mathrm{i}$ vs.
  $-2\pi\mathrm{i}$), the resulting coefficients satisfy
  $\overline{\widehat{\nu_F}^+(n)} = \widehat{\mu_f}^-(n)$ rather than equality whenever $A$ is
  asymmetric enough that $\widehat{\nu_F}^+(n) \notin \mathbb{R}$.
- **Compiling counterexample**: For $q = 3$, $A = \{0, 1\}$, and $n = 1$ (satisfying all standing
  assumptions $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, $0 \in A$), $\nu_F = \mu_f$ is
  supported in $[0, 1/2]$ and assigns at least $1/4$ mass to $[1/12, 5/12]$, giving
  $\mathrm{Im}\,\widehat{\nu_F}^+(1) \ge 1/8 > 0 > -1/8 \ge \mathrm{Im}\,\widehat{\mu_f}^-(1)$
  and hence $\widehat{\nu_F}^+(1) \ne \widehat{\mu_f}^-(1)$:
  - [`Papers.arxiv_2011_10722.fourierStieltjesPosReal_fractalMassDist_ne_fourierStieltjesReal_ghostMeasure_counterexample`](Papers/arxiv_2011_10722/GhostMeasure.lean)
- **Adjusted formulation and impact on Theorem 1.2**: Adopting a single sign convention for both
  $\nu_{F,k}$ and $\mu_{f,k}$—either $+2\pi\mathrm{i}$ (`fourierStieltjesPosReal`, matching
  `AddCircle.fourier`, proved in `fourierStieltjesPosReal_fractalMassDist_eq_ghostMeasure` and
  `fourierStieltjesCircle_fractalCircleMassDist_eq_ghostCircleMeasure`) or $-2\pi\mathrm{i}$
  (`fourierStieltjesReal`, proved in `fourierStieltjesReal_fractalMassDist_eq_ghostMeasure`)—yields
  exact equality of all Fourier--Stieltjes coefficients for every $n \in \mathbb{Z}$, and the
  Fourier--Stieltjes uniqueness argument (`eq_of_fourierStieltjesCircle_eq`) proves Theorem 1.2
  ($\nu_F = \mu_f$, `fractalMassDist_eq_ghostMeasure`) unconditionally.

## Source & Attribution

- **Title**: *A sequential view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about dimension*
- **Author(s)**: Michael Coons, James Evans
- **Copyright**: Copyright © 2020 Michael Coons, James Evans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10722 (`arXiv:2011.10722v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Mathematical contents |
|:--- |:--- |
| [`../arxiv-2011.10722.lean`](Papers/arxiv_2011_10722/) | Root export umbrella for all paper modules |
| [`AutomaticSeq.lean`](Papers/arxiv_2011_10722/AutomaticSeq.lean) | Substitution $\varrho_f$, run-length gap representation, iterates $\varrho_f^k(1)$, binary $q$-automatic sequence $f$, $q$-ary digit characterization, digit polynomial $p_f$, partial product identity, and Cantor sequence $c$ |
| [`DigitIFS.lean`](Papers/arxiv_2011_10722/DigitIFS.lean) | Rational contractions $S_a$, level sets $E_k$, missing-digit set $F$, word cylinders, Open Set Condition, Hausdorff dimension $\dim_{\mathrm{H}}(F) = \log_q(|A|)$, and identification with `cantorSet` |
| [`MahlerDimension.lean`](Papers/arxiv_2011_10722/MahlerDimension.lean) | Formal generating series $M_f$, infinite product $M_f(z) = \prod_{j \ge 0} p_f(z^{q^j})$, Mahler degree `1` and eigenvalue $\lambda_f = |A|$, radial $\Theta$-asymptotics, Theorem 1.1, Cantor generating series $M_c$, and positivity sharpness counterexample |
| [`LevelMeasures.lean`](Papers/arxiv_2011_10722/LevelMeasures.lean) | Level-set measures $\nu_{F,k}$, pure-point ghost approximations $\mu_{f,k}$, weak limits $\nu_F$ and $\mu_f$, identification with `Dynamics.naturalSelfSimilarMeasure`, atomlessness, and Lebesgue singularity |
| [`GhostMeasure.lean`](Papers/arxiv_2011_10722/GhostMeasure.lean) | Support $\mathrm{supp}(\mu_{f,k})$, torus pushforwards on `AddCircle (1 : ℝ)`, Fourier--Stieltjes product formulas, Fourier--Stieltjes uniqueness and $[0, 1)$ lift, Theorem 1.2, Cantor specialization $\nu_C = \mu_c$, and Fourier--Stieltjes sign counterexample |

General paper-independent formalizations of $q$-Mahler power series, Mahler degree, degree-one
Mahler eigenvalues, infinite Mahler products, and radial $\Theta$-asymptotics reside in
[`PaperLib/NumberTheory/Transcendental/MahlerFunction/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/MahlerFunction/Basic.lean),
[`PaperLib/NumberTheory/Transcendental/MahlerFunction/Product.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/MahlerFunction/Product.lean),
and [`PaperLib/NumberTheory/Transcendental/MahlerFunction/RadialAsymptotics.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Transcendental/MahlerFunction/RadialAsymptotics.lean),
reusing `PaperLib.Computability.AutomaticSequence.UniformMorphism` and
`PaperLib.Dynamics.IteratedFunctionSystem.*`.

## Source Correspondence

| Paper item (`arXiv:2011.10722v1`) | Lean declarations (`Papers.arxiv_2011_10722`) |
|:--- |:--- |
| Intro: Cantor IFS, $E_k$, $\lambda(E_k) = (2/3)^k$, $\dim_{\mathrm{H}}(C) = \log_3 2$ | `digitLevelSet_cantor`, `missingDigitSet_cantor`, `volume_digitLevelSet_cantor`, `volume_missingDigitSet_cantor`, `dimH_cantorSet_eq_logb` |
| Intro: $\varrho_c$, $c(n)$, ternary no-`1` rule, $M_c$, $\lambda_c = 2$ | `cantorMorphism`, `cantorSeq`, `cantorSeq_eq_one_iff_notMem_digits`, `cantor_digitIterWord_zero`..`three`, `cantorGenSeries`, `evalCantorGenSeries_eq_tprod`, `mahlerEigenvalue_cantorGenSeries` |
| Theorem 1.1: $\dim_{\mathrm{H}}(F) = \log_q(\lvert A\rvert) = \log_q(\lambda_f)$ | `dimH_missingDigitSet_eq_logb_mahlerEigenvalue`, `exists_automatic_binary_seq_dimH_eq_logb_mahlerEigenvalue`, `dimH_cantorSet_eq_logb_mahlerEigenvalue` |
| Sec. 2: IFS $\mathcal{S}$, attractor $F$, $\varrho_f$, $p_f$, $\dim_{\mathrm{H}}(F)$ | `digitContraction`, `digitIFS`, `missingDigitSet_eq_attractor`, `dimH_missingDigitSet`, `digitMorphism`, `wordBlock_digitMorphism_true_eq_gaps`, `digitPoly` |
| Sec. 2: $q$-Mahler eq., $\chi_M$, $\lambda_f = p_f(1) = \lvert A\rvert$, $M_f(z) = \Theta((1-z)^{-\log_q \lvert A\rvert})$ | `isMahlerEq_one_digitGenSeries`, `mahlerDegree_digitGenSeries`, `mahlerCharPoly_digitGenSeries`, `mahlerEigenvalue_digitGenSeries`, `isTheta_evalDigitGenSeries`, `not_isTheta_mahlerRootCounterexample` |
| Sec. 3: $\nu_{F,0} = \lambda\big\vert_{[0,1]}$, $\nu_{F,k} = \frac{q}{m}\nu_{F,k-1}\big\vert_{E_k}$, $\nu_F$, $\mu_{f,k}$, $\mathrm{supp}(\mu_{f,k})$, $\mu_f$ | `levelMeasure_zero`, `levelMeasure_succ`, `levelMeasure_absolutelyContinuous`, `fractalMassDist`, `ghostApproxMeasure`, `support_ghostApproxMeasure`, `ghostMeasure`, `tendsto_levelProbMeasure`, `tendsto_ghostProbMeasure` |
| Sec. 3: Fourier--Stieltjes products & uniqueness on $\mathbb{T}$ | `fourierStieltjesPosReal_levelMeasure`, `fourierStieltjesReal_ghostApproxMeasure`, `fourierStieltjesPosReal_fractalMassDist_eq_tprod`, `fourierStieltjesPosReal_ghostMeasure_eq_tprod`, `eq_of_fourierStieltjesCircle_eq` |
| Theorem 1.2: $\nu_F = \mu_f$ and $\nu_C = \mu_c$ | `fractalProbMeasure_eq_ghostProbMeasureLimit`, `fractalMassDist_eq_ghostMeasure`, `cantorMassDist_eq_cantorGhostMeasure` |

## Verification

```bash
lake build \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Basic \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Product \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.RadialAsymptotics
lake exe runLinter --no-build \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Basic \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Product \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.RadialAsymptotics
lake env .lake/build/bin/module-system 'Papers.arxiv_2011_10722' \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Basic \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.Product \
  PaperLib.NumberTheory.Transcendental.MahlerFunction.RadialAsymptotics
```
