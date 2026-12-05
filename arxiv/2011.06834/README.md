# Applications of a Duality Between Generalized Trigonometric and Hyperbolic Functions

Lean 4 formalization of **`arXiv:2011.06834v1`** (`arXiv:2011.06834v1`) inside
`namespace Papers.arxiv_2011_06834`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture
hypotheses.

## Formalization Notes

Source: Hiroki Miyakawa and Shingo Takeuchi, *"Applications of a duality between generalized
trigonometric and hyperbolic functions"*, `arXiv:2011.06834v1` (`arXiv:2011.06834v1`),
`main.tex`.

Below we record three localized typographical slips in compiled theorem/formula statements in
`main.tex`, together with the corresponding counterexample and
repaired declarations in `namespace Papers.arxiv_2011_06834`.

### 1. Exponent in the Denominator of $\cos_{3/2,3}^{1/2}(2u)$ (Lemma 3.10, )

- **Location**: Section 3, Lemma 3.10 (, `main.tex:771–772`), restating A. C.
  Dixon, *Quart. J. Pure Appl. Math.* **24** (1890), 167–233.
- **Printed statement**: For $u \in [0, \pi_{3/2,3}/4)$,
  \[
    \cos_{3/2,3}^{1/2}(2u)
    = \frac{\cos_{3/2,3}^{3/2} u - \sin_{3/2,3}^3 u}
      {\cos_{3/2,3}^{3/2} u\,(1 + \sin_{3/2,3}^3 u)}.
  \]
- **Note**: The factor $\cos_{3/2,3}^{3/2} u$ in the denominator is a misprint for
  $\cos_{3/2,3}^{1/2} u$. Together with the companion sine formula
  $\sin_{3/2,3}(2u) = \sin_{3/2,3} u\,(1 + \cos_{3/2,3}^{3/2} u) /
  \bigl(\cos_{3/2,3}^{1/2} u\,(1 + \sin_{3/2,3}^3 u)\bigr)$, the identity
  $\sin_{3/2,3}^3(2u) + \cos_{3/2,3}^{3/2}(2u) = 1$ requires $\cos_{3/2,3}^{1/2} u$ in the
  denominator; for every $u \in (0, \pi_{3/2,3}/4)$, $0 < \cos_{3/2,3} u < 1$ implies
  $\cos_{3/2,3}^{3/2} u < \cos_{3/2,3}^{1/2} u$, so the printed right-hand side strictly exceeds
  $\cos_{3/2,3}^{1/2}(2u)$.
- **Counterexample and formalization**: Disproved for all $u \in (0, \pi_{3/2,3}/4)$ in
  `Papers.arxiv_2011_06834.dixon_double_angle_printed_cos_ne` and at the concrete witness
  $u = \pi_{3/2,3}/8$ in
  `Papers.arxiv_2011_06834.dixon_double_angle_printed_cos_counterexample`; the amended formula
  with $\cos_{3/2,3}^{1/2} u$ in the denominator is proved in
  `Papers.arxiv_2011_06834.cosPQ_three_halves_three_rpow_half_two_mul` (in
  `Papers/arxiv_2011_06834/CubicDoubleAngle.lean`).

### 2. Boundary Case $x = 0$ in the Nonsymmetric $(2, 3)$ Addition Formula (Lemma 3.11, , )

- **Location**: Section 3, Lemma 3.11 (, ,
  `main.tex:783–787`), citing D. A. Cox and J. Shurman, *Amer. Math. Monthly* **112** (2005),
  682–704, and S. Sato and S. Takeuchi, *J. Approx. Theory* **250** (2020), 105322.
- **Printed statement**: For $x, y, x + y \in [0, \pi_{2,3})$ with $x \ne y$, setting
  $s_z := \sin_{2,3} z$ and $c_z := \cos_{2,3} z$,
  \[
    s_{x+y}
    = \frac{2(s_x - s_y)\bigl((1 - c_x)(1 + c_y) - s_x s_y^2\bigr)}
      {(1 - c_x)(1 + c_y)^2 - 2 s_x^2 s_y (1 + c_y) + s_x s_y^2 (1 + c_x)}.
  \]
- **Note**: In the proof (`main.tex:815`), the symmetric fraction on $[0, \pi_{2,3})$ is
  multiplied in numerator and denominator by $(1 - c_x)^{1/3}(1 + c_y)^{2/3}$. At $x = 0$ one has
  $s_0 = 0$ and $c_0 = 1$, so $(1 - c_0)^{1/3} = 0$ and both the printed numerator and printed
  denominator vanish identically ($0/0$) for every $y \in (0, \pi_{2,3})$, whereas
  $s_{0+y} = \sin_{2,3} y > 0$ (in particular, the downstream application in Theorem 3.13 at
  `main.tex:857–863` uses $x = \pi_{2,3}/2 > 0$, where the formula is valid).
- **Counterexample and formalization**: Vanishing of both numerator and denominator at $x = 0$ for all
  $y \in (0, \pi_{2,3})$ is proved in
  `Papers.arxiv_2011_06834.cox_shurman_printed_add_zero_indeterminate` with concrete witness
  $y = \pi_{2,3}/2$ in
  `Papers.arxiv_2011_06834.cox_shurman_printed_add_zero_counterexample`. Both the symmetric
  formula valid on all of $[0, \pi_{2,3})$ (`Papers.arxiv_2011_06834.sinPQ_two_three_add_sym`)
  and the nonsymmetric formula under $x > 0$ (`Papers.arxiv_2011_06834.sinPQ_two_three_add`) are
  proved in `Papers/arxiv_2011_06834/CubicDoubleAngle.lean`.

### 3. Half-Angle Substitution and Antiderivative Scaling in Section 4

- **Location**: Section 4 (, `main.tex:938–950`).
- **Printed formulas**: Under $t = \tau_{q^*,q}(x / 2^{2/q})$ on $[0, \pi_{2,q}/2)$ ($q > 1$),
  lines 938–950 display
  \begin{gather*}
    \tau_{2,q}(x)
    = \frac{2^{2/q}\tau_{q^*,q}(x/2^{2/p})}{\bigl(1 - \tau_{q^*,q}(x/2^{2/q})\bigr)^{2/q}}
    = \frac{2^{2/q}t}{(1 - t^q)^{2/q}}, \qquad
    \frac{dt}{dx}
    = \frac{1}{2^{2/q}\cos_{q^*,q}^{2/(q-1)}(x/2^{2/p})}
    = \frac{(1 + t^q)^{2/q}}{2^{2/q}}, \\
    \int \frac{dx}{\sin_{2,q} x} = \log\lvert \tau_{q^*,q}(2^{2/q} x) \rvert + C, \qquad
    \int \frac{dx}{\cos_{2,q}^{2/q} x}
    = 2^{2/q}\sin_{q/2,q}^{-1}\bigl(\tau_{q^*,q}(2^{2/q} x)\bigr) + C.
  \end{gather*}
- **Note**: Five typographical slips occur in these displayed expressions:
  1. In the middle expression for $\tau_{2,q}(x)$ (`main.tex:938`), the denominator omits the
     exponent $q$ on $\tau_{q^*,q}(x/2^{2/q})$ (whereas the rightmost expression correctly writes
     $(1 - t^q)^{2/q}$).
  2. In the middle expression for $\tau_{2,q}(x)$ (`main.tex:938`), the numerator writes a stray
     parameter $p$ in $x/2^{2/p}$ instead of $x/2^{2/q}$.
  3. In the middle expression for $dt/dx$ (`main.tex:939`), the cosine argument likewise writes
     $x/2^{2/p}$ instead of $x/2^{2/q}$.
  4. In $\int (\sin_{2,q} x)^{-1}\,dx$ (`main.tex:945`), substituting $t = \tau_{q^*,q}(x/2^{2/q})$
     into $\log\lvert t \rvert + C$ gives $\log\lvert \tau_{q^*,q}(x/2^{2/q}) \rvert + C$, not
     $\log\lvert \tau_{q^*,q}(2^{2/q} x) \rvert + C$.
  5. In $\int (\cos_{2,q}^{2/q} x)^{-1}\,dx$ (`main.tex:949`), substituting
     $t = \tau_{q^*,q}(x/2^{2/q})$ into $2^{2/q}\sin_{q/2,q}^{-1}(t) + C$ gives
     $2^{2/q}\sin_{q/2,q}^{-1}\bigl(\tau_{q^*,q}(x/2^{2/q})\bigr) + C$, not
     $2^{2/q}\sin_{q/2,q}^{-1}\bigl(\tau_{q^*,q}(2^{2/q} x)\bigr) + C$.
- **Counterexample and formalization**: Disproved away from poles at $q = 2$ (with $p = 3$ for the stray-$p$
  terms) in `Papers.arxiv_2011_06834.erratum3_tau_missing_pow`,
  `Papers.arxiv_2011_06834.erratum3_tau_stray_p`,
  `Papers.arxiv_2011_06834.erratum3_deriv_stray_p`,
  `Papers.arxiv_2011_06834.erratum3_integral_inv_sinPQ_two`, and
  `Papers.arxiv_2011_06834.erratum3_integral_inv_cosPQ_two_rpow`; the amended formulas and
  definite integrals are proved in `Papers.arxiv_2011_06834.tauPQ_two_sub_repaired`,
  `Papers.arxiv_2011_06834.dt_dx_repaired`, `Papers.arxiv_2011_06834.dt_dx_tau_repaired`,
  `Papers.arxiv_2011_06834.hasDerivAt_log_tauPQ_half`,
  `Papers.arxiv_2011_06834.integral_inv_sinPQ_two_repaired`,
  `Papers.arxiv_2011_06834.hasDerivAt_arcsinPQ_tauPQ_half`, and
  `Papers.arxiv_2011_06834.integral_inv_cosPQ_two_rpow_repaired` (in
  `Papers/arxiv_2011_06834/Tangent.lean`).

## Source & Attribution

- **Title**: *Applications of a duality between generalized trigonometric and hyperbolic functions*
- **Author(s)**: Hiroki Miyakawa, Shingo Takeuchi
- **Copyright**: Copyright © 2021 Hiroki Miyakawa, Shingo Takeuchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06834 (`arXiv:2011.06834v1`, `arXiv:2011.06834v1`); DOI: https://doi.org/10.1016/j.jmaa.2021.125241; *Journal of Mathematical Analysis and Applications* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, remark, conversion table, and Section 4 application in
`main.tex` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical real-analytic carriers:

- Two-parameter generalized trigonometric and hyperbolic functions (`GeneralizedTrig.arcsinPQ`,
  `GeneralizedTrig.sinPQ`, `GeneralizedTrig.cosPQ`, `GeneralizedTrig.piPQ`,
  `GeneralizedTrig.piPQFinite`, `GeneralizedTrig.dualParam`, `GeneralizedTrig.arsinhPQ`,
  `GeneralizedTrig.sinhPQ`, `GeneralizedTrig.coshPQ`, `GeneralizedTrig.tanPQ`) built on
  `Mathlib` / `TauCeti` integration, `ProbabilityTheory.beta`, and
  `TauCeti.Manifold.signedPower` in `PaperLib/Analysis/SpecialFunctions/GeneralizedTrig/`.
- Legendre elliptic integrals and Jacobian elliptic functions (`TauCeti.Real.legendreF`,
  `TauCeti.Real.jacobiAm`, `TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`,
  `TauCeti.Real.jacobiDn`, `TauCeti.Real.jacobiCn_add`) for the elliptic-function derivation of
  Lemma 3.1.

Three localized typographical slips in `main.tex` (in Lemma 3.10,
Lemma 3.11, and Section 4) are documented in `## Formalization Notes` alongside machine-checked
counterexamples and amended theorems.

## Module Map

| Module | Source sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2011_06834/Duality.lean` | Sections 1 & 2A | Half-periods, $p$-Laplacian IVP satisfaction & uniqueness, duality involution `GeneralizedTrig.dualParam`, $(1, 2)$ observation, `lem_sinhtosin`, `lem_sintosinh`, and `thm_mai_trig` / `thm_mai_hyp` via `maiAux`, `maiAuxDeriv`, `maiAuxSecondDeriv` |
| `Papers/arxiv_2011_06834/MultipleAngle.lean` | Sections 1 & 2B | `thm_maf1`, `remark_maf1_two`, pre-hyperbolic integral identity `eq_pe`, half-period relations, `thm_maf2`, `remark_maf2_two`, and Table 3 (`table3_dualParam_conversions`, `table3_function_conversions`) |
| `Papers/arxiv_2011_06834/EllipticDoubleAngle.lean` | Section 3A (, lines 535–700) | Jacobian elliptic representation & double-angle formulas for $\sinh_{2,6}$ and $\cosh_{2,6}$, blow-up evaluation $\sinh_{2,6}(\pi_{3/2,6}/4) = 1/\sqrt{2}$, $\sin_{3/2,6}(2x)$, quartic/lemniscate duality, and $\sin_{3,6}(2x)$ with quarter-period values |
| `Papers/arxiv_2011_06834/CubicDoubleAngle.lean` | Section 3B (, lines 703–902) | $\sin_{6/5,3}(2x)$, Dixon's $(3/2, 3)$ formulas, Cox–Shurman $(2, 3)$ addition & double-angle formulas, conjugated $(3/2, 2)$ double-angle formula, exact radical & $< 10^{-6}$ bound for $\sin_{3/2,2}(\pi_{3/2,2}/4)$, and Formalization notes 1–2 counterexamples |
| `Papers/arxiv_2011_06834/Tangent.lean` | Section 4 (, lines 904–950) | Rescaled tangent `tauPQ`, Pythagorean/derivative/multiple-angle laws, hyperbolic representation, half-angle substitution $t = \tau_{q^*,q}(x / 2^{2/q})$, repaired antiderivatives & definite integrals for $(\sin_{2,q}x)^{-1}$ and $(\cos_{2,q}^{2/q}x)^{-1}$, and Note 3 counterexamples |
| `Papers/arxiv_2011_06834.lean` | Umbrella | Re-exports all five modules under `Papers.arxiv_2011_06834` |
