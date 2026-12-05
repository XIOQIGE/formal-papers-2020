# Analysis on Lambert-Tsallis Functions (`arXiv:2011.06199v1`)

Lean 4 formalization of Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis
functions*, all placed inside `namespace Papers.arxiv_2011_06199` and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero sorrys.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source of Hideto Nakashima and Piotr
Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`,
`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1–2935), together
with their corrected Lean formulations and verified counterexample theorems.

### 1. Monotonicity Interval of $J_\kappa$ across Its Pole (Lemma 1.7, lines 636–642)

- **Source statement**: Lemma 1.7 (lines 640–641) asserts that $J_\kappa(x)
  = \frac{2x - 2\kappa - 1}{4\kappa x - 2\kappa - 1}$ is strictly decreasing (for $0 < \kappa < 1/2$)
  or strictly increasing (for $\kappa > 1/2$) without separating the two rays on either side of the
  pole $x_0 = \frac{1}{2} + \frac{1}{4\kappa}$.
- **Correction**: $J_\kappa$ has a vertical asymptote jump at $x_0$ and is strictly monotone on each
  open ray $(-\infty, x_0)$ and $(x_0, +\infty)$ separately (`lemma_funcJ_strictAntiOn`,
  `lemma_funcJ_strictMonoOn` in `AuxTrig.lean`), not globally on its domain.
- **Counterexample**: [`lemma_func_J_global_monotone_counterexample`](Papers/arxiv_2011_06199/AuxTrig.lean) at $\kappa = 1 >
  1/2$, showing $0 < 1$ both lie in the domain of $J_1$ yet $J_1(1) = -1 < 1 = J_1(0)$.

### 2. Sign Table of $b(\theta)$ at $2a - 1 = 0$ (Lemma 1.8, line 700)

- **Source statement**: Lemma 1.8 (line 700) places the equality
  boundary $2a - 1 = 0$ (when $1/2 < \kappa < 1$) inside the two-zero case (`+ 0 - 0 +`).
- **Correction**: At $2a - 1 = 0$, $b(\theta) = \sin\theta \cot(\kappa\theta)$ vanishes only at
  $\theta = \frac{\pi}{2\kappa} \in (0, \pi)$ and stays strictly negative on $(\frac{\pi}{2\kappa},
  \pi)$, giving signature `+ 0 -` (`lemma_signature_b_lt_one_le_zero` in `AuxPolarSignB.lean`); two
  zeros occur strictly when $0 < 2a - 1 < F_\kappa(\theta_*)$.
- **Counterexample**: [`lemma_signature_b_lt_one_zero_boundary_counterexample`](Papers/arxiv_2011_06199/AuxPolarSignB.lean)
  at $\kappa = 3/4, a = 1/2$, where $b(2\pi/3) = 0$ and $b(\theta) < 0$ for all $\theta \in
  (2\pi/3, \pi)$.

### 3. Interval Endpoint and Typographical Inequalities in Lemma 1.9 (lines 858–864)

- **Source statement**:
  1. Lemma 1.9(1) (lines 858–860) states that for $\kappa > 1$ and $a > G(\kappa)$, $b'(\theta) < 0$
     on $(\varphi_*, \pi)$, and omits `< 0` after $b'(\theta)$ in the $a \le G(\kappa)$ clause on
     line 860.
  2. Lemma 1.9(2) (line 864) states the case $b' > 0$ on $(0, \pi)$ with $a < G(\kappa)$ instead of
     $a \ge G(\kappa)$, duplicating the inequality of line 862.
- **Correction**: In (1), the interval is $I_0 \cap (\varphi_*, \infty) = (\varphi_*, \pi/\kappa)$
  (`lemma_func_b_prime_pos_neg` in `AuxPolarDerivB.lean`), and $b'(\theta) < 0$ holds on all of
  $I_0$ when $a \le G(\kappa)$ (`lemma_func_b_prime_neg`); in (2), $b' > 0$ holds for
  $a \ge G(\kappa)$ (`lemma_func_b_prime_pos`) while $a < G(\kappa)$ produces the `- 0 +` sign
  change (`lemma_func_b_prime_neg_pos`), matching Appendix Lemma 6.2.
- **Counterexamples**: [`lemma_func_b_prime_gt_one_interval_counterexample`](Papers/arxiv_2011_06199/AuxPolarDerivB.lean)
  ($\kappa = 2, a = 2 > G(2)$, where $b'(3\pi/4) > 0$) and
  [`lemma_func_b_prime_lt_one_typo_counterexample`](Papers/arxiv_2011_06199/AuxPolarDerivB.lean) ($\kappa = 3/4, a = 0 <
  G(3/4)$, where $b'(\theta) < 0$ on $(0, \varphi_*)$).

### 4. Variation Table of $H_\alpha$ for $0 < \alpha \le 1/2$ (Lemma 6.1, line 2625)

- **Source statement**: The appendix table in Lemma 6.1 (case (A), $0 < \alpha \le 1/2$, line 2625)
  prints `0 | + | 0 | +` for the $H'_\alpha$ sign row (positive on both subintervals separated by a
  zero at $2\pi/(\alpha+1)$), conflicting with the downward arrow $\searrow$ on line 2626 and the
  proof of Lemma 1.4(1) (line 481).
- **Correction**: $H'_\alpha > 0$ holds on $(0, 2\pi/(\alpha+1))$ and $H'_\alpha < 0$ on
  $(2\pi/(\alpha+1), 2\pi)$, while $H_\alpha > 0$ on $(0, 2\pi)$ (`lemma_table_H_caseA` in
  `AuxTrig.lean`).
- **Counterexample**: [`lemma_table_H_caseA_deriv_counterexample`](Papers/arxiv_2011_06199/AuxTrig.lean) at $\alpha = 1/2$,
  $x = 3\pi/2 \in (4\pi/3, 2\pi)$, where $H'_{1/2}(3\pi/2) < 0$.

### 5. Vertical Boundary Asymptote at $\kappa = 2$ (Proposition 2.2, lines 1056, 1069, 1079, 1090, 1506–1507, 1556–1560)

- **Source statement**: Proposition 2.2 writes the asymptote as $\theta \to \pm\pi/\kappa$ in
  slope-intercept form $y \mp \tan(\pi/\kappa)(x + \kappa - 1/a) = 0$ for all $\kappa > 1$.
- **Correction**: At $\kappa = 2$, $\cos(\pi/2) = 0$ so $\tan(\pi/2)$ is singular and no finite
  slope $m \in \mathbb{R}$ gives an oblique asymptote $y = m(x + 2 - 1/a)$; the true asymptote is
  the vertical line $x = 1/a - 2$. Uniformly for all $\kappa > 1$, the normal-form limit
  $x\sin(\pi/\kappa) \mp y\cos(\pi/\kappa) \to (1/a - \kappa)\sin(\pi/\kappa)$ (equivalently
  $(x + \kappa)\sin(\pi/\kappa) \mp y\cos(\pi/\kappa) \to (1/a)\sin(\pi/\kappa)$) holds,
  and the slope-intercept form holds for $\kappa > 1, \kappa \neq 2$ (`tendsto_polar_asymptote_pos`
  in `OmegaPolarInfra.lean`).
- **Counterexample**: [`prop_Omega_asymptote_kappa_two_vertical_counterexample`](Papers/arxiv_2011_06199/OmegaPolarInfra.lean)
  at $\kappa = 2, a = 1$, showing $\cos(\pi/2) = 0$, $\mathrm{Re}\,z(\theta) \to -1$,
  $\mathrm{Im}\,z(\theta) \to +\infty$, and that no $m \in \mathbb{R}$ satisfies
  $\mathrm{Im}\,z(\theta) - m(\mathrm{Re}\,z(\theta) + 2 - 1) \to 0$.

### 6. Reversed Radial Bounds for $a < 0$ (Proposition 2.2(1), lines 1037, 1040, 1161)

- **Source statement**: Proposition 2.2(1) (lines 1037, 1040; proof line
  1161) states the radial band for $a = \gamma\kappa < 0$ as $r_-(\theta) < r < r_+(\theta)$
  with $r_-(\theta) \le r_+(\theta)$.
- **Correction**: Because $a < 0$, the denominator $2a$ in $r_\pm(\theta) = \frac{-b(\theta) \pm
  \sqrt{D(\theta)}}{2a}$ reverses order, so $0 < r_+(\theta) < r_-(\theta)$ and the positivity band
  is $r_+(\theta) < r < r_-(\theta)$ (`omegaDomain_coe_of_neg` in `OmegaFiniteLow.lean`).
- **Counterexample**: [`prop_Omega_case1_order_counterexample`](Papers/arxiv_2011_06199/OmegaFiniteLow.lean) at $\kappa = 2,
  \gamma = -1$ ($a = -2$), where $0 < r_+(\theta) < r_-(\theta)$ and $\{r \mid r_-(\theta) < r <
  r_+(\theta)\} = \emptyset$.

### 7. Closure Inclusion of $-1/\gamma$ and $\alpha_1$ for $0 < \kappa < 1, 0 < a < 1$ (Proposition 2.2(3), line 1057)

- **Source statement**: Proposition 2.2(3) (line 1057) claims that $-1/\gamma, \alpha_1 \notin
  \overline{\Omega_{\kappa,\gamma}}$ when $0 < a < 1$.
- **Correction**: While this holds for $\kappa > 1$, for $0 < \kappa < 1$ the domain $\Omega_{\kappa,
  \gamma}$ satisfies $|\theta| < \pi$ and $r > r_+(\theta)$ everywhere, so points off the real axis
  approach all of $(-\infty, -\kappa)$, placing both $-1/\gamma$ and $\alpha_1$ inside
  $\overline{\Omega_{\kappa,\gamma}}$ (`omegaDomain_coe_of_mul_mem_Ioo_closure_lt_one` in
  `OmegaFiniteLow.lean`).
- **Counterexample**: [`prop_Omega_case3_closure_lt_one_counterexample`](Papers/arxiv_2011_06199/OmegaFiniteLow.lean) at
  $\kappa = 1/2, \gamma = 1$ ($a = 1/2$), showing $-1/\gamma \in \overline{\Omega_{1/2,1}}$ and
  $\alpha_1 \in \overline{\Omega_{1/2,1}}$.

### 8. Double-Root Boundary and Critical Roots in Case (5) (Proposition 2.2(5-a)–(5-c), lines 1080, 1088, 1092, 1427)

- **Source statements**:
  1. Line 1080 (Case 5a, $\kappa > 1, D(0) \ge 0$): asserts $\alpha_1 \notin \overline{\Omega_{\kappa,\gamma}}$.
  2. Line 1088 (Case 5b, $\kappa > 1, D(0) < 0$): asserts $\alpha_1, \alpha_2 \in \partial\Omega_{\kappa,\gamma}$.
  3. Line 1092 (Case 5c, $0 < \kappa < 1, a > 1$): asserts $D(\theta) < 0$ (no $\theta$ with
     $D(\theta) > 0$), whereas line 1427 computes $D(\pi) = (2a-1)^2 - 4a(a-1) = 1 > 0$.
- **Corrections**:
  1. At $D(0) = 0$, $\alpha_1 = \alpha_2 \in \partial\Omega_{\kappa,\gamma} \subseteq
     \overline{\Omega_{\kappa,\gamma}}$ (`omegaDomain_coe_of_gt_one_disc_nonneg_frontier` in
     `OmegaFiniteHigh.lean`); $\alpha_1 \notin \overline{\Omega_{\kappa,\gamma}}$ holds strictly for
     $D(0) > 0$.
  2. When $\kappa > 1$ and $D(0) < 0$, both non-real roots $\alpha_1, \alpha_2$ lie in the open
     domain $\Omega_{\kappa,\gamma}$ and hence not on $\partial\Omega_{\kappa,\gamma}$
     (`quadAlpha1_mem_omegaUpper_coe_of_gt_one_disc_neg` in `BijectivityPosNonExist.lean`).
  3. For $0 < \kappa < 1$ and $a > 1$, $D(\pi) = 1 > 0$, so $D(\theta) > 0$ near $\theta = \pi$,
     while both quadratic roots are negative ($r_-(\theta) < r_+(\theta) < 0$), keeping
     $a r^2 + b(\theta)r + (a - 1) > 0$ for all $r > 0$ (`omegaDomain_coe_of_lt_one_mul_gt_one` in
     `OmegaFiniteHigh.lean`).
- **Counterexamples**: [`prop_Omega_case5a_alpha1_closure_counterexample`](Papers/arxiv_2011_06199/OmegaFiniteHigh.lean)
  ($\kappa = 2, \gamma = 9/16$), [`prop_Omega_case5b_alpha_not_frontier_counterexample`](Papers/arxiv_2011_06199/OmegaFiniteHigh.lean)
  ($\kappa = 2, \gamma = 1$), and [`prop_Omega_case5c_disc_pos_counterexample`](Papers/arxiv_2011_06199/OmegaFiniteHigh.lean)
  ($\kappa = 1/2, a = 2$).

### 9. Missing Holomorphy-Domain Exclusion in $\Omega_{\infty,\gamma}$ (Proposition 3.1(2) and 3.1(4), lines 1711 and 1723)

- **Source statement**: Proposition 3.1 defines $\Omega_{\infty,\gamma}$
  for $\gamma > 1/4$ (line 1711) and $\gamma < 0$ (line 1723) inside $\mathbb{C}$ without removing
  the pole $z = -1/\gamma \notin \mathcal{D}(f_{\infty,\gamma})$.
- **Correction**: Intersecting with $\mathcal{D}(f_{\infty,\gamma}) = \{z \in \mathbb{C} \mid
  1 + \gamma z \neq 0\}$ (`omegaDomain_top_of_gt_quarter`, `omegaDomain_top_of_neg` in
  `OmegaKappaInfty.lean`) excludes the pole $-1/\gamma$, matching the unnumbered defining display
  for $\Omega_{\kappa,\gamma}$ (line 276).
- **Counterexamples**: [`prop_Omega_top_gt_quarter_pole_counterexample`](Papers/arxiv_2011_06199/OmegaKappaInfty.lean)
  ($\gamma = 1$, $z = -1$) and [`prop_Omega_top_neg_pole_counterexample`](Papers/arxiv_2011_06199/OmegaKappaInfty.lean)
  ($\gamma = -1$, $z = 1$).

### 10. Open vs. Closed Endpoints of the Real Cut $\mathcal{S}$ (Lemma 4.3, line 1809; Lemma 4.4(1)–(3), lines 2034, 2037, 2040)

- **Source statement**: Equation (5) (lines 281–284) defines $\mathcal{S}:=
  \mathbb{R} \setminus f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$ where
  $\Omega_{\kappa,\gamma}$ is open and excludes the real critical roots $\alpha_i$, yet Lemma 4.3
  writes $\mathcal{S} = (f(\alpha_2), f(\alpha_1))$ and Lemma 4.4(1)–(3) write $(-\infty, f(\alpha_2))$
  and $(f(\alpha_1), f(\alpha_2))$.
- **Correction**: The critical values $f_{\kappa,\gamma}(\alpha_i)$ are omitted from
  $f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$ and therefore belong to $\mathcal{S}$,
  making $\mathcal{S}$ closed (`Icc` or `Iic`). Because Definition 1.1 defines the main-branch target
  using the closure $\mathbb{C} \setminus \overline{\mathcal{S}}$, Theorem 1.2 is unaffected.
- **Counterexamples**: [`lemma_cutSetS_one_endpoint_counterexample`](Papers/arxiv_2011_06199/BijectivityKappaOne.lean),
  [`lemma_cutSetS_top_endpoint_counterexample`](Papers/arxiv_2011_06199/BijectivityKappaInfty.lean),
  [`lemma_cutSetS_coe_neg_endpoint_counterexample`](Papers/arxiv_2011_06199/BijectivityNegGamma.lean), and
  [`lemma_cutSetS_coe_pos_endpoint_counterexample`](Papers/arxiv_2011_06199/BijectivityPosMain.lean).

### 11. Inclusion of $\kappa = 1$ in the Frontier Image Claim of Lemma 4.4(4) (lines 2042–2046)

- **Source statement**: Lemma 4.4(4) (lines 2042–2046) assumes $\kappa \ge 1$ or $\kappa = \infty$
  with $D(0) < 0$ and asserts $f_{\kappa,\gamma}(\partial\Omega_{\kappa,\gamma} \cap \mathbb{C}^+) =
  (-\infty, 0)$.
- **Correction**: While this holds for $\kappa > 1$ (`image_frontier_omegaDomain_coe_of_gt_one_disc_neg`)
  and $\kappa = \infty$ (`image_frontier_omegaDomain_top_of_gt_quarter`), at $\kappa = 1$ with
  $\gamma > 1$ one has $\Omega_{1,\gamma} = \mathbb{C} \setminus \{-1/\gamma\}$ and
  $\partial\Omega_{1,\gamma} \cap \mathbb{C}^+ = \emptyset$, giving an empty upper-frontier image.
- **Counterexample**: [`lemma_cutSetS_one_gt_one_frontier_counterexample`](Papers/arxiv_2011_06199/MainTheorem.lean) at
  $\kappa = 1, \gamma = 2$.

## Source & Attribution

- **Title**: *Analysis on Lambert-Tsallis functions*
- **Author(s)**: Hideto Nakashima, Piotr Graczyk
- **Copyright**: Copyright © 2020 Hideto Nakashima, Piotr Graczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06199 (`arXiv:2011.06199v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This formalization covers every compiled mathematical definition, lemma, proposition, theorem, and
remark in `Analysis_of_Lambert_Tsallis_functions.tex` up to
`\end{document}` (lines 1–2935):

- **Main Branch Existence & Uniqueness (`Theorem 1.2`)**: Proved via `theorem_lambert_tsallis_iff`
  (for $\kappa \neq 0$) and `hasMainBranch_iff` (across all `κ : WithTop ℝ` and `γ : ℝ`, showing
  `HasMainBranch κ γ ↔ MainBranchCond κ γ` for the five parameter regimes `(i)–(v)`).
- **Canonical Main Branch `lambertTsallisW`**: Constructed on $\mathbb{C} \setminus
  \overline{\mathcal{S}}$ as the holomorphic inverse of $f_{\kappa,\gamma}$ on $\Omega_{\kappa,\gamma}$
  (`bijOn_omegaDomain_of_cond`, `lambertTsallisW_bijOn`), satisfying `tsallisFun_lambertTsallisW`,
  `lambertTsallisW_tsallisFun`, `lambertTsallisW_unique`, `lambertTsallisW_zero`,
  `hasStrictDerivAt_lambertTsallisW_zero`, and specialization to the classical Lambert $W$ function
  at $(\kappa,\gamma) = (\infty, 0)$ (`lambertTsallisW_top_zero_spec`).
- **Principal Domains, Auxiliary Analysis, and Failing Regimes**: Proved without gaps across all
  cases of $\kappa = 1$ (Proposition 2.1), finite $\kappa > 0, \kappa \neq 1$ (Proposition 2.2),
  $\kappa = \infty$ (Proposition 3.1), real-axis cut sets $\mathcal{S}$ (Lemmas 4.3–4.4), Section 4
  proper-covering bijectivity on $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+ \to \mathbb{C}^+$ and
  Schwarz reflection to $\Omega_{\kappa,\gamma}$ (Theorem 4.1, Lemma 4.2), failing regimes
  (Remark 1.3), and the $\mathrm{SL}(2,\mathbb{R})$ homographic reduction for $\kappa < 0$
  (Section 5).
- **Axioms**: Every theorem in the development uses only standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| `Defs.lean` | `tsallisExp`, `domainF`, `tsallisFun`, `implicitFOffAxis`, `omegaDomain`, `cutSetS`, `slitComplement`, `localBranchW`, `IsMainBranchOn`, `HasMainBranch` | Section 1.1–1.2 (`L165–298`), Def. 1.1 |
| `PolarDefs.lean` | `polarB`, `polarDisc`, `polarRPlus`, `polarRMinus`, `polarRZero`, auxiliary `funcH`/`F`/`J`/`G`, `quadPoly`, `quadAlpha1`, `quadAlpha2` | Section 1.3 (`L329–448`, `L752–852`) |
| `AuxTrig.lean` | Monotonicity and sign tables for $H_\alpha$, $F_\kappa$, and $J_\kappa$ | Lemmas 1.4–1.7, Lemma 6.1 |
| `AuxPolarSignB.lean` | Sign and root-count tables for $b(\theta)$ on $(0, \min(\pi, \pi/\kappa))$ | Lemma 1.8 (`L660–750`) |
| `AuxPolarDerivB.lean` | Sign and uniqueness tables for $b'(\theta)$ and $B(\theta)$ | Lemma 1.9, Lemma 6.2 |
| `OmegaKappaOne.lean` | Principal domain $\Omega_{1,\gamma}$, boundedness iff $\gamma < 0$, clopen principle | Proposition 2.1 (`L982–1025`) |
| `OmegaKappaInftyAux.lean` | Auxiliary functions $h(y)$, $g(y)$, $x_{1,2}(y)$, and $y_0$ at $\kappa = \infty$ | Section 3 preamble (`L1575–1700`) |
| `OmegaKappaInfty.lean` | Cartesian characterizations and boundedness iff for $\Omega_{\infty,\gamma}$ | Proposition 3.1 (`L1701–1727`) |
| `OmegaPolarInfra.lean` | Shifted-polar open/preconnected/closure infrastructure and $\theta \to \pm\pi/\kappa$ asymptotes | Section 2 asymptotes & polar lemmas |
| `OmegaFiniteLow.lean` | Polar domains $\Omega_{\kappa,\gamma}$ for $a = \gamma\kappa \le 1$, frontier/closure, boundedness | Proposition 2.2(1)–(4) |
| `OmegaFiniteHigh.lean` | Polar domains $\Omega_{\kappa,\gamma}$ for $a > 1$ (Cases 5a–5c) and finite-$\kappa$ boundedness iff | Proposition 2.2(5a)–(5c) |
| `CoveringEngine.lean` | Null-homologous argument principle, implicit curve regularity, proper-covering bijectivity & Schwarz reflection | Section 4 preamble, Thm. 4.1, Lemma 4.2 (`L1730–1793`) |
| `NegKappaReduction.lean` | $\mathrm{SL}(2,\mathbb{R})$ homographic conjugacy reducing $\kappa < 0$ to $(-\kappa, \gamma - 1/\kappa)$ | Section 5 (`L2306–2382`) |
| `BijectivityKappaOne.lean` | Complete cut sets, bijectivity, `HasMainBranch 1 γ ↔ γ ≤ 1`, 2-to-1 cover for $\gamma > 1$ | Theorem 1.2(ii) at $\kappa = 1$, Lemmas 4.3–4.4 |
| `BijectivityKappaInfty.lean` | Complete cut sets, bijectivity, `HasMainBranch ⊤ γ ↔ γ ≤ 1/4`, failure for $\gamma > 1/4$ | Theorem 1.2(v), Lemmas 4.3–4.4 |
| `BijectivityNegGamma.lean` | Cut set $\mathcal{S}$, bijectivity, and `HasMainBranch` for $\kappa > 0, \kappa \neq 1, \gamma < 0$ | Section 4.1, Lemma 4.3 |
| `BijectivityPosMain.lean` | Cut sets, bijectivity, and `HasMainBranch` for $\gamma = 0$ and $\kappa > 1, \gamma > 0, \Delta \ge 0$ | Section 4.2(1)–(2), Lemma 4.4(1)–(2) |
| `BijectivityPosNonExist.lean` | Failing positive-parameter regimes ($\kappa > 1, \Delta < 0$ and $0 < \kappa < 1, \gamma > 0$) | Section 4.2(4), 4.2.4, Remark 1.3 |
| `MainTheorem.lean` | Theorem 1.2 (`theorem_lambert_tsallis_iff`, `hasMainBranch_iff`), `lambertTsallisW`, Remark 1.3, Lemma 4.4(4) witness, non-vacuity | Theorem 1.2, Remark 1.3, Lemma 4.4(4), Section 5 |
