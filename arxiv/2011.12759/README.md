# Difference Equation for the Gromov-Witten Potential of the Resolved Conifold

Lean 4 formalization of Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold* (`arXiv:2011.12759`).

## Formalization Notes

Source paper: Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold*, `arXiv:2011.12759` (`main.tex`, DOI `10.1016/j.geomphys.2022.104688`).

All main theorem and corollary statements in `arXiv:2011.12759` (Theorem 1, Corollary 2, and Corollary 3, numbered sequentially under `\newtheorem{cor}[thm]{Corollary}`) hold as stated and are proved under standard Lean axioms. During formalization, two minor typographical discrepancies in auxiliary equations of `main.tex` were identified; both are formalized with compiling counterexamples and adjusted formulations on canonical carriers in `Papers/arxiv_2011_12759/Errata.lean`.

### 1. Constant-Term Sign in the Laurent Expansion of $(2 \sin(s/2))^{-2}$

- **Source location**: Section 4, Proof of Corollary 3, Equation (4.3) (`main.tex`, line 246).
- **Printed formula**:
  $$\left(2 \sin\left(\frac{s}{2}\right)\right)^{-2} = \frac{1}{s^2} - \frac{1}{12} + \sum_{g \ge 2} \frac{(-1)^{g-1} B_{2g}}{2g (2g-2)!} s^{2g-2}.$$
- **Note**: Because $(2 \sin(s/2))^2 = 2(1 - \cos s) = s^2 - \frac{1}{12} s^4 + O(s^6)$, its multiplicative inverse in $A(\!(s)\!)$ has constant coefficient $+\frac{1}{12}$ rather than $-\frac{1}{12}$ (matching the $g = 1$ instance $\frac{(-1)^0 B_2}{2 \cdot 0!} = \frac{1/6}{2} = +\frac{1}{12}$, which the author uses in the very next display, Equation (4.4) on lines 250–251, so Corollary 3 itself is unaffected). With $-\frac{1}{12}$ in place of $+\frac{1}{12}$, multiplying by $(2\sin(s/2))^2$ leaves a nonzero $s^2$-coefficient equal to $-\frac{1}{6}$.
- **Formal counterexamples (`Papers/arxiv_2011_12759/Errata.lean`)**:
  - `Papers.arxiv_2011_12759.coeff_two_sinSqSeries_mul_negConstSinSqInvLaurent`
  - `Papers.arxiv_2011_12759.sinSqSeries_mul_negConstSinSqInvLaurent_ne_one` (and `_complex`)
  - `Papers.arxiv_2011_12759.coeff_zero_negConstSinSqInvLaurent_ne_conifoldGenusCoeff_one`
- **Formalization**:
  - `Papers.arxiv_2011_12759.sinSqSeries_mul_sinSqInvLaurent_repaired` (via `LaurentSeries.sinSqInvLaurent`, where $[s^0]\mathcal{I}_{\sin}(s) = +\frac{1}{12}$ and $(2\sin(s/2))^2 \mathcal{I}_{\sin}(s) = 1$).

### 2. Lower Summation Index in the Polylogarithm Series Definition

- **Source location**: Section 2, Equation (2.6) (`main.tex`, line 167).
- **Printed formula**:
  $$\mathrm{Li}_s(z) = \sum_{n=0}^{\infty} \frac{z^n}{n^s}, \qquad s \in \mathbb{C}.$$
- **Note**: Standard polylogarithms sum over $n \ge 1$ rather than $n \ge 0$. At weight $s = 0$ (included in $s \in \mathbb{C}$, with $n^0 = 1$ for all $n \ge 0$ and no division by zero), starting the sum at $n = 0$ yields $\sum_{n=0}^{\infty} z^n = 1 + \mathrm{Li}_0(z)$, which has constant term $1$ instead of $0$ and therefore contradicts the Euler-derivative recursion $\theta_q \mathrm{Li}_1(q) = \mathrm{Li}_0(q)$ used in Section 3, Equation (3.2) (`main.tex`, line 185, starting from $\mathrm{Li}_1(q) = -\log(1 - q)$). For positive integer weights $s \ge 1$ (such as $s = 3$ and $s = 1$ in Equation (2.5)), the $n = 0$ denominator $0^s$ vanishes in $\mathbb{C}$. All subsequent formulas in `arXiv:2011.12759` implicitly use the standard $n \ge 1$ series.
- **Formal counterexamples (`Papers/arxiv_2011_12759/Errata.lean`)**:
  - `Papers.arxiv_2011_12759.zeroIndexedPolylogZero_ne_formalPolylog_zero`
  - `Papers.arxiv_2011_12759.zeroIndexedPolylogZero_ne_eulerTheta_li1`
  - `Papers.arxiv_2011_12759.tsum_zeroIndexedPolylogZero_ne_complex_polylog` (for every $z \in \mathbb{C}$ with $\lVert z \rVert < 1$, and at $z = 0$ in `zeroIndexedPolylogZero_tsum_ne_complex_polylog`)
- **Adjusted formulations**:
  - `Papers.arxiv_2011_12759.formalPolylog_one_indexed_repaired` (formal `PowerSeries.formalPolylog` indexed from $n = 1$) and `Papers.arxiv_2011_12759.complexPolylog_one_indexed_repaired` (`Complex.polylog` on $\lVert z \rVert < 1$).

## Source & Attribution

- **Title**: *Difference equation for the Gromov-Witten potential of the resolved conifold*
- **Author(s)**: Murad Alim
- **Copyright**: Copyright © 2023 Murad Alim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12759 (`arXiv:2011.12759`); DOI: https://doi.org/10.1016/j.geomphys.2022.104688; Journal of Geometry and Physics (Rank #204)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate identity, theorem, and corollary in `main.tex` (`arXiv:2011.12759`) is formalized in `namespace Papers.arxiv_2011_12759` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external `megatheorem`s, and zero unproved conjecture hypotheses (note that `\newtheorem{cor}[thm]{Corollary}` in `main.tex` numbers the compiled statements as **Theorem 1**, **Corollary 2**, and **Corollary 3**):

- **Section 2 (Gromov-Witten potentials, eqs. (2.1)–(2.6))**: Formal genus expansions $\sum_{g \ge 0} \lambda^{2g-2} F^g$ in `LaurentSeries` (`HahnSeries ℤ`), constant/non-constant map splittings $F = F_{\beta=0} + \tilde{F}$ in both univariate (`PowerSeries`) and multivariate (`MvPowerSeries`) settings, the Faber-Pandharipande universal higher-genus constant-map formula $F^g_{\beta=0}$ ($g \ge 2$, eq. (2.3)), and the non-constant-map Gromov-Witten potential $\tilde{F}(\lambda, t)$ of the resolved conifold $\mathcal{O}(-1) \oplus \mathcal{O}(-1) \to \mathbb{P}^1$ (eqs. (2.4)–(2.5), linked at genus $0$ to `AlgebraicGeometry.gopakumarVafaToGW`). As in Section 2 of the source paper, the formal Gromov-Witten potential expressions of Faber-Pandharipande and Gopakumar-Vafa are taken as the starting formal series definitions on `PowerSeries` / `MvPowerSeries` / `LaurentSeries` rather than constructed from moduli stacks of stable maps.
- **Section 3 (Difference equation and recursive differential equation, Theorem 1 & Corollary 2)**: Full Bernoulli generating-series and operator proof of **Theorem 1** (, eq. (3.1)), showing
  $$\tilde{F}(\lambda, t + \check{\lambda}) - 2\tilde{F}(\lambda, t) + \tilde{F}(\lambda, t - \check{\lambda}) = \left(\frac{1}{2\pi}\frac{\partial}{\partial t}\right)^2 \tilde{F}^0(t), \qquad \check{\lambda} = \frac{\lambda}{2\pi},$$
  over any commutative $\mathbb{Q}$-algebra $A$ equipped with $i \in A$ satisfying $i^2 = -1$ (and specialized to $\mathbb{C}$), together with **Corollary 2** (eq. (3.9)) extracting the $[\lambda^{2g}]$ recursive differential equation for all $g \ge 1$, uniqueness of the higher-genus potentials from $\tilde{F}^0$, and the complex-analytic counterpart on the upper half-plane $\mathrm{Im}(t) > 0$ using `Complex.polylog` and `deriv`.
- **Section 4 (Gopakumar-Vafa resummation, Corollary 3)**: All-genus (eq. (4.1)) and genus-zero Gopakumar-Vafa resummed potentials $\tilde{F}_{GV_0}(\lambda, t)$ on `MvPowerSeries σ (LaurentSeries A)` and `LaurentSeries (MvPowerSeries σ A)` (where independent coordinates index positive curve classes $\beta > 0$, matching $t^\circ = t \setminus \{t^\alpha\}$), the trigonometric reciprocal expansion of $(2\sin(s/2))^{-2}$ (eq. (4.3)), the $\beta \ne \alpha$ / $\beta = \alpha$ splitting (eq. (4.4)), and **Corollary 3** (eq. (4.2)) proved directly on the trigonometric resummation `gvGenusZeroResummed` (and on `gvResummed` when higher-genus GV invariants vanish) as well as on the genus-expanded potential `gvGenusZeroPotential` — over general $(A, \sigma)$, over $(\mathbb{C}, \mathbb{Z})$-valued invariants, and specialized to an ordered abelian group $H$ such as $H_2(X, \mathbb{Z})$ with $\alpha \in H$, $\alpha > 0$ — plus an explicit sharpness obstruction showing why identifying $q^{d\alpha} = (q^\alpha)^d$ on a single additive variable produces a nonzero $[\lambda^2 q^2]$ discrepancy $n^0_2$ (e.g. $n^0_2 = 609250$ on the quintic threefold).
- **Source Discrepancies (`## Formalization Notes`)**: Two minor typographical discrepancies in auxiliary equations of `main.tex` (a sign $-1/12$ vs. $+1/12$ in eq. (4.3) and lower index $n = 0$ vs. $n = 1$ in eq. (2.6), neither affecting the statements of Theorem 1, Corollary 2, or Corollary 3) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2011_12759/Errata.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2011_12759/`)

- `Papers/arxiv_2011_12759.lean`: Root umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2011_12759/Potential.lean`: Section 2 formal genus expansions, constant/non-constant map decomposition, Faber-Pandharipande constant-map terms, resolved conifold potentials, Fourier-mode transpose formulas, and formal differential/difference operators.
- `Papers/arxiv_2011_12759/DifferenceEquation.lean`: Section 3 proof of Theorem 1 (`conifold_difference_equation`, `conifold_difference_equation_complex`) and Corollary 2 (`conifold_recursive_differential_equation`, `conifoldGenusPotential_unique_of_recursion`, `conifold_analytic_recursive_differential_equation`).
- `Papers/arxiv_2011_12759/GopakumarVafa.lean`: Section 4 Gopakumar-Vafa resummation and proof of Corollary 3 (`gvGenusZeroResummed_difference_equation`, `gvGenusZeroResummed_difference_equation_int_complex`, `gvGenusZeroResummed_difference_equation_pos_cone`, `gvResummed_difference_equation_of_higher_genus_zero`, `gv_genus_zero_difference_equation`, `gv_genus_zero_recursive_pde`), plus the rank-1 additive-cone obstruction.
- `Papers/arxiv_2011_12759/Errata.lean`: Formal counterexamples and repairs for eq. (4.3) and eq. (2.6).

### Reusable `PaperLib` Prerequisites

- `PaperLib/RingTheory/PowerSeries/FormalPolylog.lean`: Integer-weight formal polylogarithms `PowerSeries.formalPolylog`, Euler derivative recursion $\theta(\mathrm{Li}_s) = \mathrm{Li}_{s-1}$, logarithmic/rational closed forms, and unit-disk convergence to `Complex.polylog` and `TauCeti.Polylog.polylog`.
- `PaperLib/RingTheory/PowerSeries/BernoulliSecondDiff.lean`: Bernoulli second-difference series `PowerSeries.bernoulliSecondDiffSeries`, $(e^W - 2 + e^{-W})\mathcal{I}_B(W) = 1$, identification $D_B(W) = \hat{A}(W)^2$, and sine-squared Laurent reciprocal `LaurentSeries.sinSqInvLaurent` with constant term $+1/12$.
- `PaperLib/RingTheory/LaurentSeries/ExponentialShift.lean`: Partial Euler derivations `MvPowerSeries.mvEulerTheta`, Laurent-power transpositions `LaurentSeries.laurentPowerTranspose` and `LaurentSeries.laurentMvPowerTranspose`, unit rescaling, and exponential shift operators `LaurentSeries.laurentPowerShift` and `LaurentSeries.laurentMvPowerShift`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2011_12759`) |
|:--- |:--- |
| Sec. 2, eq. (2.1) (lines 143–146) | `evenGenusLaurent`, `coeff_two_mul_sub_two_evenGenusLaurent` |
| Sec. 2, eq. (2.2) (lines 149–151) | `constMapPart_add_nonConstMapPart`, `mvConstMapPart_add_mvNonConstMapPart` |
| Sec. 2, eq. (2.3) (lines 153–156) | `constMapContribution`, `constMapContribution_of_two_le`, `constMapContribution_two` |
| Sec. 2, eq. (2.5) (lines 162–164) | `conifoldGenusPotential`, `conifoldPotential`, `coeff_conifoldGenusPotential_zero_eq_gopakumarVafaToGW` |
| Sec. 2, eq. (2.6) (lines 166–168) | `PowerSeries.formalPolylog` (with discrepancy note in `Errata.lean`) |
| Sec. 3, Theorem 1 , eq. (3.1) (lines 175–179) | `conifold_difference_equation`, `conifold_difference_equation_complex` |
| Sec. 3, Proof eqs. (3.2)–(3.8) (lines 182–214) | `conifoldGenusPotential_eq_eulerTheta`, `coeff_transpose_conifoldPotential_eq_bernoulli`, `rescaleUnit_exp_sub_two_add_neg_exp`, `exp_sub_two_add_neg_exp_mul_coeff_transpose_conifoldPotential`, `conifold_difference_equation_eq_neg_theta_sq` |
| Sec. 3, Corollary 2, eq. (3.9) (lines 216–224) | `conifold_recursive_differential_equation`, `conifold_recursive_differential_equation_complex`, `conifold_second_deriv_recursion`, `conifoldGenusPotential_unique_of_recursion`, `conifold_analytic_recursive_differential_equation` |
| Sec. 4, eq. (4.1) & display (lines 228–232) | `gvResummed`, `gvResummed_of_higher_genus_zero`, `gvGenusZeroResummed`, `laurentMvPowerTranspose_gvGenusZeroPotential` |
| Sec. 4, Corollary 3, eqs. (4.2)–(4.4) (lines 234–254) | `gvGenusZeroResummed_difference_equation`, `gvGenusZeroResummed_difference_equation_int_complex`, `gvGenusZeroResummed_difference_equation_pos_cone`, `gvResummed_difference_equation_of_higher_genus_zero`, `gv_genus_zero_difference_equation`, `gv_genus_zero_difference_equation_pos_cone`, `gvGenusZeroPotential_split`, `mvSymmSecondDiff_gvGenusZeroPotentialWithout_eq_zero`, `mvSymmSecondDiff_gvSingleClassPotential` |
