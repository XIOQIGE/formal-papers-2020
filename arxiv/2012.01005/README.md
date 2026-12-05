# The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws

Lean 4 formalization of Javier Rodríguez-Cuadrado and Jesús San Martín, *The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws* (`arXiv:2012.01005v1`, 2020-12-02), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Formalization Notes

All notes below refer to the compiled numbering of the LaTeX source of `arXiv:2012.01005v1` (`arXiv:2012.01005`, `2020-12-02`, `paper.tex` and its `\input`ed section files). Every item is accompanied by a compiling Lean counterexample on genuine physical trusses (`IsPhysicalTruss T`) in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) under standard Lean axioms and an amended theorem in the main modules.

### 1. Vertical finite displacement formulas at `a = 16` (`vertical.tex`, Eqs. (24)–(27))

- **Source (`arXiv:2012.01005v1`)**: `vertical.tex`, lines 139–156, Eqs. (24)–(27).
- **Note**: Earlier in Eq. (16b) (`vertical.tex`, line 61), substituting `a = 16` into $\frac{20 c^2 L^3}{3 E I a}$ yields the first term $\frac{5 c^2 L^3 P}{12 E I}$. In Eqs. (24)–(27), an extraneous factor of `a` remains in the denominator, printing $\frac{5 c^2 L^3 P}{12 E I a}$.
- **Counterexample**: `erratum_eq28_to_31_printed_false` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) exhibits physical `a = 16, P = 1` trusses across all four subcases `(u, v) ∈ {3, 4}^2` where `verticalDisplacement T 1` disagrees with the literal printed right-hand side of Eqs. (24)–(27).
- **Amended theorems**: `verticalDisplacement_eq_of_eq_ne_ne`, `verticalDisplacement_eq_of_eq_ne_eq`, `verticalDisplacement_eq_of_eq_eq_ne`, and `verticalDisplacement_eq_of_eq_eq_eq` in [`Vertical.lean`](Papers/arxiv_2012_01005/Vertical.lean).

### 2. Horizontal bending term at `a = 8` (`horizontal.tex`, Eq. (37b))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, line 66, Eq. (37b).
- **Note**: In Eq. (37b), the geometric sum $\sum_{i=1}^P (a/16)^i$ at $a = 8$ has ratio $1/2$, giving numerator $1 - (1/2)^P$, whereas Eq. (37b) prints $1 - 1/16^P$; additionally, the final term prints $-\frac{1}{2^{P+2}} C_{P,1}(\sigma(z^*(w)))$ instead of $+\frac{1}{2^{P+2}} C_{P,1}(\sigma(z^*(w)))$. Both typos are absent from Eqs. (47)–(50).
- **Counterexample**: `erratum_eq43b_printed_false` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) exhibits a physical `P = 1, a = 8` truss at `w = 1` where `horizontalBendingTerm T 1` disagrees with printed Eq. (37b).
- **Formalized statement**: `horizontalBendingTerm_eq_of_eq_eight` in [`Horizontal.lean`](Papers/arxiv_2012_01005/Horizontal.lean).

### 3. Horizontal axial term at `u = 4` (`horizontal.tex`, Eq. (40b))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, line 91, Eq. (40b).
- **Note**: Evaluating $\sum_{i=1}^P (2\rho_i(\sigma(z^*(w))) - 1) (u/4)^i$ at $u = 4$ yields $2 C_{P,1}(\sigma(z^*(w))) - P$; Eq. (40b) omits the $- P$ term (restored as $-\frac{P}{4 E A}$ in Eqs. (45), (49), (50), (53), and (54), and with the opposite `+` sign $+\frac{P}{4 E A}$ in Eq. (46); see Note 4).
- **Counterexample**: `erratum_eq46b_printed_false` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) exhibits a physical `P = 1, u = 4` truss at `w = 1` where `horizontalAxialTerm T 1` disagrees with printed Eq. (40b).
- **Formalized statement**: `horizontalAxialTerm_eq_of_eq` in [`Horizontal.lean`](Papers/arxiv_2012_01005/Horizontal.lean).

### 4. Sign discrepancies in finite total horizontal displacements (`horizontal.tex`, Eqs. (43), (45)–(48), (50)–(51), (54))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, lines 120–217.
- **Note**: Combining Eqs. (37a)–(37c), Eqs. (40a)–(40b), and Eqs. (42a)–(42b) yields:
  - In Eq. (46) (`a ∉ {8, 16}, u = 4, v = 4`), the axial linear term is $-\frac{P}{4 E A}$ (matching Eqs. (45), (49), (50), (53), (54)), whereas Eq. (46) prints $+\frac{P}{4 E A}$.
  - In Eqs. (43), (45), (47), and (51) (`v ≠ 4`), the shear $C_{P, v/4}$ term has negative sign $-\frac{2}{G A^* v} C_{P, v/4}(\sigma(z^*(w)))$ (matching Eq. (42a)), whereas these four equations print `+`.
  - In Eqs. (48), (50), and (54) (`v = 4`), the shear $C_{P, 1}$ term has negative sign $-\frac{1}{2 G A^*} C_{P, 1}(\sigma(z^*(w)))$ (matching Eq. (42b)), whereas these three equations print `+`.
- **Counterexamples**: `erratum_eq49_51_52_printed_false`, `erratum_eq53_54_56_printed_false`, and `erratum_eq57_60_printed_false` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) on physical `P = 2` trusses at `w = 2`.
- **Amended theorems**: `horizontalDisplacement_eq_of_ne_of_ne_of_ne`, `horizontalDisplacement_eq_of_ne_of_eq_of_ne`, `horizontalDisplacement_eq_of_ne_of_eq_of_eq`, `horizontalDisplacement_eq_of_eq_eight_of_ne_of_ne`, `horizontalDisplacement_eq_of_eq_eight_of_ne_of_eq`, `horizontalDisplacement_eq_of_eq_eight_of_eq_of_eq`, `horizontalDisplacement_eq_of_eq_sixteen_of_ne_of_ne`, and `horizontalDisplacement_eq_of_eq_sixteen_of_eq_of_eq` in [`Horizontal.lean`](Papers/arxiv_2012_01005/Horizontal.lean).

### 5. Boundary convergence at `w = 1` in Cancellation Case 2 (`horizontal.tex`, Eq. (56b))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, line 242, Eq. (56b).
- **Note**: Eq. (56b) states that under $a = 4 u$ and $A = \frac{6 I}{5 L^2}$, $H\delta_{P \to \infty, w}^R$ diverges whenever $a \ge 16$ or $v \ge 4$. At the boundary $a = 16$ with $1 < v < 4$, fixed node $w = 1$ (where $z_P^*(1) = 0$) satisfies $C_{P, 1}(0) = C_{P, 2}(0) = 0$, so the diverging $2^{-P} C_{P, 2}$ and linear-in-$P$ terms vanish/cancel and `horizontalDisplacement (T.withLevels P) 1` converges to $\frac{2 c s L}{G A^* (4 - v)} - \frac{c s L^3}{2 E I}$. Along generic points such as `rightDyadicNodeIndex (1 / 3) P`, divergence holds for all $a \ge 16$, and an admissible diverging sequence exists across the entire regime $a \ge 16 \lor v \ge 4$.
- **Counterexample**: `erratum_eq62b_fixed_w_one_converges` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen`, `not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen`, and `exists_not_convergent_horizontalDisplacement_cancel_au_of_ge` in [`HorizontalInfinite.lean`](Papers/arxiv_2012_01005/HorizontalInfinite.lean).

### 6. Root cancellation at `w = 2` in Cancellation Case 3 (`horizontal.tex`, Eq. (57c))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, line 257, Eq. (57c).
- **Note**: Eq. (57c) states that under $u = v$ and $E A u = G A^* v$, $H\delta_{P \to \infty, w}^R$ diverges whenever $a \ge 16$. While divergence holds along $w_P = 1$ and along `rightDyadicNodeIndex (1 / 3) P` for every $a \ge 16$, at fixed node $w = 2$ and the quadratic root $a = 26 + 2\sqrt{105} > 16$ (so $4(a/16)^2 - 13(a/16) + 4 = 0$), the two leading exponential terms in $H\delta_{P, 2}^R$ cancel and the sequence converges.
- **Counterexample**: `erratum_eq63c_fixed_w_two_root_converges` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `tendsto_horizontalDisplacement_cancel_uv_at_two_root`, `not_convergent_horizontalDisplacement_cancel_uv_at_one_of_ge_sixteen`, and `not_convergent_horizontalDisplacement_cancel_uv_third_of_ge_sixteen` in [`HorizontalAsymptotics.lean`](Papers/arxiv_2012_01005/HorizontalAsymptotics.lean).

### 7. Accidental cancellation at `w = 1` and Case 3 exception in general divergence (`horizontal.tex`, Eq. (58b))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, line 272, Eq. (58b).
- **Note**: Eq. (58b) asserts divergence whenever $a \ge 16$, $u \ge 4$, and/or $v \ge 4$ outside the cancellation regimes. Even when none of Cancellation Cases 1–3 hold (for example $a = 32, u = 8, A = 2 I / L^2, v = 2$), at fixed node $w_P = 1$ the leading $2^P$ exponential growth coefficients cancel ($\frac{5}{24} - \frac{1}{12} - \frac{1}{8} = 0$) and `horizontalDisplacement (T.withLevels P) 1` converges to a finite limit as $P \to \infty$, while other admissible sequences such as `rightDyadicNodeIndex (1 / 3) P` diverge. Moreover, when $1 < a < 16$ and $u \ge 4 \lor v \ge 4$, divergence holds under $\neg (u = v \land E A u = G A^* v)$ because Cancellation Case 3 cancels the axial and shear series identically and converges across $1 < a < 16$.
- **Counterexample**: `erratum_eq64b_fixed_w_one_no_cancel_converges` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `not_convergent_horizontalDisplacement_at_one_of_no_cancel_ge`, `exists_not_convergent_horizontalDisplacement_of_ge_sixteen`, and `exists_not_convergent_horizontalDisplacement_of_no_cancel_ge` in [`HorizontalAsymptotics.lean`](Papers/arxiv_2012_01005/HorizontalAsymptotics.lean).

### 8. Midpoint `x = 1/2` limit vs direct evaluation (`horizontal.tex`, Section 4.3 / Eq. (61))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, lines 294–311, Eq. (61) and Section 4.3.
- **Note**: For any end-node index sequence $w_P$ with $z_P^*(w_P) = (w_P - 1)/(2^P - 1) \to 1/2$, because $2^P - 1$ is odd and $\sigma(y) \le 1/2$ with equality only at $y = 1/2$, $\sigma(z_P^*(w_P))$ approaches $1/2$ strictly from below. Hence $C_{P, t}(\sigma(z_P^*(w_P))) \to \frac{t^2}{1 - t}$ rather than $C_t(1/2) = t$, so the rescaled displacement limit corresponds to the left endpoint $t$ of the central plateau $[t, 1 - t]$ of $f_{1-2t}$ rather than $1 - t$ (whereas applying $f_{1-2t}$ after rescaling still recovers $\sigma(1/2) = 1/2$).
- **Counterexample**: `erratum_midpoint_left_limit_vs_direct_eval` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_at_half`, `tendsto_betaCantorFn_dyadicPowerSeriesPartial_sawtooth_rightDyadic`, and `not_tendsto_dyadicPowerSeriesPartial_sawtooth_at_half` in [`Model.lean`](Papers/arxiv_2012_01005/Model.lean), and `tendsto_horizontalDisplacement_betaCantor_at_half` in [`CantorIterations.lean`](Papers/arxiv_2012_01005/CantorIterations.lean).

### 9. Non-invertibility of `betaCantorRightInverse` in the supercritical regime `8 < a < 16` (`horizontal.tex`, Eqs. (60)–(61))

- **Source (`arXiv:2012.01005v1`)**: `horizontal.tex`, lines 289–311, Eqs. (60)–(61).
- **Note**: Section 4.3 interprets $\frac{1 - t}{t} C_t(\sigma(z^*(w)))$ as the inverse $f_\beta^{-1}$ of the $\beta$-Cantor staircase $f_\beta$ across the convergent horizontal displacement formulas Eqs. (56a), (57a), (57b), and (58a). However, $\beta = 1 - 2t$ lies in $(0, 1)$ only when $0 < t < 1/2$ (i.e. $1 < a < 8$, $1 < u < 2$, $1 < v < 2$). In the supercritical parameter range $8 < a < 16$ ($\beta = 1 - a/8 < 0$, $t = a/16 \in (1/2, 1)$), `betaCantorRightInverse t = ((1 - t) / t) * C_t` still appears in `horizontalDisplacementInf` (`horizontalDisplacementInf_eq_rightInverse_combination`) but fails to be injective on $[0, 1]$, so no left inverse exists on $[0, 1]$. For instance, at $a = 8(\sqrt{5} - 1) \in (8, 16)$ ($t = (\sqrt{5} - 1)/2$ solving $t^2 + t = 1$), `betaCantorRightInverse (a / 16)` assigns the same value at $1/2$ and $3/8$ ($t = t^2 + t^3$).
- **Counterexample**: `erratum_supercritical_betaCantor_not_invertible` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `betaCantorFn_leftInverse_on_Icc`, `horizontalDisplacementInf_eq_betaCantor_combination` ($1 < a < 8, 1 < u < 2, 1 < v < 2$), and `horizontalDisplacementInf_eq_rightInverse_combination` ($1 < a < 16, 1 < u < 4, 1 < v < 4$) in [`CantorIterations.lean`](Papers/arxiv_2012_01005/CantorIterations.lean).

### 10. Regime separation for geometric fractal dimensions (`dimension.tex`, Eqs. (62)–(65))

- **Source (`arXiv:2012.01005v1`)**: `dimension.tex`, lines 3–26, Eqs. (62)–(65).
- **Note**: While the algebraic identity $D_\Psi(a) + 1 / D_C(a/16) = 2$ holds for every $a > 0$ with $a \ne 16$, the geometric dimension identifications hold on complementary parameter intervals:
  1. For $1 < a < 8$, $\Psi_{a/16}$ is globally Lipschitz, so $\dim_{\mathrm{B}}(\Gamma_{a/16}) = 1 \ne D_\Psi(a)$ (with $D_\Psi(a) < 0$ for $1 < a < 4$, e.g. $D_\Psi(2) = -1$), while $\beta = 1 - a/8 \in (0, 1)$ and $\dim_{\mathrm{H}}(\Omega_\beta) = \dim_{\mathrm{B}}(\Omega_\beta) = D_C(a/16) \in (0, 1)$.
  2. For $8 < a < 16$ (including the paper's plotted parameters $a = 9$), $\dim_{\mathrm{B}}(\Gamma_{a/16}) = D_\Psi(a) \in (1, 2)$, whereas $\beta = 1 - a/8 < 0$ and $D_C(a/16) > 1$ (exceeding the ambient dimension $1$ of $\mathbb{R}$).
  3. At $a = 8$ ($\beta = 0$), $\Omega_0 = [0, 1]$ and all geometric and analytic dimensions equal $1$.
- **Counterexample**: `erratum_dimension_regime_split` in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean).
- **Amended theorems**: `takagi_add_inv_horizontalAnalyticDim_eq_two`, `takagiAnalyticDim_eq_boxDim_iff`, `dim_trussBetaCantorSet`, `geometric_dim_duality_summary`, and `truss_geometric_dim_duality` in [`Dimension.lean`](Papers/arxiv_2012_01005/Dimension.lean).

## Source & Attribution

- **Title**: *The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws*
- **Author(s)**: Javier Rodríguez-Cuadrado, Jesús San Martín
- **Copyright**: Copyright © 2020 Javier Rodríguez-Cuadrado, Jesús San Martín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01005 (`arXiv:2012.01005` / `arXiv:2012.01005v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Exact formalized version**: `arXiv:2012.01005v1` (`arXiv:2012.01005`, 2020-12-02; `paper.tex` and its `\input`ed sections; the un-`\input`ed duplicate directory `Submission arXiv/` is excluded).
- **Axioms**: Every theorem in `Papers/arxiv_2012_01005/` and its supporting domain modules compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Figures**: All geometric relations and load diagrams encoded by Figs. 2–4 and 6 are constructed directly from 2D Euclidean coordinates in `Model.lean`, `Vertical.lean`, and `Horizontal.lean`, while the numerical parameter plots for $a = 9, u = 3, v = 3$ (Figs. 5 and 7–9) are verified analytically in `Vertical.lean`, `HorizontalAsymptotics.lean`, `CantorIterations.lean`, and `Dimension.lean` (Fig. 1 illustrates a *Dracaena draco* tree).
- **Statement discrepancies**: Ten formula typos, sign discrepancies, and regime-boundary omissions in the source preprint are amended in the main modules and witnessed by compiling counterexamples on physical binary tree trusses (`IsPhysicalTruss T`) in [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean); see `## Formalization Notes`.

## Source-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 2 (`modelo.tex`, Eqs. (1)–(8), Figs. 2–3) | Binary tree truss `BinaryTreeTruss`, 2D node geometry, PVW, real stresses, node coordinates $z(w), z^*(w)$, diagonal limit bridges | [`Model.lean`](Papers/arxiv_2012_01005/Model.lean) |
| Section 3 (`vertical.tex`, Eqs. (9)–(29), Figs. 4–5) | Vertical virtual load system, 8 finite `(a, u, v)` formulas, infinite-level limit $\Psi_{a/16}$, collapse for $u \ge 4$ or $v \ge 4$ | [`Vertical.lean`](Papers/arxiv_2012_01005/Vertical.lean) |
| Section 4.1 (`horizontal.tex`, Eqs. (30)–(54), Fig. 6) | Horizontal virtual load system, finite bending/axial/shear formulas, 12 finite `(a, u, v)` total displacement branches | [`Horizontal.lean`](Papers/arxiv_2012_01005/Horizontal.lean) |
| Section 4.2 (`horizontal.tex`, Eqs. (55)–(56b)) | Signed-dyadic summation identity, Cancellation Cases 1–2 (`a = 2v` degeneracy and `a = 4u, A = 6 I / (5 L^2)` limit/divergence) | [`HorizontalInfinite.lean`](Papers/arxiv_2012_01005/HorizontalInfinite.lean) |
| Section 4.2 (`horizontal.tex`, Eqs. (57a)–(59)) | Cancellation Case 3 (`u = v, E A u = G A^* v`) and general non-cancelling limit `horizontalDisplacementInf` / divergence | [`HorizontalAsymptotics.lean`](Papers/arxiv_2012_01005/HorizontalAsymptotics.lean) |
| Section 4.3 (`horizontal.tex`, Eqs. (60)–(61), Fig. 7) & Section 5 (`iteraciones.tex`, Figs. 8–9) | $\beta$-Cantor staircase `Real.betaCantorFn` ($f_\beta$) and right-inverse relation, midpoint left-limit behavior, sublevel-$i$ iterations | [`CantorIterations.lean`](Papers/arxiv_2012_01005/CantorIterations.lean) |
| Section 6 (`dimension.tex`, Eqs. (62)–(65)) | Analytic dimensions $D_\Psi, D_f, D_C$, duality $D_\Psi + 1/D_C = 2$, exact box-counting & Hausdorff dimensions of $\Gamma_{a/16}$ and $\Omega_{1 - a/8}$ | [`Dimension.lean`](Papers/arxiv_2012_01005/Dimension.lean) |
| Eqs. (24)–(27), (37b), (40b), (43), (45)–(48), (50)–(51), (54), (56b), (57c), (58b), (60)–(65) | Compiling counterexamples for source statement discrepancies | [`Errata.lean`](Papers/arxiv_2012_01005/Errata.lean) |
| Umbrella export | Root module re-exporting all paper modules | [`../arxiv_2012_01005.lean`](Papers/arxiv_2012_01005/) |

## Reusable Domain Modules

General mathematical theory independent of the truss application was factored into reusable modules under `PaperLib/Analysis/SpecialFunctions/`:

- `PaperLib.Analysis.SpecialFunctions.ExponentialTakagi.Basic` and `PaperLib.Analysis.SpecialFunctions.ExponentialTakagi.Dimension`: nearest-natural distance `Real.distToNat`, exponential Takagi functions `Real.expTakagi` ($\Psi_r$), functional equation, dyadic midpoint identities, Lipschitz/Hölder regularity, and exact unit-interval graph dimensions.
- `PaperLib.Analysis.SpecialFunctions.BetaCantor.Basic` and `PaperLib.Analysis.SpecialFunctions.BetaCantor.Dimension`: dyadic digits `Real.dyadicDigit`, dyadic power series `Real.dyadicPowerSeries` ($C_t$), middle-$\beta$ Cantor set `Real.betaCantorSet` ($\Omega_\beta$), staircase function `Real.betaCantorFn` ($f_\beta$), right-inverse identity, similarity CIFS realization, and exact Hausdorff/box-counting dimensions.
