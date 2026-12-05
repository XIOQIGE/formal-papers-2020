# On Some Fejér-Type Trigonometric Sums (`arXiv:2012.01423v1`)

Lean 4 formalization of R. B. Paris, *On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`, 2020-12-02; `FejerSums.tex`).

All declarations live strictly in `namespace Papers.arxiv_2012_01423` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems. In particular, Alzer's conjecture $S_n^{(4)}(x) > 0$ for all $n \ge 1$ and $x \in (0, \pi)$ (`fejerSinSinSum_pos`, eq. (1.4)), together with sharpness of the lower bound $0$ (`fejerSinSinSum_pos_sharp`), is proved unconditionally by completing the $m$-step Archimedean overlap induction of Section 4.

## Source & Attribution

- **Title**: *On some F\'ejer-type trigonometric sums*
- **Author(s)**: R. B. Paris
- **Copyright**: Copyright © 2020 R. B. Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01423 (`arXiv:2012.01423`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The formalization covers Sections 1–5 of `FejerSums.tex` (`arXiv:2012.01423v1`, compiled lines 1–632 up to `\end{document}`), including:

- the classical Fejér sine and cosine partial sums $s_n(x)$, $c_n(x)$ and the four composed sums $S_n^{(1)}(x), \dots, S_n^{(4)}(x)$ (`Defs.lean`);
- Section 1–2 properties of $s_n$ (`BasicSums.lean`, `SineGibbs.lean`, `SineMinimums.lean`) and $c_n$ (`CosineDigamma.lean`), including Fejér–Jackson positivity, W. H. Young's lower bound, sawtooth/Gibbs convergence, uniform $|s_n(x)| < 2$, minimum $\sqrt{3}/4$, crossing parameter $\lambda \in (0.207684, 0.207686)$, and digamma evaluations/asymptotics;
- Section 3 analyses of $S_n^{(1)}, S_n^{(2)}, S_n^{(3)}$ (`CosineInnerSums.lean`, `SumsOneToThree.lean`), including lower bounds, second-derivative extremality classification at $x = \frac{1}{2}\pi$ and $\frac{1}{2}\pi \pm \frac{\pi}{2n+2}$, unbounded central spikes, exact digamma formulas, and Jacobi–Anger Bessel explanations for spikes at $\frac{2}{3}\pi$, $\frac{2}{5}\pi$, $\frac{4}{5}\pi$, and $\frac{2a}{7}\pi$ ($a = 1, 2, 3$);
- Section 4 positivity of $S_n^{(4)}(x)$ (`JacobiAnger.lean`, `BesselBounds.lean`, `TailBounds.lean`, `TailRoots.lean`, `SinSinPositivity.lean`), including unit-argument Bessel bounds and Stirling asymptotics, tail majorant $B_m$ and geometric bound $\mathcal{H}_m$ (Lemma 1), endpoint roots $x_m^-, x_m^+$ with general overlap inequalities (Lemma 3 and Figure 4's overlap schematic) and Table 1 enclosures ($m = 1, 2, 10$), Lemma 2 ($F_1(n; x) > 0$), the complete $m$-step induction yielding Alzer's conjecture $S_n^{(4)}(x) > 0$ on $(0, \pi)$, and endpoint sharpness;
- Section 5 quantification of the Gibbs jump near $x = \frac{2}{3}\pi$, endpoint derivatives, and fifth-order Taylor expansions of $S_n^{(4)}(x)$ near $0$ and $\pi$.

All special functions reuse canonical shared declarations: `Real.besselJ` / `Complex.besselJ` (`PaperLib.Analysis.RadonTransform.BesselZero`, `Mathlib.Analysis.SpecialFunctions.Bessel`), Jacobi–Anger generating series `Complex.hasSum_besselJ_mul_zpow` (`PaperLib.Analysis.SpecialFunctions.Bessel`), `Real.digamma` / `Complex.digamma` / Stirling and sectorial asymptotics (`TauCeti.Analysis.SpecialFunctions.Gamma.*`), `Real.eulerMascheroniConstant` and `harmonic` (`Mathlib.NumberTheory.Harmonic.*`), and `Real.sineIntegral` (`PaperLib.Analysis.SpecialFunctions.SineIntegral`). Figures 1–3 of the source are curve visualizations of the formalized functions.

Five verified statement/proof discrepancies in `FejerSums.tex` are formally witnessed and repaired; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`../arxiv_2012_01423.lean`](Papers/arxiv_2012_01423/) | Root re-export of all 12 submodules in `Papers.arxiv_2012_01423`. |
| [`Defs.lean`](Papers/arxiv_2012_01423/Defs.lean) | Core definitions of $s_n, c_n, S_n^{(1)}\text{--}S_n^{(4)}$, periodicity, parity, symmetries, special values, and derivatives (eqs. (1.1)–(1.3), (2.1), (2.5), (2.6), (2.8), (5.2)). |
| [`JacobiAnger.lean`](Papers/arxiv_2012_01423/JacobiAnger.lean) | Complex and real Jacobi–Anger expansions (eq. (1.5)), Bessel series for $S_n^{(1)}, S_n^{(3)}, S_n^{(4)}$ (eqs. (3.7), (4.1)), and §5 fifth-order endpoint Taylor formulas. |
| [`BesselBounds.lean`](Papers/arxiv_2012_01423/BesselBounds.lean) | Unit-argument positivity, Gamma bounds, monotonicity, Stirling asymptotic (§3.3), tight decimal bounds for $J_1(1), \dots, J_9(1)$, and decimated alternating Bessel series. |
| [`TailBounds.lean`](Papers/arxiv_2012_01423/TailBounds.lean) | Tail bound $B_m$ (eq. (4.3)), closed form $2\sinh\frac{1}{2} - \sum$, majorant $\mathcal{H}_m$, Lemma 1 (eqs. (4.6)–(4.7)), asymptotic eq. (4.5), odd-tail bound, and enclosures for $B_1, B_2, B_{10}$. |
| [`TailRoots.lean`](Papers/arxiv_2012_01423/TailRoots.lean) | Endpoint roots $x_m^-, x_m^+$, superlevel characterization, monotonicity, asymptotics, Lemma 3 root-overlap inequalities (eq. (4.11), Fig. 4), Lemma 3 proof note, and Table 1 enclosures ($m = 1, 2, 10$). |
| [`BasicSums.lean`](Papers/arxiv_2012_01423/BasicSums.lean) | Alternating Maclaurin polynomial bounds for $\sin, \cos, \mathrm{Si}$, Dirichlet-kernel derivative identity, and the Fejér–Jackson theorem $s_n(x) > 0$ on $(0, \pi)$ (eq. (1.1)). |
| [`SineGibbs.lean`](Papers/arxiv_2012_01423/SineGibbs.lean) | Integration-by-parts Dirichlet remainder, sawtooth convergence, Gibbs scaling limit $\mathrm{Si}(\pi)$, uniform bound $|s_n(x)| < 2$ (eq. (2.2)), and odd-multiple positivity (eq. (2.3)). |
| [`SineMinimums.lean`](Papers/arxiv_2012_01423/SineMinimums.lean) | Minimum $\sqrt{3}/4$ on $[\pi/3, 2\pi/3]$ (eq. (2.4)), crossing root $\lambda \in (0.207684, 0.207686)$, dominance of $s_2$ on $(0, \pi\lambda) \cup (2\pi/3, \pi)$ (eq. (2.5)), and $[\pi/5, 2\pi/3]$ lower bound. |
| [`CosineDigamma.lean`](Papers/arxiv_2012_01423/CosineDigamma.lean) | Digamma–harmonic identity (eq. (2.7)), asymptotics of $\sigma_n, c_n(\pi), c_n(2\pi/3)$ (eqs. (2.10)–(2.12)), boundedness off $2\pi\mathbb{Z}$, and W. H. Young's inequality (eqs. (1.2), (2.9) + repair). |
| [`CosineInnerSums.lean`](Papers/arxiv_2012_01423/CosineInnerSums.lean) | Section 3.1 analysis of $S_n^{(1)}$: lower bound (eq. (3.1)), critical points at $\frac{1}{2}\pi \pm \frac{\pi}{2n+2}$, second-derivative local extremum transition at $n = 12$ and global jump past $n = 18$, digamma formulas, and unbounded spike growth. |
| [`SumsOneToThree.lean`](Papers/arxiv_2012_01423/SumsOneToThree.lean) | Sections 3.2–3.3 analyses of $S_n^{(2)}$ and $S_n^{(3)}$: bounds (eqs. (3.3), (3.5) + repair), central spike of $S_n^{(2)}$, digamma and Bessel–trig formulas for $S_n^{(3)}$ at $\pi, \frac{2}{3}\pi, \frac{2}{5}\pi, \frac{4}{5}\pi, \frac{2a}{7}\pi$, and §3.3 numerical discrepancy note. |
| [`SinSinPositivity.lean`](Papers/arxiv_2012_01423/SinSinPositivity.lean) | Section 4 decomposition $S_n^{(4)} = 2(F_m + T_m)$ (eqs. (4.2), (4.4)), Lemma 2 + repair, stepwise positivity (eqs. (4.9)–(4.10)), unconditional proof & sharpness of Alzer's conjecture (eq. (1.4)), and §5 Gibbs jump (eq. (5.1)). |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all 13 modules in `Papers.arxiv_2012_01423`.

## Formalization Notes

Statement and proof discrepancies identified while formalizing R. B. Paris, *On some F\'ejer-type trigonometric sums* (`FejerSums.tex`, `arXiv:2012.01423v1`). Each entry cites the compiled TeX line in `FejerSums.tex` and ships a corresponding disproof or comparison theorem together with a sharp repair in `namespace Papers.arxiv_2012_01423` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Boundary equality in eq. `(2.9)` for $c_n(x)$ (`FejerSums.tex:193`)**:
   - **Source statement**: Section 2.2 states $-1 < c_n(x) \le \sigma_n$ for all $x > 0$ (and implicitly $n \ge 1$).
   - **Discrepancy**: At $n = 1$ and $x = \pi$, $c_1(\pi) = \cos \pi = -1$.
   - **Witness & repair (`CosineDigamma.lean`)**: `Papers.arxiv_2012_01423.fejerCosineSum_one_pi`, `Papers.arxiv_2012_01423.not_neg_one_lt_fejerCosineSum_one_pi`, and `Papers.arxiv_2012_01423.not_forall_neg_one_lt_fejerCosineSum_of_pos`. The sharp lower bound holds non-strictly for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$ (`Papers.arxiv_2012_01423.neg_one_le_fejerCosineSum`), strictly for all $n \ge 2$ and $x \in \mathbb{R}$ (`Papers.arxiv_2012_01423.neg_one_lt_fejerCosineSum_of_ge_two`), and strictly for $n \ge 1$ on $(0, \pi)$ (`Papers.arxiv_2012_01423.neg_one_lt_fejerCosineSum`, matching eq. `(1.2)` at `FejerSums.tex:80`).

2. **Boundary equality in eqs. `(3.3)` and `(3.5)` for $S_n^{(2)}(x)$ (`FejerSums.tex:288, 308`)**:
   - **Source statement**: Section 3.2 states the strict lower bound $S_n^{(2)}(x) > \sigma_n \cos(1)$ for $0 \le x \le \pi$.
   - **Discrepancy**: At $n = 1$ and $x = \frac{1}{2}\pi$, $S_1^{(2)}(\frac{1}{2}\pi) = \cos(\sin(\frac{1}{2}\pi)) = \cos 1 = \sigma_1 \cos 1$.
   - **Witness & repair (`SumsOneToThree.lean`)**: `Papers.arxiv_2012_01423.fejerCosSinSum_one_pi_div_two` and `Papers.arxiv_2012_01423.not_forall_harmonic_mul_cos_one_lt_fejerCosSinSum`. The sharp bound holds non-strictly for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$ (`Papers.arxiv_2012_01423.harmonic_mul_cos_one_le_fejerCosSinSum`) and strictly for all $n \ge 2$ and $x \in \mathbb{R}$ (`Papers.arxiv_2012_01423.harmonic_mul_cos_one_lt_fejerCosSinSum_of_ge_two`).

3. **Numerical coefficient of $\sigma_n$ in $S_n^{(3)}(\frac{2}{3}\pi)$ (`FejerSums.tex:348`)**:
   - **Source statement**: Section 3.3 evaluates $-2\{J_3(1) - J_9(1) + J_{15}(1) - \cdots\}$ as approximately $-0.0386302$.
   - **Discrepancy**: The value $-0.0386302$ approximates $-2 \sum_{j=0}^\infty (-1)^j J_{2j+3}(1) \in (-0.0386303, -0.0386301)$ (missing the index step of $6$), whereas the period-$6$ series $-2 \sum_{j=0}^\infty (-1)^j J_{6j+3}(1)$ equals $\frac{1}{3}(\sin 1 - 2\sin\frac{1}{2}) \approx -0.0391267$, matching line 329.
   - **Witness & repair (`BesselBounds.lean`, `SumsOneToThree.lean`)**: `Papers.arxiv_2012_01423.two_mul_tsum_alternating_besselJ_six_add_three_eq`, `Papers.arxiv_2012_01423.two_mul_tsum_alternating_besselJ_six_add_three_bounds`, `Papers.arxiv_2012_01423.two_mul_tsum_alternating_besselJ_two_add_three_bounds`, and `Papers.arxiv_2012_01423.neg_two_mul_tsum_alternating_besselJ_six_add_three_lt_two_add_three`.

4. **Reversed inequality sign in the proof of Lemma 2 (`FejerSums.tex:434`)**:
   - **Source statement**: On $[\frac{1}{3}\pi, \frac{2}{3}\pi]$, the proof of Lemma 2 displays $F_1(n; x) < \frac{\sqrt{3}}{4} J_1(1) - \xi J_3(1) \doteq 0.151421$.
   - **Discrepancy**: Since $s_n(x) \ge \frac{\sqrt{3}}{4}$ and $s_n(3x) > -\xi = -2$, the right-hand side is a lower bound, not an upper bound (for instance at $n = 2, x = \frac{2}{3}\pi$, $F_1(2; \frac{2}{3}\pi) = \frac{\sqrt{3}}{4} J_1(1) > \frac{\sqrt{3}}{4} J_1(1) - 2 J_3(1)$).
   - **Witness & repair (`SinSinPositivity.lean`)**: `Papers.arxiv_2012_01423.not_forall_fejerSinSinPart_one_lt` refutes the printed upper bound, while `Papers.arxiv_2012_01423.fejerSinSinPart_one_gt_of_mem_Icc` establishes the sharp lower bound and `Papers.arxiv_2012_01423.fejerSinSinPart_one_pos` proves Lemma 2 unconditionally.

5. **Reversed inequality in the $\hat{x}_m^+$ reflection bound in the proof of Lemma 3 (`FejerSums.tex:515–518`)**:
   - **Source statement**: Using $\sin \hat{x}_m^+ (1 - \cos \hat{x}_m^+) = B_m / J_1(1)$ for $\hat{x}_m^+ = \pi - x_m^+ \in (0, \frac{1}{3}\pi)$, the proof writes $\frac{B_m}{J_1(1)} < \sin \hat{x}_m^+ < \frac{2 B_m}{J_1(1)}$ and deduces $x_{m-1}^+ > \frac{2m\pi}{2m+1}$ from $\arcsin(2B_{m-1}/J_1(1)) < \frac{\pi}{2m+1}$.
   - **Discrepancy**: Because $0 < \hat{x}_m^+ < \frac{1}{3}\pi$ implies $\frac{1}{2} < \cos \hat{x}_m^+ < 1$, we have $0 < 1 - \cos \hat{x}_m^+ < \frac{1}{2}$, so $\sin \hat{x}_m^+ = \frac{B_m / J_1(1)}{1 - \cos \hat{x}_m^+} > \frac{2 B_m}{J_1(1)}$ for every $m \in \mathbb{N}$ (the opposite direction of the printed upper bound).
   - **Witness & repair (`TailRoots.lean`)**: `Papers.arxiv_2012_01423.two_mul_fejerTailBound_div_lt_sin_pi_sub_fejerUpperRoot` proves the true lower bound $\frac{2 B_m}{J_1(1)} < \sin(\pi - x_m^+)$. Lemma 3 itself (`FejerSums.tex:501–504`, eq. `(4.11)`) remains true for every $m \ge 2$ (`Papers.arxiv_2012_01423.div_lt_fejerUpperRoot_pred_and_lt`), proved directly from $1 - \cos \hat{x}_{m-1}^+ = 2 \sin^2(\hat{x}_{m-1}^+ / 2)$ and $\mathcal{H}_m \le \frac{1}{378} < J_1(1)$.
