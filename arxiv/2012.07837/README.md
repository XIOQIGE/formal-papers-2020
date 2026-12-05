# Improved Bohr inequalities for certain class of harmonic univalent functions

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of Molla Basir Ahamed, Vasudevarao Allu, and Himadri Halder, *Improved Bohr inequalities for certain class of harmonic univalent functions* (`arXiv:2012.07837v1`, 2020-12-13).

## Formalization Notes

Source version: Molla Basir Ahamed, Vasudevarao Allu, and Himadri Halder, *Improved Bohr inequalities for certain class of harmonic univalent functions*, `arXiv:2012.07837v1` (2020-12-13; compiled TeX: `Ahamed-Allu-Halder-P2.tex`). Note that `\newtheorem{thm}[equation]{Theorem}` with `\numberwithin{equation}{section}` compiles , , , and  as Theorems 3.4, 3.7, 4.1, and 4.5, respectively, while Section 5 (`\section{Proof of the main results}`, line 549) contains the proofs referred to as Section 6 in line 328.

1. **Omitted parameter upper bound $M < \frac{1}{2(2\ln 2 - 1)}$ in the main theorem statements (`arXiv:2012.07837v1`, Section 2 Theorems 2.1 , 2.4 , 2.7 ; Section 3 Theorems 3.4 , 3.7 ; Section 4 Theorems 4.1 , 4.5 )**
   - **Note**: The standing definition of $\mathcal{P}_{\mathcal{H}}^0(M)$ requires $M > 0$, and the seven main theorem statements assert the existence of a root in $(0, 1)$ without stating $M < \frac{1}{2(2\ln 2 - 1)}$ (which appears in Remark 2.1(i), the table/figure captions, and implicitly in Section 5 line 575 via $F_1(0) = -1 - 2M(1 - 2\ln 2) < 0$). When $M \ge \frac{1}{2(2\ln 2 - 1)}$, each defining equation satisfies $F_k(0) \ge 0$ and is strictly increasing on $[0, 1)$, so no root exists in $(0, 1)$.
   - **Lean counterexample**: `erratum_m_upper_bound_counterexample` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`) for $M = 2$, $N = 2$.
   - **Formalized statement**: Require $0 < M < \frac{1}{2(2\ln 2 - 1)}$ (`hM_lt : M < criticalMUpper`) in `theorem_2_1`, `theorem_2_4`, `theorem_2_7`, `theorem_2_10`, `theorem_2_13`, `theorem_2_16`, and `theorem_2_19`.

2. **Root-nonexistence claims in Remark 2.1(ii)–(iii) (`arXiv:2012.07837v1`, Section 2, Remark 2.1 after , lines 352–354)**
   - **Note**: Remark 2.1(ii) states that for all odd $N$, $H_{N, M}(r) \ne 0$ for $r \in (0, 1)$, and Remark 2.1(iii) states that for all even $N$, $H_{N, M}(r) = 0$ has no roots in $\mathbb{R}$. Without restricting to $M \ge \frac{1}{2(2\ln 2 - 1)}$, for every $M \in (0, \frac{1}{2(2\ln 2 - 1)})$ (such as $M = 1/2$, and as tabulated in Tables 1–2 for odd and even $N$) $H_{N, M}$ admits a unique root in $(0, 1)$ for every integer $N \ge 2$.
   - **Lean counterexamples**: `erratum_remark_2_1_part2_counterexample` ($N = 3$, $M = 1/2$) and `erratum_remark_2_1_part3_counterexample` ($N = 4$, $M = 1/2$) in `Papers/arxiv_2012_07837/ErrataCounterexamples.lean`.
   - **Formalized statement**: Remark 2.1(i) (`remark_2_1_part1`) holds uniformly for all integers $N \ge 2$ when $M \ge \frac{1}{2(2\ln 2 - 1)}$, while `exists_unique_root_bohrRogosinskiRadiusFn` establishes a unique root in $(0, 1)$ for all $N \ge 2$ when $0 < M < \frac{1}{2(2\ln 2 - 1)}$.

3. **Univalence threshold $M \le \frac{1}{2\ln 2}$ for boundary distance  and sharpness (`arXiv:2012.07837v1`, Section 5,  line 593 and  line 699, affecting sharpness claims in –)**
   - **Note**: Section 5 defines $f_M(z) = z + \sum_{n=2}^\infty \frac{2M z^n}{n(n-1)}$ and states $d(f_M(0), \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$ for all $M$ under consideration. When $M > \frac{1}{2\ln 2}$, $f_M'(z) = 1 - 2M \ln(1 - z)$ vanishes at $z = 1 - e^{1/(2M)} \in (-1, 0)$, so $f_M$ is not univalent on $\mathbb{D}$ (`not_injOn_extremalFunction_ball_of_gt`), and every $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ covers the open disk of radius $\phi_M(e^{1/(2M)} - 1) > 1 + 2M(1 - 2\ln 2)$ (`IsInHarmonicClassP0.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier`). Consequently, for $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$, the root $r_*(M)$ of $F_k(r) = 0$ is not the best possible radius across $\mathcal{P}_{\mathcal{H}}^0(M)$: the Bohr–Rogosinski inequality continues to hold uniformly for all $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ on a strictly larger closed disk.
   - **Lean counterexample**: `erratum_e3_7b_sharpness_above_univalent_threshold` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`) for $M = 1$, $N = 2$.
   - **Formalized statement**: Sharpness via $f_M$ holds throughout the univalent regime $0 < M \le \frac{1}{2\ln 2}$ (`distFromOriginToFrontier_extremalFunction` and the first conjunct of `theorem_2_*_sharp`), while strict inequality at $r_*(M)$ holds when $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$ (second conjunct of `theorem_2_*_sharp`).

4. **Sign discrepancy in displayed equation  of Theorem 2.7 (`arXiv:2012.07837v1`, Section 2, , line 457)**
   - **Note**: Equation  prints $r^m - 1 - 2M\bigl(r^m + r - 1 + \psi_m(r) + \psi_1(r) + \sum_{n=2}^{N-1} \frac{r^n}{n(n-1)} + \ln 4\bigr) = 0$ with a minus sign before $2M(\dots)$ and a plus sign before the finite sum. On $(0, 1)$, this expression stays strictly negative (e.g. for $M = 1/2$, $m = 1$, $N = 3$) and has no root, whereas the derivation in Section 5 (, line 648) uses $+2M(\dots)$ and subtracts $\sum_{n=2}^{N-1} \frac{r^n}{n(n-1)}$ (and proves the stronger harmonic tail sum $\sum_{n=N}^\infty (|a_n| + |b_n|) r^n$).
   - **Lean counterexample**: `erratum_e2_9_theorem_2_7_formula` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`).
   - **Formalized statement**: `powerArgBohrRogosinskiRadiusFn` uses the signs from , and both the harmonic-tail bound (`theorem_2_7`) and the printed analytic-tail corollary (`theorem_2_7_analyticTail`) are proved.

5. **Outer `2M` factor and $G(r)$ sign discrepancy in  of Theorem 3.4 (`arXiv:2012.07837v1`, Section 3, lines 491–496)**
   - **Note**: Equation  places an outer factor $2M$ multiplying $P(r^2 + 4M^2 G(r))$ (unlike inequality  at line 682) and writes $G(r) = r^2(\mathrm{Li}_2(r^2) - 1) + (1 - r^2)\ln(1 - r^2)$ with $+(1 - r^2)\ln(1 - r^2)$ rather than $+(r^2 - 1)\ln(1 - r^2) = \sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2} - r^2(\mathrm{Li}_2(r^2) - 1)$ (compare line 670). For $M = 1/4$ and $N = 1$, any root in $(0, 1)$ of the literal printed equation  strictly exceeds the sharp radius and violates inequality  on $f_{1/4}$.
   - **Lean counterexample**: `erratum_e2_15_theorem_2_10_formula` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`).
   - **Formalized statement**: `areaRemainderFn` uses $(r^2 - 1)\ln(1 - r^2)$ and `areaPolyBohrRadiusFn` places `areaPoly` outside the `2 * M` factor, matching .

6. **Sign discrepancy in displayed equation  of Theorem 3.7 (`arXiv:2012.07837v1`, Section 3, line 507)**
   - **Note**: Equation  (and lines 712–723) prints $r - 1 - 2M(2M + 1)(r + (1 - r)\ln(1 - r)) - 2M(1 - \ln 4) = 0$ with $-2M(2M + 1)$ instead of $+2M(2M + 1)$ (since $\sum_{n=2}^\infty \frac{r^n}{n(n-1)} = +(r + (1 - r)\ln(1 - r)) \ge 0$). For $M = 1/2$, the printed left-hand side remains strictly negative on all of $(0, 1)$.
   - **Lean counterexample**: `erratum_e2_12_theorem_2_13_formula` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`).
   - **Formalized statement**: `coeffSquareBohrRadiusFn` uses $+2M(2M + 1)(r + (1 - r)\ln(1 - r))$.

7. **Unsquared finite-sum coefficient in  and  of Theorem 4.1 (`arXiv:2012.07837v1`, Section 4 line 522 and Section 5 line 774)**
   - **Note**: Inequality  sums $(|a_n| + |b_n|)^2 \frac{r^N}{1 - r}$ over $2 \le n \le t$, whose sharp upper bound from Lemma 1.4(i) is $\left(\frac{2M}{n(n-1)}\right)^2 \frac{r^N}{1 - r}$, whereas  and  print unsquared $\frac{2M}{n(n-1)} \frac{r^N}{1 - r}$. For $M = 1/4$, $p = 1$, and $N = 5$ ($t = 2$), the unsquared formula yields a strictly smaller radius than the sharp radius `refinedBohrRadius (1 / 4) 1 5`, even though inequality  holds across all of $\mathcal{P}_{\mathcal{H}}^0(1/4)$ up to `refinedBohrRadius (1 / 4) 1 5`.
   - **Lean counterexample**: `erratum_e2_21_theorem_2_19_formula` (`Papers/arxiv_2012_07837/ErrataCounterexamples.lean`).
   - **Formalized statement**: `refinedBohrRadiusFn` uses $\left(\frac{2M}{n(n-1)}\right)^2$ on $2 \le n \le t$ (`theorem_2_19`, `theorem_2_19_sharp`).

## Source & Attribution

- **Title**: *Improved Bohr inequalities for certain class of harmonic univalent functions*
- **Author(s)**: Molla Basir Ahamed, Vasudevarao Allu, Himadri Halder
- **Copyright**: Copyright © 2020 Molla Basir Ahamed, Vasudevarao Allu, Himadri Halder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07837 (`arXiv:2012.07837v1`, formalized version `arXiv:2012.07837v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: Planar harmonic mappings on $\mathbb{D} = \{z \in \mathbb{C} : \|z\| < 1\}$ are modeled via Mathlib's `HarmonicOnNhd` (`f = h + \overline{g}` with holomorphic `h, g` on `Metric.ball (0 : ℂ) 1`), `Complex.complexJacobian`, Lebesgue subdisk area integrals `harmonicSubdiskArea`, and topological boundary distance `distFromOriginToFrontier`.
- **Mathematical Scope Notes**:
  - **Parameter Range for Existence of Roots**: Each main theorem (`theorem_2_1`, `theorem_2_4`, `theorem_2_7`, `theorem_2_10`, `theorem_2_13`, `theorem_2_16`, `theorem_2_19`) requires $0 < M < \frac{1}{2(2\ln 2 - 1)}$ (`criticalMUpper`), where the corresponding defining equation admits a unique root in $(0, 1)$.
  - **Univalence & Sharpness Threshold**: Every $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ is sense-preserving and univalent on $\mathbb{D}$ when $0 < M \le \frac{1}{2\ln 2}$ (`criticalMUnivalent`), where the extremal mapping $f_M(z) = z + 2M(z + (1 - z)\ln(1 - z))$ satisfies $d(0, \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$ and establishes sharpness of all seven Bohr-type radii (`theorem_2_*_sharp`). For $\frac{1}{2\ln 2} < M < \frac{1}{2(2\ln 2 - 1)}$, $f_M$ is non-univalent on $\mathbb{D}$ and every $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ satisfies $1 + 2M(1 - 2\ln 2) < \phi_M(e^{1/(2M)} - 1) \le d(0, \partial f(\mathbb{D}))$; see `## Formalization Notes`.
  - **Corrected Defining Equations & Typographical Conventions**: Theorems , , , and  formalize the defining equations matching the Section 5 derivations (with statement discrepancies and counterexamples documented in `## Formalization Notes` and `ErrataCounterexamples.lean`). Routine typographical normalizations are made explicit quietly: finite sums of $\frac{r^n}{n(n-1)}$ in  and $\frac{r^{2n}}{n(n-1)}$ in  start at $n = 2$ (matching  and , avoiding $n = 1$ where $n(n - 1) = 0$),  supplies the omitted upper bound $1$ after $\le$, and integer parameter bounds ($m \ge 1$, $p \ge 1$, $N \ge 1$ or $N \ge 2$) are stated explicitly.
  - **Cited External Results**: Ghosh–Vasudevarao Lemmas 1.4 and 1.5, Kayumov–Ponnusamy Theorem 3.1 (, re-exported from `PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy`), and Liu–Shang–Xu Theorem 4.4 (, proved as `liu_shang_xu_bohr_deriv_le_one` and `liu_shang_xu_bohr_deriv_sharp`) are all proved under standard Lean axioms.
  - **Numerical Tables & Plot Figures**: Tables 1–3 and Figures 1–3 (`g_th2_1_N3.jpg` and `g_th2_4_N4.jpg`, whose image files are not included in the staged arXiv TeX source) display numerical approximations and plots of the roots; the exact analytical root equations, existence, and uniqueness on $(0, 1)$ are proved (`*_spec`, `remark_2_1_part1`).

## Section-to-Module Map

(Note: `\newtheorem{thm}[equation]{Theorem}` with `\numberwithin{equation}{section}` numbers – as Lemmas 1.4–1.5, , ,  as Theorems 3.1, 3.4, 3.7, and , ,  as Theorems 4.1, 4.4, 4.5; Section 5 contains the proofs referred to as Section 6 in line 328.)

| Source Section / Statement | Lean Module(s) | Key Declarations |
|---|---|---|
| Section 1: $\mathcal{P}_{\mathcal{H}}^0(M)$ definition & series | `HarmonicClass.lean` | `IsNormalizedHarmonic`, `IsNormalizedHarmonicZero`, `IsInHarmonicClassP0`, `analyticCoeff`, `coanalyticCoeff` |
| Section 1: Lemma 1.4, Lemma 1.5, Jacobian bound | `HarmonicEstimates.lean` | `IsInHarmonicClassP0.norm_analyticCoeff_add_norm_coanalyticCoeff_le`, `IsInHarmonicClassP0.abs_norm_sub_norm_le`, `IsInHarmonicClassP0.norm_analyticCoeff_le`, `IsInHarmonicClassP0.norm_le`, `IsInHarmonicClassP0.norm_ge`, `IsInHarmonicClassP0.abs_complexJacobian_le`, `IsInHarmonicClassP0.injOn_ball_of_le` |
| Section 5: Extremal mapping $f_M$ | `ExtremalFunction.lean` | `extremalFunction`, `hasSum_extremalFunction`, `isInHarmonicClassP0_extremalFunction`, `analyticCoeff_extremalFunction`, `coanalyticCoeff_extremalFunction` |
| Section 5: Boundary distance (–, ) & subdisk area (–) | `DistanceAndArea.lean` | `distFromOriginToFrontier`, `IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier`, `distFromOriginToFrontier_extremalFunction`, `norm_extremalFunction_neg_ofReal`, `harmonicSubdiskArea`, `IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_le` |
| Shared thresholds, radial profiles & root existence | `BohrCommon.lean` | `criticalMUpper`, `criticalMUnivalent`, `radialUpperFn`, `tailLogSumFn`, `norm_extremalFunction_ofReal`, `exists_unique_root_Ioo` |
| Section 2: Theorems 2.1, 2.4, 2.7 & Remark 2.1(i) | `BohrRogosinskiTheorems.lean` | `theorem_2_1`, `theorem_2_1_sharp`, `remark_2_1_part1`, `theorem_2_4`, `theorem_2_4_sharp`, `theorem_2_7`, `theorem_2_7_analyticTail`, `theorem_2_7_sharp` |
| Section 3: Theorem 3.1, Theorem 3.4, Theorem 3.7 | `ImprovedBohrTheorems.lean` | `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one`, `Complex.IsBoundedByOneOnDisc.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one`, `areaPoly`, `areaRemainderFn`, `theorem_2_10`, `theorem_2_10_sharp`, `theorem_2_13`, `theorem_2_13_sharp` |
| Section 4: Theorem 4.1, Theorem 4.4, Theorem 4.5 | `JacobianAndRefinedBohrTheorems.lean` | `liuShangXuRadius`, `liu_shang_xu_bohr_deriv_le_one`, `liu_shang_xu_bohr_deriv_sharp`, `theorem_2_16`, `theorem_2_16_sharp`, `theorem_2_19`, `theorem_2_19_sharp` |
| Source discrepancy counterexamples | `ErrataCounterexamples.lean` | `erratum_m_upper_bound_counterexample`, `erratum_remark_2_1_part2_counterexample`, `erratum_remark_2_1_part3_counterexample`, `erratum_e3_7b_sharpness_above_univalent_threshold`, `erratum_e2_9_theorem_2_7_formula`, `erratum_e2_15_theorem_2_10_formula`, `erratum_e2_12_theorem_2_13_formula`, `erratum_e2_21_theorem_2_19_formula` |
| Top-level umbrella | `Papers/arxiv_2012_07837.lean` | Re-exports all modules of `Papers.arxiv_2012_07837` |
