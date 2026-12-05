# Sharp estimates for the unique solution of the Hadamard-type two-point fractional boundary value problems (`arXiv:2008.05301v1`)

## Source & Attribution

- **Title**: *Sharp estimates for the unique solution of the Hadamard-type two-point fractional boundary value problems*
- **Author(s)**: Zaid Laadjal, Nacer Adjeroud
- **Copyright**: Copyright © 2020 Zaid Laadjal, Nacer Adjeroud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.05301 (`arXiv:2008.05301v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md` and `formalization.yaml`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, lemma, theorem, corollary, and example in `main.tex` (`arXiv:2008.05301v1`), built on shared `Mathlib` and `PaperLib` fractional-calculus infrastructure (including the reusable `PaperLib.Analysis.FractionalCalculus.HadamardDerivative` leaf module).

Three printed formula discrepancies in `arXiv:2008.05301v1` (in Theorem 3, Eq. (17) of Theorem 9, and the displayed evaluation in Example 12) are formally refuted in `Counterexamples.lean`, documented in `## Formalization Notes` below, and proved in their sharp repaired forms in `IntroBackground.lean` and `MainResults.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2008_05301/Defs.lean` | Assumption $(H_1)$ (`SatisfiesH1`), introductory BVPs Eqs. (1)–(3), Hadamard BVPs Eqs. (4) and (10), eigenvalue problem Eq. (5), Green's function $G(x,\tau)$ in Eq. (11) (`hadamardGreen`), sharp/printed exponential bounds (Eq. (17)), eigenvalue lower bound (Eq. (18)), and Ferreira Caputo quantities |
| `Papers/arxiv_2008_05301/GreenAndBVP.lean` | Hadamard fractional kernel and left-inversion (Lemma 6, Eqs. (8)–(9)), Green's function nonnegativity and linear BVP equivalence (Lemma 7, Eqs. (10)–(11)), and sharp maximum integral formula (Lemma 8, Eq. (13)) |
| `Papers/arxiv_2008_05301/MainResults.lean` | Contraction equivalence, repaired sharp existence and uniqueness theorem (Theorem 9, Eq. (17)), eigenvalue lower bound (Theorem 10, Eq. (18)), nonexistence of nontrivial eigenfunctions (Corollary 11, Eq. (19)), Examples 12 & 13 (Eqs. (20)–(22)), and eigenvalue non-vacuity witness |
| `Papers/arxiv_2008_05301/IntroBackground.lean` | Introductory results: Theorem 1 (Kelley–Peterson Theorem 7.7, Eq. (1)), Theorem 2 (Ferreira 2016 Riemann–Liouville BVP, Eq. (2)), and repaired Theorem 3 (Ferreira 2019 Caputo BVP, Eq. (3)) |
| `Papers/arxiv_2008_05301/Counterexamples.lean` | Formal disproofs under standard Lean axioms of printed Theorem 9 Eq. (17), the printed Example 12 display identity, and printed Theorem 3 $\varphi(x)$ |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2008_05301.*`) | Notes |
| --- | --- | --- |
| Theorem 1 (Kelley–Peterson Thm 7.7, `main.tex:107-118`) | `theorem_1_kelley_peterson` | Classical BVP Eq. (1) via Green's kernel and Banach contraction |
| Theorem 2 (Ferreira 2016, `main.tex:134-139`) | `theorem_2_ferreira_rl` | Riemann–Liouville BVP Eq. (2) |
| Theorem 3 (Ferreira 2019, `main.tex:155-166`) | `theorem_3_ferreira_caputo`, `disproof_printed_theorem_3` | Repaired $\varphi(x)$ with $-x$ (and $\varphi(b)=b$) for Caputo BVP Eq. (3); printed $-1$ refuted; see `## Formalization Notes` |
| Definition 4 (`main.tex:218-227`) | `definition_4_hadamardIntegralUnital`, `MeasureTheory.hadamardIntegralUnital` | Eq. (6); reuses `PaperLib` `MeasureTheory.hadamardIntegral` |
| Definition 5 (`main.tex:229-243`) | `definition_5_hadamardDeriv`, `MeasureTheory.hadamardDeriv` | Eq. (7); higher-order Hadamard derivative via `iteratedDeltaDeriv` |
| Lemma 6 (`main.tex:245-260`) | `lemma_l1_kernel_forward`, `lemma_l1_kernel`, `lemma_l1_inversion` | Eqs. (8)–(9); kernel basis and left-inversion |
| Lemma 7 (`main.tex:262-325`) | `hadamardGreen`, `hadamardGreen_nonneg`, `isLinearHadamardBVP_iff_green_integral` | Eqs. (10)–(11); two-way linear BVP / Green integral equivalence |
| Lemma 8 (`main.tex:333-401`) | `integral_abs_hadamardGreen_eq`, `integral_abs_hadamardGreen_le`, `integral_abs_hadamardGreen_at_maximizer`, `isGreatest_integral_abs_hadamardGreen`, `sSup_integral_abs_hadamardGreen` | Eq. (13); exact maximum integral `greenMaxIntegral` attained at $x^* = a(b/a)^{(\sigma-1)/\sigma}$ |
| Theorem 9 (`main.tex:403-443`) | `theorem_9_unique_solution`, `mul_greenMaxIntegral_lt_one_iff`, `disproof_printed_theorem_9` | Repaired denominator exponent $(\sigma-1)/\sigma$ for BVP Eq. (4); printed Eq. (17) refuted; see `## Formalization Notes` |
| Theorem 10 (`main.tex:448-481`) | `theorem_10_eigenvalue_lower_bound`, `eigenvalue_problem_nonvacuity_witness` | Sharp eigenvalue lower bound Eq. (18) for eigenvalue problem Eq. (5) |
| Corollary 11 (`main.tex:488-501`) | `corollary_11_no_nontrivial_eigenfunction` | No nontrivial eigenfunction for Eq. (5) under Eq. (19) |
| Example 12 (`main.tex:503-532`) | `example_12_unique_solution`, `example12_deriv_bound`, `example12_bound_eval`, `exp_one_lt_sharpHadamardBound_three_halves_one`, `disproof_printed_example_12_identity` | Unique solution for BVP Eq. (20) on $[1, e]$; printed display identity refuted; see `## Formalization Notes` |
| Example 13 (`main.tex:534-552`) | `eigenvalueLowerBound_example13`, `example_13_eigenvalue_lower_bound` | Explicit bound $|\lambda| \ge 9\sqrt{3\pi}/8$ (Eq. (22)) for eigenvalue problem Eq. (21) on $[1, e]$ |

## Formalization Notes

This section records compiled mathematical discrepancies identified during the formalization of Zaid Laadjal and Nacer Adjeroud, *Sharp estimates for the unique solution of the Hadamard-type two-point fractional boundary value problems* (`arXiv:2008.05301v1`), together with machine-checked disproofs under standard Lean axioms and repaired theorems.

### 1. Theorem 9 (Eq. (17), `main.tex:403-411`)

- **Printed statement (`arXiv:2008.05301v1`, `main.tex:406-408`)**: Eq. (17) states the sufficient uniqueness condition for BVP Eq. (4) as
  $$\frac{b}{a} < \exp\left(\frac{\sigma^{(\sigma+1)/\sigma}\,\Gamma^{1/\sigma}(\sigma)}{(\sigma - 1)^{(\sigma+1)/\sigma}\,K^{1/\sigma}}\right),$$
  with exponent $(\sigma + 1)/\sigma$ on $(\sigma - 1)$ in the denominator.
- **Discrepancy**: For $1 < \sigma < 2$, $(\sigma - 1) \in (0, 1)$, so raising $(\sigma - 1)$ to $(\sigma + 1)/\sigma$ instead of $(\sigma - 1)/\sigma$ makes the denominator strictly smaller and the exponential bound strictly larger than the contraction threshold derived in the paper's own proof (`main.tex:435-437`). Under the printed bound, the boundary value problem can admit multiple distinct solutions.
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2008_05301.sharpHadamardBound_lt_printedHadamardBound` (`Papers/arxiv_2008_05301/Counterexamples.lean`) establishes the strict inequality between the sharp contraction threshold and the printed bound for all $1 < \sigma < 2$ and $K > 0$.
  - `Papers.arxiv_2008_05301.disproof_printed_theorem_9` (`Papers/arxiv_2008_05301/Counterexamples.lean`) constructs an explicit counterexample with $\sigma = 3/2$, $[a, b] = [1, e]$, $B = 0$, $\mathcal{F}(x, v) = K v$ for a root $K \in (0, 6)$ of the Mittag–Leffler function $E_{3/2, 3/2}(-K) = 0$: all hypotheses of printed Theorem 9 hold (including $e < \mathrm{printedHadamardBound}(3/2, K)$), yet both $u_1 \equiv 0$ and $u_2(x) = (\ln x)^{1/2} E_{3/2, 3/2}(-K (\ln x)^{3/2})$ solve the BVP and differ on $[1, e]$.
- **Repair**: Replacing the denominator exponent on $(\sigma - 1)$ by $(\sigma - 1)/\sigma$ yields `sharpHadamardBound`, which is equivalent to $K \cdot \mathrm{greenMaxIntegral}(\sigma, a, b) < 1$ (`mul_greenMaxIntegral_lt_one_iff`) and yields the sharp existence and uniqueness theorem `Papers.arxiv_2008_05301.theorem_9_unique_solution` (`Papers/arxiv_2008_05301/MainResults.lean`).

### 2. Example 12 (BVP Eq. (20), `main.tex:525-527`)

- **Printed statement (`arXiv:2008.05301v1`, `main.tex:525-527`)**: Substituting $\sigma = 3/2$ and $K = 1$ into the printed formula Eq. (17), the text writes
  $$\exp\left(\frac{\sigma^{(\sigma+1)/\sigma}\,\Gamma^{1/\sigma}(\sigma)}{(\sigma - 1)^{(\sigma+1)/\sigma}\,K^{1/\sigma}}\right) = \exp\left(\frac{3}{4}(9\pi)^{1/3}\right) > e.$$
- **Discrepancy**: Because the left-hand side repeats the typo $(\sigma - 1)^{(\sigma + 1)/\sigma}$ from Eq. (17), its actual value at $\sigma = 3/2, K = 1$ is $\exp\bigl(\frac{3}{2}(18\pi)^{1/3}\bigr) \approx \exp(5.7575)$, which strictly exceeds $\exp\bigl(\frac{3}{4}(9\pi)^{1/3}\bigr) \approx \exp(2.2849)$ (differing by a factor of $2^{4/3}$ in the exponent). The right-hand side $\exp\bigl(\frac{3}{4}(9\pi)^{1/3}\bigr)$ is the exact value of the repaired sharp bound `sharpHadamardBound (3 / 2) 1`.
- **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2008_05301.disproof_printed_example_12_identity` (`Papers/arxiv_2008_05301/Counterexamples.lean`) proves `printedHadamardBound (3 / 2) 1 ≠ Real.exp (3 / 4 * (9 * Real.pi) ^ (1 / 3))`.
- **Repair**: `Papers.arxiv_2008_05301.example12_bound_eval` and `Papers.arxiv_2008_05301.exp_one_lt_sharpHadamardBound_three_halves_one` verify `sharpHadamardBound (3 / 2) 1 = Real.exp (3 / 4 * (9 * Real.pi) ^ (1 / 3))` and $e < \mathrm{sharpHadamardBound}(3/2, 1)$, from which `Papers.arxiv_2008_05301.example_12_unique_solution` establishes existence and uniqueness for BVP Eq. (20) on $[1, e]$.

### 3. Theorem 3 (recounting Ferreira 2019, `main.tex:155-166`)

- **Printed statement (`arXiv:2008.05301v1`, `main.tex:164-165`)**: The sign-change point of the Caputo Green's function for BVP Eq. (3) is printed as
  $$\varphi(x) = \frac{\left(\frac{x-a}{b-a}\right)^{\frac{1}{\sigma - 1}} b - 1}{\left(\frac{x-a}{b-a}\right)^{\frac{1}{\sigma - 1}} - 1}.$$
- **Discrepancy**: The constant `- 1` in the numerator is a transcription typo for `- x` (the formula in Ferreira 2019 has $\bigl(\frac{x-a}{b-a}\bigr)^{1/(\sigma - 1)} b - x$, extended continuously to $\varphi(b) = b$). With the printed `- 1`, the profile in $M(\sigma, a, b)$ can be strictly negative (hence $< 1/K$ for every $K > 0$) even when uniqueness fails.
- **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2008_05301.disproof_printed_theorem_3` (`Papers/arxiv_2008_05301/Counterexamples.lean`) exhibits $\sigma = 2$, $[a, b] = [2, 3]$, $A = B = 0$, $K = \pi^2$, $\mathcal{F}(x, v) = \pi^2 v$: the printed profile evaluated with `caputoZeroPointPrinted` is $\le -1 < 1/\pi^2$ for all $x \in [2, 3)$, yet both $u_1 \equiv 0$ and $u_2(x) = \sin(\pi(x - 2))$ solve the Caputo BVP on $[2, 3]$.
- **Repair**: Using `caputoZeroPoint` (replacing `- 1` by `- x`, with continuous extension $\varphi(b) = b$) yields the exact $L^1$ norm of the Caputo Green's kernel (`integral_abs_caputoGreen_eq`) and the repaired existence and uniqueness theorem `Papers.arxiv_2008_05301.theorem_3_ferreira_caputo` (`Papers/arxiv_2008_05301/IntroBackground.lean`).
