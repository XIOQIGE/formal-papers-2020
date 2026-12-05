# `arxiv-2009.01688` — New Refinements of Cusa–Huygens Inequality

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

> Christophe Chesneau, Marko Kostić, Branko Malešević, Bojan Banjac, and Yogesh J. Bagul,
> *New refinements of Cusa-Huygens inequality*, *Results in Mathematics* **76**, 107 (2021),
> `arXiv:2009.01688v1` (DOI: `10.1007/s00025-021-01392-8`).

## Formalization Notes

All main statements of `arXiv:2009.01688v1` (`Refinements_Cusa-Huygens__1_.TeX`) — specifically Theorem 1 (equation `(2.1)`), Theorem 2 (equation `(2.2)`), Lemmas 1–6, Remark 1, and the Section 4.1 bound hierarchy — hold as stated. Below we record four minor typographical discrepancies in auxiliary formulas in Section 3.1 and Section 4.3 of `arXiv:2009.01688v1`, together with their Lean counterexamples on interior domain points and their amended statements.

---

### 1. Missing Minus Sign on the Intermediate Derivative in Equation `(3.5)`

- **Source location**: `Refinements_Cusa-Huygens__1_.TeX`, Section 3.1, equation `(3.5)`, line 157 (`arXiv:2009.01688v1`, p. 3).
- **Note**: Equation `(3.5)` writes
  $$\frac{\cos x}{\sin^2 x} = \left(\frac{1}{\sin x}\right)' = \frac{1}{x^2} - \sum_{k=1}^{\infty} \frac{(2k - 1)(2^{2k} - 2)\lvert B_{2k}\rvert}{(2k)!} x^{2k - 2}, \quad x \in (0, \pi).$$
  The outer Laurent series identity for $\cos x / \sin^2 x$ is valid on $(0, \pi)$, as obtained by termwise negation of the derivative of equation `(3.2)`, whereas $\left(\frac{1}{\sin x}\right)' = -\frac{\cos x}{\sin^2 x}$ carries an opposite sign on $(0, \pi)$.
- **Lean counterexample**: `Papers.arxiv_2009_01688.cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four` (`Papers/arxiv_2009_01688/Defs.lean`) verifies that $x = \pi / 4 \in (0, \pi)$ satisfies $\frac{\cos(\pi / 4)}{\sin^2(\pi / 4)} \neq \left.\left(\frac{1}{\sin t}\right)'\right|_{t = \pi / 4}$.
- **Formalized statement**: `Papers.arxiv_2009_01688.cos_div_sin_sq_bernoulli_series` (`Papers/arxiv_2009_01688/Defs.lean`) proves both $\frac{\cos x}{\sin^2 x} = -\left(\frac{1}{\sin x}\right)'$ and the Bernoulli series identity on $(0, \pi)$.

---

### 2. Extra Factor of $x$ (`\frac{\sin x}{x}\,x`) in the Section 4.3 Display Equivalences

- **Source location**: `Refinements_Cusa-Huygens__1_.TeX`, Section 4.3, lines 344, 351, 359, 361, 481, 483, 513, 515, 537, and 539 (`arXiv:2009.01688v1`, pp. 11–14).
- **Note**: The displayed inequalities in Section 4.3 write $\frac{\sin x}{x}\,x$ (which simplifies to $\sin x$) in place of $\frac{\sin x}{x}$, e.g.
  $$\frac{2 + \cos x}{3} - a \cdot \varphi(x) < \frac{\sin x}{x}\,x < \frac{2 + \cos x}{3} - a \cdot \psi(x)$$
  for $x \in (0, \pi / 2)$ and $a = \frac{2}{3} - \frac{2}{\pi}$. The subsequent polynomials $f_1, f_2, f_4$ are cleared from $\frac{\sin x}{x} - \frac{2 + \cos x}{3}$, confirming that $\frac{\sin x}{x}$ was intended. With the literal factor $\frac{\sin x}{x}\,x = \sin x$, the lower inequality fails near $0$ (e.g. at $x = 1 / 2 \in (0, \pi / 2)$) and the upper inequality fails near $\pi / 2$ (e.g. at $x = 3 / 2 \in (0, \pi / 2)$).
- **Lean counterexamples**: `Papers.arxiv_2009_01688.not_literal_mul_self_double_ineq_half` and `Papers.arxiv_2009_01688.not_literal_mul_self_upper_ineq_three_halves` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`).
- **Formalized statement**: `Papers.arxiv_2009_01688.cusaHuygensBound_double_iff_mtpScale` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`) establishes the normalized equivalence for $\frac{\sin x}{x}$.

---

### 3. Intermediate Symbolic Coefficients of $x^8$, $x^7$, and $x^6$ in Section 4.3, Case 1

- **Source location**: `Refinements_Cusa-Huygens__1_.TeX`, Section 4.3, Case 1, lines 397–405 (`arXiv:2009.01688v1`, p. 13).
- **Note**: Expanding $P_1(x) T_7^{\sin,0}(x) + P_2(x) T_4^{\cos,0}(x) + P_3(x)$ yields
  $$\left(\frac{\pi}{1260} - \frac{1}{420}\right)x^8 + \left(-\frac{\pi^2}{1680} + \frac{\pi}{840}\right)x^7 + \left(-\frac{\pi}{30} + \frac{1}{10}\right)x^6 + \left(-\frac{\pi^2}{60} + \frac{\pi}{30}\right)x^5 + \left(\frac{2\pi}{3} - 2\right)x^4,$$
  which matches the decimal expansion on lines 407–415 and dominates the rational lower-bound polynomial on lines 427–436. On lines 397–401, the three fractional terms $-\frac{1}{420}$, $+\frac{\pi}{840}$, and $+\frac{1}{10}$ are printed as $-\frac{1}{480}$, $+\frac{1}{840}$, and $+\frac{1}{100}$; that literal symbolic polynomial takes negative values on $(0, 1.35)$ (for instance, $\approx -0.0644 < 0$ at $x = 1 \in (0, 1.35)$).
- **Lean counterexample**: `Papers.arxiv_2009_01688.mtpCase1ZeroPolyLiteral_one_neg` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`) proves at $x = 1 \in (0, 27 / 20)$ both that `mtpCase1ZeroPolyLiteral 1 < 0` and that it differs from $P_1(1) T_7^{\sin,0}(1) + P_2(1) T_4^{\cos,0}(1) + P_3(1)$.
- **Formalized statement**: `Papers.arxiv_2009_01688.mtpCase1_taylor_zero_eq`, `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_lt_mtpCase1ZeroPoly`, and `Papers.arxiv_2009_01688.mtpCase1ZeroRatPoly_pos` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`).

---

### 4. Omitted Factor of $x$ in the Coefficient of $\sin x$ in $f_3(x)$ (Section 4.3, Case 3)

- **Source location**: `Refinements_Cusa-Huygens__1_.TeX`, Section 4.3, Case 3, lines 521–530 (`arXiv:2009.01688v1`, p. 14).
- **Note**: Clearing the positive factor $x(2\pi - 6)$ from
  $$\frac{3\pi}{2\pi - 6}\left(\frac{\sin x}{x} - \frac{2 + \cos x}{3}\right) + (\sin x - x \cos x) > 0$$
  multiplies $\sin x$ by $x(2\pi - 6) = 2(\pi - 3)x$, giving the coefficient $2(\pi - 3)x + 3\pi$ of $\sin x$. Line 523 omits the factor $x$ and defines
  $$f_3^{\mathrm{lit}}(x) := \bigl(2(\pi - 3) + 3\pi\bigr)\sin x + x\bigl(-2(\pi - 3)x - \pi\bigr)\cos x - 2\pi x,$$
  claiming $f_3^{\mathrm{lit}}(x) > 0$ on $(0, \pi / 2)$. Because $\lim_{x \to (\pi / 2)^-} f_3^{\mathrm{lit}}(x) = -(\pi - 2)(\pi - 3) < 0$, the literal function becomes negative near $\pi / 2$ (e.g. $f_3^{\mathrm{lit}}(3 / 2) \approx -0.1195 < 0$ at $x = 3 / 2 \in (0, \pi / 2)$).
- **Lean counterexample**: `Papers.arxiv_2009_01688.mtpF3Literal_three_halves_neg` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`) proves $3 / 2 \in (0, \pi / 2)$ and `mtpF3Literal (3 / 2) < 0`.
- **Formalized statement**: `Papers.arxiv_2009_01688.mtpF3_pos_iff` and `Papers.arxiv_2009_01688.mtpF3_pos` (`Papers/arxiv_2009_01688/MtpAlternativeProofs.lean`) prove that $f_3(x) := \bigl(2(\pi - 3)x + 3\pi\bigr)\sin x + x\bigl(-2(\pi - 3)x - \pi\bigr)\cos x - 2\pi x$ is equivalent to the lower inequality of Theorem 2 and satisfies $f_3(x) > 0$ for all $x \in (0, \pi / 2)$.

## Source & Attribution

- **Title**: *New Refinements of Cusa-Huygens inequality*
- **Author(s)**: Christophe Chesneau, Marko Kostic, Branko Malesevic, Bojan Banjac, Yogesh J. Bagul
- **Copyright**: Copyright © 2020 Christophe Chesneau, Marko Kostic, Branko Malesevic, Bojan Banjac, Yogesh J. Bagul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.01688 (`arXiv:2009.01688v1`); DOI: https://doi.org/10.1007/s00025-021-01392-8; Results Math., 76, 107(2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, remark, theorem, comparison, and alternative proof in the compiled paper (`Refinements_Cusa-Huygens__1_.TeX`, Sections 1–4) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero open-conjecture hypotheses. Section 4.2 consists of visual figure plots of the error curves of Theorems 1 and 2, whose exact pointwise ordering is proved analytically in Section 4.1. Four minor typographical discrepancies in equation `(3.5)` and Section 4.3 of `arXiv:2009.01688v1` (none affecting Theorems 1 or 2) are documented with explicit counterexamples and amended statements in `## Formalization Notes`.

General analytical prerequisites — the Anderson–Vamanamurthy–Vuorinen monotone l'Hôpital rule, the Biernacki–Krzyż power-series ratio monotonicity theorem, the Bernoulli Laurent/Maclaurin series for $\cot x$, $\csc x$, $x / \sin x$, $(x / \sin x)^2$, and $\cos x / \sin^2 x$, Qi's double inequality for adjacent even Bernoulli numbers, the global Cusa–Huygens inequality on $\mathbb{R} \setminus \{0\}$, and Kober's cosine–sinc inequality on $(0, \pi / 2)$ — live in `PaperLib.Analysis.MonotoneRatio`. All paper-specific declarations live in namespace `Papers.arxiv_2009_01688`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2009_01688/Defs.lean` | Endpoint-exact bound template `cusaHuygensBound` ($Z(x)$) and profiles `phi1`, `phi2`, `psi1`, `psi2`; classical Cusa–Huygens inequality `(1.1)` on $(0, \pi / 2)$ and $\mathbb{R} \setminus \{0\}$; Chen–Cheung / Sándor double inequality `(1.2)` with optimality of $\alpha = \ln(\pi / 2) / \ln(3 / 2)$ and $\zeta = 1$; Section 3.1 Bernoulli expansions `(3.1)`–`(3.5)` (including the `(3.5)` derivative-sign note); and Lemmas 1–6 (`auxP`, `auxQ`, `auxR`, `auxT`). |
| `Papers/arxiv_2009_01688/MainTheorems.lean` | Section 2 & Section 3.2 proofs of Theorem 1 (`sin_div_bounds_phi`) — including both the Bernoulli–Biernacki–Krzyż power-series decomposition (`quotF2_eq_seriesM_sub_div`, `boundN_lt_four`, `coeffC_strictAnti`) and Remark 1's factorization (`quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq`) — and Theorem 2 (`sin_div_bounds_psi`); Section 4.1 pointwise comparison hierarchy (`phi1_lt_psi1_iff`, `cusaHuygensBound_psi1_lt_phi1`, `cusaHuygensBound_psi2_lt_phi2`, `cusaHuygensBound_full_hierarchy`) and combined sharpest inequality (`sin_div_best_bounds`). |
| `Papers/arxiv_2009_01688/MtpAlternativeProofs.lean` | Section 4.3 Mixed Trigonometric Polynomial (MTP) reformulations (`mtpF1`–`mtpF4`), equivalences with the four inequalities of Theorems 1 and 2, standalone Maclaurin-polynomial proofs of all four cases (`mtpF1_pos`, `mtpF2_neg`, `mtpF3_pos`, `mtpF4_neg`) near $0$ and $\pi / 2$, and formalization notes/counterexamples for the literal Section 4.3 formulas. |

## Source-to-Lean Correspondence

| Compiled Source (`Refinements_Cusa-Huygens__1_.TeX`, `arXiv:2009.01688v1`) | Lean Declaration(s) (`Papers.arxiv_2009_01688.*`) | Module |
|:--- |:--- |:--- |
| Section 1, equation `(1.1)` (lines 94–97) | `cusa_huygens_Ioo`, `cusa_huygens_of_ne_zero` | `Defs.lean` |
| Section 1, equation `(1.2)` (lines 99–103) | `chenSandorAlpha`, `chen_sandor_double_ineq`, `chen_sandor_alpha_optimal`, `chen_sandor_zeta_optimal` | `Defs.lean` |
| Section 1, equation `(1.3)` (lines 106–109) | `cusaHuygensBound`, `cusaHuygensBound_of_eq_zero`, `cusaHuygensBound_of_eq_one`, `cusaHuygensBound_lt_two_add_cos_div_three` | `Defs.lean` |
| Section 2, Theorem 1, equation `(2.1)` (lines 116–122) | `phi1`, `phi2`, `sin_div_bounds_phi`, `cusaHuygensBound_phi_bounds` | `Defs.lean`, `MainTheorems.lean` |
| Section 2, Theorem 2, equation `(2.2)` (lines 125–131) | `psi1`, `psi2`, `sin_div_bounds_psi`, `cusaHuygensBound_psi_bounds` | `Defs.lean`, `MainTheorems.lean` |
| Section 3.1, equations `(3.1)`–`(3.5)` (lines 139–159) | `cot_bernoulli_series`, `inv_sin_bernoulli_series`, `div_sin_bernoulli_series`, `div_sin_sq_bernoulli_series`, `cos_div_sin_sq_bernoulli_series`, `cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four` | `Defs.lean` |
| Section 3.1, Lemma 1 (lines 163–166) | `lhopital_monotoneOn`, `lhopital_antitoneOn`, `lhopital_strictMonoOn`, `lhopital_strictAntiOn` | `Defs.lean` |
| Section 3.1, Lemma 2 (lines 168–173) | `auxP`, `auxP_pos`, `strictAntiOn_auxP` | `Defs.lean` |
| Section 3.1, Lemma 3 (lines 177–179) | `powerSeries_ratio_strictMonoOn`, `powerSeries_ratio_strictAntiOn` | `Defs.lean` |
| Section 3.1, Lemma 4 (lines 182–185) | `bernoulli_even_ratio_bounds` | `Defs.lean` |
| Section 3.1, Lemma 5 (lines 187–197) | `auxQ`, `auxQ_neg`, `strictMonoOn_auxQ` | `Defs.lean` |
| Section 3.1, Lemma 6 (lines 199–207) | `auxT`, `auxT_pos`, `strictAntiOn_auxT` | `Defs.lean` |
| Section 3.2, Proof of Theorem 1 & Remark 1 (lines 212–272) | `quotF1`, `strictAntiOn_quotF1`, `quotF2`, `coeffA`, `coeffB`, `coeffC`, `boundN`, `boundN_lt_four`, `coeffC_strictAnti`, `seriesM`, `seriesA`, `seriesB`, `quotF2_eq_seriesM_sub_div`, `strictMonoOn_quotF2`, `quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq`, `strictMonoOn_quotF2_of_aux_factorization` | `MainTheorems.lean` |
| Section 3.2, Proof of Theorem 2 (lines 274–285) | `quotG1`, `strictAntiOn_quotG1`, `quotG2`, `quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR`, `strictMonoOn_quotG2` | `MainTheorems.lean` |
| Section 4.1, Bound Comparison (lines 290–305) | `phi1_lt_psi1_iff`, `phi1_lt_psi1`, `phi2_lt_psi2`, `cusaHuygensBound_psi1_lt_phi1`, `cusaHuygensBound_psi2_lt_phi2`, `cusaHuygensBound_full_hierarchy`, `sin_div_best_bounds` | `MainTheorems.lean` |
| Section 4.3, MTP Alternative Proofs (lines 329–561) | `mtpScale`, `cusaHuygensBound_double_iff_mtpScale`, `mtpF1`–`mtpF4`, `mtpF1_pos_iff`, `mtpF2_neg_iff`, `mtpF3_pos_iff`, `mtpF4_neg_iff`, `mtpCase1ZeroPoly`, `mtpCase1ZeroRatPoly`, `mtpCase1HalfPiPoly`, `mtpCase1HalfPiRatPoly`, `mtpF1_pos`, `mtpF2_neg`, `mtpF3_pos`, `mtpF4_neg`, `sin_div_gt_phi1_via_mtp`, `sin_div_lt_phi2_via_mtp`, `sin_div_gt_psi1_via_mtp`, `sin_div_lt_psi2_via_mtp` | `MtpAlternativeProofs.lean` |
