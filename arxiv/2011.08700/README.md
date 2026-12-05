# On a Conjecture for the Fifth Coefficients for the Class $\mathcal{U}(\lambda)$

Formalization in Lean 4 of Milutin Obradović and Nikola Tuneski, *On a conjecture for the fifth
coefficients for the class $\mathcal{U}(\lambda)$* (`arXiv:2011.08700`).

## Formalization Notes

None.

Every definition, cited lemma, coefficient identity, and theorem in the compiled source
(`arXiv:2011.08700`, `main.tex`) has been formalized faithfully and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: On a conjecture for the fifth coefficients for the class $\mathcal{U}(\lambda)$
- **Authors**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2020 Milutin Obradović and Nikola Tuneski (retained by the authors
  under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2011.08700](https://arxiv.org/abs/2011.08700) (`arXiv:2011.08700`,
  `math.CV`, submitted 2020-11-16, updated 2021-04-22; source cites `arXiv:2104.05346`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided "as is" and
  without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2011_08700/*.lean`
  and `README.md`) is an AI-generated adapted work translating the definitions, lemmas, and
  theorems of the source preprint into Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope

This formalization covers **all** formalizable definitions, cited preliminary lemmas, coefficient
identities, and the main fifth-coefficient theorem (including sharpness) of the compiled preprint
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
and zero extra axioms.

In particular, both external lemmas invoked in the paper — Leverenz's Hermitian quadratic-form
characterization of Carathéodory functions (Lemma 1) and Prokhorov–Szynal's cubic inequality for
Schwarz maps (Lemma 2) — are formally proved under standard Lean axioms as reusable library
modules under `PaperLib.Analysis.UnivalentFunctions` (`LeverenzForm` and `SchwarzCoeff`) rather
than assumed.

## Mathematical Summary & Source Mapping

| Source item (`main.tex`) | Lean module | Key Lean declaration(s) |
|:--- |:--- |:--- |
| Normalized analytic class $\mathcal{A}$ | `PaperLib.Analysis.UnivalentFunctions.Subordination` | `Complex.IsNormalizedAnalytic` |
| Class $\mathcal{U}(\lambda)$ ($0 < \lambda \le 1$) | `Papers.arxiv_2011_08700.Defs` | `Papers.arxiv_2011_08700.IsClassU`, `Papers.arxiv_2011_08700.isClassU_iff_of_le_one` |
| Subordination Eq. (1) & extremal $f_\lambda$ | `Papers.arxiv_2011_08700.Defs` | `Papers.arxiv_2011_08700.extremalSubordTarget`, `Papers.arxiv_2011_08700.extremalClassU`, `Papers.arxiv_2011_08700.isClassU_extremalClassU`, `Papers.arxiv_2011_08700.isSubordinate_dslope_extremalClassU` |
| Unique positive root $\lambda_0 \approx 0.400436$ | `Papers.arxiv_2011_08700.Defs` | `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`, `Papers.arxiv_2011_08700.existsUnique_pos_fifthCoeffThresholdPoly`, `Papers.arxiv_2011_08700.lambdaZero`, `Papers.arxiv_2011_08700.lambdaZero_bounds` |
| Section 1, Lemma 1 (Eq. (2), Leverenz 1984) | `PaperLib.Analysis.UnivalentFunctions.LeverenzForm` | `Complex.forall_re_pos_iff_leverenz_tsum_nonneg`, `Complex.isNormalizedCaratheodory_iff_leverenz_tsum_nonneg`, `Complex.IsNormalizedCaratheodory.leverenz_finset_nonneg` |
| Section 1, Lemma 2 (Prokhorov–Szynal 1984) | `PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff` | `Complex.norm_prokhorovSzynal_le_of_norm_le_one`, `Complex.IsSchwarzMap.norm_prokhorovSzynal_le` |
| Section 2, Eq. (3) ($p_1, p_2, p_3, p_4$ via $c_1, c_2, c_3, c_4$) | `Papers.arxiv_2011_08700.Coefficients` | `Papers.arxiv_2011_08700.caratheodory_cayleySchwarz_coeffs_one_to_four` |
| Section 2, Eq. (4) & Eq. (5) ($a_5$ via $c_1, \dots, c_4$) | `Papers.arxiv_2011_08700.Coefficients` | `Papers.arxiv_2011_08700.fifthCoeff_of_eq_subord`, `Papers.arxiv_2011_08700.fifthCoeff_extremal_formula` |
| Section 2, Theorem 1 (Eq. (6)–Eq. (10); bound & sharpness on $[\lambda_0, 1]$) | `Papers.arxiv_2011_08700.MainResult` | `Papers.arxiv_2011_08700.fifthCoeff_norm_le`, `Papers.arxiv_2011_08700.fifthCoeff_norm_le_of_isSubordinate`, `Papers.arxiv_2011_08700.fifthCoeff_sharp`, `Papers.arxiv_2011_08700.fifthCoeff_bound_and_sharp` |

## Verification

- Built with `warningAsError = true` across `Papers.arxiv_2011_08700.{Defs,Coefficients,MainResult}`
  (target `Papers_arxiv_2011_08700`).
- Verified module-system compliance, axiom hygiene (standard Lean axioms `propext`,
  `Classical.choice`, `Quot.sound` only), and static quality/source-option checks.
