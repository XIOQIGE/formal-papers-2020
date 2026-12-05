# Derangements and Continued Fractions for $e$ (`arXiv:2012.12692v1`)

Formalization in Lean 4 of Peter Lynch, *Derangements and Continued Fractions for $e$* (`arXiv:2012.12692v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers below refer to the compiled source `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`).

### 1. Nearest-integer floor formula for subfactorials (line 85)

- **Source statement** (`ArXiV-Derangements-01.tex`, lines 84–87, `arXiv:2012.12692v1`):
  $$!n = \left\lfloor \frac{n! + \frac{1}{2}}{e} \right\rfloor,$$
  accompanied by the explanation: *"This means that $!n$ is the nearest whole number to $n!/e$."*
- **Note**: Placing $+\frac{1}{2}$ inside the numerator divided by $e$ instead of outside (as $\lfloor n!/e + \frac{1}{2} \rfloor$) produces a formula that fails at both $n = 0$ and $n = 2$:
  $$\left\lfloor \frac{0! + \frac{1}{2}}{e} \right\rfloor = \left\lfloor \frac{3}{2e} \right\rfloor = 0 \neq 1 = !0, \qquad \left\lfloor \frac{2! + \frac{1}{2}}{e} \right\rfloor = \left\lfloor \frac{5}{2e} \right\rfloor = 0 \neq 1 = !2.$$
  In addition, even the intended nearest-integer formula $\lfloor n!/e + \frac{1}{2} \rfloor = \mathrm{round}(n!/e) = !n$ fails at $n = 0$, where $0!/e = 1/e < 1/2$ gives $0 \neq 1 = !0$ (while holding for all $n \ge 1$).
- **Formalization and adjusted formulation** ([Derangements.lean](Papers/arxiv_2012_12692/Derangements.lean)):
  - Counterexamples: `floor_factorial_zero_add_half_div_exp_ne`, `floor_factorial_two_add_half_div_exp_ne`, and `floor_factorial_zero_div_exp_add_half_ne`.
  - Exact characterization of the printed formula: `floor_factorial_add_half_div_exp_eq_iff` proves $\lfloor (n! + \frac{1}{2})/e \rfloor = !n \iff n = 1 \lor n \ge 3$.
  - Intended nearest-integer identities for $n \ge 1$: `subfactorial_eq_round_factorial_div_exp` and `subfactorial_eq_floor_factorial_div_exp_add_half`.

### 2. Sign inside the logarithm of the truncation error (line 193)

- **Source statement** (`ArXiV-Derangements-01.tex`, line 193, `arXiv:2012.12692v1`): *"The error of this expansion ($\log_{10}[r_n - e]$) as a function of truncation is shown in Fig. 1 (dashed line)."*
- **Note**: For $r_n = (1 + 1/n)^n$, the sequence increases strictly to $e$, so $r_n < e$ and $r_n - e < 0$ for every $n \ge 0$; thus a real-valued logarithm requires absolute-value bars, as written in the caption of Figure 1 at line 242 ($\log_{10}|r_n - e|$).
- **Formalization** ([EulerAndPowerCF.lean](Papers/arxiv_2012_12692/EulerAndPowerCF.lean)): `strictMono_powerNum_div_powerDen` and `powerExpGCF_convs_lt_exp_one` prove `(powerExpGCF ℝ).convs n < Real.exp 1` for every $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Derangements and Continued Fractions for $e$*
- **Author(s)**: Peter Lynch
- **Copyright**: Copyright © 2020 Peter Lynch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12692 (`arXiv:2012.12692v1`); arXiv math.HO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, formula, recurrence, integral representation, continued fraction inversion, equivalence transformation, and convergence statement in the compiled text of `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`) is formalized unconditionally under standard Lean axioms. All declarations live inside `namespace Papers.arxiv_2012_12692` and build directly on canonical upstream types (`derangements`, `numDerangements`, `GenContFract`, `GenContFract.equivTransform`, `Real.ofContFract`, and `Real.exp 1`) from `Mathlib` and `PaperLib`.

See `## Formalization Notes` for two formalization notes concerning the nearest-integer floor expression at line 85 and the absolute-value bars omitted in the inline error expression at line 193.

## Section-to-Module Mapping

| Source Section (`ArXiV-Derangements-01.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Arrangements and Derangements (lines 50–114) | [Derangements.lean](Papers/arxiv_2012_12692/Derangements.lean) | `card_derangements_eq_subfactorial`, `subfactorial_first_eight`, `six_students_probability`, `subfactorial_rec_two`, `subfactorial_rec_one`, `deMontmort_formula`, `tendsto_subfactorial_div_factorial`, `tendsto_factorial_div_subfactorial`, `subfactorial_eq_round_factorial_div_exp`, `floor_factorial_add_half_div_exp_eq_iff`, `integral_subfactorial_Ioi`, `deMontmort_from_integral` |
| Continued Fractions and Convergents (lines 117–161) | [GeneralizedCF.lean](Papers/arxiv_2012_12692/GeneralizedCF.lean) | `ofPaperCoeff`, `ofPaperCoeff_nums_eq_dens_eq_of_rec`, `tailEval`, `ofPaperCoeff_convs'_eq_convs_of_ne_zero`, `ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg`, `invPartNum`, `invPartDen`, `invCoeff_unique`, `ofPaperCoeff_inv_convs`, `ofPaperCoeff_inv_equivTransform_convs` |
| Continued Fractions for $e$ (lines 175–206) | [EulerAndPowerCF.lean](Papers/arxiv_2012_12692/EulerAndPowerCF.lean) | `strictMono_powerNum_div_powerDen`, `powerExpGCF`, `powerExpGCF_first_six`, `powerExpGCF_convs`, `tendsto_powerExpGCF_convs`, `powerExpGCF_convs_lt_exp_one`, `one_div_add_two_lt_exp_one_sub_powerExpGCF_convs`, `eulerCFSeq`, `eulerExpGCF`, `of_exp_one_eq_eulerExpGCF`, `exp_one_eq_ofContFract_eulerCFSeq`, `eulerExpGCF_convs'`, `tendsto_eulerExpGCF_convs`, `tendsto_eulerExpGCF_convs'`, `partialQuotient_exp_one`, `tendsto_eulerExpGCF_error_div_powerExpGCF_error` |
| Continued fraction from derangement numbers & Fig. 1 (lines 208–249) | [DerangementCF.lean](Papers/arxiv_2012_12692/DerangementCF.lean) | `factorial_mul_subfactorial_succ_sub`, `invPartNum_factorial_subfactorial`, `invPartDen_factorial_subfactorial`, `rawDerangementGCF`, `derangementGCF`, `rawDerangementGCF_convs_add_two`, `tendsto_derangementGCF_convs`, `derangementGCF_error_bound`, `tendsto_subfactorial_ratio_succ_error_div_eulerExpGCF_error`, `tendsto_subfactorial_ratio_succ_error_div_powerExpGCF_error`, `tendsto_derangementGCF_error_div_eulerExpGCF_error`, `tendsto_derangementGCF_error_div_powerExpGCF_error` |
| The Ramanujan Machine (lines 252–300) | [DerangementCF.lean](Papers/arxiv_2012_12692/DerangementCF.lean) | `ramanujanMachineGCF`, `ramanujanMachineGCF_convs_succ`, `ramanujanMachineGCF_convs_eq_inv_derangementGCF_sub_one`, `tendsto_ramanujanMachineGCF_convs`, `tendsto_ramanujanMachineGCF_convs'` |
| Root Export | [../arxiv-2012.12692.lean](Papers/arxiv_2012_12692/) | Re-exports all four modules above |
