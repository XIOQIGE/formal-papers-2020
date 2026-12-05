# Quantitative Results on a Halpern-Type Proximal Point Algorithm

## Formalization Notes

All entries below refer exclusively to the compiled source `main.tex` (`arXiv:2001.10040v4`).

### 1. Statement Discrepancy in Theorem 4.6 (Section 4, lines 920–948)

- **Source location**: `main.tex` (`arXiv:2001.10040v4`), Section 4, Theorem 4.6, lines 923 and 938.
- **Note**:
  1. Line 923 prints `Suppose that (C3_q), (C4_q), (C5_q) hold, ...` instead of `(C6_q)`. As explicitly stated in the preceding sentence (line 917: *"...obtained by considering `(C6_q)` instead of `(C5_q)`"*), in condition (27) (line 696, which bounds `\|e_i\| / \alpha_i` up to `\sigma_6(0)`), and in the proof (line 951, which cites Proposition 4.2), hypothesis `(C6_q)` with rate `\sigma_6` is what is actually used. Under `(C5_q)` alone without `(C6_q)`, `\sigma_6` is unconstrained beyond `0` and `\|e_n\| / \alpha_n` need not obey rate `\sigma_6`, so `Phi^*(k, g)` fails to be a rate of metastability.
  2. In item (ii) (line 938), the text prints `\widetilde{\Phi}` immediately before display equation (38) defines `\widetilde{\Phi^*}(k, g)`.
- **Compiling counterexample**: `Papers.arxiv_2001_10040.counterexample_main_theorem_quant_2_literal_C5q` in [`MainResults.lean`](Papers/arxiv_2001_10040/MainResults.lean) provides a concrete counterexample on the real Hilbert space `H = ℝ` with the maximally monotone operator `A = MonotoneOperator.ofFun id`, `u = 0`, `x₀ = 0`, `p = 0`, `b = 1`, `\alpha_n = (n + 2)^{-1/2}`, `\beta_n = 1`, `\beta_0 = 1`, `\ell = 0`, `D^* = 1`, `\sigma_4 = 0`, `\sigma_6 = 0`, and a finitely supported error sequence `(e_n)`. This witness satisfies every standing hypothesis of Section 4, `(C1_q)`, `(C3_q)`, `(C4_q)`, `(C5_q)`, qualitative `(C5)` and `(C6)`, and `\max_{i \le \sigma_6(0)} \{\|e_i\| / \alpha_i, 1\} \le 1`, yet `phiStar 1 0 1 σ₁ σ₃ σ₄ σ₆` fails the `k = 0`, `g = (fun _ ↦ 2)` metastability bound because consecutive iterates oscillate by at least `10 > 1` throughout `[1, \Phi^*(0, 2) + 2]`.
- **Amended formalization**: `isRateOfMetastability_hppaSeq_frac_div` and `isRateOfMetastability_hppaSeq_frac_prod` in [`MainResults.lean`](Papers/arxiv_2001_10040/MainResults.lean) formalize Theorem 4.6 with `(C6_q)` replacing `(C5_q)` and with rate `\widetilde{\Phi^*}` (`phiStarTilde`) in item (ii).

### 2. Formalization Notes and Minor Typographical Slips (`arXiv:2001.10040v4`)

1. **Section 5, line 1075**: When substituting `\delta(k) = 18^4 b^4 (k + 1)^4 + 1` and `\sigma_1(n) = (n + 1)^4` into `\Theta(k) = \sigma_1(\delta(k) + \lceil \ln(3(1 + 5b)(k + 1)) \rceil) + 1`, the inner constant term is `+ 2` rather than `+ 1` as printed in line 1075 (`... + 1 + \lceil \ln(...) \rceil`). Because `2 + \lceil \ln(3(1 + 5b)(k + 1)) \rceil \le 18 b (k + 1) + 1` holds for all `b \ge 1` and `k \in \mathbb{N}`, Proposition 5.1 (`\Theta(k) \le \Theta_0(k)`) holds unchanged (`thetaCor1_ex_le_exThetaZero`, `isRateOfConvergence_ex_hppaSeq_sub_zSeq` in [`Example.lean`](Papers/arxiv_2001_10040/Example.lean)).
2. **Additional minor typographical slips**:
   - Line 597 (`(C2_q)`): prints `\prod_{n=0}^\infty (1 - a_n) = 0` where `\alpha_n` is meant.
   - Line 723 (proof of Proposition 4.2): cites Proposition 4.2 in place of Proposition 4.1.
   - Line 778 (Theorem 4.3(ii)): writes `\Sigma_2` in prose where the display formula (line 779) defines `\Sigma^*(k)`.
3. **Generalization of `\ell`**: Theorem 4.3 (line 770) and Corollary 4.7 (line 975) state `\ell \in \mathbb{N}^*`, whereas lines 622, 694, and the Section 5 application (line 1070) allow `\ell = 0` (`\beta_0 \ge 1`). The formalization states both results for general `l : ℕ` (`1 / ((l : ℝ) + 1) ≤ β₀`).

## Source & Attribution

- **Title**: *Quantitative results on a Halpern-type proximal point algorithm*
- **Author(s)**: Laurentiu Leustean, Pedro Pinto
- **Copyright**: Copyright © 2020 Laurentiu Leustean, Pedro Pinto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.10040 (`arXiv:2001.10040v4`); DOI: https://doi.org/10.1007/s10589-021-00263-w; Computational Optimization and Applications 79, 101–125 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of `main.tex` (`arXiv:2001.10040v4`, Sections 1–5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Upfront scope and formalization notes:

- In Section 4, Theorem 4.6 (`arXiv:2001.10040v4`, lines 920–948) prints `(C5_q)` in place of `(C6_q)`. The formalization proves the amended theorem assuming `(C6_q)` (`isRateOfMetastability_hppaSeq_frac_div`, `isRateOfMetastability_hppaSeq_frac_prod`) and provides a compiling counterexample on `ℝ` (`counterexample_main_theorem_quant_2_literal_C5q`) showing that the literal `(C5_q)` formulation fails; see `## Formalization Notes`.
- In Theorem 4.3 and Corollary 4.7, the assumption `\ell \in \mathbb{N}^*` is strictly generalized to `l : ℕ` (`1 / ((l : ℝ) + 1) ≤ β₀`), matching the `ℓ = 0` application in Section 5.

## Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Sections 1–2 | Quantitative rate definitions (`IsQuasiRateOfConvergence`, `IsRateOfProdZero`), HPPA sequence (`hppaSeq`), conditions `(C0)`–`(C6)`, resolvent identity, iterate bounds, Browder approximants (`browderApproxH`, `zSeq`), metastability rates (`omegaD`, `omegaTilde`), strong convergence of $(z_n)$ | [`Basic.lean`](Papers/arxiv_2001_10040/Basic.lean) |
| Section 3 & Theorem 1.1 | Implications among `(C0)`–`(C3)`, qualitative Xu lemma, finite-step and tail quantitative Xu estimates (`xuSigma`, `xuSigmaTilde`, `xuSigmaStar`, `xuSigmaStarTilde`), Boikanyo–Moroșanu strong convergence (`tendsto_hppaSeq_nearestPointProj`) | [`QuantitativeXu.lean`](Papers/arxiv_2001_10040/QuantitativeXu.lean) |
| Section 4 | Quantitative conditions `(C0_q)`–`(C6_q)`, rates for $\|x_n - z_n\| \to 0$, rates of asymptotic regularity (`main_asymptotic_regularity`), metastability transfer, main metastability theorems under `(C5_q)` and repaired `(C6_q)` + literal-`(C5_q)` counterexample, `(C0^*_q)` variants, zero-error and $L$-metastability corollaries | [`MainResults.lean`](Papers/arxiv_2001_10040/MainResults.lean) |
| Section 5 | Polynomial example schedules (`exAlpha`, `exBeta`), verification of `(C0_q)`–`(C6_q)`, explicit polynomial rates (`exThetaZero`, `exSigma`, `exSigmaStar`, `exDeltaL`), and non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` (`intended_domain_joint_witness_euclidean2`) | [`Example.lean`](Papers/arxiv_2001_10040/Example.lean) |

## Key Formalized Results

- **Qualitative strong convergence (`QuantitativeXu.lean`)**: `tendsto_hppaSeq_nearestPointProj` establishes strong convergence of `hppaSeq A u x₀ α β e` to `Metric.nearestPointProj (MonotoneOperator.zeroSet A) u` for any maximally monotone operator $A$ with nonempty zero set on a real Hilbert space.
- **Quantitative convergence of $\|x_n - z_n\| \to 0$ (`MainResults.lean`)**: `isRateOfConvergence_hppaSeq_sub_zSeq_sum_div`, `isRateOfConvergence_hppaSeq_sub_zSeq_sum_prod`, `isRateOfConvergence_hppaSeq_sub_zSeq_frac_div`, and `isRateOfConvergence_hppaSeq_sub_zSeq_frac_prod`.
- **Rates of asymptotic regularity (`MainResults.lean`)**: `main_asymptotic_regularity` gives uniform effective rates with respect to $J_{\beta_0 A}$, $(J_{\beta_n A})$, and every $J_{\beta_i A}$.
- **Effective metastability & $L$-metastability (`MainResults.lean`)**: `isRateOfMetastability_hppaSeq_sum_div`, `isRateOfMetastability_hppaSeq_sum_prod`, repaired `isRateOfMetastability_hppaSeq_frac_div`, repaired `isRateOfMetastability_hppaSeq_frac_prod`, the four `(C0^*_q)` quasi-rate counterparts, `isRateOfMetastability_hppaSeq_zeroErr_div`, `isRateOfMetastability_hppaSeq_zeroErr_prod`, `isRateOfLMetastability_hppaSeq_zeroErr_div`, and `isRateOfLMetastability_hppaSeq_zeroErr_prod`.
- **Polynomial rates & joint witness (`Example.lean`)**: `isRateOfConvergence_ex_hppaSeq_sub_zSeq`, `example_rate_asympt_reg`, `isRateOfLMetastability_ex_hppaSeq`, and `intended_domain_joint_witness_euclidean2` simultaneously witness all quantitative theorems and polynomial bounds on `EuclideanSpace ℝ (Fin 2)`.
