# Formalization of `arXiv:2012.01670v1`: Kronecker Theta Function and a Decomposition Theorem for Theta Functions I

Lean 4 formalization of Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670v1`).

## Source & Attribution

- **Title**: *Kronecker theta function and a decomposition theorem for theta functions I*
- **Author(s)**: Zhi-Guo Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2012.01670 (`arXiv:2012.01670v1`, version `arXiv:2012.01670v1`); arXiv math.CV (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in `Papers/arxiv_2012_01670/` is enclosed in `namespace Papers.arxiv_2012_01670`.
- **Mathematical Coverage**: Covers 100% of the compiled definitions, propositions, theorems, and numbered identities in `main.tex` (Sections 1–6), built on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`jacobiTheta₂`, `UpperHalfPlane.jacobiOddTheta`, `ModularForm.eta`, `PeriodPair.weierstrassP`, `TauCeti.qPochhammerInf`, `TauCeti.Contour.residue`, `legendreSym`, `jacobiSym`, and `toMeromorphicNFOn`).
- **Source Discrepancies**: Eleven printed equations or intermediate formulas in `arXiv:2012.01670v1` are mathematically false as printed under the paper's standing assumptions; each is refuted by a compiling counterexample on genuine carriers and accompanied by a proof of the repaired identity. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Compiled Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2012_01670.lean`](Papers/arxiv_2012_01670/) | Umbrella re-export of all 17 leaves | Exports `Papers.arxiv_2012_01670` |
| [`RamanujanPsi.lean`](Papers/arxiv_2012_01670/RamanujanPsi.lean) | Sec. 1 Eqs. (1.1)–(1.2), Ramanujan ${}_1\psi_1$ (1.7), (1.8) | `qShiftedFactorial`, `multiQShiftedFactorial`, `hasSum_ramanujan_onePsiOne`, `tsum_ramanujan_onePsiOne`, `tsum_pow_div_one_sub_mul_zpow` |
| [`JacobiTheta.lean`](Papers/arxiv_2012_01670/JacobiTheta.lean) | Sec. 1 nome, Def. 1.1 (`thetadefn`), Prop. 1.2 (`infiniteprod`) | `qParam`, `qPow`, `theta1`–`theta4`, `differentiable_theta1`–`differentiable_theta4`, `theta1_eq_tprod`–`theta4_eq_tprod` |
| [`ThetaPeriods.lean`](Papers/arxiv_2012_01670/ThetaPeriods.lean) | Sec. 1 Props. 1.3–1.4, Def. 1.5, Eqs. (1.3)–(1.6) | `theta1_add_pi`, `theta1_add_pi_mul_tau`, half-period shift table + 2 Prop. 1.4 counterexamples, `fundamentalParallelogram`, `periodLattice`, `piPeriodPair`, `ModPeriodEquiv`, `eta_eq_qPow_mul_tprod`, `deriv_theta1_zero_eq_two_mul_eta_cube` |
| [`KroneckerTheta.lean`](Papers/arxiv_2012_01670/KroneckerTheta.lean) | Sec. 1 Eq. (1.9), Def. 1.6 (`kron:eqn10`), Sec. 2 Eqs. (2.1), (2.3), (2.4) | `hasSum_kronecker_bilateral`, `tsum_kronecker_bilateral`, `isBigO_theta1_sub_deriv_mul_zero`, `kroneckerTheta`, `residue_kroneckerTheta_sub`, `IsCompleteModPeriodPoleSet`, `IsCompleteModPeriodZeroSet`, `IsCompleteModPeriodPoleFamily`, `IsCompleteModPeriodZeroFamily` |
| [`Decomposition.lean`](Papers/arxiv_2012_01670/Decomposition.lean) | Sec. 1–2 Thms. 1.7–1.8 (`liumainthm:a`, `liumainthm:b`) | `differentiable_toMeromorphicNFOn_of_order_nonneg`, `kronecker_decomposition`, `theta3_meromorphic_decomposition` |
| [`QuotientDecomposition.lean`](Papers/arxiv_2012_01670/QuotientDecomposition.lean) | Sec. 1–2 Thms. 1.9–1.10 (`liumainthm:c`, `liumainthm:d`), Sec. 5 Thm. 5.1 (`decomthm`) | `elliptic_decomposition`, `sum_residue_eq_zero_of_elliptic`, `elliptic_quotient_decomposition`, `theta1_quotient_decomposition`, `theta3_quotient_decomposition` |
| [`LogDerivTheta.lean`](Papers/arxiv_2012_01670/LogDerivTheta.lean) | Sec. 6 Eqs. (6.5)–(6.6) (`Kiepert:eqn5`, `Kiepert:eqn6`), logarithmic-derivative identities | `deriv_theta1_div_neg`–`deriv_theta4_div_neg`, `hasSum_logDeriv_theta1`, `hasSum_logDeriv_theta4`, `deriv_theta1_div_sub_deriv_theta4_div_two_mul` |
| [`SpecialThetaEta.lean`](Papers/arxiv_2012_01670/SpecialThetaEta.lean) | Sec. 6.2–6.3 special-value $\eta$-quotients | `theta1_pi_div_three_eq_eta`, `theta1_two_pi_div_three_eq_eta`, `theta2_pi_div_four_eq_eta`, `theta4_pi_div_four_eq_eta`, `theta4_pi_div_three_two_mul_eq_eta`, `theta1_pi_div_five_mul_two_pi_div_five`, `theta1_pi_mul_tau_five_mul_two` |
| [`HalfPeriodIdentities.lean`](Papers/arxiv_2012_01670/HalfPeriodIdentities.lean) | Sec. 1 Thm. 1.11, Eq. (1.23); Sec. 3 Thms. 3.1, 3.3, Prop. 3.2, Eqs. (3.1)–(3.11) | `theta_half_period_decomposition`, `theta_half_period_sum_eq_zero`, `prod_theta1_sub_prod_theta2_add_prod_theta3_sub_prod_theta4_eq_zero`, `theta_triple_modulus_identity`, `theta_triple_modulus_source_denom_counterexample`, `theta1_multiplier_decomposition`, `sin_mul_div_sin_eq_sum` |
| [`OddMultiplierSums.lean`](Papers/arxiv_2012_01670/OddMultiplierSums.lean) | Sec. 3 Thms. 3.4–3.7, Eqs. (3.12)–(3.19) | `odd_theta1_pow_nat_mul_tau_sum`, `odd_sum_neg_one_pow_exp_mul_theta1_pow_eq_zero`, `odd_theta3_div_theta1_nat_mul_tau_sum`, `odd_theta4_div_theta1_nat_mul_tau_sum`, `odd_theta1_div_theta3_nat_mul_tau_sum`, `odd_theta1_tau_div_nat_sum`, `odd_theta1_pow_tau_div_nat_sum`, `odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs`, `odd_sum_neg_one_pow_theta1_pow_mul_qPow_eq_zero` |
| [`AdditionFormula.lean`](Papers/arxiv_2012_01670/AdditionFormula.lean) | Sec. 4 Thms. 4.1–4.3, Eqs. (4.1)–(4.11) | `theta_addition_formula_poly`, `theta_addition_formula`, `theta_addition_formula_const_eq`, `theta_addition_formula_printed_counterexample`, `isBigO_weierstrassP_sub_one_div_sq`, `weierstrassP_theta1_addition`, `weierstrassP_sub_weierstrassP_eq`, `theta1_five_var_addition`, `theta1_weierstrass_three_term`, `theta3_theta4_addition` |
| [`WinquistAddition.lean`](Papers/arxiv_2012_01670/WinquistAddition.lean) | Sec. 4 Thm. 4.4 (`addthm:app3`, Winquist identity) | `winquist_theta_identity` |
| [`RamanujanEisenstein.lean`](Papers/arxiv_2012_01670/RamanujanEisenstein.lean) | Sec. 6.2 Thm. 6.2 (`decomthm:app2`), Eqs. (6.7)–(6.8) | `legendreSym_five_eq_jacobiSym`, `theta1_five_mul_meromorphic_decomposition`, `ramanujan_lambert_theta1_five`, `theta1_five_tau_meromorphic_decomposition`, `ramanujan_lambert_theta1_five_tau` |
| [`QuintupleCarlitz.lean`](Papers/arxiv_2012_01670/QuintupleCarlitz.lean) | Sec. 6.1 Thm. 6.1 (`Kiepert:eqn1`–`eqn4`); Sec. 6.3 Thm. 6.4 (`Carlitzthm`, `Kiepert:eqn22`–`eqn30`) | `half_period_quotient_logDeriv_decomposition`, `half_period_sub_neg_eq`, `theta4_three_mul_quintuple_sum`, `theta4_three_mul_quintuple_sum_source_erratum`, `kiepert_quintuple_product`, `carlitz_lambert_theta1_three`, `carlitz_eta_quotient`, `glaisherEisenstein`, `theta1_cube_cubic_sum_eq_glaisherEisenstein_mul_theta1` |
| [`RamanujanLimits.lean`](Papers/arxiv_2012_01670/RamanujanLimits.lean) | Sec. 6.2 part 1, Eqs. (6.9)–(6.17) | `ramanujan_lambert_eta_quotient_five_num`, `ramanujan_lambert_eta_quotient_five_den`, `ramanujan_lambert_theta2_five`, `shen_lambert_eta_quotient_ten_sq_den`, `ramanujan_lambert_eta_quotient_fifteen`, `ramanujan_lambert_eta_quotient_twenty`, `ramanujan_lambert_theta2_five_tau`, `ramanujan_lambert_mod5_char_three_eta`, `ramanujan_lambert_mod5_eta_cube`, plus 3 counterexamples |
| [`RamanujanHalfModulus.lean`](Papers/arxiv_2012_01670/RamanujanHalfModulus.lean) | Sec. 6.2 part 2, Thm. 6.3 (`decomthm:app3`), Eqs. (6.18)–(6.21) | `ramanujan_half_modulus_lambert_theta4_theta1`, `shen_half_modulus_eta_quotient`, `ramanujan_half_modulus_eta_quotient_thirty`, `kiepert_eqn20_source_counterexample`, `ramanujan_half_modulus_eta_quotient_forty` |
| [`ShenLambert.lean`](Papers/arxiv_2012_01670/ShenLambert.lean) | Sec. 6.4 Thms. 6.5–6.6, Eqs. (6.31)–(6.35) | `two_mul_theta1_two_mul_theta4_two_mul`, `two_mul_theta1_two_mul_sq_source_counterexample`, `theta1_half_mul_theta2_half`, `shen_lambert_cot`, `shen_lambert_cos_add`, `shen_eqn2_source_counterexample`, `shen_lambert_cos_sub`, `shen_lambert_csc`, `liu_lambert_jell12` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2012_01670'
```

## Formalization Notes

This document records the printed statement and derivation discrepancies identified in Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670v1`, `main.tex`), together with verified Lean 4 counterexamples on genuine carriers and the corresponding repaired theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 1.4 (, `main.tex` lines 130–131)

- **Printed equations**:
  $$\theta_2(z + \pi\tau/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_4(z \mid \tau), \qquad \theta_3(z + (\pi + \pi\tau)/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau).$$
- **Discrepancy**: In both displayed lines, the left-hand theta index is misprinted for $\theta_1$. The actual half-period shifts of $\theta_2$ and $\theta_3$ are $\theta_2(z + \pi\tau/2 \mid \tau) = q^{-1/8} e^{-iz} \theta_3(z \mid \tau)$ and $\theta_3(z + (\pi + \pi\tau)/2 \mid \tau) = i q^{-1/8} e^{-iz} \theta_1(z \mid \tau)$.
- **Counterexamples** (`ThetaPeriods.lean`): At $\tau = i, z = 0$, both printed relations fail (`theta2_add_pi_mul_tau_div_two_ne_source_rhs`, `theta3_add_pi_add_pi_mul_tau_div_two_ne_source_rhs`).
- **Repaired theorems** (`ThetaPeriods.lean`): `theta1_add_pi_mul_tau_div_two`, `theta1_add_pi_add_pi_mul_tau_div_two`, `theta2_add_pi_mul_tau_div_two`, `theta3_add_pi_add_pi_mul_tau_div_two`.

### 2. Equation (3.5) (, `main.tex` line 397)

- **Printed equation**: The first denominator on the right-hand side is printed as $\theta_1(2z \mid 2\tau)$.
- **Discrepancy**: Applying Theorem 1.11 to $f(z) = \theta_1(z + y \mid \tau)\,\theta_1(3z \mid 3\tau)$ produces the denominator $\theta_1(2z \mid \tau)$ rather than $\theta_1(2z \mid 2\tau)$.
- **Counterexample** (`HalfPeriodIdentities.lean`): At $\tau = i, z = y = \pi/4$, where both $\theta_1(\pi/2 \mid i)$ and $\theta_1(\pi/2 \mid 2i)$ are nonzero, the printed identity fails (`theta_triple_modulus_source_denom_counterexample`).
- **Repaired theorem** (`HalfPeriodIdentities.lean`): `theta_triple_modulus_identity`.

### 3. Theorem 3.7, Eq. (3.18) (, , `main.tex` line 526)

- **Printed equation**: The left-hand denominator is printed as $\theta_1'(0 \mid \tau)\,\theta_1(z \mid \tau/n)\,\theta_1(y/n \mid \tau/n)$.
- **Discrepancy**: Choosing $F(z) = \theta_1^n(z + y/n \mid \tau)$ and $G(z) = \theta_1(z \mid \tau/n)$ in Theorem 1.9 leaves $F(k\pi\tau/n) = \theta_1^n((y + k\pi\tau)/n \mid \tau)$ uncancelled on the right-hand side, so the factor $\theta_1(y/n \mid \tau/n)$ in the left-hand denominator is extraneous (and vanishes in the $y = \pi, n = 1$ specialization Eq. (3.19)).
- **Counterexample** (`OddMultiplierSums.lean`): At $n = 1, \tau = i, z = y = \pi/4$, with all denominators nonzero, the printed equality fails (`odd_theta1_pow_tau_div_nat_source_lhs_ne_rhs`).
- **Repaired theorem** (`OddMultiplierSums.lean`): `odd_theta1_pow_tau_div_nat_sum`.

### 4. Theorem 4.1, Eq. (4.1) (, , `main.tex` lines 543–544)

- **Printed equations**:
  $$F(z) = F(z + \pi) = q e^{(2\alpha + 4)iz} F(z + \pi\tau), \qquad G(z) = G(z + \pi) = q e^{(2\alpha + 4)iz} G(z + \pi\tau).$$
- **Discrepancy**: The variables $z$ and $\alpha$ in the exponential factor are transposed; the intended quasi-period multiplier is $q e^{(4z + 2\alpha)i}$, matching line 554 of the proof ($f(z + \pi\tau) = e^{-2\alpha i} f(z)$ for $f(z) = F(z)/(\theta_1(z-x \mid \tau)\theta_1(z+x \mid \tau))$) and all applications in Theorems 4.2–4.4.
- **Counterexample** (`AdditionFormula.lean`): At $\tau = i, \alpha = 1$, the entire functions $F(z) = e^{iz}\,\theta_1(z \mid i)\,\theta_1(z - \pi/6 \mid i)\,\theta_1(z - \pi/3 \mid i)$ and $G(z) = e^{iz}\,\theta_1(z - \pi/4 \mid i)^2\,\theta_1(z \mid i)$ satisfy the printed functional equations globally, yet no constant $C \in \mathbb{C}$ satisfies Eq. (4.2) (`theta_addition_formula_printed_counterexample`).
- **Repaired theorems** (`AdditionFormula.lean`): `theta_addition_formula_poly`, `theta_addition_formula`, `theta_addition_formula_const_eq`.

### 5. Section 6.1, unnumbered display (`main.tex` line 734)

- **Printed equation**:
  $$e^{iz}\theta_4(3z + \pi\tau/2 \mid 3\tau) - e^{-iz}\theta_4(3z - \pi\tau/2 \mid 3\tau) = 2 \sum_{n=-\infty}^\infty (-1)^n q^{n(3n+1)/2} \cos((6n+1)z).$$
- **Discrepancy**: The left-hand side carries a minus sign instead of a plus sign between the two $\theta_4$ terms.
- **Counterexample** (`QuintupleCarlitz.lean`): At $\tau = i, z = 0$, the printed left-hand side vanishes while the right-hand side equals $2(q; q)_\infty \ne 0$ (`theta4_three_mul_quintuple_sum_source_erratum`).
- **Repaired theorem** (`QuintupleCarlitz.lean`): `theta4_three_mul_quintuple_sum`.

### 6. Section 6.2, Eq. (6.13) (, `main.tex` line 843)

- **Printed equation**:
  $$1 + \sum_{n=1}^\infty (-1)^n \left(\frac{n}{15}\right) \frac{n q^n}{1 - q^n} = \frac{\eta(\tau)\eta(6\tau)\eta(10\tau)\eta(15\tau)}{\eta(2\tau)\eta(30\tau)}.$$
- **Discrepancy**: Evaluating Eq. (6.11) at $z = \pi/3$ introduces $\sin(2n\pi/3) = \frac{\sqrt{3}}{2}\left(\frac{n}{3}\right)$ without a factor $n$ inside the summand.
- **Counterexample** (`RamanujanLimits.lean`): At $\tau = i$, the $n$-weighted series differs from the $\eta$-quotient (`kiepert_eqn13_source_counterexample`).
- **Repaired theorem** (`RamanujanLimits.lean`): `ramanujan_lambert_eta_quotient_fifteen`.

### 7. Section 6.2, Eq. (6.14) (, `main.tex` line 850)

- **Printed equation**:
  $$1 + \sum_{n=0}^\infty (-1)^n \left(\frac{2n+1}{5}\right) \frac{(2n+1) q^{2n+1}}{1 - q^{2n+1}} = \frac{\eta(2\tau)\eta(4\tau)\eta(5\tau)\eta(10\tau)}{\eta(\tau)\eta(20\tau)}.$$
- **Discrepancy**: Evaluating Eq. (6.11) at $z = \pi/4$ yields $\sin(2m\pi/4) = \sin(m\pi/2)$ without the factor $2n+1$ in the summand.
- **Counterexample** (`RamanujanLimits.lean`): At $\tau = i$, the $(2n+1)$-weighted series differs from the $\eta$-quotient (`kiepert_eqn14_source_counterexample`).
- **Repaired theorem** (`RamanujanLimits.lean`): `ramanujan_lambert_eta_quotient_twenty`.

### 8. Section 6.2, Eq. (6.17) (, `main.tex` line 871)

- **Printed equation**:
  $$\sum_{n=1}^\infty (-1)^{n-1} \frac{n(q^n - q^{2n} - q^{3n} + q^{4n})}{1 - q^{5n}} = \frac{\eta^3(2\tau)\eta(5\tau)\eta^2(10\tau)}{\eta^2(2\tau)}.$$
- **Discrepancy**: Letting $z \to 0$ after dividing Eq. (6.15) by $z$ yields $\eta^3(\tau)$ rather than $\eta^3(2\tau)$ in the numerator (note that the unsimplified fraction $\eta^3(2\tau)/\eta^2(2\tau)$ would collapse to $\eta(2\tau)$).
- **Counterexample** (`RamanujanLimits.lean`): At $\tau = i$, the printed identity fails (`kiepert_eqn17_source_counterexample`).
- **Repaired theorem** (`RamanujanLimits.lean`): `ramanujan_lambert_mod5_eta_cube`.

### 9. Section 6.2, Eq. (6.20) (, `main.tex` line 890)

- **Printed equation**:
  $$\sum_{n=1}^\infty \left(\frac{n}{15}\right) \frac{n q^n}{1 - q^{2n}} = \frac{\eta(2\tau)\eta(3\tau)\eta(5\tau)\eta(30\tau)}{\eta(\tau)\eta(15\tau)}.$$
- **Discrepancy**: Setting $z = \pi/3$ in Theorem 6.3 yields $\sum_{n=1}^\infty \left(\frac{n}{15}\right) \frac{q^n}{1 - q^{2n}}$ without the factor $n$ in the summand.
- **Counterexample** (`RamanujanHalfModulus.lean`): At $\tau = i$, the $n$-weighted identity fails (`kiepert_eqn20_source_counterexample`).
- **Repaired theorem** (`RamanujanHalfModulus.lean`): `ramanujan_half_modulus_eta_quotient_thirty`.

### 10. Section 6.4, proof of Theorem 6.5 (`main.tex` line 971)

- **Printed equation**: $2\theta_1(y \mid 2\tau)\,\theta_1(y \mid 2\tau) = \theta_2(0 \mid \tau)\,\theta_1(y \mid \tau)$.
- **Discrepancy**: The second left-hand factor is $\theta_4(y \mid 2\tau)$ rather than $\theta_1(y \mid 2\tau)$.
- **Counterexample** (`ShenLambert.lean`): At $\tau = i, y = \pi i$, $\theta_1(\pi i \mid i) = 0$ whereas $2\theta_1(\pi i \mid 2i)^2 \ne 0$ (`two_mul_theta1_two_mul_sq_source_counterexample`).
- **Repaired theorem** (`ShenLambert.lean`): `two_mul_theta1_two_mul_theta4_two_mul`.

### 11. Section 6.4, Theorem 6.6, Eq. (6.32) (, , `main.tex` line 1001)

- **Printed equation**:
  $$1 + 2\sum_{n=1}^\infty \frac{q^{n/2}}{1 + q^n} (\cos 2nx + \cos 2ny) = \theta_3(0 \mid \tau)\theta_4(0 \mid \tau)\frac{\theta_4(x + y \mid \tau)\theta_4(x - y \mid 2\tau)}{\theta_4(x \mid \tau)\theta_4(y \mid \tau)}.$$
- **Discrepancy**: The first numerator factor is $\theta_4(x + y \mid 2\tau)$ rather than $\theta_4(x + y \mid \tau)$ (matching Shen [Eq. (1.11)]).
- **Counterexample** (`ShenLambert.lean`): At $\tau = i, x = y = \pi/4$ (satisfying $|\mathrm{Im}(\pi/4)| < \pi\,\mathrm{Im}(i)/2$), the printed identity fails (`shen_eqn2_source_counterexample`).
- **Repaired theorem** (`ShenLambert.lean`): `shen_lambert_cos_add`.
