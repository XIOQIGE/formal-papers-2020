# Formalization of arXiv:2011.00772

Lean 4 formalization of Ashish Verma, Ravi Dwivedi, and Vivek Sahai,
*Some extended hypergeometric matrix functions and their fractional calculus*,
`arXiv:2011.00772` (2020).

## Scope & Verification

All definitions, integral representations, fractional-calculus formulas, generating relations,
formalization notes counterexamples, and intended-domain non-vacuity witnesses are formalized in
`namespace Papers.arxiv_2011_00772` on complex square matrices `Matrix n n ℂ` (equipped with
the operator C\*-algebra norm from `Mathlib.Analysis.CStarAlgebra.Matrix` and the Riesz–Dunford
holomorphic functional calculus from `PaperLib.Analysis.HolomorphicMatrix.Basic`), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

Seven minor discrepancies in the compiled source `main.tex`
(missing matrix commutation assumptions, a missing `e^{zt}` factor in eq. (2.15), a wrong fifth
argument and duplicated Gamma ratio in Theorem 4.5, and an insufficient convergence condition in
Theorem 5.1) are documented in [Formalization Notes](#formalization-notes), each accompanied by a compiling
counterexample in `Counterexamples.lean` and a sharp amended theorem. Section 6 (*Conclusion*)
contains prose commentary only and introduces no additional mathematical claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2011_00772.lean`](Papers/arxiv_2011_00772/) | Top-level umbrella re-exporting all modules |
| [`Defs.lean`](Papers/arxiv_2011_00772/Defs.lean) | Core definitions (`IsPositiveStable`, `matrixPow`, `matrixPochhammer`, `matrixGamma`, `matrixGammaInv`, `gammaRatio`, `matrixBeta`, `extMatrixBeta`, `extGaussHyp`, `extKummerHyp`, `extAppellF1`, `extAppellF2`, `extLauricellaFD3`, `extRLDerivNeg`, `extRLDeriv`) and unfolding APIs |
| [`MatrixAnalysis.lean`](Papers/arxiv_2011_00772/MatrixAnalysis.lean) | Functional-calculus and commutation laws, Gelfand exponential decay for positive stable matrices, integrability and shift bounds for `extMatrixBetaIntegrand`, matrix binomial series (eq. (3.6)), and Euler-type integral representations of `extGaussHyp` (eq. (2.14)) and `extKummerHyp` (repaired eq. (2.15)) |
| [`IntegralReps.lean`](Papers/arxiv_2011_00772/IntegralReps.lean) | Section 3: double-series binomial identity (eq. (3.10)) and integral representations for `F₁` (Theorem 3.1), `F₂` (Theorem 3.2), and `F_D^(3)` (Theorem 3.3) |
| [`FractionalCalculus.lean`](Papers/arxiv_2011_00772/FractionalCalculus.lean) | Section 4: extended Riemann–Liouville fractional derivatives of matrix powers, binomial products, and `extGaussHyp` (Theorems 4.1–4.5) |
| [`GeneratingFunctions.lean`](Papers/arxiv_2011_00772/GeneratingFunctions.lean) | Section 5: generating relations for `extGaussHyp` in terms of `extGaussHyp` (Theorem 5.1) and `extAppellF1` (Theorem 5.2) |
| [`Counterexamples.lean`](Papers/arxiv_2011_00772/Counterexamples.lean) | Compiling counterexamples for all 7 entries in `## Formalization Notes` and the non-diagonal `2 × 2` Jordan-block non-vacuity witness `nonvacuity_nondiagonal_2x2` |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2011_00772` | Notes |
|:--- |:--- |:--- |
| Sec. 2 defs (–, L50–111) | `IsPositiveStable`, `matrixPow`, `matrixPochhammer`, `matrixGamma`, `matrixGammaInv`, `matrixBeta`, `extMatrixBeta`, `extGaussHyp`, `extKummerHyp` | Canonical `Matrix n n ℂ` + `Matrix.analyticCalc` |
| Eq. (2.5) (, L74) | `IsPositiveStable.matrixPochhammer_eq_gamma` | Proved via holomorphic functional calculus |
| Eq. (2.14) (, L115–116) | `extGaussHyp_eq_integral` | Proved on `‖z‖ < 1` |
| Eq. (2.15) (, L119–120) | `extKummerHyp_eq_integral`, `counterexample_extKummerHyp_eq_2_15` | Repaired missing `exp (z * t)`; see `## Formalization Notes` #1 |
| Sec. 3 defs (–, L125–141) | `gammaRatio`, `extAppellF1`, `extAppellF2`, `extLauricellaFD3` | Exact series definitions |
| Eq. (3.6) (, L157) | `hasSum_matrixPochhammer_mul_pow` | Matrix binomial series on `‖w‖ < 1` |
| Theorem 3.1 (, L143–149) | `extAppellF1_eq_integral`, `extAppellF1_eq_integral_comm`, `counterexample_thm_3_1_factor_order` | Proof order unconditional; statement order repaired with `Commute B X`, `Commute B' X` (`## Formalization Notes` #2) |
| Theorem 3.2 (, , L166–173) | `extAppellF2_eq_integral` | Generalizes commutation to `Commute B' X`, `Commute C' X` on `‖z‖ + ‖w‖ < 1` |
| Theorem 3.3 (, L193–200) | `extLauricellaFD3_eq_integral` | Proved on `‖z‖ < 1`, `‖w‖ < 1`, `‖v‖ < 1` |
| Definition 4.1 (, , L224–236) | `extRLDerivNeg`, `extRLDeriv`, `extRLDeriv_of_re_neg`, `extRLDeriv_of_mem_Ioo` | Integral and `iteratedDeriv` branches |
| Theorem 4.1 (, L239–244) | `extRLDeriv_matrixPow` | Proved for `μ.re < 0`, `z ≠ 0` |
| Theorem 4.2 (, , L256–262) | `extRLDeriv_pow_mul_oneSubPow`, `counterexample_thm_4_2_noncommuting` | Repaired with `Commute A B`, `Commute A X` (`## Formalization Notes` #3) |
| Theorem 4.3 (, , L277–282) | `extRLDeriv_pow_mul_twoBinomial`, `counterexample_thm_4_3_noncommuting` | Repaired with `Commute B X`, `Commute B' X` (`## Formalization Notes` #4) |
| Theorem 4.4 (, L283–288) | `extRLDeriv_pow_mul_threeBinomial`, `counterexample_thm_4_4_noncommuting` | Repaired with `Commute B X`, `Commute B' X`, `Commute B'' X` (`## Formalization Notes` #4) |
| Theorem 4.5 (, L289–293) | `extRLDeriv_extGaussHyp`, `counterexample_thm_4_5_scalar` | Repaired 5th argument, Gamma factor, domain, and commutations (`## Formalization Notes` #5) |
| Theorem 5.1 (, L295–299) | `hasSum_extGaussHyp_generating`, `tsum_extGaussHyp_generating`, `counterexample_thm_5_1_divergence` | Repaired convergence condition `‖z‖ + ‖t‖ < 1` (`## Formalization Notes` #6) |
| Theorem 5.2 (, L315–320) | `hasSum_extGaussHyp_generating_F1`, `tsum_extGaussHyp_generating_F1`, `counterexample_thm_5_2_noncommuting` | Repaired with `‖z‖ < 1` and pairwise commutation (`## Formalization Notes` #7) |
| Joint non-vacuity | `nonvacuity_nondiagonal_2x2` | Non-diagonal `2 × 2` Jordan-block witness |

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex`
of Ashish Verma, Ravi Dwivedi, and Vivek Sahai, *Some extended hypergeometric matrix functions
and their fractional calculus*, `arXiv:2011.00772` (2020). Every discrepancy documented here is
accompanied by a compiling counterexample theorem in
`Papers/arxiv_2011_00772/Counterexamples.lean` and a sharp amended theorem in the corresponding
formalization module, all proved under standard Lean axioms.

---

### 1. Missing `e^{zt}` factor in the integral representation of `\phi^{(\mathbb{X})}(B; C; z)` (Eq. (2.15), , `main.tex:119-120`)

- **Compiled statement**: Equation (2.15) (, `main.tex:119-120`) writes
  `(\int_0^1 t^{B-I}(1-t)^{C-B-I} \exp(-\mathbb{X}/(t(1-t)))\,dt)\,\Gamma(C)\Gamma^{-1}(B)\Gamma^{-1}(C-B)`
  for `\phi^{(\mathbb{X})}(B; C; z)`, omitting the exponential factor `e^{zt}` inside the integral.
  Without `e^{zt}`, the right-hand side is independent of `z` and equals `\phi^{(\mathbb{X})}(B; C; 0)`.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_extKummerHyp_eq_2_15` (`Fin 1`,
  `B = 1`, `C = 2 • 1`, `X = 1`, `z = 1`).
- **Formalization**: `Papers.arxiv_2011_00772.extKummerHyp_eq_integral` in
  `Papers/arxiv_2011_00772/MatrixAnalysis.lean` restores the factor `Complex.exp (z * t)`.

---

### 2. Factor ordering of `\exp(-\mathbb{X}/(u(1-u)))` in Theorem 3.1 (, `main.tex:143-149`)

- **Compiled statement**: Theorem 3.1 (, `main.tex:143-149`) assumes that `A, C, \mathbb{X}`
  commute with each other and `CB = BC`, `CB' = B'C`, without assuming `B\mathbb{X} = \mathbb{X}B` or
  `B'\mathbb{X} = \mathbb{X}B'`. The statement (lines 146–147) places `\exp(-\mathbb{X}/(u(1-u)))`
  to the right of `(1-zu)^{-B}(1-wu)^{-B'}`, whereas the defining series (eq. (3.1), line 128)
  and the proof's final display (eq. (3.7), lines 161–162) place `\exp(-\mathbb{X}/(u(1-u)))` to
  the left of `(1-zu)^{-B}(1-wu)^{-B'}`. When `B` and `\mathbb{X}` do not commute, the two
  integrals differ.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_thm_3_1_factor_order` (`Fin 2`,
  `A = B' = 1`, `C = 2 • 1`, `X = diag(1, 2)`, `B = !![1, 1; 0, 1]`, `z = 1/2`, `w = 0`),
  satisfying all literal hypotheses of Theorem 3.1.
- **Formalization**:
  - `Papers.arxiv_2011_00772.extAppellF1_eq_integral` (`IntegralReps.lean`) proves the proof's
    factor order (eq. (3.7)) with no commutation assumptions beyond `IsPositiveStable X`.
  - `Papers.arxiv_2011_00772.extAppellF1_eq_integral_comm` (`IntegralReps.lean`) proves the
    statement's literal factor order under the additional hypotheses `Commute B X` and
    `Commute B' X`.

---

### 3. Missing commutation hypotheses in Theorem 4.2 (, eq. , `main.tex:256-262`)

- **Compiled statement**: Theorem 4.2 (, `main.tex:256-262`) states
  `D_z^{\lambda-\mu,\mathbb{X}}\{z^{A-I}(1-z)^{-B}\} = \Gamma(A)\Gamma^{-1}(A+(\mu-\lambda)I)\,z^{A+(\mu-\lambda-1)I}\,F^{(\mathbb{X})}(B,A;A+(\mu-\lambda)I;z)`
  without assuming that `A` commutes with `B` or `\mathbb{X}`. Because `F^{(\mathbb{X})}` places
  `(1-uz)^{-B}` to the left of `u^{A-I}` and places `\Gamma(A+(\mu-\lambda)I)\Gamma^{-1}(A)` on
  the right of the integral, canceling `\Gamma(A)\Gamma^{-1}(A+(\mu-\lambda)I)` from the left
  requires `A` to commute with `B` and `\mathbb{X}`.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_thm_4_2_noncommuting` (`Fin 2`,
  `A = diag(1, 2)`, `B = 1`, `X = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`, `z = 1/2`), satisfying
  all literal hypotheses of Theorem 4.2.
- **Formalization**: `Papers.arxiv_2011_00772.extRLDeriv_pow_mul_oneSubPow` (`FractionalCalculus.lean`)
  proves Theorem 4.2 with `Commute A B` and `Commute A X`.

---

### 4. Missing commutation with `\mathbb{X}` in Theorems 4.3 (, `main.tex:277-282`) and 4.4 (, `main.tex:283-288`)

- **Compiled statements**: Theorems 4.3 and 4.4 place
  `\exp(-\mathbb{X}/(u(1-u)))` on the right of the binomial factors inside `D_z^{\lambda-\mu,\mathbb{X}}`,
  whereas `F_1` and `F_D^{(3)}` place `\exp(-\mathbb{X}/(u(1-u)))` on the left of `(1-azu)^{-B}`,
  `(1-bzu)^{-B'}`, and `(1-czu)^{-B''}`. Neither theorem assumes that `\mathbb{X}` commutes with
  `B`, `B'`, or `B''`.
- **Counterexamples**: `Papers.arxiv_2011_00772.counterexample_thm_4_3_noncommuting` and
  `Papers.arxiv_2011_00772.counterexample_thm_4_4_noncommuting` (`Fin 2`, `A = B' = B'' = 1`,
  `C = 2 • 1`, `X = diag(1, 2)`, `B = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`, `a = 1`, `b = c = 0`,
  `z = 1/2`), satisfying all literal hypotheses of Theorems 4.3 and 4.4.
- **Repairs**: `Papers.arxiv_2011_00772.extRLDeriv_pow_mul_twoBinomial` and
  `Papers.arxiv_2011_00772.extRLDeriv_pow_mul_threeBinomial` (`FractionalCalculus.lean`) prove
  Theorems 4.3 and 4.4 under `Commute B X`, `Commute B' X` (and `Commute B'' X` for Theorem 4.4).

---

### 5. Fifth argument, Gamma prefactor, and domain in Theorem 4.5 (, `main.tex:289-293`)

- **Compiled statement**: Theorem 4.5 (, `main.tex:289-293`) writes
  `D_z^{\lambda-\mu,\mathbb{X}}\{z^{B'-I}(1-z)^{-A} F^{(\mathbb{X})}(A,B;C;\frac{x}{1-z})\} = \frac{z^{B'+(\mu-\lambda-1)I}}{\Gamma(\mu-\lambda)} F_2(A,B,B';C,\mu I;x,z;\mathbb{X}) \Gamma\binom{C}{B,C-B}`
  for `|\frac{x}{1-z}| < 1` (also referencing an undefined matrix `C'` in the hypothesis
  "`C'-B'` are positive stable"). Even in the `1 × 1` scalar case, there are two discrepancies:
  1. In the double integral for the left-hand side, the `(1-v)` exponent is `\mu - \lambda - 1`,
     matching `C' - B' = (\mu - \lambda)I`, i.e. `C' = B' + (\mu - \lambda)I` rather than `\mu I`
     (which coincides only when `B' = \lambda I`).
  2. Since `F_2` already carries `\Gamma\binom{C}{B,C-B}` and `\Gamma(C')\Gamma^{-1}(B')\Gamma^{-1}(C'-B')`,
     multiplying `F_2` on the right by `\frac{1}{\Gamma(\mu-\lambda)}\Gamma\binom{C}{B,C-B}`
     duplicates `\Gamma\binom{C}{B,C-B}` and fails to cancel `\Gamma(B'+(\mu-\lambda)I)\Gamma^{-1}(B')`.
     The exact right-hand factor is `\Gamma(B')\Gamma^{-1}(B'+(\mu-\lambda)I)`.
  Additionally, convergence of both the inner `F^{(\mathbb{X})}(A,B;C;x/(1-vz))` along `v \in (0,1)`
  and the `F_2` double series requires `|x| + |z| < 1`, and matrix reordering requires `A` to
  commute with `B'` and `X` to commute with `B, B', C`.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_thm_4_5_scalar` (`Fin 1`,
  `A = B = B' = X = 1`, `C = 3 • 1`, `lam = 1`, `μ = 2`, `x = 0`, `z = 1/2`), where `B' = \lambda I`
  so `C' = \mu I = 2 • 1` satisfies every literal hypothesis including `C' - B' > 0`, yet the
  literal right-hand side differs from the left-hand side by a factor of `2`.
- **Formalization**: `Papers.arxiv_2011_00772.extRLDeriv_extGaussHyp` (`FractionalCalculus.lean`) proves
  the corrected identity
  `D_z^{\lambda-\mu,\mathbb{X}}\{z^{B'-I}(1-z)^{-A} F^{(\mathbb{X})}(A,B;C;\frac{x}{1-z})\} = z^{B'+(\mu-\lambda-1)I} F_2(A,B,B';C,B'+(\mu-\lambda)I;x,z;\mathbb{X}) \Gamma(B')\Gamma^{-1}(B'+(\mu-\lambda)I)`
  on `‖x‖ + ‖z‖ < 1`.

---

### 6. Convergence condition in Theorem 5.1 (, `main.tex:295-299`)

- **Compiled statement**: Theorem 5.1 (, `main.tex:295-299`) states the generating
  relation `\sum_{n=0}^{\infty} \frac{(A)_n}{n!} F^{(\mathbb{X})}(A+nI, B; B+(\mu-\lambda)I; z) t^n = (1-t)^{-A} F^{(\mathbb{X})}(A, B; B+(\mu-\lambda)I; \frac{z}{1-t})`
  under the single inequality `|z| < |1 - t|`. This allows `|t| \ge 1` (for instance `z = 0, t = 2`),
  for which the left-hand series diverges while the right-hand side is nonzero.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_thm_5_1_divergence` (`Fin 1`,
  `A = B = X = 1`, `lam = 1`, `μ = 2`, `z = 0`, `t = 2`), showing `‖z‖ < ‖1 - t‖`, non-summability
  of the series, and inequality of the `tsum` and right-hand side.
- **Formalization**: `Papers.arxiv_2011_00772.hasSum_extGaussHyp_generating` and
  `Papers.arxiv_2011_00772.tsum_extGaussHyp_generating` (`GeneratingFunctions.lean`) prove
  absolute convergence and the generating identity on `‖z‖ + ‖t‖ < 1`.

---

### 7. Missing commutation hypotheses (and `|z| < 1`) in Theorem 5.2 (, `main.tex:315-320`)

- **Compiled statement**: Theorem 5.2 (, `main.tex:315-320`) states the generating
  relation linking `F^{(\mathbb{X})}(B-nI, A; A+(\mu-\lambda)I; z)` and
  `F_1(A, B, B'; A+(\mu-\lambda)I; z, \frac{-zt}{1-t}; \mathbb{X})` for `|t| < \frac{1}{1+|z|}`
  without assuming commutation among `A, B, B', \mathbb{X}` (or `|z| < 1`, which is not implied
  by `|t| < \frac{1}{1+|z|}` when `t = 0`). Even at `t = 0` and `z = 1/2`, the left-hand side
  places `\Gamma(A+(\mu-\lambda)I)\Gamma^{-1}(A)\Gamma^{-1}((\mu-\lambda)I)` on the right of the
  integral (`F^{(\mathbb{X})}`), whereas the right-hand side places it on the left (`F_1`), so the
  two sides disagree whenever `A` and `\mathbb{X}` do not commute.
- **Counterexample**: `Papers.arxiv_2011_00772.counterexample_thm_5_2_noncommuting` (`Fin 2`,
  `A = diag(1, 2)`, `B = B' = 1`, `X = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`, `z = 1/2`, `t = 0`),
  satisfying all literal hypotheses of Theorem 5.2.
- **Formalization**: `Papers.arxiv_2011_00772.hasSum_extGaussHyp_generating_F1` and
  `Papers.arxiv_2011_00772.tsum_extGaussHyp_generating_F1` (`GeneratingFunctions.lean`) prove
  the generating relation under `‖z‖ < 1`, `‖t‖ < (1 + ‖z‖)⁻¹`, and pairwise commutation of
  `A, B, B', X`.

## Source & Attribution

- **Title**: *Some extended hypergeometric matrix functions and their fractional calculus*
- **Author(s)**: Ashish Verma, Ravi Dwivedi, Vivek Sahai
- **Copyright**: Copyright © 2020 Ashish Verma, Ravi Dwivedi, Vivek Sahai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.00772 (`arXiv:2011.00772`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
