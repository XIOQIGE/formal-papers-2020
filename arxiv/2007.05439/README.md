# Univalent Functions with Positive Coefficients Involving Touchard Polynomials

Formalization in Lean 4 of G. Murugusundaramoorthy and Saurabh Porwal,
*"Univalent functions with positive coefficients involving Touchard polynomials"* (`arXiv:2007.05439v1`),
covering Sections 1–4 of `main.tex`. All theorems are proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical holomorphic,
univalent (`Complex.IsSchlicht`), and power-series carriers over the open unit disc
`Metric.ball (0 : ℂ) 1`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2007.05439v1`; note that the `theorem` and `lemma` counters do not reset at
section boundaries, and `equation` resets only at Section 4, so Section 4 contains Lemma 4.3,
Theorem 4.3, and Theorem 4.4). Each item below is witnessed by explicit Lean 4 counterexamples on
genuine analytic carriers (`Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic`, `Complex.IsSchlicht`,
`Complex.IsDixitPalClass`, `Papers.arxiv_2007_05439.touchardSeries`,
`Papers.arxiv_2007_05439.touchardOp`, `Papers.arxiv_2007_05439.touchardIntegralOp`,
`Papers.arxiv_2007_05439.poissonMoment`) in
`Papers/arxiv_2007_05439/ErrataCounterexamples.lean`, together with sharp amended theorems in
`Papers/arxiv_2007_05439/Subclasses.lean` and `Papers/arxiv_2007_05439/MainResults.lean`.

---

### 1. Upper-Bound Threshold on $\alpha$ in Lemmas 2.1 and 2.2 when $\lambda > 0$

- **Source location (`arXiv:2007.05439v1`):**
  `main.tex`, Section 2, Lemma 2.1 (Equation (2.9)) and Lemma 2.2 (Equation (2.10)).
- **Discrepancy:** Both lemmas state that for all `1 < α ≤ 4 / 3`, `0 ≤ λ < 1`, and
  $f \in \mathcal{V}$, the respective weighted coefficient sums being `≤ α - 1` is both necessary
  and sufficient for membership in $\mathcal{M}^*(\lambda, \alpha)$ and $\mathcal{N}^*(\lambda,
  \alpha)$. However:
  1. For $\mathcal{M}^*(\lambda, \alpha)$, the coefficient inequality implies univalence (`IsSchlicht`)
     and the analytic inequality of Equation (1.7) throughout `B(0, 1)` only when
     `α ≤ 4 / (3 + λ)` (note `4 / (3 + λ) < 4 / 3` whenever `0 < λ < 1`). When
     `4 / (3 + λ) < α < 2 / (1 + λ)`, the quadratic polynomial $f(z) = z + a_2 z^2$ with
     $a_2 = (\alpha - 1) / (2 - (1 + \lambda)\alpha) > 1/2$ satisfies equality in Equation (2.9)
     yet `2 a_2 > 1`, so $f'$ vanishes in `B(0, 1)` and $f$ is not univalent. Moreover, for
     `α ≥ 2 / (1 + λ)` (which intersects `(4 / (3 + λ), 4 / 3]` whenever `λ ≥ 1 / 2`), the `n = 2`
     weight `2 - (1 + λ) α` vanishes or turns negative, so arbitrarily large positive `a_2` satisfy
     Equation (2.9) while failing univalence.
  2. For $\mathcal{N}^*(\lambda, \alpha)$, the coefficient inequality guarantees nonvanishing of
     $f'(z) + \lambda z f''(z)$, univalence, and Equation (1.8) only when
     `α ≤ (3 + λ) / (2 * (1 + λ))` (note `(3 + λ) / (2 * (1 + λ)) < 4 / 3` for `1/5 < λ < 1`,
     and `2 - (1 + λ) α ≥ (1 - λ) / 2 > 0` guarantees positive weights). When
     `(3 + λ) / (2 * (1 + λ)) < α ≤ 4 / 3`, a quadratic $f(z) = z + a_2 z^2$ can satisfy
     Equation (2.10) while failing univalence or even while being univalent with a zero of
     $f'(z) + \lambda z f''(z)$ inside `B(0, 1)` and with
     $\mathrm{Re}\bigl((f'(z) + z f''(z)) / (f'(z) + \lambda z f''(z))\bigr) > \alpha$.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `Papers.arxiv_2007_05439.erratum_lemma2_1_not_isSchlicht`: at `α = 4/3`, `λ = 1/5`,
    `f(z) = z + (5/6) z^2`, Equation (2.9) holds (`1/3 ≤ 1/3`) yet `f (-1/2) = f (-7/10)`, so
    `¬ IsSchlicht f`.
  - `Papers.arxiv_2007_05439.erratum_lemma2_2_not_isSchlicht`: at `α = 4/3`, `λ = 1/3`,
    `f(z) = z + (3/4) z^2`, Equation (2.10) holds (`1/3 ≤ 1/3`), yet `¬ IsSchlicht f`,
    `f'(-1/2) + (1/3)(-1/2) f''(-1/2) = 0`, and the ratio real part exceeds `4/3` at `z = -3/5`.
  - `Papers.arxiv_2007_05439.erratum_lemma2_2_isSchlicht_not_convexMixed`: at `α = 4/3`, `λ = 1/4`,
    the univalent quadratic `f(z) = z + (1/2) z^2` satisfies `IsSchlicht f`,
    `IsPositiveCoeffAnalytic f`, and Equation (2.10) (`1/3 ≤ 1/3`), yet
    `f'(-4/5) + (1/4)(-4/5) f''(-4/5) = 0` and the ratio real part equals `32/5 > 4/3` at
    `z = -9/10`.
- **Repaired formalization (`Subclasses.lean`):**
  - `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_le` (for `1 < α ≤ 4 / (3 + λ)`) and
    `Papers.arxiv_2007_05439.isUpperStarlikePos_iff_tsum_le` (at `λ = 0`, covering the full range
    `1 < α ≤ 4 / 3`).
  - `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_le` (for
    `1 < α ≤ (3 + λ) / (2 * (1 + λ))`) and `Papers.arxiv_2007_05439.isUpperConvexPos_iff_tsum_le`
    (at `λ = 0`, covering `1 < α ≤ 4 / 3`, and up to `1 < α ≤ 3 / 2` in
    `isUpperConvexMixedPos_iff_tsum_le`).
  - The necessity (`→`) direction `Papers.arxiv_2007_05439.IsUpperStarlikeMixedPos.tsum_le_of_le`
    and `Papers.arxiv_2007_05439.IsUpperConvexMixedPos.tsum_le_of_le` holds more generally on the
    full range where the series weights are nonnegative (`1 < α ≤ 2 / (1 + λ)`, i.e.
    `(1 + λ) α ≤ 2`).

---

### 2. Extraneous $e^{-m}$ Factor for $\ell \ge 1$ and Missing Upper Bounds on $\alpha$ in Theorems 3.1, 3.2, 4.3, and 4.4

- **Source location (`arXiv:2007.05439v1`):**
  `main.tex`, Section 3, Theorem 3.1 (Equation (3.15)) and Theorem 3.2 (Equation (3.17)); Section 4,
  Theorem 4.3 (Equation (4.2)) and Theorem 4.4.
- **Discrepancy:**
  1. **Extraneous `e^{-m}` factor for `l ≥ 1`:** Definition 2.1 defines the Poisson moment
     $\mu'_l = \sum_{n=0}^\infty \frac{n^l m^n}{n!} e^{-m}$ *already including* $e^{-m}$, whereas
     Equations (3.15), (3.17), and (4.2) place an overall `e^{-m}` outside the brace covering *both*
     the `l ≥ 1` and `l = 0` cases. Multiplying the `l ≥ 1` moment sum by a second factor of
     `e^{-m}` shrinks the left-hand side by `e^{-m}` and makes the stated inequality hold for large
     `m` when membership in $\mathcal{M}^*(\lambda, \alpha)$ or $\mathcal{N}^*(\lambda, \alpha)$
     fails (even at `λ = 0`).
  2. **Inherited `α` upper bounds even at `l = 0`:** Theorems 3.1, 3.2, 4.3, and 4.4 inherit the
     `1 < α ≤ 4 / 3` standing bound from Section 1, and Theorem 4.4 additionally cites Theorem 3.1
     instead of Lemma 2.2 (and writes $\mathcal{I}(\ell, m, t)$ for $\Phi_m^\ell(t)$ in the proof).
     For `l = 0` (where the `e^{-m}` factor is algebraically consistent with the unnormalized
     `m e^m` and `e^m - 1` terms), the sufficiency direction still requires `α ≤ 4 / (3 + λ)` in
     Theorem 3.1 and `α ≤ (3 + λ) / (2 * (1 + λ))` in Theorems 3.2, 4.3, and 4.4.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_1_and_4_4`: at `l = 1, m = 10, λ = 0,
    α = 4/3`, the printed `l ≥ 1` branch of Equation (3.15) holds, yet at `z = 9/10 ∈ B(0, 1)`,
    `touchardSeries 1 10` violates Equation (1.7) and `touchardIntegralOp 1 10` violates
    Equation (1.8).
  - `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_2`: at `l = 1, m = 10, λ = 0, α = 4/3`,
    the printed `l ≥ 1` branch of Equation (3.17) holds, yet `touchardSeries 1 10` violates
    Equation (1.8) at `z = 9/10 ∈ B(0, 1)`.
  - `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm4_3`: for
    `f(z) = -Complex.log (1 - z) ∈ Complex.IsDixitPalClass 1 1 (-1)`, with
    `l = 1, m = 10, λ = 0, α = 4/3`, the printed `l ≥ 1` branch of Equation (4.2) holds, yet
    `touchardOp 1 10 f` coincides with `touchardIntegralOp 1 10` on `B(0, 1)` and violates
    Equation (1.8) at `z = 9/10`.
  - `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_3_2_not_isSchlicht`: at
    `l = 0, m = 40, λ = 9/10, α = 4/3`, both Equations (3.15) and (3.17) hold strictly, yet
    `touchardSeries 0 40` has a critical point in `B(0, 1)` (constructed via Banach's fixed-point
    theorem) and is not univalent.
  - `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_4_4_analytic_gt`: at the same parameters
    `l = 0, m = 40, λ = 9/10, α = 4/3`, `touchardSeries 0 40` violates Equation (1.7) and
    `touchardIntegralOp 0 40` violates Equation (1.8) at `z = 73/80 + (π/40) i ∈ B(0, 1)`.
- **Repaired formalization (`MainResults.lean`):**
  - `Papers.arxiv_2007_05439.touchardStarlikeMomentSum` and
    `Papers.arxiv_2007_05439.touchardConvexMomentSum` drop the duplicate `e^{-m}` factor when
    `1 ≤ l` while preserving the exact `l = 0` formula.
  - `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_iff` (sharp range
    `1 < α ≤ 4 / (3 + λ)`), `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_iff`, and
    `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardIntegralOp_iff` (sharp range
    `1 < α ≤ (3 + λ) / (2 * (1 + λ))`), together with their valid `λ = 0` specializations covering
    `1 < α ≤ 4 / 3`.

---

### 3. Theorem 4.3: Missing Positive-Coefficient Hypothesis and Failure of the Necessity Direction

- **Source location (`arXiv:2007.05439v1`):**
  `main.tex`, Section 4, Theorem 4.3 (Equation (4.2)).
- **Discrepancy:** Theorem 4.3 is stated as an *"if and only if"* criterion for
  `I(l, m, z) f ∈ N*(λ, α)` under `f ∈ R^τ(A, B)`:
  1. **Missing `f ∈ V` (`IsPositiveCoeffAnalytic f`) for `N*(λ, α)`:** Elements of `R^τ(A, B)`
     need not have nonnegative Taylor coefficients `a_n ≥ 0`. Because the Touchard convolution
     weights `(n-1)^l m^{n-1} e^{-m} / (n-1)!` are strictly positive for `m > 0`, `I(l, m) f`
     preserves negative coefficients of `f`, so `I(l, m) f` can belong to `N(λ, α)` without
     belonging to `V` (and hence without belonging to `N*(λ, α) = N(λ, α) ∩ V`). Note also that
     the first displayed inequality in the proof omits the `e^{-m}` factor inside the sum, though
     the subsequent calculation includes it (and cancels the outer `n` factor via Lemma 4.3's
     `|a_n| ≤ (A - B)|τ| / n` bound in Equation (4.1)).
  2. **Failure of the necessity (`→`) direction:** The bound `|a_n| ≤ (A - B)|τ| / n` from
     Lemma 4.3 (Equation (4.1)) is only an upper estimate. For functions whose coefficients are
     strictly smaller than `(A - B)|τ| / n` (e.g., `f(z) = z`), `I(l, m) f` can belong to
     `N*(λ, α)` even when `(A - B)|τ|` is arbitrarily large and Equation (4.2) fails.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `Papers.arxiv_2007_05439.erratum_thm4_3_missing_positive_coeff`: with
    `τ = 1, A = 1/20, B = 0, l = 0, m = 1, λ = 0, α = 4/3`, `f(z) = z - (1/40) z^2` satisfies
    `Complex.IsDixitPalClass τ A B f` and Equation (4.2), yet
    `¬ IsPositiveCoeffAnalytic (touchardOp l m f)`.
  - `Papers.arxiv_2007_05439.erratum_thm4_3_only_if_fails`: with
    `τ = 100, A = 1, B = -1, l = 0, m = 1, λ = 0, α = 4/3` and `f = id`,
    `f ∈ Complex.IsDixitPalClass τ A B ∩ IsPositiveCoeffAnalytic` and
    `touchardOp l m f = id ∈ N*(0, 4/3)`, yet Equation (4.2) fails.
- **Repaired formalization (`MainResults.lean`):**
  - `Papers.arxiv_2007_05439.isUpperConvexMixed_touchardOp_of_isDixitPal` establishes the
    sufficiency direction into $\mathcal{N}(\lambda, \alpha)$ (`IsUpperConvexMixed`) for every
    `f ∈ R^τ(A, B)` (without assuming `IsPositiveCoeffAnalytic f`) when
    `1 < α ≤ (3 + λ) / (2 * (1 + λ))` and the repaired moment inequality holds.
  - `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardOp_of_isDixitPal` and
    `Papers.arxiv_2007_05439.isUpperConvexPos_touchardOp_of_isDixitPal` establish sufficiency into
    $\mathcal{N}^*(\lambda, \alpha)$ and $\mathcal{N}^*(\alpha)$ under the added hypothesis
    `hfpos : IsPositiveCoeffAnalytic f`.

## Source & Attribution

- **Title:** Univalent functions with positive coefficients involving Touchard polynomials
- **Authors / Creators:** G. Murugusundaramoorthy and Saurabh Porwal
- **Copyright:** Copyright © 2020 G. Murugusundaramoorthy and Saurabh Porwal (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source:** [arXiv:2007.05439](https://arxiv.org/abs/2007.05439) (formalized version: `arXiv:2007.05439v1`;
  `arXiv math.CV`, 2020-07-10; no DOI supplied)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** The source work and this adapted formalization are provided "as is"
  without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (`Papers/arxiv_2007_05439/*.lean`
  and `Papers/arxiv_2007_05439/README.md`) is an AI-generated adaptation derived from
  `arXiv:2007.05439v1`, translating the paper's definitions, proofs, and main theorems into
  formal Lean 4, documenting explicit counterexamples to statement discrepancies in
  `## Formalization Notes`, and providing sharp repaired formulations where needed. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Covered scope:** Every formalizable compiled mathematical definition, lemma, and theorem in
  Sections 1–4 of `main.tex` (`arXiv:2007.05439v1`) is formalized.
  Section 5 of the preprint states only an informal open problem asking to extend Theorems 3.1–4.4
  to real values of $\ell$, which is not a theorem.
- **Univalent analytic carriers:** All classes ($\mathcal{M}(\alpha)$, $\mathcal{N}(\alpha)$,
  $\mathcal{M}(\lambda, \alpha)$, $\mathcal{N}(\lambda, \alpha)$, their positive-coefficient
  subclasses $\mathcal{M}^*$, $\mathcal{N}^*$, and the Dixit–Pal class $\mathcal{R}^\tau(A, B)$)
  are formalized directly on functions `f : ℂ → ℂ` over `Metric.ball (0 : ℂ) 1` using
  `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.taylorCoeffZero`,
  `Complex.hadamardProd`, `dslope`-regularized logarithmic derivatives (`logDerivNormalized` at
  the origin), and the canonical `Complex.IsDixitPalClass` from
  `PaperLib.Analysis.UnivalentFunctions.DixitPal`.
- **Statement discrepancies & adjusted formulations:** Three groups of statement discrepancies in
  `arXiv:2007.05439v1` are verified by compiling counterexamples in `ErrataCounterexamples.lean` and
  documented in `## Formalization Notes`. In particular, Lemmas 2.1–2.2 and Theorems 3.1, 3.2, 4.3,
  and 4.4 are proved with their sharp parameter thresholds (`α ≤ 4 / (3 + λ)` and
  `α ≤ (3 + λ) / (2 * (1 + λ))`, both matching `1 < α ≤ 4 / 3` at `λ = 0`), with the extraneous
  `e^{-m}` factor removed from the `l ≥ 1` moment branches (`poissonMoment` already carries
  `e^{-m}`), and with Theorem 4.3 stated cleanly both as a sufficiency result in
  $\mathcal{N}(\lambda, \alpha)$ and, under `f ∈ IsPositiveCoeffAnalytic`, in
  $\mathcal{N}^*(\lambda, \alpha)$.

## Section-to-Module Map

| Source location (`main.tex`, `arXiv:2007.05439v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1–3, Eqs. (1.2), (1.4), (1.6), Def. 2.1, Eqs. (3.11)–(3.13), Thm. 4.4 integral | `Papers/arxiv_2007_05439/Basic.lean` | `Papers.arxiv_2007_05439.touchardSeries`, `Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic`, `Papers.arxiv_2007_05439.touchardOp`, `Papers.arxiv_2007_05439.touchardIntegralOp`, `Papers.arxiv_2007_05439.poissonMoment`, `Papers.arxiv_2007_05439.tsum_pow_div_factorial_succ*` |
| Sec. 4, Lemma 4.3, Eq. (4.1), Padmanabhan / Caplinger–Causey remark | `Papers/arxiv_2007_05439/DixitPal.lean` (re-exporting `PaperLib.Analysis.UnivalentFunctions.DixitPal`) | `Complex.IsDixitPalClass`, `Complex.isDixitPalClass_padmanabhan_iff`, `Complex.norm_taylorCoeffZero_le_of_isDixitPalClass`, `Complex.exists_isDixitPalClass_norm_taylorCoeffZero_eq`, `Papers.arxiv_2007_05439.isDixitPalClass_iff_norm_div_lt_one` |
| Sec. 1–2, Eqs. (1.7)–(1.8), Lemma 2.1 (Eq. (2.9)), Lemma 2.2 (Eq. (2.10)) | `Papers/arxiv_2007_05439/Subclasses.lean` | `Papers.arxiv_2007_05439.IsUpperStarlike*`, `Papers.arxiv_2007_05439.IsUpperConvex*`, `Papers.arxiv_2007_05439.isUpperConvex_iff_isUpperStarlike_mul_deriv`, `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_le`, `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_le` |
| Sec. 3–4, Thm. 3.1 (Eq. (3.15)), Thm. 3.2 (Eq. (3.17)), Thm. 4.3 (Eq. (4.2)), Thm. 4.4 | `Papers/arxiv_2007_05439/MainResults.lean` | `Papers.arxiv_2007_05439.touchardStarlikeMomentSum`, `Papers.arxiv_2007_05439.touchardConvexMomentSum`, `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_iff`, `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_iff`, `Papers.arxiv_2007_05439.isUpperConvexMixed_touchardOp_of_isDixitPal`, `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardOp_of_isDixitPal`, `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardIntegralOp_iff`, intended-domain witnesses |
| Compiled counterexamples for Lemmas 2.1–2.2 & Thms. 3.1, 3.2, 4.3, 4.4 | `Papers/arxiv_2007_05439/ErrataCounterexamples.lean` | `Papers.arxiv_2007_05439.erratum_lemma2_1_not_isSchlicht`, `Papers.arxiv_2007_05439.erratum_lemma2_2_*`, `Papers.arxiv_2007_05439.erratum_extraneous_exp_*`, `Papers.arxiv_2007_05439.erratum_l_zero_*`, `Papers.arxiv_2007_05439.erratum_thm4_3_*` |
