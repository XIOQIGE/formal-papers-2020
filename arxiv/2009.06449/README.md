# Stochastic Volterra Integral Equations with Jumps and Non-Lipschitz Coefficients (`arXiv:2009.06449v1`)

Formalization in Lean 4 of Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra integral
equations with jumps and non-Lipschitz coefficients* (`arXiv:2009.06449v1`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing
Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
non-Lipschitz coefficients* (`main.tex`, `arXiv:2009.06449v1`,
submitted 2020-09-14), together with the amended formulations and machine-checked counterexamples
in [`ErrataCounterexamples.lean`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean).

---

### 1. Lemma 2.1 — Omitted Nonnegativity Hypotheses and Divergent Antiderivative (`main.tex` lines 243–259)

- **Source statement**: Lemma 2.1 assumes $y, z \in C([0, T]; \mathbb{R})$ and an Osgood
  modulus $\alpha \colon \mathbb{R}_+ \to \mathbb{R}_+$ with $\int_{0^+} \frac{\mathrm{d}s}{\alpha(s)} = \infty$,
  writing $G(v) = \int_0^v \frac{\mathrm{d}s}{\alpha(s)}$, and concludes from $y_0 = 0$ and
  $y(t) \le y_0 + \int_0^t z(s) \alpha(y(s))\,\mathrm{d}s$ that $y(t) = 0$ on $[0, T]$.
- **Discrepancies**:
  1. Neither $y(t) \ge 0$ nor $z(t) \ge 0$ is assumed. If $y(t)$ takes negative values, the
     inequality gives no lower bound against $y(t) < 0$.
  2. By the Osgood condition $\int_{0^+} \frac{\mathrm{d}s}{\alpha(s)} = \infty$, the integral
     $\int_0^v \frac{\mathrm{d}s}{\alpha(s)}$ diverges at $0$, so $G(v)$ must be anchored at an
     interior point $v_0 > 0$.
- **Counterexample**: [`erratum_lemma_2_1_negative_y_counterexample`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean)
  shows that $y(t) = -t$, $z(t) = 1$, and $\alpha(r) = \max(r, 0)$ satisfy `IsOsgoodModulus α`,
  $y(0) = 0$, $z \ge 0$ in $L^1([0, 1])$, and $y(t) \le \int_0^t z(s) \alpha(y(s))\,\mathrm{d}s$
  for all $t \in [0, 1]$, yet $y(1) = -1 \ne 0$.
- **Formalization**: [`bihari_osgood_uniqueness`](Papers/arxiv_2009_06449/Preparations.lean) and
  [`bihari_osgood_outer_weight`](Papers/arxiv_2009_06449/Preparations.lean) explicitly assume $0 \le y(t)$ and $0 \le z(t)$
  on $[0, T]$ (extending cleanly to $z, y \in L^1([0, T])$ with $y$ bounded) and integrate the
  reciprocal Osgood weight from a strictly positive reference point.

---

### 2. Lemma 2.2 — Omitted Sample-Path Right-Continuity in Continuous Doob Inequality (`main.tex` lines 260–266)

- **Source statement**: Lemma 2.2 states that for any positive submartingale $\{X(t)\}_{t \ge 0}$
  and $p > 1$, $\mathbb{E}[\sup_{0 \le s \le t} |X(s)|^p] \le (p / (p - 1))^p \mathbb{E}[|X(t)|^p]$.
- **Note**: In continuous time without a sample-path right-continuity (or separable
  modification) assumption, the uncountable pointwise supremum may fail to be measurable or may
  strictly exceed the Doob bound on the same filtration.
- **Counterexample**: [`erratum_lemma_2_2_non_cadlag_counterexample`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean)
  constructs, for every $p > 1$, a probability space and a nonnegative $L^p$-bounded martingale
  violating the stated inequality on $[0, 1]$.
- **Formalization**: [`doob_lp_submartingale_maximal`](Papers/arxiv_2009_06449/Preparations.lean) and
  [`doob_l2_martingale_maximal`](Papers/arxiv_2009_06449/Preparations.lean) explicitly include almost-sure sample-path
  right-continuity.

---

### 3. Theorem 3.1 & Lemma 3.2 — Sign/Monotonicity of $\varphi$ vs. $|\varphi|$ and Growth Constant (`main.tex` lines 297, 305–369)

- **Source statement**: Theorem 3.1 (`line 297`) assumes "`\varphi` is monotonically increasing",
  and the proof of Lemma 3.2 (`lines 343, 362`) infers $\mathbb{E}|\varphi(t)|^2 \le
  \mathbb{E}|\varphi(T)|^2$. In addition, Eq. (3) and Lemma 3.2 (`lines 313, 341, 354`) write the
  step constant as $4 C \tilde{T}$ when combining the drift, Brownian, and Poisson terms.
- **Discrepancies**:
  1. For a real-valued process $\varphi$, coordinatewise monotonicity $\varphi(s) \le \varphi(t)$
     does not imply $|\varphi(s)| \le |\varphi(t)|$ when $\varphi$ can be negative.
  2. Under $|f(t, s, x)|^2 \vee |g(t, s, x)|^2 \vee \int_{R_0} |h(t, s, x, \xi)|^2\,\nu(\mathrm{d}\xi)
     \le C(1 + |x|^2)$, summing the drift term $4 t C(1 + |x|^2)$, Brownian term $4 C(1 + |x|^2)$,
     and Poisson term $4 C(1 + |x|^2)$ gives $4(t + 2) C(1 + |x|^2) \le 12 C \tilde{T}(1 + |x|^2)$
     on $[0, T]$, rather than $4 C \tilde{T}$.
  3. Typographical mismatches in Eq. (1) (`line 240`) and Assumptions $H_1$–$H_2$ (`lines 276–283`)
     refer to $a, b, c$ instead of $f, g, h$; we align these consistently to $(f, g, h)$ as used
     in Eq. (1), Eq. (2), and Example 3.6.
- **Counterexample**: [`erratum_monotonicity_phi_negative_counterexample`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean)
  constructs on a coupled Brownian–Poisson jump-SVIE space ($n = 1$, $T = 1$, $f = g = h = 0$) the
  deterministic continuous initial process $\varphi(t, \omega) = t - 1$, which has strictly
  increasing scalar coordinates on $[0, 1]$ and $\mathbb{E}\|\varphi(1)\|^2 = 0$, yet
  $\mathbb{E}\|x^1(0)\|^2 = 1 > 0$.
- **Formalization**: [`lemma_3_2_uniform_l2_bound`](Papers/arxiv_2009_06449/PicardBounds.lean) and
  [`theorem_3_1_existence`](Papers/arxiv_2009_06449/MainTheorem.lean) replace coordinatewise monotonicity by a uniform
  bound $\sup_{s \le T} \mathbb{E}\|\varphi(s)\|^2 \le M_\varphi$ (while
  [`lemma_3_2_uniform_l2_bound_of_norm_mono`](Papers/arxiv_2009_06449/PicardBounds.lean),
  [`theorem_3_1_of_norm_mono`](Papers/arxiv_2009_06449/MainTheorem.lean), and
  [`theorem_3_1_of_adapted_rightContinuous`](Papers/arxiv_2009_06449/MainTheorem.lean) treat norm-monotonicity
  $s \le t \implies \|\varphi(s, \omega)\| \le \|\varphi(t, \omega)\|$ with $\varphi(T) \in L^2(P)$),
  and prove the valid series bound with constant $12 C \tilde{T}$ in
  [`picardIterate_norm_sq_series_le`](Papers/arxiv_2009_06449/PicardBounds.lean).

---

### 4. Lemma 3.3 — Non-Martingale Volterra Stochastic Integrals and $t$-Dependent Weight (`main.tex` lines 373–410)

- **Source proof step**: In Lemma 3.3 (`lines 380–408`), the proof applies Doob's $L^2$ martingale
  inequality (Lemma 2.2) to the parametric Volterra stochastic integrals
  $t \mapsto \int_0^t g(t, s, X(s))\,\mathrm{d}W_s$ and
  $t \mapsto \int_0^t \int_{R_0} h(t, s, X(s), \xi)\,\tilde{N}(\mathrm{d}s, \mathrm{d}\xi)$, and
  defines $C_2 := 12 \tilde{T} \lambda(t)$ (`line 408`) as a constant despite the dependence on $t$
  and the fact that $\lambda \in L^2([0, T])$ need not be pointwise bounded.
- **Note**: Because the integrands $g(t, s, \cdot)$ and $h(t, s, \cdot, \xi)$ depend on the
  upper endpoint $t$, a Volterra stochastic integral $t \mapsto \int_0^t g(t, s, X(s))\,\mathrm{d}W_s$
  is generally **not** a martingale in $t$, so Doob's maximal inequality cannot be applied across
  $s \in [0, t]$.
- **Counterexample**: [`erratum_lemma_3_3_volterra_ito_not_martingale`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean)
  exhibits on standard Wiener space the continuous parametric Volterra Itô process
  $Z(t, \omega) = (1 - t) W_t(\omega) = \int_0^t (1 - t)\,\mathrm{d}W_s$ on $[0, 1]$, which
  satisfies $\mathbb{E}[Z(1)^2] = 0$ and $\mathbb{E}[Z(1/2)^2] = 1/8 > 0$, hence is not a
  martingale and violates $\mathbb{E}[(\sup_{0 \le s \le 1} |Z(s)|)^2] \le 4\,\mathbb{E}[Z(1)^2]$.
- **Formalization**: [`PicardBounds.lean`](Papers/arxiv_2009_06449/PicardBounds.lean) replaces the running-supremum Doob estimate
  by the exact fixed-time $L^2(P)$ Volterra Itô isometry recursion
  ([`volterra_diff_l2_le`](Papers/arxiv_2009_06449/PicardBounds.lean), [`picardIterate_diff_l2_le`](Papers/arxiv_2009_06449/PicardBounds.lean),
  [`solution_diff_l2_le`](Papers/arxiv_2009_06449/PicardBounds.lean)) with $t$-dependent outer factor $9 \tilde{T}
  \max(\lambda(t), 0)$.

---

### 5. Lemma 3.4 & Theorem 3.1 — Small-Time Cutoff $v$, Linear Overwrite of $\kappa$, Restart, and Pathwise Uniqueness (`main.tex` lines 411–536)

- **Source proof steps**:
  1. Before Lemma 3.4 (`main.tex` lines 411–419), the paper chooses a cutoff $v \in [0, T]$ such
     that $\kappa(C_3 t) \le C_3$ for $0 \le t \le v$, while explicitly overwriting the nonlinear
     Osgood modulus $\kappa$ with the linear function $\kappa(\eta) = C_2 \eta$ (`line 411`, with
     $C_2 := 12 \tilde{T} \lambda(t)$ from `line 408` treated as a constant even though
     $\lambda \in L^2([0, T])$ depends on $t$ and need not be pointwise bounded). Lemma 3.4
     (`lines 421–426`, compiled Eq. (9)) also collides quantifiers ("There exists a positive
     $t \in [0, v]$ such that ... $\forall t \in [0, v]$") and bounds the running-supremum
     sequence $\psi_{k,m}(t)$ from Lemma 3.3. In the existence proof of Theorem 3.1
     (`lines 475–479`, compiled Eq. (10)), the limit satisfies $\psi(t) = C_2 \int_0^t \psi(s)\,\mathrm{d}s$
     on $[0, v]$, and `line 511` invokes "iteration" to extend existence from $[0, v]$ to $[0, T]$,
     which does not directly close non-autonomous Volterra kernels.
  2. In Theorem 3.1 uniqueness (`lines 512–536`), `lines 515–529` apply Cauchy–Schwarz, the
     fixed-time Itô isometry (factor $3$), Jensen's inequality, and Assumption $H_2$ to derive the
     outer-weighted inequality $\mathbb{E}|x(t) - y(t)|^2 \le 3 \tilde{T} \lambda(t) \int_0^t
     \kappa(\mathbb{E}|x(s) - y(s)|^2)\,\mathrm{d}s$, then invoke Lemma 2.1 (Bihari's inequality,
     stated for an inner weight) and jump directly on `lines 531–535` to
     $\mathbb{E}[\sup_{0 \le s \le t} |x(s) - y(s)|^2] = 0$ and $x(t) = y(t)$ without using
     sample-path right-continuity.
- **Counterexample**: [`erratum_uniqueness_sup_without_rightContinuous`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean)
  constructs on an augmented Brownian–Poisson space over $[0, 1]$ with $\varphi = 0$ and
  $f = g = h = 0$ a strongly progressive solution $x(t, \omega) = \mathbf{1}_{\{t = U(\omega)\}}$
  alongside $0$ such that $x(t) = 0$ $P$-almost surely for every fixed $t \in [0, 1]$, yet
  $\sup_{s \in [0, 1]} \|x(s, \omega)\|^2 = 1$ almost surely.
- **Repairs**:
  1. [`DominatingSequence.lean`](Papers/arxiv_2009_06449/DominatingSequence.lean) defines a global monotone dominating
     sequence $\psi_0(t) = \max(4 C_1, 0)$, $\psi_{k+1}(t) = \min\bigl(\max(4 C_1, 0),\,
     9 \tilde{T} \max(\lambda(t), 0) \int_0^t \kappa(\psi_k(s))\,\mathrm{d}s\bigr)$ directly on all
     of $[0, T]$ for general nonlinear concave Osgood $\kappa$ and $\lambda \in L^2([0, T])$,
     avoiding the linear overwrite of $\kappa$, the small-time cutoff $v$, and the restart step.
  2. [`theorem_3_1_existence`](Papers/arxiv_2009_06449/MainTheorem.lean) constructs the limiting solution directly in
     $L^2((\lambda_T \otimes P))$ along a convergent predictable subsequence and verifies
     quantitative Picard convergence on $[0, T]$, while [`theorem_3_1_uniqueness`](Papers/arxiv_2009_06449/MainTheorem.lean)
     proves fixed-time $P$-almost-sure uniqueness $\forall t \le T,\, x(t) =^{\mathrm{a.s.}} y(t)$
     via [`bihari_osgood_outer_weight`](Papers/arxiv_2009_06449/Preparations.lean) and
     [`theorem_3_1_uniqueness_indist_of_rightContinuous`](Papers/arxiv_2009_06449/MainTheorem.lean) derives sample-path
     indistinguishability on $[0, T]$ under almost-sure right-continuity.

## Source & Attribution

- **Title**: *Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients*
- **Author(s)**: Anas Dheyab Khalaf, Xiangjun Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2009.06449 (`arXiv:2009.06449v1`); arXiv math.PR (2020-09-14)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate estimates, existence and uniqueness theorems, Remark 3.5, Example 3.6,
and counterexamples are formalized and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Where statements or proof steps in `main.tex` required mathematical
repairs (nonnegativity hypotheses in Lemma 2.1, sample-path right-continuity in Lemma 2.2 and
running-supremum uniqueness, uniform $L^2$ / norm-monotonicity of $\varphi$ and growth factor
$12 C \tilde{T}$ in Lemma 3.2, and replacing the non-martingale Volterra Doob step and local
cutoff $v$ with linear overwrite of $\kappa$ by fixed-time Itô isometry and a global dominating
sequence $\psi_k \downarrow 0$ in Lemmas 3.3–3.4 and Theorem 3.1), the amended theorems are
formalized directly alongside machine-checked counterexamples in `## Formalization Notes`.

## Module Map

- [`Preparations.lean`](Papers/arxiv_2009_06449/Preparations.lean): punctured jump space `JumpSpace`, Volterra kernels
  `SVIECoefficients`, Assumptions $H_1$–$H_2$ (`AssumptionsH1`, `AssumptionsH2`, `AssumptionsH1H2`),
  Lemmas 2.1–2.2 (`bihari_osgood_uniqueness`, `bihari_osgood_outer_weight`,
  `doob_lp_submartingale_maximal`, `doob_l2_martingale_maximal`), and strong $L^2$-progressive
  solution structure `IsVolterraJumpSDESolution`.
- [`PicardIterate.lean`](Papers/arxiv_2009_06449/PicardIterate.lean): Picard operator `picardStep` and successive
  approximations `picardIterate` for Eq. (2) with global strong progressiveness and `L²` regularity.
- [`PicardBounds.lean`](Papers/arxiv_2009_06449/PicardBounds.lean): Lemma 3.2 and Eq. (3) uniform second-moment bound
  (`picardIterate_norm_sq_series_le`, `lemma_3_2_uniform_l2_bound`,
  `lemma_3_2_uniform_l2_bound_of_norm_mono`) and amended Lemma 3.3 fixed-time `L²` Volterra
  difference estimates (`volterra_diff_l2_le`, `picardIterate_diff_l2_le`, `solution_diff_l2_le`).
- [`DominatingSequence.lean`](Papers/arxiv_2009_06449/DominatingSequence.lean): repaired global monotone dominating sequence
  `dominatingPsi` (`ψ_k ↓ 0` on `[0, T]`) for Lemma 3.4 (`picardIterate_diff_le_dominatingPsi`,
  `tendsto_dominatingPsi_zero`, `tendsto_integral_dominatingPsi_zero`).
- [`MainTheorem.lean`](Papers/arxiv_2009_06449/MainTheorem.lean): Theorem 3.1 existence (`theorem_3_1_existence`),
  fixed-time and right-continuous uniqueness (`theorem_3_1_uniqueness`,
  `theorem_3_1_uniqueness_indist_of_rightContinuous`), combined theorems
  (`theorem_3_1_existence_and_uniqueness`, `theorem_3_1_of_norm_mono`,
  `theorem_3_1_of_adapted_rightContinuous`), and Lipschitz specialization Remark 3.5
  (`remark_3_5_lipschitz_special_case`).
- [`Example.lean`](Papers/arxiv_2009_06449/Example.lean): Example 3.6 (compiled Eq. (11); second display tagged with label
  `9` in `main.tex` lines 544–548, shifted by the missing `\nonumber` on line 363 and duplicate
  label `9` at lines 475 and 544) explicit lognormal-jump SVIE with
  $\nu(\mathrm{d}\xi) = 2 (2\pi \xi)^{-1/2} \exp(-(\ln \xi)^2 / 2)\,\mathbf{1}_{(0, \infty)}(\xi)\,\mathrm{d}\xi$,
  independent Brownian and Poisson drivers (`IndepFun`), verified $H_1$–$H_2$ bounds, and unique
  non-trivial solution (`example_3_6_svie_unique_solution`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2009_06449/ErrataCounterexamples.lean): product Brownian–Poisson coupling
  utilities (`productFiltration`, `isFilteredPreBrownianReal_fst`,
  `isFilteredPoissonRandomMeasure_snd`) and the five counterexamples documented in
  `## Formalization Notes`.
