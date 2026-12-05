# Formalization of `arxiv-2002.00399`: *Non-uniqueness for the ab-family of equations*

- **Authors**: John Holmes and Rajan Puri
- **Publication**: *Journal of Mathematical Analysis and Applications* 493 (2021), 124563
  (`arXiv:2002.00399v1`, https://doi.org/10.1016/j.jmaa.2020.124563)
- **Informal source**: `ab-family-illposedness_submitted.tex` (`arXiv:2002.00399v1`)
- **Modules**: `Papers.arxiv_2002_00399.*` (`Papers/arxiv_2002_00399/*.lean`, namespace
  `Papers.arxiv_2002_00399`)
- **Axiom footprint**: **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only;
  zero `PaperLib` `megatheorem`s and zero open-conjecture hypotheses).

## Refuted Key Results

- **Proposition 2.2** (`ab-family-illposedness_submitted.tex:272`, uniform boundedness of
  $(h, w, z)$ for all $0 \le q$ and all $a \neq 0$, together with the accompanying non-vanishing
  remark on `ab-family-illposedness_submitted.tex:267`): refuted in Lean by
  `Papers.arxiv_2002_00399.not_bounded_isQHWZSol_of_nonneg_twoPeakon` and
  `Papers.arxiv_2002_00399.exists_twoPeakon_not_bounded_of_nonneg` (with explicit finite-time
  blow-up at $a = 2, b = -8$ while $q(t) \ge \frac{1}{2}\ln(5/4) > 0$ in
  `Papers.arxiv_2002_00399.exists_isQHWZSol_finite_time_blowup`). The local smooth existence and
  uniqueness part of Proposition 2.2, uniform boundedness on compact $q$-intervals avoiding zeros
  of $L_a$ (including the pre-collision interval $[0, \mu(a)]$ used in Lemma 2.3 and Theorem 1.1),
  and global $0 \le q$ boundedness for $a \in (0, 1)$ all hold and are proved in `QHWZSystem.lean`.

## Formalization Notes

Paper: *Non-uniqueness for the ab-family of equations* by John Holmes and Rajan Puri
(`ab-family-illposedness_submitted.tex`, `arXiv:2002.00399v1`, J. Math. Anal. Appl. 493
(2021), 124563, https://doi.org/10.1016/j.jmaa.2020.124563).

The main theorem (**Theorem 1.1**, `ab-family-illposedness_submitted.tex:164-166`), **Lemma 2.3**
(`ab-family-illposedness_submitted.tex:360-361`), and **Lemma 2.4**
(`ab-family-illposedness_submitted.tex:541-544`) hold **unconditionally** as stated in the source,
with zero added hypotheses (`Papers.arxiv_2002_00399.exists_distinct_abCauchySolutions`,
`Papers.arxiv_2002_00399.not_unique_abCauchySolution`,
`Papers.arxiv_2002_00399.exists_initial_twoPeakon_collision_or_vanishing`,
`Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision`). Two auxiliary statements in Section 2
require standard non-degeneracy / non-vanishing guards, and four display typos in Sections 1–2 are
documented below.

---

### Note 1: Degenerate Converse (`⇒`) of Lemma 2.1 Without Continuity & Genuine Two-Peakon Conditions

1. **Source location**: `ab-family-illposedness_submitted.tex:195-208`,
   Section 2, **Lemma 2.1** (Himonas–Mantzavinos 2016, Equations (7)–(8)).
2. **Mathematical counterexamples**:
   Lemma 2.1 states that the two-peakon ansatz (Equation (7))
   $$u(x, t) = p_1(t) e^{-\lvert x - q_1(t)\rvert} + p_2(t) e^{-\lvert x - q_2(t)\rvert}$$
   solves the $ab$-equation if and only if $(q_1, q_2, p_1, p_2)$ satisfies the $4 \times 4$ ODE
   system (Equation (8)). The sufficiency direction (`⇐`) holds unconditionally on any open time
   set $I \subseteq \mathbb{R}$ (`Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_of_ode`).
   However, without continuity of $(q_1, q_2, p_1, p_2)$ and the genuine multipeakon non-degeneracy
   conditions noted immediately after Lemma 2.1 on line 209 ($q_1(t) \neq q_2(t)$, $p_1(t) \neq 0$,
   $p_2(t) \neq 0$), the map $(q_1, q_2, p_1, p_2) \mapsto u(\cdot, t)$ fails to determine
   differentiable trajectories uniquely and the necessity direction (`⇒`) is false:
   - **Coincident peaks ($q_1 \equiv q_2$ with smooth data, $p_1, p_2 \neq 0$, and $a \neq 0$)**:
     Take $a = 1 \neq 0$, $b = 2$, $q_1(t) = 0$, $q_2(t) = 0$, $p_1(t) = 2 \neq 0$,
     $p_2(t) = 1 \neq 0$ on $I = \mathbb{R}$. Then $u(x, t) = 3 e^{-\lvert x\rvert}$ is a stationary
     single peakon of speed $(1 - a) \cdot 3^2 = 0$, which solves the $ab$-equation on $\mathbb{R}$,
     whereas Equation (8) requires $q_1'(0) = 2 p_1 p_2 + (1 - 3a) p_2^2 = 4 - 2 = 2 \neq 0$.
   - **Vanishing momentum ($p_1 \equiv 0$ with smooth data, $q_1(t) \neq q_2(t)$, and $a \neq 0$)**:
     Take $a = 1 \neq 0$, $b = 2$, $I = (0, 1)$, $q_1(t) = t$, $q_2(t) = -1$ (so
     $q_1(t) \neq q_2(t)$ everywhere on $I$), $p_1(t) = 0$, $p_2(t) = 1 \neq 0$. Then
     $u(x, t) = e^{-\lvert x + 1\rvert}$ solves the $ab$-equation on $I$, whereas
     $q_1'(t) = 1 \neq -2 e^{-2(t + 1)}$.
   - **Discontinuous peak relabeling (all non-degeneracy conditions $q_1(t) \neq q_2(t)$,
     $p_1(t) \neq 0$, $p_2(t) \neq 0$ satisfied everywhere on open $I$, $a \neq 0$)**: Take a local
     smooth ordered two-peakon ODE solution $(q_1, q_2, p_1, p_2)$ on $I = (-\varepsilon,
     \varepsilon)$ at $a = 1$, $b = 2$ with $(q_1(0), q_2(0), p_1(0), p_2(0)) = (0, 1, 1, 2)$, and
     swap $(q_1(0), p_1(0)) \leftrightarrow (q_2(0), p_2(0))$ at $t = 0$ only. Because addition is
     commutative, $u(x, t)$ is unchanged everywhere on $\mathbb{R} \times I$ (so it remains a weak
     solution) and $\tilde{q}_1(t) \neq \tilde{q}_2(t)$, $\tilde{p}_1(t) \neq 0$,
     $\tilde{p}_2(t) \neq 0$ hold for every $t \in I$, yet $\tilde{q}_1$ jumps from $0$ to $1$ at
     $t = 0$ and fails to be differentiable there.
3. **Compiling Lean disproofs** (`Papers/arxiv_2002_00399/Errata.lean`):
   - `Papers.arxiv_2002_00399.exists_coincident_peaks_weakSolution_not_ode`
   - `Papers.arxiv_2002_00399.exists_vanishing_momentum_weakSolution_not_ode`
   - `Papers.arxiv_2002_00399.exists_discontinuous_peaks_weakSolution_not_ode`
4. **Sharp amended theorems** (`Papers/arxiv_2002_00399/PeakonODE.lean`):
   - Unconditional sufficiency (`⇐`): `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_of_ode`
   - Sharp equivalence (`↔` under `ContinuousOn` and $q_1(t) \neq q_2(t)$, $p_1(t) \neq 0$,
     $p_2(t) \neq 0$ on open $I$, automatically upgrading continuity to classical
     differentiability): `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_iff_ode`

---

### Note 2: Zeros of $L_a(\mu)$ on $\mu \ge 0$ and Finite-Time Blow-Up in Proposition 2.2

1. **Source location**: `ab-family-illposedness_submitted.tex:267` and
   **Proposition 2.2** (`ab-family-illposedness_submitted.tex:272-276`, proof on lines 278–348).
2. **Mathematical counterexample**:
   Line 267 asserts that for $L_a(q) = 1 - a - (1 - 3a) e^{-2q}$, *"note that $L_a(\mu)$ can never
   take the value $0$ when $a \neq 0$ on the domain $\mu \ge 0$"*, and Proposition 2.2 asserts that
   for any $a \neq 0$ and any $h_0, w_0, z_0 \in \mathbb{R}$, the functions $h(t), w(t), z(t)$ in
   Equation (12) *"remain bounded for all $0 \le q$"*.
   - Because $L_a(0) = 2a$ and $\lim_{q \to +\infty} L_a(q) = 1 - a$, whenever $a < 0$ or $a > 1$
     the two endpoints have opposite signs and $L_a(q_*) = 0$ at
     $$q_* = \frac{1}{2} \ln\left(\frac{3a - 1}{a - 1}\right) > 0.$$
     In fact, $\forall \mu \ge 0,\; L_a(\mu) \neq 0$ holds if and only if $a \in (0, 1]$.
   - Consequently, the integrating-factor identity (Equation (14)) can develop a pole at
     $q = q_* > 0$ while $q(t) \ge 0$ holds everywhere: take $a = 2 \neq 0$, $b = -8$, initial
     separation $\mu = \frac{1}{2}\ln(5/4) \in (0, 1)$ (satisfying lines 260–265 with $c = 3/2 \in
     (1, 2)$ and $L_2(\mu) = 3 = c a$), and genuine two-peakon initial momenta $p_1(0) = -1$,
     $p_2(0) = 2$, so $(h_0, w_0, z_0) = (p_2(0) - p_1(0), p_1(0) + p_2(0), p_1(0) p_2(0)) =
     (3, 1, -2)$. Since $\frac{2 - b}{2(1 - 3a)} = \frac{10}{-10} = -1$, the exact invariant is
     $z(t) L_2(q(t)) = z_0 L_2(\mu) = -6$. Along the maximal forward solution $[0, T_{\max})$,
     $q'(t) = h(t) w(t) L_2(q(t)) > 0$ drives $q(t) \in [\mu, \frac{1}{2}\ln 5) \subset [0, \infty)$
     upward to the zero $q_* = \frac{1}{2}\ln 5$ in finite time $0 < T_{\max} \le 5/4$, forcing
     $\lim_{t \to T_{\max}^-} \lvert z(t)\rvert = +\infty$ while $0 < \mu \le q(t)$ holds everywhere.
   - Note why **Lemma 2.3** and **Theorem 1.1** are completely unaffected: Lemma 2.3 chooses initial
     data with $q'(t) < -\epsilon < 0$ so that $q(t)$ *decreases* inside $[0, \mu(a)]$, where
     $L_a(q)$ is bounded strictly away from $0$ for every $a \neq 0$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2002_00399/Errata.lean`):
   - `Papers.arxiv_2002_00399.exists_pos_abKernelFactor_eq_zero`
   - `Papers.arxiv_2002_00399.forall_nonneg_abKernelFactor_ne_zero_iff`
   - `Papers.arxiv_2002_00399.exists_isQHWZSol_finite_time_blowup`
   - `Papers.arxiv_2002_00399.not_bounded_isQHWZSol_of_nonneg_twoPeakon`
   - `Papers.arxiv_2002_00399.exists_twoPeakon_not_bounded_of_nonneg`
4. **Sharp amended theorems** (`Papers/arxiv_2002_00399/QHWZSystem.lean` and `CollisionTime.lean`):
   - Smooth local existence & uniqueness (unconditional):
     `Papers.arxiv_2002_00399.exists_isQHWZSol_smooth`,
     `Papers.arxiv_2002_00399.isQHWZSol_eqOn`,
     `Papers.arxiv_2002_00399.exists_global_or_maximal_isQHWZSol`
   - Exact first integrals without dividing by $z$ or $q'$:
     `Papers.arxiv_2002_00399.isQHWZSol_z_eq`,
     `Papers.arxiv_2002_00399.isQHWZSol_z_eq_ne_one_third`,
     `Papers.arxiv_2002_00399.isQHWZSol_h_sq_eq`,
     `Papers.arxiv_2002_00399.isQHWZSol_w_sq_eq`
   - Uniform boundedness on any compact $q$-interval $[q_{\min}, q_{\max}]$ avoiding zeros of $L_a$
     (in particular on $[0, \mu(a)]$ for all $a \neq 0$ via
     `Papers.arxiv_2002_00399.abKernelFactor_ne_zero_on_initialSeparation`):
     `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_abKernelFactor_ne_zero`
   - Global $0 \le q$ boundedness across the parameter regime $a \in (0, 1)$ where
     $\inf_{s \ge 0} L_a(s) = \min(1 - a, 2a) > 0$:
     `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_nonneg_of_mem_Ioo`

---

### Minor Display Typos Noted in Commentary (Non-Theorem Displays)

- **Equations (5) (line 151) and (6) (line 156)**: Substituting $a = 1/3, b = 2$ into Equation (1)
  gives $-\frac{1}{3} u_x^3$ rather than $-u_x^3$ in Equation (5)
  (`Papers.arxiv_2002_00399.abSpatialOp_forq`), and substituting $a = 0, b = 3$ into Equation (1)
  gives $u^3$ rather than $\frac{1}{3} u^3$ in Equation (6)
  (`Papers.arxiv_2002_00399.abSpatialOp_novikov`).
- **Equation (16) (line 354), Case 2 (line 445), and Case 4 (line 519)**: Missing closing delimiter
  `|` in $e^{-2\lvert q(t)\rvert}$ on lines 354 and 445, and $q(0) = q_1(0) - q_2(0) = \mu$ on
  line 519 is a sign typo for $q(0) = q_2(0) - q_1(0) = \mu$ (since $q_1(0) = 0$ and
  $q_2(0) = \mu$ on line 500).

## Source & Attribution

- **Title**: *Non-uniqueness for the ab-family of equations*
- **Author(s)**: John Holmes, Rajan Puri
- **Copyright**: Copyright © 2020 John Holmes, Rajan Puri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.00399v1 (`arXiv:2002.00399v1`; published in *Journal of
  Mathematical Analysis and Applications* 493 (2021), 124563,
  https://doi.org/10.1016/j.jmaa.2020.124563)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For real parameters $a, b \in \mathbb{R}$, the $ab$-family of Camassa–Holm-type nonlocal dispersive
equations is
$$u_t + u^2 u_x - a u_x^3 + D^{-2} \partial_x\!\left[\frac{b}{3} u^3 + \frac{6 - 6a - b}{2} u u_x^2\right] + D^{-2}\!\left[\frac{2a + b - 2}{2} u_x^3\right] = 0, \qquad u(x, 0) = u_0(x),$$
where $D^{-2} = (1 - \partial_x^2)^{-1}$ is the 1D Helmholtz resolvent on $\mathcal{S}'(\mathbb{R},
\mathbb{C})$ and $u_0 \in H^s(\mathbb{R})$ (`BesselPotentialSpace ℝ ℂ s 2`).

This formalization establishes **Theorem 1.1**
(`Papers.arxiv_2002_00399.exists_distinct_abCauchySolutions`,
`Papers.arxiv_2002_00399.not_unique_abCauchySolution`) unconditionally using Mathlib's
`BesselPotentialSpace` and TauCeti's `TemperedDistribution.laplacianResolvent` carriers: for all
$b \in \mathbb{R}$, $a \neq 0$, and $s < 3/2$, there exist an initial datum $u_0 \in H^s(\mathbb{R})$,
a finite horizon $T > 0$, and two continuous weak Cauchy solutions $U_1, U_2 \in C([0, T];
H^s(\mathbb{R}))$ with $U_1(0) = U_2(0) = u_0$ such that $U_1(t) \neq U_2(t)$ for every
$t \in (0, T]$.

## Module Structure & Source Correspondence

| Module | Source items formalized | Principal Lean declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Equations `(1)`–`(12)` and `(16)`–`(17)` | `Papers.arxiv_2002_00399.helmholtzInv`, `Papers.arxiv_2002_00399.abSpatialOp`, `Papers.arxiv_2002_00399.IsABWeakSolution`, `Papers.arxiv_2002_00399.IsABCauchySolution`, `Papers.arxiv_2002_00399.twoPeakonProfile`, `Papers.arxiv_2002_00399.IsTwoPeakonODESol`, `Papers.arxiv_2002_00399.abKernelFactor`, `Papers.arxiv_2002_00399.IsQHWZSol`, `Papers.arxiv_2002_00399.isQHWZSol_of_isTwoPeakonODESol` |
| `PeakonPairing.lean` | Spatial weak derivatives & distributional $(1 - \partial_x^2)\psi$ pairings | `Papers.arxiv_2002_00399.hasWeakLineDerivOn_peakonProfile`, `Papers.arxiv_2002_00399.hasWeakLineDerivOn_twoPeakonProfile`, `Papers.arxiv_2002_00399.memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two`, `Papers.arxiv_2002_00399.abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two` |
| `PeakonODE.lean` | **Lemma 2.1** (Eqs. `(7)`–`(8)`, lines 195–208), single peakons, space-time reflection | `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_of_ode`, `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_iff_ode`, `Papers.arxiv_2002_00399.singlePeakon_isABWeakSolution`, `Papers.arxiv_2002_00399.isTwoPeakonODESol_reflect` |
| `QHWZSystem.lean` | **Proposition 2.2** (Eqs. `(12)`–`(15)`, lines 272–348), exact first integrals | `Papers.arxiv_2002_00399.exists_isQHWZSol_smooth`, `Papers.arxiv_2002_00399.isQHWZSol_eqOn`, `Papers.arxiv_2002_00399.isQHWZSol_z_eq`, `Papers.arxiv_2002_00399.isQHWZSol_h_sq_eq`, `Papers.arxiv_2002_00399.isQHWZSol_w_sq_eq`, `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_abKernelFactor_ne_zero`, `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_nonneg_of_mem_Ioo`, `Papers.arxiv_2002_00399.exists_maximal_orderedTwoPeakonSol` |
| `SobolevLimit.lean` | **Lemma 2.4** (Eqs. `(19)`–`(20)`, lines 534–560), $H^s(\mathbb{R})$ peakon sharpness & distinctness | `Papers.arxiv_2002_00399.fourier_peakonProfile`, `Papers.arxiv_2002_00399.peakonBessel`, `Papers.arxiv_2002_00399.not_memSobolev_peakonProfile_of_ge`, `Papers.arxiv_2002_00399.continuous_peakonBessel`, `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision`, `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_both_zero`, `Papers.arxiv_2002_00399.twoPeakonBessel_ne_peakonBessel` |
| `CollisionTime.lean` | **Lemma 2.3** (Eqs. `(16)`–`(18)`, lines 350–526), Cases 1–4 + $b = 2$ & overtaking solitons | `Papers.arxiv_2002_00399.initialSeparation`, `Papers.arxiv_2002_00399.abKernelFactor_ne_zero_on_initialSeparation`, `Papers.arxiv_2002_00399.exists_twoPeakon_collision_or_vanishing`, `Papers.arxiv_2002_00399.exists_initial_twoPeakon_collision_or_vanishing`, `Papers.arxiv_2002_00399.exists_smaller_behind_larger_collision` |
| `NonUniqueness.lean` | **Theorem 1.1** (lines 164–166) & Section 2.1 assembly | `Papers.arxiv_2002_00399.exists_distinct_abCauchySolutions`, `Papers.arxiv_2002_00399.not_unique_abCauchySolution`, `Papers.arxiv_2002_00399.exists_distinct_abCauchySolutions_of_trajectory`, `Papers.arxiv_2002_00399.forq_nonunique_H1`, `Papers.arxiv_2002_00399.exists_nonzero_distinct_abCauchySolutions_of_neg_pos`, `Papers.arxiv_2002_00399.ab_nonunique_neg_one_three` |
| `Errata.lean` | Sharpness counterexamples for Lemma 2.1 and finite-time blow-up refutation for Proposition 2.2 | `Papers.arxiv_2002_00399.exists_coincident_peaks_weakSolution_not_ode`, `Papers.arxiv_2002_00399.exists_vanishing_momentum_weakSolution_not_ode`, `Papers.arxiv_2002_00399.exists_discontinuous_peaks_weakSolution_not_ode`, `Papers.arxiv_2002_00399.exists_pos_abKernelFactor_eq_zero`, `Papers.arxiv_2002_00399.exists_isQHWZSol_finite_time_blowup`, `Papers.arxiv_2002_00399.not_bounded_isQHWZSol_of_nonneg_twoPeakon`, `Papers.arxiv_2002_00399.exists_twoPeakon_not_bounded_of_nonneg` |
