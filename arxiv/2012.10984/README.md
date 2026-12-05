# A Characterization of Holomorphic Mappings on a Poly-Plane (`arXiv:2012.10984 (v1)`)

Lean 4 formalization of Armen Edigarian's paper characterizing holomorphic mappings $f : \mathbb{H}^n \to \mathbb{H}$ satisfying the diagonal translation law $f(z_1 + c, \dots, z_n + c) = f(z_1, \dots, z_n) + c$ for some $c > 0$.

## Formalization Notes

The notes below record statement and proof discrepancies observed in the compiled text of Armen Edigarian, *"A characterization of holomorphic mappings on a poly-plane"* (`arXiv:2012.10984 (v1)`, `2020-12-20` initial `v1` snapshot, `main.tex`, lines 1–256 strictly prior to `\end{document}`). All counterexamples below are proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2012_10984/Errata.lean) using the canonical upper half-plane and complex-differentiability types.

### 1. Asymptotic Poincaré-Distance Estimate (Lemma 6, `main.tex` lines 182–186)

- **Compiled statement**: For $a, b \in \mathbb{H}$ with $|a| < |b|$, Lemma 6 states
  $$\left| d_{\mathbb{H}}(a, b) - \frac{1}{2} \log \frac{|b|^2}{\mathrm{Im}\, a \, \mathrm{Im}\, b} \right| \le \frac{|a|}{|b|}.$$
- **Note**: Using the exact formula $d_{\mathbb{H}}(a, b) = \log \frac{|a - \bar{b}| + |a - b|}{2 \sqrt{\mathrm{Im}\, a \, \mathrm{Im}\, b}}$, the left-hand side equals $\left|\log \frac{|a - \bar{b}| + |a - b|}{2 |b|}\right|$. When $a$ and $b$ lie near the positive real axis, $\frac{|a - \bar{b}| + |a - b|}{2 |b|}$ can be arbitrarily close to $1 - \frac{|a|}{|b|}$, whose logarithm has absolute value $-\log(1 - |a|/|b|) > |a|/|b|$, diverging as $|a|/|b| \to 1^-$ (and already exceeding $|a|/|b|$ whenever $a, b$ are close enough to the positive real axis with $a/b \in (0, 1)$).
- **Lean counterexample**: [`Papers.arxiv_2012_10984.erratum_lemma_182_counterexample`](Papers/arxiv_2012_10984/Errata.lean) takes $a = \frac{4}{5} + \frac{i}{20}$ and $b = 1 + \frac{i}{20}$ in $\mathbb{H}$, verifying $|a| < |b|$ and $\frac{|a|}{|b|} < 1 < \left|d_{\mathbb{H}}(a, b) - \frac{1}{2} \log \frac{|b|^2}{\mathrm{Im}\, a \, \mathrm{Im}\, b}\right|$.
- **Formalized statement**: [`Hyperbolic.lean`](Papers/arxiv_2012_10984/Hyperbolic.lean) proves the exact identity (`Papers.arxiv_2012_10984.poincareDist_sub_half_log_eq`), the sharp bounds $\log(1 - |a|/|b|) \le \cdots \le \log(1 + |a|/|b|)$, the universal bound $\le -\log(1 - |a|/|b|)$ for $|a| < |b|$ (`Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le`), and the linear bound $\le 2|a|/|b|$ under $|a| \le |b|/2$ (`Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le_two_mul_div`), which suffices for Corollary 7.

### 2. Differentiated Schwarz Integrals (Proof of Lemma 5, `main.tex` lines 127–128)

- **Compiled statement**: Differentiating the Schwarz integral formula
  $$\mathrm{Re}(f(z)) = \frac{1}{2\pi} \int_0^{2\pi} \mathrm{Re}(f(Re^{i\theta}))\, \mathrm{Re}\!\left(\frac{Re^{i\theta} + z}{Re^{i\theta} - z}\right) d\theta,$$
  lines 127–128 write
  $$\mathrm{Re}(f'(z)) = \frac{1}{2\pi} \int_0^{2\pi} \mathrm{Re}(f(Re^{i\theta})) \frac{2Re^{i\theta}}{(Re^{i\theta} - z)^2}\, d\theta,$$
  $$\mathrm{Re}(f''(z)) = \frac{1}{2\pi} \int_0^{2\pi} \mathrm{Re}(f(Re^{i\theta})) \frac{-4Re^{i\theta}}{(Re^{i\theta} - z)^3}\, d\theta.$$
- **Note**: In the first formula, the right-hand side evaluates $f'(z)$ rather than $\mathrm{Re}(f'(z))$ (missing $\mathrm{Re}(\cdot)$ on the complex kernel). In the second formula, differentiating $\frac{2Re^{i\theta}}{(Re^{i\theta} - z)^2}$ with respect to $z$ yields $\frac{+4Re^{i\theta}}{(Re^{i\theta} - z)^3}$ (rather than $-4Re^{i\theta}$), and the right-hand side again represents $f''(z)$ rather than $\mathrm{Re}(f''(z))$ unless $\mathrm{Re}(\cdot)$ is taken. (In addition, line 135 stops at $\mathrm{Re}(f'') = 0$ without explicitly noting that an entire function with constant purely imaginary second derivative and linear real-part growth must have $f'' = 0$.)
- **Lean counterexamples**:
  - [`Papers.arxiv_2012_10984.erratum_lemma5_proof_line127_counterexample`](Papers/arxiv_2012_10984/Errata.lean) exhibits $f(w) = iw$ (satisfying the linear-growth hypothesis $\mathrm{Re}(f(w)) \le |w| + 1$) at $R = 1, z = 0$, where $\mathrm{Re}(f'(0)) = 0$ while the right-hand integral equals $i$.
  - [`Papers.arxiv_2012_10984.erratum_lemma5_proof_line128_counterexample`](Papers/arxiv_2012_10984/Errata.lean) exhibits $f(w) = w^2$ at $R = 1, z = 0$, where $\mathrm{Re}(f''(0)) = 2$ while the right-hand integral evaluates to $-2$.
- **Formalized statement**: [`Linearity.lean`](Papers/arxiv_2012_10984/Linearity.lean) proves Lemma 5 (`Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_norm`, `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_sup'`) cleanly via the Borel–Carathéodory inequality and the entire linear-growth Liouville theorem.

### 3. Triangle Inequality and Coordinate Notation (Proof of Corollary 7, `main.tex` lines 201 and 209)

- **Compiled statement**: Line 201 writes
  $$d_{\mathbb{H}}(f(z), t_j a) = d_{\mathbb{H}}(f(z), f(t_j w)) + d_{\mathbb{H}}(f(t_j w), t_j a).$$
- **Note**: By the triangle inequality on $(\mathbb{H}, d_{\mathbb{H}})$, the relation is $\le$ rather than $=$. In general, even under all standing and local hypotheses of Corollary 7, $f(t_j w)$ does not lie on the hyperbolic geodesic segment from $f(z)$ to $t_j a$, so strict inequality holds. (Additionally, line 209 writes $d_{\mathbb{H}}(z_k, t_j w_k)$ as shorthand for $d_{\mathbb{H}}(z_k, t_j i w_k)$ where $w = (iw_1, \dots, iw_n)$.)
- **Lean counterexample**: [`Papers.arxiv_2012_10984.erratum_corollary_line201_counterexample`](Papers/arxiv_2012_10984/Errata.lean) takes $n = 1$, $f(u) = u_0 + i$, $w = (1)$, $t_k = k + 2$, $a = i$, $z = (1 + i)$, and $j = 0$, verifying all hypotheses of Corollary 7 while showing $d_{\mathbb{H}}(1 + 2i, 2i) < d_{\mathbb{H}}(1 + 2i, 3i) \le d_{\mathbb{H}}(1 + 2i, 3i) + d_{\mathbb{H}}(3i, 2i)$ (since $\cosh(2 d_{\mathbb{H}}(1 + 2i, 2i)) = \frac{9}{8} < \frac{7}{6} = \cosh(2 d_{\mathbb{H}}(1 + 2i, 3i))$).
- **Formalized statement**: [`Hyperbolic.lean`](Papers/arxiv_2012_10984/Hyperbolic.lean) uses the triangle inequality (`poincareDist_triangle`) in the proof of `Papers.arxiv_2012_10984.im_ge_norm_sq_div_im_of_tendsto`.

## Source & Attribution

- **Title**: *A characterization of holomorphic mappings on a poly-plane*
- **Author**: Armen Edigarian (Wydział Matematyki i Informatyki, Uniwersytet Jagielloński)
- **Copyright**: Copyright © 2020 Armen Edigarian (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2012.10984](https://arxiv.org/abs/2012.10984) (`arXiv:2012.10984 (v1)`, dated `2020-12-20`, initial `v1` snapshot; no separate DOI is supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and adapted work are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2012_10984/*.lean`, together with this `README.md`, are an AI-generated formalization adapted from `main.tex`.
- **Non-Endorsement**: No endorsement by or affiliation with Armen Edigarian or Uniwersytet Jagielloński is implied.

## Scope

- **Scope**: Formalizes every mathematical definition, proposition, lemma, theorem, corollary, and remark in the compiled body of `main.tex` (lines 1–256, strictly prior to `\end{document}`; uncompiled post-`\end{document}` scratch fragments on lines 258–309 are excluded).
- **Discrepancy Repairs**: Three statement/proof discrepancies in the compiled source are documented with Lean counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2012_10984/Errata.lean). In particular, the asymptotic Poincaré-distance bound at lines 182–186 (Lemma 6) is formalized with the sharp upper bound $-\log(1 - |a|/|b|)$ for $|a| < |b|$ and $2|a|/|b|$ for $|a| \le |b|/2$ (`Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le`, `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le_two_mul_div`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Setup & lines 170–179 | Poly-plane $\mathbb{H}^n$, diagonal map, Poincaré distances $d_{\mathbb{H}}$, $d_{\mathbb{H}^n}$ | [`Defs.lean`](Papers/arxiv_2012_10984/Defs.lean) | `Papers.arxiv_2012_10984.polySet`, `Papers.arxiv_2012_10984.diag`, `Papers.arxiv_2012_10984.polyEquiv`, `Papers.arxiv_2012_10984.poincareDist`, `Papers.arxiv_2012_10984.polyDist` |
| Lines 170–216 (Schwarz–Pick, Lemma 6, Corollary 7) | Poly-plane Schwarz–Pick, Poincaré asymptotics, radial imaginary-part lower bound | [`Hyperbolic.lean`](Papers/arxiv_2012_10984/Hyperbolic.lean) | `Papers.arxiv_2012_10984.poincareDist_map_le`, `Papers.arxiv_2012_10984.poincareDist_sub_half_log_eq`, `Papers.arxiv_2012_10984.abs_poincareDist_sub_half_log_le`, `Papers.arxiv_2012_10984.im_ge_norm_sq_div_im_of_tendsto` |
| Lines 79–167 (Proposition 3, Lemma 5, Theorem 4) | Montel compactness, pointwise-to-locally-uniform limit, $\mathbb{R}$-translation invariance, several-variable Liouville, affine convex characterization | [`Linearity.lean`](Papers/arxiv_2012_10984/Linearity.lean) | `Papers.arxiv_2012_10984.tendstoLocallyUniformlyOn_of_tendsto_polySet`, `Papers.arxiv_2012_10984.exists_subseq_tendstoLocallyUniformlyOn_polySet`, `Papers.arxiv_2012_10984.eq_add_real_of_tendsto_div_of_add_const`, `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_norm`, `Papers.arxiv_2012_10984.exists_affine_convex_eq_of_add_real` |
| Lines 50–74, 218–237 (Theorem 1, Theorem 2, Remark 8) | Diagonal scaling limit, main scaling & rigidity theorems, partial-derivative rigidity, homogeneous cone & $n=2$ witnesses | [`Main.lean`](Papers/arxiv_2012_10984/Main.lean) | `Papers.arxiv_2012_10984.tendsto_div_diag_I_of_add_const`, `Papers.arxiv_2012_10984.tendsto_scaling_linear_and_eq_add_of_im_eq`, `Papers.arxiv_2012_10984.eq_sum_mul_of_diag_eq_of_partialDeriv_of_add_const`, `Papers.arxiv_2012_10984.homogeneousProd`, `Papers.arxiv_2012_10984.thm1_joint_nonvacuity_n2`, `Papers.arxiv_2012_10984.homogeneousProd_n2_not_affine` |
| Lines 127–128, 182–186, 201 | Counterexamples on genuine carriers for source discrepancies | [`Errata.lean`](Papers/arxiv_2012_10984/Errata.lean) | `Papers.arxiv_2012_10984.erratum_lemma_182_counterexample`, `Papers.arxiv_2012_10984.erratum_lemma5_proof_line127_counterexample`, `Papers.arxiv_2012_10984.erratum_lemma5_proof_line128_counterexample`, `Papers.arxiv_2012_10984.erratum_corollary_line201_counterexample` |
