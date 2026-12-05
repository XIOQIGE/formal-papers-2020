# Octonionic Quadratic Equations (`arXiv:2012.15746v1`)

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of T. Kalpa Madhawa, *"Octonionic Quadratic Equations"* (`arXiv:2012.15746v1`). All sound definitions, algebraic identities, Lemmas 2.1–2.2, Theorem 2.3 (Cases 1–4), Examples 1–4, Lemma 3.1, and Theorem 3.2(i) are proved unconditionally, while Theorem 3.2(ii) (`main.tex:625`) is formally refuted by counterexample due to octonionic non-associativity and replaced by exact associator and nuclear characterizations (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Octonionic Quadratic Equations*
- **Author(s)**: T. Kalpa Madhawa
- **Copyright**: Copyright © 2020 T. Kalpa Madhawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15746 (`arXiv:2012.15746v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3.2(ii)** (`main.tex:625`, `arXiv:2012.15746v1`): The published equality $\sigma_l(A) = \{a + bt : t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$ for all $2 \times 2$ octonionic matrices with $bc \neq 0$ is false in general due to octonionic non-associativity. Formalized standard-Lean-axioms disproofs: `Papers.arxiv_2012_15746.theorem_3_2_part2_disproof` and `Papers.arxiv_2012_15746.theorem_3_2_part2_counterexample` (standing-hypothesis non-vacuity: `Papers.arxiv_2012_15746.theorem_3_2_part2_repaired_nonvacuous`). See [Formalization Notes](#formalization-notes). Downstream results not formalized (depend on refuted Theorem 3.2(ii)): None (Theorem 3.2(ii) is the final theorem of the paper; the unconditional inclusion `theorem_3_2_part2_superset`, exact associator characterization `mem_octLeftSpectrum_twoByTwo_iff_associator`, and repaired equality under $b^{-1}(a - d) \in \mathbb{R}$ `theorem_3_2_part2_repaired` are proved).
- **Theorem 2.3 Case 2 geometric conclusion** (`main.tex:456`, `arXiv:2012.15746v1`): The proof prose concludes that the solutions form the entire $7$-sphere $S^7$ of norm $\sqrt{c}$; every solution satisfies $|x|^2 = c$ (`Papers.arxiv_2012_15746.normSq_eq_of_case2`), but the solution set is strictly the $6$-sphere section $\mathrm{Re}(x) = -b/2$, refuted as a full $7$-sphere by `Papers.arxiv_2012_15746.case2_not_full_seven_sphere`. See [Formalization Notes](#formalization-notes).

## Mathematical Scope & Verification Status

This formalization covers the compiled mathematical content of `arXiv:2012.15746v1` using Hamilton's real quaternions (`Quaternion ℝ`) and the real division octonions (`TauCeti.DivisionOctonionReal`, realized as the Cayley–Dickson double `TauCeti.CayleyDickson ℍ[ℝ]`), with all paper-specific declarations and scoped instances placed inside `namespace Papers.arxiv_2012_15746`:

- **Section 1 (Quaternions and Octonions)**: Complete quaternion cyclic multiplication table, complex-pair decomposition, multiplicative inverse, Euler's four-squares identity, unit-imaginary exponential formula, polar form (`quat_polar_form`), octonionic real/imaginary decomposition, complete 49-entry Fano plane multiplication table, Degen's eight-squares identity, explicit non-associativity witness, scoped power-associativity, and quadratic depression/splitting identities. All claims hold unconditionally.
- **Section 2 (Octonionic Quadratic Formulas & Examples 1–4)**: Existence and algebraic uniqueness of the positive root of the depressed resolvent cubic (`lemma_2_1`), full if-and-only-if characterization and cardinality bound ($\le 2$) for the coupled real algebraic system (`lemma_2_2_iff`, `lemma_2_2_at_most_two`, `lemma_2_2_exists`), full if-and-only-if root characterizations across all four coefficient cases (`theorem_2_3_case1`, `theorem_2_3_case2`, `normSq_eq_of_case2`, `case2_not_full_seven_sphere`, `theorem_2_3_case3`, `theorem_2_3_case4`, unified `theorem_2_3`), universal root existence (`exists_root_quadratic`), and exact solution sets for all four worked examples (`example_1`–`example_4`, plus `example_2_infinite`).
- **Section 3 (Left Spectrum of $2 \times 2$ Octonionic Matrices)**: Left eigenpairs and left spectrum (`IsOctLeftEigenpair`, `octLeftSpectrum`), nonemptiness (`nonempty_octLeftSpectrum`), unconditional affine equivariance $\sigma_l(pI + qA) = \{p + qt \mid t \in \sigma_l(A)\}$ for all $p, q \in \mathbb{O}$ (`lemma_3_1`), and triangular characterization $\sigma_l(A) = \{a, d\}$ when $bc = 0$ (`theorem_3_2_part1`). For non-triangular matrices ($bc \neq 0$), the quadratic root set $\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$ is always contained in $\sigma_l(A)$ (`theorem_3_2_part2_superset`), while the reverse inclusion fails in general due to non-associativity (`theorem_3_2_part2_counterexample`, `theorem_3_2_part2_disproof`). The exact associator characterization (`mem_octLeftSpectrum_twoByTwo_iff_associator`) and sharp equality under $b^{-1}(a - d) \in \mathbb{R}$ (`theorem_3_2_part2_repaired`, `theorem_3_2_part2_repaired_nonvacuous`, `theorem_3_2_part2_repaired_diag_eq`) are proved; see [Formalization Notes](#formalization-notes).

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2012_15746`) |
| :--- | :--- | :--- |
| Umbrella export | [Papers/arxiv_2012_15746.lean](Papers/arxiv_2012_15746/) | Re-exports all four paper modules |
| Sec. 1.1–1.2, Figs. 1.1–1.2, eq. (1.1)–(1.17) | [Algebra.lean](Papers/arxiv_2012_15746/Algebra.lean) | `quatI`..`quatK`, `quat_polar_form`, `octOfReal`, `octRe`, `octIm`, `octI`..`octKL`, `oct_inv_eq`, `degen_eight_squares`, `oct_nonassoc_witness`, `oct_depress_quadratic` |
| Sec. 2, Lemma 2.1, Lemma 2.2 | [RealSystem.lean](Papers/arxiv_2012_15746/RealSystem.lean) | `cubicPolyVal`, `lemma_2_1`, `uniquePosCubicRoot`, `IsRealSystemSol`, `realSystemFormulaSol`, `lemma_2_2_iff`, `lemma_2_2_at_most_two`, `lemma_2_2_exists` |
| Sec. 2, Theorem 2.3 (Cases 1–4), Examples 1–4 | [QuadraticFormula.lean](Papers/arxiv_2012_15746/QuadraticFormula.lean) | `theorem_2_3_case1`, `theorem_2_3_case2`, `normSq_eq_of_case2`, `case2_not_full_seven_sphere`, `case3Rho`, `case3Root`, `theorem_2_3_case3`, `theorem_2_3_case4`, `theorem_2_3`, `exists_root_quadratic`, `example_1`..`example_4`, `example_2_infinite` |
| Sec. 3, Lemma 3.1, Theorem 3.2(i)–(ii) | [LeftSpectrum.lean](Papers/arxiv_2012_15746/LeftSpectrum.lean) | `IsOctLeftEigenpair`, `octLeftSpectrum`, `nonempty_octLeftSpectrum`, `lemma_3_1`, `theorem_3_2_part1`, `theorem_3_2_part2_counterexample`, `theorem_3_2_part2_disproof`, `theorem_3_2_part2_superset`, `mem_octLeftSpectrum_twoByTwo_iff_associator`, `theorem_3_2_part2_repaired`, `theorem_3_2_part2_repaired_nonvacuous`, `leftSpectrum_benchmark_example` |

## Formalization Notes

All findings below refer to the compiled source `main.tex` of `arXiv:2012.15746v1` (*Octonionic Quadratic Equations*, T. Kalpa Madhawa).

### 1. Statement Discrepancy in Theorem 3.2(ii) (Non-Triangular $2 \times 2$ Left Spectrum)

- **Source location**: `arXiv:2012.15746v1`, Section 3, Theorem 3.2(ii) (`main.tex:625`, proof at `main.tex:655`–`main.tex:664`).
- **Published statement**: For a $2 \times 2$ octonionic matrix
  $$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}, \qquad a, b, c, d \in \mathbb{O},$$
  with $bc \neq 0$, Theorem 3.2(ii) states that the left spectrum of $A$ is
  $$\sigma_l(A) = \{a + bt : t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}.$$
- **Mathematical discrepancy**:
  The inclusion $\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\} \subseteq \sigma_l(A)$ holds unconditionally (formalized as `Papers.arxiv_2012_15746.theorem_3_2_part2_superset`). However, the reverse inclusion $\sigma_l(A) \subseteq \{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$ does not hold in general over the octonions $\mathbb{O}$ due to non-associativity.

  Specifically, after reducing via Lemma 3.1 ($A = aI + bM$ with $M = \begin{pmatrix} 0 & 1 \\ b^{-1}c & b^{-1}(d - a) \end{pmatrix}$ and $\mu = a + bt$), a nonzero vector $v = \begin{pmatrix} x \\ y \end{pmatrix} \in \mathbb{O}^2$ satisfies $Mv = tv$ if and only if $x \neq 0$, $y = tx$, and
  $$(b^{-1}c)x + \bigl(b^{-1}(d - a)\bigr)(tx) = t(tx) = t^2 x.$$
  Rearranging gives
  $$\bigl(t^2 + b^{-1}(a - d)t - b^{-1}c\bigr)x = \bigl(b^{-1}(a - d)t\bigr)x - b^{-1}(a - d)(tx) = \bigl[b^{-1}(a - d),\, t,\, x\bigr],$$
  where $[u, v, w] = (uv)w - u(vw)$ is the octonionic associator. Unlike in the quaternionic setting (where $[u, v, w] = 0$ identically), this associator need not vanish when $b^{-1}(a - d)$, $t$, and $x$ do not lie in a common associative subalgebra, so canceling $x \neq 0$ to obtain $t^2 + b^{-1}(a - d)t - b^{-1}c = 0$ is not valid in general.

- **Counterexample and universal disproof (`Papers.arxiv_2012_15746.theorem_3_2_part2_counterexample`, `Papers.arxiv_2012_15746.theorem_3_2_part2_disproof`)**:
  In `TauCeti.DivisionOctonionReal`, consider the matrix
  $$A = \begin{pmatrix} 0 & 1 \\ -1 + \mathbf{il} & \mathbf{i} \end{pmatrix},$$
  so $a = 0$, $b = 1$, $c = -1 + \mathbf{il}$, $d = \mathbf{i}$, and $bc = -1 + \mathbf{il} \neq 0$.
  1. Taking $\mu = \mathbf{l}$ and the nonzero vector $v = \begin{pmatrix} \mathbf{k} \\ -\mathbf{kl} \end{pmatrix} \in \mathbb{O}^2$, the Fano plane products give
     $$Av = \begin{pmatrix} -\mathbf{kl} \\ (-1 + \mathbf{il})\mathbf{k} + \mathbf{i}(-\mathbf{kl}) \end{pmatrix} = \begin{pmatrix} -\mathbf{kl} \\ -\mathbf{k} + \mathbf{jl} - \mathbf{jl} \end{pmatrix} = \begin{pmatrix} \mathbf{l}\mathbf{k} \\ \mathbf{l}(-\mathbf{kl}) \end{pmatrix} = \mathbf{l}v,$$
     so $\mathbf{l} \in \sigma_l(A)$.
  2. On the other hand, $a + bt = \mathbf{l}$ uniquely forces $t = \mathbf{l}$, for which
     $$t^2 + b^{-1}(a - d)t - b^{-1}c = \mathbf{l}^2 - \mathbf{i}\mathbf{l} - (-1 + \mathbf{il}) = -1 - \mathbf{il} + 1 - \mathbf{il} = -2\mathbf{il} \neq 0.$$
     Hence $\mathbf{l} \notin \{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}$.

- **Repaired characterizations (`Papers.arxiv_2012_15746` in `LeftSpectrum.lean`)**:
  1. **Unconditional inclusion** (`theorem_3_2_part2_superset`): For all $a, b, c, d \in \mathbb{O}$ with $bc \neq 0$,
     $$\{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\} \subseteq \sigma_l(A).$$
  2. **Exact associator characterization** (`mem_octLeftSpectrum_twoByTwo_iff_associator`): For all $a, b, c, d \in \mathbb{O}$ with $bc \neq 0$,
     $$\sigma_l(A) = \bigl\{a + bt \;\big|\; \exists x \in \mathbb{O} \setminus \{0\},\; \bigl(t^2 + b^{-1}(a - d)t - b^{-1}c\bigr)x = \bigl[b^{-1}(a - d),\, t,\, x\bigr]\bigr\}.$$
  3. **Exact quadratic equality under nuclearity** (`theorem_3_2_part2_repaired`, `theorem_3_2_part2_repaired_nonvacuous`, `theorem_3_2_part2_repaired_diag_eq`): Whenever $bc \neq 0$ and $b^{-1}(a - d) \in \mathbb{R}$ (which coincides with the left nucleus of $\mathbb{O}$, and holds in particular when $a = d$ or when $a, d \in \mathbb{R}$ and $b \in \mathbb{R} \setminus \{0\}$), the associator vanishes for all $t, x \in \mathbb{O}$ and exact equality holds:
     $$\sigma_l(A) = \{a + bt \mid t^2 + b^{-1}(a - d)t - b^{-1}c = 0\}.$$

### 2. Geometric Conclusion in Theorem 2.3 Case 2 ($S^7$ vs. $S^6$)

- **Source location**: `arXiv:2012.15746v1`, Section 2, proof of Theorem 2.3 Case 2 (`main.tex:456`).
- **Published statement**: After showing $|x|^2 = c$ for every solution $x$ of $x^2 + bx + c = 0$ with $b, c \in \mathbb{R}$ and $b^2 < 4c$, the proof concludes: *"Solutions are set of all points on $S^7$ ($7$-sphere) in 8-dimension with norm equal to $\sqrt{c}$."*
- **Mathematical discrepancy**: Every solution satisfies $|x|^2 = c$ (`Papers.arxiv_2012_15746.normSq_eq_of_case2`), so the solution set is contained in the $7$-sphere $\{x \in \mathbb{O} \mid |x|^2 = c\}$. However, because every solution also satisfies the linear constraint $\mathrm{Re}(x) = -b/2$, the solution set is strictly the $6$-sphere $S^6$ obtained by intersecting that $7$-sphere with the affine hyperplane $\mathrm{Re}(x) = -b/2$, rather than the entire $7$-sphere.
- **Counterexample (`Papers.arxiv_2012_15746.case2_not_full_seven_sphere`)**: For $b = 0, c = 1$ ($b^2 = 0 < 4 = 4c$), the octonion $x = 1 \in \mathbb{O}$ satisfies $|1|^2 = 1$, yet $1^2 + 0 \cdot 1 + 1 = 2 \neq 0$. Thus $\{x \in \mathbb{O} \mid x^2 + 1 = 0\} \neq \{x \in \mathbb{O} \mid |x|^2 = 1\}$.
