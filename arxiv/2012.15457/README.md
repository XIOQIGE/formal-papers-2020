# Formalization of `arXiv:2012.15457v1`: *Topological $R$-Pressure and Topological Pressure of Free Semigroup Actions*

## Formalization Notes

The notes below record mathematical statement discrepancies identified in `main.tex` (`arXiv:2012.15457v1`, Yinan Zheng and Qian Xiao, *Topological $R$-pressure and topological pressure of free semigroup actions*) during formalization in Lean 4, together with compiling counterexamples and adjusted formulations.

### 1. Section 3, Lemma 3.1(1) (`main.tex`, lines 360–395): Strict Threshold Discrepancy When $n r \in \mathbb{Z}$

- **Compiled statement**: Lemma 3.1(1) (lines 360–363) asserts that for every $n \ge 1$, $\varepsilon > 0$, and $0 < r < 1$,
  $$Q_n(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r) \le Q_n^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r).$$
- **Note**: In the proof (lines 374–395), the authors take a maximal $(w, \varepsilon, r)$-separated set $E$ and claim that if $x \notin \bigcup_{y \in E} B(y, w, \varepsilon, r)$, then
  $$\frac{1}{|w|} \mathrm{Card}\{w' \le w : d(f_{w'} x, f_{w'} y) < \varepsilon\} < 1 - r,$$
  so the complement count satisfies $> r$. However, membership $x \in B(y, w, \varepsilon, r)$ is defined by the *strict* inequality $\frac{1}{|w|} \mathrm{Card}\{w' \le w : d(f_{w'} x, f_{w'} y) < \varepsilon\} > 1 - r$ (line 270). Its negation is the *non-strict* inequality $\le 1 - r$, which gives only $\frac{1}{|w|} \mathrm{Card}\{w' \le w : d(f_{w'} x, f_{w'} y) \ge \varepsilon\} \ge r$ (not $> r$). Whenever $n r \in \mathbb{Z}$, equality can occur on both sides, so a maximal $(w, \varepsilon, r)$-separated set need not be $(w, \varepsilon, r)$-spanning.
- **Compiling counterexample**: Formalized as `Papers.arxiv_2012_15457.exists_counterexample_lemma_3_1_1` in [`RPressureSeparated.lean`](Papers/arxiv_2012_15457/RPressureSeparated.lean). Let $X = \{0, 1, 2\} \subset \mathbb{R}$ carry the Euclidean subspace metric ($d(0, 1) = d(1, 2) = 1$, $d(0, 2) = 2$), with $m = 1$, continuous self-map $f_0 : X \to X$ defined by $f_0(0) = 0$, $f_0(1) = 0$, $f_0(2) = 1$, potential $\varphi \equiv 0$, $n = 2$, $\varepsilon = 1/2$, and $r = 1/2$. For the unique word $w_0$ of length $2$, its two nonempty suffixes give $f_0(x)$ and $f_0^2(x)$: on $\{0, 1\}$ both iterates equal $0$, whereas for $x = 2$ the iterates are $(1, 0)$, which differ from $(0, 0)$ at $1$ of the $2$ suffixes ($1/2$ is not $> 1/2$ and not $< 1/2$ in the strict threshold). Hence no two points are $(w_0, 1/2, 1/2)$-separated (so $Q_2^s(f_0, 0, 1/2, 1/2) = 1$), whereas $B(0, w_0, 1/2, 1/2) = \{0, 1\}$ and $B(2, w_0, 1/2, 1/2) = \{2\}$ are disjoint, so any $(w_0, 1/2, 1/2)$-spanning set requires at least $2$ points ($Q_2(f_0, 0, 1/2, 1/2) = 2 > 1$).
- **Adjusted formulations (proved in [`RPressureSeparated.lean`](Papers/arxiv_2012_15457/RPressureSeparated.lean))**:
  1. `semigroupRSpanPartitionSum_le_sep_of_not_int`: $Q_n(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r) \le Q_n^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r)$ holds verbatim whenever $n r \notin \mathbb{Z}$.
  2. `semigroupRSpanPartitionSum_le_sep_of_lt`: $Q_n(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r) \le Q_n^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r')$ holds for all $n \ge 1$ whenever $0 < r' < r < 1$.
  3. `semigroupRSpanPartitionSum_succ_le`: an unconditional one-step inequality valid for all $n \ge 1$ and all $0 < r < 1$ (including $n r \in \mathbb{Z}$), from which Theorem 3.2 ($P_r \le P_r^s$, `semigroupRPressure_le_semigroupRSepPressure`) follows unconditionally without needing Lemma 3.1(1) at $n r \in \mathbb{Z}$.

### 2. Section 4, Lemma 4.1 (`main.tex`, lines 689–716): One-Step Index Shift Between Word Suffixes and Skew-Product Iterates

- **Compiled statement**: Lemma 4.1 (lines 689–695) states that for all $n \ge 1$, $\varepsilon > 0$, $\varphi \in C(X, \mathbb{R})$, and $g(\omega, x) = \varphi(x)$,
  $$Q_n(F, g, \varepsilon, r) \le K(\varepsilon, r) m^n Q_n(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r).$$
- **Formalization note**: For a word $w = \overline{\omega|_{[0, n-1]}}$ of length $n$, its $n$ nonempty suffixes $w' \le w$ correspond to iterates $t = 1, \ldots, n$ of the skew-product transformation $F$, whereas the single-map $r$-Bowen ball $B((\omega, y), n, \varepsilon, r', F)$ counts iterates $t = 0, \ldots, n - 1$ (dropping $t = n$ and including $t = 0$, where $d(x, y)$ need not be $< \varepsilon$). Consequently, the number of $\varepsilon$-close iterates on $\{0, \ldots, n - 1\}$ is at least $(\text{good suffix count}) - 1 > (1 - r) n - 1$. Shifting $r < r' < 1$ absorbs this $1 / n$ boundary difference for all $n > 1 / (r' - r)$ (and finitely many initial $n$ into $K(\varepsilon, r, r')$), yielding `singleRSpanPartitionSum_skewProduct_le_of_lt` and `singleRPressure_skewProduct_le_of_lt` ($P_{r'}(F, g) \le \log m + P_r(f_0, \ldots, f_{m-1}, \varphi)$) in [`MainResults.lean`](Papers/arxiv_2012_15457/MainResults.lean), from which Theorem 1.4 ($\lim_{r \to 0^+} P_r = P$) follows unchanged by taking $r' = 2r \to 0^+$.

### 3. Section 3, Remark 3.2 (`main.tex`, lines 322–324): $m = 1$ Coincidence and Surjectivity

- **Compiled statement**: Remark 3.2 (`main.tex`, lines 322–324) states that when $m = 1$, $P_r(f_0, \varphi)$ coincides with Chen's single-map topological $r$-pressure $P_r(f_0, \varphi)$.
- **Formalization note**: Because `wordRBall` and `wordBirkhoffSum` index iterates $1, \ldots, n$ whereas `singleRBall` and `birkhoffSum` index iterates $0, \ldots, n - 1$, fixed-$r$ equality `semigroupRPressure_fin_one_of_surjective` is proved in [`RPressureBasic.lean`](Papers/arxiv_2012_15457/RPressureBasic.lean) under `Function.Surjective (f 0)`. For arbitrary continuous `f 0` without surjectivity, unconditional two-sided strict-$r$ inequalities (`semigroupRPressure_le_singleRPressure_of_lt` and `singleRPressure_le_semigroupRPressure_of_lt`) hold and yield $\lim_{r \to 0^+} P_r(f_0, \varphi) = P(f_0, \varphi)$ (`tendsto_semigroupRPressure_fin_one`).

## Source & Attribution

- **Title**: *Topological $R$-pressure and topological pressure of free semigroup actions*
- **Author(s)**: Yinan Zheng, Qian Xiao
- **Copyright**: Copyright © 2020 Yinan Zheng, Qian Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15457 (`arXiv:2012.15457`, version `v1`, submitted 2020-12-31)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2012.15457v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Section 1 — Single-Map Topological $r$-Entropy and $r$-Pressure**: Single-map $r$-Bowen balls $B(x, n, \varepsilon, r, f)$, $(n, \varepsilon, r, f)$-spanning sets, finite subcover extraction on compact metric spaces, $h_r(f)$, $P_r(f, \varphi)$, the binomial tail inequality, vanishing of binary Shannon entropy at $0^+$, Theorem 1.1 ($\lim_{r \to 0^+} h_r(f) = h(f)$, citing Ren et al., Corollary 2.5), and Theorem 1.3 ($\lim_{r \to 0^+} P_r(f, \varphi) = P(f, \varphi)$, citing Chen, Corollary 3.2.2).
- **Section 2 — Free Semigroup Topological Pressure and Skew-Product Formula**: Free semigroup $F_m^+$ of finite words, suffix partial order, word distance $d_w$, Birkhoff sum $S_w \varphi$, $(w, \varepsilon)$-separated and $(w, \varepsilon)$-spanning partition sums, equivalence of spanning and separated free semigroup pressure $P(f_0, \ldots, f_{m-1}, \varphi) = P^s(f_0, \ldots, f_{m-1}, \varphi)$, $m = 1$ reduction to single-map Bowen–Walters pressure (Remark 2.1), two-sided shift $(\Sigma_m, d', \sigma)$, skew-product map $F(\omega, x) = (\sigma \omega, f_{\omega_0}(x))$ with $g(\omega, x) = \varphi(x)$, and Theorem 2.1 ($P_D(F, g) = \log m + P_d(f_0, \ldots, f_{m-1}, \varphi)$, citing Lin et al., Theorem 1.1).
- **Section 3 — Topological $R$-Pressure of Free Semigroup Actions**: Free semigroup $r$-Bowen balls $B(x, w, \varepsilon, r, f_0 \ldots f_{m-1})$, $(w, \varepsilon, r)$-spanning and $(w, \varepsilon, r)$-separated sets, partition sums $Q_w, Q_n, Q_w^s, Q_n^s$, spanning cardinalities $r_w, r_n$, $P_r$ and $P_r^s$, Remarks 3.1–3.4 ($m = 1$ comparisons and $P_r \le P$), Lemma 3.1 (including a compiling 3-point counterexample `exists_counterexample_lemma_3_1_1` to part (1) when $n r \in \mathbb{Z}$, adjusted formulations for $n r \notin \mathbb{Z}$ and $r' < r$, an unconditional one-step bound, and part (2)), Theorem 3.2 ($P^s_{2r} - 2\|\varphi\| r \le P_r \le P^s_r$), Theorem 3.3 (1)–(9) (entropy specialization, monotonicity and $\inf$/$\sup$ bounds, finite-or-$+\infty$ dichotomy, Lipschitz continuity, convexity, constant translation, subadditivity with $\log m$, scalar scaling bounds, and $|\varphi|$ bounds), Theorem 3.4 (factor monotonicity and homeomorphism conjugacy invariance), and Theorem 3.5 (super-additivity of $P_r^s$ under direct products).
- **Section 4 — Small-$r$ Convergence Theorems**: Lemma 4.1 (skew-product $r$-spanning upper bound), Theorem 1.4 ($\lim_{r \to 0^+} P_r(f_0, \ldots, f_{m-1}, \varphi) = P(f_0, \ldots, f_{m-1}, \varphi)$), Theorem 1.2 ($\lim_{r \to 0^+} h_r(f_0, \ldots, f_{m-1}) = h(f_0, \ldots, f_{m-1})$, citing Zhu et al., Theorem 1.1), Corollary 4.2 ($\lim_{r \to 0^+} P_r^s(f_0, \ldots, f_{m-1}, \varphi) = P(f_0, \ldots, f_{m-1}, \varphi)$), and a concrete non-degenerate witness on `ShiftSpace 2`.
- **Section 5 — Inverse Skew-Product Pressure and Inversion Symmetry**: Homeomorphism actions, skew-product homeomorphism $F$ and its inverse $F^{-1}(\omega, x) = (\sigma^{-1} \omega, f_{\omega_{-1}}^{-1}(x))$, single-map homeomorphism pressure symmetry $P_D(F^{-1}, g) = P_D(F, g)$, Lemmas 5.2 and 5.3, Theorem 5.1 ($P_D(F^{-1}, g) = \log m + P_d(f_0^{-1}, \ldots, f_{m-1}^{-1}, \varphi)$), and Theorem 1.5 ($P(f_0, \ldots, f_{m-1}, \varphi) = P(f_0^{-1}, \ldots, f_{m-1}^{-1}, \varphi)$).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (`lines 81–137`, Theorems 1.1 & 1.3) | Single-map $r$-Bowen balls, $h_r(f)$, $P_r(f, \varphi)$, binomial tail bound, and $r \to 0^+$ convergence to $P(f, \varphi)$ and $h(f)$ | [`SingleMapRPressure.lean`](Papers/arxiv_2012_15457/SingleMapRPressure.lean) |
| Section 2 (`lines 165–260`, Remark 2.1, Theorem 2.1) | Free semigroup words $F_m^+$, $P(f_0, \ldots, f_{m-1}, \varphi) = P^s(f_0, \ldots, f_{m-1}, \varphi)$, shift space $\Sigma_m$, skew product $(F, g)$, and $P_D(F, g) = \log m + P_d$ | [`FreeSemigroupPressure.lean`](Papers/arxiv_2012_15457/FreeSemigroupPressure.lean) |
| Section 3 (`lines 264–325`, Definition 3.1, Remarks 3.1–3.2) | Free semigroup $r$-Bowen balls, $Q_w, Q_n, r_w, r_n$, $P_r$, $h_r$, $P_r \le P$, and $m = 1$ comparisons | [`RPressureBasic.lean`](Papers/arxiv_2012_15457/RPressureBasic.lean) |
| Section 3 (`lines 327–449`, Lemma 3.1, Theorem 3.2, Remark 3.4) | Separated $r$-pressure $P_r^s$, Lemma 3.1(1) counterexample & repairs, Lemma 3.1(2), $P^s_{2r} - 2\|\varphi\| r \le P_r \le P^s_r$, and $m = 1$ limits | [`RPressureSeparated.lean`](Papers/arxiv_2012_15457/RPressureSeparated.lean) |
| Section 3 (`lines 451–650`, Theorems 3.3, 3.4, 3.5) | Analytic properties (1)–(9) of $P_r$ and $P_r^s$, factor map & conjugacy invariance, and product super-additivity | [`RPressureProperties.lean`](Papers/arxiv_2012_15457/RPressureProperties.lean) |
| Section 5 & Theorem 1.5 (`lines 155–160`, `809–899`, Lemmas 5.2–5.3, Theorem 5.1) | Skew-product inverse $F^{-1}$, $P_D(F^{-1}, g) = \log m + P_d(f_0^{-1}, \ldots, f_{m-1}^{-1}, \varphi)$, and $P(f) = P(f^{-1})$ | [`InversePressure.lean`](Papers/arxiv_2012_15457/InversePressure.lean) |
| Section 4 & Theorems 1.2, 1.4 (`lines 108–115`, `145–153`, `683–806`, Lemma 4.1, Corollary 4.2) | Skew-product $r$-spanning upper bound, $\lim_{r \to 0^+} P_r = P$, $\lim_{r \to 0^+} h_r = h$, $\lim_{r \to 0^+} P_r^s = P$, and non-degenerate witness | [`MainResults.lean`](Papers/arxiv_2012_15457/MainResults.lean) |
| Umbrella re-export | Re-exports all seven modules under `namespace Papers.arxiv_2012_15457` | [`Papers/arxiv-2012.15457.lean`](Papers/arxiv_2012_15457/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_15457'
lake exe axioms --module 'Papers.arxiv_2012_15457'
```
