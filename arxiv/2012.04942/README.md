# `arXiv:2012.04942v1`: Normal Cones to Supremum Domains and Subdifferential Calculus

Lean 4 formalization of R. Correa, A. Hantoute, and M. A. López, *"Alternative representations of the normal cone to the domain of supremum functions and subdifferential calculus"*, [`arXiv:2012.04942`](https://arxiv.org/abs/2012.04942) (`arXiv:2012.04942v1`, 2020-12-09).

## Formalization Notes

All references below refer to the compiled manuscript `main.tex` (`arXiv:2012.04942v1`, 2020-12-09) of R. Correa, A. Hantoute, and M. A. López, *"Alternative representations of the normal cone to the domain of supremum functions and subdifferential calculus"*. Each discrepancy listed below has a compiling counterexample on genuine carriers satisfying all standing assumptions of the paper in `Papers/arxiv_2012_04942/Counterexamples.lean` and a proved repair under standard Lean axioms.

### 1. Section 2, Lemma 2 (eq. (18), `main.tex` L528): Union Index Typo

- **Compiled statement**: For nonempty sets $A, A_1, \dots, A_k$ ($k \ge 2$), `main.tex` L528 prints
  $$\left[\overline{\operatorname{co}}\left(A \cup \bigcup_{i=1,\dots,k} A_k\right)\right]_\infty = \left[\overline{\operatorname{co}}\left(A \cup \sum_{i=1}^k A_i\right)\right]_\infty$$
  (with index $A_k$ in place of $A_i$, whereas the proof at L546–556 uses $A_i$).
- **Counterexample**: Taking $X = \mathbb{R}$, $A = \{0\}$, $A_1 = [0, +\infty)$, and $A_2 = \{0\}$ (all nonempty, closed, and convex), the literal left-hand side has recession cone $\{0\}$ while the right-hand side has recession cone $[0, +\infty)$. Formalized as `Papers.arxiv_2012_04942.lemma2_literal_Ak_counterexample`.
- **Formalization**: `Papers.arxiv_2012_04942.recessionCone_closedConvexHull_union_iUnion_eq_sum` in `Papers/arxiv_2012_04942/Polarity.lean` proves the identity with $\bigcup_{i} A_i$.

### 2. Section 3, Corollary 7 (eq. (29), `main.tex` L973): Strict Inequality Domain for $\varepsilon_t$

- **Compiled statement**: Defining $\varepsilon_t := \frac{-\varepsilon}{2 f_t(x) - 2 f(x) + \varepsilon}$ for $t \in T \setminus T_\varepsilon(x)$ (`main.tex` L967–968) and $\varepsilon_t := 1$ for $t \in T_\varepsilon(x)$ (`main.tex` L969) in eq. (29), `main.tex` L973 literally writes $0 < \varepsilon_t < 1$ for $t \in T_\varepsilon(x)$, whereas the proof at `main.tex` L995 uses $\varepsilon_t \in (0, 1)$ on $T \setminus T_\varepsilon(x)$.
- **Counterexample**: Taking $X = \mathbb{R}$, $T = \mathrm{Bool}$, $f_{\mathrm{true}}(x) = x - 2$, $f_{\mathrm{false}}(x) = x$, $x = 0$, and $\varepsilon = 1$, all hypotheses hold and $\mathrm{false} \in T_1(0)$, where `cp1Weight` evaluates to $1$, falsifying $0 < \varepsilon_{\mathrm{false}} < 1$. Formalized as `Papers.arxiv_2012_04942.corollary7_literal_Ioo_on_epsActiveSet_counterexample`.
- **Formalization**: `Papers.arxiv_2012_04942.cp1Weight_of_mem` establishes $\varepsilon_t = 1$ on $T_\varepsilon(x)$, `Papers.arxiv_2012_04942.cp1Weight_mem_Ioo_of_notMem` proves $0 < \varepsilon_t < 1$ on $T \setminus T_\varepsilon(x)$, and `Papers.arxiv_2012_04942.corollary_cp1` proves the normal-cone formula unconditionally in `Papers/arxiv_2012_04942/NormalCone.lean`.

### 3. Section 4, Corollary 17 & Remark 3 (`main.tex` L1942, L1969): Empty Active or Inactive Constraint Sets

- **Compiled statement**: For the semi-infinite convex problem $\mathcal{(P)} : \inf \{g(x) : f_t(x) \le 0,\, t \in T\}$ with active constraint set $T(\bar{x}) := \{t \in T : f_t(\bar{x}) = 0\}$, Corollary 17 (`main.tex` L1942) asserts the existence of multipliers with $m, n \ge 1$ active and inactive indices $t_1, \dots, t_m \in T(\bar{x})$ and $t_{m+1}, \dots, t_{m+n} \in T \setminus T(\bar{x})$, and Remark 3 (`main.tex` L1969) states that hypothesis (22) implies $T(\bar{x}) \neq \emptyset$.
- **Counterexamples**: Hypothesis (22) only ensures nonemptiness of $\{t \in T : f_t(\bar{x}) = \sup_{s \in T} f_s(\bar{x})\}$, not of $\{t \in T : f_t(\bar{x}) = 0\}$.
  1. On $X = \mathbb{R}$, $T = \mathrm{Unit}$, $g(x) = x^2$, and $f_{\bullet}(x) = x - 1$, $\bar{x} = 0$ is optimal and the Slater condition holds ($f_\bullet(0) = -1 < 0$), yet $T(0) = \emptyset$, giving a counterexample to both $T(\bar{x}) \neq \emptyset$ and $m \ge 1$. Formalized as `Papers.arxiv_2012_04942.corollary17_empty_active_counterexample`.
  2. On $X = \mathbb{R}$, $T = \mathrm{Unit}$, $g(x) = x$, and $f_{\bullet}(x) = -x$, $\bar{x} = 0$ is optimal and the Slater condition holds ($x_0 = 1$), yet $T \setminus T(0) = \emptyset$, giving a counterexample to $n \ge 1$. Formalized as `Papers.arxiv_2012_04942.corollary17_empty_inactive_counterexample`.
- **Formalization**: `Papers.arxiv_2012_04942.corollary_semi_infinite_opt` uses $m, n \in \mathbb{N}$ (so empty index sums contribute $0$ when $T(\bar{x}) = \emptyset$ or $T \setminus T(\bar{x}) = \emptyset$), and `Papers.arxiv_2012_04942.corollary_semi_infinite_opt_nonempty` recovers $m \ge 1$ and $n \ge 1$ under explicit nonemptiness of $T(\bar{x})$ and $T \setminus T(\bar{x})$ in `Papers/arxiv_2012_04942/SemiInfiniteOpt.lean`.

### 4. Section 4, Corollary 17 — Slater Condition & $\lambda_0 > 0$ (`main.tex` L1957–1961, L2015–2072)

- **Compiled statement & proof step**: Corollary 17 (`main.tex` L1957–1961) states *"Moreover, $\lambda_0 > 0$ when the Slater condition is satisfied"*. In the proof (`main.tex` L2015–2072), fixing $(\varepsilon, U)$ and assuming an approximate KKT tuple in eq. (41) has $\lambda_0 = 0$ yields
  $$0 \in \operatorname{co}\bigl(\partial_\varepsilon h(\bar{x}),\, \varepsilon \partial_{M+\varepsilon} h^+(\bar{x})\bigr) + U$$
  (`main.tex` L2062–2064), and `main.tex` L2066–2071 applies Lemma 1 (`main.tex` L442–453) to deduce $0 \in \bigcap_{\varepsilon > 0} \overline{\operatorname{co}}(\partial_\varepsilon h(\bar{x}), \varepsilon \partial_{M+\varepsilon} h^+(\bar{x})) = \partial h(\bar{x})$ and contradict $h(\bar{x}) = 0 > h(x_0)$.
- **Note**: Lemma 1 (`main.tex` L443–444 and proof L487 *"as $f(y) \ge f(x)$"*) requires $\bar{x}$ to be a **global minimizer** of $h := \sup_{t \in T} f_t$, whereas under the Slater condition $h(x_0) < 0$ (and $h(\bar{x}) = 0$ whenever $T(\bar{x}) \neq \emptyset$, so $\bar{x}$ does not minimize $h$ and $0 \notin \partial h(\bar{x})$). Moreover, the transition from `main.tex` L2062–2064 (which holds at one fixed $(\varepsilon, U)$ for a given tuple with $\lambda_0 = 0$) to `main.tex` L2068–2070 (intersecting over all $\varepsilon > 0$ while dropping $+ U$) inverts the quantifiers over $(\varepsilon, U)$ and the multiplier tuple (and `main.tex` L2062–2070 writes a comma in place of $\cup$ inside $\operatorname{co}(\cdot)$ / $\overline{\operatorname{co}}(\cdot)$, while $h(\bar{x}) = 0$ at `L2037`/`L2072` also fails when $T(\bar{x}) = \emptyset$, where $h(\bar{x}) < 0$). Even when both $T(\bar{x})$ and $T \setminus T(\bar{x})$ are nonempty and the Slater condition holds, for **every** $\varepsilon > 0$ and every neighborhood $U \in \mathcal{N}$ there can exist an approximate KKT tuple satisfying eq. (41) with $\lambda_0 = 0$.
- **Counterexample**: On $X = \mathbb{R}$, $T = \mathrm{Bool}$, $g(x) = -x$, $f_{\mathrm{true}}(x) = x$, $f_{\mathrm{false}}(x) = -x - 1$, and $\rho_t = 1$, $\bar{x} = 0$ minimizes $g$ on $[-1, 0]$, $T(0) = \{\mathrm{true}\}$ and $T \setminus T(0) = \{\mathrm{false}\}$ are both nonempty, and $x_0 = -1/2$ satisfies Slater ($f_t(-1/2) = -1/2 < 0$). Yet for every $\varepsilon > 0$ and $U \in \mathcal{N}$, choosing $m = n = 1$, $t_1 = \mathrm{true}$, $t_2 = \mathrm{false}$, $\lambda_0 = 0$, $\lambda_1 = \varepsilon / (1 + \varepsilon)$, and $\lambda_2 = 1 / (1 + \varepsilon)$ satisfies the simplex condition and $0 \in \lambda_1 \partial_\varepsilon f_{\mathrm{true}}(0) + \varepsilon \lambda_2 \partial_\varepsilon(\rho_{\mathrm{false}} f_{\mathrm{false}})(0) + U$ because $1 \in \partial_\varepsilon f_{\mathrm{true}}(0)$, $-1 \in \partial_\varepsilon f_{\mathrm{false}}(0)$, and $\lambda_1 - \varepsilon \lambda_2 = 0$. Formalized as `Papers.arxiv_2012_04942.corollary17_slater_zero_multiplier_counterexample`.
- **Formalization**: `Papers.arxiv_2012_04942.corollary_semi_infinite_opt_pos` proves the existence of an approximate KKT tuple with $\lambda_0 > 0$ for every $\varepsilon > 0$ and $U \in \mathcal{N}$, and `Papers.arxiv_2012_04942.corollary_semi_infinite_opt_slater` in `Papers/arxiv_2012_04942/SemiInfiniteOpt.lean` establishes under Slater: (i) $0 \notin \partial h(\bar{x})$ when $T(\bar{x}) \neq \emptyset$, (ii) positivity $\lambda_0 > 0$ for **all** tuples at sufficiently small $(\varepsilon, U_0)$ when $T(\bar{x}) = T$, and (iii) existence of a tuple with $\lambda_0 > 0$ for all $\varepsilon > 0$ and $U \in \mathcal{N}$.

## Source & Attribution

- **Title**: *Alternative representations of the normal cone to the domain of supremum functions and subdifferential calculus*
- **Author(s)**: R. Correa, A. Hantoute, M. A. López
- **Copyright**: Copyright © 2020 R. Correa, A. Hantoute, M. A. López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04942v1 (`arXiv:2012.04942v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all 17 core results (5 lemmas, 3 theorems, and 9 corollaries), the strict-inclusion example, and the remarks of `main.tex` in `namespace Papers.arxiv_2012_04942`, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero extra axioms or megatheorems). Four discrepancies found in the compiled manuscript — together with compiling counterexamples on genuine carriers and adjusted formulations — are documented in `## Formalization Notes`.

The theorems are stated over an arbitrary real separated locally convex Hausdorff topological vector space `(X : Type*)` paired with `WeakDual ℝ X`, reusing canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`WeakDual`, `closedConvexHull ℝ`, `PointedCone.closure`, `TauCeti.IsProper`, `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.epsSubdifferential`, `VariationalAnalysis.charIndicator`, `VariationalAnalysis.supportFun`, `Set.recessionCone`, and finite-dimensional `Submodule` sections). Joint satisfiability of all standing hypotheses is witnessed on the infinite-dimensional Hilbert sequence space `HilbSeq = lp (fun _ : ℕ ↦ ℝ) 2` indexed by the uncountable compact Hausdorff interval `Set.Icc (0 : ℝ) 1`.

## Module Map

- [Papers/arxiv_2012_04942.lean](Papers/arxiv_2012_04942/) — Umbrella export module importing all submodules below.
- [Polarity.lean](Papers/arxiv_2012_04942/Polarity.lean) — Weak-* pairing `weakDualPairing`, polar cones, bipolar theorems (via Mathlib `PointedCone.closure`), normal cones, recession-cone support-function polarity, Lemmas 2 and 3 (via Mathlib `closedConvexHull ℝ`), and finite-dimensional annihilator neighborhoods.
- [Envelopes.lean](Papers/arxiv_2012_04942/Envelopes.lean) — Effective domains, epigraph characterization, `TauCeti.IsProper` and $\Gamma_0(X)$, closed/convex hulls, positive parts, `erealScale` ($0 f = \mathrm{I}_{\mathrm{dom}\,f}$), supremum functions, compact upper-semicontinuous families (eq. (22)), active/$\varepsilon$-active index sets, and Lemma 5.
- [ApproxSubdiff.lean](Papers/arxiv_2012_04942/ApproxSubdiff.lean) — Fenchel conjugates, $\varepsilon$-subdifferentials, exact subdifferentials, $\varepsilon$-directional derivatives, $\sigma_{\partial_\varepsilon f(x)} = f'_\varepsilon(x; \cdot)$, normal-cone recession of $\partial_\varepsilon f(x)$, Lemma 1, and Lemma 4.
- [NormalCone.lean](Papers/arxiv_2012_04942/NormalCone.lean) — Section 3 normal-cone representations: Theorem 6, Corollaries 7–11, and Remark 1.
- [FiniteSections.lean](Papers/arxiv_2012_04942/FiniteSections.lean) — First-principles proofs of the general and active-set finite-dimensional section representations of $\partial f(x)$ (`subdiff_supFun_eq_iInter_finDim_epsActive` and `subdiff_supFun_eq_iInter_finDim_active`).
- [Subdifferential.lean](Papers/arxiv_2012_04942/Subdifferential.lean) — Section 4 scaled active/inactive subdifferential representation under minimality (Theorem 12) and the non-minimizer strict-inclusion example (Example 1).
- [SubdifferentialCorollaries.lean](Papers/arxiv_2012_04942/SubdifferentialCorollaries.lean) — Non-minimizer subdifferential representation (Theorem 13), $[0, \varepsilon]$-interval form (Remark 2), explicit weights (Corollary 14), unweighted formulas (Corollary 15), and extended Brøndsted active-set corollary (Corollary 16).
- [SemiInfiniteOpt.lean](Papers/arxiv_2012_04942/SemiInfiniteOpt.lean) — Semi-infinite convex optimization KKT conditions (Corollary 17 and Remark 3), including explicit nonempty-index ($1 \le m, n$), positive-multiplier ($\lambda_0 > 0$), and Slater sharpenings.
- [Counterexamples.lean](Papers/arxiv_2012_04942/Counterexamples.lean) — Compiling counterexamples for `## Formalization Notes` and joint non-vacuity instantiations on `HilbSeq` indexed by `[0, 1]`.

## Building

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2012_04942
```
