# Colored Motzkin Paths of Higher Order (`arXiv:2012.14947`)

Lean 4 formalization of Isaac DeJager, Madeleine Naquin, Frank Seidl, and Paul Drube,
*Colored Motzkin Paths of Higher Order* (`arXiv:2012.14947`, submitted 2020-12-29), verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the five compiled mathematical claims and formulas in Isaac DeJager,
Madeleine Naquin, Frank Seidl, and Paul Drube, *Colored Motzkin Paths of Higher Order*
(`arXiv:2012.14947`, submitted 2020-12-29), whose literal text in
`main.tex` does not hold under the paper's standing hypotheses,
together with compiling Lean 4 counterexamples and sharp amended formulations.

### 1. Corollary 3.4 — Maximal-Depth $k$-Dyck Row Sums

- **Compiled source**: `main.tex:735-738`.
- **Printed claim**: For $k \ge 2$ and $n \ge 0$,
  $$\sum_{m=0}^n D_{n,m}^{k,k-1} = M_{n,m}^{k-1}(\vec{\alpha}, \vec{\alpha})$$
  with $\alpha_0 = k + 1$ and $\alpha_i = \binom{k}{i+1}$ for $1 \le i \le k - 2$.
- **Note**: Two parameters on the right-hand side differ from what Theorem 2.5 yields:
  1. The summed height index $m$ is bound on the left-hand side and should be $0$ on the
     right-hand side (not a free $m$).
  2. Only the height-$0$ tuple shifts by $\hat{e}_1$, whereas the positive-height color tuple
     remains $\vec{\beta} = \bigl(\binom{k}{1}, \dots, \binom{k}{k-1}\bigr)$ rather than
     $\vec{\alpha}$.
- **Counterexample (`Papers/arxiv_2012_14947/GeneralizedKDyckBijection.lean`)**:
  `erratum_cor_3_4_counterexample` proves that at $k = 2, n = 3$,
  $\sum_{m=0}^3 D_{3,m}^{2,1} = 35$, whereas $M_{3,0}^1((3), (3)) = 36$ and
  $35 \ne M_{3,m}^1((3), (3))$ for every $m \in \mathbb{N}$ (the nonzero values for $m = 0,1,2,3$
  being $36, 29, 9, 1$).
- **Formalization**: `sum_kDyckCount_top_eq_coloredMotzkinCount` proves
  $$\sum_{m=0}^n D_{n,m}^{k,k-1} = M_{n,0}^{k-1}(\vec{\alpha}', \vec{\beta})$$
  for all $k \ge 2$ and $n \ge 0$, where $\alpha'_0 = k + 1$, $\beta_0 = k$, and
  $\alpha'_i = \beta_i = \binom{k}{i+1}$ for $1 \le i \le k - 2$.

### 2. Theorem 3.8 — Peak-Parity-$0$ Generalized $k$-Dyck Boundary Coloring

- **Compiled source**: `main.tex:886-894` and proof text at `main.tex:900`.
- **Printed claim**: For $k \ge 2$ and $0 \le a \le k - 1$,
  $\lvert \mathcal{D}_{n,m}^{k,a}(0) \rvert = M_{n,m}^{k-1}(\vec{\alpha}, \vec{1})$ where
  $\alpha_i = 1$ if $i < a$ and $\alpha_i = 0$ if $i \ge a$.
- **Note**: Under the paper's block map sending $D_i$ ($0 \le i \le k - 2$) ending at
  Motzkin height $0$ to $(D_{k-1})^{i+1} U^{k - i - 1}$, starting at height $ki$ and ending at
  height $0$, the intermediate minimum height after $(D_{k-1})^{i+1}$ is
  $ki - (i + 1)(k - 1) = -(k - 1 - i)$. Staying weakly above $y = -a$ therefore requires
  $k - 1 - i \le a$, i.e., $i \ge k - 1 - a$ rather than $i < a$ (so the allowed boundary down
  steps are the steepest steps $D_i$ with $k - 1 - a \le i$, not $i < a$).
- **Counterexample (`Papers/arxiv_2012_14947/PeakParityDyck.lean`)**:
  `erratum_thm_3_8_counterexample` proves at $k = 3, a = 1, n = 1, m = 0$ that
  $\lvert \mathcal{D}_{1,0}^{3,1}(0) \rvert = 0$ (all three binary walks $U U D_2, U D_2 U,
  D_2 U U$ either have peaks at heights $2$ or $1 \not\equiv 0 \pmod 3$, or drop to $y = -2 < -1$),
  whereas the printed rule gives $\vec{\alpha} = (1, 0)$ and $M_{1,0}^2((1, 0), (1, 1)) = 1$.
- **Formalization**: `peakParityZeroEquiv` and `peakParityKDyckCount_zero` prove
  $\lvert \mathcal{D}_{n,m}^{k,a}(0) \rvert = M_{n,m}^{k-1}(\vec{\alpha}, \vec{1})$ for all
  $k \ge 2$, $0 \le a \le k - 1$, and $n, m \ge 0$ with $\alpha_i = 1 \iff i \ge k - 1 - a$.

### 3. Corollary 3.10 — Peak-Parity-$(k - 1)$ Enumeration for Positive Semiheight

- **Compiled source**: `main.tex:990-993` and proof text at `main.tex:995`.
- **Printed claim**: For $k \ge 2$, $n \ge 1$, and $0 \le m \le n$,
  $\lvert \mathcal{D}_{n,m}^{k,0}(k - 1) \rvert = M_{n-1,m}^{k-1}(\vec{1}, \vec{1})$.
- **Note**: The proof's decomposition $P = U^{k-1} P' D_{k-1}$ only holds when the final
  height is $0$ ($m = 0$). For $m > 0$, paths in $\mathcal{D}_{n,m}^{k,0}(k - 1)$ can end with an
  up step $U$ rather than $D_{k-1}$, and in fact the enumeration formula fails for $m > 0$.
- **Counterexample (`Papers/arxiv_2012_14947/PeakParityTop.lean`)**:
  `erratum_cor_3_10_counterexample` proves at $k = 2, n = 2, m = 1$ that
  $\lvert \mathcal{D}_{2,1}^{2,0}(1) \rvert = 2$ (witnessed by both $U D_1 U U$ and $U U U D_1$,
  whose peaks sit at heights $1$ and $3 \equiv 1 \pmod 2$), whereas
  $M_{1,1}^1((1), (1)) = 1$.
- **Formalization**: `peakParityTopZeroEquiv` and `peakParityKDyckCount_top_zero` prove
  $\lvert \mathcal{D}_{n,0}^{k,0}(k - 1) \rvert = M_{n-1,0}^{k-1}(\vec{1}, \vec{1})$ for all
  $k \ge 2$ and $n \ge 1$ at $m = 0$.

### 4. Section 3.4 — Complete $k$-ary Trees Introductory Formula

- **Compiled source**: `main.tex:1007`.
- **Printed claim**: For every $k \ge 2$,
  $\lvert \mathcal{K}_{kn}^k \rvert = C_n^k = M_{n,0}^k(\vec{0}, \vec{0})$.
- **Note**: While $\lvert \mathcal{K}_{kn}^k \rvert = C_n^k$ holds, the Motzkin expression
  $M_{n,0}^k(\vec{0}, \vec{0})$ has order $k$ and length $n$ instead of order $k - 1$ and length
  $kn$. Order-$k$ paths with zero colors use $\{U, D_k\}$ and return to height $0$ only at
  multiples of $k + 1$, whereas complete $k$-ary trees with $kn$ edges correspond under the paper's
  DFS bijection to $M_{kn,0}^{k-1}(\vec{0}, \vec{0})$.
- **Counterexample (`Papers/arxiv_2012_14947/Specializations.lean`)**:
  `erratum_complete_kary_tree_counterexample` proves at $k = 2, n = 1$ that
  $\lvert \mathcal{K}_2^2 \rvert = C_1^2 = 1$, whereas $M_{1,0}^2(\vec{0}, \vec{0}) = 0$ (and
  likewise $M_{2,0}^2(\vec{0}, \vec{0}) = 0$).
- **Formalization**: `completeKaryTreeCount_eq_raneyCatalan` proves
  $\lvert \mathcal{K}_{kn}^k \rvert = M_{kn,0}^{k-1}(\vec{0}, \vec{0}) = D_{n,0}^{k,0} = C_n^k$
  for all $k \ge 2$ and $n \ge 0$, and `restrictedKaryTreeCount_zero_eq_zero_of_not_dvd` proves
  $\lvert \mathcal{K}_m^k \rvert = 0$ whenever $k \nmid m$.

### 5. Corollary 3.12 — Degree-Restricted $k$-ary Trees and Index Shift

- **Compiled source**: `main.tex:1100-1103`.
- **Printed claim**: For $k \ge 2$ and any subset $S \subseteq \{0, 1, \dots, k - 1\}$,
  $\lvert \mathcal{T}_n^{k,S} \rvert = M_{n,0}^{k-1}(\vec{\alpha}_S, \vec{\alpha}_S)$, where
  $\vec{\alpha}_S = (\alpha_0, \dots, \alpha_{k-1})$ is described as a $(k - 1)$-tuple with
  $\alpha_i = 1$ if $i \in S$ and $\alpha_i = 0$ otherwise.
- **Note**: Two conditions require correction:
  1. Every nonempty finite $k$-ary tree ($k \ge 2$) contains at least one leaf ($0$ children), so
     $0 \in S$ is required for $\mathcal{T}_n^{k,S}$ to be nonempty; in particular, at $n = 0$,
     $\lvert \mathcal{T}_0^{k,S} \rvert = 0$ when $0 \notin S$ while $M_{0,0}^{k-1} = 1$.
  2. In the DFS bijection of Proposition 3.11, a
     non-leaf vertex with $m \in \{1, \dots, k - 1\}$ children produces down step $D_{m-1}$, so
     allowing down step $D_i$ ($0 \le i \le k - 2$) corresponds to allowing $i + 1 \in S$, not
     $i \in S$ (and the tuple has $k - 1$ coordinates indexed $0, \dots, k - 2$, not $0, \dots,
     k - 1$).
- **Counterexamples (`Papers/arxiv_2012_14947/KaryTrees.lean`)**:
  - `erratum_cor_3_12_missing_zero_counterexample`: at $k = 2$, $S = \{1\} \subseteq \{0, 1\}$,
    $n = 0$, $\lvert \mathcal{T}_0^{2,\{1\}} \rvert = 0$ while the Motzkin count at $n = 0$ is $1$.
  - `erratum_cor_3_12_index_shift_counterexample`: even with $0 \in S$ at $k = 3$, $S = \{0, 2\}$,
    $n = 1$, $\lvert \mathcal{T}_1^{3,\{0,2\}} \rvert = 0$ (a $1$-edge tree has root degree
    $1 \notin \{0, 2, 3\}$), whereas the unshifted formula $\alpha_i = 1 \iff i \in S$ yields
    $\vec{\alpha} = (1, 0)$ and $M_{1,0}^2((1, 0), (1, 0)) = 1$.
- **Formalization**: `restrictedKaryTreeEquivMotzkin` and
  `restrictedKaryTreeCount_eq_coloredMotzkinCount` prove
  $\lvert \mathcal{T}_n^{k,S} \rvert = M_{n,0}^{k-1}(\vec{\alpha}_S, \vec{\alpha}_S)$ for all
  $k \ge 2$, $S \subseteq \{0, \dots, k - 1\}$ with $0 \in S$, and $n \ge 0$, using the shifted
  $(k - 1)$-tuple `treeRestrictedAlpha k S i = if i.val + 1 ∈ S then 1 else 0`.

## Source & Attribution

- **Title**: *Colored Motzkin Paths of Higher Order*
- **Author(s)**: Isaac DeJager, Madeleine Naquin, Frank Seidl, Paul Drube
- **Copyright**: Copyright © 2020 Isaac DeJager, Madeleine Naquin, Frank Seidl, Paul Drube (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14947 (`arXiv:2012.14947`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This development formalizes the definitions, constructions, bijections, Riordan-array
characterizations, generating-function identities, specializations, and proofs of Sections 1–3 of
`main.tex` (`arXiv:2012.14947`, submitted 2020-12-29; no newer
version staged) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**: Classical $(\alpha, \beta)$-colored Motzkin paths, bridges to
  `Nat.motzkin` and `PowerSeries.motzkinSeries`, the order-$1$ recurrence (Proposition 1.1), the
  Riordan characterization $A(t) = 1 + \beta t + t^2$, $Z(t) = \alpha + t$, and Figure 1–2 checks.
- **Section 2 (Higher-Order Motzkin Paths)**: Order-$\ell$ $(\vec{\alpha}, \vec{\beta})$-colored
  Motzkin paths, equivalence `OrderMotzkinPath 1 n m ≃ Combinatorics.MotzkinPath n 0 m`, the
  general $A$- and $Z$-sequence Riordan theorem (Proposition 2.1), height-$m$ convolution into
  height-$0$ generating series (Proposition 2.2), explicit proper Riordan array
  $\mathcal{R}(M_0^\ell(\vec{\alpha}, \vec{\beta}, t), t M_0^\ell(\vec{\beta}, \vec{\beta}, t))$
  (Corollary 2.3), rational row-sum generating function (Corollary 2.4), rightmost visible-$U$-step
  row-sum color-change bijection and general $(\vec{\alpha}, \vec{\beta})$ corollary (Theorem 2.5,
  Figure 4 witness, and Corollary 2.6), binomial transform (Theorem 2.7, both bijective and via
  Riordan Pascal multiplication), and its specialization to shifted Catalan numbers.
- **Subsection 3.1 ($k$-Dyck Paths)**: Unscaled $k$-Dyck equivalence with
  $(\vec{0}, \vec{0})$-colored order-$(k - 1)$ Motzkin paths, vertex congruence $x \equiv y \pmod k$,
  depth-$a$ generalized $k$-Dyck Riordan $A$-/$Z$-sequences (Theorem 3.1), explicit length-$k$ block
  bijection (Corollary 3.2), Fuss–Catalan series $\mathcal{R}(C_k(t)^{a+1}, t C_k(t)^k)$
  (Corollary 3.3), Lagrange–Bürmann proof of Prodinger's formula
  $(kn + a + 1) D_{n,0}^{k,a} = (a + 1)\binom{kn + a + 1}{n}$ and $D_{n,0}^k = C_n^k$, and the
  repaired maximal-depth row-sum formula (Corollary 3.4).
- **Subsection 3.2 ($(k, r)$-Fine Paths)**: Hill avoidance $U^r D_{k-1}$ at height $0$,
  monotonicity in $r$, Riordan $A$-/$Z$-sequences (Theorem 3.5), restricted step-block bijection
  (Corollary 3.6), Fuss–Catalan generating function (Corollary 3.7), and $a = 0$ / classical Fine
  specializations.
- **Subsection 3.3 (Peak-Restricted $k$-Dyck Paths)**: Repaired peak-parity-$0$ bijection
  (Theorem 3.8), depth-$0$ corollary (Corollary 3.9), repaired peak-parity-$(k - 1)$ bijection at
  $m = 0$ (Corollary 3.10), and Callan's $k = 2$ Riordan and shifted Motzkin specializations.
- **Subsection 3.4 ($k$-ary Trees)**: Rooted ordered $k$-ary trees directly on canonical
  `OrderedTree Unit`, depth-first edge-preorder bijection
  $\mathcal{T}_n^k \simeq \mathcal{M}_{n,0}^{k-1}(\vec{1}, \vec{1})$ (Proposition 3.11), repaired
  degree-restricted bijection (Corollary 3.12), $2$-ary Motzkin enumeration (`Nat.motzkin`), and
  repaired complete $k$-ary tree enumeration.

**Scope boundaries and formalization notes**: Appendix OEIS sequence-ID lookup comparisons (Tables 1–3 and
Appendix A in `main.tex`) match computed initial rows against the external OEIS database and are
outside formal theorem scope; the underlying recurrences and algebraic evaluations generating every
entry are formalized. Five statement/formula discrepancies in the preprint were identified and
repaired with explicit compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2012_14947.lean`](Papers/arxiv_2012_14947/): umbrella module importing all 12
  submodules under `Papers.arxiv_2012_14947`.
- [`MotzkinPaths.lean`](Papers/arxiv_2012_14947/MotzkinPaths.lean): step types, height-sensitive colorings, path validity
  predicates, and finite path counts (`OrderMotzkinPath`, `ColoredMotzkinPath`,
  `classicalColoredMotzkinCount`).
- [`ColoredMotzkin.lean`](Papers/arxiv_2012_14947/ColoredMotzkin.lean): boundary formulas, last-step recurrences
  (Proposition 1.1 and general order-$\ell$), and formal generating series.
- [`RiordanMotzkin.lean`](Papers/arxiv_2012_14947/RiordanMotzkin.lean): Riordan $A$- and $Z$-sequences (Proposition 2.1),
  height-$m$ convolutions (Proposition 2.2), $\mathcal{R}(d(t), h(t))$ characterization (Corollary
  2.3), row-sum rational generating series (Corollary 2.4), and $\ell = 1$ Riordan specialization.
- [`MotzkinTransforms.lean`](Papers/arxiv_2012_14947/MotzkinTransforms.lean): rightmost visible-$U$-step row-sum
  color-change bijection (Theorem 2.5, Corollary 2.6) and binomial transform (Theorem 2.7).
- [`GeneralizedKDyck.lean`](Papers/arxiv_2012_14947/GeneralizedKDyck.lean): depth-$a$ generalized $k$-Dyck paths,
  length-$k$ terminal block recurrences, Riordan $A, Z$ sequences (Theorem 3.1), and
  Fuss–Catalan series (Corollary 3.3).
- [`GeneralizedKDyckBijection.lean`](Papers/arxiv_2012_14947/GeneralizedKDyckBijection.lean): explicit step-block
  bijection (Corollary 3.2), repaired maximal-depth row-sum identity (Corollary 3.4), and
  counterexample `erratum_cor_3_4_counterexample`.
- [`GeneralizedKFine.lean`](Papers/arxiv_2012_14947/GeneralizedKFine.lean): generalized $(k, r)$-Fine paths, monotonicity
  in $r$, and Riordan $A, Z$ sequences (Theorem 3.5).
- [`GeneralizedKFineBijection.lean`](Papers/arxiv_2012_14947/GeneralizedKFineBijection.lean): restricted step-block
  bijection (Corollary 3.6), Fuss–Catalan generating function (Corollary 3.7), and depth-$0$ /
  classical Fine specializations.
- [`PeakParityDyck.lean`](Papers/arxiv_2012_14947/PeakParityDyck.lean): peak-restricted $k$-Dyck paths, repaired
  peak-parity-$0$ bijection (Theorem 3.8), counterexample `erratum_thm_3_8_counterexample`, and
  Corollary 3.9.
- [`PeakParityTop.lean`](Papers/arxiv_2012_14947/PeakParityTop.lean): repaired peak-parity-$(k - 1)$ bijection at
  $m = 0$ (Corollary 3.10) and counterexample `erratum_cor_3_10_counterexample` for $m > 0$.
- [`KaryTrees.lean`](Papers/arxiv_2012_14947/KaryTrees.lean): rooted ordered $k$-ary trees on `OrderedTree Unit`, DFS
  edge-preorder bijection (Proposition 3.11), repaired degree-restricted bijection (Corollary
  3.12), and counterexamples `erratum_cor_3_12_missing_zero_counterexample`,
  `erratum_cor_3_12_index_shift_counterexample`.
- [`Specializations.lean`](Papers/arxiv_2012_14947/Specializations.lean): unscaled $k$-Dyck bijection and mod-$k$
  congruence, Lagrange–Bürmann proof of Prodinger's formula, canonical Motzkin bridges, Catalan
  binomial-transform and Callan specializations, complete $k$-ary trees on `OrderedTree Unit` with
  counterexample `erratum_complete_kary_tree_counterexample`, and figure benchmarks (Figures 1–8).

## Shared Mathematical Carriers

This formalization builds directly on canonical shared carriers across `Mathlib` and
`PaperLib`:

- `PowerSeries` (`Mathlib.RingTheory.PowerSeries.Basic`, `Substitution`, `Inverse`, `Derivative`)
- `Nat.motzkin` and `PowerSeries.motzkinSeries` (`PaperLib.Combinatorics.Enumerative.Motzkin`)
- `Combinatorics.MotzkinPath` and `Combinatorics.motzkinWeightSum`
  (`PaperLib.Combinatorics.LatticePath.Motzkin`)
- `RiordanArray`, `RiordanArray.ofAZSequences`, `RiordanArray.entry_eq_of_recurrence`,
  `RiordanArray.pascalArray`, and `TauCeti.FormalCoordinate`
  (`PaperLib.Combinatorics.RiordanGroup.Sequences`)
- `Nat.raneyCatalan`, `PowerSeries.raneyCatalanSeries`, `PowerSeries.catalanSeries`, and
  division-free Lagrange–Bürmann inversion (`PaperLib.Combinatorics.Analytic.LagrangeInversion`)
- `OrderedTree` (`PaperLib.Combinatorics.RecursiveTree.OrderedTree`)

## Verification

All modules compile cleanly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and pass scoped module-system, linter, and static checks:

```bash
lake build
lake exe module-system 'Papers.arxiv_2012_14947'
lake exe axioms --module 'Papers.arxiv_2012_14947'
lake exe runLinter --no-build
```
