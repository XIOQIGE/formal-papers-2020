# Formalization of `arXiv:2009.11424`

Lean 4 formalization of Anggha Nugraha, Maarten McKubre-Jordens, and Hannes Diener,
*Naïve Infinitesimal Analysis: Its Construction and Its Properties* (`arXiv:2009.11424`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external megatheorems. All compiled definitions, axioms, examples,
lemmas, propositions, and theorems from Sections 2–6 are formalized, together with a complete
proof of Conjecture 5.49 (hyper-Cauchy completeness of $\mathbb{R}^{Z_<}$ under the
$\mathfrak{e}$-topology) and formally verified counterexamples and sharp repairs for the source
discrepancies recorded in [Formalization Notes](#formalization-notes). Section 7 is prose discussion and concluding
remarks and carries no separate formal claims.

## Source & Attribution

- **Title**: *Naïve Infinitesimal Analysis: Its Construction and Its Properties*
- **Author(s)**: Anggha Nugraha, Maarten McKubre-Jordens, Hannes Diener
- **Copyright**: Copyright © 2020 Anggha Nugraha, Maarten McKubre-Jordens, Hannes Diener (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.11424 (`arXiv:2009.11424`); arXiv math.LO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2009_11424.lean`](Papers/arxiv_2009_11424/): Umbrella module re-exporting the
  formalization.
- [`Defs.lean`](Papers/arxiv_2009_11424/Defs.lean): Realizes $\mathbb{R}^{Z_<}$ as the canonically ordered Laurent-series
  field `Lex (LaurentSeries ℝ)` (`Mathlib.RingTheory.HahnSeries.Lex`), defining `ofReal`, `eps`,
  `omega`, `grossone`, the projections `st`, `nstEps`, `nstOmega`, `niEps`, `niOmega`, the
  infinitesimal/finite/infinite/appreciable predicates, and the hierarchy $\Delta^m$,
  $\Delta^{\underdownarrow{m}}$.
- [`Preliminaries.lean`](Papers/arxiv_2009_11424/Preliminaries.lean): Sections 2–3 — first-order languages and models
  (`FirstOrder.Language`), hyperreals `ℝ*` and Łoś's transfer principle
  (`FirstOrder.Language.Ultraproduct`), Priest's paraconsistent logic `LP` (`¬ ECQ`), the
  inconsistency of completeness/Archimedeanness with infinitesimals, the Chunk-1/Chunk-2 models
  ($\mathbb{R}^{Z_<}$ and $\mathbb{R}$), explicit multiplicative inverses (`invOneAddOmega`,
  `invOmegaAddEps`, and unique inverses for all nonzero $x \in \mathbb{R}^{Z_<}$), and the
  Grossone identity axioms.
- [`Topology.lean`](Papers/arxiv_2009_11424/Topology.lean): Section 4 — ordered metrics and pseudo-metrics (`distRzl`,
  `distPsi` with counterexample and `distPsiGlobal` repair), balls, $\texttt{St}$-open and
  $\mathfrak{e}$-open sets, topologies `stTopology`, `eTopology` (proved equal to both the order
  topology and the Laurent-series valuation topology), and `psiTopology`, preregularity and
  non-Hausdorffness of `stTopology`, disconnectedness and Hausdorffness of `eTopology`, and
  first-countability / non-second-countability theorems.
- [`Calculus.lean`](Papers/arxiv_2009_11424/Calculus.lean): Sections 5.1–5.2 — microstability and strong microstability
  (closure under addition, finite-valued multiplication, and strong composition, with
  counterexamples for the unguarded claims), the Newton quotient `der`, the permeability set `E`
  and its all-infinitesimal S-differentiable refinement `InEStrong` (closure under all five
  differentiation rules, plus chain-rule counterexample for fixed-$\varepsilon$ `E`), concrete
  derivative examples, and power-series `expRzl`, `sinRzl`, `cosRzl` with coefficientwise
  `HasSum` correspondence and derivatives.
- [`Continuity.lean`](Papers/arxiv_2009_11424/Continuity.lean): Sections 5.3–5.4 — $\mathrm{ED}_{\mathrm{CLASS}}$,
  $\mathrm{ED}$, $\mathrm{EVP}$, $\mathrm{IVP}$, Proposition 5.15, Theorem 5.20 (with
  counterexample for `thomaeHaloFn` and corrected witness `edNotEvpWitness`), the infinitesimal
  fractal lift, all 12 implication and non-implication arrows of Figure 1 over $\mathbb{R}$ and
  $\mathbb{R}^{Z_<}$, Theorem 5.22, and the equivalences of topological continuity with
  $\mathrm{ED}_{\mathrm{CLASS}}$ and $\mathrm{ED}$ (Theorems 5.38–5.39).
- [`KNContinuity.lean`](Papers/arxiv_2009_11424/KNContinuity.lean): Section 5.3 — $(k, n)$-continuity hierarchy,
  examples, counterexample to global constancy (`finiteIndicator`) with sharp $\Delta^m$-local
  and finite-galaxy constancy repairs (Theorems 5.28–5.29), monotonicity in $(k, n)$, closure
  under addition, subtraction, and composition, and counterexamples plus sharp
  $(\min\{k, l\}, \max\{n, o\})$ repair for finite-valued products (Theorem 5.34).
- [`Convergence.lean`](Papers/arxiv_2009_11424/Convergence.lean): Section 5.5 — classical convergence (`IsClassConv`),
  hyperconvergence (`IsHyperConv`), $\mathbb{R}^{Z_<}$-convergence (`IsRzlConv`), sequential
  characterization of $\mathfrak{e}$-continuity (Theorem 5.46), hyper-Cauchy sequences, proof of
  Conjecture 5.49 (`hyperCauchy_complete_rzl`), Lemma 5.50, and Examples 5.52–5.55.
- [`ComputabilityReal.lean`](Papers/arxiv_2009_11424/ComputabilityReal.lean): Section 6 — equivalence of rapid-Cauchy
  (`Computability.cauchyRepReal`) and integer-approximation real computability, computability of
  $e = \exp 1$, and decimal-representation results (`Computability.decimalRepIci`, Remark 6.1).
- [`ComputabilityRzl.lean`](Papers/arxiv_2009_11424/ComputabilityRzl.lean): Section 6 — canonical Type-2 representation
  `rzlRep : Weihrauch.Representation Rzl`, computable elements `IsComputableRzl`
  ($\mathbb{R}_c^{Z_<}$), concrete computable examples (`0`, `1`, `eps`, `omega`, `funnyRzl`),
  and Type-2 computability of addition, negation, subtraction, and multiplication
  (`computableRzlSubring`).
- [`Computability.lean`](Papers/arxiv_2009_11424/Computability.lean): Section 6.1 — Type-2 computability of coordinate
  projections and real embedding, non-continuity and non-computability of multiplicative
  inversion, absolute value, and strict order comparison on $\mathbb{R}^{Z_<}$
  (Remarks 6.11–6.14), contrasted with the Type-2 computability of strict order comparison on
  distinct reals.

## Formalization Notes

This file records discrepancies identified in the compiled LaTeX source of Anggha Nugraha,
Maarten McKubre-Jordens, and Hannes Diener, *Naïve Infinitesimal Analysis: Its Construction
and Its Properties* (`arXiv:2009.11424`), together with formally verified counterexamples and
sharp repairs proved under standard Lean axioms in `Papers.arxiv_2009_11424`.

### 1. Pseudo-metric property of $\texttt{d}_\psi$ (`sections/section4.tex:29-38`)

**Source statement**: Definition 4.2 (`def:metricAndPseudoMetric`) defines
$\texttt{d}_\psi(\mathbf{x}, \mathbf{y}) = \texttt{St}(|\mathbf{y} - \mathbf{x}|)$ on
$\mathbb{R}^{Z_<}$ and the immediately following sentence (`sections/section4.tex:38`) states
that $\texttt{d}_\psi$ is a pseudo-metric on $\mathbb{R}^{Z_<}$.

**Counterexample**: Because $\texttt{St}$ extracts the $0$-th coefficient of a Laurent series,
$\texttt{St}(|\mathbf{y} - \mathbf{x}|)$ need not be nonnegative or satisfy the triangle
inequality when $\mathbf{y} - \mathbf{x}$ is infinite:
- $\texttt{d}_\psi(0, \omega - 1) = \texttt{St}(\omega - 1) = -1 < 0$
  (`Papers.arxiv_2009_11424.distPsi_zero_omega_sub_one`,
  `Papers.arxiv_2009_11424.distPsi_not_nonneg`),
- $\texttt{d}_\psi(0, \omega) + \texttt{d}_\psi(\omega, 1) = 0 + (-1) = -1 < 1 = \texttt{d}_\psi(0, 1)$
  (`Papers.arxiv_2009_11424.distPsi_triangle_fails`),
so `Papers.arxiv_2009_11424.not_isOrderedPseudoMetric_distPsi`.

**Repair**: On finite elements, $\texttt{St}(|\mathbf{y} - \mathbf{x}|) = |\texttt{St}(\mathbf{y}) - \texttt{St}(\mathbf{x})|$
and forms a pseudo-metric (`Papers.arxiv_2009_11424.distPsi_eq_abs_st_sub_of_isFinite`,
`Papers.arxiv_2009_11424.isOrderedPseudoMetric_distPsi_finite`). Globally on $\mathbb{R}^{Z_<}$,
the corrected formula $\texttt{d}_\psi(\mathbf{x}, \mathbf{y}) = |\texttt{St}(\mathbf{y}) - \texttt{St}(\mathbf{x})|$
is a genuine pseudo-metric matching the paper's $\psi$-balls (`sections/section4.tex:63-65, 82-84`)
(`Papers.arxiv_2009_11424.isOrderedPseudoMetric_distPsiGlobal`,
`Papers.arxiv_2009_11424.isTopologicalBasis_psiBall`).

### 2. $\texttt{St}$-open sets, $\mathfrak{e}$-open sets, and $\tau_{\mathrm{St}}$ (`sections/section4.tex:115-244`)

- **Example 4.8 (`sections/section4.tex:115-117`)**: The open interval $(2, 3)$ in
  $\mathbb{R}^{Z_<}$ is $\mathfrak{e}$-open (`Papers.arxiv_2009_11424.isEOpen_Ioo_two_three`),
  but is not $\texttt{St}$-open: the point $2 + \varepsilon \in (2, 3)$ satisfies
  $(2 + \varepsilon) - 1/n < 2$ for every $n \in \mathbb{N}_+$, so no $1/n$-ball around
  $2 + \varepsilon$ lies in $(2, 3)$ (`Papers.arxiv_2009_11424.not_isStOpen_Ioo_two_three`).
- **Theorem 4.10 (`sections/section4.tex:134-139`)**: The displayed implication is inverted:
  the text states $\mathbb{R}^{Z_<} \not\models (\text{St-open} \to \mathfrak{e}\text{-open})$,
  citing Example 4.9 ($(0, \varepsilon)$ is $\mathfrak{e}$-open but not $\texttt{St}$-open).
  In fact, every $\texttt{St}$-open set is $\mathfrak{e}$-open
  (`Papers.arxiv_2009_11424.isEOpen_of_isStOpen`), while the converse fails
  (`Papers.arxiv_2009_11424.exists_isEOpen_not_isStOpen`).
- **Definition 4.14 / Axiom 4.15 (`sections/section4.tex:176-184`)**: Individual $\texttt{St}$-balls
  $B(x, 1/n)$ are not $\texttt{St}$-open (`Papers.arxiv_2009_11424.not_isStOpen_ball_zero_one`,
  witness $1 - \varepsilon$), and the intersection of two unit $\texttt{St}$-balls can equal
  $(0, \varepsilon)$, which is not $\texttt{St}$-open
  (`Papers.arxiv_2009_11424.ball_inter_ball_eq_Ioo_zero_eps`). Defining $\tau_{\mathrm{St}}$
  directly as the collection of $\texttt{St}$-open sets yields a genuine topology with open
  basis `stIntBall` (`Papers.arxiv_2009_11424.stTopology`,
  `Papers.arxiv_2009_11424.isStOpen_stIntBall`).
- **Proof of Theorem 4.16 (`sections/section4.tex:189-191`)**: The proof names $\varepsilon$ and
  $\varepsilon + 1$ as non-separable points in $(\mathbb{R}^{Z_<}, \tau_{\mathrm{St}})$, but
  these two points are separated by disjoint $\texttt{St}$-open sets
  (`Papers.arxiv_2009_11424.stTopology_separates_eps_and_eps_add_one`). The theorem itself
  holds using $0$ and $\varepsilon$ (`Papers.arxiv_2009_11424.not_t2Space_stTopology`,
  `Papers.arxiv_2009_11424.r1Space_stTopology`).
- **Footnote to Theorem 4.23 (`sections/section4.tex:240`)**: The footnote states that
  $(\mathbb{R}^{Z_<}, \tau_{\mathrm{St}})$ is second-countable. On all of $\mathbb{R}^{Z_<}$,
  uncountably many infinite shifts $\{r\omega : r \in \mathbb{R}\}$ have pairwise disjoint
  $\texttt{St}$-open neighborhoods, so $(\mathbb{R}^{Z_<}, \tau_{\mathrm{St}})$ is not
  second-countable (`Papers.arxiv_2009_11424.not_secondCountable_stTopology`). Restricted to
  the finite subring $\{x \in \mathbb{R}^{Z_<} \mid \mathrm{IsFinite}(x)\}$, the subspace
  topology is second-countable (`Papers.arxiv_2009_11424.secondCountable_stTopology_finite`).

### 3. Closure of microstability under multiplication and composition (`sections/section5.tex:50-52`)

**Source statement**: Theorem 5.3 states that microstability
($\texttt{ni}_\epsilon(f(x + \varepsilon)) = \texttt{ni}_\epsilon(f(x))$) is closed under
addition, multiplication, and composition.

**Counterexamples**:
- Multiplication fails without finite-valuedness: $f(x) = \omega$ and $g(x) = x$ are both
  strongly microstable, yet $(fg)(0 + \varepsilon) = \omega\varepsilon = 1$ while $(fg)(0) = 0$
  (`Papers.arxiv_2009_11424.mul_microstable_counterexample`).
- Composition fails for fixed-$\varepsilon$ microstability even for finite-valued functions:
  the indicator of $\mathrm{coeff}_1(x) \in \mathbb{Z}$ is microstable and
  $g(x) = \frac{1}{2}\texttt{Nst}_\epsilon(x)$ is strongly microstable, yet $f \circ g$ is not
  microstable (`Papers.arxiv_2009_11424.comp_microstable_counterexample`).

**Repair**: Addition holds unconditionally (`Papers.arxiv_2009_11424.IsMicrostable.add`),
multiplication holds for finite-valued functions
(`Papers.arxiv_2009_11424.IsMicrostable.mul_of_isFiniteValued`,
`Papers.arxiv_2009_11424.IsStrongMicrostable.mul_of_isFiniteValued`), and composition holds
unconditionally under all-infinitesimal strong microstability
(`Papers.arxiv_2009_11424.IsStrongMicrostable.comp`).

### 4. Chain rule for the fixed-$\varepsilon$ permeability set $E$ (`sections/section5.tex:124-134`)

**Source statement**: Theorem 5.5 (`thm:differentiablity`, item 5) asserts that if $f, g \in E$
are microstable, then $f \circ g \in E$.

**Counterexample**: Even for finite-valued strongly microstable functions with $f \in E$ and
$g$ S-differentiable (`InEStrong g`), fixed-$\varepsilon$ evaluation of $f$ can disagree with
the derivative at $2\varepsilon$, giving $f \circ g \notin E$
(`Papers.arxiv_2009_11424.comp_inE_counterexample`).

**Repair**: Items 1–4 hold directly for `InE` (`InE.add`, `InE.sub`, `InE.const_mul`,
`InE.mul_of_isMicrostable`, `InEAt.div_of_isMicrostable`), and all five rules—including the
chain rule—hold for the all-infinitesimal S-differentiable refinement `InEStrong`
(`Papers.arxiv_2009_11424.InEStrong.add`, `InEStrong.sub`, `InEStrong.const_mul`,
`InEStrong.mul`, `InEStrongAt.div`, `InEStrong.comp`).

### 5. Swapped predicates in Proposition 5.15 (`sections/section5.tex:634-651`)

**Source statement**: The prose of Proposition 5.15 (`prop:fedclassnoted`) states that there
exists $f$ continuous under $\mathrm{ED}$ and discontinuous under $\mathrm{ED}_{\mathrm{CLASS}}$,
whereas the displayed formula and proof assert
$\mathrm{ED}_{\mathrm{CLASS}}(\mathds{1}_\Delta) \land \neg \mathrm{ED}(\mathds{1}_\Delta)$.

**Counterexample and repair**: For $\mathds{1}_\Delta$, the prose direction holds while the
proof's formula is inverted: $\mathrm{ED}(\mathds{1}_\Delta)$ holds and
$\mathrm{ED}_{\mathrm{CLASS}}(\mathds{1}_\Delta)$ fails
(`Papers.arxiv_2009_11424.isED_deltaIndicator`,
`Papers.arxiv_2009_11424.not_isEDClass_deltaIndicator`,
`Papers.arxiv_2009_11424.exists_isED_not_isEDClass_rzl`). The opposite direction
$\mathrm{ED}_{\mathrm{CLASS}}(f) \land \neg \mathrm{ED}(f)$ is also inhabited in
$\mathbb{R}^{Z_<}$ by the indicator of $\{0\}$ scaled by $\varepsilon$
(`Papers.arxiv_2009_11424.isEDClass_epsZeroIndicator`,
`Papers.arxiv_2009_11424.not_isED_epsZeroIndicator`,
`Papers.arxiv_2009_11424.exists_isEDClass_not_isED_rzl`).

### 6. Proof witness in Theorem 5.20 (`sections/section5.tex:705-722`)

**Source statement**: Theorem 5.20 (`thm:edRZ<NotImpliesEVPRZ<`) asserts the existence of a
function on $[1, 2]$ satisfying $\mathrm{ED}(f) \land \neg \mathrm{EVP}(f)$, using the
Thomae-like halo function $f(x) = 1/n$ when $x \sim m/n$ (reduced) and $0$ otherwise.

**Counterexample and repair**: That Thomae-like function is $\mathrm{ED}$-continuous
(`Papers.arxiv_2009_11424.isEDOn_thomaeHaloFn`), but it actually satisfies $\mathrm{EVP}$ on
$[1, 2]$: on any subinterval $[a, b] \subseteq [1, 2]$ its values in $\{0\} \cup \{1/n\}$ attain
a maximum (`Papers.arxiv_2009_11424.hasEVPOn_thomaeHaloFn`). The theorem statement itself is
true, witnessed by `edNotEvpWitness` sending $x \mapsto x$ for
$\texttt{St}(x) < 2$ and $0$ otherwise (`Papers.arxiv_2009_11424.exists_ed_not_evp_rzl`).

### 7. Global vs. $\Delta^m$-local constancy for $(k, n)$-continuity (`sections/section5.tex:1105-1117`)

**Source statement**: Theorem 5.28 (`thm:constantandkncont`) states that a function
$(k, n)$-continuous for all $k, n \in \mathbb{N} \cup \{0\}$ is globally constant on
$\mathbb{R}^{Z_<}$.

**Counterexample**: Because $\Delta^n$ contains only finite elements, $(k, n)$-continuity is
insensitive to jumps between different infinite galaxies. The indicator of infinite elements
`finiteIndicator` is $(k, n)$-continuous for all $k, n \in \mathbb{N}$ yet satisfies
`finiteIndicator 0 ≠ finiteIndicator omega`
(`Papers.arxiv_2009_11424.isKNContinuous_finiteIndicator`,
`Papers.arxiv_2009_11424.finiteIndicator_zero_ne_omega`).

**Repair**: If $f$ is $(k, m)$-continuous for all $k$, then $f$ is constant on every
$\Delta^m$-neighborhood (`Papers.arxiv_2009_11424.eq_on_deltaNeighborhood_of_forall_k`,
Theorem 5.29). In particular, if $f$ is $(k, n)$-continuous for all $k, n$, then $f$ is constant
on every finite galaxy (`Papers.arxiv_2009_11424.eq_of_isFinite_sub_of_forall_kn`), on all
finite elements (`Papers.arxiv_2009_11424.eq_on_isFinite_of_forall_kn`), and on every real
interval $[a, b]$ (`Papers.arxiv_2009_11424.eq_of_mem_Icc_ofReal_of_forall_kn`).

### 8. Product-rule indices for $(k, n)$-continuity (`sections/section5.tex:1178-1193`)

**Source statement**: Theorem 5.34 (`thm:multContinuous`) states that for finite-valued
$(k, n)$-continuous $f$ and $(l, o)$-continuous $g$, the product $f \cdot g$ is
$(\max\{k, l\}, \min\{n, o\})$-continuous.

**Counterexamples**: Both index operations are inverted relative to the monotonicity order
(larger first index means stronger output tolerance; larger second index means weaker input
neighborhood):
- First index cannot be $\max\{k, l\}$: `1` is $(1, 0)$-continuous and `finitePart` is
  $(0, 0)$-continuous, both finite-valued, yet `1 * finitePart` is not $(1, 0)$-continuous
  (`Papers.arxiv_2009_11424.mul_knContinuous_max_counterexample`).
- Second index cannot be $\min\{n, o\}$: `1` is $(0, 0)$-continuous and
  `fun x => if st x ≤ 0 then 0 else 1` is $(0, 1)$-continuous, both finite-valued, yet their
  product is not $(0, 0)$-continuous
  (`Papers.arxiv_2009_11424.mul_knContinuous_min_counterexample`).

**Repair**: For finite-valued $(k, n)$-continuous $f$ and $(l, o)$-continuous $g$, the product
$f \cdot g$ is $(\min\{k, l\}, \max\{n, o\})$-continuous
(`Papers.arxiv_2009_11424.IsKNContinuous.mul_of_isFiniteValued`).
