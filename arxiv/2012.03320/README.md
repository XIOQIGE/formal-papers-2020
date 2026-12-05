# Periods of the multiple Berglund–Hübsch–Krawitz mirrors (`arXiv:2012.03320v2`)

Lean 4 formalization of Alexander Belavin, Vladimir Belavin, and Gleb Koshevoy,
*Periods of the multiple Berglund–Hübsch–Krawitz mirrors*,
[`arXiv:2012.03320v2`](https://arxiv.org/abs/2012.03320)
(`revised_version.tex`), published in
*Letters in Mathematical Physics* **111** (2021),
DOI [`10.1007/s11005-021-01439-5`](https://doi.org/10.1007/s11005-021-01439-5).

## Overview

The formalization establishes the Berglund–Hübsch–Krawitz (BHK) mirror symmetry framework for
Calabi–Yau orbifolds defined by non-degenerate quasi-homogeneous invertible polynomials and proves
the coincidence of formal and convergent analytic periods for all multiple BHK mirrors arising
from loop–chain pairs in the same weighted projective space:

1. **Invertible polynomial Milnor ring monomial bases** (in `PaperLib`):
   explicit monomial bases and Poincaré duality for Fermat/general (`MonomialMilnorBasis`),
   Chain (`ChainMilnorBasis`), and Loop (`LoopMilnorBasis`) Milnor algebras over arbitrary
   fields, built on `InvertiblePolynomial`.
2. **BHK construction & Krawitz duality** (`Defs`, `KrawitzDuality`): weighted hypersurface schemes
   and orbifold phase symmetry groups $\mathrm{Aut}(M)$, $\mathrm{SL}(M)$, and $J_M$; Krawitz dual
   subgroup duality $(J_M)^{\mathsf{T}} = \mathrm{SL}(M^{\mathsf{T}})$ and
   $(\mathrm{SL}(M))^{\mathsf{T}} = J_{M^{\mathsf{T}}}$; and the Belavin–Eremin pairing
   $(\vec{S}_l, \vec{T}_r) \in \mathbb{Z}$ characterizing invariant mirror deformations.
3. **Resonance cones, formal period power series, and analytic convergence** (`PeriodSeries`):
   resonance cones $\Sigma_{\vec{\mu}}$, Euler–Gamma period coefficients
   $C(\{m_r\}) = \prod_i \Gamma(\sum_j (m_r T_{rj} + 1) B^{\mathsf{T}}_{ji})$, formal
   multivariate period series in $\mathbb{C}\llbracket \psi_\kappa \rrbracket$, and polydisc
   convergence (`Summable`) for $\|\psi_r\| < |\kappa|^{-1}$.
4. **Chiral ring grading & orbifold Poincaré duality** (`ChiralRing`, `MirrorChiralRing`):
   decomposition $R(M) = \bigoplus_{m=0}^{3} R^{md}(M)$ inside `MilnorAlgebra`,
   $\dim R^0 = \dim R^{3d} = 1$, $\dim R^d = \dim R^{2d} = h$, $\dim R(M) = 2h + 2$, and
   orbifold-invariant chiral ring Poincaré duality for $H \le \mathrm{SL}(M)$.
5. **Lattice span & Section 4 $k_n = 1$ theorem** (`LatticeSpan`): proof that $k_n = 1$ whenever a
   loop and chain polynomial share positive coprime weights in $\mathbb{P}(k_1, \dots, k_n)$
   ($n \ge 2$), universal $\mathbb{Z}$-span theorems for shifted and unshifted loop/chain chiral
   exponents ($n \ge 4$), generation of $\mathrm{SL}(M^{\mathsf{T}})$, and Row 4 counterexamples to
   literal $\vec{V}_a + \mathbf{1} \in S(\alpha)$ and $e_h \in S(2)$.
6. **Loop–chain mirror bijection & period coincidence** (`MirrorBijectionForward`,
   `MirrorBijection`, `MirrorCoincidence`, `TableData`): canonical mutually inverse chiral
   bijection between `mirrorLoopChiralExponents` and `mirrorChainChiralExponents` for all odd
   $n \ge 5$, equality of mirror Hodge numbers $\bar{h}(1) = \bar{h}(2)$ ($n = 5$), repaired
   common-vector pairing equivalence (Eq. (3.21)), Row 4 refutation of literal pairing-preserving
   bijections, general odd-$n$ ($n \ge 5$) and complete 111-pair Appendix Table 1 formal and
   analytic BHK mirror period coincidence theorems, and an explicit non-zero-$\psi$ convergence
   witness on the quintic (Row 5).

All declarations in `Papers/arxiv_2012_03320/` live inside `namespace Papers.arxiv_2012_03320`
and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

## Modules

### Paper modules (`Papers/arxiv_2012_03320/`)

- [`Papers/arxiv_2012_03320.lean`](Papers/arxiv_2012_03320/): Public re-export umbrella for the
  entire formalization.
- [`Defs.lean`](Papers/arxiv_2012_03320/Defs.lean): Weighted hypersurface schemes, invertible potentials, inverse exponent
  matrices, phase symmetry groups $\mathrm{Aut}(M)$, $\mathrm{SL}(M)$, $J_M$, and BHK pairings
  (Section 2).
- [`KrawitzDuality.lean`](Papers/arxiv_2012_03320/KrawitzDuality.lean): Krawitz dual subgroup duality, monomial invariance
  characterization via BHK pairings, and quintic Fermat mirror witness (Section 2).
- [`PeriodSeries.lean`](Papers/arxiv_2012_03320/PeriodSeries.lean): Resonance cones $\Sigma_{\vec{\mu}}$, Gamma coefficients,
  formal period power series, analytic polydisc convergence, and quintic witness (Section 3).
- [`TableData.lean`](Papers/arxiv_2012_03320/TableData.lean): All 111 five-variable Calabi–Yau loop–chain mirror pairs
  from Appendix Table 1 with decidable verification of weights, exponents, coprimality, and
  Calabi–Yau conditions (Appendix).
- [`ChiralRing.lean`](Papers/arxiv_2012_03320/ChiralRing.lean): Graded chiral ring $R(M) = \bigoplus_{m=0}^3 R^{md}(M)$,
  Poincaré duality, and dimension formula $\dim R(M) = 2h + 2$ (Section 3).
- [`LatticeSpan.lean`](Papers/arxiv_2012_03320/LatticeSpan.lean): General $k_n = 1$ theorem (Section 4), $\mathbb{Z}$-span
  theorems for loop and chain chiral exponents ($n \ge 4$), Krawitz dual generation, and Row 4
  counterexamples to literal basis containment (Sections 3–4).
- [`MirrorChiralRing.lean`](Papers/arxiv_2012_03320/MirrorChiralRing.lean): Orbifold-invariant mirror chiral rings and
  Poincaré duality for transposed loop and chain potentials (Section 3).
- [`MirrorBijectionForward.lean`](Papers/arxiv_2012_03320/MirrorBijectionForward.lean): Transformed rational period
  coordinates $y_i$, odd-$n$ forward coordinate preservation (Eq. (3.20)), and forward map into
  mirror chain chiral exponents (Sections 3–4).
- [`MirrorBijection.lean`](Papers/arxiv_2012_03320/MirrorBijection.lean): Odd-$n$ backward map, backward Eq. (3.20),
  and mutual-inverse bijection identities (Sections 3–4).
- [`MirrorCoincidence.lean`](Papers/arxiv_2012_03320/MirrorCoincidence.lean): Mirror Hodge number equality
  $\bar{h}(1) = \bar{h}(2)$, repaired pairing equivalence (Eq. (3.21)), Row 4 pairing-bijection
  refutation, general odd-$n$ ($n \ge 5$) and all 111 Appendix Table 1 formal and analytic BHK
  mirror period coincidence theorems, and non-zero-$\psi$ quintic witness (Sections 3–4, Appendix).

### Reusable background modules (`PaperLib/AlgebraicGeometry/Singularity/`)

- `PaperLib.AlgebraicGeometry.Singularity.MonomialMilnorBasis`: Explicit monomial bases and
  Poincaré duality for Fermat and general atomic Milnor rings.
- `PaperLib.AlgebraicGeometry.Singularity.ChainMilnorBasis`: Kreuzer–Krawitz monomial basis and
  Poincaré duality for Chain Milnor algebras.
- `PaperLib.AlgebraicGeometry.Singularity.LoopMilnorBasis`: Kreuzer–Krawitz monomial basis and
  Poincaré duality for Loop Milnor algebras.

## Main Results

| Source reference (`revised_version.tex`) | Mathematical claim | Lean declaration (`Papers.arxiv_2012_03320.*`) |
| --- | --- | --- |
| §2, Eqs. (2.1)–(2.5), (2.7) | Quasi-homogeneous CY hypersurface & dual weights $\bar{k}, \bar{d}$ | `undeformedHypersurfaceScheme_def`, `deformedHypersurfaceScheme_def`, `Defs.lean` |
| §2, Eq. (2.6) | Row/column sums of $B = M^{-1}$ equal $k_i/d$ and $\bar{k}_j/\bar{d}$ | `rationalWeight_eq_div_of_sum_mul_eq` (via `InvertiblePolynomial`) |
| §2, Eqs. (2.9)–(2.12), (2.16)–(2.19) | $J_M \le \mathrm{SL}(M) \le \mathrm{Aut}(M)$ & Krawitz duality $(J_M)^{\mathsf{T}} = \mathrm{SL}(M^{\mathsf{T}})$ | `krawitzDualSubgroup_jSymmetrySubgroup`, `krawitzDualSubgroup_slSymmetrySubgroup` |
| §2, Eqs. (2.21)–(2.23) | Monomial invariance $\iff (\vec{S}_l, \vec{T}_r) \in \mathbb{Z}$ | `forall_mem_krawitzDualSubgroup_monomialProd_iff_exists_int_bhkPairing` |
| §3, Eqs. (3.3)–(3.7) | Graded chiral ring $R(M) = \bigoplus_{m=0}^3 R^{md}(M)$, $\dim R(M) = 2h + 2$ | `finrank_chiralRingSubmodule_fermat`, `_loop`, `_chain` |
| §3, Eqs. (3.8)–(3.13) | Resonance cone $\Sigma_{\vec{\mu}}$, Gamma coefficients $C(\{m_r\})$, formal & convergent periods | `periodExponentCone`, `bhkPeriodPowerSeries`, `bhkPeriodAnalytic`, `summable_bhkPeriodTerm_of_norm_lt` |
| §3–§4 (`495–510`, `590–591`) | $k_n = 1$ for shared loop–chain weights ($n \ge 2$) | `k_last_eq_one_of_loop_chain_same_weights` |
| §3–§4 (`499–510`, `592–601`) | Repaired lattice span: $\mathrm{span}_{\mathbb{Z}}(\{S - \mathbf{1}\}) = \ker k$ and $\mathrm{span}_{\mathbb{Z}}(S) = \{v \mid d \mid \sum k_i v_i\}$ ($n \ge 4$) | `span_loopChiralExponents_sub_one`, `span_chainChiralExponents_sub_one`, `span_loopChiralExponents`, `span_chainChiralExponents` |
| §3 (`523–534`), Eq. (3.20) | Forward & backward transformed coordinate preservation $T(1)B(1)^{\mathsf{T}} = T(2)B(2)^{\mathsf{T}}$ (odd $n \ge 5$) | `mirrorTransformedCoord_loopToChainMirrorExponent`, `mirrorTransformedCoord_chainToLoopMirrorExponent` |
| §3 (`519–534`) | Mirror chiral exponent bijection & Hodge number equality $\bar{h}(1) = \bar{h}(2)$ | `mirrorLoopChainChiralEquiv`, `finrank_invariantChiralRingSubmodule_loopTranspose_eq_chainTranspose` |
| §3 (`540–544`), Eq. (3.21) | Repaired common-vector BHK pairing equivalence $(\vec{v}, \vec{T}(1))_{B(1)} = (\vec{v}, \vec{T}(2))_{B(2)}$ | `bhkPairing_common_vector_eq`, `bhkPairing_transpose_common_vector_eq` |
| §3 (`545–578`), Eqs. (3.22)–(3.26) | Resonance cone, formal series, analytic, and polydisc fundamental period coincidence | `mirrorPeriodExponentCone_eq`, `loop_chain_mirror_bhkPeriodPowerSeries_eq`, `loop_chain_mirror_bhkPeriodAnalytic_eq`, `loop_chain_mirror_fundamentalPeriod_summable_and_eq` |
| §4 (`585–601`) | General odd-dimensional ($n \ge 5$) loop–chain mirror period coincidence | `section4_general_odd_n_mirror_period_coincidence` |
| Appendix Table 1 (`778–922`) | All 111 five-variable loop–chain mirror pairs satisfy period coincidence | `table1Rows`, `table1Rows_mirror_period_coincidence` |
| Non-degenerate witness | Non-zero-$\psi$ convergent quintic (Row 5) period coincidence | `row5_quintic_nonzero_psi_period_coincidence` |

## Formalization Notes

All main mirror period coincidence results of `arXiv:2012.03320v2` hold unconditionally as stated
for five-variable ($n = 5$) Calabi–Yau orbifolds and generalize cleanly to all odd $n \ge 5$, and
the Section 4 conjecture $k_n = 1$ holds for all $n \ge 2$ with coprime positive weights. During
formalization, three intermediate claims (Eq. (2.15) and two local steps in Sections 3–4) were
found not to hold literally on Row 4 of Appendix Table 1 (`N = 4`, `revised_version.tex:790`,
formalized as `table1Rows 3`); the two steps used in the proof admit sharp equivalent formulations
that preserve the entire downstream argument without weakening any main theorem:

1. **Literal containment $\vec{V}_a + \mathbf{1} \in S(1) \cap S(2)$ (`revised_version.tex:499-510`, `592-601`)**:
   Section 3 and Section 4 state that the shifted chiral ring monomial exponent sets $S(1) - \mathbf{1}$
   and $S(2) - \mathbf{1}$ both *contain* the $(n-1)$-element integer lattice basis
   $\vec{V}_a = -e_a + k_a e_n$. On Row 4 ($k = (3, 1, 1, 1, 1)$, $d = 7$, $A^L = (2, 6, 6, 6, 4)$,
   $A^C = (2, 6, 6, 6, 7)$):
   - $\vec{V}_1 + \mathbf{1} = (0, 1, 1, 1, 4)$ violates the loop Milnor basis bound $\mu_5 < A_5^L = 4$
     (`Papers.arxiv_2012_03320.row4_V0_shift_notMem_loopChiralExponents`);
   - $\vec{V}_3 + \mathbf{1} = (1, 1, 0, 1, 2)$ fails the Kreuzer–Krawitz chain Milnor basis condition
     because $\mu_1 = 1 = A_1^C - 1$ requires $\mu_2 = 0$
     (`Papers.arxiv_2012_03320.row4_V2_shift_notMem_chainChiralExponents`);
   - likewise, the fundamental monomial $e_h = \prod_{i=1}^5 x_i$ (Eq. (2.15),
     `revised_version.tex:306-311`) vanishes in the chain Milnor ring because
     $x_1 x_2 = \frac{1}{2}\partial_{x_1} W_{C(A^C)}^0 \in J(W_{C(A^C)}^0)$
     (`Papers.arxiv_2012_03320.row4_fundamentalMonomial_eq_zero_milnor`), so
     $(1, 1, 1, 1, 1) \notin S(2)$
     (`Papers.arxiv_2012_03320.row4_fundamentalMonomial_notMem_chainChiralExponents`).

   *Repair*: For every $n \ge 4$, each $\vec{V}_a$ is a difference of two elements in $S(\alpha) - \mathbf{1}$,
   so $\{s - \mathbf{1} \mid s \in S(1)\}$ and $\{s - \mathbf{1} \mid s \in S(2)\}$ both **span**
   $\ker k \subset \mathbb{Z}^n$ over $\mathbb{Z}$
   (`Papers.arxiv_2012_03320.span_loopChiralExponents_sub_one`,
   `Papers.arxiv_2012_03320.span_chainChiralExponents_sub_one`), and $S(1)$ and $S(2)$ both
   **span** $\{v \in \mathbb{Z}^n \mid d \mid \sum_i k_i v_i\}$ over $\mathbb{Z}$
   (`Papers.arxiv_2012_03320.span_loopChiralExponents`,
   `Papers.arxiv_2012_03320.span_chainChiralExponents`). Hence the dual phase symmetries
   $\rho_s^{\mathsf{T}}$ for $s \in S(\alpha)$ still generate $\mathrm{SL}(M(\alpha)^{\mathsf{T}})$
   (`Papers.arxiv_2012_03320.closure_loopChiralExponents_eq_krawitzDual`,
   `Papers.arxiv_2012_03320.closure_chainChiralExponents_eq_krawitzDual`), and Eq. (3.20)
   holds unconditionally for all odd $n \ge 5$.

2. **Literal pairing equality $(\vec{S}(1)_l, \vec{T}(1)_r) = (\vec{S}(2)_l, \vec{T}(2)_r)$ (`revised_version.tex:540-544`, Eq. (3.21))**:
   While $S(1)$ and $S(2)$ have equal cardinality ($h = 122$ on Row 4), they are distinct exponent
   sets (`revised_version.tex:490`), and their pairing multisets with matched mirror deformations do
   not coincide under *any* bijection: on Row 4, for the matched mirror chiral pair
   $T_1 = (0, 2, 2, 2, 1)$ and $T_2 = (0, 2, 2, 2, 2)$, the pairing value $1$ occurs on $34$
   elements of $S(1)$ versus $15$ elements of $S(2)$, so no bijection $e : S(1) \simeq S(2)$
   satisfies $(s, T_1)_{B(1)} = (e(s), T_2)_{B(2)}$ for all $s \in S(1)$
   (`Papers.arxiv_2012_03320.row4_no_pairing_preserving_bijection`).

   *Repair*: For every common integer vector $\vec{v} \in \mathbb{Z}^n$ (in particular, every
   $\vec{v} \in \mathrm{span}_{\mathbb{Z}} S(1) = \mathrm{span}_{\mathbb{Z}} S(2)$) and every
   matched mirror chiral pair $(\vec{T}(1)_r, \vec{T}(2)_r)$, the pairings coincide identically:
   $(\vec{v}, \vec{T}(1)_r)_{B(1)} = (\vec{v}, \vec{T}(2)_r)_{B(2)}$
   (`Papers.arxiv_2012_03320.bhkPairing_common_vector_eq`), which yields the exact equality of
   resonance cones in Eqs. (3.25)–(3.26)
   (`Papers.arxiv_2012_03320.mirrorPeriodExponentCone_eq`).

3. **Odd-dimension requirement for the general-$n$ mirror bijection (`revised_version.tex:585-601`)**:
   Whereas `k_last_eq_one_of_loop_chain_same_weights` ($n \ge 2$) and the lattice span theorems
   ($n \ge 4$) hold for every $n$, the loop–chain mirror chiral bijection and Eq. (3.20) require
   `Odd n` (including the Calabi–Yau threefold case $n = 5$): for even $n = 4$ with
   $a^L = (3, 3, 3, 3)$, $k = (1, 1, 1, 1)$, $d = 4$, the $\mathrm{SL}$-invariant loop chiral
   exponent $T = (2, 0, 2, 0)$ has $y_3 = -1/4 < 0$, and $T = (0, 2, 0, 2)$ maps to $T'_3 = 3 = d - 1$.

4. **Minor editorial notation slip**:
   In Eq. (3.22) (`revised_version.tex:548`), the left-hand argument is written
   $\sigma(1)_{\vec{\mu}(1)}(\phi_1, \dots, \phi_{\bar{h}})$ while the expansion sums over
   mirror moduli $\psi_r^{m_r}/m_r!$ (matching Eq. (3.1), `revised_version.tex:387`).

## Source & Attribution

- **Title**: *Periods of the multiple Berglund–Hübsch–Krawitz mirrors*
- **Author(s)**: Alexander Belavin, Vladimir Belavin, Gleb Koshevoy
- **Copyright**: Copyright © 2021 Alexander Belavin, Vladimir Belavin, Gleb Koshevoy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03320 (`arXiv:2012.03320v2`); DOI: https://doi.org/10.1007/s11005-021-01439-5; *Letters in Mathematical Physics* **111** (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.
