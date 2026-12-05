# Multiplicative Representations of Integers and Ramsey's Theorem (`arXiv:2011.13513v2`)

Lean 4 formalization of Melvyn B. Nathanson's paper *Multiplicative representations of integers and
Ramsey's theorem* (`arXiv:2011.13513v2`).

## Formalization Notes

The notes below record formalization notes for Melvyn B. Nathanson, *Multiplicative representations
of integers and Ramsey's theorem*, `arXiv:2011.13513v2` (revised December 16, 2020).

### 1. Explicit Order Hypothesis `2 ≤ h` in Theorem 5

* **Source location**: `main.tex`, Section 4, Theorem 5 (lines 434–443), compared with Section 3,
  lines 167–176 and line 198, and Section 4, Theorem 4 (line 344).
* **Note**: In Section 3 (lines 167–176), the multiplicative representation function
  $g_{B,h}(n)$ and the notion of an asymptotic multiplicative basis of order $h$ are defined for
  every positive integer $h \ge 1$. Line 198 announces that Section 4 proves the unboundedness of
  $g_{B,h}$ for asymptotic multiplicative bases of order $h$ "for all $h \geq 2$," and Theorem 4
  (line 344) explicitly assumes $h \geq 2$. However, the displayed statement of Theorem 5
  (lines 434–443) omits the hypothesis $h \geq 2$:
  > "The multiplicative representation function of an asymptotic multiplicative basis $B$ of order
  > $h$ is unbounded. Equivalently, $\liminf_{n\to\infty} g_{B,h}(n) \geq 1$ implies
  > $\limsup_{n\to\infty} g_{B,h}(n) = \infty$."

  For $h = 1$, taking $B = \mathbf{N} = \{1, 2, 3, \ldots\}$ gives a set of positive integers that
  is a multiplicative (and hence asymptotic multiplicative) basis of order $1$ with
  $g_{\mathbf{N}, 1}(n) = 1$ for every $n \in \mathbf{N}$, so $g_{\mathbf{N}, 1}$ is bounded with
  $\liminf_{n\to\infty} g_{\mathbf{N}, 1}(n) = \limsup_{n\to\infty} g_{\mathbf{N}, 1}(n) = 1$.
* **Counterexample at `h = 1`**: Proved in
  `Papers/arxiv_2011_13513/MultiplicativeBases.lean` (in `namespace Papers.arxiv_2011_13513`) as
  `mulRepFunc_univ_one`, `isMulBasis_univ_one`, and `limsup_mulRepFunc_univ_one` on
  `Set.univ : Set ℕ+`.
* **Formalized statement**: Proved under the intended hypothesis `(hh : 2 ≤ h)` as
  `exists_le_mulRepFunc`, `not_bddAbove_range_mulRepFunc`, and `limsup_mulRepFunc_eq_top` in
  `Papers/arxiv_2011_13513/MultiplicativeBases.lean`.

#### Minor Proof-Notation Note

* In the proof of Theorem 5 (`main.tex`, lines 480 and 489), $\Phi$ and $\Phi^{-1}$ are written in
  reverse roles relative to their definitions on lines 452 and 458 ($\Phi \colon Q \to
  [\mathbf{P}]^{<\omega}$ sending $q$ to its prime divisors and $\Phi^{-1} \colon
  [\mathbf{P}]^{<\omega} \to Q$ sending $S$ to $\prod_{p \in S} p$). Section 6 (`main.tex`, lines
  805–811 and 830–847) writes both maps in the intended direction, which is formalized via the
  equivalence `squarefreeEquivPrimeFinset` in `Papers/arxiv_2011_13513/Defs.lean`.

## Source & Attribution

- **Title**: *Multiplicative representations of integers and Ramsey's theorem*
- **Author**: Melvyn B. Nathanson (Lehman College, CUNY)
- **Source**: https://arxiv.org/abs/2011.13513 (`arXiv:2011.13513v2`, revised December 16, 2020;
  published in *Combinatorial and Additive Number Theory IV*, Springer Proceedings in Mathematics &
  Statistics, vol. 347, Springer, New York, 2021, pp. 409–423, DOI: `10.1007/978-3-030-67996-5`)
- **Copyright**: Copyright © 2020 Melvyn B. Nathanson, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and without warranties of any kind.
- **Modifications & Non-Endorsement**: The Lean 4 modules in `Papers/arxiv_2011_13513/` (and
  `Papers/arxiv_2011_13513.lean`) together with `README.md` are an AI-generated
  formalization adapted from the source preprint. No endorsement of this adaptation by the original
  author is implied.

## Scope

Every formalizable definition, lemma, theorem, corollary, and worked example in the compiled source
(`main.tex` through `\end{document}`) is formalized and proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`
assumptions, and zero open-conjecture hypotheses:

- **Positive and nonnegative integers**: Following Section 2 of the paper, $\mathbf{N} = \{1, 2, 3,
  \ldots\}$ is represented by `ℕ+` (`PNat`), $\mathbf{N}_0 = \{0, 1, 2, \ldots\}$ by `ℕ`, and
  $\mathbf{N}_0 \cup \{\infty\}$ by `ℕ∞` (`ENat`), with asymptotic lower and upper limits modeled
  via `Filter.liminf` and `Filter.limsup` along `Filter.atTop`.
- **Infinite ground sets**: Where Sections 4 and 5 state combinatorial Ramsey and set-partition
  theorems for countably infinite sets $X$, the Lean formalization proves them more generally for
  any `[Infinite X]`.
- **Non-theorem prose sections**: Section 1 (*Does one solution imply many solutions?*) is
  motivational prose, and Section 7 (*Open problems*) poses open research questions without theorems
  or proofs. See `## Formalization Notes` for the explicit `2 ≤ h` order hypothesis in Theorem 5.

## Section-to-Module Mapping

All paper-specific declarations below live in `namespace Papers.arxiv_2011_13513`.

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2: Additive bases | $r_{A,h}(n)$, additive & asymptotic additive bases | `Papers/arxiv_2011_13513/Defs.lean` | `addRepFunc`, `IsAddBasis`, `IsAsymptoticAddBasis`, `isAsymptoticAddBasis_iff_one_le_liminf` |
| Section 3: Multiplicative bases and systems | $g_{B,h}(n)$, $g_{\mathcal{B}}(n)$, $M(h)$, prime-partition example | `Papers/arxiv_2011_13513/Defs.lean` | `mulRepFunc`, `IsMulBasis`, `IsAsymptoticMulBasis`, `mulSysRepFunc`, `IsMulSystem`, `IsAsymptoticMulSystem`, `mulSysLimitPairs`, `primePartMulSystem`, `mulSysRepFunc_primePartMulSystem` |
| Section 3: Erdős's order-2 theorem | Theorem 1 | `Papers/arxiv_2011_13513/MultiplicativeBases.lean` | `not_bddAbove_range_mulRepFunc_two`, `limsup_mulRepFunc_two_eq_top` |
| Section 4: Iterated Ramsey & multiplicative bases | Theorems 2–5 | `Papers/arxiv_2011_13513/MultiplicativeBases.lean`, `PaperLib/Combinatorics/Ramsey/InfiniteRamsey.lean` | `exists_infinite_kSubsets_subset_iic`, `exists_antitone_infinite_kSubsets_subset_iic`, `exists_finset_le_setBasisRepFunc`, `exists_le_mulRepFunc`, `not_bddAbove_range_mulRepFunc`, `limsup_mulRepFunc_eq_top` |
| Section 5: Doubly iterated Ramsey | Lemma 1, Theorems 6–7 | `Papers/arxiv_2011_13513/MultiplicativeSystems.lean`, `PaperLib/Combinatorics/Ramsey/InfiniteRamsey.lean` | `Set.iUnion_pi_iInter_eq_univ`, `eq_biUnion_pi_biInter_of_forall_eq`, `exists_antitone_infinite_kSubsets_subset_family_univ`, `exists_finset_le_setSysRepFunc` |
| Section 6: Representation functions of multiplicative systems | Theorem 8, Corollary 1, witness families $(1, t)$, $(1, \infty)$, $(s, \infty)$ | `Papers/arxiv_2011_13513/MultiplicativeSystems.lean` | `twoPowBoundedMulSystem`, `twoPowUnboundedMulSystem`, `primeSlotMulSystem`, `mem_mulSysLimitPairs_iff`, `mulSysLimitPairs_eq`, `limsup_mulSysRepFunc_eq_top_of_two_le_liminf` |
