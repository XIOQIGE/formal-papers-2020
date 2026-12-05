# Combinatorial Equivalence for Variable Words (`arXiv:2012.13588v1`)

Lean 4 formalization of Lu Liu, *The combinatorial equivalence of a computability theoretic question*, `arXiv:2012.13588v1` (`combequiv2.tex`, compiled lines 1–2297).

## Source & Attribution

- **Title**: *The combinatorial equivalence of a computability theoretic question*
- **Author(s)**: Lu Liu
- **Copyright**: Copyright © 2020 Lu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13588v1 (`arXiv:2012.13588v1`); arXiv math.LO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, concrete example, proposition, lemma, and theorem in Sections 2, 3, 4, and 4.1 of `arXiv:2012.13588v1` (`combequiv2.tex`) is formalized and proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero assumed conjectures.

- Open research problems stated in Sections 2 and 4.2 (including Question 2.4 of Miller and Solomon on $\mathrm{VWI}(2, 2)$, whose equivalence with the emptiness of $\mathrm{Ensh}_2^2$ is proved here) and the discussion remark mentioning Adam P. Goucher's external SAT-solver check for $\neg \mathrm{Ensh}_2^2(2222)$ are non-theorem questions/remarks rather than proved assertions.
- All relative-computability results use Mathlib's `ComputableIn` and TauCeti's single-oracle `Code.evaln` and limit-approximation Turing jump framework (`TauCeti.Computability.SingleOracle.*`, `TauCeti.Computability.Approximation.Jump`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2012_13588.lean` | Root paper export module re-exporting all sections |
| `Papers/arxiv_2012_13588/VariableWord.lean` | Section 2 variable words, evaluation, normalization, Example 2.2, `VWI`/`VW`/`OVW`, `coloringOracle` |
| `Papers/arxiv_2012_13588/ColorReduction.lean` | Section 2 word composition, color-merging equivalence ($k \ge 2$), `VW` $\to$ `OVW` jump promotion |
| `Papers/arxiv_2012_13588/EnshProperty.lean` | Section 3 Definition 3.1 (`IsSectionallyHomogeneous`, `EnshFin`, `Ensh`), decidability, Propositions 3.2 & 3.3 |
| `Papers/arxiv_2012_13588/EnshWitnesses.lean` | Proposition 3.4 (`[2, 2]`, `[2, 2, 2]`, `[n]`), Theorem 4.1 (Hales–Jewett theorem), Proposition 4.2, Remark 4.3, Proposition 4.4, Lemma 4.5 |
| `Papers/arxiv_2012_13588/CubeReduction.lean` | Section 4.1 `[0, 2]`-variable words, four-coloring obstructions, subsequence embeddings, WLOG fixing, union/difference builders |
| `Papers/arxiv_2012_13588/BinaryCubeProof.lean` | Section 4.1 subsequence-depth hierarchy (`SuffLongRank0`–`4`, `SuffLongCases`, `SuffLongRed`), Lemmas 4.9, 4.10, 4.14, 4.15, 4.18 |
| `Papers/arxiv_2012_13588/BinaryCubeTheorem.lean` | Section 4.1 Lemmas 4.8, 4.11, 4.16, Claims 4.12, 4.13, 4.17, Theorem 4.7 (`fourColoring_criterion`), Theorem 4.6 (`not_ensh_two_start`) |
| `Papers/arxiv_2012_13588/ComputabilityForward.lean` | Section 3 `(1) => (2)` construction for Theorems 3.5 & 3.6 |
| `Papers/arxiv_2012_13588/ComputabilityBackward.lean` | Section 3 degenerate cases ($d \le 1$, $k \le 1$) and `(2) => (1)` greedy algorithm for Theorems 3.5 & 3.6 |
| `Papers/arxiv_2012_13588/ComputabilityEquivalence.lean` | Combined combinatorial equivalence Theorems 3.5 & 3.6 and Question 2.4 reformulations |

## Formalization Notes

Two minor typographical points in `combequiv2.tex` are handled faithfully in the formalization:

- **Definition 2.3 (domain of $\mathrm{VWI}(d, k)$-solutions):** The source text writes $\{v(\vec{a}) : \vec{a} \in 2^{<\omega}\}$ when defining monochromaticity of a $\mathrm{VWI}(d, k)$-solution. Following the intended general alphabet $d$ used throughout the surrounding discussion and Section 3 proofs, `IsMonoInf` quantifies over `List (Fin d)` ($d^{<\omega}$).
- **Lemmas 4.11 & 4.16 (explicit "sufficiently long" predicates):** The statements of Lemmas 4.11 and 4.16 leave the "sufficiently long" hypothesis informal (and the prose remark following Lemma 4.11 writes $\hat n_0 + \hat n_1$ before accounting for the second WLOG consumption of $\hat n_0$). The formalization instantiates these hypotheses explicitly via the non-vacuous subsequence-depth predicates `WlogSplit (WlogSplit SuffLongRank2)` (for Lemma 4.11) and `WlogSplit (WlogSplit SuffLongRank0)` (for Lemma 4.16), both proved satisfiable for every infinite sequence via `exists_prefix_suffLongRed`.
