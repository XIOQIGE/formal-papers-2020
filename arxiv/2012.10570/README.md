# Pseudocompact and Precompact Subsemigroups of Topological Groups (`arXiv:2012.10570v1`)

## Formalization Notes

Both statements below are **local intermediate proof-step discrepancies** in `main.tex` (`arXiv:2012.10570v1`, 2020-12-18). The theorem statements (Theorem 2.5 and Theorem 2.10) themselves hold as written, and the formalization adjusts both proof steps by working inside the closure subgroup $\overline{S}$ rather than the ambient group $G$.

### 1. Quotient $G/N$ need not be second-countable in the proof of Theorem 2.5 (`main.tex` line 112)

- **Source location**: `main.tex` (`arXiv:2012.10570v1`), Section 2, proof of Theorem 2.5, line 112.
- **Note**: The proof states that when $N$ is an admissible normal subgroup of a $T_2$ topological group $G$ contained in a precompact pseudocompact subsemigroup $S \subseteq G$, "$\overline{S}/N$ is a compact subgroup of the $T_2$ group with a countable base $G/N$, particularly $\overline{S}/N$ is metrizable." In fact, `Corollary 2.3.13` of Hrušák–Tamariz-Mascarúa–Tkachenko (*Pseudocompact Topological Spaces*, 2018) establishes that $G/N$ is **metrizable** (or equivalently first-countable, because $N$ is an admissible normal subgroup of $G$), not that $G/N$ has a countable base when $G$ itself is non-separable or discrete and uncountable. Metrizability (first-countability) of $\overline{S}/N$, together with pseudocompactness of $\overline{S}/N$, already implies that $\overline{S}/N$ is compact, so the rest of the proof of Theorem 2.5 goes through unchanged.
- **Counterexample**: [`Papers.arxiv_2012_10570.erratum_line_112_quotient_not_second_countable`](Papers/arxiv_2012_10570/WitnessesAndErrata.lean) constructs $G = \mathrm{Multiplicative}\,\mathbb{R}$ with the discrete topology and $S = N = \{1\}$. All hypotheses of Theorem 2.5 are satisfied ($G$ is a $T_2$ topological group, $S$ is nonempty, precompact, and pseudocompact, and $N = \{1\}$ is an admissible normal subgroup of $G$ contained in $S$), yet $G/N \cong \mathrm{Multiplicative}\,\mathbb{R}$ is uncountable and discrete, hence fails `SecondCountableTopology`.
- **Amended proof**: [`Papers.arxiv_2012_10570.theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean) proves directly that $H_0 / (N \cap H_0)$ (for $H_0 = \overline{S}$) is first-countable—hence metrizable by Birkhoff–Kakutani (`TopologicalGroup.metrizableSpace_of_firstCountableTopology`)—and pseudocompact, hence compact, yielding the conclusion of Theorem 2.5 unconditionally.

### 2. Normal-core intersection $H = \bigcap_{s \in \overline{S}} s K s^{-1}$ need not be normal in $G$ in the proof of Theorem 2.10 (`main.tex` line 154)

- **Source location**: `main.tex` (`arXiv:2012.10570v1`), Section 2, proof of Theorem 2.10, line 154.
- **Note**: Given an open precompact subsemigroup $S \subseteq G$, with $K = S \cap S^{-1}$ an open subgroup of $\overline{S}$, the proof defines $H = \bigcap_{s \in \overline{S}} s K s^{-1}$ and asserts that "$H$ is a normal subgroup of $G$", and subsequently that "$\pi(S)$ is a subgroup of $G$" (where $\pi \colon \overline{S} \to \overline{S}/H$). Because the intersection runs only over conjugates $s \in \overline{S}$ rather than $g \in G$, $H$ is guaranteed to be a normal subgroup of $\overline{S}$, not necessarily of $G$, and $\pi(S)$ is a finite subsemigroup—hence a subgroup—of $\overline{S}/H$ (rather than of $G$).
- **Counterexample**: [`Papers.arxiv_2012_10570.erratum_line_154_intersection_not_normal_in_G`](Papers/arxiv_2012_10570/WitnessesAndErrata.lean) takes $G = S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,3)$ with the discrete topology and $S = \{1, (0\;1)\}$. Then $S$ is a nonempty open precompact subsemigroup of the finite discrete $T_2$ group $G$, $\overline{S} = S$, $K = S$, and $H = \bigcap_{s \in \overline{S}} s K s^{-1} = S$, which is normal in $\overline{S}$ (equal to $H$) but not normal in $G$ (conjugating $(0\;1)$ by $(1\;2)$ produces $(0\;2) \notin S$).
- **Amended proof**: [`Papers.arxiv_2012_10570.theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean) forms the normal core $H = \bigcap_{s \in \overline{S}} s K s^{-1}$ as a normal subgroup of $\overline{S}$ (rather than $G$), proves it is open and hence finite-index in $\overline{S}$, shows $\pi(S)$ is a finite subsemigroup (hence a subgroup) of $\overline{S}/H$, and deduces that $S$ is a closed subgroup of $G$.

### 3. Countably compact definition wording in the final remark (`main.tex` line 164)

- **Source location**: `main.tex` (`arXiv:2012.10570v1`), Section 2, line 164.
- **Note**: The text states "A space $X$ is called *countably compact* if any open cover of $X$ has a numerable subcover" (which is the Lindelöf property rather than countable compactness: every countable open cover has a finite subcover), before citing Engelking Theorem 3.10.20 (every Tychonoff countably compact space is pseudocompact). The formalization [`Papers.arxiv_2012_10570.remark_164_hasSuslinProperty_of_isOpen_countablyCompact_submonoid`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean) uses the standard mathematical definition (`CountablyCompactSpace`) matching Engelking Theorem 3.10.20.

## Source & Attribution

- **Title**: *Pseudocompact and precompact subsemigroups of topological groups*
- **Author**: Julio César Hernández Arzusa
- **Copyright**: Copyright © 2020 Julio César Hernández Arzusa (retained under CC BY 4.0)
- **Source**: [arXiv:2012.10570](https://arxiv.org/abs/2012.10570) (`arXiv:2012.10570v1`, 2020-12-18)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as stated in Section 5 of CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2012.10570.lean`, `Papers/arxiv-2012.10570/*.lean`) and this `README.md` are an AI-generated formalization adapted from the source preprint. Mathematical statements, proofs, and supplementary non-vacuity witnesses and proof-step counterexamples were translated and formalized in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Verification Summary

This formalization covers all compiled statements in Section 1 (`Preliminaries`) and Section 2 (`Main Results`) of `main.tex` (`arXiv:2012.10570v1`, lines 39–238), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Key points of the formalization:
- All topological groups, subsemigroups, submonoids, precompact sets, admissible subgroups, Raïkov completions, Haar measure, Suslin cellularity, and pseudocompactness properties are modeled on canonical `Mathlib`, `TauCeti`, and `PaperLib` types and predicates.
- External theorems cited in the source proofs—including Arhangel'skii–Tkachenko Theorem 3.7.2 (`IsPseudocompact` topological groups are precompact), Birkhoff–Kakutani first-countability metrization, Engelking Corollary 3.3.10, Hrusak–Tamariz–Tkachenko Theorems 1.1.13 / 2.3.2 / Lemma 2.3.9, Rothman's embedding theorem (`hom`), Tkachenko–Tomita Corollary 3.4 / 3.6, and Haar-measure countable cellularity of compact $T_2$ groups—are proved from first principles rather than assumed as axioms or hypotheses.
- Joint non-vacuity of the main theorems on genuine infinite, non-abelian, non-metrizable, and non-compact $T_2$ topological groups, as well as Rothman's embedding on $(\mathbb{R}_{>1}, +)$, is verified in `WitnessesAndErrata.lean`.
- Two local intermediate proof-step statements in `main.tex` (lines 112 and 154) are documented with compiling counterexamples and adjusted proofs (restricted to $\overline{S}$) in `## Formalization Notes` and `WitnessesAndErrata.lean`.

## Module Map

| Source section / result | Lines (`main.tex`) | Lean file & primary declarations |
|:--- |:--- |:--- |
| Section 1 (`Preliminaries`): retracts, clopen retracts, pseudocompact closures & images, subsemigroup closures, open shifts | 56–75 | [`Preliminaries.lean`](Papers/arxiv_2012_10570/Preliminaries.lean): `IsRetract`, `IsClopen.isRetract`, `IsPseudocompact.of_dense`, `IsPseudocompact.closure`, `HasOpenShifts` |
| Section 2, Definition 2.1: precompact subsets of topological groups | 81–83 | [`Preliminaries.lean`](Papers/arxiv_2012_10570/Preliminaries.lean): `IsPrecompactSet`, `isPrecompactSet_iff_totallyBounded_twoSided`, `isPrecompactSet_of_isPseudocompact` |
| Admissible subgroups (line 107) and continuous division (line 132) | 107, 132 | [`Preliminaries.lean`](Papers/arxiv_2012_10570/Preliminaries.lean): `IsAdmissibleSubgroup`, `IsAdmissibleSubgroup.isClosed`, `HasContinuousDivision` |
| Lemma 2.2: open pseudocompact submonoid is precompact | 88–92 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid` |
| Lemma 2.3 (Arhangel'skii–Tkachenko Lemma 3.7.26) | 94 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.lemma_1810_one_mem_closure_mul_inv` |
| Proposition 2.4 & Tkachenko–Tomita Cor. 3.4 | 100–106 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.prop_8102_topologicalClosure_subgroup_of_isPrecompactSet`, `cor_3_4_tomita_closure_subsemigroup_of_isPrecompact` |
| Theorem 2.5: precompact pseudocompact subsemigroup with admissible normal subgroup | 109–113 | [`PseudocompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean): `Papers.arxiv_2012_10570.theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal` |
| Proposition 2.6: precompact pseudocompact subsemigroup with $G_\delta$ containing $1$ | 116–121 | [`PseudocompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean): `Papers.arxiv_2012_10570.prop_910_isSubgroup_of_isPrecompactSet_isPseudocompact_gdelta` |
| Theorem 2.7: open pseudocompact submonoid is precompact closed subgroup | 125–130, 158 | [`PseudocompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean): `Papers.arxiv_2012_10570.theorem_2910_isClosed_subgroup_of_isOpen_isPseudocompact_submonoid`, `theorem_2910_from_2012` |
| Rothman embedding & pseudocompact group consequence | 132 | [`PseudocompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean): `Papers.arxiv_2012_10570.rothman_embedding_of_comm_cancellative`, `cor_132_isGroup_of_comm_cancellative_isPseudocompact` |
| Corollary 2.8: locally compact open pseudocompact submonoid is compact subgroup | 136–141 | [`PseudocompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PseudocompactSubsemigroups.lean): `Papers.arxiv_2012_10570.coro_1010_isCompact_subgroup_of_locallyCompact_isOpen_isPseudocompact_submonoid` |
| Lemma 2.9: conjugation neighborhood lemma (Arhangel'skii–Tkachenko Lemma 3.7.7) | 143 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.lemma_143_exists_nhds_one_conj_subset_of_isPrecompactSet` |
| Theorem 2.10 & non-open example $(\mathbb{Z}+\sqrt{2}\mathbb{N})/\mathbb{Z}$ | 149–158 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup`, `example_158_non_open_precompact_subsemigroup` |
| Corollary 2.11 & countably compact remark (line 164) | 159–164 | [`PrecompactSubsemigroups.lean`](Papers/arxiv_2012_10570/PrecompactSubsemigroups.lean): `Papers.arxiv_2012_10570.cor_1212_hasSuslinProperty_of_isPrecompactSet_subsemigroup`, `cor_1212_hasSuslinProperty_of_isOpen_isPseudocompact_submonoid`, `remark_164_hasSuslinProperty_of_isOpen_countablyCompact_submonoid` |
| Joint non-vacuity witnesses & formalization notes counterexamples | 112, 154 | [`WitnessesAndErrata.lean`](Papers/arxiv_2012_10570/WitnessesAndErrata.lean) & `## Formalization Notes` |
| Root umbrella module | — | [`../arxiv-2012.10570.lean`](Papers/arxiv_2012_10570/) |
