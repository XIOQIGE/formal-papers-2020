# A Note on Projective Modules (`arXiv:2011.08086v1`)

## Formalization Notes

### 1. Nonzero Hypothesis Guard in Corollary 3.2

- **Source location**: `main.tex` (`arXiv:2011.08086v1`), Section 3, Corollary 3.2 (lines 380–395) and Section 2, Definition 2.4 (lines 280–288).
- **Note**: Under Definition 2.4(ii), the zero module $M = 0$ is vacuously sum-irreducible, whereas Definition 2.4(i) explicitly requires an indecomposable module to be nonzero (so $P_R(0) \cong 0$ is not indecomposable). The proof of Corollary 3.2 in `main.tex` (lines 389, 391) also applies Lemma 3.1, which assumes a nonzero projective module.
- **Formalization**: `Papers.arxiv_2011_08086.corollary_3_2` in [`Papers/arxiv_2011_08086/MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) adds the minimal hypothesis `[Nontrivial M]` so the equivalence $M$ sum-irreducible $\iff P_R(M)$ indecomposable holds without exception.

### 2. Inner Direct Sum vs. Cartesian Product in Corollary 3.6

- **Source location**: `main.tex` (`arXiv:2011.08086v1`), Section 3, Corollary 3.6 (lines 484–496).
- **Note**: The statement of Corollary 3.6 writes $P \cong \prod_{\mathfrak{p} \in \mathrm{Spec}(R)} P_R(R/\mathfrak{p})^{\pi_0(\mathfrak{p}, P)}$ using an inner power notation, whereas its proof (lines 491–496) identifies each factor $T_{\mathfrak{p}}$ as a free $R_{\mathfrak{p}}$-module of rank $\pi_0(\mathfrak{p}, P)$ (i.e., a direct sum of copies of $R_{\mathfrak{p}} \cong P_R(R/\mathfrak{p})$). Over a commutative Artinian ring, the outer product over the finite set $\mathrm{Spec}(R)$ is finite, while the literal inner Cartesian product (`→`) fails at infinite rank (for example, $P = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$ over $R = \mathbb{Q}$ is countable whereas $\mathbb{Q}^{\aleph_0}$ is uncountable).
- **Formalization**: `Papers.arxiv_2011_08086.corollary_3_6` in [`Papers/arxiv_2011_08086/ArtinianDecomposition.lean`](Papers/arxiv_2011_08086/ArtinianDecomposition.lean) formalizes the inner factor as a direct sum (`Finsupp`, `→₀`) for arbitrary projective $R$-modules $P$, matching the proof, and `Papers.arxiv_2011_08086.corollary_3_6_finite` proves the literal inner Cartesian product (`→`) whenever $P$ is finitely generated (`[Module.Finite R P]`).

### 3. Noncommutative Hypothesis Omission in the First Assertion of Theorem 3.8

- **Source location**: `main.tex` (`arXiv:2011.08086v1`), Section 3, Theorem 3.8 (lines 562–604).
- **Note**: Under the paper's standing convention (Section 1, line 184) that $R$ is an associative unital ring not assumed commutative, the first sentence of Theorem 3.8 asserts that for any left perfect ring $R$ and any two maximal left ideals $\mathfrak{m}, \mathfrak{n}$ of $R$,
  $$P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff \mathfrak{m} = \mathfrak{n}.$$
  In the proof (lines 568–601), the argument chooses $a \in \mathfrak{m} \setminus \mathfrak{n}$ and treats left multiplication $x \mapsto a x$ as an $R$-linear endomorphism of the left $R$-modules $R/\mathfrak{n}$, $P_R(R/\mathfrak{n})$, $P_R(R/\mathfrak{m})$, and $R/\mathfrak{m}$. When $R$ is commutative ($a r = r a$), left multiplication by $a$ is $R$-linear; when $R$ is noncommutative, $x \mapsto a x$ need not commute with left scalar multiplication by $r \in R$, and distinct maximal left ideals can have isomorphic simple quotients and hence isomorphic projective covers.
- **Counterexample**: Over the noncommutative left perfect ring $R = M_2(\mathbb{Q})$, the left ideals
  $$\mathfrak{m}_1 = \left\{ A \in M_2(\mathbb{Q}) \;\middle|\; A_{0,0} = A_{1,0} = 0 \right\}, \qquad \mathfrak{m}_2 = \left\{ A \in M_2(\mathbb{Q}) \;\middle|\; A_{0,1} = A_{1,1} = 0 \right\}$$
  are distinct maximal left ideals ($\mathfrak{m}_1 \ne \mathfrak{m}_2$), yet right multiplication by $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ yields a left $R$-linear isomorphism $R/\mathfrak{m}_1 \xrightarrow{\sim} R/\mathfrak{m}_2$ and therefore $P_R(R/\mathfrak{m}_1) \cong P_R(R/\mathfrak{m}_2)$. Formalized in [`Papers/arxiv_2011_08086/ErrataCounterexample.lean`](Papers/arxiv_2011_08086/ErrataCounterexample.lean) (`Papers.arxiv_2011_08086.theorem_3_8_noncomm_counterexample` and `Papers.arxiv_2011_08086.exists_noncomm_leftPerfect_counterexample_witness`).
- **Amended statements**:
  1. Over an arbitrary (possibly noncommutative) left perfect ring $R$ and maximal left ideals $\mathfrak{m}, \mathfrak{n}$, $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff R/\mathfrak{m} \cong R/\mathfrak{n}$ (`Papers.arxiv_2011_08086.theorem_3_8_iff_linearEquiv` in [`Papers/arxiv_2011_08086/MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean)), which yields the full one-to-one correspondence between isomorphism classes of indecomposable projective left $R$-modules and isomorphism classes of simple left $R$-modules (`Papers.arxiv_2011_08086.indecProjEquivSimple`, `Papers.arxiv_2011_08086.theorem_3_8_bijection`, and `Papers.arxiv_2011_08086.theorem_1_2`).
  2. When $R$ is commutative and left perfect, $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff \mathfrak{m} = \mathfrak{n}$ holds verbatim (`Papers.arxiv_2011_08086.theorem_3_8_comm` in [`Papers/arxiv_2011_08086/MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean)).

## Source & Attribution

- **Title**: *A Note on Projective Modules*
- **Author(s)**: Hossein Faridian
- **Copyright**: Copyright © 2020 Hossein Faridian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08086v1 (`arXiv:2011.08086v1`); arXiv math.AC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the definitions, lemmas, theorems, and corollaries of Hossein Faridian, *A Note on Projective Modules* (`main.tex`, `arXiv:2011.08086v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Preliminaries (Section 2)**: Superfluous submodules, projective covers, left perfect rings, Enochs–Jenda class covers, the equivalence between projective covers and covers for the class of projective modules, chosen projective covers $P_R(M)$ and their uniqueness up to isomorphism, indecomposable and sum-irreducible (hollow) modules, and Bass's Theorem P characterizing left perfect rings via stabilization of descending chains of principal right ideals, projectivity of flat modules, and semisimplicity of $R/\mathfrak{J}(R)$ with left $T$-nilpotent Jacobson radical $\mathfrak{J}(R)$.
- **Structure of Indecomposable Projective Modules (Sections 1 & 3)**: Equivalences between indecomposability, sum-irreducibility, serving as a projective cover of every nonzero quotient module, admitting a projective cover onto $R/\mathfrak{m}$ (or being isomorphic to $P_R(R/\mathfrak{m})$) for a maximal left ideal $\mathfrak{m}$, and (when $R$ is commutative) being isomorphic to $R_{\mathfrak{m}}$ for a maximal ideal $\mathfrak{m}$; the product decomposition of arbitrary projective modules over commutative Artinian rings indexed by $\mathrm{Spec}(R)$ into free summands of $P_R(R/\mathfrak{p})$ of rank given by the zeroth dual Bass number $\pi_0(\mathfrak{p}, P)$ (and into function-space powers when finitely generated); functorial lifting along projective covers; and the canonical bijection between isomorphism classes of indecomposable projective left $R$-modules and isomorphism classes of simple left $R$-modules.
- **Scope Note on Theorem 3.8**: As documented in `## Formalization Notes`, the second assertion of Theorem 3.8 (the one-to-one correspondence between isomorphism classes of indecomposable projective modules and simple modules, restated from Theorem 1.2) holds for arbitrary associative left perfect rings, whereas the first assertion $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff \mathfrak{m} = \mathfrak{n}$ holds in general if and only if $R/\mathfrak{m} \cong R/\mathfrak{n}$ (and holds verbatim whenever $R$ is commutative). Both the general equivalence, the commutative theorem, and a compiling counterexample over $M_2(\mathbb{Q})$ are formalized.

## Module Map

| Lean Module | Role |
|:--- |:--- |
| [`Papers/arxiv_2011_08086/Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | Section 2 definitions, Enochs–Jenda class covers, Bass's Theorem P, and chosen projective covers $P_R(M)$ |
| [`Papers/arxiv_2011_08086/MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | Sections 1 & 3 characterizations of indecomposable projectives, commutative localizations, cover lifting, and bijection with simple modules |
| [`Papers/arxiv_2011_08086/ArtinianDecomposition.lean`](Papers/arxiv_2011_08086/ArtinianDecomposition.lean) | Corollary 3.6 decomposition of projective modules over commutative Artinian rings via zeroth dual Bass numbers |
| [`Papers/arxiv_2011_08086/ErrataCounterexample.lean`](Papers/arxiv_2011_08086/ErrataCounterexample.lean) | Counterexample over $M_2(\mathbb{Q})$ to the unguarded noncommutative first assertion of Theorem 3.8 |

## TeX-to-Lean Mapping

All declarations below reside in `namespace Papers.arxiv_2011_08086`.

| Source Item (`main.tex`) | Lean Module | Lean Declarations | Notes |
|:--- |:--- |:--- |:--- |
| Theorem 1.1 (lines 190–202) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `theorem_1_1`, `theorem_1_1_comm` | Noncommutative 4-way and commutative 5-way `List.TFAE` phrased directly via `TauCeti.IsProjectiveCover` |
| Theorem 1.2 (lines 186–188, 204–206) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `theorem_1_2`, `indecProjEquivSimple` | Explicit `Equiv` on isomorphism classes and module-level existence/uniqueness correspondence |
| Definition 2.1 (lines 212–221) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `isSuperfluous_iff_add_eq_top`, `isProjectiveCover_def_paper`, `isLeftPerfect_def_paper` | Characterizations on `TauCeti.IsSuperfluous`, `TauCeti.IsProjectiveCover`, and `Ring.IsLeftPerfect` |
| Definition 2.2 (lines 225–250) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `isClassCover_def_paper` | Unpacked lifting-and-automorphism characterization of `LinearMap.IsCover` |
| Lemma 2.3 (lines 254–265) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `lemma_2_3` | Equivalence of `TauCeti.IsProjectiveCover` and `LinearMap.IsCover` for projective left modules |
| Chosen cover $P_R(M)$ & uniqueness (lines 267–279) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `exists_linearEquiv_of_isProjectiveCover`, `projCoverObj`, `projCoverMap`, `isProjectiveCover_projCoverMap`, `exists_linearEquiv_projCoverObj_of_isProjectiveCover`, `isProjectiveCover_iff_exists_linearEquiv_projCoverMap` | Canonical chosen projective cover over left perfect rings and uniqueness over $M$ |
| Definition 2.4 (lines 280–288) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `isIndecomposableModule_def_paper`, `isSumIrreducible_def_paper` | Characterizations on `TauCeti.IsIndecomposableModule` and `Module.IsHollow` |
| Lemma 2.5 & left $T$-nilpotence (lines 292–303) | [`Preliminaries.lean`](Papers/arxiv_2011_08086/Preliminaries.lean) | `lemma_2_5`, `hasDCCPrincipalRightIdeals_iff_stabilizes`, `isLeftTNilpotent_iff_paper` | Bass's Theorem P (`List.TFAE`) plus chain stabilization of principal right ideals and $n \ge 1$ left $T$-nilpotence |
| Lemma 3.1 (lines 309–378) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `lemma_3_1` | 3-way `List.TFAE` for nontrivial projective modules over left perfect rings |
| Corollary 3.2 (lines 380–395) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `corollary_3_2` | Sum-irreducibility of nontrivial $M$ iff indecomposability of $P_R(M)$ (see `## Formalization Notes`) |
| Corollary 3.3 (lines 397–407) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `corollary_3_3` | Nontrivial projective $P$ is indecomposable iff $P \simeq_R P_R(S)$ for a simple left $R$-module $S$ |
| Lemma 3.4 (lines 409–436) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `lemma_3_4_i`, `lemma_3_4_spec_eq_max`, `lemma_3_4_ii`, `lemma_3_4_iii`, `lemma_3_4` | $\mathrm{Spec}(R) = \mathrm{Max}(R)$, $\mathrm{Supp}_R(R_{\mathfrak{m}}) = \{\mathfrak{m}\}$, and indecomposability of $R_{\mathfrak{m}}$ |
| Theorem 3.5 (lines 438–479) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `theorem_3_5`, `theorem_3_5_comm` | Noncommutative 4-way and commutative 5-way `List.TFAE` in terms of $P_R(-)$ and $R_{\mathfrak{m}}$ |
| Corollary 3.6 (lines 484–496) | [`ArtinianDecomposition.lean`](Papers/arxiv_2011_08086/ArtinianDecomposition.lean) | `dualBassNumberZero`, `corollary_3_6`, `corollary_3_6_finite`, `exists_nonreduced_artinian_and_infinite_projective_witness` | Product decomposition into free summands of rank $\pi_0(\mathfrak{p}, P)$, finite-rank form, and non-reduced infinite-rank witness (see `## Formalization Notes`) |
| Lemma 3.7 (lines 498–558) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean) | `lemma_3_7_i`, `lemma_3_7_ii`, `lemma_3_7_iii`, `lemma_3_7` | Lifting homomorphisms along projective covers and epimorphic/isomorphic permanence |
| Theorem 3.8 (lines 562–604) | [`MainResults.lean`](Papers/arxiv_2011_08086/MainResults.lean), [`ErrataCounterexample.lean`](Papers/arxiv_2011_08086/ErrataCounterexample.lean) | `theorem_3_8_iff_linearEquiv`, `theorem_3_8_comm`, `indecProjEquivSimple`, `theorem_3_8_bijection`, `theorem_3_8_noncomm_counterexample`, `exists_noncomm_leftPerfect_counterexample_witness` | General quotient-isomorphism criterion, commutative ideal-equality theorem, full bijection, and $M_2(\mathbb{Q})$ counterexample (see `## Formalization Notes`) |
