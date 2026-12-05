# Theory of Constructive Semigroups with Apartness -- Foundations, Development and Practice

Formalization in Lean 4 of `arXiv:2008.11008v1` under standard Lean axioms (with all constructive
theorems, universal Brouwerian reversals, and examples in Section 3 certified choice-free via
`@[constructive_zf]`, using only `propext` and `Quot.sound`).

## Formalization Notes

The following notes record two statement discrepancies observed in the classical semigroup
preliminaries (Section 2.1.1) of `arXiv:2008.11008v1` (`8941-final.tex`), together with compiling
Lean counterexamples on genuine semigroups and the corresponding amended statements. All main
constructive results in Section 3 are formalized faithfully without discrepancy.

### 1. Section 2.1.1, Lemma (ii) (`8941-final.tex`, lines 633--635, `arXiv:2008.11008v1`)

- **Compiled statement**: *"An nonempty subset $F$ of $S$ is convex if and only if
  $\neg F = S \setminus F$ is either a completely isolated ideal or is empty."*
- **Note**: The complement $S \setminus F$ of a convex subset $F \subseteq S$ is always a
  two-sided ideal (possibly empty), but $S \setminus F$ is completely isolated if and only if $F$
  is closed under multiplication (i.e., a subsemigroup). As written, the statement omits the
  subsemigroup requirement on $F$ (which appears in the surrounding text at lines 619--620 and
  653--654, and in Lemma (ii)).
- **Counterexample**: Take the commutative semigroup $S = \mathrm{Multiplicative}\,\mathbb{N}$
  (isomorphic to $(\mathbb{N}, +)$) and the nonempty subset
  $F = \{\mathrm{ofAdd}\,0, \mathrm{ofAdd}\,1\}$. Then $F$ is convex (since $a + b \in \{0, 1\}$
  implies $a, b \in \{0, 1\}$), and $S \setminus F = \{\mathrm{ofAdd}\,n \mid n \ge 2\}$ is a
  nonempty two-sided ideal, yet $S \setminus F$ is not completely isolated because
  $\mathrm{ofAdd}\,1 \cdot \mathrm{ofAdd}\,1 = \mathrm{ofAdd}\,2 \in S \setminus F$ while
  $\mathrm{ofAdd}\,1 \notin S \setminus F$.
  Formalized in `Papers.arxiv_2008_11008.ccic_ii_counterexample`
  (`Papers/arxiv_2008_11008/ClassicalPrelims.lean`).
- **Amended statements**:
  1. A subset $F \subseteq S$ is convex if and only if $S \setminus F$ is a two-sided ideal of $S$
     (`isConvexSubset_iff_isTwoSidedIdeal_compl`).
  2. A subset $F \subseteq S$ is a convex subsemigroup if and only if $S \setminus F$ is either
     empty or a nonempty completely isolated two-sided ideal of $S$
     (`isConvexSubsemigroup_iff_compl_empty_or_completelyIsolated_ideal`).

### 2. Section 2.1.1, Theorem  (`8941-final.tex`, lines 780--787, `arXiv:2008.11008v1`)

- **Compiled statement**: *"Let $\rho$ be a congruence on a semigroup $S$, and let
  $f : S \to T$ be a homomorphism between semigroups $S$ and $T$ such that
  $\rho \subseteq \ker f$. Then there exists a homomorphism of semigroups
  $\theta : S/\rho \to T$, such that $f = \theta \circ \pi$. If, in addition, $f$ is onto, then
  $\theta$ is an isomorphism."*
- **Note**: When $\rho \subseteq \ker f$ and $f$ is surjective, the uniquely induced
  factorization homomorphism $\theta : S/\rho \to T$ is surjective, but it is injective (and hence
  an isomorphism) if and only if the reverse inclusion $\ker f \subseteq \rho$ (so $\rho = \ker f$)
  also holds.
- **Counterexample**: Take $S = \mathrm{Multiplicative}\,\mathbb{Z}$, the trivial congruence
  $\rho = \bot$ (diagonal equality), the one-element semigroup $T = \mathrm{Unit}$, and the unique
  constant homomorphism $f : S \to T$. Then $\rho \subseteq \ker f$ and $f$ is surjective, yet no
  factoring homomorphism $\theta : S/\rho \to T$ with $\theta \circ \pi = f$ is bijective (it
  cannot be injective since $\mathrm{ofAdd}\,0 \neq \mathrm{ofAdd}\,1$ in $S/\bot$).
  Formalized in `Papers.arxiv_2008_11008.sth4_counterexample`
  (`Papers/arxiv_2008_11008/ClassicalPrelims.lean`).
- **Formalized statement**: For a congruence $\rho$ on $S$ and homomorphism $f : S \to T$ with
  $\rho \subseteq \ker f$, there exists a unique homomorphism $\theta : S/\rho \to T$ satisfying
  $\theta \circ \pi = f$; moreover, $\theta$ is surjective iff $f$ is surjective, $\theta$ is
  injective iff $\ker f \subseteq \rho$, and $\theta$ is bijective (an isomorphism) iff $f$ is
  surjective and $\rho = \ker f$ (`sth4_factorization`,
  `Papers/arxiv_2008_11008/ClassicalPrelims.lean`).

## Source & Attribution

- **Title**: *Theory of constructive semigroups with apartness -- foundations, development and practice*
- **Author(s)**: Melanija Mitrovic, Mahouton Norbert Hounkonnou, Marian Alexandru Baroni
- **Copyright**: Copyright © 2020 Melanija Mitrovic, Mahouton Norbert Hounkonnou, Marian Alexandru Baroni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.11008 (`arXiv:2008.11008v1`); Fundamenta Informaticae, Volume 184, Issue 3 (February 2, 2022) fi:7301
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2008.11008v1` (`8941-final.tex`).
- **Axioms**: Every declaration in this formalization is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.
  Moreover, every constructive result in Section 3—including all universal Cantor-space and
  real-line (`BishopReal`) Brouwerian counterexample reversals to `LPO`, `LLPO`, `MarkovPrinciple`,
  `ExcludedMiddleProp`, and `DeMorganProp`, as well as the constant-domain (`CD`) theorems
  parameterized explicitly by `ConstantDomainAxiom`—is proved without `Classical.choice`
  (`@[constructive_zf]`, using only `propext` and `Quot.sound`). The classical Section 2.1.1
  complement equivalences (`ccic`) are proved under standard Lean axioms.
- **Statement discrepancies**: Two preliminary statements in Section 2.1.1 (`Lemma ccic`(ii) and
  `Theorem sth4` of `arXiv:2008.11008v1`) require minor repairs; both are documented with compiling
  counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section / items (`arXiv:2008.11008v1`) | Lean module (`namespace Papers.arxiv_2008_11008`) |
|:--- |:--- |
| Sections 2.1.1, 3.1, 3.2 definitions | `Papers/arxiv_2008_11008/Defs.lean` |
| Section 2.1.1: `ccic` (i)–(ii), division relation, `bsc1`, `bsc2`, `sth21`, `sth2`, `sth4` | `Papers/arxiv_2008_11008/ClassicalPrelims.lean` |
| Sections 3.1, 3.1.1, 3.1.2, CD: `aset1`, `senegcom`, `reflexiveconsistent`, `dbv-b`, `senegcompl`, `lem3.1`, `p11-bhm`, `lem3.2` | `Papers/arxiv_2008_11008/SetsWithApartness.lean` |
| Sections 1 & 3.1.3: `cmr1th1`, `(Ap6')`, `BHM-1`, `mhb-c32`, `cmrth2`, `basicfactor`, `co11-bhm` | `Papers/arxiv_2008_11008/SetQSP.lean` |
| Sections 3.2, 3.2.1, CD, 3.2.2: `evid`, `Cayley`, `lem3.3-4`, `lem4.1`, `thm4.11`, `cor4.1`, `thm4.1`, `thm4.2`, `cmrth3`, `mhb-c1`, `cmrth4` | `Papers/arxiv_2008_11008/SemigroupsWithApartness.lean` |
| Examples `ex11`, `ex1`, `cex-1`, `bhm-e3`, `ex-bhm1`, `ex2`, `pcq-1`, non-tight `SEEndo`, non-vacuity checks | `Papers/arxiv_2008_11008/Examples.lean` |
| Constructive principles (`LPO`, `LLPO`, `MP`, `WEM`, `DML`, `CDA`) & Cantor-space equivalences | `PaperLib/Logic/Omniscience/Principles.lean` |
| Choice-free Bishop real numbers (`BishopReal`) & real-line omniscience equivalences | `PaperLib/Logic/Omniscience/BishopReal.lean` |
| Entrypoint re-exporting all paper modules | `Papers/arxiv_2008_11008.lean` |
