# Formalization of `arXiv:2009.02091v2`

Lean 4 (`v4.36.0`, `module` system) formalization of *A canonical tree-of-tangles theorem for
structurally submodular separation systems* (`arXiv:2009.02091v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization target: Christian Elbracht and Jay Lilian Kneip, *A canonical tree-of-tangles theorem
for structurally submodular separation systems*, `arXiv:2009.02091v2` (`canonicalsubmodular.tex`).

The Lean 4 formalization under `Papers.arxiv_2009_02091` identifies a missing finiteness
hypothesis in the statements of Section 1 (Theorem 1, Theorem 2, and Theorem 3):

1. **Missing finiteness hypothesis in Theorem 1, Theorem 2, and Theorem 3**
   (`canonicalsubmodular.tex`, Section 1, lines 109–125).
   - *Source statement*: Section 1 states Theorem 1, Theorem 2, and Theorem 3 for arbitrary
     separation systems $\vec{S}$ and profile/orientation collections $\mathcal{P}$ without assuming
     that $\vec{S}$ is finite. The paper's proofs in Section 4 explicitly rely on finiteness of
     $M_P$ (line 270: "Fix an enumeration $M_P = \{\vec{r}_1, \dots, \vec{r}_n\}$"), finiteness of
     the maximum over separating sets (line 292: "nested with $M_P$ for as many $P \in \mathcal{P}$
     as possible"), minimal choice (line 294: "pick a minimal $\vec{s}'$"), and termination of
     induction on $|\mathcal{P}|$ (lines 234 and 303).
   - *Counterexample to unguarded Theorem 1*: In
     `Papers/arxiv_2009_02091/UltrafilterCounterexample.lean`,
     `Papers.arxiv_2009_02091.exists_counterexample_isTreeSet_distinguishesFamily_without_finite`
     exhibits the structurally submodular separation system `Set.univ : Set (Set ℕ)` and the
     collection `ultrafilterProfileFamily` of all $2^{\mathfrak{c}}$ ultrafilter profiles on
     $\mathbb{N}$. Any nested set $N$ of subsets of $\mathbb{N}$ distinguishing
     `ultrafilterProfileFamily` induces an injection from `Ultrafilter ℕ` into
     $\mathbb{N} \times \mathbb{N} \to \mathcal{P}(\mathbb{N}) \times \mathrm{Prop}$, which has
     cardinality $\mathfrak{c} < 2^{\mathfrak{c}}$, contradicting Cantor's theorem. Thus no
     distinguishing nested set (or tree set) exists without finiteness.
   - *Counterexample to unguarded Theorem 2 and Theorem 3*: Even when a non-canonical regular
     distinguishing tree set exists, canonicity (equivariance under all separation-system
     isomorphisms) fails without finiteness. In `Papers/arxiv_2009_02091/ShiftCounterexample.lean`,
     `Papers.arxiv_2009_02091.not_exists_canonical_isNestedSet_without_finite` constructs
     `shiftSepSystem` on `ShiftPoint = ℤ ⊕ Bool`, consisting of finite subsets of `ℤ`, their
     complements, and unions with `{Sum.inr false}` (when the finite `ℤ`-part is nonempty) and
     their complements. This system is separation-closed and structurally submodular in
     `Set ShiftPoint`, and its two principal profiles `shiftProfileFalse` and `shiftProfileTrue`
     are distinguished by the singleton regular tree set
     `{UnorientedSep.mk (insert (Sum.inr false) {Sum.inl 0})}`. However, the `+1` translation
     automorphism `shiftSepIso` fixes both restricted profiles while every nested set
     distinguishing them contains a finite nonempty subset union `{Sum.inr false}`, which crosses
     its own `+1` shift. Thus no isomorphism-equivariant nested-set selector exists for infinite
     structurally submodular separation systems.
   - *Amended theorems and lemmas*: Theorem 1, Theorem 2, and Theorem 3 in
     `Papers/arxiv_2009_02091/CanonicalTree.lean`, together with Lemma 6 and Lemma 8 in
     `Papers/arxiv_2009_02091/ExclusiveInfimum.lean` and the distinguishing/injectivity results of
     Lemma 9 in `Papers/arxiv_2009_02091/Restriction.lean`, are proved under explicit finiteness
     hypotheses (`[Finite α]` on the separation poset and `S.Finite` for subsystems in an ambient
     universe). (The submodularity reduction `isPSubmodular_reducedOrientations` of Lemma 9 holds
     without finiteness.)

2. **Note on Theorem 3 when distinct orientations must be distinguished.**
   - *Formalization note*: In `canonicalsubmodular.tex`, Section 2 defines an orientation $O$ of a
     separation system $S$ as containing a unique orientation of each unoriented separation
     $s \in S$. Under `Separation.IsOrientation`, any two distinct orientations $P \ne Q$ of a
     finite separation system are automatically distinguished
     (`IsOrientationOn.exists_distinguishes_of_ne`), so Theorem 3 holds directly for any collection
     $\mathcal{P}$ of consistent orientations
     (`∀ Q ∈ Pcal, Separation.IsOrientation Q ∧ Separation.IsConsistent Q`) of a finite
     $\mathcal{P}$-submodular separation system without extra assumptions.

## Source & Attribution

- **Title**: *A canonical tree-of-tangles theorem for structurally submodular separation systems*
- **Author(s)**: Christian Elbracht, Jay Lilian Kneip
- **Copyright**: Copyright © 2021 Christian Elbracht, Jay Lilian Kneip (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.02091 (`arXiv:2009.02091v2`); DOI: https://doi.org/10.5070/c61055362; Combinatorial Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, lemmas, and theorems of `canonicalsubmodular.tex`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable separation-system foundations (`PaperLib/Combinatorics/SeparationSystem/`)**:
  - `PaperLib.Combinatorics.SeparationSystem.Defs`: abstract separation systems
    (`Separation.SepInvolution`, `Separation.IsOrderReversingInvolution`), unoriented
    separations (`Separation.UnorientedSep`), nestedness, tree sets, orientations, consistency,
    distinguishing families, structural submodularity, profiles, `SepIso`, and separation-closed
    sub-carriers `SepSub`.
  - `PaperLib.Combinatorics.SeparationSystem.Fish`: relative direction predicates
    (`PointsTowards`, `PointsAway`), regular tree sets (`IsRegularTreeSet`), submodular sublevel
    systems (via `TauCeti.IsSubmodular`), relative bounds duality, the abstract fish lemma (Lemma 5:
    `Separation.AreCrossing.isNested_of_isLUB`, `Separation.AreCrossing.isNested_of_isGLB`,
    `Separation.fish_lub`, `Separation.fish_glb`), and sharpness counterexample
    (`fishSharpnessSet`).
  - `PaperLib.Combinatorics.SeparationSystem.GraphSeparation`: vertex separations
    `SimpleGraph.OrientedSep` (built on `SimpleGraph.IsSeparation` and
    `TSepLe`/`sepSup`/`sepInf`/`sepMap`), separator order, modular order identity, bounded-order
    structural submodularity, Robertson–Seymour graph $k$-tangles (`SimpleGraph.IsTangle` and
    `IsTangle.isProfileOn_orientedSep`), and clique tangles (`SimpleGraph.cliqueTangle`).
- **Paper-specific modules (`Papers/arxiv_2009_02091/`)**:
  - `PSubmodularity.lean` (Sections 2–3, Lemma 4): $\mathcal{P}$-joins, $\mathcal{P}$-meets,
    $\mathcal{P}$-submodularity, isomorphism invariance, restriction of orientations
    `restrictOrientations`, and reduction of structural submodularity of profiles to
    $\mathcal{P}$-submodularity.
  - `Exclusivity.lean` (Section 4): $P$-exclusivity (`IsPExclusive`), upward persistence, maximal
    exclusive sets $M_P$ (`maxExclusiveSet`), pairwise nestedness between distinct $M_P, M_{P'}$
    (Lemma 7), pairwise crossing within $M_P$, and the reduced system (`nestedWithMaxExclusive`,
    `nonExclusiveOrientations`, `reducedOrientations`) with `SepIso` transport.
  - `ExclusiveInfimum.lean` (Section 4, Lemma 6 and Lemma 8): non-emptiness of $M_P$ for finite
    $\mathcal{P}$-submodular systems and canonical infima `repSep` ($\vec{s}_P = \inf M_P$)
    preserving nestedness and `SepIso`.
  - `Restriction.lean` (Section 4, Lemma 9): $\mathcal{P}'$-submodularity and distinguishing
    property of the restricted system, injectivity of restriction on `nonExclusiveOrientations`,
    and strict inductive cardinality decrease.
  - `CanonicalTree.lean` (Section 1 & Section 4, Theorem 3, Theorem 2, finite Theorem 1):
    inductive canonical tree-of-tangles construction (`canonicalNestedSet`, `canonicalNestedSetOn`),
    `SepIso` equivariance across arbitrary universes, and joint non-vacuity verification on
    `SimpleGraph.IsTangle` $2$-tangles (`bowtiePairTangle1`, `bowtiePairTangle2`) of a $7$-vertex
    bowtie graph with a non-trivial wing-swapping automorphism.
  - `UltrafilterCounterexample.lean` and `ShiftCounterexample.lean` (Section 1 finiteness
    discrepancy): disproofs of unguarded infinite versions of Theorem 1 (via the
    $2^{\mathfrak{c}}$ ultrafilter profiles on $\mathcal{P}(\mathbb{N})$) and Theorem 2 /
    Theorem 3 (via a shift-invariant separation system on $\mathbb{Z} \oplus \mathrm{Bool}$).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2009_02091/PSubmodularity.lean` | $\mathcal{P}$-submodularity and Lemma 4 |
| `Papers/arxiv_2009_02091/Exclusivity.lean` | Exclusivity, $M_P$, Lemma 7, and reduction carriers |
| `Papers/arxiv_2009_02091/ExclusiveInfimum.lean` | Lemma 6 and Lemma 8 |
| `Papers/arxiv_2009_02091/Restriction.lean` | Lemma 9 and inductive cardinality decrease |
| `Papers/arxiv_2009_02091/CanonicalTree.lean` | Theorem 3, Theorem 2, finite Theorem 1, and bowtie $2$-tangles witness |
| `Papers/arxiv_2009_02091/UltrafilterCounterexample.lean` | Infinite counterexample to unguarded Theorem 1 |
| `Papers/arxiv_2009_02091/ShiftCounterexample.lean` | Infinite counterexample to unguarded Theorem 2 and Theorem 3 |
| `## Formalization Notes` | Source discrepancies and amended theorem summary |

## Verification

- All modules compile and pass lint under `lake build --no-ansi -q Papers_arxiv_2009_02091`
  and `lake exe runLinter --no-build Papers.arxiv_2009_02091.CanonicalTree` (covering all
  transitive `Papers.arxiv_2009_02091` and `PaperLib.Combinatorics.SeparationSystem` dependencies,
  plus `UltrafilterCounterexample` and `ShiftCounterexample`).
- All declarations depend solely on the standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), verified via `lake exe axioms --module`.
- Detailed source discrepancies and amended theorem statements are documented in
  `## Formalization Notes`.
