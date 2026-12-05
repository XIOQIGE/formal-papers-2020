# Germs in a Poset (`arXiv:2012.05171v1`)

Lean 4 formalization of Serge Bouc, *"Germs in a poset"* (`arXiv:2012.05171v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Germs in a poset*
- **Author(s)**: Serge Bouc
- **Copyright**: Copyright © 2020 Serge Bouc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05171 (`arXiv:2012.05171v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, concrete poset/lattice examples, and Hasse diagrams across Sections 2–5 of `arXiv:2012.05171v1`. Section 1 is expository introduction summarizing background motivation from correspondence functors (where the displayed dimension formula belongs to cited prior work `[5]` rather than being proved in this paper).

## Section-to-Module Mapping

| Paper Section | Content Summary | Lean Module(s) |
|:--- |:--- |:--- |
| Top-level umbrella | Re-exports all formalized modules | [`Papers.arxiv_2012_05171`](Papers/arxiv_2012_05171/) |
| Section 2 (`Germs in a poset`, Def 2.1 – Lem 2.8) | Germ pairs, germs, unique cogerms, self-cogerm criterion, order-dual cogerm involution and bijection $\mathrm{Grm}(U) \simeq \mathrm{Grm}(U^{\mathrm{op}})$, separation inequalities, lower cones, detection, and germ extensions | [`Papers.arxiv_2012_05171.Basic`](Papers/arxiv_2012_05171/Basic.lean) |
| Section 2 (`Germs in a poset`, Thm 2.9, Thm 2.15 – Cor 2.16, Rem 2.18) | Meet representation of lower cones in `LowerSet U`, exclusive lower-set dichotomy in finite germ extensions, converse characterization, and intermediate full subposets | [`Papers.arxiv_2012_05171.Extensions`](Papers/arxiv_2012_05171/Extensions.lean) |
| Section 2 (`Germs in a poset`, Def 2.17, Thm 2.19 – Prop 2.20) | Germ closure $G(U) = \Lambda(U) \sqcup \widehat{G}(U)$, bounded lattice operations, canonical embedding $U \hookrightarrow G(U)$, and universal property | [`Papers.arxiv_2012_05171.GermClosure`](Papers/arxiv_2012_05171/GermClosure.lean) |
| Section 2 (`Germs in a poset`, Thm 2.21, Cor 2.28) | Hereditary germ behavior in extensions, lattice reconstruction $T \simeq G(T \setminus \mathrm{Grm}(T))$, complement characterization $\underline{U} = G(U) \setminus \mathrm{Grm}(G(U))$, isomorphism invariance, and $\mathrm{Aut}(G(U)) \simeq \mathrm{Aut}(U)$ | [`Papers.arxiv_2012_05171.Reconstruction`](Papers/arxiv_2012_05171/Reconstruction.lean) |
| Section 3 (`Germ extensible subsets of a lattice`, Def 3.1 – Thm 3.4) | Canonical join map $\nu_U : G(U) \to T$, characterization of germ extensibility, inverse order isomorphism $G(U) \simeq \overline{G}(U)$, canonical germ extensible base, and interval partition $\mathcal{P}(T) = \bigsqcup_U [U, \overline{G}(U)]$ | [`Papers.arxiv_2012_05171.Extensible`](Papers/arxiv_2012_05171/Extensible.lean) |
| Section 4 (`Germs and lattices`, Paragraph 4.1) | Join-irreducible subset $E = \mathrm{Irr}(T)$, meet-closure $\Lambda E$, step operators $r$ and $\sigma$, stabilization limits $r^\infty$ and $\sigma^\infty$, disjoint decompositions of $G_T$, and germ extensibility of $E$ | [`Papers.arxiv_2012_05171.JoinIrreducible`](Papers/arxiv_2012_05171/JoinIrreducible.lean) |
| Section 4 (`Germs and lattices`, Thm 4.2 & Paragraph 4.3) | Equality $\overline{G}(\mathrm{Irr}(T)) = G_T$, mutually inverse order isomorphisms $\alpha$ and $\nu$, and coincidence $G(U) = G_{I_\downarrow(U)}$ in `LowerSet U` | [`Papers.arxiv_2012_05171.LatticeGerms`](Papers/arxiv_2012_05171/LatticeGerms.lean) |
| Section 5 (`Examples`, Paragraphs 5.1–5.3) | Empty subset, finite nonempty chains, and finite discrete posets of cardinality at least two | [`Papers.arxiv_2012_05171.PosetExamples`](Papers/arxiv_2012_05171/PosetExamples.lean) |
| Section 5 (`Examples`, Paragraphs 5.4–5.6) | Three-element V-posets, three-element $\Lambda$-posets, and dual isomorphism $G(U^{\mathrm{op}}) \simeq G(U)^{\mathrm{op}}$ | [`Papers.arxiv_2012_05171.DualExamples`](Papers/arxiv_2012_05171/DualExamples.lean) |
| Section 5 (`Examples`, Paragraphs 5.7 & 5.9) | Four-element fence poset with $\mathrm{Irr}(G(U)) \not\simeq U$ (with Hasse diagram cover relations) and partition uniqueness of $T \setminus \mathrm{Grm}(T)$ | [`Papers.arxiv_2012_05171.FenceExample`](Papers/arxiv_2012_05171/FenceExample.lean) |
| Section 5 (`Examples`, Paragraph 5.8) | Twelve-element bounded lattice with three germs, seven join-irreducibles $U$, ten-element germ closure $G(U) \simeq G_T$, and Hasse diagram cover relations | [`Papers.arxiv_2012_05171.LatticeExample`](Papers/arxiv_2012_05171/LatticeExample.lean) |
| Formalization notes | Formalization notes report | `## Formalization Notes` |
