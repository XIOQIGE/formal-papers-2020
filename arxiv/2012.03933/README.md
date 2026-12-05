# An Exceptional Combinatorial Sequence and Standard Model Particles (`arXiv:2012.03933v1`)

Lean 4 formalization of Benjamin Nasmith, *An Exceptional Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records three repairable statement discrepancies identified when formalizing Benjamin Nasmith, *An Exceptional Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933v1`). In each case, both a counterexample to the literal unguarded phrasing and the sharp amended theorem used by the paper's downstream arguments are proved under standard Lean axioms in `namespace Papers.arxiv_2012_03933`.

### 1. Theorem 2.2 (`main.tex:116–118`, `arXiv:2012.03933v1`): Single-Line `A₁` Base Case

- **Source phrasing (`main.tex:116–118`)**: Theorem 2.2 states that if `L` is an indecomposable star-closed line system of type `(0, 1/2)`, then `L` contains a `3`-line star `S ⊆ L`, its star-decomposition part `A` represents one of the five graph families (a)–(e), and `L` is isometric to a root line system in `{Aₙ (n ≥ 2), Dₙ (n ≥ 4), E₆, E₇, E₈}`.
- **Counterexample**: A single line `L = {l}` in `ℝ¹` (the `A₁` root line system, `|L| = 1`) is non-empty, indecomposable, and vacuously star-closed (as no two distinct lines in `L` meet at `60°`), yet contains no `3`-line star `S ⊆ L`.
  - Formalized in `Papers.arxiv_2012_03933.lineSystem_a1_no_star` (`StarDecompositions.lean`).
- **Formalized statement**: Requiring `2 ≤ L.card` guarantees existence of a `3`-line star `S ⊆ L` and restricts `L` to `{Aₙ (n ≥ 2), Dₙ (n ≥ 4), E₆, E₇, E₈}`, while unrestricted non-empty indecomposable star-closed line systems are classified up to isometry by `{Aₙ (n ≥ 1), Dₙ (n ≥ 4), E₆, E₇, E₈}`.
  - Formalized in `Papers.arxiv_2012_03933.exists_star_of_isIndecomposable_of_one_lt_card` and `Papers.arxiv_2012_03933.theorem2_2_starclosed_classification` (`LineSystemClassification.lean`).

### 2. Section 3 (`main.tex:155–166`, `arXiv:2012.03933v1`): Negation Symmetry of Root `3`-Gradings

- **Source phrasing (`main.tex:155–164`)**: A `3`-grading `(Φ_{-1}, Φ_0, Φ_1)` of a root system `Φ` is introduced via four display equations (`Φ = Φ_{-1} ⊔ Φ_0 ⊔ Φ_1`, `(Φ_i + Φ_j) ∩ Φ ⊆ Φ_{i+j}` with `Φ_k = ∅` outside `{-1, 0, 1}`, and `Φ_0 = (Φ_1 - Φ_1) ∩ Φ`), followed in prose (`main.tex:166`) by noting that viewing a `3`-grading as a root-lattice homomorphism into `ℤ` yields `Φ_{-1} = -Φ_1`.
- **Counterexample**: Without explicit negation symmetry `Φ_{-1} = -Φ_1` (or a lattice homomorphism into `ℤ`), the asymmetric partition `(∅, ∅, Φ)` on `A₁` (`Φ = {±α}`) satisfies all four display equations in `main.tex:155–164` while violating `Φ_{-1} = -Φ_1`.
  - Formalized in `Papers.arxiv_2012_03933.threeGrading_a1_asymmetric_without_symmetry` (`ThreeGradings.lean`).
- **Amended definition and theorem**: Including `symm : ∀ i, i ∈ Φneg ↔ P.reflectionPerm i i ∈ Φpos` in `Papers.arxiv_2012_03933.IsThreeGrading` (`ThreeGradings.lean`) matches the root-lattice homomorphism characterization (`main.tex:166`) and yields the exact correspondence with minuscule coweights (`Papers.arxiv_2012_03933.exists_minusculeCoweight_of_isThreeGrading` in `ThreeGradings.lean`).

### 3. Sections 3 & 5 (`main.tex:151–152, 242, 384–386`, `arXiv:2012.03933v1`): Graph Representation Condition on Binary Decompositions

- **Source phrasing (`main.tex:151–152, 242, 384–386`)**: `main.tex:151–152` defines a binary decomposition of a star-closed line system `L` as a partition `L = L₀ ⊔ L₁` with `L₀` star-closed, `L₁` star-free, and `starClosure L₁ = L`, and states (`main.tex:242, 384–386`) that binary decompositions biject with nontrivial `3`-gradings (so `E₈` has no binary decomposition) and admit non-negative inner product representatives (`RepresentsGraph L₁ (nonOrthGraph L₁)`).
- **Counterexamples**:
  1. In `E₈`, partitioning the `120` root lines into `L₀` (`56` `D₈` coordinate lines, star-closed) and `L₁` (`64` half-spinor lines, star-free, with `starClosure L₁ = L`) satisfies the bare conditions of `IsBinaryDecomp`, even though `E₈` admits no nontrivial `3`-grading.
     - Formalized in `Papers.arxiv_2012_03933.e8_binary_decomp_counterexample` (`BinaryDecompCounterexamples.lean`).
  2. In `D₄`, partitioning the `12` root lines into `L₀` (`4` pairwise orthogonal lines, vacuously star-closed) and `L₁` (the remaining `8` lines, star-free, with `starClosure L₁ = L`) satisfies `IsBinaryDecomp`, yet `L₁` admits no unit representatives with non-negative pairwise inner products (`¬ RepresentsGraph L₁ (nonOrthGraph L₁)`).
     - Formalized in `Papers.arxiv_2012_03933.d4_binary_decomp_no_nonneg_counterexample` (`BinaryDecompCounterexamples.lean`).
- **Formalized statement**: Requiring `RepresentsGraph L₁ (nonOrthGraph L₁)` (`main.tex:385`, i.e., `L₁` admits unit representatives with non-negative pairwise inner products) gives an exact bijection between binary decompositions `(L₀, L₁)` of any simply-laced root line system and nontrivial `3`-gradings `{±Φ₁}` modulo sign, excluding `E₈` and ensuring vertex transitivity of every binary decomposition graph.
  - Formalized in `Papers.arxiv_2012_03933.binaryDecomp_iff_exists_isThreeGrading` and `Papers.arxiv_2012_03933.existsUnique_isThreeGrading_of_isBinaryDecomp_of_representsGraph` (`RootLineSystems.lean`), `Papers.arxiv_2012_03933.not_exists_threeGrading_of_E8_F4_G2` (`ThreeGradingClassification.lean`), and `Papers.arxiv_2012_03933.isVertexTransitive_nonOrthGraph_of_isBinaryDecomp` (`RootBinaryDecompGraphs.lean`).

## Source & Attribution

- **Title**: *An Exceptional Combinatorial Sequence and Standard Model Particles*
- **Author(s)**: Benjamin Nasmith
- **Copyright**: Copyright © 2020 Benjamin Nasmith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03933 (`arXiv:2012.03933v1`, `arXiv:2012.03933`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, lemmas, theorems, figures, and remarks of `arXiv:2012.03933v1` (Sections 1–7, Figures 1–4) are formalized in `namespace Papers.arxiv_2012_03933` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three repairable statement discrepancies in Sections 2, 3, and 5 are documented in `## Formalization Notes` alongside public counterexample theorems and sharp amended theorems preserving all downstream results.

### Main Formalized Results

1. **Equiangular lines, star-closed line systems, and generalized quadrangles (Section 2)**:
   - Absolute (Gerzon) bound `|S| ≤ d(d+1)/2` for equiangular lines in `ℝ^d` (`card_le_gerzon_of_isEquiangular`), realized by the `3`-line planar star (`hexagonLines`), `6`-line icosahedron axes in `ℝ³` (`icosahedronLines_hits_gerzon`), and `28` minuscule coweight lines of `E₇` in `ℝ⁷` (`e7EquiangularLines_hits_gerzon`), with uniqueness of the `(7, 28)` configuration up to orthogonal equivalence (`equiangular_28_in_dim7_unique`).
   - Line systems of type `(0, 1/2)`, `3`-line stars, star-closure via even norm-`2` root lattices, star-orthogonality (`star_orthogonality_one_or_three`, Lemma 2.1), star-decomposition `A, B, C, D` and Properties 1–4 (`LineSystems.lean`, `StarDecompositions.lean`).
   - Generalized quadrangle incidence characterization (`bipartiteIncidenceGraph`, `GeneralizedQuadrangles.lean`), canonical strongly regular graph models `K_{n-2}`, `CP(n-3) ⊔ K₁`, `srg(9, 4, 1, 2)` (`GQ(2, 1)`), `srg(15, 8, 4, 4)` (`GQ(2, 2)` with `S₆` automorphism group `symplecticW2AutEquivPerm6` and embedded `GQ(2, 1)` subquadrangle), and `srg(27, 16, 10, 8)` (`GQ(2, 4)`, Schläfli complement), uniqueness of those SRG parameter sets, classification of star-closed line systems up to isometry (`theorem2_2_starclosed_classification`), and exclusion of `Bₙ`, `Cₙ`, `F₄`, `G₂` (`NonSimplyLacedLattices.lean`).

2. **Root `3`-gradings, binary decompositions, grading mesh, and the exceptional sequence (Sections 3–4)**:
   - Exact highest-root marks (`affineMarks_eq_dynkinHighestRootMark`) and cominuscule node classification across all finite irreducible crystallographic types (`HighestRootMarks.lean`, Figure 1).
   - Equivalence of nontrivial `3`-gradings with minuscule coweights (`exists_minusculeCoweight_of_isThreeGrading`) and with graph-representing binary decompositions (`binaryDecomp_iff_exists_isThreeGrading`), vertex transitivity and explicit graph identification (`rookGraph`, `cocktailPartyGraph`, `triangularGraph`, `clebschComplGraph`, `schlafliGraphᶜ`) for every simply-laced `3`-grading (`nonOrthGraph_threeGrading_classification`).
   - Classification of all edges of the binary-decomposition mesh (`binaryDecompStep_classification`, Figure 2), uniqueness of the `4`-step exceptional chain `E₇ →²⁷ E₆ →¹⁶ D₅ →¹⁰ A₄ →⁶ A₁ × A₂` (`theorem4_1_exceptional_sequence_unique`), local-subgraph chain `Schläfliᶜ → Clebschᶜ → T(5) → K₂ □ K₃ → K₁ ⊔ K₂` (`E7LocalSubgraphChain.lean`), and `4`-element acute minuscule coweight realization (`AcuteMinusculeCoweights.lean`, Remark 4.2).

3. **Complex Lie algebra `3`-gradings and Standard Model particle structure in `e₇` (Sections 5–6)**:
   - Complex simple Lie algebra dimensions and classical isomorphisms (`LieAlgebras.lean`, Figure 3), cominuscule `3`-gradings `𝔤 = 𝔤(-1) ⊕ 𝔤(0) ⊕ 𝔤(1)` with abelian `𝔤(±1)` and Levi splitting `𝔤(0) ≃ₗ⁅ℂ⁆ ℂ × [𝔤(0), 𝔤(0)]` (`LieThreeGradings.lean`), and `sl₅(0) ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃` (`Sl5StandardModelGrading.lean`).
   - Nested subalgebras `[g_SM, g_SM] ≤ g_SM ≤ sl₅ ≤ so₁₀ ≤ e₆ ≤ e₇`, pairwise Killing-orthogonal Cartan basis `(W₀, λ₃, λ₈, B, ρ₃, ρ₈, H)` with Killing norms `(18, 72, 72, 120, 72, 72, 30)`, uniqueness of the hypercharge line `B`, and `5`-, `13`-, and `7`-gradings of `2 W₀`, `3 B`, and `3 H` (`E7NestedSubalgebras.lean`, `StandardModelOperators.lean`).
   - Centralizer isomorphisms `smInE7 ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃`, `C_{e₇}(g_SM) ≃ₗ⁅ℂ⁆ ℂ × ℂ × sl₃` (`dim = 10`), and `C_{e₇}([g_SM, g_SM]) ≃ₗ⁅ℂ⁆ ℂ × sl₄` (`dim = 16`) (`StandardModelCentralizers.lean`).
   - Weak isospin `W±` and `sl₂` span, `6` gluon roots and colour `A₂` star-decomposition (`6 + 6 × 15 + 30 = 126`), `B = ±5/3` characterization on `A₄ \ (A₁ × A₂)`, Figure 4 fermion nomenclature and Remark 6.1 antiparticle pairing, right-handed neutrino characterization (`StandardModelParticles.lean`), the three `30`-root generations (`15` particles + `15` anti-particles each), operator `H` eigenvalue trimming (`104 = 8 + 6 + 90`), and Remark 6.2 (`srg(15, 8, 4, 4)`, `15` `GQ(2, 2)` particle triads, `6` lepton-free zero-charge-sum `GQ(2, 1)` triads on `9` quark species, and the root inner-product sign dichotomy) (`StandardModelGenerations.lean`).

## Module Map

| Module | Contents |
|---|---|
| `ProjectiveLines.lean` | Real projective line cosines, orthogonality, Gerzon's bound, `3`-line planar star |
| `LineSystems.lean` | Line systems of type `(0, 1/2)`, stars, star-closure via root lattices, Lemma 2.1 |
| `StarDecompositions.lean` | `starDecompA/B/C/D`, Properties 1–4, `RepresentsGraph`, single-line `A₁` counterexample |
| `GeneralizedQuadrangles.lean` | `GQ(s, t)` bipartite incidence graph (diameter `4`, girth `8`) and SRG correspondence |
| `StronglyRegularModels.lean` | Canonical models `K_m`, `CP(m) ⊔ K₁`, `grid3x3Graph`, `srg15Graph` (`W(2)`), `schlafliGraph` |
| `SymplecticQuadrangleAut.lean` | `S₆` automorphism group isomorphisms for `srg15Graph`, `W(2)` collinearity, and `GQ(2, 2)` |
| `StronglyRegularUniqueness.lean` | Uniqueness up to isomorphism of `srg(9, 4, 1, 2)` and `srg(15, 8, 4, 4)` |
| `SchlafliUniqueness.lean` | Uniqueness up to isomorphism of `srg(27, 10, 1, 5)` and `srg(27, 16, 10, 8)` |
| `WeakGQClassification.lean` | Classification of connected weak-GQ triad graphs into the five Theorem 2.2(a)–(e) families |
| `LineSystemIsometry.lean` | Gram-matrix isometry extension and canonical `Aₙ`, `Dₙ`, `E₈` Euclidean line systems |
| `LineSystemClassification.lean` | Classification of indecomposable star-closed line systems (Theorem 2.2) |
| `NonSimplyLacedLattices.lean` | Norm-`2` sublattices and line-system decomposition of `Bₙ`, `Cₙ`, `F₄`, `G₂` (Remark 2.3) |
| `HighestRootMarks.lean` | Exact highest-root marks and cominuscule nodes across `A–G` (Figure 1) |
| `ThreeGradings.lean` | Root `3`-gradings, `A₁` symmetry counterexample, minuscule coweights, `0`-grade Levi base |
| `ThreeGradingClassification.lean` | Classification of `3`-gradings via cominuscule nodes and `E₈, F₄, G₂` exclusion |
| `RootLineSystems.lean` | Cholesky Euclidean root lines and bijection between `3`-gradings and binary decompositions |
| `BinaryDecompCounterexamples.lean` | `E₈` (`56 + 64`) and `D₄` (`4 + 8`) counterexamples without `RepresentsGraph` |
| `BinaryDecompGraphs.lean` | `localSubgraph`, `rookGraph`, `cocktailPartyGraph`, `triangularGraph`, `clebschComplGraph` |
| `E7LocalSubgraphChain.lean` | Local-subgraph descent `Schläfliᶜ → Clebschᶜ → T(5) → K₂ □ K₃ → K₁ ⊔ K₂` in `E₇` |
| `RootBinaryDecompGraphs.lean` | Graph classification and vertex transitivity for all simply-laced `3`-gradings |
| `GradingMesh.lean` | Directed mesh of simply-laced `3`-grading arrows and edge classification (Figure 2) |
| `GradingMeshSteps.lean` | Explicit `BinaryDecompStep` witnesses (`mkStepA`, `mkStepAProd`, `mkStepDQuad`, `mkStepDAlt`, `mkStepE6`, `mkStepE7`) |
| `ExceptionalSequence.lean` | Uniqueness of the exceptional sequence `E₇ →²⁷ E₆ →¹⁶ D₅ →¹⁰ A₄ →⁶ A₁ × A₂` |
| `Equiangular28Uniqueness.lean` | Icosahedron lines, `28` `E₇` minuscule lines in `ℝ⁷`, and two-graph uniqueness |
| `AcuteMinusculeCoweights.lean` | Four acute `E₇` minuscule coweights and orthogonal root/line chains (Remark 4.2) |
| `LieAlgebras.lean` | Complex simple Lie algebras via Chevalley bases and Figure 3 classical isomorphisms |
| `LieThreeGradings.lean` | Cominuscule Lie `3`-gradings, abelian `𝔤(±1)` pieces, and Levi splitting `𝔤(0) ≃ ℂ × [𝔤(0), 𝔤(0)]` |
| `Sl5StandardModelGrading.lean` | `sl₅` `3`-grading at node `2` and `sl₅(0) ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃` |
| `E7NestedSubalgebras.lean` | Nested Lie subalgebra sequence `[g_SM, g_SM] ≤ g_SM ≤ sl₅ ≤ so₁₀ ≤ e₆ ≤ e₇` |
| `StandardModelOperators.lean` | Killing form on `𝔥 ⊂ e₇` and orthogonal operators `(W₀, λ₃, λ₈, B, ρ₃, ρ₈, H)` |
| `StandardModelCentralizers.lean` | `g_SM ≃ ℂ × sl₂ × sl₃`, `C_{e₇}(g_SM) ≃ ℂ² × sl₃`, and `C_{e₇}([g_SM, g_SM]) ≃ ℂ × sl₄` |
| `StandardModelParticles.lean` | `W±`, gluons, colour star-decomposition, `B = ±5/3`, Figure 4 nomenclature, and `ν_R` |
| `StandardModelGenerations.lean` | Three `(ρ₃, √3 ρ₈)` generations, `H`-trimming, `GQ(2, 1) ↪ GQ(2, 2)`, and inner-product signs |
