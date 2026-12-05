# A Characterization Result for Non-Distributive Logics

Lean 4 formalization of Chrysafis Hartonas, *A Characterization Result for Non-Distributive Logics*
(`arXiv:2001.00232`, 2021-10-14 revision; *Logics* 2024).

## Formalization Notes

### 1. Atomic Harmony in Model Bisimulations (`main.tex`, lines 645–651, `arXiv:2001.00232`, 2021-10-14 revision)

- **Source location**: `main.tex`, lines 645–651 (Section
  5.1, unnumbered definition immediately preceding Proposition 5.2 on lines
  653–656), in `arXiv:2001.00232` (2021-10-14 revision).
- **Statement in source**: Clauses 2 and 3 of the definition of a bisimulation `~` between sorted
  models `M = (F, V)` and `M' = (F', V')` state:
  - "for any propositional variable `P_i` of the first sort, if `a ∈ V(P_i)` and `a ~ a'`, then
    `a' ∈ V'(P_i)`", and
  - "for any propositional variable `Q_i` of the second sort, if `b ∈ V(Q_i)` and `b ~ b'`, then
    `b' ∈ V'(Q_i)`",
  where clause 1 (`F ~ F'`) requires `~` to be a frame bisimulation (so both `~` and `~⁻¹` are
  frame simulations, which need not make `~` symmetric on a single model or invertible as a model
  simulation).
- **Note**: Because sorted modal syntax `L_τ` includes classical negation `¬` on both sorts
  (Section 3.1, lines 303–305; Table 2, lines 317–324; Table 4, lines 490–505), one-directional
  preservation of atomic valuations does not preserve negated propositional variables `¬P_i` or
  `¬Q_i`. Under the literal one-directional clauses (`IsLiteralOneWayModelBisimulation`), Proposition
  5.2 (`main.tex`, lines 653–656: `M ⊨ α(u)[u := a]` iff `M' ⊨ α(u)[u := a']`) fails already for
  `α = P_0` (going right-to-left) and `α = ¬P_0` (going left-to-right).
- **Lean counterexample**: `Papers.arxiv_2001_00232.counterexample_literal_oneWay_bisimulation_not_modal_invariant`
  in `Bisimulation.lean` constructs two sorted models `M, M'` over the same
  nontrivial polarity frame (`A = B = Bool`, `I` equality) with the identity frame bisimulation
  `R s x x' := (x = x')`, `V(P_i) = V(Q_i) = ∅` in `M`, and `V'(P_i) = V'(Q_i) = Set.univ` in `M'`,
  satisfying all three literal clauses of `IsLiteralOneWayModelBisimulation M M' R` while
  `M, true ⊭ P_0` and `M', true ⊨ P_0` (and conversely `M, true ⊨ ¬P_0` while `M', true ⊭ ¬P_0`).
- **Formalized statement**: `Papers.arxiv_2001_00232.IsModelBisimulation` states standard
  bidirectional atomic harmony (`a ∈ V(P_i) ↔ a' ∈ V'(P_i)` when `a ~ a'`, and
  `b ∈ V(Q_i) ↔ b' ∈ V'(Q_i)` when `b ~ b'`), matching standard modal bisimulation
  (Blackburn, de Rijke, and Venema, 2001) and making Proposition 5.2
  (`modal_invariant_of_bisimulation`), Proposition 5.3 (`modalEquiv_ultrapower_isBisimulation`),
  Theorem 5.5 (`sorted_van_benthem`), and Theorem 5.7 (`van_benthem_characterization`) hold in full
  generality.

### 2. Syntactic Formulations of First-Order Stability (`main.tex`, lines 174 and 714–716, `arXiv:2001.00232`, 2021-10-14 revision)

- **Equivalence of the two syntactic forms (`Definition 5.6` vs. Section 1)**: Section 1 (line 174)
  writes first-order stability of `Φ(u)` via `∀^∂ v (I(u, v) → ∃^1 z (I(z, v) ∧ Φ(z)))`
  (`stabilizeFormula`), whereas Definition 5.6 in Section 5.2 (lines 714–716) writes the prenex form
  `∀^∂ v ∃^1 z (I(u, v) → I(z, v) ∧ Φ(z))` (`stabilizeFormulaPrenex`). Because every evaluation of
  a unary sort-`1` formula `Φ(u)` at a point `a ∈ A` witnesses that sort `1` is inhabited, the two
  formulas are semantically equivalent on every sorted model
  (`Papers.arxiv_2001_00232.stabilizeFormula_equiv_prenex` and
  `Papers.arxiv_2001_00232.isStableFormula_iff_prenex` in `VanBenthem.lean`).

### 3. Polarity-Side Notation in Example 2.2 (`main.tex`, line 281, `arXiv:2001.00232`, 2021-10-14 revision)

- **Minor macro swap**: In the second part of Example 2.2 (`main.tex`, line 281), the double-dual
  relation for the modal diamond relation `R ⊆ A × A` (with Galois dual relation
  `R' c = (R c)⫣ ⊆ B`) is written `b R'' = ⫣(b R')`; because `b R' := {c ∈ A | b R' c} ⊆ A`, the
  intended polarity side is the right polar `(b R')⫣ ⊆ B`. `SortedFrame.modalDualRelDia` in
  `LatticeExpansions.lean` uses the well-typed right polar `F.rightPolar {c : F.A | ...}`.

## Source & Attribution

- **Title**: *A Characterization Result for Non-Distributive Logics*
- **Author(s)**: Chrysafis Hartonas
- **Copyright**: Copyright © 2020 Chrysafis Hartonas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.00232 (`arXiv:2001.00232`, submitted 2020-01-01, revised 2021-10-14); *Logics* 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, example, proposition, lemma, theorem, and corollary in the compiled
source (`arXiv:2001.00232`, 2021-10-14 revision, Sections 1–5) is formalized inside `namespace Papers.arxiv_2001_00232`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or
unproved hypotheses.

One statement discrepancy in Section 5.1 (`main.tex`, lines 645–651: one-directional atomic
valuation clauses in the definition of model bisimulation) is documented in `## Formalization Notes`
together with a compiling counterexample (`counterexample_literal_oneWay_bisimulation_not_modal_invariant`)
and repaired via standard bidirectional atomic harmony (`IsModelBisimulation`).

## Mathematical Overview

Normal lattice expansions (bounded lattices equipped with normal tuple operations of arbitrary
distribution types `τ`, without assuming distributivity) are interpreted in the complete lattice of
Galois-stable sets of polarities `(A, B, I)` expanded with sorted accessibility relations. Fixing a
similarity type `τ`:

1. **Polarity and frame semantics (Section 2)**: Polarities induce an adjunction `(◇, ■)` and dual
   adjunction `(◆, □)` whose Galois-closed sets form dual complete lattices. Section-stable frame
   relations lift via Galois closure to completely normal lattice operators (`SortedFrame.closedImageOp_iSup_of_isSectionStable`).
2. **Sorted modal logic and full abstraction (Section 3)**: Each normal lattice expansion formula
   `φ ∈ Λ_τ` translates via a coding permutation `π : Equiv.Perm ℕ` to a stable sort-`1` modal
   formula `T^•_π(φ)` and a co-stable sort-`∂` modal formula `T^∘_π(φ)` (`properties_of_trans`),
   characterizing `Λ_τ` up to semantic equivalence inside sorted modal logic as the stable
   (`α ≡ ⊞ ◇ α`) and co-stable (`β ≡ □ ◆ β`) fragments (`modal_characterization_one`,
   `modal_characterization_partial`).
3. **Two-sorted first-order model theory and saturation (Section 4)**: Two-sorted relational
   structures admit sort-reduction and compactness (`sorted_compactness`), semantic preservation of
   the standard translation (`realize_stdTrans_iff`), Łoś's theorem and elementary embeddings into
   ultrapowers (`msUltrapower_elementaryEmbedding`), and `ω`-saturated elementary extensions via
   countably incomplete / good ultrafilters (`exists_elementaryEmbedding_isMSOmegaSaturated`).
4. **Sorted bisimulations and van Benthem characterization (Section 5)**: Sorted modal formulas are
   bisimulation invariant (`modal_invariant_of_bisimulation`), modal equivalence on countably
   incomplete ultrapowers is a model bisimulation (`modalEquiv_ultrapower_isBisimulation`),
   bisimulation-invariant unary sorted first-order formulas are entailed by their modal consequences
   (`modalConseq_models_of_bisimulationInvariant`) and hence equivalent to standard translations of
   sorted modal formulas (`sorted_van_benthem`), and unary sort-`1` sorted first-order formulas are
   equivalent to `ST^•_π(φ)` for some permutation `π` and `φ ∈ Λ_τ` if and only if they are both
   bisimulation invariant and stable (`van_benthem_characterization`).

## Module Structure

| Module | Source Sections | Key Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2.1–2.2, 3.1–3.2 (Table 2) | `Sort2`, `DistType`, `SimilarityType`, `NormalLatticeExpansion`, `Polarity`, `SortedFrame`, `SortedModel`, `NLEModel`, `NLEFormula`, `ModalFormula`, `SortedModel.Sat` |
| `LatticeExpansions.lean` | Section 2 (Examples 2.1–2.2, Prop. 2.2, Table 1) | Polarity Galois connections, `SortedFrame.closedImageOp_iSup_of_isSectionStable`, `SortedFrame.toNormalLatticeExpansion`, `NLEModel.interp`, `residuatedLatticeToNLE` |
| `ModalTranslation.lean` | Section 3 (Eq. (4), Table 3, Thm. 3.2, Cor. 3.3, Rem. 3.4) | `Polarity.IsSerial`, `2KB`/`2KDB` axioms, `transBullet`, `transCirc`, `properties_of_trans`, `modal_characterization_one`, `modal_characterization_partial` |
| `FirstOrder.lean` | Sections 4.1–4.2 (Thm. 4.1, Table 4, Prop. 4.2) | `sortedLang`, `SortedModel.toMSStructure`, `sorted_compactness`, `stdTrans`, `realize_stdTrans_iff`, `modalSemEquiv_iff_stdTrans_formulaEquiv` |
| `Ultraproducts.lean` | Sections 4.3–4.4 (Def. 4.3, Cors. 4.4–4.5, Def. 4.6, Thm. 4.7) | `SortedFrame.ultraproduct`, `SortedModel.ultrapower`, `msUltrapower_elementaryEmbedding`, `msUltrapower_realize_formula_const_iff`, `IsMSOmegaSaturated`, `exists_elementaryEmbedding_isMSOmegaSaturated` |
| `Bisimulation.lean` | Section 5.1 (Def. 5.1, Props. 5.2–5.3, Lemma 5.4) | `IsSortedSimulation`, `IsFrameBisimulation`, `IsModelBisimulation`, `counterexample_literal_oneWay_bisimulation_not_modal_invariant`, `modal_invariant_of_bisimulation`, `modalEquiv_ultrapower_isBisimulation`, `modalConseq_models_of_bisimulationInvariant` |
| `VanBenthem.lean` | Section 1 & Section 5.2 (Thm. 5.5, Def. 5.6, Thm. 5.7) | `sorted_van_benthem`, `stabilizeFormula`, `stabilizeFormulaPrenex`, `stabilizeFormula_equiv_prenex`, `IsStableFormula`, `van_benthem_characterization`, non-vacuity and sharpness witnesses |
