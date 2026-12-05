module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Papers.arxiv_2012_13039.EquivalenceConstructions

import Mathlib.Data.Finset.Powerset

/-!
# Lotka–Volterra Representation and Bisubstrate Reaction Comparisons

This module formalizes the Lotka–Volterra predator–prey simplicial representation and the
enzyme-catalysed bisubstrate reaction comparisons from `arXiv:2012.13039` under standard Lean
axioms:

1. **Lotka–Volterra predator–prey model** (`subsec:Representations`, `eq:LV`, `fig:Fig1`,
   `tab:LV`):
   - `lvTableRaw` encodes the literal Boolean entries of `tab:LV` and `lvTableRaw_not_symm`
     certifies its two missing symmetric entries on the `Predation` row;
   - `lvGraph` and its Whitney clique complex `lvComplex` formalize the symmetric conceptual
     representation, proving that its maximal faces are precisely the three `3`-simplices from
     `fig:Fig1` (`isMaximalFace_lvComplex_iff`) and computing its exact `f`-vector
     `(7, 14, 11, 3)` (`faceCount_lvComplex`) and Euler characteristic `1`
     (`eulerChar_lvComplex`).
2. **Enzyme-catalysed bisubstrate reaction mechanisms** (`subsec:Bisubstrate`, `fig:Fig2`):
   - the vertex-split obstruction (`bisubstrate_multivalued_split_obstruction`,
     `not_simplicialMultivaluedMap_ordered_to_pingPong`,
     `not_vertexSplit_then_sub_ordered_to_pingPong`), concrete ordered sequential and ping-pong
     complexes (`orderedBisubstrateComplex`, `pingPongBisubstrateComplex`,
     `ordered_pingPong_concrete_obstruction`), and global inequivalence under invertible
     admissible operations (`not_modelEquivPred_ordered_pingPong`);
   - the four-component random sequential bisubstrate complex (`randFourCopyComplex`), its
     four connected components with no isolated vertices (`randConnectedComponentsEquiv`,
     `natCard_connectedComponent_randFourCopyComplex`), the Operation 2 obstruction across
     distinct components (`not_isNonadjacentVertexId_randFourCopyComplex`), and the simultaneous
     component quotient simplicial map (`randComponentProj`, `map_snd_randFourCopyComplex`);
   - the forward Ordered-to-Random admissible operation chain on `Option (Fin 4) × Fin 9`:
     nine reversible admissible vertex substitutions transforming `orderedEmbedComplex` into
     `randCopy0EmbedComplex` (`modelEquivPred_orderedEmbed_randCopy0Embed`), followed by the
     subcomplex inclusion into `randEmbedComplex` (`isInclusionOp_randCopy0Embed_randEmbed`,
     `exists_admissibleOp_chain_ordered_to_rand`).

## Main declarations

- `Papers.arxiv_2012_13039.IsMaximalFace`, `Papers.arxiv_2012_13039.isMaximalFace_def`:
  maximal-face (facet) predicate on simplicial precomplexes.
- `Papers.arxiv_2012_13039.LVComponent`, `Papers.arxiv_2012_13039.lvTableRaw`,
  `Papers.arxiv_2012_13039.lvTableRaw_not_symm`, `Papers.arxiv_2012_13039.lvGraph`,
  `Papers.arxiv_2012_13039.lvComplex`,
  `Papers.arxiv_2012_13039.isMaximalFace_lvComplex_iff`,
  `Papers.arxiv_2012_13039.faceCount_lvComplex`,
  `Papers.arxiv_2012_13039.eulerChar_lvComplex`: Lotka–Volterra literal-table asymmetry
  witness, symmetric conceptual graph, maximal `3`-simplices, face counts, and Euler
  characteristic.
- `Papers.arxiv_2012_13039.bisubstrate_multivalued_split_obstruction`,
  `Papers.arxiv_2012_13039.not_simplicialMultivaluedMap_ordered_to_pingPong`,
  `Papers.arxiv_2012_13039.not_vertexSplit_then_sub_ordered_to_pingPong`,
  `Papers.arxiv_2012_13039.BisubstrateComp`,
  `Papers.arxiv_2012_13039.orderedBisubstrateComplex`,
  `Papers.arxiv_2012_13039.pingPongBisubstrateComplex`,
  `Papers.arxiv_2012_13039.ordered_pingPong_concrete_obstruction`,
  `Papers.arxiv_2012_13039.bisubstrateIntermediates`,
  `Papers.arxiv_2012_13039.bisubstrateEquivConcept`,
  `Papers.arxiv_2012_13039.not_modelEquivPred_ordered_pingPong`: Ordered vs. Ping-Pong
  vertex-split obstruction and global `modelEquivPred` inequivalence.
- `Papers.arxiv_2012_13039.orderedPathComplex`,
  `Papers.arxiv_2012_13039.randFourCopyComplex`,
  `Papers.arxiv_2012_13039.randConnectedComponentsEquiv`,
  `Papers.arxiv_2012_13039.natCard_connectedComponent_randFourCopyComplex`,
  `Papers.arxiv_2012_13039.not_isNonadjacentVertexId_randFourCopyComplex`,
  `Papers.arxiv_2012_13039.randComponentProj`,
  `Papers.arxiv_2012_13039.map_snd_randFourCopyComplex`: 4-component random bisubstrate
  complex, Operation 2 obstruction across components, and simultaneous quotient simplicial map.
- `Papers.arxiv_2012_13039.orderedEmbedComplex`,
  `Papers.arxiv_2012_13039.randCopy0EmbedComplex`,
  `Papers.arxiv_2012_13039.randEmbedComplex`,
  `Papers.arxiv_2012_13039.bisubstrateCopyConcept`,
  `Papers.arxiv_2012_13039.modelEquivPred_orderedEmbed_randCopy0Embed`,
  `Papers.arxiv_2012_13039.isInclusionOp_randCopy0Embed_randEmbed`,
  `Papers.arxiv_2012_13039.exists_admissibleOp_chain_ordered_to_rand`: forward Ordered to
  Random admissible chain via 9 vertex substitutions followed by inclusion.

## Source correspondence

- , , ,
  (`Main.tex`, lines 229–260):
  `LVComponent`, `lvTableRaw`, `lvTableRaw_not_symm`, `lvGraph`, `lvComplex`,
  `isMaximalFace_lvComplex_iff`, `faceCount_lvComplex`, `eulerChar_lvComplex`.
- ,
  (`Main.tex`, lines 592–614):
  `bisubstrate_multivalued_split_obstruction`,
  `not_simplicialMultivaluedMap_ordered_to_pingPong`,
  `not_vertexSplit_then_sub_ordered_to_pingPong`, `BisubstrateComp`,
  `orderedBisubstrateComplex`, `pingPongBisubstrateComplex`,
  `ordered_pingPong_concrete_obstruction`, `bisubstrateIntermediates`,
  `bisubstrateEquivConcept`, `not_modelEquivPred_ordered_pingPong`, `orderedPathComplex`,
  `randFourCopyComplex`, `randConnectedComponentsEquiv`,
  `natCard_connectedComponent_randFourCopyComplex`,
  `not_isNonadjacentVertexId_randFourCopyComplex`, `randComponentProj`,
  `map_snd_randFourCopyComplex`, `orderedEmbedComplex`, `randCopy0EmbedComplex`,
  `randEmbedComplex`, `bisubstrateCopyConcept`, `modelEquivPred_orderedEmbed_randCopy0Embed`,
  `isInclusionOp_randCopy0Embed_randEmbed`, `exists_admissibleOp_chain_ordered_to_rand`.

## Formalization Notes

- In `tab:LV` (`Main.tex` line 251, `arXiv:2012.13039`), the row for `Predation` omits the two
  symmetric `'Y'` entries in the `Predator` and `Predator growth` columns that appear in the
  `Predator` and `Predator growth` rows (lines 253–254) and are required for
  `{Predator, Predator growth, Predation, Oscillatory population}` to span the `3`-simplex
  stated in `fig:Fig1` (line 236). `lvTableRaw_not_symm` witnesses this asymmetry on the literal
  table, and `lvGraph` uses the symmetrized adjacency relation `lvAdj` matching rows 5–6 and
  `fig:Fig1`.
- In `subsec:Bisubstrate` (`Main.tex` lines 605 and 611, `arXiv:2012.13039`), the random
  sequential bisubstrate complex consists of four disconnected reaction-path components, and
  the text proposes identifying `{E_i}_{i=1}^4`, etc., via nonadjacent-vertex identifications
  (`Operation 2`). Because `IsNonadjacentVertexId` requires identical neighbor sets
  $V_K(u) = V_K(v)$, no single `Operation 2` step can identify non-isolated vertices in distinct
  connected components (`not_isNonadjacentVertexId_randFourCopyComplex`); instead, the
  simultaneous component projection `randComponentProj` (`Prod.snd`) realizes the surjective
  simplicial quotient onto a single reaction-path complex (`map_snd_randFourCopyComplex`).
-/

@[expose] public section

namespace Papers.arxiv_2012_13039

/-! ### Shared finite-face and inclusion–exclusion helpers -/

section Helpers

variable {α : Type*}

/-- A face `σ` of a simplicial precomplex `K` is maximal (a facet) if `σ ∈ K` and no strictly
larger face of `K` contains `σ`. -/
def IsMaximalFace (K : PreAbstractSimplicialComplex α) (σ : Finset α) : Prop :=
  σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ

lemma isMaximalFace_def (K : PreAbstractSimplicialComplex α) (σ : Finset α) :
    IsMaximalFace K σ = (σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ) := rfl

@[simp, grind =] theorem isMaximalFace_iff {K : PreAbstractSimplicialComplex α} {σ : Finset α} :
    IsMaximalFace K σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

private lemma faceCount_eq_card_of_faces_finset {K : PreAbstractSimplicialComplex α}
    {F : Finset (Finset α)} (hF : ∀ σ, σ ∈ K ↔ σ ∈ F) (k : ℕ) :
    K.faceCount k = (F.filter fun σ ↦ σ.card = k + 1).card := by
  have heq : {σ : Finset α | σ ∈ K ∧ σ.card = k + 1} =
      ((F.filter fun σ ↦ σ.card = k + 1) : Set (Finset α)) := by
    ext σ; simp [hF]
  rw [PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset]

private lemma mem_biUnion_powerset_erase_empty [DecidableEq α] {facets : Finset (Finset α)}
    {σ : Finset α} :
    σ ∈ facets.biUnion (fun M ↦ M.powerset.erase ∅) ↔
      σ.Nonempty ∧ ∃ M ∈ facets, σ ⊆ M := by
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨M, hM, hne, hsub⟩ ↦ ⟨hne, M, hM, hsub⟩,
    fun ⟨hne, M, hM, hsub⟩ ↦ ⟨M, hM, hne, hsub⟩⟩

private lemma filter_card_biUnion_powerset_erase_empty [DecidableEq α]
    (facets : Finset (Finset α)) (k : ℕ) :
    ((facets.biUnion fun M ↦ M.powerset.erase ∅).filter fun σ ↦ σ.card = k + 1) =
      facets.biUnion fun M ↦ M.powersetCard (k + 1) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset,
    Finset.mem_powersetCard]
  refine ⟨fun ⟨⟨M, hM, _, hsub⟩, hcard⟩ ↦ ⟨M, hM, hsub, hcard⟩, ?_⟩
  rintro ⟨M, hM, hsub, hcard⟩
  have hpos : 0 < σ.card := by omega
  exact ⟨⟨M, hM, (Finset.card_pos.mp hpos).ne_empty, hsub⟩, hcard⟩

private lemma powersetCard_inter [DecidableEq α] (A B : Finset α) (m : ℕ) :
    A.powersetCard m ∩ B.powersetCard m = (A ∩ B).powersetCard m := by
  ext σ
  simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]
  exact ⟨fun ⟨⟨hA, hm⟩, hB, _⟩ ↦ ⟨⟨hA, hB⟩, hm⟩, fun ⟨⟨hA, hB⟩, hm⟩ ↦ ⟨⟨hA, hm⟩, hB, hm⟩⟩

private lemma card_three_facets_powersetCard [DecidableEq α] {A B C : Finset α}
    (hAC : A ∩ C ⊆ B ∩ C) (m : ℕ) :
    (A.powersetCard m ∪ B.powersetCard m ∪ C.powersetCard m).card +
        (A ∩ B).card.choose m + (B ∩ C).card.choose m =
      A.card.choose m + B.card.choose m + C.card.choose m := by
  have hI2 : (A.powersetCard m ∪ B.powersetCard m) ∩ C.powersetCard m =
      (B ∩ C).powersetCard m := by
    ext σ; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_powersetCard,
      Finset.subset_inter_iff]
    refine ⟨?_, fun ⟨⟨hB, hC⟩, hm⟩ ↦ ⟨Or.inr ⟨hB, hm⟩, hC, hm⟩⟩
    rintro ⟨hAB, hC, hm⟩
    rcases hAB with ⟨hA, _⟩ | ⟨hB, _⟩
    · have hsub : σ ⊆ B ∩ C := (Finset.subset_inter hA hC).trans hAC
      exact ⟨Finset.subset_inter_iff.mp hsub, hm⟩
    · exact ⟨⟨hB, hC⟩, hm⟩
  have u1 := Finset.card_union_add_card_inter (A.powersetCard m) (B.powersetCard m)
  have u2 := Finset.card_union_add_card_inter
    (A.powersetCard m ∪ B.powersetCard m) (C.powersetCard m)
  rw [powersetCard_inter, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_powersetCard] at u1
  rw [hI2, Finset.card_powersetCard, Finset.card_powersetCard] at u2
  omega

end Helpers

/-! ### 1. Lotka–Volterra predator–prey model -/

section LotkaVolterra

/-- The seven conceptual components of the Lotka–Volterra predator–prey model. -/
inductive LVComponent
  /-- Prey population (`x`). -/
  | prey
  /-- Unbounded prey growth (`a x`). -/
  | preyGrowth
  /-- Predation interaction (`-b x y`). -/
  | predation
  /-- Oscillatory population dynamics. -/
  | oscPop
  /-- Predator population (`y`). -/
  | predator
  /-- Predator growth from predation (`c x y`). -/
  | predatorGrowth
  /-- Exponential predator death (`-d y`). -/
  | predatorDeath
  deriving DecidableEq

/-- Canonical index `0..6` of each `LVComponent` in column order. -/
def LVComponent.toFin7 : LVComponent → Fin 7
  | .prey => 0 | .preyGrowth => 1 | .predation => 2 | .oscPop => 3
  | .predator => 4 | .predatorGrowth => 5 | .predatorDeath => 6

/-- Inverse of `LVComponent.toFin7`. -/
def LVComponent.ofFin7 : Fin 7 → LVComponent
  | ⟨0, _⟩ => .prey | ⟨1, _⟩ => .preyGrowth | ⟨2, _⟩ => .predation | ⟨3, _⟩ => .oscPop
  | ⟨4, _⟩ => .predator | ⟨5, _⟩ => .predatorGrowth | ⟨6, _⟩ => .predatorDeath

/-- Explicit equivalence `LVComponent ≃ Fin 7`. -/
def lvComponentEquivFin7 : LVComponent ≃ Fin 7 where
  toFun := LVComponent.toFin7
  invFun := LVComponent.ofFin7
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `LVComponent` (`7` elements). -/
instance instFintypeLVComponent : Fintype LVComponent :=
  Fintype.ofEquiv (Fin 7) lvComponentEquivFin7.symm

/-- `LinearOrder` on `LVComponent` induced by `lvComponentEquivFin7`. -/
instance instLinearOrderLVComponent : LinearOrder LVComponent where
  le a b := a.toFin7 ≤ b.toFin7
  lt a b := a.toFin7 < b.toFin7
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := lvComponentEquivFin7.injective (le_antisymm h1 h2)
  le_total _ _ := le_total _ _
  toDecidableLE a b := inferInstanceAs (Decidable (a.toFin7 ≤ b.toFin7))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toFin7 < b.toFin7))

/-- First maximal `3`-simplex of the Lotka–Volterra simplicial representation. -/
def lvSimplex1 : Finset LVComponent := {.prey, .preyGrowth, .predation, .oscPop}

/-- Second maximal `3`-simplex of the Lotka–Volterra simplicial representation. -/
def lvSimplex2 : Finset LVComponent := {.predator, .predatorGrowth, .predation, .oscPop}

/-- Third maximal `3`-simplex of the Lotka–Volterra simplicial representation. -/
def lvSimplex3 : Finset LVComponent := {.predator, .predatorGrowth, .predatorDeath, .oscPop}

/-- The collection of the three maximal `3`-simplices of `lvComplex`. -/
def lvMaxSimplices : Finset (Finset LVComponent) := {lvSimplex1, lvSimplex2, lvSimplex3}

/-- Literal Boolean entry table for the Lotka–Volterra conceptual interconnections: identical to
`lvAdj` except that the `predation` row has `false` in the `predator` and `predatorGrowth`
columns. -/
def lvTableRaw : LVComponent → LVComponent → Bool
  | .prey, .preyGrowth | .prey, .predation | .prey, .oscPop => true
  | .preyGrowth, .prey | .preyGrowth, .predation | .preyGrowth, .oscPop => true
  | .predation, .prey | .predation, .preyGrowth | .predation, .oscPop => true
  | .oscPop, .prey | .oscPop, .preyGrowth | .oscPop, .predation
  | .oscPop, .predator | .oscPop, .predatorGrowth | .oscPop, .predatorDeath => true
  | .predator, .predation | .predator, .oscPop
  | .predator, .predatorGrowth | .predator, .predatorDeath => true
  | .predatorGrowth, .predation | .predatorGrowth, .oscPop
  | .predatorGrowth, .predator | .predatorGrowth, .predatorDeath => true
  | .predatorDeath, .oscPop | .predatorDeath, .predator
  | .predatorDeath, .predatorGrowth => true
  | _, _ => false

/-- The literal interconnection table `lvTableRaw` is asymmetric on both `(predator, predation)`
and `(predatorGrowth, predation)`, so it fails symmetry and violates the mutual-interconnection
requirement on `lvSimplex2 = {predator, predatorGrowth, predation, oscPop}`. -/
theorem lvTableRaw_not_symm :
    (lvTableRaw .predator .predation = true ∧ lvTableRaw .predation .predator = false) ∧
      (lvTableRaw .predatorGrowth .predation = true ∧
        lvTableRaw .predation .predatorGrowth = false) ∧
      ¬ (∀ u v : LVComponent, lvTableRaw u v = lvTableRaw v u) ∧
      ¬ (∀ u ∈ lvSimplex2, ∀ v ∈ lvSimplex2, u ≠ v → lvTableRaw u v = true) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro hsymm
    exact absurd (hsymm .predator .predation) (by decide)
  · intro hmut
    exact absurd (hmut .predation (by decide) .predator (by decide) (by decide)) (by decide)

/-- Symmetrized Boolean adjacency matrix of conceptual interconnections for the Lotka–Volterra
model. -/
def lvAdj : LVComponent → LVComponent → Bool
  | .prey, .preyGrowth | .prey, .predation | .prey, .oscPop => true
  | .preyGrowth, .prey | .preyGrowth, .predation | .preyGrowth, .oscPop => true
  | .predation, .prey | .predation, .preyGrowth | .predation, .oscPop
  | .predation, .predator | .predation, .predatorGrowth => true
  | .oscPop, .prey | .oscPop, .preyGrowth | .oscPop, .predation
  | .oscPop, .predator | .oscPop, .predatorGrowth | .oscPop, .predatorDeath => true
  | .predator, .predation | .predator, .oscPop
  | .predator, .predatorGrowth | .predator, .predatorDeath => true
  | .predatorGrowth, .predation | .predatorGrowth, .oscPop
  | .predatorGrowth, .predator | .predatorGrowth, .predatorDeath => true
  | .predatorDeath, .oscPop | .predatorDeath, .predator
  | .predatorDeath, .predatorGrowth => true
  | _, _ => false

/-- `lvAdj` is precisely the symmetric closure of the literal table `lvTableRaw`. -/
theorem lvAdj_eq_lvTableRaw_or_swap (u v : LVComponent) :
    lvAdj u v = (lvTableRaw u v || lvTableRaw v u) := by
  revert u v; decide

/-- The `1`-skeleton simple graph of the Lotka–Volterra conceptual representation. -/
def lvGraph : SimpleGraph LVComponent where
  Adj u v := lvAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of `lvGraph.Adj`. -/
instance instDecidableRelLvGraph : DecidableRel lvGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (lvAdj u v = true))

/-- The Lotka–Volterra simplicial representation `lvComplex`. -/
def lvComplex : PreAbstractSimplicialComplex LVComponent :=
  lvGraph.cliqueComplex.toPreAbstractSimplicialComplex

private def lvFacesFinset : Finset (Finset LVComponent) :=
  lvMaxSimplices.biUnion fun M ↦ M.powerset.erase ∅

private lemma mem_lvComplex_iff_mem_lvFacesFinset (σ : Finset LVComponent) :
    σ ∈ lvComplex ↔ σ ∈ lvFacesFinset := by
  rw [lvComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    SimpleGraph.mem_cliqueComplex_iff, lvFacesFinset, mem_biUnion_powerset_erase_empty]
  have hp0 : ∀ z : LVComponent, z = .prey ∨ lvAdj .prey z = true → z ∈ lvSimplex1 := by decide
  have hp1 : ∀ z : LVComponent, z = .preyGrowth ∨ lvAdj .preyGrowth z = true →
      z ∈ lvSimplex1 := by decide
  have hp6 : ∀ z : LVComponent, z = .predatorDeath ∨ lvAdj .predatorDeath z = true →
      z ∈ lvSimplex3 := by decide
  have hp2 : ∀ z : LVComponent, z ≠ .prey → z ≠ .preyGrowth → z ≠ .predatorDeath →
      z ∈ lvSimplex2 := by decide
  have hclM : ∀ x y : LVComponent, x ≠ y →
      (x ∈ lvSimplex1 ∧ y ∈ lvSimplex1 ∨ x ∈ lvSimplex2 ∧ y ∈ lvSimplex2 ∨
        x ∈ lvSimplex3 ∧ y ∈ lvSimplex3) → lvAdj x y = true := by decide
  refine and_congr_right fun _ ↦ ⟨fun hcl ↦ ?_, ?_⟩
  · by_cases h0 : LVComponent.prey ∈ σ
    · refine ⟨lvSimplex1, by simp [lvMaxSimplices], fun z hz ↦ hp0 z ?_⟩
      by_cases hzp : z = .prey
      · exact Or.inl hzp
      · exact Or.inr (hcl h0 hz (Ne.symm hzp))
    · by_cases h1 : LVComponent.preyGrowth ∈ σ
      · refine ⟨lvSimplex1, by simp [lvMaxSimplices], fun z hz ↦ hp1 z ?_⟩
        by_cases hzp : z = .preyGrowth
        · exact Or.inl hzp
        · exact Or.inr (hcl h1 hz (Ne.symm hzp))
      · by_cases h6 : LVComponent.predatorDeath ∈ σ
        · refine ⟨lvSimplex3, by simp [lvMaxSimplices], fun z hz ↦ hp6 z ?_⟩
          by_cases hzd : z = .predatorDeath
          · exact Or.inl hzd
          · exact Or.inr (hcl h6 hz (Ne.symm hzd))
        · exact ⟨lvSimplex2, by simp [lvMaxSimplices], fun z hz ↦
            hp2 z (fun h ↦ h0 (h ▸ hz)) (fun h ↦ h1 (h ▸ hz)) (fun h ↦ h6 (h ▸ hz))⟩
  · rintro ⟨M, hM, hsub⟩ x hx y hy hxy
    simp only [lvMaxSimplices, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    · exact hclM x y hxy (Or.inl ⟨hsub hx, hsub hy⟩)
    · exact hclM x y hxy (Or.inr (Or.inl ⟨hsub hx, hsub hy⟩))
    · exact hclM x y hxy (Or.inr (Or.inr ⟨hsub hx, hsub hy⟩))

/-- The maximal simplices of `lvComplex` are precisely the three `3`-simplices `lvSimplex1`,
`lvSimplex2`, and `lvSimplex3`. -/
theorem isMaximalFace_lvComplex_iff {σ : Finset LVComponent} :
    IsMaximalFace lvComplex σ ↔ σ ∈ lvMaxSimplices := by
  have hneM : ∀ M ∈ lvMaxSimplices, M.Nonempty := by
    simp only [lvMaxSimplices, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl) <;> decide
  have hnot_sub : ∀ A ∈ lvMaxSimplices, ∀ B ∈ lvMaxSimplices, A ⊆ B → B = A := by
    simp only [lvMaxSimplices, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;> first | rfl | exact absurd h (by decide)
  simp only [isMaximalFace_iff, mem_lvComplex_iff_mem_lvFacesFinset]
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ?_, fun hσ ↦ ⟨?_, fun τ hτ hsub ↦ ?_⟩⟩
  · obtain ⟨_, M, hM, hsub⟩ := mem_biUnion_powerset_erase_empty.mp hσ
    have hMmem : M ∈ lvFacesFinset :=
      mem_biUnion_powerset_erase_empty.mpr ⟨hneM M hM, M, hM, Finset.Subset.rfl⟩
    exact (hmax M hMmem hsub) ▸ hM
  · exact mem_biUnion_powerset_erase_empty.mpr ⟨hneM σ hσ, σ, hσ, Finset.Subset.rfl⟩
  · obtain ⟨_, M, hM, hτM⟩ := mem_biUnion_powerset_erase_empty.mp hτ
    exact Finset.Subset.antisymm ((hnot_sub σ hσ M hM (hsub.trans hτM)) ▸ hτM) hsub

/-- Exact dimension-wise face counts of `lvComplex`: `(f_0, f_1, f_2, f_3) = (7, 14, 11, 3)` and
`f_k = 0` for all `k ≥ 4`. -/
theorem faceCount_lvComplex :
    lvComplex.faceCount 0 = 7 ∧ lvComplex.faceCount 1 = 14 ∧
      lvComplex.faceCount 2 = 11 ∧ lvComplex.faceCount 3 = 3 ∧
      ∀ k ≥ 4, lvComplex.faceCount k = 0 := by
  have hfc : ∀ k, lvComplex.faceCount k + Nat.choose 2 (k + 1) + Nat.choose 3 (k + 1) =
      3 * Nat.choose 4 (k + 1) := fun k ↦ by
    rw [faceCount_eq_card_of_faces_finset mem_lvComplex_iff_mem_lvFacesFinset, lvFacesFinset,
      filter_card_biUnion_powerset_erase_empty]
    have hbi : (lvMaxSimplices.biUnion fun M ↦ M.powersetCard (k + 1)) =
        lvSimplex1.powersetCard (k + 1) ∪ lvSimplex2.powersetCard (k + 1) ∪
          lvSimplex3.powersetCard (k + 1) := by
      ext σ; simp only [lvMaxSimplices, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Finset.mem_union, or_assoc]
    have h13 : lvSimplex1 ∩ lvSimplex3 ⊆ lvSimplex2 ∩ lvSimplex3 := by decide
    have hc : lvSimplex1.card = 4 ∧ lvSimplex2.card = 4 ∧ lvSimplex3.card = 4 ∧
        (lvSimplex1 ∩ lvSimplex2).card = 2 ∧ (lvSimplex2 ∩ lvSimplex3).card = 3 := by decide
    have u := card_three_facets_powersetCard h13 (k + 1)
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at u
    rw [hbi]; omega
  have h0 := hfc 0; have h1 := hfc 1; have h2 := hfc 2; have h3 := hfc 3
  simp only [Nat.choose] at h0 h1 h2 h3
  refine ⟨by omega, by omega, by omega, by omega, fun k hk ↦ ?_⟩
  have hk' := hfc k
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)] at hk'
  omega

/-- The Euler characteristic of `lvComplex` is `1` (`7 - 14 + 11 - 3 = 1`). -/
theorem eulerChar_lvComplex : lvComplex.eulerChar = 1 := by
  have hfin : lvComplex.faces.Finite :=
    lvFacesFinset.finite_toSet.subset fun σ hσ ↦ (mem_lvComplex_iff_mem_lvFacesFinset σ).mp hσ
  have hd : ∀ σ ∈ lvComplex, σ.card ≤ 4 := by
    intro σ hσ
    obtain ⟨_, M, hM, hsub⟩ :=
      mem_biUnion_powerset_erase_empty.mp ((mem_lvComplex_iff_mem_lvFacesFinset σ).mp hσ)
    have hMc : M.card = 4 := by
      simp only [lvMaxSimplices, Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl <;> decide
    exact (Finset.card_le_card hsub).trans hMc.le
  rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hfin hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, faceCount_lvComplex.1,
    faceCount_lvComplex.2.1, faceCount_lvComplex.2.2.1, faceCount_lvComplex.2.2.2.1]
  norm_num

end LotkaVolterra

/-! ### 2. Enzyme-catalysed bisubstrate reactions -/

section BisubstrateReactions

/-- **Ordered vs. Ping-Pong multivalued-split obstruction**: if `{vE, vA, vEA} ∈ K` and
`F : α → Finset α` is a simplicial multivalued map from `K` to `L` fixing `vE` (`F vE = {vE}`)
and splitting `vEA` into `{vEA', vEP}`, then `{vE, vEA', vEP}` must span a simplex of `L`. -/
theorem bisubstrate_multivalued_split_obstruction {α : Type*} [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {vE vA vEA vEA' vEP : α} {F : α → Finset α}
    (hEA_mem : ({vE, vA, vEA} : Finset α) ∈ K)
    (hF : IsSimplicialMultivaluedMap K L F)
    (hFE : F vE = {vE}) (hFEA : F vEA = {vEA', vEP}) :
    ({vE, vEA', vEP} : Finset α) ∈ L := by
  have hsub : ({vE, vEA} : Finset α) ⊆ {vE, vA, vEA} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  have hedge : ({vE, vEA} : Finset α) ∈ K :=
    (K.isRelLowerSet_faces hEA_mem).2 hsub (Finset.insert_nonempty vE {vEA})
  have hbi : ({vE, vEA} : Finset α).biUnion F ∈ L :=
    isSimplicialMultivaluedMap_iff_biUnion.mp hF _ hedge
  have heq : ({vE, vEA} : Finset α).biUnion F = {vE, vEA', vEP} := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, hFE, hFEA]
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rwa [heq] at hbi

/-- No simplicial multivalued map `F` from `K` to `L` can fix `vE` and split `vEA ↦ {vEA, vEP}`
when `{vE, vA, vEA} ∈ K` and `{vE, vEA, vEP} ∉ L`. -/
theorem not_simplicialMultivaluedMap_ordered_to_pingPong {α : Type*} [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {vE vA vEA vEP : α} {F : α → Finset α}
    (hEA_mem : ({vE, vA, vEA} : Finset α) ∈ K)
    (hnot_mem : ({vE, vEA, vEP} : Finset α) ∉ L)
    (hF : IsSimplicialMultivaluedMap K L F)
    (hFE : F vE = {vE}) (hFEA : F vEA = {vEA, vEP}) : False :=
  hnot_mem (bisubstrate_multivalued_split_obstruction hEA_mem hF hFE hFEA)

/-- **Split-then-substitute obstruction**: even if `vEA` is split into a fresh vertex
`c ∉ K^{(0)}` and `vEP` via `IsVertexSplit K M vEA c vEP F` and `c` is subsequently renamed
back to `vEA` via `IsVertexSub M L c vEA π`, `{vE, vA, vEA} ∈ K` (`vE ≠ vEA`) still forces
`{vE, vEA, vEP} ∈ L`, contradicting `{vE, vEA, vEP} ∉ L`. -/
theorem not_vertexSplit_then_sub_ordered_to_pingPong {α : Type*} [DecidableEq α]
    {K M L : PreAbstractSimplicialComplex α} {vE vA vEA c vEP : α}
    {F : α → Finset α} {π : α → α}
    (hE_ne : vE ≠ vEA) (hEA_mem : ({vE, vA, vEA} : Finset α) ∈ K)
    (hnot_mem : ({vE, vEA, vEP} : Finset α) ∉ L)
    (hsplit : IsVertexSplit K M vEA c vEP F)
    (hsub : IsVertexSub M L c vEA π) : False := by
  have hvE_K : vE ∈ vertexSet K := mem_vertexSet_of_mem hEA_mem (by simp)
  have hsp := (isVertexSplit_def K M vEA c vEP F).mp hsplit
  have hsu := (isVertexSub_def M L c vEA π).mp hsub
  have hvEA_K : vEA ∈ vertexSet K := hsp.1
  have hc_notK : c ∉ vertexSet K := hsp.2.1.2
  have hc_ne_EP : c ≠ vEP := hsp.2.2.2.2.2.1
  have hF_form := hsp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hFE : F vE = {vE} := by simp [hF_form vE hvE_K, hE_ne]
  have hFEA : F vEA = {c, vEP} := by simp [hF_form vEA hvEA_K]
  have hM_mem : ({vE, c, vEP} : Finset α) ∈ M :=
    bisubstrate_multivalued_split_obstruction hEA_mem hsp.2.2.2.2.2.2.2.2.2.2.1 hFE hFEA
  have hvE_M : vE ∈ vertexSet M := mem_vertexSet_of_mem hM_mem (by simp)
  have hc_M : c ∈ vertexSet M := mem_vertexSet_of_mem hM_mem (by simp)
  have hvEP_M : vEP ∈ vertexSet M := mem_vertexSet_of_mem hM_mem (by simp)
  have hvE_ne_c : vE ≠ c := fun h ↦ hc_notK (h ▸ hvE_K)
  have hπ := hsu.2.2.1
  have himg : ({vE, c, vEP} : Finset α).image π = {vE, vEA, vEP} := by
    simp [hπ vE hvE_M, hπ c hc_M, hπ vEP hvEP_M, hvE_ne_c, hc_ne_EP.symm]
  exact hnot_mem (himg ▸ hsub.image_mem hM_mem)

/-- Components appearing across the ordered sequential and ping-pong bisubstrate models. -/
inductive BisubstrateComp
  /-- Free enzyme `E`. -/
  | enzE
  /-- First substrate `A`. -/
  | subA
  /-- Binary complex `EA`. -/
  | compEA
  /-- Second substrate `B`. -/
  | subB
  /-- Ternary substrate complex `EAB`. -/
  | compEAB
  /-- Ternary product complex `EPQ`. -/
  | compEPQ
  /-- First product `P`. -/
  | prodP
  /-- Binary product complex `EQ`. -/
  | compEQ
  /-- Second product `Q`. -/
  | prodQ
  /-- Modified enzyme intermediate `E*`. -/
  | modEnz
  /-- Modified intermediate complex `E*P`. -/
  | compModEP
  deriving DecidableEq

/-- Simplices generating the ordered sequential bisubstrate complex. -/
def orderedBisubstrateFacets : Finset (Finset BisubstrateComp) :=
  {{.enzE, .subA, .compEA}, {.compEA, .subB, .compEAB}, {.compEAB, .compEPQ},
    {.compEPQ, .prodP, .compEQ}, {.enzE, .prodQ, .compEQ}}

/-- Simplices generating the ping-pong bisubstrate complex. -/
def pingPongBisubstrateFacets : Finset (Finset BisubstrateComp) :=
  {{.enzE, .subA, .compEA}, {.compEA, .compModEP}, {.compModEP, .prodP, .modEnz},
    {.modEnz, .subB, .compEQ}, {.enzE, .prodQ, .compEQ}}

/-- Concrete simplicial complex for the ordered sequential bisubstrate reaction. -/
def orderedBisubstrateComplex : PreAbstractSimplicialComplex BisubstrateComp where
  faces := (orderedBisubstrateFacets.biUnion fun M ↦ M.powerset.erase ∅ : Set _)
  isRelLowerSet_faces := by
    intro σ hσ
    rw [Finset.mem_coe, mem_biUnion_powerset_erase_empty] at hσ
    obtain ⟨hσne, M, hM, hσM⟩ := hσ
    exact ⟨hσne, fun τ hτσ hτne ↦ Finset.mem_coe.mpr
      (mem_biUnion_powerset_erase_empty.mpr ⟨hτne, M, hM, hτσ.trans hσM⟩)⟩

/-- Concrete simplicial complex for the ping-pong bisubstrate reaction. -/
def pingPongBisubstrateComplex : PreAbstractSimplicialComplex BisubstrateComp where
  faces := (pingPongBisubstrateFacets.biUnion fun M ↦ M.powerset.erase ∅ : Set _)
  isRelLowerSet_faces := by
    intro σ hσ
    rw [Finset.mem_coe, mem_biUnion_powerset_erase_empty] at hσ
    obtain ⟨hσne, M, hM, hσM⟩ := hσ
    exact ⟨hσne, fun τ hτσ hτne ↦ Finset.mem_coe.mpr
      (mem_biUnion_powerset_erase_empty.mpr ⟨hτne, M, hM, hτσ.trans hσM⟩)⟩

/-- Concrete verification of the split-then-substitute obstruction on
`orderedBisubstrateComplex` and `pingPongBisubstrateComplex`. -/
theorem ordered_pingPong_concrete_obstruction :
    ({BisubstrateComp.enzE, .subA, .compEA} : Finset BisubstrateComp) ∈
        orderedBisubstrateComplex ∧
      ({BisubstrateComp.enzE, .prodQ, .compEQ} : Finset BisubstrateComp) ∈
        orderedBisubstrateComplex ∧
      ({BisubstrateComp.compEA, .compModEP} : Finset BisubstrateComp) ∈
        pingPongBisubstrateComplex ∧
      ({BisubstrateComp.compEA, .compModEP} : Finset BisubstrateComp) ∉
        orderedBisubstrateComplex ∧
      ({BisubstrateComp.enzE, .compEA, .compModEP} : Finset BisubstrateComp) ∉
        pingPongBisubstrateComplex ∧
      ∀ (M : PreAbstractSimplicialComplex BisubstrateComp) (c : BisubstrateComp)
        (F : BisubstrateComp → Finset BisubstrateComp) (π : BisubstrateComp → BisubstrateComp),
        ¬ (IsVertexSplit orderedBisubstrateComplex M .compEA c .compModEP F ∧
          IsVertexSub M pingPongBisubstrateComplex c .compEA π) := by
  have mem_ord : ∀ σ : Finset BisubstrateComp,
      σ ∈ orderedBisubstrateComplex ↔ σ.Nonempty ∧ ∃ M ∈ orderedBisubstrateFacets, σ ⊆ M :=
    fun _ ↦ mem_biUnion_powerset_erase_empty
  have mem_pp : ∀ σ : Finset BisubstrateComp,
      σ ∈ pingPongBisubstrateComplex ↔ σ.Nonempty ∧ ∃ M ∈ pingPongBisubstrateFacets, σ ⊆ M :=
    fun _ ↦ mem_biUnion_powerset_erase_empty
  have h1 : ({BisubstrateComp.enzE, .subA, .compEA} : Finset BisubstrateComp) ∈
      orderedBisubstrateComplex :=
    (mem_ord _).mpr ⟨by simp, {.enzE, .subA, .compEA}, by simp [orderedBisubstrateFacets],
      Finset.Subset.rfl⟩
  have h2 : ({BisubstrateComp.enzE, .prodQ, .compEQ} : Finset BisubstrateComp) ∈
      orderedBisubstrateComplex :=
    (mem_ord _).mpr ⟨by simp, {.enzE, .prodQ, .compEQ}, by simp [orderedBisubstrateFacets],
      Finset.Subset.rfl⟩
  have h3 : ({BisubstrateComp.compEA, .compModEP} : Finset BisubstrateComp) ∈
      pingPongBisubstrateComplex :=
    (mem_pp _).mpr ⟨by simp, {.compEA, .compModEP}, by simp [pingPongBisubstrateFacets],
      Finset.Subset.rfl⟩
  have h4 : ({BisubstrateComp.compEA, .compModEP} : Finset BisubstrateComp) ∉
      orderedBisubstrateComplex := by
    rw [mem_ord]; rintro ⟨_, M, hM, hsub⟩
    simp only [orderedBisubstrateFacets, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)
  have h5 : ({BisubstrateComp.enzE, .compEA, .compModEP} : Finset BisubstrateComp) ∉
      pingPongBisubstrateComplex := by
    rw [mem_pp]; rintro ⟨_, M, hM, hsub⟩
    simp only [pingPongBisubstrateFacets, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)
  exact ⟨h1, h2, h3, h4, h5, fun M c F π ⟨hsplit, hsub⟩ ↦
    not_vertexSplit_then_sub_ordered_to_pingPong (by decide) h1 h5 hsplit hsub⟩

/-- Intermediate enzyme complexes `{EAB, EPQ, E*, E*P}` across the ordered sequential and
ping-pong bisubstrate reaction models. -/
def bisubstrateIntermediates : Finset BisubstrateComp :=
  {.compEAB, .compEPQ, .modEnz, .compModEP}

lemma bisubstrateIntermediates_def :
    bisubstrateIntermediates = {.compEAB, .compEPQ, .modEnz, .compModEP} := rfl

/-- Conceptual-equivalence relation on `BisubstrateComp` identifying all intermediate complexes
`{EAB, EPQ, E*, E*P}` while keeping the shared external species and binary complexes
`{E, A, EA, B, P, EQ, Q}` distinct. -/
def bisubstrateEquivConcept (x y : BisubstrateComp) : Prop :=
  x = y ∨ (x ∈ bisubstrateIntermediates ∧ y ∈ bisubstrateIntermediates)

lemma bisubstrateEquivConcept_def (x y : BisubstrateComp) :
    bisubstrateEquivConcept x y =
      (x = y ∨ (x ∈ bisubstrateIntermediates ∧ y ∈ bisubstrateIntermediates)) := rfl

@[simp, grind =] theorem bisubstrateEquivConcept_iff {x y : BisubstrateComp} :
    bisubstrateEquivConcept x y ↔
      x = y ∨ (x ∈ bisubstrateIntermediates ∧ y ∈ bisubstrateIntermediates) := Iff.rfl

/-- **Global inequivalence of the ordered sequential and ping-pong bisubstrate models**:
`orderedBisubstrateComplex` and `pingPongBisubstrateComplex` are not equivalent under
`modelEquivPred bisubstrateEquivConcept Set.univ`. -/
theorem not_modelEquivPred_ordered_pingPong :
    ¬ modelEquivPred bisubstrateEquivConcept Set.univ
      orderedBisubstrateComplex pingPongBisubstrateComplex := by
  have hiso : ∀ w ∈ ({BisubstrateComp.compEA, .subB} : Finset BisubstrateComp),
      ∀ z : BisubstrateComp,
        bisubstrateEquivConcept w z ∨ bisubstrateEquivConcept z w → z = w := by
    intro w hw z hz
    have hw_not : w ∉ bisubstrateIntermediates := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · decide
      · rw [Finset.mem_singleton.mp hw']; decide
    rcases hz with (rfl | ⟨h, _⟩) | (rfl | ⟨_, h⟩)
    · rfl
    · exact (hw_not h).elim
    · rfl
    · exact (hw_not h).elim
  have hmem_ord : ({BisubstrateComp.compEA, .subB} : Finset BisubstrateComp) ∈
      orderedBisubstrateComplex :=
    mem_biUnion_powerset_erase_empty.mpr
      ⟨by simp, {.compEA, .subB, .compEAB}, by simp [orderedBisubstrateFacets], by decide⟩
  have hnot_pp : ({BisubstrateComp.compEA, .subB} : Finset BisubstrateComp) ∉
      pingPongBisubstrateComplex := by
    intro hmem
    obtain ⟨_, M, hM, hsub⟩ := mem_biUnion_powerset_erase_empty.mp hmem
    simp only [pingPongBisubstrateFacets, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)
  exact fun heq ↦ hnot_pp ((mem_iff_of_modelEquivPred_fixed hiso heq).mp hmem_ord)

/-- Facets of a single `9`-vertex reaction-path component (`Fin 9` indexing
`E, A, EA, B, EAB, EPQ, P, EQ, Q`). -/
def orderedPathFacets : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {2, 3, 4}, {4, 5}, {5, 6, 7}, {0, 7, 8}}

/-- Connected `9`-vertex graph of a single bisubstrate reaction path. -/
def orderedPathGraph : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ ∃ M ∈ orderedPathFacets, u ∈ M ∧ v ∈ M
  symm := ⟨fun _ _ ⟨hne, M, hM, hu, hv⟩ ↦ ⟨hne.symm, M, hM, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of `orderedPathGraph.Adj`. -/
instance instDecidableRelOrderedPathGraph : DecidableRel orderedPathGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ M ∈ orderedPathFacets, u ∈ M ∧ v ∈ M))

/-- Simplicial complex of a single `9`-vertex bisubstrate reaction path. -/
def orderedPathComplex : PreAbstractSimplicialComplex (Fin 9) :=
  orderedPathGraph.cliqueComplex.toPreAbstractSimplicialComplex

/-- Four-component graph of the random sequential bisubstrate reaction (`Fin 4 × Fin 9`). -/
def randFourCopyGraph : SimpleGraph (Fin 4 × Fin 9) where
  Adj p q := p.1 = q.1 ∧ orderedPathGraph.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ orderedPathGraph.loopless.irrefl _ h.2⟩

/-- Four-component simplicial complex of the random sequential bisubstrate reaction. -/
def randFourCopyComplex : PreAbstractSimplicialComplex (Fin 4 × Fin 9) :=
  randFourCopyGraph.cliqueComplex.toPreAbstractSimplicialComplex

@[simp] theorem oneSkeleton_randFourCopyComplex :
    randFourCopyComplex.oneSkeleton = randFourCopyGraph :=
  SimpleGraph.oneSkeleton_cliqueComplex randFourCopyGraph

private lemma orderedPathGraph_connected_zero (r : Fin 9) :
    orderedPathGraph.Reachable 0 r := by
  have hstep : ∀ x : Fin 9, x = 0 ∨ orderedPathGraph.Adj 0 x ∨
      ∃ m : Fin 9, orderedPathGraph.Adj 0 m ∧ orderedPathGraph.Adj m x := by
    decide
  rcases hstep r with rfl | hadj | ⟨m, h0m, hmr⟩
  · exact SimpleGraph.Reachable.refl 0
  · exact hadj.reachable
  · exact h0m.reachable.trans hmr.reachable

/-- Two vertices `(i, r)` and `(j, s)` in `randFourCopyGraph` lie in the same connected
component if and only if `i = j`. -/
theorem reachable_randFourCopyGraph_iff {i j : Fin 4} {r s : Fin 9} :
    randFourCopyGraph.Reachable (i, r) (j, s) ↔ i = j := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun hij ↦ ?_⟩
  · have hw : ∀ {p q : Fin 4 × Fin 9}, randFourCopyGraph.Walk p q → p.1 = q.1 := by
      intro p q walk
      induction walk with
      | nil => rfl
      | cons hadj _ ih => exact hadj.1.trans ih
    exact hw w
  · subst hij
    let lift : orderedPathGraph →g randFourCopyGraph :=
      { toFun := fun x ↦ (i, x), map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
    have h0r : randFourCopyGraph.Reachable (i, 0) (i, r) := by
      change randFourCopyGraph.Reachable (lift 0) (lift r)
      exact (orderedPathGraph_connected_zero r).map lift
    have h0s : randFourCopyGraph.Reachable (i, 0) (i, s) := by
      change randFourCopyGraph.Reachable (lift 0) (lift s)
      exact (orderedPathGraph_connected_zero s).map lift
    exact h0r.symm.trans h0s

/-- Explicit equivalence between the connected components of `randFourCopyComplex.oneSkeleton`
and `Fin 4`. -/
def randConnectedComponentsEquiv :
    randFourCopyComplex.oneSkeleton.ConnectedComponent ≃ Fin 4 where
  toFun := SimpleGraph.ConnectedComponent.lift (fun p ↦ p.1) fun p q w _ ↦ by
    have hreach : randFourCopyComplex.oneSkeleton.Reachable p q := ⟨w⟩
    rw [oneSkeleton_randFourCopyComplex] at hreach
    exact reachable_randFourCopyGraph_iff.mp hreach
  invFun i := randFourCopyComplex.oneSkeleton.connectedComponentMk (i, 0)
  left_inv c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h p =>
      simp only [SimpleGraph.ConnectedComponent.lift_mk]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      rw [oneSkeleton_randFourCopyComplex]
      exact reachable_randFourCopyGraph_iff.mpr rfl
  right_inv _ := rfl

/-- `randFourCopyComplex.oneSkeleton` has `4` connected components and no isolated vertices. -/
theorem natCard_connectedComponent_randFourCopyComplex :
    Nat.card randFourCopyComplex.oneSkeleton.ConnectedComponent = 4 ∧
      ∀ p : Fin 4 × Fin 9, (adjVertices randFourCopyComplex p).Nonempty := by
  refine ⟨by rw [Nat.card_congr randConnectedComponentsEquiv, Nat.card_fin], fun ⟨i, r⟩ ↦ ?_⟩
  have hex : ∀ x : Fin 9, ∃ y : Fin 9, orderedPathGraph.Adj x y := by decide
  obtain ⟨y, hy⟩ := hex r
  refine ⟨(i, y), ?_⟩
  rw [mem_adjVertices_iff, oneSkeleton_randFourCopyComplex]
  exact ⟨rfl, hy⟩

/-- **4-component Operation 2 obstruction**: no nonadjacent-vertex identification (`Operation 2`)
can identify vertices `(i, r)` and `(j, s)` from distinct copies `i ≠ j` of
`randFourCopyComplex`. -/
theorem not_isNonadjacentVertexId_randFourCopyComplex {i j : Fin 4} (hij : i ≠ j)
    (r s : Fin 9) (L : PreAbstractSimplicialComplex (Fin 4 × Fin 9))
    (c : Fin 4 × Fin 9) (π : Fin 4 × Fin 9 → Fin 4 × Fin 9) :
    ¬ IsNonadjacentVertexId randFourCopyComplex L (i, r) (j, s) c π := by
  apply not_isNonadjacentVertexId_of_not_reachable
  · rw [oneSkeleton_randFourCopyComplex, reachable_randFourCopyGraph_iff]; exact hij
  · exact natCard_connectedComponent_randFourCopyComplex.2 (i, r)

/-- Simultaneous component-quotient simplicial map `(i, r) ↦ r` from `randFourCopyComplex` onto
`orderedPathComplex`. -/
def randComponentProj :
    PreAbstractSimplicialComplex.SimplicialMap randFourCopyComplex orderedPathComplex where
  toFun := Prod.snd
  map_face' σ hσ := by
    rw [randFourCopyComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_cliqueComplex_iff] at hσ
    rw [orderedPathComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_cliqueComplex_iff]
    refine ⟨hσ.1.image Prod.snd, fun a ha b hb hab ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    exact (hσ.2 hx hy fun h ↦ hab (congrArg Prod.snd h)).2

/-- `randComponentProj` (`Prod.snd`) surjects `randFourCopyComplex` onto `orderedPathComplex`
as simplicial precomplexes (`randFourCopyComplex.map Prod.snd = orderedPathComplex`). -/
theorem map_snd_randFourCopyComplex :
    randFourCopyComplex.map Prod.snd = orderedPathComplex := by
  refine le_antisymm randComponentProj.map_le fun τ hτ ↦ ?_
  change τ ∈ orderedPathComplex at hτ
  rw [orderedPathComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    SimpleGraph.mem_cliqueComplex_iff] at hτ
  change τ ∈ randFourCopyComplex.map Prod.snd
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  let lift0 : Fin 9 → Fin 4 × Fin 9 := fun r ↦ (0, r)
  refine ⟨τ.image lift0, ?_, ?_⟩
  · rw [randFourCopyComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_cliqueComplex_iff]
    refine ⟨hτ.1.image lift0, fun x hx y hy hxy ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨rfl, hτ.2 ha hb fun h ↦ hxy (congrArg lift0 h)⟩
  · rw [Finset.image_image]
    exact Finset.image_id'

/-! #### Forward Ordered-to-Random admissible chain (9 vertex substitutions + inclusion) -/

/-- Ambient disjoint-copy graph on `Option (Fin 4) × Fin 9`, where `(none, r)` indexes the
ordered reaction components `E, A, EA, B, EAB, EPQ, P, EQ, Q` and `(some i, r)` indexes copy
`i` of the random reaction components. -/
def bisubstrateEmbedGraph : SimpleGraph (Option (Fin 4) × Fin 9) where
  Adj p q := p.1 = q.1 ∧ orderedPathGraph.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ orderedPathGraph.loopless.irrefl _ h.2⟩

/-- Embedded ordered sequential bisubstrate complex supported on `{none} × Fin 9`. -/
def orderedEmbedComplex : PreAbstractSimplicialComplex (Option (Fin 4) × Fin 9) :=
  bisubstrateEmbedGraph.supportedCliqueComplex {p | p.1 = none}

/-- First reaction-path component of the embedded random sequential bisubstrate complex,
supported on `{some 0} × Fin 9`. -/
def randCopy0EmbedComplex : PreAbstractSimplicialComplex (Option (Fin 4) × Fin 9) :=
  bisubstrateEmbedGraph.supportedCliqueComplex {p | p.1 = some 0}

/-- Embedded four-component random sequential bisubstrate complex supported on the four
disjoint copies `{some i} × Fin 9`. -/
def randEmbedComplex : PreAbstractSimplicialComplex (Option (Fin 4) × Fin 9) :=
  bisubstrateEmbedGraph.supportedCliqueComplex {p | ∃ i : Fin 4, p.1 = some i}

/-- Conceptual-equivalence relation on `Option (Fin 4) × Fin 9` identifying corresponding
species across the ordered reaction and the four copies of the random reaction. -/
def bisubstrateCopyConcept (p q : Option (Fin 4) × Fin 9) : Prop :=
  p.2 = q.2

lemma bisubstrateCopyConcept_def (p q : Option (Fin 4) × Fin 9) :
    bisubstrateCopyConcept p q = (p.2 = q.2) := rfl

@[simp, grind =] theorem bisubstrateCopyConcept_iff {p q : Option (Fin 4) × Fin 9} :
    bisubstrateCopyConcept p q ↔ p.2 = q.2 := Iff.rfl

private lemma supportedCliqueComplex_bisubstrateEmbedGraph_tag (tag : Option (Fin 4)) :
    bisubstrateEmbedGraph.supportedCliqueComplex {p | p.1 = tag} =
      orderedPathComplex.map (fun r ↦ (tag, r)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGraph.mem_supportedCliqueComplex_iff, PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨hσne, hσtag, hσcl⟩ ↦ ?_, ?_⟩
  · refine ⟨σ.image Prod.snd, ?_, ?_⟩
    · rw [orderedPathComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        SimpleGraph.mem_cliqueComplex_iff]
      refine ⟨hσne.image Prod.snd, fun a ha b hb hab ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      exact (hσcl hx hy fun h ↦ hab (congrArg Prod.snd h)).2
    · rw [Finset.image_image]
      refine (Finset.image_congr (g := id) fun x hx ↦ ?_).trans Finset.image_id
      exact Prod.ext (hσtag hx).symm rfl
  · rintro ⟨τ, hτ, rfl⟩
    rw [orderedPathComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_cliqueComplex_iff] at hτ
    refine ⟨hτ.1.image _, ?_, fun x hx y hy hxy ↦ ?_⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨r, _, rfl⟩ := hp
      rfl
    · rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨rfl, hτ.2 ha hb fun h ↦ hxy (congrArg (fun r ↦ (tag, r)) h)⟩

/-- `orderedEmbedComplex` is the image of `orderedPathComplex` under `r ↦ (none, r)`. -/
theorem orderedEmbedComplex_eq_map_orderedPathComplex :
    orderedEmbedComplex = orderedPathComplex.map (fun r ↦ (none, r)) :=
  supportedCliqueComplex_bisubstrateEmbedGraph_tag none

/-- `randCopy0EmbedComplex` is the image of `orderedPathComplex` under `r ↦ (some 0, r)`. -/
theorem randCopy0EmbedComplex_eq_map_orderedPathComplex :
    randCopy0EmbedComplex = orderedPathComplex.map (fun r ↦ (some 0, r)) :=
  supportedCliqueComplex_bisubstrateEmbedGraph_tag (some 0)

/-- `randEmbedComplex` is the image of `randFourCopyComplex` under `(i, r) ↦ (some i, r)`. -/
theorem randEmbedComplex_eq_map_randFourCopyComplex :
    randEmbedComplex = randFourCopyComplex.map (fun p ↦ (some p.1, p.2)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [randEmbedComplex, SimpleGraph.mem_supportedCliqueComplex_iff,
    PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨hσne, hσsome, hσcl⟩ ↦ ?_, ?_⟩
  · let unembed : Option (Fin 4) × Fin 9 → Fin 4 × Fin 9 := fun p ↦ (p.1.getD 0, p.2)
    refine ⟨σ.image unembed, ?_, ?_⟩
    · rw [randFourCopyComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        SimpleGraph.mem_cliqueComplex_iff]
      refine ⟨hσne.image unembed, fun a ha b hb hab ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      have hadj := hσcl hx hy fun h ↦ hab (congrArg unembed h)
      exact ⟨congrArg (fun o ↦ o.getD 0) hadj.1, hadj.2⟩
    · rw [Finset.image_image]
      refine (Finset.image_congr (g := id) fun x hx ↦ ?_).trans Finset.image_id
      obtain ⟨i, hi⟩ := hσsome hx
      exact Prod.ext (by simp [unembed, hi]) rfl
  · rintro ⟨τ, hτ, rfl⟩
    rw [randFourCopyComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_cliqueComplex_iff] at hτ
    refine ⟨hτ.1.image _, ?_, fun x hx y hy hxy ↦ ?_⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨q, _, rfl⟩ := hp
      exact ⟨q.1, rfl⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      have hadj := hτ.2 ha hb fun h ↦
        hxy (congrArg (fun p : Fin 4 × Fin 9 ↦ (some p.1, p.2)) h)
      exact ⟨congrArg some hadj.1, hadj.2⟩

private def embedAt (k : ℕ) (r : Fin 9) : Option (Fin 4) × Fin 9 :=
  if r.val < k then (some 0, r) else (none, r)

private def orderedToCopy0Step (k : ℕ) :
    PreAbstractSimplicialComplex (Option (Fin 4) × Fin 9) :=
  orderedPathComplex.map (embedAt k)

private lemma reversibleAdmissibleStep_orderedToCopy0Step {k : ℕ} (hk : k < 9) :
    ReversibleAdmissibleStep bisubstrateCopyConcept Set.univ
      (orderedToCopy0Step k) (orderedToCopy0Step (k + 1)) := by
  let rk : Fin 9 := ⟨k, hk⟩
  have hcomp : subMap ((none : Option (Fin 4)), rk) (some 0, rk) ∘ embedAt k =
      embedAt (k + 1) := by
    funext r
    simp only [Function.comp_apply, embedAt, subMap_apply]
    by_cases hlt : r.val < k
    · have hlt1 : r.val < k + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : r = rk
      · subst heq
        simp [rk]
      · have hnot1 : ¬ r.val < k + 1 := by
          have hne : r.val ≠ k := fun h ↦ heq (Fin.ext h)
          omega
        simp [hlt, heq, hnot1]
  have hmap : (orderedToCopy0Step k).map (subMap ((none : Option (Fin 4)), rk) (some 0, rk)) =
      orderedToCopy0Step (k + 1) := by
    rw [orderedToCopy0Step, orderedToCopy0Step, PreAbstractSimplicialComplex.map_map, hcomp]
  have hvset : vertexSet (orderedToCopy0Step k) = Set.range (embedAt k) := by
    rw [orderedToCopy0Step, vertexSet_map, orderedPathComplex,
      vertexSet_toPreAbstractSimplicialComplex, Set.image_univ]
  have hu : ((none : Option (Fin 4)), rk) ∈ vertexSet (orderedToCopy0Step k) := by
    rw [hvset]
    exact ⟨rk, by simp [embedAt, rk]⟩
  have hc : ((some 0 : Option (Fin 4)), rk) ∉
      vertexSet (orderedToCopy0Step k) \ {((none : Option (Fin 4)), rk)} := by
    rintro ⟨hc_mem, _⟩
    rw [hvset] at hc_mem
    obtain ⟨r, hr⟩ := hc_mem
    simp only [embedAt] at hr
    split_ifs at hr with hlt
    · have : r.val = k := congrArg (Fin.val ∘ Prod.snd) hr
      omega
    · cases hr
  have hstep := reversibleAdmissibleStep_map_subMap (EquivConcept := bisubstrateCopyConcept)
    (S := Set.univ) (K := orderedToCopy0Step k) (u := (none, rk)) (c := (some 0, rk))
    trivial trivial hu hc rfl rfl
  rwa [hmap] at hstep

/-- `orderedEmbedComplex` transforms into `randCopy0EmbedComplex` via nine reversible
admissible vertex substitutions (`Operation 5`), replacing `(none, r)` by `(some 0, r)` for each
`r : Fin 9`. -/
theorem modelEquivPred_orderedEmbed_randCopy0Embed :
    modelEquivPred bisubstrateCopyConcept Set.univ
      orderedEmbedComplex randCopy0EmbedComplex := by
  have hchain : ∀ k ≤ 9,
      modelEquivPred bisubstrateCopyConcept Set.univ
        (orderedToCopy0Step 0) (orderedToCopy0Step k) := by
    intro k hk
    induction k with
    | zero => exact modelEquivPred_refl _
    | succ n ih =>
      exact modelEquivPred_trans (ih (by omega))
        (reversibleAdmissibleStep_orderedToCopy0Step (by omega)).modelEquivPred
  have h0 : orderedToCopy0Step 0 = orderedEmbedComplex := by
    rw [orderedEmbedComplex_eq_map_orderedPathComplex, orderedToCopy0Step]
    exact congrArg orderedPathComplex.map (funext fun r ↦ by simp [embedAt])
  have h9 : orderedToCopy0Step 9 = randCopy0EmbedComplex := by
    rw [randCopy0EmbedComplex_eq_map_orderedPathComplex, orderedToCopy0Step]
    exact congrArg orderedPathComplex.map (funext fun r ↦ by simp [embedAt, r.isLt])
  rw [← h0, ← h9]
  exact hchain 9 le_rfl

/-- Inclusion operation (`Operation 4`) embedding the first reaction-path component
`randCopy0EmbedComplex` into the four-component random sequential complex `randEmbedComplex`. -/
theorem isInclusionOp_randCopy0Embed_randEmbed :
    IsInclusionOp randCopy0EmbedComplex randEmbedComplex id := by
  rw [isInclusionOp_id_iff]
  intro σ hσ
  obtain ⟨hσne, hσ0, hσcl⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hσ
  exact SimpleGraph.mem_supportedCliqueComplex_iff.mpr
    ⟨hσne, fun p hp ↦ ⟨0, hσ0 hp⟩, hσcl⟩

/-- **Forward Ordered-to-Random admissible chain**: `orderedEmbedComplex` transforms to
`randEmbedComplex` via an admissible sequence of nine vertex substitutions (`Operation 5`)
followed by a subcomplex inclusion (`Operation 4`). -/
theorem exists_admissibleOp_chain_ordered_to_rand :
    Relation.ReflTransGen (AdmissibleOp bisubstrateCopyConcept)
      orderedEmbedComplex randEmbedComplex := by
  have hsub : Relation.ReflTransGen (AdmissibleOp bisubstrateCopyConcept)
      orderedEmbedComplex randCopy0EmbedComplex :=
    Relation.ReflTransGen.mono (fun _ _ h ↦ (reversibleAdmissibleStep_iff.mp h).2.2.1) _ _
      (modelEquivPred_def bisubstrateCopyConcept Set.univ
        orderedEmbedComplex randCopy0EmbedComplex ▸ modelEquivPred_orderedEmbed_randCopy0Embed)
  exact hsub.tail (.inclusion isInclusionOp_randCopy0Embed_randEmbed)

end BisubstrateReactions

end Papers.arxiv_2012_13039
