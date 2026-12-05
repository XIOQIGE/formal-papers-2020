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
public import Papers.arxiv_2012_13039.ModelDistance
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Data.Finset.Powerset

/-!
# Developmental Pattern Formation: Positional-Information and Turing-Pattern Models

This module formalizes the developmental pattern-formation comparison between the
positional-information annihilation model (`PI 4`) and the Turing-pattern activator–inhibitor
model (`TP 1`) from `arXiv:2012.13039` under standard Lean axioms.

Both models are represented as Whitney clique complexes on active subsets of the `43`-component
set `patternComponentSet = {i : Fin 44 | i ≠ 0}` indexing $v_1, \ldots, v_{43}$:

- `pi4Complex` (`11` active vertices, `6` maximal `4`-simplices): exact `f`-vector
  `(11, 33, 43, 26, 6, 0)` with zero faces in dimension `k ≥ 5` (`faceCount_pi4Complex`) and
  inclusion into the `4`- and `5`-skeletons and into `patternRefComplex`.
- `tp1Complex` (`13` active vertices, `3` maximal `5`-simplices and `3` maximal `4`-simplices):
  exact `f`-vector `(13, 45, 70, 55, 21, 3)` with zero faces in dimension `k ≥ 6`
  (`faceCount_tp1Complex`) and inclusion into the `5`-skeleton and `patternRefComplex`.
- Exact labelled symmetric-difference distance `268` between `pi4Complex` and `tp1Complex`,
  expressed directly via `simplicialDist` (`simplicialDist_pi4Complex_tp1Complex`) and via
  `persistenceDist` for every flat filtration of `patternRefComplex` including the shortlex
  filtration (`persistenceDist_pi4Complex_tp1Complex`,
  `persistenceDist_shortlex_pi4Complex_tp1Complex`).
- Formal model equivalence (`modelEquivPred_pi4Complex_tp1Complex` and
  `modelEquivPred_tp1Complex_pi4Complex`) under the symmetric non-universal conceptual equivalence
  `patternEquivConcept`, witnessed by four invertible admissible operations (vertex split
  `26 ↦ {28, 29}`, vertex substitution `40 ↦ 41`, vertex substitution `13 ↦ 12`, and vertex split
  `6 ↦ {5, 27}`).

## Main declarations

- `Papers.arxiv_2012_13039.pi4VertexFinset`, `Papers.arxiv_2012_13039.pi4Vertices`,
  `Papers.arxiv_2012_13039.pi4Facets`, `Papers.arxiv_2012_13039.pi4Graph`,
  `Papers.arxiv_2012_13039.instDecidableRelPi4Graph`,
  `Papers.arxiv_2012_13039.pi4Complex`: simplicial representation of `PI 4`.
- `Papers.arxiv_2012_13039.tp1VertexFinset`, `Papers.arxiv_2012_13039.tp1Vertices`,
  `Papers.arxiv_2012_13039.tp1Facets`, `Papers.arxiv_2012_13039.tp1Graph`,
  `Papers.arxiv_2012_13039.instDecidableRelTp1Graph`,
  `Papers.arxiv_2012_13039.tp1Complex`: simplicial representation of `TP 1`.
- `Papers.arxiv_2012_13039.faceCount_pi4Complex`,
  `Papers.arxiv_2012_13039.faceCount_tp1Complex`: exact dimension-wise simplex counts.
- `Papers.arxiv_2012_13039.patternComponentSet`, `Papers.arxiv_2012_13039.patternRefComplex`,
  `Papers.arxiv_2012_13039.pi4Complex_le_patternRefComplex`,
  `Papers.arxiv_2012_13039.tp1Complex_le_patternRefComplex`: `43`-component reference complex
  and subcomplex inclusions.
- `Papers.arxiv_2012_13039.ncard_symmDiff_pi4Complex_tp1Complex`,
  `Papers.arxiv_2012_13039.simplicialDist_pi4Complex_tp1Complex`,
  `Papers.arxiv_2012_13039.persistenceDist_pi4Complex_tp1Complex`,
  `Papers.arxiv_2012_13039.persistenceDist_shortlex_pi4Complex_tp1Complex`: exact simplicial and
  persistence-interval distance `268`.
- `Papers.arxiv_2012_13039.patternConceptPairs`,
  `Papers.arxiv_2012_13039.patternEquivConcept`,
  `Papers.arxiv_2012_13039.patternEquivConcept_def`,
  `Papers.arxiv_2012_13039.patternEquivConcept_iff`,
  `Papers.arxiv_2012_13039.patternEquivConcept_symm_and_nontrivial`: conceptual equivalence on
  component labels.
- `Papers.arxiv_2012_13039.modelEquivPred_pi4Complex_tp1Complex`,
  `Papers.arxiv_2012_13039.modelEquivPred_tp1Complex_pi4Complex`: mutual model equivalence
  between `PI 4` and `TP 1`.

## Source correspondence

- , , , ,
   (`Main.tex`):
  `pi4VertexFinset`, `pi4Vertices`, `pi4Facets`, `pi4Graph`, `pi4Complex`, `tp1VertexFinset`,
  `tp1Vertices`, `tp1Facets`, `tp1Graph`, `tp1Complex`, `pi4Complex_le_skeleton_four`,
  `pi4Complex_le_skeleton_five`, `tp1Complex_le_skeleton_five`, `patternComponentSet`,
  `patternRefComplex`, `pi4Complex_le_patternRefComplex`, `tp1Complex_le_patternRefComplex`.
-  (`Main.tex`):
  `faceCount_pi4Complex`, `faceCount_tp1Complex`.
-  (`Main.tex`):
  `ncard_symmDiff_pi4Complex_tp1Complex`, `simplicialDist_pi4Complex_tp1Complex`,
  `persistenceDist_pi4Complex_tp1Complex`, `persistenceDist_shortlex_pi4Complex_tp1Complex`.
-  (`Main.tex`):
  `patternConceptPairs`, `patternEquivConcept`, `patternEquivConcept_symm_and_nontrivial`,
  `modelEquivPred_pi4Complex_tp1Complex`, `modelEquivPred_tp1Complex_pi4Complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13039

/-! ### Finite-face and inclusion–exclusion helpers -/

section Helpers

variable {α : Type*}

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

private lemma powerset_erase_empty_inter [DecidableEq α] (A B : Finset α) :
    (A.powerset.erase ∅) ∩ (B.powerset.erase ∅) = (A ∩ B).powerset.erase ∅ := by
  ext σ
  simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_powerset, Finset.subset_inter_iff]
  exact ⟨fun ⟨⟨hne, hA⟩, _, hB⟩ ↦ ⟨hne, hA, hB⟩, fun ⟨hne, hA, hB⟩ ↦ ⟨⟨hne, hA⟩, hne, hB⟩⟩

private lemma card_symmDiff_add_two_mul_card_inter [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hu := Finset.card_union_add_card_inter A B
  have hdisj : Disjoint (symmDiff A B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_symmDiff] at h1; rw [Finset.mem_inter] at h2
    rcases h1 with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
    · exact hnotB h2.2
    · exact hnotA h2.1
  have hunion : symmDiff A B ∪ (A ∩ B) = A ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · rintro ((⟨hA, _⟩ | ⟨hB, _⟩) | ⟨hA, _⟩)
      · exact Or.inl hA
      · exact Or.inr hB
      · exact Or.inl hA
    · rintro (hA | hB)
      · by_cases hB : x ∈ B
        · exact Or.inr ⟨hA, hB⟩
        · exact Or.inl (Or.inl ⟨hA, hB⟩)
      · by_cases hA : x ∈ A
        · exact Or.inr ⟨hA, hB⟩
        · exact Or.inl (Or.inr ⟨hB, hA⟩)
  have hsd : (symmDiff A B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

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

private lemma card_six_facets_powersetCard [DecidableEq α]
    {F1 F2 F3 F4 F5 F6 : Finset α}
    (h13 : F1 ∩ F3 ⊆ F2 ∩ F3) (h46 : F4 ∩ F6 ⊆ F5 ∩ F6)
    (hLR : (F1 ∪ F2 ∪ F3) ∩ (F4 ∪ F5 ∪ F6) ⊆ F3 ∩ F6) (m : ℕ) :
    (({F1, F2, F3, F4, F5, F6} : Finset (Finset α)).biUnion fun M ↦ M.powersetCard m).card +
        (F1 ∩ F2).card.choose m + (F2 ∩ F3).card.choose m +
        (F4 ∩ F5).card.choose m + (F5 ∩ F6).card.choose m + (F3 ∩ F6).card.choose m =
      F1.card.choose m + F2.card.choose m + F3.card.choose m +
        F4.card.choose m + F5.card.choose m + F6.card.choose m := by
  set L := F1.powersetCard m ∪ F2.powersetCard m ∪ F3.powersetCard m
  set R := F4.powersetCard m ∪ F5.powersetCard m ∪ F6.powersetCard m
  have hbi : (({F1, F2, F3, F4, F5, F6} : Finset (Finset α)).biUnion fun M ↦ M.powersetCard m) =
      L ∪ R := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, L, R, Finset.mem_union]
    tauto
  have hILR : L ∩ R = (F3 ∩ F6).powersetCard m := by
    ext σ
    simp only [L, R, Finset.mem_inter, Finset.mem_union, Finset.mem_powersetCard,
      Finset.subset_inter_iff]
    refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun ⟨⟨h3, h6⟩, hm⟩ ↦ ⟨Or.inr ⟨h3, hm⟩, Or.inr ⟨h6, hm⟩⟩⟩
    have hLu : σ ⊆ F1 ∪ F2 ∪ F3 ∧ σ.card = m := by
      rcases hL with (⟨h, hm⟩ | ⟨h, hm⟩) | ⟨h, hm⟩
      · exact ⟨h.trans (Finset.subset_union_left.trans Finset.subset_union_left), hm⟩
      · exact ⟨h.trans (Finset.subset_union_right.trans Finset.subset_union_left), hm⟩
      · exact ⟨h.trans Finset.subset_union_right, hm⟩
    have hRu : σ ⊆ F4 ∪ F5 ∪ F6 := by
      rcases hR with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · exact h.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact h.trans (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact h.trans Finset.subset_union_right
    exact ⟨Finset.subset_inter_iff.mp ((Finset.subset_inter hLu.1 hRu).trans hLR), hLu.2⟩
  have uL := card_three_facets_powersetCard h13 m
  have uR := card_three_facets_powersetCard h46 m
  have uLR := Finset.card_union_add_card_inter L R
  rw [hILR, Finset.card_powersetCard] at uLR
  change L.card + _ + _ = _ at uL
  change R.card + _ + _ = _ at uR
  rw [hbi]
  omega

private lemma supportedCliqueComplex_congr {G₁ G₂ : SimpleGraph α} {S₁ S₂ : Set α}
    (hS : S₁ = S₂) (hG : ∀ x ∈ S₁, ∀ y ∈ S₁, G₁.Adj x y ↔ G₂.Adj x y) :
    G₁.supportedCliqueComplex S₁ = G₂.supportedCliqueComplex S₂ := by
  subst hS
  refine SetLike.ext fun σ ↦ ?_
  simp only [SimpleGraph.mem_supportedCliqueComplex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsub ↦ ?_
  exact ⟨fun hcl x hx y hy hne ↦ (hG x (hsub hx) y (hsub hy)).mp (hcl hx hy hne),
    fun hcl x hx y hy hne ↦ (hG x (hsub hx) y (hsub hy)).mpr (hcl hx hy hne)⟩

private lemma card_facesFinset_eq_sum_range (F : Finset (Finset α))
    (d : ℕ) (hbound : ∀ σ ∈ F, 1 ≤ σ.card ∧ σ.card ≤ d) :
    F.card = ∑ k ∈ Finset.range d, (F.filter fun σ ↦ σ.card = k + 1).card := by
  classical
  have hpart : F = (Finset.range d).biUnion (fun k ↦ F.filter fun σ ↦ σ.card = k + 1) := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun hσ ↦ ?_, fun ⟨_, _, hσ, _⟩ ↦ hσ⟩
    have hb := hbound σ hσ
    exact ⟨σ.card - 1, by omega, hσ, by omega⟩
  conv_lhs => rw [hpart]
  refine Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun σ hi hj ↦ ?_
  rw [Finset.mem_filter] at hi hj; omega

end Helpers

/-! ### Positional-information (`PI 4`) and Turing-pattern (`TP 1`) models -/

section DevelopmentalPatterning

/-- Active component labels `{1, 2, 3, 6, 9, 10, 11, 13, 26, 40, 43}` of `PI 4` inside `Fin 44`. -/
def pi4VertexFinset : Finset (Fin 44) := {1, 2, 3, 6, 9, 10, 11, 13, 26, 40, 43}

/-- Active vertex set of `PI 4` as a `Set (Fin 44)`. -/
def pi4Vertices : Set (Fin 44) := (pi4VertexFinset : Set (Fin 44))

/-- The six maximal `5`-cliques (`4`-simplices) of `PI 4`. -/
def pi4Facets : Finset (Finset (Fin 44)) :=
  {{1, 2, 3, 6, 40}, {1, 2, 3, 40, 43}, {1, 2, 26, 40, 43},
    {9, 10, 11, 13, 40}, {9, 10, 11, 40, 43}, {9, 10, 26, 40, 43}}

/-- One-skeleton graph of `PI 4` (`33` edges spanning `pi4Facets`). -/
def pi4Graph : SimpleGraph (Fin 44) where
  Adj u v := u ≠ v ∧ ∃ M ∈ pi4Facets, u ∈ M ∧ v ∈ M
  symm := ⟨fun _ _ ⟨hne, M, hM, hu, hv⟩ ↦ ⟨hne.symm, M, hM, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of `pi4Graph.Adj`. -/
instance instDecidableRelPi4Graph : DecidableRel pi4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ M ∈ pi4Facets, u ∈ M ∧ v ∈ M))

/-- Simplicial clique complex `pi4Complex` of the positional-information annihilation model
`PI 4`. -/
def pi4Complex : PreAbstractSimplicialComplex (Fin 44) :=
  pi4Graph.supportedCliqueComplex pi4Vertices

/-- Active component labels `{1, 2, 3, 5, 27, 9, 10, 11, 12, 28, 29, 41, 43}` of `TP 1`. -/
def tp1VertexFinset : Finset (Fin 44) := {1, 2, 3, 5, 27, 9, 10, 11, 12, 28, 29, 41, 43}

/-- Active vertex set of `TP 1` as a `Set (Fin 44)`. -/
def tp1Vertices : Set (Fin 44) := (tp1VertexFinset : Set (Fin 44))

/-- The six maximal cliques (three `6`-cliques and three `5`-cliques) of `TP 1`. -/
def tp1Facets : Finset (Finset (Fin 44)) :=
  {{1, 2, 3, 5, 27, 41}, {1, 2, 3, 41, 43}, {1, 2, 28, 29, 41, 43},
    {9, 10, 11, 12, 41}, {9, 10, 11, 41, 43}, {9, 10, 28, 29, 41, 43}}

/-- One-skeleton graph of `TP 1` (`45` edges spanning `tp1Facets`). -/
def tp1Graph : SimpleGraph (Fin 44) where
  Adj u v := u ≠ v ∧ ∃ M ∈ tp1Facets, u ∈ M ∧ v ∈ M
  symm := ⟨fun _ _ ⟨hne, M, hM, hu, hv⟩ ↦ ⟨hne.symm, M, hM, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of `tp1Graph.Adj`. -/
instance instDecidableRelTp1Graph : DecidableRel tp1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ M ∈ tp1Facets, u ∈ M ∧ v ∈ M))

/-- Simplicial clique complex `tp1Complex` of the Turing-pattern activator–inhibitor model
`TP 1`. -/
def tp1Complex : PreAbstractSimplicialComplex (Fin 44) :=
  tp1Graph.supportedCliqueComplex tp1Vertices

private def pi4FacesFinset : Finset (Finset (Fin 44)) :=
  pi4Facets.biUnion fun M ↦ M.powerset.erase ∅

private def tp1FacesFinset : Finset (Finset (Fin 44)) :=
  tp1Facets.biUnion fun M ↦ M.powerset.erase ∅

private lemma mem_pi4Complex_iff_mem_pi4FacesFinset (σ : Finset (Fin 44)) :
    σ ∈ pi4Complex ↔ σ ∈ pi4FacesFinset := by
  rw [pi4Complex, SimpleGraph.mem_supportedCliqueComplex_iff, pi4FacesFinset,
    mem_biUnion_powerset_erase_empty]
  have hno_cross : ∀ x ∈ ({1, 2, 3, 6} : Finset (Fin 44)),
      ∀ y ∈ ({9, 10, 11, 13} : Finset (Fin 44)), x ≠ y ∧ ¬ pi4Graph.Adj x y := by decide
  have hc1 : ∀ z ∈ pi4VertexFinset, z ∉ ({9, 10, 11, 13} : Finset (Fin 44)) →
      (z = 6 ∨ pi4Graph.Adj 6 z) → z ∈ ({1, 2, 3, 6, 40} : Finset (Fin 44)) := by decide
  have hc2 : ∀ z ∈ pi4VertexFinset, z ∉ ({9, 10, 11, 13} : Finset (Fin 44)) → z ≠ 6 →
      (z = 3 ∨ pi4Graph.Adj 3 z) → z ∈ ({1, 2, 3, 40, 43} : Finset (Fin 44)) := by decide
  have hc3 : ∀ z ∈ pi4VertexFinset, z ∉ ({9, 10, 11, 13} : Finset (Fin 44)) → z ≠ 6 → z ≠ 3 →
      z ∈ ({1, 2, 26, 40, 43} : Finset (Fin 44)) := by decide
  have hc4 : ∀ z ∈ pi4VertexFinset, z ∉ ({1, 2, 3, 6} : Finset (Fin 44)) →
      (z = 13 ∨ pi4Graph.Adj 13 z) → z ∈ ({9, 10, 11, 13, 40} : Finset (Fin 44)) := by decide
  have hc5 : ∀ z ∈ pi4VertexFinset, z ∉ ({1, 2, 3, 6} : Finset (Fin 44)) → z ≠ 13 →
      (z = 11 ∨ pi4Graph.Adj 11 z) → z ∈ ({9, 10, 11, 40, 43} : Finset (Fin 44)) := by decide
  have hc6 : ∀ z ∈ pi4VertexFinset, z ∉ ({1, 2, 3, 6} : Finset (Fin 44)) → z ≠ 13 → z ≠ 11 →
      z ∈ ({9, 10, 26, 40, 43} : Finset (Fin 44)) := by decide
  refine and_congr_right fun _ ↦ ⟨fun ⟨hsub, hcl⟩ ↦ ?_, fun ⟨M, hM, hσM⟩ ↦ ?_⟩
  · have adj_or_eq : ∀ {a z : Fin 44}, a ∈ σ → z ∈ σ → z = a ∨ pi4Graph.Adj a z :=
      fun {a z} ha hz ↦ by
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr (hcl ha hz (Ne.symm hza))
    by_cases hleft : ∃ a ∈ σ, a ∈ ({1, 2, 3, 6} : Finset (Fin 44))
    · obtain ⟨a, haσ, haL⟩ := hleft
      have hdisj : ∀ z ∈ σ, z ∉ ({9, 10, 11, 13} : Finset (Fin 44)) := fun z hz hR ↦
        (hno_cross a haL z hR).2 (hcl haσ hz (hno_cross a haL z hR).1)
      by_cases h6 : (6 : Fin 44) ∈ σ
      · exact ⟨{1, 2, 3, 6, 40}, by simp [pi4Facets], fun z hz ↦
          hc1 z (hsub hz) (hdisj z hz) (adj_or_eq h6 hz)⟩
      · by_cases h3 : (3 : Fin 44) ∈ σ
        · exact ⟨{1, 2, 3, 40, 43}, by simp [pi4Facets], fun z hz ↦
            hc2 z (hsub hz) (hdisj z hz) (fun h ↦ h6 (h ▸ hz)) (adj_or_eq h3 hz)⟩
        · exact ⟨{1, 2, 26, 40, 43}, by simp [pi4Facets], fun z hz ↦
            hc3 z (hsub hz) (hdisj z hz) (fun h ↦ h6 (h ▸ hz)) (fun h ↦ h3 (h ▸ hz))⟩
    · have hnoL : ∀ z ∈ σ, z ∉ ({1, 2, 3, 6} : Finset (Fin 44)) := fun z hz h ↦ hleft ⟨z, hz, h⟩
      by_cases h13 : (13 : Fin 44) ∈ σ
      · exact ⟨{9, 10, 11, 13, 40}, by simp [pi4Facets], fun z hz ↦
          hc4 z (hsub hz) (hnoL z hz) (adj_or_eq h13 hz)⟩
      · by_cases h11 : (11 : Fin 44) ∈ σ
        · exact ⟨{9, 10, 11, 40, 43}, by simp [pi4Facets], fun z hz ↦
            hc5 z (hsub hz) (hnoL z hz) (fun h ↦ h13 (h ▸ hz)) (adj_or_eq h11 hz)⟩
        · exact ⟨{9, 10, 26, 40, 43}, by simp [pi4Facets], fun z hz ↦
            hc6 z (hsub hz) (hnoL z hz) (fun h ↦ h13 (h ▸ hz)) (fun h ↦ h11 (h ▸ hz))⟩
  · have hMV : ∀ M ∈ pi4Facets, M ⊆ pi4VertexFinset := by
      simp only [pi4Facets, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    exact ⟨fun z hz ↦ hMV M hM (hσM hz), fun x hx y hy hxy ↦ ⟨hxy, M, hM, hσM hx, hσM hy⟩⟩

private lemma mem_tp1Complex_iff_mem_tp1FacesFinset (σ : Finset (Fin 44)) :
    σ ∈ tp1Complex ↔ σ ∈ tp1FacesFinset := by
  rw [tp1Complex, SimpleGraph.mem_supportedCliqueComplex_iff, tp1FacesFinset,
    mem_biUnion_powerset_erase_empty]
  have hno_cross : ∀ x ∈ ({1, 2, 3, 5, 27} : Finset (Fin 44)),
      ∀ y ∈ ({9, 10, 11, 12} : Finset (Fin 44)), x ≠ y ∧ ¬ tp1Graph.Adj x y := by decide
  have ht1 : ∀ c ∈ ({5, 27} : Finset (Fin 44)), ∀ z ∈ tp1VertexFinset,
      z ∉ ({9, 10, 11, 12} : Finset (Fin 44)) → (z = c ∨ tp1Graph.Adj c z) →
      z ∈ ({1, 2, 3, 5, 27, 41} : Finset (Fin 44)) := by decide
  have ht2 : ∀ z ∈ tp1VertexFinset, z ∉ ({9, 10, 11, 12} : Finset (Fin 44)) →
      z ∉ ({5, 27} : Finset (Fin 44)) → (z = 3 ∨ tp1Graph.Adj 3 z) →
      z ∈ ({1, 2, 3, 41, 43} : Finset (Fin 44)) := by decide
  have ht3 : ∀ z ∈ tp1VertexFinset, z ∉ ({9, 10, 11, 12} : Finset (Fin 44)) →
      z ∉ ({5, 27} : Finset (Fin 44)) → z ≠ 3 →
      z ∈ ({1, 2, 28, 29, 41, 43} : Finset (Fin 44)) := by decide
  have ht4 : ∀ z ∈ tp1VertexFinset, z ∉ ({1, 2, 3, 5, 27} : Finset (Fin 44)) →
      (z = 12 ∨ tp1Graph.Adj 12 z) → z ∈ ({9, 10, 11, 12, 41} : Finset (Fin 44)) := by decide
  have ht5 : ∀ z ∈ tp1VertexFinset, z ∉ ({1, 2, 3, 5, 27} : Finset (Fin 44)) → z ≠ 12 →
      (z = 11 ∨ tp1Graph.Adj 11 z) → z ∈ ({9, 10, 11, 41, 43} : Finset (Fin 44)) := by decide
  have ht6 : ∀ z ∈ tp1VertexFinset, z ∉ ({1, 2, 3, 5, 27} : Finset (Fin 44)) → z ≠ 12 → z ≠ 11 →
      z ∈ ({9, 10, 28, 29, 41, 43} : Finset (Fin 44)) := by decide
  refine and_congr_right fun _ ↦ ⟨fun ⟨hsub, hcl⟩ ↦ ?_, fun ⟨M, hM, hσM⟩ ↦ ?_⟩
  · have adj_or_eq : ∀ {a z : Fin 44}, a ∈ σ → z ∈ σ → z = a ∨ tp1Graph.Adj a z :=
      fun {a z} ha hz ↦ by
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr (hcl ha hz (Ne.symm hza))
    by_cases hleft : ∃ a ∈ σ, a ∈ ({1, 2, 3, 5, 27} : Finset (Fin 44))
    · obtain ⟨a, haσ, haL⟩ := hleft
      have hdisj : ∀ z ∈ σ, z ∉ ({9, 10, 11, 12} : Finset (Fin 44)) := fun z hz hR ↦
        (hno_cross a haL z hR).2 (hcl haσ hz (hno_cross a haL z hR).1)
      by_cases h527 : ∃ c ∈ σ, c ∈ ({5, 27} : Finset (Fin 44))
      · obtain ⟨c, hcσ, hcS⟩ := h527
        exact ⟨{1, 2, 3, 5, 27, 41}, by simp [tp1Facets], fun z hz ↦
          ht1 c hcS z (hsub hz) (hdisj z hz) (adj_or_eq hcσ hz)⟩
      · have hnoS : ∀ z ∈ σ, z ∉ ({5, 27} : Finset (Fin 44)) := fun z hz h ↦ h527 ⟨z, hz, h⟩
        by_cases h3 : (3 : Fin 44) ∈ σ
        · exact ⟨{1, 2, 3, 41, 43}, by simp [tp1Facets], fun z hz ↦
            ht2 z (hsub hz) (hdisj z hz) (hnoS z hz) (adj_or_eq h3 hz)⟩
        · exact ⟨{1, 2, 28, 29, 41, 43}, by simp [tp1Facets], fun z hz ↦
            ht3 z (hsub hz) (hdisj z hz) (hnoS z hz) (fun h ↦ h3 (h ▸ hz))⟩
    · have hnoL : ∀ z ∈ σ, z ∉ ({1, 2, 3, 5, 27} : Finset (Fin 44)) :=
        fun z hz h ↦ hleft ⟨z, hz, h⟩
      by_cases h12 : (12 : Fin 44) ∈ σ
      · exact ⟨{9, 10, 11, 12, 41}, by simp [tp1Facets], fun z hz ↦
          ht4 z (hsub hz) (hnoL z hz) (adj_or_eq h12 hz)⟩
      · by_cases h11 : (11 : Fin 44) ∈ σ
        · exact ⟨{9, 10, 11, 41, 43}, by simp [tp1Facets], fun z hz ↦
            ht5 z (hsub hz) (hnoL z hz) (fun h ↦ h12 (h ▸ hz)) (adj_or_eq h11 hz)⟩
        · exact ⟨{9, 10, 28, 29, 41, 43}, by simp [tp1Facets], fun z hz ↦
            ht6 z (hsub hz) (hnoL z hz) (fun h ↦ h12 (h ▸ hz)) (fun h ↦ h11 (h ▸ hz))⟩
  · have hMV : ∀ M ∈ tp1Facets, M ⊆ tp1VertexFinset := by
      simp only [tp1Facets, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    exact ⟨fun z hz ↦ hMV M hM (hσM hz), fun x hx y hy hxy ↦ ⟨hxy, M, hM, hσM hx, hσM hy⟩⟩

/-- Exact dimension-wise face counts of `pi4Complex`:
`0: 11, 1: 33, 2: 43, 3: 26, 4: 6, 5: 0` (and `0` for all `k ≥ 5`). -/
theorem faceCount_pi4Complex :
    pi4Complex.faceCount 0 = 11 ∧ pi4Complex.faceCount 1 = 33 ∧
      pi4Complex.faceCount 2 = 43 ∧ pi4Complex.faceCount 3 = 26 ∧
      pi4Complex.faceCount 4 = 6 ∧ pi4Complex.faceCount 5 = 0 ∧
      ∀ k ≥ 5, pi4Complex.faceCount k = 0 := by
  have hfc : ∀ k, pi4Complex.faceCount k + 4 * Nat.choose 4 (k + 1) + Nat.choose 3 (k + 1) =
      6 * Nat.choose 5 (k + 1) := fun k ↦ by
    rw [faceCount_eq_card_of_faces_finset mem_pi4Complex_iff_mem_pi4FacesFinset, pi4FacesFinset,
      filter_card_biUnion_powerset_erase_empty]
    have u := card_six_facets_powersetCard
      (F1 := ({1, 2, 3, 6, 40} : Finset (Fin 44))) (F2 := {1, 2, 3, 40, 43})
      (F3 := {1, 2, 26, 40, 43}) (F4 := {9, 10, 11, 13, 40})
      (F5 := {9, 10, 11, 40, 43}) (F6 := {9, 10, 26, 40, 43})
      (by decide) (by decide) (by decide) (k + 1)
    have hc : ({1, 2, 3, 6, 40} : Finset (Fin 44)).card = 5 ∧
        ({1, 2, 3, 40, 43} : Finset (Fin 44)).card = 5 ∧
        ({1, 2, 26, 40, 43} : Finset (Fin 44)).card = 5 ∧
        ({9, 10, 11, 13, 40} : Finset (Fin 44)).card = 5 ∧
        ({9, 10, 11, 40, 43} : Finset (Fin 44)).card = 5 ∧
        ({9, 10, 26, 40, 43} : Finset (Fin 44)).card = 5 ∧
        (({1, 2, 3, 6, 40} : Finset (Fin 44)) ∩ {1, 2, 3, 40, 43}).card = 4 ∧
        (({1, 2, 3, 40, 43} : Finset (Fin 44)) ∩ {1, 2, 26, 40, 43}).card = 4 ∧
        (({9, 10, 11, 13, 40} : Finset (Fin 44)) ∩ {9, 10, 11, 40, 43}).card = 4 ∧
        (({9, 10, 11, 40, 43} : Finset (Fin 44)) ∩ {9, 10, 26, 40, 43}).card = 4 ∧
        (({1, 2, 26, 40, 43} : Finset (Fin 44)) ∩ {9, 10, 26, 40, 43}).card = 3 := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2] at u
    change (pi4Facets.biUnion fun M ↦ M.powersetCard (k + 1)).card + _ + _ + _ + _ + _ = _ at u
    omega
  have h0 := hfc 0; have h1 := hfc 1; have h2 := hfc 2
  have h3 := hfc 3; have h4 := hfc 4; have h5 := hfc 5
  simp only [Nat.choose] at h0 h1 h2 h3 h4 h5
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun k hk ↦ ?_⟩
  have hk' := hfc k
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)] at hk'
  omega

/-- Exact dimension-wise face counts of `tp1Complex`:
`0: 13, 1: 45, 2: 70, 3: 55, 4: 21, 5: 3` (and `0` for all `k ≥ 6`). -/
theorem faceCount_tp1Complex :
    tp1Complex.faceCount 0 = 13 ∧ tp1Complex.faceCount 1 = 45 ∧
      tp1Complex.faceCount 2 = 70 ∧ tp1Complex.faceCount 3 = 55 ∧
      tp1Complex.faceCount 4 = 21 ∧ tp1Complex.faceCount 5 = 3 ∧
      ∀ k ≥ 6, tp1Complex.faceCount k = 0 := by
  have hfc : ∀ k, tp1Complex.faceCount k + 5 * Nat.choose 4 (k + 1) =
      3 * Nat.choose 6 (k + 1) + 3 * Nat.choose 5 (k + 1) := fun k ↦ by
    rw [faceCount_eq_card_of_faces_finset mem_tp1Complex_iff_mem_tp1FacesFinset, tp1FacesFinset,
      filter_card_biUnion_powerset_erase_empty]
    have u := card_six_facets_powersetCard
      (F1 := ({1, 2, 3, 5, 27, 41} : Finset (Fin 44))) (F2 := {1, 2, 3, 41, 43})
      (F3 := {1, 2, 28, 29, 41, 43}) (F4 := {9, 10, 11, 12, 41})
      (F5 := {9, 10, 11, 41, 43}) (F6 := {9, 10, 28, 29, 41, 43})
      (by decide) (by decide) (by decide) (k + 1)
    have hc : ({1, 2, 3, 5, 27, 41} : Finset (Fin 44)).card = 6 ∧
        ({1, 2, 3, 41, 43} : Finset (Fin 44)).card = 5 ∧
        ({1, 2, 28, 29, 41, 43} : Finset (Fin 44)).card = 6 ∧
        ({9, 10, 11, 12, 41} : Finset (Fin 44)).card = 5 ∧
        ({9, 10, 11, 41, 43} : Finset (Fin 44)).card = 5 ∧
        ({9, 10, 28, 29, 41, 43} : Finset (Fin 44)).card = 6 ∧
        (({1, 2, 3, 5, 27, 41} : Finset (Fin 44)) ∩ {1, 2, 3, 41, 43}).card = 4 ∧
        (({1, 2, 3, 41, 43} : Finset (Fin 44)) ∩ {1, 2, 28, 29, 41, 43}).card = 4 ∧
        (({9, 10, 11, 12, 41} : Finset (Fin 44)) ∩ {9, 10, 11, 41, 43}).card = 4 ∧
        (({9, 10, 11, 41, 43} : Finset (Fin 44)) ∩ {9, 10, 28, 29, 41, 43}).card = 4 ∧
        (({1, 2, 28, 29, 41, 43} : Finset (Fin 44)) ∩ {9, 10, 28, 29, 41, 43}).card = 4 := by
      decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2] at u
    change (tp1Facets.biUnion fun M ↦ M.powersetCard (k + 1)).card + _ + _ + _ + _ + _ = _ at u
    omega
  have h0 := hfc 0; have h1 := hfc 1; have h2 := hfc 2
  have h3 := hfc 3; have h4 := hfc 4; have h5 := hfc 5
  simp only [Nat.choose] at h0 h1 h2 h3 h4 h5
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun k hk ↦ ?_⟩
  have hk' := hfc k
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)] at hk'
  omega

/-- Every face of `pi4Complex` has cardinality at most `5`, placing `pi4Complex` inside the
`4`-skeleton of the full simplex on `Fin 44`. -/
theorem pi4Complex_le_skeleton_four :
    pi4Complex ≤ (⊤ : PreAbstractSimplicialComplex (Fin 44)).skeleton 4 := by
  refine IsConcreteLE.le_iff.mpr fun σ hσ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_skeleton]
  refine ⟨IsConcreteLE.le_iff.mp le_top hσ, ?_⟩
  obtain ⟨_, M, hM, hsub⟩ :=
    mem_biUnion_powerset_erase_empty.mp ((mem_pi4Complex_iff_mem_pi4FacesFinset σ).mp hσ)
  have hMc : M.card ≤ 5 := by
    simp only [pi4Facets, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (Finset.card_le_card hsub).trans hMc

/-- `pi4Complex` lies inside the `5`-skeleton of the full simplex on `Fin 44`. -/
theorem pi4Complex_le_skeleton_five :
    pi4Complex ≤ (⊤ : PreAbstractSimplicialComplex (Fin 44)).skeleton 5 :=
  pi4Complex_le_skeleton_four.trans (PreAbstractSimplicialComplex.skeleton_mono le_rfl (by omega))

/-- Every face of `tp1Complex` has cardinality at most `6`, placing `tp1Complex` inside the
`5`-skeleton of the full simplex on `Fin 44`. -/
theorem tp1Complex_le_skeleton_five :
    tp1Complex ≤ (⊤ : PreAbstractSimplicialComplex (Fin 44)).skeleton 5 := by
  refine IsConcreteLE.le_iff.mpr fun σ hσ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_skeleton]
  refine ⟨IsConcreteLE.le_iff.mp le_top hσ, ?_⟩
  obtain ⟨_, M, hM, hsub⟩ :=
    mem_biUnion_powerset_erase_empty.mp ((mem_tp1Complex_iff_mem_tp1FacesFinset σ).mp hσ)
  have hMc : M.card ≤ 6 := by
    simp only [tp1Facets, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (Finset.card_le_card hsub).trans hMc

/-- Exact symmetric-difference distance $d_{\mathcal{C}}(\mathrm{PI\ 4}, \mathrm{TP\ 1}) =
|\mathrm{PI\ 4} \triangle \mathrm{TP\ 1}| = 268$. -/
theorem ncard_symmDiff_pi4Complex_tp1Complex :
    (symmDiff pi4Complex.faces tp1Complex.faces).ncard = 268 := by
  have hF_pi4 : pi4Complex.faces = (pi4FacesFinset : Set (Finset (Fin 44))) := by
    ext σ; exact mem_pi4Complex_iff_mem_pi4FacesFinset σ
  have hF_tp1 : tp1Complex.faces = (tp1FacesFinset : Set (Finset (Fin 44))) := by
    ext σ; exact mem_tp1Complex_iff_mem_tp1FacesFinset σ
  have hcard_pi4 : pi4FacesFinset.card = 119 := by
    rw [card_facesFinset_eq_sum_range pi4FacesFinset 5]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ← faceCount_eq_card_of_faces_finset mem_pi4Complex_iff_mem_pi4FacesFinset,
        faceCount_pi4Complex.1, faceCount_pi4Complex.2.1, faceCount_pi4Complex.2.2.1,
        faceCount_pi4Complex.2.2.2.1, faceCount_pi4Complex.2.2.2.2.1]
    · intro σ hσ
      have hσK : σ ∈ pi4Complex := (mem_pi4Complex_iff_mem_pi4FacesFinset σ).mpr hσ
      exact ⟨Finset.card_pos.mpr (mem_biUnion_powerset_erase_empty.mp hσ).1,
        (PreAbstractSimplicialComplex.mem_skeleton.mp (pi4Complex_le_skeleton_four hσK)).2⟩
  have hcard_tp1 : tp1FacesFinset.card = 207 := by
    rw [card_facesFinset_eq_sum_range tp1FacesFinset 6]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ← faceCount_eq_card_of_faces_finset mem_tp1Complex_iff_mem_tp1FacesFinset,
        faceCount_tp1Complex.1, faceCount_tp1Complex.2.1, faceCount_tp1Complex.2.2.1,
        faceCount_tp1Complex.2.2.2.1, faceCount_tp1Complex.2.2.2.2.1,
        faceCount_tp1Complex.2.2.2.2.2.1]
    · intro σ hσ
      have hσK : σ ∈ tp1Complex := (mem_tp1Complex_iff_mem_tp1FacesFinset σ).mpr hσ
      exact ⟨Finset.card_pos.mpr (mem_biUnion_powerset_erase_empty.mp hσ).1,
        (PreAbstractSimplicialComplex.mem_skeleton.mp (tp1Complex_le_skeleton_five hσK)).2⟩
  set C1 : Finset (Fin 44) := {1, 2, 3, 43}
  set C2 : Finset (Fin 44) := {9, 10, 11, 43}
  have hinter : pi4FacesFinset ∩ tp1FacesFinset =
      (C1.powerset.erase ∅) ∪ (C2.powerset.erase ∅) := by
    have hcom : ∀ z : Fin 44, z ∈ pi4VertexFinset → z ∈ tp1VertexFinset →
        z ∈ ({1, 2, 3, 9, 10, 11, 43} : Finset (Fin 44)) := by decide
    have hno_c : ∀ x ∈ ({1, 2, 3} : Finset (Fin 44)),
        ∀ y ∈ ({9, 10, 11} : Finset (Fin 44)), x ≠ y ∧ ¬ pi4Graph.Adj x y := by decide
    have hsub1 : ∀ z ∈ ({1, 2, 3, 9, 10, 11, 43} : Finset (Fin 44)),
        z ∉ ({9, 10, 11} : Finset (Fin 44)) → z ∈ C1 := by decide
    have hsub2 : ∀ z ∈ ({1, 2, 3, 9, 10, 11, 43} : Finset (Fin 44)),
        z ∉ ({1, 2, 3} : Finset (Fin 44)) → z ∈ C2 := by decide
    ext σ
    simp only [Finset.mem_inter, ← mem_pi4Complex_iff_mem_pi4FacesFinset,
      ← mem_tp1Complex_iff_mem_tp1FacesFinset, Finset.mem_union, Finset.mem_erase,
      Finset.mem_powerset, ← Finset.nonempty_iff_ne_empty]
    refine ⟨fun ⟨hP, hT⟩ ↦ ?_, fun hC ↦ ?_⟩
    · obtain ⟨hne, hsubP, hclP⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hP
      obtain ⟨_, hsubT, _⟩ := SimpleGraph.mem_supportedCliqueComplex_iff.mp hT
      by_cases hL : ∃ a ∈ σ, a ∈ ({1, 2, 3} : Finset (Fin 44))
      · obtain ⟨a, haσ, haL⟩ := hL
        exact Or.inl ⟨hne, fun z hz ↦ hsub1 z (hcom z (hsubP hz) (hsubT hz)) fun hR ↦
          (hno_c a haL z hR).2 (hclP haσ hz (hno_c a haL z hR).1)⟩
      · exact Or.inr ⟨hne, fun z hz ↦ hsub2 z (hcom z (hsubP hz) (hsubT hz)) fun h ↦
          hL ⟨z, hz, h⟩⟩
    · rcases hC with ⟨hne, hs1⟩ | ⟨hne, hs2⟩
      · exact ⟨(mem_pi4Complex_iff_mem_pi4FacesFinset σ).mpr (mem_biUnion_powerset_erase_empty.mpr
            ⟨hne, {1, 2, 3, 40, 43}, by simp [pi4Facets], hs1.trans (by decide)⟩),
          (mem_tp1Complex_iff_mem_tp1FacesFinset σ).mpr (mem_biUnion_powerset_erase_empty.mpr
            ⟨hne, {1, 2, 3, 41, 43}, by simp [tp1Facets], hs1.trans (by decide)⟩)⟩
      · exact ⟨(mem_pi4Complex_iff_mem_pi4FacesFinset σ).mpr (mem_biUnion_powerset_erase_empty.mpr
            ⟨hne, {9, 10, 11, 40, 43}, by simp [pi4Facets], hs2.trans (by decide)⟩),
          (mem_tp1Complex_iff_mem_tp1FacesFinset σ).mpr (mem_biUnion_powerset_erase_empty.mpr
            ⟨hne, {9, 10, 11, 41, 43}, by simp [tp1Facets], hs2.trans (by decide)⟩)⟩
  have h43 : C1 ∩ C2 = {43} := by decide
  have hC12_inter : (C1.powerset.erase ∅) ∩ (C2.powerset.erase ∅) =
      ({43} : Finset (Fin 44)).powerset.erase ∅ := by
    rw [powerset_erase_empty_inter, h43]
  have hcard_C : (C1.powerset.erase ∅).card = 15 ∧ (C2.powerset.erase ∅).card = 15 ∧
      (({43} : Finset (Fin 44)).powerset.erase ∅).card = 1 := by
    have hc : C1.card = 4 ∧ C2.card = 4 ∧ ({43} : Finset (Fin 44)).card = 1 := by decide
    simp only [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      hc.1, hc.2.1, hc.2.2]
    decide
  have uC := Finset.card_union_add_card_inter (C1.powerset.erase ∅) (C2.powerset.erase ∅)
  rw [hC12_inter, hcard_C.1, hcard_C.2.1, hcard_C.2.2] at uC
  rw [hF_pi4, hF_tp1, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  have hsd := card_symmDiff_add_two_mul_card_inter pi4FacesFinset tp1FacesFinset
  rw [hinter] at hsd
  omega

/-- Ordered pairs of developmental-patterning component labels treated as conceptually
equivalent. -/
def patternConceptPairs : Finset (Fin 44 × Fin 44) :=
  {(6, 5), (6, 27), (5, 27), (13, 12), (40, 41), (26, 28), (26, 29), (28, 29)}

/-- Symmetric conceptual-equivalence relation on `Fin 44` generated by `patternConceptPairs`. -/
def patternEquivConcept (u v : Fin 44) : Prop :=
  (u, v) ∈ patternConceptPairs ∨ (v, u) ∈ patternConceptPairs

lemma patternEquivConcept_def (u v : Fin 44) :
    patternEquivConcept u v = ((u, v) ∈ patternConceptPairs ∨ (v, u) ∈ patternConceptPairs) :=
  rfl

@[simp, grind =] theorem patternEquivConcept_iff {u v : Fin 44} :
    patternEquivConcept u v ↔ (u, v) ∈ patternConceptPairs ∨ (v, u) ∈ patternConceptPairs :=
  Iff.rfl

/-- `patternEquivConcept` is symmetric and non-universal (`¬ patternEquivConcept 1 9`). -/
theorem patternEquivConcept_symm_and_nontrivial :
    (∀ u v, patternEquivConcept u v → patternEquivConcept v u) ∧ ¬ patternEquivConcept 1 9 :=
  ⟨fun _ _ h ↦ h.symm, by rw [patternEquivConcept_iff]; decide⟩

private def piTpG1 : SimpleGraph (Fin 44) := splitGraph pi4Graph 26 28 29
private def piTpV1 : Set (Fin 44) := insert 28 (insert 29 (pi4Vertices \ {26}))
private def piTpG2 : SimpleGraph (Fin 44) := piTpG1.comap (Equiv.swap 40 41)
private def piTpV2 : Set (Fin 44) := insert 41 (piTpV1 \ {40})
private def piTpG3 : SimpleGraph (Fin 44) := piTpG2.comap (Equiv.swap 13 12)
private def piTpV3 : Set (Fin 44) := insert 12 (piTpV2 \ {13})
private def piTpG4 : SimpleGraph (Fin 44) := splitGraph piTpG3 6 5 27
private def piTpV4 : Set (Fin 44) := insert 5 (insert 27 (piTpV3 \ {6}))

private instance instDecidableRelSplitGraph {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (u c d : α) : DecidableRel (splitGraph G u c d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧
    (pairIdMap c d u x = pairIdMap c d u y ∨ G.Adj (pairIdMap c d u x) (pairIdMap c d u y))))

private instance instDecidableRelComap {α β : Type*} (G : SimpleGraph β)
    [DecidableRel G.Adj] (f : α → β) : DecidableRel (G.comap f).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (f x) (f y)))

private lemma mem_piTpV4_iff (x : Fin 44) : x ∈ piTpV4 ↔ x ∈ tp1VertexFinset := by
  have hdec : ∀ z : Fin 44,
      (z = 5 ∨ z = 27 ∨ ((z = 12 ∨ ((z = 41 ∨ ((z = 28 ∨ z = 29 ∨
        (z ∈ pi4VertexFinset ∧ z ≠ 26)) ∧ z ≠ 40)) ∧ z ≠ 13)) ∧ z ≠ 6)) ↔
        z ∈ tp1VertexFinset := by decide
  simpa [piTpV4, piTpV3, piTpV2, piTpV1, pi4Vertices] using hdec x

private lemma piTpStep4_eq_tp1Complex :
    piTpG4.supportedCliqueComplex piTpV4 = tp1Complex := by
  apply supportedCliqueComplex_congr
  · ext x; exact mem_piTpV4_iff x
  · have hadj : ∀ x ∈ tp1VertexFinset, ∀ y ∈ tp1VertexFinset,
        (splitGraph ((splitGraph pi4Graph 26 28 29).comap (Equiv.swap 40 41) |>.comap
          (Equiv.swap 13 12)) 6 5 27).Adj x y ↔ tp1Graph.Adj x y := by decide
    intro x hx y hy
    exact hadj x ((mem_piTpV4_iff x).mp hx) y ((mem_piTpV4_iff y).mp hy)

private lemma reversibleAdmissibleStep_sub_supportedCliqueComplex {α : Type*} [DecidableEq α]
    {EquivConcept : α → α → Prop} {S : Set (PreAbstractSimplicialComplex α)}
    (G : SimpleGraph α) {V : Set α} {u c : α} (hu : u ∈ V) (hc : c ∉ V \ {u})
    (hKS : G.supportedCliqueComplex V ∈ S)
    (hLS : (G.comap (Equiv.swap u c)).supportedCliqueComplex (insert c (V \ {u})) ∈ S)
    (huc : EquivConcept u c) (hcu : EquivConcept c u) :
    ReversibleAdmissibleStep EquivConcept S (G.supportedCliqueComplex V)
      ((G.comap (Equiv.swap u c)).supportedCliqueComplex (insert c (V \ {u}))) := by
  have hmap := supportedCliqueComplex_map_subMap G hu hc
  rw [← hmap] at hLS ⊢
  exact reversibleAdmissibleStep_map_subMap hKS hLS
    (by rw [vertexSet_supportedCliqueComplex]; exact hu)
    (by rw [vertexSet_supportedCliqueComplex]; exact hc) huc hcu

/-- **Model equivalence of `PI 4` and `TP 1`**: `pi4Complex` and `tp1Complex` are equivalent under
`modelEquivPred patternEquivConcept Set.univ` via four invertible admissible operations (two vertex
splits and two vertex substitutions). -/
theorem modelEquivPred_pi4Complex_tp1Complex :
    modelEquivPred patternEquivConcept Set.univ pi4Complex tp1Complex := by
  have h1 : ReversibleAdmissibleStep patternEquivConcept Set.univ
      pi4Complex (piTpG1.supportedCliqueComplex piTpV1) :=
    reversibleAdmissibleStep_split_supportedCliqueComplex pi4Graph
      (V := pi4Vertices) (u := 26) (c := 28) (d := 29)
      (by simp [pi4Vertices, pi4VertexFinset]) (by simp [pi4Vertices, pi4VertexFinset])
      (by simp [pi4Vertices, pi4VertexFinset]) (by decide) trivial trivial
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
      (by rw [patternEquivConcept_iff]; decide)
  have h2 : ReversibleAdmissibleStep patternEquivConcept Set.univ
      (piTpG1.supportedCliqueComplex piTpV1) (piTpG2.supportedCliqueComplex piTpV2) :=
    reversibleAdmissibleStep_sub_supportedCliqueComplex piTpG1 (V := piTpV1) (u := 40) (c := 41)
      (by simp [piTpV1, pi4Vertices, pi4VertexFinset])
      (by simp [piTpV1, pi4Vertices, pi4VertexFinset])
      trivial trivial
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
  have h3 : ReversibleAdmissibleStep patternEquivConcept Set.univ
      (piTpG2.supportedCliqueComplex piTpV2) (piTpG3.supportedCliqueComplex piTpV3) :=
    reversibleAdmissibleStep_sub_supportedCliqueComplex piTpG2 (V := piTpV2) (u := 13) (c := 12)
      (by simp [piTpV2, piTpV1, pi4Vertices, pi4VertexFinset])
      (by simp [piTpV2, piTpV1, pi4Vertices, pi4VertexFinset])
      trivial trivial
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
  have h4 : ReversibleAdmissibleStep patternEquivConcept Set.univ
      (piTpG3.supportedCliqueComplex piTpV3) tp1Complex := by
    rw [← piTpStep4_eq_tp1Complex]
    exact reversibleAdmissibleStep_split_supportedCliqueComplex piTpG3
      (V := piTpV3) (u := 6) (c := 5) (d := 27)
      (by simp [piTpV3, piTpV2, piTpV1, pi4Vertices, pi4VertexFinset])
      (by simp [piTpV3, piTpV2, piTpV1, pi4Vertices, pi4VertexFinset])
      (by simp [piTpV3, piTpV2, piTpV1, pi4Vertices, pi4VertexFinset])
      (by decide) trivial trivial
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
      (by rw [patternEquivConcept_iff]; decide) (by rw [patternEquivConcept_iff]; decide)
      (by rw [patternEquivConcept_iff]; decide)
  exact modelEquivPred_trans h1.modelEquivPred
    (modelEquivPred_trans h2.modelEquivPred
      (modelEquivPred_trans h3.modelEquivPred h4.modelEquivPred))

/-- Symmetric direction (`TP 1` to `PI 4`) of the developmental-patterning model equivalence. -/
theorem modelEquivPred_tp1Complex_pi4Complex :
    modelEquivPred patternEquivConcept Set.univ tp1Complex pi4Complex :=
  modelEquivPred_symm modelEquivPred_pi4Complex_tp1Complex

/-- The `43`-element set of developmental-patterning model components $\{v_1, \ldots, v_{43}\}$
embedded as nonzero elements of `Fin 44` (`fig:Fig3`). -/
def patternComponentSet : Set (Fin 44) := {i : Fin 44 | i ≠ 0}

/-- Definitional unfolding of `patternComponentSet`. -/
lemma patternComponentSet_def : patternComponentSet = {i : Fin 44 | i ≠ 0} := rfl

/-- Membership in `patternComponentSet`. -/
@[simp, grind =] theorem mem_patternComponentSet_iff {i : Fin 44} :
    i ∈ patternComponentSet ↔ i ≠ 0 := Iff.rfl

/-- The `5`-skeleton reference complex $\mathcal{R}^{(5)}$ on `patternComponentSet`. -/
def patternRefComplex : PreAbstractSimplicialComplex (Fin 44) :=
  referenceComplex patternComponentSet 5

/-- Definitional unfolding of `patternRefComplex`. -/
lemma patternRefComplex_def :
    patternRefComplex = referenceComplex patternComponentSet 5 := rfl

/-- `patternRefComplex` has finitely many faces. -/
theorem finite_faces_patternRefComplex : patternRefComplex.faces.Finite :=
  finite_faces_referenceComplex (Set.toFinite patternComponentSet) 5

/-- `pi4Complex` is a subcomplex of `patternRefComplex`. -/
theorem pi4Complex_le_patternRefComplex : pi4Complex ≤ patternRefComplex := by
  intro σ hσ
  have hsk : σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin 44)).skeleton 5 :=
    pi4Complex_le_skeleton_five hσ
  rw [PreAbstractSimplicialComplex.mem_skeleton] at hsk
  have hpi4 := SimpleGraph.mem_supportedCliqueComplex_iff.mp (show σ ∈ pi4Complex from hσ)
  change σ ∈ patternRefComplex
  rw [patternRefComplex_def, mem_referenceComplex_iff]
  refine ⟨hpi4.1, fun x hx ↦ ?_, hsk.2⟩
  have hsub : ∀ z ∈ pi4VertexFinset, z ≠ (0 : Fin 44) := by decide
  exact hsub x (hpi4.2.1 hx)

/-- `tp1Complex` is a subcomplex of `patternRefComplex`. -/
theorem tp1Complex_le_patternRefComplex : tp1Complex ≤ patternRefComplex := by
  intro σ hσ
  have hsk : σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin 44)).skeleton 5 :=
    tp1Complex_le_skeleton_five hσ
  rw [PreAbstractSimplicialComplex.mem_skeleton] at hsk
  have htp1 := SimpleGraph.mem_supportedCliqueComplex_iff.mp (show σ ∈ tp1Complex from hσ)
  change σ ∈ patternRefComplex
  rw [patternRefComplex_def, mem_referenceComplex_iff]
  refine ⟨htp1.1, fun x hx ↦ ?_, hsk.2⟩
  have hsub : ∀ z ∈ tp1VertexFinset, z ≠ (0 : Fin 44) := by decide
  exact hsub x (htp1.2.1 hx)

/-- Exact simplicial distance $d_{\mathcal{C}}(\mathrm{PI\ 4}, \mathrm{TP\ 1}) = 268$
(`tab:Distances`). -/
theorem simplicialDist_pi4Complex_tp1Complex :
    simplicialDist pi4Complex tp1Complex = 268 := by
  rw [simplicialDist_def, ncard_symmDiff_pi4Complex_tp1Complex]
  norm_num

/-- Exact persistence-interval distance $\hat{d}_{\mathcal{C}}(\mathcal{P}(\mathrm{PI\ 4}),
\mathcal{P}(\mathrm{TP\ 1})) = 268$ for every flat filtration `w` of `patternRefComplex`. -/
theorem persistenceDist_pi4Complex_tp1Complex (w : FlatFiltration patternRefComplex) :
    persistenceDist (w.persistenceIntervals pi4Complex_le_patternRefComplex)
      (w.persistenceIntervals tp1Complex_le_patternRefComplex) = 268 := by
  rw [persistenceDist_persistenceIntervals_eq_simplicialDist,
    simplicialDist_pi4Complex_tp1Complex]

/-- Exact persistence-interval distance `268` between `PI 4` and `TP 1` under the shortlex
filtration of `patternRefComplex`. -/
theorem persistenceDist_shortlex_pi4Complex_tp1Complex :
    persistenceDist
      ((shortlexFlatFiltration finite_faces_patternRefComplex).persistenceIntervals
        pi4Complex_le_patternRefComplex)
      ((shortlexFlatFiltration finite_faces_patternRefComplex).persistenceIntervals
        tp1Complex_le_patternRefComplex) = 268 :=
  persistenceDist_pi4Complex_tp1Complex (shortlexFlatFiltration finite_faces_patternRefComplex)

end DevelopmentalPatterning

end Papers.arxiv_2012_13039
