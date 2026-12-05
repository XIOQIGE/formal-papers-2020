module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Papers.arxiv_2012_03933.GeneralizedQuadrangles

/-!
# Canonical Strongly Regular Graph Models for Theorem 2.2(a)–(e)

Formalization of the five canonical strongly regular graph families occurring in Theorem
2.2(a)–(e) and Remark 6.2 of Nasmith (arXiv:2012.03933):

1. **(a) Complete graphs `K_{n-2}`**: `isSRGWith_completeGraph` and maximal independent sets.
2. **(b) Cocktail party graphs plus an isolated vertex `CP(n-3) ⊔ K₁`**: `cocktailPartyPlusIso`
   and its maximal independent triads.
3. **(c) The `(3 × 3)`-grid / rook graph `srg(9, 4, 1, 2)`**: `grid3x3Graph`, `grid21Lines`,
   self-complementarity, and `GQ(2, 1)` incidence structure.
4. **(d) The symplectic quadrangle complement `srg(15, 8, 4, 4)`**: `srg15Graph`, `W(2)` /
   `GQ(2, 2)`, and the embedded `GQ(2, 1)` subquadrangle `symplecticSubgridLines`.
5. **(e) The Schläfli graph `srg(27, 10, 1, 5)` and complement `srg(27, 16, 10, 8)`**:
   `schlafliGraph`, `schlafliLines` (`GQ(2, 4)`), and their maximal independent sets.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence

/-! ### Canonical Graph Models for Theorem 2.2(a)–(e) -/

section CanonicalModels

/-! #### (a) Complete graphs `K_{n-2}` -/

/-- The complete graph `⊤ : SimpleGraph (Fin m)` is strongly regular with parameters
`(m, m - 1, m - 2, μ)`. -/
theorem isSRGWith_completeGraph (m μ : ℕ) :
    (⊤ : SimpleGraph (Fin m)).IsSRGWith m (m - 1) (m - 2) μ := by
  simpa using SimpleGraph.IsSRGWith.top (V := Fin m) (μ := μ)

/-- For `1 ≤ m`, the maximal independent sets of `(⊤ : SimpleGraph (Fin m))` are the
singletons `{x}`. -/
theorem maximal_isIndepSet_completeGraph_iff {m : ℕ} (hm : 1 ≤ m) (S : Set (Fin m)) :
    Maximal (⊤ : SimpleGraph (Fin m)).IsIndepSet S ↔ ∃ x : Fin m, S = {x} := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  have hind : ∀ T : Set (Fin m), (⊤ : SimpleGraph (Fin m)).IsIndepSet T ↔ T.Subsingleton :=
    fun T ↦ ⟨fun h x hx y hy ↦ by_contra fun hxy ↦ h hx hy hxy ((top_adj x y).mpr hxy),
      fun h _ hx _ hy hxy ↦ (hxy (h hx hy)).elim⟩
  simp_rw [hind]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ⟨Set.subsingleton_singleton,
    fun T hT hsub y hy ↦ hT hy (hsub rfl)⟩⟩
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
  · exact absurd (hmax {⟨0, hm⟩} Set.subsingleton_singleton (by simp) rfl) (Set.notMem_empty _)
  · exact ⟨x, Set.Subset.antisymm (fun _ hy ↦ hS hy hx) (by simp [hx])⟩

/-! #### (b) Cocktail party graphs plus an isolated vertex `CP(n-3) ⊔ K₁` -/

/-- The cocktail party graph `CP(m)` disjoint union an isolated vertex:
`(SimpleGraph.cocktailPartyGraph m) ⊕g (⊥ : SimpleGraph Unit)`. -/
def cocktailPartyPlusIso (m : ℕ) : SimpleGraph ((Fin m × Bool) ⊕ Unit) :=
  SimpleGraph.cocktailPartyGraph m ⊕g (⊥ : SimpleGraph Unit)

/-- Definitional unfolding of `cocktailPartyPlusIso`. -/
theorem cocktailPartyPlusIso_def (m : ℕ) :
    cocktailPartyPlusIso m = SimpleGraph.cocktailPartyGraph m ⊕g (⊥ : SimpleGraph Unit) := by rfl

@[simp] theorem cocktailPartyPlusIso_adj_inl_inl (m : ℕ) (u v : Fin m × Bool) :
    (cocktailPartyPlusIso m).Adj (Sum.inl u) (Sum.inl v) ↔ u.1 ≠ v.1 := by
  rw [cocktailPartyPlusIso_def, SimpleGraph.sum_adj_inl, SimpleGraph.cocktailPartyGraph_adj]

@[simp] theorem not_cocktailPartyPlusIso_adj_inr_right (m : ℕ) (u : (Fin m × Bool) ⊕ Unit)
    (x : Unit) : ¬ (cocktailPartyPlusIso m).Adj u (Sum.inr x) := by
  rw [cocktailPartyPlusIso_def]; cases u with
  | inl v => exact SimpleGraph.not_adj_sum_inl_inr v x
  | inr _ => rw [SimpleGraph.sum_adj_inr]; exact id

@[simp] theorem not_cocktailPartyPlusIso_adj_inr_left (m : ℕ) (x : Unit)
    (u : (Fin m × Bool) ⊕ Unit) : ¬ (cocktailPartyPlusIso m).Adj (Sum.inr x) u :=
  fun h ↦ not_cocktailPartyPlusIso_adj_inr_right m u x h.symm

/-- Decidable adjacency for `cocktailPartyPlusIso m`. -/
instance instDecidableRelCocktailPartyPlusIsoAdj (m : ℕ) :
    DecidableRel (cocktailPartyPlusIso m).Adj := fun u v ↦ match u, v with
  | Sum.inl a, Sum.inl b =>
    decidable_of_iff (a.1 ≠ b.1) (cocktailPartyPlusIso_adj_inl_inl m a b).symm
  | Sum.inl a, Sum.inr b =>
    decidable_of_iff False ⟨False.elim, not_cocktailPartyPlusIso_adj_inr_right m (Sum.inl a) b⟩
  | Sum.inr a, u =>
    decidable_of_iff False ⟨False.elim, not_cocktailPartyPlusIso_adj_inr_left m a u⟩

/-- For `1 ≤ m`, the maximal independent sets of `cocktailPartyPlusIso m` are the `m` triads
`{Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()}` (`i : Fin m`). -/
theorem maximal_isIndepSet_cocktailPartyPlusIso_iff {m : ℕ} (hm : 1 ≤ m)
    (S : Set ((Fin m × Bool) ⊕ Unit)) :
    Maximal (cocktailPartyPlusIso m).IsIndepSet S ↔
      ∃ i : Fin m, S = {Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()} := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  have htriad : ∀ i : Fin m, (cocktailPartyPlusIso m).IsIndepSet
      {Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()} := fun i x hx y hy hxy ↦ by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at hxy ⊢
  have hsub_of : ∀ {T i} (b : Bool), (cocktailPartyPlusIso m).IsIndepSet T → Sum.inl (i, b) ∈ T →
      T ⊆ {Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()} := fun {T i} b hT hib x hx ↦ by
    rcases x with ⟨j, c⟩ | ⟨⟩
    · have hij : j = i := by_contra fun hne ↦ hT hx hib (by simp [hne])
        ((cocktailPartyPlusIso_adj_inl_inl m (j, c) (i, b)).mpr hne)
      subst hij; cases c <;> simp
    · simp
  refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸
    ⟨htriad i, fun T hT hsub ↦ hsub_of false hT (hsub (by simp))⟩⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin m, S ⊆ {Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()} := by
    by_cases hex : ∃ (i : Fin m) (b : Bool), Sum.inl (i, b) ∈ S
    · obtain ⟨i, b, hib⟩ := hex; exact ⟨i, hsub_of b hS hib⟩
    · push Not at hex; exact ⟨⟨0, hm⟩, fun x hx ↦ match x with
        | Sum.inl (j, c) => absurd hx (hex j c) | Sum.inr () => by simp⟩
  exact ⟨i, Set.Subset.antisymm hi (hmax _ (htriad i) hi)⟩

/-! #### (c) The `(3 × 3)`-grid graph `srg(9, 4, 1, 2)` and `GQ(2, 1)` -/

private lemma isSRGWith_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) {n k l m : ℕ}
    (hs : G₁.IsSRGWith n k l m) : G₂.IsSRGWith n k l m := by subst h; convert hs

/-- The `(3 × 3)`-grid (rook) graph on `Fin 3 × Fin 3`, where distinct pairs are adjacent iff they
share a row or column. -/
def grid3x3Graph : SimpleGraph (Fin 3 × Fin 3) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `grid3x3Graph`. -/
theorem grid3x3Graph_def : grid3x3Graph =
    { Adj := fun u v : Fin 3 × Fin 3 ↦ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp] theorem grid3x3Graph_adj (u v : Fin 3 × Fin 3) :
    grid3x3Graph.Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by rfl

/-- Decidable adjacency for `grid3x3Graph`. -/
instance instDecidableRelGrid3x3GraphAdj : DecidableRel grid3x3Graph.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)) (grid3x3Graph_adj u v).symm

/-- The six lines (3 rows and 3 columns) of `GQ(2, 1)` on `Fin 3 × Fin 3`. -/
def grid21Lines (l : Bool × Fin 3) : Finset (Fin 3 × Fin 3) :=
  if l.1 then Finset.univ.filter (·.1 = l.2) else Finset.univ.filter (·.2 = l.2)

/-- Definitional unfolding of `grid21Lines`. -/
theorem grid21Lines_def (l : Bool × Fin 3) : grid21Lines l =
    (if l.1 then Finset.univ.filter (·.1 = l.2) else Finset.univ.filter (·.2 = l.2)) := by rfl

@[simp] theorem mem_grid21Lines (p : Fin 3 × Fin 3) (l : Bool × Fin 3) :
    p ∈ grid21Lines l ↔ (if l.1 then p.1 = l.2 else p.2 = l.2) := by
  rw [grid21Lines_def]; cases l.1 <;> simp

/-- `grid21Lines` forms a generalized quadrangle `GQ(2, 1)`. -/
instance instIsGeneralizedQuadrangleGrid21 : IsGeneralizedQuadrangle grid21Lines 2 1 where
  lines_nonempty := ⟨(true, 0), Finset.mem_univ _⟩
  card_lines l := by rcases l with ⟨b, i⟩; rw [grid21Lines_def]; revert b i; decide
  card_pointPencil x := by
    rw [card_pointPencil_eq_sum_ite]; simp only [mem_grid21Lines]; revert x; decide
  inter_lines_subsingleton l₁ l₂ hne x hx y hy := by
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_grid21Lines] at hx hy
    rcases l₁ with ⟨b₁, i₁⟩; rcases l₂ with ⟨b₂, i₂⟩
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hx hy
    · exact absurd (congrArg (Prod.mk false) (hx.1.symm.trans hx.2)) hne
    · exact Prod.ext (hx.2.trans hy.2.symm) (hx.1.trans hy.1.symm)
    · exact Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
    · exact absurd (congrArg (Prod.mk true) (hx.1.symm.trans hx.2)) hne
  existsUnique_collinear_on_line x l hx := by
    refine ⟨if l.1 then (l.2, x.2) else (x.1, l.2), ⟨by cases hl : l.1 <;> simp [hl], ?_⟩, ?_⟩
    · rcases l with ⟨b, _⟩; cases b <;>
        [exact ⟨(true, x.1), by simp, by simp⟩; exact ⟨(false, x.2), by simp, by simp⟩]
    · rintro y ⟨hy1, ⟨bm, _⟩, hxm, hym⟩; rcases l with ⟨b, _⟩
      cases b <;> cases bm <;> simp_all [Prod.ext_iff]

/-- The collinearity graph of `grid21Lines` equals `grid3x3Graph`. -/
theorem collinearityGraph_grid21Lines : collinearityGraph grid21Lines = grid3x3Graph := by
  ext u v; rw [collinearityGraph_adj, grid3x3Graph_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨⟨b, _⟩, hu, hv⟩ ↦ by cases b <;> simp_all [Prod.ext_iff],
    fun h ↦ h.elim (fun h ↦ ⟨(true, u.1), by simp, by simp [h]⟩)
      (fun h ↦ ⟨(false, u.2), by simp, by simp [h]⟩)⟩

/-- `grid3x3Graph` is strongly regular with parameters `(9, 4, 1, 2)`. -/
theorem isSRGWith_grid3x3Graph : grid3x3Graph.IsSRGWith 9 4 1 2 := by
  classical
  exact isSRGWith_of_eq collinearityGraph_grid21Lines
    (isSRGWith_collinearityGraph grid21Lines 2 1)

/-- `grid3x3Graphᶜ` is strongly regular with parameters `(9, 4, 1, 2)`. -/
theorem isSRGWith_grid3x3Graph_compl : grid3x3Graphᶜ.IsSRGWith 9 4 1 2 := by
  simpa using isSRGWith_grid3x3Graph.compl

/-- `grid3x3Graph` is self-complementary via `(r, c) ↦ (r + c, r - c)` on `Fin 3 × Fin 3`. -/
theorem grid3x3Graph_iso_compl : Nonempty (grid3x3Graph ≃g grid3x3Graphᶜ) :=
  ⟨{ toFun := fun p ↦ (p.1 + p.2, p.1 - p.2), invFun := fun p ↦ (2 * (p.1 + p.2), 2 * (p.1 - p.2))
     left_inv := fun p ↦ by revert p; decide, right_inv := fun p ↦ by revert p; decide
     map_rel_iff' := fun {u v} ↦ by revert u v; decide }⟩

/-- The maximal independent sets of `grid3x3Graphᶜ` are the `6` lines of `grid21Lines`. -/
theorem maximal_isIndepSet_grid3x3Graph_compl (S : Set (Fin 3 × Fin 3)) :
    Maximal grid3x3Graphᶜ.IsIndepSet S ↔
      ∃ l : Bool × Fin 3, S = (grid21Lines l : Set (Fin 3 × Fin 3)) := by
  rw [← collinearityGraph_grid21Lines]
  exact maximal_isIndepSet_collinearityGraph_compl_iff (blocks := grid21Lines) (s := 2) (t := 1) S

/-! #### (d) The symplectic quadrangle complement `srg(15, 8, 4, 4)` (`W(2)` / `GQ(2, 2)`) -/

/-- Canonical model of `srg(15, 8, 4, 4)`: the complement of the collinearity graph of `W(2)`. -/
def srg15Graph : SimpleGraph (Fin 15) := (collinearityGraph symplecticW2Lines)ᶜ

/-- Definitional unfolding of `srg15Graph`. -/
theorem srg15Graph_def : srg15Graph = (collinearityGraph symplecticW2Lines)ᶜ := by rfl

@[simp] theorem srg15Graph_adj (u v : Fin 15) :
    srg15Graph.Adj u v ↔ u ≠ v ∧ ¬ Collinear symplecticW2Lines u v := by
  rw [srg15Graph_def, SimpleGraph.compl_adj, collinearityGraph_adj]; tauto

/-- Decidable adjacency for `srg15Graph`. -/
instance instDecidableRelSrg15GraphAdj : DecidableRel srg15Graph.Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ symplecticFormF2 (symplecticW2PointEquiv u).1 (symplecticW2PointEquiv v).1 ≠ 0)
    (by rw [srg15Graph_adj, collinear_symplecticW2Lines_iff])

/-- `collinearityGraph symplecticW2Lines` is strongly regular with parameters `(15, 6, 1, 3)`. -/
theorem isSRGWith_collinearityGraph_symplecticW2 :
    let _ : DecidableRel (collinearityGraph symplecticW2Lines).Adj :=
      Classical.decRel (collinearityGraph symplecticW2Lines).Adj
    (collinearityGraph symplecticW2Lines).IsSRGWith 15 6 1 3 := by
  classical
  simpa using isSRGWith_collinearityGraph symplecticW2Lines 2 2

/-- `srg15Graph` is strongly regular with parameters `(15, 8, 4, 4)`. -/
theorem isSRGWith_srg15Graph : srg15Graph.IsSRGWith 15 8 4 4 := by
  classical
  exact isSRGWith_of_eq srg15Graph_def.symm
    (by simpa using (isSRGWith_collinearityGraph_symplecticW2).compl)

/-- `W(2)` (`symplecticW2Lines`) realizes a thick `Configuration.IsGeneralizedQuadrangle`. -/
theorem configurationIsGeneralizedQuadrangle_symplecticW2 :
    Configuration.IsGeneralizedQuadrangle (Fin 15) (Line symplecticW2Lines) :=
  configurationIsGeneralizedQuadrangle_of_isGeneralizedQuadrangle
    (blocks := symplecticW2Lines) (s := 2) (t := 2) (le_refl 2) (le_refl 2)

/-- The maximal independent sets of `srg15Graph` are precisely the `15` lines of
`symplecticW2Lines`. -/
theorem maximal_isIndepSet_srg15Graph (S : Set (Fin 15)) :
    Maximal srg15Graph.IsIndepSet S ↔ ∃ l : Fin 15, S = (symplecticW2Lines l : Set (Fin 15)) := by
  rw [srg15Graph_def]
  exact maximal_isIndepSet_collinearityGraph_compl_iff
    (blocks := symplecticW2Lines) (s := 2) (t := 2) S

/-- Subquadrangle points: the `9` points of `W(2)` (`Fin 15`) with nonzero projections onto both
symplectic hyperbolic planes `{0, 1}` and `{2, 3}`. -/
def symplecticSubgridPoints : Finset (Fin 15) :=
  Finset.univ.filter fun x ↦
    (symplecticW2Vec x 0 ≠ 0 ∨ symplecticW2Vec x 1 ≠ 0) ∧
    (symplecticW2Vec x 2 ≠ 0 ∨ symplecticW2Vec x 3 ≠ 0)

/-- Definitional unfolding of `symplecticSubgridPoints`. -/
theorem symplecticSubgridPoints_def : symplecticSubgridPoints =
    Finset.univ.filter fun x ↦
      (symplecticW2Vec x 0 ≠ 0 ∨ symplecticW2Vec x 1 ≠ 0) ∧
      (symplecticW2Vec x 2 ≠ 0 ∨ symplecticW2Vec x 3 ≠ 0) := by rfl

/-- The `6` lines of `W(2)` completely contained in `symplecticSubgridPoints`. -/
def symplecticSubgridLineIndices : Finset (Fin 15) :=
  Finset.univ.filter fun l ↦ symplecticW2Lines l ⊆ symplecticSubgridPoints

/-- Definitional unfolding of `symplecticSubgridLineIndices`. -/
theorem symplecticSubgridLineIndices_def : symplecticSubgridLineIndices =
    Finset.univ.filter fun l ↦ symplecticW2Lines l ⊆ symplecticSubgridPoints := by rfl

/-- Restricted block map of the `6` subgrid lines on the `9` points `symplecticSubgridPoints`. -/
def symplecticSubgridLines (l : {l : Fin 15 // l ∈ symplecticSubgridLineIndices}) :
    Finset {x : Fin 15 // x ∈ symplecticSubgridPoints} :=
  Finset.univ.filter fun x ↦ x.1 ∈ symplecticW2Lines l.1

/-- Definitional unfolding of `symplecticSubgridLines`. -/
theorem symplecticSubgridLines_def (l : {l : Fin 15 // l ∈ symplecticSubgridLineIndices}) :
    symplecticSubgridLines l = Finset.univ.filter fun x ↦ x.1 ∈ symplecticW2Lines l.1 := by rfl

@[simp] theorem mem_symplecticSubgridLines (x : {x : Fin 15 // x ∈ symplecticSubgridPoints})
    (l : {l : Fin 15 // l ∈ symplecticSubgridLineIndices}) :
    x ∈ symplecticSubgridLines l ↔ x.1 ∈ symplecticW2Lines l.1 := by
  rw [symplecticSubgridLines_def]; simp

private lemma symplecticSubgrid_facts :
    symplecticSubgridPoints.card = 9 ∧ symplecticSubgridLineIndices.card = 6 ∧
    (∀ x ∈ symplecticSubgridPoints,
      (symplecticSubgridLineIndices.filter fun l ↦ x ∈ symplecticW2Lines l).card = 2) ∧
    (∀ a ∈ symplecticSubgridPoints, ∀ b ∈ symplecticSubgridLineIndices, a ∉ symplecticW2Lines b →
      ∃ y ∈ symplecticW2Lines b, ∃ m ∈ symplecticSubgridLineIndices,
        a ∈ symplecticW2Lines m ∧ y ∈ symplecticW2Lines m) := by
  rw [symplecticSubgridLineIndices_def, symplecticSubgridPoints_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- `symplecticSubgridPoints` has `9` points, `symplecticSubgridLineIndices` has `6` lines, and
`symplecticSubgridLines` forms an embedded `GQ(2, 1)` inside `W(2)` (`GQ(2, 2)`). -/
theorem isGeneralizedQuadrangle_symplecticSubgrid :
    symplecticSubgridPoints.card = 9 ∧ symplecticSubgridLineIndices.card = 6 ∧
    IsGeneralizedQuadrangle symplecticSubgridLines 2 1 := by
  obtain ⟨hP9, hL6, hdeg2, hex⟩ := symplecticSubgrid_facts
  have hsub_of : ∀ {l}, l ∈ symplecticSubgridLineIndices →
      symplecticW2Lines l ⊆ symplecticSubgridPoints := fun {l} hl ↦ by
    rw [symplecticSubgridLineIndices_def] at hl; exact (Finset.mem_filter.mp hl).2
  refine ⟨hP9, hL6, ⟨?_, fun ⟨l, hl⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_, fun l₁ l₂ hne x hx y hy ↦ ?_,
    fun ⟨x, hx⟩ ⟨l, hl⟩ hxl ↦ ?_⟩⟩
  · have hne : symplecticSubgridLineIndices.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨⟨hne.choose, hne.choose_spec⟩, Finset.mem_univ _⟩
  · rw [← instIsGeneralizedQuadrangleSymplecticW2.card_lines l, symplecticSubgridLines_def]
    exact Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦
        ⟨⟨y, hsub_of hl hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  · rw [show 1 + 1 = 2 from rfl, ← hdeg2 x hx]
    exact Finset.card_bij (fun l _ ↦ l.1)
      (fun l hl ↦ Finset.mem_filter.mpr ⟨l.2, (mem_symplecticSubgridLines _ _).mp
        ((mem_pointPencil _).mp hl)⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun l hl ↦ let ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        ⟨⟨l, hl1⟩, (mem_pointPencil _).mpr ((mem_symplecticSubgridLines _ _).mpr hl2), rfl⟩)
  · exact Subtype.ext <| instIsGeneralizedQuadrangleSymplecticW2.inter_lines_subsingleton
      (fun h ↦ hne (Subtype.ext h))
      ⟨(mem_symplecticSubgridLines _ _).mp hx.1, (mem_symplecticSubgridLines _ _).mp hx.2⟩
      ⟨(mem_symplecticSubgridLines _ _).mp hy.1, (mem_symplecticSubgridLines _ _).mp hy.2⟩
  · have hxl' : x ∉ symplecticW2Lines l := fun h ↦ hxl ((mem_symplecticSubgridLines _ _).mpr h)
    obtain ⟨y, hyb, m, hm, hxm, hym⟩ := hex x hx l hl hxl'
    refine ⟨⟨y, hsub_of hl hyb⟩, ⟨(mem_symplecticSubgridLines _ _).mpr hyb, ⟨m, hm⟩,
      (mem_symplecticSubgridLines _ _).mpr hxm, (mem_symplecticSubgridLines _ _).mpr hym⟩,
      fun z ⟨hzb, ⟨m', hm'⟩, hxm', hzm'⟩ ↦ Subtype.ext <|
        (instIsGeneralizedQuadrangleSymplecticW2.existsUnique_collinear_on_line x l hxl').unique
          ⟨(mem_symplecticSubgridLines z ⟨l, hl⟩).mp hzb, m',
            (mem_symplecticSubgridLines ⟨x, hx⟩ ⟨m', hm'⟩).mp hxm',
            (mem_symplecticSubgridLines z ⟨m', hm'⟩).mp hzm'⟩ ⟨hyb, m, hxm, hym⟩⟩

/-! #### (e) The Schläfli graph `srg(27, 10, 1, 5)`, `srg(27, 16, 10, 8)`, and `GQ(2, 4)` -/

/-- Canonical `27`-element vertex type `6 + 6 + 15` of the Schläfli graph. -/
abbrev SchlafliVert : Type := Fin 6 ⊕ Fin 6 ⊕ {s : Finset (Fin 6) // s.card = 2}

/-- The Schläfli graph `srg(27, 10, 1, 5)` on `SchlafliVert` (`6 + 6 + 15 = 27` vertices). -/
def schlafliGraph : SimpleGraph SchlafliVert where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr (Sum.inl j) | Sum.inr (Sum.inl j), Sum.inl i => i ≠ j
    | Sum.inl i, Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inl i => i ∈ s.1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inr (Sum.inl i) =>
        i ∈ s.1
    | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) => Disjoint s.1 t.1
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with i | i | s <;> rcases v with j | j | t <;> simp [ne_comm, disjoint_comm]⟩
  loopless := ⟨fun u ↦ by
    rcases u with i | i | s <;> [exact id; exact id;
      exact fun h ↦ by have := s.2; rw [disjoint_self.mp h] at this; simp at this]⟩

/-- Full adjacency specification of `schlafliGraph`. -/
theorem schlafliGraph_adj_iff (u v : SchlafliVert) : schlafliGraph.Adj u v ↔
    match u, v with
    | Sum.inl i, Sum.inr (Sum.inl j) | Sum.inr (Sum.inl j), Sum.inl i => i ≠ j
    | Sum.inl i, Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inl i => i ∈ s.1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inr (Sum.inl i) =>
        i ∈ s.1
    | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) => Disjoint s.1 t.1
    | _, _ => False := by rfl

@[simp] theorem schlafliGraph_adj_inl_inl (i j : Fin 6) :
    ¬ schlafliGraph.Adj (Sum.inl i) (Sum.inl j) := by rw [schlafliGraph_adj_iff]; exact id

@[simp] theorem schlafliGraph_adj_inl_inrl (i j : Fin 6) :
    schlafliGraph.Adj (Sum.inl i) (Sum.inr (Sum.inl j)) ↔ i ≠ j := by rfl

@[simp] theorem schlafliGraph_adj_inrl_inl (j i : Fin 6) :
    schlafliGraph.Adj (Sum.inr (Sum.inl j)) (Sum.inl i) ↔ i ≠ j := by rfl

@[simp] theorem schlafliGraph_adj_inrl_inrl (i j : Fin 6) :
    ¬ schlafliGraph.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by
  rw [schlafliGraph_adj_iff]; exact id

@[simp] theorem schlafliGraph_adj_inl_inrr (i : Fin 6) (s : {s : Finset (Fin 6) // s.card = 2}) :
    schlafliGraph.Adj (Sum.inl i) (Sum.inr (Sum.inr s)) ↔ i ∈ s.1 := by rfl

@[simp] theorem schlafliGraph_adj_inrr_inl (s : {s : Finset (Fin 6) // s.card = 2}) (i : Fin 6) :
    schlafliGraph.Adj (Sum.inr (Sum.inr s)) (Sum.inl i) ↔ i ∈ s.1 := by rfl

@[simp] theorem schlafliGraph_adj_inrl_inrr (i : Fin 6) (s : {s : Finset (Fin 6) // s.card = 2}) :
    schlafliGraph.Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr s)) ↔ i ∈ s.1 := by rfl

@[simp] theorem schlafliGraph_adj_inrr_inrl (s : {s : Finset (Fin 6) // s.card = 2}) (i : Fin 6) :
    schlafliGraph.Adj (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl i)) ↔ i ∈ s.1 := by rfl

@[simp] theorem schlafliGraph_adj_inrr_inrr (s t : {s : Finset (Fin 6) // s.card = 2}) :
    schlafliGraph.Adj (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inr t)) ↔ Disjoint s.1 t.1 := by rfl

/-- Decidable adjacency for `schlafliGraph`. -/
instance instDecidableRelSchlafliGraphAdj : DecidableRel schlafliGraph.Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inl j => decidable_of_iff False ⟨False.elim, schlafliGraph_adj_inl_inl i j⟩
  | Sum.inl i, Sum.inr (Sum.inl j) =>
    decidable_of_iff (i ≠ j) (schlafliGraph_adj_inl_inrl i j).symm
  | Sum.inr (Sum.inl j), Sum.inl i =>
    decidable_of_iff (i ≠ j) (schlafliGraph_adj_inrl_inl j i).symm
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
    decidable_of_iff False ⟨False.elim, schlafliGraph_adj_inrl_inrl i j⟩
  | Sum.inl i, Sum.inr (Sum.inr s) =>
    decidable_of_iff (i ∈ s.1) (schlafliGraph_adj_inl_inrr i s).symm
  | Sum.inr (Sum.inr s), Sum.inl i =>
    decidable_of_iff (i ∈ s.1) (schlafliGraph_adj_inrr_inl s i).symm
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) =>
    decidable_of_iff (i ∈ s.1) (schlafliGraph_adj_inrl_inrr i s).symm
  | Sum.inr (Sum.inr s), Sum.inr (Sum.inl i) =>
    decidable_of_iff (i ∈ s.1) (schlafliGraph_adj_inrr_inrl s i).symm
  | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) =>
    decidable_of_iff (Disjoint s.1 t.1) (schlafliGraph_adj_inrr_inrr s t).symm

/-- `schlafliGraph` is strongly regular with parameters `(27, 10, 1, 5)`. -/
theorem isSRGWith_schlafliGraph : schlafliGraph.IsSRGWith 27 10 1 5 := by
  have hcard : Fintype.card SchlafliVert = 27 := by decide
  have hcn : ∀ u v : SchlafliVert, Fintype.card (schlafliGraph.commonNeighbors u v) =
      (Finset.univ.filter fun w ↦ schlafliGraph.Adj u w ∧ schlafliGraph.Adj v w).card :=
    fun u v ↦ by rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; congr 1; ext; simp
  refine ⟨hcard, fun u ↦ ?_, fun u v huv ↦ by rw [hcn]; revert u v huv; decide,
    fun u v hne hna ↦ by rw [hcn]; revert u v hne hna; decide⟩
  rw [← card_neighborFinset_eq_degree,
    show schlafliGraph.neighborFinset u = Finset.univ.filter (schlafliGraph.Adj u) by ext; simp]
  revert u; decide

/-- `schlafliGraphᶜ` is strongly regular with parameters `(27, 16, 10, 8)`. -/
theorem isSRGWith_schlafliGraph_compl : schlafliGraphᶜ.IsSRGWith 27 16 10 8 := by
  simpa using isSRGWith_schlafliGraph.compl

/-- The `45` lines (triangles) of the generalized quadrangle `GQ(2, 4)` inside `schlafliGraph`. -/
abbrev SchlafliLine : Type := {T : Finset SchlafliVert // schlafliGraph.IsNClique 3 T}

/-- Line-to-point-set map for the `45` triangles of `schlafliGraph`. -/
def schlafliLines (T : SchlafliLine) : Finset SchlafliVert := T.1

/-- Definitional unfolding of `schlafliLines`. -/
theorem schlafliLines_def (T : SchlafliLine) : schlafliLines T = T.1 := by rfl

@[simp] theorem mem_schlafliLines (v : SchlafliVert) (T : SchlafliLine) :
    v ∈ schlafliLines T ↔ v ∈ T.1 := by rfl

/-- `schlafliLines` forms a generalized quadrangle `GQ(2, 4)`. -/
instance instIsGeneralizedQuadrangleSchlafli : IsGeneralizedQuadrangle schlafliLines 2 4 :=
  (isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 4) isSRGWith_schlafliGraph).1

/-- The collinearity graph of `schlafliLines` equals `schlafliGraph`. -/
theorem collinearityGraph_schlafliLines : collinearityGraph schlafliLines = schlafliGraph :=
  (isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 4) isSRGWith_schlafliGraph).2.1

/-- `schlafliGraph` has `45` triangles (`GQ(2, 4)` lines). -/
theorem card_schlafliLine : Fintype.card SchlafliLine = 45 :=
  (isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 4) isSRGWith_schlafliGraph).2.2

/-- `schlafliLines` realizes a thick `Configuration.IsGeneralizedQuadrangle`. -/
theorem configurationIsGeneralizedQuadrangle_schlafli :
    Configuration.IsGeneralizedQuadrangle SchlafliVert (Line schlafliLines) :=
  configurationIsGeneralizedQuadrangle_of_isGeneralizedQuadrangle
    (blocks := schlafliLines) (s := 2) (t := 4) (le_refl 2) (by decide)

/-- The maximal independent sets of `schlafliGraphᶜ` are precisely the `45` triangles
`schlafliLines T`. -/
theorem maximal_isIndepSet_schlafliGraph_compl (S : Set SchlafliVert) :
    Maximal schlafliGraphᶜ.IsIndepSet S ↔
      ∃ T : SchlafliLine, S = (schlafliLines T : Set SchlafliVert) := by
  rw [← collinearityGraph_schlafliLines]
  exact maximal_isIndepSet_collinearityGraph_compl_iff
    (blocks := schlafliLines) (s := 2) (t := 4) S

end CanonicalModels

end Papers.arxiv_2012_03933
