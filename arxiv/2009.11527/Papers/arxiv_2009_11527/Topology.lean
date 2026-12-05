module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Elser nuclei sum
   revisited", arXiv:2009.11527 (v9), https://arxiv.org/abs/2009.11527v9, DOI:
   https://doi.org/10.46298/dmtcs.7012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseCollapse
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseMatching
public import Papers.arxiv_2009_11527.Defs
public import Papers.arxiv_2009_11527.ElserSum
public import Papers.arxiv_2009_11527.VertexAndVariants
import Mathlib.Data.Finset.Card
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Topological Viewpoint, Discrete Morse Collapsibility, and Open Questions (`arXiv:2009.11527v9`)

This module formalizes Section 5 ("The topological viewpoint") and Section 6 ("Open questions") of
Darij Grinberg, *The Elser nuclei sum revisited* (`arXiv:2009.11527v9`), proving discrete Morse
collapsibility of inclusion-preserving shade complexes on arbitrary ground sets, Kozlov
simplicial collapsibility and contractibility corollaries on finite ground sets, the multigraph
edge- and vertex-infection specializations, the `K_4` simplicial-complex example, Alexander duals,
and the multi-vertex complex `𝒜_U`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_11527.isCompleteMatching_iff_set`,
  `Papers.arxiv_2009_11527.isCompleteFinsetMatching_iff_finset`,
  `Papers.arxiv_2009_11527.eq_of_mem_inter_of_sdiff_singleton_setCovers`: bridges between the
  paper's matching predicates and `PaperLib` discrete Morse matchings, plus deletion-cover
  rigidity.
- `Papers.arxiv_2009_11527.shadeComplex`, `Papers.arxiv_2009_11527.isDownClosed_shadeComplex`,
  `Papers.arxiv_2009_11527.exists_isAcyclicMatching_shadeComplex`,
  `Papers.arxiv_2009_11527.isMorseCollapsible_shadeComplex`,
  `Papers.arxiv_2009_11527.isMorseCollapsible_dualShadeComplex`: general inclusion-preserving
  shade-complex collapsibility on arbitrary ground sets and the inclusion-reversing dual variant.
- `Papers.arxiv_2009_11527.shadeComplexFinset`, `Papers.arxiv_2009_11527.shadePreComplex`,
  `Papers.arxiv_2009_11527.collapsible_shadePreComplex`,
  `Papers.arxiv_2009_11527.contractibleSpace_shadePreComplex`,
  `Papers.arxiv_2009_11527.reducedEulerChar_shadePreComplex_eq_zero`: finite simplicial-complex
  collapsibility, contractibility, and Euler characteristic corollaries via Kozlov's theorem.
- `Papers.arxiv_2009_11527.edgeShadeSubComplex`, `Papers.arxiv_2009_11527.edgeShadeComplex`,
  `Papers.arxiv_2009_11527.isDownClosed_edgeShadeComplex`,
  `Papers.arxiv_2009_11527.isMorseCollapsible_edgeShadeComplex`,
  `Papers.arxiv_2009_11527.collapsible_edgeShadePreComplex`,
  `Papers.arxiv_2009_11527.contractibleSpace_edgeShadePreComplex`,
  `Papers.arxiv_2009_11527.vertexShadeSubComplex`,
  `Papers.arxiv_2009_11527.isMorseCollapsible_vertexShadeComplex`: edge-infection and
  vertex-infection simplicial complexes and collapsibility theorems.
- `Papers.arxiv_2009_11527.example53Graph`,
  `Papers.arxiv_2009_11527.mem_edgeShadeComplex_example53Graph_iff`,
  `Papers.arxiv_2009_11527.isMorseCollapsible_example53Graph`: the `K_4` graph and its exact
  non-pandemic simplicial complex (triangle `{b, d, f}` with three pendant edges `{a, d}`,
  `{b, e}`, `{c, f}`).
- `Papers.arxiv_2009_11527.alexanderDualSet`,
  `Papers.arxiv_2009_11527.alexanderDualSet_edgeShadeSubComplex`,
  `Papers.arxiv_2009_11527.multiVertexEdgeShadeSubComplex`,
  `Papers.arxiv_2009_11527.multiVertexEdgeShadeComplex`,
  `Papers.arxiv_2009_11527.isDownClosed_multiVertexEdgeShadeSubComplex`,
  `Papers.arxiv_2009_11527.alexanderDualSet_multiVertexEdgeShadeSubComplex`: combinatorial
  Alexander duals and the multi-vertex simplicial complex `𝒜_U`.

## Source correspondence

- `elsersum-journal.tex` (`def.matchings`, `lem.elser-coll.lem`):
  reuses `Set.IsDownClosed`, `Finset.IsDownClosed`, `Set.IsAcyclicMatching`,
  `Finset.IsAcyclicMatching`, `Set.IsMorseCollapsible`, `Finset.IsMorseCollapsible`,
  `PreAbstractSimplicialComplex.collapsible_iff_isMorseCollapsible`, and
  `PreAbstractSimplicialComplex.contractibleSpace_of_isMorseCollapsible`; adds
  `isCompleteMatching_iff_set`, `isCompleteFinsetMatching_iff_finset`, and
  `eq_of_mem_inter_of_sdiff_singleton_setCovers`.
- `elsersum-journal.tex` (`thm.Shade.coll` and Section 5 remarks):
  `shadeComplex`, `isDownClosed_shadeComplex`, `exists_isAcyclicMatching_shadeComplex`,
  `isMorseCollapsible_shadeComplex`, `isMorseCollapsible_dualShadeComplex`, `shadeComplexFinset`,
  `shadePreComplex`, `collapsible_shadePreComplex`, `contractibleSpace_shadePreComplex`,
  `reducedEulerChar_shadePreComplex_eq_zero`, `eulerChar_shadePreComplex_eq_one`,
  `elser_shadeComplexFinset_sum_eq_zero`.
- `elsersum-journal.tex` (`prop.elser-sc`, `eq.prop.elser-sc.A=`,
  `thm.elser-coll`, Section 5 Example and vertex-infection remark): `edgeShadeSubComplex`,
  `edgeShadeComplex`, `isDownClosed_edgeShadeSubComplex`, `isDownClosed_edgeShadeComplex`,
  `isMorseCollapsible_edgeShadeSubComplex`, `isMorseCollapsible_edgeShadeComplex`,
  `collapsible_edgeShadePreComplex`, `contractibleSpace_edgeShadePreComplex`,
  `reducedEulerChar_edgeShadePreComplex_eq_zero`, `vertexShadeSubComplex`, `vertexShadeComplex`,
  `isDownClosed_vertexShadeSubComplex`, `isMorseCollapsible_vertexShadeSubComplex`,
  `isDownClosed_vertexShadeComplex`, `isMorseCollapsible_vertexShadeComplex`, `example53Graph`,
  `mem_edgeShadeComplex_example53Graph_iff`, `isMorseCollapsible_example53Graph`.
- `elsersum-journal.tex` (Section 6, `quest.elser-dual`,
  `quest.elser-multi`): `alexanderDualSet`, `isDownClosed_alexanderDualSet`,
  `alexanderDualSet_alexanderDualSet`, `alexanderDualSet_shadeComplex`,
  `alexanderDual_shadeComplexFinset`, `alexanderDualSet_edgeShadeSubComplex`,
  `multiVertexEdgeShadeSubComplex`, `multiVertexEdgeShadeComplex`,
  `multiVertexEdgeShadeSubComplex_eq_biUnion`, `isDownClosed_multiVertexEdgeShadeSubComplex`,
  `isDownClosed_multiVertexEdgeShadeComplex`, `alexanderDualSet_multiVertexEdgeShadeSubComplex`,
  `mem_alexanderDualSet_multiVertexEdgeShadeSubComplex_univ_iff`.
-/

public section

namespace Papers.arxiv_2009_11527

open scoped Graph

/-! ### Bridges to `PaperLib` discrete Morse matchings and deletion-cover rigidity -/

section MatchingBridges

variable {E : Type*}

/-- The paper's `IsCompleteMatching` coincides with `Set.IsCompleteMatching`. -/
theorem isCompleteMatching_iff_set {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} :
    IsCompleteMatching 𝒜 μ ↔ Set.IsCompleteMatching 𝒜 μ := Iff.rfl

/-- The paper's `IsCompleteFinsetMatching` coincides with `Finset.IsCompleteMatching`. -/
theorem isCompleteFinsetMatching_iff_finset {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsCompleteFinsetMatching 𝒜 μ ↔ Finset.IsCompleteMatching 𝒜 μ := Iff.rfl

/-- Deletion-cover rigidity (`lem.elser-coll.lem`): if `u ∈ X ∩ Y` and `X \ {u} ≺ Y`, then
`X = Y`. -/
theorem eq_of_mem_inter_of_sdiff_singleton_setCovers {X Y : Set E} {u : E}
    (hu : u ∈ X ∩ Y) (hcov : SetCovers (X \ {u}) Y) : X = Y :=
  Set.eq_of_mem_inter_of_sdiff_singleton_covBy hu (setCovers_iff_covBy.mp hcov)

end MatchingBridges

/-! ### General inclusion-preserving shade complexes and Morse collapsibility -/

section ShadeComplex

variable {E : Type*}

/-- The non-covering shade complex `{F : Set E | ¬ G ⊆ Shade F}` associated to a shade map `Shade`
and target subset `G : Set E`. -/
def shadeComplex (Shade : Set E → Set E) (G : Set E) : Set (Set E) :=
  {F : Set E | ¬ G ⊆ Shade F}

theorem shadeComplex_def (Shade : Set E → Set E) (G : Set E) :
    shadeComplex Shade G = {F : Set E | ¬ G ⊆ Shade F} := by rfl

@[simp, grind =] theorem mem_shadeComplex_iff {Shade : Set E → Set E} {G F : Set E} :
    F ∈ shadeComplex Shade G ↔ ¬ G ⊆ Shade F := Iff.rfl

/-- Part (a) of `thm.Shade.coll`: for any inclusion-preserving map `Shade : Set E → Set E` and any
subset `G : Set E`, `shadeComplex Shade G` is down-closed (a simplicial complex). -/
theorem isDownClosed_shadeComplex {Shade : Set E → Set E} (hinc : IsInclusionPreserving Shade)
    (G : Set E) : Set.IsDownClosed (shadeComplex Shade G) :=
  Set.isDownClosed_iff.mpr fun _ _ hP hQP hG ↦
    hP (hG.trans ((isInclusionPreserving_iff_monotone.mp hinc) hQP))

private lemma monotone_chain_cycle_eq {α : Type*} {n : ℕ} (hn : 0 < n) {f : Fin n → Set α}
    (hstep : ∀ i : Fin n, f i ⊆ f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) :
    ∀ k : ℕ, (hk : k < n) → f ⟨0, hn⟩ ⊆ f ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro _; exact Set.Subset.rfl
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hnext := hstep ⟨m, hm'⟩
    have hmod : (⟨(m + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    rw [hmod] at hnext
    exact (ih hm').trans hnext

/-- Relative acyclic matching engine: if `U, G : Set E` satisfy `G ⊆ U` and `Shade` is monotone
and toggle-invariant on subsets of `U`, then `{F ⊆ U | ¬ G ⊆ Shade F}` admits an acyclic complete
matching. -/
theorem exists_isAcyclicMatching_not_subset_shade {U G : Set E} (hG : G ⊆ U)
    {Shade : Set E → Set E}
    (hinc : ∀ ⦃A B : Set E⦄, A ⊆ U → B ⊆ U → A ⊆ B → Shade A ⊆ Shade B)
    (htog : ∀ ⦃F : Set E⦄, F ⊆ U → ∀ ⦃u : E⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F) :
    ∃ μ : {F : Set E | F ⊆ U ∧ ¬ G ⊆ Shade F} → {F : Set E | F ⊆ U ∧ ¬ G ⊆ Shade F},
      Set.IsAcyclicMatching {F : Set E | F ⊆ U ∧ ¬ G ⊆ Shade F} μ := by
  classical
  let 𝒜 : Set (Set E) := {F : Set E | F ⊆ U ∧ ¬ G ⊆ Shade F}
  let wf : WellFounded (WellOrderingRel (α := E)) := IsWellOrder.wf
  let ε : 𝒜 → E := fun F ↦ wf.min (G \ Shade F.1) (Set.not_subset.mp F.2.2)
  have hε_mem : ∀ F : 𝒜, ε F ∈ G \ Shade F.1 := fun F ↦
    wf.min_mem (G \ Shade F.1) (Set.not_subset.mp F.2.2)
  have hε_eq_of_shade_eq : ∀ {F₁ F₂ : 𝒜}, Shade F₁.1 = Shade F₂.1 → ε F₁ = ε F₂ := by
    intro F₁ F₂ hEq
    dsimp only [ε]
    congr 1
    rw [hEq]
  have hShade_union : ∀ F : 𝒜, Shade (F.1 ∪ {ε F}) = Shade F.1 := fun F ↦
    (htog F.2.1 (hε_mem F).1 (hε_mem F).2).1
  have hShade_sdiff : ∀ F : 𝒜, Shade (F.1 \ {ε F}) = Shade F.1 := fun F ↦
    (htog F.2.1 (hε_mem F).1 (hε_mem F).2).2
  let μ : 𝒜 → 𝒜 := fun F ↦
    if ε F ∈ F.1 then
      ⟨F.1 \ {ε F}, Set.sdiff_subset.trans F.2.1, fun hsub ↦ F.2.2 (hShade_sdiff F ▸ hsub)⟩
    else
      ⟨F.1 ∪ {ε F}, Set.union_subset F.2.1 (Set.singleton_subset_iff.mpr (hG (hε_mem F).1)),
        fun hsub ↦ F.2.2 (hShade_union F ▸ hsub)⟩
  have hShade_μ : ∀ F : 𝒜, Shade (μ F).1 = Shade F.1 := fun F ↦ by
    by_cases hmem : ε F ∈ F.1
    · simp only [μ, hmem, ↓reduceIte]; exact hShade_sdiff F
    · simp only [μ, hmem, ↓reduceIte]; exact hShade_union F
  have hε_μ : ∀ F : 𝒜, ε (μ F) = ε F := fun F ↦ hε_eq_of_shade_eq (hShade_μ F)
  have hcomp : Set.IsCompleteMatching 𝒜 μ := by
    refine Set.isCompleteMatching_iff.mpr ⟨fun F ↦ Subtype.ext ?_, fun F ↦ ?_⟩
    · by_cases hmem : ε F ∈ F.1
      · have hnot : ε (μ F) ∉ (μ F).1 := by
          rw [hε_μ F]; simp only [μ, hmem, ↓reduceIte, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have h1 : (μ (μ F)).1 = (μ F).1 ∪ {ε (μ F)} := by simp only [μ, hnot, ↓reduceIte]
        rw [h1, hε_μ F]; simp only [μ, hmem, ↓reduceIte]
        exact Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hmem)
      · have hin : ε (μ F) ∈ (μ F).1 := by
          rw [hε_μ F]; simp only [μ, hmem, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff]
          exact Or.inr trivial
        have h1 : (μ (μ F)).1 = (μ F).1 \ {ε (μ F)} := by simp only [μ, hin, ↓reduceIte]
        rw [h1, hε_μ F]; simp only [μ, hmem, ↓reduceIte]
        exact Set.union_sdiff_cancel_right
          (Set.disjoint_iff.mp (Set.disjoint_singleton_right.mpr hmem))
    · by_cases hmem : ε F ∈ F.1
      · refine Or.inl (setCovers_iff_covBy.mp (setCovers_iff.mpr ⟨ε F, ?_, ?_⟩))
        · simp [μ, hmem]
        · simp only [μ, hmem, ↓reduceIte]
          exact (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hmem)).symm
      · refine Or.inr (setCovers_iff_covBy.mp (setCovers_iff.mpr ⟨ε F, ?_, ?_⟩))
        · simp [μ, hmem]
        · simp only [μ, hmem, ↓reduceIte]
  refine ⟨μ, Set.isAcyclicMatching_iff.mpr ⟨hcomp, fun n hn B hB_inj hB_up hB_cyc ↦ ?_⟩⟩
  have hε_in : ∀ i : Fin n, ε (B i) ∈ (B i).1 := fun i ↦ by
    by_contra hnot
    have hμ_eq : (μ (B i)).1 = (B i).1 ∪ {ε (B i)} := by simp only [μ, hnot, ↓reduceIte]
    have hcov := hB_up i
    rw [hμ_eq] at hcov
    exact (Set.ssubset_insert hnot).not_gt (Set.union_singleton ▸ hcov.lt)
  have hμ_eq_sdiff : ∀ i : Fin n, (μ (B i)).1 = (B i).1 \ {ε (B i)} := fun i ↦ by
    simp only [μ, hε_in i, ↓reduceIte]
  -- Claim 1: `Shade (B i) ⊆ Shade (B ((i + 1) % n))` for every `i : Fin n`.
  have hclaim1 : ∀ i : Fin n,
      Shade (B i).1 ⊆ Shade (B ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 := fun i ↦ by
    rw [← hShade_μ (B i)]
    exact hinc (μ (B i)).2.1 (B _).2.1 (hB_cyc i).le
  -- Circular chain of inclusions yields `Shade (B (n - 1)) = Shade (B 0)`.
  have hpos : 0 < n := by omega
  have hlast_lt : n - 1 < n := Nat.sub_lt hpos Nat.one_pos
  have hsub0 : Shade (B ⟨0, hpos⟩).1 ⊆ Shade (B ⟨n - 1, hlast_lt⟩).1 :=
    monotone_chain_cycle_eq hpos (f := fun i ↦ Shade (B i).1) hclaim1 (n - 1) hlast_lt
  have hsub1 : Shade (B ⟨n - 1, hlast_lt⟩).1 ⊆ Shade (B ⟨0, hpos⟩).1 := by
    have hwrap := hclaim1 ⟨n - 1, hlast_lt⟩
    have hmod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨0, hpos⟩ :=
      Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
    rwa [hmod] at hwrap
  have hShade_eq : Shade (B ⟨n - 1, hlast_lt⟩).1 = Shade (B ⟨0, hpos⟩).1 :=
    Set.Subset.antisymm hsub1 hsub0
  let u : E := ε (B ⟨n - 1, hlast_lt⟩)
  have hu_eq : u = ε (B ⟨0, hpos⟩) := hε_eq_of_shade_eq hShade_eq
  have hu_inter : u ∈ (B ⟨n - 1, hlast_lt⟩).1 ∩ (B ⟨0, hpos⟩).1 :=
    ⟨hε_in ⟨n - 1, hlast_lt⟩, hu_eq ▸ hε_in ⟨0, hpos⟩⟩
  have hcov_wrap : (B ⟨n - 1, hlast_lt⟩).1 \ {u} ⋖ (B ⟨0, hpos⟩).1 := by
    have hcyc := hB_cyc ⟨n - 1, hlast_lt⟩
    have hmod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨0, hpos⟩ :=
      Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
    rw [hmod, hμ_eq_sdiff ⟨n - 1, hlast_lt⟩] at hcyc
    exact hcyc
  have hB_eq : B ⟨n - 1, hlast_lt⟩ = B ⟨0, hpos⟩ :=
    Subtype.ext (Set.eq_of_mem_inter_of_sdiff_singleton_covBy hu_inter hcov_wrap)
  have hidx_ne : (⟨n - 1, hlast_lt⟩ : Fin n) ≠ ⟨0, hpos⟩ := by
    intro hEq
    have hval : n - 1 = 0 := congrArg Fin.val hEq
    omega
  exact hidx_ne (hB_inj hB_eq)

/-- Existence of an acyclic complete matching on `shadeComplex Shade G` for any inclusion-preserving
shade map `Shade : Set E → Set E` on an arbitrary ground set `E`. -/
theorem exists_isAcyclicMatching_shadeComplex {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E) :
    ∃ μ : shadeComplex Shade G → shadeComplex Shade G,
      Set.IsAcyclicMatching (shadeComplex Shade G) μ := by
  have hEq : {F : Set E | F ⊆ Set.univ ∧ ¬ G ⊆ Shade F} = shadeComplex Shade G := by
    ext F; simp [shadeComplex_def]
  rw [← hEq]
  exact exists_isAcyclicMatching_not_subset_shade (Set.subset_univ G)
    (fun _ _ _ _ hAB ↦ (isInclusionPreserving_iff_monotone.mp hinc) hAB)
    (fun _ _ _ _ hu ↦ ⟨hS.union_singleton hu, hS.sdiff_singleton hu⟩)

/-- Part (b) of `thm.Shade.coll`: for any arbitrary set `E`, any inclusion-preserving shade map
`Shade : Set E → Set E`, and any subset `G : Set E`, `shadeComplex Shade G` is Morse-collapsible.
-/
theorem isMorseCollapsible_shadeComplex {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E) :
    Set.IsMorseCollapsible (shadeComplex Shade G) :=
  Set.isMorseCollapsible_iff.mpr
    ⟨isDownClosed_shadeComplex hinc G, exists_isAcyclicMatching_shadeComplex hS hinc G⟩

/-- Inclusion-reversing variant of `thm.Shade.coll`: if `Shade : Set E → Set E` is an
inclusion-reversing shade map, then `{F : Set E | ¬ G ⊆ Shade Fᶜ}` (= `shadeComplex (dualShade
Shade) G`) is a Morse-collapsible simplicial complex. -/
theorem isMorseCollapsible_dualShadeComplex {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hrev : IsInclusionReversing Shade) (G : Set E) :
    Set.IsMorseCollapsible (shadeComplex (dualShade Shade) G) :=
  isMorseCollapsible_shadeComplex (isShadeMap_iff_isShadeMap_dualShade.mp hS)
    (isInclusionPreserving_iff_isInclusionReversing_dualShade.mpr
      (by rwa [dualShade_dualShade])) G

/-- Explicit complement characterization of `shadeComplex (dualShade Shade) G`. -/
theorem shadeComplex_dualShade_eq (Shade : Set E → Set E) (G : Set E) :
    shadeComplex (dualShade Shade) G = {F : Set E | ¬ G ⊆ Shade Fᶜ} := by
  ext F; simp [shadeComplex_def]

end ShadeComplex

/-! ### Finite simplicial complexes, Kozlov collapsibility, contractibility, and Euler sums -/

section FiniteShadeComplex

variable {E : Type*}

/-- Finite-subset form of `shadeComplex Shade G` on a finite ground type `E`. -/
noncomputable def shadeComplexFinset [Fintype E]
    (Shade : Set E → Set E) (G : Set E) : Finset (Finset E) :=
  @Finset.filter _ (fun F : Finset E ↦ ¬ G ⊆ Shade (F : Set E)) (Classical.decPred _) Finset.univ

theorem shadeComplexFinset_def [Fintype E]
    (Shade : Set E → Set E) (G : Set E) :
    shadeComplexFinset Shade G =
      @Finset.filter _ (fun F : Finset E ↦ ¬ G ⊆ Shade (F : Set E)) (Classical.decPred _)
        Finset.univ := by rfl

@[simp, grind =] theorem mem_shadeComplexFinset_iff [Fintype E]
    {Shade : Set E → Set E} {G : Set E} {F : Finset E} :
    F ∈ shadeComplexFinset Shade G ↔ ¬ G ⊆ Shade (F : Set E) := by
  rw [shadeComplexFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ F)

/-- Set-coercion image of `shadeComplexFinset Shade G` equals `shadeComplex Shade G`. -/
theorem image_coe_shadeComplexFinset [Fintype E]
    (Shade : Set E → Set E) (G : Set E) :
    (((↑) : Finset E → Set E) '' (shadeComplexFinset Shade G : Set (Finset E))) =
      shadeComplex Shade G := by
  classical
  ext S
  simp only [Set.mem_image, Finset.mem_coe, mem_shadeComplexFinset_iff, mem_shadeComplex_iff]
  exact ⟨fun ⟨F, hF, hFS⟩ ↦ hFS ▸ hF, fun hS ↦ ⟨S.toFinset, by simpa using hS, Set.coe_toFinset S⟩⟩

/-- `shadeComplexFinset Shade G` is down-closed whenever `Shade` is inclusion-preserving. -/
theorem isDownClosed_shadeComplexFinset [Fintype E] {Shade : Set E → Set E}
    (hinc : IsInclusionPreserving Shade) (G : Set E) :
    Finset.IsDownClosed (shadeComplexFinset Shade G) :=
  Finset.isDownClosed_iff_set.mpr
    (by rw [image_coe_shadeComplexFinset]; exact isDownClosed_shadeComplex hinc G)

/-- `shadeComplexFinset Shade G` is Morse-collapsible whenever `Shade` is an inclusion-preserving
shade map on a finite type `E`. -/
theorem isMorseCollapsible_shadeComplexFinset [Fintype E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E) :
    Finset.IsMorseCollapsible (shadeComplexFinset Shade G) := by
  classical
  exact Finset.isMorseCollapsible_iff_set.mpr
    (by rw [image_coe_shadeComplexFinset]; exact isMorseCollapsible_shadeComplex hS hinc G)

/-- The `PreAbstractSimplicialComplex` formed by the nonempty faces of `shadeComplexFinset Shade G`
for an inclusion-preserving `Shade`. -/
noncomputable def shadePreComplex [Fintype E] (Shade : Set E → Set E) (G : Set E)
    (hinc : IsInclusionPreserving Shade) : PreAbstractSimplicialComplex E :=
  (isDownClosed_shadeComplexFinset hinc G).toPreAbstractSimplicialComplex

theorem shadePreComplex_def [Fintype E] (Shade : Set E → Set E) (G : Set E)
    (hinc : IsInclusionPreserving Shade) :
    shadePreComplex Shade G hinc =
      (isDownClosed_shadeComplexFinset hinc G).toPreAbstractSimplicialComplex := by rfl

theorem mem_shadePreComplex_iff [Fintype E]
    {Shade : Set E → Set E} {G : Set E} {hinc : IsInclusionPreserving Shade} {σ : Finset E} :
    σ ∈ shadePreComplex Shade G hinc ↔ σ.Nonempty ∧ ¬ G ⊆ Shade (σ : Set E) := by
  rw [shadePreComplex_def, Finset.IsDownClosed.mem_toPreAbstractSimplicialComplex_iff,
    mem_shadeComplexFinset_iff]

/-- The face set of `shadePreComplex Shade G hinc` is finite. -/
theorem faces_finite_shadePreComplex [Fintype E] (Shade : Set E → Set E)
    (G : Set E) (hinc : IsInclusionPreserving Shade) :
    (shadePreComplex Shade G hinc).faces.Finite :=
  (isDownClosed_shadeComplexFinset hinc G).faces_finite_toPreAbstractSimplicialComplex

/-- Whenever `¬ G ⊆ Shade ∅`, the augmented faces of `shadePreComplex Shade G hinc` coincide with
`shadeComplexFinset Shade G`. -/
theorem augFaces_shadePreComplex [Fintype E] [DecidableEq E] {Shade : Set E → Set E} {G : Set E}
    (hinc : IsInclusionPreserving Shade) (h0 : ¬ G ⊆ Shade ∅) :
    (shadePreComplex Shade G hinc).augFaces (faces_finite_shadePreComplex Shade G hinc) =
      shadeComplexFinset Shade G :=
  (isDownClosed_shadeComplexFinset hinc G).augFaces_toPreAbstractSimplicialComplex
    (mem_shadeComplexFinset_iff.mpr (by simpa using h0))

/-- Via Kozlov's discrete Morse collapsibility theorem, whenever `shadePreComplex Shade G hinc` is
nonempty (`≠ ⊥`), it is classically collapsible in `PreAbstractSimplicialComplex`. -/
theorem collapsible_shadePreComplex [Fintype E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E)
    (hne : shadePreComplex Shade G hinc ≠ ⊥) :
    (shadePreComplex Shade G hinc).Collapsible := by
  classical
  have h0 : ¬ G ⊆ Shade ∅ := by
    by_contra hsub
    apply hne
    ext σ
    refine ⟨fun hσ ↦ ?_, fun hbot ↦ False.elim hbot⟩
    exact False.elim ((mem_shadePreComplex_iff.mp hσ).2
      (hsub.trans ((isInclusionPreserving_iff_monotone.mp hinc) (Set.empty_subset _))))
  refine (PaperLib.PreAbstractSimplicialComplex.collapsible_iff_isMorseCollapsible
    (faces_finite_shadePreComplex Shade G hinc) hne).mpr ?_
  rw [augFaces_shadePreComplex hinc h0]
  exact isMorseCollapsible_shadeComplexFinset hS hinc G

/-- Geometric contractibility corollary: the polyhedron of any nonempty `shadePreComplex` inside
the full simplex realization on `E` is contractible. -/
theorem contractibleSpace_shadePreComplex [Fintype E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E)
    (hne : shadePreComplex Shade G hinc ≠ ⊥) :
    ContractibleSpace
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex E) //
        x.1.support ∈ shadePreComplex Shade G hinc} := by
  have hle : shadePreComplex Shade G hinc ≤
      (⊤ : AbstractSimplicialComplex E).toPreAbstractSimplicialComplex := fun σ hσ ↦
    (TauCeti.AbstractSimplicialComplex.mem_top_iff).mpr (mem_shadePreComplex_iff.mp hσ).1
  exact (collapsible_shadePreComplex hS hinc G hne).contractibleSpace hle

/-- Reduced Euler characteristic of `shadePreComplex Shade G hinc` vanishes when `¬ G ⊆ Shade ∅`.
-/
theorem reducedEulerChar_shadePreComplex_eq_zero [Fintype E]
    {Shade : Set E → Set E} (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade)
    {G : Set E} (h0 : ¬ G ⊆ Shade ∅) :
    (shadePreComplex Shade G hinc).reducedEulerChar = 0 := by
  classical
  refine PreAbstractSimplicialComplex.reducedEulerChar_eq_zero_of_isMorseCollapsible
    (faces_finite_shadePreComplex Shade G hinc) ?_
  rw [augFaces_shadePreComplex hinc h0]
  exact isMorseCollapsible_shadeComplexFinset hS hinc G

/-- Euler characteristic of `shadePreComplex Shade G hinc` equals `1` whenever `¬ G ⊆ Shade ∅`. -/
theorem eulerChar_shadePreComplex_eq_one [Fintype E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) {G : Set E} (h0 : ¬ G ⊆ Shade ∅) :
    (shadePreComplex Shade G hinc).eulerChar = 1 := by
  classical
  refine PreAbstractSimplicialComplex.eulerChar_eq_one_of_isMorseCollapsible
    (faces_finite_shadePreComplex Shade G hinc) ?_
  rw [augFaces_shadePreComplex hinc h0]
  exact isMorseCollapsible_shadeComplexFinset hS hinc G

/-- Direct alternating-sum cancellation on `shadeComplexFinset Shade G` deduced from its Morse
collapsibility. -/
theorem elser_shadeComplexFinset_sum_eq_zero [Fintype E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hinc : IsInclusionPreserving Shade) (G : Set E) :
    ∑ F ∈ shadeComplexFinset Shade G, (-1 : ℤ) ^ F.card = 0 := by
  classical
  obtain ⟨_, _, hμ⟩ :=
    Finset.isMorseCollapsible_iff.mp (isMorseCollapsible_shadeComplexFinset hS hinc G)
  exact Finset.sum_neg_one_pow_card_eq_zero_of_isCompleteMatching
    (Finset.isAcyclicMatching_iff.mp hμ).1

end FiniteShadeComplex

/-! ### Edge- and vertex-infection simplicial complexes (`prop.elser-sc`, `thm.elser-coll`) -/

section GraphShadeComplexes

variable {V E : Type*}

/-- Subtype-carrier edge-infection simplicial complex `{F : Set E(Γ) | ¬ G ⊆ edgeShadeSub Γ v F}`.
-/
def edgeShadeSubComplex (Γ : Graph V E) (v : V) (G : Set E(Γ)) : Set (Set E(Γ)) :=
  shadeComplex (edgeShadeSub Γ v) G

theorem edgeShadeSubComplex_def (Γ : Graph V E) (v : V) (G : Set E(Γ)) :
    edgeShadeSubComplex Γ v G = shadeComplex (edgeShadeSub Γ v) G := by rfl

@[simp, grind =] theorem mem_edgeShadeSubComplex_iff {Γ : Graph V E} {v : V} {G F : Set E(Γ)} :
    F ∈ edgeShadeSubComplex Γ v G ↔ ¬ G ⊆ edgeShadeSub Γ v F := Iff.rfl

/-- Subset-carrier edge-infection simplicial complex `{F ⊆ E(Γ) | ¬ G ⊆ edgeShade Γ v F}`
(`eq.prop.elser-sc.A=`). -/
def edgeShadeComplex (Γ : Graph V E) (v : V) (G : Set E) : Set (Set E) :=
  {F : Set E | F ⊆ E(Γ) ∧ ¬ G ⊆ edgeShade Γ v F}

theorem edgeShadeComplex_def (Γ : Graph V E) (v : V) (G : Set E) :
    edgeShadeComplex Γ v G = {F : Set E | F ⊆ E(Γ) ∧ ¬ G ⊆ edgeShade Γ v F} := by rfl

theorem mem_edgeShadeComplex_iff {Γ : Graph V E} {v : V} {G F : Set E} :
    F ∈ edgeShadeComplex Γ v G ↔ F ⊆ E(Γ) ∧ ¬ G ⊆ edgeShade Γ v F := Iff.rfl

/-- Proposition `prop.elser-sc` (subtype form): `edgeShadeSubComplex Γ v G` is a simplicial
complex. -/
theorem isDownClosed_edgeShadeSubComplex (Γ : Graph V E) (v : V) (G : Set E(Γ)) :
    Set.IsDownClosed (edgeShadeSubComplex Γ v G) :=
  isDownClosed_shadeComplex (isInclusionPreserving_edgeShadeSub Γ v) G

/-- Proposition `prop.elser-sc` (ambient-subset form): `edgeShadeComplex Γ v G` is a simplicial
complex. -/
theorem isDownClosed_edgeShadeComplex (Γ : Graph V E) (v : V) (G : Set E) :
    Set.IsDownClosed (edgeShadeComplex Γ v G) :=
  Set.isDownClosed_iff.mpr fun _ _ hP hQP ↦
    ⟨hQP.trans hP.1, fun hG ↦ hP.2 (hG.trans (edgeShade_mono hQP))⟩

/-- Theorem `thm.elser-coll` (subtype form): `edgeShadeSubComplex Γ v G` is Morse-collapsible. -/
theorem isMorseCollapsible_edgeShadeSubComplex (Γ : Graph V E) (v : V) (G : Set E(Γ)) :
    Set.IsMorseCollapsible (edgeShadeSubComplex Γ v G) :=
  isMorseCollapsible_shadeComplex (isShadeMap_edgeShadeSub Γ v)
    (isInclusionPreserving_edgeShadeSub Γ v) G

/-- Theorem `thm.elser-coll` (ambient-subset form): for any `G ⊆ E(Γ)`, `edgeShadeComplex Γ v G`
is Morse-collapsible. -/
theorem isMorseCollapsible_edgeShadeComplex (Γ : Graph V E) (v : V) {G : Set E}
    (hG : G ⊆ E(Γ)) : Set.IsMorseCollapsible (edgeShadeComplex Γ v G) :=
  Set.isMorseCollapsible_iff.mpr
    ⟨isDownClosed_edgeShadeComplex Γ v G,
      exists_isAcyclicMatching_not_subset_shade hG
        (fun _ _ _ _ hAB ↦ edgeShade_mono hAB)
        (fun _ _ _ _ hu ↦
          ⟨edgeShade_union_singleton_of_notMem hu, edgeShade_sdiff_singleton_of_notMem hu⟩)⟩

/-- Finite `PreAbstractSimplicialComplex` of non-covering edge subsets on `E(Γ)`. -/
noncomputable def edgeShadePreComplex (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    (G : Set E(Γ)) : PreAbstractSimplicialComplex E(Γ) :=
  shadePreComplex (edgeShadeSub Γ v) G (isInclusionPreserving_edgeShadeSub Γ v)

theorem edgeShadePreComplex_def (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    (G : Set E(Γ)) :
    edgeShadePreComplex Γ v G =
      shadePreComplex (edgeShadeSub Γ v) G (isInclusionPreserving_edgeShadeSub Γ v) := by rfl

theorem mem_edgeShadePreComplex_iff (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    {G : Set E(Γ)} {σ : Finset E(Γ)} :
    σ ∈ edgeShadePreComplex Γ v G ↔ σ.Nonempty ∧ ¬ G ⊆ edgeShadeSub Γ v (σ : Set E(Γ)) := by
  rw [edgeShadePreComplex_def, mem_shadePreComplex_iff]

/-- Classical simplicial collapsibility (`PreAbstractSimplicialComplex.Collapsible`) of
`edgeShadePreComplex Γ v G` whenever it is nonempty. -/
theorem collapsible_edgeShadePreComplex (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    (G : Set E(Γ)) (hne : edgeShadePreComplex Γ v G ≠ ⊥) :
    (edgeShadePreComplex Γ v G).Collapsible :=
  collapsible_shadePreComplex (isShadeMap_edgeShadeSub Γ v)
    (isInclusionPreserving_edgeShadeSub Γ v) G hne

/-- Geometric contractibility of the polyhedron of `edgeShadePreComplex Γ v G` whenever it is
nonempty. -/
theorem contractibleSpace_edgeShadePreComplex (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    (G : Set E(Γ)) (hne : edgeShadePreComplex Γ v G ≠ ⊥) :
    ContractibleSpace
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex E(Γ)) //
        x.1.support ∈ edgeShadePreComplex Γ v G} :=
  contractibleSpace_shadePreComplex (isShadeMap_edgeShadeSub Γ v)
    (isInclusionPreserving_edgeShadeSub Γ v) G hne

/-- Vanishing of the reduced Euler characteristic of `edgeShadePreComplex Γ v G` whenever
`¬ G ⊆ edgeShadeSub Γ v ∅`. -/
theorem reducedEulerChar_edgeShadePreComplex_eq_zero (Γ : Graph V E) (v : V) [Fintype E(Γ)]
    {G : Set E(Γ)} (h0 : ¬ G ⊆ edgeShadeSub Γ v ∅) :
    (edgeShadePreComplex Γ v G).reducedEulerChar = 0 :=
  reducedEulerChar_shadePreComplex_eq_zero (isShadeMap_edgeShadeSub Γ v)
    (isInclusionPreserving_edgeShadeSub Γ v) h0

/-- Subtype-carrier vertex-infection simplicial complex on `V(Γ) \ {v}`. -/
def vertexShadeSubComplex (Γ : Graph V E) (v : V) (G : Set ↥(V(Γ) \ {v})) :
    Set (Set ↥(V(Γ) \ {v})) :=
  shadeComplex (vertexShadeSub Γ v) G

theorem vertexShadeSubComplex_def (Γ : Graph V E) (v : V) (G : Set ↥(V(Γ) \ {v})) :
    vertexShadeSubComplex Γ v G = shadeComplex (vertexShadeSub Γ v) G := by rfl

@[simp, grind =] theorem mem_vertexShadeSubComplex_iff {Γ : Graph V E} {v : V}
    {G F : Set ↥(V(Γ) \ {v})} :
    F ∈ vertexShadeSubComplex Γ v G ↔ ¬ G ⊆ vertexShadeSub Γ v F := Iff.rfl

/-- Ambient-subset vertex-infection simplicial complex `{F ⊆ V(Γ) \ {v} | ¬ G ⊆ vertexShade Γ v F}`.
-/
def vertexShadeComplex (Γ : Graph V E) (v : V) (G : Set V) : Set (Set V) :=
  {F : Set V | F ⊆ V(Γ) \ {v} ∧ ¬ G ⊆ vertexShade Γ v F}

theorem vertexShadeComplex_def (Γ : Graph V E) (v : V) (G : Set V) :
    vertexShadeComplex Γ v G = {F : Set V | F ⊆ V(Γ) \ {v} ∧ ¬ G ⊆ vertexShade Γ v F} := by rfl

theorem mem_vertexShadeComplex_iff {Γ : Graph V E} {v : V} {G F : Set V} :
    F ∈ vertexShadeComplex Γ v G ↔ F ⊆ V(Γ) \ {v} ∧ ¬ G ⊆ vertexShade Γ v F := Iff.rfl

/-- Vertex-infection analogue of Proposition `prop.elser-sc` (subtype form). -/
theorem isDownClosed_vertexShadeSubComplex (Γ : Graph V E) (v : V) (G : Set ↥(V(Γ) \ {v})) :
    Set.IsDownClosed (vertexShadeSubComplex Γ v G) :=
  isDownClosed_shadeComplex (isInclusionPreserving_vertexShadeSub Γ v) G

/-- Vertex-infection analogue of Theorem `thm.elser-coll` (subtype form). -/
theorem isMorseCollapsible_vertexShadeSubComplex (Γ : Graph V E) (v : V) (G : Set ↥(V(Γ) \ {v})) :
    Set.IsMorseCollapsible (vertexShadeSubComplex Γ v G) :=
  isMorseCollapsible_shadeComplex (isShadeMap_vertexShadeSub Γ v)
    (isInclusionPreserving_vertexShadeSub Γ v) G

/-- Vertex-infection analogue of Proposition `prop.elser-sc` (ambient-subset form). -/
theorem isDownClosed_vertexShadeComplex (Γ : Graph V E) (v : V) (G : Set V) :
    Set.IsDownClosed (vertexShadeComplex Γ v G) :=
  Set.isDownClosed_iff.mpr fun _ _ hP hQP ↦
    ⟨hQP.trans hP.1, fun hG ↦ hP.2 (hG.trans (vertexShade_mono hQP))⟩

/-- Vertex-infection analogue of Theorem `thm.elser-coll` (ambient-subset form). -/
theorem isMorseCollapsible_vertexShadeComplex (Γ : Graph V E) (v : V) {G : Set V}
    (hG : G ⊆ V(Γ) \ {v}) : Set.IsMorseCollapsible (vertexShadeComplex Γ v G) :=
  Set.isMorseCollapsible_iff.mpr
    ⟨isDownClosed_vertexShadeComplex Γ v G,
      exists_isAcyclicMatching_not_subset_shade hG
        (fun _ _ _ _ hAB ↦ vertexShade_mono hAB)
        (fun _ _ _ _ hu ↦
          ⟨vertexShade_union_singleton_of_notMem hu, vertexShade_sdiff_singleton_of_notMem hu⟩)⟩

end GraphShadeComplexes

/-! ### Section 5 `K_4` simplicial-complex example -/

section Example53

/-- Endpoint map of the `K_4` graph in Section 5 (`0 = v`, `1, 2, 3` the remaining three vertices;
edges `0 = a = (0,1)`, `1 = b = (1,2)`, `2 = c = (0,2)`, `3 = d = (2,3)`, `4 = e = (0,3)`,
`5 = f = (1,3)`). -/
def example53Ends : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 3)
  | 4 => s(0, 3)
  | 5 => s(1, 3)

theorem example53Ends_def :
    example53Ends 0 = s(0, 1) ∧ example53Ends 1 = s(1, 2) ∧ example53Ends 2 = s(0, 2) ∧
      example53Ends 3 = s(2, 3) ∧ example53Ends 4 = s(0, 3) ∧ example53Ends 5 = s(1, 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `K_4` graph from the Section 5 example, with distinguished vertex `v = 0`. -/
def example53Graph : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  IsLink e x y := s(x, y) = example53Ends e
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.trans h₂.symm)).imp And.left And.left
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by
      fin_cases e
      · exact ⟨0, 1, rfl⟩
      · exact ⟨1, 2, rfl⟩
      · exact ⟨0, 2, rfl⟩
      · exact ⟨2, 3, rfl⟩
      · exact ⟨0, 3, rfl⟩
      · exact ⟨1, 3, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

theorem example53Graph_def :
    V(example53Graph) = Set.univ ∧ E(example53Graph) = Set.univ ∧
      ∀ e x y, example53Graph.IsLink e x y ↔ s(x, y) = example53Ends e :=
  ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

@[simp, grind =] theorem vertexSet_example53Graph : V(example53Graph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_example53Graph : E(example53Graph) = Set.univ := by rfl
@[simp, grind =] theorem example53Graph_isLink {e : Fin 6} {x y : Fin 4} :
    example53Graph.IsLink e x y ↔ s(x, y) = example53Ends e := by rfl

private lemma example53_walk_stays {F : Set (Fin 6)} {R : Set (Fin 4)}
    (hclosed : ∀ ⦃e : Fin 6⦄, e ∈ F → ∀ ⦃x y : Fin 4⦄, example53Graph.IsLink e x y →
      x ∈ R → y ∈ R)
    {x y : Fin 4} (p : example53Graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∈ F) (hx : x ∈ R) :
    y ∈ R := by
  induction p with
  | nil => exact hx
  | cons e h q ih => exact ih (fun e' he' ↦ hp e' (by simp [he'])) (hclosed (hp e (by simp)) h hx)

private lemma example53Graph_inc_iff {e : Fin 6} {u : Fin 4} :
    example53Graph.Inc e u ↔ u ∈ example53Ends e := by
  constructor
  · rintro ⟨z, h⟩
    have hm : u ∈ (s(u, z) : Sym2 (Fin 4)) := Sym2.mem_mk_left u z
    rwa [example53Graph_isLink.mp h] at hm
  · intro hu
    exact ⟨Sym2.Mem.other hu, example53Graph_isLink.mpr (Sym2.other_spec hu)⟩

private lemma example53_edgeInfects_of_walk {F : Set (Fin 6)} {e : Fin 6} {u : Fin 4}
    (hu : u ∈ example53Ends e) (p : example53Graph.Walk 0 u) (hp : ∀ e' ∈ p.edges, e' ∈ F) :
    EdgeInfects example53Graph 0 F e :=
  edgeInfects_iff.mpr ⟨u, example53Graph_inc_iff.mpr hu,
    exists_isEdgePath_iff_exists_walk.mpr ⟨p, hp⟩⟩

private lemma example53_not_edgeInfects_of_closed {F : Set (Fin 6)} {R : Set (Fin 4)} {e : Fin 6}
    (h0 : (0 : Fin 4) ∈ R)
    (hclosed : ∀ ⦃e' : Fin 6⦄, e' ∈ F → ∀ ⦃x y : Fin 4⦄, example53Graph.IsLink e' x y →
      x ∈ R → y ∈ R)
    (hdisj : ∀ u ∈ R, u ∉ example53Ends e) : ¬ EdgeInfects example53Graph 0 F e := by
  intro hinf
  obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp hinf
  have huR : u ∈ R := example53_walk_stays hclosed p (isEdgePath_iff.mp hp).2 h0
  exact hdisj u huR (example53Graph_inc_iff.mp hinc)

/-- Exact facet classification for the Section 5 `K_4` example: for `G = E`, the non-pandemic
simplicial complex `edgeShadeComplex example53Graph 0 Set.univ` consists precisely of the subsets
of `{b, d, f} = {1, 3, 5}`, `{a, d} = {0, 3}`, `{b, e} = {1, 4}`, and `{c, f} = {2, 5}`. -/
theorem mem_edgeShadeComplex_example53Graph_iff {F : Set (Fin 6)} :
    F ∈ edgeShadeComplex example53Graph 0 Set.univ ↔
      F ⊆ ({1, 3, 5} : Set (Fin 6)) ∨ F ⊆ ({0, 3} : Set (Fin 6)) ∨
        F ⊆ ({1, 4} : Set (Fin 6)) ∨ F ⊆ ({2, 5} : Set (Fin 6)) := by
  have hl0 : example53Graph.IsLink 0 0 1 := rfl
  have hl1 : example53Graph.IsLink 1 1 2 := rfl
  have hl2 : example53Graph.IsLink 2 0 2 := rfl
  have hl3 : example53Graph.IsLink 3 2 3 := rfl
  have hl4 : example53Graph.IsLink 4 0 3 := rfl
  have hl5 : example53Graph.IsLink 5 1 3 := rfl
  have hpan_of_reach : ∀ {A : Set (Fin 6)},
      (∃ p : example53Graph.Walk 0 1, ∀ e ∈ p.edges, e ∈ A) →
      (∃ p : example53Graph.Walk 0 2, ∀ e ∈ p.edges, e ∈ A) →
      Set.univ ⊆ edgeShade example53Graph 0 A := fun ⟨p1, hp1⟩ ⟨p2, hp2⟩ e _ ↦ by
    refine mem_edgeShade_iff.mpr ?_
    fin_cases e
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p1 hp1
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p2 hp2
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p1 hp1
  have hpan_13 : ∀ {A : Set (Fin 6)},
      (∃ p : example53Graph.Walk 0 1, ∀ e ∈ p.edges, e ∈ A) →
      (∃ p : example53Graph.Walk 0 3, ∀ e ∈ p.edges, e ∈ A) →
      Set.univ ⊆ edgeShade example53Graph 0 A := fun ⟨p1, hp1⟩ ⟨p3, hp3⟩ e _ ↦ by
    refine mem_edgeShade_iff.mpr ?_
    fin_cases e
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p1 hp1
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p3 hp3
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p1 hp1
  have hpan_23 : ∀ {A : Set (Fin 6)},
      (∃ p : example53Graph.Walk 0 2, ∀ e ∈ p.edges, e ∈ A) →
      (∃ p : example53Graph.Walk 0 3, ∀ e ∈ p.edges, e ∈ A) →
      Set.univ ⊆ edgeShade example53Graph 0 A := fun ⟨p2, hp2⟩ ⟨p3, hp3⟩ e _ ↦ by
    refine mem_edgeShade_iff.mpr ?_
    fin_cases e
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p2 hp2
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p2 hp2
    · exact example53_edgeInfects_of_walk (by decide) .nil (by simp)
    · exact example53_edgeInfects_of_walk (by decide) p3 hp3
  constructor
  · intro hF
    have hnot : ¬ Set.univ ⊆ edgeShade example53Graph 0 F := (mem_edgeShadeComplex_iff.mp hF).2
    by_cases h0 : (0 : Fin 6) ∈ F
    · by_cases h1 : (1 : Fin 6) ∈ F
      · exact (hnot (hpan_of_reach ⟨hl0.toWalk, by simp [h0]⟩
          ⟨.cons 0 hl0 hl1.toWalk, by simp [h0, h1]⟩)).elim
      · by_cases h2 : (2 : Fin 6) ∈ F
        · exact (hnot (hpan_of_reach ⟨hl0.toWalk, by simp [h0]⟩
            ⟨hl2.toWalk, by simp [h2]⟩)).elim
        · by_cases h4 : (4 : Fin 6) ∈ F
          · exact (hnot (hpan_13 ⟨hl0.toWalk, by simp [h0]⟩ ⟨hl4.toWalk, by simp [h4]⟩)).elim
          · by_cases h5 : (5 : Fin 6) ∈ F
            · exact (hnot (hpan_13 ⟨hl0.toWalk, by simp [h0]⟩
                ⟨.cons 0 hl0 hl5.toWalk, by simp [h0, h5]⟩)).elim
            · right; left; intro e he
              fin_cases e
              · exact Or.inl rfl
              · exact (h1 he).elim
              · exact (h2 he).elim
              · exact Or.inr rfl
              · exact (h4 he).elim
              · exact (h5 he).elim
    · by_cases h2 : (2 : Fin 6) ∈ F
      · by_cases h1 : (1 : Fin 6) ∈ F
        · exact (hnot (hpan_of_reach ⟨.cons 2 hl2 hl1.symm.toWalk, by simp [h1, h2]⟩
            ⟨hl2.toWalk, by simp [h2]⟩)).elim
        · by_cases h3 : (3 : Fin 6) ∈ F
          · exact (hnot (hpan_23 ⟨hl2.toWalk, by simp [h2]⟩
              ⟨.cons 2 hl2 hl3.toWalk, by simp [h2, h3]⟩)).elim
          · by_cases h4 : (4 : Fin 6) ∈ F
            · exact (hnot (hpan_23 ⟨hl2.toWalk, by simp [h2]⟩ ⟨hl4.toWalk, by simp [h4]⟩)).elim
            · right; right; right; intro e he
              fin_cases e
              · exact (h0 he).elim
              · exact (h1 he).elim
              · exact Or.inl rfl
              · exact (h3 he).elim
              · exact (h4 he).elim
              · exact Or.inr rfl
      · by_cases h4 : (4 : Fin 6) ∈ F
        · by_cases h3 : (3 : Fin 6) ∈ F
          · exact (hnot (hpan_23 ⟨.cons 4 hl4 hl3.symm.toWalk, by simp [h3, h4]⟩
              ⟨hl4.toWalk, by simp [h4]⟩)).elim
          · by_cases h5 : (5 : Fin 6) ∈ F
            · exact (hnot (hpan_13 ⟨.cons 4 hl4 hl5.symm.toWalk, by simp [h4, h5]⟩
                ⟨hl4.toWalk, by simp [h4]⟩)).elim
            · right; right; left; intro e he
              fin_cases e
              · exact (h0 he).elim
              · exact Or.inl rfl
              · exact (h2 he).elim
              · exact (h3 he).elim
              · exact Or.inr rfl
              · exact (h5 he).elim
        · left; intro e he
          fin_cases e
          · exact (h0 he).elim
          · exact Or.inl rfl
          · exact (h2 he).elim
          · exact Or.inr (Or.inl rfl)
          · exact (h4 he).elim
          · exact Or.inr (Or.inr rfl)
  · rintro (hsub | hsub | hsub | hsub)
    · refine mem_edgeShadeComplex_iff.mpr ⟨Set.subset_univ _, fun hall ↦ ?_⟩
      have h1 : EdgeInfects example53Graph 0 F 1 := mem_edgeShade_iff.mp (hall (Set.mem_univ 1))
      exact example53_not_edgeInfects_of_closed (R := {0}) (by simp)
        (fun e he x y hl hx ↦ by
          have he' := hsub he
          simp only [Set.mem_singleton_iff] at hx
          subst hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
          rcases he' with rfl | rfl | rfl <;>
            simp [example53Graph_isLink, example53Ends] at hl)
        (fun u hu ↦ by simp only [Set.mem_singleton_iff] at hu; subst hu; decide) h1
    · refine mem_edgeShadeComplex_iff.mpr ⟨Set.subset_univ _, fun hall ↦ ?_⟩
      have h3 : EdgeInfects example53Graph 0 F 3 := mem_edgeShade_iff.mp (hall (Set.mem_univ 3))
      exact example53_not_edgeInfects_of_closed (R := {0, 1}) (by simp)
        (fun e he x y hl hx ↦ by
          have he' := hsub he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he' hx ⊢
          rcases he' with rfl | rfl <;> rcases hx with rfl | rfl <;>
            simp [example53Graph_isLink, example53Ends] at hl <;>
            simp [hl])
        (fun u hu ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> decide) h3
    · refine mem_edgeShadeComplex_iff.mpr ⟨Set.subset_univ _, fun hall ↦ ?_⟩
      have h1 : EdgeInfects example53Graph 0 F 1 := mem_edgeShade_iff.mp (hall (Set.mem_univ 1))
      exact example53_not_edgeInfects_of_closed (R := {0, 3}) (by simp)
        (fun e he x y hl hx ↦ by
          have he' := hsub he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he' hx ⊢
          rcases he' with rfl | rfl <;> rcases hx with rfl | rfl <;>
            simp [example53Graph_isLink, example53Ends] at hl <;>
            simp [hl])
        (fun u hu ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> decide) h1
    · refine mem_edgeShadeComplex_iff.mpr ⟨Set.subset_univ _, fun hall ↦ ?_⟩
      have h5 : EdgeInfects example53Graph 0 F 5 := mem_edgeShade_iff.mp (hall (Set.mem_univ 5))
      exact example53_not_edgeInfects_of_closed (R := {0, 2}) (by simp)
        (fun e he x y hl hx ↦ by
          have he' := hsub he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he' hx ⊢
          rcases he' with rfl | rfl <;> rcases hx with rfl | rfl <;>
            simp [example53Graph_isLink, example53Ends] at hl <;>
            simp [hl])
        (fun u hu ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl <;> decide) h5

/-- Instantiating Theorem `thm.elser-coll` on the `K_4` example. -/
theorem isMorseCollapsible_example53Graph :
    Set.IsMorseCollapsible (edgeShadeComplex example53Graph 0 Set.univ) :=
  isMorseCollapsible_edgeShadeComplex example53Graph 0 (by simp)

end Example53

/-! ### Section 6: Alexander duals and multi-vertex simplicial complexes `𝒜_U` -/

section OpenQuestions

variable {V E : Type*}

/-- Combinatorial Alexander dual `{F : Set E | Fᶜ ∉ 𝒜}` of a family `𝒜 : Set (Set E)`. -/
def alexanderDualSet (𝒜 : Set (Set E)) : Set (Set E) := {F : Set E | Fᶜ ∉ 𝒜}

theorem alexanderDualSet_def (𝒜 : Set (Set E)) :
    alexanderDualSet 𝒜 = {F : Set E | Fᶜ ∉ 𝒜} := by rfl

@[simp, grind =] theorem mem_alexanderDualSet_iff {𝒜 : Set (Set E)} {F : Set E} :
    F ∈ alexanderDualSet 𝒜 ↔ Fᶜ ∉ 𝒜 := Iff.rfl

/-- The Alexander dual of any down-closed family `𝒜 : Set (Set E)` is down-closed. -/
theorem isDownClosed_alexanderDualSet {𝒜 : Set (Set E)} (h𝒜 : Set.IsDownClosed 𝒜) :
    Set.IsDownClosed (alexanderDualSet 𝒜) :=
  Set.isDownClosed_iff.mpr fun _ _ hP hQP hQ ↦
    hP ((Set.isDownClosed_iff.mp h𝒜) _ _ hQ (Set.compl_subset_compl.mpr hQP))

/-- Alexander biduality on `Set (Set E)`: `alexanderDualSet (alexanderDualSet 𝒜) = 𝒜`. -/
@[simp] theorem alexanderDualSet_alexanderDualSet (𝒜 : Set (Set E)) :
    alexanderDualSet (alexanderDualSet 𝒜) = 𝒜 := by
  ext F; simp

/-- Explicit description of the Alexander dual of `shadeComplex Shade G`. -/
theorem alexanderDualSet_shadeComplex (Shade : Set E → Set E) (G : Set E) :
    alexanderDualSet (shadeComplex Shade G) = {F : Set E | G ⊆ Shade Fᶜ} := by
  ext F; simp

/-- Finite-set Alexander dual (`Finset.alexanderDual`) of `shadeComplexFinset Shade G`. -/
theorem alexanderDual_shadeComplexFinset [Fintype E] [DecidableEq E]
    (Shade : Set E → Set E) (G : Set E) {F : Finset E} :
    F ∈ Finset.alexanderDual (shadeComplexFinset Shade G) ↔ G ⊆ Shade (Fᶜ : Set E) := by
  simp [Finset.coe_compl]

/-- Explicit description of the Alexander dual of `edgeShadeSubComplex Γ v G` (`quest.elser-dual`).
-/
theorem alexanderDualSet_edgeShadeSubComplex (Γ : Graph V E) (v : V) (G : Set E(Γ)) :
    alexanderDualSet (edgeShadeSubComplex Γ v G) = {F : Set E(Γ) | G ⊆ edgeShadeSub Γ v Fᶜ} :=
  alexanderDualSet_shadeComplex (edgeShadeSub Γ v) G

/-- The Alexander dual of `edgeShadeSubComplex Γ v G` is a simplicial complex. -/
theorem isDownClosed_alexanderDualSet_edgeShadeSubComplex (Γ : Graph V E) (v : V) (G : Set E(Γ)) :
    Set.IsDownClosed (alexanderDualSet (edgeShadeSubComplex Γ v G)) :=
  isDownClosed_alexanderDualSet (isDownClosed_edgeShadeSubComplex Γ v G)

/-- Multi-vertex simplicial complex `𝒜_U` on `E(Γ)` for a subset of vertices `U : Set V`
(`quest.elser-multi`): subsets `F : Set E(Γ)` failing `G ⊆ edgeShadeSub Γ v F` for some `v ∈ U`. -/
def multiVertexEdgeShadeSubComplex (Γ : Graph V E) (U : Set V) (G : Set E(Γ)) :
    Set (Set E(Γ)) :=
  {F : Set E(Γ) | ∃ v ∈ U, ¬ G ⊆ edgeShadeSub Γ v F}

theorem multiVertexEdgeShadeSubComplex_def (Γ : Graph V E) (U : Set V) (G : Set E(Γ)) :
    multiVertexEdgeShadeSubComplex Γ U G =
      {F : Set E(Γ) | ∃ v ∈ U, ¬ G ⊆ edgeShadeSub Γ v F} := by rfl

theorem mem_multiVertexEdgeShadeSubComplex_iff {Γ : Graph V E} {U : Set V}
    {G F : Set E(Γ)} :
    F ∈ multiVertexEdgeShadeSubComplex Γ U G ↔ ∃ v ∈ U, ¬ G ⊆ edgeShadeSub Γ v F := Iff.rfl

/-- Ambient-subset multi-vertex simplicial complex
`𝒜_U = {F ⊆ E(Γ) | ∃ v ∈ U, ¬ G ⊆ edgeShade Γ v F}`. -/
def multiVertexEdgeShadeComplex (Γ : Graph V E) (U : Set V) (G : Set E) : Set (Set E) :=
  {F : Set E | F ⊆ E(Γ) ∧ ∃ v ∈ U, ¬ G ⊆ edgeShade Γ v F}

theorem multiVertexEdgeShadeComplex_def (Γ : Graph V E) (U : Set V) (G : Set E) :
    multiVertexEdgeShadeComplex Γ U G =
      {F : Set E | F ⊆ E(Γ) ∧ ∃ v ∈ U, ¬ G ⊆ edgeShade Γ v F} := by rfl

theorem mem_multiVertexEdgeShadeComplex_iff {Γ : Graph V E} {U : Set V}
    {G F : Set E} :
    F ∈ multiVertexEdgeShadeComplex Γ U G ↔ F ⊆ E(Γ) ∧ ∃ v ∈ U, ¬ G ⊆ edgeShade Γ v F := Iff.rfl

/-- `multiVertexEdgeShadeSubComplex Γ U G` is the union of the single-vertex complexes
`edgeShadeSubComplex Γ v G` over `v ∈ U`. -/
theorem multiVertexEdgeShadeSubComplex_eq_biUnion (Γ : Graph V E) (U : Set V) (G : Set E(Γ)) :
    multiVertexEdgeShadeSubComplex Γ U G = ⋃ v ∈ U, edgeShadeSubComplex Γ v G := by
  ext F; simp [mem_multiVertexEdgeShadeSubComplex_iff]

/-- `multiVertexEdgeShadeComplex Γ U G` is the union of `edgeShadeComplex Γ v G` over `v ∈ U`. -/
theorem multiVertexEdgeShadeComplex_eq_biUnion (Γ : Graph V E) (U : Set V) (G : Set E) :
    multiVertexEdgeShadeComplex Γ U G = ⋃ v ∈ U, edgeShadeComplex Γ v G := by
  ext F; simp [mem_multiVertexEdgeShadeComplex_iff, mem_edgeShadeComplex_iff]

/-- `multiVertexEdgeShadeSubComplex Γ U G` is a simplicial complex (down-closed union of
simplicial complexes). -/
theorem isDownClosed_multiVertexEdgeShadeSubComplex (Γ : Graph V E) (U : Set V) (G : Set E(Γ)) :
    Set.IsDownClosed (multiVertexEdgeShadeSubComplex Γ U G) := by
  rw [Set.isDownClosed_iff]
  rintro P Q ⟨v, hv, hP⟩ hQP
  exact ⟨v, hv, (Set.isDownClosed_iff.mp (isDownClosed_edgeShadeSubComplex Γ v G)) P Q hP hQP⟩

/-- `multiVertexEdgeShadeComplex Γ U G` is a simplicial complex. -/
theorem isDownClosed_multiVertexEdgeShadeComplex (Γ : Graph V E) (U : Set V) (G : Set E) :
    Set.IsDownClosed (multiVertexEdgeShadeComplex Γ U G) := by
  rw [Set.isDownClosed_iff]
  rintro P Q ⟨hPE, v, hv, hP⟩ hQP
  exact ⟨hQP.trans hPE, v, hv, fun hG ↦ hP (hG.trans (edgeShade_mono hQP))⟩

/-- Explicit description of the Alexander dual of `multiVertexEdgeShadeSubComplex Γ U G`. -/
theorem alexanderDualSet_multiVertexEdgeShadeSubComplex (Γ : Graph V E) (U : Set V)
    (G : Set E(Γ)) :
    alexanderDualSet (multiVertexEdgeShadeSubComplex Γ U G) =
      {F : Set E(Γ) | ∀ v ∈ U, G ⊆ edgeShadeSub Γ v Fᶜ} := by
  ext F; simp [mem_multiVertexEdgeShadeSubComplex_iff]

/-- For `G = Set.univ`, `F : Set E(Γ)` lies in the Alexander dual of `𝒜_U` if and only if
`Subtype.val '' Fᶜ` is pandemic with respect to every vertex `v ∈ U`. -/
theorem mem_alexanderDualSet_multiVertexEdgeShadeSubComplex_univ_iff {Γ : Graph V E} {U : Set V}
    {F : Set E(Γ)} :
    F ∈ alexanderDualSet (multiVertexEdgeShadeSubComplex Γ U Set.univ) ↔
      ∀ v ∈ U, IsPandemic Γ v (Subtype.val '' Fᶜ) := by
  rw [alexanderDualSet_multiVertexEdgeShadeSubComplex]
  simp only [Set.mem_ofPred_eq, isPandemic_iff]
  refine forall₂_congr fun v _ ↦ ⟨fun hall ↦ ⟨Subtype.coe_image_subset E(Γ) Fᶜ, fun e he ↦ ?_⟩,
    fun ⟨_, hall⟩ e _ ↦ mem_edgeShadeSub_iff.mpr (hall e.1 e.2)⟩
  exact mem_edgeShadeSub_iff.mp (hall (Set.mem_univ ⟨e, he⟩))

end OpenQuestions

end Papers.arxiv_2009_11527
