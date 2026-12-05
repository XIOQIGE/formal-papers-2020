module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrej Zarikian, "A Generalization of
   Whyburn's Theorem, and Aperiodicity for Abelian C*-Inclusions", arXiv:2011.13460,
   https://arxiv.org/abs/2011.13460v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.Quasicontinuous
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Order.Zorn

/-!
# Almost One-to-One Maps, Minimal Surjecting Closed Sets, and Quasicontinuous Selections

This module formalizes the topological preliminaries on almost one-to-one maps, irreducible
continuous surjections, minimal closed surjecting subsets, and quasicontinuous selections of
continuous surjections under standard Lean axioms:

1. **Almost one-to-one and irreducible maps**: definition of almost one-to-one maps
   (`IsAlmostOneToOne`), strict-image characterization of `TopologicalSpace.IsIrreducibleMap`
   (`isIrreducibleMap_iff_image_ssubset`), and the implications
   $\text{injective} \implies \text{almost one-to-one} \implies \text{irreducible}$
   (`isAlmostOneToOne_of_injective`, `isIrreducibleMap_of_isAlmostOneToOne`).
2. **Minimal closed surjecting subsets**: definition of minimal closed sets $K \subseteq Y$ with
   $j(K) = X$ (`IsMinimalSurjectingClosed`) and the intersection core `surjectingClosedCore`,
   existence via Zorn's lemma and the finite intersection property
   (`exists_isMinimalSurjectingClosed`, `exists_isMinimalSurjectingClosed_subset`), restriction to
   an irreducible map (`IsMinimalSurjectingClosed.isIrreducibleMap_restrict`), characterization of
   irreducibility via `Set.univ` (`isIrreducibleMap_iff_unique_univ`), and uniqueness criterion
   via `surjectingClosedCore` (`existsUnique_isMinimalSurjectingClosed_iff`).
3. **Quasicontinuous selections**: existence of quasicontinuous right inverses for continuous
   surjections of compact Hausdorff and compact metric spaces
   (`exists_quasicontinuous_selection_of_compact_t2`, `exists_quasicontinuous_selection`).

## Main declarations

- `Papers.arxiv_2011_13460.IsAlmostOneToOne`
- `Papers.arxiv_2011_13460.isIrreducibleMap_iff_image_ssubset`
- `Papers.arxiv_2011_13460.isAlmostOneToOne_of_injective`
- `Papers.arxiv_2011_13460.isIrreducibleMap_of_isAlmostOneToOne`
- `Papers.arxiv_2011_13460.IsMinimalSurjectingClosed`
- `Papers.arxiv_2011_13460.surjectingClosedCore`
- `Papers.arxiv_2011_13460.exists_isMinimalSurjectingClosed`
- `Papers.arxiv_2011_13460.existsUnique_isMinimalSurjectingClosed_iff`
- `Papers.arxiv_2011_13460.exists_quasicontinuous_selection`

## Source correspondence

In `main.tex`:

- Section 1 (`main.tex:88–95`, `main.tex:104–105`): `IsAlmostOneToOne`,
  `isIrreducibleMap_iff_image_ssubset`, `isAlmostOneToOne_of_injective`,
  `isIrreducibleMap_of_isAlmostOneToOne`, `isIrreducibleMap_iff_unique_univ`,
  `existsUnique_isMinimalSurjectingClosed_of_isIrreducibleMap`.
- Proposition 2.1 (, `main.tex:160–182`):
  `IsMinimalSurjectingClosed`, `exists_isMinimalSurjectingClosed`,
  `exists_isMinimalSurjectingClosed_subset`,
  `IsMinimalSurjectingClosed.isIrreducibleMap_restrict`.
- Proposition 2.2 (, `main.tex:184–198`):
  `surjectingClosedCore`, `existsUnique_isMinimalSurjectingClosed_iff`,
  `IsMinimalSurjectingClosed.eq_surjectingClosedCore_of_unique`,
  `IsMinimalSurjectingClosed.subset_of_existsUnique`.
- Section 3 (`main.tex:200–214`, Crannell–Frantz–LeMasurier Corollary 5):
  reuses `TopologicalSpace.IsQuasiopen` and `TopologicalSpace.IsQuasicontinuous`, and proves
  `exists_quasicontinuous_selection_of_compact_t2`, `exists_quasicontinuous_selection`.
-/

public section

namespace Papers.arxiv_2011_13460

open Function Set

/-! ### Almost one-to-one maps and irreducible continuous surjections -/

/-- A map $j : Y \to X$ from a topological space $Y$ is *almost one-to-one* if the set of points
$y \in Y$ whose fiber $j^{-1}(\{j(y)\})$ equals $\{y\}$ is dense in $Y$, i.e., its closure is
all of $Y$. -/
def IsAlmostOneToOne {Y X : Type*} [TopologicalSpace Y] (j : Y → X) : Prop :=
  closure {y : Y | j ⁻¹' {j y} = {y}} = Set.univ

/-- Equational unfolding of `IsAlmostOneToOne`. -/
theorem isAlmostOneToOne_def {Y X : Type*} [TopologicalSpace Y] (j : Y → X) :
    IsAlmostOneToOne j = (closure {y : Y | j ⁻¹' {j y} = {y}} = Set.univ) := by rfl

/-- Characterization of `IsAlmostOneToOne` by closure equality with `Set.univ`. -/
@[simp, grind =]
theorem isAlmostOneToOne_iff {Y X : Type*} [TopologicalSpace Y] {j : Y → X} :
    IsAlmostOneToOne j ↔ closure {y : Y | j ⁻¹' {j y} = {y}} = Set.univ := by rfl

/-- Equivalence between `IsAlmostOneToOne` and density of `{y | j ⁻¹' {j y} = {y}}`. -/
theorem isAlmostOneToOne_iff_dense {Y X : Type*} [TopologicalSpace Y] {j : Y → X} :
    IsAlmostOneToOne j ↔ Dense {y : Y | j ⁻¹' {j y} = {y}} := by
  rw [isAlmostOneToOne_iff, dense_iff_closure_eq]

/-- Pointwise characterization of singleton fiber points $j^{-1}(\{j(y)\}) = \{y\}$. -/
theorem preimage_singleton_eq_singleton_iff {Y X : Type*} {j : Y → X} {y : Y} :
    j ⁻¹' {j y} = {y} ↔ ∀ y' : Y, j y' = j y → y' = y := by
  constructor
  · intro h y' hy'
    have hmem : y' ∈ j ⁻¹' {j y} := hy'
    rwa [h, mem_singleton_iff] at hmem
  · intro h
    ext y'
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨h y', fun hy' ↦ hy' ▸ rfl⟩

/-- Proper-closed-subset characterization of `TopologicalSpace.IsIrreducibleMap`: a map
$j : Y \to X$ is an irreducible continuous surjection if and only if $j$ is continuous,
surjective, and $j(F) \subsetneq X$ for every proper closed subset $F \subsetneq Y$. -/
theorem isIrreducibleMap_iff_image_ssubset {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {j : Y → X} :
    TopologicalSpace.IsIrreducibleMap j ↔
      Continuous j ∧ Surjective j ∧
        ∀ F : Set Y, IsClosed F → F ⊂ Set.univ → j '' F ⊂ Set.univ := by
  rw [TopologicalSpace.isIrreducibleMap_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun F ↦
    imp_congr_right fun _ ↦ ?_
  simp only [ssubset_univ_iff]
  exact ⟨fun h hne him ↦ hne (h him), fun h him ↦ by_contra fun hne ↦ h hne him⟩

/-- Every injective map $j : Y \to X$ from a topological space $Y$ is almost one-to-one. -/
theorem isAlmostOneToOne_of_injective {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    (hj : Injective j) : IsAlmostOneToOne j := by
  rw [isAlmostOneToOne_iff]
  have heq : {y : Y | j ⁻¹' {j y} = {y}} = Set.univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true, preimage_singleton_eq_singleton_iff]
    exact fun _ hy ↦ hj hy
  rw [heq, closure_univ]

/-- Every almost one-to-one continuous surjection between topological spaces is an irreducible
map. -/
theorem isIrreducibleMap_of_isAlmostOneToOne {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {j : Y → X} (hj_cont : Continuous j) (hj_surj : Surjective j)
    (hj : IsAlmostOneToOne j) :
    TopologicalSpace.IsIrreducibleMap j := by
  refine TopologicalSpace.isIrreducibleMap_iff.mpr ⟨hj_cont, hj_surj, fun F hF him ↦ ?_⟩
  have hsub : {y : Y | j ⁻¹' {j y} = {y}} ⊆ F := by
    intro y hy
    have hmem : j y ∈ j '' F := him.symm ▸ mem_univ (j y)
    rcases hmem with ⟨y', hy'F, hy'eq⟩
    have hyy' : y' = y := (preimage_singleton_eq_singleton_iff.mp hy) y' hy'eq
    exact hyy' ▸ hy'F
  have hcl : closure {y : Y | j ⁻¹' {j y} = {y}} ⊆ F := closure_minimal hsub hF
  rw [isAlmostOneToOne_iff.mp hj] at hcl
  exact top_unique hcl

/-! ### Minimal closed surjecting sets and the surjecting closed core -/

/-- A subset $K \subseteq Y$ is a *minimal closed surjecting set* for $j : Y \to X$ if $K$ is
closed, $j(K) = X$, and no proper closed subset $F \subseteq K$ satisfies $j(F) = X$. -/
def IsMinimalSurjectingClosed {Y X : Type*} [TopologicalSpace Y] (j : Y → X) (K : Set Y) : Prop :=
  IsClosed K ∧ j '' K = Set.univ ∧
    ∀ F : Set Y, IsClosed F → F ⊆ K → j '' F = Set.univ → F = K

/-- Equational unfolding of `IsMinimalSurjectingClosed`. -/
theorem isMinimalSurjectingClosed_def {Y X : Type*} [TopologicalSpace Y] (j : Y → X)
    (K : Set Y) :
    IsMinimalSurjectingClosed j K =
      (IsClosed K ∧ j '' K = Set.univ ∧
        ∀ F : Set Y, IsClosed F → F ⊆ K → j '' F = Set.univ → F = K) := by rfl

/-- Logical characterization of `IsMinimalSurjectingClosed`. -/
@[simp, grind =]
theorem isMinimalSurjectingClosed_iff {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    {K : Set Y} :
    IsMinimalSurjectingClosed j K ↔
      IsClosed K ∧ j '' K = Set.univ ∧
        ∀ F : Set Y, IsClosed F → F ⊆ K → j '' F = Set.univ → F = K := by rfl

/-- A minimal closed surjecting set is closed. -/
theorem IsMinimalSurjectingClosed.isClosed {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    {K : Set Y} (hK : IsMinimalSurjectingClosed j K) : IsClosed K :=
  hK.1

/-- A minimal closed surjecting set maps onto the whole codomain. -/
theorem IsMinimalSurjectingClosed.image_eq_univ {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    {K : Set Y} (hK : IsMinimalSurjectingClosed j K) : j '' K = Set.univ :=
  hK.2.1

/-- Minimality projection: any closed subset $F \subseteq K$ with $j(F) = X$ equals $K$. -/
theorem IsMinimalSurjectingClosed.eq_of_subset {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    {K F : Set Y} (hK : IsMinimalSurjectingClosed j K) (hF : IsClosed F) (hFK : F ⊆ K)
    (him : j '' F = Set.univ) : F = K :=
  hK.2.2 F hF hFK him

/-- Order-theoretic characterization of `IsMinimalSurjectingClosed` via `Minimal`. -/
theorem isMinimalSurjectingClosed_iff_minimal {Y X : Type*} [TopologicalSpace Y] {j : Y → X}
    {K : Set Y} :
    IsMinimalSurjectingClosed j K ↔
      Minimal (fun F : Set Y ↦ IsClosed F ∧ j '' F = Set.univ) K := by
  rw [isMinimalSurjectingClosed_iff, minimal_iff]
  exact ⟨fun ⟨hc, hi, hm⟩ ↦ ⟨⟨hc, hi⟩, fun F ⟨hFc, hFi⟩ hFK ↦ (hm F hFc hFK hFi).symm⟩,
    fun ⟨⟨hc, hi⟩, hm⟩ ↦ ⟨hc, hi, fun F hFc hFK hFi ↦ (hm ⟨hFc, hFi⟩ hFK).symm⟩⟩

/-- The *surjecting closed core* $F_0 = \bigcap \{F \subseteq Y \mid F \text{ closed and }
j(F) = X\}$ of a map $j : Y \to X$. -/
def surjectingClosedCore {Y X : Type*} [TopologicalSpace Y] (j : Y → X) : Set Y :=
  ⋂₀ {F : Set Y | IsClosed F ∧ j '' F = Set.univ}

/-- Equational unfolding of `surjectingClosedCore`. -/
theorem surjectingClosedCore_def {Y X : Type*} [TopologicalSpace Y] (j : Y → X) :
    surjectingClosedCore j = ⋂₀ {F : Set Y | IsClosed F ∧ j '' F = Set.univ} := by
  rfl

/-- Membership characterization of `surjectingClosedCore`. -/
@[simp, grind =]
theorem mem_surjectingClosedCore_iff {Y X : Type*} [TopologicalSpace Y] {j : Y → X} {y : Y} :
    y ∈ surjectingClosedCore j ↔ ∀ F : Set Y, IsClosed F → j '' F = Set.univ → y ∈ F := by
  simp only [surjectingClosedCore_def, mem_sInter, mem_ofPred_eq, and_imp]

/-- The surjecting closed core is closed in $Y$. -/
theorem isClosed_surjectingClosedCore {Y X : Type*} [TopologicalSpace Y] (j : Y → X) :
    IsClosed (surjectingClosedCore j) :=
  isClosed_sInter fun _ hF ↦ hF.1

/-- The surjecting closed core is contained in every closed subset $F \subseteq Y$ with
$j(F) = X$. -/
theorem surjectingClosedCore_subset {Y X : Type*} [TopologicalSpace Y] {j : Y → X} {F : Set Y}
    (hF : IsClosed F) (him : j '' F = Set.univ) : surjectingClosedCore j ⊆ F :=
  sInter_subset_of_mem ⟨hF, him⟩

/-- Every finite subset of a nonempty chain `(L, ⊆)` admits a lower bound belonging to `L`. -/
private lemma exists_mem_chain_subset_forall {α : Type*} {L : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) L) (hLne : L.Nonempty) {u : Finset (Set α)}
    (hu : (↑u : Set (Set α)) ⊆ L) :
    ∃ F₀ ∈ L, ∀ F ∈ u, F₀ ⊆ F := by
  classical
  induction u using Finset.induction with
  | empty =>
    rcases hLne with ⟨F₀, hF₀⟩
    exact ⟨F₀, hF₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert F₁ u _ ih =>
    have hu' : (↑u : Set (Set α)) ⊆ L :=
      (Finset.coe_subset.mpr (Finset.subset_insert F₁ u)).trans hu
    have hF₁L : F₁ ∈ L := hu (Finset.mem_insert_self F₁ u)
    rcases ih hu' with ⟨F₂, hF₂L, hF₂⟩
    rcases hchain.total hF₁L hF₂L with h12 | h21
    · refine ⟨F₁, hF₁L, fun F hF ↦ ?_⟩
      rcases Finset.mem_insert.mp hF with rfl | hFu
      · exact Subset.rfl
      · exact h12.trans (hF₂ F hFu)
    · refine ⟨F₂, hF₂L, fun F hF ↦ ?_⟩
      rcases Finset.mem_insert.mp hF with rfl | hFu
      · exact h21
      · exact hF₂ F hFu

/-- For any continuous map $j : Y \to X$ from a compact space to a Hausdorff space and any closed
subset $F_0 \subseteq Y$ with $j(F_0) = X$, there exists a minimal closed surjecting set
$K \subseteq F_0$. -/
theorem exists_isMinimalSurjectingClosed_subset {Y X : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X} (hj_cont : Continuous j)
    {F₀ : Set Y} (hF₀_closed : IsClosed F₀) (hF₀_surj : j '' F₀ = Set.univ) :
    ∃ K : Set Y, K ⊆ F₀ ∧ IsMinimalSurjectingClosed j K := by
  let ℱ : Set (Set Y) := {F : Set Y | IsClosed F ∧ j '' F = Set.univ}
  have hℱ_zorn : ∀ L ⊆ ℱ, IsChain (· ⊆ ·) L → L.Nonempty → ∃ lb ∈ ℱ, ∀ F ∈ L, lb ⊆ F := by
    intro L hL hchain hLne
    refine ⟨⋂₀ L, ⟨isClosed_sInter fun F hFL ↦ (hL hFL).1, ?_⟩,
      fun F hFL ↦ sInter_subset_of_mem hFL⟩
    ext x
    simp only [mem_image, mem_sInter, mem_univ, iff_true]
    let Sx : Set (Set Y) := (fun F ↦ F ∩ j ⁻¹' {x}) '' L
    have hSx_closed : ∀ T ∈ Sx, IsClosed T := by
      rintro _ ⟨F, hFL, rfl⟩
      exact (hL hFL).1.inter (isClosed_singleton.preimage hj_cont)
    have hSx_fip : ∀ t ⊆ Sx, t.Finite → (⋂₀ t).Nonempty := by
      intro t ht_sub ht_fin
      classical
      have hchoose : ∀ T : t, ∃ F ∈ L, F ∩ j ⁻¹' {x} = T.1 := fun T ↦ ht_sub T.2
      choose g hgL hgeq using hchoose
      let _ : Fintype t := ht_fin.fintype
      let u : Finset (Set Y) := Finset.univ.image g
      have huL : (↑u : Set (Set Y)) ⊆ L := by
        intro F hFu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hFu) with ⟨T, _, rfl⟩
        exact hgL T
      rcases exists_mem_chain_subset_forall hchain hLne huL with ⟨Fm, hFmL, hFm_sub⟩
      have hx_mem : x ∈ j '' Fm := (hL hFmL).2.symm ▸ mem_univ x
      rcases hx_mem with ⟨y, hyFm, hyx⟩
      refine ⟨y, mem_sInter.mpr fun T hTt ↦ ?_⟩
      let T' : t := ⟨T, hTt⟩
      have hgm : g T' ∈ u := Finset.mem_image_of_mem g (Finset.mem_univ T')
      change y ∈ (T' : Set Y)
      rw [← hgeq T']
      exact ⟨hFm_sub (g T') hgm hyFm, hyx⟩
    rcases CompactSpace.nonempty_sInter hSx_closed hSx_fip with ⟨y, hy⟩
    rcases hLne with ⟨F₁, hF₁L⟩
    have hyF₁ : y ∈ F₁ ∩ j ⁻¹' {x} :=
      mem_sInter.mp hy (F₁ ∩ j ⁻¹' {x}) (mem_image_of_mem _ hF₁L)
    exact ⟨y,
      fun F hFL ↦ (mem_sInter.mp hy (F ∩ j ⁻¹' {x}) (mem_image_of_mem _ hFL)).1, hyF₁.2⟩
  rcases zorn_superset_nonempty ℱ hℱ_zorn F₀ ⟨hF₀_closed, hF₀_surj⟩ with ⟨K, hKF₀, hKmin⟩
  exact ⟨K, hKF₀, isMinimalSurjectingClosed_iff_minimal.mpr hKmin⟩

/-- Every continuous surjection $j : Y \to X$ from a compact space onto a Hausdorff space admits
a minimal closed subset $K \subseteq Y$ such that $j(K) = X$. -/
theorem exists_isMinimalSurjectingClosed {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [T2Space X] {j : Y → X} (hj_cont : Continuous j)
    (hj_surj : Surjective j) : ∃ K : Set Y, IsMinimalSurjectingClosed j K := by
  rcases exists_isMinimalSurjectingClosed_subset hj_cont isClosed_univ
      (image_univ.trans hj_surj.range_eq) with ⟨K, _, hK⟩
  exact ⟨K, hK⟩

/-- Restricting a continuous map $j : Y \to X$ to a minimal closed surjecting subset
$K \subseteq Y$ produces an irreducible continuous surjection $K \to X$. -/
theorem IsMinimalSurjectingClosed.isIrreducibleMap_restrict {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {j : Y → X} {K : Set Y} (hj_cont : Continuous j)
    (hK : IsMinimalSurjectingClosed j K) :
    TopologicalSpace.IsIrreducibleMap (fun k : K ↦ j k.1) := by
  refine TopologicalSpace.isIrreducibleMap_iff.mpr
    ⟨hj_cont.comp continuous_subtype_val, ?_, fun F hF him ↦ ?_⟩
  · intro x
    have hx : x ∈ j '' K := hK.image_eq_univ.symm ▸ mem_univ x
    rcases hx with ⟨y, hyK, hyx⟩
    exact ⟨⟨y, hyK⟩, hyx⟩
  · have hF'_closed : IsClosed ((Subtype.val : K → Y) '' F) :=
      hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap F hF
    have hF'_sub : (Subtype.val : K → Y) '' F ⊆ K := Subtype.coe_image_subset K F
    have hF'_im : j '' ((Subtype.val : K → Y) '' F) = Set.univ := by rw [← image_comp]; exact him
    have heq : (Subtype.val : K → Y) '' F = K := hK.eq_of_subset hF'_closed hF'_sub hF'_im
    ext k
    simp only [mem_univ, iff_true]
    have hk : (k : Y) ∈ (Subtype.val : K → Y) '' F := heq.symm ▸ k.2
    rcases hk with ⟨k', hk'F, hk'eq⟩
    exact Subtype.ext hk'eq ▸ hk'F

/-- A map $j : Y \to X$ is an irreducible continuous surjection if and only if $j$ is continuous,
surjective, and `Set.univ` is a minimal closed surjecting set for $j$. -/
theorem isIrreducibleMap_iff_unique_univ {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {j : Y → X} :
    TopologicalSpace.IsIrreducibleMap j ↔
      Continuous j ∧ Surjective j ∧ IsMinimalSurjectingClosed j Set.univ := by
  rw [TopologicalSpace.isIrreducibleMap_iff, isMinimalSurjectingClosed_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hj_surj ↦ ?_
  constructor
  · intro h
    exact ⟨isClosed_univ, image_univ.trans hj_surj.range_eq, fun F hF _ him ↦ h F hF him⟩
  · intro ⟨_, _, h⟩ F hF him
    exact h F hF (subset_univ F) him

/-- When $j : Y \to X$ is an irreducible continuous surjection, `Set.univ` is a minimal closed
surjecting set for $j$. -/
theorem isMinimalSurjectingClosed_univ_of_isIrreducibleMap {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {j : Y → X} (hj : TopologicalSpace.IsIrreducibleMap j) :
    IsMinimalSurjectingClosed j Set.univ :=
  (isIrreducibleMap_iff_unique_univ.mp hj).2.2

/-- When $j : Y \to X$ is an irreducible continuous surjection, `Set.univ` is the unique minimal
closed surjecting set for $j$. -/
theorem existsUnique_isMinimalSurjectingClosed_of_isIrreducibleMap {Y X : Type*}
    [TopologicalSpace Y] [TopologicalSpace X] {j : Y → X}
    (hj : TopologicalSpace.IsIrreducibleMap j) :
    ∃! K : Set Y, IsMinimalSurjectingClosed j K := by
  refine ⟨Set.univ, isMinimalSurjectingClosed_univ_of_isIrreducibleMap hj, fun K hK ↦ ?_⟩
  exact hj.eq_univ_of_isClosed_of_image_eq_univ hK.isClosed hK.image_eq_univ

/-- If $K$ is the unique minimal closed surjecting set for a continuous map $j : Y \to X$ from a
compact space to a Hausdorff space, then $K \subseteq F$ for every closed subset $F \subseteq Y$
with $j(F) = X$. -/
theorem IsMinimalSurjectingClosed.subset_of_existsUnique {Y X : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X} (hj_cont : Continuous j)
    {K : Set Y} (hK : IsMinimalSurjectingClosed j K)
    (huniq : ∃! K' : Set Y, IsMinimalSurjectingClosed j K') {F : Set Y} (hF : IsClosed F)
    (him : j '' F = Set.univ) : K ⊆ F := by
  rcases exists_isMinimalSurjectingClosed_subset hj_cont hF him with ⟨K', hK'F, hK'⟩
  have hKK' : K = K' := huniq.unique hK hK'
  exact hKK' ▸ hK'F

/-- If $K$ is the unique minimal closed surjecting set for a continuous map $j : Y \to X$ from a
compact space to a Hausdorff space, then $K$ equals `surjectingClosedCore j`. -/
theorem IsMinimalSurjectingClosed.eq_surjectingClosedCore_of_unique {Y X : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X}
    (hj_cont : Continuous j) {K : Set Y} (hK : IsMinimalSurjectingClosed j K)
    (huniq : ∃! K' : Set Y, IsMinimalSurjectingClosed j K') :
    K = surjectingClosedCore j := by
  refine Subset.antisymm ?_ (surjectingClosedCore_subset hK.isClosed hK.image_eq_univ)
  exact subset_sInter fun F ⟨hF, him⟩ ↦ hK.subset_of_existsUnique hj_cont huniq hF him

/-- The surjecting closed core `surjectingClosedCore j` is itself a minimal closed surjecting set
if and only if its image under $j$ equals `Set.univ`. -/
theorem isMinimalSurjectingClosed_surjectingClosedCore_iff {Y X : Type*} [TopologicalSpace Y]
    {j : Y → X} :
    IsMinimalSurjectingClosed j (surjectingClosedCore j) ↔
      j '' surjectingClosedCore j = Set.univ := by
  constructor
  · exact IsMinimalSurjectingClosed.image_eq_univ
  · intro him
    refine ⟨isClosed_surjectingClosedCore j, him, fun F hF hFsub hFim ↦ ?_⟩
    exact Subset.antisymm hFsub (surjectingClosedCore_subset hF hFim)

/-- Uniqueness criterion for minimal closed surjecting sets: for a continuous surjection
$j : Y \to X$ from a compact space onto a Hausdorff space, there exists a unique minimal closed
set $K \subseteq Y$ with $j(K) = X$ if and only if $j(F_0) = X$ where $F_0$ is
`surjectingClosedCore j`. -/
theorem existsUnique_isMinimalSurjectingClosed_iff {Y X : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X} (hj_cont : Continuous j)
    (hj_surj : Surjective j) :
    (∃! K : Set Y, IsMinimalSurjectingClosed j K) ↔
      j '' surjectingClosedCore j = Set.univ := by
  constructor
  · intro huniq
    rcases huniq with ⟨K, hK, hKuniq⟩
    have hu : ∃! K' : Set Y, IsMinimalSurjectingClosed j K' := ⟨K, hK, hKuniq⟩
    rw [← hK.eq_surjectingClosedCore_of_unique hj_cont hu]
    exact hK.image_eq_univ
  · intro him
    rcases exists_isMinimalSurjectingClosed hj_cont hj_surj with ⟨K₀, hK₀⟩
    have hK₀_eq : surjectingClosedCore j = K₀ :=
      hK₀.eq_of_subset (isClosed_surjectingClosedCore j)
        (surjectingClosedCore_subset hK₀.isClosed hK₀.image_eq_univ) him
    refine ⟨K₀, hK₀, fun K hK ↦ ?_⟩
    have hK_eq : surjectingClosedCore j = K :=
      hK.eq_of_subset (isClosed_surjectingClosedCore j)
        (surjectingClosedCore_subset hK.isClosed hK.image_eq_univ) him
    exact hK_eq.symm.trans hK₀_eq

/-! ### Quasicontinuous selections of continuous surjections -/

/-- Every continuous surjection $j : Y \to X$ from a compact space onto a Hausdorff space admits
a quasicontinuous selection $\alpha : X \to Y$ satisfying $j \circ \alpha = \mathrm{id}_X$. -/
theorem exists_quasicontinuous_selection_of_compact_t2 {Y X : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [T2Space X] {j : Y → X} (hj_cont : Continuous j)
    (hj_surj : Surjective j) :
    ∃ α : X → Y, RightInverse α j ∧ TopologicalSpace.IsQuasicontinuous α := by
  rcases exists_isMinimalSurjectingClosed hj_cont hj_surj with ⟨K, hK⟩
  have hK_compact : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  have hπ : TopologicalSpace.IsIrreducibleMap (fun k : K ↦ j k.1) :=
    hK.isIrreducibleMap_restrict hj_cont
  rcases hπ.exists_isQuasicontinuous_rightInverse with ⟨α₀, hα₀_inv, hα₀_qc⟩
  refine ⟨Subtype.val ∘ α₀, fun x ↦ hα₀_inv x,
    continuous_subtype_val.comp_isQuasicontinuous hα₀_qc⟩

/-- Every continuous surjection $j : Y \to X$ from a compact metric space onto a metric space
admits a quasicontinuous selection $\alpha : X \to Y$ satisfying
$j \circ \alpha = \mathrm{id}_X$. -/
theorem exists_quasicontinuous_selection {Y X : Type*} [MetricSpace Y] [CompactSpace Y]
    [MetricSpace X] {j : Y → X} (hj_cont : Continuous j) (hj_surj : Surjective j) :
    ∃ α : X → Y, RightInverse α j ∧ TopologicalSpace.IsQuasicontinuous α :=
  exists_quasicontinuous_selection_of_compact_t2 hj_cont hj_surj

end Papers.arxiv_2011_13460
