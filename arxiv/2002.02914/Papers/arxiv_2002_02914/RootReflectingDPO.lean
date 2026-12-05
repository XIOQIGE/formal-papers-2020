module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Multigraph
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Root-Preserving vs. Root-Reflecting DPO Graph Transformation (§2.5)

Formalizes the categorical graph-transformation theory underlying Root Reflecting Mode (§2.5,
`sec:rootrefl`, `main.tex:424-440`) of *Improving the GP 2 Compiler* (Campbell, Romo, Plump,
`arXiv:2002.02914`), using Mathlib's `CategoryTheory.IsPushout` and `CategoryTheory.IsPullback`.

## Main definitions

- `RootPreservingGraph`, `RootPreservingHom`: Bak & Plump's category of rooted directed
  multigraphs with root-preserving morphisms (`main.tex:426`).
- `PartiallyRootedGraph`, `PartiallyRootedHom`: Campbell's category of partially-rooted
  directed multigraphs (`root? : V → Option Bool`, partial function into the two-point set)
  allowing undefined rootedness in interface graphs (`main.tex:437`).
- `PartiallyRootedRule`, `DanglingCondition`, `NaturalDirectDerivation`: linear injective DPO rules
  and double-pushout direct derivations in `PartiallyRootedGraph`.

## Main results

- `rootPreserving_skip_and_non_natural_pushout`: in Bak & Plump's root-preserving category, a
  root-introducing rule applied to a root node behaves like `skip` (`G = H`), its right DPO
  square is an `IsPushout` that fails to be an `IsPullback` (not a natural pushout), and no
  inverse rule morphism `R ⟶ K` exists (`main.tex:426`).
- `partiallyRooted_total_hom_preserves_and_reflects_roots`: between totally-rooted graphs in
  `PartiallyRootedGraph`, morphisms both preserve and reflect root nodes (`main.tex:437`).
- `partiallyRooted_dpo_natural_pushouts`: every injective match of a linear injective rule in
  `PartiallyRootedGraph` satisfying the dangling condition yields an explicit direct derivation
  whose left and right squares are BOTH natural pushouts (`IsPushout` and `IsPullback`) and whose
  output graph `H` is totally rooted (`main.tex:437`).
- `partiallyRooted_dpo_invertible`: every `NaturalDirectDerivation ρ G H` from a totally-rooted
  graph `G` is symmetrically invertible via `ρ.reverse` (`main.tex:437`).
- `partiallyRooted_rootIntro_no_skip`: in root-reflecting mode, a root-introducing rule never
  matches an existing root node and strictly increases the root count by `1`, eliminating the
  `skip` anomaly (`main.tex:426, 437`).
-/

public section

namespace Papers.arxiv_2002_02914

open CategoryTheory CategoryTheory.Limits
open Cslib.Circuits.Frontier

universe u

/-! ### Part 1: Bak & Plump's Root-Preserving Category and Non-Invertibility (§2.5) -/

/-- A directed multigraph equipped with a root-node indicator in Bak & Plump's model
(`main.tex:274, 426`). -/
structure RootPreservingGraph : Type (u + 1) where
  /-- Node type. -/
  V : Type u
  /-- Edge type. -/
  E : Type u
  /-- Underlying directed multigraph (`src, tgt : E → V`). -/
  graph : Multigraph V E
  /-- Root indicator (`true` = root node, `false` = non-root node). -/
  isRoot : V → Bool

/-- A root-preserving graph morphism (`main.tex:205, 426`): roots map to roots, while non-roots
may map to either non-roots or roots. -/
@[ext] structure RootPreservingHom (G H : RootPreservingGraph.{u}) : Type u where
  /-- Map on nodes. -/
  onV : G.V → H.V
  /-- Map on edges. -/
  onE : G.E → H.E
  /-- Preserves edge sources. -/
  map_src : ∀ e : G.E, H.graph.src (onE e) = onV (G.graph.src e)
  /-- Preserves edge targets. -/
  map_tgt : ∀ e : G.E, H.graph.tgt (onE e) = onV (G.graph.tgt e)
  /-- Preserves root nodes (need not reflect them). -/
  map_root : ∀ v : G.V, G.isRoot v = true → H.isRoot (onV v) = true

/-- Category structure on `RootPreservingGraph`. -/
instance instCategoryRootPreservingGraph : Category RootPreservingGraph.{u} where
  Hom G H := RootPreservingHom G H
  id G := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ h ↦ h⟩
  comp f g := ⟨g.onV ∘ f.onV, g.onE ∘ f.onE,
    fun e ↦ by simp [g.map_src, f.map_src],
    fun e ↦ by simp [g.map_tgt, f.map_tgt],
    fun v hv ↦ g.map_root _ (f.map_root v hv)⟩
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Extensionality for morphisms in `RootPreservingGraph`. -/
@[ext] theorem RootPreservingHom.hom_ext {G H : RootPreservingGraph.{u}}
    {f g : G ⟶ H} (hV : ∀ v, f.onV v = g.onV v) (hE : ∀ e, f.onE e = g.onE e) : f = g :=
  RootPreservingHom.ext (funext hV) (funext hE)

/-- Single non-root node with no edges in `RootPreservingGraph`. -/
@[expose] def rpNonRootNode : RootPreservingGraph.{0} where
  V := Unit
  E := PEmpty
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  isRoot _ := false

/-- Single root node with no edges in `RootPreservingGraph`. -/
@[expose] def rpRootNode : RootPreservingGraph.{0} where
  V := Unit
  E := PEmpty
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  isRoot _ := true

/-- Injective root-preserving morphism sending the single non-root node to the single root
node (`main.tex:426`). -/
def rpNonRootToRoot : rpNonRootNode ⟶ rpRootNode where
  onV _ := ()
  onE e := e.elim
  map_src e := e.elim
  map_tgt e := e.elim
  map_root _ h := by simp [rpNonRootNode] at h

/-- **§2.5 Counterexample (`sec:rootrefl`, `main.tex:426`)**: In Bak & Plump's root-preserving
category, applying the single-node root-introducing rule `rpNonRootNode ←[𝟙] rpNonRootNode →
rpRootNode` to the single-root host graph `rpRootNode`:
(1) has an injective match `rpNonRootToRoot` whose DPO derivation behaves like `skip`
    (`G = H = rpRootNode`),
(2) has a genuine left natural pushout (`IsPushout` and `IsPullback`),
(3) has a right `IsPushout` that is **NOT** an `IsPullback` (not a natural pushout), and
(4) admits **no** morphism `rpRootNode ⟶ rpNonRootNode` (the rule cannot be inverted). -/
theorem rootPreserving_skip_and_non_natural_pushout :
    Function.Injective rpNonRootToRoot.onV ∧
    IsPushout (𝟙 rpNonRootNode) rpNonRootToRoot rpNonRootToRoot (𝟙 rpRootNode) ∧
    IsPullback (𝟙 rpNonRootNode) rpNonRootToRoot rpNonRootToRoot (𝟙 rpRootNode) ∧
    IsPushout rpNonRootToRoot rpNonRootToRoot (𝟙 rpRootNode) (𝟙 rpRootNode) ∧
    ¬ IsPullback rpNonRootToRoot rpNonRootToRoot (𝟙 rpRootNode) (𝟙 rpRootNode) ∧
    IsEmpty (rpRootNode ⟶ rpNonRootNode) := by
  have hEmpty : IsEmpty (rpRootNode ⟶ rpNonRootNode) := ⟨fun φ ↦ by
    have h := φ.map_root () rfl
    simp [rpNonRootNode] at h⟩
  refine ⟨fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_, hEmpty⟩
  · exact IsPushout.of_id_fst
  · exact IsPullback.of_id_fst
  · apply IsPushout.mk' (by ext <;> rfl)
    · intro T φ φ' h₁ _
      simpa using h₁
    · intro T a b _
      refine ⟨a, by simp, ?_⟩
      ext v
      · cases v
        have h : (rpNonRootToRoot ≫ a).onV () = (rpNonRootToRoot ≫ b).onV () :=
          congrArg (fun f : rpNonRootNode ⟶ T ↦ f.onV ()) (by assumption)
        exact h
      · exact v.elim
  · intro hpb
    have hcomm : 𝟙 rpRootNode ≫ 𝟙 rpRootNode = 𝟙 rpRootNode ≫ 𝟙 rpRootNode := rfl
    let cone := PullbackCone.mk (𝟙 rpRootNode) (𝟙 rpRootNode) hcomm
    let φ : rpRootNode ⟶ rpNonRootNode := hpb.isLimit.lift cone
    exact hEmpty.false φ

/-! ### Part 2: Campbell's Partially-Rooted Category and Natural Pushouts (§2.5) -/

/-- A directed multigraph equipped with a partial rootedness function into the two-point set
`Bool` (`Option Bool`), following Campbell's foundation (`main.tex:437`). -/
structure PartiallyRootedGraph : Type (u + 1) where
  /-- Node type. -/
  V : Type u
  /-- Edge type. -/
  E : Type u
  /-- Underlying directed multigraph (`src, tgt : E → V`). -/
  graph : Multigraph V E
  /-- Partial rootedness function (`some true` = root, `some false` = non-root, `none` =
  undefined rootedness, permitted in rule interface graphs). -/
  root? : V → Option Bool

/-- A partially-rooted graph is *total* (a valid host or rule LHS/RHS graph) when rootedness is
defined on every node (`main.tex:437`). -/
def PartiallyRootedGraph.IsTotal (G : PartiallyRootedGraph.{u}) : Prop :=
  ∀ v : G.V, G.root? v ≠ none

/-- Characterization of `PartiallyRootedGraph.IsTotal`. -/
theorem PartiallyRootedGraph.isTotal_iff (G : PartiallyRootedGraph.{u}) :
    G.IsTotal ↔ ∀ v : G.V, G.root? v ≠ none := Iff.rfl

/-- A morphism in Campbell's category of partially-rooted graphs (`main.tex:437`): preserves
edge incidence and every defined rootedness value. -/
@[ext] structure PartiallyRootedHom (G H : PartiallyRootedGraph.{u}) : Type u where
  /-- Map on nodes. -/
  onV : G.V → H.V
  /-- Map on edges. -/
  onE : G.E → H.E
  /-- Preserves edge sources. -/
  map_src : ∀ e : G.E, H.graph.src (onE e) = onV (G.graph.src e)
  /-- Preserves edge targets. -/
  map_tgt : ∀ e : G.E, H.graph.tgt (onE e) = onV (G.graph.tgt e)
  /-- Preserves defined rootedness values. -/
  map_root? : ∀ (v : G.V) (b : Bool), G.root? v = some b → H.root? (onV v) = some b

/-- Category structure on `PartiallyRootedGraph`. -/
instance instCategoryPartiallyRootedGraph : Category PartiallyRootedGraph.{u} where
  Hom G H := PartiallyRootedHom G H
  id G := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ h⟩
  comp f g := ⟨g.onV ∘ f.onV, g.onE ∘ f.onE,
    fun e ↦ by simp [g.map_src, f.map_src],
    fun e ↦ by simp [g.map_tgt, f.map_tgt],
    fun v b hv ↦ g.map_root? _ b (f.map_root? v b hv)⟩
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Extensionality for morphisms in `PartiallyRootedGraph`. -/
@[ext] theorem PartiallyRootedHom.hom_ext {G H : PartiallyRootedGraph.{u}}
    {f g : G ⟶ H} (hV : ∀ v, f.onV v = g.onV v) (hE : ∀ e, f.onE e = g.onE e) : f = g :=
  PartiallyRootedHom.ext (funext hV) (funext hE)

/-- Injectivity of a `PartiallyRootedHom` on both nodes and edges. -/
def PartiallyRootedHom.IsInjective {G H : PartiallyRootedGraph.{u}} (f : G ⟶ H) : Prop :=
  Function.Injective f.onV ∧ Function.Injective f.onE

/-- Characterization of `PartiallyRootedHom.IsInjective`. -/
theorem PartiallyRootedHom.isInjective_iff {G H : PartiallyRootedGraph.{u}} (f : G ⟶ H) :
    f.IsInjective ↔ Function.Injective f.onV ∧ Function.Injective f.onE := Iff.rfl

/-- **Root Preservation and Reflection for Total Graphs (`main.tex:437`)**: Every morphism
between totally-rooted graphs in `PartiallyRootedGraph` preserves exact rootedness
(`L.root? v = G.root? (m.onV v)`), hence both preserves AND reflects root nodes. -/
theorem partiallyRooted_total_hom_preserves_and_reflects_roots
    {L G : PartiallyRootedGraph.{u}} (hL : L.IsTotal) (m : L ⟶ G) (v : L.V) :
    L.root? v = G.root? (m.onV v) ∧
    (L.root? v = some true ↔ G.root? (m.onV v) = some true) ∧
    (L.root? v = some false ↔ G.root? (m.onV v) = some false) := by
  have hdef : ∃ b : Bool, L.root? v = some b := Option.ne_none_iff_exists'.mp (hL v)
  rcases hdef with ⟨b, hb⟩
  have hG : G.root? (m.onV v) = some b := m.map_root? v b hb
  rw [hb, hG]
  exact ⟨rfl, Iff.rfl, Iff.rfl⟩

/-- A linear injective DPO rule `L ←[l] K →[r] R` in `PartiallyRootedGraph` where `L` and `R`
are totally rooted while interface `K` may have undefined rootedness (`main.tex:437`). -/
structure PartiallyRootedRule : Type (u + 1) where
  /-- Left-hand side graph `L`. -/
  L : PartiallyRootedGraph.{u}
  /-- Interface graph `K` (may carry `none` rootedness). -/
  K : PartiallyRootedGraph.{u}
  /-- Right-hand side graph `R`. -/
  R : PartiallyRootedGraph.{u}
  /-- Injective left inclusion `K ⟶ L`. -/
  l : K ⟶ L
  /-- Injective right inclusion `K ⟶ R`. -/
  r : K ⟶ R
  /-- `L` is totally rooted. -/
  L_total : L.IsTotal
  /-- `R` is totally rooted. -/
  R_total : R.IsTotal
  /-- `l` is injective. -/
  l_inj : l.IsInjective
  /-- `r` is injective. -/
  r_inj : r.IsInjective

/-- Reverse a linear injective rule `L ←[l] K →[r] R` to `R ←[r] K →[l] L` (`main.tex:437`). -/
@[expose] def PartiallyRootedRule.reverse (ρ : PartiallyRootedRule.{u}) :
    PartiallyRootedRule.{u} where
  L := ρ.R
  K := ρ.K
  R := ρ.L
  l := ρ.r
  r := ρ.l
  L_total := ρ.R_total
  R_total := ρ.L_total
  l_inj := ρ.r_inj
  r_inj := ρ.l_inj

/-- Categorical DPO dangling condition for an injective match `m : ρ.L ⟶ G` (`main.tex:263`):
every host edge incident to a deleted node (`m.onV v` with `v ∉ range ρ.l.onV`) belongs to
`range m.onE`. -/
def DanglingCondition (ρ : PartiallyRootedRule.{u}) {G : PartiallyRootedGraph.{u}}
    (m : ρ.L ⟶ G) : Prop :=
  ∀ (v : ρ.L.V), (∀ k : ρ.K.V, ρ.l.onV k ≠ v) →
    ∀ (e : G.E), (G.graph.src e = m.onV v ∨ G.graph.tgt e = m.onV v) →
      ∃ eₗ : ρ.L.E, m.onE eₗ = e

/-- A double-pushout direct derivation `G ⇒_ρ H` in `PartiallyRootedGraph` whose left and right
squares are BOTH natural pushouts (`IsPushout` and `IsPullback`, `main.tex:437`). -/
structure NaturalDirectDerivation (ρ : PartiallyRootedRule.{u})
    (G H : PartiallyRootedGraph.{u}) : Type (u + 1) where
  /-- Pushout complement (context) graph `D`. -/
  D : PartiallyRootedGraph.{u}
  /-- Injective match `m : L ⟶ G`. -/
  m : ρ.L ⟶ G
  /-- Context map `kToD : K ⟶ D`. -/
  kToD : ρ.K ⟶ D
  /-- Context inclusion `dToG : D ⟶ G`. -/
  dToG : D ⟶ G
  /-- Co-match `m' : R ⟶ H`. -/
  m' : ρ.R ⟶ H
  /-- Context inclusion `dToH : D ⟶ H`. -/
  dToH : D ⟶ H
  /-- Match `m` is injective. -/
  m_inj : m.IsInjective
  /-- Co-match `m'` is injective. -/
  m'_inj : m'.IsInjective
  /-- Match `m` satisfies the dangling condition. -/
  dangling : DanglingCondition ρ m
  /-- Left square is a pushout. -/
  left_pushout : IsPushout ρ.l kToD m dToG
  /-- Left square is a pullback (hence a natural pushout). -/
  left_pullback : IsPullback ρ.l kToD m dToG
  /-- Right square is a pushout. -/
  right_pushout : IsPushout ρ.r kToD m' dToH
  /-- Right square is a pullback (hence a natural pushout). -/
  right_pullback : IsPullback ρ.r kToD m' dToH
  /-- Output graph `H` is totally rooted. -/
  H_total : H.IsTotal

/-! ### Explicit Construction of Context `D` and Glued Graph `H` -/

private noncomputable def pushoutComplementObj (ρ : PartiallyRootedRule.{u})
    {G : PartiallyRootedGraph.{u}} (m : ρ.L ⟶ G)
    (hdang : DanglingCondition ρ m) : PartiallyRootedGraph.{u} := by
  classical
  let V_D : Type u :=
    { x : G.V // (∀ v : ρ.L.V, m.onV v ≠ x) ∨ ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = x }
  let E_D : Type u :=
    { e : G.E // (∀ eₗ : ρ.L.E, m.onE eₗ ≠ e) ∨ ∃ eₖ : ρ.K.E, m.onE (ρ.l.onE eₖ) = e }
  have hsrc_mem : ∀ e : E_D,
      (∀ v : ρ.L.V, m.onV v ≠ G.graph.src e.val) ∨
      ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = G.graph.src e.val := by
    intro ⟨e, he⟩
    rcases he with hnot | ⟨eₖ, rfl⟩
    · by_cases hex : ∃ v : ρ.L.V, m.onV v = G.graph.src e
      · rcases hex with ⟨v, hv⟩
        by_cases hk : ∃ k : ρ.K.V, ρ.l.onV k = v
        · rcases hk with ⟨k, rfl⟩
          exact Or.inr ⟨k, hv⟩
        · push Not at hk
          rcases hdang v hk e (Or.inl hv.symm) with ⟨eₗ, heₗ⟩
          exact absurd heₗ (hnot eₗ)
      · push Not at hex
        exact Or.inl hex
    · exact Or.inr ⟨ρ.K.graph.src eₖ, by dsimp only; rw [m.map_src, ρ.l.map_src]⟩
  have htgt_mem : ∀ e : E_D,
      (∀ v : ρ.L.V, m.onV v ≠ G.graph.tgt e.val) ∨
      ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = G.graph.tgt e.val := by
    intro ⟨e, he⟩
    rcases he with hnot | ⟨eₖ, rfl⟩
    · by_cases hex : ∃ v : ρ.L.V, m.onV v = G.graph.tgt e
      · rcases hex with ⟨v, hv⟩
        by_cases hk : ∃ k : ρ.K.V, ρ.l.onV k = v
        · rcases hk with ⟨k, rfl⟩
          exact Or.inr ⟨k, hv⟩
        · push Not at hk
          rcases hdang v hk e (Or.inr hv.symm) with ⟨eₗ, heₗ⟩
          exact absurd heₗ (hnot eₗ)
      · push Not at hex
        exact Or.inl hex
    · exact Or.inr ⟨ρ.K.graph.tgt eₖ, by dsimp only; rw [m.map_tgt, ρ.l.map_tgt]⟩
  exact {
    V := V_D
    E := E_D
    graph := {
      src := fun e ↦ ⟨G.graph.src e.val, hsrc_mem e⟩
      tgt := fun e ↦ ⟨G.graph.tgt e.val, htgt_mem e⟩
    }
    root? := fun x ↦
      if h : ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = x.val then ρ.K.root? h.choose
      else G.root? x.val
  }

private noncomputable def gluedGraphObj (ρ : PartiallyRootedRule.{u})
    (D : PartiallyRootedGraph.{u}) (kToD : ρ.K ⟶ D) : PartiallyRootedGraph.{u} := by
  classical
  let V_H : Type u := D.V ⊕ { y : ρ.R.V // ∀ k : ρ.K.V, ρ.r.onV k ≠ y }
  let E_H : Type u := D.E ⊕ { e : ρ.R.E // ∀ eₖ : ρ.K.E, ρ.r.onE eₖ ≠ e }
  let mapRV : ρ.R.V → V_H := fun y ↦
    if h : ∃ k : ρ.K.V, ρ.r.onV k = y then Sum.inl (kToD.onV h.choose)
    else Sum.inr ⟨y, fun k hk ↦ h ⟨k, hk⟩⟩
  exact {
    V := V_H
    E := E_H
    graph := {
      src := fun e ↦
        match e with
        | Sum.inl eD => Sum.inl (D.graph.src eD)
        | Sum.inr eR => mapRV (ρ.R.graph.src eR.val)
      tgt := fun e ↦
        match e with
        | Sum.inl eD => Sum.inl (D.graph.tgt eD)
        | Sum.inr eR => mapRV (ρ.R.graph.tgt eR.val)
    }
    root? := fun v ↦
      match v with
      | Sum.inl x =>
          if h : ∃ k : ρ.K.V, kToD.onV k = x then ρ.R.root? (ρ.r.onV h.choose)
          else D.root? x
      | Sum.inr y => ρ.R.root? y.val
  }

/-- **§2.5 Natural Pushout Construction (`sec:rootrefl`, `main.tex:437`)**: Every injective match
`m : ρ.L ⟶ G` into a totally-rooted host graph `G` satisfying the dangling condition yields an
explicit `NaturalDirectDerivation ρ G H` whose left and right squares are BOTH natural pushouts
(`IsPushout` and `IsPullback`), and whose output graph `H` is totally rooted. -/
theorem partiallyRooted_dpo_natural_pushouts (ρ : PartiallyRootedRule.{u})
    {G : PartiallyRootedGraph.{u}} (hG : G.IsTotal)
    (m : ρ.L ⟶ G) (hm : m.IsInjective) (hdang : DanglingCondition ρ m) :
    ∃ H : PartiallyRootedGraph.{u}, Nonempty (NaturalDirectDerivation ρ G H) := by
  classical
  let D := pushoutComplementObj ρ m hdang
  have hinj_lmV : Function.Injective (fun k : ρ.K.V ↦ m.onV (ρ.l.onV k)) :=
    hm.1.comp ρ.l_inj.1
  have hinj_lmE : Function.Injective (fun eₖ : ρ.K.E ↦ m.onE (ρ.l.onE eₖ)) :=
    hm.2.comp ρ.l_inj.2
  -- Define `kToD : K ⟶ D` and `dToG : D ⟶ G`
  let kToD : ρ.K ⟶ D := {
    onV := fun k ↦ ⟨m.onV (ρ.l.onV k), Or.inr ⟨k, rfl⟩⟩
    onE := fun eₖ ↦ ⟨m.onE (ρ.l.onE eₖ), Or.inr ⟨eₖ, rfl⟩⟩
    map_src := fun eₖ ↦ Subtype.ext (by simp [D, pushoutComplementObj, m.map_src, ρ.l.map_src])
    map_tgt := fun eₖ ↦ Subtype.ext (by simp [D, pushoutComplementObj, m.map_tgt, ρ.l.map_tgt])
    map_root? := fun k b hkb ↦ by
      have hex : ∃ k' : ρ.K.V, m.onV (ρ.l.onV k') = m.onV (ρ.l.onV k) := ⟨k, rfl⟩
      have hch : hex.choose = k := hinj_lmV hex.choose_spec
      simp only [D, pushoutComplementObj, hex, ↓reduceDIte, hch, hkb]
  }
  have hkToD_root? : ∀ k : ρ.K.V, D.root? (kToD.onV k) = ρ.K.root? k := fun k ↦ by
    have hex : ∃ k' : ρ.K.V, m.onV (ρ.l.onV k') = m.onV (ρ.l.onV k) := ⟨k, rfl⟩
    have hch : hex.choose = k := hinj_lmV hex.choose_spec
    simp only [D, pushoutComplementObj, kToD, hex, ↓reduceDIte, hch]
  have hkToD_injV : Function.Injective kToD.onV := fun k₁ k₂ h ↦
    hinj_lmV (congrArg Subtype.val h)
  have hkToD_injE : Function.Injective kToD.onE := fun e₁ e₂ h ↦
    hinj_lmE (congrArg Subtype.val h)
  let dToG : D ⟶ G := {
    onV := fun x ↦ x.val
    onE := fun e ↦ e.val
    map_src := fun _ ↦ rfl
    map_tgt := fun _ ↦ rfl
    map_root? := fun x b hxb ↦ by
      simp only [D, pushoutComplementObj] at hxb
      split_ifs at hxb with hex
      · rw [← hex.choose_spec]
        exact m.map_root? _ b (ρ.l.map_root? _ b hxb)
      · exact hxb
  }
  have hleft_comm : ρ.l ≫ m = kToD ≫ dToG := by ext <;> rfl
  -- Prove left square is `IsPushout`
  have hleft_po : IsPushout ρ.l kToD m dToG := by
    apply IsPushout.mk' hleft_comm
    · intro T φ φ' h₁ h₂
      ext x
      · by_cases hx : ∃ v : ρ.L.V, m.onV v = x
        · rcases hx with ⟨v, rfl⟩
          exact congrArg (fun f : ρ.L ⟶ T ↦ f.onV v) h₁
        · push Not at hx
          exact congrArg (fun f : D ⟶ T ↦ f.onV ⟨x, Or.inl hx⟩) h₂
      · by_cases he : ∃ eₗ : ρ.L.E, m.onE eₗ = x
        · rcases he with ⟨eₗ, rfl⟩
          exact congrArg (fun f : ρ.L ⟶ T ↦ f.onE eₗ) h₁
        · push Not at he
          exact congrArg (fun f : D ⟶ T ↦ f.onE ⟨x, Or.inl he⟩) h₂
    · intro T a b hab
      let descV : G.V → T.V := fun x ↦
        if hx : ∃ v : ρ.L.V, m.onV v = x then a.onV hx.choose
        else b.onV ⟨x, Or.inl (fun v hv ↦ hx ⟨v, hv⟩)⟩
      let descE : G.E → T.E := fun e ↦
        if he : ∃ eₗ : ρ.L.E, m.onE eₗ = e then a.onE he.choose
        else b.onE ⟨e, Or.inl (fun eₗ heₗ ↦ he ⟨eₗ, heₗ⟩)⟩
      have hdescV_m : ∀ v : ρ.L.V, descV (m.onV v) = a.onV v := fun v ↦ by
        have hx : ∃ v' : ρ.L.V, m.onV v' = m.onV v := ⟨v, rfl⟩
        have hch : hx.choose = v := hm.1 hx.choose_spec
        simp only [descV, hx, ↓reduceDIte, hch]
      have hdescV_d : ∀ x : D.V, descV x.val = b.onV x := fun ⟨x, hx⟩ ↦ by
        by_cases hm_x : ∃ v : ρ.L.V, m.onV v = x
        · rcases hx with hnot | ⟨k, rfl⟩
          · rcases hm_x with ⟨v, hv⟩; exact absurd hv (hnot v)
          · rw [hdescV_m (ρ.l.onV k)]
            exact congrArg (fun f : ρ.K ⟶ T ↦ f.onV k) hab
        · simp only [descV, hm_x, ↓reduceDIte]
      have hdescE_m : ∀ eₗ : ρ.L.E, descE (m.onE eₗ) = a.onE eₗ := fun eₗ ↦ by
        have he : ∃ e' : ρ.L.E, m.onE e' = m.onE eₗ := ⟨eₗ, rfl⟩
        have hch : he.choose = eₗ := hm.2 he.choose_spec
        simp only [descE, he, ↓reduceDIte, hch]
      have hdescE_d : ∀ e : D.E, descE e.val = b.onE e := fun ⟨e, he⟩ ↦ by
        by_cases hm_e : ∃ eₗ : ρ.L.E, m.onE eₗ = e
        · rcases he with hnot | ⟨eₖ, rfl⟩
          · rcases hm_e with ⟨eₗ, heₗ⟩; exact absurd heₗ (hnot eₗ)
          · rw [hdescE_m (ρ.l.onE eₖ)]
            exact congrArg (fun f : ρ.K ⟶ T ↦ f.onE eₖ) hab
        · simp only [descE, hm_e, ↓reduceDIte]
      let desc : G ⟶ T := {
        onV := descV
        onE := descE
        map_src := fun e ↦ by
          by_cases he : ∃ eₗ : ρ.L.E, m.onE eₗ = e
          · rcases he with ⟨eₗ, rfl⟩
            rw [hdescE_m, a.map_src, m.map_src, hdescV_m]
          · let eD : D.E := ⟨e, Or.inl (fun eₗ heₗ ↦ he ⟨eₗ, heₗ⟩)⟩
            have h1 : descE e = b.onE eD := hdescE_d eD
            have h2 : descV (G.graph.src e) = b.onV (D.graph.src eD) := hdescV_d (D.graph.src eD)
            rw [h1, b.map_src, h2]
        map_tgt := fun e ↦ by
          by_cases he : ∃ eₗ : ρ.L.E, m.onE eₗ = e
          · rcases he with ⟨eₗ, rfl⟩
            rw [hdescE_m, a.map_tgt, m.map_tgt, hdescV_m]
          · let eD : D.E := ⟨e, Or.inl (fun eₗ heₗ ↦ he ⟨eₗ, heₗ⟩)⟩
            have h1 : descE e = b.onE eD := hdescE_d eD
            have h2 : descV (G.graph.tgt e) = b.onV (D.graph.tgt eD) := hdescV_d (D.graph.tgt eD)
            rw [h1, b.map_tgt, h2]
        map_root? := fun x c hxc ↦ by
          by_cases hx : ∃ v : ρ.L.V, m.onV v = x
          · rcases hx with ⟨v, rfl⟩
            rw [hdescV_m]
            have hL_eq := (partiallyRooted_total_hom_preserves_and_reflects_roots ρ.L_total m v).1
            exact a.map_root? v c (hL_eq.trans hxc)
          · let xD : D.V := ⟨x, Or.inl (fun v hv ↦ hx ⟨v, hv⟩)⟩
            rw [show descV x = b.onV xD from hdescV_d xD]
            apply b.map_root? xD c
            have hnotk : ¬ ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = x := fun ⟨k, hk⟩ ↦ hx ⟨ρ.l.onV k, hk⟩
            simp only [D, pushoutComplementObj, xD, hnotk, ↓reduceDIte, hxc]
      }
      refine ⟨desc, ?_, ?_⟩
      · ext v
        · exact hdescV_m v
        · exact hdescE_m v
      · ext x
        · exact hdescV_d x
        · exact hdescE_d x
  -- Prove left square is `IsPullback`
  have hleft_pb : IsPullback ρ.l kToD m dToG := by
    apply IsPullback.mk' hleft_comm
    · intro T φ φ' h₁ _
      ext t
      · exact ρ.l_inj.1 (congrArg (fun f : T ⟶ ρ.L ↦ f.onV t) h₁)
      · exact ρ.l_inj.2 (congrArg (fun f : T ⟶ ρ.L ↦ f.onE t) h₁)
    · intro T a b hab
      have hV_ex : ∀ t : T.V, ∃ k : ρ.K.V, ρ.l.onV k = a.onV t := fun t ↦ by
        have hEq : m.onV (a.onV t) = (b.onV t).val :=
          congrArg (fun f : T ⟶ G ↦ f.onV t) hab
        rcases (b.onV t).property with hnot | ⟨k, hk⟩
        · exact absurd hEq (hnot (a.onV t))
        · exact ⟨k, hm.1 (hk.trans hEq.symm)⟩
      have hE_ex : ∀ e : T.E, ∃ eₖ : ρ.K.E, ρ.l.onE eₖ = a.onE e := fun e ↦ by
        have hEq : m.onE (a.onE e) = (b.onE e).val :=
          congrArg (fun f : T ⟶ G ↦ f.onE e) hab
        rcases (b.onE e).property with hnot | ⟨eₖ, heₖ⟩
        · exact absurd hEq (hnot (a.onE e))
        · exact ⟨eₖ, hm.2 (heₖ.trans hEq.symm)⟩
      let liftV : T.V → ρ.K.V := fun t ↦ (hV_ex t).choose
      let liftE : T.E → ρ.K.E := fun e ↦ (hE_ex e).choose
      have hliftV_l : ∀ t, ρ.l.onV (liftV t) = a.onV t := fun t ↦ (hV_ex t).choose_spec
      have hliftE_l : ∀ e, ρ.l.onE (liftE e) = a.onE e := fun e ↦ (hE_ex e).choose_spec
      have hliftV_D : ∀ t, kToD.onV (liftV t) = b.onV t := fun t ↦ Subtype.ext <| by
        change m.onV (ρ.l.onV (liftV t)) = (b.onV t).val
        rw [hliftV_l]
        exact congrArg (fun f : T ⟶ G ↦ f.onV t) hab
      have hliftE_D : ∀ e, kToD.onE (liftE e) = b.onE e := fun e ↦ Subtype.ext <| by
        change m.onE (ρ.l.onE (liftE e)) = (b.onE e).val
        rw [hliftE_l]
        exact congrArg (fun f : T ⟶ G ↦ f.onE e) hab
      let lift : T ⟶ ρ.K := {
        onV := liftV
        onE := liftE
        map_src := fun e ↦ ρ.l_inj.1 (by rw [← ρ.l.map_src, hliftE_l, a.map_src, hliftV_l])
        map_tgt := fun e ↦ ρ.l_inj.1 (by rw [← ρ.l.map_tgt, hliftE_l, a.map_tgt, hliftV_l])
        map_root? := fun t c htc ↦ by
          have hDc : D.root? (b.onV t) = some c := b.map_root? t c htc
          rw [← hliftV_D t, hkToD_root?] at hDc
          exact hDc
      }
      refine ⟨lift, ?_, ?_⟩
      · ext t
        · exact hliftV_l t
        · exact hliftE_l t
      · ext t
        · exact hliftV_D t
        · exact hliftE_D t
  -- Now construct right pushout `H = gluedGraphObj ρ D kToD`
  let H := gluedGraphObj ρ D kToD
  let dToH : D ⟶ H := {
    onV := Sum.inl
    onE := Sum.inl
    map_src := fun _ ↦ rfl
    map_tgt := fun _ ↦ rfl
    map_root? := fun x c hxc ↦ by
      simp only [H, gluedGraphObj]
      split_ifs with hex
      · have hkx : kToD.onV hex.choose = x := hex.choose_spec
        rw [← hkx, hkToD_root?] at hxc
        exact ρ.r.map_root? _ c hxc
      · exact hxc
  }
  let m'V : ρ.R.V → H.V := fun y ↦
    if h : ∃ k : ρ.K.V, ρ.r.onV k = y then Sum.inl (kToD.onV h.choose)
    else Sum.inr ⟨y, fun k hk ↦ h ⟨k, hk⟩⟩
  let m'E : ρ.R.E → H.E := fun e ↦
    if h : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e then Sum.inl (kToD.onE h.choose)
    else Sum.inr ⟨e, fun eₖ heₖ ↦ h ⟨eₖ, heₖ⟩⟩
  have hm'V_r : ∀ k : ρ.K.V, m'V (ρ.r.onV k) = Sum.inl (kToD.onV k) := fun k ↦ by
    have hex : ∃ k' : ρ.K.V, ρ.r.onV k' = ρ.r.onV k := ⟨k, rfl⟩
    have hch : hex.choose = k := ρ.r_inj.1 hex.choose_spec
    simp only [m'V, hex, ↓reduceDIte, hch]
    rfl
  have hm'E_r : ∀ eₖ : ρ.K.E, m'E (ρ.r.onE eₖ) = Sum.inl (kToD.onE eₖ) := fun eₖ ↦ by
    have hex : ∃ e' : ρ.K.E, ρ.r.onE e' = ρ.r.onE eₖ := ⟨eₖ, rfl⟩
    have hch : hex.choose = eₖ := ρ.r_inj.2 hex.choose_spec
    simp only [m'E, hex, ↓reduceDIte, hch]
    rfl
  let m' : ρ.R ⟶ H := {
    onV := m'V
    onE := m'E
    map_src := fun e ↦ by
      by_cases he : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e
      · rcases he with ⟨eₖ, rfl⟩
        rw [hm'E_r]
        change Sum.inl (D.graph.src (kToD.onE eₖ)) = m'V (ρ.R.graph.src (ρ.r.onE eₖ))
        rw [kToD.map_src, ρ.r.map_src, hm'V_r]
      · simp only [m'E, he, ↓reduceDIte, H, gluedGraphObj, m'V]
    map_tgt := fun e ↦ by
      by_cases he : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e
      · rcases he with ⟨eₖ, rfl⟩
        rw [hm'E_r]
        change Sum.inl (D.graph.tgt (kToD.onE eₖ)) = m'V (ρ.R.graph.tgt (ρ.r.onE eₖ))
        rw [kToD.map_tgt, ρ.r.map_tgt, hm'V_r]
      · simp only [m'E, he, ↓reduceDIte, H, gluedGraphObj, m'V]
    map_root? := fun y c hyc ↦ by
      by_cases hy : ∃ k : ρ.K.V, ρ.r.onV k = y
      · rcases hy with ⟨k, rfl⟩
        rw [hm'V_r]
        have hex : ∃ k' : ρ.K.V, kToD.onV k' = kToD.onV k := ⟨k, rfl⟩
        have hch : hex.choose = k := hkToD_injV hex.choose_spec
        simp only [H, gluedGraphObj, hex, ↓reduceDIte, hch, hyc]
      · simp only [m'V, hy, ↓reduceDIte, H, gluedGraphObj, hyc]
  }
  have hm'_inj : m'.IsInjective := by
    constructor
    · intro y₁ y₂ hEq
      change m'V y₁ = m'V y₂ at hEq
      by_cases h₁ : ∃ k : ρ.K.V, ρ.r.onV k = y₁ <;> by_cases h₂ : ∃ k : ρ.K.V, ρ.r.onV k = y₂
      · rcases h₁ with ⟨k₁, rfl⟩; rcases h₂ with ⟨k₂, rfl⟩
        rw [hm'V_r, hm'V_r] at hEq
        have hk : k₁ = k₂ := hkToD_injV (Sum.inl.inj hEq)
        rw [hk]
      · rcases h₁ with ⟨k₁, rfl⟩
        simp only [hm'V_r, m'V, h₂, ↓reduceDIte, reduceCtorEq] at hEq
      · rcases h₂ with ⟨k₂, rfl⟩
        simp only [hm'V_r, m'V, h₁, ↓reduceDIte, reduceCtorEq] at hEq
      · simp only [m'V, h₁, h₂, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (Sum.inr.inj hEq)
    · intro e₁ e₂ hEq
      change m'E e₁ = m'E e₂ at hEq
      by_cases h₁ : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e₁ <;> by_cases h₂ : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e₂
      · rcases h₁ with ⟨k₁, rfl⟩; rcases h₂ with ⟨k₂, rfl⟩
        rw [hm'E_r, hm'E_r] at hEq
        have hk : k₁ = k₂ := hkToD_injE (Sum.inl.inj hEq)
        rw [hk]
      · rcases h₁ with ⟨k₁, rfl⟩
        simp only [hm'E_r, m'E, h₂, ↓reduceDIte, reduceCtorEq] at hEq
      · rcases h₂ with ⟨k₂, rfl⟩
        simp only [hm'E_r, m'E, h₁, ↓reduceDIte, reduceCtorEq] at hEq
      · simp only [m'E, h₁, h₂, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (Sum.inr.inj hEq)
  have hright_comm : ρ.r ≫ m' = kToD ≫ dToH := by
    ext k
    · exact hm'V_r k
    · exact hm'E_r k
  -- Prove `H` is totally rooted
  have hH_total : H.IsTotal := by
    rw [PartiallyRootedGraph.isTotal_iff]
    intro v
    cases v with
    | inr y => exact ρ.R_total y.val
    | inl x =>
        by_cases hex : ∃ k : ρ.K.V, kToD.onV k = x
        · simp only [H, gluedGraphObj, hex, ↓reduceDIte]
          exact ρ.R_total (ρ.r.onV hex.choose)
        · simp only [H, gluedGraphObj, hex, ↓reduceDIte]
          have hnotk : ¬ ∃ k : ρ.K.V, m.onV (ρ.l.onV k) = x.val := by
            rintro ⟨k, hk⟩
            exact hex ⟨k, Subtype.ext hk⟩
          simp only [D, pushoutComplementObj, hnotk, ↓reduceDIte]
          exact hG x.val
  -- Prove right square is `IsPushout`
  have hright_po : IsPushout ρ.r kToD m' dToH := by
    apply IsPushout.mk' hright_comm
    · intro T φ φ' h₁ h₂
      ext v
      · cases v with
        | inl x => exact congrArg (fun f : D ⟶ T ↦ f.onV x) h₂
        | inr y =>
            have hnot : ¬ ∃ k : ρ.K.V, ρ.r.onV k = y.val := fun ⟨k, hk⟩ ↦ y.property k hk
            have hm'y : m'.onV y.val = Sum.inr y := by
              simp only [m', m'V, hnot, ↓reduceDIte]
              rfl
            have h := congrArg (fun f : ρ.R ⟶ T ↦ f.onV y.val) h₁
            change φ.onV (m'.onV y.val) = φ'.onV (m'.onV y.val) at h
            rwa [hm'y] at h
      · cases v with
        | inl e => exact congrArg (fun f : D ⟶ T ↦ f.onE e) h₂
        | inr e =>
            have hnot : ¬ ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e.val := fun ⟨eₖ, heₖ⟩ ↦ e.property eₖ heₖ
            have hm'e : m'.onE e.val = Sum.inr e := by
              simp only [m', m'E, hnot, ↓reduceDIte]
              rfl
            have h := congrArg (fun f : ρ.R ⟶ T ↦ f.onE e.val) h₁
            change φ.onE (m'.onE e.val) = φ'.onE (m'.onE e.val) at h
            rwa [hm'e] at h
    · intro T a b hab
      let descV : H.V → T.V := fun v ↦
        match v with
        | Sum.inl x => b.onV x
        | Sum.inr y => a.onV y.val
      let descE : H.E → T.E := fun e ↦
        match e with
        | Sum.inl eD => b.onE eD
        | Sum.inr eR => a.onE eR.val
      have hdescV_m' : ∀ y : ρ.R.V, descV (m'.onV y) = a.onV y := fun y ↦ by
        by_cases hy : ∃ k : ρ.K.V, ρ.r.onV k = y
        · rcases hy with ⟨k, rfl⟩
          rw [show m'.onV (ρ.r.onV k) = Sum.inl (kToD.onV k) from hm'V_r k]
          exact (congrArg (fun f : ρ.K ⟶ T ↦ f.onV k) hab).symm
        · simp only [m', m'V, hy, ↓reduceDIte, descV]
      have hdescE_m' : ∀ e : ρ.R.E, descE (m'.onE e) = a.onE e := fun e ↦ by
        by_cases he : ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = e
        · rcases he with ⟨eₖ, rfl⟩
          rw [show m'.onE (ρ.r.onE eₖ) = Sum.inl (kToD.onE eₖ) from hm'E_r eₖ]
          exact (congrArg (fun f : ρ.K ⟶ T ↦ f.onE eₖ) hab).symm
        · simp only [m', m'E, he, ↓reduceDIte, descE]
      let desc : H ⟶ T := {
        onV := descV
        onE := descE
        map_src := fun e ↦ by
          cases e with
          | inl eD => exact b.map_src eD
          | inr eR =>
              change T.graph.src (a.onE eR.val) = descV (m'.onV (ρ.R.graph.src eR.val))
              rw [a.map_src, hdescV_m']
        map_tgt := fun e ↦ by
          cases e with
          | inl eD => exact b.map_tgt eD
          | inr eR =>
              change T.graph.tgt (a.onE eR.val) = descV (m'.onV (ρ.R.graph.tgt eR.val))
              rw [a.map_tgt, hdescV_m']
        map_root? := fun v c hvc ↦ by
          cases v with
          | inr y => exact a.map_root? y.val c hvc
          | inl x =>
              simp only [H, gluedGraphObj] at hvc
              split_ifs at hvc with hex
              · have hkx : kToD.onV hex.choose = x := hex.choose_spec
                have hEq : b.onV x = a.onV (ρ.r.onV hex.choose) := by
                  calc b.onV x = b.onV (kToD.onV hex.choose) := congrArg b.onV hkx.symm
                    _ = a.onV (ρ.r.onV hex.choose) :=
                      (congrArg (fun f : ρ.K ⟶ T ↦ f.onV hex.choose) hab).symm
                simpa [descV, hEq] using a.map_root? (ρ.r.onV hex.choose) c hvc
              · exact b.map_root? x c hvc
      }
      refine ⟨desc, ?_, ?_⟩
      · ext y
        · exact hdescV_m' y
        · exact hdescE_m' y
      · ext x <;> rfl
  -- Prove right square is `IsPullback`
  have hright_pb : IsPullback ρ.r kToD m' dToH := by
    apply IsPullback.mk' hright_comm
    · intro T φ φ' h₁ _
      ext t
      · exact ρ.r_inj.1 (congrArg (fun f : T ⟶ ρ.R ↦ f.onV t) h₁)
      · exact ρ.r_inj.2 (congrArg (fun f : T ⟶ ρ.R ↦ f.onE t) h₁)
    · intro T a b hab
      have hV_ex : ∀ t : T.V, ∃ k : ρ.K.V, ρ.r.onV k = a.onV t := fun t ↦ by
        have hEq : m'V (a.onV t) = Sum.inl (b.onV t) :=
          congrArg (fun f : T ⟶ H ↦ f.onV t) hab
        by_contra hnot
        simp only [m'V, hnot, ↓reduceDIte, reduceCtorEq] at hEq
      have hE_ex : ∀ e : T.E, ∃ eₖ : ρ.K.E, ρ.r.onE eₖ = a.onE e := fun e ↦ by
        have hEq : m'E (a.onE e) = Sum.inl (b.onE e) :=
          congrArg (fun f : T ⟶ H ↦ f.onE e) hab
        by_contra hnot
        simp only [m'E, hnot, ↓reduceDIte, reduceCtorEq] at hEq
      let liftV : T.V → ρ.K.V := fun t ↦ (hV_ex t).choose
      let liftE : T.E → ρ.K.E := fun e ↦ (hE_ex e).choose
      have hliftV_r : ∀ t, ρ.r.onV (liftV t) = a.onV t := fun t ↦ (hV_ex t).choose_spec
      have hliftE_r : ∀ e, ρ.r.onE (liftE e) = a.onE e := fun e ↦ (hE_ex e).choose_spec
      have hliftV_D : ∀ t, kToD.onV (liftV t) = b.onV t := fun t ↦ by
        have hEq : m'V (a.onV t) = Sum.inl (b.onV t) :=
          congrArg (fun f : T ⟶ H ↦ f.onV t) hab
        rw [← hliftV_r t, hm'V_r] at hEq
        exact Sum.inl.inj hEq
      have hliftE_D : ∀ e, kToD.onE (liftE e) = b.onE e := fun e ↦ by
        have hEq : m'E (a.onE e) = Sum.inl (b.onE e) :=
          congrArg (fun f : T ⟶ H ↦ f.onE e) hab
        rw [← hliftE_r e, hm'E_r] at hEq
        exact Sum.inl.inj hEq
      let lift : T ⟶ ρ.K := {
        onV := liftV
        onE := liftE
        map_src := fun e ↦ ρ.r_inj.1 (by rw [← ρ.r.map_src, hliftE_r, a.map_src, hliftV_r])
        map_tgt := fun e ↦ ρ.r_inj.1 (by rw [← ρ.r.map_tgt, hliftE_r, a.map_tgt, hliftV_r])
        map_root? := fun t c htc ↦ by
          have hDc : D.root? (b.onV t) = some c := b.map_root? t c htc
          rw [← hliftV_D t, hkToD_root?] at hDc
          exact hDc
      }
      refine ⟨lift, ?_, ?_⟩
      · ext t
        · exact hliftV_r t
        · exact hliftE_r t
      · ext t
        · exact hliftV_D t
        · exact hliftE_D t
  exact ⟨H, ⟨⟨D, m, kToD, dToG, m', dToH, hm, hm'_inj, hdang,
    hleft_po, hleft_pb, hright_po, hright_pb, hH_total⟩⟩⟩

/-- **§2.5 Complete Invertibility of Rooted DPO Derivations (`sec:rootrefl`, `main.tex:437`)**:
Any natural direct derivation `G ⇒_ρ H` in `PartiallyRootedGraph` from a totally-rooted host
graph `G` is symmetrically invertible: reversing `ρ` to `ρ.reverse` yields a valid
`NaturalDirectDerivation ρ.reverse H G` using the exact same natural pushout squares read
right-to-left. -/
theorem partiallyRooted_dpo_invertible {ρ : PartiallyRootedRule.{u}}
    {G H : PartiallyRootedGraph.{u}} (hG : G.IsTotal)
    (δ : NaturalDirectDerivation ρ G H) :
    Nonempty (NaturalDirectDerivation ρ.reverse H G) := by
  have hdang_rev : DanglingCondition ρ.reverse δ.m' := by
    intro y hy e he
    classical
    have hcovE : (∃ eᵣ : ρ.R.E, δ.m'.onE eᵣ = e) ∨ (∃ eD : δ.D.E, δ.dToH.onE eD = e) := by
      by_contra hnot
      push Not at hnot
      let T : PartiallyRootedGraph.{u} := {
        V := H.V
        E := H.E ⊕ ULift.{u} Unit
        graph := {
          src := fun e' ↦ match e' with
            | Sum.inl e₀ => H.graph.src e₀
            | Sum.inr _ => H.graph.src e
          tgt := fun e' ↦ match e' with
            | Sum.inl e₀ => H.graph.tgt e₀
            | Sum.inr _ => H.graph.tgt e
        }
        root? := H.root?
      }
      let φ₁ : H ⟶ T := {
        onV := id
        onE := Sum.inl
        map_src := fun _ ↦ rfl
        map_tgt := fun _ ↦ rfl
        map_root? := fun _ _ h ↦ h
      }
      let φ₂ : H ⟶ T := {
        onV := id
        onE := fun e' ↦ if e' = e then Sum.inr ⟨()⟩ else Sum.inl e'
        map_src := fun e' ↦ by
          dsimp only [T]
          split_ifs with hEq
          · rw [hEq]; rfl
          · rfl
        map_tgt := fun e' ↦ by
          dsimp only [T]
          split_ifs with hEq
          · rw [hEq]; rfl
          · rfl
        map_root? := fun _ _ h ↦ h
      }
      have h₁ : δ.m' ≫ φ₁ = δ.m' ≫ φ₂ := by
        ext x
        · rfl
        · change Sum.inl (δ.m'.onE x) =
            if δ.m'.onE x = e then Sum.inr (ULift.up ()) else Sum.inl (δ.m'.onE x)
          simp only [hnot.1 x, ↓reduceIte]
      have h₂ : δ.dToH ≫ φ₁ = δ.dToH ≫ φ₂ := by
        ext x
        · rfl
        · change Sum.inl (δ.dToH.onE x) =
            if δ.dToH.onE x = e then Sum.inr (ULift.up ()) else Sum.inl (δ.dToH.onE x)
          simp only [hnot.2 x, ↓reduceIte]
      have hEq : φ₁ = φ₂ := δ.right_pushout.hom_ext h₁ h₂
      have hcontra := congrArg (fun f : H ⟶ T ↦ f.onE e) hEq
      simp [φ₁, φ₂] at hcontra
    rcases hcovE with hexR | ⟨eD, rfl⟩
    · exact hexR
    · exfalso
      let vD : δ.D.V :=
        if H.graph.src (δ.dToH.onE eD) = δ.m'.onV y then δ.D.graph.src eD else δ.D.graph.tgt eD
      have hvD : δ.dToH.onV vD = δ.m'.onV y := by
        by_cases hs : H.graph.src (δ.dToH.onE eD) = δ.m'.onV y
        · simp only [vD, hs, ↓reduceIte]
          rw [← δ.dToH.map_src, hs]
        · have ht : H.graph.tgt (δ.dToH.onE eD) = δ.m'.onV y := he.resolve_left hs
          simp only [vD, hs, ↓reduceIte]
          rw [← δ.dToH.map_tgt, ht]
      let P : PartiallyRootedGraph.{u} := {
        V := PUnit.{u + 1}
        E := PEmpty.{u + 1}
        graph := ⟨PEmpty.elim, PEmpty.elim⟩
        root? := fun _ ↦ none
      }
      let a : P ⟶ ρ.R := {
        onV := fun _ ↦ y
        onE := PEmpty.elim
        map_src := fun x ↦ x.elim
        map_tgt := fun x ↦ x.elim
        map_root? := fun _ _ h ↦ by simp [P] at h
      }
      let b : P ⟶ δ.D := {
        onV := fun _ ↦ vD
        onE := PEmpty.elim
        map_src := fun x ↦ x.elim
        map_tgt := fun x ↦ x.elim
        map_root? := fun _ _ h ↦ by simp [P] at h
      }
      have hab : a ≫ δ.m' = b ≫ δ.dToH := by
        ext x
        · exact hvD.symm
        · exact x.elim
      let cone := PullbackCone.mk a b hab
      let kHom : P ⟶ ρ.K := δ.right_pullback.isLimit.lift cone
      have hfac : kHom ≫ ρ.r = a := δ.right_pullback.isLimit.fac cone WalkingCospan.left
      have hky : ρ.r.onV (kHom.onV PUnit.unit) = y :=
        congrArg (fun f : P ⟶ ρ.R ↦ f.onV PUnit.unit) hfac
      exact hy (kHom.onV PUnit.unit) hky
  exact ⟨⟨δ.D, δ.m', δ.kToD, δ.dToH, δ.m, δ.dToG, δ.m'_inj, δ.m_inj, hdang_rev,
    δ.right_pushout, δ.right_pullback, δ.left_pushout, δ.left_pullback, hG⟩⟩

/-! ### Part 3: Elimination of the `skip` Anomaly in Root-Reflecting Mode (§2.5) -/

/-- Single non-root node in `PartiallyRootedGraph`. -/
@[expose] def prNonRootNode : PartiallyRootedGraph.{0} where
  V := Unit
  E := PEmpty
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  root? _ := some false

/-- Single interface node with undefined rootedness (`none`) in `PartiallyRootedGraph`
(`main.tex:437`). -/
@[expose] def prUndefNode : PartiallyRootedGraph.{0} where
  V := Unit
  E := PEmpty
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  root? _ := none

/-- Single root node in `PartiallyRootedGraph`. -/
@[expose] def prRootNode : PartiallyRootedGraph.{0} where
  V := Unit
  E := PEmpty
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  root? _ := some true

/-- The root-introducing rule `prNonRootNode ← prUndefNode → prRootNode` in Campbell's
partially-rooted category (`main.tex:426, 437`). -/
@[expose] def prRootIntroRule : PartiallyRootedRule.{0} where
  L := prNonRootNode
  K := prUndefNode
  R := prRootNode
  l := ⟨id, PEmpty.elim, fun e ↦ e.elim, fun e ↦ e.elim, fun _ _ h ↦ by simp [prUndefNode] at h⟩
  r := ⟨id, PEmpty.elim, fun e ↦ e.elim, fun e ↦ e.elim, fun _ _ h ↦ by simp [prUndefNode] at h⟩
  L_total := (PartiallyRootedGraph.isTotal_iff _).mpr fun _ ↦ by simp [prNonRootNode]
  R_total := (PartiallyRootedGraph.isTotal_iff _).mpr fun _ ↦ by simp [prRootNode]
  l_inj := (PartiallyRootedHom.isInjective_iff _).mpr ⟨fun _ _ h ↦ h, fun e ↦ e.elim⟩
  r_inj := (PartiallyRootedHom.isInjective_iff _).mpr ⟨fun _ _ h ↦ h, fun e ↦ e.elim⟩

/-- The LHS node of `prRootIntroRule` is a non-root node (`some false`). -/
@[simp] lemma prRootIntroRule_L_root? (v : prRootIntroRule.L.V) :
    prRootIntroRule.L.root? v = some false := rfl

/-- Number of root nodes in a finite `PartiallyRootedGraph`. -/
def PartiallyRootedGraph.numRoots (G : PartiallyRootedGraph.{0}) [Fintype G.V] : ℕ :=
  (Finset.univ.filter fun v : G.V ↦ G.root? v = some true).card

/-- Card formula for `PartiallyRootedGraph.numRoots`. -/
lemma PartiallyRootedGraph.numRoots_eq_card (G : PartiallyRootedGraph.{0}) [Fintype G.V] :
    G.numRoots = (Finset.univ.filter fun v : G.V ↦ G.root? v = some true).card := by
  rfl

/-- **§2.5 No-`skip` Theorem (`sec:rootrefl`, `main.tex:426, 437`)**: In root-reflecting mode,
applying the root-introducing rule `prRootIntroRule` to any finite totally-rooted host graph `G`:
(1) can NEVER match an existing root node (`G.root? (m.onV ()) = some false`), and
(2) produces a totally-rooted graph `H` with strictly one more root node
    (`H.numRoots = G.numRoots + 1`), so the rule can never behave like `skip`. -/
theorem partiallyRooted_rootIntro_no_skip (G : PartiallyRootedGraph.{0}) [Fintype G.V]
    (hG : G.IsTotal) (m : prRootIntroRule.L ⟶ G) :
    G.root? (m.onV ()) = some false ∧
    ∃ (H : PartiallyRootedGraph.{0}) (_ : Fintype H.V),
      H.IsTotal ∧
      Nonempty (NaturalDirectDerivation prRootIntroRule G H) ∧
      H.numRoots = G.numRoots + 1 := by
  classical
  have hm_false : G.root? (m.onV ()) = some false := m.map_root? () false rfl
  have hm_inj : m.IsInjective := ⟨fun _ _ _ ↦ rfl, fun e ↦ e.elim⟩
  have hdang : DanglingCondition prRootIntroRule m := fun v hv ↦ absurd rfl (hv ())
  let H : PartiallyRootedGraph.{0} := {
    V := G.V
    E := G.E
    graph := G.graph
    root? := fun x ↦ if x = m.onV () then some true else G.root? x
  }
  have hH_total : H.IsTotal := fun x ↦ by
    simp only [H]
    split_ifs
    · simp
    · exact hG x
  let D : PartiallyRootedGraph.{0} := {
    V := G.V
    E := G.E
    graph := G.graph
    root? := fun x ↦ if x = m.onV () then none else G.root? x
  }
  let kToD : prRootIntroRule.K ⟶ D := {
    onV := fun _ ↦ m.onV ()
    onE := PEmpty.elim
    map_src := fun e ↦ e.elim
    map_tgt := fun e ↦ e.elim
    map_root? := fun _ _ h ↦ by simp [prRootIntroRule, prUndefNode] at h
  }
  let dToG : D ⟶ G := {
    onV := id
    onE := id
    map_src := fun _ ↦ rfl
    map_tgt := fun _ ↦ rfl
    map_root? := fun x c hxc ↦ by
      by_cases hx : x = m.onV ()
      · simp [D, hx] at hxc
      · simpa [D, hx] using hxc
  }
  let m' : prRootIntroRule.R ⟶ H := {
    onV := fun _ ↦ m.onV ()
    onE := PEmpty.elim
    map_src := fun e ↦ e.elim
    map_tgt := fun e ↦ e.elim
    map_root? := fun _ c hc ↦ by
      simp only [prRootIntroRule, prRootNode, Option.some.injEq] at hc
      subst hc
      simp [H]
  }
  let dToH : D ⟶ H := {
    onV := id
    onE := id
    map_src := fun _ ↦ rfl
    map_tgt := fun _ ↦ rfl
    map_root? := fun x c hxc ↦ by
      by_cases hx : x = m.onV ()
      · simp [D, hx] at hxc
      · simp only [D, hx, ↓reduceIte] at hxc
        simp only [H, id_eq, hx, ↓reduceIte, hxc]
  }
  have hleft_comm : prRootIntroRule.l ≫ m = kToD ≫ dToG := by
    ext v
    · rfl
    · exact v.elim
  have hright_comm : prRootIntroRule.r ≫ m' = kToD ≫ dToH := by
    ext v
    · rfl
    · exact v.elim
  have hleft_po : IsPushout prRootIntroRule.l kToD m dToG := by
    apply IsPushout.mk' hleft_comm
    · intro T φ φ' _ h₂
      ext v
      · exact congrArg (fun f : D ⟶ T ↦ f.onV v) h₂
      · exact congrArg (fun f : D ⟶ T ↦ f.onE v) h₂
    · intro T a b hab
      refine ⟨⟨b.onV, b.onE, b.map_src, b.map_tgt, fun x c hxc ↦ ?_⟩, ?_, ?_⟩
      · by_cases hx : x = m.onV ()
        · subst hx
          have hba : b.onV (m.onV ()) = a.onV () :=
            (congrArg (fun f : prRootIntroRule.K ⟶ T ↦ f.onV ()) hab).symm
          rw [hba]
          have hc : c = false := Option.some.inj (hxc.symm.trans hm_false)
          subst hc
          exact a.map_root? () false rfl
        · exact b.map_root? x c (by simp [D, hx, hxc])
      · ext v
        · cases v
          exact (congrArg (fun f : prRootIntroRule.K ⟶ T ↦ f.onV ()) hab).symm
        · exact v.elim
      · ext <;> rfl
  have hleft_pb : IsPullback prRootIntroRule.l kToD m dToG := by
    apply IsPullback.mk' hleft_comm
    · intro T φ φ' _ _
      ext t
      · rfl
      · exact (φ.onE t).elim
    · intro T a b hab
      refine ⟨⟨fun _ ↦ (), fun e ↦ (a.onE e).elim, fun e ↦ (a.onE e).elim,
        fun e ↦ (a.onE e).elim, fun t c htc ↦ ?_⟩, ?_, ?_⟩
      · have hEq : b.onV t = m.onV () :=
          (congrArg (fun f : T ⟶ G ↦ f.onV t) hab).symm
        have hDc : D.root? (b.onV t) = some c := b.map_root? t c htc
        simp [D, hEq] at hDc
      · ext t
        · rfl
        · exact (a.onE t).elim
      · ext t
        · exact congrArg (fun f : T ⟶ G ↦ f.onV t) hab
        · exact (a.onE t).elim
  have hright_po : IsPushout prRootIntroRule.r kToD m' dToH := by
    apply IsPushout.mk' hright_comm
    · intro T φ φ' _ h₂
      ext v
      · exact congrArg (fun f : D ⟶ T ↦ f.onV v) h₂
      · exact congrArg (fun f : D ⟶ T ↦ f.onE v) h₂
    · intro T a b hab
      refine ⟨⟨b.onV, b.onE, b.map_src, b.map_tgt, fun x c hxc ↦ ?_⟩, ?_, ?_⟩
      · simp only [H] at hxc
        split_ifs at hxc with hx
        · subst hx
          have hc : c = true := Option.some.inj hxc.symm
          subst hc
          have hba : b.onV (m.onV ()) = a.onV () :=
            (congrArg (fun f : prRootIntroRule.K ⟶ T ↦ f.onV ()) hab).symm
          rw [hba]
          exact a.map_root? () true rfl
        · exact b.map_root? x c (by simp [D, hx, hxc])
      · ext v
        · cases v
          exact (congrArg (fun f : prRootIntroRule.K ⟶ T ↦ f.onV ()) hab).symm
        · exact v.elim
      · ext <;> rfl
  have hright_pb : IsPullback prRootIntroRule.r kToD m' dToH := by
    apply IsPullback.mk' hright_comm
    · intro T φ φ' _ _
      ext t
      · rfl
      · exact (φ.onE t).elim
    · intro T a b hab
      refine ⟨⟨fun _ ↦ (), fun e ↦ (a.onE e).elim, fun e ↦ (a.onE e).elim,
        fun e ↦ (a.onE e).elim, fun t c htc ↦ ?_⟩, ?_, ?_⟩
      · have hEq : b.onV t = m.onV () :=
          (congrArg (fun f : T ⟶ H ↦ f.onV t) hab).symm
        have hDc : D.root? (b.onV t) = some c := b.map_root? t c htc
        simp [D, hEq] at hDc
      · ext t
        · rfl
        · exact (a.onE t).elim
      · ext t
        · exact congrArg (fun f : T ⟶ H ↦ f.onV t) hab
        · exact (a.onE t).elim
  have hcard : @PartiallyRootedGraph.numRoots H ‹Fintype G.V› = G.numRoots + 1 := by
    unfold PartiallyRootedGraph.numRoots
    have hnotin : m.onV () ∉ Finset.univ.filter fun v : G.V ↦ G.root? v = some true := by
      simp [hm_false]
    have hset : (Finset.univ.filter fun v : G.V ↦ H.root? v = some true) =
        insert (m.onV ()) (Finset.univ.filter fun v : G.V ↦ G.root? v = some true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, H]
      by_cases hx : x = m.onV ()
      · simp [hx]
      · simp [hx]
    change (Finset.univ.filter fun v : G.V ↦ H.root? v = some true).card = _
    rw [hset, Finset.card_insert_of_notMem hnotin]
  refine ⟨hm_false, H, ‹Fintype G.V›, hH_total,
    ⟨⟨D, m, kToD, dToG, m', dToH, hm_inj, ⟨fun _ _ _ ↦ rfl, fun e ↦ e.elim⟩, hdang,
      hleft_po, hleft_pb, hright_po, hright_pb, hH_total⟩⟩, hcard⟩

end Papers.arxiv_2002_02914
