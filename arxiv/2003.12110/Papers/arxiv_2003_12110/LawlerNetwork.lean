module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12110.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel

/-!
# Lawler Flow Network and Hypergraph Max-Flow / Min-Cut (`arXiv:2003.12110`, Section 2)

This module formalizes Lawler's directed flow network transformation for weighted hypergraphs
(`main.tex:198-206`) on top of `MultiHypergraph` and `TauCeti.SetFlow`.

For a hypergraph `H = (V, E)` with hyperedge weights `ω : E → ℕ`, each hyperedge `e ∈ E` is
expanded into an in-node `e_i` (`LawlerNode.inNode e`) and an out-node `e_o`
(`LawlerNode.outNode e`) joined by a directed bridge edge `(e_i, e_o)` of capacity `ω(e)`.
For every pin `u ∈ e`, two directed external edges `(u, e_i)` and `(e_o, u)` are added with
capacity `extCap H ω = 1 + ∑ e ∈ E, ω(e)` strictly exceeding the total bridge capacity, acting
identically to infinite capacity for every finite flow, cut, and residual network.

## Main definitions

- `LawlerNode H`: vertices `vert u`, hyperedge in-nodes `inNode e`, and out-nodes `outNode e`.
- `LawlerHom H`: directed arrow family of the Lawler network (bridge edges and external pin edges).
- `lawlerCap H ω`: capacity assignment (`ω(e)` on bridge edges, `extCap H ω` on external edges).
- `lawlerVertSet H S`: embedding of a hypergraph terminal set `S` into `LawlerNode H`.
- `liftCutToLawler H A` and `projCutFromLawler H C`: cut translation between `H` and the Lawler
  network.

## Main results

- `lawlerFlow_sum_extIn_eq_bridge` and `lawlerFlow_sum_extOut_eq_bridge`: flow conservation at
  `inNode e` and `outNode e`.
- `lawlerFlow_extIn_lt_cap` and `lawlerFlow_extOut_lt_cap`: every feasible Lawler flow has strictly
  positive residual capacity on every forward external edge.
- `arrowSum_lawlerCap_liftCut`: lifted hypergraph cuts have Lawler capacity equal to `H.cutVal`.
- `lawler_minCut_bridge_only`: every minimum `S`-`T` cut in the Lawler network uses only bridge
  edges and projects to a minimum `(S, T)`-terminal cut in `H` (`main.tex:204`).
- `lawler_maxFlow_eq_hypergraph_minCut`: maximum `S`-`T` flow value in the Lawler network equals
  the minimum `(S, T)`-terminal hyperedge cut weight in `H` (`main.tex:199-205`).
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

section LawlerConstruction

universe u v

variable {V : Type u} {E : Type v}

/-- Node type of the Lawler flow network (`main.tex:201-203`) of a hypergraph `H`:
original vertices `vert v`, hyperedge in-nodes `inNode e`, and hyperedge out-nodes `outNode e`. -/
inductive LawlerNode (H : MultiHypergraph V E)
  | vert (v : H.verts)
  | inNode (e : H.edges)
  | outNode (e : H.edges)
  deriving DecidableEq

/-- Equivalence identifying `LawlerNode H` with `H.verts ⊕ (H.edges ⊕ H.edges)`. -/
def lawlerNodeEquiv (H : MultiHypergraph V E) :
    LawlerNode H ≃ H.verts ⊕ (H.edges ⊕ H.edges) where
  toFun
    | .vert v => Sum.inl v
    | .inNode e => Sum.inr (Sum.inl e)
    | .outNode e => Sum.inr (Sum.inr e)
  invFun
    | Sum.inl v => .vert v
    | Sum.inr (Sum.inl e) => .inNode e
    | Sum.inr (Sum.inr e) => .outNode e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- Finite instance on `LawlerNode H`. -/
instance instFintypeLawlerNode (H : MultiHypergraph V E) : Fintype (LawlerNode H) :=
  Fintype.ofEquiv _ (lawlerNodeEquiv H).symm

/-- Splitting a sum over `LawlerNode H` into vertices, in-nodes, and out-nodes. -/
theorem sum_lawlerNode {K : Type*} [AddCommMonoid K] (H : MultiHypergraph V E)
    (g : LawlerNode H → K) :
    ∑ x : LawlerNode H, g x =
      (∑ u : H.verts, g (.vert u)) +
        ((∑ e : H.edges, g (.inNode e)) + ∑ e : H.edges, g (.outNode e)) := by
  rw [Fintype.sum_equiv (lawlerNodeEquiv H) g (fun y ↦ g ((lawlerNodeEquiv H).symm y))
    (fun x ↦ by simp)]
  simp [Fintype.sum_sum_type, lawlerNodeEquiv]

/-- Directed arrow family of the Lawler network (`main.tex:201-202`):
- external in-edges `(u, e_i)` for every pin `u ∈ e`;
- external out-edges `(e_o, u)` for every pin `u ∈ e`;
- bridge edges `(e_i, e_o)` for every hyperedge `e ∈ E`. -/
inductive LawlerHom (H : MultiHypergraph V E) : LawlerNode H → LawlerNode H → Type (max u v)
  | extIn (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1) :
      LawlerHom H (.vert u) (.inNode e)
  | extOut (e : H.edges) (u : H.verts) (hu : u.1 ∈ H.inc e.1) :
      LawlerHom H (.outNode e) (.vert u)
  | bridge (e : H.edges) :
      LawlerHom H (.inNode e) (.outNode e)

/-- Finite instance on every hom-type of `LawlerHom H`. -/
instance instFintypeLawlerHom [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E) :
    ∀ x y : LawlerNode H, Fintype (LawlerHom H x y)
  | .vert u, .inNode e =>
    if h : u.1 ∈ H.inc e.1 then
      ⟨{.extIn u e h}, fun a ↦ by cases a; exact Finset.mem_singleton_self _⟩
    else
      ⟨∅, fun a ↦ by cases a with | extIn _ _ hp => exact absurd hp h⟩
  | .outNode e, .vert u =>
    if h : u.1 ∈ H.inc e.1 then
      ⟨{.extOut e u h}, fun a ↦ by cases a; exact Finset.mem_singleton_self _⟩
    else
      ⟨∅, fun a ↦ by cases a with | extOut _ _ hp => exact absurd hp h⟩
  | .inNode e₁, .outNode e₂ =>
    if h : e₁ = e₂ then
      ⟨{h ▸ .bridge e₁}, fun a ↦ by
        cases a; exact Finset.mem_singleton_self _⟩
    else
      ⟨∅, fun a ↦ by cases a; exact absurd rfl h⟩
  | .vert _, .vert _ => ⟨∅, fun a ↦ nomatch a⟩
  | .vert _, .outNode _ => ⟨∅, fun a ↦ nomatch a⟩
  | .inNode _, .vert _ => ⟨∅, fun a ↦ nomatch a⟩
  | .inNode _, .inNode _ => ⟨∅, fun a ↦ nomatch a⟩
  | .outNode _, .inNode _ => ⟨∅, fun a ↦ nomatch a⟩
  | .outNode _, .outNode _ => ⟨∅, fun a ↦ nomatch a⟩

/-- External in-arrow `(u, e_i)` for a pin `u ∈ e`. -/
abbrev extInArrow {H : MultiHypergraph V E} (u : H.verts) (e : H.edges)
    (hu : u.1 ∈ H.inc e.1) : LawlerHom H (.vert u) (.inNode e) :=
  .extIn u e hu

/-- External out-arrow `(e_o, u)` for a pin `u ∈ e`. -/
abbrev extOutArrow {H : MultiHypergraph V E} (e : H.edges) (u : H.verts)
    (hu : u.1 ∈ H.inc e.1) : LawlerHom H (.outNode e) (.vert u) :=
  .extOut e u hu

/-- Bridge arrow `(e_i, e_o)` for a hyperedge `e ∈ E`. -/
abbrev bridgeArrow {H : MultiHypergraph V E} (e : H.edges) :
    LawlerHom H (.inNode e) (.outNode e) :=
  .bridge e

/-- Finite capacity threshold `1 + ∑ e ∈ E, ω(e)` modeling infinite capacity on external edges of
the Lawler network (`main.tex:202`). -/
def extCap (H : MultiHypergraph V E) (ω : E → ℕ) : ℤ :=
  1 + ∑ e ∈ H.edges, (ω e : ℤ)

/-- `extCap H ω` is strictly positive. -/
lemma extCap_pos (H : MultiHypergraph V E) (ω : E → ℕ) : 0 < extCap H ω := by
  unfold extCap
  have hnonneg : (0 : ℤ) ≤ ∑ e ∈ H.edges, (ω e : ℤ) :=
    Finset.sum_nonneg fun e _ ↦ Int.natCast_nonneg _
  omega

/-- Every single hyperedge weight `ω e` (`e ∈ H.edges`) is strictly less than `extCap H ω`. -/
lemma weight_lt_extCap (H : MultiHypergraph V E) (ω : E → ℕ) {e : E} (he : e ∈ H.edges) :
    (ω e : ℤ) < extCap H ω := by
  unfold extCap
  have hle : (ω e : ℤ) ≤ ∑ e' ∈ H.edges, (ω e' : ℤ) :=
    Finset.single_le_sum (fun e' _ ↦ Int.natCast_nonneg (ω e')) he
  omega

/-- Capacity assignment of the Lawler network (`main.tex:201-202`): `ω(e)` on bridge edges and
`extCap H ω` on external pin edges. -/
def lawlerCap (H : MultiHypergraph V E) (ω : E → ℕ) : TauCeti.Assignment (LawlerHom H) ℤ
  | _, _, .extIn _ _ _ => extCap H ω
  | _, _, .extOut _ _ _ => extCap H ω
  | _, _, .bridge e => (ω e.1 : ℤ)

/-- Capacity of an external in-arrow is `extCap H ω`. -/
@[simp]
lemma lawlerCap_extInArrow (H : MultiHypergraph V E) (ω : E → ℕ) (u : H.verts) (e : H.edges)
    (hu : u.1 ∈ H.inc e.1) :
    lawlerCap H ω (extInArrow u e hu) = extCap H ω := by rfl

/-- Capacity of an external out-arrow is `extCap H ω`. -/
@[simp]
lemma lawlerCap_extOutArrow (H : MultiHypergraph V E) (ω : E → ℕ) (e : H.edges) (u : H.verts)
    (hu : u.1 ∈ H.inc e.1) :
    lawlerCap H ω (extOutArrow e u hu) = extCap H ω := by rfl

/-- Capacity of a bridge arrow `(e_i, e_o)` is `ω(e)`. -/
@[simp]
lemma lawlerCap_bridgeArrow (H : MultiHypergraph V E) (ω : E → ℕ) (e : H.edges) :
    lawlerCap H ω (bridgeArrow e) = (ω e.1 : ℤ) := by rfl

/-- All capacities in the Lawler network are nonnegative. -/
theorem lawlerCap_nonneg (H : MultiHypergraph V E) (ω : E → ℕ) : 0 ≤ lawlerCap H ω := by
  intro x y a
  cases a with
  | extIn _ _ _ => exact (extCap_pos H ω).le
  | extOut _ _ _ => exact (extCap_pos H ω).le
  | bridge _ => exact Int.natCast_nonneg _

section LawlerSums

variable [DecidableEq V] [DecidableEq E] {K : Type*} [AddCommMonoid K]

/-- Sum over `LawlerHom H (.vert u) (.inNode e)`. -/
lemma sum_lawlerHom_vert_inNode (H : MultiHypergraph V E) (u : H.verts) (e : H.edges)
    (g : LawlerHom H (.vert u) (.inNode e) → K) :
    ∑ a : LawlerHom H (.vert u) (.inNode e), g a =
      if hu : u.1 ∈ H.inc e.1 then g (.extIn u e hu) else 0 := by
  by_cases hu : u.1 ∈ H.inc e.1
  · have huniv : (Finset.univ : Finset (LawlerHom H (.vert u) (.inNode e))) =
        {.extIn u e hu} := by
      ext a; cases a; simp
    rw [huniv, Finset.sum_singleton]
    simp [hu]
  · have huniv : (Finset.univ : Finset (LawlerHom H (.vert u) (.inNode e))) = ∅ := by
      ext a; cases a with | extIn _ _ ha => exact absurd ha hu
    rw [huniv, Finset.sum_empty]
    simp [hu]

/-- Sum over `LawlerHom H (.outNode e) (.vert u)`. -/
lemma sum_lawlerHom_outNode_vert (H : MultiHypergraph V E) (e : H.edges) (u : H.verts)
    (g : LawlerHom H (.outNode e) (.vert u) → K) :
    ∑ a : LawlerHom H (.outNode e) (.vert u), g a =
      if hu : u.1 ∈ H.inc e.1 then g (.extOut e u hu) else 0 := by
  by_cases hu : u.1 ∈ H.inc e.1
  · have huniv : (Finset.univ : Finset (LawlerHom H (.outNode e) (.vert u))) =
        {.extOut e u hu} := by
      ext a; cases a; simp
    rw [huniv, Finset.sum_singleton]
    simp [hu]
  · have huniv : (Finset.univ : Finset (LawlerHom H (.outNode e) (.vert u))) = ∅ := by
      ext a; cases a with | extOut _ _ ha => exact absurd ha hu
    rw [huniv, Finset.sum_empty]
    simp [hu]

/-- Sum over `LawlerHom H (.inNode e) (.outNode e)` at a matching edge. -/
lemma sum_lawlerHom_inNode_outNode_self (H : MultiHypergraph V E) (e : H.edges)
    (g : LawlerHom H (.inNode e) (.outNode e) → K) :
    ∑ a : LawlerHom H (.inNode e) (.outNode e), g a = g (.bridge e) := by
  have huniv : (Finset.univ : Finset (LawlerHom H (.inNode e) (.outNode e))) = {.bridge e} := by
    ext a; cases a; simp
  rw [huniv, Finset.sum_singleton]

/-- Sum over `LawlerHom H (.inNode e₁) (.outNode e₂)` vanishes for `e₁ ≠ e₂`. -/
lemma sum_lawlerHom_inNode_outNode_ne (H : MultiHypergraph V E) {e₁ e₂ : H.edges} (h : e₁ ≠ e₂)
    (g : LawlerHom H (.inNode e₁) (.outNode e₂) → K) :
    ∑ a : LawlerHom H (.inNode e₁) (.outNode e₂), g a = 0 := by
  have huniv : (Finset.univ : Finset (LawlerHom H (.inNode e₁) (.outNode e₂))) = ∅ := by
    ext a; cases a; exact absurd rfl h
  rw [huniv, Finset.sum_empty]

/-- Excess of an assignment `f` at an in-node `inNode e`. -/
theorem excessAt_inNode {G : Type*} [AddCommGroup G] (H : MultiHypergraph V E)
    (f : TauCeti.Assignment (LawlerHom H) G) (e : H.edges) :
    TauCeti.excessAt f (.inNode e) =
      (∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then f (extInArrow u e hu) else 0) -
        f (bridgeArrow e) := by
  rw [TauCeti.excessAt_def]
  simp only [sum_lawlerNode, sum_lawlerHom_vert_inNode]
  have h0 : ∀ x, ∑ a : LawlerHom H (.inNode x) (.inNode e), f a = 0 := fun _ ↦ Finset.sum_empty
  have h1 : ∀ x, ∑ a : LawlerHom H (.outNode x) (.inNode e), f a = 0 := fun _ ↦ Finset.sum_empty
  have h2 : ∀ u, ∑ a : LawlerHom H (.inNode e) (.vert u), f a = 0 := fun _ ↦ Finset.sum_empty
  have h3 : ∀ x, ∑ a : LawlerHom H (.inNode e) (.inNode x), f a = 0 := fun _ ↦ Finset.sum_empty
  simp only [h0, h1, h2, h3, Finset.sum_const_zero, add_zero, zero_add]
  have hbr : (∑ e₂ : H.edges, ∑ a : LawlerHom H (.inNode e) (.outNode e₂), f a) =
      f (.bridge e) := by
    rw [Finset.sum_eq_single e]
    · exact sum_lawlerHom_inNode_outNode_self H e (fun a ↦ f a)
    · intro b _ hb; exact sum_lawlerHom_inNode_outNode_ne H hb.symm (fun a ↦ f a)
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hbr]

/-- Excess of an assignment `f` at an out-node `outNode e`. -/
theorem excessAt_outNode {G : Type*} [AddCommGroup G] (H : MultiHypergraph V E)
    (f : TauCeti.Assignment (LawlerHom H) G) (e : H.edges) :
    TauCeti.excessAt f (.outNode e) =
      f (bridgeArrow e) -
        ∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then f (extOutArrow e u hu) else 0 := by
  rw [TauCeti.excessAt_def]
  simp only [sum_lawlerNode, sum_lawlerHom_outNode_vert]
  have h0 : ∀ u, ∑ a : LawlerHom H (.vert u) (.outNode e), f a = 0 := fun _ ↦ Finset.sum_empty
  have h1 : ∀ x, ∑ a : LawlerHom H (.outNode x) (.outNode e), f a = 0 := fun _ ↦ Finset.sum_empty
  have h2 : ∀ x, ∑ a : LawlerHom H (.outNode e) (.inNode x), f a = 0 := fun _ ↦ Finset.sum_empty
  have h3 : ∀ x, ∑ a : LawlerHom H (.outNode e) (.outNode x), f a = 0 := fun _ ↦ Finset.sum_empty
  simp only [h0, h1, h2, h3, Finset.sum_const_zero, add_zero, zero_add]
  have hbr : (∑ e₁ : H.edges, ∑ a : LawlerHom H (.inNode e₁) (.outNode e), f a) =
      f (.bridge e) := by
    rw [Finset.sum_eq_single e]
    · exact sum_lawlerHom_inNode_outNode_self H e (fun a ↦ f a)
    · intro b _ hb; exact sum_lawlerHom_inNode_outNode_ne H hb (fun a ↦ f a)
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hbr]

/-- Excess of an assignment `f` at an original vertex node `vert u`. -/
theorem excessAt_vert {G : Type*} [AddCommGroup G] (H : MultiHypergraph V E)
    (f : TauCeti.Assignment (LawlerHom H) G) (u : H.verts) :
    TauCeti.excessAt f (.vert u) =
      (∑ e : H.edges, if hu : u.1 ∈ H.inc e.1 then f (extOutArrow e u hu) else 0) -
        ∑ e : H.edges, if hu : u.1 ∈ H.inc e.1 then f (extInArrow u e hu) else 0 := by
  rw [TauCeti.excessAt_def]
  simp only [sum_lawlerNode, sum_lawlerHom_vert_inNode, sum_lawlerHom_outNode_vert]
  have h0 : ∀ v, ∑ a : LawlerHom H (.vert v) (.vert u), f a = 0 := fun _ ↦ Finset.sum_empty
  have h1 : ∀ e, ∑ a : LawlerHom H (.inNode e) (.vert u), f a = 0 := fun _ ↦ Finset.sum_empty
  have h2 : ∀ v, ∑ a : LawlerHom H (.vert u) (.vert v), f a = 0 := fun _ ↦ Finset.sum_empty
  have h3 : ∀ e, ∑ a : LawlerHom H (.vert u) (.outNode e), f a = 0 := fun _ ↦ Finset.sum_empty
  simp only [h0, h1, h2, h3, Finset.sum_const_zero, add_zero, zero_add]

end LawlerSums

/-- Embedding of a vertex subset `S : Finset V` into the Lawler network as `vert` nodes. -/
noncomputable def lawlerVertSet [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (S : Finset V) : Finset (LawlerNode H) :=
  (H.toSubFinset S).image LawlerNode.vert

/-- Membership characterization for `lawlerVertSet H S`. -/
lemma mem_lawlerVertSet_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S : Finset V} {x : LawlerNode H} :
    x ∈ lawlerVertSet H S ↔ ∃ u : H.verts, u.1 ∈ S ∧ x = .vert u := by
  simp only [lawlerVertSet, Finset.mem_image, MultiHypergraph.mem_toSubFinset_iff]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, hx.symm⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, hx.symm⟩⟩

/-- `vert u` belongs to `lawlerVertSet H S` iff `u.1 ∈ S`. -/
@[simp]
lemma vert_mem_lawlerVertSet_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S : Finset V} {u : H.verts} :
    LawlerNode.vert u ∈ lawlerVertSet H S ↔ u.1 ∈ S := by
  rw [mem_lawlerVertSet_iff]
  exact ⟨fun ⟨u', hu', h⟩ ↦ by cases h; exact hu', fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- No `inNode e` lies in `lawlerVertSet H S`. -/
@[simp]
lemma inNode_notMem_lawlerVertSet [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (S : Finset V) (e : H.edges) : LawlerNode.inNode e ∉ lawlerVertSet H S := by
  rw [mem_lawlerVertSet_iff]; rintro ⟨_, _, h⟩; cases h

/-- No `outNode e` lies in `lawlerVertSet H S`. -/
@[simp]
lemma outNode_notMem_lawlerVertSet [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (S : Finset V) (e : H.edges) : LawlerNode.outNode e ∉ lawlerVertSet H S := by
  rw [mem_lawlerVertSet_iff]; rintro ⟨_, _, h⟩; cases h

/-- Disjoint vertex sets embed to disjoint terminal sets in the Lawler network. -/
lemma disjoint_lawlerVertSet [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    {S T : Finset V} (hST : Disjoint S T) :
    Disjoint (lawlerVertSet H S) (lawlerVertSet H T) := by
  rw [Finset.disjoint_left]
  intro x hxS hxT
  obtain ⟨u, huS, rfl⟩ := mem_lawlerVertSet_iff.mp hxS
  exact Finset.disjoint_left.mp hST huS (vert_mem_lawlerVertSet_iff.mp hxT)

/-! ### Conservation and External-Edge Strict Slack in Feasible Lawler Flows -/

section LawlerFlowBasic

variable [DecidableEq V] [DecidableEq E]

/-- In any Lawler `SetFlow`, total incoming external flow to `inNode e` equals the bridge flow. -/
theorem lawlerFlow_sum_extIn_eq_bridge {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)) (e : H.edges) :
    (∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then f.toFun (extInArrow u e hu) else 0) =
      f.toFun (bridgeArrow e) := by
  have hc := f.conserve (.inNode e) (inNode_notMem_lawlerVertSet H S e)
    (inNode_notMem_lawlerVertSet H T e)
  rw [excessAt_inNode] at hc
  omega

/-- In any Lawler `SetFlow`, total outgoing external flow from `outNode e` equals the bridge flow.
-/
theorem lawlerFlow_sum_extOut_eq_bridge {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)) (e : H.edges) :
    (∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then f.toFun (extOutArrow e u hu) else 0) =
      f.toFun (bridgeArrow e) := by
  have hc := f.conserve (.outNode e) (outNode_notMem_lawlerVertSet H S e)
    (outNode_notMem_lawlerVertSet H T e)
  rw [excessAt_outNode] at hc
  omega

/-- Every external in-arrow of a feasible Lawler flow carries strictly less flow than `extCap H ω`,
so its forward residual capacity is always strictly positive. -/
theorem lawlerFlow_extIn_lt_cap {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T))
    (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1) :
    f.toFun (extInArrow u e hu) < extCap H ω := by
  have hterm : f.toFun (extInArrow u e hu) ≤
      ∑ v : H.verts, if hv : v.1 ∈ H.inc e.1 then f.toFun (extInArrow v e hv) else 0 := by
    have hle := Finset.single_le_sum
      (f := fun v : H.verts ↦ if hv : v.1 ∈ H.inc e.1 then f.toFun (extInArrow v e hv) else 0)
      (fun v _ ↦ by
        split_ifs with hv
        · exact f.nonneg _
        · exact le_rfl)
      (Finset.mem_univ u)
    simpa [hu] using hle
  rw [lawlerFlow_sum_extIn_eq_bridge] at hterm
  have hbr : f.toFun (bridgeArrow e) ≤ (ω e.1 : ℤ) := f.le_cap (bridgeArrow e)
  exact (hterm.trans hbr).trans_lt (weight_lt_extCap H ω e.2)

/-- Every external out-arrow of a feasible Lawler flow carries strictly less flow than `extCap H ω`,
so its forward residual capacity is always strictly positive. -/
theorem lawlerFlow_extOut_lt_cap {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T))
    (e : H.edges) (u : H.verts) (hu : u.1 ∈ H.inc e.1) :
    f.toFun (extOutArrow e u hu) < extCap H ω := by
  have hterm : f.toFun (extOutArrow e u hu) ≤
      ∑ v : H.verts, if hv : v.1 ∈ H.inc e.1 then f.toFun (extOutArrow e v hv) else 0 := by
    have hle := Finset.single_le_sum
      (f := fun v : H.verts ↦ if hv : v.1 ∈ H.inc e.1 then f.toFun (extOutArrow e v hv) else 0)
      (fun v _ ↦ by
        split_ifs with hv
        · exact f.nonneg _
        · exact le_rfl)
      (Finset.mem_univ u)
    simpa [hu] using hle
  rw [lawlerFlow_sum_extOut_eq_bridge] at hterm
  have hbr : f.toFun (bridgeArrow e) ≤ (ω e.1 : ℤ) := f.le_cap (bridgeArrow e)
  exact (hterm.trans hbr).trans_lt (weight_lt_extCap H ω e.2)

/-- Forward residual capacity of every external in-arrow is strictly positive. -/
lemma lawlerFlow_resCap_extIn_pos {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T))
    (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1) :
    0 < TauCeti.residualCapacity 0 (lawlerCap H ω) f.toFun (Sum.inl (extInArrow u e hu)) := by
  simp only [TauCeti.residualCapacity_inl, lawlerCap_extInArrow, sub_pos]
  exact lawlerFlow_extIn_lt_cap f u e hu

/-- Forward residual capacity of every external out-arrow is strictly positive. -/
lemma lawlerFlow_resCap_extOut_pos {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T))
    (e : H.edges) (u : H.verts) (hu : u.1 ∈ H.inc e.1) :
    0 < TauCeti.residualCapacity 0 (lawlerCap H ω) f.toFun (Sum.inl (extOutArrow e u hu)) := by
  simp only [TauCeti.residualCapacity_inl, lawlerCap_extOutArrow, sub_pos]
  exact lawlerFlow_extOut_lt_cap f e u hu

end LawlerFlowBasic

/-! ### Cut Translation and Bridge-Only Min-Cut Correspondence (`main.tex:199-205`) -/

section LawlerCutsLift

/-- Canonical lift of a hypergraph vertex cut `A ⊆ H.verts` into the Lawler network:
- `vert u ∈ liftCutToLawler H A ↔ u.1 ∈ A`;
- `inNode e ∈ liftCutToLawler H A ↔ ∃ u ∈ H.inc e.1, u ∈ A`;
- `outNode e ∈ liftCutToLawler H A ↔ H.inc e.1 ⊆ A`. -/
noncomputable def liftCutToLawler (H : MultiHypergraph V E) (A : Finset V) :
    Finset (LawlerNode H) :=
  @Finset.filter (LawlerNode H)
    (fun
      | .vert u => u.1 ∈ A
      | .inNode e => ∃ u ∈ H.inc e.1, u ∈ A
      | .outNode e => H.inc e.1 ⊆ A)
    (Classical.decPred _) Finset.univ

/-- `vert u` lies in `liftCutToLawler H A` iff `u.1 ∈ A`. -/
@[simp]
lemma vert_mem_liftCutToLawler_iff {H : MultiHypergraph V E} {A : Finset V} {u : H.verts} :
    LawlerNode.vert u ∈ liftCutToLawler H A ↔ u.1 ∈ A := by
  classical simp [liftCutToLawler]

/-- `inNode e` lies in `liftCutToLawler H A` iff some pin of `e` lies in `A`. -/
lemma inNode_mem_liftCutToLawler_iff {H : MultiHypergraph V E} {A : Finset V} {e : H.edges} :
    LawlerNode.inNode e ∈ liftCutToLawler H A ↔ ∃ u ∈ H.inc e.1, u ∈ A := by
  classical simp [liftCutToLawler]

/-- `outNode e` lies in `liftCutToLawler H A` iff all pins of `e` lie in `A`. -/
lemma outNode_mem_liftCutToLawler_iff {H : MultiHypergraph V E} {A : Finset V} {e : H.edges} :
    LawlerNode.outNode e ∈ liftCutToLawler H A ↔ H.inc e.1 ⊆ A := by
  classical simp [liftCutToLawler]

end LawlerCutsLift

section LawlerCuts

variable [DecidableEq V] [DecidableEq E]

/-- Projection of a Lawler cut `C` back to the hypergraph vertex set `H.verts`. -/
def projCutFromLawler (H : MultiHypergraph V E) (C : Finset (LawlerNode H)) : Finset V :=
  H.toVertFinset (Finset.univ.filter fun u : H.verts ↦ LawlerNode.vert u ∈ C)

/-- Membership characterization for `projCutFromLawler`. -/
lemma mem_projCutFromLawler_iff {H : MultiHypergraph V E} {C : Finset (LawlerNode H)} {v : V} :
    v ∈ projCutFromLawler H C ↔ ∃ hv : v ∈ H.verts, LawlerNode.vert ⟨v, hv⟩ ∈ C := by
  simp [projCutFromLawler]

/-- `projCutFromLawler H C` is always a subset of `H.verts`. -/
lemma projCutFromLawler_subset_verts (H : MultiHypergraph V E) (C : Finset (LawlerNode H)) :
    projCutFromLawler H C ⊆ H.verts :=
  H.toVertFinset_subset_verts _

/-- Lifting an `(S, T)`-terminal cut of `H` gives an admissible Lawler cut. -/
theorem isAdmissible_liftCutToLawler {H : MultiHypergraph V E} {S T A : Finset V}
    (hA : H.IsTerminalCut S T A) :
    TauCeti.TerminalCut.IsAdmissible (lawlerVertSet H S) (lawlerVertSet H T)
      (liftCutToLawler H A) := by
  rw [TauCeti.TerminalCut.isAdmissible_iff]
  refine ⟨fun x hx ↦ ?_, Finset.disjoint_left.mpr fun x hxA hxT ↦ ?_⟩
  · obtain ⟨u, huS, rfl⟩ := mem_lawlerVertSet_iff.mp hx
    exact vert_mem_liftCutToLawler_iff.mpr (hA.2.1 huS)
  · obtain ⟨u, huT, rfl⟩ := mem_lawlerVertSet_iff.mp hxT
    exact Finset.disjoint_left.mp hA.2.2 (vert_mem_liftCutToLawler_iff.mp hxA) huT

/-- Projecting an admissible Lawler cut gives an `(S, T)`-terminal cut of `H` (when `S ⊆ H.verts`).
-/
theorem isTerminalCut_projCutFromLawler {H : MultiHypergraph V E} {S T : Finset V}
    (hS : S ⊆ H.verts) {C : Finset (LawlerNode H)}
    (hC : TauCeti.TerminalCut.IsAdmissible (lawlerVertSet H S) (lawlerVertSet H T) C) :
    H.IsTerminalCut S T (projCutFromLawler H C) := by
  refine ⟨projCutFromLawler_subset_verts H C, fun s hs ↦ ?_, Finset.disjoint_left.mpr fun v hv hvT ↦
    ?_⟩
  · rw [mem_projCutFromLawler_iff]
    exact ⟨hS hs, hC.subset (vert_mem_lawlerVertSet_iff.mpr hs)⟩
  · obtain ⟨hvV, hvC⟩ := mem_projCutFromLawler_iff.mp hv
    exact Finset.disjoint_left.mp hC.disjoint hvC
      ((vert_mem_lawlerVertSet_iff (u := ⟨v, hvV⟩)).mpr hvT)

/-- Exact formula for the Lawler cut capacity of any cut `C`, decomposed into external in-edges,
external out-edges, and bridge edges. -/
theorem arrowSum_lawlerCap_eq (H : MultiHypergraph V E) (ω : E → ℕ) (C : Finset (LawlerNode H)) :
    TauCeti.arrowSum (lawlerCap H ω) C Cᶜ =
      (∑ u : H.verts, ∑ e : H.edges,
          if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e ∉ C ∧ u.1 ∈ H.inc e.1 then
            extCap H ω else 0) +
      ((∑ e : H.edges,
          if LawlerNode.inNode e ∈ C ∧ LawlerNode.outNode e ∉ C then (ω e.1 : ℤ) else 0) +
        ∑ e : H.edges, ∑ u : H.verts,
          if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u ∉ C ∧ u.1 ∈ H.inc e.1 then
            extCap H ω else 0) := by
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [Finset.mem_compl, sum_lawlerNode]
  have h00 : ∀ u v, ∑ a : LawlerHom H (.vert u) (.vert v),
      (if LawlerNode.vert u ∈ C ∧ LawlerNode.vert v ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  have h02 : ∀ u e, ∑ a : LawlerHom H (.vert u) (.outNode e),
      (if LawlerNode.vert u ∈ C ∧ LawlerNode.outNode e ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  have h10 : ∀ e u, ∑ a : LawlerHom H (.inNode e) (.vert u),
      (if LawlerNode.inNode e ∈ C ∧ LawlerNode.vert u ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  have h11 : ∀ e₁ e₂, ∑ a : LawlerHom H (.inNode e₁) (.inNode e₂),
      (if LawlerNode.inNode e₁ ∈ C ∧ LawlerNode.inNode e₂ ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  have h21 : ∀ e₁ e₂, ∑ a : LawlerHom H (.outNode e₁) (.inNode e₂),
      (if LawlerNode.outNode e₁ ∈ C ∧ LawlerNode.inNode e₂ ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  have h22 : ∀ e₁ e₂, ∑ a : LawlerHom H (.outNode e₁) (.outNode e₂),
      (if LawlerNode.outNode e₁ ∈ C ∧ LawlerNode.outNode e₂ ∉ C then lawlerCap H ω a else 0) = 0 :=
    fun _ _ ↦ Finset.sum_empty
  simp only [h00, h02, h10, h11, h21, h22, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sum_lawlerHom_vert_inNode]
    split_ifs <;> simp_all
  · congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single e]
      · rw [sum_lawlerHom_inNode_outNode_self]
        rfl
      · intro b _ hb; exact sum_lawlerHom_inNode_outNode_ne H hb.symm _
      · intro h; exact absurd (Finset.mem_univ e) h
    · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [sum_lawlerHom_outNode_vert]
      split_ifs <;> simp_all

/-- The Lawler cut capacity of `liftCutToLawler H A` equals the hypergraph cut weight
`H.cutVal (fun e ↦ (ω e : ℤ)) A`. -/
theorem arrowSum_lawlerCap_liftCut (H : MultiHypergraph V E) (ω : E → ℕ) (A : Finset V) :
    TauCeti.arrowSum (lawlerCap H ω) (liftCutToLawler H A) (liftCutToLawler H A)ᶜ =
      H.cutVal (fun e ↦ (ω e : ℤ)) A := by
  rw [arrowSum_lawlerCap_eq]
  have hin : (∑ u : H.verts, ∑ e : H.edges,
      if LawlerNode.vert u ∈ liftCutToLawler H A ∧
          LawlerNode.inNode e ∉ liftCutToLawler H A ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    refine ite_eq_right fun ⟨huA, hnotIn, huInc⟩ ↦ ?_
    exact absurd (inNode_mem_liftCutToLawler_iff.mpr ⟨u.1, huInc,
      vert_mem_liftCutToLawler_iff.mp huA⟩) hnotIn
  have hout : (∑ e : H.edges, ∑ u : H.verts,
      if LawlerNode.outNode e ∈ liftCutToLawler H A ∧
          LawlerNode.vert u ∉ liftCutToLawler H A ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    refine ite_eq_right fun ⟨hOut, hnotU, huInc⟩ ↦ ?_
    exact absurd (vert_mem_liftCutToLawler_iff.mpr
      ((outNode_mem_liftCutToLawler_iff.mp hOut) huInc)) hnotU
  rw [hin, hout, zero_add, add_zero]
  have hbr : ∀ e : H.edges,
      (LawlerNode.inNode e ∈ liftCutToLawler H A ∧ LawlerNode.outNode e ∉ liftCutToLawler H A) ↔
        e.1 ∈ H.cutEdges A := fun e ↦ by
    rw [inNode_mem_liftCutToLawler_iff, outNode_mem_liftCutToLawler_iff,
      MultiHypergraph.mem_cutEdges_iff, Finset.not_subset]
    exact ⟨fun ⟨hu, hv⟩ ↦ ⟨e.2, hu, hv⟩, fun ⟨_, hu, hv⟩ ↦ ⟨hu, hv⟩⟩
  rw [MultiHypergraph.cutVal_def]
  have hfilter : H.edges.filter (· ∈ H.cutEdges A) = H.cutEdges A := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges A)]
  rw [← hfilter, Finset.sum_filter, ← Finset.sum_coe_sort H.edges]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  classical
  simp only [hbr e]

/-- Any Lawler cut with capacity strictly less than `extCap H ω` crosses no external edges. -/
theorem lawler_no_ext_cross_of_lt_extCap {H : MultiHypergraph V E} {ω : E → ℕ}
    {C : Finset (LawlerNode H)} (hlt : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ < extCap H ω) :
    (∀ u : H.verts, ∀ e : H.edges, u.1 ∈ H.inc e.1 →
      LawlerNode.vert u ∈ C → LawlerNode.inNode e ∈ C) ∧
    (∀ e : H.edges, ∀ u : H.verts, u.1 ∈ H.inc e.1 →
      LawlerNode.outNode e ∈ C → LawlerNode.vert u ∈ C) := by
  rw [arrowSum_lawlerCap_eq] at hlt
  have h1_nonneg : 0 ≤ ∑ u : H.verts, ∑ e : H.edges,
      if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e ∉ C ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun e _ ↦ by
      split_ifs
      · exact (extCap_pos H ω).le
      · exact le_rfl
  have h2_nonneg : 0 ≤ ∑ e : H.edges,
      if LawlerNode.inNode e ∈ C ∧ LawlerNode.outNode e ∉ C then (ω e.1 : ℤ) else 0 :=
    Finset.sum_nonneg fun e _ ↦ by
      split_ifs
      · exact Int.natCast_nonneg _
      · exact le_rfl
  have h3_nonneg : 0 ≤ ∑ e : H.edges, ∑ u : H.verts,
      if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u ∉ C ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0 :=
    Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun u _ ↦ by
      split_ifs
      · exact (extCap_pos H ω).le
      · exact le_rfl
  constructor
  · intro u e hu huC
    by_contra heC
    have hinner : extCap H ω ≤ ∑ e' : H.edges,
        if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u.1 ∈ H.inc e'.1 then
          extCap H ω else 0 := by
      have h := Finset.single_le_sum
        (f := fun e' : H.edges ↦
          if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u.1 ∈ H.inc e'.1 then
            extCap H ω else 0)
        (fun e' _ ↦ by
          split_ifs
          · exact (extCap_pos H ω).le
          · exact le_rfl)
        (Finset.mem_univ e)
      simpa [huC, heC, hu] using h
    have houter : (∑ e' : H.edges,
          if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u.1 ∈ H.inc e'.1 then
            extCap H ω else 0) ≤
        ∑ u' : H.verts, ∑ e' : H.edges,
          if LawlerNode.vert u' ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u'.1 ∈ H.inc e'.1 then
            extCap H ω else 0 :=
      Finset.single_le_sum
        (f := fun u' : H.verts ↦ ∑ e' : H.edges,
          if LawlerNode.vert u' ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u'.1 ∈ H.inc e'.1 then
            extCap H ω else 0)
        (fun u' _ ↦ Finset.sum_nonneg fun e' _ ↦ by
          split_ifs
          · exact (extCap_pos H ω).le
          · exact le_rfl)
        (Finset.mem_univ u)
    have hge := hinner.trans houter
    omega
  · intro e u hu heC
    by_contra huC
    have hinner : extCap H ω ≤ ∑ u' : H.verts,
        if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u' ∉ C ∧ u'.1 ∈ H.inc e.1 then
          extCap H ω else 0 := by
      have h := Finset.single_le_sum
        (f := fun u' : H.verts ↦
          if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u' ∉ C ∧ u'.1 ∈ H.inc e.1 then
            extCap H ω else 0)
        (fun u' _ ↦ by
          split_ifs
          · exact (extCap_pos H ω).le
          · exact le_rfl)
        (Finset.mem_univ u)
      simpa [heC, huC, hu] using h
    have houter : (∑ u' : H.verts,
          if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u' ∉ C ∧ u'.1 ∈ H.inc e.1 then
            extCap H ω else 0) ≤
        ∑ e' : H.edges, ∑ u' : H.verts,
          if LawlerNode.outNode e' ∈ C ∧ LawlerNode.vert u' ∉ C ∧ u'.1 ∈ H.inc e'.1 then
            extCap H ω else 0 :=
      Finset.single_le_sum
        (f := fun e' : H.edges ↦ ∑ u' : H.verts,
          if LawlerNode.outNode e' ∈ C ∧ LawlerNode.vert u' ∉ C ∧ u'.1 ∈ H.inc e'.1 then
            extCap H ω else 0)
        (fun e' _ ↦ Finset.sum_nonneg fun u' _ ↦ by
          split_ifs
          · exact (extCap_pos H ω).le
          · exact le_rfl)
        (Finset.mem_univ e)
    have hge := hinner.trans houter
    omega

/-- Any Lawler cut with capacity `< extCap H ω` has capacity at least the hypergraph cut weight of
its vertex projection `projCutFromLawler H C`. -/
theorem cutVal_projCutFromLawler_le {H : MultiHypergraph V E} {ω : E → ℕ}
    {C : Finset (LawlerNode H)} (hlt : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ < extCap H ω) :
    H.cutVal (fun e ↦ (ω e : ℤ)) (projCutFromLawler H C) ≤
      TauCeti.arrowSum (lawlerCap H ω) C Cᶜ := by
  obtain ⟨hIn, hOut⟩ := lawler_no_ext_cross_of_lt_extCap hlt
  rw [arrowSum_lawlerCap_eq]
  have h1 : (∑ u : H.verts, ∑ e : H.edges,
      if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e ∉ C ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦
      ite_eq_right fun ⟨huC, heC, hu⟩ ↦ absurd (hIn u e hu huC) heC
  have h3 : (∑ e : H.edges, ∑ u : H.verts,
      if LawlerNode.outNode e ∈ C ∧ LawlerNode.vert u ∉ C ∧ u.1 ∈ H.inc e.1 then
        extCap H ω else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun u _ ↦
      ite_eq_right fun ⟨heC, huC, hu⟩ ↦ absurd (hOut e u hu heC) huC
  rw [h1, h3, zero_add, add_zero]
  rw [MultiHypergraph.cutVal_def]
  have hfilter : H.edges.filter (· ∈ H.cutEdges (projCutFromLawler H C)) =
      H.cutEdges (projCutFromLawler H C) := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges _)]
  rw [← hfilter, Finset.sum_filter, ← Finset.sum_coe_sort H.edges]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hcut : e.1 ∈ H.cutEdges (projCutFromLawler H C)
  · obtain ⟨_, ⟨u, huInc, huP⟩, ⟨v, hvInc, hvP⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp hcut
    obtain ⟨huV, huC⟩ := mem_projCutFromLawler_iff.mp huP
    have hInC : LawlerNode.inNode e ∈ C := hIn ⟨u, huV⟩ e huInc huC
    have hOutNotC : LawlerNode.outNode e ∉ C := fun hOutC ↦
      hvP (mem_projCutFromLawler_iff.mpr ⟨H.inc_subset_verts e.2 hvInc,
        hOut e ⟨v, H.inc_subset_verts e.2 hvInc⟩ hvInc hOutC⟩)
    simp [hcut, hInC, hOutNotC]
  · simp only [hcut, ↓reduceIte]
    split_ifs
    · exact Int.natCast_nonneg _
    · exact le_rfl

/-- **Bridge-only minimum cuts in the Lawler network (`main.tex:204`)**:
for disjoint terminal sets `S, T ⊆ H.verts`, every minimum `S`-`T` cut `C` in the Lawler network:
1. crosses no external edges (only bridge edges leave `C`),
2. projects to a minimum `(S, T)`-terminal cut `projCutFromLawler H C` of `H` of equal weight, and
3. when all hyperedge weights are positive (`∀ e ∈ H.edges, 0 < ω e`), the crossing bridge edges
   of `C` coincide with `H.cutEdges (projCutFromLawler H C)`. -/
theorem lawler_minCut_bridge_only {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (hS : S ⊆ H.verts) (hST : Disjoint S T) {C : Finset (LawlerNode H)}
    (hC : TauCeti.TerminalCut.IsMinimum
      (fun X : Finset (LawlerNode H) ↦ TauCeti.arrowSum (lawlerCap H ω) X Xᶜ)
      (lawlerVertSet H S) (lawlerVertSet H T) C) :
    ((∀ u : H.verts, ∀ e : H.edges, u.1 ∈ H.inc e.1 →
        LawlerNode.vert u ∈ C → LawlerNode.inNode e ∈ C) ∧
      (∀ e : H.edges, ∀ u : H.verts, u.1 ∈ H.inc e.1 →
        LawlerNode.outNode e ∈ C → LawlerNode.vert u ∈ C)) ∧
      H.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T (projCutFromLawler H C) ∧
      TauCeti.arrowSum (lawlerCap H ω) C Cᶜ =
        H.cutVal (fun e ↦ (ω e : ℤ)) (projCutFromLawler H C) ∧
      ((∀ e ∈ H.edges, 0 < ω e) →
        ∀ e : H.edges, (LawlerNode.inNode e ∈ C ∧ LawlerNode.outNode e ∉ C) ↔
          e.1 ∈ H.cutEdges (projCutFromLawler H C)) := by
  have hS_cut : H.IsTerminalCut S T S := ⟨hS, Finset.Subset.rfl, hST⟩
  have hle_S : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ ≤ H.cutVal (fun e ↦ (ω e : ℤ)) S := by
    rw [← arrowSum_lawlerCap_liftCut H ω S]
    exact hC.le (isAdmissible_liftCutToLawler hS_cut)
  have hcutS_lt : H.cutVal (fun e ↦ (ω e : ℤ)) S < extCap H ω := by
    rw [MultiHypergraph.cutVal_def, extCap]
    have hle : ∑ e ∈ H.cutEdges S, (ω e : ℤ) ≤ ∑ e ∈ H.edges, (ω e : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (H.cutEdges_subset_edges S)
        (fun e _ _ ↦ Int.natCast_nonneg _)
    omega
  have hlt : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ < extCap H ω := hle_S.trans_lt hcutS_lt
  have hnoExt := lawler_no_ext_cross_of_lt_extCap hlt
  have hproj_adm : H.IsTerminalCut S T (projCutFromLawler H C) :=
    isTerminalCut_projCutFromLawler hS hC.admissible
  have hle_proj : H.cutVal (fun e ↦ (ω e : ℤ)) (projCutFromLawler H C) ≤
      TauCeti.arrowSum (lawlerCap H ω) C Cᶜ := cutVal_projCutFromLawler_le hlt
  have hge_proj : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ ≤
      H.cutVal (fun e ↦ (ω e : ℤ)) (projCutFromLawler H C) := by
    rw [← arrowSum_lawlerCap_liftCut H ω (projCutFromLawler H C)]
    exact hC.le (isAdmissible_liftCutToLawler hproj_adm)
  have heq : TauCeti.arrowSum (lawlerCap H ω) C Cᶜ =
      H.cutVal (fun e ↦ (ω e : ℤ)) (projCutFromLawler H C) := le_antisymm hge_proj hle_proj
  have hmin : H.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T (projCutFromLawler H C) := by
    refine ⟨hproj_adm, fun B hB ↦ ?_⟩
    rw [← heq, ← arrowSum_lawlerCap_liftCut H ω B]
    exact hC.le (isAdmissible_liftCutToLawler hB)
  refine ⟨hnoExt, hmin, heq, fun hpos e ↦ ?_⟩
  constructor
  · rintro ⟨hInC, hOutNotC⟩
    by_contra hnotCut
    have hcap_eq := heq
    rw [arrowSum_lawlerCap_eq] at hcap_eq
    have h1 : (∑ u : H.verts, ∑ e' : H.edges,
        if LawlerNode.vert u ∈ C ∧ LawlerNode.inNode e' ∉ C ∧ u.1 ∈ H.inc e'.1 then
          extCap H ω else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e' _ ↦
        ite_eq_right fun ⟨huC, he'C, hu⟩ ↦ absurd (hnoExt.1 u e' hu huC) he'C
    have h3 : (∑ e' : H.edges, ∑ u : H.verts,
        if LawlerNode.outNode e' ∈ C ∧ LawlerNode.vert u ∉ C ∧ u.1 ∈ H.inc e'.1 then
          extCap H ω else 0) = 0 :=
      Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun u _ ↦
        ite_eq_right fun ⟨he'C, huC, hu⟩ ↦ absurd (hnoExt.2 e' u hu he'C) huC
    rw [h1, h3, zero_add, add_zero, MultiHypergraph.cutVal_def] at hcap_eq
    have hfilter : H.edges.filter (· ∈ H.cutEdges (projCutFromLawler H C)) =
        H.cutEdges (projCutFromLawler H C) := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges _)]
    rw [← hfilter, Finset.sum_filter, ← Finset.sum_coe_sort H.edges] at hcap_eq
    have hlt_sum :
        (∑ e' : H.edges, if e'.1 ∈ H.cutEdges (projCutFromLawler H C) then (ω e'.1 : ℤ) else 0) <
        ∑ e' : H.edges,
          if LawlerNode.inNode e' ∈ C ∧ LawlerNode.outNode e' ∉ C then (ω e'.1 : ℤ) else 0 := by
      refine Finset.sum_lt_sum (fun e' _ ↦ ?_) ⟨e, Finset.mem_univ e, ?_⟩
      · by_cases hcut' : e'.1 ∈ H.cutEdges (projCutFromLawler H C)
        · obtain ⟨_, ⟨u, huInc, huP⟩, ⟨v, hvInc, hvP⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp hcut'
          obtain ⟨huV, huC⟩ := mem_projCutFromLawler_iff.mp huP
          have hIn' : LawlerNode.inNode e' ∈ C := hnoExt.1 ⟨u, huV⟩ e' huInc huC
          have hOut' : LawlerNode.outNode e' ∉ C := fun hOutC ↦
            hvP (mem_projCutFromLawler_iff.mpr ⟨H.inc_subset_verts e'.2 hvInc,
              hnoExt.2 e' ⟨v, H.inc_subset_verts e'.2 hvInc⟩ hvInc hOutC⟩)
          simp [hcut', hIn', hOut']
        · simp only [hcut', ↓reduceIte]
          split_ifs
          · exact Int.natCast_nonneg _
          · exact le_rfl
      · simp [hnotCut, hInC, hOutNotC, hpos e.1 e.2]
    omega
  · intro hcut
    obtain ⟨_, ⟨u, huInc, huP⟩, ⟨v, hvInc, hvP⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp hcut
    obtain ⟨huV, huC⟩ := mem_projCutFromLawler_iff.mp huP
    exact ⟨hnoExt.1 ⟨u, huV⟩ e huInc huC, fun hOutC ↦
      hvP (mem_projCutFromLawler_iff.mpr ⟨H.inc_subset_verts e.2 hvInc,
        hnoExt.2 e ⟨v, H.inc_subset_verts e.2 hvInc⟩ hvInc hOutC⟩)⟩

/-- **Hypergraph max-flow / min-cut via the Lawler network (`main.tex:199-205`)**:
for disjoint terminal sets `S, T ⊆ H.verts`, there exist a maximum `S`-`T` flow `f` in the Lawler
network and a minimum `(S, T)`-terminal cut `A` in `H` such that `f.val = H.cutVal ω A`. -/
theorem lawler_maxFlow_eq_hypergraph_minCut (H : MultiHypergraph V E) (ω : E → ℕ)
    {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    ∃ (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T))
      (A : Finset V),
      f.IsMaximum ∧
        H.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T A ∧
        f.val = H.cutVal (fun e ↦ (ω e : ℤ)) A := by
  obtain ⟨f, C, hf, hC, hval⟩ := setFlow_maxFlow_eq_minCut (lawlerCap_nonneg H ω)
    (disjoint_lawlerVertSet H hST)
  obtain ⟨_, hminA, heqC, _⟩ := lawler_minCut_bridge_only hS hST hC
  exact ⟨f, projCutFromLawler H C, hf, hminA, hval.trans heqC⟩

/-- Lifting a minimum `(S, T)`-terminal cut of `H` produces a minimum `S`-`T` cut in the Lawler
network. -/
theorem isMinimum_liftCutToLawler {H : MultiHypergraph V E} {ω : E → ℕ} {S T A : Finset V}
    (hS : S ⊆ H.verts) (hST : Disjoint S T)
    (hA : H.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T A) :
    TauCeti.TerminalCut.IsMinimum
      (fun X : Finset (LawlerNode H) ↦ TauCeti.arrowSum (lawlerCap H ω) X Xᶜ)
      (lawlerVertSet H S) (lawlerVertSet H T) (liftCutToLawler H A) := by
  obtain ⟨f, C, _, hC, _⟩ := setFlow_maxFlow_eq_minCut (lawlerCap_nonneg H ω)
    (disjoint_lawlerVertSet H hST)
  obtain ⟨_, hminP, heqC, _⟩ := lawler_minCut_bridge_only hS hST hC
  rw [TauCeti.TerminalCut.isMinimum_iff]
  refine ⟨isAdmissible_liftCutToLawler hA.1, fun B hB ↦ ?_⟩
  rw [arrowSum_lawlerCap_liftCut, hA.val_eq hminP, ← heqC]
  exact hC.le hB

end LawlerCuts

end LawlerConstruction

end Papers.arxiv_2003_12110
