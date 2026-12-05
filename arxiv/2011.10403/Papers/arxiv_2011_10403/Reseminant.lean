module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2011_10403.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Structure Theory and Orbit Classification of Reseminant Graphs

Formalizes Section 7 (excluding the explicit $D_{10}$ Cauchy–Frobenius count of Corollary 7.8, in
`ReseminantCount.lean`) of Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime Graphs of
Solvable Groups* (`arXiv:2011.10403`), on Mathlib's `SimpleGraph`, `SimpleGraph.cycleGraph`,
`DihedralGroup`, and `MulAction.orbitRel.Quotient`.

## Main declarations

- Twins, clusters, base quotients (reusing `SimpleGraph.closedNeighborSet`): `IsTwin`,
  `twinSetoid`, `cluster`, `IsBaseGraph`,
  `baseGraph`, `IsBaseTransversal`, `baseGraphIsoOfIsBaseGraph`.
- Blowups & duplication closure: `blowup`, `DupClosure`, `IsReseminantFrom`, `IsReseminant`,
  `fromDupSeq`, `isReseminantFrom_iff_exists_blowup`.
- Ex 7.1 (`isBaseGraph_cycleGraph_five`, `autCycleGraphFiveMulEquivDihedral`,
  `natCard_aut_cycleGraph_five`), Prop 7.2 (`isBaseGraph_baseGraph`,
  `induce_baseTransversal_iso_baseGraph`, `baseGraph_iso_of_iso`,
  `baseGraph_iso_of_isReseminantFrom`), Lem 7.3–7.5 (`isBaseTransversal_image_of_iso`,
  `blowupIsoOfEquiv`, `exists_blowup_iso_extending_iff`, `isReseminantFrom_fromDupSeq`,
  `isReseminantFrom_iff_exists_dupSeq`, `fromDupSeq_iso_of_perm`), Thm 7.6 & Cor 7.7 (`TupleSum`,
  `GraphIsoSetoid`, `ReseminantIsoClass`, `blowup_iso_iff_same_orbit`,
  `reseminantIsoClassEquivOrbits`, `card_reseminantIsoClass_eq_card_orbits`), MPG closure &
  8-vertex witness (`isMPG_duplicateVertex`, `isMPG_of_isReseminant`, `wagnerComplGraph`,
  `isMPG_wagnerComplGraph`, `isBaseGraph_wagnerComplGraph`, `not_isReseminant_wagnerComplGraph`).

## Source correspondence

`Graph_Theory.tex` (`arXiv:2011.10403`), Section 7 (L834–938):
Defs (L834–836, L872–884), 8-vertex witness (L838–840), Ex 7.1 (L876–878), Prop 7.2 (L885–899),
Lem 7.3 (L900–910), Lem 7.4 (L912–917), Lem 7.5 (L918–924), Thm 7.6 (L925–932), Cor 7.7 (L933–938).
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

universe u v w

/-! ### 1. Twins, clusters, base graphs, and taking the base -/

section TwinsAndBase
variable {V W : Type*}

/-- True-twin relation: `u` and `v` have the same closed neighborhood `G.closedNeighborSet`. -/
def IsTwin (G : SimpleGraph V) (u v : V) : Prop :=
  G.closedNeighborSet u = G.closedNeighborSet v
/-- Definitional expansion of `IsTwin`. -/
theorem isTwin_def (G : SimpleGraph V) (u v : V) :
    IsTwin G u v = (G.closedNeighborSet u = G.closedNeighborSet v) := by rfl
/-- Characterization of `IsTwin`. -/
theorem isTwin_iff (G : SimpleGraph V) (u v : V) :
    IsTwin G u v ↔ G.closedNeighborSet u = G.closedNeighborSet v := by rfl
/-- Reflexivity of `IsTwin`. -/
theorem isTwin_refl (G : SimpleGraph V) (u : V) : IsTwin G u u := (isTwin_iff G u u).mpr rfl
/-- Symmetry of `IsTwin`. -/
theorem isTwin_symm {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) : IsTwin G v u :=
  (isTwin_iff G v u).mpr ((isTwin_iff G u v).mp h).symm
/-- Transitivity of `IsTwin`. -/
theorem isTwin_trans {G : SimpleGraph V} {u v w : V} (h1 : IsTwin G u v) (h2 : IsTwin G v w) :
    IsTwin G u w :=
  (isTwin_iff G u w).mpr (((isTwin_iff G u v).mp h1).trans ((isTwin_iff G v w).mp h2))

/-- Two vertices `u` and `v` are twins iff `u = v` or they are adjacent with identical adjacency
relations to all other vertices. -/
theorem isTwin_iff_eq_or_adj_and_forall (G : SimpleGraph V) (u v : V) :
    IsTwin G u v ↔
      u = v ∨ (G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := by
  rw [isTwin_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ⟨((mem_closedNeighborSet G u v).mp (h ▸ Or.inl rfl)).resolve_left (Ne.symm huv),
        fun w hwu hwv ↦ by simpa [mem_closedNeighborSet, hwu, hwv] using congrArg (w ∈ ·) h⟩
  · rcases h with rfl | ⟨huv, hall⟩
    · rfl
    · ext w; simp only [mem_closedNeighborSet]
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun _ ↦ Or.inr huv.symm, fun _ ↦ Or.inl rfl⟩
      · by_cases hwv : w = v
        · subst hwv; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr huv⟩
        · simp [hwu, hwv, hall w hwu hwv]

/-- Distinct twin vertices are adjacent. -/
theorem IsTwin.adj_of_ne {G : SimpleGraph V} {u v : V} (h : IsTwin G u v) (hne : u ≠ v) :
    G.Adj u v := ((isTwin_iff_eq_or_adj_and_forall G u v).mp h |>.resolve_left hne).1

private lemma IsTwin.adj_iff_of_not_twin {G : SimpleGraph V} {u u' v v' : V}
    (hu : IsTwin G u u') (hv : IsTwin G v v') (huv : ¬ IsTwin G u v) : G.Adj u v ↔ G.Adj u' v' := by
  have h1 : v ≠ u := fun h ↦ huv (h ▸ isTwin_refl G v)
  have h2 : v ≠ u' := fun h ↦ huv (h ▸ hu)
  have h4 : u' ≠ v' := fun h ↦ huv (isTwin_trans hu (h ▸ isTwin_symm hv))
  have s1 : G.Adj u v ↔ G.Adj u' v := by
    simpa [mem_closedNeighborSet, h1, h2] using congrArg (v ∈ ·) ((isTwin_iff G u u').mp hu)
  have s2 : G.Adj v u' ↔ G.Adj v' u' := by
    simpa [mem_closedNeighborSet, h2.symm, h4] using congrArg (u' ∈ ·) ((isTwin_iff G v v').mp hv)
  rw [s1, G.adj_comm, s2, G.adj_comm]

/-- Graph isomorphisms preserve `IsTwin`. -/
theorem iso_isTwin_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    IsTwin G u v ↔ IsTwin H (e u) (e v) := by
  rw [isTwin_iff, isTwin_iff, Set.ext_iff, Set.ext_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ by
    simpa [mem_closedNeighborSet, e.injective.eq_iff, e.map_adj_iff] using h (e x)⟩
  have := h (e.symm y); simp only [mem_closedNeighborSet] at this ⊢
  rw [← e.apply_symm_apply y, e.injective.eq_iff, e.injective.eq_iff, e.map_adj_iff, e.map_adj_iff]
  exact this

/-- The twin equivalence relation as a `Setoid V`. -/
def twinSetoid (G : SimpleGraph V) : Setoid V :=
  ⟨IsTwin G, isTwin_refl G, fun h ↦ isTwin_symm h, fun h1 h2 ↦ isTwin_trans h1 h2⟩
/-- Relation characterization of `twinSetoid`. -/
@[simp] theorem twinSetoid_r (G : SimpleGraph V) (u v : V) :
    (twinSetoid G).r u v ↔ IsTwin G u v := by rfl
/-- The *cluster* of a vertex `v` in `G`: its twin equivalence class. -/
def cluster (G : SimpleGraph V) (v : V) : Set V := {u : V | IsTwin G v u}
/-- Definitional expansion of `cluster`. -/
theorem cluster_def (G : SimpleGraph V) (v : V) : cluster G v = {u : V | IsTwin G v u} := by rfl
/-- Membership in `cluster G v`. -/
@[simp] theorem mem_cluster_iff (G : SimpleGraph V) (v u : V) :
    u ∈ cluster G v ↔ IsTwin G v u := by rfl

/-- A graph `G` is a *base graph* if no two distinct vertices are twins. -/
def IsBaseGraph (G : SimpleGraph V) : Prop := ∀ u v : V, IsTwin G u v → u = v
/-- Definitional expansion of `IsBaseGraph`. -/
theorem isBaseGraph_def (G : SimpleGraph V) :
    IsBaseGraph G = (∀ u v : V, IsTwin G u v → u = v) := by rfl
/-- Characterization of `IsBaseGraph`. -/
theorem isBaseGraph_iff (G : SimpleGraph V) :
    IsBaseGraph G ↔ ∀ u v : V, IsTwin G u v → u = v := by rfl
/-- Graph isomorphisms preserve `IsBaseGraph`. -/
theorem iso_isBaseGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBaseGraph G ↔ IsBaseGraph H := by
  rw [isBaseGraph_iff, isBaseGraph_iff]
  refine ⟨fun hG x y hxy ↦ ?_,
    fun hH u v huv ↦ e.injective (hH _ _ ((iso_isTwin_iff e _ _).mp huv))⟩
  have h := hG (e.symm x) (e.symm y) ((iso_isTwin_iff e _ _).mpr (by simpa using hxy))
  simpa using congrArg e h

/-- The *base graph* (twin quotient) of `G`, on `Quotient (twinSetoid G)`. -/
def baseGraph (G : SimpleGraph V) : SimpleGraph (Quotient (twinSetoid G)) where
  Adj := Quotient.lift₂ (fun u v ↦ ¬ IsTwin G u v ∧ G.Adj u v) (by
    intro u₁ v₁ u₂ v₂ hu hv; apply propext
    have hnt : ¬ IsTwin G u₁ v₁ ↔ ¬ IsTwin G u₂ v₂ :=
      not_congr ⟨fun h ↦ isTwin_trans (isTwin_symm hu) (isTwin_trans h hv),
        fun h ↦ isTwin_trans hu (isTwin_trans h (isTwin_symm hv))⟩
    by_cases h1 : IsTwin G u₁ v₁
    · simp [h1, (not_iff_not.mp hnt).mp h1]
    · simp [h1, hnt.mp h1, IsTwin.adj_iff_of_not_twin hu hv h1])
  symm := ⟨fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ⟨hnt, hadj⟩ ↦
    ⟨fun h ↦ hnt (isTwin_symm h), hadj.symm⟩⟩
  loopless := ⟨fun x ↦ Quotient.inductionOn x fun u ⟨hnt, _⟩ ↦ hnt (isTwin_refl G u)⟩
/-- Adjacency in `baseGraph G` on quotient representatives. -/
@[simp] theorem baseGraph_adj_mk (G : SimpleGraph V) (u v : V) :
    (baseGraph G).Adj (Quotient.mk (twinSetoid G) u) (Quotient.mk (twinSetoid G) v) ↔
      ¬ IsTwin G u v ∧ G.Adj u v := by rfl
/-- A *base transversal* picks exactly one vertex from each cluster of `G`. -/
def IsBaseTransversal (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ c : Quotient (twinSetoid G), ∃! v : V, v ∈ S ∧ Quotient.mk (twinSetoid G) v = c
/-- Definitional expansion of `IsBaseTransversal`. -/
theorem isBaseTransversal_def (G : SimpleGraph V) (S : Set V) :
    IsBaseTransversal G S = (∀ c : Quotient (twinSetoid G),
      ∃! v : V, v ∈ S ∧ Quotient.mk (twinSetoid G) v = c) := by rfl
/-- Characterization of `IsBaseTransversal`. -/
theorem isBaseTransversal_iff (G : SimpleGraph V) (S : Set V) :
    IsBaseTransversal G S ↔ ∀ c : Quotient (twinSetoid G),
      ∃! v : V, v ∈ S ∧ Quotient.mk (twinSetoid G) v = c := by rfl
/-- A base graph `G` is canonically isomorphic to `baseGraph G`. -/
def baseGraphIsoOfIsBaseGraph {G : SimpleGraph V} (hG : IsBaseGraph G) : baseGraph G ≃g G where
  toEquiv := ⟨Quotient.lift id (fun _ _ h ↦ hG _ _ h), Quotient.mk (twinSetoid G),
    fun x ↦ Quotient.inductionOn x fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun u v ↦ by
    change G.Adj u v ↔
      (baseGraph G).Adj (Quotient.mk (twinSetoid G) u) (Quotient.mk (twinSetoid G) v)
    rw [baseGraph_adj_mk]
    exact ⟨fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (hG u v h), hadj⟩, fun h ↦ h.2⟩

end TwinsAndBase

/-! ### 2. Clique blowup, duplication closure, and $\Gamma$-reseminant graphs -/

section BlowupAndReseminant

/-- Clique blowup of `G` replacing each vertex `v` by a clique of size `extra v + 1`. -/
def blowup {V : Type*} (G : SimpleGraph V) (extra : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (extra v + 1)) where
  Adj x y := (x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun h ↦ Or.inr h.symm)⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (G.loopless.irrefl x.1)⟩
/-- Adjacency characterization for `blowup G extra`. -/
@[simp] theorem blowup_adj {V : Type*} (G : SimpleGraph V) (extra : V → ℕ)
    (x y : Σ v : V, Fin (extra v + 1)) :
    (blowup G extra).Adj x y ↔ (x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1 := by rfl
/-- Cardinality of the vertex set of `blowup G extra`. -/
theorem card_blowup {V : Type*} [Fintype V] (extra : V → ℕ) :
    Fintype.card (Σ v : V, Fin (extra v + 1)) = Fintype.card V + ∑ v : V, extra v := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, add_comm]
private lemma mem_closedNeighborSet_blowup_iff {V : Type*} (G : SimpleGraph V) (extra : V → ℕ)
    (x z : Σ v : V, Fin (extra v + 1)) :
    z ∈ (blowup G extra).closedNeighborSet x ↔ z.1 ∈ G.closedNeighborSet x.1 := by
  simp only [mem_closedNeighborSet, blowup_adj]
  by_cases h1 : z.1 = x.1
  · by_cases hzx : z = x
    · simp [hzx]
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ Or.inr (Or.inl ⟨h1.symm, Ne.symm hzx⟩)⟩
  · simp [h1, Ne.symm h1, show z ≠ x from fun h ↦ h1 (congrArg Sigma.fst h)]
/-- Two vertices of `blowup G extra` are twins iff their base vertices are twins in `G`. -/
theorem isTwin_blowup_iff {V : Type*} (G : SimpleGraph V) (extra : V → ℕ)
    (x y : Σ v : V, Fin (extra v + 1)) : IsTwin (blowup G extra) x y ↔ IsTwin G x.1 y.1 := by
  rw [isTwin_iff, isTwin_iff]
  refine ⟨fun h ↦ Set.ext fun w ↦ ?_,
    fun h ↦ Set.ext fun z ↦ by
      rw [mem_closedNeighborSet_blowup_iff, mem_closedNeighborSet_blowup_iff, h]⟩
  simpa only [eq_iff_iff, mem_closedNeighborSet_blowup_iff] using
    congrArg (fun S : Set _ ↦ (⟨w, 0⟩ : Σ v, Fin (extra v + 1)) ∈ S) h

/-- Graph isomorphisms commute with `duplicateVertex`. -/
def isoDuplicateVertex {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : duplicateVertex G v ≃g duplicateVertex H (e v) where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp [e.map_adj_iff, e.injective.eq_iff]
/-- Blowing up `G` with zero extra copies recovers `G`. -/
def blowupZeroIso {V : Type*} (G : SimpleGraph V) : G ≃g blowup G (fun _ ↦ 0) where
  toEquiv := ⟨fun v ↦ ⟨v, 0⟩, fun x ↦ x.1, fun _ ↦ rfl, fun ⟨_, i⟩ ↦ by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; rfl⟩
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.coe_fn_mk, blowup_adj, ne_eq, Sigma.mk.injEq, heq_eq_eq, and_true]
    exact ⟨fun h ↦ h.resolve_left fun ⟨h1, h2⟩ ↦ h2 h1, Or.inr⟩

private def duplicateVertexBlowupIso {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (extra : V → ℕ) (x₀ : Σ v : V, Fin (extra v + 1)) :
    duplicateVertex (blowup G extra) x₀ ≃g
      blowup G (Function.update extra x₀.1 (extra x₀.1 + 1)) := by
  let extra' := Function.update extra x₀.1 (extra x₀.1 + 1)
  have hne : ∀ v, v ≠ x₀.1 → extra v + 1 = extra' v + 1 := fun v hv ↦ by simp [extra', hv]
  have hx0 : extra x₀.1 + 1 + 1 = extra' x₀.1 + 1 := by simp [extra']
  let toFun : Option (Σ v : V, Fin (extra v + 1)) → Σ v : V, Fin (extra' v + 1)
    | none => ⟨x₀.1, Fin.cast hx0 (Fin.last (extra x₀.1 + 1))⟩
    | some ⟨v, i⟩ => if hv : v = x₀.1 then ⟨x₀.1, Fin.cast hx0 (hv ▸ i).castSucc⟩
      else ⟨v, Fin.cast (hne v hv) i⟩
  let invFun : (Σ v : V, Fin (extra' v + 1)) → Option (Σ v : V, Fin (extra v + 1)) := fun ⟨v, j⟩ ↦
    if hv : v = x₀.1 then Fin.lastCases none (fun i ↦ some ⟨x₀.1, i⟩) (Fin.cast hx0.symm (hv ▸ j))
    else some ⟨v, Fin.cast (hne v hv).symm j⟩
  have hfst : ∀ x : Σ v : V, Fin (extra v + 1), (toFun (some x)).1 = x.1 := fun ⟨v, _⟩ ↦ by
    by_cases hv : v = x₀.1 <;> simp [toFun, hv]
  let e : Option (Σ v : V, Fin (extra v + 1)) ≃ Σ v : V, Fin (extra' v + 1) :=
    ⟨toFun, invFun, fun o ↦ by
      cases o with
      | none => simp [toFun, invFun]
      | some x =>
        rcases x with ⟨v, i⟩; by_cases hv : v = x₀.1
        · subst hv; simp [toFun, invFun]
        · simp [toFun, invFun, hv],
    fun ⟨v, j⟩ ↦ by
      by_cases hv : v = x₀.1
      · subst hv; generalize hj : Fin.cast hx0.symm j = j'
        rw [show j = Fin.cast hx0 j' by rw [← hj, Fin.cast_cast, Fin.cast_refl]; rfl]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j' <;> simp [toFun, invFun]
      · simp [toFun, invFun, hv]⟩
  have hns : ∀ y, (blowup G extra').Adj (e none) (e (some y)) ↔
      (duplicateVertex (blowup G extra) x₀).Adj none (some y) := fun y ↦ by
    rw [blowup_adj, duplicateVertex_adj_none_some, show (e none).1 = x₀.1 from rfl,
      show (e (some y)).1 = y.1 from hfst y, and_iff_left (e.injective.ne (by simp)), blowup_adj]
    by_cases hy : y = x₀
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  refine ⟨e, fun {a b} ↦ ?_⟩
  match a, b with
  | none, none => simp
  | none, some y => exact hns y
  | some x, none =>
    rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := duplicateVertex _ _)]; exact hns x
  | some x, some y =>
    rw [blowup_adj, duplicateVertex_adj_some_some, blowup_adj, e.injective.ne_iff, ne_eq,
      Option.some.injEq]
    change ((toFun (some x)).1 = (toFun (some y)).1 ∧ ¬ x = y) ∨
        G.Adj (toFun (some x)).1 (toFun (some y)).1 ↔ (x.1 = y.1 ∧ ¬ x = y) ∨ G.Adj x.1 y.1
    rw [hfst x, hfst y]
private lemma duplicateVertexBlowupIso_some_fst {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (extra : V → ℕ) (x₀ x : Σ v : V, Fin (extra v + 1)) :
    (duplicateVertexBlowupIso G extra x₀ (some x)).1 = x.1 := by
  rcases x with ⟨v, _⟩; by_cases hv : v = x₀.1 <;> simp [duplicateVertexBlowupIso, hv]

/-- Explicit extension of `ψ : G ≃g H` to `blowup G a ≃g blowup H b` when `∀ v, a v = b (ψ v)`. -/
def blowupIsoOfEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V → ℕ} {b : W → ℕ} (ψ : G ≃g H) (hsz : ∀ v, a v = b (ψ v)) :
    blowup G a ≃g blowup H b := by
  let e : (Σ v : V, Fin (a v + 1)) ≃ (Σ w : W, Fin (b w + 1)) :=
    Equiv.sigmaCongr ψ.toEquiv fun v ↦ (Fin.castOrderIso (congrArg (· + 1) (hsz v))).toEquiv
  refine ⟨e, fun {x y} ↦ ?_⟩
  rw [blowup_adj, blowup_adj, show (e x).1 = ψ x.1 from rfl, show (e y).1 = ψ y.1 from rfl,
    e.injective.ne_iff, ψ.injective.eq_iff, ψ.map_adj_iff]
/-- First coordinate of `blowupIsoOfEquiv`. -/
@[simp] theorem blowupIsoOfEquiv_fst {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V → ℕ} {b : W → ℕ} (ψ : G ≃g H) (hsz : ∀ v, a v = b (ψ v))
    (x : Σ v : V, Fin (a v + 1)) : (blowupIsoOfEquiv ψ hsz x).1 = ψ x.1 := by rfl
private def blowupIsoOfEq {V : Type*} {G : SimpleGraph V} {a b : V → ℕ} (h : ∀ v, a v = b v) :
    blowup G a ≃g blowup G b := blowupIsoOfEquiv Iso.refl h

/-- Inductive closure of `G` under finitely many `duplicateVertex` steps (same universe). -/
inductive DupClosure {V : Type u} (G : SimpleGraph V) : ∀ {U : Type u}, SimpleGraph U → Prop
  | refl : DupClosure G G
  | step {U : Type u} {K : SimpleGraph U} (h : DupClosure G K) (v : U) :
      DupClosure G (duplicateVertex K v)
/-- `H` is *`G`-reseminant* if it is isomorphic to a graph obtained from `G` by a finite sequence
of true-twin vertex duplications. -/
def IsReseminantFrom {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (U : Type u) (K : SimpleGraph U), DupClosure G K ∧ Nonempty (H ≃g K)
/-- Definitional expansion of `IsReseminantFrom`. -/
theorem isReseminantFrom_def {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsReseminantFrom G H =
      (∃ (U : Type u) (K : SimpleGraph U), DupClosure G K ∧ Nonempty (H ≃g K)) := by rfl
/-- Characterization of `IsReseminantFrom`. -/
theorem isReseminantFrom_iff {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsReseminantFrom G H ↔
      ∃ (U : Type u) (K : SimpleGraph U), DupClosure G K ∧ Nonempty (H ≃g K) := by rfl
/-- A graph is *reseminant* (class $\mathcal{R}$) if it is $C_5$-reseminant. -/
def IsReseminant {W : Type*} (H : SimpleGraph W) : Prop := IsReseminantFrom (cycleGraph 5) H
/-- Definitional expansion of `IsReseminant`. -/
theorem isReseminant_def {W : Type*} (H : SimpleGraph W) :
    IsReseminant H = IsReseminantFrom (cycleGraph 5) H := by rfl
/-- Characterization of `IsReseminant`. -/
theorem isReseminant_iff {W : Type*} (H : SimpleGraph W) :
    IsReseminant H ↔ IsReseminantFrom (cycleGraph 5) H := by rfl
/-- Graph isomorphisms preserve `IsReseminantFrom G`. -/
theorem iso_isReseminantFrom_iff {V : Type u} {W₁ : Type v} {W₂ : Type w}
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsReseminantFrom G H₁ ↔ IsReseminantFrom G H₂ := by
  rw [isReseminantFrom_iff, isReseminantFrom_iff]
  exact ⟨fun ⟨U, K, hK, ⟨φ⟩⟩ ↦ ⟨U, K, hK, ⟨e.symm.trans φ⟩⟩,
    fun ⟨U, K, hK, ⟨φ⟩⟩ ↦ ⟨U, K, hK, ⟨e.trans φ⟩⟩⟩

/-- Vertex type obtained after `R.length` vertex duplications starting from `V`. -/
def dupSeqVert (V : Type u) : List V → Type u
  | [] => V | _ :: R => Option (dupSeqVert V R)
/-- Canonical inclusion of the original vertices `V` into `dupSeqVert V R`. -/
def dupSeqOrig {V : Type u} : ∀ (R : List V), V → dupSeqVert V R
  | [], v => v | _ :: R, v => some (dupSeqOrig R v)
/-- The graph obtained from `G` by performing vertex duplications along `R : List V`. -/
def fromDupSeq {V : Type u} (G : SimpleGraph V) : ∀ (R : List V), SimpleGraph (dupSeqVert V R)
  | [] => G | v :: R => duplicateVertex (fromDupSeq G R) (dupSeqOrig R v)
private lemma dupClosure_fromDupSeq {V : Type u} (G : SimpleGraph V) :
    ∀ R : List V, DupClosure G (fromDupSeq G R)
  | [] => .refl | v :: R => .step (dupClosure_fromDupSeq G R) (dupSeqOrig R v)
/-- Every finite duplication sequence `R` yields a `G`-reseminant graph. -/
theorem isReseminantFrom_fromDupSeq {V : Type u} (G : SimpleGraph V) (R : List V) :
    IsReseminantFrom G (fromDupSeq G R) :=
  ⟨dupSeqVert V R, fromDupSeq G R, dupClosure_fromDupSeq G R, ⟨Iso.refl⟩⟩

private lemma fromDupSeq_iso_blowup_aux {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    ∀ R : List V,
      ∃ e : fromDupSeq G R ≃g blowup G (fun v ↦ R.count v), ∀ w : V, (e (dupSeqOrig R w)).1 = w
  | [] => ⟨blowupZeroIso G, fun _ ↦ rfl⟩
  | v :: R => by
    obtain ⟨e, he⟩ := fromDupSeq_iso_blowup_aux G R
    have hcount : ∀ w, Function.update (fun u ↦ R.count u) (e (dupSeqOrig R v)).1
        (R.count (e (dupSeqOrig R v)).1 + 1) w = (v :: R).count w := fun w ↦ by
      rw [he v]; by_cases hw : w = v
      · subst hw; simp [Function.update_self, List.count_cons_self]
      · simp [Function.update_of_ne hw, List.count_cons_of_ne (Ne.symm hw)]
    let φ1 := isoDuplicateVertex e (dupSeqOrig R v)
    let φ2 := duplicateVertexBlowupIso G (fun u ↦ R.count u) (e (dupSeqOrig R v))
    refine ⟨(φ1.trans φ2).trans (blowupIsoOfEq hcount), fun w ↦ ?_⟩
    change (φ2 (some (e (dupSeqOrig R w)))).1 = w; rw [duplicateVertexBlowupIso_some_fst, he w]
/-- Every `fromDupSeq G R` is isomorphic to `blowup G (fun v ↦ R.count v)`. -/
theorem fromDupSeq_iso_blowup {V : Type u} [DecidableEq V] (G : SimpleGraph V) (R : List V) :
    Nonempty (fromDupSeq G R ≃g blowup G (fun v ↦ R.count v)) :=
  let ⟨e, _⟩ := fromDupSeq_iso_blowup_aux G R; ⟨e⟩

/-- Every `G`-reseminant graph is isomorphic to some clique blowup `blowup G extra`. -/
theorem exists_blowup_of_isReseminantFrom {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsReseminantFrom G H) :
    ∃ extra : V → ℕ, Nonempty (H ≃g blowup G extra) := by
  classical
  rcases h with ⟨_, _, hK, ⟨e⟩⟩
  have hcl : ∀ {U : Type u} {K : SimpleGraph U}, DupClosure G K →
      ∃ extra : V → ℕ, Nonempty (K ≃g blowup G extra) := fun hK' ↦ by
    induction hK' with
    | refl => exact ⟨fun _ ↦ 0, ⟨blowupZeroIso G⟩⟩
    | step _ v ih =>
      obtain ⟨extra, ⟨φ⟩⟩ := ih
      exact ⟨Function.update extra (φ v).1 (extra (φ v).1 + 1),
        ⟨(isoDuplicateVertex φ v).trans (duplicateVertexBlowupIso G extra (φ v))⟩⟩
  obtain ⟨extra, ⟨φ⟩⟩ := hcl hK; exact ⟨extra, ⟨e.trans φ⟩⟩
private lemma exists_list_count_eq {V : Type u} [Finite V] [DecidableEq V] (extra : V → ℕ) :
    ∃ R : List V, ∀ v : V, extra v = R.count v := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨(Finset.univ : Finset V).toList.flatMap fun v ↦ List.replicate (extra v) v, fun v ↦ ?_⟩
  have haux : ∀ l : List V, l.Nodup →
      (l.map fun u ↦ (List.replicate (extra u) u).count v).sum =
        if v ∈ l then extra v else 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl; simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
      by_cases hav : v = a
      · subst hav; simp [hl.1]
      · simp [hav, Ne.symm hav, List.count_replicate]
  rw [List.count_flatMap]
  change extra v = ((Finset.univ : Finset V).toList.map
    fun u ↦ (List.replicate (extra u) u).count v).sum
  rw [haux _ (Finset.nodup_toList _)]; simp [Finset.mem_toList.mpr (Finset.mem_univ v)]
/-- For finite `V`, `H` is `G`-reseminant iff `H ≃g blowup G extra` for some `extra`. -/
theorem isReseminantFrom_iff_exists_blowup {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    IsReseminantFrom G H ↔ ∃ extra : V → ℕ, Nonempty (H ≃g blowup G extra) := by
  classical
  refine ⟨exists_blowup_of_isReseminantFrom, fun ⟨extra, ⟨e⟩⟩ ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_list_count_eq extra; obtain ⟨φ⟩ := fromDupSeq_iso_blowup G R
  exact (iso_isReseminantFrom_iff ((e.trans (blowupIsoOfEq hR)).trans φ.symm)).mpr
    (isReseminantFrom_fromDupSeq G R)

end BlowupAndReseminant

/-! ### 3. Example 7.1: $C_5$ is a base graph with automorphism group $D_{10}$ -/

section CycleFive

/-- The `5`-cycle `cycleGraph 5` is a base graph. -/
theorem isBaseGraph_cycleGraph_five : IsBaseGraph (cycleGraph 5) := fun u v huv ↦ by
  have hmem : ∀ w : Fin 5, (w = u ∨ (cycleGraph 5).Adj u w) ↔ (w = v ∨ (cycleGraph 5).Adj v w) :=
    fun w ↦ by
      simpa only [eq_iff_iff, mem_closedNeighborSet] using
        congrArg (w ∈ ·) ((isTwin_iff _ u v).mp huv)
  clear huv; revert hmem; revert u v; decide

private def cycleFiveRot (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 :=
  ⟨⟨(· - k), (· + k), (sub_add_cancel · k), (add_sub_cancel_right · k)⟩, fun {_ _} ↦ by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_sub_sub_cancel_right]⟩
private def cycleFiveRefl (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 :=
  ⟨⟨(k - ·), (k - ·), sub_sub_cancel k, sub_sub_cancel k⟩, fun {_ _} ↦ by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]⟩
private def zmod5ToFin (k : ZMod 5) : Fin 5 := ⟨k.val, k.val_lt⟩
private lemma zmod5ToFin_add (i j : ZMod 5) :
    zmod5ToFin (i + j) = zmod5ToFin i + zmod5ToFin j := by fin_cases i <;> fin_cases j <;> rfl
private lemma zmod5ToFin_sub (i j : ZMod 5) :
    zmod5ToFin (i - j) = zmod5ToFin i - zmod5ToFin j := by fin_cases i <;> fin_cases j <;> rfl
private def dihedralToAutCycleFive : DihedralGroup 5 →* (cycleGraph 5 ≃g cycleGraph 5) where
  toFun | .r k => cycleFiveRot (zmod5ToFin k) | .sr k => cycleFiveRefl (zmod5ToFin k)
  map_one' := RelIso.ext fun x ↦ sub_zero x
  map_mul' := by
    rintro (i | i) (j | j) <;> refine RelIso.ext fun x ↦ ?_
    · change x - zmod5ToFin (i + j) = x - zmod5ToFin j - zmod5ToFin i; rw [zmod5ToFin_add]; abel
    · change zmod5ToFin (j - i) - x = zmod5ToFin j - x - zmod5ToFin i; rw [zmod5ToFin_sub]; abel
    · change zmod5ToFin (i + j) - x = zmod5ToFin i - (x - zmod5ToFin j); rw [zmod5ToFin_add]; abel
    · change x - zmod5ToFin (j - i) = zmod5ToFin i - (zmod5ToFin j - x); rw [zmod5ToFin_sub]; abel

private lemma autCycleFive_eq_rot_or_refl (φ : cycleGraph 5 ≃g cycleGraph 5) :
    (φ = cycleFiveRot (-φ 0) ∧ φ 1 = φ 0 + 1) ∨ (φ = cycleFiveRefl (φ 0) ∧ φ 1 = φ 0 - 1) := by
  have hstep : ∀ x y : Fin 5, (cycleGraph 5).Adj x y → y = x + 1 ∨ y = x - 1 := by decide
  have hnext : ∀ x y z : Fin 5, (cycleGraph 5).Adj x y → (cycleGraph 5).Adj y z → z ≠ x →
      (y = x + 1 → z = y + 1) ∧ (y = x - 1 → z = y - 1) := by decide
  have ha : ∀ i : Fin 5, (cycleGraph 5).Adj (φ i) (φ (i + 1)) := fun i ↦
    φ.map_adj_iff.mpr (by revert i; decide)
  rcases hstep _ _ (ha 0) with h1 | h1
  · have h2 := (hnext _ _ _ (ha 0) (ha 1) (φ.injective.ne (by decide))).1 h1
    have h3 := (hnext _ _ _ (ha 1) (ha 2) (φ.injective.ne (by decide))).1 h2
    have h4 := (hnext _ _ _ (ha 2) (ha 3) (φ.injective.ne (by decide))).1 h3
    simp only [Fin.reduceAdd] at h1 h2 h3 h4
    refine Or.inl ⟨RelIso.ext fun x ↦ ?_, h1⟩
    change φ x = x - (-φ 0); rw [sub_neg_eq_add]
    fin_cases x <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h4, h3, h2, h1] <;> abel
  · have h2 := (hnext _ _ _ (ha 0) (ha 1) (φ.injective.ne (by decide))).2 h1
    have h3 := (hnext _ _ _ (ha 1) (ha 2) (φ.injective.ne (by decide))).2 h2
    have h4 := (hnext _ _ _ (ha 2) (ha 3) (φ.injective.ne (by decide))).2 h3
    simp only [Fin.reduceAdd] at h1 h2 h3 h4
    refine Or.inr ⟨RelIso.ext fun x ↦ ?_, h1⟩; change φ x = φ 0 - x
    fin_cases x <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h4, h3, h2, h1] <;> abel

/-- The automorphism group of `cycleGraph 5` is isomorphic to `DihedralGroup 5` ($D_{10}$). -/
def autCycleGraphFiveMulEquivDihedral : (cycleGraph 5 ≃g cycleGraph 5) ≃* DihedralGroup 5 :=
  (MulEquiv.mk
    { toFun := dihedralToAutCycleFive
      invFun := fun φ ↦
        if φ 1 = φ 0 + 1 then .r (-((φ 0).val : ZMod 5)) else .sr ((φ 0).val : ZMod 5)
      left_inv := fun g ↦ by
        cases g with
        | r k =>
          have h1 : dihedralToAutCycleFive (.r k) 1 = dihedralToAutCycleFive (.r k) 0 + 1 := by
            change (1 : Fin 5) - zmod5ToFin k = ((0 : Fin 5) - zmod5ToFin k) + 1; abel
          dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
          change DihedralGroup.r (-(((0 : Fin 5) - zmod5ToFin k).val : ZMod 5)) = .r k
          congr 1; fin_cases k <;> rfl
        | sr k =>
          have hne : dihedralToAutCycleFive (.sr k) 1 ≠ dihedralToAutCycleFive (.sr k) 0 + 1 := by
            change zmod5ToFin k - (1 : Fin 5) ≠ (zmod5ToFin k - (0 : Fin 5)) + 1
            fin_cases k <;> decide
          dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          change DihedralGroup.sr (((zmod5ToFin k - (0 : Fin 5)).val : ZMod 5)) = .sr k
          congr 1; fin_cases k <;> rfl
      right_inv := fun φ ↦ by
        have hval : ∀ a : Fin 5, zmod5ToFin (a.val : ZMod 5) = a := by decide
        have hneg : ∀ a : Fin 5, zmod5ToFin (-(a.val : ZMod 5)) = -a := by decide
        rcases autCycleFive_eq_rot_or_refl φ with ⟨hφ, h1⟩ | ⟨hφ, h1⟩
        · dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
          change cycleFiveRot (zmod5ToFin _) = φ; rw [hneg]; exact hφ.symm
        · have hne : φ 1 ≠ φ 0 + 1 := fun heq ↦ by
            rw [h1] at heq; have := congrArg (· - φ 0 + 1) heq
            simp [sub_eq_add_neg, add_assoc] at this
          dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          change cycleFiveRefl (zmod5ToFin _) = φ; rw [hval]; exact hφ.symm }
    dihedralToAutCycleFive.map_mul').symm
/-- Action of `DihedralGroup.r k` under `autCycleGraphFiveMulEquivDihedral.symm`. -/
@[simp] theorem autCycleGraphFiveMulEquivDihedral_symm_r (k : ZMod 5) (x : Fin 5) :
    autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k) x = x - ⟨k.val, k.val_lt⟩ := by rfl
/-- Action of `DihedralGroup.sr k` under `autCycleGraphFiveMulEquivDihedral.symm`. -/
@[simp] theorem autCycleGraphFiveMulEquivDihedral_symm_sr (k : ZMod 5) (x : Fin 5) :
    autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr k) x = ⟨k.val, k.val_lt⟩ - x := by rfl
/-- The automorphism group of `cycleGraph 5` has cardinality 10. -/
theorem natCard_aut_cycleGraph_five : Nat.card (cycleGraph 5 ≃g cycleGraph 5) = 10 := by
  rw [Nat.card_congr autCycleGraphFiveMulEquivDihedral.toEquiv, DihedralGroup.nat_card]

end CycleFive

/-! ### 4. Proposition 7.2: Base graphs and taking the base are dual -/

section BaseGraphDuality
variable {V W : Type*}

/-- Taking the base quotient of any simple graph produces a base graph. -/
theorem isBaseGraph_baseGraph (G : SimpleGraph V) : IsBaseGraph (baseGraph G) := by
  classical
  have hmem : ∀ a w : V, w ∈ G.closedNeighborSet a ↔
      Quotient.mk (twinSetoid G) w ∈
        (baseGraph G).closedNeighborSet (Quotient.mk (twinSetoid G) a) :=
    fun a w ↦ by
      simp only [mem_closedNeighborSet, Quotient.eq (r := twinSetoid G), twinSetoid_r,
        baseGraph_adj_mk]
      refine ⟨fun h ↦ h.elim (fun heq ↦ Or.inl (heq ▸ isTwin_refl G w)) fun hadj ↦
          if htw : IsTwin G a w then Or.inl (isTwin_symm htw) else Or.inr ⟨htw, hadj⟩,
        fun h ↦ h.elim (fun htw ↦ if hwa : w = a then Or.inl hwa
          else Or.inr ((isTwin_symm htw).adj_of_ne (Ne.symm hwa))) fun h ↦ Or.inr h.2⟩
  intro x y; refine Quotient.inductionOn₂ x y fun u v hxy ↦ ?_
  rw [Quotient.eq (r := twinSetoid G), twinSetoid_r, isTwin_iff]
  ext w; rw [hmem u w, hmem v w, (isTwin_iff _ _ _).mp hxy]

/-- Every base transversal `S` induces a subgraph isomorphic to `baseGraph G`. -/
theorem induce_baseTransversal_iso_baseGraph {G : SimpleGraph V} {S : Set V}
    (hS : IsBaseTransversal G S) : Nonempty (G.induce S ≃g baseGraph G) := by
  let f : S → Quotient (twinSetoid G) := fun x ↦ Quotient.mk (twinSetoid G) x.1
  have hbij : Function.Bijective f :=
    ⟨fun x y hxy ↦ let ⟨_, _, hu⟩ := hS (f x)
        Subtype.ext ((hu x.1 ⟨x.2, rfl⟩).trans (hu y.1 ⟨y.2, hxy.symm⟩).symm),
      fun c ↦ let ⟨v, ⟨hvS, hvc⟩, _⟩ := hS c; ⟨⟨v, hvS⟩, hvc⟩⟩
  refine ⟨⟨Equiv.ofBijective f hbij, fun {x y} ↦ ?_⟩⟩
  change (baseGraph G).Adj (Quotient.mk _ x.1) (Quotient.mk _ y.1) ↔ G.Adj x.1 y.1
  rw [baseGraph_adj_mk]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨fun htw ↦
    G.ne_of_adj hadj (congrArg Subtype.val (hbij.1 (Quotient.sound htw))), hadj⟩⟩

/-- Explicit base-graph isomorphism induced by `e : G ≃g H`. -/
def baseGraphIsoOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    baseGraph G ≃g baseGraph H where
  toEquiv := ⟨Quotient.map e (fun _ _ h ↦ (iso_isTwin_iff e _ _).mp h),
    Quotient.map e.symm (fun _ _ h ↦ (iso_isTwin_iff e.symm _ _).mp h),
    fun x ↦ Quotient.inductionOn x fun u ↦ congrArg (Quotient.mk _) (e.symm_apply_apply u),
    fun y ↦ Quotient.inductionOn y fun w ↦ congrArg (Quotient.mk _) (e.apply_symm_apply w)⟩
  map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun u v ↦ by
    change (baseGraph H).Adj (Quotient.mk _ (e u)) (Quotient.mk _ (e v)) ↔
      (baseGraph G).Adj (Quotient.mk _ u) (Quotient.mk _ v)
    simp only [baseGraph_adj_mk, ← iso_isTwin_iff e, e.map_adj_iff]
/-- Isomorphic graphs have isomorphic base graphs. -/
theorem baseGraph_iso_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Nonempty (baseGraph G ≃g baseGraph H) := ⟨baseGraphIsoOfIso e⟩

private def baseGraphBlowupIso {G : SimpleGraph V} (hG : IsBaseGraph G) (extra : V → ℕ) :
    baseGraph (blowup G extra) ≃g G where
  toEquiv := ⟨Quotient.lift (fun x ↦ x.1)
      (fun x y h ↦ hG x.1 y.1 ((isTwin_blowup_iff G extra x y).mp h)),
    fun v ↦ Quotient.mk (twinSetoid (blowup G extra)) ⟨v, 0⟩,
    fun q ↦ Quotient.inductionOn q fun ⟨v, _⟩ ↦
      Quotient.sound ((isTwin_blowup_iff G extra _ _).mpr (isTwin_refl G v)), fun _ ↦ rfl⟩
  map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun a b ↦ by
    change G.Adj a.1 b.1 ↔ (baseGraph (blowup G extra)).Adj (Quotient.mk _ a) (Quotient.mk _ b)
    simp only [baseGraph_adj_mk, isTwin_blowup_iff, blowup_adj]
    refine ⟨fun hadj ↦ ⟨fun htw ↦ G.ne_of_adj hadj (hG a.1 b.1 htw), Or.inr hadj⟩, ?_⟩
    rintro ⟨hnt, ⟨heq, _⟩ | hadj⟩
    · exact (hnt (heq ▸ isTwin_refl G a.1)).elim
    · exact hadj
/-- If `G` is a base graph and `H` is `G`-reseminant, then `baseGraph H ≃g G`. -/
theorem baseGraph_iso_of_isReseminantFrom {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsBaseGraph G) (hH : IsReseminantFrom G H) : Nonempty (baseGraph H ≃g G) := by
  obtain ⟨extra, ⟨e⟩⟩ := exists_blowup_of_isReseminantFrom hH
  exact ⟨(baseGraphIsoOfIso e).trans (baseGraphBlowupIso hG extra)⟩

end BaseGraphDuality

/-! ### 5. Lemma 7.3: Graph isomorphisms determined by their base graph -/

section BaseIsoExtension
variable {V W : Type*}

/-- The image of a base transversal under a graph isomorphism is a base transversal. -/
theorem isBaseTransversal_image_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S : Set V} (hS : IsBaseTransversal G S) : IsBaseTransversal H (φ '' S) := by
  intro c; refine Quotient.inductionOn c fun w ↦ ?_
  obtain ⟨v, ⟨hvS, hvq⟩, huniq⟩ := hS (Quotient.mk (twinSetoid G) (φ.symm w))
  refine ⟨φ v, ⟨⟨v, hvS, rfl⟩, ?_⟩, ?_⟩
  · rw [Quotient.eq (r := twinSetoid G), twinSetoid_r] at hvq
    exact Quotient.sound (by simpa using (iso_isTwin_iff φ v (φ.symm w)).mp hvq)
  · rintro y ⟨⟨u, huS, rfl⟩, hyq⟩
    rw [Quotient.eq (r := twinSetoid H), twinSetoid_r] at hyq
    exact congrArg φ (huniq u ⟨huS, Quotient.sound
      ((iso_isTwin_iff φ u (φ.symm w)).mpr (by simpa using hyq))⟩)

private def sigmaFiberEquivFin {α : Type*} (f : α → ℕ) (v : α) :
    Fin (f v + 1) ≃ {x : Σ u, Fin (f u + 1) // x.1 = v} :=
  ⟨fun i ↦ ⟨⟨v, i⟩, rfl⟩, fun ⟨⟨_, i⟩, h⟩ ↦ h ▸ i, fun _ ↦ rfl, fun ⟨⟨_, _⟩, h⟩ ↦ by cases h; rfl⟩
/-- For base graphs `G` and `H`, `ψ : G ≃g H` extends to an isomorphism `blowup G a ≃g blowup H b`
sending `⟨v, 0⟩` into fiber `ψ v` iff `∀ v, a v = b (ψ v)`. -/
theorem exists_blowup_iso_extending_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsBaseGraph G) (hH : IsBaseGraph H) (a : V → ℕ) (b : W → ℕ) (ψ : G ≃g H) :
    (∃ φ : blowup G a ≃g blowup H b, ∀ v, (φ ⟨v, 0⟩).1 = ψ v) ↔ ∀ v, a v = b (ψ v) := by
  refine ⟨?_, fun hsz ↦ ⟨blowupIsoOfEquiv ψ hsz, fun v ↦ blowupIsoOfEquiv_fst ψ hsz ⟨v, 0⟩⟩⟩
  rintro ⟨φ, hφ⟩ v
  have hmap : ∀ x : Σ u, Fin (a u + 1), x.1 = v → (φ x).1 = ψ v := fun x hx ↦ by
    have htw := (iso_isTwin_iff φ _ _).mp
      ((isTwin_blowup_iff G a x ⟨v, 0⟩).mpr (hx ▸ isTwin_refl G v))
    rw [isTwin_blowup_iff] at htw; exact (hH _ _ htw).trans (hφ v)
  have hinv : ∀ y : Σ w, Fin (b w + 1), y.1 = ψ v → (φ.symm y).1 = v := fun y hy ↦ by
    have htw := (iso_isTwin_iff φ.symm _ _).mp
      ((isTwin_blowup_iff H b y (φ ⟨v, 0⟩)).mpr (by rw [hy, hφ v]; exact isTwin_refl H (ψ v)))
    rw [RelIso.symm_apply_apply, isTwin_blowup_iff] at htw; exact hG _ _ htw
  let e : {x : Σ u, Fin (a u + 1) // x.1 = v} ≃ {y : Σ w, Fin (b w + 1) // y.1 = ψ v} :=
    ⟨fun x ↦ ⟨φ x.1, hmap x.1 x.2⟩, fun y ↦ ⟨φ.symm y.1, hinv y.1 y.2⟩,
      fun _ ↦ Subtype.ext (φ.symm_apply_apply _), fun _ ↦ Subtype.ext (φ.apply_symm_apply _)⟩
  have hcard := Fintype.card_congr (((sigmaFiberEquivFin a v).trans e).trans
    (sigmaFiberEquivFin b (ψ v)).symm)
  simp only [Fintype.card_fin] at hcard; omega

end BaseIsoExtension

/-! ### 6. Lemmas 7.4 and 7.5: Duplication sequences and permutation invariance -/

section DupSequences

/-- On a finite vertex type `V`, `H` is `G`-reseminant iff `H ≃g fromDupSeq G R` for some finite
sequence `R : List V`. -/
theorem isReseminantFrom_iff_exists_dupSeq {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    IsReseminantFrom G H ↔ ∃ R : List V, Nonempty (H ≃g fromDupSeq G R) := by
  classical
  refine ⟨fun hH ↦ ?_, fun ⟨R, ⟨e⟩⟩ ↦
    (iso_isReseminantFrom_iff e).mpr (isReseminantFrom_fromDupSeq G R)⟩
  obtain ⟨extra, ⟨e⟩⟩ := exists_blowup_of_isReseminantFrom hH
  obtain ⟨R, hR⟩ := exists_list_count_eq extra; obtain ⟨φ⟩ := fromDupSeq_iso_blowup G R
  exact ⟨R, ⟨(e.trans (blowupIsoOfEq hR)).trans φ.symm⟩⟩

/-- Reordering a duplication sequence yields an isomorphic `G`-reseminant graph. -/
theorem fromDupSeq_iso_of_perm {V : Type u} (G : SimpleGraph V)
    {R S : List V} (h : R.Perm S) : Nonempty (fromDupSeq G R ≃g fromDupSeq G S) := by
  classical
  obtain ⟨eR⟩ := fromDupSeq_iso_blowup G R; obtain ⟨eS⟩ := fromDupSeq_iso_blowup G S
  exact ⟨(eR.trans (blowupIsoOfEq (fun v ↦ h.count_eq (a := v)))).trans eS.symm⟩

end DupSequences

/-! ### 7. Theorem 7.6 and Corollary 7.7: Orbit enumeration of $\Gamma$-reseminant graphs -/

section OrbitEnumeration

/-- Non-negative duplication tuples `V → ℕ` summing to `k`. -/
@[ext] structure TupleSum (V : Type*) [Fintype V] (k : ℕ) where
  /-- Number of extra vertices duplicated at each base vertex. -/
  toFun : V → ℕ
  /-- Total number of extra vertices equals `k`. -/
  sum_eq : ∑ v : V, toFun v = k
/-- Equivalence between `TupleSum V k` and `{f : V → Fin (k + 1) // ∑ v, (f v).val = k}`. -/
def tupleSumEquivSubtype {V : Type*} [Fintype V] (k : ℕ) :
    TupleSum V k ≃ {f : V → Fin (k + 1) // ∑ v : V, (f v).val = k} where
  toFun t := ⟨fun v ↦ ⟨t.toFun v, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq t.sum_eq)⟩,
    t.sum_eq⟩
  invFun f := ⟨fun v ↦ (f.1 v).val, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Decidable equality on `TupleSum V k`. -/
instance instDecidableEqTupleSum {V : Type*} [Fintype V] {k : ℕ} :
    DecidableEq (TupleSum V k) := fun a b ↦
  decidable_of_iff (a.toFun = b.toFun) TupleSum.ext_iff.symm
/-- `Fintype` instance on `TupleSum V k`. -/
instance instFintypeTupleSum {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    Fintype (TupleSum V k) := Fintype.ofEquiv _ (tupleSumEquivSubtype k).symm
/-- `Finite` instance on `TupleSum V k`. -/
instance instFiniteTupleSum {V : Type*} [Fintype V] {k : ℕ} : Finite (TupleSum V k) :=
  Finite.of_equiv _ (tupleSumEquivSubtype k).symm
/-- Left action of relation automorphisms `r ≃r r` (in particular `G ≃g G`) on `TupleSum V k` by
`(σ • t).toFun v = t.toFun (σ.symm v)`. -/
instance instMulActionRelIsoTupleSum {V : Type*} [Fintype V] {r : V → V → Prop} {k : ℕ} :
    MulAction (r ≃r r) (TupleSum V k) where
  smul σ t := ⟨fun v ↦ t.toFun (σ.symm v),
    (Fintype.sum_equiv σ.symm.toEquiv _ _ fun _ ↦ rfl).trans t.sum_eq⟩
  one_smul _ := TupleSum.ext (funext fun _ ↦ rfl)
  mul_smul _ _ _ := TupleSum.ext (funext fun _ ↦ rfl)
/-- Pointwise action formula for `MulAction (G ≃g G) (TupleSum V k)`. -/
@[simp] theorem smul_tupleSum_toFun {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (σ : G ≃g G) (t : TupleSum V k) (v : V) : (σ • t).toFun v = t.toFun (σ.symm v) := by rfl

/-- For a base graph `G`, two blowup tuples `a, b : V → ℕ` define isomorphic `G`-reseminant graphs
iff they lie in the same orbit of `G ≃g G`. -/
theorem blowup_iso_iff_same_orbit {V : Type*} {G : SimpleGraph V} (hG : IsBaseGraph G)
    (a b : V → ℕ) :
    Nonempty (blowup G a ≃g blowup G b) ↔ ∃ σ : G ≃g G, ∀ v, a (σ.symm v) = b v := by
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ ⟨blowupIsoOfEquiv σ fun v ↦ by simpa using hσ (σ v)⟩⟩
  rintro ⟨φ⟩
  have hleft : ∀ v : V, (φ.symm ⟨(φ ⟨v, 0⟩).1, 0⟩).1 = v := fun v ↦ by
    have htw := (iso_isTwin_iff φ.symm _ _).mp
      ((isTwin_blowup_iff G b ⟨(φ ⟨v, 0⟩).1, 0⟩ (φ ⟨v, 0⟩)).mpr (isTwin_refl G _))
    rw [RelIso.symm_apply_apply, isTwin_blowup_iff] at htw; exact hG _ _ htw
  have hright : ∀ w : V, (φ ⟨(φ.symm ⟨w, 0⟩).1, 0⟩).1 = w := fun w ↦ by
    have htw := (iso_isTwin_iff φ _ _).mp
      ((isTwin_blowup_iff G a ⟨(φ.symm ⟨w, 0⟩).1, 0⟩ (φ.symm ⟨w, 0⟩)).mpr (isTwin_refl G _))
    rw [RelIso.apply_symm_apply, isTwin_blowup_iff] at htw; exact hG _ _ htw
  let eV : V ≃ V := ⟨fun v ↦ (φ ⟨v, 0⟩).1, fun w ↦ (φ.symm ⟨w, 0⟩).1, hleft, hright⟩
  let σ : G ≃g G := ⟨eV, fun {u v} ↦ by
    by_cases huv : u = v
    · subst huv; simp [eV]
    · have hne : (φ ⟨u, 0⟩).1 ≠ (φ ⟨v, 0⟩).1 := eV.injective.ne huv
      have h1 : (blowup G b).Adj (φ ⟨u, 0⟩) (φ ⟨v, 0⟩) ↔ G.Adj (φ ⟨u, 0⟩).1 (φ ⟨v, 0⟩).1 := by
        simp only [blowup_adj, hne, false_and, false_or]
      have h2 : (blowup G a).Adj ⟨u, 0⟩ ⟨v, 0⟩ ↔ G.Adj u v := by
        simp only [blowup_adj, huv, false_and, false_or]
      change G.Adj (φ ⟨u, 0⟩).1 (φ ⟨v, 0⟩).1 ↔ G.Adj u v; rw [← h1, φ.map_adj_iff, h2]⟩
  have hsz := (exists_blowup_iso_extending_iff hG hG a b σ).mp ⟨φ, fun _ ↦ rfl⟩
  exact ⟨σ, fun v ↦ by simpa using hsz (σ.symm v)⟩

private lemma blowup_tupleSum_iso_iff_orbitRel {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBaseGraph G) {k : ℕ} (a b : TupleSum V k) :
    Nonempty (blowup G a.toFun ≃g blowup G b.toFun) ↔
      MulAction.orbitRel (G ≃g G) (TupleSum V k) a b := by
  rw [blowup_iso_iff_same_orbit hG a.toFun b.toFun, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, TupleSum.ext (funext fun v ↦ ?_)⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, fun v ↦ ?_⟩⟩
  · rw [smul_tupleSum_toFun]; change b.toFun (σ v) = a.toFun v
    exact (hσ (σ v)).symm.trans (by simp)
  · have hv := congrArg (fun t : TupleSum V k ↦ t.toFun (σ v)) hσ
    rw [smul_tupleSum_toFun] at hv; change a.toFun (σ v) = b.toFun v; simpa using hv.symm

/-- Graph isomorphism as a `Setoid` on `SimpleGraph W`. -/
def GraphIsoSetoid (W : Type*) : Setoid (SimpleGraph W) :=
  ⟨fun H₁ H₂ ↦ Nonempty (H₁ ≃g H₂), fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
/-- Relation characterization of `GraphIsoSetoid`. -/
@[simp] theorem graphIsoSetoid_r {W : Type*} (H₁ H₂ : SimpleGraph W) :
    (GraphIsoSetoid W).r H₁ H₂ ↔ Nonempty (H₁ ≃g H₂) := by rfl
/-- Isomorphism classes of `G`-reseminant graphs on `Fintype.card V + k` vertices. -/
def ReseminantIsoClass {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Type :=
  {q : Quotient (GraphIsoSetoid (Fin (Fintype.card V + k))) //
    Quotient.liftOn q (IsReseminantFrom G) (fun _ _ ⟨e⟩ ↦ propext (iso_isReseminantFrom_iff e))}

/-- Isomorphism classes of `G`-reseminant graphs on `|V| + k` vertices biject with orbits of
`G ≃g G` acting on `TupleSum V k`. -/
noncomputable def reseminantIsoClassEquivOrbits {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBaseGraph G) (k : ℕ) :
    ReseminantIsoClass G k ≃ MulAction.orbitRel.Quotient (G ≃g G) (TupleSum V k) := by
  let toGraph : TupleSum V k → SimpleGraph (Fin (Fintype.card V + k)) := fun t ↦
    (blowup G t.toFun).overFin (by rw [card_blowup, t.sum_eq])
  have htoIso : ∀ t : TupleSum V k, Nonempty (toGraph t ≃g blowup G t.toFun) := fun t ↦
    ⟨(SimpleGraph.overFinIso (blowup G t.toFun) (by rw [card_blowup, t.sum_eq])).symm⟩
  let f : MulAction.orbitRel.Quotient (G ≃g G) (TupleSum V k) → ReseminantIsoClass G k :=
    Quotient.lift (fun t ↦ ⟨Quotient.mk (GraphIsoSetoid _) (toGraph t),
        isReseminantFrom_iff_exists_blowup.mpr ⟨t.toFun, htoIso t⟩⟩) (by
      intro a b hab; apply Subtype.ext; apply Quotient.sound
      obtain ⟨ea⟩ := htoIso a; obtain ⟨eb⟩ := htoIso b
      obtain ⟨eab⟩ := (blowup_tupleSum_iso_iff_orbitRel hG a b).mpr hab
      exact ⟨(ea.trans eab).trans eb.symm⟩)
  have hbij : Function.Bijective f := ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b hxy ↦ by
      obtain ⟨e⟩ := (Quotient.eq (r := GraphIsoSetoid _)).mp (congrArg Subtype.val hxy)
      obtain ⟨ea⟩ := htoIso a; obtain ⟨eb⟩ := htoIso b
      exact Quotient.sound
        ((blowup_tupleSum_iso_iff_orbitRel hG a b).mp ⟨(ea.symm.trans e).trans eb⟩),
    fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun H hH ↦ by
      obtain ⟨extra, ⟨e⟩⟩ := isReseminantFrom_iff_exists_blowup.mp hH
      have hsum : ∑ v : V, extra v = k := by
        have hc := Fintype.card_congr e.toEquiv; rw [Fintype.card_fin, card_blowup] at hc; omega
      obtain ⟨et⟩ := htoIso ⟨extra, hsum⟩
      exact ⟨Quotient.mk _ ⟨extra, hsum⟩, Subtype.ext (Quotient.sound ⟨et.trans e.symm⟩)⟩) hq⟩
  exact (Equiv.ofBijective f hbij).symm
/-- The number of `G`-reseminant graphs on `|V| + k` vertices equals the number of orbits of
`G ≃g G` on `TupleSum V k`. -/
theorem card_reseminantIsoClass_eq_card_orbits {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBaseGraph G) (k : ℕ) :
    Nat.card (ReseminantIsoClass G k) =
      Nat.card (MulAction.orbitRel.Quotient (G ≃g G) (TupleSum V k)) :=
  Nat.card_congr (reseminantIsoClassEquivOrbits hG k)

end OrbitEnumeration

/-! ### 8. Reseminant graphs are MPGs and 8-vertex non-reseminant MPG witness -/

section ReseminantMPGs

private lemma exists_compl_adj_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) (v : V) : ∃ w : V, Gᶜ.Adj v w := by
  classical
  rw [isMPG_iff] at hG; rcases hG with ⟨hcard, _, hcf, ⟨c⟩, hmin⟩
  by_contra hall; push Not at hall
  have ⟨w, hwne⟩ : ∃ w : V, w ≠ v := by
    by_contra hnone; push Not at hnone
    have := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩; omega
  have hvw : G.Adj v w := by by_contra h; exact hall w (by simp [compl_adj, Ne.symm hwne, h])
  have hcne : c w + 1 ≠ c w := fun heq ↦
    absurd (show (1 : Fin 3) = 0 by simpa using congrArg (· - c w) heq) (by decide)
  refine hmin v w hvw (by
    rw [compl_deleteEdges_singleton]
    refine ⟨(cliqueFree_three_sup_edge_iff hcf (Ne.symm hwne)).mpr fun z ⟨hvz, _⟩ ↦ hall z hvz,
      ⟨SimpleGraph.Coloring.mk (fun x ↦ if x = v then c w + 1 else c x) fun {x y} hxy ↦ ?_⟩⟩
    rcases hxy with hGxy | hExy
    · simp [show x ≠ v from fun h ↦ hall y (h ▸ hGxy),
        show y ≠ v from fun h ↦ hall x (h ▸ hGxy.symm), c.valid hGxy]
    · rw [edge_adj] at hExy; rcases hExy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hwne, hcne, hcne.symm])

/-- True-twin vertex duplication preserves `IsMPG`. -/
theorem isMPG_duplicateVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) (v : V) : IsMPG (duplicateVertex G v) := by
  classical
  have hG' := hG; rw [isMPG_iff] at hG ⊢; rcases hG with ⟨hcard, hconn, hcf, ⟨c⟩, hmin⟩
  let H := duplicateVertex G v; let π : Option V → V := fun o ↦ o.getD v
  have hcompl_iff : ∀ a b : Option V, Hᶜ.Adj a b ↔ Gᶜ.Adj (π a) (π b) := fun a b ↦ by
    cases a <;> cases b <;> simp [H, π, compl_adj, not_or, eq_comm, G.adj_comm]
  let πHom : Hᶜ →g Gᶜ := ⟨π, fun h ↦ (hcompl_iff _ _).mp h⟩
  let someHom : G →g H := ⟨some, fun h ↦ (duplicateVertex_adj_some_some G v _ _).mpr h⟩
  refine ⟨by rw [Fintype.card_option]; omega, ⟨fun a b ↦ ?_⟩, ?_, ⟨c.comp πHom⟩, ?_⟩
  · have hto : ∀ x : Option V, H.Reachable none x
      | none => Reachable.refl _
      | some x => ((duplicateVertex_adj_none_some G v v).mpr (Or.inl rfl)).reachable.trans
          ((hconn v x).map someHom)
    exact (hto a).symm.trans (hto b)
  · rw [cliqueFree_three_iff_no_triangle] at hcf ⊢
    exact fun _ _ _ h1 h2 h3 ↦ hcf _ _ _ (πHom.map_rel h1) (πHom.map_rel h2) (πHom.map_rel h3)
  · have hsub : ∀ {a b : Option V} (x y : V) (f : V → Option V), Function.Injective f →
        (∀ u, π (f u) = u) → f x = a → f y = b → G.Adj x y →
        ¬ ((Hᶜ ⊔ SimpleGraph.edge a b).CliqueFree 3 ∧ (Hᶜ ⊔ SimpleGraph.edge a b).Colorable 3) :=
      fun {a b} x y f hfinj hfπ hfx hfy hxy ⟨hcfH, ⟨cH⟩⟩ ↦ by
        let hhom : (Gᶜ ⊔ SimpleGraph.edge x y) →g (Hᶜ ⊔ SimpleGraph.edge a b) :=
          ⟨f, fun hu ↦ hu.elim (fun h1 ↦ Or.inl ((hcompl_iff _ _).mpr (by rwa [hfπ, hfπ])))
            fun h2 ↦ by
              rw [edge_adj] at h2
              exact Or.inr ((edge_adj (s := a) (t := b) _ _).mpr ⟨h2.1.elim
                (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1 ▸ hfx, h2 ▸ hfy⟩)
                (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1 ▸ hfy, h2 ▸ hfx⟩), hfinj.ne h2.2⟩)⟩
        exact hmin x y hxy (by
          rw [compl_deleteEdges_singleton]
          exact ⟨cliqueFree_three_iff_no_triangle.mpr fun _ _ _ h1 h2 h3 ↦
            (cliqueFree_three_iff_no_triangle.mp hcfH) _ _ _
              (hhom.map_rel h1) (hhom.map_rel h2) (hhom.map_rel h3), ⟨cH.comp hhom⟩⟩)
    have hns : ∀ w : V, H.Adj none (some w) →
        ¬ ((Hᶜ ⊔ SimpleGraph.edge none (some w)).CliqueFree 3 ∧
          (Hᶜ ⊔ SimpleGraph.edge none (some w)).Colorable 3) := fun w hab hbad ↦ by
      rcases (duplicateVertex_adj_none_some G v w).mp hab with rfl | hadj
      · obtain ⟨z, hvz⟩ := exists_compl_adj_of_isMPG hG' w
        exact (cliqueFree_three_iff_no_triangle.mp hbad.1) none (some w) (some z)
          (Or.inr ((edge_adj (s := none) (t := some w) _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩))
          (Or.inl ((hcompl_iff _ _).mpr hvz)) (Or.inl ((hcompl_iff _ _).mpr hvz))
      · let f : V → Option V := fun u ↦ if u = v then none else some u
        have hfinj : Function.Injective f := fun u₁ u₂ hu ↦ by
          by_cases h1 : u₁ = v <;> by_cases h2 : u₂ = v <;>
            simp only [f, h1, h2, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hu
          · exact h1.trans h2.symm
          · exact hu
        exact hsub v w f hfinj (fun u ↦ by by_cases hu : u = v <;> simp [f, π, hu])
          (by simp [f]) (by simp [f, (G.ne_of_adj hadj).symm]) hadj hbad
    intro a b hab hbad; rw [compl_deleteEdges_singleton] at hbad
    match a, b, hab, hbad with
    | none, none, hab, _ => exact duplicateVertex_adj_none_none G v hab
    | none, some w, hab, hbad => exact hns w hab hbad
    | some u, none, hab, hbad =>
      have hedge : SimpleGraph.edge (some u) none = SimpleGraph.edge none (some u) := by
        ext x y; simp only [edge_adj]; tauto
      rw [hedge] at hbad; exact hns u hab.symm hbad
    | some u, some w, hab, hbad =>
      exact hsub u w some (Option.some_injective V) (fun _ ↦ rfl) rfl rfl
        ((duplicateVertex_adj_some_some G v u w).mp hab) hbad

private lemma isMPG_cycleGraph_five_aux : IsMPG (cycleGraph 5) := by
  rw [isMPG_iff]
  have hcf : (cycleGraph 5)ᶜ.CliqueFree 3 := by rw [cliqueFree_three_iff_no_triangle]; decide
  let col : Fin 5 → Fin 3 | 0 | 1 => 0 | 2 | 3 => 1 | 4 => 2
  refine ⟨by decide, SimpleGraph.connected_cycleGraph_add_one, hcf,
    ⟨SimpleGraph.Coloring.mk col (by decide)⟩, fun u v huv hbad ↦ ?_⟩
  rw [compl_deleteEdges_singleton] at hbad
  have hno := (cliqueFree_three_sup_edge_iff hcf ((cycleGraph 5).ne_of_adj huv)).mp hbad.1
  clear hbad hcf col; revert hno huv; revert u v; decide
private lemma isMPG_of_dupClosure {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) {U : Type u} {K : SimpleGraph U} (h : DupClosure G K) :
    ∃ _ : Fintype U, IsMPG K := by
  induction h with
  | refl => exact ⟨inferInstance, hG⟩
  | step _ v ih => obtain ⟨_, hK⟩ := ih; exact ⟨inferInstance, isMPG_duplicateVertex hK v⟩
/-- Every reseminant graph is a minimal prime graph. -/
theorem isMPG_of_isReseminant {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : IsReseminant H) : IsMPG H := by
  obtain ⟨_, _, hK, ⟨e⟩⟩ := hH
  obtain ⟨_, hKmpg⟩ := isMPG_of_dupClosure isMPG_cycleGraph_five_aux hK
  exact (iso_isMPG_iff e).mpr hKmpg

/-- Complement of the `8`-vertex Wagner graph on `Fin 8` (where the Wagner graph is $C_8$ plus the
`4` opposite diagonals `i ~ i + 4`). -/
def wagnerComplGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ u - v ≠ 1 ∧ v - u ≠ 1 ∧ u - v ≠ 4
  symm := ⟨fun u v ⟨hne, h1, h2, h4⟩ ↦
    ⟨hne.symm, h2, h1, fun h ↦ h4 (by rw [← neg_sub v u, h]; decide)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization of `wagnerComplGraph`. -/
@[simp] theorem wagnerComplGraph_adj (u v : Fin 8) :
    wagnerComplGraph.Adj u v ↔ u ≠ v ∧ u - v ≠ 1 ∧ v - u ≠ 1 ∧ u - v ≠ 4 := by rfl
/-- Decidable adjacency instance for `wagnerComplGraph`. -/
instance instDecidableRelWagnerComplGraphAdj : DecidableRel wagnerComplGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ u - v ≠ 1 ∧ v - u ≠ 1 ∧ u - v ≠ 4))
private lemma wagnerComplGraph_compl_adj (u v : Fin 8) :
    wagnerComplGraphᶜ.Adj u v ↔ u - v = 1 ∨ u - v = 7 ∨ u - v = 4 := by revert u v; decide

/-- `wagnerComplGraph` is a minimal prime graph. -/
theorem isMPG_wagnerComplGraph : IsMPG wagnerComplGraph := by
  rw [isMPG_iff]
  have h2 : ∀ v : Fin 8, v = 0 ∨ wagnerComplGraph.Adj 0 v ∨
      ∃ w : Fin 8, wagnerComplGraph.Adj 0 w ∧ wagnerComplGraph.Adj w v := by decide
  have hr : ∀ v : Fin 8, wagnerComplGraph.Reachable 0 v := fun v ↦
    (h2 v).elim (fun h ↦ by rw [h])
      (fun h ↦ h.elim (·.reachable) fun ⟨_, h1, h2⟩ ↦ h1.reachable.trans h2.reachable)
  have hcf : wagnerComplGraphᶜ.CliqueFree 3 := by
    rw [cliqueFree_three_iff_no_triangle]; intro u v w huv hvw huw
    rw [wagnerComplGraph_compl_adj] at huv hvw huw
    rw [show u - w = (u - v) + (v - w) by abel] at huw
    rcases huv with h1 | h1 | h1 <;> rcases hvw with h2 | h2 | h2 <;>
      rw [h1, h2] at huw <;> simp at huw
  let col : Fin 8 → Fin 3 | 0 | 2 | 5 => 0 | 1 | 3 | 6 => 1 | 4 | 7 => 2
  refine ⟨by decide, ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩, hcf,
    ⟨SimpleGraph.Coloring.mk col (by decide)⟩, fun u v huv hbad ↦ ?_⟩
  rw [compl_deleteEdges_singleton] at hbad
  have hno := (cliqueFree_three_sup_edge_iff hcf (wagnerComplGraph.ne_of_adj huv)).mp hbad.1
  let wit : Fin 8 → Fin 8 → Fin 8 := fun a b ↦
    if b - a = 2 then a + 1 else if b - a = 6 then a - 1 else a + 4
  have hwit : ∀ a b : Fin 8, wagnerComplGraph.Adj a b →
      wagnerComplGraphᶜ.Adj a (wit a b) ∧ wagnerComplGraphᶜ.Adj b (wit a b) := by decide
  exact hno (wit u v) (hwit u v huv)

/-- `wagnerComplGraph` is a base graph (no two distinct vertices are twins). -/
theorem isBaseGraph_wagnerComplGraph : IsBaseGraph wagnerComplGraph := fun u v huv ↦ by
  have hcompl_eq : ∀ w : Fin 8, wagnerComplGraphᶜ.Adj u w ↔ wagnerComplGraphᶜ.Adj v w := fun w ↦ by
    have hnot : ∀ x : Fin 8,
        ¬ (w ∈ wagnerComplGraph.closedNeighborSet x) ↔ wagnerComplGraphᶜ.Adj x w :=
      fun x ↦ by simp only [mem_closedNeighborSet, not_or, compl_adj, ne_comm]
    rw [← hnot u, ← hnot v, (isTwin_iff _ u v).mp huv]
  have hp := (wagnerComplGraph_compl_adj v (u + 1)).mp ((hcompl_eq (u + 1)).mp
    ((wagnerComplGraph_compl_adj u (u + 1)).mpr (Or.inr (Or.inl (by abel)))))
  have hm := (wagnerComplGraph_compl_adj v (u - 1)).mp ((hcompl_eq (u - 1)).mp
    ((wagnerComplGraph_compl_adj u (u - 1)).mpr (Or.inl (by abel))))
  exact (sub_eq_zero.mp (by clear huv hcompl_eq; revert hp hm; revert u v; decide : v - u = 0)).symm

/-- `wagnerComplGraph` is not reseminant. -/
theorem not_isReseminant_wagnerComplGraph : ¬ IsReseminant wagnerComplGraph := fun h ↦ by
  obtain ⟨e₁⟩ := baseGraph_iso_of_isReseminantFrom isBaseGraph_cycleGraph_five h
  have hcard : Fintype.card (Fin 8) = Fintype.card (Fin 5) := Fintype.card_congr
    ((baseGraphIsoOfIsBaseGraph isBaseGraph_wagnerComplGraph).symm.trans e₁).toEquiv
  simp at hcard

end ReseminantMPGs

end Papers.arxiv_2011_10403
