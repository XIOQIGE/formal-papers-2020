module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic
public import PaperLib.Combinatorics.Network.Flame
public import PaperLib.Combinatorics.Network.LocalConnectivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.Network.Flow

import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Greedoids from Flames

Shared definitions, contraction auxiliary types, and complete API lemmas for the formalization
of Attila Joó's paper *Greedoids from flames* (`arXiv:2008.09107v1`).

All digraph definitions extend the canonical `TauCeti.ArrowSubgraph`, `TauCeti.Assignment`,
`TauCeti.Flow`, `PaperLib.Combinatorics.Network.Flame`, and `Greedoid.IsGreedoid` carriers.

## Main declarations

* `ContractHom`: inductive arrow family obtained by contracting a non-root vertex subset `U` to
  `none` while dropping arrows with tail in `U`.
* `inSum`, `outSum`, `cutInSum`, `cutOutSum`: directional flow sums of real arrow assignments.
* `IsDirectedFlow`, `flowAmount`, `flowConn`: directed `r`-to-`v` flows (`ϱ(r) = δ(v) = 0`) and
  minimum-cut flow-connectivity `λ_c(v)`.
* `inRestriction`, `polygammoid`, `IsFractionalFlame`, `IsIntegralAssignment`, `trimInArcs`:
  polygammoids `𝒢_c(v)`, fractional flames, integral vectors, and incoming-arc flow trimming.
* `assignmentEquivFun`, `IsPolygreedoid`, `fractionalFlameSet`, `rootZeroFractionalFlameSet`:
  correspondence with `((Σ u v, Q u v) → ℝ)`, polygreedoids (`[PG1]`, `[PG2]`, compactness), and
  bounded fractional flame families.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`):
* Section 2 (`Notation`): `Greedoid.IsGreedoid`, `TauCeti.ArrowSubgraph.IsFlame`,
  `TauCeti.ArrowSubgraph.localGammoid` (imported from upstream carriers).
* Section 3 (`The flame greedoid of a rooted digraph`): `ContractHom` (auxiliary digraph
  contracting `U` to a sink).
* Section 4 (`Fractional generalization and algorithmic aspects`): `inSum`, `outSum`,
  `cutInSum`, `cutOutSum`, `IsDirectedFlow`, `flowAmount`, `flowConn`, `inRestriction`,
  `polygammoid`, `IsFractionalFlame`, `IsIntegralAssignment`, `trimInArcs`.
* Section 5 (`Outlook`): `IsPolygreedoid`, `assignmentEquivFun`, `fractionalFlameSet`,
  `rootZeroFractionalFlameSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Vertex-Subset Contraction to a Single Sink -/

section Contraction

universe u v

variable {V : Type u} {Q : V → V → Type v}

/-- Inductive arrow family on `Option {v : V // v ∉ U}` obtained by contracting a vertex subset
`U` to `none` and discarding arrows whose tail belongs to `U`. -/
inductive ContractHom (U : Finset V) :
    Option {v : V // v ∉ U} → Option {v : V // v ∉ U} → Type (max u v)
  /-- An arrow with both endpoints outside `U`. -/
  | inner {x y : {v : V // v ∉ U}} (e : Q x.1 y.1) : ContractHom U (some x) (some y)
  /-- An arrow from `x ∉ U` into a vertex `w ∈ U`, redirected to the contracted sink `none`. -/
  | enter {x : {v : V // v ∉ U}} {w : V} (hw : w ∈ U) (e : Q x.1 w) :
      ContractHom U (some x) none

/-- Equivalence between `ContractHom U (some x) (some y)` and `Q x.1 y.1`. -/
@[expose]
def contractHomSomeSomeEquiv (U : Finset V) (x y : {v : V // v ∉ U}) :
    ContractHom (Q := Q) U (some x) (some y) ≃ Q x.1 y.1 where
  toFun
    | .inner e => e
  invFun e := .inner e
  left_inv
    | .inner _ => rfl
  right_inv _ := rfl

@[simp]
theorem contractHomSomeSomeEquiv_symm_apply (U : Finset V) (x y : {v : V // v ∉ U})
    (e : Q x.1 y.1) :
    (contractHomSomeSomeEquiv U x y).symm e = .inner e := rfl

/-- Equivalence between `ContractHom U (some x) none` and `Σ w : {w : V // w ∈ U}, Q x.1 w.1`.
-/
@[expose]
def contractHomSomeNoneEquiv (U : Finset V) (x : {v : V // v ∉ U}) :
    ContractHom (Q := Q) U (some x) none ≃ Σ w : {w : V // w ∈ U}, Q x.1 w.1 where
  toFun
    | .enter hw e => ⟨⟨_, hw⟩, e⟩
  invFun p := .enter p.1.2 p.2
  left_inv
    | .enter _ _ => rfl
  right_inv _ := rfl

@[simp]
theorem contractHomSomeNoneEquiv_symm_apply (U : Finset V) (x : {v : V // v ∉ U})
    (p : Σ w : {w : V // w ∈ U}, Q x.1 w.1) :
    (contractHomSomeNoneEquiv U x).symm p = .enter p.1.2 p.2 := rfl

/-- No arrows leave `none` in `ContractHom U`. -/
theorem isEmpty_contractHom_none (U : Finset V) (y : Option {v : V // v ∉ U}) :
    IsEmpty (ContractHom (Q := Q) U none y) :=
  ⟨fun e ↦ nomatch e⟩

/-- Finiteness of hom-types in `ContractHom U`. -/
instance instFintypeContractHom [∀ a b, Fintype (Q a b)]
    (U : Finset V) (x y : Option {v : V // v ∉ U}) : Fintype (ContractHom (Q := Q) U x y) :=
  match x, y with
  | some a, some b => Fintype.ofEquiv _ (contractHomSomeSomeEquiv U a b).symm
  | some a, none => Fintype.ofEquiv _ (contractHomSomeNoneEquiv U a).symm
  | none, _ => @Fintype.ofIsEmpty _ (isEmpty_contractHom_none U _)

/-- Decidable equality on hom-types in `ContractHom U`. -/
instance instDecidableEqContractHom [DecidableEq V] [∀ a b, DecidableEq (Q a b)]
    (U : Finset V) (x y : Option {v : V // v ∉ U}) : DecidableEq (ContractHom (Q := Q) U x y) :=
  match x, y with
  | some a, some b => (contractHomSomeSomeEquiv U a b).decidableEq
  | some a, none => (contractHomSomeNoneEquiv U a).decidableEq
  | none, _ => fun e ↦ False.elim ((isEmpty_contractHom_none U _).false e)

/-- Expand a vertex subset `W' : Finset (Option {v : V // v ∉ U})` back to a subset of `V`
containing `U`. -/
def expandContractCut [DecidableEq V] {U : Finset V}
    (W' : Finset (Option {v : V // v ∉ U})) : Finset V :=
  U ∪ W'.filterMap (Option.map Subtype.val) (fun a b h ↦ by
    cases a <;> cases b <;> simp_all [Subtype.ext_iff])

theorem expandContractCut_def [DecidableEq V] {U : Finset V}
    (W' : Finset (Option {v : V // v ∉ U})) :
    expandContractCut W' = U ∪ W'.filterMap (Option.map Subtype.val) (fun a b h ↦ by
      cases a <;> cases b <;> simp_all [Subtype.ext_iff]) := by
  unfold expandContractCut; rfl

@[simp, grind =]
theorem mem_expandContractCut [DecidableEq V] {U : Finset V}
    {W' : Finset (Option {v : V // v ∉ U})} {v : V} :
    v ∈ expandContractCut W' ↔ v ∈ U ∨ ∃ hv : v ∉ U, some ⟨v, hv⟩ ∈ W' := by
  rw [expandContractCut_def, mem_union, mem_filterMap]
  constructor
  · rintro (hv | ⟨a, ha, hae⟩)
    · exact Or.inl hv
    · cases a with
      | none => simp at hae
      | some w =>
        simp only [Option.map_some, Option.some.injEq] at hae
        subst hae
        exact Or.inr ⟨w.2, ha⟩
  · rintro (hv | ⟨hv, ha⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨some ⟨v, hv⟩, ha, rfl⟩

theorem subset_expandContractCut [DecidableEq V] {U : Finset V}
    (W' : Finset (Option {v : V // v ∉ U})) : U ⊆ expandContractCut W' := fun _ hv ↦
  mem_expandContractCut.mpr (Or.inl hv)

theorem notMem_expandContractCut_of_notMem [DecidableEq V] {U : Finset V}
    {W' : Finset (Option {v : V // v ∉ U})} {r : V} (hrU : r ∉ U)
    (hrW : some ⟨r, hrU⟩ ∉ W') : r ∉ expandContractCut W' := by
  simp [mem_expandContractCut, hrU, hrW]

/-- Restrict a real arrow assignment `c : Assignment Q ℝ` to `ContractHom U`. -/
def contractAssignment (U : Finset V) (c : Assignment Q ℝ) :
    Assignment (ContractHom (Q := Q) U) ℝ := fun _ _ e ↦
  match e with
  | .inner e => c e
  | .enter _ e => c e

@[simp]
theorem contractAssignment_inner (U : Finset V) (c : Assignment Q ℝ)
    {x y : {v : V // v ∉ U}} (e : Q x.1 y.1) :
    contractAssignment U c (ContractHom.inner e) = c e := by
  unfold contractAssignment; rfl

@[simp]
theorem contractAssignment_enter (U : Finset V) (c : Assignment Q ℝ)
    {x : {v : V // v ∉ U}} {w : V} (hw : w ∈ U) (e : Q x.1 w) :
    contractAssignment U c (ContractHom.enter hw e) = c e := by
  unfold contractAssignment; rfl

theorem contractAssignment_nonneg (U : Finset V) {c : Assignment Q ℝ} (hc : 0 ≤ c) :
    0 ≤ contractAssignment U c := fun _ _ e ↦ by
  cases e with
  | inner e => rw [contractAssignment_inner]; exact hc _ _ e
  | enter hw e => rw [contractAssignment_enter]; exact hc _ _ e

end Contraction

/-! ### 2. Real Arrow Assignments, Directed Flows, and Flow-Connectivity -/

section FlowSums

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Total value of `x : Assignment Q ℝ` on arrows entering vertex `v`: `ϱ_x(v)`. -/
def inSum (x : Assignment Q ℝ) (v : V) : ℝ :=
  ∑ w : V, ∑ e : Q w v, x e

theorem inSum_def (x : Assignment Q ℝ) (v : V) :
    inSum x v = ∑ w : V, ∑ e : Q w v, x e := by
  unfold inSum; rfl

@[simp]
theorem inSum_zero (v : V) : inSum (0 : Assignment Q ℝ) v = 0 := by simp [inSum_def]

@[simp]
theorem inSum_add (x y : Assignment Q ℝ) (v : V) :
    inSum (x + y) v = inSum x v + inSum y v := by
  simp [inSum_def, sum_add_distrib]

theorem inSum_nonneg {x : Assignment Q ℝ} (hx : 0 ≤ x) (v : V) : 0 ≤ inSum x v := by
  rw [inSum_def]
  exact sum_nonneg fun w _ ↦ sum_nonneg fun e _ ↦ hx w v e

theorem inSum_mono {x y : Assignment Q ℝ} (hxy : x ≤ y) (v : V) :
    inSum x v ≤ inSum y v := by
  rw [inSum_def, inSum_def]
  exact sum_le_sum fun w _ ↦ sum_le_sum fun e _ ↦ hxy w v e

/-- Total value of `x : Assignment Q ℝ` on arrows leaving vertex `v`: `δ_x(v)`. -/
def outSum (x : Assignment Q ℝ) (v : V) : ℝ :=
  ∑ w : V, ∑ e : Q v w, x e

theorem outSum_def (x : Assignment Q ℝ) (v : V) :
    outSum x v = ∑ w : V, ∑ e : Q v w, x e := by
  unfold outSum; rfl

@[simp]
theorem outSum_zero (v : V) : outSum (0 : Assignment Q ℝ) v = 0 := by simp [outSum_def]

@[simp]
theorem outSum_add (x y : Assignment Q ℝ) (v : V) :
    outSum (x + y) v = outSum x v + outSum y v := by
  simp [outSum_def, sum_add_distrib]

theorem outSum_nonneg {x : Assignment Q ℝ} (hx : 0 ≤ x) (v : V) : 0 ≤ outSum x v := by
  rw [outSum_def]
  exact sum_nonneg fun w _ ↦ sum_nonneg fun e _ ↦ hx v w e

theorem outSum_mono {x y : Assignment Q ℝ} (hxy : x ≤ y) (v : V) :
    outSum x v ≤ outSum y v := by
  rw [outSum_def, outSum_def]
  exact sum_le_sum fun w _ ↦ sum_le_sum fun e _ ↦ hxy v w e

/-- Relation between `excessAt`, `inSum`, and `outSum`. -/
theorem excessAt_eq_inSum_sub_outSum (x : Assignment Q ℝ) (v : V) :
    excessAt x v = inSum x v - outSum x v := by
  rw [excessAt_def, inSum_def, outSum_def]

/-- Total value of `x` on arrows entering vertex set `U`: `ϱ_x(U)`. -/
def cutInSum [DecidableEq V] (x : Assignment Q ℝ) (U : Finset V) : ℝ :=
  arrowSum x Uᶜ U

theorem cutInSum_def [DecidableEq V] (x : Assignment Q ℝ) (U : Finset V) :
    cutInSum x U = arrowSum x Uᶜ U := by
  unfold cutInSum; rfl

@[simp]
theorem cutInSum_zero [DecidableEq V] (U : Finset V) :
    cutInSum (0 : Assignment Q ℝ) U = 0 := by
  simp [cutInSum_def]

@[simp]
theorem cutInSum_add [DecidableEq V] (x y : Assignment Q ℝ) (U : Finset V) :
    cutInSum (x + y) U = cutInSum x U + cutInSum y U := by
  simp [cutInSum_def]

theorem cutInSum_nonneg [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x) (U : Finset V) :
    0 ≤ cutInSum x U := by
  rw [cutInSum_def]
  exact arrowSum_nonneg hx _ _

theorem cutInSum_mono [DecidableEq V] {x y : Assignment Q ℝ} (hxy : x ≤ y) (U : Finset V) :
    cutInSum x U ≤ cutInSum y U := by
  rw [cutInSum_def, cutInSum_def]
  exact arrowSum_mono hxy _ _

/-- Total value of `x` on arrows leaving vertex set `U`: `δ_x(U)`. -/
def cutOutSum [DecidableEq V] (x : Assignment Q ℝ) (U : Finset V) : ℝ :=
  arrowSum x U Uᶜ

theorem cutOutSum_def [DecidableEq V] (x : Assignment Q ℝ) (U : Finset V) :
    cutOutSum x U = arrowSum x U Uᶜ := by
  unfold cutOutSum; rfl

@[simp]
theorem cutOutSum_zero [DecidableEq V] (U : Finset V) :
    cutOutSum (0 : Assignment Q ℝ) U = 0 := by
  simp [cutOutSum_def]

@[simp]
theorem cutOutSum_add [DecidableEq V] (x y : Assignment Q ℝ) (U : Finset V) :
    cutOutSum (x + y) U = cutOutSum x U + cutOutSum y U := by
  simp [cutOutSum_def]

theorem cutOutSum_nonneg [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x) (U : Finset V) :
    0 ≤ cutOutSum x U := by
  rw [cutOutSum_def]
  exact arrowSum_nonneg hx _ _

theorem cutOutSum_mono [DecidableEq V] {x y : Assignment Q ℝ} (hxy : x ≤ y) (U : Finset V) :
    cutOutSum x U ≤ cutOutSum y U := by
  rw [cutOutSum_def, cutOutSum_def]
  exact arrowSum_mono hxy _ _

/-- `cutInSum` on `{v}` is at most `inSum v` (equal when there are no loops at `v`). -/
theorem cutInSum_singleton_le_inSum [DecidableEq V] {x : Assignment Q ℝ} (hx : 0 ≤ x) (v : V) :
    cutInSum x {v} ≤ inSum x v := by
  rw [cutInSum_def, inSum_def, arrowSum_def]
  calc ∑ w ∈ ({v}ᶜ : Finset V), ∑ _ ∈ ({v} : Finset V), ∑ e : Q w v, x e
      = ∑ w ∈ ({v}ᶜ : Finset V), ∑ e : Q w v, x e := by simp
    _ ≤ ∑ w : V, ∑ e : Q w v, x e :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ ↦ sum_nonneg fun e _ ↦ hx w v e)

/-- `cutInSum x {v} = inSum x v` whenever `x` vanishes on self-loops at `v`. -/
theorem cutInSum_singleton_eq_inSum [DecidableEq V] {x : Assignment Q ℝ} (v : V)
    (hloop : ∀ e : Q v v, x e = 0) : cutInSum x {v} = inSum x v := by
  rw [cutInSum_def, inSum_def, arrowSum_def]
  have hsplit := add_sum_erase (univ : Finset V) (fun w ↦ ∑ e : Q w v, x e) (mem_univ v)
  have hzero : ∑ e : Q v v, x e = 0 := sum_eq_zero fun e _ ↦ hloop e
  have herase : (univ : Finset V).erase v = ({v}ᶜ : Finset V) := by ext w; simp
  rw [hzero, zero_add, herase] at hsplit
  simpa using hsplit

/-- A nonnegative real arrow assignment `x` is a directed `r`-to-`v` flow if flow conservation
`ϱ_x(u) = δ_x(u)` holds at every `u ∉ {r, v}` and `ϱ_x(r) = δ_x(v) = 0`. -/
def IsDirectedFlow (r v : V) (x : Assignment Q ℝ) : Prop :=
  0 ≤ x ∧ (∀ u : V, u ≠ r → u ≠ v → inSum x u = outSum x u) ∧ inSum x r = 0 ∧ outSum x v = 0

theorem isDirectedFlow_def (r v : V) (x : Assignment Q ℝ) :
    IsDirectedFlow r v x =
      (0 ≤ x ∧ (∀ u : V, u ≠ r → u ≠ v → inSum x u = outSum x u) ∧
        inSum x r = 0 ∧ outSum x v = 0) := by
  unfold IsDirectedFlow; rfl

@[simp, grind =]
theorem isDirectedFlow_iff {r v : V} {x : Assignment Q ℝ} :
    IsDirectedFlow r v x ↔
      0 ≤ x ∧ (∀ u : V, u ≠ r → u ≠ v → inSum x u = outSum x u) ∧
        inSum x r = 0 ∧ outSum x v = 0 := by
  rw [isDirectedFlow_def]

theorem isDirectedFlow_zero (r v : V) : IsDirectedFlow (Q := Q) r v 0 := by
  simp [isDirectedFlow_iff]

theorem IsDirectedFlow.nonneg {r v : V} {x : Assignment Q ℝ} (hx : IsDirectedFlow r v x) :
    0 ≤ x := (isDirectedFlow_iff.mp hx).1

theorem IsDirectedFlow.conserve {r v : V} {x : Assignment Q ℝ} (hx : IsDirectedFlow r v x)
    {u : V} (hur : u ≠ r) (huv : u ≠ v) : inSum x u = outSum x u :=
  (isDirectedFlow_iff.mp hx).2.1 u hur huv

theorem IsDirectedFlow.inSum_root {r v : V} {x : Assignment Q ℝ} (hx : IsDirectedFlow r v x) :
    inSum x r = 0 := (isDirectedFlow_iff.mp hx).2.2.1

theorem IsDirectedFlow.outSum_sink {r v : V} {x : Assignment Q ℝ} (hx : IsDirectedFlow r v x) :
    outSum x v = 0 := (isDirectedFlow_iff.mp hx).2.2.2

/-- The amount `δ_x(r)` of an `r`-to-`v` flow `x`. -/
def flowAmount (x : Assignment Q ℝ) (r : V) : ℝ := outSum x r

theorem flowAmount_def (x : Assignment Q ℝ) (r : V) : flowAmount x r = outSum x r := by
  unfold flowAmount; rfl

@[simp]
theorem flowAmount_zero (r : V) : flowAmount (0 : Assignment Q ℝ) r = 0 := by
  simp [flowAmount_def]

theorem IsDirectedFlow.flowAmount_nonneg {r v : V} {x : Assignment Q ℝ}
    (hx : IsDirectedFlow r v x) : 0 ≤ flowAmount x r := by
  rw [flowAmount_def]
  exact outSum_nonneg hx.nonneg r

/-- Convert a capacity-bounded directed `r`-to-`v` flow into a `TauCeti.Flow cap r v`. -/
def IsDirectedFlow.toFlow {cap x : Assignment Q ℝ} {r v : V}
    (hx : IsDirectedFlow r v x) (hle : x ≤ cap) : Flow cap r v where
  toFun := x
  mem_Icc := ⟨hx.nonneg, hle⟩
  conserve u hur huv := by rw [excessAt_eq_inSum_sub_outSum, hx.conserve hur huv, sub_self]
  excessAt_sink_nonneg := by
    rw [excessAt_eq_inSum_sub_outSum, hx.outSum_sink, sub_zero]
    exact inSum_nonneg hx.nonneg v

@[simp]
theorem IsDirectedFlow.toFlow_toFun {cap x : Assignment Q ℝ} {r v : V}
    (hx : IsDirectedFlow r v x) (hle : x ≤ cap) : (hx.toFlow hle).toFun = x := by
  unfold IsDirectedFlow.toFlow; rfl

@[simp]
theorem IsDirectedFlow.val_toFlow {cap x : Assignment Q ℝ} {r v : V}
    (hx : IsDirectedFlow r v x) (hle : x ≤ cap) : (hx.toFlow hle).val = flowAmount x r := by
  rw [BoundedFlow.val_def, ← neg_neg (excessAt (hx.toFlow hle).toFun v),
    ← excessAt_source_eq_neg_sink _ (hx.toFlow hle).conserve]
  simp [excessAt_eq_inSum_sub_outSum, hx.inSum_root, flowAmount_def]

/-- **Flow-connectivity** `λ_c(v)` from root `r` to vertex `v`: the minimum cut capacity
`min { ϱ_c(W) : W ⊆ V - r, v ∈ W }` when `v ≠ r`, and `0` when `v = r`. -/
noncomputable def flowConn [DecidableEq V] (c : Assignment Q ℝ) (r v : V) : ℝ :=
  if hv : v = r then 0
  else
    let cuts : Finset (Finset V) := (univ : Finset (Finset V)).filter fun W ↦ v ∈ W ∧ r ∉ W
    cuts.inf' ⟨{v}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self v,
      fun h ↦ hv (mem_singleton.mp h).symm⟩⟩ (cutInSum c)

theorem flowConn_def [DecidableEq V] (c : Assignment Q ℝ) (r v : V) :
    flowConn c r v = if hv : v = r then 0
      else
        let cuts : Finset (Finset V) := (univ : Finset (Finset V)).filter fun W ↦ v ∈ W ∧ r ∉ W
        cuts.inf' ⟨{v}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self v,
          fun h ↦ hv (mem_singleton.mp h).symm⟩⟩ (cutInSum c) := by
  unfold flowConn; rfl

@[simp]
theorem flowConn_self [DecidableEq V] (c : Assignment Q ℝ) (r : V) : flowConn c r r = 0 := by
  simp [flowConn_def]

theorem flowConn_le_cutInSum [DecidableEq V] (c : Assignment Q ℝ) {r v : V} {W : Finset V}
    (hv : v ∈ W) (hr : r ∉ W) : flowConn c r v ≤ cutInSum c W := by
  have hvr : v ≠ r := fun h ↦ hr (h ▸ hv)
  rw [flowConn_def]
  split_ifs with h
  · exact (hvr h).elim
  · exact inf'_le (cutInSum c) (mem_filter.mpr ⟨mem_univ W, hv, hr⟩)

theorem exists_cutInSum_eq_flowConn [DecidableEq V] (c : Assignment Q ℝ) {r v : V} (hv : v ≠ r) :
    ∃ W : Finset V, v ∈ W ∧ r ∉ W ∧ cutInSum c W = flowConn c r v := by
  rw [flowConn_def]
  split_ifs with h
  · exact (hv h).elim
  · obtain ⟨W, hWmem, hWmin⟩ := exists_mem_eq_inf'
      (s := (univ : Finset (Finset V)).filter fun W ↦ v ∈ W ∧ r ∉ W)
      ⟨{v}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self v,
        fun h' ↦ hv (mem_singleton.mp h').symm⟩⟩ (cutInSum c)
    obtain ⟨_, hvW, hrW⟩ := mem_filter.mp hWmem
    exact ⟨W, hvW, hrW, hWmin.symm⟩

theorem flowConn_le_inSum [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c) (r v : V) :
    flowConn c r v ≤ inSum c v := by
  by_cases hv : v = r
  · subst hv; simp [inSum_nonneg hc]
  · exact (flowConn_le_cutInSum c (mem_singleton_self v) (by simpa [eq_comm] using hv)).trans
      (cutInSum_singleton_le_inSum hc v)

theorem flowConn_nonneg [DecidableEq V] {c : Assignment Q ℝ} (hc : 0 ≤ c) (r v : V) :
    0 ≤ flowConn c r v := by
  by_cases hv : v = r
  · subst hv; simp
  · obtain ⟨W, -, -, hW⟩ := exists_cutInSum_eq_flowConn c hv
    rw [← hW]
    exact cutInSum_nonneg hc W

theorem flowConn_mono [DecidableEq V] {c₁ c₂ : Assignment Q ℝ} (h : c₁ ≤ c₂) (r v : V) :
    flowConn c₁ r v ≤ flowConn c₂ r v := by
  by_cases hv : v = r
  · subst hv; simp
  · obtain ⟨W, hvW, hrW, hW⟩ := exists_cutInSum_eq_flowConn c₂ hv
    exact (flowConn_le_cutInSum c₁ hvW hrW).trans ((cutInSum_mono h W).trans_eq hW)

end FlowSums

section PolygammoidDefs

variable {V : Type*} {Q : V → V → Type*}

/-- Restriction of a real arrow assignment `x` to arrows entering vertex `v`. -/
def inRestriction (v : V) (x : Assignment Q ℝ) : (Σ u : V, Q u v) → ℝ :=
  fun e ↦ x e.2

theorem inRestriction_def (v : V) (x : Assignment Q ℝ) :
    inRestriction v x = fun e : Σ u : V, Q u v ↦ x e.2 := by
  unfold inRestriction; rfl

@[simp]
theorem inRestriction_apply (v : V) (x : Assignment Q ℝ) (e : Σ u : V, Q u v) :
    inRestriction v x e = x e.2 := by
  unfold inRestriction; rfl

@[simp]
theorem inRestriction_zero (v : V) : inRestriction v (0 : Assignment Q ℝ) = 0 := by
  unfold inRestriction; rfl

@[simp]
theorem inRestriction_add (v : V) (x y : Assignment Q ℝ) :
    inRestriction v (x + y) = inRestriction v x + inRestriction v y := by
  unfold inRestriction; rfl

theorem sum_inRestriction [Fintype V] [∀ u v, Fintype (Q u v)] (v : V) (x : Assignment Q ℝ) :
    (∑ e : Σ u : V, Q u v, inRestriction v x e) = inSum x v := by
  rw [inSum_def, Fintype.sum_sigma]
  rfl

@[simp]
theorem inRestriction_single [DecidableEq V] [∀ u w, DecidableEq (Q u w)] {u v : V}
    (e : Q u v) (c : ℝ) :
    inRestriction v (Assignment.single e c) = Pi.single ⟨u, e⟩ c := by
  funext ⟨w, f⟩
  rw [inRestriction_apply]
  by_cases h : (⟨w, f⟩ : Σ a : V, Q a v) = ⟨u, e⟩
  · cases h
    simp
  · rw [Pi.single_eq_of_ne h, Assignment.single_apply_of_ne]
    intro heq
    apply h
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj_iff.mp heq
    obtain ⟨_, hf⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hf)
    obtain rfl := eq_of_heq hf
    rfl

theorem inRestriction_single_of_ne {u w v : V}
    (e : Q u w) (c : ℝ) (hwv : w ≠ v) :
    inRestriction v (Assignment.single e c) = 0 := by
  funext ⟨a, f⟩
  rw [inRestriction_apply, Pi.zero_apply, Assignment.single_apply_of_ne]
  intro heq
  exact hwv (congrArg (fun p : Σ x y, Q x y ↦ p.2.1) heq).symm

/-- The **polygammoid** `𝒢_c(v) ⊆ ℝ_+^{\mathrm{in}_D(v)}`: restrictions of `r`-to-`v` flows
`x ≤ c` to the incoming arrows at `v`. -/
def polygammoid [Fintype V] [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r v : V) :
    Set ((Σ u : V, Q u v) → ℝ) :=
  {s | ∃ x : Assignment Q ℝ, IsDirectedFlow r v x ∧ x ≤ c ∧ inRestriction v x = s}

theorem polygammoid_def [Fintype V] [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r v : V) :
    polygammoid c r v =
      {s | ∃ x : Assignment Q ℝ, IsDirectedFlow r v x ∧ x ≤ c ∧ inRestriction v x = s} := by
  unfold polygammoid; rfl

@[simp, grind =]
theorem mem_polygammoid_iff [Fintype V] [∀ u v, Fintype (Q u v)] {c : Assignment Q ℝ} {r v : V}
    {s : (Σ u : V, Q u v) → ℝ} :
    s ∈ polygammoid c r v ↔
      ∃ x : Assignment Q ℝ, IsDirectedFlow r v x ∧ x ≤ c ∧ inRestriction v x = s := by
  rw [polygammoid_def]; rfl

/-- A nonnegative real arrow assignment `f` is a *fractional flame* rooted at `r` if
`f ↾ in_D(v) ∈ 𝒢_f(v)` for every `v ≠ r`. -/
def IsFractionalFlame [Fintype V] [∀ u v, Fintype (Q u v)] (r : V) (f : Assignment Q ℝ) : Prop :=
  0 ≤ f ∧ ∀ v : V, v ≠ r → inRestriction v f ∈ polygammoid f r v

theorem isFractionalFlame_def [Fintype V] [∀ u v, Fintype (Q u v)] (r : V)
    (f : Assignment Q ℝ) :
    IsFractionalFlame r f =
      (0 ≤ f ∧ ∀ v : V, v ≠ r → inRestriction v f ∈ polygammoid f r v) := by
  unfold IsFractionalFlame; rfl

@[simp, grind =]
theorem isFractionalFlame_iff [Fintype V] [∀ u v, Fintype (Q u v)] {r : V}
    {f : Assignment Q ℝ} :
    IsFractionalFlame r f ↔ 0 ≤ f ∧ ∀ v : V, v ≠ r → inRestriction v f ∈ polygammoid f r v := by
  rw [isFractionalFlame_def]

theorem isFractionalFlame_zero [Fintype V] [∀ u v, Fintype (Q u v)] (r : V) :
    IsFractionalFlame (Q := Q) r 0 := by
  rw [isFractionalFlame_iff]
  refine ⟨le_rfl, fun v _ ↦ mem_polygammoid_iff.mpr ⟨0, isDirectedFlow_zero r v, le_rfl, rfl⟩⟩

/-- Predicate asserting that every coordinate of a real arrow assignment is a nonnegative
integer. -/
def IsIntegralAssignment (c : Assignment Q ℝ) : Prop :=
  ∀ ⦃u v : V⦄ (e : Q u v), ∃ n : ℕ, c e = (n : ℝ)

theorem isIntegralAssignment_def (c : Assignment Q ℝ) :
    IsIntegralAssignment c = ∀ ⦃u v : V⦄ (e : Q u v), ∃ n : ℕ, c e = (n : ℝ) := by
  unfold IsIntegralAssignment; rfl

@[simp, grind =]
theorem isIntegralAssignment_iff {c : Assignment Q ℝ} :
    IsIntegralAssignment c ↔ ∀ ⦃u v : V⦄ (e : Q u v), ∃ n : ℕ, c e = (n : ℝ) := by
  rw [isIntegralAssignment_def]

theorem IsIntegralAssignment.nonneg {c : Assignment Q ℝ} (hc : IsIntegralAssignment c) : 0 ≤ c :=
  fun _ _ e ↦ by
    obtain ⟨n, hn⟩ := (isIntegralAssignment_iff.mp hc) e
    rw [hn]
    exact Nat.cast_nonneg n

/-- Replace the values of `x` on arrows entering `v` by `z`, keeping `x` on arrows whose head is
distinct from `v`. -/
def trimInArcs [DecidableEq V] (x z : Assignment Q ℝ) (v : V) : Assignment Q ℝ :=
  fun _ b e ↦ if b = v then z e else x e

theorem trimInArcs_def [DecidableEq V] (x z : Assignment Q ℝ) (v : V) :
    trimInArcs x z v = fun _ b e ↦ if b = v then z e else x e := by
  unfold trimInArcs; rfl

@[simp]
theorem trimInArcs_apply_self [DecidableEq V] (x z : Assignment Q ℝ) {a v : V} (e : Q a v) :
    trimInArcs x z v e = z e := by
  simp [trimInArcs_def]

@[simp]
theorem trimInArcs_apply_of_ne [DecidableEq V] (x z : Assignment Q ℝ) {a b v : V} (hb : b ≠ v)
    (e : Q a b) :
    trimInArcs x z v e = x e := by
  simp [trimInArcs_def, hb]

theorem trimInArcs_nonneg [DecidableEq V] {x z : Assignment Q ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (v : V) : 0 ≤ trimInArcs x z v := fun a b e ↦ by
  rw [trimInArcs_def]
  dsimp only
  split_ifs
  · exact hz a b e
  · exact hx a b e

theorem trimInArcs_le_left [DecidableEq V] {x z : Assignment Q ℝ} (hzx : z ≤ x) (v : V) :
    trimInArcs x z v ≤ x := fun a b e ↦ by
  rw [trimInArcs_def]
  dsimp only
  split_ifs
  · exact hzx a b e
  · exact le_rfl

theorem le_trimInArcs_of_le [DecidableEq V] {x z : Assignment Q ℝ} (hzx : z ≤ x) (v : V) :
    z ≤ trimInArcs x z v := fun a b e ↦ by
  rw [trimInArcs_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hzx a b e

@[simp]
theorem inRestriction_trimInArcs_self [DecidableEq V] (x z : Assignment Q ℝ) (v : V) :
    inRestriction v (trimInArcs x z v) = inRestriction v z := by
  funext ⟨a, e⟩
  simp

@[simp]
theorem inRestriction_trimInArcs_of_ne [DecidableEq V] (x z : Assignment Q ℝ) {u v : V}
    (huv : u ≠ v) :
    inRestriction u (trimInArcs x z v) = inRestriction u x := by
  funext ⟨a, e⟩
  simp [huv]

@[simp]
theorem inSum_trimInArcs_self [Fintype V] [DecidableEq V] [∀ u w, Fintype (Q u w)]
    (x z : Assignment Q ℝ) (v : V) :
    inSum (trimInArcs x z v) v = inSum z v := by
  simp [inSum_def]

@[simp]
theorem inSum_trimInArcs_of_ne [Fintype V] [DecidableEq V] [∀ u w, Fintype (Q u w)]
    (x z : Assignment Q ℝ) {u v : V} (huv : u ≠ v) :
    inSum (trimInArcs x z v) u = inSum x u := by
  simp [inSum_def, huv]

theorem IsIntegralAssignment.trimInArcs [DecidableEq V] {x z : Assignment Q ℝ}
    (hx : IsIntegralAssignment x) (hz : IsIntegralAssignment z) (v : V) :
    IsIntegralAssignment (trimInArcs x z v) :=
  isIntegralAssignment_iff.mpr fun a b e ↦ by
    by_cases hbv : b = v
    · subst hbv
      rw [trimInArcs_apply_self]
      exact isIntegralAssignment_iff.mp hz e
    · rw [trimInArcs_apply_of_ne x z hbv]
      exact isIntegralAssignment_iff.mp hx e

end PolygammoidDefs

/-! ### 3. Vector Representation and Polygreedoids -/

section Polygreedoids

/-- Canonical equivalence between `Assignment Q K` and functions on `(Σ u v, Q u v)`. -/
@[expose]
def assignmentEquivFun {V : Type*} (Q : V → V → Type*) (K : Type*) :
    Assignment Q K ≃ ((Σ u v : V, Q u v) → K) where
  toFun x a := x a.2.2
  invFun f _ _ e := f ⟨_, _, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem assignmentEquivFun_apply {V : Type*} {Q : V → V → Type*} {K : Type*}
    (x : Assignment Q K) (a : Σ u v : V, Q u v) :
    assignmentEquivFun Q K x a = x a.2.2 := rfl

@[simp]
theorem assignmentEquivFun_symm_apply {V : Type*} {Q : V → V → Type*} {K : Type*}
    (f : (Σ u v : V, Q u v) → K) {u v : V} (e : Q u v) :
    (assignmentEquivFun Q K).symm f e = f ⟨u, v, e⟩ := rfl

theorem assignmentEquivFun_le_iff {V : Type*} {Q : V → V → Type*} {K : Type*} [LE K]
    {x y : Assignment Q K} :
    assignmentEquivFun Q K x ≤ assignmentEquivFun Q K y ↔ x ≤ y := by
  constructor
  · intro h u v e; exact h ⟨u, v, e⟩
  · intro h a; exact h a.1 a.2.1 a.2.2

@[simp]
theorem assignmentEquivFun_zero {V : Type*} {Q : V → V → Type*} {K : Type*} [Zero K] :
    assignmentEquivFun Q K 0 = 0 := rfl

@[simp]
theorem assignmentEquivFun_symm_zero {V : Type*} {Q : V → V → Type*} {K : Type*} [Zero K] :
    (assignmentEquivFun Q K).symm 0 = 0 := rfl

@[simp]
theorem assignmentEquivFun_add {V : Type*} {Q : V → V → Type*} {K : Type*} [Add K]
    (x y : Assignment Q K) :
    assignmentEquivFun Q K (x + y) = assignmentEquivFun Q K x + assignmentEquivFun Q K y := rfl

@[simp]
theorem assignmentEquivFun_symm_add {V : Type*} {Q : V → V → Type*} {K : Type*} [Add K]
    (f g : (Σ u v : V, Q u v) → K) :
    (assignmentEquivFun Q K).symm (f + g) =
      (assignmentEquivFun Q K).symm f + (assignmentEquivFun Q K).symm g := rfl

@[simp]
theorem assignmentEquivFun_single {V : Type*} {Q : V → V → Type*} {K : Type*} [Zero K]
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)] {u v : V} (e : Q u v) (c : K) :
    assignmentEquivFun Q K (Assignment.single e c) = Pi.single ⟨u, v, e⟩ c := by
  funext ⟨a, b, f⟩
  rw [assignmentEquivFun_apply]
  by_cases h : (⟨a, b, f⟩ : Σ x y : V, Q x y) = ⟨u, v, e⟩
  · cases h; simp
  · rw [Pi.single_eq_of_ne h, Assignment.single_apply_of_ne e c h]

@[simp]
theorem assignmentEquivFun_symm_single {V : Type*} {Q : V → V → Type*} {K : Type*} [Zero K]
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (a : Σ u v : V, Q u v) (c : K) :
    (assignmentEquivFun Q K).symm (Pi.single a c) = Assignment.single a.2.2 c := by
  rcases a with ⟨u, v, e⟩
  apply (assignmentEquivFun Q K).injective
  rw [Equiv.apply_symm_apply, assignmentEquivFun_single]

/-- Set of fractional `r`-flames bounded above by `c`, viewed as vectors in
`((Σ u v : V, Q u v) → ℝ)`. -/
def fractionalFlameSet {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (c : Assignment Q ℝ) (r : V) : Set ((Σ u v : V, Q u v) → ℝ) :=
  {x | x ≤ assignmentEquivFun Q ℝ c ∧ IsFractionalFlame r ((assignmentEquivFun Q ℝ).symm x)}

theorem fractionalFlameSet_def {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r : V) :
    fractionalFlameSet c r =
      {x | x ≤ assignmentEquivFun Q ℝ c ∧ IsFractionalFlame r ((assignmentEquivFun Q ℝ).symm x)} :=
  by unfold fractionalFlameSet; rfl

@[simp, grind =]
theorem mem_fractionalFlameSet_iff {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {c : Assignment Q ℝ} {r : V} {x : (Σ u v : V, Q u v) → ℝ} :
    x ∈ fractionalFlameSet c r ↔
      x ≤ assignmentEquivFun Q ℝ c ∧ IsFractionalFlame r ((assignmentEquivFun Q ℝ).symm x) := by
  rw [fractionalFlameSet_def]; rfl

/-- Set of root-zero fractional `r`-flames (`ϱ_f(r) = 0`) bounded above by `c`, viewed as vectors
in `((Σ u v : V, Q u v) → ℝ)`. -/
def rootZeroFractionalFlameSet {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r : V) : Set ((Σ u v : V, Q u v) → ℝ) :=
  {x | x ∈ fractionalFlameSet c r ∧ inSum ((assignmentEquivFun Q ℝ).symm x) r = 0}

theorem rootZeroFractionalFlameSet_def {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r : V) :
    rootZeroFractionalFlameSet c r =
      {x | x ∈ fractionalFlameSet c r ∧ inSum ((assignmentEquivFun Q ℝ).symm x) r = 0} := by
  unfold rootZeroFractionalFlameSet; rfl

@[simp, grind =]
theorem mem_rootZeroFractionalFlameSet_iff {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {c : Assignment Q ℝ} {r : V} {x : (Σ u v : V, Q u v) → ℝ} :
    x ∈ rootZeroFractionalFlameSet c r ↔
      x ∈ fractionalFlameSet c r ∧ inSum ((assignmentEquivFun Q ℝ).symm x) r = 0 := by
  rw [rootZeroFractionalFlameSet_def]; rfl

/-- A *polygreedoid* on a finite index type `E` is a compact subset `P ⊆ ℝ_+^E` containing `0`
such that whenever `x, y ∈ P` satisfy `‖x‖₁ < ‖y‖₁`, there exists `e ∈ E` with `x e < y e` and
`x + ε χ_e ∈ P` for all sufficiently small `ε > 0`. -/
def IsPolygreedoid {E : Type*} [Fintype E] [DecidableEq E] (P : Set (E → ℝ)) : Prop :=
  IsCompact P ∧ (∀ x ∈ P, (0 : E → ℝ) ≤ x) ∧ (0 : E → ℝ) ∈ P ∧
    ∀ ⦃x y : E → ℝ⦄, x ∈ P → y ∈ P → (∑ e : E, x e) < (∑ e : E, y e) →
      ∃ e : E, x e < y e ∧ ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → x + Pi.single e ε ∈ P

theorem isPolygreedoid_def {E : Type*} [Fintype E] [DecidableEq E] (P : Set (E → ℝ)) :
    IsPolygreedoid P =
      (IsCompact P ∧ (∀ x ∈ P, (0 : E → ℝ) ≤ x) ∧ (0 : E → ℝ) ∈ P ∧
        ∀ ⦃x y : E → ℝ⦄, x ∈ P → y ∈ P → (∑ e : E, x e) < (∑ e : E, y e) →
          ∃ e : E, x e < y e ∧
            ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → x + Pi.single e ε ∈ P) := by
  unfold IsPolygreedoid; rfl

@[simp, grind =]
theorem isPolygreedoid_iff {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)} :
    IsPolygreedoid P ↔
      IsCompact P ∧ (∀ x ∈ P, (0 : E → ℝ) ≤ x) ∧ (0 : E → ℝ) ∈ P ∧
        ∀ ⦃x y : E → ℝ⦄, x ∈ P → y ∈ P → (∑ e : E, x e) < (∑ e : E, y e) →
          ∃ e : E, x e < y e ∧ ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → x + Pi.single e ε ∈ P := by
  rw [isPolygreedoid_def]

theorem IsPolygreedoid.isCompact {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) : IsCompact P := (isPolygreedoid_iff.mp hP).1

theorem IsPolygreedoid.nonneg {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) : (0 : E → ℝ) ≤ x :=
  (isPolygreedoid_iff.mp hP).2.1 x hx

theorem IsPolygreedoid.zero_mem {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) : (0 : E → ℝ) ∈ P := (isPolygreedoid_iff.mp hP).2.2.1

theorem IsPolygreedoid.augment {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x y : E → ℝ} (hx : x ∈ P) (hy : y ∈ P)
    (hlt : (∑ e : E, x e) < (∑ e : E, y e)) :
    ∃ e : E, x e < y e ∧ ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → x + Pi.single e ε ∈ P :=
  (isPolygreedoid_iff.mp hP).2.2.2 hx hy hlt

end Polygreedoids

end Papers.arxiv_2008_09107
