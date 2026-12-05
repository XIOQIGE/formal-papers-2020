module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.RepresentationTheory.SymmetricGroup.CharacterPolynomial
public import Papers.arxiv_2008_10097.Models

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Node Orbits, Edge Orbits, Four-Way Classification, and Rooted Forests

This module formalizes Section 5.1 (`sec:classification_edge_orbits`) and the rooted-forest
counting identity (`eq:rooted-forest`, Section 5.3) of *Testing Correlation of Unlabeled Random
Graphs* (Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Node orbits and layers**: vertex cycle orbits `nodeOrbit σ v`, quotient carrier `NodeOrbit σ`,
   orbit length `NodeOrbit.len`, and length-`m` layer `nodeOrbitLayer σ m`.
2. **Off-diagonal `Sym2` edge orbits and four-way classification**: `sym2EdgeOrbit σ e`,
   `edgeNodeOrbits σ e`, short edge orbits `shortEdgeOrbits σ k`, unique even-cycle split orbits
   `splitOrbit σ u`, classification tag `EdgeOrbitType` (`matching`, `bridge`, `cycle`, `split`),
   exact orbit-size formulas (`ncard_sym2EdgeOrbit_of_not_sameCycle`,
   `ncard_sym2EdgeOrbit_of_sameCycle_split`, `ncard_sym2EdgeOrbit_of_sameCycle_cycle`,
   `ncard_splitOrbit`), and explicit orbit-parameterizing bijections (`distinctOrbitEquiv`,
   `matchingOrbitEquiv`, `bridgeOrbitEquiv`, `cycleOrbitEquiv`).
3. **Bridges to `Models` and `Equiv.Perm.cycleCount`**: exact identifications
   `natCard_nodeOrbitLayer_eq_nodeOrbitCount`, `nodeOrbitCount_eq_cycleCount`,
   `natCard_nodeOrbitLayer_eq_cycleCount`, `coe_map_edgeOrbit`, `shortEdgeOrbitFinset`,
   `coe_map_mem_shortEdgeOrbits_iff`, and the long-orbit lower bound
   `lt_two_mul_card_of_notMem_shortEdgeOrbitFinset`.
4. **Rooted simple forests (`eq:rooted-forest`)**: `IsRootedForest`, virtual-root tree bijection
   `rootedForestOptionEquiv`, exact Cayley–multinomial count `natCard_rootedForest`, and uniform
   upper bound `natCard_rootedForest_le`.

## Main declarations

- `nodeOrbit`, `NodeOrbit`, `nodeOrbitMk`, `NodeOrbit.carrier`, `NodeOrbit.len`,
  `nodeOrbitLayer`, `layerCard`.
- `sym2EdgeOrbit`, `edgeNodeOrbits`, `shortEdgeOrbits`, `splitOrbit`, `EdgeOrbitType`.
- `ncard_sym2EdgeOrbit_of_not_sameCycle`, `ncard_sym2EdgeOrbit_of_sameCycle_split`,
  `ncard_sym2EdgeOrbit_of_sameCycle_cycle`, `ncard_splitOrbit`, `distinctOrbitEquiv`,
  `matchingOrbitEquiv`, `bridgeOrbitEquiv`, `cycleOrbitEquiv`.
- `natCard_nodeOrbitLayer_eq_nodeOrbitCount`, `nodeOrbitCount_eq_cycleCount`,
  `natCard_nodeOrbitLayer_eq_cycleCount`, `coe_map_edgeOrbit`, `shortEdgeOrbitFinset`,
  `coe_map_mem_shortEdgeOrbits_iff`, `lt_two_mul_card_of_notMem_shortEdgeOrbitFinset`.
- `IsRootedForest`, `rootedForestOptionEquiv`, `natCard_rootedForest`, `natCard_rootedForest_le`.

## Source correspondence

Source file: `main.tex`:
- , , :
  `NodeOrbit`, `nodeOrbitLayer`, `sym2EdgeOrbit`, `shortEdgeOrbits`, `splitOrbit`,
  `EdgeOrbitType`, `ncard_sym2EdgeOrbit_of_not_sameCycle`,
  `ncard_sym2EdgeOrbit_of_sameCycle_split`, `ncard_sym2EdgeOrbit_of_sameCycle_cycle`,
  `matchingOrbitEquiv`, `bridgeOrbitEquiv`, `cycleOrbitEquiv`,
  `shortEdgeOrbitFinset`, `lt_two_mul_card_of_notMem_shortEdgeOrbitFinset`.
-  (line 6376): `IsRootedForest`, `rootedForestOptionEquiv`,
  `natCard_rootedForest`, `natCard_rootedForest_le`.
-/

public section

open Equiv Equiv.Perm SimpleGraph
open scoped Finset BigOperators Nat

namespace Papers.arxiv_2008_10097

/-! ### 1. Node Orbits, `Sym2` Edge Orbits, and Short-Orbit Sets -/

section BasicOrbits

variable {V : Type*}

private def sym2PermHom : Equiv.Perm V →* Equiv.Perm (Sym2 V) where
  toFun σ := ⟨Sym2.map σ, Sym2.map σ.symm, fun _ ↦ by simp [Sym2.map_map],
    fun _ ↦ by simp [Sym2.map_map]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Sym2.map_map]

private lemma sym2PermHom_zpow_apply (σ : Equiv.Perm V) (n : ℤ) (e : Sym2 V) :
    ((sym2PermHom σ) ^ n) e = e.map (σ ^ n) := by
  rw [← map_zpow]; rfl

/-- Node orbit `{w | σ.SameCycle v w}` of a vertex `v : V` under `σ : Equiv.Perm V`. -/
@[expose] def nodeOrbit (σ : Equiv.Perm V) (v : V) : Set V := {w | σ.SameCycle v w}

/-- Definitional unfolding of `nodeOrbit`. -/
theorem nodeOrbit_def (σ : Equiv.Perm V) (v : V) : nodeOrbit σ v = {w | σ.SameCycle v w} := rfl

@[simp, grind =]
theorem mem_nodeOrbit_iff {σ : Equiv.Perm V} {v w : V} :
    w ∈ nodeOrbit σ v ↔ σ.SameCycle v w := Iff.rfl

theorem nodeOrbit_eq_iff_sameCycle {σ : Equiv.Perm V} {u v : V} :
    nodeOrbit σ u = nodeOrbit σ v ↔ σ.SameCycle u v :=
  ⟨fun h ↦ show v ∈ nodeOrbit σ u from h ▸ SameCycle.rfl,
    fun h ↦ Set.ext fun _ ↦ ⟨h.symm.trans, h.trans⟩⟩

/-- Quotient type of node orbits of `σ : Equiv.Perm V`. -/
@[expose] def NodeOrbit (σ : Equiv.Perm V) : Type _ := Quotient (SameCycle.setoid σ)

/-- Canonical projection `V → NodeOrbit σ`. -/
@[expose] def nodeOrbitMk (σ : Equiv.Perm V) (v : V) : NodeOrbit σ :=
  Quotient.mk (SameCycle.setoid σ) v

/-- Definitional unfolding of `nodeOrbitMk`. -/
theorem nodeOrbitMk_def (σ : Equiv.Perm V) (v : V) :
    nodeOrbitMk σ v = Quotient.mk (SameCycle.setoid σ) v := rfl

@[simp, grind =]
theorem nodeOrbitMk_eq_iff {σ : Equiv.Perm V} {u v : V} :
    nodeOrbitMk σ u = nodeOrbitMk σ v ↔ σ.SameCycle u v :=
  Quotient.eq (r := SameCycle.setoid σ)

/-- Underlying vertex set of a node orbit `u : NodeOrbit σ`. -/
@[expose] def NodeOrbit.carrier {σ : Equiv.Perm V} (u : NodeOrbit σ) : Set V :=
  Quotient.lift (nodeOrbit σ) (fun _ _ h ↦ nodeOrbit_eq_iff_sameCycle.mpr h) u

/-- Definitional unfolding of `NodeOrbit.carrier`. -/
theorem NodeOrbit.carrier_def {σ : Equiv.Perm V} (u : NodeOrbit σ) :
    u.carrier = Quotient.lift (nodeOrbit σ) (fun _ _ h ↦ nodeOrbit_eq_iff_sameCycle.mpr h) u :=
  rfl

@[simp, grind =]
theorem NodeOrbit.carrier_mk (σ : Equiv.Perm V) (v : V) :
    (nodeOrbitMk σ v).carrier = nodeOrbit σ v := rfl

theorem NodeOrbit.mem_carrier_iff {σ : Equiv.Perm V} {u : NodeOrbit σ} {v : V} :
    v ∈ u.carrier ↔ nodeOrbitMk σ v = u :=
  Quotient.inductionOn u fun _ ↦ sameCycle_comm.trans nodeOrbitMk_eq_iff.symm

theorem NodeOrbit.carrier_nonempty {σ : Equiv.Perm V} (u : NodeOrbit σ) : u.carrier.Nonempty :=
  Quotient.inductionOn u fun x ↦ ⟨x, SameCycle.rfl⟩

theorem NodeOrbit.disjoint_carrier {σ : Equiv.Perm V} {u v : NodeOrbit σ} (h : u ≠ v) :
    Disjoint u.carrier v.carrier :=
  Set.disjoint_left.mpr fun _ hxu hxv ↦
    h ((NodeOrbit.mem_carrier_iff.mp hxu).symm.trans (NodeOrbit.mem_carrier_iff.mp hxv))

/-- Cardinality (cycle length) of a node orbit `u : NodeOrbit σ`. -/
@[expose] noncomputable def NodeOrbit.len {σ : Equiv.Perm V} (u : NodeOrbit σ) : ℕ :=
  u.carrier.ncard

/-- Definitional unfolding of `NodeOrbit.len`. -/
theorem NodeOrbit.len_def {σ : Equiv.Perm V} (u : NodeOrbit σ) : u.len = u.carrier.ncard := rfl

@[simp, grind =]
theorem NodeOrbit.len_mk (σ : Equiv.Perm V) (v : V) :
    (nodeOrbitMk σ v).len = (nodeOrbit σ v).ncard := rfl

/-- Subtype `S_m` of `m`-vertex node orbits of `σ`. -/
abbrev nodeOrbitLayer (σ : Equiv.Perm V) (m : ℕ) : Type _ := {u : NodeOrbit σ // u.len = m}

/-- Set-cardinality `n_m` of the layer `nodeOrbitLayer σ m` (without `Fintype` hypotheses). -/
@[expose] noncomputable def layerCard (σ : Equiv.Perm V) (m : ℕ) : ℕ :=
  {u : NodeOrbit σ | u.len = m}.ncard

/-- Definitional unfolding of `layerCard`. -/
theorem layerCard_def (σ : Equiv.Perm V) (m : ℕ) :
    layerCard σ m = {u : NodeOrbit σ | u.len = m}.ncard := rfl

/-- Set-valued edge orbit `{e' | ∃ n : ℤ, e.map (σ ^ n) = e'}` of `e : Sym2 V` under `σ`. -/
@[expose] def sym2EdgeOrbit (σ : Equiv.Perm V) (e : Sym2 V) : Set (Sym2 V) :=
  {e' | ∃ n : ℤ, e.map (σ ^ n) = e'}

/-- Definitional unfolding of `sym2EdgeOrbit`. -/
theorem sym2EdgeOrbit_def (σ : Equiv.Perm V) (e : Sym2 V) :
    sym2EdgeOrbit σ e = {e' | ∃ n : ℤ, e.map (σ ^ n) = e'} := rfl

@[simp, grind =]
theorem mem_sym2EdgeOrbit_iff {σ : Equiv.Perm V} {e e' : Sym2 V} :
    e' ∈ sym2EdgeOrbit σ e ↔ ∃ n : ℤ, e.map (σ ^ n) = e' := Iff.rfl

theorem mem_sym2EdgeOrbit_self (σ : Equiv.Perm V) (e : Sym2 V) : e ∈ sym2EdgeOrbit σ e :=
  ⟨0, by simp⟩

theorem sym2EdgeOrbit_eq_of_mem {σ : Equiv.Perm V} {e₁ e₂ : Sym2 V}
    (h : e₂ ∈ sym2EdgeOrbit σ e₁) : sym2EdgeOrbit σ e₂ = sym2EdgeOrbit σ e₁ := by
  obtain ⟨n, rfl⟩ := h
  ext e'
  constructor <;> rintro ⟨m, rfl⟩
  · refine ⟨m + n, ?_⟩
    rw [Sym2.map_map]; congr 1; funext x
    change (σ ^ (m + n)) x = (σ ^ m * σ ^ n) x; rw [zpow_add]
  · refine ⟨m - n, ?_⟩
    rw [Sym2.map_map]; congr 1; funext x
    change (σ ^ (m - n) * σ ^ n) x = (σ ^ m) x; rw [← zpow_add, sub_add_cancel]

theorem disjoint_sym2EdgeOrbit_of_ne {σ : Equiv.Perm V} {e₁ e₂ : Sym2 V}
    (h : sym2EdgeOrbit σ e₁ ≠ sym2EdgeOrbit σ e₂) :
    Disjoint (sym2EdgeOrbit σ e₁) (sym2EdgeOrbit σ e₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    h ((sym2EdgeOrbit_eq_of_mem h₁).symm.trans (sym2EdgeOrbit_eq_of_mem h₂))

/-- Canonical unordered pair of node orbits attached to `e : Sym2 V`. -/
@[expose] def edgeNodeOrbits (σ : Equiv.Perm V) (e : Sym2 V) : Sym2 (NodeOrbit σ) :=
  e.map (nodeOrbitMk σ)

/-- Definitional unfolding of `edgeNodeOrbits`. -/
theorem edgeNodeOrbits_def (σ : Equiv.Perm V) (e : Sym2 V) :
    edgeNodeOrbits σ e = e.map (nodeOrbitMk σ) := rfl

theorem edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit {σ : Equiv.Perm V} {e₁ e₂ : Sym2 V}
    (h : e₂ ∈ sym2EdgeOrbit σ e₁) : edgeNodeOrbits σ e₂ = edgeNodeOrbits σ e₁ := by
  obtain ⟨n, rfl⟩ := h
  rw [edgeNodeOrbits, edgeNodeOrbits, Sym2.map_map]; congr 1
  funext _; exact nodeOrbitMk_eq_iff.mpr (SameCycle.zpow_left SameCycle.rfl)

/-- Set `𝒪_k` of short off-diagonal edge orbits of `σ` (`main.tex` eq. (4765)). -/
@[expose] def shortEdgeOrbits [Finite V] (σ : Equiv.Perm V) (k : ℕ) : Set (Set (Sym2 V)) :=
  {O | ∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j) ∧
    (Set.toFinite (nodeOrbit σ i)).toFinset.card ≤ k ∧
    (Set.toFinite (nodeOrbit σ j)).toFinset.card ≤ k ∧
    (Set.toFinite O).toFinset.card ≤ k}

/-- Definitional unfolding of `shortEdgeOrbits`. -/
theorem shortEdgeOrbits_def [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    shortEdgeOrbits σ k = {O | ∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j) ∧
      (nodeOrbit σ i).ncard ≤ k ∧ (nodeOrbit σ j).ncard ≤ k ∧ O.ncard ≤ k} := by
  ext O
  simp only [shortEdgeOrbits, Set.mem_ofPred_eq, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

@[simp, grind =]
theorem mem_shortEdgeOrbits_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ} {O : Set (Sym2 V)} :
    O ∈ shortEdgeOrbits σ k ↔ ∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j) ∧
      (nodeOrbit σ i).ncard ≤ k ∧ (nodeOrbit σ j).ncard ≤ k ∧ O.ncard ≤ k := by
  rw [shortEdgeOrbits_def, Set.mem_ofPred_eq]

/-- Unique Type-S (split) edge orbit on an even-length node orbit `u ∈ S_m`. -/
@[expose] noncomputable def splitOrbit (σ : Equiv.Perm V) {m : ℕ} (u : nodeOrbitLayer σ m) :
    Set (Sym2 V) :=
  sym2EdgeOrbit σ s(u.1.carrier_nonempty.some, (σ ^ (m / 2)) u.1.carrier_nonempty.some)

/-- Definitional unfolding of `splitOrbit`. -/
theorem splitOrbit_def (σ : Equiv.Perm V) {m : ℕ} (u : nodeOrbitLayer σ m) :
    splitOrbit σ u = sym2EdgeOrbit σ s(u.1.carrier_nonempty.some,
      (σ ^ (m / 2)) u.1.carrier_nonempty.some) := rfl

theorem edgeNodeOrbits_mem_splitOrbit {σ : Equiv.Perm V} {m : ℕ}
    (u : nodeOrbitLayer σ m) {e : Sym2 V} (he : e ∈ splitOrbit σ u) :
    edgeNodeOrbits σ e = s(u.1, u.1) := by
  rw [splitOrbit_def] at he
  rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he]
  let i₀ := u.1.carrier_nonempty.some
  have hi₀ : nodeOrbitMk σ i₀ = u.1 := NodeOrbit.mem_carrier_iff.mp u.1.carrier_nonempty.some_mem
  change s(nodeOrbitMk σ i₀, nodeOrbitMk σ ((σ ^ (m / 2)) i₀)) = s(u.1, u.1)
  rw [hi₀, show nodeOrbitMk σ ((σ ^ (m / 2)) i₀) = u.1 from
    (nodeOrbitMk_eq_iff.mpr (SameCycle.pow_left SameCycle.rfl)).trans hi₀]

theorem splitOrbit_inj {σ : Equiv.Perm V} {m : ℕ} :
    Function.Injective (splitOrbit σ (m := m)) := fun u₁ u₂ heq ↦ Subtype.ext <| by
  have h := (edgeNodeOrbits_mem_splitOrbit u₁ (mem_sym2EdgeOrbit_self σ _)).symm.trans
    (edgeNodeOrbits_mem_splitOrbit u₂ (heq ▸ mem_sym2EdgeOrbit_self σ _))
  simpa using (h ▸ Sym2.mem_mk_left u₁.1 u₁.1 : u₁.1 ∈ s(u₂.1, u₂.1))

theorem eq_splitOrbit_of_mem_carrier {σ : Equiv.Perm V} {m : ℕ} (u : nodeOrbitLayer σ m)
    {i j : V} (hi : i ∈ u.1.carrier) (hsplit : (σ ^ (m / 2)) i = j) :
    sym2EdgeOrbit σ s(i, j) = splitOrbit σ u := by
  let i₀ := u.1.carrier_nonempty.some
  have hi₀ := u.1.carrier_nonempty.some_mem
  obtain ⟨a, ha⟩ := nodeOrbitMk_eq_iff.mp
    ((NodeOrbit.mem_carrier_iff.mp hi₀).trans (NodeOrbit.mem_carrier_iff.mp hi).symm)
  refine sym2EdgeOrbit_eq_of_mem ⟨a, ?_⟩
  change s((σ ^ a) i₀, (σ ^ a) ((σ ^ (m / 2)) i₀)) = s(i, j)
  rw [ha, ← hsplit, ← ha, ← zpow_natCast, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add,
    ← zpow_add, add_comm]

/-- Four-way classification of off-diagonal edge orbits: matching, bridge, cycle, split. -/
inductive EdgeOrbitType where
  /-- Type M: matching between distinct same-length node orbits. -/
  | matching
  /-- Type B: bridge between node orbits of distinct lengths. -/
  | bridge
  /-- Type C: non-antipodal cycle chord within one node orbit. -/
  | cycle
  /-- Type S: antipodal split matching within one even-length node orbit. -/
  | split
  deriving DecidableEq, Repr

theorem int_eq_zero_of_dvd_of_lt {m x : ℤ} (hm : 0 < m)
    (hd : m ∣ x) (h1 : -m < x) (h2 : x < m) : x = 0 := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q = 0 := by nlinarith
  simp [hq]

private lemma zpow_add_nat_apply (σ : Equiv.Perm V) (v : V) (n : ℤ) (k : ℕ) :
    (σ ^ n) ((σ ^ k) v) = (σ ^ (n + (k : ℤ))) v := by
  rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add]

end BasicOrbits

/-! ### 2. Four-Way Orbit Size Formulas and Parameterizing Bijections -/

section ClassificationAndBijections

variable {V : Type*} [Finite V]

/-- `NodeOrbit σ` is finite whenever `V` is finite. -/
instance instFiniteNodeOrbit (σ : Equiv.Perm V) : Finite (NodeOrbit σ) :=
  Finite.of_surjective (nodeOrbitMk σ) Quotient.mk_surjective

theorem ncard_nodeOrbit_eq_cycleLength (σ : Equiv.Perm V) (v : V) :
    (nodeOrbit σ v).ncard = σ.cycleLength v := by
  have _ := Fintype.ofFinite V; classical
  have heq : nodeOrbit σ v = (σ.cycleOrbit v : Set V) := by ext w; simp
  rw [heq, Set.ncard_coe_finset, card_cycleOrbit]

theorem ncard_nodeOrbit_pos (σ : Equiv.Perm V) (v : V) : 0 < (nodeOrbit σ v).ncard := by
  rw [ncard_nodeOrbit_eq_cycleLength]; exact σ.cycleLength_pos v

theorem NodeOrbit.len_pos {σ : Equiv.Perm V} (u : NodeOrbit σ) : 0 < u.len :=
  Quotient.inductionOn u (ncard_nodeOrbit_pos σ)

theorem zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd (σ : Equiv.Perm V) (v : V) (n : ℤ) :
    (σ ^ n) v = v ↔ ((nodeOrbit σ v).ncard : ℤ) ∣ n := by
  rw [ncard_nodeOrbit_eq_cycleLength, cycleLength_def]
  simpa [Perm.smul_def] using
    (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := v) (n := n))

theorem zpow_apply_eq_zpow_apply_iff (σ : Equiv.Perm V) (v : V) (a b : ℤ) :
    (σ ^ a) v = (σ ^ b) v ↔ ((nodeOrbit σ v).ncard : ℤ) ∣ (a - b) := by
  have h : (σ ^ a) v = (σ ^ b) v ↔ (σ ^ (a - b)) v = v :=
    ⟨fun heq ↦ by
      have h1 := congrArg (σ ^ (-b)) heq
      rwa [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero,
        Perm.one_apply, neg_add_eq_sub] at h1,
     fun heq ↦ by
      have h1 := congrArg (σ ^ b) heq
      rwa [← Perm.mul_apply, ← zpow_add, add_sub_cancel] at h1⟩
  rw [h, zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd]

private lemma zpow_mod_nodeOrbit_apply (σ : Equiv.Perm V) (v : V) (n : ℤ) :
    (σ ^ (n % ((nodeOrbit σ v).ncard : ℤ))) v = (σ ^ n) v := by
  rw [zpow_apply_eq_zpow_apply_iff]
  exact ⟨-(n / ((nodeOrbit σ v).ncard : ℤ)),
    by linarith [Int.emod_add_mul_ediv n ((nodeOrbit σ v).ncard : ℤ)]⟩

private lemma ncard_sym2EdgeOrbit_eq_of_zpow_iff (σ : Equiv.Perm V) (e : Sym2 V) {d : ℕ}
    (hiff : ∀ n : ℤ, e.map (σ ^ n) = e ↔ (d : ℤ) ∣ n) : (sym2EdgeOrbit σ e).ncard = d := by
  have horb : sym2EdgeOrbit σ e = nodeOrbit (sym2PermHom σ) e := by
    ext e'; simp only [mem_sym2EdgeOrbit_iff, mem_nodeOrbit_iff, SameCycle]
    exact exists_congr fun n ↦ by rw [sym2PermHom_zpow_apply]
  rw [horb, ncard_nodeOrbit_eq_cycleLength]
  have h1 : ((sym2PermHom σ).cycleLength e : ℤ) ∣ (d : ℤ) := by
    rw [Int.natCast_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd]
    have hd := (hiff d).mpr dvd_rfl
    rw [← sym2PermHom_zpow_apply, zpow_natCast] at hd
    exact hd
  have h2 : (d : ℤ) ∣ ((sym2PermHom σ).cycleLength e : ℤ) :=
    (hiff _).mp ((sym2PermHom_zpow_apply σ _ e).symm.trans
      (by rw [zpow_natCast]; exact pow_cycleLength_apply _ e))
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp h1) (Int.ofNat_dvd.mp h2)

/-- **Type M and B edge orbit length**: `|O_{ij}| = lcm(|O_i|, |O_j|)` for distinct node orbits. -/
theorem ncard_sym2EdgeOrbit_of_not_sameCycle (σ : Equiv.Perm V) {i j : V}
    (h : ¬ σ.SameCycle i j) :
    (sym2EdgeOrbit σ s(i, j)).ncard = Nat.lcm (nodeOrbit σ i).ncard (nodeOrbit σ j).ncard := by
  refine ncard_sym2EdgeOrbit_eq_of_zpow_iff σ s(i, j) fun n ↦ ?_
  change s((σ ^ n) i, (σ ^ n) j) = s(i, j) ↔ _
  rw [Sym2.eq_iff, or_iff_left (fun ⟨h1, _⟩ ↦ h ⟨n, h1⟩),
    zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd, zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd]
  exact ⟨fun ⟨hi, hj⟩ ↦ Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp hi) (Int.natCast_dvd.mp hj)),
    fun hlcm ↦ ⟨Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_left _ _) (Int.natCast_dvd.mp hlcm)),
      Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_right _ _) (Int.natCast_dvd.mp hlcm))⟩⟩

private lemma ncard_sym2EdgeOrbit_sameCycle_aux (σ : Equiv.Perm V) {i : V} {d : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < (nodeOrbit σ i).ncard) :
    (sym2EdgeOrbit σ s(i, (σ ^ (d : ℤ)) i)).ncard =
      if 2 * d = (nodeOrbit σ i).ncard then (nodeOrbit σ i).ncard / 2
      else (nodeOrbit σ i).ncard := by
  set m := (nodeOrbit σ i).ncard with hm_def
  have hcomm : ∀ n : ℤ, (σ ^ n) ((σ ^ (d : ℤ)) i) = (σ ^ (n + (d : ℤ))) i := fun n ↦ by
    rw [← Perm.mul_apply, ← zpow_add]
  split_ifs with h2d
  · refine ncard_sym2EdgeOrbit_eq_of_zpow_iff σ s(i, (σ ^ (d : ℤ)) i) fun n ↦ ?_
    change s((σ ^ n) i, (σ ^ n) ((σ ^ (d : ℤ)) i)) = s(i, (σ ^ (d : ℤ)) i) ↔ _
    rw [Sym2.eq_iff, hcomm]
    have hm2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by omega
    have hdm : m / 2 = d := by omega
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact dvd_trans ⟨2, by omega⟩ ((zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i n).mp h1)
      · rw [zpow_apply_eq_zpow_apply_iff, ← hm_def] at h1
        obtain ⟨k, hk⟩ := h1
        exact ⟨2 * k + 1, by rw [hm2, hdm] at hk; rw [hdm]; linarith⟩
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · left
        have hmn : (m : ℤ) ∣ ((m / 2 : ℕ) : ℤ) * (q + q) := ⟨q, by rw [hm2]; ring⟩
        refine ⟨(zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i _).mpr hmn, ?_⟩
        rw [zpow_apply_eq_zpow_apply_iff, ← hm_def]
        simpa [add_sub_cancel_right] using hmn
      · right
        refine ⟨?_, ?_⟩
        · rw [zpow_apply_eq_zpow_apply_iff, ← hm_def]
          exact ⟨q, by rw [hm2, hdm]; ring⟩
        · rw [zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd, ← hm_def]
          exact ⟨q + 1, by rw [hm2, hdm]; ring⟩
  · refine ncard_sym2EdgeOrbit_eq_of_zpow_iff σ s(i, (σ ^ (d : ℤ)) i) fun n ↦ ?_
    change s((σ ^ n) i, (σ ^ n) ((σ ^ (d : ℤ)) i)) = s(i, (σ ^ (d : ℤ)) i) ↔ _
    rw [Sym2.eq_iff, hcomm]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact (zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i n).mp h1
      · exfalso
        rw [zpow_apply_eq_zpow_apply_iff, ← hm_def] at h1
        rw [zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd, ← hm_def] at h2
        have h2d' : (m : ℤ) ∣ (2 * d : ℤ) := by
          have := dvd_sub h2 h1
          rwa [show n + (d : ℤ) - (n - (d : ℤ)) = 2 * d by ring] at this
        obtain ⟨q, hq⟩ := Int.ofNat_dvd.mp h2d'
        have : q = 1 := by nlinarith
        exact h2d (by nlinarith)
    · intro hdvd
      left
      refine ⟨(zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i n).mpr hdvd, ?_⟩
      rw [zpow_apply_eq_zpow_apply_iff, ← hm_def]
      simpa [add_sub_cancel_right] using hdvd

/-- **Type S (Split) edge orbit length**: `|O_{ij}| = m / 2` for `m` even, `j = σ^{m/2} i`. -/
theorem ncard_sym2EdgeOrbit_of_sameCycle_split (σ : Equiv.Perm V) {i j : V}
    (heven : Even (nodeOrbit σ i).ncard) (hsplit : (σ ^ ((nodeOrbit σ i).ncard / 2)) i = j) :
    (sym2EdgeOrbit σ s(i, j)).ncard = (nodeOrbit σ i).ncard / 2 := by
  obtain ⟨k, hk⟩ := heven
  have hm_pos : 0 < (nodeOrbit σ i).ncard := ncard_nodeOrbit_pos σ i
  have h := ncard_sym2EdgeOrbit_sameCycle_aux σ (by omega : 0 < (nodeOrbit σ i).ncard / 2)
    (by omega : (nodeOrbit σ i).ncard / 2 < (nodeOrbit σ i).ncard)
  rw [zpow_natCast, hsplit, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at h
  exact h

/-- **Type C (Cycle) edge orbit length**: `|O_{ij}| = m` for non-split `i ≠ j` in the same
`m`-orbit. -/
theorem ncard_sym2EdgeOrbit_of_sameCycle_cycle (σ : Equiv.Perm V) {i j : V}
    (hsame : σ.SameCycle i j) (hne : i ≠ j)
    (hnsplit : ¬ (Even (nodeOrbit σ i).ncard ∧ (σ ^ ((nodeOrbit σ i).ncard / 2)) i = j)) :
    (sym2EdgeOrbit σ s(i, j)).ncard = (nodeOrbit σ i).ncard := by
  set m := (nodeOrbit σ i).ncard with hm_def
  have hm_pos : 0 < m := ncard_nodeOrbit_pos σ i
  obtain ⟨d_z, hd_z⟩ := hsame
  set d := (d_z % (m : ℤ)).toNat
  have hd_nn : 0 ≤ d_z % (m : ℤ) := Int.emod_nonneg d_z (by omega)
  have hd_lt : d < m := by have := Int.emod_lt_of_pos d_z (show (0 : ℤ) < m by omega); omega
  have hdj : (σ ^ (d : ℤ)) i = j := by
    rw [Int.toNat_of_nonneg hd_nn, hm_def, zpow_mod_nodeOrbit_apply, hd_z]
  have hd_pos : 0 < d := by
    by_contra h0
    rw [show d = 0 by omega, Nat.cast_zero, zpow_zero, Perm.one_apply] at hdj
    exact hne hdj
  have h2d : 2 * d ≠ m := fun h2d ↦ hnsplit ⟨⟨d, by omega⟩, by
    rw [show (nodeOrbit σ i).ncard / 2 = d by omega, ← zpow_natCast]; exact hdj⟩
  have h := ncard_sym2EdgeOrbit_sameCycle_aux σ hd_pos hd_lt
  rwa [hdj, ite_eq_right_iff.mpr fun h ↦ (h2d h).elim] at h

theorem ncard_splitOrbit (σ : Equiv.Perm V) {m : ℕ} (u : nodeOrbitLayer σ m) (heven : Even m) :
    (splitOrbit σ u).ncard = m / 2 := by
  let i₀ := u.1.carrier_nonempty.some
  have hm : (nodeOrbit σ i₀).ncard = m := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp u.1.carrier_nonempty.some_mem, u.2]
  have hsp := ncard_sym2EdgeOrbit_of_sameCycle_split σ (hm.symm ▸ heven) rfl
  rw [hm] at hsp; exact hsp

/-- Bijection between edge orbits connecting distinct node orbits `u ∈ S_m` and `v ∈ S_ℓ` and
`Fin (Nat.gcd ℓ m)`. -/
noncomputable def distinctOrbitEquiv (σ : Equiv.Perm V) {ℓ m : ℕ}
    (u : nodeOrbitLayer σ m) (v : nodeOrbitLayer σ ℓ) (huv : u.1 ≠ v.1) :
    {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} ≃
      Fin (Nat.gcd ℓ m) := by
  let i₀ := u.1.carrier_nonempty.some; have hi₀ := u.1.carrier_nonempty.some_mem
  let j₀ := v.1.carrier_nonempty.some; have hj₀ := v.1.carrier_nonempty.some_mem
  have hm_i : (nodeOrbit σ i₀).ncard = m := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi₀, u.2]
  have hℓ_j : (nodeOrbit σ j₀).ncard = ℓ := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj₀, v.2]
  have hnsame : ¬ σ.SameCycle i₀ j₀ := fun hs ↦
    huv <| (NodeOrbit.mem_carrier_iff.mp hi₀).symm.trans
      ((nodeOrbitMk_eq_iff.mpr hs).trans (NodeOrbit.mem_carrier_iff.mp hj₀))
  have hg_pos : 0 < Nat.gcd ℓ m := Nat.gcd_pos_of_pos_left m (hℓ_j ▸ ncard_nodeOrbit_pos σ j₀)
  let toOrb : Fin (Nat.gcd ℓ m) →
      {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} :=
    fun r ↦ ⟨sym2EdgeOrbit σ s(i₀, (σ ^ r.1) j₀), ⟨i₀, hi₀, (σ ^ r.1) j₀, by
      rw [NodeOrbit.mem_carrier_iff, ← NodeOrbit.mem_carrier_iff.mp hj₀, nodeOrbitMk_eq_iff]
      exact SameCycle.pow_left SameCycle.rfl, rfl⟩⟩
  refine (Equiv.ofBijective toOrb ⟨fun r₁ r₂ heq ↦ ?_, fun ⟨O, i, hi, j, hj, hO⟩ ↦ ?_⟩).symm
  · obtain ⟨n, hn⟩ : s(i₀, (σ ^ r₂.1) j₀) ∈ sym2EdgeOrbit σ s(i₀, (σ ^ r₁.1) j₀) := by
      have hset := congrArg Subtype.val heq
      change sym2EdgeOrbit σ s(i₀, (σ ^ r₁.1) j₀) = sym2EdgeOrbit σ s(i₀, (σ ^ r₂.1) j₀) at hset
      rw [hset]; exact mem_sym2EdgeOrbit_self σ _
    change s((σ ^ n) i₀, (σ ^ n) ((σ ^ r₁.1) j₀)) = s(i₀, (σ ^ r₂.1) j₀) at hn
    rw [Sym2.eq_iff] at hn
    rcases hn with ⟨hi, hj⟩ | ⟨hi, _⟩
    · have hmd : (m : ℤ) ∣ n := hm_i ▸ (zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i₀ n).mp hi
      rw [zpow_add_nat_apply, ← zpow_natCast, zpow_apply_eq_zpow_apply_iff, hℓ_j] at hj
      have hdiff : (Nat.gcd ℓ m : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) := by
        have := dvd_sub (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ℓ m)) hj)
          (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ℓ m)) hmd)
        rwa [show n + (r₁.1 : ℤ) - (r₂.1 : ℤ) - n = (r₁.1 : ℤ) - (r₂.1 : ℤ) by ring] at this
      exact Fin.ext (by
        have h1 := r₁.2; have h2 := r₂.2
        have h0 := int_eq_zero_of_dvd_of_lt (by omega) hdiff (by omega) (by omega); omega)
    · exact (hnsame ((show σ.SameCycle i₀ ((σ ^ r₂.1) j₀) from ⟨n, hi⟩).trans
        (SameCycle.pow_left SameCycle.rfl))).elim
  · subst hO
    obtain ⟨a, ha⟩ := nodeOrbitMk_eq_iff.mp
      ((NodeOrbit.mem_carrier_iff.mp hi₀).trans (NodeOrbit.mem_carrier_iff.mp hi).symm)
    obtain ⟨b, hb⟩ := nodeOrbitMk_eq_iff.mp
      ((NodeOrbit.mem_carrier_iff.mp hj₀).trans (NodeOrbit.mem_carrier_iff.mp hj).symm)
    set g := Nat.gcd ℓ m; set r_z := (b - a) % (g : ℤ); set q := (b - a) / (g : ℤ)
    have hr_nn : 0 ≤ r_z := Int.emod_nonneg (b - a) (by omega)
    refine ⟨⟨r_z.toNat, by have := Int.emod_lt_of_pos (b - a) (show (0 : ℤ) < g by omega); omega⟩,
      Subtype.ext ?_⟩
    have hbez : (g : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ m + (m : ℤ) * Nat.gcdB ℓ m := by
      simpa [g] using Nat.gcd_eq_gcd_ab ℓ m
    have hq : r_z + (g : ℤ) * q = b - a := Int.emod_add_mul_ediv (b - a) (g : ℤ)
    set n : ℤ := -a - q * (m : ℤ) * Nat.gcdB ℓ m
    refine sym2EdgeOrbit_eq_of_mem ⟨n, ?_⟩
    change s((σ ^ n) i, (σ ^ n) j) = s(i₀, (σ ^ r_z.toNat) j₀)
    rw [← ha, ← hb]; congr 1
    · rw [← Perm.mul_apply, ← zpow_add, zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd, hm_i]
      exact ⟨-q * Nat.gcdB ℓ m, by ring⟩
    · rw [← Perm.mul_apply, ← zpow_add, ← zpow_natCast, Int.toNat_of_nonneg hr_nn,
        zpow_apply_eq_zpow_apply_iff, hℓ_j]
      exact ⟨q * Nat.gcdA ℓ m, by
        rw [show n + b - r_z = (b - a - r_z) - q * (m : ℤ) * Nat.gcdB ℓ m by simp only [n]; ring,
          show b - a - r_z = (g : ℤ) * q by linarith, hbez]; ring⟩

/-- Bijection between Type-M edge orbits connecting `u ≠ v` in `S_m` and `Fin m`. -/
noncomputable def matchingOrbitEquiv (σ : Equiv.Perm V) {m : ℕ}
    (u v : nodeOrbitLayer σ m) (huv : u ≠ v) :
    {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} ≃
      Fin m :=
  (distinctOrbitEquiv σ u v (fun h ↦ huv (Subtype.ext h))).trans (finCongr (Nat.gcd_self m))

/-- Bijection between Type-B bridge edge orbits connecting `u ∈ S_m` and `v ∈ S_ℓ` (`ℓ < m`) and
`Fin (Nat.gcd ℓ m)`. -/
noncomputable def bridgeOrbitEquiv (σ : Equiv.Perm V) {ℓ m : ℕ} (hlt : ℓ < m)
    (u : nodeOrbitLayer σ m) (v : nodeOrbitLayer σ ℓ) :
    {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, O = sym2EdgeOrbit σ s(i, j)} ≃
      Fin (Nat.gcd ℓ m) :=
  distinctOrbitEquiv σ u v (fun h ↦ by have := congrArg NodeOrbit.len h; omega)

/-- Bijection between Type-C (cycle) edge orbits within `u ∈ S_m` and `Fin ((m - 1) / 2)`. -/
noncomputable def cycleOrbitEquiv (σ : Equiv.Perm V) {m : ℕ} (u : nodeOrbitLayer σ m) :
    {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ u.1.carrier,
      i ≠ j ∧ ¬ (Even m ∧ (σ ^ (m / 2)) i = j) ∧ O = sym2EdgeOrbit σ s(i, j)} ≃
      Fin ((m - 1) / 2) := by
  let i₀ := u.1.carrier_nonempty.some; have hi₀ := u.1.carrier_nonempty.some_mem
  have hm : (nodeOrbit σ i₀).ncard = m := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi₀, u.2]
  have hm_pos : 0 < m := hm ▸ ncard_nodeOrbit_pos σ i₀
  let toOrb : Fin ((m - 1) / 2) →
      {O : Set (Sym2 V) // ∃ i ∈ u.1.carrier, ∃ j ∈ u.1.carrier,
        i ≠ j ∧ ¬ (Even m ∧ (σ ^ (m / 2)) i = j) ∧ O = sym2EdgeOrbit σ s(i, j)} := fun r ↦
    ⟨sym2EdgeOrbit σ s(i₀, (σ ^ (r.1 + 1)) i₀), ⟨i₀, hi₀, (σ ^ (r.1 + 1)) i₀,
      by rw [NodeOrbit.mem_carrier_iff, ← NodeOrbit.mem_carrier_iff.mp hi₀, nodeOrbitMk_eq_iff]
         exact SameCycle.pow_left SameCycle.rfl,
      fun heq ↦ by
        have hd := (zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i₀ (r.1 + 1 : ℕ)).mp
          (by rw [zpow_natCast]; exact heq.symm)
        rw [hm] at hd
        have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd); have := r.2; omega,
      fun ⟨⟨k, hk⟩, hsp⟩ ↦ by
        have hiff := (zpow_apply_eq_zpow_apply_iff σ i₀ (m / 2 : ℕ) (r.1 + 1 : ℕ)).mp
          (by rw [zpow_natCast, zpow_natCast]; exact hsp)
        rw [hm] at hiff; have hr := r.2
        have h0 := int_eq_zero_of_dvd_of_lt (by omega) hiff (by omega) (by omega)
        rw [show m / 2 = k by omega] at h0; omega, rfl⟩⟩
  refine (Equiv.ofBijective toOrb
    ⟨fun r₁ r₂ heq ↦ ?_, fun ⟨O, i, hi, j, hj, hne, hnsplit, hO⟩ ↦ ?_⟩).symm
  · obtain ⟨n, hn⟩ :
        s(i₀, (σ ^ (r₂.1 + 1)) i₀) ∈ sym2EdgeOrbit σ s(i₀, (σ ^ (r₁.1 + 1)) i₀) := by
      have hset := congrArg Subtype.val heq
      change sym2EdgeOrbit σ s(i₀, (σ ^ (r₁.1 + 1)) i₀) =
        sym2EdgeOrbit σ s(i₀, (σ ^ (r₂.1 + 1)) i₀) at hset
      rw [hset]; exact mem_sym2EdgeOrbit_self σ _
    change s((σ ^ n) i₀, (σ ^ n) ((σ ^ (r₁.1 + 1)) i₀)) = s(i₀, (σ ^ (r₂.1 + 1)) i₀) at hn
    rw [Sym2.eq_iff] at hn; have h1 := r₁.2; have h2 := r₂.2
    rcases hn with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hmd : (m : ℤ) ∣ n := hm ▸ (zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i₀ n).mp hi
      rw [zpow_add_nat_apply, ← zpow_natCast, zpow_apply_eq_zpow_apply_iff, hm] at hj
      have hdiff : (m : ℤ) ∣ (((r₁.1 + 1 : ℕ) : ℤ) - ((r₂.1 + 1 : ℕ) : ℤ)) := by
        have := dvd_sub hj hmd
        rwa [show n + ((r₁.1 + 1 : ℕ) : ℤ) - ((r₂.1 + 1 : ℕ) : ℤ) - n =
          ((r₁.1 + 1 : ℕ) : ℤ) - ((r₂.1 + 1 : ℕ) : ℤ) by ring] at this
      exact Fin.ext (by
        have h0 := int_eq_zero_of_dvd_of_lt (by omega) hdiff (by omega) (by omega); omega)
    · rw [← zpow_natCast, zpow_apply_eq_zpow_apply_iff, hm] at hi
      rw [zpow_add_nat_apply, zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd, hm] at hj
      have hsum : (m : ℤ) ∣ (((r₁.1 + 1 : ℕ) : ℤ) + ((r₂.1 + 1 : ℕ) : ℤ)) := by
        have := dvd_sub hj hi
        rwa [show n + ((r₁.1 + 1 : ℕ) : ℤ) - (n - ((r₂.1 + 1 : ℕ) : ℤ)) =
          ((r₁.1 + 1 : ℕ) : ℤ) + ((r₂.1 + 1 : ℕ) : ℤ) by ring] at this
      have h0 := int_eq_zero_of_dvd_of_lt (by omega) hsum (by omega) (by omega); omega
  · subst hO
    obtain ⟨a, ha⟩ := nodeOrbitMk_eq_iff.mp
      ((NodeOrbit.mem_carrier_iff.mp hi₀).trans (NodeOrbit.mem_carrier_iff.mp hi).symm)
    obtain ⟨d_z, hd_z⟩ := nodeOrbitMk_eq_iff.mp
      ((NodeOrbit.mem_carrier_iff.mp hi).trans (NodeOrbit.mem_carrier_iff.mp hj).symm)
    set d := (d_z % (m : ℤ)).toNat
    have hd_nn : 0 ≤ d_z % (m : ℤ) := Int.emod_nonneg d_z (by omega)
    have hd_lt : d < m := by have := Int.emod_lt_of_pos d_z (show (0 : ℤ) < m by omega); omega
    have hdj : (σ ^ d) i = j := by
      have hm_i : (nodeOrbit σ i).ncard = m := by
        rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi, u.2]
      rw [← zpow_natCast, Int.toNat_of_nonneg hd_nn, ← hm_i, zpow_mod_nodeOrbit_apply, hd_z]
    have hd_pos : 0 < d := by
      by_contra h0; rw [show d = 0 by omega, pow_zero, Perm.one_apply] at hdj; exact hne hdj
    have hd_ne_half : 2 * d ≠ m := fun h2d ↦
      hnsplit ⟨⟨d, by omega⟩, by rw [show m / 2 = d by omega]; exact hdj⟩
    by_cases hle : d ≤ (m - 1) / 2
    · refine ⟨⟨d - 1, by omega⟩, Subtype.ext ?_⟩
      change sym2EdgeOrbit σ s(i₀, (σ ^ (d - 1 + 1)) i₀) = sym2EdgeOrbit σ s(i, j)
      rw [Nat.sub_add_cancel hd_pos]
      refine (sym2EdgeOrbit_eq_of_mem ⟨a, ?_⟩).symm
      change s((σ ^ a) i₀, (σ ^ a) ((σ ^ d) i₀)) = s(i, j)
      rw [ha, ← hdj, ← ha]; congr 1
      rw [← zpow_natCast, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
    · refine ⟨⟨m - d - 1, by omega⟩, Subtype.ext ?_⟩
      change sym2EdgeOrbit σ s(i₀, (σ ^ (m - d - 1 + 1)) i₀) = sym2EdgeOrbit σ s(i, j)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m - d)]
      refine (sym2EdgeOrbit_eq_of_mem ⟨a + (d : ℤ), ?_⟩).symm
      change s((σ ^ (a + (d : ℤ))) i₀, (σ ^ (a + (d : ℤ))) ((σ ^ (m - d)) i₀)) = s(i, j)
      rw [Sym2.eq_swap, ← hdj, ← ha, zpow_add_nat_apply, ← zpow_natCast, ← Perm.mul_apply,
        ← zpow_add, add_comm (d : ℤ) a]
      congr 1
      rw [zpow_apply_eq_zpow_apply_iff, hm]; exact ⟨1, by omega⟩

end ClassificationAndBijections

/-! ### 3. Bridges to `Models` (`nodeOrbitCount`, `edgeOrbit`) and `Equiv.Perm.cycleCount` -/

section BridgesToModels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence between `nodeOrbitLayer σ m` and the `m`-element cycle-orbit finsets of `σ`. -/
noncomputable def nodeOrbitLayerEquiv (σ : Equiv.Perm V) (m : ℕ) :
    nodeOrbitLayer σ m ≃ {c : Finset V // c ∈ (Finset.univ.image σ.cycleOrbit).filter
      (fun c ↦ #c = m)} := by
  let toFin : NodeOrbit σ → Finset V :=
    Quotient.lift σ.cycleOrbit (fun _ _ h ↦ σ.cycleOrbit_eq_iff_sameCycle.mpr h)
  have hlen : ∀ u : NodeOrbit σ, #(toFin u) = u.len :=
    Quotient.ind fun x ↦ by
      change #(σ.cycleOrbit x) = (nodeOrbitMk σ x).len
      rw [NodeOrbit.len_mk, ncard_nodeOrbit_eq_cycleLength, card_cycleOrbit]
  have hinj : Function.Injective toFin :=
    Quotient.ind₂ fun x y h ↦
      nodeOrbitMk_eq_iff.mpr (σ.cycleOrbit_eq_iff_sameCycle.mp h)
  refine Equiv.ofBijective
    (fun u ↦ ⟨toFin u.1, Finset.mem_filter.mpr ⟨Quotient.inductionOn u.1 fun x ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ x), (hlen u.1).trans u.2⟩⟩)
    ⟨fun u₁ u₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨hc_img, hc_card⟩ := Finset.mem_filter.mp hc
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc_img
  exact ⟨⟨nodeOrbitMk σ x, (hlen (nodeOrbitMk σ x)).symm.trans hc_card⟩, rfl⟩

/-- `Nat.card (nodeOrbitLayer σ m)` equals `nodeOrbitCount σ m` for every `m : ℕ`. -/
theorem natCard_nodeOrbitLayer_eq_nodeOrbitCount (σ : Equiv.Perm V) (m : ℕ) :
    Nat.card (nodeOrbitLayer σ m) = nodeOrbitCount σ m := by
  rw [Nat.card_congr (nodeOrbitLayerEquiv σ m), Nat.card_eq_fintype_card, Fintype.card_coe,
    nodeOrbitCount_def]

/-- `layerCard σ m` agrees with `nodeOrbitCount σ m` for every `m : ℕ`. -/
theorem layerCard_eq_nodeOrbitCount (σ : Equiv.Perm V) (m : ℕ) :
    layerCard σ m = nodeOrbitCount σ m := by
  rw [layerCard_def, ← Nat.card_coe_set_eq]
  exact natCard_nodeOrbitLayer_eq_nodeOrbitCount σ m

/-- `nodeOrbitCount σ m` equals `Equiv.Perm.cycleCount σ m` for every `m : ℕ`. -/
theorem nodeOrbitCount_eq_cycleCount (σ : Equiv.Perm V) (m : ℕ) :
    nodeOrbitCount σ m = σ.cycleCount m := by
  have h0 := σ.fullCycleType_eq_map_card_filter σ.cycleOrbit
    (fun x y ↦ σ.cycleOrbit_eq_iff_sameCycle.symm)
  have hfull : σ.fullCycleType = (Finset.univ.image σ.cycleOrbit).val.map Finset.card := by
    rw [h0]
    have himg : @Finset.image V (Finset V) (Classical.decEq _) σ.cycleOrbit Finset.univ =
        Finset.univ.image σ.cycleOrbit := by ext c; simp
    rw [himg]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hc)
    congr 1; ext x
    simp [cycleOrbit_eq_iff_sameCycle, sameCycle_comm]
  rw [σ.cycleCount_eq_count_parts_partition, ← σ.fullCycleType_def, hfull, Multiset.count_map,
    nodeOrbitCount_def, Finset.card_filter, Finset.sum_boole]
  change (Multiset.filter (fun c ↦ #c = m) (Finset.univ.image σ.cycleOrbit).val).card =
    (Multiset.filter (fun c ↦ m = #c) (Finset.univ.image σ.cycleOrbit).val).card
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- `Nat.card (nodeOrbitLayer σ m)` equals `σ.cycleCount m` for every `m : ℕ`. -/
theorem natCard_nodeOrbitLayer_eq_cycleCount (σ : Equiv.Perm V) (m : ℕ) :
    Nat.card (nodeOrbitLayer σ m) = σ.cycleCount m :=
  (natCard_nodeOrbitLayer_eq_nodeOrbitCount σ m).trans (nodeOrbitCount_eq_cycleCount σ m)

private lemma graphEdgePerm_zpow_val {α : Type*} (σ : Equiv.Perm α) (n : ℤ) (e : OffDiagSym2 α) :
    (((graphEdgePerm σ) ^ n) e : Sym2 α) = e.1.map (σ ^ n) := by
  let hom : Equiv.Perm α →* Equiv.Perm (OffDiagSym2 α) :=
    MonoidHom.mk' graphEdgePerm graphEdgePerm_mul
  change ((hom σ ^ n) e : Sym2 α) = e.1.map (σ ^ n)
  rw [← map_zpow]; rfl

/-- Underlying `Sym2 V` set of `edgeOrbit σ e` equals `sym2EdgeOrbit σ e.1`. -/
theorem coe_map_edgeOrbit (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    (((edgeOrbit σ e).map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Sym2 V)) : Set (Sym2 V)) =
      sym2EdgeOrbit σ e.1 := by
  ext z
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
    mem_edgeOrbit_iff, SameCycle, mem_sym2EdgeOrbit_iff]
  constructor
  · rintro ⟨e', ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (graphEdgePerm_zpow_val σ n e).symm⟩
  · rintro ⟨n, rfl⟩
    have hnd : ¬ (e.1.map (σ ^ n)).IsDiag := by
      rw [Sym2.isDiag_map (σ ^ n).injective]; exact e.2
    refine ⟨((graphEdgePerm σ) ^ n) e, ⟨n, rfl⟩, graphEdgePerm_zpow_val σ n e⟩

/-- `ncard` of `sym2EdgeOrbit σ e.1` agrees with `#(edgeOrbit σ e)`. -/
theorem ncard_sym2EdgeOrbit_coe (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    (sym2EdgeOrbit σ e.1).ncard = #(edgeOrbit σ e) := by
  rw [← coe_map_edgeOrbit σ e, Set.ncard_coe_finset, Finset.card_map]

/-- Finset `𝒪_k` of short edge orbits in `allEdgeOrbits σ` (`main.tex` eq. (4765)). -/
noncomputable def shortEdgeOrbitFinset (σ : Equiv.Perm V) (k : ℕ) :
    Finset (Finset (OffDiagSym2 V)) :=
  {O ∈ allEdgeOrbits σ | #O ≤ k ∧ ∀ e ∈ O, ∀ v ∈ e.1, σ.cycleLength v ≤ k}

/-- Definitional unfolding of `shortEdgeOrbitFinset`. -/
theorem shortEdgeOrbitFinset_def (σ : Equiv.Perm V) (k : ℕ) :
    shortEdgeOrbitFinset σ k =
      {O ∈ allEdgeOrbits σ | #O ≤ k ∧ ∀ e ∈ O, ∀ v ∈ e.1, σ.cycleLength v ≤ k} := by
  rfl

@[simp, grind =]
theorem mem_shortEdgeOrbitFinset_iff {σ : Equiv.Perm V} {k : ℕ} {O : Finset (OffDiagSym2 V)} :
    O ∈ shortEdgeOrbitFinset σ k ↔
      O ∈ allEdgeOrbits σ ∧ #O ≤ k ∧ ∀ e ∈ O, ∀ v ∈ e.1, σ.cycleLength v ≤ k := by
  rw [shortEdgeOrbitFinset_def, Finset.mem_filter]

/-- An orbit `O ∈ allEdgeOrbits σ` maps into `shortEdgeOrbits σ k` iff
`O ∈ shortEdgeOrbitFinset σ k`. -/
theorem coe_map_mem_shortEdgeOrbits_iff {σ : Equiv.Perm V} {k : ℕ}
    {O : Finset (OffDiagSym2 V)} (hO : O ∈ allEdgeOrbits σ) :
    (((O.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Sym2 V)) : Set (Sym2 V)) ∈
        shortEdgeOrbits σ k) ↔
      O ∈ shortEdgeOrbitFinset σ k := by
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  rw [coe_map_edgeOrbit, mem_shortEdgeOrbitFinset_iff, mem_shortEdgeOrbits_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, hEq, hi, hj, hcard⟩
    refine ⟨hO, (ncard_sym2EdgeOrbit_coe σ e₀).symm.trans_le hcard, fun e he v hv ↦ ?_⟩
    have he_mem : e.1 ∈ sym2EdgeOrbit σ s(i, j) := by
      rw [← hEq, ← coe_map_edgeOrbit]
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨n, hn⟩ := he_mem
    change s((σ ^ n) i, (σ ^ n) j) = e.1 at hn
    rw [← hn, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · have hs : σ.SameCycle i ((σ ^ n) i) := ⟨n, rfl⟩
      rwa [← hs.cycleLength_eq, ← ncard_nodeOrbit_eq_cycleLength]
    · have hs : σ.SameCycle j ((σ ^ n) j) := ⟨n, rfl⟩
      rwa [← hs.cycleLength_eq, ← ncard_nodeOrbit_eq_cycleLength]
  · rintro ⟨-, hcard, hv_le⟩
    rcases e₀ with ⟨z, hz⟩
    induction z using Sym2.ind with | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hz
    have he₀_mem : (⟨s(i, j), hz⟩ : OffDiagSym2 V) ∈ edgeOrbit σ ⟨s(i, j), hz⟩ :=
      self_mem_edgeOrbit σ _
    refine ⟨i, j, hij, rfl, ?_, ?_, (ncard_sym2EdgeOrbit_coe σ ⟨s(i, j), hz⟩).trans_le hcard⟩
    · rw [ncard_nodeOrbit_eq_cycleLength]
      exact hv_le _ he₀_mem i (Sym2.mem_mk_left i j)
    · rw [ncard_nodeOrbit_eq_cycleLength]
      exact hv_le _ he₀_mem j (Sym2.mem_mk_right i j)

/-- **Long-orbit lower bound (`main.tex` line 9882)**: every edge orbit `O ∈ allEdgeOrbits σ`
outside `shortEdgeOrbitFinset σ k` satisfies `k < 2 * #O` (equivalently `#O ≥ ⌈(k + 1) / 2⌉`). -/
theorem lt_two_mul_card_of_notMem_shortEdgeOrbitFinset {σ : Equiv.Perm V} {k : ℕ}
    {O : Finset (OffDiagSym2 V)} (hO : O ∈ allEdgeOrbits σ)
    (hnot : O ∉ shortEdgeOrbitFinset σ k) : k < 2 * #O := by
  rw [mem_shortEdgeOrbitFinset_iff] at hnot
  by_cases hk : k < #O
  · omega
  · have hv_gt : ∃ e ∈ O, ∃ v ∈ e.1, k < σ.cycleLength v := by
      by_contra! hle
      exact hnot ⟨hO, le_of_not_gt hk, hle⟩
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨e, he, v, hv, hkv⟩ := hv_gt
    rw [← ncard_sym2EdgeOrbit_coe σ e₀]
    have he_sym : e.1 ∈ sym2EdgeOrbit σ e₀.1 := by
      rw [← coe_map_edgeOrbit]
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, he, rfl⟩)
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hz
    rw [← sym2EdgeOrbit_eq_of_mem he_sym]
    rw [Sym2.mem_iff] at hv
    have hmax : k < max (nodeOrbit σ i).ncard (nodeOrbit σ j).ncard := by
      rw [ncard_nodeOrbit_eq_cycleLength, ncard_nodeOrbit_eq_cycleLength]
      rcases hv with rfl | rfl
      · exact lt_max_of_lt_left hkv
      · exact lt_max_of_lt_right hkv
    by_cases hsame : σ.SameCycle i j
    · have hlen_eq : (nodeOrbit σ j).ncard = (nodeOrbit σ i).ncard := by
        rw [nodeOrbit_eq_iff_sameCycle.mpr hsame]
      rw [hlen_eq, max_self] at hmax
      by_cases hsp : Even (nodeOrbit σ i).ncard ∧ (σ ^ ((nodeOrbit σ i).ncard / 2)) i = j
      · rw [ncard_sym2EdgeOrbit_of_sameCycle_split σ hsp.1 hsp.2]
        obtain ⟨r, hr⟩ := hsp.1; omega
      · rw [ncard_sym2EdgeOrbit_of_sameCycle_cycle σ hsame hij hsp]; omega
    · rw [ncard_sym2EdgeOrbit_of_not_sameCycle σ hsame]
      have hi_pos := ncard_nodeOrbit_pos σ i
      have hj_pos := ncard_nodeOrbit_pos σ j
      have hlcm_pos := Nat.lcm_pos hi_pos hj_pos
      have h1 := Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_left (nodeOrbit σ i).ncard _)
      have h2 := Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right _ (nodeOrbit σ j).ncard)
      have hm_le : max (nodeOrbit σ i).ncard (nodeOrbit σ j).ncard ≤
          Nat.lcm (nodeOrbit σ i).ncard (nodeOrbit σ j).ncard := max_le h1 h2
      omega

end BridgesToModels

/-! ### 4. Exact Enumeration of Rooted Simple Forests (`eq:rooted-forest`) -/

section RootedForests

theorem ncard_biUnion_finset_eq {α β : Type*} [Finite β] (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) : (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hd : Disjoint (f a) (⋃ b ∈ t, f b) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ hat (h ▸ hb))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat,
      Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

theorem ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (Set.ncard_union_le (f a) _).trans (Nat.add_le_add_left ih _)

/-- A simple graph `F` on `U` is a rooted forest with root set `R` if `F` is acyclic and every
connected component of `F` contains a unique root in `R`. -/
def IsRootedForest {U : Type*} (F : SimpleGraph U) (R : Finset U) : Prop :=
  F.IsAcyclic ∧ ∀ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard = 1

/-- Definitional unfolding of `IsRootedForest`. -/
theorem isRootedForest_def {U : Type*} (F : SimpleGraph U) (R : Finset U) :
    IsRootedForest F R =
      (F.IsAcyclic ∧ ∀ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard = 1) := by
  rfl

@[simp, grind =]
theorem isRootedForest_iff {U : Type*} {F : SimpleGraph U} {R : Finset U} :
    IsRootedForest F R ↔
      F.IsAcyclic ∧ ∀ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard = 1 := by
  rw [isRootedForest_def]

/-- Canonical bijection between roots `r : R` and connected components of `F`. -/
noncomputable def IsRootedForest.rootsEquivConnectedComponent {U : Type*}
    {F : SimpleGraph U} {R : Finset U} (hFR : IsRootedForest F R) :
    R ≃ F.ConnectedComponent := by
  refine Equiv.ofBijective (fun r ↦ F.connectedComponentMk r.1) ⟨fun r₁ r₂ hEq ↦ ?_, fun C ↦ ?_⟩
  · set C := F.connectedComponentMk r₁.1
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hFR.2 C)
    have hr₁ : r₁.1 ∈ C.supp ∩ (R : Set U) := ⟨rfl, r₁.2⟩
    have hr₂ : r₂.1 ∈ C.supp ∩ (R : Set U) := ⟨hEq.symm, r₂.2⟩
    rw [hx, Set.mem_singleton_iff] at hr₁ hr₂
    exact Subtype.ext (hr₁.trans hr₂.symm)
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hFR.2 C)
    have hmem : x ∈ C.supp ∩ (R : Set U) := hx ▸ Set.mem_singleton x
    exact ⟨⟨x, hmem.2⟩, hmem.1⟩

theorem IsRootedForest.edgeSet_ncard_add_card_roots {U : Type*} [Finite U]
    {F : SimpleGraph U} {R : Finset U} (hFR : IsRootedForest F R) :
    F.edgeSet.ncard + R.card = Nat.card U := by
  have h1 := hFR.1.ncard_edgeSet_add_card_connectedComponent
  have h2 : R.card = Nat.card F.ConnectedComponent := by
    rw [← Nat.card_eq_finsetCard, Nat.card_congr hFR.rootsEquivConnectedComponent]
  omega

theorem IsRootedForest.edgeSet_ncard_le_sub_one {U : Type*} [Fintype U]
    (hU : 1 ≤ Fintype.card U) {F : SimpleGraph U} {R : Finset U} (hFR : IsRootedForest F R) :
    F.edgeSet.ncard ≤ Fintype.card U - 1 := by
  have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀⟩ := hne
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hFR.2 (F.connectedComponentMk u₀))
  have hxR : x ∈ R := (hx ▸ Set.mem_singleton x).2
  have hRpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨x, hxR⟩
  have hsum := hFR.edgeSet_ncard_add_card_roots
  rw [Nat.card_eq_fintype_card] at hsum
  omega

private def toOptionGraph {U : Type*} (F : SimpleGraph U) (R : Finset U) :
    SimpleGraph (Option U) where
  Adj x y := match x, y with
    | some u, some v => F.Adj u v
    | none, some u => u ∈ R
    | some u, none => u ∈ R
    | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact F.loopless.irrefl u h⟩

private lemma ncard_neighborSet_none_toOptionGraph {U : Type*}
    (F : SimpleGraph U) (R : Finset U) :
    ((toOptionGraph F R).neighborSet none).ncard = R.card := by
  have hset : (toOptionGraph F R).neighborSet none = Option.some '' (R : Set U) := by
    ext x; cases x <;> simp [toOptionGraph, SimpleGraph.mem_neighborSet]
  rw [hset, Set.ncard_image_of_injective _ (Option.some_injective U), Set.ncard_coe_finset]

private lemma ncard_edgeSet_toOptionGraph {U : Type*} [Finite U]
    (F : SimpleGraph U) (R : Finset U) :
    (toOptionGraph F R).edgeSet.ncard = F.edgeSet.ncard + R.card := by
  set E₁ : Set (Sym2 (Option U)) := (Sym2.map Option.some) '' F.edgeSet
  set E₂ : Set (Sym2 (Option U)) := (fun u : U ↦ s(none, some u)) '' (R : Set U)
  have hEq : (toOptionGraph F R).edgeSet = E₁ ∪ E₂ := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      cases x <;> cases y
      · simp only [SimpleGraph.mem_edgeSet, toOptionGraph, Set.mem_union, Set.mem_image, E₁, E₂]
        refine ⟨False.elim, ?_⟩
        rintro (⟨e, -, he⟩ | ⟨u, -, he⟩)
        · induction e using Sym2.ind with | _ a b => simp at he
        · simp at he
      · simp only [SimpleGraph.mem_edgeSet, toOptionGraph, Set.mem_union, Set.mem_image, E₁, E₂]
        refine ⟨fun h ↦ Or.inr ⟨_, h, rfl⟩, ?_⟩
        rintro (⟨e, -, he⟩ | ⟨u, hu, he⟩)
        · induction e using Sym2.ind with | _ a b => simp at he
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨-, h⟩ | ⟨h, -⟩
          · exact Option.some_injective U h ▸ hu
          · cases h
      · simp only [SimpleGraph.mem_edgeSet, toOptionGraph, Set.mem_union, Set.mem_image, E₁, E₂]
        refine ⟨fun h ↦ Or.inr ⟨_, h, Sym2.eq_swap⟩, ?_⟩
        rintro (⟨e, -, he⟩ | ⟨u, hu, he⟩)
        · induction e using Sym2.ind with | _ a b => simp at he
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨h, -⟩ | ⟨-, h⟩
          · cases h
          · exact Option.some_injective U h ▸ hu
      · simp only [SimpleGraph.mem_edgeSet, toOptionGraph, Set.mem_union, Set.mem_image, E₁, E₂]
        refine ⟨fun h ↦ Or.inl ⟨s(_, _), h, rfl⟩, ?_⟩
        rintro (⟨e, he, heq⟩ | ⟨u, -, he⟩)
        · have heq' : e.map Option.some = (s(_, _)).map Option.some := heq
          change s(_, _) ∈ F.edgeSet
          rwa [← Sym2.map.injective (Option.some_injective U) heq']
        · simp at he
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨e, -, rfl⟩ := hz₁
    obtain ⟨u, -, he⟩ := hz₂
    induction e using Sym2.ind with | _ a b => simp at he
  have h1 : E₁.ncard = F.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective U))
  have h2 : E₂.ncard = R.card := by
    rw [Set.ncard_image_of_injective _ (fun u₁ u₂ h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, hs⟩ | ⟨hs, -⟩
      · exact Option.some_injective U hs
      · cases hs), Set.ncard_coe_finset]
  rw [hEq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h1, h2]

private lemma reachable_some_of_walk_none {U : Type*}
    {T : SimpleGraph (Option U)} {x y : Option U} (p : T.Walk x y) :
    ∀ u : U, x = some u → y = none →
      ∃ r : U, T.Adj none (some r) ∧ (T.comap Option.some).Reachable u r := by
  induction p with
  | nil => intro u hx hy; cases hx.symm.trans hy
  | @cons a b c hadj q ih =>
    intro u hx hy
    subst hx
    cases b with
    | none => exact ⟨u, hadj.symm, SimpleGraph.Reachable.refl u⟩
    | some w =>
      obtain ⟨r, hr_adj, hwr⟩ := ih w rfl hy
      have huw : (T.comap Option.some).Adj u w := hadj
      exact ⟨r, hr_adj, huw.reachable.trans hwr⟩

/-- Bijection between `a`-edge rooted simple forests on `U` (`1 ≤ Fintype.card U`,
`a ≤ Fintype.card U - 1`) and labeled trees on `Option U` whose virtual root `none` has degree
`Fintype.card U - a`. -/
noncomputable def rootedForestOptionEquiv {U : Type*} [Fintype U]
    (hU : 1 ≤ Fintype.card U) {a : ℕ} (ha : a ≤ Fintype.card U - 1) :
    {FR : SimpleGraph U × Finset U // IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a} ≃
      {T : SimpleGraph (Option U) //
        T.IsTree ∧ (T.neighborSet none).ncard = Fintype.card U - a} := by
  have toTree : ∀ FR : {FR : SimpleGraph U × Finset U //
      IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a},
      (toOptionGraph FR.1.1 FR.1.2).IsTree ∧
        ((toOptionGraph FR.1.1 FR.1.2).neighborSet none).ncard = Fintype.card U - a := by
    rintro ⟨⟨F, R⟩, hFR, ha_eq⟩
    dsimp only at hFR ha_eq ⊢
    have hsum := hFR.edgeSet_ncard_add_card_roots
    rw [Nat.card_eq_fintype_card, ha_eq] at hsum
    have hRcard : R.card = Fintype.card U - a := by omega
    have hconn : (toOptionGraph F R).Connected := by
      refine ⟨fun x y ↦ ?_⟩
      suffices hall : ∀ z : Option U, (toOptionGraph F R).Reachable none z from
        (hall x).symm.trans (hall y)
      rintro (_ | u)
      · exact SimpleGraph.Reachable.refl none
      · obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp (hFR.2 (F.connectedComponentMk u))
        have hmem : r ∈ (F.connectedComponentMk u).supp ∩ (R : Set U) :=
          hr ▸ Set.mem_singleton r
        have hru : F.Reachable r u := ConnectedComponent.exact hmem.1
        let hom : F →g toOptionGraph F R := ⟨Option.some, fun {_ _} h ↦ h⟩
        have hnone_r : (toOptionGraph F R).Adj none (some r) := hmem.2
        exact hnone_r.reachable.trans (hru.map hom)
    have hcard : Nat.card (toOptionGraph F R).edgeSet + 1 = Nat.card (Option U) := by
      rw [Nat.card_coe_set_eq, ncard_edgeSet_toOptionGraph, ha_eq, hRcard,
        Nat.card_eq_fintype_card, Fintype.card_option]
      omega
    exact ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩,
      (ncard_neighborSet_none_toOptionGraph F R).trans hRcard⟩
  let fromGraph : SimpleGraph (Option U) → SimpleGraph U × Finset U := fun T ↦
    (T.comap Option.some, (Set.toFinite {u : U | T.Adj none (some u)}).toFinset)
  have hrt : ∀ T : SimpleGraph (Option U), toOptionGraph (fromGraph T).1 (fromGraph T).2 = T := by
    intro T; ext x y
    cases x <;> cases y
    · simp [toOptionGraph]
    · simp [toOptionGraph, fromGraph]
    · simp [toOptionGraph, fromGraph, SimpleGraph.adj_comm]
    · simp [toOptionGraph, fromGraph]
  have hlt : ∀ F R, fromGraph (toOptionGraph F R) = (F, R) := fun F R ↦
    Prod.ext (by ext x y; rfl) (by ext u; simp [fromGraph, toOptionGraph])
  have fromTree : ∀ T : {T : SimpleGraph (Option U) //
      T.IsTree ∧ (T.neighborSet none).ncard = Fintype.card U - a},
      IsRootedForest (fromGraph T.1).1 (fromGraph T.1).2 ∧
        (fromGraph T.1).1.edgeSet.ncard = a := by
    rintro ⟨T, hT, hdeg⟩
    set F := (fromGraph T).1
    set R := (fromGraph T).2
    have hT_eq : toOptionGraph F R = T := hrt T
    have hRcard : R.card = Fintype.card U - a := by
      rw [← ncard_neighborSet_none_toOptionGraph F R, hT_eq, hdeg]
    have hT_edges : T.edgeSet.ncard = Fintype.card U := by
      have hc := hT.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_option] at hc
      omega
    have hFR_sum : F.edgeSet.ncard + R.card = Fintype.card U := by
      rw [← ncard_edgeSet_toOptionGraph F R, hT_eq, hT_edges]
    have ha_F : F.edgeSet.ncard = a := by omega
    let someEmb : U ↪ Option U := ⟨Option.some, Option.some_injective U⟩
    have hacyc : F.IsAcyclic := hT.isAcyclic.of_comap someEmb
    have hge1 : ∀ C : F.ConnectedComponent, 1 ≤ (C.supp ∩ (R : Set U)).ncard := fun C ↦ by
      obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
      obtain ⟨p⟩ := hT.connected (some u₀) none
      obtain ⟨r, hr_adj, hu₀r⟩ := reachable_some_of_walk_none p u₀ rfl rfl
      have hrC : r ∈ C.supp := (ConnectedComponent.sound hu₀r).symm.trans hu₀
      have hrR : r ∈ (R : Set U) := Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hr_adj)
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hrC, hrR⟩
    have hpart : R.card = ∑ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard := by
      classical
      have hunion : (R : Set U) = ⋃ C ∈ (Finset.univ : Finset F.ConnectedComponent),
          (C.supp ∩ (R : Set U)) := by
        ext u; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
        exact ⟨fun hu ↦ ⟨F.connectedComponentMk u, trivial, rfl, hu⟩,
          fun ⟨_, _, _, hu⟩ ↦ hu⟩
      have hpw :
          (((Finset.univ : Finset F.ConnectedComponent) :
              Set F.ConnectedComponent)).PairwiseDisjoint
            (fun C : F.ConnectedComponent ↦ C.supp ∩ (R : Set U)) :=
        fun C₁ _ C₂ _ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.1.symm.trans hu₂.1)
      calc R.card = (R : Set U).ncard := (Set.ncard_coe_finset R).symm
        _ = (⋃ C ∈ (Finset.univ : Finset F.ConnectedComponent),
              (C.supp ∩ (R : Set U))).ncard := congrArg Set.ncard hunion
        _ = ∑ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard :=
            ncard_biUnion_finset_eq _ _ hpw
    have hCC : Nat.card F.ConnectedComponent = R.card := by
      have hc := hacyc.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_eq_fintype_card (α := U)] at hc
      omega
    have hall1 : ∀ C : F.ConnectedComponent, (C.supp ∩ (R : Set U)).ncard = 1 := by
      classical
      have hsum_eq : ∑ C ∈ (Finset.univ : Finset F.ConnectedComponent), 1 =
          ∑ C ∈ (Finset.univ : Finset F.ConnectedComponent), (C.supp ∩ (R : Set U)).ncard := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          ← Nat.card_eq_fintype_card, hCC, hpart]
      intro C
      exact
        ((Finset.sum_eq_sum_iff_of_le fun C' _ ↦ hge1 C').mp hsum_eq C (Finset.mem_univ C)).symm
    exact ⟨⟨hacyc, hall1⟩, ha_F⟩
  exact
    { toFun := fun FR ↦ ⟨toOptionGraph FR.1.1 FR.1.2, toTree FR⟩
      invFun := fun T ↦ ⟨fromGraph T.1, fromTree T⟩
      left_inv := fun ⟨⟨F, R⟩, _⟩ ↦ Subtype.ext (hlt F R)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (hrt T) }

private lemma multinomial_option_eq {U : Type*} [Fintype U] (b : ℕ) (f : U → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Option U)) (Option.elim' b f) =
      (b + ∑ u : U, f u).choose b * Nat.multinomial (Finset.univ : Finset U) f := by
  classical
  let emb : U ↪ Option U := ⟨Option.some, Option.some_injective U⟩
  have huniv : (Finset.univ : Finset (Option U)) = insert none (Finset.univ.map emb) := by
    ext x; cases x <;> simp [emb]
  have hnot : none ∉ Finset.univ.map emb := by simp [emb]
  have hpos : 0 < ∏ u : U, (f u)! :=
    Finset.prod_pos fun u _ ↦ Nat.factorial_pos (f u)
  have hmap : Nat.multinomial (Finset.univ.map emb) (Option.elim' b f) =
      Nat.multinomial (Finset.univ : Finset U) f := by
    apply Nat.mul_left_cancel hpos
    have hs1 := Nat.multinomial_spec (Finset.univ.map emb) (Option.elim' b f)
    have hs2 := Nat.multinomial_spec (Finset.univ : Finset U) f
    rw [Finset.prod_map, Finset.sum_map] at hs1
    exact hs1.trans hs2.symm
  rw [huniv, Nat.multinomial_insert hnot, Finset.sum_map, hmap]
  rfl

/-- **Equation `eq:rooted-forest`**: on a finite type `U` with `1 ≤ Fintype.card U`, the number of
rooted simple forests `(F, R)` with `a` edges equals `(Fintype.card U - 1).choose a * n ^ a`. -/
theorem natCard_rootedForest {U : Type*} [Fintype U] (hU : 1 ≤ Fintype.card U) (a : ℕ) :
    Nat.card {FR : SimpleGraph U × Finset U //
      IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a} =
      (Fintype.card U - 1).choose a * (Fintype.card U) ^ a := by
  classical
  set n := Fintype.card U
  by_cases ha : a ≤ n - 1
  · rw [Nat.card_congr (rootedForestOptionEquiv hU ha)]
    have hOpt : 2 ≤ Fintype.card (Option U) := by rw [Fintype.card_option]; omega
    have hNontriv : Nontrivial (Option U) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let degSeq : {T : SimpleGraph (Option U) // T.IsTree ∧ (T.neighborSet none).ncard = n - a} →
        {f : U → ℕ // f ∈ Finset.piAntidiag (Finset.univ : Finset U) a} :=
      fun T ↦ ⟨fun u ↦ (T.1.neighborSet (some u)).ncard - 1, by
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun u _ ↦ Finset.mem_univ u⟩
        have hsum := T.2.1.sum_ncard_neighborSet_sub_one
        rw [Fintype.sum_option, T.2.2, Fintype.card_option] at hsum
        omega⟩
    have hpart : Nat.card {T : SimpleGraph (Option U) //
        T.IsTree ∧ (T.neighborSet none).ncard = n - a} =
        ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset U) a).attach,
          Nat.card {T // degSeq T = f} := by
      rw [← Finset.univ_eq_attach, ← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv degSeq).symm
    rw [hpart]
    have hfiber : ∀ f : (Finset.piAntidiag (Finset.univ : Finset U) a).attach,
        Nat.card {T : {T : SimpleGraph (Option U) //
            T.IsTree ∧ (T.neighborSet none).ncard = n - a} // degSeq T = f.1} =
        (n - 1).choose a * Nat.multinomial Finset.univ f.1.1 := by
      rintro ⟨⟨f, hf⟩, -⟩
      have hf_sum : ∑ u : U, f u = a := (Finset.mem_piAntidiag.mp hf).1
      let g : Option U → ℕ := Option.elim' (n - 1 - a) f
      have hg_sum : ∑ x : Option U, g x = Fintype.card (Option U) - 2 := by
        rw [Fintype.sum_option, Fintype.card_option]
        dsimp [g]; rw [hf_sum]; omega
      have hequiv : {T : {T : SimpleGraph (Option U) //
            T.IsTree ∧ (T.neighborSet none).ncard = n - a} // degSeq T = ⟨f, hf⟩} ≃
          {T : SimpleGraph (Option U) //
            T.IsTree ∧ ∀ x : Option U, (T.neighborSet x).ncard = g x + 1} :=
        { toFun := fun ⟨⟨T, hT, hnone⟩, hdeg⟩ ↦ ⟨T, hT, fun x ↦ by
            cases x with
            | none => dsimp [g]; omega
            | some u =>
              have hu_eq : (T.neighborSet (some u)).ncard - 1 = f u :=
                congrFun (congrArg Subtype.val hdeg) u
              have hpos := hT.pos_ncard_neighborSet (some u)
              dsimp [g]; omega⟩
          invFun := fun ⟨T, hT, hall⟩ ↦ ⟨⟨T, hT, by have := hall none; dsimp [g] at this; omega⟩,
            Subtype.ext (funext fun u ↦ by
              have := hall (some u); dsimp [g, degSeq] at this ⊢; omega)⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl }
      rw [Nat.card_congr hequiv, SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ hOpt g,
        ite_eq_left_iff.mpr fun h ↦ (h hg_sum).elim]
      dsimp [g]
      rw [multinomial_option_eq, hf_sum, show n - 1 - a + a = n - 1 by omega,
        Nat.choose_symm ha]
    have hsum_att : ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset U) a).attach,
        Nat.card {T // degSeq T = f} =
        ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset U) a,
          (n - 1).choose a * Nat.multinomial Finset.univ f := by
      rw [← Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset U) a)
        (fun f ↦ (n - 1).choose a * Nat.multinomial Finset.univ f)]
      exact Finset.sum_congr rfl fun f hf ↦ hfiber ⟨f, hf⟩
    rw [hsum_att, ← Finset.mul_sum]
    congr 1
    have hmp := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset U) (fun _ ↦ (1 : ℕ)) a
    simpa using hmp.symm
  · have hchoose : (n - 1).choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, zero_mul]
    have hempty : IsEmpty {FR : SimpleGraph U × Finset U //
        IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a} :=
      ⟨fun ⟨⟨F, R⟩, hFR, ha_eq⟩ ↦ by
        have := hFR.edgeSet_ncard_le_sub_one hU; omega⟩
    exact Nat.card_of_isEmpty

/-- Upper bound valid for all finite types `U` (including `Fintype.card U = 0`) and all `a : ℕ`:
at most `(Fintype.card U).choose a * (Fintype.card U) ^ a` rooted simple forests have `a` edges. -/
theorem natCard_rootedForest_le {U : Type*} [Fintype U] (a : ℕ) :
    Nat.card {FR : SimpleGraph U × Finset U //
      IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a} ≤
      (Fintype.card U).choose a * (Fintype.card U) ^ a := by
  by_cases hU : 1 ≤ Fintype.card U
  · rw [natCard_rootedForest hU a]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose a (by omega))
  · have h0 : Fintype.card U = 0 := by omega
    have hEmpU : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rw [h0, Nat.choose_zero_right, pow_zero, mul_one]
      have hSub : Subsingleton {FR : SimpleGraph U × Finset U //
          IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = 0} :=
        ⟨fun ⟨⟨F₁, R₁⟩, _⟩ ⟨⟨F₂, R₂⟩, _⟩ ↦ Subtype.ext <| Prod.ext
          (by ext u; exact isEmptyElim u) (by ext u; exact isEmptyElim u)⟩
      exact Finite.card_le_one_iff_subsingleton.mpr hSub
    · have hEmp : IsEmpty {FR : SimpleGraph U × Finset U //
          IsRootedForest FR.1 FR.2 ∧ FR.1.edgeSet.ncard = a} :=
        ⟨fun ⟨⟨F, _⟩, _, ha_eq⟩ ↦ by
          have : F.edgeSet = ∅ := Set.eq_empty_of_isEmpty _
          rw [this, Set.ncard_empty] at ha_eq; omega⟩
      rw [Nat.card_of_isEmpty]; exact Nat.zero_le _

end RootedForests

end Papers.arxiv_2008_10097
