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

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Pseudoforest
public import Papers.arxiv_2008_10097.OrbitClassification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit Graphs, Backbone Multigraphs, and Plain Component Excess (`lmm:plain`)

This module formalizes Section 5.2 part 1 (`sec:backbone`, Definition `def:backbone`, and Lemma
`lmm:plain`) together with the rooted multigraph pseudoforest carrier and cycle-edge deletion
reduction (`lmm:counting_pseudoforests`, Section 5.4) of *Testing Correlation of Unlabeled Random
Graphs* (Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Excess, bridge non-divisor obstruction, and orbit graphs**: graph excess `excess H`, the
   Type-B bridge non-divisor pseudoforest obstruction `not_isPseudoforest_of_bridge_not_dvd`,
   orbit graph predicate `IsOrbitGraph σ k H`, orbit forests `orbitForests` (`orbitForestFinset`),
   orbit pseudoforests `orbitPseudoforests` (`orbitPseudoforestFinset`), and canonical short-orbit
   union and intersection graphs (`orbitUnionGraph`, `shortOrbitGraphOf`,
   `shortOrbitIntersectionGraph`, `eq:Hk`).
2. **Backbone graph and component invariants (`def:backbone`)**: layer-`m` simple backbone graph
   `backboneSimple σ H m`, giant edges `layerGiantEdges`, splits `layerSplits`, bridges
   `layerBridges` with endpoints `bridgeStart` and `bridgeEnd`, component restrictions
   `compGiantEdges`, `compSplits`, `compBridges`, component predicates `IsPlainComponent`,
   `IsTreeComponent`, `IsUnicyclicComponent`, and component excess `compExcessWith` / `compExcess`.
3. **Operations `(O1)`–`(O2)` and Lemma `lmm:plain`**: master excess inequality
   `two_mul_compExcessWith_ge`, lower bound `compExcess_ge_neg` (`ex(H_C) ≥ -m`), and sharp
   equality characterization `compExcess_eq_neg_iff` (`ex(H_C) = -m` iff `C` is a plain tree
   component).
4. **Rooted multigraph pseudoforest structure (`lmm:counting_pseudoforests`)**: simple support
   graph `suppGraph μ`, component edge count `compMultiEdgeCount μ C`, predicates
   `IsMultiPseudoforest` and `IsRootedMultiPseudoforest`, root-plus-edge conservation
   `IsRootedMultiPseudoforest.card_roots_add_sum_eq`, tree-multiplicity indicator lemma
   `mu_eq_ite_of_sum_eq_induce`, and unicyclic cycle-edge deletion `exists_unicyclic_comp_edge`.

## Main declarations

- `excess`, `not_isPseudoforest_of_bridge_not_dvd`, `IsOrbitGraph`,
  `isOrbitGraph_iff_exists_biUnion`, `orbitForests`, `orbitPseudoforests`,
  `orbitForestFinset`, `orbitPseudoforestFinset`.
- `orbitUnionGraph`, `isOrbitGraph_orbitUnionGraph`, `ncard_edgeSet_orbitUnionGraph`,
  `shortCompleteOrbitsOf`, `shortOrbitGraphOf`, `shortOrbitIntersectionGraph`,
  `isOrbitGraph_shortOrbitIntersectionGraph`.
- `backboneSimple`, `edgeOrbitsOf`, `layerGiantEdges`, `layerSplits`, `layerBridges`,
  `bridgeStart`, `bridgeEnd`, `compGiantEdges`, `compSplits`, `compBridges`.
- `IsPlainComponent`, `IsTreeComponent`, `IsUnicyclicComponent`, `compExcessWith`, `compExcess`,
  `two_mul_compExcessWith_ge`, `compExcess_ge_neg`, `compExcess_eq_neg_iff`.
- `suppGraph`, `compMultiEdgeCount`, `IsMultiPseudoforest`, `IsRootedMultiPseudoforest`,
  `IsMultiPseudoforest.suppGraph_isPseudoforest`,
  `IsRootedMultiPseudoforest.card_roots_add_sum_eq`, `mu_eq_ite_of_sum_eq_induce`,
  `exists_unicyclic_comp_edge`.

## Source correspondence

Source file: `main.tex`:
- , , :
  `IsOrbitGraph`, `orbitForests`, `orbitPseudoforests`, `orbitUnionGraph`,
  `shortOrbitIntersectionGraph`, `backboneSimple`, `layerGiantEdges`, `layerSplits`,
  `layerBridges`, `IsPlainComponent`, `IsTreeComponent`, `IsUnicyclicComponent`, `compExcess`.
- : `two_mul_compExcessWith_ge`, `compExcess_ge_neg`, `compExcess_eq_neg_iff`.
-  (lines 7298–7326): `suppGraph`, `compMultiEdgeCount`,
  `IsMultiPseudoforest`, `IsRootedMultiPseudoforest`, `exists_unicyclic_comp_edge`.
-/

public section

open Equiv Equiv.Perm SimpleGraph
open scoped Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Excess, Orbit Graphs, and Bridge Non-Divisor Obstruction -/

section OrbitGraphAndBridge

variable {V : Type*}

theorem ncard_edgeSet_induce_eq (H : SimpleGraph V) (S : Finset V) :
    (H.induce (S : Set V)).edgeSet.ncard = {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S}.ncard :=
  Set.ncard_congr (fun e _ ↦ e.map Subtype.val)
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨he, fun z hz ↦ ?_⟩
        change z ∈ s(x.1, y.1) at hz
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> [exact x.2; exact y.2])
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨s(⟨x, he.2 x (Sym2.mem_mk_left x y)⟩, ⟨y, he.2 y (Sym2.mem_mk_right x y)⟩),
          he.1, rfl⟩)

theorem ncard_edgeSet_induce_lt_of_isAcyclic {H : SimpleGraph V} (hH : H.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) : (H.induce (S : Set V)).edgeSet.ncard < S.card := by
  have hid := (hH.induce (S : Set V)).ncard_edgeSet_add_card_connectedComponent
  obtain ⟨v₀, hv₀⟩ := hS
  have : Nonempty (H.induce (S : Set V)).ConnectedComponent :=
    ⟨(H.induce (S : Set V)).connectedComponentMk ⟨v₀, hv₀⟩⟩
  have hpos : 0 < Nat.card (H.induce (S : Set V)).ConnectedComponent := Nat.card_pos
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hid; omega

/-- Excess `|E(H)| - |V(H)|` of a simple graph `H`. -/
@[expose] noncomputable def excess (H : SimpleGraph V) : ℤ :=
  (H.edgeSet.ncard : ℤ) - (Nat.card V : ℤ)

/-- Definitional unfolding of `excess`. -/
theorem excess_def (H : SimpleGraph V) :
    excess H = (H.edgeSet.ncard : ℤ) - (Nat.card V : ℤ) := rfl

/-- **Type-B bridge non-divisor obstruction (Property P2 / T2)**: if `H` contains a bridge orbit
between distinct node orbits of lengths `ℓ < m` with `¬ ℓ ∣ m`, then `H` is not a pseudoforest. -/
theorem not_isPseudoforest_of_bridge_not_dvd [Finite V] {σ : Equiv.Perm V} {H : SimpleGraph V}
    {i j : V} (hnsame : ¬ σ.SameCycle i j)
    (hlt : (nodeOrbit σ i).ncard < (nodeOrbit σ j).ncard)
    (hndvd : ¬ (nodeOrbit σ i).ncard ∣ (nodeOrbit σ j).ncard)
    (hsub : sym2EdgeOrbit σ s(i, j) ⊆ H.edgeSet) : ¬ H.HasPseudoforestDensity := by
  have _ := Fintype.ofFinite V
  classical
  intro hpf
  set ℓ := (nodeOrbit σ i).ncard with hℓ_def
  set m := (nodeOrbit σ j).ncard with hm_def
  set g := Nat.gcd ℓ m
  have hℓ_pos : 0 < ℓ := ncard_nodeOrbit_pos σ i
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hℓ_pos
  set b := ℓ / g; set a := m / g
  have hbg : b * g = ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left ℓ m)
  have hag : a * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right ℓ m)
  have hb_ge : 2 ≤ b := by
    by_contra hlt2
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hℓ_pos (Nat.gcd_dvd_left ℓ m)) hg_pos
    exact hndvd ((by rw [← hbg, show b = 1 by omega, one_mul] : g = ℓ) ▸ Nat.gcd_dvd_right ℓ m)
  have ha_ge : 3 ≤ a := by
    have hba : b < a := Nat.lt_of_mul_lt_mul_right (by rw [hbg, hag]; exact hlt)
    omega
  let f₁ : Fin b → V := fun k ↦ (σ ^ (k.1 * g)) i
  let f₂ : Fin a → V := fun r ↦ (σ ^ (r.1 * g)) j
  have hf_inj : ∀ {v : V} {c : ℕ} (hcg : c * g = (nodeOrbit σ v).ncard),
      Function.Injective (fun k : Fin c ↦ (σ ^ (k.1 * g)) v) := by
    intro v c hcg k₁ k₂ heq
    have hd := (zpow_apply_eq_zpow_apply_iff σ v ((k₁.1 * g : ℕ) : ℤ) ((k₂.1 * g : ℕ) : ℤ)).mp
      (by rw [zpow_natCast, zpow_natCast]; exact heq)
    have h1 : k₁.1 * g < (nodeOrbit σ v).ncard := hcg ▸ Nat.mul_lt_mul_of_pos_right k₁.2 hg_pos
    have h2 : k₂.1 * g < (nodeOrbit σ v).ncard := hcg ▸ Nat.mul_lt_mul_of_pos_right k₂.2 hg_pos
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hg_pos
      (by have := int_eq_zero_of_dvd_of_lt (by omega) hd (by omega) (by omega); omega))
  have hf₁_inj := hf_inj hbg; have hf₂_inj := hf_inj hag
  let S₁ := Finset.univ.image f₁; let S₂ := Finset.univ.image f₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
    exact hnsame ((SameCycle.pow_right SameCycle.rfl).trans
      ((by rw [← hr]; exact SameCycle.pow_right SameCycle.rfl : σ.SameCycle j (f₁ k)).symm))
  let S := S₁ ∪ S₂
  have hScard : S.card = b + a := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁_inj,
      Finset.card_image_of_injective _ hf₂_inj, Finset.card_fin, Finset.card_fin]
  have hbez : (g : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ m + (m : ℤ) * Nat.gcdB ℓ m := Nat.gcd_eq_gcd_ab ℓ m
  have hadj : ∀ (k : Fin b) (r : Fin a), s(f₁ k, f₂ r) ∈ H.edgeSet := fun k r ↦ hsub <| by
    set t : ℤ := ((k.1 * g : ℕ) : ℤ) + ((r.1 : ℤ) - (k.1 : ℤ)) * (ℓ : ℤ) * Nat.gcdA ℓ m
    refine ⟨t, ?_⟩
    change s((σ ^ t) i, (σ ^ t) j) = s((σ ^ (k.1 * g)) i, (σ ^ (r.1 * g)) j)
    congr 1
    · rw [← zpow_natCast, zpow_apply_eq_zpow_apply_iff, ← hℓ_def]
      exact ⟨((r.1 : ℤ) - (k.1 : ℤ)) * Nat.gcdA ℓ m, by simp only [t]; ring⟩
    · rw [← zpow_natCast, zpow_apply_eq_zpow_apply_iff, ← hm_def]
      refine ⟨-((r.1 : ℤ) - (k.1 : ℤ)) * Nat.gcdB ℓ m, ?_⟩
      have hc1 : ((k.1 * g : ℕ) : ℤ) = (k.1 : ℤ) * (g : ℤ) := by push_cast; ring
      have hc2 : ((r.1 * g : ℕ) : ℤ) = (r.1 : ℤ) * (g : ℤ) := by push_cast; ring
      rw [show t - ((r.1 * g : ℕ) : ℤ) =
        ((r.1 : ℤ) - (k.1 : ℤ)) * ((ℓ : ℤ) * Nat.gcdA ℓ m - (g : ℤ))
        by simp only [t]; rw [hc1, hc2]; ring, hbez]; ring
  let toE : Fin b × Fin a → Sym2 V := fun p ↦ s(f₁ p.1, f₂ p.2)
  have htoE_inj : Function.Injective toE := fun p₁ p₂ heq ↦ by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (hf₁_inj h1) (hf₂_inj h2)
    · exact (Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem f₁ (Finset.mem_univ p₁.1))
        (h1 ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ p₂.2))).elim
  have hEsub : Set.range toE ⊆ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S} := by
    rintro _ ⟨⟨k, r⟩, rfl⟩; refine ⟨hadj k r, fun x hx ↦ ?_⟩
    rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl
    · exact Finset.mem_union_left S₂ (Finset.mem_image_of_mem f₁ (Finset.mem_univ k))
    · exact Finset.mem_union_right S₁ (Finset.mem_image_of_mem f₂ (Finset.mem_univ r))
  have hle := hpf S
  rw [ncard_edgeSet_induce_eq H S, hScard] at hle
  have hcard : b * a ≤ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S}.ncard := by
    calc b * a = Nat.card (Fin b × Fin a) := by simp
      _ = (Set.range toE).ncard := (Set.ncard_range_of_injective htoE_inj).symm
      _ ≤ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S}.ncard :=
          Set.ncard_le_ncard hEsub (Set.toFinite _)
  have h1 : 2 * a ≤ b * a := Nat.mul_le_mul_right a hb_ge
  have h2 : 3 * b ≤ b * a := by rw [mul_comm b a]; exact Nat.mul_le_mul_right b ha_ge
  omega

/-- `k`-orbit graph predicate under `σ : Equiv.Perm V`. -/
@[expose] def IsOrbitGraph [Finite V] (σ : Equiv.Perm V) (k : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, sym2EdgeOrbit σ e ⊆ H.edgeSet ∧ sym2EdgeOrbit σ e ∈ shortEdgeOrbits σ k

/-- Definitional unfolding of `IsOrbitGraph`. -/
theorem isOrbitGraph_def [Finite V] (σ : Equiv.Perm V) (k : ℕ) (H : SimpleGraph V) :
    IsOrbitGraph σ k H =
      ∀ e ∈ H.edgeSet, sym2EdgeOrbit σ e ⊆ H.edgeSet ∧ sym2EdgeOrbit σ e ∈ shortEdgeOrbits σ k :=
  rfl

@[simp, grind =]
theorem isOrbitGraph_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V} :
    IsOrbitGraph σ k H ↔
      ∀ e ∈ H.edgeSet, sym2EdgeOrbit σ e ⊆ H.edgeSet ∧ sym2EdgeOrbit σ e ∈ shortEdgeOrbits σ k :=
  Iff.rfl

theorem isOrbitGraph_bot [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    IsOrbitGraph σ k (⊥ : SimpleGraph V) := fun _ he ↦ by simp at he

/-- Orbit graphs are unions of short edge orbits in `shortEdgeOrbits σ k`. -/
theorem isOrbitGraph_iff_exists_biUnion [Finite V] {σ : Equiv.Perm V} {k : ℕ}
    {H : SimpleGraph V} :
    IsOrbitGraph σ k H ↔
      ∃ 𝒥 : Set (Set (Sym2 V)), 𝒥 ⊆ shortEdgeOrbits σ k ∧ H.edgeSet = ⋃ O ∈ 𝒥, O := by
  constructor
  · intro hH
    refine ⟨{O | O ∈ shortEdgeOrbits σ k ∧ O ⊆ H.edgeSet}, fun _ h ↦ h.1, ?_⟩
    ext e; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun he ↦ ⟨sym2EdgeOrbit σ e, ⟨(hH e he).2, (hH e he).1⟩, mem_sym2EdgeOrbit_self σ e⟩,
      fun ⟨_, ⟨_, hsub⟩, he⟩ ↦ hsub he⟩
  · rintro ⟨𝒥, h𝒥, hEq⟩ e he
    rw [hEq] at he
    obtain ⟨O, hO𝒥, heO⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨i, j, _, rfl, _, _, _⟩ := h𝒥 hO𝒥
    rw [sym2EdgeOrbit_eq_of_mem heO]
    exact ⟨fun _ he' ↦ hEq ▸ Set.mem_iUnion₂.mpr ⟨_, hO𝒥, he'⟩, h𝒥 hO𝒥⟩

/-- Set `ℱ_k` of orbit forests under `σ`. -/
@[expose] def orbitForests [Finite V] (σ : Equiv.Perm V) (k : ℕ) : Set (SimpleGraph V) :=
  {H | IsOrbitGraph σ k H ∧ H.IsAcyclic}

/-- Definitional unfolding of `orbitForests`. -/
theorem orbitForests_def [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    orbitForests σ k = {H | IsOrbitGraph σ k H ∧ H.IsAcyclic} := rfl

@[simp, grind =]
theorem mem_orbitForests_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V} :
    H ∈ orbitForests σ k ↔ IsOrbitGraph σ k H ∧ H.IsAcyclic := Iff.rfl

/-- Set `ℋ_k` of orbit pseudoforests under `σ`. -/
@[expose] def orbitPseudoforests [Finite V] (σ : Equiv.Perm V) (k : ℕ) : Set (SimpleGraph V) :=
  {H | IsOrbitGraph σ k H ∧ H.HasPseudoforestDensity}

/-- Definitional unfolding of `orbitPseudoforests`. -/
theorem orbitPseudoforests_def [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    orbitPseudoforests σ k = {H | IsOrbitGraph σ k H ∧ H.HasPseudoforestDensity} := rfl

@[simp, grind =]
theorem mem_orbitPseudoforests_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V} :
    H ∈ orbitPseudoforests σ k ↔ IsOrbitGraph σ k H ∧ H.HasPseudoforestDensity := Iff.rfl

/-- Finite set `ℱ_k` of orbit forests on a finite vertex type. -/
noncomputable def orbitForestFinset [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    Finset (SimpleGraph V) := (Set.toFinite (orbitForests σ k)).toFinset

@[simp, grind =]
theorem mem_orbitForestFinset_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ}
    {H : SimpleGraph V} : H ∈ orbitForestFinset σ k ↔ H ∈ orbitForests σ k :=
  Set.Finite.mem_toFinset _

/-- Finite set `ℋ_k` of orbit pseudoforests on a finite vertex type. -/
noncomputable def orbitPseudoforestFinset [Finite V] (σ : Equiv.Perm V) (k : ℕ) :
    Finset (SimpleGraph V) := (Set.toFinite (orbitPseudoforests σ k)).toFinset

@[simp, grind =]
theorem mem_orbitPseudoforestFinset_iff [Finite V] {σ : Equiv.Perm V} {k : ℕ}
    {H : SimpleGraph V} : H ∈ orbitPseudoforestFinset σ k ↔ H ∈ orbitPseudoforests σ k :=
  Set.Finite.mem_toFinset _

end OrbitGraphAndBridge

/-! ### 1b. Canonical Short-Orbit Union and Intersection Graphs (`eq:Hk`) -/

section ShortOrbitIntersection

variable {V : Type*}

/-- Simple graph on `V` whose edge set is the union of `{e.1 | e ∈ O}` over `O ∈ 𝒥`. -/
def orbitUnionGraph (𝒥 : Finset (Finset (OffDiagSym2 V))) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {z : Sym2 V | ∃ O ∈ 𝒥, ∃ e ∈ O, e.1 = z}

/-- Definitional unfolding of `orbitUnionGraph`. -/
theorem orbitUnionGraph_def (𝒥 : Finset (Finset (OffDiagSym2 V))) :
    orbitUnionGraph 𝒥 = SimpleGraph.fromEdgeSet {z : Sym2 V | ∃ O ∈ 𝒥, ∃ e ∈ O, e.1 = z} := by
  rfl

@[simp]
theorem edgeSet_orbitUnionGraph (𝒥 : Finset (Finset (OffDiagSym2 V))) :
    (orbitUnionGraph 𝒥).edgeSet = {z : Sym2 V | ∃ O ∈ 𝒥, ∃ e ∈ O, e.1 = z} := by
  ext z
  induction z using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, orbitUnionGraph_def, SimpleGraph.fromEdgeSet_adj,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro ⟨O, hO, e, he, heq⟩
    have huv : u ≠ v := by
      have hnd := e.2
      rwa [heq, Sym2.mk_isDiag_iff] at hnd
    exact ⟨⟨O, hO, e, he, heq⟩, huv⟩

theorem orbitUnionGraph_le_iff {𝒥 : Finset (Finset (OffDiagSym2 V))} {G : SimpleGraph V} :
    orbitUnionGraph 𝒥 ≤ G ↔ ∀ O ∈ 𝒥, ∀ e ∈ O, e.1 ∈ G.edgeSet := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_orbitUnionGraph]
  refine ⟨fun h O hO e he ↦ h ⟨O, hO, e, he, rfl⟩, fun h z hz ↦ ?_⟩
  rcases hz with ⟨O, hO, e, he, rfl⟩
  exact h O hO e he

variable [Fintype V] [DecidableEq V]

/-- Any union `orbitUnionGraph 𝒥` over a subset `𝒥 ⊆ shortEdgeOrbitFinset σ k` satisfies
`IsOrbitGraph σ k`. -/
theorem isOrbitGraph_orbitUnionGraph {σ : Equiv.Perm V} {k : ℕ}
    {𝒥 : Finset (Finset (OffDiagSym2 V))} (h𝒥 : 𝒥 ⊆ shortEdgeOrbitFinset σ k) :
    IsOrbitGraph σ k (orbitUnionGraph 𝒥) := by
  rw [isOrbitGraph_iff_exists_biUnion]
  let emb : OffDiagSym2 V ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨{S : Set (Sym2 V) | ∃ O ∈ 𝒥, S = ((O.map emb : Finset (Sym2 V)) : Set (Sym2 V))},
    ?_, ?_⟩
  · rintro S ⟨O, hO, rfl⟩
    have hmem := h𝒥 hO
    exact (coe_map_mem_shortEdgeOrbits_iff (mem_shortEdgeOrbitFinset_iff.mp hmem).1).mpr hmem
  · ext z
    rw [edgeSet_orbitUnionGraph]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.coe_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨O, hO, e, he, rfl⟩
      exact ⟨_, ⟨O, hO, rfl⟩, e, he, rfl⟩
    · rintro ⟨_, ⟨O, hO, rfl⟩, e, he, rfl⟩
      exact ⟨O, hO, e, he, rfl⟩

/-- Exact edge count of `orbitUnionGraph 𝒥` for `𝒥 ⊆ allEdgeOrbits σ`. -/
theorem ncard_edgeSet_orbitUnionGraph {σ : Equiv.Perm V}
    {𝒥 : Finset (Finset (OffDiagSym2 V))} (h𝒥 : 𝒥 ⊆ allEdgeOrbits σ) :
    (orbitUnionGraph 𝒥).edgeSet.ncard = ∑ O ∈ 𝒥, #O := by
  let emb : OffDiagSym2 V ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : (orbitUnionGraph 𝒥).edgeSet =
      ⋃ O ∈ 𝒥, ((O.map emb : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext z; rw [edgeSet_orbitUnionGraph]
    simp [emb]
  have hdisj : (𝒥 : Set (Finset (OffDiagSym2 V))).PairwiseDisjoint
      (fun O ↦ ((O.map emb : Finset (Sym2 V)) : Set (Sym2 V))) := by
    intro O₁ h₁ O₂ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp (h𝒥 (Finset.mem_coe.mp h₁))
    obtain ⟨e₂, -, rfl⟩ := Finset.mem_image.mp (h𝒥 (Finset.mem_coe.mp h₂))
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₁)
    obtain ⟨x₂, hx₂, hval⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₂)
    have hx_eq : x₁ = x₂ := emb.injective hval.symm
    subst hx_eq
    rw [edgeOrbit_eq_iff_sameCycle]
    exact (mem_edgeOrbit_iff.mp hx₁).trans (mem_edgeOrbit_iff.mp hx₂).symm
  rw [heq, ncard_biUnion_finset_eq 𝒥 _ hdisj]
  exact Finset.sum_congr rfl fun O _ ↦ by rw [Set.ncard_coe_finset, Finset.card_map]

/-- Short edge orbits in `shortEdgeOrbitFinset σ k` whose edges all satisfy `P`. -/
noncomputable def shortCompleteOrbitsOf (σ : Equiv.Perm V) (k : ℕ) (P : OffDiagSym2 V → Prop)
    [DecidablePred P] : Finset (Finset (OffDiagSym2 V)) :=
  {O ∈ shortEdgeOrbitFinset σ k | ∀ e ∈ O, P e}

/-- Short-orbit graph `⋃_{O ∈ 𝒥_k} O` determined by an edge predicate `P`. -/
noncomputable def shortOrbitGraphOf (σ : Equiv.Perm V) (k : ℕ) (P : OffDiagSym2 V → Prop)
    [DecidablePred P] : SimpleGraph V :=
  orbitUnionGraph (shortCompleteOrbitsOf σ k P)

/-- `shortOrbitGraphOf σ k P` is always a `k`-orbit graph under `σ`. -/
theorem isOrbitGraph_shortOrbitGraphOf (σ : Equiv.Perm V) (k : ℕ) (P : OffDiagSym2 V → Prop)
    [DecidablePred P] : IsOrbitGraph σ k (shortOrbitGraphOf σ k P) :=
  isOrbitGraph_orbitUnionGraph (Finset.filter_subset _ _)

/-- Canonical short-orbit intersection graph `H_k` (`main.tex` eq. `eq:Hk`) formed by all short
edge orbits `O ∈ shortEdgeOrbitFinset σ k` on which `A e = 1` and `B (graphEdgePerm π e) = 1`. -/
noncomputable def shortOrbitIntersectionGraph {α : Type*} [One α] [DecidableEq α]
    (σ π : Equiv.Perm V) (k : ℕ) (A B : OffDiagSym2 V → α) : SimpleGraph V :=
  shortOrbitGraphOf σ k (fun e ↦ A e = 1 ∧ B (graphEdgePerm π e) = 1)

/-- The canonical short-orbit intersection graph `H_k` satisfies `IsOrbitGraph σ k`. -/
theorem isOrbitGraph_shortOrbitIntersectionGraph {α : Type*} [One α] [DecidableEq α]
    (σ π : Equiv.Perm V) (k : ℕ) (A B : OffDiagSym2 V → α) :
    IsOrbitGraph σ k (shortOrbitIntersectionGraph σ π k A B) :=
  isOrbitGraph_shortOrbitGraphOf σ k _

end ShortOrbitIntersection

/-! ### 2. Backbone Multigraph, Operations `(O1)`–`(O2)`, and Lemma `lmm:plain` -/

section BackboneAndPlain

variable {V : Type*}

/-- Underlying simple graph of the layer-`m` backbone graph `Γ_m` on `nodeOrbitLayer σ m`. -/
def backboneSimple (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    SimpleGraph (nodeOrbitLayer σ m) where
  Adj u v := u ≠ v ∧ ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, sym2EdgeOrbit σ s(i, j) ⊆ H.edgeSet
  symm := ⟨fun _ _ ⟨hne, i, hi, j, hj, hsub⟩ ↦ ⟨hne.symm, j, hj, i, hi, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp, grind =]
theorem backboneSimple_adj (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (u v : nodeOrbitLayer σ m) :
    (backboneSimple σ H m).Adj u v ↔
      u ≠ v ∧ ∃ i ∈ u.1.carrier, ∃ j ∈ v.1.carrier, sym2EdgeOrbit σ s(i, j) ⊆ H.edgeSet :=
  Iff.rfl

variable [Finite V]

/-- All off-diagonal edge orbits `O ⊆ H.edgeSet` of `σ` contained in `H`. -/
noncomputable def edgeOrbitsOf (σ : Equiv.Perm V) (H : SimpleGraph V) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O : Set (Sym2 V) |
    ∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j) ∧ O ⊆ H.edgeSet}).toFinset

@[simp, grind =]
theorem mem_edgeOrbitsOf_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {O : Set (Sym2 V)} :
    O ∈ edgeOrbitsOf σ H ↔
      ∃ i j : V, i ≠ j ∧ O = sym2EdgeOrbit σ s(i, j) ∧ O ⊆ H.edgeSet :=
  Set.Finite.mem_toFinset _

theorem edgeOrbitsOf_pairwiseDisjoint (σ : Equiv.Perm V) (H : SimpleGraph V) :
    (edgeOrbitsOf σ H : Set (Set (Sym2 V))).PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦ by
  obtain ⟨_, _, _, rfl, _⟩ := mem_edgeOrbitsOf_iff.mp h₁
  obtain ⟨_, _, _, rfl, _⟩ := mem_edgeOrbitsOf_iff.mp h₂
  exact disjoint_sym2EdgeOrbit_of_ne hne

theorem ncard_edgeSet_eq_sum_edgeOrbitsOf {σ : Equiv.Perm V} {k : ℕ} {H : SimpleGraph V}
    (hH : IsOrbitGraph σ k H) : H.edgeSet.ncard = ∑ O ∈ edgeOrbitsOf σ H, O.ncard := by
  have hunion : H.edgeSet = ⋃ O ∈ edgeOrbitsOf σ H, O := by
    ext e; simp only [Set.mem_iUnion, mem_edgeOrbitsOf_iff]
    exact ⟨fun he ↦ by
        induction e using Sym2.ind with
        | _ i j =>
          exact ⟨sym2EdgeOrbit σ s(i, j), ⟨i, j, H.ne_of_adj he, rfl, (hH _ he).1⟩,
            mem_sym2EdgeOrbit_self σ _⟩,
      fun ⟨_, ⟨_, _, _, _, hsub⟩, heO⟩ ↦ hsub heO⟩
  rw [hunion]
  exact ncard_biUnion_finset_eq (edgeOrbitsOf σ H) (fun O ↦ O) (edgeOrbitsOf_pairwiseDisjoint σ H)

/-- Giant edges of `Γ_m` (Type-M matchings and Type-C self-loops in `H` within layer `S_m`). -/
noncomputable def layerGiantEdges (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | O ∈ edgeOrbitsOf σ H ∧
    (∀ e ∈ O, ∀ u ∈ edgeNodeOrbits σ e, u.len = m) ∧ O.ncard = m}).toFinset

@[simp]
theorem mem_layerGiantEdges_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} :
    O ∈ layerGiantEdges σ H m ↔
      O ∈ edgeOrbitsOf σ H ∧ (∀ e ∈ O, ∀ u ∈ edgeNodeOrbits σ e, u.len = m) ∧ O.ncard = m :=
  Set.Finite.mem_toFinset _

/-- Shaded giant nodes in `Γ_m`: `u ∈ S_m` (`Even m`) whose split orbit lies in `H`. -/
noncomputable def layerSplits (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Finset (nodeOrbitLayer σ m) :=
  (Set.toFinite {u : nodeOrbitLayer σ m | Even m ∧ splitOrbit σ u ⊆ H.edgeSet}).toFinset

@[simp]
theorem mem_layerSplits_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {u : nodeOrbitLayer σ m} :
    u ∈ layerSplits σ H m ↔ Even m ∧ splitOrbit σ u ⊆ H.edgeSet :=
  Set.Finite.mem_toFinset _

/-- Set `ℰ(m)` of all Type-B bridges in `H` between `S_m` and `⋃_{ℓ < m} S_ℓ`. -/
noncomputable def layerBridges (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ) :
    Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | O ∈ edgeOrbitsOf σ H ∧
    ∃ (u : nodeOrbitLayer σ m) (v : NodeOrbit σ), v.len < m ∧
      ∃ i ∈ u.1.carrier, ∃ j ∈ v.carrier, O = sym2EdgeOrbit σ s(i, j)}).toFinset

@[simp]
theorem mem_layerBridges_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} :
    O ∈ layerBridges σ H m ↔
      O ∈ edgeOrbitsOf σ H ∧ ∃ (u : nodeOrbitLayer σ m) (v : NodeOrbit σ), v.len < m ∧
        ∃ i ∈ u.1.carrier, ∃ j ∈ v.carrier, O = sym2EdgeOrbit σ s(i, j) :=
  Set.Finite.mem_toFinset _

private lemma mem_layerBridges_endpoints_unique {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) :
    ∃! p : nodeOrbitLayer σ m × NodeOrbit σ,
      p.2.len < m ∧ ∃ i ∈ p.1.1.carrier, ∃ j ∈ p.2.carrier, O = sym2EdgeOrbit σ s(i, j) := by
  obtain ⟨_, u, v, hlt, i, hi, j, hj, rfl⟩ := mem_layerBridges_iff.mp hO
  refine ⟨⟨u, v⟩, ⟨hlt, i, hi, j, hj, rfl⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hlt', i', hi', j', hj', heq⟩
  have hno := edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (heq ▸ mem_sym2EdgeOrbit_self σ s(i', j'))
  change s(nodeOrbitMk σ i', nodeOrbitMk σ j') = s(nodeOrbitMk σ i, nodeOrbitMk σ j) at hno
  rw [NodeOrbit.mem_carrier_iff.mp hi', NodeOrbit.mem_carrier_iff.mp hj',
    NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj, Sym2.eq_iff] at hno
  rcases hno with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Subtype.ext h1) h2
  · exfalso; have := congrArg NodeOrbit.len h1; rw [u'.2] at this; omega

/-- Starting giant node `u ∈ S_m` of a bridge `O ∈ ℰ(m)`. -/
noncomputable def bridgeStart {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) : nodeOrbitLayer σ m :=
  (mem_layerBridges_endpoints_unique hO).choose.1

/-- Ending giant node `v` (length `< m`) of a bridge `O ∈ ℰ(m)`. -/
noncomputable def bridgeEnd {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) : NodeOrbit σ :=
  (mem_layerBridges_endpoints_unique hO).choose.2

theorem bridge_spec {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) :
    (bridgeEnd hO).len < m ∧
      ∃ i ∈ (bridgeStart hO).1.carrier, ∃ j ∈ (bridgeEnd hO).carrier,
        O = sym2EdgeOrbit σ s(i, j) :=
  (mem_layerBridges_endpoints_unique hO).choose_spec.1

theorem bridge_endpoints_eq {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m)
    {u : nodeOrbitLayer σ m} {v : NodeOrbit σ} (hlt : v.len < m)
    {i j : V} (hi : i ∈ u.1.carrier) (hj : j ∈ v.carrier) (hEq : O = sym2EdgeOrbit σ s(i, j)) :
    bridgeStart hO = u ∧ bridgeEnd hO = v := by
  have heq := (mem_layerBridges_endpoints_unique hO).choose_spec.2 ⟨u, v⟩
    ⟨hlt, i, hi, j, hj, hEq⟩
  exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

theorem bridge_ncard_eq_lcm {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) :
    O.ncard = Nat.lcm (bridgeEnd hO).len m := by
  obtain ⟨hlt, i, hi, j, hj, rfl⟩ := bridge_spec hO
  have hm : (nodeOrbit σ i).ncard = m := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi, (bridgeStart hO).2]
  have hℓ : (nodeOrbit σ j).ncard = (bridgeEnd hO).len := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj]
  rw [ncard_sym2EdgeOrbit_of_not_sameCycle σ (fun hs ↦ by
    have := congrArg Set.ncard (nodeOrbit_eq_iff_sameCycle.mpr hs); omega), hm, hℓ, Nat.lcm_comm]

/-- Giant edges of `Γ_m` lying in connected component `C`. -/
noncomputable def compGiantEdges (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | O ∈ layerGiantEdges σ H m ∧
    ∃ u ∈ C.supp, ∃ e ∈ O, u.1 ∈ edgeNodeOrbits σ e}).toFinset

@[simp]
theorem mem_compGiantEdges_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {O : Set (Sym2 V)} :
    O ∈ compGiantEdges σ H m C ↔
      O ∈ layerGiantEdges σ H m ∧ ∃ u ∈ C.supp, ∃ e ∈ O, u.1 ∈ edgeNodeOrbits σ e :=
  Set.Finite.mem_toFinset _

/-- Splits in connected component `C` of `Γ_m`. -/
noncomputable def compSplits (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Finset (nodeOrbitLayer σ m) :=
  (Set.toFinite {u | u ∈ layerSplits σ H m ∧ u ∈ C.supp}).toFinset

@[simp]
theorem mem_compSplits_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {u : nodeOrbitLayer σ m} :
    u ∈ compSplits σ H m C ↔ u ∈ layerSplits σ H m ∧ u ∈ C.supp :=
  Set.Finite.mem_toFinset _

/-- Bridges in `ℰ(m)` incident to connected component `C` of `Γ_m`. -/
noncomputable def compBridges (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Finset (Set (Sym2 V)) :=
  (Set.toFinite {O | ∃ hO : O ∈ layerBridges σ H m, bridgeStart hO ∈ C.supp}).toFinset

@[simp]
theorem mem_compBridges_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {O : Set (Sym2 V)} :
    O ∈ compBridges σ H m C ↔ ∃ hO : O ∈ layerBridges σ H m, bridgeStart hO ∈ C.supp :=
  Set.Finite.mem_toFinset _

/-- Plain component of `Γ_m` (no splits, no incident bridges in `ℰ(m)`). -/
@[expose] def IsPlainComponent (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Prop :=
  compSplits σ H m C = ∅ ∧ compBridges σ H m C = ∅

/-- Definitional unfolding of `IsPlainComponent`. -/
theorem isPlainComponent_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) :
    IsPlainComponent σ H m C = (compSplits σ H m C = ∅ ∧ compBridges σ H m C = ∅) := rfl

@[simp, grind =]
theorem isPlainComponent_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} :
    IsPlainComponent σ H m C ↔ compSplits σ H m C = ∅ ∧ compBridges σ H m C = ∅ := Iff.rfl

/-- Tree component of `Γ_m` (`|E(C)| + 1 = |V(C)|`). -/
@[expose] def IsTreeComponent (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Prop :=
  (compGiantEdges σ H m C).card + 1 = C.supp.ncard

/-- Definitional unfolding of `IsTreeComponent`. -/
theorem isTreeComponent_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) :
    IsTreeComponent σ H m C = ((compGiantEdges σ H m C).card + 1 = C.supp.ncard) := rfl

/-- Unicyclic component of `Γ_m` (`|E(C)| = |V(C)|`). -/
@[expose] def IsUnicyclicComponent (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : Prop :=
  (compGiantEdges σ H m C).card = C.supp.ncard

/-- Definitional unfolding of `IsUnicyclicComponent`. -/
theorem isUnicyclicComponent_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) :
    IsUnicyclicComponent σ H m C = ((compGiantEdges σ H m C).card = C.supp.ncard) := rfl

/-- Finset of edge orbits in `H_C` with bridge subset `ℬ`. -/
noncomputable def compOrbitFinset (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) :
    Finset (Set (Sym2 V)) := by
  classical
  exact compGiantEdges σ H m C ∪ (compSplits σ H m C).image (splitOrbit σ) ∪ ℬ

@[simp]
theorem mem_compOrbitFinset_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {ℬ : Finset (Set (Sym2 V))}
    {O : Set (Sym2 V)} :
    O ∈ compOrbitFinset σ H m C ℬ ↔
      O ∈ compGiantEdges σ H m C ∨
        (∃ u ∈ compSplits σ H m C, splitOrbit σ u = O) ∨ O ∈ ℬ := by
  classical
  simp [compOrbitFinset]

/-- Vertex set of `H_C` with bridge subset `ℬ ⊆ compBridges`. -/
noncomputable def compVertsWith (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) : Set V :=
  (⋃ u ∈ (Set.toFinite C.supp).toFinset, u.1.carrier) ∪
    (⋃ O ∈ ℬ.attach, if hO : O.1 ∈ layerBridges σ H m then (bridgeEnd hO).carrier else ∅)

/-- Definitional unfolding of `compVertsWith`. -/
theorem compVertsWith_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) :
    compVertsWith σ H m C ℬ =
      (⋃ u ∈ (Set.toFinite C.supp).toFinset, u.1.carrier) ∪
        (⋃ O ∈ ℬ.attach,
          if hO : O.1 ∈ layerBridges σ H m then (bridgeEnd hO).carrier else ∅) := by rfl

/-- Edge set of `H_C` with bridge subset `ℬ ⊆ compBridges`. -/
noncomputable def compEdgesWith (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) : Set (Sym2 V) :=
  ⋃ O ∈ compOrbitFinset σ H m C ℬ, O

/-- Definitional unfolding of `compEdgesWith`. -/
theorem compEdgesWith_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) :
    compEdgesWith σ H m C ℬ = ⋃ O ∈ compOrbitFinset σ H m C ℬ, O := by rfl

/-- Excess `ex(H_C)` with bridge subset `ℬ`. -/
noncomputable def compExcessWith (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) : ℤ :=
  ((compEdgesWith σ H m C ℬ).ncard : ℤ) - ((compVertsWith σ H m C ℬ).ncard : ℤ)

/-- Definitional unfolding of `compExcessWith`. -/
theorem compExcessWith_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) (ℬ : Finset (Set (Sym2 V))) :
    compExcessWith σ H m C ℬ =
      ((compEdgesWith σ H m C ℬ).ncard : ℤ) - ((compVertsWith σ H m C ℬ).ncard : ℤ) := by rfl

/-- Excess `ex(H_C)` of component `C` in `Γ_m`. -/
@[expose] noncomputable def compExcess (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) : ℤ :=
  compExcessWith σ H m C (compBridges σ H m C)

/-- Definitional unfolding of `compExcess`. -/
theorem compExcess_def (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) :
    compExcess σ H m C = compExcessWith σ H m C (compBridges σ H m C) := rfl

theorem compGiantEdges_card_ge (σ : Equiv.Perm V) (H : SimpleGraph V) (m : ℕ)
    (C : (backboneSimple σ H m).ConnectedComponent) :
    C.supp.ncard ≤ (compGiantEdges σ H m C).card + 1 := by
  have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [← C.ncard_supp, Nat.card_coe_set_eq] at hconn
  have hex : ∀ e : C.toSimpleGraph.edgeSet,
      ∃ O ∈ compGiantEdges σ H m C, ∀ x ∈ O, edgeNodeOrbits σ x = e.1.map (fun u ↦ u.1.1) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, i, hi, j, hj, hsub⟩ := he
      have huv' : u.1 ≠ v.1 := huv; have hi' : i ∈ u.1.1.carrier := hi
      have hj' : j ∈ v.1.1.carrier := hj
      have hns : ¬ σ.SameCycle i j := fun hs ↦ huv' <| Subtype.ext <|
        (NodeOrbit.mem_carrier_iff.mp hi').symm.trans
          ((nodeOrbitMk_eq_iff.mpr hs).trans (NodeOrbit.mem_carrier_iff.mp hj'))
      have hnc : (sym2EdgeOrbit σ s(i, j)).ncard = m := by
        rw [ncard_sym2EdgeOrbit_of_not_sameCycle σ hns,
          show (nodeOrbit σ i).ncard = m by
            rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hi', u.1.2],
          show (nodeOrbit σ j).ncard = m by
            rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp hj', v.1.2], Nat.lcm_self]
      have hno : ∀ x ∈ sym2EdgeOrbit σ s(i, j), edgeNodeOrbits σ x = s(u.1.1, v.1.1) :=
        fun x hx ↦ by
          rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit hx]
          change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = s(u.1.1, v.1.1)
          rw [NodeOrbit.mem_carrier_iff.mp hi', NodeOrbit.mem_carrier_iff.mp hj']
      refine ⟨sym2EdgeOrbit σ s(i, j), mem_compGiantEdges_iff.mpr ⟨mem_layerGiantEdges_iff.mpr
        ⟨mem_edgeOrbitsOf_iff.mpr ⟨i, j, fun h ↦ hns (h ▸ SameCycle.rfl), rfl, hsub⟩,
          fun x hx w hw ↦ ?_, hnc⟩,
        u.1, u.2, s(i, j), mem_sym2EdgeOrbit_self σ _,
        by rw [hno _ (mem_sym2EdgeOrbit_self σ _)]; exact Sym2.mem_mk_left _ _⟩, hno⟩
      rw [hno x hx, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> [exact u.1.2; exact v.1.2]
  let pick : C.toSimpleGraph.edgeSet → Set (Sym2 V) := fun e ↦ (hex e).choose
  have hinj : Function.Injective pick := fun e₁ e₂ heq ↦ Subtype.ext <| by
    obtain ⟨i, j, _, hOeq, _⟩ := mem_edgeOrbitsOf_iff.mp
      (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp (hex e₁).choose_spec.1).1).1
    have hx₁ : s(i, j) ∈ pick e₁ := by
      change s(i, j) ∈ (hex e₁).choose; rw [hOeq]; exact mem_sym2EdgeOrbit_self σ _
    have hx₂ : s(i, j) ∈ pick e₂ := by rw [← heq]; exact hx₁
    exact Sym2.map.injective (fun a b h ↦ Subtype.ext (Subtype.ext h))
      (((hex e₁).choose_spec.2 _ hx₁).symm.trans ((hex e₂).choose_spec.2 _ hx₂))
  have hle : C.toSimpleGraph.edgeSet.ncard ≤ (compGiantEdges σ H m C).card := by
    calc C.toSimpleGraph.edgeSet.ncard = Nat.card C.toSimpleGraph.edgeSet :=
          (Nat.card_coe_set_eq _).symm
      _ = (Set.range pick).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ (compGiantEdges σ H m C : Set (Set (Sym2 V))).ncard :=
          Set.ncard_le_ncard (Set.range_subset_iff.mpr fun e ↦ (hex e).choose_spec.1)
            (Set.toFinite _)
      _ = (compGiantEdges σ H m C).card := Set.ncard_coe_finset _
  omega

theorem compGiantEdges_endpoints_in_comp {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {C : (backboneSimple σ H m).ConnectedComponent} {O : Set (Sym2 V)}
    (hO : O ∈ compGiantEdges σ H m C) {e : Sym2 V} (he : e ∈ O) {x : V} (hx : x ∈ e) :
    ∃ u : nodeOrbitLayer σ m, u ∈ C.supp ∧ x ∈ u.1.carrier := by
  obtain ⟨hOG, u₀, hu₀C, e₀, he₀O, hu₀_mem⟩ := mem_compGiantEdges_iff.mp hO
  obtain ⟨hOof, hOlen, _⟩ := mem_layerGiantEdges_iff.mp hOG
  obtain ⟨_, _, _, rfl, hOsub⟩ := mem_edgeOrbitsOf_iff.mp hOof
  have hno_eq : edgeNodeOrbits σ e = edgeNodeOrbits σ e₀ :=
    (edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he).trans
      (edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit he₀O).symm
  have hx_no : nodeOrbitMk σ x ∈ edgeNodeOrbits σ e := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  let u : nodeOrbitLayer σ m := ⟨nodeOrbitMk σ x, hOlen e he _ hx_no⟩
  refine ⟨u, ?_, NodeOrbit.mem_carrier_iff.mpr rfl⟩
  by_cases hEq : u = u₀
  · exact hEq ▸ hu₀C
  · rw [hno_eq] at hx_no
    induction e₀ using Sym2.ind with
    | _ a b =>
      change nodeOrbitMk σ x ∈ s(nodeOrbitMk σ a, nodeOrbitMk σ b) at hx_no
      change u₀.1 ∈ s(nodeOrbitMk σ a, nodeOrbitMk σ b) at hu₀_mem
      have ha_sub : sym2EdgeOrbit σ s(a, b) ⊆ H.edgeSet :=
        (sym2EdgeOrbit_eq_of_mem he₀O).symm ▸ hOsub
      have hadj : (backboneSimple σ H m).Adj u₀ u := by
        refine ⟨Ne.symm hEq, ?_⟩
        rw [Sym2.mem_iff] at hx_no hu₀_mem
        rcases hu₀_mem with h1 | h1 <;> rcases hx_no with h2 | h2
        · exact (hEq (Subtype.ext (h2.trans h1.symm))).elim
        · exact ⟨a, NodeOrbit.mem_carrier_iff.mpr h1.symm, b,
            NodeOrbit.mem_carrier_iff.mpr h2.symm, ha_sub⟩
        · exact ⟨b, NodeOrbit.mem_carrier_iff.mpr h1.symm, a,
            NodeOrbit.mem_carrier_iff.mpr h2.symm, by rwa [Sym2.eq_swap]⟩
        · exact (hEq (Subtype.ext (h2.trans h1.symm))).elim
      exact (ConnectedComponent.sound hadj.reachable).symm.trans hu₀C

theorem splitOrbit_mem_edgeOrbitsOf {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {u : nodeOrbitLayer σ m} (hu : u ∈ layerSplits σ H m) : splitOrbit σ u ∈ edgeOrbitsOf σ H := by
  obtain ⟨hE, hsub⟩ := mem_layerSplits_iff.mp hu
  set i₀ := u.1.carrier_nonempty.some
  have hm : (nodeOrbit σ i₀).ncard = m := by
    rw [← NodeOrbit.len_mk, NodeOrbit.mem_carrier_iff.mp u.1.carrier_nonempty.some_mem, u.2]
  have hm_pos : 0 < m := u.2 ▸ u.1.len_pos
  have hne : i₀ ≠ (σ ^ (m / 2)) i₀ := fun heq ↦ by
    have hd := (zpow_apply_eq_self_iff_ncard_nodeOrbit_dvd σ i₀ (m / 2 : ℕ)).mp
      (by rw [zpow_natCast]; exact heq.symm)
    rw [hm] at hd; obtain ⟨k, _⟩ := hE
    have hle := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd); omega
  exact mem_edgeOrbitsOf_iff.mpr ⟨_, _, hne, splitOrbit_def σ u, hsub⟩

theorem compOrbitFinset_subset_edgeOrbitsOf {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) : compOrbitFinset σ H m C ℬ ⊆ edgeOrbitsOf σ H := by
  classical
  intro O hO; simp only [compOrbitFinset, Finset.mem_union, Finset.mem_image] at hO
  rcases hO with (hG | ⟨u, hu, rfl⟩) | hB
  · exact (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp hG).1).1
  · exact splitOrbit_mem_edgeOrbitsOf (mem_compSplits_iff.mp hu).1
  · exact (mem_layerBridges_iff.mp (mem_compBridges_iff.mp (hℬ hB)).1).1

theorem compOrbitFinset_spec {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) {O : Set (Sym2 V)} (hO : O ∈ compOrbitFinset σ H m C ℬ) :
    (∀ e ∈ O, ∀ x ∈ e, x ∈ compVertsWith σ H m C ℬ) ∧
      (∀ e ∈ O, ∃ u ∈ C.supp, u.1 ∈ edgeNodeOrbits σ e) ∧
      (∀ e ∈ O, ∀ w ∈ edgeNodeOrbits σ e, w.len ≤ m) := by
  classical
  simp only [compOrbitFinset, Finset.mem_union, Finset.mem_image] at hO
  rcases hO with (hG | ⟨u, hu, rfl⟩) | hB
  · refine ⟨fun e he x hx ↦ Or.inl (Set.mem_iUnion₂.mpr ?_), fun e he ↦ ?_, fun e he w hw ↦ ?_⟩
    · obtain ⟨u, huC, hxu⟩ := compGiantEdges_endpoints_in_comp hG he hx
      exact ⟨u, (Set.Finite.mem_toFinset _).mpr huC, hxu⟩
    · induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨u, huC, hxu⟩ := compGiantEdges_endpoints_in_comp hG he (Sym2.mem_mk_left x y)
        exact ⟨u, huC, by
          change u.1 ∈ s(nodeOrbitMk σ x, nodeOrbitMk σ y)
          rw [NodeOrbit.mem_carrier_iff.mp hxu]; exact Sym2.mem_mk_left _ _⟩
    · exact ((mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp hG).1).2.1 e he w hw).le
  · obtain ⟨_, huC⟩ := mem_compSplits_iff.mp hu
    refine ⟨fun e he x hx ↦ Or.inl (Set.mem_iUnion₂.mpr
        ⟨u, (Set.Finite.mem_toFinset _).mpr huC, ?_⟩),
      fun e he ↦ ⟨u, huC, edgeNodeOrbits_mem_splitOrbit u he ▸ Sym2.mem_mk_left _ _⟩,
      fun e he w hw ↦ ?_⟩
    · have hm : nodeOrbitMk σ x ∈ edgeNodeOrbits σ e := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      rw [edgeNodeOrbits_mem_splitOrbit u he, Sym2.mem_iff, or_self] at hm
      exact NodeOrbit.mem_carrier_iff.mpr hm
    · rw [edgeNodeOrbits_mem_splitOrbit u he, Sym2.mem_iff, or_self] at hw; rw [hw, u.2]
  · obtain ⟨hOB, huC⟩ := mem_compBridges_iff.mp (hℬ hB)
    obtain ⟨hlt, i, hi, j, hj, hOeq⟩ := bridge_spec hOB
    have hno : ∀ e ∈ O, edgeNodeOrbits σ e = s((bridgeStart hOB).1, bridgeEnd hOB) :=
      fun e he ↦ by
        rw [edgeNodeOrbits_eq_of_mem_sym2EdgeOrbit (hOeq ▸ he)]
        change s(nodeOrbitMk σ i, nodeOrbitMk σ j) = _
        rw [NodeOrbit.mem_carrier_iff.mp hi, NodeOrbit.mem_carrier_iff.mp hj]
    refine ⟨fun e he x hx ↦ ?_,
      fun e he ↦ ⟨bridgeStart hOB, huC, hno e he ▸ Sym2.mem_mk_left _ _⟩,
      fun e he w hw ↦ ?_⟩
    · have hm : nodeOrbitMk σ x ∈ edgeNodeOrbits σ e := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hno e he, Sym2.mem_iff] at hm
      rcases hm with hx' | hx'
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨bridgeStart hOB, (Set.Finite.mem_toFinset _).mpr huC,
          NodeOrbit.mem_carrier_iff.mpr hx'⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨O, hB⟩, Finset.mem_attach _ _,
          by simp only [hOB, ↓reduceDIte]; exact NodeOrbit.mem_carrier_iff.mpr hx'⟩)
    · rw [hno e he, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact (bridgeStart hOB).2.le
      · exact hlt.le

private lemma compEdgesWith_ncard_eq {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) :
    2 * (compEdgesWith σ H m C ℬ).ncard =
      2 * m * (compGiantEdges σ H m C).card + m * (compSplits σ H m C).card +
        ∑ O ∈ ℬ, 2 * O.ncard := by
  classical
  have hdisj_GS : Disjoint (compGiantEdges σ H m C) ((compSplits σ H m C).image (splitOrbit σ)) :=
    Finset.disjoint_left.mpr fun O hG hS ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hS
      have h1 := (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp hG).1).2.2
      have hE := (mem_layerSplits_iff.mp (mem_compSplits_iff.mp hu).1).1
      have h2 := ncard_splitOrbit σ u hE; have hm_pos : 0 < m := u.2 ▸ u.1.len_pos
      obtain ⟨k, _⟩ := hE; omega
  have hdisj_GSB :
      Disjoint (compGiantEdges σ H m C ∪ (compSplits σ H m C).image (splitOrbit σ)) ℬ :=
    Finset.disjoint_left.mpr fun O hGS hB ↦ by
      obtain ⟨hOB, _⟩ := mem_compBridges_iff.mp (hℬ hB)
      obtain ⟨hlt, i, _, j, hj, rfl⟩ := bridge_spec hOB
      have hmem : bridgeEnd hOB ∈ edgeNodeOrbits σ s(i, j) := by
        change bridgeEnd hOB ∈ s(nodeOrbitMk σ i, nodeOrbitMk σ j)
        rw [NodeOrbit.mem_carrier_iff.mp hj]; exact Sym2.mem_mk_right _ _
      rcases Finset.mem_union.mp hGS with hG | hS
      · have := (mem_layerGiantEdges_iff.mp (mem_compGiantEdges_iff.mp hG).1).2.1 _
          (mem_sym2EdgeOrbit_self σ _) _ hmem
        omega
      · obtain ⟨u, _, hEq⟩ := Finset.mem_image.mp hS
        have he_mem : s(i, j) ∈ splitOrbit σ u := by
          rw [hEq]; exact mem_sym2EdgeOrbit_self σ _
        rw [edgeNodeOrbits_mem_splitOrbit u he_mem, Sym2.mem_iff, or_self] at hmem
        rw [hmem, u.2] at hlt; omega
  have hnc := ncard_biUnion_finset_eq (compOrbitFinset σ H m C ℬ) (fun O ↦ O)
    ((edgeOrbitsOf_pairwiseDisjoint σ H).subset
      (Finset.coe_subset.mpr (compOrbitFinset_subset_edgeOrbitsOf C hℬ)))
  rw [compEdgesWith, hnc, compOrbitFinset, Finset.sum_union hdisj_GSB, Finset.sum_union hdisj_GS,
    Finset.sum_image (fun _ _ _ _ h ↦ splitOrbit_inj h)]
  have hG : ∑ O ∈ compGiantEdges σ H m C, O.ncard = m * (compGiantEdges σ H m C).card := by
    rw [Finset.sum_congr rfl fun O hO ↦ (mem_layerGiantEdges_iff.mp
      (mem_compGiantEdges_iff.mp hO).1).2.2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS : 2 * ∑ u ∈ compSplits σ H m C, (splitOrbit σ u).ncard =
      m * (compSplits σ H m C).card := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ compSplits σ H m C, 2 * (splitOrbit σ u).ncard =
          ∑ _ ∈ compSplits σ H m C, m := Finset.sum_congr rfl fun u hu ↦ by
            have hE := (mem_layerSplits_iff.mp (mem_compSplits_iff.mp hu).1).1
            rw [ncard_splitOrbit σ u hE]; obtain ⟨k, _⟩ := hE; omega
      _ = m * (compSplits σ H m C).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hG, mul_add, mul_add, hS, Finset.mul_sum]; ring

private lemma compVertsWith_ncard_le {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))} :
    (compVertsWith σ H m C ℬ).ncard ≤
      m * C.supp.ncard + ∑ O ∈ ℬ.attach,
        if hO : O.1 ∈ layerBridges σ H m then (bridgeEnd hO).len else 0 := by
  have h1 : (⋃ u ∈ (Set.toFinite C.supp).toFinset, u.1.carrier).ncard = m * C.supp.ncard := by
    rw [ncard_biUnion_finset_eq _ (fun u : nodeOrbitLayer σ m ↦ u.1.carrier)
      (fun u₁ _ u₂ _ hne ↦ NodeOrbit.disjoint_carrier (fun h ↦ hne (Subtype.ext h))),
      Finset.sum_congr rfl fun u _ ↦ u.2, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card C.supp (Set.toFinite _)]
  have h2 : (⋃ O ∈ ℬ.attach,
      if hO : O.1 ∈ layerBridges σ H m then (bridgeEnd hO).carrier else ∅).ncard ≤
      ∑ O ∈ ℬ.attach, if hO : O.1 ∈ layerBridges σ H m then (bridgeEnd hO).len else 0 :=
    (ncard_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun O _ ↦ by
      split_ifs <;> simp [NodeOrbit.len_def])
  exact (Set.ncard_union_le _ _).trans (by omega)

/-- **Operations `(O1)` and `(O2)` — Master excess inequality** for component `C` of `Γ_m` and
bridge subset `ℬ ⊆ compBridges σ H m C`. -/
theorem two_mul_compExcessWith_ge {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) {ℬ : Finset (Set (Sym2 V))}
    (hℬ : ℬ ⊆ compBridges σ H m C) :
    2 * (m : ℤ) * ((compGiantEdges σ H m C).card - (C.supp.ncard : ℤ)) +
      (m : ℤ) * (compSplits σ H m C).card +
      ∑ O ∈ ℬ.attach,
        (if hO : O.1 ∈ layerBridges σ H m then
          2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) ≤
    2 * compExcessWith σ H m C ℬ := by
  have hE := compEdgesWith_ncard_eq C hℬ; have hV := compVertsWith_ncard_le (H := H) C (ℬ := ℬ)
  have hBsum : ∑ O ∈ ℬ, (2 * O.ncard : ℤ) =
      ∑ O ∈ ℬ.attach, if hO : O.1 ∈ layerBridges σ H m then
        (2 * (Nat.lcm (bridgeEnd hO).len m : ℤ)) else 0 := by
    rw [← Finset.sum_attach ℬ (fun O ↦ (2 * O.ncard : ℤ))]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hOB : O.1 ∈ layerBridges σ H m := (mem_compBridges_iff.mp (hℬ O.2)).1
    simp only [hOB, ↓reduceDIte, bridge_ncard_eq_lcm hOB]
  have hVsum : ∑ O ∈ ℬ.attach,
      (if hO : O.1 ∈ layerBridges σ H m then
        2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) =
      (∑ O ∈ ℬ, (2 * O.ncard : ℤ)) - 2 * (∑ O ∈ ℬ.attach,
        if hO : O.1 ∈ layerBridges σ H m then ((bridgeEnd hO).len : ℤ) else 0) := by
    rw [hBsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun O _ ↦ by split_ifs <;> ring
  rw [compExcessWith, hVsum]
  have hE_z : (2 * (compEdgesWith σ H m C ℬ).ncard : ℤ) =
      2 * (m : ℤ) * (compGiantEdges σ H m C).card + (m : ℤ) * (compSplits σ H m C).card +
        ∑ O ∈ ℬ, (2 * O.ncard : ℤ) := by exact_mod_cast hE
  have hV_z : ((compVertsWith σ H m C ℬ).ncard : ℤ) ≤
      (m : ℤ) * C.supp.ncard + ∑ O ∈ ℬ.attach,
        if hO : O.1 ∈ layerBridges σ H m then ((bridgeEnd hO).len : ℤ) else 0 := by
    simpa [Nat.cast_sum, apply_dite Nat.cast] using Nat.cast_le (α := ℤ).mpr hV
  linarith

theorem two_mul_lcm_sub_ge {ℓ m : ℕ} (hℓ : 0 < ℓ) (hlt : ℓ < m) :
    m ≤ 2 * (Nat.lcm ℓ m - ℓ) ∧ (2 * (Nat.lcm ℓ m - ℓ) = m ↔ Even m ∧ 2 * ℓ = m) := by
  have hlcm_ge : m ≤ Nat.lcm ℓ m :=
    Nat.le_of_dvd (Nat.lcm_pos hℓ (by omega)) (Nat.dvd_lcm_right ℓ m)
  by_cases hdvd : ℓ ∣ m
  · rw [Nat.lcm_eq_right hdvd]; obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have h2l : 2 * ℓ ≤ m := by nlinarith
    exact ⟨by omega, ⟨fun _ ↦ ⟨⟨ℓ, by omega⟩, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩⟩
  · have hne : Nat.lcm ℓ m ≠ m := fun heq ↦ hdvd (heq ▸ Nat.dvd_lcm_left ℓ m)
    obtain ⟨q, hq⟩ := Nat.dvd_lcm_right ℓ m
    have hq2 : 2 ≤ q := by
      have : 0 < q := by have := Nat.lcm_pos hℓ (by omega); nlinarith
      by_contra hlt2; exact hne (by rw [hq, show q = 1 by omega, mul_one])
    have h2m : 2 * m ≤ Nat.lcm ℓ m := by nlinarith
    exact ⟨by omega, ⟨fun _ ↦ by omega, fun ⟨_, h2⟩ ↦ (hdvd ⟨2, by omega⟩).elim⟩⟩

theorem pseudoforest_union_orbits_le_verts {σ : Equiv.Perm V} {H : SimpleGraph V}
    (hpf : H.HasPseudoforestDensity) (𝒥 : Finset (Set (Sym2 V))) (h𝒥 : 𝒥 ⊆ edgeOrbitsOf σ H)
    (S : Set V) (hS : ∀ O' ∈ 𝒥, ∀ e ∈ O', ∀ x ∈ e, x ∈ S) :
    (∑ O' ∈ 𝒥, (O'.ncard : ℤ)) ≤ S.ncard := by
  set Sf := (Set.toFinite S).toFinset
  have hunion : (⋃ O' ∈ 𝒥, O') ⊆ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ Sf} := fun e he ↦ by
    obtain ⟨O', hO', heO⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨_, _, _, _, hsub⟩ := mem_edgeOrbitsOf_iff.mp (h𝒥 hO')
    exact ⟨hsub heO, fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (hS O' hO' e heO x hx)⟩
  have hle := hpf Sf
  rw [ncard_edgeSet_induce_eq H Sf, ← Set.ncard_eq_toFinset_card S (Set.toFinite _)] at hle
  have hnc := ncard_biUnion_finset_eq 𝒥 (fun O' ↦ O')
    ((edgeOrbitsOf_pairwiseDisjoint σ H).subset (Finset.coe_subset.mpr h𝒥))
  have hsub := (Set.ncard_le_ncard hunion (Set.toFinite _)).trans hle
  rw [hnc] at hsub; simpa [Nat.cast_sum] using (Int.ofNat_le.mpr hsub)

theorem compExcessWith_lt_zero_of_isAcyclic {σ : Equiv.Perm V} {H : SimpleGraph V}
    {m : ℕ} (hF : H.IsAcyclic) (C : (backboneSimple σ H m).ConnectedComponent)
    {ℬ : Finset (Set (Sym2 V))} (hℬ : ℬ ⊆ compBridges σ H m C) :
    compExcessWith σ H m C ℬ < 0 := by
  set S := (Set.toFinite (compVertsWith σ H m C ℬ)).toFinset
  have hsub : compEdgesWith σ H m C ℬ ⊆ {e : Sym2 V | e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S} := by
    intro e he; obtain ⟨O, hO, heO⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨_, _, _, rfl, hOsub⟩ := mem_edgeOrbitsOf_iff.mp
      (compOrbitFinset_subset_edgeOrbitsOf C hℬ hO)
    exact ⟨hOsub heO, fun x hx ↦ (Set.Finite.mem_toFinset _).mpr
      ((compOrbitFinset_spec C hℬ hO).1 e heO x hx)⟩
  obtain ⟨u, huC⟩ := C.nonempty_supp; obtain ⟨v₀, hv₀⟩ := u.1.carrier_nonempty
  have hne : S.Nonempty := ⟨v₀, (Set.Finite.mem_toFinset _).mpr
    (Or.inl (Set.mem_iUnion₂.mpr ⟨u, (Set.Finite.mem_toFinset _).mpr huC, hv₀⟩))⟩
  have hlt := ncard_edgeSet_induce_lt_of_isAcyclic hF hne
  rw [ncard_edgeSet_induce_eq H S, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hlt
  have hcard := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt hlt
  rw [compExcessWith]; omega

theorem bridge_excess_term_ge {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    {O : Set (Sym2 V)} (hO : O ∈ layerBridges σ H m) :
    (m : ℤ) ≤ 2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) := by
  have hpos := (bridgeEnd hO).len_pos; have hlt := (bridge_spec hO).1
  have hle := Nat.le_of_dvd (Nat.lcm_pos hpos (by omega)) (Nat.dvd_lcm_right (bridgeEnd hO).len m)
  have := (two_mul_lcm_sub_ge hpos hlt).1; omega

/-- **Lemma `lmm:plain` (lower bound)**: for any connected component `C` of `Γ_m`,
`ex(H_C) ≥ -m`. -/
theorem compExcess_ge_neg {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) : -(m : ℤ) ≤ compExcess σ H m C := by
  have hge := two_mul_compExcessWith_ge C (Finset.Subset.refl _)
  have hconn := compGiantEdges_card_ge σ H m C
  have hBnn : 0 ≤ ∑ O ∈ (compBridges σ H m C).attach,
      (if hO : O.1 ∈ layerBridges σ H m then
        2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) :=
    Finset.sum_nonneg fun O _ ↦ by
      split_ifs with hO
      · have := bridge_excess_term_ge hO; omega
      · exact le_rfl
  rw [compExcess_def]
  have h1 : -(2 * (m : ℤ)) ≤
      2 * (m : ℤ) * ((compGiantEdges σ H m C).card - (C.supp.ncard : ℤ)) := by
    have : (-1 : ℤ) ≤ (compGiantEdges σ H m C).card - (C.supp.ncard : ℤ) := by omega
    nlinarith
  have h2 : (0 : ℤ) ≤ (m : ℤ) * (compSplits σ H m C).card := by positivity
  linarith

/-- **Lemma `lmm:plain` (equality characterization)**: `ex(H_C) = -m` iff `C` is a plain tree
component in `Γ_m`. -/
theorem compExcess_eq_neg_iff {σ : Equiv.Perm V} {H : SimpleGraph V} {m : ℕ}
    (C : (backboneSimple σ H m).ConnectedComponent) :
    compExcess σ H m C = -(m : ℤ) ↔ IsPlainComponent σ H m C ∧ IsTreeComponent σ H m C := by
  have hm_pos : 0 < m := by obtain ⟨u, _⟩ := C.nonempty_supp; exact u.2 ▸ u.1.len_pos
  constructor
  · intro heq; have hge := two_mul_compExcessWith_ge C (Finset.Subset.refl _)
    rw [← compExcess_def, heq] at hge; have hconn := compGiantEdges_card_ge σ H m C
    have hterm_nn : ∀ O ∈ (compBridges σ H m C).attach,
        (0 : ℤ) ≤ if hO : O.1 ∈ layerBridges σ H m then
          2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0 :=
      fun O _ ↦ by
        split_ifs with hO
        · have := bridge_excess_term_ge hO; omega
        · exact le_rfl
    have hBnn := Finset.sum_nonneg hterm_nn
    have h1 : -(2 * (m : ℤ)) ≤
        2 * (m : ℤ) * ((compGiantEdges σ H m C).card - (C.supp.ncard : ℤ)) := by
      have : (-1 : ℤ) ≤ (compGiantEdges σ H m C).card - (C.supp.ncard : ℤ) := by omega
      nlinarith
    have hS0 : (compSplits σ H m C).card = 0 := by nlinarith
    have hGeq : (compGiantEdges σ H m C).card + 1 = C.supp.ncard := by nlinarith
    have hB0 : ∑ O ∈ (compBridges σ H m C).attach,
        (if hO : O.1 ∈ layerBridges σ H m then
          2 * ((Nat.lcm (bridgeEnd hO).len m : ℤ) - ((bridgeEnd hO).len : ℤ)) else 0) = 0 := by
      nlinarith
    have hBemp : compBridges σ H m C = ∅ := by
      by_contra hne; obtain ⟨O, hO⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hOB : O ∈ layerBridges σ H m := (mem_compBridges_iff.mp hO).1
      have hterm := Finset.single_le_sum hterm_nn (Finset.mem_attach _ ⟨O, hO⟩)
      simp only [hOB, ↓reduceDIte, hB0] at hterm
      have := bridge_excess_term_ge hOB; omega
    exact ⟨⟨Finset.card_eq_zero.mp hS0, hBemp⟩, hGeq⟩
  · rintro ⟨⟨hS, hB⟩, hT⟩
    rw [compExcess_def, compExcessWith, hB]
    have hE := compEdgesWith_ncard_eq C (Finset.empty_subset _)
    rw [hS, Finset.card_empty, mul_zero, add_zero, Finset.sum_empty, add_zero] at hE
    have hE' : (compEdgesWith σ H m C ∅).ncard = m * (compGiantEdges σ H m C).card :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)
    have hV : (compVertsWith σ H m C ∅).ncard = m * C.supp.ncard := by
      have hVeq :
          compVertsWith σ H m C ∅ = ⋃ u ∈ (Set.toFinite C.supp).toFinset, u.1.carrier := by
        simp [compVertsWith]
      rw [hVeq, ncard_biUnion_finset_eq _ (fun u : nodeOrbitLayer σ m ↦ u.1.carrier)
        (fun u₁ _ u₂ _ hne ↦ NodeOrbit.disjoint_carrier (fun h ↦ hne (Subtype.ext h))),
        Finset.sum_congr rfl fun u _ ↦ u.2, Finset.sum_const, smul_eq_mul, mul_comm,
        ← Set.ncard_eq_toFinset_card C.supp (Set.toFinite _)]
    rw [IsTreeComponent] at hT
    have hmul : m * ((compGiantEdges σ H m C).card + 1) = m * C.supp.ncard := by rw [hT]
    have : (compEdgesWith σ H m C ∅).ncard + m = (compVertsWith σ H m C ∅).ncard := by
      rw [hE', hV, ← hmul]; ring
    omega

end BackboneAndPlain

/-! ### 4. Rooted Multigraph Pseudoforests (`lmm:counting_pseudoforests` Structure) -/

section RootedMultiPseudoforestBasics

/-- Simple support graph of a multigraph `μ : Sym2 U → ℕ` (ignoring self-loops and multiplicities
above `1`). -/
def suppGraph {U : Type*} (μ : Sym2 U → ℕ) : SimpleGraph U where
  Adj u v := u ≠ v ∧ 0 < μ s(u, v)
  symm := ⟨fun _ _ ⟨hne, hpos⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp, grind =]
theorem suppGraph_adj {U : Type*} (μ : Sym2 U → ℕ) (u v : U) :
    (suppGraph μ).Adj u v ↔ u ≠ v ∧ 0 < μ s(u, v) := Iff.rfl

/-- Total multigraph edge count inside connected component `C` of `suppGraph μ`. -/
noncomputable def compMultiEdgeCount {U : Type*} [Fintype U] (μ : Sym2 U → ℕ)
    (C : (suppGraph μ).ConnectedComponent) : ℕ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ C.supp), μ e

/-- Definitional unfolding of `compMultiEdgeCount`. -/
theorem compMultiEdgeCount_def {U : Type*} [Fintype U] (μ : Sym2 U → ℕ)
    (C : (suppGraph μ).ConnectedComponent)
    [DecidablePred (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ C.supp)] :
    compMultiEdgeCount μ C =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ C.supp), μ e := by
  unfold compMultiEdgeCount
  congr 2

/-- A multigraph `μ : Sym2 U → ℕ` is a multigraph pseudoforest if every connected component `C` of
`suppGraph μ` has at most `|V(C)|` multigraph edges (counting self-loops and parallel edges). -/
def IsMultiPseudoforest {U : Type*} [Fintype U] (μ : Sym2 U → ℕ) : Prop :=
  ∀ C : (suppGraph μ).ConnectedComponent, compMultiEdgeCount μ C ≤ C.supp.ncard

/-- Definitional unfolding of `IsMultiPseudoforest`. -/
theorem isMultiPseudoforest_def {U : Type*} [Fintype U] (μ : Sym2 U → ℕ) :
    IsMultiPseudoforest μ =
      (∀ C : (suppGraph μ).ConnectedComponent, compMultiEdgeCount μ C ≤ C.supp.ncard) := by rfl

@[simp, grind =]
theorem isMultiPseudoforest_iff {U : Type*} [Fintype U] {μ : Sym2 U → ℕ} :
    IsMultiPseudoforest μ ↔
      ∀ C : (suppGraph μ).ConnectedComponent, compMultiEdgeCount μ C ≤ C.supp.ncard := by rfl

/-- A rooted multigraph pseudoforest `(μ, R)` chooses one root in `R` in each tree component of
`μ` (`compMultiEdgeCount μ C + 1 = C.supp.ncard`) and zero roots in each unicyclic component
(`compMultiEdgeCount μ C = C.supp.ncard`). -/
def IsRootedMultiPseudoforest {U : Type*} [Fintype U] (μ : Sym2 U → ℕ) (R : Finset U) : Prop :=
  IsMultiPseudoforest μ ∧
    ∀ C : (suppGraph μ).ConnectedComponent,
      (C.supp ∩ (R : Set U)).ncard = C.supp.ncard - compMultiEdgeCount μ C

/-- Definitional unfolding of `IsRootedMultiPseudoforest`. -/
theorem isRootedMultiPseudoforest_def {U : Type*} [Fintype U] (μ : Sym2 U → ℕ) (R : Finset U) :
    IsRootedMultiPseudoforest μ R =
      (IsMultiPseudoforest μ ∧
        ∀ C : (suppGraph μ).ConnectedComponent,
          (C.supp ∩ (R : Set U)).ncard = C.supp.ncard - compMultiEdgeCount μ C) := by rfl

@[simp, grind =]
theorem isRootedMultiPseudoforest_iff {U : Type*} [Fintype U] {μ : Sym2 U → ℕ} {R : Finset U} :
    IsRootedMultiPseudoforest μ R ↔
      IsMultiPseudoforest μ ∧
        ∀ C : (suppGraph μ).ConnectedComponent,
          (C.supp ∩ (R : Set U)).ncard = C.supp.ncard - compMultiEdgeCount μ C := by rfl

/-- Sum of `compMultiEdgeCount μ C` across all connected components of `suppGraph μ`. -/
theorem sum_compMultiEdgeCount_eq {U : Type*} [Fintype U] (μ : Sym2 U → ℕ) :
    ∑ C : (suppGraph μ).ConnectedComponent, compMultiEdgeCount μ C = ∑ e : Sym2 U, μ e := by
  classical
  simp only [compMultiEdgeCount_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
    by_contra hne0
    have hpos : 0 < μ e := Nat.pos_of_ne_zero hne0
    induction e using Sym2.ind with
    | _ u v =>
      refine hnot (Finset.mem_biUnion.mpr ⟨(suppGraph μ).connectedComponentMk u,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩⟩)
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · by_cases huw : u = w
        · subst huw; rfl
        · have hadj : (suppGraph μ).Adj u w := ⟨huw, hpos⟩
          exact ConnectedComponent.sound hadj.reachable.symm
  · intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu₁ := (Finset.mem_filter.mp he₁).2 u (Sym2.mem_mk_left u v)
      have hu₂ := (Finset.mem_filter.mp he₂).2 u (Sym2.mem_mk_left u v)
      exact hu₁.symm.trans hu₂

/-- Every component of `suppGraph μ` has at most `compMultiEdgeCount μ C` simple edges. -/
theorem comp_simpleEdges_le_multiEdgeCount {U : Type*} [Fintype U] (μ : Sym2 U → ℕ)
    (C : (suppGraph μ).ConnectedComponent) :
    C.toSimpleGraph.edgeSet.ncard ≤ compMultiEdgeCount μ C := by
  classical
  let f : C.toSimpleGraph.edgeSet → Sym2 U := fun e ↦ e.1.map Subtype.val
  have hinj : Function.Injective f := fun e₁ e₂ h ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  have hmem : ∀ e : C.toSimpleGraph.edgeSet,
      f e ∈ Finset.univ.filter (fun z : Sym2 U ↦ ∀ u ∈ z, u ∈ C.supp) ∧ 1 ≤ μ (f e) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, hpos⟩ := he
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩, hpos⟩
      change w ∈ s(u.1, v.1) at hw; rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> [exact u.2; exact v.2]
  have hcard : C.toSimpleGraph.edgeSet.ncard = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  rw [hcard, compMultiEdgeCount_def]
  calc (Finset.univ.image f).card
      = ∑ _ ∈ Finset.univ.image f, 1 := by simp
    _ ≤ ∑ z ∈ Finset.univ.image f, μ z := Finset.sum_le_sum fun z hz ↦ by
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz; exact (hmem e).2
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Sym2 U ↦ ∀ u ∈ z, u ∈ C.supp), μ z :=
        Finset.sum_le_sum_of_subset fun z hz ↦ by
          obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz; exact (hmem e).1

theorem IsMultiPseudoforest.suppGraph_isPseudoforest {U : Type*} [Fintype U]
    {μ : Sym2 U → ℕ} (hμ : IsMultiPseudoforest μ) : (suppGraph μ).HasPseudoforestDensity :=
  SimpleGraph.hasPseudoforestDensity_iff_connectedComponent.mpr fun C ↦
    (comp_simpleEdges_le_multiEdgeCount μ C).trans (hμ C)

theorem IsRootedMultiPseudoforest.card_roots_add_sum_eq {U : Type*} [Fintype U]
    {μ : Sym2 U → ℕ} {R : Finset U} (hμR : IsRootedMultiPseudoforest μ R) :
    R.card + ∑ e : Sym2 U, μ e = Fintype.card U := by
  classical
  have hunion : (R : Set U) = ⋃ C ∈ (Finset.univ : Finset (suppGraph μ).ConnectedComponent),
      (C.supp ∩ (R : Set U)) := by
    ext u; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
    exact ⟨fun hu ↦ ⟨(suppGraph μ).connectedComponentMk u, trivial, rfl, hu⟩,
      fun ⟨_, _, _, hu⟩ ↦ hu⟩
  have hpw :
      (((Finset.univ : Finset (suppGraph μ).ConnectedComponent) :
          Set (suppGraph μ).ConnectedComponent)).PairwiseDisjoint
        (fun C : (suppGraph μ).ConnectedComponent ↦ C.supp ∩ (R : Set U)) :=
    fun C₁ _ C₂ _ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.1.symm.trans hu₂.1)
  have hR : R.card =
      ∑ C : (suppGraph μ).ConnectedComponent, (C.supp ∩ (R : Set U)).ncard := by
    calc R.card = (R : Set U).ncard := (Set.ncard_coe_finset R).symm
      _ = (⋃ C ∈ (Finset.univ : Finset (suppGraph μ).ConnectedComponent),
            (C.supp ∩ (R : Set U))).ncard := congrArg Set.ncard hunion
      _ = ∑ C : (suppGraph μ).ConnectedComponent, (C.supp ∩ (R : Set U)).ncard :=
          ncard_biUnion_finset_eq _ _ hpw
  have hU_sum : Fintype.card U = ∑ C : (suppGraph μ).ConnectedComponent, C.supp.ncard := by
    have hu_all : (Set.univ : Set U) =
        ⋃ C ∈ (Finset.univ : Finset (suppGraph μ).ConnectedComponent), C.supp := by
      ext u; simp
    have hpw_supp :
        (((Finset.univ : Finset (suppGraph μ).ConnectedComponent) :
            Set (suppGraph μ).ConnectedComponent)).PairwiseDisjoint
          (fun C : (suppGraph μ).ConnectedComponent ↦ C.supp) :=
      fun C₁ _ C₂ _ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.symm.trans hu₂)
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, hu_all, ncard_biUnion_finset_eq _ _ hpw_supp]
  rw [hR, ← sum_compMultiEdgeCount_eq μ, ← Finset.sum_add_distrib, hU_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [hμR.2 C]
  have hle := hμR.1 C
  omega

private lemma card_filter_simple_edges_eq {U : Type*} [Fintype U]
    (ν : Sym2 U → ℕ) (S : Set U)
    [DecidablePred (fun e : Sym2 U ↦ ¬ e.IsDiag ∧ 0 < ν e ∧ ∀ u ∈ e, u ∈ S)] :
    (Finset.univ.filter
      (fun e : Sym2 U ↦ ¬ e.IsDiag ∧ 0 < ν e ∧ ∀ u ∈ e, u ∈ S)).card =
      ((suppGraph ν).induce S).edgeSet.ncard := by
  set S_simp := Finset.univ.filter (fun e : Sym2 U ↦ ¬ e.IsDiag ∧ 0 < ν e ∧ ∀ u ∈ e, u ∈ S)
  let g : ((suppGraph ν).induce S).edgeSet → S_simp := fun ⟨e, he⟩ ↦
    ⟨e.map Subtype.val, by
      have hnd : ¬ (e.map Subtype.val).IsDiag := by
        rw [Sym2.isDiag_map Subtype.val_injective]
        exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he
      induction e using Sym2.ind with
      | _ u v =>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd, he.2, fun w hw ↦ ?_⟩
        change w ∈ s(u.1, v.1) at hw; rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> [exact u.2; exact v.2]⟩
  have hbij : Function.Bijective g :=
    ⟨fun e₁ e₂ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective
        (congrArg Subtype.val h)),
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨-, hnd, hpos, hsupp⟩ := Finset.mem_filter.mp hz
        induction z using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          exact ⟨⟨s(⟨a, hsupp a (Sym2.mem_mk_left a b)⟩, ⟨b, hsupp b (Sym2.mem_mk_right a b)⟩),
            ⟨hab, hpos⟩⟩, rfl⟩⟩
  rw [← Nat.card_eq_finsetCard, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofBijective g hbij)]

/-- If the multigraph edge sum on `S` equals the induced simple edge count of `suppGraph ν`, then
every pair in `S` has multiplicity `1` on `(suppGraph ν).edgeSet` and `0` elsewhere. -/
theorem mu_eq_ite_of_sum_eq_induce {U : Type*} [Fintype U]
    (ν : Sym2 U → ℕ) (S : Set U)
    [DecidablePred (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ S)]
    (hsum : ∑ e ∈ Finset.univ.filter (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ S), ν e =
      ((suppGraph ν).induce S).edgeSet.ncard)
    {e : Sym2 U} [Decidable (e ∈ (suppGraph ν).edgeSet)] (he_supp : ∀ u ∈ e, u ∈ S) :
    ν e = if e ∈ (suppGraph ν).edgeSet then 1 else 0 := by
  classical
  set S_all := Finset.univ.filter (fun z : Sym2 U ↦ ∀ u ∈ z, u ∈ S)
  set S_simp := Finset.univ.filter (fun z : Sym2 U ↦ ¬ z.IsDiag ∧ 0 < ν z ∧ ∀ u ∈ z, u ∈ S)
  have hsum' : ∑ z ∈ S_all, ν z = ((suppGraph ν).induce S).edgeSet.ncard := by convert hsum
  have hS_sub : S_simp ⊆ S_all := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩
  have hcard : S_simp.card = ((suppGraph ν).induce S).edgeSet.ncard :=
    card_filter_simple_edges_eq ν S
  have hsplit := Finset.sum_sdiff hS_sub (f := ν)
  have hsimp_sum : ∑ z ∈ S_simp, ν z = ∑ z ∈ S_simp, (ν z - 1) + S_simp.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z hz ↦ by
      have := (Finset.mem_filter.mp hz).2.2.1; omega
  have hd0 : ∑ z ∈ S_all \ S_simp, ν z = 0 := by omega
  have hs0 : ∑ z ∈ S_simp, (ν z - 1) = 0 := by omega
  have heA : e ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_supp⟩
  by_cases heS : e ∈ S_simp
  · obtain ⟨-, hnd, hp, -⟩ := Finset.mem_filter.mp heS
    have hsub0 := Finset.sum_eq_zero_iff.mp hs0 e heS
    have hν1 : ν e = 1 := by omega
    have hedg : e ∈ (suppGraph ν).edgeSet := by
      induction e using Sym2.ind with
      | _ a b => exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hp⟩
    simp [hν1, hedg]
  · have h0 := Finset.sum_eq_zero_iff.mp hd0 e (Finset.mem_sdiff.mpr ⟨heA, heS⟩)
    have hnot : e ∉ (suppGraph ν).edgeSet := by
      induction e using Sym2.ind with
      | _ a b => change ¬ (a ≠ b ∧ 0 < ν s(a, b)); simp [h0]
    simp [h0, hnot]

/-- Every unicyclic component `C` of a multigraph pseudoforest `μ` contains an edge `s(r, w)`
(possibly a self-loop `r = w` or parallel copy) whose multiplicity decrement leaves a tree. -/
theorem exists_unicyclic_comp_edge {U : Type*} [Fintype U] [DecidableEq U] {μ : Sym2 U → ℕ}
    (hμ : IsMultiPseudoforest μ) (C : (suppGraph μ).ConnectedComponent)
    (huni : compMultiEdgeCount μ C = C.supp.ncard) :
    ∃ r w : U, r ∈ C.supp ∧ w ∈ C.supp ∧ 0 < μ s(r, w) ∧
      ((suppGraph (fun e ↦ if e = s(r, w) then μ e - 1 else μ e)).induce C.supp).IsTree := by
  classical
  have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [← C.ncard_supp, Nat.card_coe_set_eq] at hconn
  have hle_multi := comp_simpleEdges_le_multiEdgeCount μ C
  set S_all := Finset.univ.filter (fun e : Sym2 U ↦ ∀ u ∈ e, u ∈ C.supp)
  set S_simp := Finset.univ.filter (fun e : Sym2 U ↦ ¬ e.IsDiag ∧ 0 < μ e ∧ ∀ u ∈ e, u ∈ C.supp)
  have hS_sub : S_simp ⊆ S_all := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2.2⟩
  have hcard_simp : S_simp.card = C.toSimpleGraph.edgeSet.ncard :=
    card_filter_simple_edges_eq μ C.supp
  have hexcess : (∑ e ∈ S_all \ S_simp, μ e) + (∑ e ∈ S_simp, (μ e - 1)) =
      C.supp.ncard - C.toSimpleGraph.edgeSet.ncard := by
    have hsplit := Finset.sum_sdiff hS_sub (f := μ)
    rw [← compMultiEdgeCount_def, huni] at hsplit
    have h1 : ∀ e ∈ S_simp, 1 ≤ μ e := fun e he ↦ (Finset.mem_filter.mp he).2.2.1
    have hsimp_sum : ∑ e ∈ S_simp, μ e = ∑ e ∈ S_simp, (μ e - 1) + S_simp.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e he ↦ by have := h1 e he; omega
    rw [hsimp_sum, hcard_simp] at hsplit; omega
  by_cases htree_supp : C.toSimpleGraph.edgeSet.ncard + 1 = C.supp.ncard
  · have hC_tree : C.toSimpleGraph.IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨C.connected_toSimpleGraph, by
        rw [Nat.card_coe_set_eq, ← C.ncard_supp]; exact htree_supp⟩
    rcases (by omega :
        (∑ e ∈ S_all \ S_simp, μ e = 1 ∧ ∑ e ∈ S_simp, (μ e - 1) = 0) ∨
        (∑ e ∈ S_all \ S_simp, μ e = 0 ∧ ∑ e ∈ S_simp, (μ e - 1) = 1)) with ⟨hd1, -⟩ | ⟨-, hs1⟩
    · obtain ⟨e₀, he₀, hpos₀⟩ : ∃ e₀ ∈ S_all \ S_simp, 0 < μ e₀ := by
        by_contra! hall0
        rw [Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (hall0 e he)] at hd1; omega
      have he₀_diag : e₀.IsDiag := by
        obtain ⟨heA, heS⟩ := Finset.mem_sdiff.mp he₀
        by_contra hnd
        exact heS (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hnd, hpos₀, (Finset.mem_filter.mp heA).2⟩)
      induction e₀ using Sym2.ind with
      | _ r w =>
        have hrw : r = w := Sym2.mk_isDiag_iff.mp he₀_diag; subst hrw
        have hrC : r ∈ C.supp := (Finset.mem_filter.mp (Finset.sdiff_subset he₀)).2 r
          (Sym2.mem_mk_left r r)
        refine ⟨r, r, hrC, hrC, hpos₀, ?_⟩
        have hiso : (suppGraph (fun e ↦ if e = s(r, r) then μ e - 1 else μ e)).induce C.supp ≃g
            C.toSimpleGraph :=
          { toEquiv := Equiv.refl C.supp
            map_rel_iff' := fun {u v} ↦ by
              change (u.1 ≠ v.1 ∧ 0 < μ s(u.1, v.1)) ↔
                (u.1 ≠ v.1 ∧ 0 < (if s(u.1, v.1) = s(r, r) then μ s(u.1, v.1) - 1
                  else μ s(u.1, v.1)))
              have hnr : u.1 ≠ v.1 → s(u.1, v.1) ≠ s(r, r) := fun hne heq ↦
                hne (Sym2.mk_isDiag_iff.mp (heq ▸ Sym2.mk_isDiag_iff.mpr rfl))
              exact ⟨fun ⟨hne, hp⟩ ↦
                  ⟨hne, by rwa [ite_eq_right_iff.mpr fun h ↦ (hnr hne h).elim]⟩,
                fun ⟨hne, hp⟩ ↦ ⟨hne, by
                  rwa [ite_eq_right_iff.mpr fun h ↦ (hnr hne h).elim] at hp⟩⟩ }
        exact hiso.isTree_iff.mpr hC_tree
    · obtain ⟨e₀, he₀, hpos₀⟩ : ∃ e₀ ∈ S_simp, 0 < μ e₀ - 1 := by
        by_contra! hall0
        rw [Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (hall0 e he)] at hs1; omega
      obtain ⟨-, -, -, hsupp₀⟩ := Finset.mem_filter.mp he₀
      induction e₀ using Sym2.ind with
      | _ r w =>
        refine ⟨r, w, hsupp₀ r (Sym2.mem_mk_left r w), hsupp₀ w (Sym2.mem_mk_right r w),
          by omega, ?_⟩
        have hiso : (suppGraph (fun e ↦ if e = s(r, w) then μ e - 1 else μ e)).induce C.supp ≃g
            C.toSimpleGraph :=
          { toEquiv := Equiv.refl C.supp
            map_rel_iff' := fun {u v} ↦ by
              change (u.1 ≠ v.1 ∧ 0 < μ s(u.1, v.1)) ↔
                (u.1 ≠ v.1 ∧ 0 < (if s(u.1, v.1) = s(r, w) then μ s(u.1, v.1) - 1
                  else μ s(u.1, v.1)))
              exact ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, by split_ifs with heq <;> [rw [heq]; skip] <;> omega⟩,
                fun ⟨hne, hp⟩ ↦ ⟨hne, by split_ifs at hp <;> omega⟩⟩ }
        exact hiso.isTree_iff.mpr hC_tree
  · have hsimp_eq : C.toSimpleGraph.edgeSet.ncard = C.supp.ncard := by omega
    have hs0 : ∑ e ∈ S_simp, (μ e - 1) = 0 := by omega
    obtain ⟨e_sub, hdel_acyc⟩ :=
      SimpleGraph.hasPseudoforestDensity_iff_component_exists_deleteEdges_isAcyclic.mp
        hμ.suppGraph_isPseudoforest C
    have he_mem : e_sub ∈ C.toSimpleGraph.edgeSet := by
      by_contra hnot
      have hdel_eq : C.toSimpleGraph.deleteEdges {e_sub} = C.toSimpleGraph := by
        ext u v; simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hnot (heq ▸ h)⟩⟩
      rw [hdel_eq] at hdel_acyc
      have hne_supp : Nonempty C.supp := C.nonempty_supp.to_subtype
      have hle1 := hdel_acyc.ncard_edgeSet_add_one_le_card
      rw [← C.ncard_supp, hsimp_eq] at hle1; omega
    have hdel_tree : (C.toSimpleGraph.deleteEdges {e_sub}).IsTree := by
      have hne_supp : Nonempty C.supp := C.nonempty_supp.to_subtype
      have hdel_set : (C.toSimpleGraph.deleteEdges {e_sub}).edgeSet =
          C.toSimpleGraph.edgeSet \ {e_sub} := SimpleGraph.edgeSet_deleteEdges {e_sub}
      have hdel_nc : (C.toSimpleGraph.deleteEdges {e_sub}).edgeSet.ncard + 1 =
          Nat.card C.supp := by
        rw [hdel_set, Set.ncard_sdiff_singleton_add_one he_mem,
          hsimp_eq, (Nat.card_coe_set_eq C.supp).symm]
      exact SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
        ⟨hdel_acyc, hdel_nc⟩
    induction e_sub using Sym2.ind with
    | _ u₀ v₀ =>
      set r := u₀.1; set w := v₀.1
      have hrw_adj : C.toSimpleGraph.Adj u₀ v₀ := he_mem
      have hrw_pos : 0 < μ s(r, w) := hrw_adj.2
      have he₀_S : s(r, w) ∈ S_simp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Sym2.mk_isDiag_iff] using hrw_adj.1, hrw_pos, fun z hz ↦ by
          rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact u₀.2; exact v₀.2]⟩
      have hμ1 : μ s(r, w) = 1 := by
        have := Finset.sum_eq_zero_iff.mp hs0 s(r, w) he₀_S; omega
      refine ⟨r, w, u₀.2, v₀.2, hrw_adj.2, ?_⟩
      have hiso : (suppGraph (fun e ↦ if e = s(r, w) then μ e - 1 else μ e)).induce C.supp ≃g
          C.toSimpleGraph.deleteEdges {s(u₀, v₀)} :=
        { toEquiv := Equiv.refl C.supp
          map_rel_iff' := fun {u v} ↦ by
            simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            change ((u.1 ≠ v.1 ∧ 0 < μ s(u.1, v.1)) ∧ ¬ s(u, v) = s(u₀, v₀)) ↔
              (u.1 ≠ v.1 ∧ 0 < (if s(u.1, v.1) = s(r, w) then μ s(u.1, v.1) - 1
                else μ s(u.1, v.1)))
            have hsym : ¬ s(u, v) = s(u₀, v₀) ↔ s(u.1, v.1) ≠ s(r, w) :=
              not_congr ⟨fun h ↦ congrArg (Sym2.map Subtype.val) h,
                fun h ↦ Sym2.map.injective Subtype.val_injective h⟩
            rw [hsym]
            exact ⟨fun ⟨⟨hne, hp⟩, heq⟩ ↦
                ⟨hne, by rwa [ite_eq_right_iff.mpr fun h ↦ (heq h).elim]⟩,
              fun ⟨hne, hp⟩ ↦ by
                by_cases heq : s(u.1, v.1) = s(r, w)
                · simp [heq, hμ1] at hp
                · rw [ite_eq_right_iff.mpr fun h ↦ (heq h).elim] at hp
                  exact ⟨⟨hne, hp⟩, heq⟩⟩ }
      exact hiso.isTree_iff.mpr hdel_tree

end RootedMultiPseudoforestBasics

end Papers.arxiv_2008_10097
