module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10685.Structure

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate `CPR_r` Graph and Partite Matching Decomposition (Section 4.1)

This module formalizes the second half of Section 4.1 of Korándi, Roberts, and Scott
(`arXiv:2004.10685`):

## Main declarations

- `PartiteMatchingPartition`: packages the `r`-partition `VPart`, high-internal-degree vertex `u`,
  uniform neighborhood subsets `P i ⊆ N(u) ∩ VPart i` of size `Δ`, internal matching `M` of size
  `k ≥ 1` with `6 k ≤ Δ`, internal-edge bound `e_int ≤ k Δ`, and monotone remainder sizes
  `κ_i = |R_i| ≥ 4 Δ`.
- Matching-part decomposition `partM`, `partA`, `partB`, `partC`, `aCount`, `bCount`, `cCount`,
  `partQ`, `partR`, `allQ`, `allR`, `κ`, `card_VPart_eq`, and `P_cliqueFree_of_cliqueFree`.
- `candidateN`, `candidateGraph`: candidate `CPR_r` graph `G* = L_r[k, Δ, Δ, n_1, ..., n_r]`
  with `isCPRGraph_candidateGraph` and `partiteDist_le_candidateGraph`.
- `exists_partiteMatchingPartition_of_structure`: constructs `PartiteMatchingPartition G r` from
  the structural outputs via the Chvátal–Hanson / Korándi matching lemma and `Tuple.sort`.

## Source correspondence

- Section 4.1 (`fig:struct`, matching decomposition and candidate `CPR_r` construction):
  `PartiteMatchingPartition`, `candidateN`, `candidateGraph`, `partiteDist_le_candidateGraph`,
  `exists_partiteMatchingPartition_of_structure`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

/-! ### 1. `PartiteMatchingPartition` Structure and Decomposition API -/

/-- Structural `r`-partition `(VPart, u, P, M, Δ)` of `G` with internal matching `M`, common
neighborhood blocks `P i ⊆ N(u) ∩ VPart i` of size `Δ ≥ 6 |M|`, and monotone remainder sizes
`κ_i = |VPart i \ (P i ∪ V^M)| ≥ 4 Δ`. -/
structure PartiteMatchingPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) where
  /-- The `r`-partition `V₁ ∪ ... ∪ V_r` of the vertex set. -/
  VPart : Fin r → Finset V
  /-- A vertex of maximum internal degree `Δ` in `S`. -/
  u : V
  /-- Neighborhood subsets `P_i ⊆ N(u) ∩ V_i` of common size `Δ`. -/
  P : Fin r → Finset V
  /-- Internal matching `M` of size `k ≥ 1`. -/
  M : Finset (Sym2 V)
  /-- Maximum internal degree `Δ`. -/
  Δ : ℕ
  /-- Pairwise disjointness of the parts `VPart i`. -/
  hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j)
  /-- Covering of `Finset.univ` by `VPart`. -/
  hV_cov : Finset.univ.biUnion VPart = Finset.univ
  /-- Each `P i` is contained in `G.neighborFinset u ∩ VPart i`. -/
  hP_sub : ∀ i, P i ⊆ G.neighborFinset u ∩ VPart i
  /-- Each `P i` has cardinality `Δ`. -/
  hP_card : ∀ i, (P i).card = Δ
  /-- `M` is a matching in `G`. -/
  hM_match : G.IsMatchingSet (M : Set (Sym2 V))
  /-- Every matching edge in `M` lies inside a single part `VPart i`. -/
  hM_int : ∀ e ∈ M, ∃ i, ∀ v ∈ e, v ∈ VPart i
  /-- The matching `M` is nonempty (`1 ≤ |M|`). -/
  hk_pos : 1 ≤ M.card
  /-- Maximum internal degree `Δ` satisfies `6 |M| ≤ Δ`. -/
  hΔ_ge : 6 * M.card ≤ Δ
  /-- Total internal edges are at most `|M| * Δ`. -/
  he_int_le : (∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card) ≤ M.card * Δ
  /-- Remainder sizes `κ_i = |VPart i \ (P i ∪ V^M)|` are monotonically ordered. -/
  hκ_mono : Monotone fun i ↦ (VPart i \ (P i ∪ edgeMatchingVerts M)).card
  /-- Every remainder `R_i` has cardinality at least `4 * Δ`. -/
  hκ_ge : ∀ i : Fin r, 4 * Δ ≤ (VPart i \ (P i ∪ edgeMatchingVerts M)).card

section Decomposition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}

/-- Size `k = |M|` of the internal matching. -/
def kCard (D : PartiteMatchingPartition G r) : ℕ :=
  D.M.card

theorem kCard_def (D : PartiteMatchingPartition G r) : kCard D = D.M.card := by
  rfl

/-- Positivity `1 ≤ kCard D` of the internal matching size. -/
theorem one_le_kCard (D : PartiteMatchingPartition G r) : 1 ≤ kCard D :=
  D.hk_pos

/-- Degree bound `6 * kCard D ≤ D.Δ`. -/
theorem six_mul_kCard_le_Δ (D : PartiteMatchingPartition G r) : 6 * kCard D ≤ D.Δ :=
  D.hΔ_ge

/-- Positivity `0 < r` deduced from a matching partition `D`. -/
theorem r_pos_of_partition (D : PartiteMatchingPartition G r) : 0 < r := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp D.hk_pos
  obtain ⟨i, _⟩ := D.hM_int e he
  exact Fin.pos i

/-- Internal matching edges lying inside part `VPart i` (`M_i`). -/
def partM (D : PartiteMatchingPartition G r) (i : Fin r) : Finset (Sym2 V) :=
  D.M.filter fun e ↦ ∀ v ∈ e.toFinset, v ∈ D.VPart i

theorem partM_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partM D i = D.M.filter fun e ↦ ∀ v ∈ e.toFinset, v ∈ D.VPart i := by
  rfl

@[simp]
theorem mem_partM_iff {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partM D i ↔ e ∈ D.M ∧ ∀ v ∈ e, v ∈ D.VPart i := by
  simp [partM_def, Sym2.mem_toFinset]

/-- Matching edges in `M_i` with both endpoints outside `P i` (`A_i`). -/
def partA (D : PartiteMatchingPartition G r) (i : Fin r) : Finset (Sym2 V) :=
  (partM D i).filter fun e ↦ e.toFinset ∩ D.P i = ∅

theorem partA_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partA D i = (partM D i).filter fun e ↦ e.toFinset ∩ D.P i = ∅ := by
  rfl

theorem mem_partA_iff {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partA D i ↔ e ∈ partM D i ∧ Disjoint e.toFinset (D.P i) := by
  simp [partA_def, Finset.disjoint_iff_inter_eq_empty]

@[simp]
theorem mem_partA_iff_mem_M {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partA D i ↔ e ∈ D.M ∧ (∀ v ∈ e, v ∈ D.VPart i) ∧ Disjoint e.toFinset (D.P i) := by
  simp [mem_partA_iff, and_assoc]

/-- Matching edges in `M_i` with exactly one endpoint in `P i` (`B_i`). -/
def partB (D : PartiteMatchingPartition G r) (i : Fin r) : Finset (Sym2 V) :=
  (partM D i).filter fun e ↦ (e.toFinset ∩ D.P i).card = 1

theorem partB_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partB D i = (partM D i).filter fun e ↦ (e.toFinset ∩ D.P i).card = 1 := by
  rfl

theorem mem_partB_iff {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partB D i ↔ e ∈ partM D i ∧ (e.toFinset ∩ D.P i).card = 1 :=
  Finset.mem_filter

@[simp]
theorem mem_partB_iff_mem_M {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partB D i ↔ e ∈ D.M ∧ (∀ v ∈ e, v ∈ D.VPart i) ∧ (e.toFinset ∩ D.P i).card = 1 := by
  simp [partB_def, and_assoc]

/-- Matching edges in `M_i` with both endpoints in `P i` (`C_i`). -/
def partC (D : PartiteMatchingPartition G r) (i : Fin r) : Finset (Sym2 V) :=
  (partM D i).filter fun e ↦ e.toFinset ⊆ D.P i

theorem partC_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partC D i = (partM D i).filter fun e ↦ e.toFinset ⊆ D.P i := by
  rfl

theorem mem_partC_iff {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partC D i ↔ e ∈ partM D i ∧ e.toFinset ⊆ D.P i :=
  Finset.mem_filter

@[simp]
theorem mem_partC_iff_mem_M {D : PartiteMatchingPartition G r} {i : Fin r} {e : Sym2 V} :
    e ∈ partC D i ↔ e ∈ D.M ∧ (∀ v ∈ e, v ∈ D.VPart i) ∧ e.toFinset ⊆ D.P i := by
  simp [partC_def, and_assoc]

/-- Count `a_i = |A_i|`. -/
def aCount (D : PartiteMatchingPartition G r) (i : Fin r) : ℕ :=
  (partA D i).card

theorem aCount_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    aCount D i = (partA D i).card := by
  rfl

/-- Count `b_i = |B_i|`. -/
def bCount (D : PartiteMatchingPartition G r) (i : Fin r) : ℕ :=
  (partB D i).card

theorem bCount_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    bCount D i = (partB D i).card := by
  rfl

/-- Count `c_i = |C_i|`. -/
def cCount (D : PartiteMatchingPartition G r) (i : Fin r) : ℕ :=
  (partC D i).card

theorem cCount_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    cCount D i = (partC D i).card := by
  rfl

/-- Endpoints of `B_i` lying inside `P i` (`P_i ∩ V_i^B`). -/
def bLeftVerts (D : PartiteMatchingPartition G r) (i : Fin r) : Finset V :=
  D.P i ∩ edgeMatchingVerts (partB D i)

theorem bLeftVerts_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    bLeftVerts D i = D.P i ∩ edgeMatchingVerts (partB D i) := by
  rfl

@[simp]
theorem mem_bLeftVerts_iff {D : PartiteMatchingPartition G r} {i : Fin r} {v : V} :
    v ∈ bLeftVerts D i ↔ v ∈ D.P i ∧ ∃ e ∈ partB D i, v ∈ e := by
  simp [bLeftVerts_def]

/-- Endpoints of `B_i` lying outside `P i` (`V_i^B \ P_i`). -/
def bRightVerts (D : PartiteMatchingPartition G r) (i : Fin r) : Finset V :=
  edgeMatchingVerts (partB D i) \ D.P i

theorem bRightVerts_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    bRightVerts D i = edgeMatchingVerts (partB D i) \ D.P i := by
  rfl

@[simp]
theorem mem_bRightVerts_iff {D : PartiteMatchingPartition G r} {i : Fin r} {v : V} :
    v ∈ bRightVerts D i ↔ (∃ e ∈ partB D i, v ∈ e) ∧ v ∉ D.P i := by
  simp [bRightVerts_def]

/-- Extended neighborhood block `Q_i = P_i ∪ V_i^B`. -/
def partQ (D : PartiteMatchingPartition G r) (i : Fin r) : Finset V :=
  D.P i ∪ edgeMatchingVerts (partB D i)

theorem partQ_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partQ D i = D.P i ∪ edgeMatchingVerts (partB D i) := by
  rfl

@[simp]
theorem mem_partQ_iff {D : PartiteMatchingPartition G r} {i : Fin r} {v : V} :
    v ∈ partQ D i ↔ v ∈ D.P i ∨ ∃ e ∈ partB D i, v ∈ e := by
  simp [partQ_def]

/-- Remainder part `R_i = V_i \ (P_i ∪ V^M)`. -/
def partR (D : PartiteMatchingPartition G r) (i : Fin r) : Finset V :=
  D.VPart i \ (D.P i ∪ edgeMatchingVerts D.M)

theorem partR_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    partR D i = D.VPart i \ (D.P i ∪ edgeMatchingVerts D.M) := by
  rfl

@[simp]
theorem mem_partR_iff {D : PartiteMatchingPartition G r} {i : Fin r} {v : V} :
    v ∈ partR D i ↔ v ∈ D.VPart i ∧ v ∉ D.P i ∧ ∀ e ∈ D.M, v ∉ e := by
  simp only [partR_def, Finset.mem_sdiff, Finset.mem_union, mem_edgeMatchingVerts_iff,
    not_or, not_exists, not_and]

/-- Union `Q = ⋃ i, Q_i`. -/
def allQ (D : PartiteMatchingPartition G r) : Finset V :=
  Finset.univ.biUnion (partQ D)

theorem allQ_def (D : PartiteMatchingPartition G r) :
    allQ D = Finset.univ.biUnion (partQ D) := by
  rfl

@[simp]
theorem mem_allQ_iff {D : PartiteMatchingPartition G r} {v : V} :
    v ∈ allQ D ↔ ∃ i : Fin r, v ∈ partQ D i := by
  simp [allQ_def]

/-- Union `R = ⋃ i, R_i`. -/
def allR (D : PartiteMatchingPartition G r) : Finset V :=
  Finset.univ.biUnion (partR D)

theorem allR_def (D : PartiteMatchingPartition G r) :
    allR D = Finset.univ.biUnion (partR D) := by
  rfl

@[simp]
theorem mem_allR_iff {D : PartiteMatchingPartition G r} {v : V} :
    v ∈ allR D ↔ ∃ i : Fin r, v ∈ partR D i := by
  simp [allR_def]

/-- Remainder cardinality `κ_i = |R_i|`. -/
def κ (D : PartiteMatchingPartition G r) (i : Fin r) : ℕ :=
  (partR D i).card

theorem κ_def (D : PartiteMatchingPartition G r) (i : Fin r) :
    κ D i = (partR D i).card := by
  rfl

/-- Each `partM D i` is a subset of `D.M`. -/
theorem partM_subset (D : PartiteMatchingPartition G r) (i : Fin r) : partM D i ⊆ D.M :=
  Finset.filter_subset _ _

/-- The matching parts `partM D i` are pairwise disjoint. -/
theorem partM_disjoint (D : PartiteMatchingPartition G r) :
    Pairwise fun i j ↦ Disjoint (partM D i) (partM D j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro e hei hej
  induction e using Sym2.ind with | _ a b =>
  have ha_i : a ∈ D.VPart i := (mem_partM_iff.mp hei).2 a (Sym2.mem_mk_left a b)
  have ha_j : a ∈ D.VPart j := (mem_partM_iff.mp hej).2 a (Sym2.mem_mk_left a b)
  exact Finset.disjoint_left.mp (D.hV_disj hij) ha_i ha_j

/-- The union of `partM D i` over `i : Fin r` is `D.M`. -/
theorem biUnion_partM_eq (D : PartiteMatchingPartition G r) :
    (Finset.univ : Finset (Fin r)).biUnion (partM D) = D.M := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_partM_iff]
  constructor
  · rintro ⟨_, he, _⟩; exact he
  · intro he
    obtain ⟨i, hi⟩ := D.hM_int e he
    exact ⟨i, he, hi⟩

/-- The sizes of `partM D i` sum to `kCard D`. -/
theorem sum_card_partM (D : PartiteMatchingPartition G r) :
    (∑ i : Fin r, (partM D i).card) = kCard D := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ partM_disjoint D hij), biUnion_partM_eq, kCard_def]

/-- Every edge `e ∈ D.M` belongs to a unique `partM D i`. -/
theorem exists_unique_partOf_mem_M (D : PartiteMatchingPartition G r) {e : Sym2 V}
    (he : e ∈ D.M) : ∃! i : Fin r, e ∈ partM D i := by
  obtain ⟨i, hi⟩ := D.hM_int e he
  refine ⟨i, mem_partM_iff.mpr ⟨he, hi⟩, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (partM_disjoint D hne) hj (mem_partM_iff.mpr ⟨he, hi⟩)

/-- Unique part index `i : Fin r` containing a matching edge `e ∈ D.M`. -/
noncomputable def partOf (D : PartiteMatchingPartition G r) (e : Sym2 V) : Fin r :=
  if he : e ∈ D.M then (D.hM_int e he).choose
  else
    let e₀ := (Finset.card_pos.mp D.hk_pos).choose
    have he₀ : e₀ ∈ D.M := (Finset.card_pos.mp D.hk_pos).choose_spec
    (D.hM_int e₀ he₀).choose

theorem partOf_def (D : PartiteMatchingPartition G r) (e : Sym2 V) :
    partOf D e =
      if he : e ∈ D.M then (D.hM_int e he).choose
      else
        let e₀ := (Finset.card_pos.mp D.hk_pos).choose
        have he₀ : e₀ ∈ D.M := (Finset.card_pos.mp D.hk_pos).choose_spec
        (D.hM_int e₀ he₀).choose := by
  rfl

/-- An edge `e ∈ D.M` belongs to `partM D (partOf D e)`. -/
theorem mem_partM_partOf {D : PartiteMatchingPartition G r} {e : Sym2 V} (he : e ∈ D.M) :
    e ∈ partM D (partOf D e) := by
  rw [partOf_def]
  split_ifs
  exact mem_partM_iff.mpr ⟨he, (D.hM_int e he).choose_spec⟩

/-- If `e ∈ partM D i`, then `partOf D e = i`. -/
theorem partOf_eq_of_mem_partM {D : PartiteMatchingPartition G r} {e : Sym2 V} {i : Fin r}
    (he : e ∈ partM D i) : partOf D e = i := by
  have heM : e ∈ D.M := partM_subset D i he
  exact (exists_unique_partOf_mem_M D heM).unique (mem_partM_partOf heM) he

/-- `partA D i` is a subset of `partM D i`. -/
theorem partA_subset_partM (D : PartiteMatchingPartition G r) (i : Fin r) :
    partA D i ⊆ partM D i :=
  Finset.filter_subset _ _

/-- `partB D i` is a subset of `partM D i`. -/
theorem partB_subset_partM (D : PartiteMatchingPartition G r) (i : Fin r) :
    partB D i ⊆ partM D i :=
  Finset.filter_subset _ _

/-- `partC D i` is a subset of `partM D i`. -/
theorem partC_subset_partM (D : PartiteMatchingPartition G r) (i : Fin r) :
    partC D i ⊆ partM D i :=
  Finset.filter_subset _ _

/-- Every edge `e ∈ D.M` has two distinct endpoints (`e.toFinset.card = 2`). -/
theorem card_toFinset_of_mem_M {D : PartiteMatchingPartition G r} {e : Sym2 V} (he : e ∈ D.M) :
    e.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e (D.hM_match.not_isDiag he)

/-- The subcollections `partA D i`, `partB D i`, and `partC D i` are pairwise disjoint. -/
theorem partABC_pairwise_disjoint (D : PartiteMatchingPartition G r) (i : Fin r) :
    Disjoint (partA D i) (partB D i) ∧
      Disjoint (partA D i) (partC D i) ∧
      Disjoint (partB D i) (partC D i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e heA heB
    have h0 : (e.toFinset ∩ D.P i).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (mem_partA_iff.mp heA).2)
    have h1 : (e.toFinset ∩ D.P i).card = 1 := (mem_partB_iff.mp heB).2
    omega
  · rw [Finset.disjoint_left]
    intro e heA heC
    have hcard := card_toFinset_of_mem_M (partM_subset D i (partA_subset_partM D i heA))
    have hsub := (mem_partC_iff.mp heC).2
    have hdisj := (mem_partA_iff.mp heA).2
    have hemp : e.toFinset = ∅ := disjoint_self.mp (hdisj.mono_right hsub)
    rw [hemp, Finset.card_empty] at hcard
    omega
  · rw [Finset.disjoint_left]
    intro e heB heC
    have hcard := card_toFinset_of_mem_M (partM_subset D i (partB_subset_partM D i heB))
    have hinter : e.toFinset ∩ D.P i = e.toFinset :=
      Finset.inter_eq_left.mpr (mem_partC_iff.mp heC).2
    have h1 : (e.toFinset ∩ D.P i).card = 1 := (mem_partB_iff.mp heB).2
    rw [hinter, hcard] at h1
    omega

/-- Decomposition of `partM D i` into `partA D i`, `partB D i`, and `partC D i`. -/
theorem partM_eq_union_ABC (D : PartiteMatchingPartition G r) (i : Fin r) :
    partM D i = partA D i ∪ partB D i ∪ partC D i := by
  ext e
  constructor
  · intro he
    have hcard2 := card_toFinset_of_mem_M (partM_subset D i he)
    have hle : (e.toFinset ∩ D.P i).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hcard2
    rcases Nat.lt_trichotomy (e.toFinset ∩ D.P i).card 1 with h0 | h1 | h2
    · have hc0 : (e.toFinset ∩ D.P i).card = 0 := by omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_partA_iff.mpr
        ⟨he, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc0)⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_partB_iff.mpr ⟨he, h1⟩))
    · have hc2 : (e.toFinset ∩ D.P i).card = e.toFinset.card := by omega
      have heq : e.toFinset ∩ D.P i = e.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc2.ge
      exact Finset.mem_union_right _ (mem_partC_iff.mpr
        ⟨he, heq ▸ Finset.inter_subset_right⟩)
  · intro he
    rcases Finset.mem_union.mp he with heAB | heC
    · rcases Finset.mem_union.mp heAB with heA | heB
      · exact partA_subset_partM D i heA
      · exact partB_subset_partM D i heB
    · exact partC_subset_partM D i heC

/-- Cardinality partition `(partM D i).card = aCount D i + bCount D i + cCount D i`. -/
theorem card_partM_eq (D : PartiteMatchingPartition G r) (i : Fin r) :
    (partM D i).card = aCount D i + bCount D i + cCount D i := by
  have hdisj := partABC_pairwise_disjoint D i
  have hdisjAB_C : Disjoint (partA D i ∪ partB D i) (partC D i) :=
    Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩
  rw [partM_eq_union_ABC, Finset.card_union_of_disjoint hdisjAB_C,
    Finset.card_union_of_disjoint hdisj.1, aCount_def, bCount_def, cCount_def]

/-- Total count `∑ a_i + ∑ b_i + ∑ c_i = kCard D`. -/
theorem sum_abc_eq_kCard (D : PartiteMatchingPartition G r) :
    (∑ i : Fin r, aCount D i) + (∑ i : Fin r, bCount D i) + (∑ i : Fin r, cCount D i) =
      kCard D := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ i : Fin r, (aCount D i + bCount D i + cCount D i)
      = ∑ i : Fin r, (partM D i).card :=
        Finset.sum_congr rfl fun i _ ↦ (card_partM_eq D i).symm
    _ = kCard D := sum_card_partM D

private lemma card_sdiff_P_of_mem_partB {D : PartiteMatchingPartition G r} {i : Fin r}
    {e : Sym2 V} (he : e ∈ partB D i) : (e.toFinset \ D.P i).card = 1 := by
  have hcard2 := card_toFinset_of_mem_M (partM_subset D i (partB_subset_partM D i he))
  have hinter : (e.toFinset ∩ D.P i).card = 1 := (mem_partB_iff.mp he).2
  have hsum := Finset.card_sdiff_add_card_inter e.toFinset (D.P i)
  omega

/-- The left endpoints of `partB D i` have cardinality `bCount D i`. -/
theorem card_bLeftVerts (D : PartiteMatchingPartition G r) (i : Fin r) :
    (bLeftVerts D i).card = bCount D i := by
  rw [bCount_def]
  refine (Finset.card_bij
    (fun e he ↦ (Finset.card_eq_one.mp (mem_partB_iff.mp he).2).choose)
    ?_ ?_ ?_).symm
  · intro e he
    have hv : _ ∈ e.toFinset ∩ D.P i :=
      (Finset.card_eq_one.mp (mem_partB_iff.mp he).2).choose_spec ▸ Finset.mem_singleton_self _
    rw [Finset.mem_inter, Sym2.mem_toFinset] at hv
    exact mem_bLeftVerts_iff.mpr ⟨hv.2, e, he, hv.1⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hv₁ : _ ∈ e₁.toFinset ∩ D.P i :=
      (Finset.card_eq_one.mp (mem_partB_iff.mp he₁).2).choose_spec ▸ Finset.mem_singleton_self _
    have hv₂ : _ ∈ e₂.toFinset ∩ D.P i :=
      (Finset.card_eq_one.mp (mem_partB_iff.mp he₂).2).choose_spec ▸ Finset.mem_singleton_self _
    rw [Finset.mem_inter, Sym2.mem_toFinset] at hv₁ hv₂
    exact D.hM_match.eq_of_mem (partM_subset D i (partB_subset_partM D i he₁))
      (partM_subset D i (partB_subset_partM D i he₂)) hv₁.1 (heq ▸ hv₂.1)
  · intro v hv
    obtain ⟨hvP, e, heB, hve⟩ := mem_bLeftVerts_iff.mp hv
    refine ⟨e, heB, ?_⟩
    have hv_mem : v ∈ e.toFinset ∩ D.P i := Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hve, hvP⟩
    have hsing := (Finset.card_eq_one.mp (mem_partB_iff.mp heB).2).choose_spec
    rw [hsing, Finset.mem_singleton] at hv_mem
    exact hv_mem.symm

/-- The right endpoints of `partB D i` have cardinality `bCount D i`. -/
theorem card_bRightVerts (D : PartiteMatchingPartition G r) (i : Fin r) :
    (bRightVerts D i).card = bCount D i := by
  rw [bCount_def]
  refine (Finset.card_bij
    (fun e he ↦ (Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB he)).choose)
    ?_ ?_ ?_).symm
  · intro e he
    have hw : _ ∈ e.toFinset \ D.P i :=
      (Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB he)).choose_spec ▸
        Finset.mem_singleton_self _
    rw [Finset.mem_sdiff, Sym2.mem_toFinset] at hw
    exact mem_bRightVerts_iff.mpr ⟨⟨e, he, hw.1⟩, hw.2⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hw₁ : _ ∈ e₁.toFinset \ D.P i :=
      (Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB he₁)).choose_spec ▸
        Finset.mem_singleton_self _
    have hw₂ : _ ∈ e₂.toFinset \ D.P i :=
      (Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB he₂)).choose_spec ▸
        Finset.mem_singleton_self _
    rw [Finset.mem_sdiff, Sym2.mem_toFinset] at hw₁ hw₂
    exact D.hM_match.eq_of_mem (partM_subset D i (partB_subset_partM D i he₁))
      (partM_subset D i (partB_subset_partM D i he₂)) hw₁.1 (heq ▸ hw₂.1)
  · intro w hw
    obtain ⟨⟨e, heB, hwe⟩, hwP⟩ := mem_bRightVerts_iff.mp hw
    refine ⟨e, heB, ?_⟩
    have hw_mem : w ∈ e.toFinset \ D.P i := Finset.mem_sdiff.mpr ⟨Sym2.mem_toFinset.mpr hwe, hwP⟩
    have hsing := (Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB heB)).choose_spec
    rw [hsing, Finset.mem_singleton] at hw_mem
    exact hw_mem.symm

omit [Fintype V] [DecidableEq V] in
private lemma eq_mk_of_mem_of_ne {a b : V} {e : Sym2 V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    e = s(a, b) := by
  induction e using Sym2.ind with | _ x y =>
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hab rfl).elim

/-- Every `v ∈ bLeftVerts D i` pairs uniquely with a vertex in `bRightVerts D i`. -/
theorem exists_unique_bRight_of_mem_bLeft {D : PartiteMatchingPartition G r} {i : Fin r} {v : V}
    (hv : v ∈ bLeftVerts D i) :
    ∃! w : V, w ∈ bRightVerts D i ∧ s(v, w) ∈ partB D i := by
  obtain ⟨hvP, e, heB, hve⟩ := mem_bLeftVerts_iff.mp hv
  obtain ⟨w, hsing⟩ := Finset.card_eq_one.mp (card_sdiff_P_of_mem_partB heB)
  have hw_mem : w ∈ e.toFinset \ D.P i := hsing ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff, Sym2.mem_toFinset] at hw_mem
  have hvw : v ≠ w := fun h ↦ hw_mem.2 (h ▸ hvP)
  have he_eq : e = s(v, w) := eq_mk_of_mem_of_ne hve hw_mem.1 hvw
  refine ⟨w, ⟨mem_bRightVerts_iff.mpr ⟨⟨e, heB, hw_mem.1⟩, hw_mem.2⟩, he_eq ▸ heB⟩, ?_⟩
  intro w' ⟨hw'R, hsw'⟩
  have he_eq' : s(v, w') = e :=
    D.hM_match.eq_of_mem (partM_subset D i (partB_subset_partM D i hsw'))
      (partM_subset D i (partB_subset_partM D i heB)) (Sym2.mem_mk_left v w') hve
  have hw'_mem : w' ∈ e.toFinset \ D.P i :=
    Finset.mem_sdiff.mpr ⟨Sym2.mem_toFinset.mpr (he_eq' ▸ Sym2.mem_mk_right v w'),
      (mem_bRightVerts_iff.mp hw'R).2⟩
  rw [hsing, Finset.mem_singleton] at hw'_mem
  exact hw'_mem

/-- Every `w ∈ bRightVerts D i` pairs uniquely with a vertex in `bLeftVerts D i`. -/
theorem exists_unique_bLeft_of_mem_bRight {D : PartiteMatchingPartition G r} {i : Fin r} {w : V}
    (hw : w ∈ bRightVerts D i) :
    ∃! v : V, v ∈ bLeftVerts D i ∧ s(v, w) ∈ partB D i := by
  obtain ⟨⟨e, heB, hwe⟩, hwP⟩ := mem_bRightVerts_iff.mp hw
  obtain ⟨v, hsing⟩ := Finset.card_eq_one.mp (mem_partB_iff.mp heB).2
  have hv_mem : v ∈ e.toFinset ∩ D.P i := hsing ▸ Finset.mem_singleton_self v
  rw [Finset.mem_inter, Sym2.mem_toFinset] at hv_mem
  have hvw : v ≠ w := fun h ↦ hwP (h ▸ hv_mem.2)
  have he_eq : e = s(v, w) := eq_mk_of_mem_of_ne hv_mem.1 hwe hvw
  refine ⟨v, ⟨mem_bLeftVerts_iff.mpr ⟨hv_mem.2, e, heB, hv_mem.1⟩, he_eq ▸ heB⟩, ?_⟩
  intro v' ⟨hv'L, hsv'⟩
  have he_eq' : s(v', w) = e :=
    D.hM_match.eq_of_mem (partM_subset D i (partB_subset_partM D i hsv'))
      (partM_subset D i (partB_subset_partM D i heB)) (Sym2.mem_mk_right v' w) hwe
  have hv'_mem : v' ∈ e.toFinset ∩ D.P i :=
    Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr (he_eq' ▸ Sym2.mem_mk_left v' w),
      (mem_bLeftVerts_iff.mp hv'L).1⟩
  rw [hsing, Finset.mem_singleton] at hv'_mem
  exact hv'_mem

/-- Unique partner in `bRightVerts D i` of a vertex `v ∈ bLeftVerts D i` (else `v`). -/
noncomputable def bLeftToRight (D : PartiteMatchingPartition G r) (i : Fin r) (v : V) : V :=
  if hv : v ∈ bLeftVerts D i then (exists_unique_bRight_of_mem_bLeft hv).choose else v

theorem bLeftToRight_def (D : PartiteMatchingPartition G r) (i : Fin r) (v : V) :
    bLeftToRight D i v =
      if hv : v ∈ bLeftVerts D i then (exists_unique_bRight_of_mem_bLeft hv).choose else v := by
  rfl

/-- `bLeftToRight D i v` lies in `bRightVerts D i` when `v ∈ bLeftVerts D i`. -/
theorem bLeftToRight_mem {D : PartiteMatchingPartition G r} {i : Fin r} {v : V}
    (hv : v ∈ bLeftVerts D i) : bLeftToRight D i v ∈ bRightVerts D i := by
  rw [bLeftToRight_def]
  split_ifs
  exact (exists_unique_bRight_of_mem_bLeft hv).choose_spec.1.1

/-- For `v ∈ bLeftVerts D i`, the edge `s(v, bLeftToRight D i v)` belongs to `partB D i`. -/
theorem bPair_mem_partB {D : PartiteMatchingPartition G r} {i : Fin r} {v : V}
    (hv : v ∈ bLeftVerts D i) : s(v, bLeftToRight D i v) ∈ partB D i := by
  rw [bLeftToRight_def]
  split_ifs
  exact (exists_unique_bRight_of_mem_bLeft hv).choose_spec.1.2

/-- For `v ∈ bLeftVerts D i`, `G.Adj v (bLeftToRight D i v)`. -/
theorem bLeftToRight_adj {D : PartiteMatchingPartition G r} {i : Fin r} {v : V}
    (hv : v ∈ bLeftVerts D i) : G.Adj v (bLeftToRight D i v) :=
  G.mem_edgeSet.mp
    (D.hM_match.1 (partM_subset D i (partB_subset_partM D i (bPair_mem_partB hv))))

/-- `bLeftToRight D i` is injective on `bLeftVerts D i`. -/
theorem bLeftToRight_injOn (D : PartiteMatchingPartition G r) (i : Fin r) :
    Set.InjOn (bLeftToRight D i) (bLeftVerts D i : Set V) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hw := bLeftToRight_mem hv₁
  have h1 := bPair_mem_partB hv₁
  have h2 := heq ▸ bPair_mem_partB hv₂
  exact (exists_unique_bLeft_of_mem_bRight hw).unique ⟨hv₁, h1⟩ ⟨hv₂, h2⟩

/-- `bLeftVerts D i` is contained in `D.P i`. -/
theorem bLeftVerts_subset_P (D : PartiteMatchingPartition G r) (i : Fin r) :
    bLeftVerts D i ⊆ D.P i := by
  rw [bLeftVerts_def]
  exact Finset.inter_subset_left

/-- Disjoint decomposition `partQ D i = D.P i ∪ bRightVerts D i`. -/
theorem partQ_eq_P_union_bRight (D : PartiteMatchingPartition G r) (i : Fin r) :
    partQ D i = D.P i ∪ bRightVerts D i := by
  rw [partQ_def, bRightVerts_def, Finset.union_sdiff_self_eq_union]

/-- `D.P i` and `bRightVerts D i` are disjoint. -/
theorem disjoint_P_bRightVerts (D : PartiteMatchingPartition G r) (i : Fin r) :
    Disjoint (D.P i) (bRightVerts D i) := by
  rw [bRightVerts_def]
  exact disjoint_sdiff_self_right

/-- Cardinality `(partQ D i).card = D.Δ + bCount D i`. -/
theorem card_partQ (D : PartiteMatchingPartition G r) (i : Fin r) :
    (partQ D i).card = D.Δ + bCount D i := by
  rw [partQ_eq_P_union_bRight, Finset.card_union_of_disjoint (disjoint_P_bRightVerts D i),
    D.hP_card i, card_bRightVerts]

/-- `D.P i` is contained in `partQ D i`. -/
theorem P_subset_partQ (D : PartiteMatchingPartition G r) (i : Fin r) : D.P i ⊆ partQ D i := by
  rw [partQ_def]
  exact Finset.subset_union_left

/-- `bLeftVerts D i` is contained in `partQ D i`. -/
theorem bLeftVerts_subset_partQ (D : PartiteMatchingPartition G r) (i : Fin r) :
    bLeftVerts D i ⊆ partQ D i :=
  (bLeftVerts_subset_P D i).trans (P_subset_partQ D i)

/-- `bRightVerts D i` is contained in `partQ D i`. -/
theorem bRightVerts_subset_partQ (D : PartiteMatchingPartition G r) (i : Fin r) :
    bRightVerts D i ⊆ partQ D i := by
  rw [partQ_eq_P_union_bRight]
  exact Finset.subset_union_right

private lemma edgeMatchingVerts_partM_subset_VPart (D : PartiteMatchingPartition G r)
    (i : Fin r) : edgeMatchingVerts (partM D i) ⊆ D.VPart i := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
  exact (mem_partM_iff.mp he).2 v hve

/-- `partQ D i` is contained in `D.VPart i`. -/
theorem partQ_subset_VPart (D : PartiteMatchingPartition G r) (i : Fin r) :
    partQ D i ⊆ D.VPart i := by
  rw [partQ_def]
  refine Finset.union_subset ((D.hP_sub i).trans Finset.inter_subset_right) ?_
  intro v hv
  obtain ⟨e, heB, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
  exact edgeMatchingVerts_partM_subset_VPart D i
    (mem_edgeMatchingVerts_iff.mpr ⟨e, partB_subset_partM D i heB, hve⟩)

/-- The sets `partQ D i` are pairwise disjoint. -/
theorem partQ_disjoint (D : PartiteMatchingPartition G r) :
    Pairwise fun i j ↦ Disjoint (partQ D i) (partQ D j) :=
  fun _ _ hij ↦ (D.hV_disj hij).mono (partQ_subset_VPart D _) (partQ_subset_VPart D _)

/-- `partR D i` is contained in `D.VPart i`. -/
theorem partR_subset_VPart (D : PartiteMatchingPartition G r) (i : Fin r) :
    partR D i ⊆ D.VPart i :=
  Finset.sdiff_subset

/-- The sets `partR D i` are pairwise disjoint. -/
theorem partR_disjoint (D : PartiteMatchingPartition G r) :
    Pairwise fun i j ↦ Disjoint (partR D i) (partR D j) :=
  fun _ _ hij ↦ (D.hV_disj hij).mono (partR_subset_VPart D _) (partR_subset_VPart D _)

/-- `partQ D i` and `partR D j` are disjoint for all `i, j`. -/
theorem disjoint_partQ_partR (D : PartiteMatchingPartition G r) (i j : Fin r) :
    Disjoint (partQ D i) (partR D j) := by
  by_cases hij : i = j
  · subst hij
    rw [Finset.disjoint_left]
    intro v hvQ hvR
    rcases mem_partQ_iff.mp hvQ with hvP | ⟨e, heB, hve⟩
    · exact (mem_partR_iff.mp hvR).2.1 hvP
    · exact (mem_partR_iff.mp hvR).2.2 e (partM_subset D i (partB_subset_partM D i heB)) hve
  · exact (D.hV_disj hij).mono (partQ_subset_VPart D i) (partR_subset_VPart D j)

/-- `allQ D` and `allR D` are disjoint. -/
theorem disjoint_allQ_allR (D : PartiteMatchingPartition G r) :
    Disjoint (allQ D) (allR D) := by
  rw [allQ_def, allR_def, Finset.disjoint_biUnion_left]
  intro i _
  rw [Finset.disjoint_biUnion_right]
  intro j _
  exact disjoint_partQ_partR D i j

/-- `edgeMatchingVerts D.M` is disjoint from `partR D i`. -/
theorem disjoint_edgeMatchingVerts_partR (D : PartiteMatchingPartition G r) (i : Fin r) :
    Disjoint (edgeMatchingVerts D.M) (partR D i) := by
  rw [Finset.disjoint_left]
  intro v hvM hvR
  obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hvM
  exact (mem_partR_iff.mp hvR).2.2 e heM hve

/-- `edgeMatchingVerts (partA D i)` is disjoint from `allQ D`. -/
theorem disjoint_edgeMatchingVerts_partA_allQ (D : PartiteMatchingPartition G r) (i : Fin r) :
    Disjoint (edgeMatchingVerts (partA D i)) (allQ D) := by
  rw [allQ_def, Finset.disjoint_biUnion_right]
  intro j _
  rw [Finset.disjoint_left]
  intro v hvA hvQ
  obtain ⟨e₁, he₁A, hve₁⟩ := mem_edgeMatchingVerts_iff.mp hvA
  have hv_i : v ∈ D.VPart i := (mem_partM_iff.mp (partA_subset_partM D i he₁A)).2 v hve₁
  have hv_j : v ∈ D.VPart j := partQ_subset_VPart D j hvQ
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (D.hV_disj hne) hv_i hv_j
  subst hij
  rcases mem_partQ_iff.mp hvQ with hvP | ⟨e₂, he₂B, hve₂⟩
  · exact Finset.disjoint_left.mp (mem_partA_iff.mp he₁A).2
      (Sym2.mem_toFinset.mpr hve₁) hvP
  · have heq := D.hM_match.eq_of_mem
      (partM_subset D i (partA_subset_partM D i he₁A))
      (partM_subset D i (partB_subset_partM D i he₂B)) hve₁ hve₂
    exact Finset.disjoint_left.mp (partABC_pairwise_disjoint D i).1 he₁A (heq ▸ he₂B)

/-- Disjoint decomposition `D.VPart i = edgeMatchingVerts (partA D i) ∪ partQ D i ∪ partR D i`.
-/
theorem VPart_eq_union_AQR (D : PartiteMatchingPartition G r) (i : Fin r) :
    D.VPart i = edgeMatchingVerts (partA D i) ∪ partQ D i ∪ partR D i := by
  ext v
  constructor
  · intro hvV
    by_cases hvP : v ∈ D.P i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (P_subset_partQ D i hvP))
    · by_cases hvM : v ∈ edgeMatchingVerts D.M
      · obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hvM
        have heMi : e ∈ partM D i := by
          obtain ⟨j, hj⟩ := D.hM_int e heM
          have hvj : v ∈ D.VPart j := hj v hve
          have hij : i = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (D.hV_disj hne) hvV hvj
          exact mem_partM_iff.mpr ⟨heM, hij ▸ hj⟩
        rw [partM_eq_union_ABC] at heMi
        rcases Finset.mem_union.mp heMi with heAB | heC
        · rcases Finset.mem_union.mp heAB with heA | heB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (mem_edgeMatchingVerts_iff.mpr ⟨e, heA, hve⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_partQ_iff.mpr (Or.inr ⟨e, heB, hve⟩)))
        · exact False.elim (hvP ((mem_partC_iff.mp heC).2 (Sym2.mem_toFinset.mpr hve)))
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hvV, fun h ↦ (Finset.mem_union.mp h).elim hvP hvM⟩)
  · intro hv
    rcases Finset.mem_union.mp hv with hvAQ | hvR
    · rcases Finset.mem_union.mp hvAQ with hvA | hvQ
      · obtain ⟨e, heA, hve⟩ := mem_edgeMatchingVerts_iff.mp hvA
        exact (mem_partM_iff.mp (partA_subset_partM D i heA)).2 v hve
      · exact partQ_subset_VPart D i hvQ
    · exact partR_subset_VPart D i hvR

/-- Cardinality formula `(D.VPart i).card = κ D i + D.Δ + 2 * aCount D i + bCount D i`. -/
theorem card_VPart_eq (D : PartiteMatchingPartition G r) (i : Fin r) :
    (D.VPart i).card = κ D i + D.Δ + 2 * aCount D i + bCount D i := by
  have hAQ : Disjoint (edgeMatchingVerts (partA D i)) (partQ D i) :=
    (disjoint_edgeMatchingVerts_partA_allQ D i).mono_right
      (Finset.subset_biUnion_of_mem (partQ D) (Finset.mem_univ i))
  have hAR : Disjoint (edgeMatchingVerts (partA D i)) (partR D i) :=
    (disjoint_edgeMatchingVerts_partR D i).mono_left fun v hv ↦ by
      obtain ⟨e, heA, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
      exact mem_edgeMatchingVerts_iff.mpr ⟨e, partM_subset D i (partA_subset_partM D i heA), hve⟩
  have hQR : Disjoint (partQ D i) (partR D i) := disjoint_partQ_partR D i i
  have hAQR : Disjoint (edgeMatchingVerts (partA D i) ∪ partQ D i) (partR D i) :=
    Finset.disjoint_union_left.mpr ⟨hAR, hQR⟩
  have hMatchA : G.IsMatchingSet (partA D i : Set (Sym2 V)) :=
    D.hM_match.mono fun e he ↦ partM_subset D i (partA_subset_partM D i he)
  have hcardA : (edgeMatchingVerts (partA D i)).card = 2 * aCount D i := by
    rw [hMatchA.card_edgeMatchingVerts, aCount_def]
  conv_lhs => rw [VPart_eq_union_AQR D i]
  rw [Finset.card_union_of_disjoint hAQR, Finset.card_union_of_disjoint hAQ,
    hcardA, card_partQ D i, κ_def]
  ring

/-- Monotonicity of remainder sizes `κ D`. -/
theorem κ_mono (D : PartiteMatchingPartition G r) : Monotone (κ D) :=
  D.hκ_mono

/-- Remainder bound `4 * D.Δ ≤ κ D i`. -/
theorem four_mul_Δ_le_κ (D : PartiteMatchingPartition G r) (i : Fin r) :
    4 * D.Δ ≤ κ D i :=
  D.hκ_ge i

/-- Remainder bound `24 * kCard D ≤ κ D i`. -/
theorem twenty_four_mul_k_le_κ (D : PartiteMatchingPartition G r) (i : Fin r) :
    24 * kCard D ≤ κ D i := by
  have h1 := four_mul_Δ_le_κ D i
  have h2 := D.hΔ_ge
  rw [kCard_def]
  omega

/-- The sets `D.P i` are pairwise disjoint. -/
theorem P_disjoint (D : PartiteMatchingPartition G r) :
    Pairwise fun i j ↦ Disjoint (D.P i) (D.P j) :=
  fun _ _ hij ↦ (D.hV_disj hij).mono
    ((D.hP_sub _).trans Finset.inter_subset_right)
    ((D.hP_sub _).trans Finset.inter_subset_right)

/-- If `G` is `K_{r+1}`-free, then `G` induced on `⋃ i, D.P i` is `K_r`-free. -/
theorem P_cliqueFree_of_cliqueFree (D : PartiteMatchingPartition G r)
    (hcf : G.CliqueFree (r + 1)) :
    (G.induce (((Finset.univ : Finset (Fin r)).biUnion D.P : Finset V) : Set V)).CliqueFree
      r := by
  intro C hC
  let C' : Finset V := insert D.u (C.image Subtype.val)
  have hu_not : D.u ∉ C.image Subtype.val := by
    rw [Finset.mem_image]
    rintro ⟨w, _, hwu⟩
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (hwu ▸ Finset.mem_coe.mp w.2)
    have hadj : G.Adj D.u D.u := (G.mem_neighborFinset D.u D.u).mp
      (Finset.mem_inter.mp (D.hP_sub i hwi)).1
    exact G.loopless.irrefl D.u hadj
  have hC' : G.IsNClique (r + 1) C' := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [C', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact (hxy rfl).elim
      · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp y'.2)
        exact (G.mem_neighborFinset D.u y'.1).mp (Finset.mem_inter.mp (D.hP_sub i hwi)).1
      · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp x'.2)
        exact ((G.mem_neighborFinset D.u x'.1).mp (Finset.mem_inter.mp (D.hP_sub i hwi)).1).symm
      · exact hC.1 hx' hy' (fun h ↦ hxy (congrArg Subtype.val h))
    · rw [Finset.card_insert_of_notMem hu_not,
        Finset.card_image_of_injective _ Subtype.val_injective, hC.2]
  exact hcf C' hC'

end Decomposition

/-! ### 2. Candidate `CPR_r` Graph `G*` -/

section CandidateCPR

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}

/-- Part sizes `n_1, ..., n_r` (0-indexed) of the candidate `CPR_r` graph
`G* = L_r[k, Δ, Δ, n_1, ..., n_r]`. -/
def candidateN (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) (i : Fin r) : ℕ :=
  if i.1 = 0 then κ D i + aCount D i - cCount D i
  else if i.1 = 1 then
    κ D i + aCount D ⟨0, by omega⟩ + bCount D ⟨0, by omega⟩ + cCount D ⟨0, by omega⟩ +
      2 * aCount D i + bCount D i - kCard D
  else κ D i + D.Δ + 2 * aCount D i + bCount D i

theorem candidateN_def (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) (i : Fin r) :
    candidateN D hr i =
      if i.1 = 0 then κ D i + aCount D i - cCount D i
      else if i.1 = 1 then
        κ D i + aCount D ⟨0, by omega⟩ + bCount D ⟨0, by omega⟩ + cCount D ⟨0, by omega⟩ +
          2 * aCount D i + bCount D i - kCard D
      else κ D i + D.Δ + 2 * aCount D i + bCount D i := by
  rfl

@[simp]
theorem candidateN_zero (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    candidateN D hr ⟨0, by omega⟩ =
      κ D ⟨0, by omega⟩ + aCount D ⟨0, by omega⟩ - cCount D ⟨0, by omega⟩ := by
  simp [candidateN_def]

@[simp]
theorem candidateN_one (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    candidateN D hr ⟨1, by omega⟩ =
      κ D ⟨1, by omega⟩ + aCount D ⟨0, by omega⟩ + bCount D ⟨0, by omega⟩ +
        cCount D ⟨0, by omega⟩ + 2 * aCount D ⟨1, by omega⟩ + bCount D ⟨1, by omega⟩ -
        kCard D := by
  simp [candidateN_def]

@[simp]
theorem candidateN_ge_two (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) {i : Fin r}
    (hi : 2 ≤ i.1) :
    candidateN D hr i = κ D i + D.Δ + 2 * aCount D i + bCount D i := by
  have h0 : i.1 ≠ 0 := by omega
  have h1 : i.1 ≠ 1 := by omega
  simp [candidateN_def, h0, h1]

/-- `cCount D ⟨0, ...⟩` is at most `κ D ⟨0, ...⟩`. -/
theorem cCount_le_κ_zero (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    cCount D ⟨0, by omega⟩ ≤ κ D ⟨0, by omega⟩ := by
  have hc_le : cCount D ⟨0, by omega⟩ ≤ kCard D := by
    rw [cCount_def, kCard_def]
    exact Finset.card_le_card ((partC_subset_partM D _).trans (partM_subset D _))
  exact hc_le.trans ((twenty_four_mul_k_le_κ D ⟨0, by omega⟩).trans' (by omega))

/-- `kCard D` is at most `κ D ⟨1, ...⟩`. -/
theorem kCard_le_κ_one (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    kCard D ≤ κ D ⟨1, by omega⟩ :=
  (twenty_four_mul_k_le_κ D ⟨1, by omega⟩).trans' (by omega)

/-- The candidate part sizes `candidateN D hr` satisfy `IsCPR (kCard D) D.Δ`. -/
theorem isCPR_candidateN (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    IsCPR (kCard D) D.Δ (candidateN D hr) := by
  refine ⟨by have := D.hΔ_ge; have := D.hk_pos; rw [kCard_def]; omega, fun i ↦ ?_⟩
  have hr0 : 0 < r := by omega
  have hr1 : 1 < r := by omega
  rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
  · have hi : i = ⟨0, hr0⟩ := Fin.ext (Nat.lt_one_iff.mp hi0)
    rw [hi, candidateN_zero]
    have h4 := four_mul_Δ_le_κ D ⟨0, hr0⟩
    have hc : cCount D ⟨0, hr0⟩ ≤ D.Δ := by
      have hc_le : cCount D ⟨0, hr0⟩ ≤ kCard D := by
        rw [cCount_def, kCard_def]
        exact Finset.card_le_card ((partC_subset_partM D _).trans (partM_subset D _))
      have hkΔ := D.hΔ_ge
      rw [kCard_def] at hc_le
      omega
    omega
  · have hi : i = ⟨1, hr1⟩ := Fin.ext hi1
    rw [hi, candidateN_one]
    have h4 := four_mul_Δ_le_κ D ⟨1, hr1⟩
    have hkΔ := D.hΔ_ge
    rw [kCard_def]
    omega
  · rw [candidateN_ge_two D hr hi2]
    omega

/-- The total vertex count of the candidate `CPR_r` graph equals `Fintype.card V`. -/
theorem card_candidateN_eq (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    kCard D + 2 * D.Δ + ∑ i : Fin r, candidateN D hr i = Fintype.card V := by
  rw [sum_fin_split_two hr (candidateN D hr)]
  have hc0 := cCount_le_κ_zero D hr
  have hk1 := kCard_le_κ_one D hr
  have hn0 : candidateN D hr ⟨0, by omega⟩ =
      κ D ⟨0, by omega⟩ + aCount D ⟨0, by omega⟩ - cCount D ⟨0, by omega⟩ :=
    candidateN_zero D hr
  have hn1 : candidateN D hr ⟨1, by omega⟩ =
      κ D ⟨1, by omega⟩ + aCount D ⟨0, by omega⟩ + bCount D ⟨0, by omega⟩ +
        cCount D ⟨0, by omega⟩ + 2 * aCount D ⟨1, by omega⟩ + bCount D ⟨1, by omega⟩ -
        kCard D :=
    candidateN_one D hr
  have htail :
      (∑ i : Fin r, if 2 ≤ i.1 then candidateN D hr i else 0) =
        ∑ i : Fin r, if 2 ≤ i.1 then (D.VPart i).card else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [candidateN_ge_two D hr hi, card_VPart_eq]
    · rfl
  have hV0 := card_VPart_eq D ⟨0, by omega⟩
  have hV1 := card_VPart_eq D ⟨1, by omega⟩
  have hsumV : (∑ i : Fin r, (D.VPart i).card) = Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ D.hV_disj hij), D.hV_cov, Finset.card_univ]
  rw [sum_fin_split_two hr (fun i ↦ (D.VPart i).card)] at hsumV
  omega

/-- Candidate `CPR_r` graph `G*` on `Fin (Fintype.card V)`. -/
noncomputable def candidateGraph (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    SimpleGraph (Fin (Fintype.card V)) :=
  cprGraphOnFin hr (kCard D) D.Δ (candidateN D hr) (card_candidateN_eq D hr)

theorem candidateGraph_def (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    candidateGraph D hr =
      cprGraphOnFin hr (kCard D) D.Δ (candidateN D hr) (card_candidateN_eq D hr) := by
  rfl

/-- `candidateGraph D hr` satisfies `IsCPRGraph r`. -/
theorem isCPRGraph_candidateGraph (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    IsCPRGraph r (candidateGraph D hr) :=
  isCPRGraph_cprGraphOnFin hr (isCPR_candidateN D hr) (card_candidateN_eq D hr)

private lemma partiteDist_le_sum_induce {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] {r' : ℕ} (VPart : Fin r' → Finset V')
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (hV_cov : (Finset.univ : Finset (Fin r')).biUnion VPart = Finset.univ) :
    G'.partiteDist r' ≤ ∑ i : Fin r', (G'.induce (VPart i : Set V')).edgeFinset.card := by
  let c : V' → Fin r' := fun v ↦
    (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v)).choose
  have hc_mem : ∀ v : V', v ∈ VPart (c v) := fun v ↦
    (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v)).choose_spec.2
  have hc_iff : ∀ i : Fin r', ∀ v : V', c v = i ↔ v ∈ VPart i := fun i v ↦ by
    refine ⟨fun h ↦ h ▸ hc_mem v, fun hv ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hV_disj hne) (hc_mem v) hv
  have hind_eq : ∀ i : Fin r',
      (G'.induce ({v : V' | c v = i} : Set V')).edgeFinset.card =
        (G'.induce (VPart i : Set V')).edgeFinset.card := fun i ↦ by
    have hset : ({v : V' | c v = i} : Set V') = (VPart i : Set V') := Set.ext (hc_iff i)
    exact SimpleGraph.Iso.card_edgeFinset_eq
      ⟨⟨fun x ↦ ⟨x.1, hset ▸ x.2⟩, fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hmono := G'.card_monoEdges_eq_sum_induce c
  simp_rw [hind_eq] at hmono
  exact (G'.partiteDist_le_card_monoEdges c).trans_eq hmono

/-- The `r`-partite edit distance of `candidateGraph D hr` equals `kCard D * D.Δ`. -/
theorem partiteDist_candidateGraph (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    (candidateGraph D hr).partiteDist r = kCard D * D.Δ := by
  rw [candidateGraph_def, partiteDist_cprGraphOnFin hr (isCPR_candidateN D hr)
    (card_candidateN_eq D hr)]

/-- `G.partiteDist r ≤ (candidateGraph D hr).partiteDist r`. -/
theorem partiteDist_le_candidateGraph (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) :
    G.partiteDist r ≤ (candidateGraph D hr).partiteDist r := by
  rw [partiteDist_candidateGraph D hr, kCard_def]
  exact (partiteDist_le_sum_induce G D.VPart D.hV_disj D.hV_cov).trans D.he_int_le

/-- Edge count of `candidateGraph D hr` equals that of
`cprGraph r (kCard D) D.Δ (candidateN D hr)`. -/
theorem card_edgeFinset_candidateGraph_eq (D : PartiteMatchingPartition G r) (hr : 2 ≤ r)
    [DecidableRel (candidateGraph D hr).Adj] :
    (candidateGraph D hr).edgeFinset.card =
      (cprGraph r (kCard D) D.Δ (candidateN D hr)).edgeFinset.card := by
  classical
  convert card_edgeFinset_cprGraphOnFin hr (kCard D) D.Δ (candidateN D hr)
    (card_candidateN_eq D hr)
  exact candidateGraph_def D hr

end CandidateCPR

/-! ### 3. Construction from `Structure.lean` (`exists_partiteMatchingPartition_of_structure`) -/

private lemma card_internalGraph_eq_sum_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V)
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∧ ∃ i : Fin r, x ∈ VPart i ∧ y ∈ VPart i) :
    H.edgeFinset.card = ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card := by
  classical
  let emb (i : Fin r) : Sym2 (VPart i : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]⟩
  let Ei (i : Fin r) : Finset (Sym2 V) :=
    (G.induce (VPart i : Set V)).edgeFinset.map (emb i)
  have hEi_disj : Pairwise fun i j ↦ Disjoint (Ei i) (Ei j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp hei
    obtain ⟨e₂, _, he₂⟩ := Finset.mem_map.mp hej
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    change Sym2.map Subtype.val s(a₂, b₂) = Sym2.map Subtype.val s(a₁, b₁) at he₂
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at he₂
    rcases he₂ with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp (hV_disj hij) a₁.2 (h1 ▸ a₂.2)
    · exact Finset.disjoint_left.mp (hV_disj hij) b₁.2 (h1 ▸ a₂.2)
  have hbi : (Finset.univ : Finset (Fin r)).biUnion Ei = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ei, Finset.mem_map,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨i, e', he', heq⟩
      induction e' using Sym2.ind with | _ a b =>
      rw [(G.induce (VPart i : Set V)).mem_edgeSet] at he'
      change Sym2.map Subtype.val s(a, b) = s(x, y) at heq
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hH_adj a.1 b.1).mpr ⟨he', i, a.2, b.2⟩
      · exact (hH_adj b.1 a.1).mpr ⟨he'.symm, i, b.2, a.2⟩
    · intro hxy
      obtain ⟨hadj, i, hx, hy⟩ := (hH_adj x y).mp hxy
      exact ⟨i, s(⟨x, hx⟩, ⟨y, hy⟩),
        (G.induce (VPart i : Set V)).mem_edgeSet.mpr hadj, rfl⟩
  rw [← hbi, Finset.card_biUnion (fun i _ j _ hij ↦ hEi_disj hij)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map (emb i)

private lemma real_five_Δ_add_S_le_U {r n Δ S_card U_card : ℕ} {δ : ℝ} (hr : 2 ≤ r)
    (hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ))
    (hS_card : (S_card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ))
    (hU_size : (n : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) ≤ (U_card : ℝ))
    (hΔ_bound : Δ ^ 2 * r ^ 9 ≤ 2 * n ^ 2) :
    5 * Δ + S_card ≤ U_card := by
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hΔ_nn : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have h5Δ_le : 5 * (Δ : ℝ) ≤ 4 * (n : ℝ) / (5 * (r : ℝ)) := by
    have hΔR : (Δ : ℝ) ^ 2 * (r : ℝ) ^ 9 ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hΔ_bound
    have hr7 : (1250 : ℝ) ≤ 16 * (r : ℝ) ^ 7 := by
      have h128 : (128 : ℝ) ≤ (r : ℝ) ^ 7 := by
        calc (128 : ℝ) = 2 ^ 7 := by norm_num
          _ ≤ (r : ℝ) ^ 7 := by gcongr
      linarith
    have hsq : (25 * (Δ : ℝ) * (r : ℝ)) ^ 2 * (r : ℝ) ^ 7 ≤ (4 * (n : ℝ)) ^ 2 * (r : ℝ) ^ 7 := by
      calc (25 * (Δ : ℝ) * (r : ℝ)) ^ 2 * (r : ℝ) ^ 7
          = 625 * ((Δ : ℝ) ^ 2 * (r : ℝ) ^ 9) := by ring
        _ ≤ 625 * (2 * (n : ℝ) ^ 2) := by linarith
        _ = 1250 * (n : ℝ) ^ 2 := by ring
        _ ≤ 16 * (r : ℝ) ^ 7 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr7 (sq_nonneg _)
        _ = (4 * (n : ℝ)) ^ 2 * (r : ℝ) ^ 7 := by ring
    have hr7_pos : (0 : ℝ) < (r : ℝ) ^ 7 := by positivity
    have hsq' : (25 * (Δ : ℝ) * (r : ℝ)) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 :=
      le_of_mul_le_mul_right hsq hr7_pos
    have hlin : 25 * (Δ : ℝ) * (r : ℝ) ≤ 4 * (n : ℝ) := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hδr60 : δ * (r : ℝ) ^ 60 ≤ 1 := by
    have hlt' : δ < 1 / (r : ℝ) ^ 60 := by simpa [zpow_neg, one_div] using hδ_lt
    exact ((lt_div_iff₀ (by positivity)).mp hlt').le
  have hS_le : (S_card : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) ^ 50 := by
    have hmul : 2 * δ * (r : ℝ) ^ 10 ≤ 2 / (r : ℝ) ^ 50 := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * δ * (r : ℝ) ^ 10 * (r : ℝ) ^ 50 = 2 * (δ * (r : ℝ) ^ 60) := by ring
        _ ≤ 2 * 1 := by linarith
        _ = 2 := by ring
    calc (S_card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) := hS_card
      _ ≤ (2 / (r : ℝ) ^ 50) * (n : ℝ) := mul_le_mul_of_nonneg_right hmul hn_nn
      _ = 2 * (n : ℝ) / (r : ℝ) ^ 50 := by ring
  have htail : 2 / (r : ℝ) ^ 50 + ((r : ℝ) - 1) / (r : ℝ) ^ 10 ≤ 1 / (5 * (r : ℝ)) := by
    have hr8 : (256 : ℝ) ≤ (r : ℝ) ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (r : ℝ) ^ 8 := by gcongr
    have hr41 : (10 : ℝ) ≤ (r : ℝ) ^ 41 := by
      calc (10 : ℝ) ≤ 2 ^ 41 := by norm_num
        _ ≤ (r : ℝ) ^ 41 := by gcongr
    have hpoly : 10 + 5 * (r : ℝ) ^ 41 ≤ (r : ℝ) ^ 49 := by
      calc 10 + 5 * (r : ℝ) ^ 41 ≤ (r : ℝ) ^ 41 + 5 * (r : ℝ) ^ 41 := by linarith
        _ = 6 * (r : ℝ) ^ 41 := by ring
        _ ≤ (r : ℝ) ^ 8 * (r : ℝ) ^ 41 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (r : ℝ) ^ 49 := by ring
    have h1 : 2 / (r : ℝ) ^ 50 + 1 / (r : ℝ) ^ 9 ≤ 1 / (5 * (r : ℝ)) := by
      have hr50_pos : (0 : ℝ) < 5 * (r : ℝ) ^ 50 := by positivity
      have hnum : (10 + 5 * (r : ℝ) ^ 41) / (5 * (r : ℝ) ^ 50) ≤
          (r : ℝ) ^ 49 / (5 * (r : ℝ) ^ 50) :=
        div_le_div_of_nonneg_right hpoly hr50_pos.le
      have hLHS : 2 / (r : ℝ) ^ 50 + 1 / (r : ℝ) ^ 9 =
          (10 + 5 * (r : ℝ) ^ 41) / (5 * (r : ℝ) ^ 50) := by
        field_simp [hr_pos.ne']
        ring
      have hRHS : 1 / (5 * (r : ℝ)) = (r : ℝ) ^ 49 / (5 * (r : ℝ) ^ 50) := by
        field_simp [hr_pos.ne']
      linarith
    have h2 : ((r : ℝ) - 1) / (r : ℝ) ^ 10 ≤ 1 / (r : ℝ) ^ 9 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : ((r : ℝ) - 1) * (r : ℝ) ^ 9 ≤ 1 * (r : ℝ) ^ 10 := by
        have : (r : ℝ) ^ 10 - ((r : ℝ) - 1) * (r : ℝ) ^ 9 = (r : ℝ) ^ 9 := by ring
        have : (0 : ℝ) ≤ (r : ℝ) ^ 9 := by positivity
        linarith
      linarith
    linarith
  have h5Δ_S_R : 5 * (Δ : ℝ) + (S_card : ℝ) ≤ (U_card : ℝ) := by
    have hmul : 2 * (n : ℝ) / (r : ℝ) ^ 50 + (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 10) ≤
        (n : ℝ) / (5 * (r : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left htail hn_nn
      have hL : (n : ℝ) * (2 / (r : ℝ) ^ 50 + ((r : ℝ) - 1) / (r : ℝ) ^ 10) =
          2 * (n : ℝ) / (r : ℝ) ^ 50 + (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 10) := by ring
      have hR : (n : ℝ) * (1 / (5 * (r : ℝ))) = (n : ℝ) / (5 * (r : ℝ)) := by ring
      linarith
    have hsplit : (n : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) =
        4 * (n : ℝ) / (5 * (r : ℝ)) + (n : ℝ) / (5 * (r : ℝ)) -
          (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) ^ 10) := by
      field_simp [hr_pos.ne']
      ring
    linarith
  exact_mod_cast h5Δ_S_R

/-- Constructs `Nonempty (PartiteMatchingPartition G r)` from the structural decomposition
outputs of `Structure.lean` (`exists_weeding_partition`, `exists_maxCut_extension`, `claim_Ddef`).
-/
theorem exists_partiteMatchingPartition_of_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    {δ : ℝ} (hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ))
    (S : Finset V) (U VPart : Fin r → Finset V)
    (hS_card : (S.card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (Fintype.card V : ℝ))
    (hU_indep : ∀ i : Fin r, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v)
    (hU_size : ∀ i : Fin r,
      (Fintype.card V : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) ≤ ((U i).card : ℝ))
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (hV_cov : (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ)
    (hUV : ∀ i : Fin r, U i ⊆ VPart i)
    (hmaxcut : ∀ s ∈ S, ∀ i j : Fin r, s ∈ VPart i →
      (G.neighborFinset s ∩ VPart i).card ≤ (G.neighborFinset s ∩ VPart j).card)
    (hncol : ¬ G.Colorable r)
    (hS_pos : 1 ≤ S.card)
    (hΔ_ge : 6 * S.card ≤ maxInternalDeg G VPart)
    (hu_deg : ∃ u ∈ S, ∃ i₀ : Fin r, u ∈ VPart i₀ ∧
      (G.neighborFinset u ∩ VPart i₀).card = maxInternalDeg G VPart)
    (hΔ_bound : maxInternalDeg G VPart ^ 2 * r ^ 9 ≤ 2 * Fintype.card V ^ 2)
    (hsum_ind : ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card ≤
      S.card * maxInternalDeg G VPart) :
    Nonempty (PartiteMatchingPartition G r) := by
  set Δ := maxInternalDeg G VPart
  have hΔ_pos : 1 ≤ Δ := by omega
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ ∃ i : Fin r, x ∈ VPart i ∧ y ∈ VPart i
      symm := ⟨fun _ _ ⟨hadj, i, hx, hy⟩ ↦ ⟨hadj.symm, i, hy, hx⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x hadj⟩ }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hH_edges :
      H.edgeFinset.card = ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card :=
    card_internalGraph_eq_sum_induce G VPart hV_disj H fun _ _ ↦ Iff.rfl
  have hH_pos : 1 ≤ H.edgeFinset.card := by
    by_contra h0
    have hemp : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    let c : V → Fin r := fun v ↦
      (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v)).choose
    have hc_mem : ∀ v : V, v ∈ VPart (c v) := fun v ↦
      (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v)).choose_spec.2
    refine hncol ⟨SimpleGraph.Coloring.mk c fun {x y} hadj hcol ↦ ?_⟩
    have hx_mem : x ∈ VPart (c x) := hc_mem x
    have hy_mem : y ∈ VPart (c x) := hcol ▸ hc_mem y
    have hmem : s(x, y) ∈ H.edgeFinset :=
      H.mem_edgeFinset.mpr ⟨hadj, c x, hx_mem, hy_mem⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hH_deg : ∀ v : V, H.degree v ≤ Δ := by
    intro v
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v)
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v ∩ VPart i := by
      intro w hw
      rw [H.mem_neighborFinset] at hw
      obtain ⟨hadj, j, hvj, hwj⟩ := hw
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hV_disj hne) hvj hvi
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hij ▸ hwj⟩
    calc H.degree v = (H.neighborFinset v).card := (H.card_neighborFinset_eq_degree v).symm
      _ ≤ (G.neighborFinset v ∩ VPart i).card := Finset.card_le_card hsub
      _ = internalDeg G VPart v := (internalDeg_eq_card_inter G hV_disj hvi).symm
      _ ≤ Δ := internalDeg_le_maxInternalDeg G VPart v
  let k : ℕ := (H.edgeFinset.card + Δ - 1) / Δ
  have hk_pos : 1 ≤ k := by
    refine Nat.div_pos (by omega) hΔ_pos
  have hk_le_S : k ≤ S.card := by
    have hH_le : H.edgeFinset.card ≤ S.card * Δ := hH_edges ▸ hsum_ind
    have hlt : H.edgeFinset.card + Δ - 1 < Δ * (S.card + 1) := by
      calc H.edgeFinset.card + Δ - 1 ≤ S.card * Δ + Δ - 1 := by omega
        _ < S.card * Δ + Δ := by omega
        _ = Δ * (S.card + 1) := by ring
    have hk_lt : k < S.card + 1 := Nat.div_lt_of_lt_mul hlt
    omega
  have h2k_le : 2 * k - 1 ≤ Δ := by omega
  have hH_gt : (k - 1) * Δ < H.edgeFinset.card := by
    have hmul_le : k * Δ ≤ H.edgeFinset.card + Δ - 1 :=
      Nat.div_mul_le_self (H.edgeFinset.card + Δ - 1) Δ
    have hsub : (k - 1) * Δ + Δ = k * Δ := by
      calc (k - 1) * Δ + Δ = (k - 1 + 1) * Δ := by ring
        _ = k * Δ := by rw [Nat.sub_add_cancel hk_pos]
    omega
  have hH_le_kΔ : H.edgeFinset.card ≤ k * Δ := by
    have hdiv : H.edgeFinset.card + Δ - 1 < k * Δ + Δ := by
      calc H.edgeFinset.card + Δ - 1
          < ((H.edgeFinset.card + Δ - 1) / Δ) * Δ + Δ := Nat.lt_div_mul_add hΔ_pos
        _ = k * Δ + Δ := rfl
    omega
  obtain ⟨M, hM_card, hM_H⟩ :=
    SimpleGraph.exists_matching_finset_of_card_edgeFinset_gt H hk_pos hH_deg h2k_le hH_gt
  have hM_match : G.IsMatchingSet (M : Set (Sym2 V)) := hM_H.of_le hHG
  have hM_int : ∀ e ∈ M, ∃ i : Fin r, ∀ v ∈ e, v ∈ VPart i := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨_, i, hx, hy⟩ := hM_H.1 he
    refine ⟨i, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  obtain ⟨u, huS, i₀, hui₀, hu_deg⟩ := hu_deg
  have hP₀_ex : ∀ i : Fin r, ∃ Pᵢ ⊆ G.neighborFinset u ∩ VPart i, Pᵢ.card = Δ := fun i ↦ by
    refine Finset.exists_subset_card_eq ?_
    have hle := hmaxcut u huS i₀ i hui₀
    omega
  let P₀ : Fin r → Finset V := fun i ↦ (hP₀_ex i).choose
  have hP₀_sub : ∀ i : Fin r, P₀ i ⊆ G.neighborFinset u ∩ VPart i :=
    fun i ↦ (hP₀_ex i).choose_spec.1
  have hP₀_card : ∀ i : Fin r, (P₀ i).card = Δ := fun i ↦ (hP₀_ex i).choose_spec.2
  have hU_inter_M : ∀ i : Fin r, (U i ∩ edgeMatchingVerts M).card ≤ M.card := by
    intro i
    let f : V → Sym2 V := fun v ↦ if hv : ∃ e ∈ M, v ∈ e then hv.choose else s(v, v)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro v hv
      obtain ⟨_, hvM⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
      have hex : ∃ e ∈ M, v ∈ e := mem_edgeMatchingVerts_iff.mp hvM
      have hfv : f v = hex.choose := by dsimp [f]; split_ifs; rfl
      rw [Finset.mem_coe, hfv]
      exact hex.choose_spec.1
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨hv₁U, hv₁M⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv₁)
      obtain ⟨hv₂U, hv₂M⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv₂)
      have hex₁ : ∃ e ∈ M, v₁ ∈ e := mem_edgeMatchingVerts_iff.mp hv₁M
      have hex₂ : ∃ e ∈ M, v₂ ∈ e := mem_edgeMatchingVerts_iff.mp hv₂M
      have hf₁ : f v₁ = hex₁.choose := by dsimp [f]; split_ifs; rfl
      have hf₂ : f v₂ = hex₂.choose := by dsimp [f]; split_ifs; rfl
      have he_eq : hex₁.choose = hex₂.choose := hf₁.symm.trans (heq.trans hf₂)
      have hv₁e : v₁ ∈ hex₁.choose := hex₁.choose_spec.2
      have hv₂e : v₂ ∈ hex₁.choose := he_eq ▸ hex₂.choose_spec.2
      by_contra hne
      have hmk : hex₁.choose = s(v₁, v₂) := eq_mk_of_mem_of_ne hv₁e hv₂e hne
      have hadj : G.Adj v₁ v₂ := hM_match.1 (hmk ▸ hex₁.choose_spec.1)
      exact hU_indep i v₁ hv₁U v₂ hv₂U hadj
  let κ₀ : Fin r → ℕ := fun i ↦ (VPart i \ (P₀ i ∪ edgeMatchingVerts M)).card
  have hκ₀_ge : ∀ i : Fin r, 4 * Δ ≤ κ₀ i := by
    intro i
    have hU_bound : 5 * Δ + S.card ≤ (U i).card :=
      real_five_Δ_add_S_le_U hr hδ_lt hS_card (hU_size i) hΔ_bound
    have hcovU : U i ⊆ (VPart i \ (P₀ i ∪ edgeMatchingVerts M)) ∪
        (P₀ i ∪ (U i ∩ edgeMatchingVerts M)) := by
      intro v hvU
      by_cases hvP : v ∈ P₀ i
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hvP)
      · by_cases hvM : v ∈ edgeMatchingVerts M
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvU, hvM⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hUV i hvU, fun h ↦ (Finset.mem_union.mp h).elim hvP hvM⟩)
    have hcard_U : (U i).card ≤ κ₀ i + ((P₀ i).card + (U i ∩ edgeMatchingVerts M).card) :=
      (Finset.card_le_card hcovU).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hP_c := hP₀_card i
    have hUM := hU_inter_M i
    omega
  let σ : Equiv.Perm (Fin r) := Tuple.sort κ₀
  refine ⟨{
    VPart := fun i ↦ VPart (σ i)
    u := u
    P := fun i ↦ P₀ (σ i)
    M := M
    Δ := Δ
    hV_disj := fun _ _ hij ↦ hV_disj (σ.injective.ne hij)
    hV_cov := by
      ext v
      rw [← hV_cov]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
    hP_sub := fun i ↦ hP₀_sub (σ i)
    hP_card := fun i ↦ hP₀_card (σ i)
    hM_match := hM_match
    hM_int := fun e he ↦
      let ⟨j, hj⟩ := hM_int e he
      ⟨σ.symm j, by simpa using hj⟩
    hk_pos := by rw [hM_card]; exact hk_pos
    hΔ_ge := by rw [hM_card]; omega
    he_int_le := by
      have hsum_perm :
          (∑ i : Fin r, (G.induce (VPart (σ i) : Set V)).edgeFinset.card) =
            ∑ j : Fin r, (G.induce (VPart j : Set V)).edgeFinset.card :=
        Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      rw [hsum_perm, ← hH_edges, hM_card]
      exact hH_le_kΔ
    hκ_mono := Tuple.monotone_sort κ₀
    hκ_ge := fun i ↦ hκ₀_ge (σ i)
  }⟩

end Papers.arxiv_2004_10685
