module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12500.Reductions
public import Mathlib.Basic.Real.Basic

import TauCeti.Combinatorics.Graph.Delete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component Decomposition and Degree-Edge Bounds (Definition 1 and Lemma 3)

This module formalizes Definition 1 (`IsRLoop` and `IsRPlusOneEdge`), the five-class component
decomposition of `F = G.deleteVerts X`, and the three degree/edge inequalities of Lemma 3 from
Section 3 of Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in Time
Independent of $r$* (`arXiv:2011.12500v1`), including the repaired lower bound in Statement 2.

## Main declarations

* `Papers.«arxiv-2011.12500».IsRLoop`, `Papers.«arxiv-2011.12500».IsRPlusOneEdge`: `r`-loops
  (connected `r`-pseudoforests on one vertex with `r` loops) and `(r + 1)`-edges (connected
  `r`-pseudoforests on two vertices with `r + 1` edges).
* `Papers.«arxiv-2011.12500».rLoopCount`, `Papers.«arxiv-2011.12500».heavyOneVertexCount`,
  `Papers.«arxiv-2011.12500».rPlusOneEdgeCount`, `Papers.«arxiv-2011.12500».heavyTwoVertexCount`,
  `Papers.«arxiv-2011.12500».remainingVertexCount`: component class counts and remaining vertex
  count `t₁, t'₁, t₂, t'₂, s`.
* `Papers.«arxiv-2011.12500».lemma3_vertex_partition`: exact vertex partition
  `|V(F)| = t₁ + t'₁ + 2 t₂ + 2 t'₂ + s`.
* `Papers.«arxiv-2011.12500».lemma3_part1`: upper bound on `|E(F)|` (Statement 1 of Lemma 3).
* `Papers.«arxiv-2011.12500».lemma3_part2_repaired`: repaired lower bound on `2|E(G)|` in a
  reduced instance (Statement 2 of Lemma 3).
* `Papers.«arxiv-2011.12500».lemma3_part3`: lower bound on `∑ v ∈ X, (d(v) - c)` (Statement 3
  of Lemma 3).

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 3, Definition 1 (lines 297–299): `IsRLoop`, `IsRPlusOneEdge`.
* Section 3, Lemma 3 (lines 301–330): `lemma3_vertex_partition`, `lemma3_part1`,
  `lemma3_part2_repaired`, `lemma3_part3`.

## Formalization Notes

In Lemma 3, Statement 2 (line 305), the preprint writes
`2m ≥ 3n + (2r + 1)t₁ + (2(r + 2)/3 + 1)t'₁ + (r + 2)t₂ + (2(r + 2)/3 + 1)t'₂`, omitting the
baseline `3` per vertex already included in `3n` and overestimating the excess on `2`-edges when
`r = 1`. The sharp bound proved in `lemma3_part2_repaired` has coefficients `(2r - 2)`,
`(2r - 2)/3`, `max (2r - 3) 0`, and `max ((4r - 7)/3) 0`.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2011_12500

section Definition1AndComponents

variable {α β : Type*} {r : ℕ} {C F : Graph α β}

/-- **Definition 1 (`arXiv:2011.12500v1`, `r`-loop)**: a connected `r`-pseudoforest with `1`
vertex and `r` edges (necessarily self-loops at that unique vertex). -/
def IsRLoop (r : ℕ) (C : Graph α β) : Prop :=
  C.Connected ∧ IsRPseudoforest r C ∧ V(C).ncard = 1 ∧ E(C).ncard = r

/-- Unfolding characterization of `IsRLoop`. -/
theorem isRLoop_def (r : ℕ) (C : Graph α β) :
    IsRLoop r C ↔ C.Connected ∧ IsRPseudoforest r C ∧ V(C).ncard = 1 ∧ E(C).ncard = r :=
  Iff.rfl

/-- **Definition 1 (`arXiv:2011.12500v1`, `(r + 1)`-edge)**: a connected `r`-pseudoforest with
`2` vertices and `r + 1` edges. -/
def IsRPlusOneEdge (r : ℕ) (C : Graph α β) : Prop :=
  C.Connected ∧ IsRPseudoforest r C ∧ V(C).ncard = 2 ∧ E(C).ncard = r + 1

/-- Unfolding characterization of `IsRPlusOneEdge`. -/
theorem isRPlusOneEdge_def (r : ℕ) (C : Graph α β) :
    IsRPlusOneEdge r C ↔
      C.Connected ∧ IsRPseudoforest r C ∧ V(C).ncard = 2 ∧ E(C).ncard = r + 1 :=
  Iff.rfl

/-- Component class `t'₁`: connected `r`-pseudoforest with `1` vertex and `E(C)` strictly below
`r` yet at least `(r + 2) / 3`. -/
def IsHeavyOneVertexComp (r : ℕ) (C : Graph α β) : Prop :=
  C.Connected ∧ IsRPseudoforest r C ∧
    V(C).ncard = 1 ∧ E(C).ncard < r ∧ r + 2 ≤ 3 * E(C).ncard

/-- Unfolding characterization of `IsHeavyOneVertexComp`. -/
theorem isHeavyOneVertexComp_def (r : ℕ) (C : Graph α β) :
    IsHeavyOneVertexComp r C ↔
      C.Connected ∧ IsRPseudoforest r C ∧
        V(C).ncard = 1 ∧ E(C).ncard < r ∧ r + 2 ≤ 3 * E(C).ncard :=
  Iff.rfl

/-- Component class `t'₂`: connected `r`-pseudoforest with `2` vertices and `E(C)` strictly below
`r + 1` yet at least `2(r + 2) / 3`. -/
def IsHeavyTwoVertexComp (r : ℕ) (C : Graph α β) : Prop :=
  C.Connected ∧ IsRPseudoforest r C ∧
    V(C).ncard = 2 ∧ E(C).ncard < r + 1 ∧ 2 * (r + 2) ≤ 3 * E(C).ncard

/-- Unfolding characterization of `IsHeavyTwoVertexComp`. -/
theorem isHeavyTwoVertexComp_def (r : ℕ) (C : Graph α β) :
    IsHeavyTwoVertexComp r C ↔
      C.Connected ∧ IsRPseudoforest r C ∧
        V(C).ncard = 2 ∧ E(C).ncard < r + 1 ∧ 2 * (r + 2) ≤ 3 * E(C).ncard :=
  Iff.rfl

/-- Residual component class contributing to `s`: components not in `t₁`, `t'₁`, `t₂`, or `t'₂`. -/
def IsRemainingComp (r : ℕ) (C : Graph α β) : Prop :=
  ¬ IsRLoop r C ∧ ¬ IsHeavyOneVertexComp r C ∧
    ¬ IsRPlusOneEdge r C ∧ ¬ IsHeavyTwoVertexComp r C

/-- Unfolding characterization of `IsRemainingComp`. -/
theorem isRemainingComp_def (r : ℕ) (C : Graph α β) :
    IsRemainingComp r C ↔
      ¬ IsRLoop r C ∧ ¬ IsHeavyOneVertexComp r C ∧
        ¬ IsRPlusOneEdge r C ∧ ¬ IsHeavyTwoVertexComp r C :=
  Iff.rfl

/-- Number `t₁` of `r`-loop connected components of `F`. -/
noncomputable def rLoopCount (F : Graph α β) (r : ℕ) : ℕ :=
  Set.ncard {C : F.ConnectedComponent | IsRLoop r C.1}

/-- Unfolding characterization of `rLoopCount`. -/
theorem rLoopCount_def (F : Graph α β) (r : ℕ) :
    rLoopCount F r = Set.ncard {C : F.ConnectedComponent | IsRLoop r C.1} :=
  rfl

/-- Number `t'₁` of heavy one-vertex connected components of `F`. -/
noncomputable def heavyOneVertexCount (F : Graph α β) (r : ℕ) : ℕ :=
  Set.ncard {C : F.ConnectedComponent | IsHeavyOneVertexComp r C.1}

/-- Unfolding characterization of `heavyOneVertexCount`. -/
theorem heavyOneVertexCount_def (F : Graph α β) (r : ℕ) :
    heavyOneVertexCount F r = Set.ncard {C : F.ConnectedComponent | IsHeavyOneVertexComp r C.1} :=
  rfl

/-- Number `t₂` of `(r + 1)`-edge connected components of `F`. -/
noncomputable def rPlusOneEdgeCount (F : Graph α β) (r : ℕ) : ℕ :=
  Set.ncard {C : F.ConnectedComponent | IsRPlusOneEdge r C.1}

/-- Unfolding characterization of `rPlusOneEdgeCount`. -/
theorem rPlusOneEdgeCount_def (F : Graph α β) (r : ℕ) :
    rPlusOneEdgeCount F r = Set.ncard {C : F.ConnectedComponent | IsRPlusOneEdge r C.1} :=
  rfl

/-- Number `t'₂` of heavy two-vertex connected components of `F`. -/
noncomputable def heavyTwoVertexCount (F : Graph α β) (r : ℕ) : ℕ :=
  Set.ncard {C : F.ConnectedComponent | IsHeavyTwoVertexComp r C.1}

/-- Unfolding characterization of `heavyTwoVertexCount`. -/
theorem heavyTwoVertexCount_def (F : Graph α β) (r : ℕ) :
    heavyTwoVertexCount F r = Set.ncard {C : F.ConnectedComponent | IsHeavyTwoVertexComp r C.1} :=
  rfl

/-- Total vertex count `s` across all remaining connected components of `F`. -/
noncomputable def remainingVertexCount (F : Graph α β) (r : ℕ) : ℕ := by
  classical
  exact if h : (Set.univ : Set F.ConnectedComponent).Finite then
    ∑ C ∈ h.toFinset, if IsRemainingComp r C.1 then V(C.1).ncard else 0
  else 0

end Definition1AndComponents

section ComponentHelpers

variable {α β : Type*} {r : ℕ} {G F : Graph α β}

private theorem ncard_setOf_eq_sum_ite {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] :
    Set.ncard {x : ι | P x} = ∑ x : ι, if P x then 1 else 0 := by
  have hcoe : ((Finset.univ.filter P : Finset ι) : Set ι) = {x : ι | P x} := by
    ext x; simp
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter]

private theorem component_edge_bound_of_remaining [Finite V(F)] [Finite E(F)]
    (hF : IsRPseudoforest r F) (hr : 1 ≤ r) (C : F.ConnectedComponent)
    (hrem : IsRemainingComp r C.1) :
    3 * E(C.1).ncard ≤ (r + 2) * V(C.1).ncard := by
  have hVC : Finite V(C.1) := (Set.toFinite V(F)).subset C.property.le.vertexSet_mono
  have hEC : Finite E(C.1) := (Set.toFinite E(F)).subset C.property.le.edgeSet_mono
  have hCR : IsRPseudoforest r C.1 :=
    (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hF C)
  have hle : E(C.1).ncard ≤ V(C.1).ncard + r - 1 :=
    ncard_edgeSet_le_of_isRPseudoforest C.property.connected hCR
  have hVpos : 1 ≤ V(C.1).ncard := by
    obtain ⟨v, hv⟩ := C.property.nonempty
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite V(C.1))).mpr ⟨v, hv⟩)
  by_cases hV1 : V(C.1).ncard = 1
  · have hEr : E(C.1).ncard ≤ r := by omega
    have hEne : E(C.1).ncard ≠ r := fun h ↦
      hrem.1 ⟨C.property.connected, hCR, hV1, h⟩
    have hElt : E(C.1).ncard < r := lt_of_le_of_ne hEr hEne
    have hnot : ¬ (r + 2 ≤ 3 * E(C.1).ncard) := fun h ↦
      hrem.2.1 ⟨C.property.connected, hCR, hV1, hElt, h⟩
    rw [hV1]
    omega
  · by_cases hV2 : V(C.1).ncard = 2
    · have hEr : E(C.1).ncard ≤ r + 1 := by omega
      have hEne : E(C.1).ncard ≠ r + 1 := fun h ↦
        hrem.2.2.1 ⟨C.property.connected, hCR, hV2, h⟩
      have hElt : E(C.1).ncard < r + 1 := lt_of_le_of_ne hEr hEne
      have hnot : ¬ (2 * (r + 2) ≤ 3 * E(C.1).ncard) := fun h ↦
        hrem.2.2.2 ⟨C.property.connected, hCR, hV2, hElt, h⟩
      rw [hV2]
      omega
    · have hV3 : 3 ≤ V(C.1).ncard := by omega
      have h1 : 3 * E(C.1).ncard ≤ 3 * V(C.1).ncard + 3 * (r - 1) := by omega
      have h2 : 3 * (r - 1) ≤ V(C.1).ncard * (r - 1) :=
        Nat.mul_le_mul_right (r - 1) hV3
      have h3 : 3 * V(C.1).ncard + V(C.1).ncard * (r - 1) = (r + 2) * V(C.1).ncard := by
        zify [hr]
        ring
      omega

private theorem not_isHeavyOneVertexComp_of_isRLoop {C : Graph α β} (h : IsRLoop r C) :
    ¬ IsHeavyOneVertexComp r C :=
  fun h' ↦ absurd h.2.2.2 h'.2.2.2.1.ne

private theorem not_isRPlusOneEdge_of_isRLoop {C : Graph α β} (h : IsRLoop r C) :
    ¬ IsRPlusOneEdge r C :=
  fun h' ↦ by have := h.2.2.1.symm.trans h'.2.2.1; contradiction

private theorem not_isHeavyTwoVertexComp_of_isRLoop {C : Graph α β} (h : IsRLoop r C) :
    ¬ IsHeavyTwoVertexComp r C :=
  fun h' ↦ by have := h.2.2.1.symm.trans h'.2.2.1; contradiction

private theorem not_isRPlusOneEdge_of_isHeavyOneVertexComp {C : Graph α β}
    (h : IsHeavyOneVertexComp r C) : ¬ IsRPlusOneEdge r C :=
  fun h' ↦ by have := h.2.2.1.symm.trans h'.2.2.1; contradiction

private theorem not_isHeavyTwoVertexComp_of_isHeavyOneVertexComp {C : Graph α β}
    (h : IsHeavyOneVertexComp r C) : ¬ IsHeavyTwoVertexComp r C :=
  fun h' ↦ by have := h.2.2.1.symm.trans h'.2.2.1; contradiction

private theorem not_isHeavyTwoVertexComp_of_isRPlusOneEdge {C : Graph α β}
    (h : IsRPlusOneEdge r C) : ¬ IsHeavyTwoVertexComp r C :=
  fun h' ↦ absurd h.2.2.2 h'.2.2.2.1.ne

private theorem component_vertex_weight_split (C : F.ConnectedComponent)
    [Decidable (IsRLoop r C.1)] [Decidable (IsHeavyOneVertexComp r C.1)]
    [Decidable (IsRPlusOneEdge r C.1)] [Decidable (IsHeavyTwoVertexComp r C.1)]
    [Decidable (IsRemainingComp r C.1)] :
    V(C.1).ncard =
      (if IsRLoop r C.1 then 1 else 0) +
      (if IsHeavyOneVertexComp r C.1 then 1 else 0) +
      (if IsRPlusOneEdge r C.1 then 2 else 0) +
      (if IsHeavyTwoVertexComp r C.1 then 2 else 0) +
      (if IsRemainingComp r C.1 then V(C.1).ncard else 0) := by
  by_cases h1 : IsRLoop r C.1
  · have h1' := not_isHeavyOneVertexComp_of_isRLoop h1
    have h2 := not_isRPlusOneEdge_of_isRLoop h1
    have h2' := not_isHeavyTwoVertexComp_of_isRLoop h1
    have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.1 h1
    simp only [h1, h1', h2, h2', hrem, ↓reduceIte, add_zero, h1.2.2.1]
  · by_cases h1' : IsHeavyOneVertexComp r C.1
    · have h2 := not_isRPlusOneEdge_of_isHeavyOneVertexComp h1'
      have h2' := not_isHeavyTwoVertexComp_of_isHeavyOneVertexComp h1'
      have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.1 h1'
      simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero, h1'.2.2.1]
    · by_cases h2 : IsRPlusOneEdge r C.1
      · have h2' := not_isHeavyTwoVertexComp_of_isRPlusOneEdge h2
        have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.2.1 h2
        simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero, h2.2.2.1]
      · by_cases h2' : IsHeavyTwoVertexComp r C.1
        · have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.2.2 h2'
          simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero, h2'.2.2.1]
        · have hrem : IsRemainingComp r C.1 := ⟨h1, h1', h2, h2'⟩
          simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add]

private theorem component_edge_weight_le [Finite V(F)] [Finite E(F)]
    (hF : IsRPseudoforest r F) (hr : 1 ≤ r) (C : F.ConnectedComponent)
    [Decidable (IsRLoop r C.1)] [Decidable (IsHeavyOneVertexComp r C.1)]
    [Decidable (IsRPlusOneEdge r C.1)] [Decidable (IsHeavyTwoVertexComp r C.1)]
    [Decidable (IsRemainingComp r C.1)] :
    3 * E(C.1).ncard ≤
      (if IsRLoop r C.1 then 3 * r else 0) +
      (if IsHeavyOneVertexComp r C.1 then 3 * r else 0) +
      (if IsRPlusOneEdge r C.1 then 3 * (r + 1) else 0) +
      (if IsHeavyTwoVertexComp r C.1 then 3 * (r + 1) else 0) +
      (if IsRemainingComp r C.1 then (r + 2) * V(C.1).ncard else 0) := by
  have hVC : Finite V(C.1) := (Set.toFinite V(F)).subset C.property.le.vertexSet_mono
  have hEC : Finite E(C.1) := (Set.toFinite E(F)).subset C.property.le.edgeSet_mono
  have hCR : IsRPseudoforest r C.1 :=
    (connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hF C)
  have hle : E(C.1).ncard ≤ V(C.1).ncard + r - 1 :=
    ncard_edgeSet_le_of_isRPseudoforest C.property.connected hCR
  by_cases h1 : IsRLoop r C.1
  · have h1' := not_isHeavyOneVertexComp_of_isRLoop h1
    have h2 := not_isRPlusOneEdge_of_isRLoop h1
    have h2' := not_isHeavyTwoVertexComp_of_isRLoop h1
    have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.1 h1
    have hE : E(C.1).ncard = r := h1.2.2.2
    simp only [h1, h1', h2, h2', hrem, ↓reduceIte, add_zero]
    omega
  · by_cases h1' : IsHeavyOneVertexComp r C.1
    · have h2 := not_isRPlusOneEdge_of_isHeavyOneVertexComp h1'
      have h2' := not_isHeavyTwoVertexComp_of_isHeavyOneVertexComp h1'
      have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.1 h1'
      have hE : E(C.1).ncard < r := h1'.2.2.2.1
      simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero]
      omega
    · by_cases h2 : IsRPlusOneEdge r C.1
      · have h2' := not_isHeavyTwoVertexComp_of_isRPlusOneEdge h2
        have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.2.1 h2
        have hE : E(C.1).ncard = r + 1 := h2.2.2.2
        simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero]
        omega
      · by_cases h2' : IsHeavyTwoVertexComp r C.1
        · have hrem : ¬ IsRemainingComp r C.1 := fun h ↦ h.2.2.2 h2'
          have hE : E(C.1).ncard < r + 1 := h2'.2.2.2.1
          simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add, add_zero]
          omega
        · have hrem : IsRemainingComp r C.1 := ⟨h1, h1', h2, h2'⟩
          simp only [h1, h1', h2, h2', hrem, ↓reduceIte, zero_add]
          exact component_edge_bound_of_remaining hF hr C hrem

end ComponentHelpers

section Lemma3Statements

variable {α β : Type*} {r : ℕ} {k : ℤ} {G : Graph α β} {X : Set α}

/-- **Lemma 3 (vertex partition, `arXiv:2011.12500v1`)**: in an `r`-pseudoforest
`F = G.deleteVerts X`, `V(F).ncard = t₁ + t'₁ + 2 t₂ + 2 t'₂ + s`. -/
theorem lemma3_vertex_partition [Finite V(G)] :
    V(G.deleteVerts X).ncard =
      rLoopCount (G.deleteVerts X) r +
      heavyOneVertexCount (G.deleteVerts X) r +
      2 * rPlusOneEdgeCount (G.deleteVerts X) r +
      2 * heavyTwoVertexCount (G.deleteVerts X) r +
      remainingVertexCount (G.deleteVerts X) r := by
  classical
  let F := G.deleteVerts X
  have hVF : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  cases nonempty_fintype F.ConnectedComponent
  have hrem : remainingVertexCount F r =
      ∑ C : F.ConnectedComponent, if IsRemainingComp r C.1 then V(C.1).ncard else 0 := by
    simp only [remainingVertexCount, Set.finite_univ, ↓reduceDIte]
    exact Finset.sum_congr (by ext C; simp) fun C _ ↦ by congr 1
  rw [ncard_vertexSet_eq_sum_component F, rLoopCount, heavyOneVertexCount,
    rPlusOneEdgeCount, heavyTwoVertexCount, hrem,
    ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite,
    ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ component_vertex_weight_split (F := F) C

/-- Cleared-denominator form of **Lemma 3, Statement 1 (`arXiv:2011.12500v1`)**:
`3 |E(F)| ≤ 3r t₁ + 3r t'₁ + 3(r + 1) t₂ + 3(r + 1) t'₂ + (r + 2) s`. -/
theorem lemma3_part1_mul_three [Finite V(G)] [Finite E(G)] (hr : 1 ≤ r)
    (hF : IsRPseudoforest r (G.deleteVerts X)) :
    3 * E(G.deleteVerts X).ncard ≤
      3 * r * rLoopCount (G.deleteVerts X) r +
      3 * r * heavyOneVertexCount (G.deleteVerts X) r +
      3 * (r + 1) * rPlusOneEdgeCount (G.deleteVerts X) r +
      3 * (r + 1) * heavyTwoVertexCount (G.deleteVerts X) r +
      (r + 2) * remainingVertexCount (G.deleteVerts X) r := by
  classical
  let F := G.deleteVerts X
  have hVF : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  have hEF : Finite E(F) := (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  cases nonempty_fintype F.ConnectedComponent
  have hrem : remainingVertexCount F r =
      ∑ C : F.ConnectedComponent, if IsRemainingComp r C.1 then V(C.1).ncard else 0 := by
    simp only [remainingVertexCount, Set.finite_univ, ↓reduceDIte]
    exact Finset.sum_congr (by ext C; simp) fun C _ ↦ by congr 1
  rw [ncard_edgeSet_eq_sum_component F, rLoopCount, heavyOneVertexCount,
    rPlusOneEdgeCount, heavyTwoVertexCount, hrem,
    ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite,
    ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun C _ ↦ component_edge_weight_le (F := F) hF hr C

/-- **Lemma 3, Statement 1 (`arXiv:2011.12500v1`)**: for `1 ≤ r` and
`F = G.deleteVerts X` an `r`-pseudoforest,
`|E(F)| ≤ r t₁ + r t'₁ + (r + 1) t₂ + (r + 1) t'₂ + (r + 2) s / 3`. -/
theorem lemma3_part1 [Finite V(G)] [Finite E(G)] (hr : 1 ≤ r)
    (hF : IsRPseudoforest r (G.deleteVerts X)) :
    (E(G.deleteVerts X).ncard : ℝ) ≤
      (r : ℝ) * rLoopCount (G.deleteVerts X) r +
      (r : ℝ) * heavyOneVertexCount (G.deleteVerts X) r +
      ((r : ℝ) + 1) * rPlusOneEdgeCount (G.deleteVerts X) r +
      ((r : ℝ) + 1) * heavyTwoVertexCount (G.deleteVerts X) r +
      ((r : ℝ) + 2) * remainingVertexCount (G.deleteVerts X) r / 3 := by
  have h3 : (3 : ℝ) * E(G.deleteVerts X).ncard ≤
      3 * (r : ℝ) * rLoopCount (G.deleteVerts X) r +
      3 * (r : ℝ) * heavyOneVertexCount (G.deleteVerts X) r +
      3 * ((r : ℝ) + 1) * rPlusOneEdgeCount (G.deleteVerts X) r +
      3 * ((r : ℝ) + 1) * heavyTwoVertexCount (G.deleteVerts X) r +
      ((r : ℝ) + 2) * remainingVertexCount (G.deleteVerts X) r := by
    exact_mod_cast lemma3_part1_mul_three hr hF
  linarith

private theorem induce_component_deleteVerts_eq {G : Graph α β} {X : Set α}
    (C : (G.deleteVerts X).ConnectedComponent) :
    G.induce V(C.1) = C.1 := by
  refine Graph.ext rfl fun e x y ↦ ?_
  rw [Graph.induce_isLink]
  refine ⟨fun ⟨hxyG, hx, hy⟩ ↦ ?_, fun hxyC ↦
    ⟨(hxyC.mono C.property.le).mono Graph.deleteVerts_le, hxyC.left_mem, hxyC.right_mem⟩⟩
  have hxF := C.property.le.vertexSet_mono hx
  have hyF := C.property.le.vertexSet_mono hy
  rw [Graph.vertexSet_deleteVerts] at hxF hyF
  have hxyF : (G.deleteVerts X).IsLink e x y :=
    (G.deleteVerts_isLink X).mpr ⟨hxyG, hxF.2, hyF.2⟩
  exact C.property.isInducedSubgraph.isLink_of_mem_mem hxyF hx hy

private theorem edgeCut_component_nonempty_of_isReduced
    (hred : IsReduced G r k) (hF : IsRPseudoforest r (G.deleteVerts X))
    (C : (G.deleteVerts X).ConnectedComponent) :
    (G.edgeCut V(C.1)).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hCclosed : C.1 ≤c G := by
    refine Graph.IsClosedSubgraph.mk'
      (C.property.le.trans Graph.deleteVerts_le) fun e x hex hx ↦ ?_
    obtain ⟨y, hxy⟩ := hex
    have hy : y ∈ V(C.1) := by
      by_contra hyC
      have hcut : e ∈ G.edgeCut V(C.1) :=
        (Graph.mem_edgeCut_iff).mpr ⟨x, y, hxy, hx, hyC⟩
      rw [hempty] at hcut
      exact hcut
    have hxF := C.property.le.vertexSet_mono hx
    have hyF := C.property.le.vertexSet_mono hy
    rw [Graph.vertexSet_deleteVerts] at hxF hyF
    have hxyF : (G.deleteVerts X).IsLink e x y :=
      (G.deleteVerts_isLink X).mpr ⟨hxy, hxF.2, hyF.2⟩
    exact (C.property.isClosedSubgraph.isLink_congr hx).mpr hxyF |>.edge_mem
  have hCcomp : C.1.IsConnectedComponentOf G :=
    isConnectedComponentOf_of_isClosedSubgraph_of_connected hCclosed C.property.connected
  exact hred.not_isRPseudoforest_component ⟨C.1, hCcomp⟩
    ((connected_isRPseudoforest_iff_isAlmostRForest C.property.connected).mpr (hF C))

private theorem component_three_mul_degree_sum_ge [Finite V(G)] [Finite E(G)]
    (hred : IsReduced G r k) (hF : IsRPseudoforest r (G.deleteVerts X))
    (C : (G.deleteVerts X).ConnectedComponent) (hVCfin : V(C.1).Finite)
    [Decidable (IsRLoop r C.1)] [Decidable (IsHeavyOneVertexComp r C.1)]
    [Decidable (IsRPlusOneEdge r C.1)] [Decidable (IsHeavyTwoVertexComp r C.1)] :
    3 * ((∑ v ∈ hVCfin.toFinset, G.degree v : ℕ) : ℤ) ≥
      9 * (V(C.1).ncard : ℤ) +
      (if IsRLoop r C.1 then 3 * (2 * (r : ℤ) - 2) else 0) +
      (if IsHeavyOneVertexComp r C.1 then 2 * (r : ℤ) - 2 else 0) +
      (if IsRPlusOneEdge r C.1 then 3 * max (2 * (r : ℤ) - 3) 0 else 0) +
      (if IsHeavyTwoVertexComp r C.1 then max (4 * (r : ℤ) - 7) 0 else 0) := by
  have hCV : V(C.1) ⊆ V(G) := C.property.le.vertexSet_mono.trans Graph.deleteVerts_le.vertexSet_mono
  have hsum_id := G.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut hCV hVCfin
  rw [induce_component_deleteVerts_eq] at hsum_id
  have hcut_fin : (G.edgeCut V(C.1)).Finite :=
    (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hcut_pos : 1 ≤ (G.edgeCut V(C.1)).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hcut_fin).mpr
      (edgeCut_component_nonempty_of_isReduced hred hF C))
  have hdeg_edge : 2 * E(C.1).ncard + 1 ≤ ∑ v ∈ hVCfin.toFinset, G.degree v := by omega
  have hdeg_three : 3 * V(C.1).ncard ≤ ∑ v ∈ hVCfin.toFinset, G.degree v := by
    have hle : ∑ _v ∈ hVCfin.toFinset, 3 ≤ ∑ v ∈ hVCfin.toFinset, G.degree v :=
      Finset.sum_le_sum fun v hv ↦
        hred.three_le_degree (hCV ((Set.Finite.mem_toFinset hVCfin).mp hv))
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ hVCfin] at hle
    exact hle
  have hdeg_edgeZ : 2 * (E(C.1).ncard : ℤ) + 1 ≤ ((∑ v ∈ hVCfin.toFinset, G.degree v : ℕ) : ℤ) := by
    exact_mod_cast hdeg_edge
  have hdeg_threeZ : 3 * (V(C.1).ncard : ℤ) ≤ ((∑ v ∈ hVCfin.toFinset, G.degree v : ℕ) : ℤ) := by
    exact_mod_cast hdeg_three
  by_cases h1 : IsRLoop r C.1
  · have h1' := not_isHeavyOneVertexComp_of_isRLoop h1
    have h2 := not_isRPlusOneEdge_of_isRLoop h1
    have h2' := not_isHeavyTwoVertexComp_of_isRLoop h1
    simp only [h1, h1', h2, h2', ↓reduceIte, add_zero]
    have hV : (V(C.1).ncard : ℤ) = 1 := by exact_mod_cast h1.2.2.1
    have hE : (E(C.1).ncard : ℤ) = r := by exact_mod_cast h1.2.2.2
    linarith
  · by_cases h1' : IsHeavyOneVertexComp r C.1
    · have h2 := not_isRPlusOneEdge_of_isHeavyOneVertexComp h1'
      have h2' := not_isHeavyTwoVertexComp_of_isHeavyOneVertexComp h1'
      simp only [h1, h1', h2, h2', ↓reduceIte, add_zero]
      have hV : (V(C.1).ncard : ℤ) = 1 := by exact_mod_cast h1'.2.2.1
      have hE : (r : ℤ) + 2 ≤ 3 * (E(C.1).ncard : ℤ) := by exact_mod_cast h1'.2.2.2.2
      linarith
    · by_cases h2 : IsRPlusOneEdge r C.1
      · have h2' := not_isHeavyTwoVertexComp_of_isRPlusOneEdge h2
        simp only [h1, h1', h2, h2', ↓reduceIte, add_zero]
        have hV : (V(C.1).ncard : ℤ) = 2 := by exact_mod_cast h2.2.2.1
        have hE : (E(C.1).ncard : ℤ) = r + 1 := by exact_mod_cast h2.2.2.2
        rcases le_total (2 * (r : ℤ) - 3) 0 with hle | hge
        · simp only [max_eq_right hle, mul_zero, add_zero]
          linarith
        · simp only [max_eq_left hge]
          linarith
      · by_cases h2' : IsHeavyTwoVertexComp r C.1
        · simp only [h1, h1', h2, h2', ↓reduceIte]
          have hV : (V(C.1).ncard : ℤ) = 2 := by exact_mod_cast h2'.2.2.1
          have hE : 2 * ((r : ℤ) + 2) ≤ 3 * (E(C.1).ncard : ℤ) := by
            exact_mod_cast h2'.2.2.2.2
          rcases le_total (4 * (r : ℤ) - 7) 0 with hle | hge
          · simp only [max_eq_right hle, add_zero]
            linarith
          · simp only [max_eq_left hge]
            linarith
        · simp only [h1, h1', h2, h2', ↓reduceIte, add_zero]
          linarith

private theorem sum_degree_vertexSet_eq_sum_components_add_X [Finite V(G)]
    {X : Set α} (hXV : X ⊆ V(G)) (hVFfin : V(G.deleteVerts X).Finite) (hXfin : X.Finite) :
    ∑ v ∈ (Set.toFinite V(G)).toFinset, G.degree v =
      (∑ v ∈ hVFfin.toFinset, G.degree v) + ∑ v ∈ hXfin.toFinset, G.degree v := by
  classical
  have hdisj : Disjoint hVFfin.toFinset hXfin.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Set.Finite.mem_toFinset, Graph.vertexSet_deleteVerts] at hv1
    rw [Set.Finite.mem_toFinset] at hv2
    exact hv1.2 hv2
  have hunion : hVFfin.toFinset ∪ hXfin.toFinset = (Set.toFinite V(G)).toFinset := by
    ext v
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Graph.vertexSet_deleteVerts]
    refine ⟨fun h ↦ h.elim And.left (fun hv ↦ hXV hv), fun hv ↦ ?_⟩
    by_cases hvX : v ∈ X
    · exact Or.inr hvX
    · exact Or.inl ⟨hv, hvX⟩
  rw [← hunion, Finset.sum_union hdisj]

private theorem sum_degree_deleteVerts_eq_sum_components [Finite V(G)]
    (X : Set α) (hVFfin : V(G.deleteVerts X).Finite)
    [Fintype (G.deleteVerts X).ConnectedComponent] :
    ∑ v ∈ hVFfin.toFinset, G.degree v =
      ∑ C : (G.deleteVerts X).ConnectedComponent,
        ∑ v ∈ ((Set.toFinite V(G)).subset
          (C.property.le.vertexSet_mono.trans Graph.deleteVerts_le.vertexSet_mono)).toFinset,
          G.degree v := by
  classical
  let F := G.deleteVerts X
  let V_C : F.ConnectedComponent → Finset α := fun C ↦
    ((Set.toFinite V(G)).subset
      (C.property.le.vertexSet_mono.trans Graph.deleteVerts_le.vertexSet_mono)).toFinset
  have hdisj : ∀ C ∈ (Finset.univ : Finset F.ConnectedComponent),
      ∀ D ∈ (Finset.univ : Finset F.ConnectedComponent), C ≠ D → Disjoint (V_C C) (V_C D) := by
    intro C _ D _ hCD
    rw [Finset.disjoint_left]
    intro v hvC hvD
    simp only [V_C, Set.Finite.mem_toFinset] at hvC hvD
    exact hCD (Graph.ConnectedComponent.eq_of_mem_of_mem hvC hvD)
  have hunion : Finset.univ.biUnion V_C = hVFfin.toFinset := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, V_C, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨C, hvC⟩ ↦ C.property.le.vertexSet_mono hvC,
      fun hvF ↦ ⟨F.connectedComponentOf v hvF, F.mem_vertexSet_connectedComponentOf_self hvF⟩⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

/-- Cleared-denominator integer form of repaired **Lemma 3, Statement 2**: in a reduced instance
`(G, r, k)` where `F = G.deleteVerts X` is an `r`-pseudoforest (`X ⊆ V(G)`),
`6 |E(G)| ≥ 9 |V(G)| + 3(2r - 2)t₁ + (2r - 2)t'₁ + 3 max(2r - 3, 0)t₂ + max(4r - 7, 0)t'₂`. -/
theorem lemma3_part2_repaired_mul_three [Finite V(G)] [Finite E(G)]
    (hred : IsReduced G r k) (hXV : X ⊆ V(G))
    (hF : IsRPseudoforest r (G.deleteVerts X)) :
    (6 * (E(G).ncard : ℤ)) ≥
      9 * (V(G).ncard : ℤ) +
      3 * (2 * (r : ℤ) - 2) * (rLoopCount (G.deleteVerts X) r : ℤ) +
      (2 * (r : ℤ) - 2) * (heavyOneVertexCount (G.deleteVerts X) r : ℤ) +
      3 * max (2 * (r : ℤ) - 3) 0 * (rPlusOneEdgeCount (G.deleteVerts X) r : ℤ) +
      max (4 * (r : ℤ) - 7) 0 * (heavyTwoVertexCount (G.deleteVerts X) r : ℤ) := by
  classical
  let F := G.deleteVerts X
  have hVF : Finite V(F) := by rw [Graph.vertexSet_deleteVerts]; infer_instance
  cases nonempty_fintype F.ConnectedComponent
  have hVFfin : V(F).Finite := Set.toFinite V(F)
  have hXfin : X.Finite := (Set.toFinite V(G)).subset hXV
  have hhand := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hsplit := sum_degree_vertexSet_eq_sum_components_add_X hXV hVFfin hXfin
  have hcomp_sum := sum_degree_deleteVerts_eq_sum_components X hVFfin
  have hXdeg : 3 * ((∑ v ∈ hXfin.toFinset, G.degree v : ℕ) : ℤ) ≥ 9 * (X.ncard : ℤ) := by
    have hle : ∑ _v ∈ hXfin.toFinset, 3 ≤ ∑ v ∈ hXfin.toFinset, G.degree v :=
      Finset.sum_le_sum fun v hv ↦
        hred.three_le_degree (hXV ((Set.Finite.mem_toFinset hXfin).mp hv))
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ hXfin] at hle
    have hle' : 9 * X.ncard ≤ 3 * ∑ v ∈ hXfin.toFinset, G.degree v := by omega
    exact_mod_cast hle'
  have hcomp_ineq :
      3 * ((∑ v ∈ hVFfin.toFinset, G.degree v : ℕ) : ℤ) ≥
        9 * (V(F).ncard : ℤ) +
        3 * (2 * (r : ℤ) - 2) * (rLoopCount F r : ℤ) +
        (2 * (r : ℤ) - 2) * (heavyOneVertexCount F r : ℤ) +
        3 * max (2 * (r : ℤ) - 3) 0 * (rPlusOneEdgeCount F r : ℤ) +
        max (4 * (r : ℤ) - 7) 0 * (heavyTwoVertexCount F r : ℤ) := by
    rw [hcomp_sum, ncard_vertexSet_eq_sum_component F, rLoopCount, heavyOneVertexCount,
      rPlusOneEdgeCount, heavyTwoVertexCount,
      ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite,
      ncard_setOf_eq_sum_ite, ncard_setOf_eq_sum_ite]
    push_cast
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    have hVCfin : V(C.1).Finite := (Set.toFinite V(G)).subset
      (C.property.le.vertexSet_mono.trans Graph.deleteVerts_le.vertexSet_mono)
    have hVeq : ((Set.toFinite V(G)).subset
        (C.property.le.vertexSet_mono.trans Graph.deleteVerts_le.vertexSet_mono)).toFinset =
        hVCfin.toFinset := by
      ext v; simp
    rw [hVeq, ← Finset.mul_sum]
    have hsingle := component_three_mul_degree_sum_ge hred hF C hVCfin
    push_cast at hsingle
    exact hsingle
  have hVsplit : (V(G).ncard : ℤ) = (V(F).ncard : ℤ) + (X.ncard : ℤ) := by
    have hVnat : V(G).ncard = V(F).ncard + X.ncard := by
      have hunion : V(F) ∪ X = V(G) := by
        ext v
        simp only [F, Graph.vertexSet_deleteVerts, mem_union, mem_sdiff]
        exact ⟨fun h ↦ h.elim And.left (fun hv ↦ hXV hv), fun hv ↦ by tauto⟩
      have hdisj : Disjoint V(F) X := by
        rw [Set.disjoint_left]
        intro v hvF hvX
        rw [Graph.vertexSet_deleteVerts] at hvF
        exact hvF.2 hvX
      rw [← hunion, Set.ncard_union_eq hdisj hVFfin hXfin]
    exact_mod_cast hVnat
  have hhandZ : 2 * (E(G).ncard : ℤ) =
      (∑ v ∈ (Set.toFinite V(G)).toFinset, G.degree v : ℕ) := by
    exact_mod_cast hhand.symm
  have hsplitZ : ((∑ v ∈ (Set.toFinite V(G)).toFinset, G.degree v : ℕ) : ℤ) =
      ((∑ v ∈ hVFfin.toFinset, G.degree v : ℕ) : ℤ) +
        ((∑ v ∈ hXfin.toFinset, G.degree v : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  dsimp only [F] at hcomp_ineq hVsplit
  linarith

/-- **Lemma 3, Statement 2 (repaired, `arXiv:2011.12500v1`)**: in a reduced
instance `(G, r, k)` where `X ⊆ V(G)` leaves an `r`-pseudoforest `F = G.deleteVerts X`,
`2|E(G)| ≥ 3|V(G)| + (2r - 2)t₁ + ((2r - 2)/3)t'₁ + max(2r - 3, 0)t₂ + max((4r - 7)/3, 0)t'₂`. -/
theorem lemma3_part2_repaired [Finite V(G)] [Finite E(G)]
    (hred : IsReduced G r k) (hXV : X ⊆ V(G))
    (hF : IsRPseudoforest r (G.deleteVerts X)) :
    2 * (E(G).ncard : ℝ) ≥
      3 * (V(G).ncard : ℝ) +
      (2 * (r : ℝ) - 2) * (rLoopCount (G.deleteVerts X) r : ℝ) +
      ((2 * (r : ℝ) - 2) / 3) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
      max (2 * (r : ℝ) - 3) 0 * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
      max ((4 * (r : ℝ) - 7) / 3) 0 * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) := by
  have hZ := lemma3_part2_repaired_mul_three hred hXV hF
  have hR : 6 * (E(G).ncard : ℝ) ≥
      9 * (V(G).ncard : ℝ) +
      3 * (2 * (r : ℝ) - 2) * (rLoopCount (G.deleteVerts X) r : ℝ) +
      (2 * (r : ℝ) - 2) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
      3 * max (2 * (r : ℝ) - 3) 0 * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
      max (4 * (r : ℝ) - 7) 0 * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) := by
    exact_mod_cast hZ
  have hdiv1 : 3 * (((2 * (r : ℝ) - 2) / 3) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ)) =
      (2 * (r : ℝ) - 2) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) := by
    ring
  have hmax4 : 3 * (max ((4 * (r : ℝ) - 7) / 3) 0 *
      (heavyTwoVertexCount (G.deleteVerts X) r : ℝ)) =
      max (4 * (r : ℝ) - 7) 0 * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) := by
    rcases le_total (4 * (r : ℝ) - 7) 0 with hle | hge
    · have hle' : (4 * (r : ℝ) - 7) / 3 ≤ 0 := by linarith
      rw [max_eq_right hle, max_eq_right hle']
      ring
    · have hge' : 0 ≤ (4 * (r : ℝ) - 7) / 3 := by linarith
      rw [max_eq_left hge, max_eq_left hge']
      ring
  linarith

private theorem ncard_biUnion_incidenceSet_le [Finite E(G)] (S : Finset α) :
    (⋃ v ∈ S, G.incidenceSet v).ncard ≤ ∑ v ∈ S, G.degree v := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs : (⋃ v ∈ s, G.incidenceSet v).Finite :=
      s.finite_toSet.biUnion fun v _ ↦ G.finite_incidenceSet v
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hu := Set.ncard_union_le (G.incidenceSet a) (⋃ v ∈ s, G.incidenceSet v)
    have hdeg : (G.incidenceSet a).ncard ≤ G.degree a := by
      rw [G.degree_eq_ncard_add_ncard (G.finite_incidenceSet a)]
      omega
    omega

private theorem ncard_edgeSet_le_deleteVerts_add_sum_degree [Finite E(G)]
    (X : Set α) (hXfin : X.Finite) :
    E(G).ncard ≤ E(G.deleteVerts X).ncard + ∑ v ∈ hXfin.toFinset, G.degree v := by
  classical
  have hinc_fin : (⋃ v ∈ hXfin.toFinset, G.incidenceSet v).Finite :=
    hXfin.toFinset.finite_toSet.biUnion fun v _ ↦ G.finite_incidenceSet v
  have hsub : E(G) ⊆ E(G.deleteVerts X) ∪ (⋃ v ∈ hXfin.toFinset, G.incidenceSet v) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hx : x ∈ X
    · exact Or.inr (Set.mem_biUnion ((Set.Finite.mem_toFinset hXfin).mpr hx)
        ((G.mem_incidenceSet x e).mpr hxy.inc_left))
    · by_cases hy : y ∈ X
      · exact Or.inr (Set.mem_biUnion ((Set.Finite.mem_toFinset hXfin).mpr hy)
          ((G.mem_incidenceSet y e).mpr hxy.inc_right))
      · exact Or.inl ((G.deleteVerts_isLink X).mpr ⟨hxy, hx, hy⟩).edge_mem
  have hEF : E(G.deleteVerts X).Finite :=
    (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono
  have h1 : E(G).ncard ≤ (E(G.deleteVerts X) ∪ ⋃ v ∈ hXfin.toFinset, G.incidenceSet v).ncard :=
    Set.ncard_le_ncard hsub (hEF.union hinc_fin)
  have h2 : (E(G.deleteVerts X) ∪ ⋃ v ∈ hXfin.toFinset, G.incidenceSet v).ncard ≤
      E(G.deleteVerts X).ncard + (⋃ v ∈ hXfin.toFinset, G.incidenceSet v).ncard :=
    Set.ncard_union_le E(G.deleteVerts X) _
  have h3 := ncard_biUnion_incidenceSet_le (G := G) hXfin.toFinset
  omega

/-- **Lemma 3, Statement 3 (`arXiv:2011.12500v1`)**: for `1 ≤ r`, any
`X ⊆ V(G)` whose deletion `F = G.deleteVerts X` is an `r`-pseudoforest, and any `c : ℝ`,
`∑ v ∈ X, (d(v) - c) ≥ m - c n - [(r - c)t₁ + (r - c)t'₁ + (r + 1 - 2c)t₂ + (r + 1 - 2c)t'₂ +
(r + 2 - 3c)s / 3]`. -/
theorem lemma3_part3 [Finite V(G)] [Finite E(G)] (hr : 1 ≤ r)
    (hXV : X ⊆ V(G)) (hF : IsRPseudoforest r (G.deleteVerts X)) (c : ℝ) :
    ∑ v ∈ ((Set.toFinite V(G)).subset hXV).toFinset, ((G.degree v : ℝ) - c) ≥
      (E(G).ncard : ℝ) - c * (V(G).ncard : ℝ) -
        (((r : ℝ) - c) * (rLoopCount (G.deleteVerts X) r : ℝ) +
         ((r : ℝ) - c) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
         ((r : ℝ) + 1 - 2 * c) * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
         ((r : ℝ) + 1 - 2 * c) * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
         ((r : ℝ) + 2 - 3 * c) * (remainingVertexCount (G.deleteVerts X) r : ℝ) / 3) := by
  classical
  set hXfin : X.Finite := (Set.toFinite V(G)).subset hXV
  have hVFfin : V(G.deleteVerts X).Finite :=
    (Set.toFinite V(G)).subset Graph.deleteVerts_le.vertexSet_mono
  have hm : (E(G).ncard : ℝ) ≤
      (E(G.deleteVerts X).ncard : ℝ) + ∑ v ∈ hXfin.toFinset, (G.degree v : ℝ) := by
    exact_mod_cast ncard_edgeSet_le_deleteVerts_add_sum_degree X hXfin
  have hEF3 : 3 * (E(G.deleteVerts X).ncard : ℝ) ≤
      3 * (r : ℝ) * (rLoopCount (G.deleteVerts X) r : ℝ) +
      3 * (r : ℝ) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
      3 * ((r : ℝ) + 1) * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
      3 * ((r : ℝ) + 1) * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
      ((r : ℝ) + 2) * (remainingVertexCount (G.deleteVerts X) r : ℝ) := by
    exact_mod_cast lemma3_part1_mul_three hr hF
  have hVF : (V(G.deleteVerts X).ncard : ℝ) =
      (rLoopCount (G.deleteVerts X) r : ℝ) +
      (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
      2 * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
      2 * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
      (remainingVertexCount (G.deleteVerts X) r : ℝ) := by
    exact_mod_cast lemma3_vertex_partition (G := G) (X := X) (r := r)
  have hnNat : V(G).ncard = V(G.deleteVerts X).ncard + X.ncard := by
    have hunion : V(G.deleteVerts X) ∪ X = V(G) := by
      ext v
      simp only [Graph.vertexSet_deleteVerts, mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left (fun hv ↦ hXV hv), fun hv ↦ by tauto⟩
    have hdisj : Disjoint V(G.deleteVerts X) X := by
      rw [Set.disjoint_left]
      intro v hvF hvX
      rw [Graph.vertexSet_deleteVerts] at hvF
      exact hvF.2 hvX
    rw [← hunion, Set.ncard_union_eq hdisj hVFfin hXfin]
  have hn : (V(G).ncard : ℝ) = (V(G.deleteVerts X).ncard : ℝ) + (X.ncard : ℝ) := by
    exact_mod_cast hnNat
  have hsum : ∑ v ∈ hXfin.toFinset, ((G.degree v : ℝ) - c) =
      (∑ v ∈ hXfin.toFinset, (G.degree v : ℝ)) - c * (X.ncard : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hXfin]
    ring
  have halg :
      (∑ v ∈ hXfin.toFinset, (G.degree v : ℝ)) - c * (X.ncard : ℝ) -
        ((E(G).ncard : ℝ) - c * ((V(G.deleteVerts X).ncard : ℝ) + (X.ncard : ℝ)) -
          (((r : ℝ) - c) * (rLoopCount (G.deleteVerts X) r : ℝ) +
           ((r : ℝ) - c) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
           ((r : ℝ) + 1 - 2 * c) * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
           ((r : ℝ) + 1 - 2 * c) * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
           ((r : ℝ) + 2 - 3 * c) * (remainingVertexCount (G.deleteVerts X) r : ℝ) / 3)) =
      ((E(G.deleteVerts X).ncard : ℝ) + (∑ v ∈ hXfin.toFinset, (G.degree v : ℝ)) -
        (E(G).ncard : ℝ)) +
      ((3 * (r : ℝ) * (rLoopCount (G.deleteVerts X) r : ℝ) +
        3 * (r : ℝ) * (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
        3 * ((r : ℝ) + 1) * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
        3 * ((r : ℝ) + 1) * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
        ((r : ℝ) + 2) * (remainingVertexCount (G.deleteVerts X) r : ℝ) -
        3 * (E(G.deleteVerts X).ncard : ℝ)) / 3) +
      c * ((V(G.deleteVerts X).ncard : ℝ) -
        ((rLoopCount (G.deleteVerts X) r : ℝ) +
         (heavyOneVertexCount (G.deleteVerts X) r : ℝ) +
         2 * (rPlusOneEdgeCount (G.deleteVerts X) r : ℝ) +
         2 * (heavyTwoVertexCount (G.deleteVerts X) r : ℝ) +
         (remainingVertexCount (G.deleteVerts X) r : ℝ))) := by
    ring
  rw [hVF, sub_self, mul_zero, add_zero] at halg
  rw [hsum, hn, hVF]
  linarith

end Lemma3Statements

end Papers.arxiv_2011_12500
