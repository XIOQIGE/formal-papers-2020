module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_ccc_2020_2.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex Cuts and Valiant's Depth-Reduction Lemmas for Unlayered ABPs

This module formalizes Section 4 (Definition 17, Claim 18, and Lemmas 19–21) of Chatterjee,
Kumar, She, and Volk (*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC
2020, `doi:10.4230/LIPIcs.CCC.2020.2`).

## Main definitions

* `Papers.lipics_ccc_2020_2.UnlayeredABP.withoutEdges`: deletion of a set of edges from an
  unlayered ABP.
* `Papers.lipics_ccc_2020_2.UnlayeredABP.withoutVerts`: deletion of all edges incident to a set
  of vertices in an unlayered ABP.
* `Papers.lipics_ccc_2020_2.UnlayeredABP.cut`: vertex cut operation `cut(A, v)` (Definition 17).

## Main results

* `Papers.lipics_ccc_2020_2.UnlayeredABP.depth_le_edgeSize`: every unlayered ABP satisfies
  `B.depth ≤ B.edgeSize`.
* `Papers.lipics_ccc_2020_2.claim_18`: vertex count, edge count, depth bound, and polynomial
  identity for `cut(A, v)` (Claim 18).
* `Papers.lipics_ccc_2020_2.lemma_19`: Valiant's depth-halving lemma via edge deletion
  (Lemma 19).
* `Papers.lipics_ccc_2020_2.lemma_20`: depth reduction to `3d/4` by deleting mid-depth vertices
  (Lemma 20).
* `Papers.lipics_ccc_2020_2.lemma_21`: single-step depth reduction to `9d/10` for unlayered ABPs
  via repeated vertex cuts (Lemma 21).
-/

public section

namespace Papers.lipics_ccc_2020_2

namespace UnlayeredABP

/-! ### 1. Edge deletion, vertex deletion, and general DAG depth bounds -/

section Subgraphs

variable {F σ : Type*} [CommSemiring F]

/-- Unlayered ABP obtained from `B` by deleting the edge set `E'`. -/
abbrev withoutEdges (B : UnlayeredABP F σ)
    (E' : Finset (Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2))) :
    UnlayeredABP F σ :=
  { internalVerts := B.internalVerts
    edges := B.edges \ E'
    isForward := fun e he => B.isForward e (Finset.sdiff_subset he)
    label := B.label }

/-- Unlayered ABP obtained from `B` by deleting all edges incident to vertices in `U`. -/
abbrev withoutVerts (B : UnlayeredABP F σ) (U : Finset (Fin (B.internalVerts + 2))) :
    UnlayeredABP F σ :=
  { internalVerts := B.internalVerts
    edges := B.edges.filter fun e => e.1 ∉ U ∧ e.2 ∉ U
    isForward := fun e he => B.isForward e (Finset.mem_filter.mp he).1
    label := B.label }

theorem mem_withoutEdges_edges {B : UnlayeredABP F σ}
    {E' : Finset (Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2))}
    {e : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)} :
    e ∈ (B.withoutEdges E').edges ↔ e ∈ B.edges ∧ e ∉ E' :=
  Finset.mem_sdiff

theorem mem_withoutVerts_edges {B : UnlayeredABP F σ}
    {U : Finset (Fin (B.internalVerts + 2))}
    {e : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)} :
    e ∈ (B.withoutVerts U).edges ↔ e ∈ B.edges ∧ e.1 ∉ U ∧ e.2 ∉ U :=
  Finset.mem_filter

/-- Valid-labeling bound: any strictly increasing vertex labeling `f : V → ℕ` bounds
`maxPathLenTo u ≤ f u`. -/
private theorem maxPathLenTo_le_of_strictMono (B : UnlayeredABP F σ)
    (f : Fin (B.internalVerts + 2) → ℕ) (hf : ∀ e ∈ B.edges, f e.1 < f e.2)
    (u : Fin (B.internalVerts + 2)) : B.maxPathLenTo u ≤ f u := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [maxPathLenTo_eq]
    apply Finset.sup_le
    intro w _
    dsimp only
    split_ifs with hmem
    · set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      have hih : B.maxPathLenTo w' ≤ f w' := ih w.val (by rw [← hu]; exact w.isLt) w' rfl
      have hstep : f w' < f u := hf (w', u) hmem
      omega
    · exact Nat.zero_le _

/-- Valid-labeling bound on the depth of an unlayered ABP. -/
private theorem depth_le_of_strictMono (B : UnlayeredABP F σ)
    (f : Fin (B.internalVerts + 2) → ℕ) (M : ℕ)
    (hf : ∀ e ∈ B.edges, f e.1 < f e.2) (hM : ∀ u, f u ≤ M) : B.depth ≤ M := by
  rw [depth_le_iff]
  exact fun u => le_trans (maxPathLenTo_le_of_strictMono B f hf u) (hM u)

/-- Every unlayered ABP has depth at most its number of edges. -/
theorem depth_le_edgeSize (B : UnlayeredABP F σ) : B.depth ≤ B.edgeSize := by
  refine depth_le_of_strictMono B (fun u => (B.edges.filter (·.2 ≤ u)).card) B.edgeSize ?_
    (fun _ => Finset.card_filter_le _ _)
  intro e he
  have hlt : e.1 < e.2 := B.isForward e he
  have hsub : insert e (B.edges.filter (·.2 ≤ e.1)) ⊆ B.edges.filter (·.2 ≤ e.2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨he, le_rfl⟩
    · rcases Finset.mem_filter.mp hx' with ⟨hxE, hxle⟩
      exact Finset.mem_filter.mpr ⟨hxE, le_trans hxle (le_of_lt hlt)⟩
  have hnot : e ∉ B.edges.filter (·.2 ≤ e.1) := fun hmem =>
    not_lt_of_ge (Finset.mem_filter.mp hmem).2 hlt
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- Directed reachability in the underlying DAG of `B`. -/
private def Reachable (B : UnlayeredABP F σ) (u v : Fin (B.internalVerts + 2)) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ B.edges) u v

private theorem reachable_le_maxPathLenTo {B : UnlayeredABP F σ}
    {u v : Fin (B.internalVerts + 2)} (h : B.Reachable u v) :
    B.maxPathLenTo u ≤ B.maxPathLenTo v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have := B.maxPathLenTo_lt_of_edge hstep
    omega

end Subgraphs

/-! ### 2. Definition 17: Vertex Cut `cut(A, v)` -/

section Cut

variable {F σ : Type*} [CommSemiring F]

/-- Vertex embedding `Fin N ↪ Fin (N + 1)` leaving a fresh slot at `v.val + 1`. -/
private def cutEmb {N : ℕ} (v u : Fin N) : Fin (N + 1) :=
  if u.val ≤ v.val then ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
  else ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩

/-- First copy `v₁` of `v` in `cut(B, v)` (inherits incoming edges of `v`). -/
private def cutV1 {N : ℕ} (v : Fin N) : Fin (N + 1) :=
  ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩

/-- Second copy `v₂` of `v` in `cut(B, v)` (inherits outgoing edges of `v`). -/
private def cutV2 {N : ℕ} (v : Fin N) : Fin (N + 1) :=
  ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩

/-- Origin projection `Fin (N + 1) → Fin N` mapping both `v₁` and `v₂` back to `v`. -/
private def cutOrig {N : ℕ} (v : Fin N) (x : Fin (N + 1)) : Fin N :=
  if h : x.val ≤ v.val then ⟨x.val, lt_of_le_of_lt h v.isLt⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

/-- Edge map for `cut(B, v)`: outgoing edges from `v` leave `v₂`; all other endpoints use
`cutEmb v`. -/
private def cutEdge {N : ℕ} (v : Fin N) (e : Fin N × Fin N) : Fin (N + 1) × Fin (N + 1) :=
  (if e.1 = v then cutV2 v else cutEmb v e.1, cutEmb v e.2)

private theorem cutEmb_self {N : ℕ} (v : Fin N) : cutEmb v v = cutV1 v := by
  ext; simp [cutEmb, cutV1]

private theorem cutV1_ne_cutV2 {N : ℕ} (v : Fin N) : cutV1 v ≠ cutV2 v := by
  intro h; have := congrArg Fin.val h; simp [cutV1, cutV2] at this

private theorem cutEmb_ne_cutV2 {N : ℕ} (v u : Fin N) : cutEmb v u ≠ cutV2 v := by
  intro h
  have hv := congrArg Fin.val h
  unfold cutEmb cutV2 at hv
  split_ifs at hv <;> dsimp at hv <;> omega

private theorem cutEmb_strictMono {N : ℕ} (v : Fin N) {u₁ u₂ : Fin N} (h : u₁ < u₂) :
    cutEmb v u₁ < cutEmb v u₂ := by
  change (cutEmb v u₁).val < (cutEmb v u₂).val
  have hval : u₁.val < u₂.val := h
  unfold cutEmb
  split_ifs <;> dsimp <;> omega

private theorem cutEmb_inj {N : ℕ} (v : Fin N) {u₁ u₂ : Fin N}
    (h : cutEmb v u₁ = cutEmb v u₂) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (cutEmb_strictMono v hlt))
  · rfl
  · exact absurd h (ne_of_gt (cutEmb_strictMono v hgt))

private theorem cutEmb_last {m : ℕ} {v : Fin (m + 2)} (hv : v ≠ Fin.last (m + 1)) :
    cutEmb v (Fin.last (m + 1)) = Fin.last (m + 2) := by
  have hlt : v.val < m + 1 := by
    have : v.val ≠ m + 1 := fun h => hv (Fin.ext h)
    omega
  ext
  unfold cutEmb
  have hnot : ¬ (m + 1 ≤ v.val) := by omega
  simp [Fin.last, hnot]

private theorem cutOrig_cutEmb {N : ℕ} (v u : Fin N) : cutOrig v (cutEmb v u) = u := by
  ext
  unfold cutOrig cutEmb
  by_cases h : u.val ≤ v.val
  · simp [h]
  · simp [h, show ¬ (u.val + 1 ≤ v.val) by omega]

private theorem cutOrig_cutV1 {N : ℕ} (v : Fin N) : cutOrig v (cutV1 v) = v := by
  ext; simp [cutOrig, cutV1]

private theorem cutOrig_cutV2 {N : ℕ} (v : Fin N) : cutOrig v (cutV2 v) = v := by
  ext; unfold cutOrig cutV2; simp [show ¬ (v.val + 1 ≤ v.val) by omega]

private theorem cutEmb_cutOrig_of_ne_cutV2 {N : ℕ} (v : Fin N) {x : Fin (N + 1)}
    (hx : x ≠ cutV2 v) : cutEmb v (cutOrig v x) = x := by
  have hne : x.val ≠ v.val + 1 := fun h => hx (Fin.ext h)
  ext
  unfold cutEmb cutOrig
  by_cases h : x.val ≤ v.val
  · simp [h]
  · simp [h, show ¬ (x.val - 1 ≤ v.val) by omega]; omega

private theorem cutOrig_eq_self_iff {N : ℕ} (v : Fin N) (x : Fin (N + 1)) :
    cutOrig v x = v ↔ x = cutV1 v ∨ x = cutV2 v := by
  refine ⟨fun h => ?_, fun h =>
    h.elim (fun h => h ▸ cutOrig_cutV1 v) (fun h => h ▸ cutOrig_cutV2 v)⟩
  have hv := congrArg Fin.val h; unfold cutOrig at hv
  split_ifs at hv with hle
  · exact Or.inl (Fin.ext hv)
  · exact Or.inr (Fin.ext (by simp only [Fin.val_mk, cutV2] at hv ⊢; omega))

private theorem cutOrig_eq_zero_iff {N : ℕ} [NeZero N] {v : Fin N} (hv : v ≠ 0)
    (x : Fin (N + 1)) : cutOrig v x = 0 ↔ x = 0 := by
  have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv (Fin.ext h)
  refine ⟨fun h => ?_, fun h => by rw [h]; ext; simp [cutOrig]⟩
  have hx := congrArg Fin.val h; unfold cutOrig at hx
  by_cases hle : x.val ≤ v.val
  · simpa [hle] using hx
  · simp [hle] at hx; omega

private theorem cutOrig_eq_last_iff {m : ℕ} {v : Fin (m + 2)} (hv : v ≠ Fin.last (m + 1))
    (x : Fin (m + 3)) : cutOrig v x = Fin.last (m + 1) ↔ x = Fin.last (m + 2) := by
  have hlt : v.val < m + 1 := by have : v.val ≠ m + 1 := fun h => hv (Fin.ext h); omega
  refine ⟨fun h => ?_, fun h => by
    rw [h]; ext; unfold cutOrig; simp [Fin.last, show ¬ (m + 2 ≤ v.val) by omega]⟩
  have hx := congrArg Fin.val h; unfold cutOrig at hx
  by_cases hle : x.val ≤ v.val
  · simp [hle, Fin.last] at hx; omega
  · simp [hle, Fin.last] at hx; exact Fin.ext (by simp [Fin.last]; omega)

private theorem cutOrig_cutEdge {N : ℕ} (v : Fin N) (e : Fin N × Fin N) :
    (cutOrig v (cutEdge v e).1, cutOrig v (cutEdge v e).2) = e := by
  refine Prod.ext ?_ (cutOrig_cutEmb v e.2)
  dsimp only [cutEdge]
  split_ifs with h
  · rw [cutOrig_cutV2, h]
  · exact cutOrig_cutEmb v e.1

private theorem cutEdge_inj {N : ℕ} (v : Fin N) : Function.Injective (cutEdge v) :=
  fun e₁ e₂ h => by
    have h1 := cutOrig_cutEdge v e₁; rw [h] at h1; exact h1.symm.trans (cutOrig_cutEdge v e₂)

private theorem cutEdge_isForward {N : ℕ} (v : Fin N) {e : Fin N × Fin N} (h : e.1 < e.2) :
    (cutEdge v e).1 < (cutEdge v e).2 := by
  dsimp only [cutEdge]
  split_ifs with he
  · change (cutV2 v).val < (cutEmb v e.2).val
    have hlt : v.val < e.2.val := by rw [← he]; exact h
    unfold cutV2 cutEmb; simp [show ¬ (e.2.val ≤ v.val) by omega]; omega
  · exact cutEmb_strictMono v h

private theorem cutEdge_fst_ne_cutV1 {N : ℕ} (v : Fin N) (e : Fin N × Fin N) :
    (cutEdge v e).1 ≠ cutV1 v := by
  dsimp only [cutEdge]
  split_ifs with he
  · exact (cutV1_ne_cutV2 v).symm
  · exact fun h => he (cutEmb_inj v (h.trans (cutEmb_self v).symm))

private theorem cutEdge_ne_out {m : ℕ} (v : Fin (m + 2)) (e : Fin (m + 2) × Fin (m + 2)) :
    cutEdge v e ≠ (cutV1 v, Fin.last (m + 2)) := fun h =>
  cutEdge_fst_ne_cutV1 v e (congrArg Prod.fst h)

private theorem cutEdge_ne_in {m : ℕ} (v : Fin (m + 2)) (e : Fin (m + 2) × Fin (m + 2)) :
    cutEdge v e ≠ (0, cutV2 v) := fun h =>
  cutEmb_ne_cutV2 v e.2 (congrArg Prod.snd h)

private theorem out_ne_in {m : ℕ} {v : Fin (m + 2)} (hv : v ≠ 0) :
    ((cutV1 v, Fin.last (m + 2)) : Fin (m + 3) × Fin (m + 3)) ≠ (0, cutV2 v) := fun h =>
  hv (Fin.ext (by simpa [cutV1] using congrArg (fun p => p.1.val) h))

/-- Definition 17: The vertex cut `cut(B, v)` of an unlayered ABP `B` at an internal vertex
`v ≠ source, sink`. Duplicates `v` into `v₁` (receiving incoming edges of `v` and connected to
`sink` with label `β = [v, t](0)`) and `v₂` (receiving a single edge from `source` with label
`α = [s, v](0)` and carrying outgoing edges of `v`). -/
noncomputable abbrev cut (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) : UnlayeredABP F σ :=
  { internalVerts := B.internalVerts + 1
    edges :=
      insert (⟨v.val, Nat.lt_succ_of_lt v.isLt⟩, Fin.last (B.internalVerts + 2))
        (insert (0, ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩)
          (B.edges.image fun e =>
            (if e.1 = v then ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩
             else if e.1.val ≤ v.val then ⟨e.1.val, Nat.lt_succ_of_lt e.1.isLt⟩
             else ⟨e.1.val + 1, Nat.succ_lt_succ e.1.isLt⟩,
             if e.2.val ≤ v.val then ⟨e.2.val, Nat.lt_succ_of_lt e.2.isLt⟩
             else ⟨e.2.val + 1, Nat.succ_lt_succ e.2.isLt⟩)))
    isForward := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · change v.val < B.internalVerts + 2
        have hlt : v.val < B.internalVerts + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) (fun h => hv_t (Fin.ext h))
        omega
      · rcases Finset.mem_insert.mp he1 with rfl | he2
        · change 0 < v.val + 1
          have hpos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv_s (Fin.ext h)
          omega
        · rcases Finset.mem_image.mp he2 with ⟨e₀, he₀, rfl⟩
          have hlt : e₀.1.val < e₀.2.val := B.isForward e₀ he₀
          dsimp only
          split_ifs with h1 h2 h3
          · have : e₀.1.val = v.val := congrArg Fin.val h1; exact absurd hlt (by omega)
          · change v.val + 1 < e₀.2.val + 1
            have : e₀.1.val = v.val := congrArg Fin.val h1; omega
          · exact hlt
          · change e₀.1.val < e₀.2.val + 1; omega
          · exact absurd hlt (by omega)
          · change e₀.1.val + 1 < e₀.2.val + 1; omega
    label := fun e =>
      if e = (⟨v.val, Nat.lt_succ_of_lt v.isLt⟩, Fin.last (B.internalVerts + 2)) then
        MvPolynomial.C (MvPolynomial.constantCoeff (B.polyBetween v B.sink))
      else if e = (0, ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩) then
        MvPolynomial.C (MvPolynomial.constantCoeff (B.polyBetween B.source v))
      else
        B.label
          (if h : e.1.val ≤ v.val then ⟨e.1.val, lt_of_le_of_lt h v.isLt⟩
           else ⟨e.1.val - 1, by have := e.1.isLt; omega⟩,
           if h : e.2.val ≤ v.val then ⟨e.2.val, lt_of_le_of_lt h v.isLt⟩
           else ⟨e.2.val - 1, by have := e.2.isLt; omega⟩) }

private theorem cut_edges_eq (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).edges =
      insert (cutV1 v, Fin.last (B.internalVerts + 2))
        (insert (0, cutV2 v) (B.edges.image (cutEdge v))) :=
  rfl

theorem size_cut (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).size = B.size + 1 := by
  change B.internalVerts + 1 + 2 = (B.internalVerts + 2) + 1
  omega

theorem edgeSize_cut (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).edgeSize = B.edgeSize + 2 := by
  change (B.cut v hv_s hv_t).edges.card = B.edges.card + 2
  rw [cut_edges_eq]
  have h1 : (cutV1 v, Fin.last (B.internalVerts + 2)) ∉
      insert (0, cutV2 v) (B.edges.image (cutEdge v)) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hEq | hImg
    · exact out_ne_in hv_s hEq
    · rcases Finset.mem_image.mp hImg with ⟨e, _, he⟩; exact cutEdge_ne_out v e he
  have h2 : (0, cutV2 v) ∉ B.edges.image (cutEdge v) := fun hImg => by
    rcases Finset.mem_image.mp hImg with ⟨e, _, he⟩; exact cutEdge_ne_in v e he
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_image_of_injective _ (cutEdge_inj v)]

private theorem cut_label_out (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).label (cutV1 v, Fin.last (B.internalVerts + 2)) =
      MvPolynomial.C (MvPolynomial.constantCoeff (B.polyBetween v B.sink)) := by
  simp [cutV1]

private theorem cut_label_in (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).label (0, cutV2 v) =
      MvPolynomial.C (MvPolynomial.constantCoeff (B.polyBetween B.source v)) := by
  change (if (0, cutV2 v) = (cutV1 v, Fin.last (B.internalVerts + 2)) then _
    else if (0, cutV2 v) = (0, cutV2 v) then _ else _) = _
  simp [(out_ne_in hv_s).symm]

private theorem cut_label_cutEdge (B : UnlayeredABP F σ) (v : Fin (B.internalVerts + 2))
    (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink)
    (e : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)) :
    (B.cut v hv_s hv_t).label (cutEdge v e) = B.label e := by
  change (if cutEdge v e = (cutV1 v, Fin.last (B.internalVerts + 2)) then _
    else if cutEdge v e = (0, cutV2 v) then _
    else B.label (cutOrig v (cutEdge v e).1, cutOrig v (cutEdge v e).2)) = B.label e
  simp only [cutEdge_ne_out v e, cutEdge_ne_in v e, ↓reduceIte, cutOrig_cutEdge]

theorem hasDegLe_cut {B : UnlayeredABP F σ} {Δ : ℕ} (hΔ : B.HasDegLe Δ)
    (v : Fin (B.internalVerts + 2)) (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).HasDegLe Δ := by
  rw [hasDegLe_iff] at hΔ ⊢
  intro e he
  rw [cut_edges_eq] at he
  rcases Finset.mem_insert.mp he with rfl | he1
  · rw [cut_label_out]; simp [MvPolynomial.totalDegree_C]
  · rcases Finset.mem_insert.mp he1 with rfl | he2
    · rw [cut_label_in]; simp [MvPolynomial.totalDegree_C]
    · rcases Finset.mem_image.mp he2 with ⟨e₀, he₀, rfl⟩
      rw [cut_label_cutEdge]
      exact hΔ e₀ he₀

/-- For a single cut at `v`, every vertex `x ≤ cutV1 v` satisfies
`(B.cut v hv_s hv_t).maxPathLenTo x ≤ B.maxPathLenTo (cutOrig v x)`. -/
private theorem maxPathLenTo_cut_le_of_le_v1 (B : UnlayeredABP F σ)
    (v : Fin (B.internalVerts + 2)) (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink)
    {x : Fin (B.internalVerts + 3)} (hx : x ≤ cutV1 v) :
    (B.cut v hv_s hv_t).maxPathLenTo x ≤ B.maxPathLenTo (cutOrig v x) := by
  induction hk : x.val using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [maxPathLenTo_eq (B.cut v hv_s hv_t)]
    apply Finset.sup_le
    intro w _
    dsimp only
    set y : Fin (B.internalVerts + 3) := ⟨w.val, Nat.lt_trans w.isLt x.isLt⟩
    split_ifs with hmem
    · have hih := ih y.val (by rw [← hk]; exact w.isLt) (le_trans (le_of_lt w.isLt) hx) rfl
      have hB : (cutOrig v y, cutOrig v x) ∈ B.edges := by
        change (y, x) ∈ insert (cutV1 v, Fin.last (B.internalVerts + 2))
          (insert (0, cutV2 v) (B.edges.image (cutEdge v))) at hmem
        rcases Finset.mem_insert.mp hmem with hOut | hmem1
        · have hxS : x.val = B.internalVerts + 2 := by
            simpa [Fin.last] using congrArg (fun p => p.2.val) hOut
          have hxv : x.val ≤ v.val := hx; have := v.isLt; omega
        · rcases Finset.mem_insert.mp hmem1 with hIn | hmem2
          · have hx2 : x.val = v.val + 1 := by
              simpa [cutV2] using congrArg (fun p => p.2.val) hIn
            have hxv : x.val ≤ v.val := hx; omega
          · rcases Finset.mem_image.mp hmem2 with ⟨e₀, he₀, heq⟩
            have horig := cutOrig_cutEdge v e₀; rw [heq] at horig; rwa [horig]
      have hstep := B.maxPathLenTo_lt_of_edge hB
      omega
    · exact Nat.zero_le _

/-- Pointwise polynomial invariant for `B.cut v hv_s hv_t` over a commutative ring. -/
private theorem polyBetween_cut_spec {R : Type*} [CommRing R] (B : UnlayeredABP R σ)
    (v : Fin (B.internalVerts + 2)) (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink)
    (x : Fin (B.internalVerts + 3)) :
    let B' := B.cut v hv_s hv_t
    let P' := B.polyBetween B.source v
    let α := MvPolynomial.constantCoeff P'
    let β := MvPolynomial.constantCoeff (B.polyBetween v B.sink)
    (x = cutV1 v → B'.polyBetween B'.source x = P') ∧
    (x ≠ cutV1 v → x ≠ B'.sink →
      B'.polyBetween B'.source x + (P' - MvPolynomial.C α) * B.polyBetween v (cutOrig v x) =
        B.polyBetween B.source (cutOrig v x)) ∧
    (x = B'.sink →
      B'.polyBetween B'.source x =
        B.toMvPolynomial - (P' - MvPolynomial.C α) * B.polyBetween v B.sink +
          P' * MvPolynomial.C β) := by
  classical
  set B' := B.cut v hv_s hv_t
  set P' := B.polyBetween B.source v
  set α := MvPolynomial.constantCoeff P'
  set β := MvPolynomial.constantCoeff (B.polyBetween v B.sink)
  have hsum_img : ∀ (u : Fin (B.internalVerts + 2)),
      (∑ e ∈ (B.edges.image (cutEdge v)).filter (·.2 = cutEmb v u),
          B'.polyBetween B'.source e.1 * B'.label e) =
        ∑ e₀ ∈ B.edges.filter (·.2 = u),
          B'.polyBetween B'.source (cutEdge v e₀).1 * B.label e₀ := by
    intro u
    have hfilt : (B.edges.image (cutEdge v)).filter (·.2 = cutEmb v u) =
        (B.edges.filter (·.2 = u)).image (cutEdge v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨e₀, he₀, rfl⟩, h2⟩; exact ⟨e₀, ⟨he₀, cutEmb_inj v h2⟩, rfl⟩
      · rintro ⟨e₀, ⟨he₀, h2⟩, rfl⟩; exact ⟨⟨e₀, he₀, rfl⟩, congrArg (cutEmb v) h2⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => cutEdge_inj v h)]
    exact Finset.sum_congr rfl fun e₀ _ => by rw [cut_label_cutEdge]
  have hne_sink_of_edge : ∀ {e₀ : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)},
      e₀ ∈ B.edges → (cutEdge v e₀).1 ≠ B'.sink := by
    intro e₀ he₀ hs
    have hfwd : (cutEdge v e₀).1.val < (cutEdge v e₀).2.val :=
      cutEdge_isForward v (B.isForward e₀ he₀)
    have h1 : (cutEdge v e₀).1.val = B.internalVerts + 2 := congrArg Fin.val hs
    have : (cutEdge v e₀).2.val < B.internalVerts + 3 := (cutEdge v e₀).2.isLt
    omega
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    have hsum_non_v1 : ∀ (u : Fin (B.internalVerts + 2)),
        (cutEmb v u).val ≤ k → u ≠ B.source → u ≠ v →
        (∑ e₀ ∈ B.edges.filter (·.2 = u),
            B'.polyBetween B'.source (cutEdge v e₀).1 * B.label e₀) +
          (P' - MvPolynomial.C α) * B.polyBetween v u =
          B.polyBetween B.source u := by
      intro u hule hu_s hu_v
      rw [B.polyBetween_eq_sum_inEdges hu_s.symm, B.polyBetween_eq_sum_inEdges hu_v.symm,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₀ he₀ => ?_
      rcases Finset.mem_filter.mp he₀ with ⟨he₀E, he₀2⟩
      have hfwd : (cutEdge v e₀).1 < (cutEdge v e₀).2 := cutEdge_isForward v (B.isForward e₀ he₀E)
      have hlt : (cutEdge v e₀).1.val < k := by
        have h2 : (cutEdge v e₀).2 = cutEmb v u := by simp [cutEdge, he₀2]
        have : (cutEdge v e₀).1.val < (cutEmb v u).val := by rw [← h2]; exact hfwd
        omega
      have hih := (ih _ hlt (cutEdge v e₀).1 rfl).2.1 (cutEdge_fst_ne_cutV1 v e₀)
        (hne_sink_of_edge he₀E)
      have horig1 : cutOrig v (cutEdge v e₀).1 = e₀.1 := congrArg Prod.fst (cutOrig_cutEdge v e₀)
      rw [horig1] at hih
      calc B'.polyBetween B'.source (cutEdge v e₀).1 * B.label e₀ +
            (P' - MvPolynomial.C α) * (B.polyBetween v e₀.1 * B.label e₀)
          = (B'.polyBetween B'.source (cutEdge v e₀).1 +
              (P' - MvPolynomial.C α) * B.polyBetween v e₀.1) * B.label e₀ := by ring
        _ = B.polyBetween B.source e₀.1 * B.label e₀ := by rw [hih]
    refine ⟨?_, ?_, ?_⟩
    · intro hx1
      have hne0 : B'.source ≠ x := fun hEq =>
        hv_s (Fin.ext (show v.val = 0 from (congrArg Fin.val (hEq.trans hx1)).symm))
      rw [B'.polyBetween_eq_sum_inEdges hne0]
      have hfilt : B'.edges.filter (·.2 = x) =
          (B.edges.image (cutEdge v)).filter (·.2 = cutEmb v v) := by
        ext e
        rw [cut_edges_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, cutEmb_self, hx1]
        refine ⟨?_, fun ⟨h3, he2⟩ => ⟨Or.inr (Or.inr h3), he2⟩⟩
        rintro ⟨rfl | rfl | h3, he2⟩
        · have hv_val := congrArg Fin.val he2
          simp [cutV1, Fin.last] at hv_val
          exact absurd (Fin.ext (by omega)) hv_t
        · exact absurd he2.symm (cutV1_ne_cutV2 v)
        · exact ⟨h3, he2⟩
      rw [hfilt, hsum_img v]
      dsimp only [P']
      rw [B.polyBetween_eq_sum_inEdges hv_s.symm]
      refine Finset.sum_congr rfl fun e₀ he₀ => ?_
      rcases Finset.mem_filter.mp he₀ with ⟨he₀E, he₀2⟩
      have hlt_v : e₀.1 < v := by rw [← he₀2]; exact B.isForward e₀ he₀E
      have hfwd : (cutEdge v e₀).1 < (cutEdge v e₀).2 := cutEdge_isForward v (B.isForward e₀ he₀E)
      have hlt : (cutEdge v e₀).1.val < k := by
        have h2 : (cutEdge v e₀).2 = x := by rw [hx1]; simp [cutEdge, he₀2, cutEmb_self]
        have : (cutEdge v e₀).1.val < x.val := by rw [← h2]; exact hfwd
        omega
      have hih := (ih _ hlt (cutEdge v e₀).1 rfl).2.1 (cutEdge_fst_ne_cutV1 v e₀)
        (hne_sink_of_edge he₀E)
      have horig1 : cutOrig v (cutEdge v e₀).1 = e₀.1 := congrArg Prod.fst (cutOrig_cutEdge v e₀)
      rw [horig1, B.polyBetween_eq_zero_of_lt hlt_v, mul_zero, add_zero] at hih
      rw [hih]
    · intro hx1 hxs
      by_cases hx0 : x = B'.source
      · have hux : cutOrig v x = B.source := by
          rw [hx0]; exact (cutOrig_eq_zero_iff hv_s 0).mpr rfl
        have hlt0 : B.source < v := Nat.pos_of_ne_zero fun h => hv_s (Fin.ext h)
        rw [hux, hx0, B'.polyBetween_self, B.polyBetween_self, B.polyBetween_eq_zero_of_lt hlt0,
          mul_zero, add_zero]
      · by_cases hx2 : x = cutV2 v
        · rw [B'.polyBetween_eq_sum_inEdges (Ne.symm hx0)]
          have hfilt : B'.edges.filter (·.2 = x) = {(0, cutV2 v)} := by
            ext e
            rw [cut_edges_eq]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hx2]
            refine ⟨?_, fun h => by subst h; exact ⟨Or.inr (Or.inl rfl), rfl⟩⟩
            rintro ⟨rfl | rfl | h3, he2⟩
            · have hv_val := congrArg Fin.val he2
              simp [cutV2, Fin.last] at hv_val
              exact absurd (Fin.ext hv_val.symm) hv_t
            · rfl
            · rcases Finset.mem_image.mp h3 with ⟨e₀, _, rfl⟩
              exact absurd he2 (cutEmb_ne_cutV2 v e₀.2)
          rw [hfilt, Finset.sum_singleton]
          have hsrc : (0 : Fin (B.internalVerts + 3)) = B'.source := rfl
          rw [hsrc, B'.polyBetween_self, one_mul, ← hsrc, cut_label_in, hx2, cutOrig_cutV2,
            B.polyBetween_self, mul_one]
          ring
        · set u := cutOrig v x
          have hxu : cutEmb v u = x := cutEmb_cutOrig_of_ne_cutV2 v hx2
          have hu_s : u ≠ B.source := fun h => hx0 ((cutOrig_eq_zero_iff hv_s x).mp h)
          have hu_v : u ≠ v := fun h => ((cutOrig_eq_self_iff v x).mp h).elim hx1 hx2
          rw [B'.polyBetween_eq_sum_inEdges (Ne.symm hx0)]
          have hfilt : B'.edges.filter (·.2 = x) =
              (B.edges.image (cutEdge v)).filter (·.2 = cutEmb v u) := by
            ext e
            rw [cut_edges_eq]
            simp only [Finset.mem_filter, Finset.mem_insert, hxu]
            refine ⟨?_, fun ⟨h3, he2⟩ => ⟨Or.inr (Or.inr h3), he2⟩⟩
            rintro ⟨rfl | rfl | h3, he2⟩
            · exact absurd he2.symm hxs
            · exact absurd he2.symm hx2
            · exact ⟨h3, he2⟩
          rw [hfilt, hsum_img u]
          exact hsum_non_v1 u (by rw [hxu, hx]) hu_s hu_v
    · intro hxs
      rw [B'.polyBetween_eq_sum_inEdges (by rw [hxs]; exact B'.source_ne_sink)]
      have hxl : x = Fin.last (B.internalVerts + 2) := hxs
      have hsink_emb : cutEmb v B.sink = Fin.last (B.internalVerts + 2) := cutEmb_last hv_t
      have hfilt : B'.edges.filter (·.2 = x) =
          insert (cutV1 v, Fin.last (B.internalVerts + 2))
            ((B.edges.image (cutEdge v)).filter (·.2 = cutEmb v B.sink)) := by
        ext e
        rw [cut_edges_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, hsink_emb, hxl]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | h3, he2⟩
          · exact Or.inl rfl
          · have hv_val : v.val = B.internalVerts + 1 := by
              simpa [cutV2, Fin.last] using congrArg Fin.val he2
            exact absurd (Fin.ext hv_val) hv_t
          · exact Or.inr ⟨h3, he2⟩
        · rintro (rfl | ⟨h3, he2⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr (Or.inr h3), he2⟩
      have hnotmem : (cutV1 v, Fin.last (B.internalVerts + 2)) ∉
          (B.edges.image (cutEdge v)).filter (·.2 = cutEmb v B.sink) := by
        intro hmem
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨e₀, _, heq⟩
        exact cutEdge_ne_out v e₀ heq
      rw [hfilt, Finset.sum_insert hnotmem, hsum_img B.sink]
      have hv1_lt : (cutV1 v).val < k := by
        have hlt : v.val < B.internalVerts + 2 := v.isLt
        have hxval : k = B.internalVerts + 2 := by rw [← hx, hxl]; rfl
        simp [cutV1]; omega
      have hv1_eq : B'.polyBetween B'.source (cutV1 v) = P' := (ih _ hv1_lt (cutV1 v) rfl).1 rfl
      have hrest := hsum_non_v1 B.sink (by rw [hsink_emb, ← hxl,
        hx]) B.source_ne_sink.symm hv_t.symm
      rw [hv1_eq, cut_label_out]
      have hsub :
          (∑ e₀ ∈ B.edges.filter (·.2 = B.sink),
            B'.polyBetween B'.source (cutEdge v e₀).1 * B.label e₀) =
          B.toMvPolynomial - (P' - MvPolynomial.C α) * B.polyBetween v B.sink :=
        eq_sub_of_add_eq hrest
      rw [hsub]
      ring

end Cut

end UnlayeredABP

/-! ### 3. Structural Invariant for Single and Repeated Vertex Cuts -/

section CutInvariant

/-- Role of each vertex in an ABP obtained from `B` by sequentially cutting a vertex set `S`. -/
private inductive CutKind where
  | uncut
  | v1
  | v2
  deriving DecidableEq

/-- Structural invariant maintained along a sequence of vertex cuts of `S` in `B`. -/
private structure CutInv {F σ : Type*} [CommSemiring F] (B : UnlayeredABP F σ)
    (S : Finset (Fin (B.internalVerts + 2))) (A : UnlayeredABP F σ)
    (orig : Fin (A.internalVerts + 2) → Fin (B.internalVerts + 2))
    (kind : Fin (A.internalVerts + 2) → CutKind) : Prop where
  orig_source : orig A.source = B.source
  orig_sink : orig A.sink = B.sink
  kind_source : kind A.source = .uncut
  kind_sink : kind A.sink = .uncut
  orig_mem_iff : ∀ x, orig x ∈ S ↔ kind x ≠ .uncut
  v1_out : ∀ {y x}, (y, x) ∈ A.edges → kind y = .v1 → x = A.sink
  v2_in : ∀ {y x}, (y, x) ∈ A.edges → kind x = .v2 → y = A.source
  edge_cases : ∀ {y x}, (y, x) ∈ A.edges →
    (y = A.source ∧ kind x = .v2) ∨ (kind y = .v1 ∧ x = A.sink) ∨ (orig y, orig x) ∈ B.edges
  uncut_inj : ∀ {x y}, kind x = .uncut → kind y = .uncut → orig x = orig y → x = y
  uncut_exists : ∀ {u}, u ∉ S → ∃ x, orig x = u ∧ kind x = .uncut

private theorem cutInv_empty {F σ : Type*} [CommSemiring F] (B : UnlayeredABP F σ) :
    CutInv B ∅ B id (fun _ => .uncut) where
  orig_source := rfl
  orig_sink := rfl
  kind_source := rfl
  kind_sink := rfl
  orig_mem_iff := by simp
  v1_out := fun _ h => by cases h
  v2_in := fun _ h => by cases h
  edge_cases := fun h => Or.inr (Or.inr h)
  uncut_inj := fun _ _ h => h
  uncut_exists := fun _ => ⟨_, rfl, rfl⟩

private theorem cutInv_step {F σ : Type*} [CommSemiring F] {B : UnlayeredABP F σ}
    {S : Finset (Fin (B.internalVerts + 2))} {A : UnlayeredABP F σ}
    {orig : Fin (A.internalVerts + 2) → Fin (B.internalVerts + 2)}
    {kind : Fin (A.internalVerts + 2) → CutKind}
    (inv : CutInv B S A orig kind) {u : Fin (B.internalVerts + 2)} (huS : u ∉ S)
    {v : Fin (A.internalVerts + 2)} (hvu : orig v = u) (hvk : kind v = .uncut)
    (hv_s : v ≠ A.source) (hv_t : v ≠ A.sink) :
    CutInv B (insert u S) (A.cut v hv_s hv_t)
      (fun x => orig (UnlayeredABP.cutOrig v x))
      (fun x =>
        if x = UnlayeredABP.cutV1 v then .v1
        else if x = UnlayeredABP.cutV2 v then .v2
        else kind (UnlayeredABP.cutOrig v x)) := by
  have hsrc_ne1 : (A.cut v hv_s hv_t).source ≠ UnlayeredABP.cutV1 v := fun h =>
    hv_s (Fin.ext (show v.val = 0 from (congrArg Fin.val h).symm))
  have hsrc_ne2 : (A.cut v hv_s hv_t).source ≠ UnlayeredABP.cutV2 v := fun h => by
    have : (0 : ℕ) = v.val + 1 := congrArg Fin.val h; omega
  have hsink_ne1 : (A.cut v hv_s hv_t).sink ≠ UnlayeredABP.cutV1 v := fun h => by
    have : A.internalVerts + 2 = v.val := congrArg Fin.val h; have := v.isLt; omega
  have hsink_ne2 : (A.cut v hv_s hv_t).sink ≠ UnlayeredABP.cutV2 v := fun h => by
    have hval : A.internalVerts + 2 = v.val + 1 := congrArg Fin.val h
    exact hv_t (Fin.ext (show v.val = A.internalVerts + 1 by omega))
  have hco_src : UnlayeredABP.cutOrig v (A.cut v hv_s hv_t).source = A.source :=
    (UnlayeredABP.cutOrig_eq_zero_iff hv_s _).mpr rfl
  have hco_sink : UnlayeredABP.cutOrig v (A.cut v hv_s hv_t).sink = A.sink :=
    (UnlayeredABP.cutOrig_eq_last_iff hv_t _).mpr rfl
  have horig_eq_u : ∀ y, orig y = u ↔ y = v := fun y =>
    ⟨fun hy => inv.uncut_inj
        (by by_contra hne; exact huS (hy ▸ (inv.orig_mem_iff y).mpr hne)) hvk (hy.trans hvu.symm),
      fun h => h ▸ hvu⟩
  refine
    { orig_source := by rw [hco_src, inv.orig_source]
      orig_sink := by rw [hco_sink, inv.orig_sink]
      kind_source := by simp [hsrc_ne1, hsrc_ne2, hco_src, inv.kind_source]
      kind_sink := by simp [hsink_ne1, hsink_ne2, hco_sink, inv.kind_sink]
      orig_mem_iff := by
        intro x
        dsimp only
        rw [Finset.mem_insert]
        by_cases hx1 : x = UnlayeredABP.cutV1 v
        · simp [hx1, UnlayeredABP.cutOrig_cutV1, hvu]
        · by_cases hx2 : x = UnlayeredABP.cutV2 v
          · simp [hx2, (UnlayeredABP.cutV1_ne_cutV2 v).symm, UnlayeredABP.cutOrig_cutV2, hvu]
          · have hco_ne : UnlayeredABP.cutOrig v x ≠ v := fun h =>
              ((UnlayeredABP.cutOrig_eq_self_iff v x).mp h).elim hx1 hx2
            have horig_ne : orig (UnlayeredABP.cutOrig v x) ≠ u := fun h =>
              hco_ne ((horig_eq_u _).mp h)
            simp [hx1, hx2, horig_ne, inv.orig_mem_iff]
      v1_out := by
        intro y x hyx hy1
        dsimp only at hy1
        rw [UnlayeredABP.cut_edges_eq] at hyx
        rcases Finset.mem_insert.mp hyx with hOut | hyx1
        · exact congrArg Prod.snd hOut
        · rcases Finset.mem_insert.mp hyx1 with hIn | hyx2
          · have hy0 : y = (A.cut v hv_s hv_t).source := congrArg Prod.fst hIn
            rw [hy0] at hy1
            simp [hsrc_ne1, hsrc_ne2, hco_src, inv.kind_source] at hy1
          · rcases Finset.mem_image.mp hyx2 with ⟨e₀, he₀, heq⟩
            have hy_eq : (UnlayeredABP.cutEdge v e₀).1 = y := congrArg Prod.fst heq
            have hy_ne1 : y ≠ UnlayeredABP.cutV1 v :=
              hy_eq ▸ UnlayeredABP.cutEdge_fst_ne_cutV1 v e₀
            have hy_ne2 : y ≠ UnlayeredABP.cutV2 v := fun h2 => by
              rw [h2] at hy1; simp [(UnlayeredABP.cutV1_ne_cutV2 v).symm] at hy1
            have hyk : kind (UnlayeredABP.cutOrig v y) = .v1 := by
              simpa [hy_ne1, hy_ne2] using hy1
            have horig := UnlayeredABP.cutOrig_cutEdge v e₀
            rw [heq] at horig
            exact (UnlayeredABP.cutOrig_eq_last_iff hv_t x).mp (inv.v1_out (horig ▸ he₀) hyk)
      v2_in := by
        intro y x hyx hx2
        dsimp only at hx2
        rw [UnlayeredABP.cut_edges_eq] at hyx
        rcases Finset.mem_insert.mp hyx with hOut | hyx1
        · have hxS : x = (A.cut v hv_s hv_t).sink := congrArg Prod.snd hOut
          rw [hxS] at hx2
          simp [hsink_ne1, hsink_ne2, hco_sink, inv.kind_sink] at hx2
        · rcases Finset.mem_insert.mp hyx1 with hIn | hyx2
          · exact congrArg Prod.fst hIn
          · rcases Finset.mem_image.mp hyx2 with ⟨e₀, he₀, heq⟩
            have hx_eq : UnlayeredABP.cutEmb v e₀.2 = x := congrArg Prod.snd heq
            have hx_ne2 : x ≠ UnlayeredABP.cutV2 v :=
              hx_eq ▸ UnlayeredABP.cutEmb_ne_cutV2 v e₀.2
            have hx_ne1 : x ≠ UnlayeredABP.cutV1 v := fun h1 => by rw [h1] at hx2; simp at hx2
            have hxk : kind (UnlayeredABP.cutOrig v x) = .v2 := by
              simpa [hx_ne1, hx_ne2] using hx2
            have horig := UnlayeredABP.cutOrig_cutEdge v e₀
            rw [heq] at horig
            exact (UnlayeredABP.cutOrig_eq_zero_iff hv_s y).mp (inv.v2_in (horig ▸ he₀) hxk)
      edge_cases := by
        intro y x hyx
        dsimp only
        rw [UnlayeredABP.cut_edges_eq] at hyx
        rcases Finset.mem_insert.mp hyx with hOut | hyx1
        · have hy1 : y = UnlayeredABP.cutV1 v := congrArg Prod.fst hOut
          exact Or.inr (Or.inl ⟨by simp [hy1], congrArg Prod.snd hOut⟩)
        · rcases Finset.mem_insert.mp hyx1 with hIn | hyx2
          · have hx2 : x = UnlayeredABP.cutV2 v := congrArg Prod.snd hIn
            exact Or.inl ⟨congrArg Prod.fst hIn,
              by simp [hx2, (UnlayeredABP.cutV1_ne_cutV2 v).symm]⟩
          · rcases Finset.mem_image.mp hyx2 with ⟨e₀, he₀, heq⟩
            have horig := UnlayeredABP.cutOrig_cutEdge v e₀
            rw [heq] at horig
            rcases inv.edge_cases (horig ▸ he₀) with ⟨hy0, hxk2⟩ | ⟨hyk1, hxS⟩ | hB
            · refine Or.inl ⟨(UnlayeredABP.cutOrig_eq_zero_iff hv_s y).mp hy0, ?_⟩
              have hx_ne1 : x ≠ UnlayeredABP.cutV1 v := fun h1 => by
                rw [h1, UnlayeredABP.cutOrig_cutV1, hvk] at hxk2; cases hxk2
              have hx_eq : UnlayeredABP.cutEmb v e₀.2 = x := congrArg Prod.snd heq
              have hx_ne2 : x ≠ UnlayeredABP.cutV2 v :=
                hx_eq ▸ UnlayeredABP.cutEmb_ne_cutV2 v e₀.2
              simp [hx_ne1, hx_ne2, hxk2]
            · refine Or.inr (Or.inl ⟨?_, (UnlayeredABP.cutOrig_eq_last_iff hv_t x).mp hxS⟩)
              have hy_eq : (UnlayeredABP.cutEdge v e₀).1 = y := congrArg Prod.fst heq
              have hy_ne1 : y ≠ UnlayeredABP.cutV1 v :=
                hy_eq ▸ UnlayeredABP.cutEdge_fst_ne_cutV1 v e₀
              have hy_ne2 : y ≠ UnlayeredABP.cutV2 v := fun h2 => by
                rw [h2, UnlayeredABP.cutOrig_cutV2, hvk] at hyk1; cases hyk1
              simp [hy_ne1, hy_ne2, hyk1]
            · exact Or.inr (Or.inr hB)
      uncut_inj := by
        intro x y hxk hyk hxy
        dsimp only at hxk hyk hxy
        have hx_ne1 : x ≠ UnlayeredABP.cutV1 v := fun h => by rw [h] at hxk; simp at hxk
        have hx_ne2 : x ≠ UnlayeredABP.cutV2 v := fun h => by
          rw [h] at hxk; simp [(UnlayeredABP.cutV1_ne_cutV2 v).symm] at hxk
        have hy_ne1 : y ≠ UnlayeredABP.cutV1 v := fun h => by rw [h] at hyk; simp at hyk
        have hy_ne2 : y ≠ UnlayeredABP.cutV2 v := fun h => by
          rw [h] at hyk; simp [(UnlayeredABP.cutV1_ne_cutV2 v).symm] at hyk
        have hco := inv.uncut_inj (by simpa [hx_ne1, hx_ne2] using hxk)
          (by simpa [hy_ne1, hy_ne2] using hyk) hxy
        rw [← UnlayeredABP.cutEmb_cutOrig_of_ne_cutV2 v hx_ne2,
          ← UnlayeredABP.cutEmb_cutOrig_of_ne_cutV2 v hy_ne2, hco]
      uncut_exists := by
        intro w hw
        obtain ⟨y, hyw, hyk⟩ := inv.uncut_exists fun h => hw (Finset.mem_insert_of_mem h)
        have hyv : y ≠ v := fun h => hw (Finset.mem_insert.mpr (Or.inl (hyw.symm.trans (h ▸ hvu))))
        have hne1 : UnlayeredABP.cutEmb v y ≠ UnlayeredABP.cutV1 v := fun h =>
          hyv (UnlayeredABP.cutEmb_inj v (h.trans (UnlayeredABP.cutEmb_self v).symm))
        refine ⟨UnlayeredABP.cutEmb v y, by simp [UnlayeredABP.cutOrig_cutEmb, hyw],
          by simp [hne1, UnlayeredABP.cutEmb_ne_cutV2 v y, UnlayeredABP.cutOrig_cutEmb, hyk]⟩ }

/-- Unified depth bound for any ABP satisfying `CutInv B S A orig kind`: covers both Claim 18(2)
(for `S = {v}`) and Lemma 21 (for `S = U`). -/
private theorem cutInv_depth_le_general {F σ : Type*} [CommSemiring F] {B : UnlayeredABP F σ}
    {S : Finset (Fin (B.internalVerts + 2))} {A : UnlayeredABP F σ}
    {orig : Fin (A.internalVerts + 2) → Fin (B.internalVerts + 2)}
    {kind : Fin (A.internalVerts + 2) → CutKind}
    (inv : CutInv B S A orig kind) {m₀ M₁ : ℕ}
    (hS_lo : ∀ s ∈ S, m₀ ≤ B.maxPathLenTo s)
    (hv1 : ∀ x, kind x = .v1 → A.maxPathLenTo x ≤ M₁) :
    A.depth ≤ max (max (B.withoutVerts S).depth (M₁ + 1)) (B.depth - m₀ + 1) := by
  classical
  let reachS : Fin (B.internalVerts + 2) → Prop := fun w => ∃ s ∈ S, B.Reachable s w
  have hreach_ge : ∀ w, reachS w → m₀ ≤ B.maxPathLenTo w := by
    rintro w ⟨s, hsS, hR⟩
    exact le_trans (hS_lo s hsS) (UnlayeredABP.reachable_le_maxPathLenTo hR)
  have hbound : ∀ x : Fin (A.internalVerts + 2),
      (kind x = .v2 → A.maxPathLenTo x ≤ 1) ∧
      (kind x = .uncut →
        A.maxPathLenTo x ≤
          max (max ((B.withoutVerts S).maxPathLenTo (orig x)) (if x = A.sink then M₁ + 1 else 0))
            (if reachS (orig x) then B.maxPathLenTo (orig x) - m₀ + 1 else 0)) := by
    intro x
    induction hx : x.val using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      refine ⟨?_, ?_⟩
      · intro hxk2
        rw [UnlayeredABP.maxPathLenTo_eq A]
        apply Finset.sup_le
        intro w _
        dsimp only
        split_ifs with hmem
        · rw [inv.v2_in hmem hxk2, UnlayeredABP.maxPathLenTo_source]
        · exact Nat.zero_le _
      · intro hxku
        rw [UnlayeredABP.maxPathLenTo_eq A]
        apply Finset.sup_le
        intro w _
        dsimp only
        set y : Fin (A.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt x.isLt⟩
        by_cases hmem : (y, x) ∈ A.edges
        · simp only [hmem, ↓reduceIte]
          have hy_ih := ih y.val (by rw [← hx]; exact w.isLt) y rfl
          have hy_ns : y ≠ A.sink := A.no_out_sink hmem
          cases hyk : kind y with
          | v1 =>
            have hxs : x = A.sink := inv.v1_out hmem hyk
            have hy1 := hv1 y hyk
            simp only [hxs, ↓reduceIte]
            exact le_trans (Nat.succ_le_succ hy1) (le_trans (le_max_right _ _) (le_max_left _ _))
          | v2 =>
            have hB : (orig y, orig x) ∈ B.edges := by
              rcases inv.edge_cases hmem with ⟨_, hxk2⟩ | ⟨hyk1, _⟩ | hB
              · rw [hxku] at hxk2; cases hxk2
              · rw [hyk] at hyk1; cases hyk1
              · exact hB
            have hyS : orig y ∈ S := (inv.orig_mem_iff y).mpr (by rw [hyk]; decide)
            have hRx : reachS (orig x) := ⟨orig y, hyS, Relation.ReflTransGen.single hB⟩
            have hy1 := hy_ih.1 hyk
            have hm0y := hS_lo (orig y) hyS
            have hstepB := B.maxPathLenTo_lt_of_edge hB
            rw [ite_eq_left_iff.mpr fun h => absurd hRx h]
            exact le_trans (by omega) (le_max_right _ _)
          | uncut =>
            have hB : (orig y, orig x) ∈ B.edges := by
              rcases inv.edge_cases hmem with ⟨_, hxk2⟩ | ⟨hyk1, _⟩ | hB
              · rw [hxku] at hxk2; cases hxk2
              · rw [hyk] at hyk1; cases hyk1
              · exact hB
            have hW : (orig y, orig x) ∈ (B.withoutVerts S).edges :=
              UnlayeredABP.mem_withoutVerts_edges.mpr
                ⟨hB, fun h => (inv.orig_mem_iff y).mp h hyk,
                  fun h => (inv.orig_mem_iff x).mp h hxku⟩
            have hstepW := (B.withoutVerts S).maxPathLenTo_lt_of_edge hW
            have hstepB := B.maxPathLenTo_lt_of_edge hB
            have hy_u := hy_ih.2 hyk
            simp only [hy_ns, ↓reduceIte, Nat.max_zero] at hy_u
            rcases le_max_iff.mp hy_u with h1 | h2
            · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
            · by_cases hRy : reachS (orig y)
              · rcases hRy with ⟨s₀, hs₀, hRs⟩
                have hRx : reachS (orig x) := ⟨s₀, hs₀, Relation.ReflTransGen.tail hRs hB⟩
                have hm0y := hreach_ge (orig y) ⟨s₀, hs₀, hRs⟩
                rw [ite_eq_left_iff.mpr fun h => absurd ⟨s₀, hs₀, hRs⟩ h] at h2
                rw [ite_eq_left_iff.mpr fun h => absurd hRx h]
                exact le_trans (by omega) (le_max_right _ _)
              · rw [ite_eq_right_iff.mpr fun h => absurd h hRy] at h2
                have hy0 : A.maxPathLenTo y = 0 := Nat.le_zero.mp h2
                rw [hy0]
                exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
        · simp only [hmem, ↓reduceIte]
          exact Nat.zero_le _
  rw [UnlayeredABP.depth_le_iff]
  intro x
  cases hxk : kind x with
  | v1 =>
    exact le_trans (hv1 x hxk)
      (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  | v2 =>
    exact le_trans ((hbound x).1 hxk) (le_trans (by omega) (le_max_right _ _))
  | uncut =>
    refine le_trans ((hbound x).2 hxk) (max_le (max_le ?_ ?_) ?_)
    · exact le_trans ((B.withoutVerts S).maxPathLenTo_le_depth _)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · split_ifs
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact Nat.zero_le _
    · split_ifs
      · have hb := B.maxPathLenTo_le_depth (orig x)
        exact le_trans (by omega) (le_max_right _ _)
      · exact Nat.zero_le _

/-- Non-sink vertices in a `CutInv` ABP never exceed their original `maxPathLenTo` when all cut
vertices have positive depth in `B`. -/
private theorem cutInv_maxPathLenTo_le {F σ : Type*} [CommSemiring F] {B : UnlayeredABP F σ}
    {U : Finset (Fin (B.internalVerts + 2))} {A : UnlayeredABP F σ}
    {orig : Fin (A.internalVerts + 2) → Fin (B.internalVerts + 2)}
    {kind : Fin (A.internalVerts + 2) → CutKind}
    (inv : CutInv B U A orig kind) (hpos : ∀ u ∈ U, 1 ≤ B.maxPathLenTo u)
    {x : Fin (A.internalVerts + 2)} (hxs : x ≠ A.sink) :
    A.maxPathLenTo x ≤ B.maxPathLenTo (orig x) := by
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [UnlayeredABP.maxPathLenTo_eq A]
    apply Finset.sup_le
    intro w _
    dsimp only
    set y : Fin (A.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt x.isLt⟩
    split_ifs with hmem
    · rcases inv.edge_cases hmem with ⟨hy0, hxk2⟩ | ⟨_, hxs'⟩ | hB
      · rw [hy0, UnlayeredABP.maxPathLenTo_source, zero_add]
        exact hpos (orig x) ((inv.orig_mem_iff x).mpr (by rw [hxk2]; decide))
      · exact absurd hxs' hxs
      · have hih := ih y.val (by rw [← hx]; exact w.isLt) (x := y) (A.no_out_sink hmem) rfl
        have hstep := B.maxPathLenTo_lt_of_edge hB
        omega
    · exact Nat.zero_le _

end CutInvariant

/-! ### 4. Claim 18 -/

/-- Claim 18: Properties of the vertex cut `B.cut v hv_s hv_t` (vertex count, edge count, depth
bound, and polynomial identity). -/
theorem claim_18 {F σ : Type*} [CommRing F] (B : UnlayeredABP F σ)
    (v : Fin (B.internalVerts + 2)) (hv_s : v ≠ B.source) (hv_t : v ≠ B.sink) :
    (B.cut v hv_s hv_t).size = B.size + 1 ∧
    (B.cut v hv_s hv_t).edgeSize = B.edgeSize + 2 ∧
    (B.cut v hv_s hv_t).depth ≤
      max (max (B.withoutVerts {v}).depth (B.maxPathLenTo v + 1))
        (B.depth - B.maxPathLenTo v + 1) ∧
    ∃ (P Q : MvPolynomial σ F) (δ : F),
      HasZeroConstTerm P ∧ HasZeroConstTerm Q ∧
      (B.cut v hv_s hv_t).toMvPolynomial = B.toMvPolynomial - P * Q - MvPolynomial.C δ := by
  refine ⟨B.size_cut v hv_s hv_t, B.edgeSize_cut v hv_s hv_t, ?_, ?_⟩
  · have inv1 := cutInv_step (cutInv_empty B) (Finset.notMem_empty v) rfl rfl hv_s hv_t
    have hsing : insert v (∅ : Finset (Fin (B.internalVerts + 2))) = {v} := rfl
    rw [hsing] at inv1
    refine cutInv_depth_le_general inv1 (fun s hs => by simp [Finset.mem_singleton.mp hs]) ?_
    intro x hxk1
    have hx1 : x = UnlayeredABP.cutV1 v := by
      by_contra hne
      dsimp only at hxk1
      split_ifs at hxk1 with h1
      exact hne h1
    rw [hx1]
    simpa [UnlayeredABP.cutOrig_cutV1] using
      UnlayeredABP.maxPathLenTo_cut_le_of_le_v1 B v hv_s hv_t le_rfl
  · set P' := B.polyBetween B.source v
    set Q' := B.polyBetween v B.sink
    set α := MvPolynomial.constantCoeff P'
    set β := MvPolynomial.constantCoeff Q'
    refine ⟨P' - MvPolynomial.C α, Q' - MvPolynomial.C β, -(α * β),
      hasZeroConstTerm_sub_C P', hasZeroConstTerm_sub_C Q', ?_⟩
    have hpoly := (UnlayeredABP.polyBetween_cut_spec B v hv_s hv_t (B.cut v hv_s hv_t).sink).2.2 rfl
    change (B.cut v hv_s hv_t).toMvPolynomial = _ at hpoly
    rw [hpoly, map_neg, map_mul]
    ring

/-! ### 5. Lemma 19 (Valiant's Depth-Halving Lemma) -/

section Valiant

/-- Remove bit `i` from the binary representation of `x`. -/
private def dropBit (i x : ℕ) : ℕ :=
  (x / 2 ^ (i + 1)) * 2 ^ i + x % 2 ^ i

private theorem xor_ne_zero_of_ne {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro h0
  apply h
  apply Nat.eq_of_testBit_eq
  intro t
  have ht := congrArg (fun x => x.testBit t) h0
  rw [Nat.testBit_xor, Nat.zero_testBit] at ht
  cases ha : a.testBit t <;> cases hb : b.testBit t <;> simp_all

private theorem testBit_log_self {x : ℕ} (hx : x ≠ 0) : x.testBit (Nat.log 2 x) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx
  have h2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hge : 1 ≤ x / 2 ^ Nat.log 2 x := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have hlt : x / 2 ^ Nat.log 2 x < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ, Nat.mul_comm] using h2
  have hdiv : x / 2 ^ Nat.log 2 x = 1 := by omega
  simp [hdiv]

private theorem dropBit_lt {i m x : ℕ} (hi : i ≤ m) (hx : x < 2 ^ (m + 1)) :
    dropBit i x < 2 ^ m := by
  unfold dropBit
  have hdiv : x / 2 ^ (i + 1) < 2 ^ (m - i) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show m - i + (i + 1) = m + 1 by omega]
    exact hx
  have hmod : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  have hmul : (x / 2 ^ (i + 1) + 1) * 2 ^ i ≤ 2 ^ m := by
    have := Nat.mul_le_mul_right (2 ^ i) hdiv
    rwa [← pow_add, show m - i + i = m by omega] at this
  have hstep : (x / 2 ^ (i + 1)) * 2 ^ i + x % 2 ^ i < (x / 2 ^ (i + 1) + 1) * 2 ^ i := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hmod _
  exact lt_of_lt_of_le hstep hmul

private theorem testBit_dropBit (i x t : ℕ) :
    (dropBit i x).testBit t = x.testBit (if t < i then t else t + 1) := by
  unfold dropBit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hlt
  · have hpow : 2 ^ i = 2 ^ (i - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
    have hdiv : ((x / 2 ^ (i + 1)) * 2 ^ i + x % 2 ^ i) / 2 ^ t =
        (x / 2 ^ (i + 1)) * 2 ^ (i - t) + (x % 2 ^ i) / 2 ^ t := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.add_comm]
    have hdvd : 2 ∣ 2 ^ (i - t) := dvd_pow_self 2 (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hmod1 : ((x / 2 ^ (i + 1)) * 2 ^ (i - t) + (x % 2 ^ i) / 2 ^ t) % 2 =
        ((x % 2 ^ i) / 2 ^ t) % 2 := by
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add_mod]
    have hmod2 : ((x % 2 ^ i) / 2 ^ t) % 2 = (x / 2 ^ t) % 2 := by
      have : (x % (2 ^ (i - t) * 2 ^ t)) / 2 ^ t = (x / 2 ^ t) % 2 ^ (i - t) := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      rw [hpow, this, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    rw [hdiv, hmod1, hmod2]
  · have hpow : 2 ^ t = 2 ^ i * 2 ^ (t - i) := by rw [← pow_add]; congr 1; omega
    have hdiv : ((x / 2 ^ (i + 1)) * 2 ^ i + x % 2 ^ i) / 2 ^ t = x / 2 ^ (t + 1) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add, Nat.div_div_eq_div_mul,
        ← pow_add, show i + 1 + (t - i) = t + 1 by omega]
    rw [hdiv]

private theorem dropBit_lt_dropBit {i a b : ℕ} (hab : a < b)
    (hne : Nat.log 2 (a ^^^ b) ≠ i) : dropBit i a < dropBit i b := by
  have hxne : a ^^^ b ≠ 0 := xor_ne_zero_of_ne (ne_of_lt hab)
  set j := Nat.log 2 (a ^^^ b)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv_eq : a / 2 ^ i = b / 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hxor_lt : a ^^^ b < 2 ^ (t + i) :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hbit := Nat.testBit_lt_two_pow hxor_lt
      rw [Nat.testBit_xor] at hbit
      cases ha : a.testBit (t + i) <;> cases hb : b.testBit (t + i) <;> simp_all
    have hdiv1_eq : a / 2 ^ (i + 1) = b / 2 ^ (i + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
    have hmod_lt : a % 2 ^ i < b % 2 ^ i := by
      have ha := Nat.div_add_mod a (2 ^ i)
      have hb := Nat.div_add_mod b (2 ^ i)
      rw [hdiv_eq] at ha; omega
    unfold dropBit; rw [hdiv1_eq]; exact Nat.add_lt_add_left hmod_lt _
  · have hdiv_ne : a / 2 ^ (i + 1) ≠ b / 2 ^ (i + 1) := by
      intro heq
      have hbit_eq : a.testBit j = b.testBit j := by
        rw [show j = (j - (i + 1)) + (i + 1) by omega,
          ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, heq]
      have hj := testBit_log_self hxne
      rw [Nat.testBit_xor] at hj
      change (a.testBit j != b.testBit j) = true at hj
      rw [hbit_eq] at hj
      simp at hj
    have hdiv_lt : a / 2 ^ (i + 1) < b / 2 ^ (i + 1) :=
      lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt hab)) hdiv_ne
    unfold dropBit
    have hstep : (a / 2 ^ (i + 1)) * 2 ^ i + a % 2 ^ i < (a / 2 ^ (i + 1) + 1) * 2 ^ i := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _
    exact lt_of_lt_of_le hstep
      (le_trans (Nat.mul_le_mul_right _ hdiv_lt) (Nat.le_add_right _ _))

private theorem dropBit_two_lt_dropBit_two {i₁ i₂ a b : ℕ} (hi : i₁ < i₂) (hab : a < b)
    (hne₁ : Nat.log 2 (a ^^^ b) ≠ i₁) (hne₂ : Nat.log 2 (a ^^^ b) ≠ i₂) :
    dropBit i₁ (dropBit i₂ a) < dropBit i₁ (dropBit i₂ b) := by
  have h1 : dropBit i₂ a < dropBit i₂ b := dropBit_lt_dropBit hab hne₂
  refine dropBit_lt_dropBit h1 ?_
  intro hlog
  have hxne : a ^^^ b ≠ 0 := xor_ne_zero_of_ne (ne_of_lt hab)
  have hxne' : dropBit i₂ a ^^^ dropBit i₂ b ≠ 0 := xor_ne_zero_of_ne (ne_of_lt h1)
  set j := Nat.log 2 (a ^^^ b)
  rcases lt_or_gt_of_ne hne₂ with hlt | hgt
  · have hbit_j : (dropBit i₂ a ^^^ dropBit i₂ b).testBit j = true := by
      rw [Nat.testBit_xor, testBit_dropBit, testBit_dropBit]
      simp only [hlt, ↓reduceIte, ← Nat.testBit_xor]
      exact testBit_log_self hxne
    have hj_le : j ≤ i₁ := by
      rw [← hlog]
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      by_contra hlt'
      have := Nat.testBit_lt_two_pow (lt_of_not_ge hlt')
      rw [this] at hbit_j; simp at hbit_j
    have hbit_i1 : (a ^^^ b).testBit i₁ = true := by
      have h := testBit_log_self hxne'
      rw [hlog, Nat.testBit_xor, testBit_dropBit, testBit_dropBit] at h
      simpa [hi, ← Nat.testBit_xor] using h
    have hi1_le : i₁ ≤ j := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      by_contra hlt'
      have := Nat.testBit_lt_two_pow (lt_of_not_ge hlt')
      rw [this] at hbit_i1; simp at hbit_i1
    exact hne₁ (le_antisymm hj_le hi1_le)
  · have hbit_jm1 : (dropBit i₂ a ^^^ dropBit i₂ b).testBit (j - 1) = true := by
      rw [Nat.testBit_xor, testBit_dropBit, testBit_dropBit]
      simp only [show ¬ (j - 1 < i₂) by omega, ↓reduceIte, show j - 1 + 1 = j by omega,
        ← Nat.testBit_xor]
      exact testBit_log_self hxne
    have hlt1 : dropBit i₂ a ^^^ dropBit i₂ b < 2 ^ (i₁ + 1) := by
      rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hlt_pow : dropBit i₂ a ^^^ dropBit i₂ b < 2 ^ (j - 1) :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := Nat.testBit_lt_two_pow hlt_pow
    rw [this] at hbit_jm1; simp at hbit_jm1

/-- Averaging lemma: among `k ≥ 2` nonnegative weights, the two smallest satisfy
`k * (c i₁ + c i₂) ≤ 2 * ∑ c`. -/
private theorem exists_two_smallest {k : ℕ} (hk : 2 ≤ k) (c : Fin k → ℕ) :
    ∃ i₁ i₂ : Fin k, i₁ < i₂ ∧ k * (c i₁ + c i₂) ≤ 2 * ∑ i : Fin k, c i := by
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ c
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne2 : (Finset.univ.erase a).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
  obtain ⟨b, hb_mem, hb_min⟩ := Finset.exists_min_image (Finset.univ.erase a) c hne2
  have hab : a ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hca_le_cb : c a ≤ c b := ha_min b (Finset.mem_univ b)
  have hsum_ge : c a + (k - 1) * c b ≤ ∑ i : Fin k, c i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    refine Nat.add_le_add_left ?_ _
    have hle := Finset.card_nsmul_le_sum (Finset.univ.erase a) c (c b) hb_min
    rwa [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin, smul_eq_mul] at hle
  have hineq : k * (c a + c b) ≤ 2 * ∑ i : Fin k, c i := by
    have h1 : (k - 2) * c a ≤ (k - 2) * c b := Nat.mul_le_mul_left _ hca_le_cb
    have h2 : k * (c a + c b) = 2 * c a + (k - 2) * c a + k * c b := by
      calc k * (c a + c b) = (2 + (k - 2)) * c a + k * c b := by
            rw [Nat.mul_add, show 2 + (k - 2) = k by omega]
        _ = 2 * c a + (k - 2) * c a + k * c b := by rw [Nat.add_mul]
    have h3 : 2 * c a + (k - 2) * c b + k * c b = 2 * (c a + (k - 1) * c b) := by
      calc 2 * c a + (k - 2) * c b + k * c b
          = 2 * c a + ((k - 2) + k) * c b := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = 2 * (c a + (k - 1) * c b) := by
            rw [show (k - 2) + k = 2 * (k - 1) by omega, Nat.mul_add, Nat.mul_assoc]
    omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hineq⟩
  · exact ⟨b, a, hgt, by rw [Nat.add_comm]; exact hineq⟩

/-- Lemma 19 (Valiant): In any unlayered ABP of depth `d ≥ max(2, √n)` with `n ≥ 2`, there is a
subset `E'` of at most `4 m / log₂ n` edges whose removal reduces the depth to at most `d / 2`. -/
theorem lemma_19 {F σ : Type*} [CommSemiring F] (B : UnlayeredABP F σ) {n : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ B.depth) (hsqrt : Real.sqrt n ≤ B.depth) :
    ∃ E' : Finset (Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)),
      E' ⊆ B.edges ∧
      (E'.card : ℝ) ≤ 4 * (B.edgeSize : ℝ) / Real.logb 2 n ∧
      (B.withoutEdges E').depth ≤ B.depth / 2 := by
  classical
  set d := B.depth
  set k := Nat.log 2 d + 1
  have hk2 : 2 ≤ k := by
    have : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) (by simpa using hd)
    omega
  have hd_lt : d < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) d
  have hpow_le : 2 ^ (k - 1) ≤ d := by
    rw [show k - 1 = Nat.log 2 d by omega]; exact Nat.pow_log_le_self 2 (by omega)
  have hpow_half : 2 ^ (k - 2) ≤ d / 2 := by
    have : 2 ^ (k - 2) * 2 = 2 ^ (k - 1) := by rw [← pow_succ]; congr 1; omega
    omega
  let bucket : Fin k → Finset (Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2)) :=
    fun i => B.edges.filter fun e => Nat.log 2 (B.maxPathLenTo e.1 ^^^ B.maxPathLenTo e.2) = i.val
  have hsum_buckets : ∑ i : Fin k, (bucket i).card = B.edges.card := by
    have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin k))) (t := bucket) (by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e hi hj
      exact hij (Fin.ext ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)))
    have hunion : Finset.univ.biUnion bucket = B.edges := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
      refine ⟨fun ⟨_, he, _⟩ => he, fun he => ?_⟩
      have hxor_lt : B.maxPathLenTo e.1 ^^^ B.maxPathLenTo e.2 < 2 ^ k :=
        Nat.xor_lt_two_pow (lt_of_le_of_lt (B.maxPathLenTo_le_depth _) hd_lt)
          (lt_of_le_of_lt (B.maxPathLenTo_le_depth _) hd_lt)
      have hne_len : B.maxPathLenTo e.1 ≠ B.maxPathLenTo e.2 := by
        have := B.maxPathLenTo_lt_of_edge he; omega
      have hlog_lt : Nat.log 2 (B.maxPathLenTo e.1 ^^^ B.maxPathLenTo e.2) < k :=
        Nat.log_lt_of_lt_pow (xor_ne_zero_of_ne hne_len) hxor_lt
      exact ⟨⟨_, hlog_lt⟩, he, rfl⟩
    rw [← hunion, hcard]
  obtain ⟨i₁, i₂, hi_lt, hcard_le⟩ := exists_two_smallest hk2 (fun i => (bucket i).card)
  rw [hsum_buckets] at hcard_le
  refine ⟨bucket i₁ ∪ bucket i₂,
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_, ?_⟩
  · have hk_card : (k : ℝ) * ((bucket i₁ ∪ bucket i₂).card : ℝ) ≤ 2 * (B.edgeSize : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_left k (Finset.card_union_le _ _)) hcard_le
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 * (k : ℝ) := by
      have hn_le_sq : (n : ℝ) ≤ (d : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
      have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
        calc (n : ℝ) ≤ (d : ℝ) ^ 2 := hn_le_sq
          _ ≤ ((2 : ℝ) ^ k) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast le_of_lt hd_lt) 2
          _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm]
      calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * k)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_le_pow
        _ = (2 * k : ℕ) * Real.logb 2 2 := by rw [Real.logb_pow]
        _ = 2 * (k : ℝ) := by rw [Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    rw [le_div_iff₀ hlog_pos]
    calc ((bucket i₁ ∪ bucket i₂).card : ℝ) * Real.logb 2 (n : ℝ)
        ≤ ((bucket i₁ ∪ bucket i₂).card : ℝ) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      _ = 2 * ((k : ℝ) * ((bucket i₁ ∪ bucket i₂).card : ℝ)) := by ring
      _ ≤ 2 * (2 * (B.edgeSize : ℝ)) := mul_le_mul_of_nonneg_left hk_card (by norm_num)
      _ = 4 * (B.edgeSize : ℝ) := by ring
  · refine UnlayeredABP.depth_le_of_strictMono (B.withoutEdges (bucket i₁ ∪ bucket i₂))
      (fun u => dropBit i₁.val (dropBit i₂.val (B.maxPathLenTo u))) (d / 2) ?_ ?_
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heB, hnot⟩
      rw [Finset.mem_union] at hnot
      have hlt_len : B.maxPathLenTo e.1 < B.maxPathLenTo e.2 := by
        have := B.maxPathLenTo_lt_of_edge heB; omega
      exact dropBit_two_lt_dropBit_two hi_lt hlt_len
        (fun h => hnot (Or.inl (Finset.mem_filter.mpr ⟨heB, h⟩)))
        (fun h => hnot (Or.inr (Finset.mem_filter.mpr ⟨heB, h⟩)))
    · intro u
      have hu_lt : B.maxPathLenTo u < 2 ^ k := lt_of_le_of_lt (B.maxPathLenTo_le_depth u) hd_lt
      have h1 : dropBit i₂.val (B.maxPathLenTo u) < 2 ^ (k - 1) :=
        dropBit_lt (m := k - 1) (by omega) (by rwa [show k - 1 + 1 = k by omega])
      have h2 : dropBit i₁.val (dropBit i₂.val (B.maxPathLenTo u)) < 2 ^ (k - 2) :=
        dropBit_lt (m := k - 2) (by omega) (by rwa [show k - 2 + 1 = k - 1 by omega])
      omega

end Valiant

/-! ### 6. Lemma 20 (Mid-depth vertex hitting set) -/

/-- Lemma 20: In any unlayered ABP of depth `d ≥ √n` with `n ≥ 2`, there is a set `U` of
at most `4 m / log₂ n` internal vertices with depths in `[d/9, 8d/9]` whose removal reduces the
depth to at most `3 d / 4`. -/
theorem lemma_20 {F σ : Type*} [CommSemiring F] (B : UnlayeredABP F σ) {n : ℕ}
    (hn : 2 ≤ n) (hsqrt : Real.sqrt n ≤ B.depth) :
    ∃ U : Finset (Fin (B.internalVerts + 2)),
      (U.card : ℝ) ≤ 4 * (B.edgeSize : ℝ) / Real.logb 2 n ∧
      (∀ v ∈ U, v ≠ B.source ∧ v ≠ B.sink ∧
        B.depth ≤ 9 * B.maxPathLenTo v ∧ 9 * B.maxPathLenTo v ≤ 8 * B.depth) ∧
      (B.withoutVerts U).depth ≤ 3 * B.depth / 4 := by
  classical
  have hd2 : 2 ≤ B.depth := by
    by_contra hlt
    have h1 : (B.depth : ℝ) ≤ 1 := by exact_mod_cast (by omega : B.depth ≤ 1)
    have h2 : (1 : ℝ) < Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
    linarith
  obtain ⟨E', _, hE'card, hE'depth⟩ := lemma_19 B hn hd2 hsqrt
  set d := B.depth
  set ℓ := B.maxPathLenTo
  let inMid : Fin (B.internalVerts + 2) → Prop := fun u =>
    d ≤ 9 * ℓ u ∧ 9 * ℓ u ≤ 8 * d ∧ u ≠ B.sink
  let pick : Fin (B.internalVerts + 2) × Fin (B.internalVerts + 2) →
      Fin (B.internalVerts + 2) := fun e => if inMid e.2 then e.2 else e.1
  set U := (E'.filter fun e => inMid e.2 ∨ inMid e.1).image pick
  refine ⟨U, ?_, ?_, ?_⟩
  · have hU_le : U.card ≤ E'.card :=
      le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
    exact le_trans (by exact_mod_cast hU_le) hE'card
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    have hmid : inMid (pick e) := by
      rcases (Finset.mem_filter.mp he).2 with h2 | h1
      · simp [pick, h2]
      · by_cases h2 : inMid e.2
        · simp [pick, h2]
        · simpa [pick, h2] using h1
    have hne_s : pick e ≠ B.source := fun hs => by
      have h0 : ℓ (pick e) = 0 := by rw [hs]; exact B.maxPathLenTo_source
      have := hmid.1; omega
    exact ⟨hne_s, hmid.2.2, hmid.1, hmid.2.1⟩
  · set h := (B.withoutEdges E').maxPathLenTo
    let f : Fin (B.internalVerts + 2) → ℕ := fun u =>
      if 8 * d < 9 * ℓ u then (d - 1) / 9 + d / 2 + (ℓ u - (8 * d / 9 + 1))
      else if u = B.sink then (d - 1) / 9 + d / 2
      else if 9 * ℓ u < d then ℓ u
      else (d - 1) / 9 + h u
    have h_le : ∀ u, h u ≤ d / 2 := fun u =>
      le_trans ((B.withoutEdges E').maxPathLenTo_le_depth u) hE'depth
    have ℓ_le : ∀ u, ℓ u ≤ d := B.maxPathLenTo_le_depth
    refine UnlayeredABP.depth_le_of_strictMono (B.withoutVerts U) f (3 * d / 4) ?_ ?_
    · intro e he
      rcases UnlayeredABP.mem_withoutVerts_edges.mp he with ⟨heB, he1U, he2U⟩
      have hℓ_step : ℓ e.1 + 1 ≤ ℓ e.2 := B.maxPathLenTo_lt_of_edge heB
      have h1_ns : e.1 ≠ B.sink := B.no_out_sink heB
      have hh_of_mid : (inMid e.2 ∨ inMid e.1) → h e.1 + 1 ≤ h e.2 := fun hmid =>
        (B.withoutEdges E').maxPathLenTo_lt_of_edge
          (UnlayeredABP.mem_withoutEdges_edges.mpr ⟨heB, fun he' => by
            have hmem : pick e ∈ U :=
              Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he', hmid⟩, rfl⟩
            by_cases h2 : inMid e.2
            · exact he2U (by simpa [pick, h2] using hmem)
            · exact he1U (by simpa [pick, h2] using hmem)⟩)
      have := h_le e.1; have := h_le e.2; have := ℓ_le e.1; have := ℓ_le e.2
      dsimp only [f]
      by_cases h2_hi : 8 * d < 9 * ℓ e.2
      · simp only [h2_hi, ↓reduceIte]
        by_cases h1_hi : 8 * d < 9 * ℓ e.1
        · simp only [h1_hi, ↓reduceIte]; omega
        · simp only [h1_hi, h1_ns, ↓reduceIte]
          by_cases h1_lo : 9 * ℓ e.1 < d
          · simp only [h1_lo, ↓reduceIte]; omega
          · simp only [h1_lo, ↓reduceIte]
            have := hh_of_mid (Or.inr ⟨by omega, by omega, h1_ns⟩); omega
      · have h1_nhi : ¬ (8 * d < 9 * ℓ e.1) := by omega
        simp only [h2_hi, h1_nhi, h1_ns, ↓reduceIte]
        by_cases h2_s : e.2 = B.sink
        · simp only [h2_s, ↓reduceIte]
          by_cases h1_lo : 9 * ℓ e.1 < d
          · simp only [h1_lo, ↓reduceIte]; omega
          · simp only [h1_lo, ↓reduceIte]
            have := hh_of_mid (Or.inr ⟨by omega, by omega, h1_ns⟩); omega
        · simp only [h2_s, ↓reduceIte]
          by_cases h2_lo : 9 * ℓ e.2 < d
          · simp only [h2_lo, show 9 * ℓ e.1 < d by omega, ↓reduceIte]; omega
          · simp only [h2_lo, ↓reduceIte]
            have := hh_of_mid (Or.inl ⟨by omega, by omega, h2_s⟩)
            split_ifs <;> omega
    · intro u; have := ℓ_le u; have := h_le u; dsimp only [f]; split_ifs <;> omega

/-! ### 7. Lemma 21 (Single-step depth reduction via repeated cuts) -/

/-- Sequential vertex-cut induction on an arbitrary finite set `S` of internal vertices. -/
private theorem cut_finset {F σ : Type*} [CommRing F] (B : UnlayeredABP F σ) {Δ : ℕ}
    (hΔ : B.HasDegLe Δ) (S : Finset (Fin (B.internalVerts + 2)))
    (hS : ∀ u ∈ S, u ≠ B.source ∧ u ≠ B.sink) :
    ∃ (A : UnlayeredABP F σ)
      (orig : Fin (A.internalVerts + 2) → Fin (B.internalVerts + 2))
      (kind : Fin (A.internalVerts + 2) → CutKind)
      (P Q : Fin S.card → MvPolynomial σ F) (δ : F),
      CutInv B S A orig kind ∧
      A.HasDegLe Δ ∧
      A.size = B.size + S.card ∧
      A.edgeSize = B.edgeSize + 2 * S.card ∧
      (∀ i : Fin S.card, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      A.toMvPolynomial = B.toMvPolynomial - (∑ i : Fin S.card, P i * Q i) - MvPolynomial.C δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨B, id, fun _ => .uncut, Fin.elim0, Fin.elim0, 0, cutInv_empty B, hΔ,
      by simp, by simp, fun i => i.elim0, ?_⟩
    have h0 : (∑ i : Fin (∅ : Finset (Fin (B.internalVerts + 2))).card,
        (Fin.elim0 i : MvPolynomial σ F) * Fin.elim0 i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact i.elim0
    rw [h0]; simp
  | @insert u S hu ih =>
    have hS' : ∀ w ∈ S, w ≠ B.source ∧ w ≠ B.sink := fun w hw =>
      hS w (Finset.mem_insert_of_mem hw)
    have hu_int := hS u (Finset.mem_insert_self u S)
    obtain ⟨A, orig, kind, P, Q, δ, inv, hAΔ, hAsize, hAedge, hPQ, hApoly⟩ := ih hS'
    obtain ⟨v, hvu, hvk⟩ := inv.uncut_exists hu
    have hv_s : v ≠ A.source := fun h => hu_int.1 (hvu.symm.trans (h ▸ inv.orig_source))
    have hv_t : v ≠ A.sink := fun h => hu_int.2 (hvu.symm.trans (h ▸ inv.orig_sink))
    obtain ⟨hsize1, hedge1, _, p, q, δ₁, hp, hq, hpoly1⟩ := claim_18 A v hv_s hv_t
    have hcard : (insert u S).card = S.card + 1 := Finset.card_insert_of_notMem hu
    let eFin : Fin (insert u S).card ≃ Fin (S.card + 1) := finCongr hcard
    let P' : Fin (insert u S).card → MvPolynomial σ F :=
      fun i => Fin.snoc (α := fun _ => MvPolynomial σ F) P p (eFin i)
    let Q' : Fin (insert u S).card → MvPolynomial σ F :=
      fun i => Fin.snoc (α := fun _ => MvPolynomial σ F) Q q (eFin i)
    refine ⟨A.cut v hv_s hv_t,
      fun x => orig (UnlayeredABP.cutOrig v x),
      fun x =>
        if x = UnlayeredABP.cutV1 v then .v1
        else if x = UnlayeredABP.cutV2 v then .v2
        else kind (UnlayeredABP.cutOrig v x),
      P', Q', δ + δ₁,
      cutInv_step inv hu hvu hvk hv_s hv_t,
      A.hasDegLe_cut hAΔ v hv_s hv_t,
      by omega,
      by omega,
      ?_, ?_⟩
    · intro i
      dsimp only [P', Q']
      refine Fin.lastCases ?_ ?_ (eFin i)
      · simp [Fin.snoc_last, hp, hq]
      · intro j; simp [Fin.snoc_castSucc, hPQ j]
    · have hsum : (∑ i : Fin (insert u S).card, P' i * Q' i) =
          (∑ i : Fin S.card, P i * Q i) + p * q := by
        dsimp only [P', Q']
        rw [Equiv.sum_comp eFin (fun j : Fin (S.card + 1) =>
              Fin.snoc (α := fun _ => MvPolynomial σ F) P p j *
                Fin.snoc (α := fun _ => MvPolynomial σ F) Q q j),
          Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hpoly1, hApoly, hsum, map_add]
      ring

/-- Lemma 21: Single-step depth reduction for unlayered ABPs. Given an unlayered ABP `B` of edge
degree `≤ Δ` and depth `d ≥ max(90, √n)` (`n ≥ 2`), sequentially cutting the vertices of Lemma 20
produces an unlayered ABP `B'` of depth `≤ 9 d / 10` computing `B - ∑_{i=1}^r P_i Q_i - δ` with
`r ≤ 4 m / log₂ n`. -/
theorem lemma_21 {F σ : Type*} [CommRing F] (B : UnlayeredABP F σ) {Δ n : ℕ}
    (hΔ : B.HasDegLe Δ) (hn : 2 ≤ n) (hd : 90 ≤ B.depth) (hsqrt : Real.sqrt n ≤ B.depth) :
    ∃ (B' : UnlayeredABP F σ) (r : ℕ) (P Q : Fin r → MvPolynomial σ F) (δ : F),
      B'.HasDegLe Δ ∧
      B'.size = B.size + r ∧
      (B'.size : ℝ) ≤ B.size + 4 * (B.edgeSize : ℝ) / Real.logb 2 n ∧
      B'.edgeSize = B.edgeSize + 2 * r ∧
      (B'.edgeSize : ℝ) ≤ B.edgeSize + 8 * (B.edgeSize : ℝ) / Real.logb 2 n ∧
      B'.depth ≤ 9 * B.depth / 10 ∧
      (r : ℝ) ≤ 4 * (B.edgeSize : ℝ) / Real.logb 2 n ∧
      (∀ i : Fin r, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
      B'.toMvPolynomial = B.toMvPolynomial - (∑ i : Fin r, P i * Q i) - MvPolynomial.C δ := by
  obtain ⟨U, hUcard, hUprop, hUdepth⟩ := lemma_20 B hn hsqrt
  obtain ⟨A, orig, kind, P, Q, δ, inv, hAΔ, hAsize, hAedge, hPQ, hApoly⟩ :=
    cut_finset B hΔ U (fun u hu => ⟨(hUprop u hu).1, (hUprop u hu).2.1⟩)
  have hAdepth : A.depth ≤ 9 * B.depth / 10 := by
    have hpos : ∀ u ∈ U, 1 ≤ B.maxPathLenTo u := fun u hu => by
      have := (hUprop u hu).2.2.1; omega
    have hgen := cutInv_depth_le_general inv (m₀ := (B.depth + 8) / 9) (M₁ := 8 * B.depth / 9)
      (fun u hu => by have := (hUprop u hu).2.2.1; omega)
      (fun x hxk1 => by
        have hx_ns : x ≠ A.sink := fun h => by rw [h, inv.kind_sink] at hxk1; cases hxk1
        have hle := cutInv_maxPathLenTo_le inv hpos hx_ns
        have hhi := (hUprop (orig x) ((inv.orig_mem_iff x).mpr (by rw [hxk1]; decide))).2.2.2
        omega)
    refine le_trans hgen (max_le (max_le (by omega) (by omega)) (by omega))
  refine ⟨A, U.card, P, Q, δ, hAΔ, hAsize, ?_, hAedge, ?_, hAdepth, hUcard, hPQ, hApoly⟩
  · have hcast : (A.size : ℝ) = (B.size : ℝ) + (U.card : ℝ) := by exact_mod_cast hAsize
    linarith
  · have hcast : (A.edgeSize : ℝ) = (B.edgeSize : ℝ) + 2 * (U.card : ℝ) := by
      exact_mod_cast hAedge
    have h8 : 8 * (B.edgeSize : ℝ) / Real.logb 2 n = 2 * (4 * (B.edgeSize : ℝ) / Real.logb 2 n) :=
      by ring
    linarith

end Papers.lipics_ccc_2020_2
