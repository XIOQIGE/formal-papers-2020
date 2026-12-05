module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05481.Defs

import Mathlib.Data.Finset.Lattice.Fold
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart

/-!
# Two-Pole Network Reduction and Gale–Hoffman Criterion

This module formalizes the two-pole network reduction and Gale–Hoffman solvability criterion from
Section 3 of Vladimir Gurvich, *Balanced flows for transshipment problems* (`arXiv:2011.05481v1`).

Given a directed network `Q` on a finite vertex type `V` with balanced vertex demands
`d : V → ℝ` (`∑ v, d v = 0`) and nonnegative arc capacities `lam`, the Gale–Hoffman two-pole
reduction adjoins a fresh source `s = Sum.inr false` connected to `V⁺ = {v | d v > 0}` with
capacities `d v`, and a fresh sink `t = Sum.inr true` connected from `V⁻ = {v | d v < 0}` with
capacities `-d v`.

## Main declarations

* `Papers.arxiv_2011_05481.posVertices`, `negVertices`, `totalSupply`: the supply set `V⁺`,
  demand set `V⁻`, and total supply `D = ∑ v ∈ V⁺, d v`, with `totalSupply_eq_sum_max` and
  `cutDeficiency_le_totalSupply`.
* `Papers.arxiv_2011_05481.TwoPoleHom`, `twoPoleCap`, `twoPoleCutCap`, `twoPoleMinCutCap`: the
  two-pole network via `TauCeti.AuxTerminalHom` and `TauCeti.auxTerminalCapacity`, exact cut
  capacities (`twoPoleCutCap_source`, `twoPoleCutCap_sink`, `twoPoleCutCap_eq_add_sub`), and
  the minimum cut capacity formula `twoPoleMinCutCap_eq_min_inf`.
* `Papers.arxiv_2011_05481.twoPole_minCut_eq_totalSupply_iff`,
  `twoPole_maxFlow_eq_totalSupply_iff`, `twoPoleMinCutCap_lt_totalSupply_exists_max_deficient`:
  max-flow/min-cut on the two-pole network and recovery of a deficient cut maximizing `d_C - λ_C`
  when `twoPoleMinCutCap < totalSupply d`.
* `Papers.arxiv_2011_05481.gale_hoffman_criterion`,
  `TransshipmentProblem.isFeasible_iff_no_deficient_cut`: Theorem 1 (Gale–Hoffman criterion).

## Source correspondence

* Section 3 (Gale-Hoffman's inequalities; a criterion of solvability for transshipment problems),
  Theorem 1 of `arXiv:2011.05481v1`.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset Sum

/-! ### Positive/negative demand partition and total supply -/

section Supply

variable {V : Type*} [Fintype V]

/-- The set `V⁺ = {v ∈ V | d v > 0}` of production vertices. -/
noncomputable def posVertices (d : V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ 0 < d v) (Classical.decPred _) Finset.univ

/-- The set `V⁻ = {v ∈ V | d v < 0}` of consumption vertices. -/
noncomputable def negVertices (d : V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ d v < 0) (Classical.decPred _) Finset.univ

theorem posVertices_def (d : V → ℝ) :
    posVertices d =
      @Finset.filter V (fun v ↦ 0 < d v) (Classical.decPred _) Finset.univ :=
  (rfl)

theorem negVertices_def (d : V → ℝ) :
    negVertices d =
      @Finset.filter V (fun v ↦ d v < 0) (Classical.decPred _) Finset.univ :=
  (rfl)

@[simp, grind =]
theorem mem_posVertices {d : V → ℝ} {v : V} : v ∈ posVertices d ↔ 0 < d v := by
  classical
  simp [posVertices_def]

@[simp, grind =]
theorem mem_negVertices {d : V → ℝ} {v : V} : v ∈ negVertices d ↔ d v < 0 := by
  classical
  simp [negVertices_def]

theorem disjoint_posVertices_negVertices (d : V → ℝ) :
    Disjoint (posVertices d) (negVertices d) := by
  rw [Finset.disjoint_left]
  intro v hvpos hvneg
  exact (mem_posVertices.1 hvpos).not_gt (mem_negVertices.1 hvneg)

/-- The total supply `D = ∑ v ∈ V⁺, d v`. -/
noncomputable def totalSupply (d : V → ℝ) : ℝ :=
  ∑ v ∈ posVertices d, d v

theorem totalSupply_def (d : V → ℝ) : totalSupply d = ∑ v ∈ posVertices d, d v :=
  (rfl)

/-- Total supply is nonnegative. -/
theorem totalSupply_nonneg (d : V → ℝ) : 0 ≤ totalSupply d :=
  Finset.sum_nonneg fun _ hv ↦ (mem_posVertices.1 hv).le

/-- Total supply equals `∑ v, max (d v) 0`. -/
theorem totalSupply_eq_sum_max (d : V → ℝ) : totalSupply d = ∑ v : V, max (d v) 0 := by
  classical
  rw [totalSupply_def, posVertices_def]
  have hite : ∀ v : V, max (d v) 0 = if 0 < d v then d v else 0 := fun v ↦ by
    rcases lt_trichotomy 0 (d v) with h | h | h
    · simp [h, max_eq_left h.le]
    · simp [← h]
    · simp [h.not_gt, max_eq_right h.le]
  simp_rw [hite, Finset.sum_filter]

/-- Under balanced demands `∑ v, d v = 0`, total supply equals `- ∑ v ∈ V⁻, d v`
(equivalently `∑ v ∈ V⁻, (-d v)`). -/
theorem totalSupply_eq_neg_sum_negVertices {d : V → ℝ} (hd : ∑ v, d v = 0) :
    totalSupply d = - ∑ v ∈ negVertices d, d v := by
  classical
  have hsum : (∑ v : V, max (d v) 0) = ∑ v : V, max (-d v) 0 :=
    (Finset.sum_max_neg_eq_sum_max Finset.univ d hd).symm
  have hite : ∀ v : V, max (-d v) 0 = if d v < 0 then -d v else 0 := fun v ↦ by
    rcases lt_trichotomy (d v) 0 with h | h | h
    · have hpos : 0 < -d v := neg_pos.2 h
      simp [h, max_eq_left hpos.le]
    · simp [h]
    · have hnonpos : -d v ≤ 0 := neg_nonpos.2 h.le
      simp [h.not_gt, max_eq_right hnonpos]
  rw [totalSupply_eq_sum_max, hsum]
  simp_rw [hite, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun v ↦ d v < 0) = negVertices d := by
    ext v
    simp [mem_negVertices]
  rw [hfilt, Finset.sum_neg_distrib]

/-- Summing `d` over any vertex subset is at most `totalSupply d`. -/
theorem sum_demand_le_totalSupply (d : V → ℝ) (S : Finset V) :
    ∑ v ∈ S, d v ≤ totalSupply d := by
  rw [totalSupply_eq_sum_max]
  calc
    ∑ v ∈ S, d v ≤ ∑ v ∈ S, max (d v) 0 :=
      Finset.sum_le_sum fun v _ ↦ le_max_left (d v) 0
    _ ≤ ∑ v : V, max (d v) 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun v ↦ le_max_right (d v) 0

/-- For any proper cut `C`, its deficiency is at most total supply (`d_C ≤ D`). -/
theorem cutDeficiency_le_totalSupply [DecidableEq V] (d : V → ℝ) (C : ProperCut V) :
    cutDeficiency d C ≤ totalSupply d := by
  rw [cutDeficiency_def]
  exact sum_demand_le_totalSupply d C.left

/-- Under balanced demands `∑ v, d v = 0`, `totalSupply d = 0` iff `d = 0`. -/
theorem totalSupply_eq_zero_iff {d : V → ℝ} (hd : ∑ v, d v = 0) :
    totalSupply d = 0 ↔ ∀ v, d v = 0 := by
  constructor
  · intro h v
    rw [totalSupply_eq_sum_max] at h
    have hmax : max (d v) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ le_max_right (d w) 0).1 h v (Finset.mem_univ v)
    have hneg : ∑ w : V, max (-d w) 0 = 0 := by
      simpa [totalSupply_eq_sum_max] using
        (Finset.sum_max_neg_eq_sum_max Finset.univ d hd).trans h
    have hmaxneg : max (-d v) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ le_max_right (-d w) 0).1 hneg v
        (Finset.mem_univ v)
    have hle : d v ≤ 0 := (le_max_left (d v) 0).trans hmax.le
    have hge : 0 ≤ d v := neg_nonpos.1 ((le_max_left (-d v) 0).trans hmaxneg.le)
    exact le_antisymm hle hge
  · intro h
    simp [totalSupply_eq_sum_max, h]

end Supply

/-! ### Two-pole network reduction -/

section TwoPole

variable {V : Type*} {Q : V → V → Type*} [Fintype V]

/-- The arrow family of the Gale–Hoffman two-pole network `(G', λ')` on `V ⊕ Bool`, with
fresh source `s = Sum.inr false` connected to `V⁺` and fresh sink `t = Sum.inr true`
connected from `V⁻`. -/
noncomputable abbrev TwoPoleHom (Q : V → V → Type*) (d : V → ℝ) :
    V ⊕ Bool → V ⊕ Bool → Type _ :=
  TauCeti.AuxTerminalHom Q (posVertices d) (negVertices d)

/-- The capacities `λ'` on `TwoPoleHom Q d`: `lam e` on original arcs, `d a` on `(s, a)` for
`a ∈ V⁺`, and `-d b` on `(b, t)` for `b ∈ V⁻`. -/
noncomputable def twoPoleCap (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    TauCeti.Assignment (TwoPoleHom Q d) ℝ :=
  TauCeti.auxTerminalCapacity (A := posVertices d) (B := negVertices d) lam d (-d)

theorem twoPoleCap_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    twoPoleCap d lam =
      TauCeti.auxTerminalCapacity (A := posVertices d) (B := negVertices d) lam d (-d) :=
  (rfl)

@[simp]
theorem twoPoleCap_original (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    twoPoleCap d lam (TauCeti.AuxTerminalHom.original e) = lam e := by
  rw [twoPoleCap_def]
  exact TauCeti.auxTerminalCapacity_original ..

@[simp]
theorem twoPoleCap_source (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) {a : V}
    (ha : a ∈ posVertices d) :
    twoPoleCap d lam (TauCeti.AuxTerminalHom.source ha) = d a := by
  rw [twoPoleCap_def]
  exact TauCeti.auxTerminalCapacity_source ..

@[simp]
theorem twoPoleCap_sink (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) {b : V}
    (hb : b ∈ negVertices d) :
    twoPoleCap d lam (TauCeti.AuxTerminalHom.sink hb) = -d b := by
  rw [twoPoleCap_def]
  exact TauCeti.auxTerminalCapacity_sink ..

/-- All capacities of the two-pole network are nonnegative when `0 ≤ lam`. -/
theorem twoPoleCap_nonneg {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) :
    0 ≤ twoPoleCap d lam := by
  rw [twoPoleCap_def]
  exact TauCeti.auxTerminalCapacity_nonneg hlam
    (fun _ ha ↦ (mem_posVertices.1 ha).le)
    (fun _ hb ↦ neg_nonneg.2 (mem_negVertices.1 hb).le)

section CutCapacity

variable [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- The cut capacity `λ'_S` of a vertex subset `S ⊆ V ⊕ Bool` in the two-pole network. -/
noncomputable def twoPoleCutCap (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ)
    (S : Finset (V ⊕ Bool)) : ℝ :=
  TauCeti.arrowSum (twoPoleCap d lam) S Sᶜ

theorem twoPoleCutCap_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ)
    (S : Finset (V ⊕ Bool)) :
    twoPoleCutCap d lam S = TauCeti.arrowSum (twoPoleCap d lam) S Sᶜ :=
  (rfl)

theorem twoPoleCutCap_nonneg {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam)
    (S : Finset (V ⊕ Bool)) :
    0 ≤ twoPoleCutCap d lam S := by
  rw [twoPoleCutCap_def]
  exact TauCeti.arrowSum_nonneg (twoPoleCap_nonneg hlam) S Sᶜ

private theorem sum_posVertices_sdiff_add_sum_negVertices_inter
    (d : V → ℝ) (U : Finset V) :
    (∑ a ∈ posVertices d \ U, d a) + ∑ b ∈ negVertices d ∩ U, (-d b) =
      totalSupply d - ∑ v ∈ U, d v := by
  classical
  have hpos_split :
      (∑ a ∈ posVertices d \ U, d a) + ∑ a ∈ posVertices d ∩ U, d a = totalSupply d := by
    rw [totalSupply_def, add_comm]
    exact Finset.sum_inter_add_sum_sdiff (posVertices d) U d
  have hneg_sub : ∑ b ∈ negVertices d ∩ U, (-d b) = - ∑ b ∈ negVertices d ∩ U, d b := by
    rw [Finset.sum_neg_distrib]
  have hU_split :
      ∑ v ∈ U, d v = (∑ v ∈ posVertices d ∩ U, d v) + ∑ v ∈ negVertices d ∩ U, d v := by
    have hdisj : Disjoint (posVertices d ∩ U) (negVertices d ∩ U) :=
      (disjoint_posVertices_negVertices d).mono Finset.inter_subset_left Finset.inter_subset_left
    have hother :
        ∀ v ∈ U, v ∉ (posVertices d ∩ U) ∪ (negVertices d ∩ U) → d v = 0 := by
      intro v hv hnot
      have h1 : ¬ 0 < d v := fun h ↦
        hnot (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨mem_posVertices.2 h, hv⟩))
      have h2 : ¬ d v < 0 := fun h ↦
        hnot (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨mem_negVertices.2 h, hv⟩))
      exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have hsub : (posVertices d ∩ U) ∪ (negVertices d ∩ U) ⊆ U :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.sum_subset hsub hother, Finset.sum_union hdisj]
  linarith

/-- For any two-pole `s`–`t` cut `S` (`Sum.inr false ∈ S`, `Sum.inr true ∉ S`),
`twoPoleCutCap d lam S = totalSupply d + (arrowSum lam S.toLeft S.toLeftᶜ - ∑ v ∈ S.toLeft, d v)`.
This identity does not even require `∑ v, d v = 0`. -/
theorem twoPoleCutCap_eq_totalSupply_add (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ)
    {S : Finset (V ⊕ Bool)} (hs : Sum.inr false ∈ S) (ht : Sum.inr true ∉ S) :
    twoPoleCutCap d lam S =
      totalSupply d + (TauCeti.arrowSum lam S.toLeft S.toLeftᶜ - ∑ v ∈ S.toLeft, d v) := by
  rw [twoPoleCutCap_def, twoPoleCap_def,
    TauCeti.arrowSum_auxTerminalCapacity (A := posVertices d) (B := negVertices d)
      lam d (-d) hs ht]
  simp only [Pi.neg_apply]
  have hpart := sum_posVertices_sdiff_add_sum_negVertices_inter d S.toLeft
  linarith

/-- The special cut `C_s = {s}` (`S = {Sum.inr false}`) has capacity `totalSupply d`. -/
@[simp]
theorem twoPoleCutCap_source (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    twoPoleCutCap d lam {Sum.inr false} = totalSupply d := by
  have hs : Sum.inr false ∈ ({Sum.inr false} : Finset (V ⊕ Bool)) := Finset.mem_singleton_self _
  have ht : Sum.inr true ∉ ({Sum.inr false} : Finset (V ⊕ Bool)) := by simp
  rw [twoPoleCutCap_eq_totalSupply_add d lam hs ht]
  have htoLeft : ({Sum.inr false} : Finset (V ⊕ Bool)).toLeft = ∅ := by
    ext v
    simp
  simp [htoLeft]

/-- Under balanced demands `∑ v, d v = 0`, the special cut `C_t = {s} ∪ V` has capacity
`totalSupply d`. -/
theorem twoPoleCutCap_sink {d : V → ℝ} (hd : ∑ v, d v = 0) (lam : TauCeti.Assignment Q ℝ) :
    twoPoleCutCap d lam
        ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr false}) =
      totalSupply d := by
  set S : Finset (V ⊕ Bool) :=
    (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr false}
  have hs : Sum.inr false ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have ht : Sum.inr true ∉ S := by
    simp [S]
  rw [twoPoleCutCap_eq_totalSupply_add d lam hs ht]
  have htoLeft : S.toLeft = Finset.univ := by
    ext v
    simp [S]
  simp [htoLeft, hd]

/-- For every `s`–`t` cut `S` corresponding to a proper cut `C : ProperCut V` (`S.toLeft = C.left`),
the two-pole cut capacity satisfies `λ'_{C'} = D + (λ_C - d_C)`. -/
theorem twoPoleCutCap_eq_add_sub {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) {S : Finset (V ⊕ Bool)} (hs : Sum.inr false ∈ S)
    (ht : Sum.inr true ∉ S) (C : ProperCut V) (hC : S.toLeft = C.left) :
    twoPoleCutCap d lam S = totalSupply d + (cutCapacity lam C - cutDeficiency d C) := by
  rw [twoPoleCutCap_eq_totalSupply_add d lam hs ht, hC, cutCapacity_def, ProperCut.right_def,
    cutDeficiency_eq_neg_sum_right hd, ProperCut.right_def]
  have hbal : - ∑ v ∈ C.leftᶜ, d v = ∑ v ∈ C.left, d v := by
    rw [neg_eq_iff_add_eq_zero, add_comm, Finset.sum_add_sum_compl, hd]
  rw [hbal]

/-- Embedding a proper cut `C` into the two-pole network as `C.left.disjSum {false}`. -/
def properCutToTwoPole (C : ProperCut V) : Finset (V ⊕ Bool) :=
  C.left.disjSum {false}

theorem properCutToTwoPole_def (C : ProperCut V) :
    properCutToTwoPole C = C.left.disjSum {false} :=
  (rfl)

theorem mem_source_properCutToTwoPole (C : ProperCut V) :
    Sum.inr false ∈ properCutToTwoPole C := by
  simp [properCutToTwoPole_def]

theorem notMem_sink_properCutToTwoPole (C : ProperCut V) :
    Sum.inr true ∉ properCutToTwoPole C := by
  simp [properCutToTwoPole_def]

@[simp]
theorem toLeft_properCutToTwoPole (C : ProperCut V) :
    (properCutToTwoPole C).toLeft = C.left := by
  ext v
  simp [properCutToTwoPole_def]

/-- Cut capacity at the embedded proper cut `properCutToTwoPole C`. -/
theorem twoPoleCutCap_properCutToTwoPole {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    twoPoleCutCap d lam (properCutToTwoPole C) =
      totalSupply d + (cutCapacity lam C - cutDeficiency d C) :=
  twoPoleCutCap_eq_add_sub hd lam (mem_source_properCutToTwoPole C)
    (notMem_sink_properCutToTwoPole C) C (toLeft_properCutToTwoPole C)

/-- The minimum `s`–`t` cut capacity `c(G, d, λ; s, t)` in the two-pole network. -/
noncomputable def twoPoleMinCutCap (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) : ℝ :=
  TauCeti.TerminalCut.minimumValue (twoPoleCutCap d lam)
    (by simp : Disjoint ({Sum.inr false} : Finset (V ⊕ Bool)) {Sum.inr true})

theorem twoPoleMinCutCap_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    twoPoleMinCutCap d lam =
      TauCeti.TerminalCut.minimumValue (twoPoleCutCap d lam)
        (by simp : Disjoint ({Sum.inr false} : Finset (V ⊕ Bool)) {Sum.inr true}) :=
  (rfl)

omit [Fintype V] [DecidableEq V] in
private lemma twoPoleAdmissible_iff {S : Finset (V ⊕ Bool)} :
    TauCeti.TerminalCut.IsAdmissible ({Sum.inr false} : Finset (V ⊕ Bool)) {Sum.inr true} S ↔
      Sum.inr false ∈ S ∧ Sum.inr true ∉ S := by
  rw [TauCeti.TerminalCut.isAdmissible_iff, Finset.singleton_subset_iff,
    Finset.disjoint_singleton_right]

theorem twoPoleMinCutCap_le (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ)
    {S : Finset (V ⊕ Bool)} (hs : Sum.inr false ∈ S) (ht : Sum.inr true ∉ S) :
    twoPoleMinCutCap d lam ≤ twoPoleCutCap d lam S := by
  rw [twoPoleMinCutCap_def]
  exact TauCeti.TerminalCut.minimumValue_le _ _ (twoPoleAdmissible_iff.2 ⟨hs, ht⟩)

theorem exists_twoPoleCutCap_eq_twoPoleMinCutCap (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    ∃ S : Finset (V ⊕ Bool), Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      twoPoleCutCap d lam S = twoPoleMinCutCap d lam ∧
      ∀ T : Finset (V ⊕ Bool), Sum.inr false ∈ T → Sum.inr true ∉ T →
        twoPoleCutCap d lam S ≤ twoPoleCutCap d lam T := by
  have hdisj : Disjoint ({Sum.inr false} : Finset (V ⊕ Bool)) {Sum.inr true} := by simp
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum (twoPoleCutCap d lam) hdisj
  have hadm := twoPoleAdmissible_iff.1 hS.admissible
  have heq : twoPoleCutCap d lam S = twoPoleMinCutCap d lam := by
    rw [twoPoleMinCutCap_def]
    exact ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ hdisj).1 hS).2
  refine ⟨S, hadm.1, hadm.2, heq, fun T hsT htT ↦ ?_⟩
  exact hS.le (twoPoleAdmissible_iff.2 ⟨hsT, htT⟩)

theorem twoPoleMinCutCap_le_totalSupply (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    twoPoleMinCutCap d lam ≤ totalSupply d := by
  have h := twoPoleMinCutCap_le d lam
    (S := {Sum.inr false}) (Finset.mem_singleton_self _) (by simp)
  simpa [twoPoleCutCap_source] using h

theorem twoPoleMinCutCap_le_properCut {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    twoPoleMinCutCap d lam ≤ totalSupply d + (cutCapacity lam C - cutDeficiency d C) := by
  rw [← twoPoleCutCap_properCutToTwoPole hd lam C]
  exact twoPoleMinCutCap_le d lam (mem_source_properCutToTwoPole C)
    (notMem_sink_properCutToTwoPole C)

/-- Exact two-pole min-cut capacity formula: `c(G, d, λ; s, t) = min(D, min_C (D + λ_C - d_C))`
when at least one proper cut exists. -/
theorem twoPoleMinCutCap_eq_min_inf {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) [Nonempty (ProperCut V)] :
    twoPoleMinCutCap d lam =
      min (totalSupply d)
        (Finset.univ.inf' Finset.univ_nonempty fun C : ProperCut V ↦
          totalSupply d + (cutCapacity lam C - cutDeficiency d C)) := by
  refine le_antisymm ?_ ?_
  · refine le_min (twoPoleMinCutCap_le_totalSupply d lam) ?_
    rw [Finset.le_inf'_iff]
    intro C _
    exact twoPoleMinCutCap_le_properCut hd lam C
  · obtain ⟨S, hs, ht, heq, _⟩ := exists_twoPoleCutCap_eq_twoPoleMinCutCap d lam
    rw [← heq, twoPoleCutCap_eq_totalSupply_add d lam hs ht]
    by_cases hemp : S.toLeft = ∅
    · simp only [hemp, TauCeti.arrowSum_empty_left, Finset.sum_empty, sub_self, add_zero]
      exact min_le_left _ _
    · by_cases huniv : S.toLeft = Finset.univ
      · simp only [huniv, Finset.compl_univ, TauCeti.arrowSum_empty_right, hd, sub_self,
          add_zero]
        exact min_le_left _ _
      · have hleft : S.toLeft.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        have hright : S.toLeftᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hc
          exact huniv ((Finset.compl_eq_empty_iff S.toLeft).1 hc)
        let C : ProperCut V := ⟨S.toLeft, hleft, hright⟩
        have hval :
            totalSupply d + (TauCeti.arrowSum lam S.toLeft S.toLeftᶜ - ∑ v ∈ S.toLeft, d v) =
              totalSupply d + (cutCapacity lam C - cutDeficiency d C) := by
          rw [cutCapacity_def, ProperCut.right_def, cutDeficiency_def]
        rw [hval]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun C' : ProperCut V ↦
            totalSupply d + (cutCapacity lam C' - cutDeficiency d C')) (Finset.mem_univ C))

theorem twoPoleMinCutCap_eq_totalSupply_of_isEmpty {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) [IsEmpty (ProperCut V)] :
    twoPoleMinCutCap d lam = totalSupply d := by
  refine le_antisymm (twoPoleMinCutCap_le_totalSupply d lam) ?_
  obtain ⟨S, hs, ht, heq, _⟩ := exists_twoPoleCutCap_eq_twoPoleMinCutCap d lam
  rw [← heq, twoPoleCutCap_eq_totalSupply_add d lam hs ht]
  by_cases hemp : S.toLeft = ∅
  · simp [hemp]
  · by_cases huniv : S.toLeft = Finset.univ
    · simp [huniv, hd]
    · have hleft : S.toLeft.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
      have hright : S.toLeftᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        exact huniv ((Finset.compl_eq_empty_iff S.toLeft).1 hc)
      exact (IsEmpty.false (⟨S.toLeft, hleft, hright⟩ : ProperCut V)).elim

end CutCapacity

end TwoPole

/-! ### Two-pole min-cut / max-flow and Gale–Hoffman criterion (Theorem 1) -/

section GaleHoffman

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

private theorem no_deficient_cut_iff_forall_twoPoleCutCap
    {d : V → ℝ} (hd : ∑ v, d v = 0) (lam : TauCeti.Assignment Q ℝ) :
    (∀ S : Finset (V ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
      totalSupply d ≤ twoPoleCutCap d lam S) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut d lam C := by
  constructor
  · intro hmin C hdef
    have hle := hmin (properCutToTwoPole C) (mem_source_properCutToTwoPole C)
      (notMem_sink_properCutToTwoPole C)
    rw [twoPoleCutCap_properCutToTwoPole hd lam C] at hle
    rw [isDeficientCut_iff] at hdef
    linarith
  · intro hno S hs ht
    rw [twoPoleCutCap_eq_totalSupply_add d lam hs ht]
    by_cases hemp : S.toLeft = ∅
    · simp [hemp]
    · by_cases huniv : S.toLeft = Finset.univ
      · simp [huniv, hd]
      · have hleft : S.toLeft.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        have hright : S.toLeftᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hc
          exact huniv ((Finset.compl_eq_empty_iff S.toLeft).1 hc)
        let C : ProperCut V := ⟨S.toLeft, hleft, hright⟩
        have hnot : ¬ IsDeficientCut d lam C := hno C
        rw [isDeficientCut_iff, not_lt, cutCapacity_def, ProperCut.right_def,
          cutDeficiency_def] at hnot
        linarith

/-- Every two-pole `s`–`t` cut has capacity at least `totalSupply d` if and only if `(G, d, λ)`
contains no deficient cut. -/
theorem twoPole_minCut_eq_totalSupply_iff {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) :
    (∀ S : Finset (V ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
      totalSupply d ≤ twoPoleCutCap d lam S) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut d lam C :=
  no_deficient_cut_iff_forall_twoPoleCutCap hd lam

/-- The two-pole min-cut capacity equals `totalSupply d` iff `(G, d, λ)` has no deficient cut. -/
theorem twoPoleMinCutCap_eq_totalSupply_iff {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) :
    twoPoleMinCutCap d lam = totalSupply d ↔ ∀ C : ProperCut V, ¬ IsDeficientCut d lam C := by
  rw [← twoPole_minCut_eq_totalSupply_iff hd lam]
  constructor
  · intro heq S hs ht
    rw [← heq]
    exact twoPoleMinCutCap_le d lam hs ht
  · intro h
    obtain ⟨S, hs, ht, heq, _⟩ := exists_twoPoleCutCap_eq_twoPoleMinCutCap d lam
    exact le_antisymm (twoPoleMinCutCap_le_totalSupply d lam) (heq ▸ h S hs ht)

/-- Any two-pole `s`–`t` flow has value at most `totalSupply d`. -/
theorem twoPoleFlow_val_le_totalSupply {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (f : TauCeti.Flow (twoPoleCap d lam) (inr false) (inr true)) :
    f.val ≤ totalSupply d := by
  have hs : Sum.inr false ∈ ({Sum.inr false} : Finset (V ⊕ Bool)) := Finset.mem_singleton_self _
  have ht : Sum.inr true ∉ ({Sum.inr false} : Finset (V ⊕ Bool)) := by simp
  have hle := f.val_le_arrowSum hs ht
  rwa [← twoPoleCutCap_def, twoPoleCutCap_source] at hle

/-- Max-flow / min-cut attainment on the two-pole network: there exists a two-pole flow whose value
equals `twoPoleMinCutCap d lam` and is maximal among all two-pole flows. -/
theorem twoPole_maxFlow_val_eq_twoPoleMinCutCap {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : 0 ≤ lam) :
    ∃ f : TauCeti.Flow (twoPoleCap d lam) (inr false) (inr true),
      f.val = twoPoleMinCutCap d lam ∧
      ∀ g : TauCeti.Flow (twoPoleCap d lam) (inr false) (inr true), g.val ≤ f.val := by
  obtain ⟨f, S, hs, ht, hS⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum (cap := twoPoleCap d lam)
      (show (inr false : V ⊕ Bool) ≠ inr true by simp) (twoPoleCap_nonneg hlam)
  rw [← twoPoleCutCap_def] at hS
  obtain ⟨T, hsT, htT, hT, _⟩ := exists_twoPoleCutCap_eq_twoPoleMinCutCap d lam
  have hle_min : twoPoleMinCutCap d lam ≤ twoPoleCutCap d lam S := twoPoleMinCutCap_le d lam hs ht
  have hge_min : twoPoleCutCap d lam S ≤ twoPoleMinCutCap d lam := by
    rw [← hS, ← hT, twoPoleCutCap_def]
    exact f.val_le_arrowSum hsT htT
  have hval : f.val = twoPoleMinCutCap d lam := hS.trans (le_antisymm hge_min hle_min)
  refine ⟨f, hval, fun g ↦ ?_⟩
  rw [hval, ← hT, twoPoleCutCap_def]
  exact g.val_le_arrowSum hsT htT

/-- Max-flow / min-cut equivalence on the two-pole network: the maximum two-pole `s`–`t` flow
value equals `totalSupply d` if and only if `(G, d, λ)` contains no deficient cut. -/
theorem twoPole_maxFlow_eq_totalSupply_iff {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) :
    (∃ f : TauCeti.Flow (twoPoleCap d lam) (inr false) (inr true), f.val = totalSupply d) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut d lam C := by
  constructor
  · rintro ⟨f, hf⟩
    rw [← twoPole_minCut_eq_totalSupply_iff hd lam]
    intro S hs ht
    rw [← hf, twoPoleCutCap_def]
    exact f.val_le_arrowSum hs ht
  · intro hno
    obtain ⟨f, hf, _⟩ := twoPole_maxFlow_val_eq_twoPoleMinCutCap (d := d) hlam
    exact ⟨f, hf.trans ((twoPoleMinCutCap_eq_totalSupply_iff hd lam).2 hno)⟩

private theorem forall_subset_iff_no_deficient_cut
    {d : V → ℝ} (hd : ∑ v, d v = 0) (lam : TauCeti.Assignment Q ℝ) :
    (∀ S : Finset V, (∑ v ∈ S, (-d) v) + TauCeti.arrowSum (0 : TauCeti.Assignment Q ℝ) S Sᶜ ≤
      TauCeti.arrowSum lam Sᶜ S) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut d lam C := by
  simp only [TauCeti.arrowSum_zero, add_zero, Pi.neg_apply, Finset.sum_neg_distrib]
  constructor
  · intro h S
    have hc := h S.leftᶜ
    rw [compl_compl] at hc
    have hbal : ∑ v ∈ S.leftᶜ, d v = - ∑ v ∈ S.left, d v := by
      rw [eq_neg_iff_add_eq_zero, Finset.sum_compl_add_sum S.left d, hd]
    rw [hbal, neg_neg] at hc
    rw [isDeficientCut_iff, not_lt, cutCapacity_def, ProperCut.right_def, cutDeficiency_def]
    exact hc
  · intro h S
    by_cases hemp : S = ∅
    · simp [hemp]
    · by_cases huniv : S = Finset.univ
      · simp [huniv, hd]
      · have hleft : Sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hc
          exact huniv ((Finset.compl_eq_empty_iff S).1 hc)
        have hright : (Sᶜ)ᶜ.Nonempty := by
          rw [compl_compl]
          exact Finset.nonempty_iff_ne_empty.2 hemp
        let C : ProperCut V := ⟨Sᶜ, hleft, hright⟩
        have hnot := h C
        rw [isDeficientCut_iff, not_lt, cutCapacity_def, ProperCut.right_def, compl_compl,
          cutDeficiency_def] at hnot
        have hbal : - ∑ v ∈ S, d v = ∑ v ∈ Sᶜ, d v := by
          rw [eq_comm, eq_neg_iff_add_eq_zero, Finset.sum_compl_add_sum S d, hd]
        rw [hbal]
        exact hnot

/-- **Gale–Hoffman Criterion**: for balanced demands (`∑ v, d v = 0`) and nonnegative arc
capacities (`0 ≤ lam`), a feasible flow exists if and only if no proper cut is deficient
(`∀ C : ProperCut V, ¬ IsDeficientCut d lam C`). -/
theorem gale_hoffman_criterion {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) :
    (∃ x : TauCeti.Assignment Q ℝ, IsFeasible d lam x) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut d lam C := by
  rw [exists_isFeasible_iff_nonempty_excessFlow, TauCeti.ExcessFlow.nonempty_iff hlam]
  have hbal : ∑ v : V, (-d) v = 0 := by
    simp [Finset.sum_neg_distrib, hd]
  rw [and_iff_right hbal, forall_subset_iff_no_deficient_cut hd lam]

/-- Gale–Hoffman criterion stated for a `TransshipmentProblem`: `P` admits a feasible flow
if and only if `P` has no deficient cut. -/
theorem TransshipmentProblem.isFeasible_iff_no_deficient_cut
    (P : TransshipmentProblem V Q) :
    (∃ x : TauCeti.Assignment Q ℝ, IsFeasible P.demand P.cap x) ↔
      ∀ C : ProperCut V, ¬ IsDeficientCut P.demand P.cap C :=
  gale_hoffman_criterion P.sum_demand_eq_zero P.cap_nonneg

/-- Direct two-pole reduction equivalence for feasibility: a feasible flow exists iff the two-pole
network admits an `s`–`t` flow of value `totalSupply d`. -/
theorem exists_isFeasible_iff_twoPole_maxFlow_eq_totalSupply {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) :
    (∃ x : TauCeti.Assignment Q ℝ, IsFeasible d lam x) ↔
      ∃ f : TauCeti.Flow (twoPoleCap d lam) (inr false) (inr true), f.val = totalSupply d :=
  (gale_hoffman_criterion hd hlam).trans (twoPole_maxFlow_eq_totalSupply_iff hd hlam).symm

/-- When the two-pole min-cut capacity `c` is strictly below `D`, any attaining two-pole min-cut
`S` projects to a proper cut `C₀` of `G` that is deficient and maximizes `d_C - λ_C`. -/
theorem twoPoleMinCutCap_lt_totalSupply_exists_max_deficient
    {d : V → ℝ} (hd : ∑ v, d v = 0) (lam : TauCeti.Assignment Q ℝ)
    {S : Finset (V ⊕ Bool)} (hs : Sum.inr false ∈ S) (ht : Sum.inr true ∉ S)
    (hmin : twoPoleCutCap d lam S = twoPoleMinCutCap d lam)
    (hlt : twoPoleMinCutCap d lam < totalSupply d) :
    ∃ C₀ : ProperCut V, C₀.left = S.toLeft ∧ IsDeficientCut d lam C₀ ∧
      ∀ C : ProperCut V, cutDeficiency d C - cutCapacity lam C ≤
        cutDeficiency d C₀ - cutCapacity lam C₀ := by
  have hS_lt : twoPoleCutCap d lam S < totalSupply d := hmin ▸ hlt
  have hne_empty : S.toLeft ≠ ∅ := by
    intro hemp
    have heq := twoPoleCutCap_eq_totalSupply_add d lam hs ht
    simp only [hemp, TauCeti.arrowSum_empty_left, Finset.sum_empty, sub_self, add_zero] at heq
    linarith
  have hne_univ : S.toLeft ≠ Finset.univ := by
    intro huniv
    have heq := twoPoleCutCap_eq_totalSupply_add d lam hs ht
    simp only [huniv, Finset.compl_univ, TauCeti.arrowSum_empty_right, hd, sub_self,
      add_zero] at heq
    linarith
  have hleft : S.toLeft.Nonempty := Finset.nonempty_iff_ne_empty.2 hne_empty
  have hright : S.toLeftᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    exact hne_univ ((Finset.compl_eq_empty_iff S.toLeft).1 hc)
  let C₀ : ProperCut V := ⟨S.toLeft, hleft, hright⟩
  have hcap₀ : twoPoleCutCap d lam S = totalSupply d + (cutCapacity lam C₀ - cutDeficiency d C₀) :=
    twoPoleCutCap_eq_add_sub hd lam hs ht C₀ rfl
  have hdef : IsDeficientCut d lam C₀ := by
    rw [isDeficientCut_iff]
    linarith
  refine ⟨C₀, rfl, hdef, fun C ↦ ?_⟩
  have hle : twoPoleCutCap d lam S ≤ twoPoleCutCap d lam (properCutToTwoPole C) := by
    rw [hmin]
    exact twoPoleMinCutCap_le d lam (mem_source_properCutToTwoPole C)
      (notMem_sink_properCutToTwoPole C)
  rw [hcap₀, twoPoleCutCap_properCutToTwoPole hd lam C] at hle
  linarith

end GaleHoffman

end Papers.arxiv_2011_05481
