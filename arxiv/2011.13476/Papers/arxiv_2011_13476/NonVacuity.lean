module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13476.CNW
public import Papers.arxiv_2011_13476.Coreset
public import Papers.arxiv_2011_13476.KLineMeans
public import Papers.arxiv_2011_13476.LineMetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for Headline Results (`arXiv:2011.13476`)

This module provides concrete, unconditional, non-degenerate joint-hypothesis witnesses in `ℝ³`
(`P = {e₀, e₁, e₂}`, `|P| = 3`, unit weights, `opt₀(P, 2, 1) = 1 > 0`) verifying that every
headline theorem in `Papers.arxiv_2011_13476` is non-vacuous on genuine Euclidean instances.
-/

public section

namespace Papers.arxiv_2011_13476

private noncomputable def e3 (i : Fin 3) : Euc 3 :=
  EuclideanSpace.single i 1

private theorem e3_norm (i : Fin 3) : ‖e3 i‖ = 1 := by
  simp [e3]

private theorem e3_ne_zero (i : Fin 3) : e3 i ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [e3_norm, norm_zero] at this
  norm_num at this

private theorem e3_injective : Function.Injective e3 := by
  intro i j h
  by_contra hne
  have := congrFun (congrArg WithLp.ofLp h) i
  simp [e3, Ne.symm hne] at this

private theorem e3_inner_of_ne {i j : Fin 3} (h : i ≠ j) : inner ℝ (e3 i) (e3 j) = 0 := by
  simp [e3, EuclideanSpace.inner_single_left, h]

private noncomputable def basis3Set : Finset (Euc 3) :=
  {e3 0, e3 1, e3 2}

private theorem basis3Set_card : basis3Set.card = 3 := by
  have h01 : e3 0 ≠ e3 1 := fun h ↦ absurd (e3_injective h) (by decide)
  have h02 : e3 0 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  have h12 : e3 1 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  simp [basis3Set, h01, h02, h12]

private theorem basis3Set_nonempty : basis3Set.Nonempty := by
  exact ⟨e3 0, by simp [basis3Set]⟩

private theorem basis3Set_nonzero : ∀ p ∈ basis3Set, p ≠ 0 := by
  intro p hp
  simp only [basis3Set, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> exact e3_ne_zero _

private theorem sqDistToSubspace_lineThrough_eq {d : ℕ} (p : Euc d) {u : Euc d} (hu : u ≠ 0) :
    sqDistToSubspace p (lineThrough u) = ‖p‖ ^ 2 - (inner ℝ u p) ^ 2 / ‖u‖ ^ 2 := by
  have hpy := sqDistToSubspace_pythagoras p (lineThrough u)
  rw [starProjection_lineThrough, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow] at hpy
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsimp : (inner ℝ u p) ^ 2 / (‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 = (inner ℝ u p) ^ 2 / ‖u‖ ^ 2 := by
    field_simp [hnu]
  linarith

private theorem sqDistToSubspace_e3_line_ge {U : Submodule ℝ (Euc 3)}
    (hU : U ∈ subspaceFamily 3 1) {i j : Fin 3} (hij : i ≠ j) :
    1 ≤ sqDistToSubspace (e3 i) U + sqDistToSubspace (e3 j) U := by
  have hne : U ≠ ⊥ := by
    intro hbot
    have hfr := mem_subspaceFamily_iff.mp hU
    rw [hbot, finrank_bot] at hfr
    omega
  obtain ⟨u, huU, hunz⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ U.zero_mem⟩
  have hline : U = lineThrough u := by
    have hle : lineThrough u ≤ U := lineThrough_le_iff.mpr huU
    have hfr : Module.finrank ℝ (lineThrough u) = Module.finrank ℝ U := by
      rw [finrank_lineThrough hunz, mem_subspaceFamily_iff.mp hU]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  rw [hline]
  let v : Euc 3 := unitVec u
  have hv_norm : ‖v‖ = 1 := norm_unitVec hunz
  have hproj_sq : ∀ a : Fin 3,
      sqDistToSubspace (e3 a) (lineThrough u) = 1 - (v a) ^ 2 := fun a ↦ by
    have h1 := sqDistToSubspace_lineThrough_eq (e3 a) hunz
    have hinner : inner ℝ u (e3 a) = u a := by
      simp [e3, EuclideanSpace.inner_single_right]
    rw [h1, e3_norm, one_pow, hinner]
    have hva : v a = u a / ‖u‖ := by
      simp [v, unitVec_eq_inv_norm_smul, div_eq_inv_mul]
    rw [hva, div_pow]
  rw [hproj_sq i, hproj_sq j]
  have hsum_v : (v i) ^ 2 + (v j) ^ 2 ≤ 1 := by
    have hns : ∑ a : Fin 3, (v a) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ sq_nonneg (v a))
    rw [Finset.sum_pair hij, hns] at hle
    exact hle
  linarith

private theorem opt0_basis3Set_two_one_ge_one :
    1 ≤ opt0 basis3Set (fun _ ↦ 1) 2 1 := by
  classical
  refine le_opt0 ⟨{lineThrough (e3 0)}, Finset.singleton_nonempty _, by simp, fun U hU ↦ by
      simp only [Finset.mem_singleton] at hU
      rw [hU]
      exact lineThrough_mem_subspaceFamily (e3_ne_zero 0)⟩
    fun S hSne hScard hSfam ↦ ?_
  have h01 : e3 0 ≠ e3 1 := fun h ↦ absurd (e3_injective h) (by decide)
  have h02 : e3 0 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  have h12 : e3 1 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  rw [cost0_eq_sum]
  simp only [basis3Set,
    Finset.sum_insert (show e3 0 ∉ ({e3 1, e3 2} : Finset _) by simp [h01, h02]),
    Finset.sum_insert (show e3 1 ∉ ({e3 2} : Finset _) by simp [h12]),
    Finset.sum_singleton, one_mul]
  obtain ⟨U0, hU0S, hU0eq⟩ := Finset.exists_mem_eq_inf' hSne fun U ↦ sqDistToSubspace (e3 0) U
  obtain ⟨U1, hU1S, hU1eq⟩ := Finset.exists_mem_eq_inf' hSne fun U ↦ sqDistToSubspace (e3 1) U
  obtain ⟨U2, hU2S, hU2eq⟩ := Finset.exists_mem_eq_inf' hSne fun U ↦ sqDistToSubspace (e3 2) U
  have hd0 : sqDistToSubspaces (e3 0) S = sqDistToSubspace (e3 0) U0 := by
    rw [sqDistToSubspaces_nonempty _ hSne, hU0eq]
  have hd1 : sqDistToSubspaces (e3 1) S = sqDistToSubspace (e3 1) U1 := by
    rw [sqDistToSubspaces_nonempty _ hSne, hU1eq]
  have hd2 : sqDistToSubspaces (e3 2) S = sqDistToSubspace (e3 2) U2 := by
    rw [sqDistToSubspaces_nonempty _ hSne, hU2eq]
  rw [hd0, hd1, hd2]
  have hnn0 : 0 ≤ sqDistToSubspace (e3 0) U0 := sqDistToSubspace_nonneg _ _
  have hnn1 : 0 ≤ sqDistToSubspace (e3 1) U1 := sqDistToSubspace_nonneg _ _
  have hnn2 : 0 ≤ sqDistToSubspace (e3 2) U2 := sqDistToSubspace_nonneg _ _
  -- Pigeonhole: among 3 choices in `S` (`|S| ≤ 2`), two must coincide.
  by_cases h01U : U0 = U1
  · rw [← h01U]
    have h := sqDistToSubspace_e3_line_ge (hSfam U0 hU0S) (by decide : (0 : Fin 3) ≠ 1)
    linarith
  · by_cases h02U : U0 = U2
    · rw [← h02U]
      have h := sqDistToSubspace_e3_line_ge (hSfam U0 hU0S) (by decide : (0 : Fin 3) ≠ 2)
      linarith
    · by_cases h12U : U1 = U2
      · rw [← h12U]
        have h := sqDistToSubspace_e3_line_ge (hSfam U1 hU1S) (by decide : (1 : Fin 3) ≠ 2)
        linarith
      · exfalso
        have hsub : ({U0, U1, U2} : Finset (Submodule ℝ (Euc 3))) ⊆ S := by
          intro U hU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hU
          rcases hU with rfl | rfl | rfl <;> assumption
        have hcard3 : ({U0, U1, U2} : Finset (Submodule ℝ (Euc 3))).card = 3 := by
          simp [h01U, h02U, h12U]
        have hle := Finset.card_le_card hsub
        omega

private theorem cost0_basis3Set_two_lines :
    cost0 basis3Set (fun _ ↦ 1) {lineThrough (e3 0), lineThrough (e3 1)} = 1 := by
  classical
  have h01 : e3 0 ≠ e3 1 := fun h ↦ absurd (e3_injective h) (by decide)
  have h02 : e3 0 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  have h12 : e3 1 ≠ e3 2 := fun h ↦ absurd (e3_injective h) (by decide)
  rw [cost0_eq_sum]
  simp only [basis3Set,
    Finset.sum_insert (show e3 0 ∉ ({e3 1, e3 2} : Finset _) by simp [h01, h02]),
    Finset.sum_insert (show e3 1 ∉ ({e3 2} : Finset _) by simp [h12]),
    Finset.sum_singleton, one_mul]
  have hS : ({lineThrough (e3 0), lineThrough (e3 1)} : Finset (Submodule ℝ (Euc 3))).Nonempty :=
    by simp
  have hd0 : sqDistToSubspaces (e3 0) {lineThrough (e3 0), lineThrough (e3 1)} = 0 := by
    refine le_antisymm ?_ (sqDistToSubspaces_nonneg _ _)
    have hle := sqDistToSubspaces_le (e3 0)
      (by simp : lineThrough (e3 0) ∈ ({lineThrough (e3 0), lineThrough (e3 1)} : Finset _))
    have hz : sqDistToSubspace (e3 0) (lineThrough (e3 0)) = 0 :=
      sqDistToSubspace_of_mem (mem_lineThrough_self (e3 0))
    linarith
  have hd1 : sqDistToSubspaces (e3 1) {lineThrough (e3 0), lineThrough (e3 1)} = 0 := by
    refine le_antisymm ?_ (sqDistToSubspaces_nonneg _ _)
    have hle := sqDistToSubspaces_le (e3 1)
      (by simp : lineThrough (e3 1) ∈ ({lineThrough (e3 0), lineThrough (e3 1)} : Finset _))
    have hz : sqDistToSubspace (e3 1) (lineThrough (e3 1)) = 0 :=
      sqDistToSubspace_of_mem (mem_lineThrough_self (e3 1))
    linarith
  have hd2 : sqDistToSubspaces (e3 2) {lineThrough (e3 0), lineThrough (e3 1)} = 1 := by
    rw [sqDistToSubspaces_nonempty _ hS, Finset.inf'_insert (Finset.singleton_nonempty _),
      Finset.inf'_singleton]
    have h20 : sqDistToSubspace (e3 2) (lineThrough (e3 0)) = 1 := by
      rw [sqDistToSubspace_lineThrough_eq (e3 2) (e3_ne_zero 0),
        e3_inner_of_ne (by decide : (0 : Fin 3) ≠ 2), e3_norm]
      norm_num
    have h21 : sqDistToSubspace (e3 2) (lineThrough (e3 1)) = 1 := by
      rw [sqDistToSubspace_lineThrough_eq (e3 2) (e3_ne_zero 1),
        e3_inner_of_ne (by decide : (1 : Fin 3) ≠ 2), e3_norm]
      norm_num
    rw [h20, h21, min_self]
  linarith

private theorem opt0_basis3Set_three_one_eq_zero :
    opt0 basis3Set (fun _ ↦ 1) 3 1 = 0 := by
  classical
  have hS : ({lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} :
      Finset (Submodule ℝ (Euc 3))).Nonempty := by simp
  have hScard : ({lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} :
      Finset (Submodule ℝ (Euc 3))).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (lineThrough (e3 1)) {lineThrough (e3 2)}
      simp at this; omega)
  have hSfam : ∀ U ∈ ({lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} :
      Finset (Submodule ℝ (Euc 3))), U ∈ subspaceFamily 3 1 := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl <;> exact lineThrough_mem_subspaceFamily (e3_ne_zero _)
  refine le_antisymm ?_ (le_opt0 ⟨_, hS, hScard, hSfam⟩ fun T _ _ _ ↦
    cost0_nonneg (fun _ _ ↦ by norm_num) T)
  have hle := opt0_le_cost0 (P := basis3Set) (w := fun _ ↦ 1)
    (fun _ _ ↦ by norm_num) hS hScard hSfam
  have hzero : cost0 basis3Set (fun _ ↦ 1)
      {lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} = 0 := by
    rw [cost0_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [basis3Set, Finset.mem_insert, Finset.mem_singleton] at hp
    have hdist0 : sqDistToSubspaces p
        {lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} = 0 := by
      refine le_antisymm ?_ (sqDistToSubspaces_nonneg _ _)
      have hmem : lineThrough p ∈ ({lineThrough (e3 0), lineThrough (e3 1), lineThrough (e3 2)} :
          Finset (Submodule ℝ (Euc 3))) := by
        rcases hp with rfl | rfl | rfl <;> simp
      have hle' := sqDistToSubspaces_le p hmem
      have hz : sqDistToSubspace p (lineThrough p) = 0 :=
        sqDistToSubspace_of_mem (mem_lineThrough_self p)
      linarith
    rw [hdist0, mul_zero]
  linarith

/-- Non-degenerate joint-hypothesis witness for Lemma `\ref{2app}`, Lemma `\ref{2dist}`,
Theorem `\ref{mainthe}`, and Theorem `\ref{badconst}` on `P = {e₀, e₁, e₂} ⊆ ℝ³` (`|P| = 3`,
`k = 2`, `opt₀(P, 2, 1) = 1 > 0`). -/
theorem witness_clustering_and_line_means :
    let e0 : Euc 3 := EuclideanSpace.single 0 1
    let e1 : Euc 3 := EuclideanSpace.single 1 1
    let e2 : Euc 3 := EuclideanSpace.single 2 1
    let P : Finset (Euc 3) := {e0, e1, e2}
    let hP : P.Nonempty := Finset.insert_nonempty _ _
    let w : Euc 3 → ℝ := fun _ ↦ 1
    let S : Finset (Submodule ℝ (Euc 3)) := {lineThrough e0, lineThrough e1}
    P.card = 3 ∧ 0 < opt0 P w 2 1 ∧
      (cost0 P w S ≤ costLine P w S ∧ costLine P w S ≤ 2 * cost0 P w S) ∧
      (opt0 P w 2 1 ≤ optLine P w 2 ∧ optLine P w 2 ≤ 2 * opt0 P w 2 1) ∧
      (1 - (1 / 2 : ℝ) ≤ ((clusteringPP P hP w lineDist ∅ 2).toOuterMeasure
        { Y | cost lineDist P w Y ≤
          (8 * (8 : ℝ) ^ 2 / (1 / 2) ^ 2) * (1 + Real.log 2) * opt lineDist P w 2 }).toReal) ∧
      (1 - (1 / 2 : ℝ) ≤ ((kLineMeansPP P hP w ∅ 2).toOuterMeasure
        { Y | cost0 P w (linesOfCenters (by omega : 1 ≤ 3) Y) ≤
          (1024 / (1 / 2 : ℝ) ^ 2) * (1 + Real.log 2) * opt0 P w 2 1 }).toReal) := by
  classical
  have hw : ∀ p ∈ basis3Set, (0 : ℝ) ≤ (1 : ℝ) := fun _ _ ↦ by norm_num
  have hS : ({lineThrough (e3 0), lineThrough (e3 1)} : Finset (Submodule ℝ (Euc 3))).Nonempty :=
    by simp
  have hSfam : ∀ U ∈ ({lineThrough (e3 0), lineThrough (e3 1)} : Finset (Submodule ℝ (Euc 3))),
      U ∈ subspaceFamily 3 1 := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> exact lineThrough_mem_subspaceFamily (e3_ne_zero _)
  refine ⟨basis3Set_card, lt_of_lt_of_le one_pos opt0_basis3Set_two_one_ge_one,
    lemma_2app_cost_of_nonempty (by omega : 1 ≤ 1) hw hS hSfam,
    lemma_2app_opt (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) hw,
    theorem_mainthe (lemma_2dist (d := 3)) basis3Set (Finset.insert_nonempty _ _) hw (by omega)
      (by rw [basis3Set_card]; omega) (by norm_num) (by norm_num),
    theorem_badconst (by omega : 1 ≤ 3) (by omega : 2 ≤ 2) basis3Set (Finset.insert_nonempty _ _)
      basis3Set_nonzero hw (by norm_num) (by norm_num)⟩

/-- Non-degenerate joint-hypothesis witness for Theorem `\ref{mainth}` (both coreset accuracy and
repaired bi-criteria size/runtime), Lemma `\ref{cnw2}`, and Algorithm `\ref{5}` on
`P = {e₀, e₁, e₂} ⊆ ℝ³`. -/
theorem witness_coresets_and_algorithm5 :
    let e0 : Euc 3 := EuclideanSpace.single 0 1
    let e1 : Euc 3 := EuclideanSpace.single 1 1
    let e2 : Euc 3 := EuclideanSpace.single 2 1
    let P : Finset (Euc 3) := {e0, e1, e2}
    let hP : P.Nonempty := Finset.insert_nonempty _ _
    let w : Euc 3 → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 4
    let ψ : ℝ := 1 / 4
    IsSubspaceCoreset P w P (projectedLineWeights P w P hP) 2 1
      ((1 / ψ + 2 * ψ) * ε * 1 + 2 * ψ) ∧
    (1 - (1 / 2 : ℝ) ≤ ((kLineMeansPP P hP w ∅ (1 + 32)).toOuterMeasure
      { C | ∃ hC : C.Nonempty, C.card ≤ 1 + 32 ∧
        IsSubspaceCoreset P w C (projectedLineWeights P w C hC) 2 1
          ((1 / ψ + 2 * ψ) * ε * 1 + 2 * ψ) }).toReal) ∧
    (∃ (C : Finset (Euc 3)) (u : Euc 3 → ℝ),
      C ⊆ P ∧ (∀ p ∈ C, 0 ≤ u p) ∧
      C.card ≤ Nat.ceil (28800 * (1 : ℝ) / (1 / 2 : ℝ) ^ 2) ∧
      IsSingleSubspaceCoreset P w C u 1 (1 / 2)) := by
  classical
  have hw : ∀ p ∈ basis3Set, (0 : ℝ) ≤ (1 : ℝ) := fun _ _ ↦ by norm_num
  have hCtilde_approx : cost0 basis3Set (fun _ ↦ 1) {lineThrough (e3 0), lineThrough (e3 1)} ≤
      1 * opt0 basis3Set (fun _ ↦ 1) 2 1 := by
    rw [cost0_basis3Set_two_lines, one_mul]
    exact opt0_basis3Set_two_one_ge_one
  have hstop : cost0 basis3Set (fun _ ↦ 1) (basis3Set.image lineThrough) ≤
      (1 / 4 : ℝ) * cost0 basis3Set (fun _ ↦ 1) {lineThrough (e3 0), lineThrough (e3 1)} := by
    have hzero : cost0 basis3Set (fun _ ↦ 1) (basis3Set.image lineThrough) = 0 := by
      rw [cost0_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hd : sqDistToSubspaces p (basis3Set.image lineThrough) = 0 := by
        refine le_antisymm ?_ (sqDistToSubspaces_nonneg _ _)
        have hle := sqDistToSubspaces_le p (Finset.mem_image_of_mem lineThrough hp)
        have hz : sqDistToSubspace p (lineThrough p) = 0 :=
          sqDistToSubspace_of_mem (mem_lineThrough_self p)
        linarith
      rw [hd, mul_zero]
    rw [hzero, cost0_basis3Set_two_lines]
    norm_num
  have hm_bicrit : 128 * opt0 basis3Set (fun _ ↦ 1) 3 1 ≤
      (1 / 4 : ℝ) * cost0 basis3Set (fun _ ↦ 1) {lineThrough (e3 0), lineThrough (e3 1)} := by
    rw [opt0_basis3Set_three_one_eq_zero, cost0_basis3Set_two_lines]
    norm_num
  have ht32 : 8 * (3 : ℝ) + 8 * Real.log (1 / (1 / 2 : ℝ)) ≤ (32 : ℕ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [h1]
    push_cast
    linarith
  have hstage1 : IsSingleSubspaceCoreset basis3Set (fun _ ↦ 1) basis3Set (fun _ ↦ 1) 1
      ((1 / 2 : ℝ) / 3) := by
    rw [isSingleSubspaceCoreset_iff]
    intro U _
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (cost0_nonneg hw {U})
  exact ⟨theorem_mainth_coreset (by omega) hw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hCtilde_approx (Finset.insert_nonempty _ _) hstop,
    (theorem_mainth_bicriteria_size (by omega) (by omega) (by omega) basis3Set
      (Finset.insert_nonempty _ _) basis3Set_nonzero hw (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hCtilde_approx hm_bicrit ht32).1,
    by simpa only [basis3Set, e3, Nat.cast_one] using
      theorem_algorithm5_fixed_size_coreset (by omega) hw hw (by norm_num) (by norm_num) hstage1⟩

end Papers.arxiv_2011_13476
