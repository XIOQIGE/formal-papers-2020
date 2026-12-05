module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.CoveringSignings

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local SDP Witness Matrix Construction (Section E.3)

Formalizes the deterministic local-witness Gram matrix construction of Section E.3 of
Mohanty–O'Donnell–Paredes (STACS 2020):

* `localWitnessVec`: pushes forward the gauge-signed radius-`L` truncated tree witness along
  `coverMap H v` when `v` is not `L`-bad, and defaults to `e_v` otherwise.
* `sdpWitnessMatrix`: repaired Gram matrix `(M_±)_{uv} = ⟪g̃_u, g̃_v⟫`, which is unconditionally
  positive semidefinite (`sdpWitnessMatrix_posSemidef`) with unit diagonal
  (`sdpWitnessMatrix_diag`).
* `abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le`: deterministic trace bound showing
  that every non-`(2L + 1)`-bad vertex contributes exact Rayleigh value
  `(c L / (c L + c - 1)) · (λ₁ + λ₂ + s r_X)`, while `(2L + 1)`-bad vertices contribute at most
  `|V_L| + (c r)(c r + 1)^L` each.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open SimpleGraph

/-! ### Local SDP witness vectors and Gram matrix (Theorem 48 deterministic bound) -/

/-- The local unit witness vector `g̃_v ∈ ℝ^{Fin r × Fin n}` around vertex `v`: if `v` is not
`L`-bad, push forward the gauge-signed normalized truncated tree witness along `coverMap H v`;
if `v` is `L`-bad, set `g̃_v = e_v`. (Section E.3) -/
noncomputable def localWitnessVec {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (lam₁ lam₂ s : ℝ) (L : ℕ) (v : Fin r × Fin n) : Fin r × Fin n → ℝ := by
  classical
  exact if ¬ IsLBad H L v then
    fun w ↦
      ∑ u ∈ treeBall r c v.1 L,
        if coverMap H v u = w then
          ((coverSign H ξ v u : ℤ) : ℝ) * truncatedWitnessFn A v.1 lam₁ lam₂ s L u /
            Real.sqrt (truncatedWitnessNormSq c L)
        else 0
  else
    fun w ↦ if w = v then 1 else 0

/-- Evaluation of `localWitnessVec` at an image vertex `coverMap H v u` when `v` is not `L`-bad. -/
theorem localWitnessVec_coverMap_of_not_isLBad {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (lam₁ lam₂ s : ℝ) (L : ℕ)
    {v : Fin r × Fin n} (hgood : ¬ IsLBad H L v)
    {u : TreeVertex r c v.1} (hu : u ∈ treeBall r c v.1 L) :
    localWitnessVec A H ξ lam₁ lam₂ s L v (coverMap H v u) =
      ((coverSign H ξ v u : ℤ) : ℝ) * truncatedWitnessFn A v.1 lam₁ lam₂ s L u /
        Real.sqrt (truncatedWitnessNormSq c L) := by
  classical
  unfold localWitnessVec
  simp only [hgood, not_false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne
    have hcm : coverMap H v u' ≠ coverMap H v u := fun h ↦
      hne (coverMap_injOn_treeBall_of_not_isLBad hgood hu' hu h)
    simp [hcm]
  · intro h; exact absurd hu h

/-- `localWitnessVec ... v w = 0` outside the image of `treeBall r c v.1 L` under `coverMap H v`. -/
theorem localWitnessVec_eq_zero_of_not_mem_image {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (lam₁ lam₂ s : ℝ) (L : ℕ)
    {v w : Fin r × Fin n} (hgood : ¬ IsLBad H L v)
    (hnot : ∀ u ∈ treeBall r c v.1 L, coverMap H v u ≠ w) :
    localWitnessVec A H ξ lam₁ lam₂ s L v w = 0 := by
  classical
  unfold localWitnessVec
  simp only [hgood, not_false_eq_true, ↓reduceIte]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  simp [hnot u hu]

/-- Every `localWitnessVec` is a unit vector in `ℝ^{Fin r × Fin n}` (unconditionally, even at
`L`-bad vertices!). -/
theorem sum_sq_localWitnessVec {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ s : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hc : 2 ≤ c) (hs : s ^ 2 = 1) (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (L : ℕ) (v : Fin r × Fin n) :
    ∑ w : Fin r × Fin n, (localWitnessVec A H ξ lam₁ lam₂ s L v w) ^ 2 = 1 := by
  classical
  by_cases hgood : ¬ IsLBad H L v
  · have hinj := coverMap_injOn_treeBall_of_not_isLBad hgood
    have hsplit : ∑ w : Fin r × Fin n, (localWitnessVec A H ξ lam₁ lam₂ s L v w) ^ 2 =
        ∑ w ∈ (treeBall r c v.1 L).image (coverMap H v),
          (localWitnessVec A H ξ lam₁ lam₂ s L v w) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
      have hnot : ∀ u ∈ treeBall r c v.1 L, coverMap H v u ≠ w := fun u hu h ↦
        hw (Finset.mem_image.mpr ⟨u, hu, h⟩)
      rw [localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hgood hnot,
        zero_pow two_ne_zero]
    rw [hsplit, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h ↦ hinj hu₁ hu₂ h)]
    have hnormsq_pos : 0 < truncatedWitnessNormSq c L := by
      rw [truncatedWitnessNormSq_eq]
      have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
      positivity
    have hcongr : ∀ u ∈ treeBall r c v.1 L,
        (localWitnessVec A H ξ lam₁ lam₂ s L v (coverMap H v u)) ^ 2 =
          (truncatedWitnessFn A v.1 lam₁ lam₂ s L u) ^ 2 / truncatedWitnessNormSq c L := by
      intro u hu
      rw [localWitnessVec_coverMap_of_not_isLBad A H ξ lam₁ lam₂ s L hgood hu, div_pow, mul_pow,
        Real.sq_sqrt hnormsq_pos.le]
      have hsign_sq : (((coverSign H ξ v u : ℤ) : ℝ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (coverSign H ξ v u) with h1 | h1 <;> simp [h1]
      rw [hsign_sq, one_mul]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, sum_sq_truncatedWitnessFn hA hc hs L,
      div_self hnormsq_pos.ne']
  · unfold localWitnessVec
    simp only [hgood, ↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v) h

/-- **Symmetry of local witnesses on good pairs**: If neither `u` nor `w` is `L`-bad, then
`g̃_u(w) = g̃_w(u)`. -/
theorem localWitnessVec_symm_of_not_isLBad {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (lam₁ lam₂ s : ℝ) (L : ℕ) {u w : Fin r × Fin n}
    (hu : ¬ IsLBad H L u) (hw : ¬ IsLBad H L w) :
    localWitnessVec A H ξ lam₁ lam₂ s L u w = localWitnessVec A H ξ lam₁ lam₂ s L w u := by
  by_cases hex : ∃ t ∈ treeBall r c u.1 L, coverMap H u t = w
  · obtain ⟨t, ht, hcm⟩ := hex
    subst hcm
    let tRev : TreeVertex r c (coverMap H u t).1 := t.reverse.castRoot (coverMap_fst H u t).symm
    have htRev_mem : tRev ∈ treeBall r c (coverMap H u t).1 L := by
      rw [mem_treeBall_iff, TreeVertex.castRoot_depth, TreeVertex.reverse_depth]
      exact mem_treeBall_iff.mp ht
    have hcm_rev : coverMap H (coverMap H u t) tRev = u := coverMap_reverse H u t
    have hsign_rev : coverSign H ξ (coverMap H u t) tRev = coverSign H ξ u t :=
      coverSign_reverse H ξ u t
    have hfn_rev : truncatedWitnessFn A (coverMap H u t).1 lam₁ lam₂ s L tRev =
        truncatedWitnessFn A u.1 lam₁ lam₂ s L t := by
      rw [truncatedWitnessFn_castRoot, truncatedWitnessFn_reverse hA]
    have hrhs := localWitnessVec_coverMap_of_not_isLBad A H ξ lam₁ lam₂ s L hw htRev_mem
    rw [hcm_rev, hsign_rev, hfn_rev] at hrhs
    rw [localWitnessVec_coverMap_of_not_isLBad A H ξ lam₁ lam₂ s L hu ht, hrhs]
  · push Not at hex
    have hex' : ∀ t ∈ treeBall r c w.1 L, coverMap H w t ≠ u := by
      intro t ht hcm
      subst hcm
      let tRev : TreeVertex r c (coverMap H w t).1 := t.reverse.castRoot (coverMap_fst H w t).symm
      have htRev_mem : tRev ∈ treeBall r c (coverMap H w t).1 L := by
        rw [mem_treeBall_iff, TreeVertex.castRoot_depth, TreeVertex.reverse_depth]
        exact mem_treeBall_iff.mp ht
      exact hex tRev htRev_mem (coverMap_reverse H w t)
    rw [localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hu hex,
      localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hw hex']

/-- Support containment: if `g̃_u(w) ≠ 0`, then `u` lies in the image of `treeBall r c w.1 L`
under `coverMap H w` (and hence `dist_H(w, u) ≤ 2 L`). -/
theorem exists_treeBall_coverMap_of_localWitnessVec_ne_zero {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (lam₁ lam₂ s : ℝ) (L : ℕ)
    {u w : Fin r × Fin n} (hne : localWitnessVec A H ξ lam₁ lam₂ s L u w ≠ 0) :
    ∃ t ∈ treeBall r c w.1 L, coverMap H w t = u := by
  by_cases hu : ¬ IsLBad H L u
  · have hex : ∃ t ∈ treeBall r c u.1 L, coverMap H u t = w := by
      by_contra hnot
      push Not at hnot
      exact hne (localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hu hnot)
    obtain ⟨t, ht, hcm⟩ := hex
    subst hcm
    let tRev : TreeVertex r c (coverMap H u t).1 := t.reverse.castRoot (coverMap_fst H u t).symm
    refine ⟨tRev, ?_, coverMap_reverse H u t⟩
    rw [mem_treeBall_iff, TreeVertex.castRoot_depth, TreeVertex.reverse_depth]
    exact mem_treeBall_iff.mp ht
  · have hwu : w = u := by
      unfold localWitnessVec at hne
      simp only [hu, ↓reduceIte] at hne
      by_contra hne'
      simp [hne'] at hne
    subst hwu
    exact ⟨TreeVertex.root r c w.1, mem_treeBall_iff.mpr (by simp), coverMap_root H w⟩

/-- If `w` is not `(2 L + 1)`-bad, then `g̃_u(w) = g̃_w(u)` for EVERY `u : Fin r × Fin n`! -/
theorem localWitnessVec_col_eq_row_of_not_isLBad {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j, (A j).IsSymm)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (lam₁ lam₂ s : ℝ) (L : ℕ)
    {w : Fin r × Fin n} (hw : ¬ IsLBad H (2 * L + 1) w) (u : Fin r × Fin n) :
    localWitnessVec A H ξ lam₁ lam₂ s L u w = localWitnessVec A H ξ lam₁ lam₂ s L w u := by
  have hwL : ¬ IsLBad H L w := fun h ↦ hw (isLBad_mono (by omega) h)
  by_cases hclose : H.bipartiteGraph.Reachable (Sum.inl w) (Sum.inl u) ∧
      H.bipartiteGraph.dist (Sum.inl w) (Sum.inl u) ≤ 2 * L
  · have huL : ¬ IsLBad H L u :=
      not_isLBad_of_dist_le (L₁ := L) (L₂ := L)
        (fun h ↦ hw (isLBad_mono (by omega) h)) hclose.1 hclose.2
    exact localWitnessVec_symm_of_not_isLBad hA H ξ lam₁ lam₂ s L huL hwL
  · have hlhs : localWitnessVec A H ξ lam₁ lam₂ s L u w = 0 := by
      by_contra hne
      obtain ⟨t, ht, hcm⟩ :=
        exists_treeBall_coverMap_of_localWitnessVec_ne_zero A H ξ lam₁ lam₂ s L hne
      have hd := dist_coverMap_le H w t
      rw [hcm] at hd
      have htL : t.depth ≤ L := mem_treeBall_iff.mp ht
      exact hclose ⟨hd.1, le_trans hd.2 (by omega)⟩
    have hrhs : localWitnessVec A H ξ lam₁ lam₂ s L w u = 0 := by
      refine localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hwL fun t ht hcm ↦ ?_
      have hd := dist_coverMap_le H w t
      rw [hcm] at hd
      have htL : t.depth ≤ L := mem_treeBall_iff.mp ht
      exact hclose ⟨hd.1, le_trans hd.2 (by omega)⟩
    rw [hlhs, hrhs]

/-- Exact Rayleigh value of `g̃_w` against `instanceAdjMatrix A H ξ` when `w` is not
`(L + 1)`-bad. -/
theorem quad_localWitnessVec_of_not_isLBad {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hc : 2 ≤ c) (hs : s ^ 2 = 1)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    {L : ℕ} (hL : 1 ≤ L) {w : Fin r × Fin n} (hw : ¬ IsLBad H (L + 1) w) :
    ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L w u *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L w v =
      ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) *
        (lam₁ + lam₂ + s * rX lam₁ lam₂ c) := by
  classical
  have hwL : ¬ IsLBad H L w := fun h ↦ hw (isLBad_mono (by omega) h)
  have hinj := coverMap_injOn_treeBall_of_not_isLBad hwL
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hnormsq_pos : 0 < truncatedWitnessNormSq c L := by
    rw [truncatedWitnessNormSq_eq]; positivity
  let img := (treeBall r c w.1 L).image (coverMap H w)
  have hzero_out : ∀ x : Fin r × Fin n, x ∉ img →
      localWitnessVec A H ξ lam₁ lam₂ s L w x = 0 := by
    intro x hx
    exact localWitnessVec_eq_zero_of_not_mem_image A H ξ lam₁ lam₂ s L hwL fun t ht hcm ↦
      hx (Finset.mem_image.mpr ⟨t, ht, hcm⟩)
  have hsum_restrict :
      ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L w u *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L w v =
      ∑ t ∈ treeBall r c w.1 L, ∑ t' ∈ treeBall r c w.1 L,
        localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t) *
          instanceAdjMatrix A H ξ (coverMap H w t) (coverMap H w t') *
          localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t') := by
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun u _ hu ↦ by
      simp [hzero_out u hu])]
    rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ hinj ht₁ ht₂ h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun v _ hv ↦ by
      simp [hzero_out v hv])]
    rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ hinj ht₁ ht₂ h)]
  rw [hsum_restrict]
  have hinner : ∀ t ∈ treeBall r c w.1 L,
      ∑ t' ∈ treeBall r c w.1 L,
        localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t) *
          instanceAdjMatrix A H ξ (coverMap H w t) (coverMap H w t') *
          localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t') =
      (truncatedWitnessNormSq c L)⁻¹ *
        (truncatedWitnessFn A w.1 lam₁ lam₂ s L t *
          ∑ j : Fin c, ∑ i' : Fin r,
            A j t.varType i' * truncatedWitnessFn A w.1 lam₁ lam₂ s L (t.moveInAtom j i')) := by
    intro t ht
    have hterm : ∀ t' ∈ treeBall r c w.1 L,
        localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t) *
          instanceAdjMatrix A H ξ (coverMap H w t) (coverMap H w t') *
          localWitnessVec A H ξ lam₁ lam₂ s L w (coverMap H w t') =
        (truncatedWitnessNormSq c L)⁻¹ *
          (truncatedWitnessFn A w.1 lam₁ lam₂ s L t *
            ∑ j : Fin c,
              if t' = t.moveInAtom j t'.varType then
                A j t.varType t'.varType * truncatedWitnessFn A w.1 lam₁ lam₂ s L t'
              else 0) := by
      intro t' ht'
      rw [localWitnessVec_coverMap_of_not_isLBad A H ξ lam₁ lam₂ s L hwL ht,
        localWitnessVec_coverMap_of_not_isLBad A H ξ lam₁ lam₂ s L hwL ht',
        instanceAdjMatrix_coverMap_eq ξ hw ht ht']
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with heq
      · have hsq_t : (((coverSign H ξ w t : ℤ) : ℝ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (coverSign H ξ w t) with h1 | h1 <;> simp [h1]
        have hsq_t' : (((coverSign H ξ w t' : ℤ) : ℝ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (coverSign H ξ w t') with h1 | h1 <;> simp [h1]
        have hsq_rt := Real.sq_sqrt hnormsq_pos.le
        field_simp [hnormsq_pos.ne', (Real.sqrt_pos.mpr hnormsq_pos).ne']
        rw [hsq_rt]
        linear_combination
          (truncatedWitnessFn A w.1 lam₁ lam₂ s L t * A j t.varType t'.varType *
            truncatedWitnessFn A w.1 lam₁ lam₂ s L t' * truncatedWitnessNormSq c L) *
          ((((coverSign H ξ w t' : ℤ) : ℝ) ^ 2) * hsq_t + hsq_t')
      · ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmatch : ∑ t' ∈ treeBall r c w.1 L,
        (if t' = t.moveInAtom j t'.varType then
          A j t.varType t'.varType * truncatedWitnessFn A w.1 lam₁ lam₂ s L t'
        else 0) =
        ∑ i' : Fin r,
          A j t.varType i' * truncatedWitnessFn A w.1 lam₁ lam₂ s L (t.moveInAtom j i') := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := TreeVertex.varType) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hmem : t.moveInAtom j i' ∈ treeBall r c w.1 L
      · rw [Finset.sum_eq_single (t.moveInAtom j i')]
        · simp [TreeVertex.varType_moveInAtom]
        · intro t' ht' hne
          have hvt : t'.varType = i' := (Finset.mem_filter.mp ht').2
          simp [hvt, hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨hmem, TreeVertex.varType_moveInAtom t j i'⟩) hnot
      · have hzero_fn : truncatedWitnessFn A w.1 lam₁ lam₂ s L (t.moveInAtom j i') = 0 := by
          have hnotd : ¬ (t.moveInAtom j i').depth ≤ L := fun h ↦ hmem (mem_treeBall_iff.mpr h)
          rw [truncatedWitnessFn_eq]; simp [hnotd]
        rw [hzero_fn, mul_zero]
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_
        obtain ⟨ht'ball, hvt⟩ := Finset.mem_filter.mp ht'
        have hne : t' ≠ t.moveInAtom j i' := fun h ↦ hmem (h ▸ ht'ball)
        simp [hvt, hne]
    exact hmatch
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_quad_truncatedWitnessFn hA hc hs hL,
    truncatedWitnessNormSq_eq]
  have hden_ne : (c : ℝ) * (L : ℝ) + ((c : ℝ) - 1) ≠ 0 := by positivity
  field_simp [hc1_pos.ne', hden_ne]
  ring

/-- **Repaired Gram-matrix SDP solution `M(s)` (Section E.3)**:
`M(s)_{u, v} := ∑_w g̃_u(w) · g̃_v(w)`. Unconditionally positive semidefinite with unit diagonal. -/
noncomputable def sdpWitnessMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (lam₁ lam₂ s : ℝ) (L : ℕ) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  let G : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
    Matrix.of fun u w ↦ localWitnessVec A H ξ lam₁ lam₂ s L u w
  G * Gᵀ

theorem sdpWitnessMatrix_apply {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (lam₁ lam₂ s : ℝ) (L : ℕ) (u v : Fin r × Fin n) :
    sdpWitnessMatrix A H ξ lam₁ lam₂ s L u v =
      ∑ w : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L u w *
        localWitnessVec A H ξ lam₁ lam₂ s L v w := by
  unfold sdpWitnessMatrix
  simp [Matrix.mul_apply]

theorem sdpWitnessMatrix_posSemidef {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (lam₁ lam₂ s : ℝ) (L : ℕ) :
    (sdpWitnessMatrix A H ξ lam₁ lam₂ s L).PosSemidef := by
  unfold sdpWitnessMatrix
  dsimp only
  set G : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
    Matrix.of fun u w ↦ localWitnessVec A H ξ lam₁ lam₂ s L u w
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · change (G * Gᵀ)ᴴ = G * Gᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hq : star x ⬝ᵥ (G * Gᵀ) *ᵥ x = ∑ w : Fin r × Fin n, ((Gᵀ *ᵥ x) w) ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    rw [hq]
    exact Finset.sum_nonneg fun w _ ↦ sq_nonneg _

theorem sdpWitnessMatrix_diag {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ s : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hc : 2 ≤ c) (hs : s ^ 2 = 1) (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (L : ℕ) (u : Fin r × Fin n) :
    sdpWitnessMatrix A H ξ lam₁ lam₂ s L u u = 1 := by
  rw [sdpWitnessMatrix_apply]
  simpa [sq] using sum_sq_localWitnessVec hA hc hs H ξ L u

/-- Crude deterministic bound on `|treeBall r c i₀ L| ≤ (c * r + 1) ^ L`. -/
theorem card_treeBall_le (r c : ℕ) (i₀ : Fin r) (L : ℕ) :
    (treeBall r c i₀ L).card ≤ (c * r + 1) ^ L := by
  have hsphere : ∀ t : ℕ, (treeSphere r c i₀ t).card ≤ (c * r) ^ t := by
    intro t
    induction t with
    | zero => simp [treeSphere_zero]
    | succ t ih =>
        have hstep : (treeSphere r c i₀ (t + 1)).card ≤
            (treeSphere r c i₀ t).card * (c * r) := by
          have hsum : ((treeSphere r c i₀ (t + 1)).card : ℝ) =
              ∑ _u ∈ treeSphere r c i₀ (t + 1), (1 : ℝ) := by simp
          have hsum_succ := sum_treeSphere_succ (r := r) (c := c) (i₀ := i₀) t (fun _ ↦ (1 : ℝ))
          rw [hsum_succ] at hsum
          have hle : ∑ u ∈ treeSphere r c i₀ t,
              ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
                ∑ _i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType), (1 : ℝ) ≤
              ((treeSphere r c i₀ t).card : ℝ) * ((c * r : ℕ) : ℝ) := by
            calc ∑ u ∈ treeSphere r c i₀ t,
                  ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
                    ∑ _i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType), (1 : ℝ)
                ≤ ∑ _u ∈ treeSphere r c i₀ t, ((c : ℝ) * (r : ℝ)) := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  calc ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
                        ∑ _i' ∈ Finset.univ.filter (fun i' : Fin r ↦ i' ≠ u.varType), (1 : ℝ)
                      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin c ↦ u.lastGroup? ≠ some j),
                          (r : ℝ) := by
                        refine Finset.sum_le_sum fun j _ ↦ ?_
                        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
                    _ ≤ (c : ℝ) * (r : ℝ) := by
                        simp only [Finset.sum_const, nsmul_eq_mul]
                        have hcle : ((Finset.univ.filter
                            (fun j : Fin c ↦ u.lastGroup? ≠ some j)).card : ℝ) ≤ (c : ℝ) := by
                          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
                        exact mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg r)
              _ = ((treeSphere r c i₀ t).card : ℝ) * ((c * r : ℕ) : ℝ) := by
                  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
          rw [← hsum] at hle
          exact_mod_cast hle
        calc (treeSphere r c i₀ (t + 1)).card ≤ (treeSphere r c i₀ t).card * (c * r) := hstep
          _ ≤ (c * r) ^ t * (c * r) := Nat.mul_le_mul_right _ ih
          _ = (c * r) ^ (t + 1) := (pow_succ _ _).symm
  have hball_eq : (treeBall r c i₀ L).card =
      ∑ t ∈ Finset.range (L + 1), (treeSphere r c i₀ t).card := by
    have h := sum_treeBall (r := r) (c := c) (i₀ := i₀) L (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  rw [hball_eq]
  suffices ∀ m : ℕ, ∑ t ∈ Finset.range (m + 1), (treeSphere r c i₀ t).card ≤ (c * r + 1) ^ m from
    this L
  intro m
  induction m with
  | zero => simp [treeSphere_zero]
  | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := hsphere (m + 1)
      have h2 : (c * r) ^ (m + 1) ≤ (c * r + 1) ^ m * (c * r) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) m)
      have h3 : (c * r + 1) ^ m * (c * r + 1) = (c * r + 1) ^ m * (c * r) + (c * r + 1) ^ m := by
        ring
      omega

/-- Deterministic bad-column quadratic form bound: for any vertex `w`, the `w`-th column
`h_w(u) = g̃_u(w)` satisfies `|⟨h_w, A_I h_w⟩| ≤ (c * r) * (c * r + 1)^L`. -/
private theorem abs_bad_col_quad_le {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ s : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 2 ≤ c) (hs : s ^ 2 = 1)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (L : ℕ) (w : Fin r × Fin n) :
    |∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L u w *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L v w| ≤
      ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L) := by
  classical
  let h : Fin r × Fin n → ℝ := fun u ↦ localWitnessVec A H ξ lam₁ lam₂ s L u w
  have hrow_abs : ∀ u : Fin r × Fin n,
      ∑ v : Fin r × Fin n, |instanceAdjMatrix A H ξ u v| ≤ ((c * r : ℕ) : ℝ) := by
    intro u
    calc ∑ v : Fin r × Fin n, |instanceAdjMatrix A H ξ u v|
        ≤ ∑ v : Fin r × Fin n, ∑ j : Fin c,
            if H u.1 j u.2 = H v.1 j v.2 then
              |signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1|
            else 0 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [instanceAdjMatrix_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          split_ifs <;> simp
      _ = ∑ j : Fin c, ∑ v : Fin r × Fin n,
            if H u.1 j u.2 = H v.1 j v.2 then
              |signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1|
            else 0 := Finset.sum_comm
      _ ≤ ∑ _j : Fin c, (r : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Fintype.sum_prod_type]
          calc ∑ i' : Fin r, ∑ a' : Fin n,
                (if H u.1 j u.2 = H i' j a' then
                  |signedAtomWeight A ξ j (H u.1 j u.2) u.1 i'|
                else 0)
              ≤ ∑ _i' : Fin r, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i' _ ↦ ?_
                let a0 : Fin n := (H i' j).symm (H u.1 j u.2)
                rw [Finset.sum_eq_single a0]
                · simp only [a0, Equiv.apply_symm_apply, ↓reduceIte, signedAtomWeight_eq, abs_mul]
                  have h1 : |((ξ (j, H u.1 j u.2) u.1 : ℤ) : ℝ)| = 1 := by
                    rcases Int.units_eq_one_or (ξ (j, H u.1 j u.2) u.1) with hz | hz <;> simp [hz]
                  have h2 : |((ξ (j, H u.1 j u.2) i' : ℤ) : ℝ)| = 1 := by
                    rcases Int.units_eq_one_or (ξ (j, H u.1 j u.2) i') with hz | hz <;> simp [hz]
                  rw [h1, h2, one_mul, one_mul]
                  rcases isPmOneMatrix_iff.mp (hpm j) u.1 i' with h0 | h0 | h0 <;>
                    simp [h0]
                · intro a' _ hne
                  have hneH : H u.1 j u.2 ≠ H i' j a' := fun heq ↦
                    hne ((Equiv.symm_apply_eq (H i' j)).mpr heq).symm
                  simp [hneH]
                · intro ha0; exact absurd (Finset.mem_univ a0) ha0
            _ = (r : ℝ) := by simp
      _ = ((c * r : ℕ) : ℝ) := by simp [Nat.cast_mul]
  have hcol_norm : ∑ u : Fin r × Fin n, (h u) ^ 2 ≤ (((c * r + 1 : ℕ) : ℝ) ^ L) := by
    let img := (treeBall r c w.1 L).image (coverMap H w)
    have hsupp : ∑ u : Fin r × Fin n, (h u) ^ 2 = ∑ u ∈ img, (h u) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
      have hz : h u = 0 := by
        by_contra hne
        obtain ⟨t, ht, hcm⟩ :=
          exists_treeBall_coverMap_of_localWitnessVec_ne_zero A H ξ lam₁ lam₂ s L hne
        exact hu (Finset.mem_image.mpr ⟨t, ht, hcm⟩)
      rw [hz, zero_pow two_ne_zero]
    rw [hsupp]
    have hle1 : ∀ u ∈ img, (h u) ^ 2 ≤ 1 := by
      intro u _
      have htot := sum_sq_localWitnessVec hA hc hs H ξ L u
      have hsingle : (h u) ^ 2 ≤ ∑ x : Fin r × Fin n,
          (localWitnessVec A H ξ lam₁ lam₂ s L u x) ^ 2 :=
        Finset.single_le_sum (f := fun x ↦ (localWitnessVec A H ξ lam₁ lam₂ s L u x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
      linarith
    calc ∑ u ∈ img, (h u) ^ 2 ≤ ∑ _u ∈ img, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (img.card : ℝ) := by simp
      _ ≤ ((treeBall r c w.1 L).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (((c * r + 1 : ℕ) : ℝ) ^ L) := by exact_mod_cast card_treeBall_le r c w.1 L
  have hsym := instanceAdjMatrix_isSymm (fun j ↦ (hA j).isSymm) H ξ
  calc |∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n, h u * instanceAdjMatrix A H ξ u v * h v|
      ≤ ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
          |h u * instanceAdjMatrix A H ξ u v * h v| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
          |instanceAdjMatrix A H ξ u v| * (((h u) ^ 2 + (h v) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        rw [abs_mul, abs_mul]
        have ham : |h u| * |h v| ≤ ((h u) ^ 2 + (h v) ^ 2) / 2 := by
          have : 0 ≤ (|h u| - |h v|) ^ 2 := sq_nonneg _
          rw [sub_sq, sq_abs, sq_abs] at this
          linarith
        have hnn : 0 ≤ |instanceAdjMatrix A H ξ u v| := abs_nonneg _
        calc |h u| * |instanceAdjMatrix A H ξ u v| * |h v|
            = |instanceAdjMatrix A H ξ u v| * (|h u| * |h v|) := by ring
          _ ≤ |instanceAdjMatrix A H ξ u v| * (((h u) ^ 2 + (h v) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left ham hnn
    _ = ∑ u : Fin r × Fin n, (∑ v : Fin r × Fin n, |instanceAdjMatrix A H ξ u v|) * (h u) ^ 2 := by
        have hsplit : ∀ u v : Fin r × Fin n,
            |instanceAdjMatrix A H ξ u v| * (((h u) ^ 2 + (h v) ^ 2) / 2) =
              |instanceAdjMatrix A H ξ u v| * ((h u) ^ 2 / 2) +
              |instanceAdjMatrix A H ξ u v| * ((h v) ^ 2 / 2) := fun _ _ ↦ by ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap : ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
              |instanceAdjMatrix A H ξ u v| * ((h v) ^ 2 / 2) =
            ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
              |instanceAdjMatrix A H ξ u v| * ((h u) ^ 2 / 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have hvu : instanceAdjMatrix A H ξ v u = instanceAdjMatrix A H ξ u v := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym u) v
          rw [hvu]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ ∑ u : Fin r × Fin n, ((c * r : ℕ) : ℝ) * (h u) ^ 2 := by
        refine Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_right (hrow_abs u) (sq_nonneg _)
    _ = ((c * r : ℕ) : ℝ) * ∑ u : Fin r × Fin n, (h u) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_left hcol_norm (Nat.cast_nonneg _)

/-- **Deterministic Section E.3 SDP bound (repaired Theorem 48 core)**:
For any constraint lift `H`, signing `ξ`, radius `L ≥ 1`, and sign `s ∈ {-1, 1}`, letting
`V_L = (c L / (c L + c - 1)) · (λ₁ + λ₂ + s r_X)` and `bad` be the number of `(2 L + 1)`-bad
vertices in `Fin r × Fin n`, the PSD unit-diagonal matrix `M = sdpWitnessMatrix A H ξ lam₁ lam₂ s L`
satisfies
`|tr(A_I * M) - (r n) · V_L| ≤ bad · (|V_L| + (c r) (c r + 1)^L)`. -/
theorem abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ s : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (hpm : ∀ j, IsPmOneMatrix (A j))
    (hc : 2 ≤ c) (hs : s ^ 2 = 1) (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    {L : ℕ} (hL : 1 ≤ L) :
    let V : ℝ := ((c : ℝ) * (L : ℝ) / ((c : ℝ) * (L : ℝ) + ((c : ℝ) - 1))) *
      (lam₁ + lam₂ + s * rX lam₁ lam₂ c)
    let bad : Finset (Fin r × Fin n) :=
      @Finset.filter _ (IsLBad H (2 * L + 1)) (Classical.decPred _) Finset.univ
    |Matrix.trace (instanceAdjMatrix A H ξ * sdpWitnessMatrix A H ξ lam₁ lam₂ s L) -
        ((r * n : ℕ) : ℝ) * V| ≤
      (bad.card : ℝ) * (|V| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)) := by
  classical
  intro V bad
  have htr : Matrix.trace (instanceAdjMatrix A H ξ * sdpWitnessMatrix A H ξ lam₁ lam₂ s L) =
      ∑ w : Fin r × Fin n,
        ∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
          localWitnessVec A H ξ lam₁ lam₂ s L u w *
            instanceAdjMatrix A H ξ u v *
            localWitnessVec A H ξ lam₁ lam₂ s L v w := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, sdpWitnessMatrix_apply, Finset.mul_sum]
    have hswap : ∀ u : Fin r × Fin n,
        ∑ v : Fin r × Fin n, ∑ w : Fin r × Fin n,
          instanceAdjMatrix A H ξ u v *
            (localWitnessVec A H ξ lam₁ lam₂ s L v w *
              localWitnessVec A H ξ lam₁ lam₂ s L u w) =
        ∑ w : Fin r × Fin n, ∑ v : Fin r × Fin n,
          localWitnessVec A H ξ lam₁ lam₂ s L u w *
            instanceAdjMatrix A H ξ u v *
            localWitnessVec A H ξ lam₁ lam₂ s L v w := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    trans ∑ u : Fin r × Fin n, ∑ w : Fin r × Fin n, ∑ v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L u w *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L v w
    · exact Finset.sum_congr rfl fun u _ ↦ hswap u
    · rw [Finset.sum_comm]
  have hcard_rn : ((r * n : ℕ) : ℝ) * V = ∑ _w : Fin r × Fin n, V := by
    simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
  rw [htr, hcard_rn, ← Finset.sum_sub_distrib]
  have hgood_zero : ∀ w : Fin r × Fin n, ¬ IsLBad H (2 * L + 1) w →
      (∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L u w *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L v w) - V = 0 := by
    intro w hw
    have hcol : ∀ u v : Fin r × Fin n,
        localWitnessVec A H ξ lam₁ lam₂ s L u w *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L v w =
        localWitnessVec A H ξ lam₁ lam₂ s L w u *
          instanceAdjMatrix A H ξ u v *
          localWitnessVec A H ξ lam₁ lam₂ s L w v := by
      intro u v
      rw [localWitnessVec_col_eq_row_of_not_isLBad (fun j ↦ (hA j).isSymm) H ξ lam₁ lam₂ s L hw u,
        localWitnessVec_col_eq_row_of_not_isLBad (fun j ↦ (hA j).isSymm) H ξ lam₁ lam₂ s L hw v]
    simp_rw [hcol]
    have hwL1 : ¬ IsLBad H (L + 1) w := fun h ↦ hw (isLBad_mono (by omega) h)
    rw [quad_localWitnessVec_of_not_isLBad hA hc hs H ξ hL hwL1, sub_self]
  have hsplit : ∑ w : Fin r × Fin n,
        ((∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
          localWitnessVec A H ξ lam₁ lam₂ s L u w *
            instanceAdjMatrix A H ξ u v *
            localWitnessVec A H ξ lam₁ lam₂ s L v w) - V) =
      ∑ w ∈ bad,
        ((∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
          localWitnessVec A H ξ lam₁ lam₂ s L u w *
            instanceAdjMatrix A H ξ u v *
            localWitnessVec A H ξ lam₁ lam₂ s L v w) - V) := by
    refine (Finset.sum_subset (Finset.subset_univ bad) fun w _ hw ↦ ?_).symm
    have hnot : ¬ IsLBad H (2 * L + 1) w := fun h ↦
      hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    exact hgood_zero w hnot
  rw [hsplit]
  calc |∑ w ∈ bad,
          ((∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
            localWitnessVec A H ξ lam₁ lam₂ s L u w *
              instanceAdjMatrix A H ξ u v *
              localWitnessVec A H ξ lam₁ lam₂ s L v w) - V)|
      ≤ ∑ w ∈ bad,
          |(∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
            localWitnessVec A H ξ lam₁ lam₂ s L u w *
              instanceAdjMatrix A H ξ u v *
              localWitnessVec A H ξ lam₁ lam₂ s L v w) - V| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ bad, (|V| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hcol := abs_bad_col_quad_le hA hpm hc hs H ξ L w
        have htri := abs_sub
          (∑ u : Fin r × Fin n, ∑ v : Fin r × Fin n,
            localWitnessVec A H ξ lam₁ lam₂ s L u w *
              instanceAdjMatrix A H ξ u v *
              localWitnessVec A H ξ lam₁ lam₂ s L v w) V
        linarith
    _ = (bad.card : ℝ) * (|V| + ((c * r : ℕ) : ℝ) * (((c * r + 1 : ℕ) : ℝ) ^ L)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end Papers.lipics_stacs_2020_50
