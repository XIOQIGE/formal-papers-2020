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

public import Papers.arxiv_2011_13476.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line-Metric Equivalence, Log-Log Lipschitz Metrics, and Triangle Bounds (`arXiv:2011.13476`)

This module proves the deterministic metric and geometric lemmas of Sections 2 and 3 of
Statman, Rozenberg, and Feldman (*"Faster Projective Clustering Approximation of Big Data"*,
`arXiv:2011.13476`) under standard Lean axioms.

## Main results

- `Papers.arxiv_2011_13476.lemma_2app_pointwise`, `lemma_2app_cost`, `lemma_2app_opt`:
  2-approximation equivalence between squared Euclidean subspace distance `f₀` and lifted
  antipodal line distance `‖p‖² f_ℓ` (Lemma `\ref{2app}`, `main.tex:387-404`).
- `Papers.arxiv_2011_13476.lemma_leolem_rho`, `lemma_leolem_gt_one`, `lemma_leolem_le_one`:
  `r`-Log-Log Lipschitz composition of a metric produces a `(ρ, φ, ψ)`-metric
  (Lemma `\ref{leolem}`, Lemma 6 of `[statman2020k]`, `main.tex:553-565`).
- `Papers.arxiv_2011_13476.lineDist_isTwoDistance`, `lemma_2dist`: `f_ℓ` is a `2`-distance
  and hence an `8`-distance (Lemma `\ref{2dist}`, `main.tex:567-582`).
- `Papers.arxiv_2011_13476.lemma_col8`, `lemma_col8_subspaces`: point-to-set approximate
  triangle inequality for `(ρ, φ, ψ)`-metrics (Lemma `\ref{col8}`, Lemma 4 of
  `[statman2020k]`, `main.tex:652-658`).
- `Papers.arxiv_2011_13476.corollary_costeq`: specialization to `r`-Log-Log Lipschitz
  functions with `r > 1` (Corollary `\ref{costeq}`, `main.tex:660-668`).
-/

public section

namespace Papers.arxiv_2011_13476

/-! ### Lemma 6 (`\ref{2app}`): 2-Approximation between `f₀` and `‖p‖² f_ℓ` -/

/-- Exact closed form `f_ℓ(p, U) = 2 (1 - ‖U.starProjection p̂‖)` for nonzero `p` and nontrivial
subspace `U`. -/
theorem lineDistToSubspace_eq_two_mul_one_sub_norm_proj {d : ℕ} {p : Euc d} (hp : p ≠ 0)
    {U : Submodule ℝ (Euc d)} (hU : U ≠ ⊥) :
    lineDistToSubspace p U = 2 * (1 - ‖U.starProjection (unitVec p)‖) := by
  have hex : ∃ q ∈ U, q ≠ 0 := by
    by_contra h
    push Not at h
    exact hU ((Submodule.eq_bot_iff U).mpr h)
  have hinner_eq : ∀ q ∈ U, inner ℝ (unitVec p) q = inner ℝ (U.starProjection (unitVec p)) q := by
    intro q hq
    have hortho := U.starProjection_inner_eq_zero (unitVec p) q hq
    rw [inner_sub_left] at hortho
    linarith
  apply le_antisymm
  · set w := U.starProjection (unitVec p)
    by_cases hw : w = 0
    · obtain ⟨q, hqU, hq0⟩ := hex
      refine (lineDistToSubspace_le_of_mem p hqU hq0).trans_eq ?_
      rw [lineDist_eq_two_mul_one_sub_abs_inner hp hq0]
      have hq' : unitVec q ∈ U := by
        rw [unitVec_eq_inv_norm_smul]
        exact U.smul_mem _ hqU
      rw [hinner_eq (unitVec q) hq', hw, inner_zero_left, abs_zero, norm_zero]
    · refine (lineDistToSubspace_le_of_mem p
          (U.starProjection_apply_mem (unitVec p)) hw).trans_eq ?_
      rw [lineDist_eq_two_mul_one_sub_abs_inner hp hw]
      have hw' : unitVec w ∈ U := by
        rw [unitVec_eq_inv_norm_smul]
        exact U.smul_mem _ (U.starProjection_apply_mem (unitVec p))
      rw [hinner_eq (unitVec w) hw', unitVec_eq_inv_norm_smul, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hval : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp [hwn]
      rw [hval, abs_of_nonneg (norm_nonneg w)]
  · refine le_lineDistToSubspace p hex fun q hqU hq0 ↦ ?_
    rw [lineDist_eq_two_mul_one_sub_abs_inner hp hq0]
    have hq' : unitVec q ∈ U := by
      rw [unitVec_eq_inv_norm_smul]
      exact U.smul_mem _ hqU
    rw [hinner_eq (unitVec q) hq']
    have hcs : |inner ℝ (U.starProjection (unitVec p)) (unitVec q)| ≤
        ‖U.starProjection (unitVec p)‖ * ‖unitVec q‖ := abs_real_inner_le_norm _ _
    rw [norm_unitVec hq0, mul_one] at hcs
    linarith

/-- Squared distance to a subspace factored through unit normalization:
`f₀(p, U) = ‖p‖² (1 - ‖U.starProjection p̂‖²)`. -/
theorem sqDistToSubspace_eq_norm_sq_mul_one_sub_norm_proj_sq {d : ℕ} {p : Euc d} (hp : p ≠ 0)
    (U : Submodule ℝ (Euc d)) :
    sqDistToSubspace p U = ‖p‖ ^ 2 * (1 - ‖U.starProjection (unitVec p)‖ ^ 2) := by
  have hp_eq : p = ‖p‖ • unitVec p := (norm_smul_unitVec hp).symm
  conv_lhs => rw [hp_eq]
  rw [sqDistToSubspace_smul]
  have hpyth := sqDistToSubspace_pythagoras (unitVec p) U
  rw [norm_unitVec hp, one_pow] at hpyth
  congr 1
  linarith

/-- Single-subspace 2-approximation inequality:
`f₀(p, U) ≤ ‖p‖² f_ℓ(p, U) ≤ 2 f₀(p, U)` for every nontrivial subspace `U`. -/
theorem lemma_2app_subspace {d : ℕ} (p : Euc d) {U : Submodule ℝ (Euc d)} (hU : U ≠ ⊥) :
    sqDistToSubspace p U ≤ ‖p‖ ^ 2 * lineDistToSubspace p U ∧
    ‖p‖ ^ 2 * lineDistToSubspace p U ≤ 2 * sqDistToSubspace p U := by
  by_cases hp : p = 0
  · subst hp
    simp [sqDistToSubspace_zero]
  · rw [sqDistToSubspace_eq_norm_sq_mul_one_sub_norm_proj_sq hp U,
      lineDistToSubspace_eq_two_mul_one_sub_norm_proj hp hU]
    set c := ‖U.starProjection (unitVec p)‖
    have hc0 : 0 ≤ c := norm_nonneg _
    have hc1 : c ≤ 1 := by
      calc c ≤ ‖unitVec p‖ := U.norm_starProjection_apply_le (unitVec p)
        _ = 1 := norm_unitVec hp
    have h1 : 1 - c ^ 2 ≤ 2 * (1 - c) := by nlinarith
    have h2 : 2 * (1 - c) ≤ 2 * (1 - c ^ 2) := by nlinarith
    have hnp : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
    constructor
    · exact mul_le_mul_of_nonneg_left h1 hnp
    · calc ‖p‖ ^ 2 * (2 * (1 - c)) ≤ ‖p‖ ^ 2 * (2 * (1 - c ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hnp
        _ = 2 * (‖p‖ ^ 2 * (1 - c ^ 2)) := by ring

/-- **Lemma `\ref{2app}`(i)** (`main.tex:391-394`): for any `k ≥ 1`, `j ≥ 1`, and collection `S`
of `k` linear `j`-dimensional subspaces in `ℝ^d`, every `p ∈ ℝ^d` satisfies
`f₀(p, S) ≤ ‖p‖² f_ℓ(p, S) ≤ 2 f₀(p, S)`. -/
theorem lemma_2app_pointwise {d k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    {S : Finset (Submodule ℝ (Euc d))} (hScard : S.card = k)
    (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d j) (p : Euc d) :
    sqDistToSubspaces p S ≤ ‖p‖ ^ 2 * lineDistToSubspaces p S ∧
    ‖p‖ ^ 2 * lineDistToSubspaces p S ≤ 2 * sqDistToSubspaces p S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne_bot : ∀ U ∈ S, U ≠ ⊥ := by
    intro U hU hbot
    have hfr : Module.finrank ℝ U = j := mem_subspaceFamily_iff.mp (hSfam U hU)
    rw [hbot, finrank_bot] at hfr
    omega
  rw [sqDistToSubspaces_nonempty p hSne, lineDistToSubspaces_nonempty p hSne]
  constructor
  · obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' hSne (fun U ↦ lineDistToSubspace p U)
    rw [hmin]
    exact (Finset.inf'_le (fun U ↦ sqDistToSubspace p U) hU).trans
      (lemma_2app_subspace p (hne_bot U hU)).1
  · obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' hSne (fun U ↦ sqDistToSubspace p U)
    rw [hmin]
    calc ‖p‖ ^ 2 * S.inf' hSne (fun U ↦ lineDistToSubspace p U)
        ≤ ‖p‖ ^ 2 * lineDistToSubspace p U :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ hU) (sq_nonneg _)
      _ ≤ 2 * sqDistToSubspace p U := (lemma_2app_subspace p (hne_bot U hU)).2

/-- Helper version of Lemma `\ref{2app}`(i) for any nonempty `S` of `j`-dimensional subspaces
(`j ≥ 1`). -/
theorem lemma_2app_pointwise_of_nonempty {d j : ℕ} (hj : 1 ≤ j)
    {S : Finset (Submodule ℝ (Euc d))} (hSne : S.Nonempty)
    (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d j) (p : Euc d) :
    sqDistToSubspaces p S ≤ ‖p‖ ^ 2 * lineDistToSubspaces p S ∧
    ‖p‖ ^ 2 * lineDistToSubspaces p S ≤ 2 * sqDistToSubspaces p S :=
  lemma_2app_pointwise (Finset.card_pos.mpr hSne) hj rfl hSfam p

/-- **Lemma `\ref{2app}`(ii)** (`main.tex:396-398`): for any weighted finite set `(P, w)` and any
collection `S` of `k ≥ 1` linear `j`-dimensional subspaces (`j ≥ 1`),
`cost₀(P, w, S) ≤ cost_ℓ(P, w, S) ≤ 2 cost₀(P, w, S)`. -/
theorem lemma_2app_cost {d k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    {P : Finset (Euc d)} {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {S : Finset (Submodule ℝ (Euc d))} (hScard : S.card = k)
    (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d j) :
    cost0 P w S ≤ costLine P w S ∧ costLine P w S ≤ 2 * cost0 P w S := by
  rw [cost0_eq_sum, costLine_eq_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpt := (lemma_2app_pointwise hk hj hScard hSfam p).1
    calc w p * sqDistToSubspaces p S
        ≤ w p * (‖p‖ ^ 2 * lineDistToSubspaces p S) :=
          mul_le_mul_of_nonneg_left hpt (hw p hp)
      _ = w p * ‖p‖ ^ 2 * lineDistToSubspaces p S := by ring
  · refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpt := (lemma_2app_pointwise hk hj hScard hSfam p).2
    calc w p * ‖p‖ ^ 2 * lineDistToSubspaces p S
        = w p * (‖p‖ ^ 2 * lineDistToSubspaces p S) := by ring
      _ ≤ w p * (2 * sqDistToSubspaces p S) :=
          mul_le_mul_of_nonneg_left hpt (hw p hp)
      _ = 2 * (w p * sqDistToSubspaces p S) := by ring

/-- Helper version of Lemma `\ref{2app}`(ii) for any nonempty `S` of `j`-dimensional subspaces. -/
theorem lemma_2app_cost_of_nonempty {d j : ℕ} (hj : 1 ≤ j)
    {P : Finset (Euc d)} {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {S : Finset (Submodule ℝ (Euc d))} (hSne : S.Nonempty)
    (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d j) :
    cost0 P w S ≤ costLine P w S ∧ costLine P w S ≤ 2 * cost0 P w S :=
  lemma_2app_cost (Finset.card_pos.mpr hSne) hj hw rfl hSfam

/-- **Lemma `\ref{2app}`(iii)** (`main.tex:400-402`): for `d ≥ 1`, `k ≥ 1`, and nonnegative
weights `w`, `opt₀(P, w, k, 1) ≤ opt_ℓ(P, w, k) ≤ 2 opt₀(P, w, k, 1)`. -/
theorem lemma_2app_opt {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {P : Finset (Euc d)} {w : Euc d → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    opt0 P w k 1 ≤ optLine P w k ∧ optLine P w k ≤ 2 * opt0 P w k 1 := by
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Euc d ↦ v ⟨0, hd⟩) h
    simp [e0] at h0
  let S0 : Finset (Submodule ℝ (Euc d)) := {lineThrough e0}
  have hS0ne : S0.Nonempty := Finset.singleton_nonempty _
  have hS0card : S0.card ≤ k := by simp [S0, hk]
  have hS0fam : ∀ U ∈ S0, U ∈ subspaceFamily d 1 := by
    intro U hU
    simp only [S0, Finset.mem_singleton] at hU
    rw [hU]
    exact lineThrough_mem_subspaceFamily he0
  have hne : ∃ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty ∧ S.card ≤ k ∧ ∀ U ∈ S, U ∈ subspaceFamily d 1 :=
    ⟨S0, hS0ne, hS0card, hS0fam⟩
  constructor
  · refine le_optLine hne fun S hSne hScard hSfam ↦ ?_
    exact (opt0_le_cost0 hw hSne hScard hSfam).trans
      (lemma_2app_cost_of_nonempty le_rfl hw hSne hSfam).1
  · have hdiv : optLine P w k / 2 ≤ opt0 P w k 1 := by
      refine le_opt0 hne fun S hSne hScard hSfam ↦ ?_
      have h1 := optLine_le_costLine hw hSne hScard hSfam
      have h2 := (lemma_2app_cost_of_nonempty le_rfl hw hSne hSfam).2
      linarith
    linarith

/-! ### Lemma 9 (`\ref{leolem}`, Lemma 6 of `[statman2020k]`): Log-Log Lipschitz metrics -/

/-- Auxiliary convexity inequality `(1 + t)^r ≤ 2^(r - 1) (1 + t^r)` for `r ≥ 1` and `0 ≤ t`. -/
private theorem one_add_rpow_le_two_rpow_mul {r t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) :
    (1 + t) ^ r ≤ 2 ^ (r - 1) * (1 + t ^ r) := by
  have hconv := (convexOn_rpow hr).2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show t ∈ Set.Ici (0 : ℝ) by exact ht)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconv
  have hmid : (1 / 2 : ℝ) * 1 + 1 / 2 * t = (1 + t) / 2 := by ring
  rw [hmid, Real.div_rpow (by linarith) (by norm_num)] at hconv
  have h2pos : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hmul : (1 + t) ^ r ≤ 2 ^ r * ((1 / 2) * 1 + (1 / 2) * t ^ r) := by
    exact (div_le_iff₀ h2pos).mp hconv |>.trans_eq (mul_comm _ _)
  have h2split : (2 : ℝ) ^ r * (1 / 2) = 2 ^ (r - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv]
    ring
  calc (1 + t) ^ r ≤ 2 ^ r * ((1 / 2) * 1 + (1 / 2) * t ^ r) := hmul
    _ = (2 ^ r * (1 / 2)) * (1 + t ^ r) := by ring
    _ = 2 ^ (r - 1) * (1 + t ^ r) := by rw [h2split]

/-- Auxiliary Bernoulli-Young inequality `1 - (1 - u)^r ≤ ((r - 1) / ψ)^(r - 1) u^r + ψ` for
`r > 1`, `ψ > 0`, and `u ∈ [0, 1]`. -/
private theorem one_sub_rpow_le_young {r ψ u : ℝ} (hr : 1 < r) (hψ : 0 < ψ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ r ≤ ((r - 1) / ψ) ^ (r - 1) * u ^ r + ψ := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  set q := r / (r - 1)
  have hpq : r.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
    simp only [q]
    field_simp [hr0.ne', hrm1.ne']
    ring
  -- Step 1: Bernoulli `1 - r * u ≤ (1 - u) ^ r` via Young's inequality on `(1 - u)` and `1`.
  have hbern : 1 - (1 - u) ^ r ≤ r * u := by
    have hy := Real.young_inequality_of_nonneg (a := 1 - u) (b := 1) (by linarith) (by norm_num) hpq
    rw [mul_one, Real.one_rpow] at hy
    have hq_inv : (1 : ℝ) / q = (r - 1) / r := by
      simp only [q]
      field_simp [hr0.ne', hrm1.ne']
    rw [hq_inv] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hr0.le
    have hsimp : r * ((1 - u) ^ r / r + (r - 1) / r) = (1 - u) ^ r + (r - 1) := by
      field_simp [hr0.ne']
    rw [hsimp] at hmul
    linarith
  -- Step 2: `r * u ≤ φ * u^r + ψ` via Young's inequality on `A = φ^(1/r) * u` and `B = φ^(-1/r)`.
  set φ := ((r - 1) / ψ) ^ (r - 1)
  have hφ_pos : 0 < φ := Real.rpow_pos_of_pos (div_pos hrm1 hψ) (r - 1)
  set A := φ ^ (1 / r) * u
  set B := φ ^ (-(1 / r))
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_pos_of_pos hφ_pos _).le hu0
  have hB0 : 0 ≤ B := (Real.rpow_pos_of_pos hφ_pos _).le
  have hy2 := Real.young_inequality_of_nonneg hA0 hB0 hpq
  have hAB : A * B = u := by
    simp only [A, B]
    calc φ ^ (1 / r) * u * φ ^ (-(1 / r))
        = (φ ^ (1 / r) * φ ^ (-(1 / r))) * u := by ring
      _ = φ ^ ((1 / r) + (-(1 / r))) * u := by rw [← Real.rpow_add hφ_pos]
      _ = u := by simp
  have hAr : A ^ r = φ * u ^ r := by
    simp only [A]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hφ_pos _).le hu0, ← Real.rpow_mul hφ_pos.le,
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hBq : B ^ q = ψ / (r - 1) := by
    simp only [B, q]
    rw [← Real.rpow_mul hφ_pos.le]
    have hexp : -(1 / r) * (r / (r - 1)) = -(1 / (r - 1)) := by
      field_simp [hr0.ne', hrm1.ne']
    rw [hexp]
    simp only [φ]
    rw [← Real.rpow_mul (div_pos hrm1 hψ).le]
    have hexp2 : (r - 1) * -(1 / (r - 1)) = -1 := by field_simp [hrm1.ne']
    rw [hexp2, Real.rpow_neg_one, inv_div]
  rw [hAB, hAr, hBq] at hy2
  have hmul2 := mul_le_mul_of_nonneg_left hy2 hr0.le
  have hsimp2 : r * (φ * u ^ r / r + ψ / (r - 1) / q) = φ * u ^ r + ψ := by
    simp only [q]
    field_simp [hr0.ne', hrm1.ne']
  rw [hsimp2] at hmul2
  exact hbern.trans hmul2

/-- **Lemma `\ref{leolem}`(i)** (`main.tex:553-561`, Lemma 6 of `[statman2020k]`):
if `g` is `r`-Log-Log Lipschitz on `[0, ∞)` and `(α, dist)` is a pseudometric space, then
`f(p, q) = g(dist(p, q))` is a `ρ`-distance with `ρ = max (2^(r - 1)) 1`. -/
theorem lemma_leolem_rho {α : Type*} [PseudoMetricSpace α] {r : ℝ} {g : ℝ → ℝ}
    (hg : IsLogLogLipschitz r g) :
    IsRhoDistance (max (2 ^ (r - 1)) 1) (fun p q : α ↦ g (dist p q)) where
  rho_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  nonneg := fun p q ↦ hg.nonneg _ dist_nonneg
  symm := fun p q ↦ by rw [dist_comm]
  triangle := by
    intro q p p'
    have htri : dist q p' ≤ dist q p + dist p p' := dist_triangle q p p'
    have hmono : g (dist q p') ≤ g (dist q p + dist p p') := hg.mono dist_nonneg htri
    suffices hmain : ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
        g (b + c) ≤ max ((2 : ℝ) ^ (r - 1)) 1 * (g b + g c) from
      hmono.trans (hmain (dist q p) (dist p p') dist_nonneg dist_nonneg)
    intro b c hb0 hc0
    wlog hcb : c ≤ b generalizing b c
    · have hbc : b ≤ c := le_of_not_ge hcb
      have hsym := this c b hc0 hb0 hbc
      rwa [add_comm c b, add_comm (g c) (g b)] at hsym
    by_cases hc_zero : c = 0
    · rw [hc_zero, add_zero]
      have h1 : (1 : ℝ) ≤ max ((2 : ℝ) ^ (r - 1)) 1 := le_max_right _ _
      have hgb : 0 ≤ g b := hg.nonneg b hb0
      have hgc : 0 ≤ g 0 := hg.nonneg 0 le_rfl
      nlinarith
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      have hb_pos : 0 < b := lt_of_lt_of_le hc_pos hcb
      set t := c / b
      have ht0 : 0 < t := div_pos hc_pos hb_pos
      have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr hcb
      have hbc_eq : b + c = (1 + t) * b := by
        simp only [t]
        field_simp [hb_pos.ne']
      have hupper : g (b + c) ≤ (1 + t) ^ r * g b := by
        rw [hbc_eq]
        exact hg.scale hb_pos (by linarith)
      have hlower : t ^ r * g b ≤ g c := by
        by_cases ht_eq : t = 1
        · have hcb_eq : c = b := (div_eq_one_iff_eq hb_pos.ne').mp ht_eq
          rw [ht_eq, Real.one_rpow, one_mul, hcb_eq]
        · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
          have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht_lt
          have hb_eq : b = t⁻¹ * c := by
            simp only [t]
            field_simp [hb_pos.ne', hc_pos.ne']
          have hsc := hg.scale hc_pos hinv_gt
          rw [← hb_eq, Real.inv_rpow ht0.le] at hsc
          have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
          exact (le_inv_mul_iff₀ htr_pos).mp hsc
      rcases le_or_gt r 1 with hr1 | hr1
      · have hsub : (1 + t) ^ r ≤ 1 + t ^ r := by
          have := Real.rpow_add_le_add_rpow (a := (1 : ℝ)) (b := t) (by norm_num) ht0.le
            hg.r_pos.le hr1
          simpa [Real.one_rpow] using this
        have hgb : 0 ≤ g b := hg.nonneg b hb0
        have hrho : (1 : ℝ) ≤ max ((2 : ℝ) ^ (r - 1)) 1 := le_max_right _ _
        calc g (b + c) ≤ (1 + t) ^ r * g b := hupper
          _ ≤ (1 + t ^ r) * g b := mul_le_mul_of_nonneg_right hsub hgb
          _ = g b + t ^ r * g b := by ring
          _ ≤ g b + g c := by linarith
          _ ≤ max ((2 : ℝ) ^ (r - 1)) 1 * (g b + g c) := by
              nlinarith [hg.nonneg c hc0]
      · have hsub := one_add_rpow_le_two_rpow_mul hr1.le ht0.le
        have hgb : 0 ≤ g b := hg.nonneg b hb0
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
        have hrho : (2 : ℝ) ^ (r - 1) ≤ max ((2 : ℝ) ^ (r - 1)) 1 := le_max_left _ _
        calc g (b + c) ≤ (1 + t) ^ r * g b := hupper
          _ ≤ ((2 : ℝ) ^ (r - 1) * (1 + t ^ r)) * g b := mul_le_mul_of_nonneg_right hsub hgb
          _ = (2 : ℝ) ^ (r - 1) * (g b + t ^ r * g b) := by ring
          _ ≤ (2 : ℝ) ^ (r - 1) * (g b + g c) := mul_le_mul_of_nonneg_left (by linarith) h2pos
          _ ≤ max ((2 : ℝ) ^ (r - 1)) 1 * (g b + g c) :=
              mul_le_mul_of_nonneg_right hrho (add_nonneg hgb (hg.nonneg c hc0))

/-- **Lemma `\ref{leolem}`(ii)** (`main.tex:553-562`, Lemma 6 of `[statman2020k]`):
when `r > 1` and `ψ ∈ (0, r - 1)`, `f(p, q) = g(dist(p, q))` is a `(2^(r - 1), φ, ψ)`-metric
with `φ = ((r - 1) / ψ)^(r - 1)`. -/
theorem lemma_leolem_gt_one {α : Type*} [PseudoMetricSpace α] {r ψ : ℝ} {g : ℝ → ℝ}
    (hg : IsLogLogLipschitz r g) (hr : 1 < r) (hψ0 : 0 < ψ) (hψ1 : ψ < r - 1) :
    IsRhoPhiPsiMetric ((2 : ℝ) ^ (r - 1)) (((r - 1) / ψ) ^ (r - 1)) ψ
      (fun p q : α ↦ g (dist p q)) := by
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hrho_eq : max ((2 : ℝ) ^ (r - 1)) 1 = (2 : ℝ) ^ (r - 1) := max_eq_left h2ge1
  have hrho : IsRhoDistance (2 ^ (r - 1)) (fun p q : α ↦ g (dist p q)) := by
    rw [← hrho_eq]
    exact lemma_leolem_rho hg
  have hrm1 : 0 < r - 1 := by linarith
  have hφ_ge1 : 1 ≤ ((r - 1) / ψ) ^ (r - 1) :=
    Real.one_le_rpow ((one_le_div hψ0).mpr hψ1.le) hrm1.le
  refine ⟨hrho, lt_of_lt_of_le zero_lt_one hφ_ge1, hψ0.le, ?_⟩
  intro x y z
  set a := dist x z
  set b := dist y z
  set c := dist x y
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ b := dist_nonneg
  have hc0 : 0 ≤ c := dist_nonneg
  have hga : 0 ≤ g a := hg.nonneg a ha0
  have hgc : 0 ≤ g c := hg.nonneg c hc0
  by_cases hba : a ≤ b
  · have hle : g a ≤ g b := hg.mono ha0 hba
    have : 0 ≤ ((r - 1) / ψ) ^ (r - 1) * g c + ψ * g a :=
      add_nonneg (mul_nonneg (by linarith) hgc) (mul_nonneg hψ0.le hga)
    linarith
  · push Not at hba
    have ha_pos : 0 < a := lt_of_le_of_lt hb0 hba
    by_cases hca : a ≤ c
    · have hle : g a ≤ g c := hg.mono ha0 hca
      have hgb : 0 ≤ g b := hg.nonneg b hb0
      nlinarith
    · push Not at hca
      have htri : a ≤ c + b := dist_triangle x y z
      have hb_pos : 0 < b := by linarith
      have hc_pos : 0 < c := by linarith
      set u := c / a
      have hu0 : 0 < u := div_pos hc_pos ha_pos
      have hu1 : u < 1 := (div_lt_one ha_pos).mpr hca
      have hsc_c : u ^ r * g a ≤ g c := by
        have hinv_gt : 1 < u⁻¹ := (one_lt_inv₀ hu0).mpr hu1
        have ha_eq : a = u⁻¹ * c := by
          simp only [u]
          field_simp [ha_pos.ne', hc_pos.ne']
        have hsc := hg.scale hc_pos hinv_gt
        rw [← ha_eq, Real.inv_rpow hu0.le] at hsc
        exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hu0 r)).mp hsc
      have hsc_b : (1 - u) ^ r * g a ≤ g b := by
        have hbu : 1 - u ≤ b / a := by
          simp only [u]
          rw [one_sub_div ha_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
        have hba_lt : b / a < 1 := (div_lt_one ha_pos).mpr hba
        have hba_pos : 0 < b / a := div_pos hb_pos ha_pos
        have hinv_gt : 1 < (b / a)⁻¹ := (one_lt_inv₀ hba_pos).mpr hba_lt
        have ha_eq : a = (b / a)⁻¹ * b := by field_simp [ha_pos.ne', hb_pos.ne']
        have hsc := hg.scale hb_pos hinv_gt
        rw [← ha_eq, Real.inv_rpow hba_pos.le] at hsc
        have hgb_ge : (b / a) ^ r * g a ≤ g b :=
          (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hba_pos r)).mp hsc
        have hpow_le : (1 - u) ^ r ≤ (b / a) ^ r :=
          Real.rpow_le_rpow (by linarith) hbu hg.r_pos.le
        exact (mul_le_mul_of_nonneg_right hpow_le hga).trans hgb_ge
      have hyoung := one_sub_rpow_le_young hr hψ0 hu0.le hu1.le
      calc g a - g b ≤ g a - (1 - u) ^ r * g a := by linarith
        _ = (1 - (1 - u) ^ r) * g a := by ring
        _ ≤ (((r - 1) / ψ) ^ (r - 1) * u ^ r + ψ) * g a :=
            mul_le_mul_of_nonneg_right hyoung hga
        _ = ((r - 1) / ψ) ^ (r - 1) * (u ^ r * g a) + ψ * g a := by ring
        _ ≤ ((r - 1) / ψ) ^ (r - 1) * g c + ψ * g a := by
            gcongr

/-- **Lemma `\ref{leolem}`(iii)** (`main.tex:553-563`, Lemma 6 of `[statman2020k]`):
when `0 < r ≤ 1`, `f(p, q) = g(dist(p, q))` is a `(1, 1, 0)`-metric. -/
theorem lemma_leolem_le_one {α : Type*} [PseudoMetricSpace α] {r : ℝ} {g : ℝ → ℝ}
    (hg : IsLogLogLipschitz r g) (hr : r ≤ 1) :
    IsRhoPhiPsiMetric 1 1 0 (fun p q : α ↦ g (dist p q)) := by
  have h2le1 : (2 : ℝ) ^ (r - 1) ≤ (1 : ℝ) := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith)
  have hrho_eq : max ((2 : ℝ) ^ (r - 1)) 1 = 1 := max_eq_right h2le1
  have hrho : IsRhoDistance 1 (fun p q : α ↦ g (dist p q)) := by
    rw [← hrho_eq]
    exact lemma_leolem_rho hg
  refine ⟨hrho, zero_lt_one, le_rfl, ?_⟩
  intro x y z
  have htri := hrho.triangle x y z
  linarith

/-- Squared Euclidean distance `sqDist` satisfies `IsLogLogLipschitz 2 (· ^ 2)` and is therefore
a `(2, 1/ψ, ψ)`-metric for every `ψ ∈ (0, 1)`. -/
theorem sq_isLogLogLipschitz : IsLogLogLipschitz 2 (fun x : ℝ ↦ x ^ 2) where
  r_pos := by norm_num
  nonneg := fun x _ ↦ sq_nonneg x
  mono := fun _ _ hx hxy ↦ pow_le_pow_left₀ hx hxy 2
  scale := fun x Δ _ _ ↦ by
    rw [Real.rpow_two, mul_pow]

/-- Squared Euclidean distance `sqDist` is a `(2, 1 / ψ, ψ)`-metric on `ℝ^d` for every
`ψ ∈ (0, 1)`. -/
theorem sqDist_isRhoPhiPsiMetric {d : ℕ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) :
    IsRhoPhiPsiMetric 2 (1 / ψ) ψ (sqDist (d := d)) := by
  have h := lemma_leolem_gt_one (α := Euc d) sq_isLogLogLipschitz (by norm_num) hψ0 (by linarith)
  have hfun : (fun p q : Euc d ↦ dist p q ^ 2) = sqDist := by
    ext p q
    rw [sqDist_eq_norm_sub_sq, dist_eq_norm]
  rw [hfun] at h
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h

/-! ### Lemma 10 (`\ref{2dist}`): `f_ℓ` is a `2`-distance and an `8`-distance -/

/-- Antipodal spherical squared distance `f_ℓ` satisfies the `2`-distance inequality on `ℝ^d`. -/
theorem lineDist_isTwoDistance {d : ℕ} : IsRhoDistance 2 (lineDist (d := d)) where
  rho_pos := by norm_num
  nonneg := lineDist_nonneg
  symm := lineDist_symm
  triangle := by
    intro p y q
    have hquad : ∀ u v : Euc d, ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      intro u v
      have h1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        rw [norm_add_sq_real, norm_sub_sq_real]
        ring
      linarith [sq_nonneg ‖u - v‖]
    have hmin_pm : ∀ a b c : Euc d,
        min (‖a - c‖ ^ 2) (‖a + c‖ ^ 2) ≤
          2 * (min (‖a - b‖ ^ 2) (‖a + b‖ ^ 2) + min (‖b - c‖ ^ 2) (‖b + c‖ ^ 2)) := by
      intro a b c
      rcases le_total (‖a - b‖ ^ 2) (‖a + b‖ ^ 2) with hab | hab <;>
        rcases le_total (‖b - c‖ ^ 2) (‖b + c‖ ^ 2) with hbc | hbc
      · rw [min_eq_left hab, min_eq_left hbc]
        refine (min_le_left _ _).trans ?_
        have heq : a - c = (a - b) + (b - c) := by abel
        rw [heq]
        exact hquad _ _
      · rw [min_eq_left hab, min_eq_right hbc]
        refine (min_le_right _ _).trans ?_
        have heq : a + c = (a - b) + (b + c) := by abel
        rw [heq]
        exact hquad _ _
      · rw [min_eq_right hab, min_eq_left hbc]
        refine (min_le_right _ _).trans ?_
        have heq : a + c = (a + b) + (-(b - c)) := by abel
        rw [heq]
        have hstep := hquad (a + b) (-(b - c))
        rwa [norm_neg] at hstep
      · rw [min_eq_right hab, min_eq_right hbc]
        refine (min_le_left _ _).trans ?_
        have heq : a - c = (a + b) + (-(b + c)) := by abel
        rw [heq]
        have hstep := hquad (a + b) (-(b + c))
        rwa [norm_neg] at hstep
    rw [lineDist_eq_min, lineDist_eq_min, lineDist_eq_min]
    exact hmin_pm (unitVec p) (unitVec y) (unitVec q)

/-- **Lemma `\ref{2dist}`** (`main.tex:567-582`): `f_ℓ` is an `8`-distance function on `ℝ^d`. -/
theorem lemma_2dist {d : ℕ} : IsRhoDistance 8 (lineDist (d := d)) where
  rho_pos := by norm_num
  nonneg := lineDist_nonneg
  symm := lineDist_symm
  triangle := fun q p p' ↦ by
    have h2 := lineDist_isTwoDistance.triangle q p p'
    have hnn : 0 ≤ lineDist q p + lineDist p p' :=
      add_nonneg (lineDist_nonneg q p) (lineDist_nonneg p p')
    linarith

/-! ### Lemma 13 (`\ref{col8}`, Lemma 4 of `[statman2020k]`) and Corollary 14 (`\ref{costeq}`) -/

/-- One-sided point-to-set bound for `(ρ, φ, ψ)`-metrics. -/
private theorem pointSetDist_sub_le_of_metric {α : Type*} {ρ φ ψ : ℝ} {f : α → α → ℝ}
    (hf : IsRhoPhiPsiMetric ρ φ ψ f) (x y : α) (Z : Finset α) :
    pointSetDist f x Z - pointSetDist f y Z ≤
      (φ + ψ * ρ) * f x y + ψ * ρ * pointSetDist f y Z := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨z, hz, hfz⟩ := exists_mem_pointSetDist_eq f y hZ
    have hxz : pointSetDist f x Z ≤ f x z := pointSetDist_le f x hz
    have h1 := hf.approx_triangle x y z
    have h2 := hf.triangle x y z
    rw [← hfz]
    have h3 : ψ * f x z ≤ ψ * (ρ * (f x y + f y z)) :=
      mul_le_mul_of_nonneg_left h2 hf.psi_nonneg
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ, pointSetDist_empty, pointSetDist_empty, sub_self]
    exact add_nonneg
      (mul_nonneg (add_nonneg hf.phi_pos.le (mul_nonneg hf.psi_nonneg hf.rho_pos.le))
        (hf.nonneg x y))
      (mul_nonneg (mul_nonneg hf.psi_nonneg hf.rho_pos.le) zero_le_one)

/-- **Lemma `\ref{col8}`** (`main.tex:652-658`, Lemma 4 of `[statman2020k]`):
for any `(ρ, φ, ψ)`-metric `(α, f)` and finite set `Z`,
`|f(x, Z) - f(y, Z)| ≤ (φ + ψ ρ) f(x, y) + ψ ρ min {f(x, Z), f(y, Z)}`. -/
theorem lemma_col8 {α : Type*} {ρ φ ψ : ℝ} {f : α → α → ℝ}
    (hf : IsRhoPhiPsiMetric ρ φ ψ f) (x y : α) (Z : Finset α) :
    |pointSetDist f x Z - pointSetDist f y Z| ≤
      (φ + ψ * ρ) * f x y + ψ * ρ * min (pointSetDist f x Z) (pointSetDist f y Z) := by
  rcases le_total (pointSetDist f y Z) (pointSetDist f x Z) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    exact pointSetDist_sub_le_of_metric hf x y Z
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, min_eq_left h]
    simpa [hf.symm y x] using pointSetDist_sub_le_of_metric hf y x Z

/-- **Corollary `\ref{costeq}`** (`main.tex:660-668`): for `f(p, q) = g(dist(p, q))` with `g`
`r`-Log-Log Lipschitz (`r > 1`), `ψ ∈ (0, r - 1)`, and `c ∈ argmin_{c' ∈ C} f(p, c')`,
`|f(p, Q) - f(c, Q)| ≤ (((r - 1)/ψ)^(r - 1) + ψ · 2^(r - 1)) f(p, C)
  + ψ · 2^(r - 1) min {f(p, Q), f(c, Q)}`. -/
theorem corollary_costeq {α : Type*} [PseudoMetricSpace α] {r ψ : ℝ} {g : ℝ → ℝ}
    (hg : IsLogLogLipschitz r g) (hr : 1 < r) (hψ0 : 0 < ψ) (hψ1 : ψ < r - 1)
    (C Q : Finset α) (p c : α) (hc : g (dist p c) = pointSetDist (fun u v ↦ g (dist u v)) p C) :
    |pointSetDist (fun u v ↦ g (dist u v)) p Q - pointSetDist (fun u v ↦ g (dist u v)) c Q| ≤
      (((r - 1) / ψ) ^ (r - 1) + ψ * 2 ^ (r - 1)) *
          pointSetDist (fun u v ↦ g (dist u v)) p C +
        ψ * 2 ^ (r - 1) *
          min (pointSetDist (fun u v ↦ g (dist u v)) p Q)
              (pointSetDist (fun u v ↦ g (dist u v)) c Q) := by
  have hm := lemma_leolem_gt_one (α := α) hg hr hψ0 hψ1
  have hcol := lemma_col8 hm p c Q
  rwa [hc] at hcol

/-- Subspace specialization of Lemma `\ref{col8}` / Corollary `\ref{costeq}` for `f₀(p, S)` with
`r = 2` and `ψ ∈ (0, 1)`, used directly in Theorem `\ref{mainth}` (`main.tex:711-712`). -/
theorem lemma_col8_subspaces {d : ℕ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1)
    (p c : Euc d) {S : Finset (Submodule ℝ (Euc d))} (hS : S.Nonempty) :
    |sqDistToSubspaces p S - sqDistToSubspaces c S| ≤
      (1 / ψ + 2 * ψ) * sqDist p c +
        2 * ψ * min (sqDistToSubspaces p S) (sqDistToSubspaces c S) := by
  have hm := sqDist_isRhoPhiPsiMetric (d := d) hψ0 hψ1
  have hone : ∀ u v : Euc d, sqDistToSubspaces u S - sqDistToSubspaces v S ≤
      (1 / ψ + 2 * ψ) * sqDist u v + 2 * ψ * sqDistToSubspaces v S := by
    intro u v
    rw [sqDistToSubspaces_nonempty u hS, sqDistToSubspaces_nonempty v hS]
    obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun U ↦ sqDistToSubspace v U)
    rw [hmin]
    set z := U.starProjection v
    have huz : S.inf' hS (fun W ↦ sqDistToSubspace u W) ≤ sqDist u z := by
      calc S.inf' hS (fun W ↦ sqDistToSubspace u W)
          ≤ sqDistToSubspace u U := Finset.inf'_le _ hU
        _ ≤ sqDist u z := sqDistToSubspace_le_sqDist u U (U.starProjection_apply_mem v)
    have hvz : sqDistToSubspace v U = sqDist v z := sqDistToSubspace_eq_sqDist_starProjection v U
    have h1 := hm.approx_triangle u v z
    have h2 := hm.triangle u v z
    have h3 : ψ * sqDist u z ≤ ψ * (2 * (sqDist u v + sqDist v z)) :=
      mul_le_mul_of_nonneg_left h2 hψ0.le
    rw [hvz]
    linarith
  rcases le_total (sqDistToSubspaces c S) (sqDistToSubspaces p S) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    exact hone p c
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, min_eq_left h]
    simpa [sqDist_symm c p] using hone c p

end Papers.arxiv_2011_13476
