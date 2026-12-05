module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Robert J. McCann, "On the
   cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound", arXiv:2007.13871v4,
   https://arxiv.org/abs/2007.13871v4. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2007_13871.Defs

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simplex Inner-Product Bounds and Convex Position under Obtuse Angle Bounds

This module formalizes under standard Lean axioms the simplex inner-product inequality, its
regular-simplex equality characterization, and the resulting criterion for a subset of
$\mathbf{R}^d$ to form the vertex set of a convex polytope.

Given a $d$-dimensional simplex in $\mathbf{R}^d$ ($d \ge 2$) with nonzero vertices
$v_0, \dots, v_d$ whose convex hull contains the origin, the radially normalized unit vectors
$w_i = \Vert v_i \Vert^{-1} v_i$ satisfy
$$\min_{0 \le i < j \le d} \langle w_i, w_j \rangle \le -\frac{1}{d},$$
with equality if and only if $\mathrm{conv}\{w_0, \dots, w_d\}$ is a regular $d$-dimensional
simplex. Combining this inequality with Carathéodory's theorem and spherical cap covering shows
that any subset $A \subset \mathbf{R}^d$ whose triples determine angles strictly below
$\arccos(-1/d)$ is finite and coincides with the set of extreme points of the convex polytope
$\mathrm{conv}(A)$.

## Main declarations

* `Papers.arxiv_2007_13871.simplex_exists_inner_le`,
  `Papers.arxiv_2007_13871.simplex_exists_angle_ge`,
  `Papers.arxiv_2007_13871.simplex_sInf_inner_le`: pairwise inner-product, angle, and infimum
  formulations of the normalized simplex bound $\le -1/d$ (angle $\ge \arccos(-1/d)$).
* `Papers.arxiv_2007_13871.simplex_inner_ge_iff_eq`,
  `Papers.arxiv_2007_13871.simplex_inner_eq_iff_regular`,
  `Papers.arxiv_2007_13871.simplex_sInf_inner_eq_iff_regular`: characterizations of equality by
  constant off-diagonal inner product $-1/d$ and regularity of $\mathrm{conv}\{w_0, \dots, w_d\}$.
* `Papers.arxiv_2007_13871.finite_of_angle_le_lt_pi`: any subset $A \subset \mathbf{R}^d$ whose
  triples determine angles uniformly bounded by $\theta < \pi$ is finite.
* `Papers.arxiv_2007_13871.convexIndependent_of_angle_lt_arccos`,
  `Papers.arxiv_2007_13871.extremePoints_convexHull_eq_of_angle_lt_arccos`,
  `Papers.arxiv_2007_13871.finite_of_angle_lt_arccos`: convex independence, extreme-point
  equality $\mathrm{ext}(\mathrm{conv}(A)) = A$, and finiteness under strict angle bound
  $\arccos(-1/d)$.
* `Papers.arxiv_2007_13871.isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos`,
  `Papers.arxiv_2007_13871.isPolytope_convexHull_and_extremePoints_eq_of_inner_gt_neg_one_div`,
  `Papers.arxiv_2007_13871.isPolytope_convexHull_and_extremePoints_eq_of_angleBound_lt_theta`:
  every subset $A \subset \mathbf{R}^d$ ($d \ge 2$) with pairwise angles strictly below
  $\arccos(-1/d)$ (equivalently `angleBound A < theta d`) is finite and forms the vertex set of
  the convex polytope $\mathrm{conv}(A)$.
* `Papers.arxiv_2007_13871.planarRegularSimplex_sInf_inner_eq_and_angle_lt`: concrete $d = 2$
  equilateral simplex witness inhabiting all hypotheses of both main results and attaining equality.

## Source correspondence

* Section 2, Proposition 2.1 and Equation (2.1):
  `simplex_exists_inner_le`, `simplex_exists_angle_ge`, `simplex_sInf_inner_le`,
  `simplex_inner_ge_iff_eq`, `simplex_inner_eq_iff_regular`, `simplex_sInf_inner_eq_iff_regular`.
* Section 2, Corollary 2.2:
  `finite_of_angle_le_lt_pi`, `convexIndependent_of_angle_lt_arccos`,
  `extremePoints_convexHull_eq_of_angle_lt_arccos`, `finite_of_angle_lt_arccos`,
  `isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos`,
  `isPolytope_convexHull_and_extremePoints_eq_of_inner_gt_neg_one_div`,
  `isPolytope_convexHull_and_extremePoints_eq_of_angleBound_lt_theta`.
-/

public section

namespace Papers.arxiv_2007_13871

open scoped RealInnerProductSpace

/-! ### Convex combinations of radially normalized vectors -/

private lemma exists_convex_weights_of_mem_convexHull_range
    {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} {v : Fin m → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • v i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨s, w, hw_nonneg, hw_sum, hw_comb⟩
  refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hi; exacts [hw_nonneg i hi, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw_sum
  · have hcomb : s.affineCombination ℝ v w = ∑ i ∈ s, w i • v i := by
      rw [affineCombination_eq_centerMass hw_sum, Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    simpa [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, hcomb] using hw_comb

private lemma zero_mem_convexHull_range_normalize
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {v : Fin m → E}
    (hv₀ : ∀ i, v i ≠ 0) (h0 : (0 : E) ∈ convexHull ℝ (Set.range v)) :
    (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ ‖v i‖⁻¹ • v i) := by
  rcases exists_convex_weights_of_mem_convexHull_range h0 with ⟨c, hc_nonneg, hc_sum, hc_comb⟩
  have hnorm_pos : ∀ i, 0 < ‖v i‖ := fun i ↦ norm_pos_iff.2 (hv₀ i)
  let Z : ℝ := ∑ i, c i * ‖v i‖
  have hZ_pos : 0 < Z := by
    by_contra hle; push Not at hle
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ c i * ‖v i‖ :=
      fun i _ ↦ mul_nonneg (hc_nonneg i) (hnorm_pos i).le
    have hZ_zero : ∑ i, c i * ‖v i‖ = 0 := le_antisymm hle (Finset.sum_nonneg hterm)
    have hc_zero : ∀ i, c i = 0 := fun i ↦ (mul_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg hterm).1 hZ_zero i (Finset.mem_univ i))).resolve_right
      (hnorm_pos i).ne'
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hc_zero i]
  refine mem_convexHull_of_exists_fintype (fun i ↦ c i * ‖v i‖ / Z) (fun i ↦ ‖v i‖⁻¹ • v i)
    (fun i ↦ div_nonneg (mul_nonneg (hc_nonneg i) (hnorm_pos i).le) hZ_pos.le)
    (by rw [← Finset.sum_div, div_self hZ_pos.ne']) (fun i ↦ Set.mem_range_self i) ?_
  have hterm : ∀ i, (c i * ‖v i‖ / Z) • (‖v i‖⁻¹ • v i) = Z⁻¹ • (c i • v i) := fun i ↦ by
    rw [smul_smul, smul_smul]; congr 1; field_simp [(hnorm_pos i).ne']
  simp_rw [hterm, ← Finset.smul_sum, hc_comb, smul_zero]

/-! ### Core algebraic inner-product estimate on positive support -/

private lemma exists_pos_support_of_zero_mem_convexHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {w : Fin m → E}
    (hw : ∀ i, ‖w i‖ = 1) (h0 : (0 : E) ∈ convexHull ℝ (Set.range w)) :
    ∃ (S : Finset (Fin m)) (a : Fin m → ℝ),
      2 ≤ S.card ∧ (∀ i ∈ S, 0 < a i) ∧ ∑ i ∈ S, a i = 1 ∧ ∑ i ∈ S, a i • w i = 0 := by
  classical
  rcases exists_convex_weights_of_mem_convexHull_range h0 with ⟨a, ha_nonneg, ha_sum, ha_comb⟩
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < a i
  have hS_zero : ∀ i, i ∉ S → a i = 0 := fun i hiS ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
    exact le_antisymm hiS (ha_nonneg i)
  have hS_sum : ∑ i ∈ S, a i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ hS_zero i hiS).trans ha_sum
  have hS_comb : ∑ i ∈ S, a i • w i = 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ by
      rw [hS_zero i hiS, zero_smul]).trans ha_comb
  have hS_card : 2 ≤ S.card := by
    by_contra hlt; interval_cases hcard : S.card
    · rw [Finset.card_eq_zero.1 hcard, Finset.sum_empty] at hS_sum; norm_num at hS_sum
    · rcases Finset.card_eq_one.1 hcard with ⟨i₀, hi₀_eq⟩
      rw [hi₀_eq, Finset.sum_singleton] at hS_sum hS_comb; rw [hS_sum, one_smul] at hS_comb
      linarith [hw i₀, show ‖w i₀‖ = 0 by simp [hS_comb]]
  exact ⟨S, a, hS_card, fun i hi ↦ (Finset.mem_filter.1 hi).2, hS_sum, hS_comb⟩

private lemma exists_min_max_inner_bound_of_pos_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {w : Fin m → E}
    (hw : ∀ i, ‖w i‖ = 1) {S : Finset (Fin m)} {a : Fin m → ℝ} (ha_pos : ∀ i ∈ S, 0 < a i)
    (ha_comb : ∑ i ∈ S, a i • w i = 0) (hS_card : 2 ≤ S.card) :
    ∃ i₀ ∈ S, ∃ i₁ ∈ S, i₀ ≠ i₁ ∧
      (∀ i ∈ S, a i₀ ≤ a i) ∧ (∀ i ∈ S.erase i₀, a i ≤ a i₁) ∧
      ((∀ i ∈ (S.erase i₀).erase i₁,
          -(1 : ℝ) / ((S.card - 1 : ℕ) : ℝ) ≤ ⟪w i, w i₁⟫) →
        ⟪w i₀, w i₁⟫ ≤ -(a i₁ / a i₀) / ((S.card - 1 : ℕ) : ℝ)) := by
  classical
  rcases S.exists_min_image a (Finset.card_pos.1 (by omega)) with ⟨i₀, hi₀S, hi₀_min⟩
  have hSe_card : 1 ≤ (S.erase i₀).card := by rw [Finset.card_erase_of_mem hi₀S]; omega
  rcases (S.erase i₀).exists_max_image a (Finset.card_pos.1 hSe_card) with ⟨i₁, hi₁Se, hi₁_max⟩
  have hi₁S : i₁ ∈ S := Finset.mem_of_mem_erase hi₁Se
  have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.1 hi₁Se).1
  refine ⟨i₀, hi₀S, i₁, hi₁S, hi₁_ne.symm, hi₀_min, hi₁_max, fun hT ↦ ?_⟩
  let k : ℕ := S.card - 1
  let T : Finset (Fin m) := (S.erase i₀).erase i₁
  have hai₀_pos : 0 < a i₀ := ha_pos i₀ hi₀S
  let b : Fin m → ℝ := fun i ↦ a i / a i₀
  have hb_nonneg : ∀ i ∈ T, 0 ≤ b i := fun i hiT ↦
    div_nonneg (ha_pos i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hiT))).le hai₀_pos.le
  have hb_le : ∀ i ∈ T, b i ≤ b i₁ := fun i hiT ↦
    div_le_div_of_nonneg_right (hi₁_max i (Finset.mem_of_mem_erase hiT)) hai₀_pos.le
  have hw₀_eq : w i₀ = -(b i₁ • w i₁ + ∑ i ∈ T, b i • w i) := by
    have hsplit1 : a i₀ • w i₀ + ∑ i ∈ S.erase i₀, a i • w i = 0 :=
      (Finset.add_sum_erase S (fun i ↦ a i • w i) hi₀S).trans ha_comb
    have hsplit2 : ∑ i ∈ S.erase i₀, a i • w i = a i₁ • w i₁ + ∑ i ∈ T, a i • w i :=
      (Finset.add_sum_erase _ _ hi₁Se).symm
    have hdiv : (a i₀)⁻¹ • (a i₀ • w i₀ + (a i₁ • w i₁ + ∑ i ∈ T, a i • w i)) = 0 := by
      rw [← hsplit2, hsplit1, smul_zero]
    rw [smul_add, smul_add, inv_smul_smul₀ hai₀_pos.ne', smul_smul, Finset.smul_sum] at hdiv
    have hdiv' : w i₀ + (b i₁ • w i₁ + ∑ i ∈ T, b i • w i) = 0 := by
      convert hdiv using 3
      · simp [b, div_eq_inv_mul]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [b, smul_smul, div_eq_inv_mul]
    exact eq_neg_of_add_eq_zero_left hdiv'
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hT_card : (T.card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi₁Se, Finset.card_erase_of_mem hi₀S, Nat.cast_sub hk1,
      Nat.cast_one]
  have hnorm₁ : ⟪w i₁, w i₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw i₁, one_pow]
  calc
    ⟪w i₀, w i₁⟫ = -b i₁ + ∑ i ∈ T, b i * (-⟪w i, w i₁⟫) := by
          rw [hw₀_eq, inner_neg_left, inner_add_left, real_inner_smul_left, hnorm₁, mul_one,
            sum_inner, neg_add_rev, add_comm, ← Finset.sum_neg_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_neg]
    _ ≤ -b i₁ + ∑ _ ∈ T, b i₁ * (1 / (k : ℝ)) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i hiT ↦ ?_)
          have hTi : -(1 / (k : ℝ)) ≤ ⟪w i, w i₁⟫ := by simpa [neg_div] using hT i hiT
          exact (mul_le_mul_of_nonneg_left (by linarith) (hb_nonneg i hiT)).trans
            (mul_le_mul_of_nonneg_right (hb_le i hiT) (by positivity))
    _ = -b i₁ + (T.card : ℝ) * (b i₁ * (1 / (k : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = -(a i₁ / a i₀) / (k : ℝ) := by dsimp [b]; rw [hT_card]; field_simp; ring

private lemma exists_ne_inner_le_of_pos_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {w : Fin m → E}
    (hw : ∀ i, ‖w i‖ = 1) {S : Finset (Fin m)} {a : Fin m → ℝ} (ha_pos : ∀ i ∈ S, 0 < a i)
    (ha_comb : ∑ i ∈ S, a i • w i = 0) (hS_card : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ⟪w i, w j⟫ ≤ -(1 : ℝ) / ((S.card - 1 : ℕ) : ℝ) := by
  classical
  rcases exists_min_max_inner_bound_of_pos_support hw ha_pos ha_comb hS_card with
    ⟨i₀, hi₀S, i₁, hi₁S, hne, hi₀_min, -, hbound⟩
  by_cases hT : ∃ i ∈ (S.erase i₀).erase i₁, ⟪w i, w i₁⟫ < -(1 : ℝ) / ((S.card - 1 : ℕ) : ℝ)
  · rcases hT with ⟨i, hiT, hlt⟩
    exact ⟨i, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hiT), i₁, hi₁S,
      (Finset.mem_erase.1 hiT).1, hlt.le⟩
  · push Not at hT
    have hk_pos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ S.card - 1 by omega)
    have hb₁_ge : 1 ≤ a i₁ / a i₀ := (one_le_div (ha_pos i₀ hi₀S)).2 (hi₀_min i₁ hi₁S)
    refine ⟨i₀, hi₀S, i₁, hi₁S, hne, (hbound hT).trans ?_⟩
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hb₁_ge hk_pos.le

private lemma exists_lt_inner_le_of_zero_mem_convexHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {w : Fin (k + 1) → E}
    (hw : ∀ i, ‖w i‖ = 1) (h0 : (0 : E) ∈ convexHull ℝ (Set.range w)) :
    ∃ i j : Fin (k + 1), i < j ∧ ⟪w i, w j⟫ ≤ -(1 : ℝ) / (k : ℝ) := by
  rcases exists_pos_support_of_zero_mem_convexHull hw h0 with ⟨S, a, hS_card, ha_pos, -, hS_comb⟩
  rcases exists_ne_inner_le_of_pos_support hw ha_pos hS_comb hS_card with ⟨i, _, j, _, hij, hle⟩
  have hsub_le : ((S.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le_of_le_add ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _))
  have hsub_pos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ S.card - 1 by omega)
  have hbound : -(1 : ℝ) / ((S.card - 1 : ℕ) : ℝ) ≤ -(1 : ℝ) / (k : ℝ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le hsub_pos hsub_le
  rcases hij.lt_or_gt with hlt | hgt
  · exact ⟨i, j, hlt, hle.trans hbound⟩
  · exact ⟨j, i, hgt, (real_inner_comm (w i) (w j)).symm ▸ hle.trans hbound⟩

/-! ### Equality characterization and regular simplex structure -/

private lemma inner_eq_neg_one_div_of_inner_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 1 ≤ k)
    {w : Fin (k + 1) → E} (hw : ∀ i, ‖w i‖ = 1) (h0 : (0 : E) ∈ convexHull ℝ (Set.range w))
    (hge : ∀ i j : Fin (k + 1), i < j → -(1 : ℝ) / (k : ℝ) ≤ ⟪w i, w j⟫) :
    ∀ i j : Fin (k + 1), i ≠ j → ⟪w i, w j⟫ = -(1 : ℝ) / (k : ℝ) := by
  classical
  have hge_ne : ∀ i j : Fin (k + 1), i ≠ j → -(1 : ℝ) / (k : ℝ) ≤ ⟪w i, w j⟫ := fun i j hij ↦ by
    rcases hij.lt_or_gt with hlt | hgt
    · exact hge i j hlt
    · rw [real_inner_comm]; exact hge j i hgt
  rcases exists_pos_support_of_zero_mem_convexHull hw h0 with
    ⟨S, a, hS_card2, ha_posS, -, hS_comb⟩
  have hS_full : S.card = k + 1 := by
    by_contra hne
    have hlt_card : S.card < k + 1 :=
      lt_of_le_of_ne ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (k + 1))) hne
    rcases exists_ne_inner_le_of_pos_support hw ha_posS hS_comb hS_card2 with ⟨i, _, j, _, hij, hle⟩
    have hsub_pos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ S.card - 1 by omega)
    have hsub_lt : ((S.card - 1 : ℕ) : ℝ) < (k : ℝ) := by
      exact_mod_cast (show S.card - 1 < k by omega)
    have hstrict : -(1 : ℝ) / ((S.card - 1 : ℕ) : ℝ) < -(1 : ℝ) / (k : ℝ) := by
      rw [neg_div, neg_div, neg_lt_neg_iff]; exact one_div_lt_one_div_of_lt hsub_pos hsub_lt
    linarith [hge_ne i j hij]
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_of_card S (hS_full.trans (Fintype.card_fin (k + 1)).symm)
  subst hS_univ
  rcases exists_min_max_inner_bound_of_pos_support hw ha_posS hS_comb hS_card2 with
    ⟨i₀, hi₀S, i₁, hi₁S, hne, hi₀_min, hi₁_max, hbound⟩
  have hk_eq : ((Finset.univ : Finset (Fin (k + 1))).card - 1 : ℕ) = k := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hai₀_pos : 0 < a i₀ := ha_posS i₀ hi₀S
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hchain : -(1 : ℝ) / (k : ℝ) ≤ -(a i₁ / a i₀) / (k : ℝ) :=
    (hge_ne i₀ i₁ hne).trans (by
      simpa [hk_eq] using hbound fun i hiT ↦ by
        rw [hk_eq]; exact hge_ne i i₁ (Finset.mem_erase.1 hiT).1)
  have ha_eq : ∀ i : Fin (k + 1), a i = a i₀ := by
    have hpos_div : (a i₁ / a i₀) / (k : ℝ) ≤ 1 / (k : ℝ) := by
      rwa [neg_div, neg_div, neg_le_neg_iff] at hchain
    have hb₁_le : a i₁ / a i₀ ≤ 1 := (div_le_div_iff_of_pos_right hk_pos).1 hpos_div
    have hb₁_ge : 1 ≤ a i₁ / a i₀ := (one_le_div hai₀_pos).2 (hi₀_min i₁ hi₁S)
    have hai₁ : a i₁ = a i₀ := (div_eq_one_iff_eq hai₀_pos.ne').1 (le_antisymm hb₁_le hb₁_ge)
    intro i
    by_cases hi : i = i₀
    · rw [hi]
    · linarith [hi₀_min i (Finset.mem_univ i),
        hi₁_max i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]
  have hsum_w : ∑ l : Fin (k + 1), w l = 0 := by
    have : a i₀ • ∑ l : Fin (k + 1), w l = 0 := by rw [Finset.smul_sum]; simpa [ha_eq] using hS_comb
    exact (smul_eq_zero.1 this).resolve_left hai₀_pos.ne'
  intro i j hij
  have hsum_diff : ∑ l ∈ Finset.univ.erase i, (⟪w i, w l⟫ - (-(1 : ℝ) / (k : ℝ))) = 0 := by
    have h0_inner : ⟪w i, ∑ l : Fin (k + 1), w l⟫ = 0 := by rw [hsum_w, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, hw i, one_pow] at h0_inner
    have herase_card : ((Finset.univ.erase i).card : ℝ) = (k : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.add_sub_cancel k 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, herase_card]
    have hmul : (k : ℝ) * (-(1 : ℝ) / (k : ℝ)) = -1 := by field_simp
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦
    sub_nonneg.2 (hge_ne i l (Finset.mem_erase.1 hl).1.symm)).1 hsum_diff
    j (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  linarith

private lemma norm_sq_sum_of_unit_inner_eq_neg_one_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {w : Fin (d + 1) → E}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_inner : ∀ i j : Fin (d + 1), i ≠ j → ⟪w i, w j⟫ = -(1 : ℝ) / (d : ℝ))
    (c : Fin (d + 1) → ℝ) :
    ‖∑ i, c i • w i‖ ^ 2 =
      (1 + 1 / (d : ℝ)) * (∑ i, c i ^ 2) - (1 / (d : ℝ)) * (∑ i, c i) ^ 2 := by
  have hcell : ∀ i j : Fin (d + 1),
      ⟪w i, w j⟫ = (if i = j then (1 + 1 / (d : ℝ)) else 0) - 1 / (d : ℝ) := fun i j ↦ by
    split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, hw_norm i, one_pow]; ring
    · rw [hw_inner i j hij]; ring
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hcell]
  have h1 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      c i * (c j * ((if i = j then (1 + 1 / (d : ℝ)) else 0) - 1 / (d : ℝ))) =
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i = j then c i * c j * (1 + 1 / (d : ℝ)) else 0) -
      (1 / (d : ℝ)) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), c i * c j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]; ring
  · congr 1
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_eq_zero_and_affineIndependent_of_unit_inner_eq_neg_one_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (hd : 1 ≤ d)
    {w : Fin (d + 1) → E} (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_inner : ∀ i j : Fin (d + 1), i ≠ j → ⟪w i, w j⟫ = -(1 : ℝ) / (d : ℝ)) :
    (∑ i, w i = 0) ∧ AffineIndependent ℝ w := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum_zero : ∑ i, w i = 0 := by
    have hsq := norm_sq_sum_of_unit_inner_eq_neg_one_div hw_norm hw_inner (fun _ ↦ 1)
    simp only [one_smul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsq
    push_cast at hsq
    have hrhs : (1 + 1 / (d : ℝ)) * ((d : ℝ) + 1) - 1 / (d : ℝ) * ((d : ℝ) + 1) ^ 2 = 0 := by
      field_simp; ring
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hrhs ▸ hsq))
  refine ⟨hsum_zero, affineIndependent_iff.2 fun s c hc_sum hc_comb ↦ ?_⟩
  classical
  let c' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ s then c i else 0
  have hc'_sum : ∑ i, c' i = 0 := by simpa [c', Finset.sum_ite_mem, Finset.univ_inter] using hc_sum
  have hc'_comb : ∑ i, c' i • w i = 0 := by
    simpa [c', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hc_comb
  have hsq := norm_sq_sum_of_unit_inner_eq_neg_one_div hw_norm hw_inner c'
  rw [hc'_comb, norm_zero, hc'_sum, zero_pow two_ne_zero, mul_zero, sub_zero] at hsq
  have hsum_sq : ∑ i, c' i ^ 2 = 0 :=
    (mul_eq_zero.1 hsq.symm).resolve_left (by positivity : (0 : ℝ) < 1 + 1 / d).ne'
  intro i hi
  simpa [c', hi] using sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ sq_nonneg (c' j)).1 hsum_sq i (Finset.mem_univ i))

private lemma linearIndependent_castSucc_of_unit_inner_eq_neg_one_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (hd : 1 ≤ d)
    {w : Fin (d + 1) → E} (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_inner : ∀ i j : Fin (d + 1), i ≠ j → ⟪w i, w j⟫ = -(1 : ℝ) / (d : ℝ)) :
    LinearIndependent ℝ (fun k : Fin d ↦ w k.castSucc) := by
  rcases sum_eq_zero_and_affineIndependent_of_unit_inner_eq_neg_one_div hd hw_norm hw_inner with
    ⟨hsum_w, haff⟩
  rw [Fintype.linearIndependent_iff]; intro c' hc'
  let f0 : Fin (d + 1) → ℝ := Fin.lastCases (0 : ℝ) c'
  let μ : ℝ := -(∑ k : Fin d, c' k) / ((d : ℝ) + 1)
  let c : Fin (d + 1) → ℝ := fun i ↦ f0 i + μ
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc_sum : ∑ i : Fin (d + 1), c i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [c, f0, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    dsimp [μ]; field_simp; ring
  have hc_comb : ∑ i : Fin (d + 1), c i • w i = 0 := by
    have hsplit : ∑ i : Fin (d + 1), c i • w i =
        (∑ i : Fin (d + 1), f0 i • w i) + μ • ∑ i : Fin (d + 1), w i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ add_smul (f0 i) μ (w i)
    rw [hsplit, hsum_w, smul_zero, add_zero, Fin.sum_univ_castSucc]
    simp [f0, Fin.lastCases_castSucc, Fin.lastCases_last, hc']
  have hc_zero := haff.eq_zero_of_sum_eq_zero (s := Finset.univ) hc_sum hc_comb
  have hμ_zero : μ = 0 := by
    simpa [c, f0, Fin.lastCases_last] using hc_zero (Fin.last d) (Finset.mem_univ _)
  exact fun k ↦ by
    simpa [c, f0, Fin.lastCases_castSucc, hμ_zero] using hc_zero k.castSucc (Finset.mem_univ _)

private lemma regular_simplex_of_unit_inner_eq_neg_one_div
    {d : ℕ} (hd : 1 ≤ d) {w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_inner : ∀ i j : Fin (d + 1), i ≠ j → ⟪w i, w j⟫ = -(1 : ℝ) / (d : ℝ)) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d, s.points = w ∧ s.Regular := by
  rcases sum_eq_zero_and_affineIndependent_of_unit_inner_eq_neg_one_div hd hw_norm hw_inner with
    ⟨hsum_w, haff⟩
  refine ⟨⟨w, haff⟩, rfl, fun σ ↦ ?_⟩
  let w' : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := w ∘ σ
  have hli := linearIndependent_castSucc_of_unit_inner_eq_neg_one_div hd hw_norm hw_inner
  have hli' := linearIndependent_castSucc_of_unit_inner_eq_neg_one_div hd (fun i ↦ hw_norm (σ i))
    (fun i j hij ↦ hw_inner (σ i) (σ j) (σ.injective.ne hij))
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank' (fun k : Fin d ↦ w k.castSucc) hli hcard
  let B' := basisOfLinearIndependentOfCardEqFinrank' (fun k : Fin d ↦ w' k.castSucc) hli' hcard
  have hB : ∀ k : Fin d, B k = w k.castSucc := fun k ↦ by simp [B]
  have hB' : ∀ k : Fin d, B' k = w (σ k.castSucc) := fun k ↦ by simp [B', w']
  let f : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := B.equiv B' (Equiv.refl (Fin d))
  have hf_basis : ∀ k : Fin d, f (w k.castSucc) = w (σ k.castSucc) := fun k ↦ by
    rw [← hB k, ← hB' k]; simp [f]
  have hf_inner : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪f x, f y⟫ = ⟪x, y⟫ := fun x y ↦ by
    conv_rhs => rw [← B.sum_repr x, ← B.sum_repr y]
    conv_lhs => rw [← B.sum_repr x, ← B.sum_repr y, map_sum, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2; rw [hB k, hB l, hf_basis k, hf_basis l]
    by_cases hkl : k = l
    · subst hkl; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm, hw_norm]
    · have hcast : k.castSucc ≠ l.castSucc := (Fin.castSucc_injective d).ne hkl
      rw [hw_inner _ _ (σ.injective.ne hcast), hw_inner _ _ hcast]
  refine ⟨(f.isometryOfInner hf_inner).toIsometryEquiv, funext fun i ↦ ?_⟩
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toIsometryEquiv,
    LinearEquiv.coe_isometryOfInner]
  refine Fin.lastCases ?_ (fun k ↦ (hf_basis k).symm) i
  have hw_last : w (Fin.last d) = -∑ k : Fin d, w k.castSucc := by
    rw [Fin.sum_univ_castSucc, add_comm] at hsum_w; exact eq_neg_of_add_eq_zero_left hsum_w
  have hw'_last : w (σ (Fin.last d)) = -∑ k : Fin d, w (σ k.castSucc) := by
    have hsum_w' : ∑ j : Fin (d + 1), w (σ j) = 0 := (Equiv.sum_comp σ w).trans hsum_w
    rw [Fin.sum_univ_castSucc, add_comm] at hsum_w'; exact eq_neg_of_add_eq_zero_left hsum_w'
  rw [hw_last, hw'_last, map_neg, map_sum]; simp_rw [hf_basis]

private lemma inner_eq_neg_one_div_of_equilateral_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (hd : 1 ≤ d)
    {s : Affine.Simplex ℝ E d} (hs_eq : s.Equilateral) (hw_norm : ∀ i, ‖s.points i‖ = 1)
    (h0 : (0 : E) ∈ convexHull ℝ (Set.range s.points)) :
    ∀ i j : Fin (d + 1), i ≠ j → ⟪s.points i, s.points j⟫ = -(1 : ℝ) / (d : ℝ) := by
  rcases hs_eq with ⟨r, hr⟩
  let c : ℝ := 1 - r ^ 2 / 2
  have hinner_c : ∀ i j : Fin (d + 1), i ≠ j → ⟪s.points i, s.points j⟫ = c := fun i j hij ↦ by
    have hdist : ‖s.points i - s.points j‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hr i j hij]
    rw [norm_sub_sq_real, hw_norm i, hw_norm j] at hdist; dsimp [c]; linarith
  rcases exists_convex_weights_of_mem_convexHull_range h0 with ⟨a, -, ha_sum, ha_comb⟩
  have hrow : ∀ i : Fin (d + 1),
      ∑ k : Fin (d + 1), ⟪s.points k, s.points i⟫ = 1 + (d : ℝ) * c := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hw_norm i,
      one_pow]
    congr 1
    rw [Finset.sum_congr rfl (fun k hk ↦ hinner_c k i (Finset.mem_erase.1 hk).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  have htotal : 1 + (d : ℝ) * c = 0 := by
    have h0_sum : ∑ k : Fin (d + 1), ⟪s.points k, ∑ i : Fin (d + 1), a i • s.points i⟫ = 0 := by
      simp [ha_comb]
    simp_rw [inner_sum, real_inner_smul_right] at h0_sum; rw [Finset.sum_comm] at h0_sum
    have hrewrite : (∑ i : Fin (d + 1), ∑ k : Fin (d + 1), a i * ⟪s.points k, s.points i⟫) =
        (∑ i : Fin (d + 1), a i) * (1 + (d : ℝ) * c) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hrow i]
    rwa [hrewrite, ha_sum, one_mul] at h0_sum
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc_val : c = -(1 : ℝ) / (d : ℝ) := by field_simp; linarith
  exact fun i j hij ↦ (hinner_c i j hij).trans hc_val

private lemma range_subset_extremePoints_convexHull_simplex
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} (s : Affine.Simplex ℝ E d) :
    Set.range s.points ⊆ (convexHull ℝ (Set.range s.points)).extremePoints ℝ := by
  rintro _ ⟨i, rfl⟩
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases exists_convex_weights_of_mem_convexHull_range hx₁ with ⟨c₁, hc₁_nonneg, hc₁_sum, hx₁_eq⟩
  rcases exists_convex_weights_of_mem_convexHull_range hx₂ with ⟨c₂, hc₂_nonneg, hc₂_sum, hx₂_eq⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hab_eq⟩
  classical
  let δ : Fin (d + 1) → ℝ := fun j ↦ if j = i then 1 else 0
  have hcomb_eq : ∑ j : Fin (d + 1), (a * c₁ j + b * c₂ j) • s.points j =
      ∑ j : Fin (d + 1), δ j • s.points j := by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [hx₁_eq, hx₂_eq, hab_eq]; simp [δ, ite_smul]
  have hsum_eq : ∑ j : Fin (d + 1), (a * c₁ j + b * c₂ j) = ∑ j : Fin (d + 1), δ j := by
    simp [δ, Finset.sum_add_distrib, ← Finset.mul_sum, hc₁_sum, hc₂_sum, hab]
  have hcoord := s.independent.eq_of_sum_eq_sum (s := Finset.univ) hsum_eq hcomb_eq
  have hc₁_zero : ∀ j ≠ i, c₁ j = 0 := fun j hji ↦ by
    have hj := hcoord j (Finset.mem_univ j); simp only [δ, hji, ↓reduceIte] at hj
    exact (mul_eq_zero.1 (by
      linarith [mul_nonneg ha.le (hc₁_nonneg j), mul_nonneg hb.le (hc₂_nonneg j)] :
      a * c₁ j = 0)).resolve_left ha.ne'
  have hc₁_i : c₁ i = 1 := by
    rw [← hc₁_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0_er : ∑ j ∈ Finset.univ.erase i, c₁ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hc₁_zero j (Finset.mem_erase.1 hj).1
    linarith
  have h0_vec : ∑ j ∈ Finset.univ.erase i, c₁ j • s.points j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hc₁_zero j (Finset.mem_erase.1 hj).1, zero_smul]
  rw [← hx₁_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc₁_i, one_smul, h0_vec, add_zero]

/-! ### Simplex inner-product bound and equality theorems -/

/-- Let $v$ be a $d$-dimensional simplex in $\mathbf{R}^d$ with nonzero vertices whose convex hull
contains the origin. Then at least two radially normalized vertices
$w_i = \Vert v_i \Vert^{-1} v_i$ ($i < j$) satisfy $\langle w_i, w_j \rangle \le -1/d$. -/
theorem simplex_exists_inner_le {d : ℕ} (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    ∃ i j : Fin (d + 1), i < j ∧
      ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫ ≤ -(1 : ℝ) / d :=
  exists_lt_inner_le_of_zero_mem_convexHull (fun i ↦ norm_smul_inv_norm (hv₀ i))
    (zero_mem_convexHull_range_normalize hv₀ h0)

/-- Angle formulation of the simplex inner-product bound: for any $d$-simplex $v$ in $\mathbf{R}^d$
with nonzero vertices and $0 \in \mathrm{conv}(\mathrm{range}(v))$, there exist indices $i < j$
such that $\mathrm{angle}(v_i, v_j) \ge \arccos(-1/d)$. -/
theorem simplex_exists_angle_ge {d : ℕ} (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    ∃ i j : Fin (d + 1), i < j ∧
      Real.arccos (-(1 : ℝ) / d) ≤ InnerProductGeometry.angle (v.points i) (v.points j) := by
  rcases simplex_exists_inner_le v hv₀ h0 with ⟨i, j, hij, hinner⟩
  have hni : ‖‖v.points i‖⁻¹ • v.points i‖ = 1 := norm_smul_inv_norm (hv₀ i)
  have hnj : ‖‖v.points j‖⁻¹ • v.points j‖ = 1 := norm_smul_inv_norm (hv₀ j)
  refine ⟨i, j, hij, ?_⟩
  rw [← InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (hv₀ i))),
    ← InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (hv₀ j))),
    InnerProductGeometry.angle, hni, hnj, mul_one, div_one]
  exact Real.arccos_le_arccos hinner

private lemma bddBelow_simplex_inner_set {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ i j : Fin (d + 1), i < j ∧ r = ⟪‖v i‖⁻¹ • v i, ‖v j‖⁻¹ • v j⟫} := by
  refine ⟨-1, fun r ⟨i, j, _, hr⟩ ↦ ?_⟩
  have hnorm_le : ∀ k, ‖‖v k‖⁻¹ • v k‖ ≤ 1 := fun k ↦ by
    by_cases h : v k = 0; exacts [by simp [h], (norm_smul_inv_norm h).le]
  exact hr ▸ (abs_le.1 ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hnorm_le i) (hnorm_le j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))).1

/-- Infimum formulation of the simplex inner-product bound: for any $d$-simplex $v$ in
$\mathbf{R}^d$ with nonzero vertices whose convex hull contains the origin, the minimum over
$0 \le i < j \le d$ of $\langle \Vert v_i \Vert^{-1} v_i, \Vert v_j \Vert^{-1} v_j \rangle$ is at
most $-1/d$. -/
theorem simplex_sInf_inner_le {d : ℕ} (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    sInf {r : ℝ | ∃ i j : Fin (d + 1), i < j ∧
      r = ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫} ≤ -(1 : ℝ) / d :=
  let ⟨i, j, hij, hle⟩ := simplex_exists_inner_le v hv₀ h0
  (csInf_le (bddBelow_simplex_inner_set v.points) ⟨i, j, hij, rfl⟩).trans hle

/-- For $d \ge 2$ and a $d$-simplex $v$ in $\mathbf{R}^d$ with nonzero vertices and
$0 \in \mathrm{conv}(\mathrm{range}(v))$, all normalized pairwise inner products for $i < j$ are at
least $-1/d$ if and only if every off-diagonal normalized inner product equals $-1/d$. -/
theorem simplex_inner_ge_iff_eq {d : ℕ} (hd : 2 ≤ d)
    (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    (∀ i j : Fin (d + 1), i < j →
      -(1 : ℝ) / d ≤ ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫) ↔
    (∀ i j : Fin (d + 1), i ≠ j →
      ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫ = -(1 : ℝ) / d) :=
  ⟨inner_eq_neg_one_div_of_inner_ge (by omega)
    (fun i ↦ norm_smul_inv_norm (hv₀ i)) (zero_mem_convexHull_range_normalize hv₀ h0),
    fun heq i j hij ↦ (heq i j hij.ne).ge⟩

/-- For $d \ge 2$ and a $d$-simplex $v$ in $\mathbf{R}^d$ with nonzero vertices and
$0 \in \mathrm{conv}(\mathrm{range}(v))$, every off-diagonal normalized inner product equals $-1/d$
if and only if the normalized vertex family $w_i = \Vert v_i \Vert^{-1} v_i$ forms a regular
$d$-simplex. -/
theorem simplex_inner_eq_iff_regular {d : ℕ} (hd : 2 ≤ d)
    (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    (∀ i j : Fin (d + 1), i ≠ j →
      ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫ = -(1 : ℝ) / d) ↔
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      s.points = (fun i ↦ ‖v.points i‖⁻¹ • v.points i) ∧ s.Regular := by
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖v.points i‖⁻¹ • v.points i
  have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦ norm_smul_inv_norm (hv₀ i)
  have h0_w := zero_mem_convexHull_range_normalize hv₀ h0
  refine ⟨regular_simplex_of_unit_inner_eq_neg_one_div (by omega) hw_norm, ?_⟩
  rintro ⟨s, hs_pts, hs_reg⟩
  simpa [hs_pts] using inner_eq_neg_one_div_of_equilateral_unit (by omega) hs_reg.equilateral
    (fun i ↦ hs_pts ▸ hw_norm i) (hs_pts.symm ▸ h0_w)

/-- Equality characterization for the simplex inner-product minimum: for $d \ge 2$ and any
$d$-simplex $v$ in $\mathbf{R}^d$ with nonzero vertices whose convex hull contains the origin,
the minimum over $0 \le i < j \le d$ of
$\langle \Vert v_i \Vert^{-1} v_i, \Vert v_j \Vert^{-1} v_j \rangle$ equals $-1/d$ if and only if
$\mathrm{conv}\{w_0, \dots, w_d\}$ is the convex hull of a regular $d$-simplex. -/
theorem simplex_sInf_inner_eq_iff_regular {d : ℕ} (hd : 2 ≤ d)
    (v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (hv₀ : ∀ i, v.points i ≠ 0)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v.points)) :
    sInf {r : ℝ | ∃ i j : Fin (d + 1), i < j ∧
      r = ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫} = -(1 : ℝ) / d ↔
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      convexHull ℝ (Set.range s.points) =
        convexHull ℝ (Set.range fun i ↦ ‖v.points i‖⁻¹ • v.points i) ∧ s.Regular := by
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖v.points i‖⁻¹ • v.points i
  let P : Set ℝ := {r : ℝ | ∃ i j : Fin (d + 1), i < j ∧ r = ⟪w i, w j⟫}
  have hP_ne : P.Nonempty := ⟨⟪w ⟨0, by omega⟩, w ⟨1, by omega⟩⟫,
    ⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 Nat.zero_lt_one, rfl⟩
  have hsInf_eq_iff : sInf P = -(1 : ℝ) / d ↔
      ∀ i j : Fin (d + 1), i < j → -(1 : ℝ) / d ≤ ⟪w i, w j⟫ :=
    ⟨fun heq i j hij ↦ heq ▸ csInf_le (bddBelow_simplex_inner_set v.points) ⟨i, j, hij, rfl⟩,
      fun hge ↦ le_antisymm (simplex_sInf_inner_le v hv₀ h0)
        (le_csInf hP_ne fun _ ⟨i, j, hij, hr⟩ ↦ hr.symm ▸ hge i j hij)⟩
  rw [hsInf_eq_iff, simplex_inner_ge_iff_eq hd v hv₀ h0, simplex_inner_eq_iff_regular hd v hv₀ h0]
  refine ⟨fun ⟨s, hs_pts, hs_reg⟩ ↦ ⟨s, by rw [hs_pts], hs_reg⟩, fun ⟨s, hconv, hs_reg⟩ ↦ ?_⟩
  have hs_sub : Set.range s.points ⊆ Set.range w :=
    (range_subset_extremePoints_convexHull_simplex s).trans
      (hconv ▸ extremePoints_convexHull_subset)
  choose τ hτ using fun i ↦ hs_sub (Set.mem_range_self i)
  have hτ_inj : Function.Injective τ := fun i₁ i₂ h ↦
    s.independent.injective (by rw [← hτ i₁, ← hτ i₂, h])
  let e : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ_inj)
  refine ⟨s.reindex e, funext fun j ↦ ?_, (Affine.Simplex.regular_reindex_iff e).2 hs_reg⟩
  simp only [Affine.Simplex.reindex_points, Function.comp_apply]
  rw [← hτ (e.symm j)]; exact congrArg w (e.apply_symm_apply j)

/-! ### Finiteness under any uniform angle bound strictly below $\pi$ -/

private lemma exists_lt_lt_color_eq {M : ℕ} (col : Fin (2 ^ M + 1) → Fin (2 ^ M + 1) → Fin M) :
    ∃ i j k : Fin (2 ^ M + 1), i < j ∧ j < k ∧ col i j = col j k := by
  classical
  by_contra hno; push Not at hno
  let outColors : Fin (2 ^ M + 1) → Finset (Fin M) := fun i ↦
    Finset.univ.filter fun γ ↦ ∃ j : Fin (2 ^ M + 1), i < j ∧ col i j = γ
  have hinj : Function.Injective outColors := fun i₁ i₂ heq ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hmem : col i₁ i₂ ∈ outColors i₂ :=
        heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, i₂, hlt, rfl⟩
      rcases (Finset.mem_filter.1 hmem).2 with ⟨k, hk, hcol⟩
      exact absurd hcol.symm (hno i₁ i₂ k hlt hk)
    · rfl
    · have hmem : col i₂ i₁ ∈ outColors i₁ :=
        heq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, i₁, hgt, rfl⟩
      rcases (Finset.mem_filter.1 hmem).2 with ⟨k, hk, hcol⟩
      exact absurd hcol.symm (hno i₂ i₁ k hgt hk)
  have hcard := Fintype.card_le_of_injective outColors hinj
  simp only [Fintype.card_fin, Fintype.card_finset] at hcard; omega

private lemma lt_angle_neg_of_dist_sphere_le {d : ℕ} {θ' : ℝ} (hθ'0 : 0 ≤ θ') (hθ'pi : θ' < Real.pi)
    {u₁ u₂ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu₁ : dist u₁ ω ≤ √((1 + Real.cos θ') / 4)) (hu₂ : dist u₂ ω ≤ √((1 + Real.cos θ') / 4)) :
    θ' < InnerProductGeometry.angle (-(u₁ : EuclideanSpace ℝ (Fin d)))
      (u₂ : EuclideanSpace ℝ (Fin d)) := by
  have hcos_gt : -1 < Real.cos θ' :=
    Real.cos_pi ▸ Real.strictAntiOn_cos ⟨hθ'0, hθ'pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ'pi
  let ρ : ℝ := √((1 + Real.cos θ') / 4)
  have hdist12 : ‖(u₁ : EuclideanSpace ℝ (Fin d)) - (u₂ : EuclideanSpace ℝ (Fin d))‖ ≤ 2 * ρ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ω : EuclideanSpace ℝ (Fin d)) _).trans ?_
    rw [← dist_eq_norm, ← Subtype.dist_eq, ← dist_eq_norm,
      dist_comm (ω : EuclideanSpace ℝ (Fin d)) _, ← Subtype.dist_eq]; linarith
  have hsq : ‖(u₁ : EuclideanSpace ℝ (Fin d)) - (u₂ : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      1 + Real.cos θ' := (pow_le_pow_left₀ (norm_nonneg _) hdist12 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (1 + Real.cos θ') / 4)]; ring)
  have hu₁_norm : ‖(u₁ : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u₁
  have hu₂_norm : ‖(u₂ : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u₂
  rw [norm_sub_sq_real, hu₁_norm, hu₂_norm] at hsq
  have hcos_angle := (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
    (by rw [norm_neg, hu₁_norm]) hu₂_norm).symm
  rw [inner_neg_left] at hcos_angle; by_contra hle; push Not at hle
  linarith [Real.strictAntiOn_cos.antitoneOn
    ⟨InnerProductGeometry.angle_nonneg _ _, hle.trans hθ'pi.le⟩ ⟨hθ'0, hθ'pi.le⟩ hle]

/-- Any subset $A \subset \mathbf{R}^d$ whose pairwise distinct triples satisfy
$\mathrm{angle}(x - y, z - y) \le \theta$ for a fixed bound $\theta < \pi$ is finite. -/
theorem finite_of_angle_le_lt_pi {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hθ : θ < Real.pi) (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) ≤ θ) : A.Finite := by
  classical
  by_contra hA_inf; change A.Infinite at hA_inf
  let θ' : ℝ := max θ 0
  have hθ'0 : 0 ≤ θ' := le_max_right θ 0
  have hθ'pi : θ' < Real.pi := max_lt hθ Real.pi_pos
  have hcos_gt : -1 < Real.cos θ' :=
    Real.cos_pi ▸ Real.strictAntiOn_cos ⟨hθ'0, hθ'pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ'pi
  let ρ : ℝ := √((1 + Real.cos θ') / 4)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  rcases Metric.exists_finset_closedBall_sphere_cover
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) hρ_pos with
    ⟨C, -, hC_cov, -⟩
  let M : ℕ := C.card; let eC : Fin M ≃ C := C.equivFin.symm
  have hpow_pos : 0 < 2 ^ M := Nat.two_pow_pos M
  rcases hA_inf.exists_subset_card_eq (2 ^ M + 1) with ⟨F, hFA, hF_card⟩
  let p : Fin (2 ^ M + 1) ↪ EuclideanSpace ℝ (Fin d) :=
    (F.equivFinOfCardEq hF_card).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hpA : ∀ i, p i ∈ A := fun i ↦ hFA ((F.equivFinOfCardEq hF_card).symm i).2
  have i0_ne_i1 : (⟨0, by omega⟩ : Fin (2 ^ M + 1)) ≠ ⟨1, by omega⟩ := by simp
  let unitDir (i j : Fin (2 ^ M + 1)) (hij : i ≠ j) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖p j - p i‖⁻¹ • (p j - p i), mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (sub_ne_zero.2 (p.injective.ne hij.symm)))⟩
  have hM_pos : 0 < M := by
    rcases Set.mem_iUnion₂.1 (hC_cov (Set.mem_univ (unitDir _ _ i0_ne_i1))) with ⟨ω, hωC, -⟩
    exact Finset.card_pos.2 ⟨ω, hωC⟩
  have hex_col : ∀ (i j : Fin (2 ^ M + 1)) (hij : i ≠ j),
      ∃ γ : Fin M, dist (unitDir i j hij) (eC γ) ≤ ρ := fun i j hij ↦ by
    rcases Set.mem_iUnion₂.1 (hC_cov (Set.mem_univ (unitDir i j hij))) with ⟨ω, hωC, hdist⟩
    exact ⟨eC.symm ⟨ω, hωC⟩, by simpa using Metric.mem_closedBall.1 hdist⟩
  let col : Fin (2 ^ M + 1) → Fin (2 ^ M + 1) → Fin M := fun i j ↦
    if hij : i ≠ j then Classical.choose (hex_col i j hij) else ⟨0, hM_pos⟩
  rcases exists_lt_lt_color_eq col with ⟨i, j, k, hij_lt, hjk_lt, hcol_eq⟩
  have hij_ne : i ≠ j := hij_lt.ne; have hjk_ne : j ≠ k := hjk_lt.ne
  let γ : Fin M := col i j
  have hdist_ij : dist (unitDir i j hij_ne) (eC γ) ≤ ρ := by
    have hdef : γ = Classical.choose (hex_col i j hij_ne) := by
      dsimp only [γ, col]; rw [dite_eq_left hij_ne]
    exact hdef ▸ Classical.choose_spec (hex_col i j hij_ne)
  have hdist_jk : dist (unitDir j k hjk_ne) (eC γ) ≤ ρ := by
    have hdef : γ = Classical.choose (hex_col j k hjk_ne) := by
      change col i j = _; rw [hcol_eq]; dsimp only [col]; rw [dite_eq_left hjk_ne]
    exact hdef ▸ Classical.choose_spec (hex_col j k hjk_ne)
  have hgt := lt_angle_neg_of_dist_sphere_le hθ'0 hθ'pi hdist_ij hdist_jk
  have h1 : -(unitDir i j hij_ne : EuclideanSpace ℝ (Fin d)) = ‖p j - p i‖⁻¹ • (p i - p j) := by
    dsimp [unitDir]; rw [← smul_neg, neg_sub]
  rw [h1, show (unitDir j k hjk_ne : EuclideanSpace ℝ (Fin d)) = ‖p k - p j‖⁻¹ • (p k - p j)
    from rfl, InnerProductGeometry.angle_smul_left_of_pos _ _
      (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (p.injective.ne hij_ne.symm)))),
    InnerProductGeometry.angle_smul_right_of_pos _ _
      (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (p.injective.ne hjk_ne.symm))))] at hgt
  have hle := hA (p i) (hpA i) (p j) (hpA j) (p k) (hpA k)
    (p.injective.ne hij_ne) (p.injective.ne hjk_ne.symm) (p.injective.ne (hij_lt.trans hjk_lt).ne)
  linarith [le_max_left θ 0]

/-! ### Convex position and polytopality under strict $\arccos(-1/d)$ angle bound -/

private lemma extremePoints_convexHull_eq_of_convexIndependent
    {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hconv : ConvexIndependent ℝ ((↑) : A → E)) : (convexHull ℝ A).extremePoints ℝ = A := by
  classical
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun v hvA ↦
    ⟨subset_convexHull ℝ A hvA, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  have hnotMem := convexIndependent_set_iff_notMem_convexHull_sdiff.1 hconv
  by_contra hx₁_ne
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx₁ hx₂
  simp only [Set.mem_iUnion, exists_prop] at hx₁ hx₂
  rcases hx₁ with ⟨t₁, ht₁A, hx₁t⟩; rcases hx₂ with ⟨t₂, ht₂A, hx₂t⟩
  rcases Finset.mem_convexHull'.1 hx₁t with ⟨w₁, hw₁_nonneg, hw₁_sum, rfl⟩
  rcases Finset.mem_convexHull'.1 hx₂t with ⟨w₂, hw₂_nonneg, hw₂_sum, rfl⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hab_eq⟩
  let t : Finset E := t₁ ∪ t₂
  let c : E → ℝ := fun y ↦ (if y ∈ t₁ then a * w₁ y else 0) + (if y ∈ t₂ then b * w₂ y else 0)
  have hc_nonneg : ∀ y ∈ t, 0 ≤ c y := fun y _ ↦ add_nonneg
    (by split_ifs with hy₁; exacts [mul_nonneg ha.le (hw₁_nonneg y hy₁), le_rfl])
    (by split_ifs with hy₂; exacts [mul_nonneg hb.le (hw₂_nonneg y hy₂), le_rfl])
  have hc_sum : ∑ y ∈ t, c y = 1 := by
    dsimp [c]; rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right,
      ← Finset.mul_sum, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, mul_one, hab]
  have hc_comb : ∑ y ∈ t, c y • y = v := by
    have h1 : ∑ y ∈ t, (if y ∈ t₁ then a * w₁ y else 0) • y = a • ∑ y ∈ t₁, w₁ y • y := by
      have : ∀ y, (if y ∈ t₁ then a * w₁ y else 0) • y =
          if y ∈ t₁ then (a * w₁ y) • y else 0 := fun y ↦ by split_ifs <;> simp
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ mul_smul a (w₁ y) y
    have h2 : ∑ y ∈ t, (if y ∈ t₂ then b * w₂ y else 0) • y = b • ∑ y ∈ t₂, w₂ y • y := by
      have : ∀ y, (if y ∈ t₂ then b * w₂ y else 0) • y =
          if y ∈ t₂ then (b * w₂ y) • y else 0 := fun y ↦ by split_ifs <;> simp
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_right, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ mul_smul b (w₂ y) y
    dsimp [c]; simp_rw [add_smul]; rw [Finset.sum_add_distrib, h1, h2, hab_eq]
  let cv : ℝ := if v ∈ t then c v else 0
  have hcv_lt_one : cv < 1 := by
    by_cases hvt : v ∈ t
    · simp only [cv, hvt, ↓reduceIte]
      have hle2 : (if v ∈ t₂ then b * w₂ v else 0) ≤ b := by
        split_ifs with hv₂
        · exact mul_le_of_le_one_right hb.le
            ((Finset.single_le_sum hw₂_nonneg hv₂).trans_eq hw₂_sum)
        · exact hb.le
      have hc_le : c v ≤ 1 := by
        rw [← hab]; dsimp [c]; refine add_le_add ?_ hle2; split_ifs with hv₁
        · exact mul_le_of_le_one_right ha.le
            ((Finset.single_le_sum hw₁_nonneg hv₁).trans_eq hw₁_sum)
        · exact ha.le
      refine lt_of_le_of_ne hc_le fun hc_eq1 ↦ ?_
      by_cases hv₁ : v ∈ t₁
      · have hle1 : w₁ v ≤ 1 := (Finset.single_le_sum hw₁_nonneg hv₁).trans_eq hw₁_sum
        have hcv_def : a * w₁ v + (if v ∈ t₂ then b * w₂ v else 0) = 1 := by
          simpa [c, hv₁] using hc_eq1
        have hw₁v_eq : w₁ v = 1 := le_antisymm hle1 ((le_mul_iff_one_le_right ha).1 (by linarith))
        have hw₁_other : ∀ y ∈ t₁.erase v, w₁ y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
            hw₁_nonneg y (Finset.mem_of_mem_erase hy)).1
            (by linarith [Finset.add_sum_erase t₁ w₁ hv₁])
        exact hx₁_ne (by
          rw [← Finset.add_sum_erase _ _ hv₁, hw₁v_eq, one_smul,
            Finset.sum_eq_zero fun y hy ↦ by rw [hw₁_other y hy, zero_smul], add_zero])
      · have hcv_def : (if v ∈ t₂ then b * w₂ v else 0) = 1 := by simpa [c, hv₁] using hc_eq1
        linarith
    · simp [cv, hvt]
  have h1m_pos : 0 < 1 - cv := sub_pos.2 hcv_lt_one
  have herase_sum : ∑ y ∈ t.erase v, c y = 1 - cv := by
    by_cases hvt : v ∈ t
    · simp only [cv, hvt, ↓reduceIte]; linarith [Finset.add_sum_erase t c hvt]
    · rw [Finset.erase_eq_of_notMem hvt, hc_sum]; simp [cv, hvt]
  have herase_comb : ∑ y ∈ t.erase v, c y • y = (1 - cv) • v := by
    by_cases hvt : v ∈ t
    · simp only [cv, hvt, ↓reduceIte, sub_smul, one_smul]
      exact eq_sub_of_add_eq' ((Finset.add_sum_erase t (fun y ↦ c y • y) hvt).trans hc_comb)
    · rw [Finset.erase_eq_of_notMem hvt, hc_comb]; simp [cv, hvt]
  have htA : (t : Set E) ⊆ A := Finset.coe_union t₁ t₂ ▸ Set.union_subset ht₁A ht₂A
  have hmem_sum := (convex_convexHull ℝ (A \ {v})).sum_mem (t := t.erase v)
    (w := fun y ↦ c y / (1 - cv)) (z := id)
    (fun y hy ↦ div_nonneg (hc_nonneg y (Finset.mem_of_mem_erase hy)) h1m_pos.le)
    (by rw [← Finset.sum_div, herase_sum, div_self h1m_pos.ne'])
    (fun y hy ↦ subset_convexHull ℝ (A \ {v})
      ⟨htA (Finset.mem_of_mem_erase hy), (Finset.mem_erase.1 hy).1⟩)
  have hval : ∑ y ∈ t.erase v, (c y / (1 - cv)) • y = v := by
    have : ∀ y, (c y / (1 - cv)) • y = (1 - cv)⁻¹ • (c y • y) := fun y ↦ by
      rw [div_eq_inv_mul, mul_smul]
    simp_rw [this, ← Finset.smul_sum, herase_comb, inv_smul_smul₀ h1m_pos.ne']
  exact hnotMem v hvA (by simpa [hval] using hmem_sum)

/-- For any dimension $d$ and subset $A \subset \mathbf{R}^d$, if every triple of pairwise distinct
points in $A$ determines an angle strictly below $\arccos(-1/d)$, then $A$ is convexly independent
(lies in convex position). -/
theorem convexIndependent_of_angle_lt_arccos {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) < Real.arccos (-(1 : ℝ) / d)) :
    ConvexIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) := by
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]; intro v hvA hv_hull
  rcases eq_pos_convex_span_of_mem_convexHull hv_hull with
    ⟨ι, hι_fin, z, c, hz_sub, hz_aff, hc_pos, hc_sum, hc_comb⟩
  let _ : Fintype ι := hι_fin
  have hcard_le : Fintype.card ι ≤ d + 1 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 := (Submodule.finrank_le (vectorSpan ℝ (Set.range z))).trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)); omega
  have hcard_ge : 2 ≤ Fintype.card ι := by
    by_contra hlt; interval_cases hcard : Fintype.card ι
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard; simp at hc_sum
    · have : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.1 hcard).some
      rw [Fintype.sum_unique] at hc_sum hc_comb; rw [hc_sum, one_smul] at hc_comb
      exact (hz_sub (Set.mem_range_self default)).2 hc_comb
  let k : ℕ := Fintype.card ι - 1
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := by omega
  let e : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq (by omega)
  let u : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ z (e.symm i) - v
  have hu₀ : ∀ i, u i ≠ 0 := fun i ↦ sub_ne_zero.2 (hz_sub (Set.mem_range_self (e.symm i))).2
  have h0_u : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range u) := by
    refine mem_convexHull_of_exists_fintype (c ∘ e.symm) u (fun i ↦ (hc_pos (e.symm i)).le)
      ((Equiv.sum_comp e.symm c).trans hc_sum) (fun i ↦ Set.mem_range_self i) ?_
    simp only [Function.comp_apply, u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Equiv.sum_comp e.symm fun j ↦ c j • z j, Equiv.sum_comp e.symm c, hc_comb, hc_sum,
      one_smul, sub_self]
  let w : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖u i‖⁻¹ • u i
  have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦ norm_smul_inv_norm (hu₀ i)
  rcases exists_lt_inner_le_of_zero_mem_convexHull hw_norm
    (zero_mem_convexHull_range_normalize hu₀ h0_u) with ⟨i, j, hij, hinner⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hinner_d : ⟪w i, w j⟫ ≤ -(1 : ℝ) / (d : ℝ) := hinner.trans (by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hkd))
  have hangle_ge : Real.arccos (-(1 : ℝ) / d) ≤ InnerProductGeometry.angle (u i) (u j) := by
    rw [← InnerProductGeometry.angle_smul_left_of_pos (u i) (u j)
        (inv_pos.2 (norm_pos_iff.2 (hu₀ i))),
      ← InnerProductGeometry.angle_smul_right_of_pos _ (u j)
        (inv_pos.2 (norm_pos_iff.2 (hu₀ j)))]
    change Real.arccos (-(1 : ℝ) / d) ≤ InnerProductGeometry.angle (w i) (w j)
    rw [InnerProductGeometry.angle, hw_norm i, hw_norm j, mul_one, div_one]
    exact Real.arccos_le_arccos hinner_d
  have hx_mem : z (e.symm i) ∈ A \ {v} := hz_sub (Set.mem_range_self _)
  have hz_mem : z (e.symm j) ∈ A \ {v} := hz_sub (Set.mem_range_self _)
  have hxz_ne : z (e.symm i) ≠ z (e.symm j) := hz_aff.injective.ne (e.symm.injective.ne hij.ne)
  linarith [hA (z (e.symm i)) hx_mem.1 v hvA (z (e.symm j)) hz_mem.1 hx_mem.2 hz_mem.2 hxz_ne]

/-- For any dimension $d$ and subset $A \subset \mathbf{R}^d$, if every triple of pairwise distinct
points in $A$ determines an angle strictly below $\arccos(-1/d)$, then $A$ equals the set of
extreme points of its convex hull $\mathrm{conv}(A)$. -/
theorem extremePoints_convexHull_eq_of_angle_lt_arccos {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) < Real.arccos (-(1 : ℝ) / d)) :
    (convexHull ℝ A).extremePoints ℝ = A :=
  extremePoints_convexHull_eq_of_convexIndependent (convexIndependent_of_angle_lt_arccos hA)

/-- If $d \ge 2$ and every triple of pairwise distinct points in $A \subset \mathbf{R}^d$
determines an angle strictly below $\arccos(-1/d)$, then $A$ is finite. -/
theorem finite_of_angle_lt_arccos {d : ℕ} (hd : 2 ≤ d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) < Real.arccos (-(1 : ℝ) / d)) : A.Finite :=
  finite_of_angle_le_lt_pi (Real.arccos_lt_pi.2 (by
    rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one (by positivity)).2 (by exact_mod_cast hd)))
    fun x hx y hy z hz hxy hzy hxz ↦ (hA x hx y hy z hz hxy hzy hxz).le

/-- Let $d \ge 2$ and $A \subset \mathbf{R}^d$. If every triple of pairwise distinct points in $A$
determines an angle strictly below $\arccos(-1/d)$, then $\mathrm{conv}(A)$ is a convex polytope
whose set of extreme points equals $A$, and $A$ is finite. -/
theorem isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      InnerProductGeometry.angle (x - y) (z - y) < Real.arccos (-(1 : ℝ) / d)) :
    Convex.IsPolytope (convexHull ℝ A) ∧ (convexHull ℝ A).extremePoints ℝ = A ∧ A.Finite :=
  let hfin := finite_of_angle_lt_arccos hd hA
  ⟨Convex.isPolytope_iff.2 ⟨hfin.toFinset, by simp⟩,
    extremePoints_convexHull_eq_of_angle_lt_arccos hA, hfin⟩

/-- Normalized inner-product formulation of the convex-position criterion: if $d \ge 2$ and every
triple of pairwise distinct points in $A \subset \mathbf{R}^d$ satisfies
$\langle \Vert x - y \Vert^{-1}(x - y), \Vert z - y \Vert^{-1}(z - y) \rangle > -1/d$, then
$\mathrm{conv}(A)$ is a convex polytope whose set of extreme points equals $A$, and $A$ is
finite. -/
theorem isPolytope_convexHull_and_extremePoints_eq_of_inner_gt_neg_one_div {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ y → x ≠ z →
      -(1 : ℝ) / d < ⟪‖x - y‖⁻¹ • (x - y), ‖z - y‖⁻¹ • (z - y)⟫) :
    Convex.IsPolytope (convexHull ℝ A) ∧ (convexHull ℝ A).extremePoints ℝ = A ∧ A.Finite := by
  refine isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos hd
    fun x hx y hy z hz hxy hzy hxz ↦ ?_
  have hgt := hA x hx y hy z hz hxy hzy hxz
  have hxy0 : x - y ≠ 0 := sub_ne_zero.2 hxy; have hzy0 : z - y ≠ 0 := sub_ne_zero.2 hzy
  have hu : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := norm_smul_inv_norm hxy0
  have hv : ‖‖z - y‖⁻¹ • (z - y)‖ = 1 := norm_smul_inv_norm hzy0
  rw [← InnerProductGeometry.angle_smul_left_of_pos (x - y) (z - y)
      (inv_pos.2 (norm_pos_iff.2 hxy0)),
    ← InnerProductGeometry.angle_smul_right_of_pos _ (z - y) (inv_pos.2 (norm_pos_iff.2 hzy0))]
  have hcos_eq := InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
  have hd_le1 : |-(1 : ℝ) / (d : ℝ)| ≤ 1 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hcos_arccos := Real.cos_arccos (abs_le.1 hd_le1).1 (abs_le.1 hd_le1).2
  by_contra hle; push Not at hle
  linarith [Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hle]

/-- Any subset `A ⊆ ℝ^d` (`d ≥ 2`) satisfying `angleBound A < theta d` is finite and coincides
with the extreme-point set of the convex polytope `convexHull ℝ A`. -/
theorem isPolytope_convexHull_and_extremePoints_eq_of_angleBound_lt_theta {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : angleBound A < theta d) :
    Convex.IsPolytope (convexHull ℝ A) ∧ (convexHull ℝ A).extremePoints ℝ = A ∧ A.Finite := by
  refine isPolytope_convexHull_and_extremePoints_eq_of_angle_lt_arccos hd ?_
  intro x hx y hy z hz hxy hzy _
  exact (angle_le_angleBound hx hy hz hxy hzy).trans_lt (by simpa [theta_def] using hA)

/-! ### Non-vacuity and sharpness witness on $\mathbf{R}^2$ -/

private noncomputable def planarEquilateralPoints : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-(1 : ℝ) / 2, √3 / 2]
  | 2 => !₂[-(1 : ℝ) / 2, -√3 / 2]

private lemma planarEquilateralPoints_norm_and_inner :
    (∀ i, ‖planarEquilateralPoints i‖ = 1) ∧
    (∀ i j : Fin 3, i ≠ j →
      ⟪planarEquilateralPoints i, planarEquilateralPoints j⟫ = -(1 : ℝ) / 2) := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;>
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]
        simp only [planarEquilateralPoints, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; nlinarith [hsq3]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [planarEquilateralPoints, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; nlinarith [hsq3]

/-- Explicit full-dimensional equilateral triangle in $\mathbf{R}^2$ centered at the origin,
simultaneously witnessing non-vacuity and equality attainment of the simplex inner-product theorem
and non-vacuity of the convex-position theorem. -/
theorem planarRegularSimplex_sInf_inner_eq_and_angle_lt :
    ∃ v : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2, (∀ i, v.points i ≠ 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range v.points) ∧ v.Regular ∧
      sInf {r : ℝ | ∃ i j : Fin 3, i < j ∧
        r = ⟪‖v.points i‖⁻¹ • v.points i, ‖v.points j‖⁻¹ • v.points j⟫} = -(1 : ℝ) / 2 ∧
      (∀ x ∈ Set.range v.points, ∀ y ∈ Set.range v.points, ∀ z ∈ Set.range v.points,
        x ≠ y → z ≠ y → x ≠ z →
        InnerProductGeometry.angle (x - y) (z - y) < Real.arccos (-(1 : ℝ) / 2)) := by
  rcases planarEquilateralPoints_norm_and_inner with ⟨hnorm, hinner⟩
  rcases regular_simplex_of_unit_inner_eq_neg_one_div (d := 2) (by omega) hnorm
    (by simpa using hinner) with ⟨v, hv_pts, hv_reg⟩
  rcases sum_eq_zero_and_affineIndependent_of_unit_inner_eq_neg_one_div (d := 2) (by omega) hnorm
    (by simpa using hinner) with ⟨hsum0, -⟩
  have hv₀ : ∀ i, v.points i ≠ 0 := fun i ↦
    hv_pts ▸ norm_ne_zero_iff.1 (by rw [hnorm i]; exact one_ne_zero)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range v.points) := by
    rw [hv_pts]
    refine mem_convexHull_of_exists_fintype (fun _ : Fin 3 ↦ (1 : ℝ) / 3) planarEquilateralPoints
      (fun _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul])
      (fun i ↦ Set.mem_range_self i) (by rw [← Finset.smul_sum, hsum0, smul_zero])
  have hnorm_id : (fun i ↦ ‖v.points i‖⁻¹ • v.points i) = v.points := by
    funext i; rw [hv_pts, hnorm i, inv_one, one_smul]
  refine ⟨v, hv₀, h0, hv_reg, (simplex_sInf_inner_eq_iff_regular (by omega) v hv₀ h0).2
    ⟨v, by rw [hnorm_id], hv_reg⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hkj hik
  have hpos_inner : 0 < ⟪v.points i - v.points j, v.points k - v.points j⟫ := by
    rw [hv_pts, inner_sub_left, inner_sub_right, inner_sub_right,
      hinner i k (fun h ↦ hik (congrArg v.points h)),
      hinner i j (fun h ↦ hij (congrArg v.points h)),
      hinner j k (fun h ↦ hkj (congrArg v.points h.symm)), real_inner_self_eq_norm_sq, hnorm j]
    norm_num
  have hacute : InnerProductGeometry.angle (v.points i - v.points j) (v.points k - v.points j) <
      Real.pi / 2 := by
    by_contra hge; push Not at hge
    linarith [InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.2 hge]
  exact hacute.trans (Real.pi_div_two_lt_arccos.2 (by norm_num))

end Papers.arxiv_2007_13871
