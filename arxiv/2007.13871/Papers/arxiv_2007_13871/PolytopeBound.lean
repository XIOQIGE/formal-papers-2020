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

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Sphere.Covering
public import Papers.arxiv_2007_13871.Appendix
public import Papers.arxiv_2007_13871.Defs
public import Papers.arxiv_2007_13871.Simplex

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Jung Theorem (Dekster), Polytope Bound, and Main Cardinality Theorem

This module formalizes under standard Lean axioms the spherical Jung bound, convex-polytope vertex
bound, main obtuse-angle cardinality bound, and cross-module witnesses for Lim and McCann
(`arXiv:2007.13871v4`).

## Main declarations

* `dekster_counterexample`, `dekster_sphere_ball_of_mem_closedHemisphere`,
  `dekster_sphere_ball_of_sphericalDist_lt`: regular `(d + 1)`-simplex counterexample to the
  unguarded spherical Jung inequality on `S^d` (`d ≥ 1`) and sharp repaired spherical Jung theorems
  under closed-hemisphere containment or spherical diameter `< theta (d + 1)`.
* `polytope_card_le`, `polytope_isPolytope_ncard_le`: vertex-count bound
  `≤ invConeCurvatureBound d θ` for a full-dimensional convex polytope in `ℝ^{d + 1}` obeying
  `angleBound V ≤ θ < theta d`.
* `card_le_invConeCurvatureBound`, `encard_le_invConeCurvatureBound`,
  `maxCardAngle_succ_le_invConeCurvatureBound`, `finset_card_le_invConeCurvatureBound`:
  finiteness and cardinality bound `A.ncard ≤ invConeCurvatureBound d θ` for every `A ⊆ ℝ^{d + 1}`
  (`d ≥ 1`) obeying `angleBound A ≤ θ < theta (d + 1)`.
* `stretchedOctahedron_witness`: full-dimensional 6-vertex stretched octahedron in `ℝ³` with
  `π / 2 < angleBound A < theta 3`.
* `minimaxAngle_three_four_ne_theta_three`, `covering_proof_step_counterexample_four`,
  `packing_threshold_step_counterexample`: cross-module finite-range witnesses for Appendix A.

## Source correspondence

* Section 2, Theorem 2.3: `dekster_counterexample`,
  `dekster_sphere_ball_of_mem_closedHemisphere`, `dekster_sphere_ball_of_sphericalDist_lt`.
* Section 2, Proposition 2.4: `polytope_card_le`, `polytope_isPolytope_ncard_le`.
* Section 1, Question 1.2, Theorem 1.3, and Equation (1.4):
  `card_le_invConeCurvatureBound`, `encard_le_invConeCurvatureBound`,
  `maxCardAngle_succ_le_invConeCurvatureBound`, `finset_card_le_invConeCurvatureBound`.

## Formalization notes

* Theorem 2.3 (`main.tex:697–700`) omits a hemisphere (or `diam_S H < theta (d + 1)`)
  hypothesis: `dekster_counterexample`, repaired by `dekster_sphere_ball_of_mem_closedHemisphere`
  and `dekster_sphere_ball_of_sphericalDist_lt`.
* Appendix A (`main.tex:768`, `836–878`) finite-range witnesses:
  `minimaxAngle_three_four_ne_theta_three`, `covering_proof_step_counterexample_four`,
  `packing_threshold_step_counterexample` (see `## Formalization Notes` in `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2007_13871

open MeasureTheory Set Filter Function
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### Regular `(d + 1)`-Simplex Counterexample to Unguarded Dekster Theorem -/

private noncomputable def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ j : Fin (n + 1), EuclideanSpace.single j (1 : ℝ)

private lemma inner_allOnesVec_single (n : ℕ) (j : Fin (n + 1)) :
    ⟪allOnesVec n, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
  rw [allOnesVec, sum_inner]
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))
  have hterm (k : Fin (n + 1)) :
      ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if k = j then (1 : ℝ) else 0 := by
    by_cases hkj : k = j
    · subst hkj; simp [hon.norm_eq_one]
    · simp [hkj, hon.inner_eq_zero hkj]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]

private lemma inner_allOnesVec_self (n : ℕ) :
    ⟪allOnesVec n, allOnesVec n⟫ = (n : ℝ) + 1 := by
  have hdef : allOnesVec n = ∑ j : Fin (n + 1), EuclideanSpace.single j (1 : ℝ) := rfl
  nth_rw 2 [hdef]
  rw [inner_sum]
  simp_rw [inner_allOnesVec_single n]
  simp

private lemma allOnesVec_ne_zero (n : ℕ) : allOnesVec n ≠ 0 := by
  intro h
  have h1 := inner_allOnesVec_single n 0
  rw [h, inner_zero_left] at h1
  exact zero_ne_one h1

private noncomputable def centeredSimplexVec (n : ℕ) (i : Fin (n + 1)) :
    (ℝ ∙ allOnesVec n)ᗮ :=
  ⟨EuclideanSpace.single i (1 : ℝ) - ((n : ℝ) + 1)⁻¹ • allOnesVec n, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_sub_right,
      inner_smul_right, inner_allOnesVec_single, inner_allOnesVec_self,
      inv_mul_cancel₀ (by positivity), sub_self]⟩

private lemma exists_regular_simplex_on_sphere (d : ℕ) :
    ∃ w : Fin (d + 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (∀ i j : Fin (d + 2), i ≠ j →
        ⟪(w i : EuclideanSpace ℝ (Fin (d + 1))),
          (w j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = -(1 : ℝ) / ((d : ℝ) + 1)) ∧
      (∑ i : Fin (d + 2), (w i : EuclideanSpace ℝ (Fin (d + 1))) = 0) := by
  let iso : (ℝ ∙ allOnesVec (d + 1))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (@OrthonormalBasis.fromOrthogonalSpanSingleton ℝ _ (EuclideanSpace ℝ (Fin (d + 2))) _ _
      (d + 1) ⟨finrank_euclideanSpace_fin⟩ _ (allOnesVec_ne_zero (d + 1))).repr
  let c : ℝ := Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) + 2))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = ((d : ℝ) + 1) / ((d : ℝ) + 2) := by
    dsimp [c]; exact Real.sq_sqrt (by positivity)
  have hinner_centered : ∀ i j : Fin (d + 2),
      ⟪(centeredSimplexVec (d + 1) i : EuclideanSpace ℝ (Fin (d + 2))),
        (centeredSimplexVec (d + 1) j : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
        (if i = j then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 2) := fun i j ↦ by
    have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 2))
    have hsi : ⟪EuclideanSpace.single i (1 : ℝ), allOnesVec (d + 1)⟫ = 1 := by
      rw [real_inner_comm]; exact inner_allOnesVec_single (d + 1) i
    have hsj : ⟪allOnesVec (d + 1), EuclideanSpace.single j (1 : ℝ)⟫ = 1 :=
      inner_allOnesVec_single (d + 1) j
    have hall : ⟪allOnesVec (d + 1), allOnesVec (d + 1)⟫ = (d : ℝ) + 2 := by
      rw [inner_allOnesVec_self]; push_cast; ring
    have hsingle : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if i = j then (1 : ℝ) else 0 := by
      by_cases hij : i = j
      · subst hij; simp [hon.norm_eq_one]
      · simp [hij, hon.inner_eq_zero hij]
    change ⟪EuclideanSpace.single i (1 : ℝ) - ((d + 1 : ℕ) + 1 : ℝ)⁻¹ • allOnesVec (d + 1),
      EuclideanSpace.single j (1 : ℝ) - ((d + 1 : ℕ) + 1 : ℝ)⁻¹ • allOnesVec (d + 1)⟫ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hsingle, hsi, hsj, hall]
    push_cast; field_simp; ring
  have hnorm_centered : ∀ i : Fin (d + 2), ‖centeredSimplexVec (d + 1) i‖ = c := fun i ↦ by
    have hsq : ‖(centeredSimplexVec (d + 1) i : EuclideanSpace ℝ (Fin (d + 2)))‖ ^ 2 = c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner_centered i i, hc_sq]; simp; field_simp; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp hsq
  let wVec : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i ↦ c⁻¹ • iso (centeredSimplexVec (d + 1) i)
  have hwVec_norm : ∀ i, ‖wVec i‖ = 1 := fun i ↦ by
    dsimp [wVec]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), iso.norm_map,
      hnorm_centered i, inv_mul_cancel₀ hc_pos.ne']
  refine ⟨fun i ↦ ⟨wVec i, mem_sphere_zero_iff_norm.mpr (hwVec_norm i)⟩, fun i j hij ↦ ?_, ?_⟩
  · change ⟪wVec i, wVec j⟫ = -(1 : ℝ) / ((d : ℝ) + 1)
    dsimp [wVec]
    rw [real_inner_smul_left, real_inner_smul_right, iso.inner_map_map]
    change c⁻¹ * (c⁻¹ * ⟪(centeredSimplexVec (d + 1) i : EuclideanSpace ℝ (Fin (d + 2))),
      (centeredSimplexVec (d + 1) j : EuclideanSpace ℝ (Fin (d + 2)))⟫) = _
    rw [hinner_centered i j]
    simp only [hij, ↓reduceIte, zero_sub]
    have hcc : c⁻¹ * c⁻¹ = ((d : ℝ) + 2) / ((d : ℝ) + 1) := by
      rw [show c⁻¹ * c⁻¹ = (c ^ 2)⁻¹ by ring, hc_sq, inv_div]
    calc c⁻¹ * (c⁻¹ * -(1 / ((d : ℝ) + 2)))
        = (c⁻¹ * c⁻¹) * -(1 / ((d : ℝ) + 2)) := by ring
      _ = (((d : ℝ) + 2) / ((d : ℝ) + 1)) * -(1 / ((d : ℝ) + 2)) := by rw [hcc]
      _ = -(1 : ℝ) / ((d : ℝ) + 1) := by field_simp
  · have hsum_c : ∑ i : Fin (d + 2), centeredSimplexVec (d + 1) i = 0 := by
      ext1
      simp only [Submodule.coe_sum, Submodule.coe_zero, centeredSimplexVec,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      change allOnesVec (d + 1) -
        (d + 2) • (((d + 1 : ℕ) : ℝ) + 1)⁻¹ • allOnesVec (d + 1) = 0
      rw [← Nat.cast_smul_eq_nsmul ℝ (d + 2), smul_smul]
      have h1 : ((d + 2 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1)⁻¹ = 1 := by
        have hpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
        have heq1 : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
        have heq2 : (((d + 1 : ℕ) : ℝ) + 1) = (d : ℝ) + 2 := by push_cast; ring
        rw [heq1, heq2]
        exact mul_inv_cancel₀ hpos.ne'
      rw [h1, one_smul, sub_self]
    dsimp [wVec]
    rw [← Finset.smul_sum, ← map_sum, hsum_c, map_zero, smul_zero]

/-- Regular `(d + 1)`-simplex counterexample to the unguarded spherical Jung inequality:
for every `d ≥ 1`, taking `H ⊆ S^d` to be the vertices of a regular `(d + 1)`-simplex on `S^d`
and `R = eta d (theta (d + 1)) ∈ (0, π / 2)`, every pair of points in `H` has spherical distance
at most `theta (d + 1) = 2 * arcsin (sin (theta d / 2) * sin R) ∈ (0, π)`, yet `H` is not
contained in any closed spherical ball of radius `R` on `S^d`. -/
theorem dekster_counterexample {d : ℕ} (hd : 1 ≤ d) :
    ∃ (R : ℝ) (H : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      R ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      H.Nonempty ∧ H.Finite ∧
      2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R) ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      (∀ x ∈ H, ∀ y ∈ H,
        Metric.sphericalDist x y ≤ 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R)) ∧
      ¬ ∃ u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∀ x ∈ H, Metric.sphericalDist u₀ x ≤ R := by
  obtain ⟨w, hinner, hsum0⟩ := exists_regular_simplex_on_sphere d
  let R : ℝ := eta d (theta (d + 1))
  have hθ_pos : 0 < theta (d + 1) := by
    linarith [pi_div_two_lt_theta (by omega : 1 ≤ d + 1), Real.pi_pos]
  have hθ_lt : theta (d + 1) < theta d := theta_succ_lt hd
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := eta_mem_Ioo hd hθ_pos hθ_lt
  have hdiam_eq : 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R) = theta (d + 1) :=
    two_mul_arcsin_sin_theta_mul_sin_eta hd hθ_pos.le hθ_lt.le
  have hθ_Ioo : theta (d + 1) ∈ Set.Ioo (0 : ℝ) Real.pi := by
    have hm := theta_mem_Ioo (by omega : 2 ≤ d + 1)
    exact ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩
  refine ⟨R, Set.range w, hR_Ioo, Set.range_nonempty w, Set.finite_range w,
    hdiam_eq ▸ hθ_Ioo, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hdiam_eq]
    by_cases hij : i = j
    · subst hij; simp [theta_nonneg]
    · rw [Metric.sphericalDist_def, hinner i j hij, theta_def]; push_cast; rfl
  · rintro ⟨u₀, hu₀⟩
    have hcos_pos : 0 < Real.cos R :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hR_Ioo.1, Real.pi_pos], hR_Ioo.2⟩
    have hle_inner : ∀ i : Fin (d + 2),
        Real.cos R ≤ ⟪(u₀ : EuclideanSpace ℝ (Fin (d + 1))),
          (w i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := fun i ↦ by
      rw [← Metric.cos_sphericalDist]
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR_Ioo.1.le, by linarith [hR_Ioo.2, Real.pi_pos]⟩
        ⟨Metric.sphericalDist_nonneg u₀ (w i), Metric.sphericalDist_le_pi u₀ (w i)⟩).mpr
        (hu₀ (w i) (Set.mem_range_self i))
    have hsum_pos : 0 < ∑ i : Fin (d + 2),
        ⟪(u₀ : EuclideanSpace ℝ (Fin (d + 1))), (w i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
      lt_of_lt_of_le (by positivity) (Finset.sum_le_sum fun i _ ↦ hle_inner i)
    rw [← inner_sum, hsum0, inner_zero_right] at hsum_pos
    exact lt_irrefl 0 hsum_pos

/-! ### Repaired Spherical Jung Theorem (Dekster 1995) -/

private lemma exists_pair_dist_sq_ge_of_zero_mem_convexHull {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hKsph : K ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {kmax : ℕ}
    (hfin_bound : ∀ {ι : Type} [Fintype ι] (z : ι → EuclideanSpace ℝ (Fin (n + 1)))
      (c : ι → ℝ), Set.range z ⊆ K → AffineIndependent ℝ z → (∀ i, 0 < c i) →
      ∑ i, c i = 1 → ∑ i, c i • z i = 0 →
      Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ kmax)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ convexHull ℝ K) :
    ∃ x ∈ K, ∃ y ∈ K, 2 + 2 / (kmax : ℝ) ≤ dist x y ^ 2 := by
  classical
  obtain ⟨ι, hι, z, c, hzK, haff, hc_pos, hc_sum, hsum0⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0
  let _ : Fintype ι := hι
  have hz_norm : ∀ i, ‖z i‖ = 1 := fun i ↦
    mem_sphere_zero_iff_norm.mp (hKsph (hzK (Set.mem_range_self i)))
  have hcard_ge2 : 2 ≤ Fintype.card ι := by
    by_contra hlt
    have hle1 : Fintype.card ι ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0c | h1c
    · have hemp : (Finset.univ : Finset ι) = ∅ := Finset.card_eq_zero.mp h0c
      rw [hemp, Finset.sum_empty] at hc_sum
      exact zero_ne_one hc_sum
    · have hcard1 : Fintype.card ι = 1 := by omega
      obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hcard1
      have hca : c a = 1 := by
        rw [← hc_sum]
        exact (Finset.sum_eq_single a (fun b _ hb ↦ absurd (ha b) hb)
          (fun h ↦ absurd (Finset.mem_univ a) h)).symm
      have hza : (∑ i : ι, c i • z i) = c a • z a :=
        Finset.sum_eq_single a (fun b _ hb ↦ absurd (ha b) hb)
          (fun h ↦ absurd (Finset.mem_univ a) h)
      rw [hsum0, hca, one_smul] at hza
      have hn1 := hz_norm a
      rw [← hza, norm_zero] at hn1
      exact zero_ne_one hn1
  generalize hk_def : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) = k
  have hk_eq : Fintype.card ι = k + 1 := by
    have hfr := haff.finrank_vectorSpan (by omega : Fintype.card ι = (Fintype.card ι - 1) + 1)
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le_kmax : k ≤ kmax := hk_def ▸ hfin_bound z c hzK haff hc_pos hc_sum hsum0
  have huniv_ne : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ c huniv_ne
  have herase_ne : (Finset.univ.erase i₀).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega)
  obtain ⟨i₁, hi₁_er, hi₁_max⟩ := Finset.exists_max_image (Finset.univ.erase i₀) c herase_ne
  have hi₁_ne_i₀ : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_er).1
  have hex_pair : ∃ i j : ι, i ≠ j ∧ ⟪z i, z j⟫ ≤ -(1 : ℝ) / (k : ℝ) := by
    by_contra hnone
    push Not at hnone
    have h0_inner : ∑ i : ι, c i * ⟪z i, z i₁⟫ = 0 := by
      simpa [sum_inner, real_inner_smul_left] using congr_arg (fun v ↦ ⟪v, z i₁⟫) hsum0
    let Rset : Finset ι := (Finset.univ.erase i₀).erase i₁
    have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ c i * ⟪z i, z i₁⟫)
      (Finset.mem_univ i₀)).symm
    have hsplit2 := (Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ c i * ⟪z i, z i₁⟫)
      hi₁_er).symm
    have hself : ⟪z i₁, z i₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz_norm i₁, one_pow]
    have hR_card : (Rset.card : ℝ) = (k : ℝ) - 1 := by
      have hcR : Rset.card = k - 1 := by
        rw [Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ]
        omega
      rw [hcR, Nat.cast_sub hk1, Nat.cast_one]
    have hR_term : ∀ i ∈ Rset, -(c i₁ / (k : ℝ)) ≤ c i * ⟪z i, z i₁⟫ := fun i hiR ↦ by
      have hi_ne_i₁ : i ≠ i₁ := (Finset.mem_erase.mp hiR).1
      have hi_er₀ : i ∈ Finset.univ.erase i₀ := Finset.mem_of_mem_erase hiR
      have hci_le : c i ≤ c i₁ := hi₁_max i hi_er₀
      have hci_pos : 0 ≤ c i := (hc_pos i).le
      have hgt : -(1 : ℝ) / (k : ℝ) ≤ ⟪z i, z i₁⟫ := (hnone i i₁ hi_ne_i₁).le
      by_cases hsign : 0 ≤ ⟪z i, z i₁⟫
      · exact (neg_nonpos.mpr (div_nonneg (hc_pos i₁).le hk_pos.le)).trans
          (mul_nonneg hci_pos hsign)
      · have hneg : 0 ≤ -⟪z i, z i₁⟫ := by linarith
        have h1 : c i * (-⟪z i, z i₁⟫) ≤ c i₁ * (1 / (k : ℝ)) :=
          (mul_le_mul_of_nonneg_right hci_le hneg).trans
            (mul_le_mul_of_nonneg_left (by rw [neg_div] at hgt; linarith) (hc_pos i₁).le)
        linarith [show c i₁ * (1 / (k : ℝ)) = c i₁ / (k : ℝ) by ring]
    have hR_sum : ((k : ℝ) - 1) * (-(c i₁ / (k : ℝ))) ≤ ∑ i ∈ Rset, c i * ⟪z i, z i₁⟫ := by
      calc ((k : ℝ) - 1) * (-(c i₁ / (k : ℝ)))
          = ∑ _ ∈ Rset, -(c i₁ / (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hR_card]
        _ ≤ ∑ i ∈ Rset, c i * ⟪z i, z i₁⟫ := Finset.sum_le_sum hR_term
    have hi₀_gt : -(c i₁ / (k : ℝ)) < c i₀ * ⟪z i₀, z i₁⟫ := by
      have hgt0 : -(1 : ℝ) / (k : ℝ) < ⟪z i₀, z i₁⟫ := hnone i₀ i₁ hi₁_ne_i₀.symm
      have hmul : c i₀ * (-(1 : ℝ) / (k : ℝ)) < c i₀ * ⟪z i₀, z i₁⟫ :=
        mul_lt_mul_of_pos_left hgt0 (hc_pos i₀)
      have hle01 : -(c i₁ / (k : ℝ)) ≤ c i₀ * (-(1 : ℝ) / (k : ℝ)) := by
        have h := div_le_div_of_nonneg_right (hi₀_min i₁ (Finset.mem_univ i₁)) hk_pos.le
        linarith [show c i₀ * (-(1 : ℝ) / (k : ℝ)) = -(c i₀ / (k : ℝ)) by ring]
      exact hle01.trans_lt hmul
    have hrem : c i₁ * ⟪z i₁, z i₁⟫ + ((k : ℝ) - 1) * (-(c i₁ / (k : ℝ))) = c i₁ / (k : ℝ) := by
      rw [hself]; field_simp; ring
    have hsum_eq : ∑ i : ι, c i * ⟪z i, z i₁⟫ =
        c i₀ * ⟪z i₀, z i₁⟫ + (c i₁ * ⟪z i₁, z i₁⟫ + ∑ i ∈ Rset, c i * ⟪z i, z i₁⟫) :=
      hsplit1.trans (congrArg (c i₀ * ⟪z i₀, z i₁⟫ + ·) hsplit2)
    linarith
  obtain ⟨i, j, hij, hinner⟩ := hex_pair
  have hinner_z : ⟪z i, z j⟫ ≤ -(1 : ℝ) / (kmax : ℝ) := by
    refine hinner.trans ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hk_le_kmax)
  refine ⟨z i, hzK (Set.mem_range_self i), z j, hzK (Set.mem_range_self j), ?_⟩
  rw [dist_eq_norm, norm_sub_sq_real, hz_norm i, hz_norm j, one_pow]
  calc 2 + 2 / (kmax : ℝ)
      = 1 - 2 * (-(1 : ℝ) / (kmax : ℝ)) + 1 := by ring
    _ ≤ 1 - 2 * ⟪z i, z j⟫ + 1 := by linarith

private lemma diam_closure_coe_le_of_sphericalDist_le {d : ℕ}
    {H : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} {s : ℝ} (hs : 0 ≤ s)
    (hsin : ∀ x ∈ H, ∀ y ∈ H, Real.sin (Metric.sphericalDist x y / 2) ≤ s) :
    Metric.diam (closure
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1))) '' H)) ≤ 2 * s := by
  rw [Metric.diam_closure]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [dist_eq_norm,
    InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y),
    ← Metric.sphericalDist_eq_angle]
  linarith [hsin x hx y hy]

private lemma dekster_sphere_ball_core {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : R ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    {H : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)} (hHne : H.Nonempty)
    (hdiam : ∀ x ∈ H, ∀ y ∈ H,
      Metric.sphericalDist x y ≤ 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R))
    (h0_not : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉
      convexHull ℝ (closure (((↑) : _ → EuclideanSpace ℝ (Fin (d + 1))) '' H))) :
    ∃ u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ x ∈ H, Metric.sphericalDist u₀ x ≤ R := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let K : Set E := closure (((↑) : Metric.sphere (0 : E) 1 → E) '' H)
  have hKne : K.Nonempty := (hHne.image _).closure
  have hKsph : K ⊆ Metric.sphere (0 : E) 1 :=
    closure_minimal (Set.image_subset_iff.mpr fun x _ ↦ x.2) Metric.isClosed_sphere
  have hKcomp : IsCompact K :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure hKsph
  have hsin_theta_pos : 0 < Real.sin (theta d / 2) := sin_theta_div_two_pos hd
  have hsin_theta_le1 : Real.sin (theta d / 2) ≤ 1 := Real.sin_le_one _
  have hsin_R_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR.1 (by linarith [hR.2, Real.pi_pos])
  have hprod_mem : Real.sin (theta d / 2) * Real.sin R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hsin_theta_pos.le hsin_R_pos.le, by nlinarith [Real.sin_le_one R]⟩
  let D : ℝ := 2 * Real.sin (theta d / 2) * Real.sin R
  have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
  have hdiam_K : Metric.diam K ≤ D := by
    rw [show D = 2 * (Real.sin (theta d / 2) * Real.sin R) by dsimp [D]; ring]
    refine diam_closure_coe_le_of_sphericalDist_le hprod_mem.1 fun x hx y hy ↦ ?_
    calc Real.sin (Metric.sphericalDist x y / 2)
        ≤ Real.sin (Real.arcsin (Real.sin (theta d / 2) * Real.sin R)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, Metric.sphericalDist_nonneg x y])
            (Real.arcsin_le_pi_div_two _) (by linarith [hdiam x hx y hy])
      _ = Real.sin (theta d / 2) * Real.sin R :=
          Real.sin_arcsin (by linarith [hprod_mem.1]) hprod_mem.2
  let c : E := Metric.circumcenter hKne hKcomp.isBounded
  let RE : ℝ := Metric.circumradius K c
  have hc_contact : c ∈ convexHull ℝ (Metric.circumcenterContactSet K c) :=
    (Metric.eq_circumcenter_iff_mem_convexHull_circumcenterContactSet hKne hKcomp).mp rfl
  have hc_mem : c ∈ convexHull ℝ K :=
    convexHull_mono (fun _ hx ↦ (Metric.mem_circumcenterContactSet.mp hx).1) hc_contact
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0K : (0 : E) ∈ convexHull ℝ K := hc0 ▸ hc_mem
    exact h0_not h0K
  obtain ⟨ι, hι, z, w, hz_sub, _, hw_pos, hw_sum, hsum_c⟩ :=
    eq_pos_convex_span_of_mem_convexHull hc_contact
  let _ : Fintype ι := hι
  have hz_norm : ∀ i, ‖z i‖ = 1 := fun i ↦
    mem_sphere_zero_iff_norm.mp (hKsph (Metric.mem_circumcenterContactSet.mp
      (hz_sub (Set.mem_range_self i))).1)
  have hz_dist : ∀ i, dist c (z i) = RE := fun i ↦
    (Metric.mem_circumcenterContactSet.mp (hz_sub (Set.mem_range_self i))).2
  have hz_inner_eq : ∀ i, 2 * ⟪z i, c⟫ = 1 + ‖c‖ ^ 2 - RE ^ 2 := fun i ↦ by
    have hsq : ‖z i - c‖ ^ 2 = RE ^ 2 := by rw [← dist_eq_norm, dist_comm, hz_dist i]
    rw [norm_sub_sq_real, hz_norm i, one_pow] at hsq
    linarith
  have hc_sq_add_RE : ‖c‖ ^ 2 + RE ^ 2 = 1 := by
    have h1 : ∑ i : ι, w i * (2 * ⟪z i, c⟫) = ∑ i : ι, w i * (1 + ‖c‖ ^ 2 - RE ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hz_inner_eq i]
    have hlhs : ∑ i : ι, w i * (2 * ⟪z i, c⟫) = 2 * ‖c‖ ^ 2 := by
      calc ∑ i : ι, w i * (2 * ⟪z i, c⟫)
          = 2 * ∑ i : ι, ⟪w i • z i, c⟫ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left]; ring
        _ = 2 * ⟪∑ i : ι, w i • z i, c⟫ := by rw [sum_inner]
        _ = 2 * ‖c‖ ^ 2 := by rw [hsum_c, real_inner_self_eq_norm_sq]
    have hrhs : ∑ i : ι, w i * (1 + ‖c‖ ^ 2 - RE ^ 2) = 1 + ‖c‖ ^ 2 - RE ^ 2 := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith
  have hz_orth : ∀ i, ⟪z i - c, c⟫ = 0 := fun i ↦ by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [hz_inner_eq i, hc_sq_add_RE]
  let S₀ : Set E := Metric.circumcenterContactSet K c ∩ {y : E | ⟪y - c, c⟫ = 0}
  let W : Submodule ℝ E := (ℝ ∙ c)ᗮ
  let T : Set W := Submodule.subtype W ⁻¹' ((-c) +ᵥ S₀)
  have hS₀_comp : IsCompact S₀ := by
    have hcomp_cont : IsCompact (Metric.circumcenterContactSet K c) :=
      hKcomp.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
    exact hcomp_cont.inter_right
      (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  have hz_mem_S₀ : ∀ i, z i ∈ S₀ := fun i ↦ ⟨hz_sub (Set.mem_range_self i), hz_orth i⟩
  have hT_ne : T.Nonempty := by
    have hne_ι : Nonempty ι := by
      by_contra h_emp; have : IsEmpty ι := not_nonempty_iff.mp h_emp; simp at hw_sum
    let i₀ := Classical.arbitrary ι
    refine ⟨⟨z i₀ - c, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hz_orth i₀)⟩, ?_⟩
    change z i₀ - c ∈ (-c) +ᵥ S₀
    rw [Set.mem_vadd_set]; refine ⟨z i₀, hz_mem_S₀ i₀, by simp [sub_eq_add_neg, add_comm]⟩
  have hT_eq_range :
      T = Set.range (fun s : S₀ ↦
        (⟨s.1 - c, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr s.2.2⟩ : W)) := by
    ext t
    constructor
    · intro ht
      have ht' : (t : E) ∈ (-c) +ᵥ S₀ := ht
      obtain ⟨s, hs, hts⟩ := Set.mem_vadd_set.mp ht'
      refine ⟨⟨s, hs⟩, ?_⟩
      ext1
      simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using hts
    · rintro ⟨⟨s, hs⟩, rfl⟩
      change s - c ∈ (-c) +ᵥ S₀
      rw [Set.mem_vadd_set]
      exact ⟨s, hs, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
  have hT_comp : IsCompact T := by
    have : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀_comp
    rw [hT_eq_range]
    exact isCompact_range
      (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _)
  have hT_dist : ∀ t ∈ T, dist (0 : W) t = RE := fun t ht ↦ by
    change dist (0 : E) (t : E) = RE
    obtain ⟨s, hs, hts⟩ := Set.mem_vadd_set.mp (ht : (t : E) ∈ (-c) +ᵥ S₀)
    have hts' : -c + s = (t : E) := by simpa [vadd_eq_add] using hts
    calc dist (0 : E) (t : E)
        = ‖(t : E)‖ := by simp [dist_eq_norm]
      _ = ‖-c + s‖ := by rw [← hts']
      _ = ‖c - s‖ := by rw [show -c + s = -(c - s) by abel, norm_neg]
      _ = dist c s := (dist_eq_norm c s).symm
      _ = RE := hs.1.2
  have hT_rad : Metric.circumradius T (0 : W) = RE := by
    refine le_antisymm (Metric.circumradius_le hT_ne fun t ht ↦ (hT_dist t ht).le) ?_
    obtain ⟨t₀, ht₀⟩ := hT_ne
    simpa only [hT_dist t₀ ht₀] using Metric.dist_le_circumradius hT_comp.isBounded ht₀ (0 : W)
  have h0_T_hull : (0 : W) ∈ convexHull ℝ T := by
    refine mem_convexHull_of_exists_fintype w
      (fun i ↦ ⟨z i - c, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hz_orth i)⟩)
      (fun i ↦ (hw_pos i).le) hw_sum (fun i ↦ ?_) ?_
    · change z i - c ∈ (-c) +ᵥ S₀
      rw [Set.mem_vadd_set]; exact ⟨z i, hz_mem_S₀ i, by simp [sub_eq_add_neg, add_comm]⟩
    · ext1
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [SetLike.val_smul, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hw_sum, one_smul, hsum_c, sub_self]
  have h0_T_contact : (0 : W) ∈ convexHull ℝ (Metric.circumcenterContactSet T (0 : W)) := by
    have hsub : T ⊆ Metric.circumcenterContactSet T (0 : W) :=
      fun t ht ↦ ⟨ht, hT_rad ▸ hT_dist t ht⟩
    exact convexHull_mono hsub h0_T_hull
  have h0_eq_cc : (0 : W) = Metric.circumcenter hT_ne hT_comp.isBounded :=
    (Metric.eq_circumcenter_iff_mem_convexHull_circumcenterContactSet hT_ne hT_comp).mpr
      h0_T_contact
  have hjung := Metric.jung_sq_le hT_ne hT_comp.isBounded
  rw [← h0_eq_cc, hT_rad] at hjung
  have hfin_W : Module.finrank ℝ W = d := by
    have h := (ℝ ∙ c).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hc_ne, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ W = d + 1 at h
    omega
  have hdiam_T_le : Metric.diam T ≤ D := by
    refine Metric.diam_le_of_forall_dist_le hD_nonneg fun t₁ ht₁ t₂ ht₂ ↦ ?_
    obtain ⟨s₁, hs₁, hts₁⟩ := Set.mem_vadd_set.mp (ht₁ : (t₁ : E) ∈ (-c) +ᵥ S₀)
    obtain ⟨s₂, hs₂, hts₂⟩ := Set.mem_vadd_set.mp (ht₂ : (t₂ : E) ∈ (-c) +ᵥ S₀)
    have hts₁' : -c + s₁ = (t₁ : E) := by simpa [vadd_eq_add] using hts₁
    have hts₂' : -c + s₂ = (t₂ : E) := by simpa [vadd_eq_add] using hts₂
    have hdeq : dist t₁ t₂ = dist s₁ s₂ := by
      change dist (t₁ : E) (t₂ : E) = dist s₁ s₂
      rw [← hts₁', ← hts₂', dist_add_left]
    rw [hdeq]
    exact (Metric.dist_le_diam_of_mem hKcomp.isBounded hs₁.1.1 hs₂.1.1).trans hdiam_K
  have hjung_d : 2 * ((d : ℝ) + 1) * RE ^ 2 ≤ (d : ℝ) * D ^ 2 := by
    rw [hfin_W] at hjung
    exact hjung.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.diam_nonneg hdiam_T_le 2) (Nat.cast_nonneg d))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsin_theta_sq : Real.sin (theta d / 2) ^ 2 = ((d : ℝ) + 1) / (2 * (d : ℝ)) := by
    rw [sin_theta_div_two hd, Real.sq_sqrt (by positivity)]
  have hD_sq : (d : ℝ) * D ^ 2 = 2 * ((d : ℝ) + 1) * Real.sin R ^ 2 := by
    dsimp [D]
    calc (d : ℝ) * (2 * Real.sin (theta d / 2) * Real.sin R) ^ 2
        = 4 * (d : ℝ) * Real.sin (theta d / 2) ^ 2 * Real.sin R ^ 2 := by ring
      _ = 4 * (d : ℝ) * (((d : ℝ) + 1) / (2 * (d : ℝ))) * Real.sin R ^ 2 := by rw [hsin_theta_sq]
      _ = 2 * ((d : ℝ) + 1) * Real.sin R ^ 2 := by field_simp; ring
  have hRE_sq_le : RE ^ 2 ≤ Real.sin R ^ 2 := by
    rw [hD_sq] at hjung_d
    exact le_of_mul_le_mul_left hjung_d (by positivity)
  have hcos_R_pos : 0 < Real.cos R :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hR.1, Real.pi_pos], hR.2⟩
  have hc_ge_cos : Real.cos R ≤ ‖c‖ := by
    have hsq : Real.cos R ^ 2 ≤ ‖c‖ ^ 2 := by linarith [Real.sin_sq_add_cos_sq R, hc_sq_add_RE]
    exact (sq_le_sq₀ hcos_R_pos.le (norm_nonneg c)).mp hsq
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let u₀ : Metric.sphere (0 : E) 1 := ⟨‖c‖⁻¹ • c, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne']⟩
  refine ⟨u₀, fun x hx ↦ ?_⟩
  have hxK : (x : E) ∈ K := subset_closure (Set.mem_image_of_mem _ hx)
  have hx_dist : dist c (x : E) ≤ RE := Metric.dist_le_circumradius hKcomp.isBounded hxK c
  have hx_dist_sq : ‖(x : E) - c‖ ^ 2 ≤ RE ^ 2 := by
    rw [← dist_eq_norm, dist_comm]; exact pow_le_pow_left₀ dist_nonneg hx_dist 2
  have hx_inner_c : ‖c‖ ^ 2 ≤ ⟪(x : E), c⟫ := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow] at hx_dist_sq
    linarith [hc_sq_add_RE]
  have hx_inner_u₀ : Real.cos R ≤ ⟪(u₀ : E), (x : E)⟫ := by
    rw [real_inner_comm]
    change Real.cos R ≤ ⟪(x : E), ‖c‖⁻¹ • c⟫
    rw [real_inner_smul_right]
    have hdiv : ‖c‖ ≤ ‖c‖⁻¹ * ⟪(x : E), c⟫ := by
      calc ‖c‖ = ‖c‖⁻¹ * ‖c‖ ^ 2 := by field_simp
        _ ≤ ‖c‖⁻¹ * ⟪(x : E), c⟫ := mul_le_mul_of_nonneg_left hx_inner_c (inv_nonneg.mpr hc_pos.le)
    exact hc_ge_cos.trans hdiv
  rw [← Metric.cos_sphericalDist] at hx_inner_u₀
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hR.1.le, by linarith [hR.2, Real.pi_pos]⟩
    ⟨Metric.sphericalDist_nonneg u₀ x, Metric.sphericalDist_le_pi u₀ x⟩).mp hx_inner_u₀

/-- Repaired Dekster spherical Jung theorem (hemisphere form):
for `d ≥ 1` and `R ∈ (0, π / 2)`, if `H ⊆ S^d` lies in a closed hemisphere
`closedHemisphere (u : _)` and satisfies
`∀ x y ∈ H, sphericalDist x y ≤ 2 * arcsin (sin (theta d / 2) * sin R)`,
then `H` is contained in a closed spherical ball of radius `R` on `S^d`. -/
theorem dekster_sphere_ball_of_mem_closedHemisphere {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : R ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    {H : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hHhemi : H ⊆ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin (d + 1))))
    (hdiam : ∀ x ∈ H, ∀ y ∈ H,
      Metric.sphericalDist x y ≤ 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R)) :
    ∃ u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ x ∈ H, Metric.sphericalDist u₀ x ≤ R := by
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · exact ⟨u, by simp⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let K : Set E := closure (((↑) : Metric.sphere (0 : E) 1 → E) '' H)
  have hKsph : K ⊆ Metric.sphere (0 : E) 1 :=
    closure_minimal (Set.image_subset_iff.mpr fun x _ ↦ x.2) Metric.isClosed_sphere
  have hKcomp : IsCompact K :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure hKsph
  have hKhemi : ∀ z ∈ K, 0 ≤ ⟪z, (u : E)⟫ := by
    have hclosed : IsClosed {z : E | 0 ≤ ⟪z, (u : E)⟫} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hclosed
    rintro _ ⟨x, hx, rfl⟩
    exact Metric.mem_closedHemisphere.mp (hHhemi hx)
  have hsin_theta_pos : 0 < Real.sin (theta d / 2) := sin_theta_div_two_pos hd
  have hsin_theta_le1 : Real.sin (theta d / 2) ≤ 1 := Real.sin_le_one _
  have hsin_R_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR.1 (by linarith [hR.2, Real.pi_pos])
  have hsin_R_lt1 : Real.sin R < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [hR.1, Real.pi_pos], hR.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hR.2
  have hprod_mem : Real.sin (theta d / 2) * Real.sin R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hsin_theta_pos.le hsin_R_pos.le, by nlinarith [Real.sin_le_one R]⟩
  let D : ℝ := 2 * Real.sin (theta d / 2) * Real.sin R
  have hKdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D := by
    have hdiam_K : Metric.diam K ≤ D := by
      rw [show D = 2 * (Real.sin (theta d / 2) * Real.sin R) by dsimp [D]; ring]
      refine diam_closure_coe_le_of_sphericalDist_le hprod_mem.1 fun x hx y hy ↦ ?_
      calc Real.sin (Metric.sphericalDist x y / 2)
          ≤ Real.sin (Real.arcsin (Real.sin (theta d / 2) * Real.sin R)) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, Metric.sphericalDist_nonneg x y])
              (Real.arcsin_le_pi_div_two _) (by linarith [hdiam x hx y hy])
        _ = Real.sin (theta d / 2) * Real.sin R :=
            Real.sin_arcsin (by linarith [hprod_mem.1]) hprod_mem.2
    exact fun x hx y hy ↦ (Metric.dist_le_diam_of_mem hKcomp.isBounded hx hy).trans hdiam_K
  have h0_not : (0 : E) ∉ convexHull ℝ K := by
    intro h0
    have hu_ne : (u : E) ≠ 0 := fun h ↦ by
      have hn := norm_eq_of_mem_sphere u; rw [h, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨x, hxK, y, hyK, hdist_sq⟩ := exists_pair_dist_sq_ge_of_zero_mem_convexHull hKsph
      (fun {ι} _ z c hzK _ hc_pos _ hsum0 ↦ by
        have h0u : ∑ i : ι, c i * ⟪z i, (u : E)⟫ = 0 := by
          have := congr_arg (fun v ↦ ⟪v, (u : E)⟫) hsum0
          simpa [sum_inner, real_inner_smul_left] using this
        have hz_orth : ∀ i : ι, ⟪z i, (u : E)⟫ = 0 := fun i ↦
          (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            mul_nonneg (hc_pos j).le (hKhemi (z j) (hzK (Set.mem_range_self j)))).mp h0u
            i (Finset.mem_univ i))).resolve_left (hc_pos i).ne'
        have hle_orth : vectorSpan ℝ (Set.range z) ≤ (ℝ ∙ (u : E))ᗮ := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          change ⟪z i - z j, (u : E)⟫ = 0
          rw [inner_sub_left, hz_orth i, hz_orth j, sub_self]
        have hfin_orth : Module.finrank ℝ (ℝ ∙ (u : E))ᗮ = d := by
          have h := (ℝ ∙ (u : E)).finrank_add_finrank_orthogonal
          rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h
          change 1 + Module.finrank ℝ (ℝ ∙ (u : E))ᗮ = d + 1 at h
          omega
        exact (Submodule.finrank_mono hle_orth).trans_eq hfin_orth) h0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h4sin_eq : 4 * Real.sin (theta d / 2) ^ 2 = 2 + 2 / (d : ℝ) := by
      rw [sin_theta_div_two hd, Real.sq_sqrt (by positivity)]; field_simp; ring
    have hdist_le : dist x y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg (hKdiam x hxK y hyK) 2
    have hD_lt : D ^ 2 < 4 * Real.sin (theta d / 2) ^ 2 := by
      dsimp [D]
      have hsq : Real.sin R ^ 2 < 1 := by nlinarith [hsin_R_pos, hsin_R_lt1]
      have hpos : 0 < 4 * Real.sin (theta d / 2) ^ 2 := by positivity
      calc (2 * Real.sin (theta d / 2) * Real.sin R) ^ 2
          = (4 * Real.sin (theta d / 2) ^ 2) * Real.sin R ^ 2 := by ring
        _ < (4 * Real.sin (theta d / 2) ^ 2) * 1 := mul_lt_mul_of_pos_left hsq hpos
        _ = 4 * Real.sin (theta d / 2) ^ 2 := mul_one _
    linarith
  exact dekster_sphere_ball_core hd hR hHne hdiam h0_not

/-- Repaired Dekster spherical Jung theorem (small-diameter form):
for `d ≥ 1` and `R ∈ (0, π / 2)`, if `H ⊆ S^d` satisfies the Dekster diameter
bound `∀ x y ∈ H, sphericalDist x y ≤ 2 * arcsin (sin (theta d / 2) * sin R)` and has
spherical diameter strictly below `theta (d + 1)`, then `H` is contained in a closed spherical ball
of radius `R` on `S^d` without assuming a hemisphere containment hypothesis. -/
theorem dekster_sphere_ball_of_sphericalDist_lt {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : R ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    {H : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (hsmall : ∃ δ < theta (d + 1), ∀ x ∈ H, ∀ y ∈ H, Metric.sphericalDist x y ≤ δ)
    (hdiam : ∀ x ∈ H, ∀ y ∈ H,
      Metric.sphericalDist x y ≤ 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin R)) :
    ∃ u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ x ∈ H, Metric.sphericalDist u₀ x ≤ R := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · exact ⟨⟨EuclideanSpace.single 0 (1 : ℝ),
      by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩, by simp⟩
  let K : Set E := closure (((↑) : Metric.sphere (0 : E) 1 → E) '' H)
  have hKsph : K ⊆ Metric.sphere (0 : E) 1 :=
    closure_minimal (Set.image_subset_iff.mpr fun x _ ↦ x.2) Metric.isClosed_sphere
  have hKcomp : IsCompact K :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure hKsph
  obtain ⟨δ, hδ_lt, hδ_bound⟩ := hsmall
  have hδ_nonneg : 0 ≤ δ := by
    obtain ⟨x₀, hx₀⟩ := hHne
    simpa only [Metric.sphericalDist_self] using hδ_bound x₀ hx₀ x₀ hx₀
  have hsin_δ_nonneg : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hδ_lt.le.trans (theta_le_pi (d + 1)), Real.pi_pos])
  let D : ℝ := 2 * Real.sin (δ / 2)
  have hdiam_K : Metric.diam K ≤ D :=
    diam_closure_coe_le_of_sphericalDist_le hsin_δ_nonneg fun x hx y hy ↦
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, Metric.sphericalDist_nonneg x y])
        (by linarith [theta_le_pi (d + 1)]) (by linarith [hδ_bound x hx y hy])
  have h0_not : (0 : E) ∉ convexHull ℝ K := by
    intro h0
    obtain ⟨x, hxK, y, hyK, hdist_sq⟩ := exists_pair_dist_sq_ge_of_zero_mem_convexHull hKsph
      (fun {ι} _ z _ _ _ _ _ _ ↦
        (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) h0
    have hdist_le : dist x y ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ dist_nonneg ((Metric.dist_le_diam_of_mem hKcomp.isBounded hxK hyK).trans
        hdiam_K) 2
    have hsin_lt : Real.sin (δ / 2) < Real.sin (theta (d + 1) / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [theta_le_pi (d + 1)]⟩
        ⟨by linarith [theta_nonneg (d + 1), Real.pi_pos], by linarith [theta_le_pi (d + 1)]⟩
        (by linarith)
    have hD_lt : D ^ 2 < 4 * Real.sin (theta (d + 1) / 2) ^ 2 := by
      dsimp [D]
      have hsq : Real.sin (δ / 2) ^ 2 < Real.sin (theta (d + 1) / 2) ^ 2 := by nlinarith
      linarith
    have h4sin_eq : 4 * Real.sin (theta (d + 1) / 2) ^ 2 = 2 + 2 / ((d + 1 : ℕ) : ℝ) := by
      rw [sin_theta_div_two (by omega : 1 ≤ d + 1), Real.sq_sqrt (by positivity)]
      have : (0 : ℝ) < (d + 1 : ℕ) := by positivity
      field_simp; ring
    push_cast at h4sin_eq hdist_sq
    linarith
  exact dekster_sphere_ball_core hd hR hHne hdiam h0_not

/-! ### Polytope Cardinality Bound -/

private lemma toSphere_orthogonal_singleton_eq_zero {d : ℕ} {w : EuclideanSpace ℝ (Fin (d + 1))}
    (hw : w ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), w⟫ = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let W : Submodule ℝ E := (ℝ ∙ w)ᗮ
  let S : Set (Metric.sphere (0 : E) 1) := {x | ⟪(x : E), w⟫ = 0}
  have hS_closed : IsClosed S := isClosed_eq (continuous_subtype_val.inner continuous_const)
    continuous_const
  rw [Measure.toSphere_apply' volume hS_closed.measurableSet]
  have hsub : Set.Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' S) ⊆ (W : Set E) := by
    rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
      hx, mul_zero]
  have hW_ne : W ≠ ⊤ := by
    intro htop
    have hw_mem : w ∈ W := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hw_mem
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_mem))
  have hvol0 : volume (Set.Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' S)) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume W hW_ne)
  rw [hvol0, mul_zero]

private lemma toSphere_biUnion_eq_sum_of_aeDisjoint {α β : Type*} [MeasurableSpace α]
    (σ : Measure α) (s : Finset β)
    (B : β → Set α) (hB_meas : ∀ v, MeasurableSet (B v))
    (hdisj : ∀ ⦃v₁ v₂ : β⦄, v₁ ∈ s → v₂ ∈ s → v₁ ≠ v₂ → σ (B v₁ ∩ B v₂) = 0) :
    ∑ v ∈ s, σ (B v) = σ (⋃ v ∈ s, B v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hdisj_t : ∀ ⦃v₁ v₂ : β⦄, v₁ ∈ t → v₂ ∈ t → v₁ ≠ v₂ → σ (B v₁ ∩ B v₂) = 0 :=
      fun v₁ v₂ hv₁ hv₂ hne ↦ hdisj (Finset.mem_insert_of_mem hv₁)
        (Finset.mem_insert_of_mem hv₂) hne
    have hU_meas : MeasurableSet (⋃ v ∈ t, B v) :=
      Finset.measurableSet_biUnion t fun v _ ↦ hB_meas v
    have hinter_eq : B a ∩ (⋃ v ∈ t, B v) = ⋃ v ∈ t, (B a ∩ B v) := by
      ext x; simp
    have hinter0 : σ (B a ∩ (⋃ v ∈ t, B v)) = 0 := by
      rw [hinter_eq]
      refine le_antisymm ?_ zero_le
      calc σ (⋃ v ∈ t, (B a ∩ B v))
          ≤ ∑ v ∈ t, σ (B a ∩ B v) := measure_biUnion_finset_le t _
        _ = 0 := Finset.sum_eq_zero fun v hv ↦
            hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hv)
              (fun heq ↦ ha (heq ▸ hv))
    have hadd := measure_union_add_inter (μ := σ) (B a) hU_meas
    have hunion : (B a ∪ ⋃ v ∈ t, B v) = ⋃ v ∈ insert a t, B v := by ext x; simp
    rw [hinter0, add_zero, hunion] at hadd
    rw [Finset.sum_insert ha, ih hdisj_t, ← hadd]

/-- Finite-vertex polytope cardinality bound:
for `d ≥ 1` and `0 < θ < theta d`, if `V ⊆ ℝ^{d + 1}` is a finite set whose convex hull `P` has
nonempty interior and extreme points equal to `V`, and `angleBound V ≤ θ`, then
`V.card ≤ invConeCurvatureBound d θ`. -/
theorem polytope_card_le {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < theta d)
    {V : Finset (EuclideanSpace ℝ (Fin (d + 1)))}
    (hV_int : (interior (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (d + 1)))))).Nonempty)
    (hV_ext : (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (d + 1))))).extremePoints ℝ = V)
    (hangle : angleBound (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≤ θ) :
    (V.card : ℝ) ≤ invConeCurvatureBound d θ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let P : Set E := convexHull ℝ (V : Set E)
  have hP : Convex.IsPolytope P := ⟨V, rfl⟩
  have hη : eta d θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := eta_mem_Ioo hd hθ₀ hθ
  have hθ_eq : θ = 2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin (eta d θ)) :=
    (two_mul_arcsin_sin_theta_mul_sin_eta hd hθ₀.le hθ.le).symm
  have hcone_cover : ∀ v ∈ V, ∃ u : Metric.sphere (0 : E) 1,
      ∀ z ∈ V, z - v ∈ cone (u : E) (eta d θ) := by
    intro v hvV
    have hvP : v ∈ P := subset_convexHull ℝ (V : Set E) hvV
    have hv_ext : v ∈ P.extremePoints ℝ := hV_ext.symm ▸ hvV
    have hmin_face : Convex.minimalFace P v = {v} :=
      (Convex.minimalFace_eq_singleton_iff hP hvP).mpr hv_ext
    have hv_face : Convex.IsFace P ({v} : Set E) := hmin_face ▸ Convex.isFace_minimalFace hP hvP
    obtain ⟨u_exp, hu_exp⟩ :=
      (Convex.isFace_iff_exists_supportFaceSet (Set.singleton_nonempty v)).mp hv_face
    have hV_diff_ne : (∃ z ∈ V, z ≠ v) := by
      by_contra hnone; push Not at hnone
      have hV_sub : (V : Set E) ⊆ {v} := fun z hz ↦ Set.mem_singleton_iff.mpr (hnone z hz)
      have hP_sub : P ⊆ {v} := convexHull_min hV_sub (convex_singleton v)
      obtain ⟨p, hp_int⟩ := hV_int
      have hnb := mem_interior_iff_mem_nhds.mp hp_int
      have hp_eq : p = v := Set.mem_singleton_iff.mp (hP_sub (interior_subset hp_int))
      subst hp_eq
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnb
      let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
      have he₀_norm : ‖e₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))).norm_eq_one 0
      let q : E := p + (r / 2) • e₀
      have hq_ball : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
        linarith
      have hq_eq : q = p := Set.mem_singleton_iff.mp (hP_sub (hr_ball hq_ball))
      have h0 : (r / 2) • e₀ = 0 := by simpa [q] using congr_arg (· - p) hq_eq
      rcases smul_eq_zero.mp h0 with hr0 | he0
      · linarith
      · rw [he0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
    have hstrict_sep : ∀ z ∈ V, z ≠ v → 0 < ⟪z - v, -u_exp⟫ := by
      intro z hzV hzv
      have hzP : z ∈ P := subset_convexHull ℝ (V : Set E) hzV
      have hv_supp : v ∈ Convex.supportFaceSet P u_exp := hu_exp ▸ Set.mem_singleton v
      have hz_le : ⟪z, u_exp⟫ ≤ ⟪v, u_exp⟫ := (Convex.mem_supportFaceSet_iff.mp hv_supp).2 z hzP
      have hz_ne_eq : ⟪z, u_exp⟫ ≠ ⟪v, u_exp⟫ := by
        intro heq
        have hz_supp : z ∈ Convex.supportFaceSet P u_exp :=
          Convex.mem_supportFaceSet_iff.mpr ⟨hzP, fun y hyP ↦ heq.symm ▸
            (Convex.mem_supportFaceSet_iff.mp hv_supp).2 y hyP⟩
        rw [← hu_exp, Set.mem_singleton_iff] at hz_supp
        exact hzv hz_supp
      have hlt : ⟪z, u_exp⟫ < ⟪v, u_exp⟫ := lt_of_le_of_ne hz_le hz_ne_eq
      rw [inner_neg_right, inner_sub_left]
      linarith
    have hu_exp_ne : -u_exp ≠ 0 := by
      obtain ⟨z₀, hz₀V, hz₀_ne⟩ := hV_diff_ne
      intro h0
      have hlt := hstrict_sep z₀ hz₀V hz₀_ne
      rw [h0, inner_zero_right] at hlt
      exact lt_irrefl 0 hlt
    have hu_exp_pos : 0 < ‖-u_exp‖ := norm_pos_iff.mpr hu_exp_ne
    let dir : Metric.sphere (0 : E) 1 := ⟨‖-u_exp‖⁻¹ • (-u_exp), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_exp_pos.le),
        inv_mul_cancel₀ hu_exp_pos.ne']⟩
    let H_v : Set (Metric.sphere (0 : E) 1) :=
      {w | ∃ z ∈ V, z ≠ v ∧ (w : E) = ‖z - v‖⁻¹ • (z - v)}
    have hH_hemi : H_v ⊆ Metric.closedHemisphere (dir : E) := by
      rintro w ⟨z, hzV, hzv, hweq⟩
      rw [Metric.mem_closedHemisphere, hweq]
      change 0 ≤ ⟪‖z - v‖⁻¹ • (z - v), ‖-u_exp‖⁻¹ • (-u_exp)⟫
      rw [real_inner_smul_left, real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hstrict_sep z hzV hzv).le)
    have hH_diam : ∀ w₁ ∈ H_v, ∀ w₂ ∈ H_v,
        Metric.sphericalDist w₁ w₂ ≤
          2 * Real.arcsin (Real.sin (theta d / 2) * Real.sin (eta d θ)) := by
      rintro w₁ ⟨z₁, hz₁V, hz₁v, hw₁⟩ w₂ ⟨z₂, hz₂V, hz₂v, hw₂⟩
      rw [← hθ_eq, Metric.sphericalDist_eq_angle, hw₁, hw₂]
      have hz₁_pos : 0 < ‖z₁ - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁v)
      have hz₂_pos : 0 < ‖z₂ - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₂v)
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hz₁_pos),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hz₂_pos)]
      exact (angle_le_angleBound hz₁V hvV hz₂V hz₁v hz₂v).trans hangle
    obtain ⟨u_v, hu_v⟩ :=
      dekster_sphere_ball_of_mem_closedHemisphere hd hη dir hH_hemi hH_diam
    refine ⟨u_v, fun z hzV ↦ ?_⟩
    by_cases hzv : z = v
    · subst hzv; rw [sub_self]; exact zero_mem_cone (u_v : E) (eta d θ)
    · have hz_pos : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzv)
      let w : Metric.sphere (0 : E) 1 := ⟨‖z - v‖⁻¹ • (z - v), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']⟩
      have hw_mem : w ∈ H_v := ⟨z, hzV, hzv, rfl⟩
      have hw_cone : (w : E) ∈ cone (u_v : E) (eta d θ) :=
        (coe_mem_cone_iff_sphericalDist_le u_v w
          ⟨hη.1.le, by linarith [hη.2, Real.pi_pos]⟩).mpr (hu_v w hw_mem)
      have hscaled := smul_mem_cone (norm_nonneg (z - v)) hw_cone
      rwa [show ‖z - v‖ • (w : E) = z - v by
        change ‖z - v‖ • (‖z - v‖⁻¹ • (z - v)) = z - v
        rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]] at hscaled
  choose u_map hu_map using fun v : V ↦ hcone_cover v.1 v.2
  let B : E → Set (Metric.sphere (0 : E) 1) :=
    fun v ↦ {x : Metric.sphere (0 : E) 1 | ∀ z ∈ (V : Set E), ⟪(x : E), z - v⟫ ≤ 0}
  have hB_closed : ∀ v, IsClosed (B v) := fun v ↦ by
    have hBeq : B v =
        ⋂ z ∈ (V : Set E), {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z - v⟫ ≤ 0} := by
      ext x; simp [B]
    rw [hBeq]
    exact isClosed_biInter fun z _ ↦ isClosed_le (continuous_subtype_val.inner continuous_const)
      continuous_const
  let σ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hcurv_le : ∀ v : V,
      coneCurvature d (eta d θ) ≤ (σ Set.univ)⁻¹.toReal * (σ (B v.1)).toReal := by
    intro v
    let A_v : Set (Metric.sphere (0 : E) 1) :=
      {x : Metric.sphere (0 : E) 1 | ∀ z ∈ cone ((u_map v : Metric.sphere (0 : E) 1) : E)
        (eta d θ), ⟪(x : E), z⟫ ≤ 0}
    have hAB : A_v ⊆ B v.1 := fun x hx z hzV ↦ hx (z - v.1) (hu_map v z hzV)
    have hu_ne : ((u_map v : Metric.sphere (0 : E) 1) : E) ≠ 0 := fun h ↦ by
      have hn := norm_eq_of_mem_sphere (u_map v); rw [h, norm_zero] at hn; exact zero_ne_one hn
    rw [coneCurvature_eq_toSphere hd hu_ne ⟨hη.1.le, hη.2.le⟩]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (measure_ne_top σ (B v.1)) (measure_mono hAB)
  have hdisj : ∀ ⦃v₁ v₂ : E⦄, v₁ ∈ V → v₂ ∈ V → v₁ ≠ v₂ → σ (B v₁ ∩ B v₂) = 0 := by
    intro v₁ v₂ hv₁ hv₂ hne
    have hsub : B v₁ ∩ B v₂ ⊆ {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v₁ - v₂⟫ = 0} := by
      rintro x ⟨hx₁, hx₂⟩
      have h1 : ⟪(x : E), v₂ - v₁⟫ ≤ 0 := hx₁ v₂ hv₂
      have h2 : ⟪(x : E), v₁ - v₂⟫ ≤ 0 := hx₂ v₁ hv₁
      have hneg : ⟪(x : E), v₂ - v₁⟫ = -⟪(x : E), v₁ - v₂⟫ := by
        rw [← inner_neg_right, neg_sub]
      rw [Set.mem_ofPred_eq]
      linarith
    exact measure_mono_null hsub (toSphere_orthogonal_singleton_eq_zero (sub_ne_zero.mpr hne))
  have hsum_le : ∑ v ∈ V, σ (B v) ≤ σ Set.univ := by
    rw [toSphere_biUnion_eq_sum_of_aeDisjoint σ V B (fun v ↦ (hB_closed v).measurableSet) hdisj]
    exact measure_mono (Set.subset_univ _)
  have hsum_real_le : ∑ v ∈ V, (σ (B v)).toReal ≤ (σ Set.univ).toReal := by
    rw [← ENNReal.toReal_sum fun v _ ↦ measure_ne_top σ (B v)]
    exact ENNReal.toReal_mono (measure_ne_top σ Set.univ) hsum_le
  obtain ⟨v₀, hv₀V⟩ : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hV_int
  have hσ_inv_pos : 0 < (σ Set.univ)⁻¹.toReal := by
    by_contra hle
    have h0 : (σ Set.univ)⁻¹.toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    have hc := hcurv_le ⟨v₀, hv₀V⟩
    rw [h0, zero_mul] at hc
    exact not_lt_of_ge hc (coneCurvature_pos hη)
  have hσ_ne_zero : σ Set.univ ≠ 0 := by
    intro h0; simp [h0] at hσ_inv_pos
  have hσ_pos : 0 < (σ Set.univ).toReal :=
    ENNReal.toReal_pos hσ_ne_zero (measure_ne_top σ Set.univ)
  have hσ_inv : (σ Set.univ)⁻¹.toReal = ((σ Set.univ).toReal)⁻¹ :=
    ENNReal.toReal_inv (σ Set.univ)
  have hsum_curv : (V.card : ℝ) * coneCurvature d (eta d θ) ≤ 1 := by
    let g : E → ℝ := fun x ↦ (σ Set.univ)⁻¹.toReal * (σ (B x)).toReal
    have h1 : (V.card : ℝ) * coneCurvature d (eta d θ) ≤ ∑ v ∈ V, g v := by
      calc (V.card : ℝ) * coneCurvature d (eta d θ)
          = ∑ _ ∈ V, coneCurvature d (eta d θ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ v : V, coneCurvature d (eta d θ) := (Finset.sum_coe_sort V _).symm
        _ ≤ ∑ v : V, g v.1 := Finset.sum_le_sum fun v _ ↦ hcurv_le v
        _ = ∑ v ∈ V, g v := Finset.sum_coe_sort V g
    have h2 : ∑ v ∈ V, g v ≤ 1 := by
      dsimp [g]
      rw [← Finset.mul_sum, hσ_inv]
      calc ((σ Set.univ).toReal)⁻¹ * ∑ v ∈ V, (σ (B v)).toReal
          ≤ ((σ Set.univ).toReal)⁻¹ * (σ Set.univ).toReal :=
            mul_le_mul_of_nonneg_left hsum_real_le (inv_nonneg.mpr hσ_pos.le)
        _ = 1 := inv_mul_cancel₀ hσ_pos.ne'
    exact h1.trans h2
  rw [invConeCurvatureBound_def, ← one_div, le_div_iff₀ (coneCurvature_pos hη)]
  exact hsum_curv

/-- Convex-polytope cardinality bound:
if `P ⊆ ℝ^{d + 1}` (`d ≥ 1`) is a convex polytope with nonempty interior whose extreme points
satisfy `angleBound (P.extremePoints ℝ) ≤ θ < theta d` (`0 < θ`), then
`(P.extremePoints ℝ).ncard ≤ invConeCurvatureBound d θ`. -/
theorem polytope_isPolytope_ncard_le {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < theta d)
    {P : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty)
    (hangle : angleBound (P.extremePoints ℝ) ≤ θ) :
    ((P.extremePoints ℝ).ncard : ℝ) ≤ invConeCurvatureBound d θ := by
  let V : Finset (EuclideanSpace ℝ (Fin (d + 1))) := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) = P.extremePoints ℝ :=
    Set.Finite.coe_toFinset _
  have hconvV : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) = P := by
    rw [hV_coe]; exact hP.convexHull_extremePoints.symm
  have hle := polytope_card_le hd hθ₀ hθ (V := V) (hconvV ▸ hPint) (hconvV ▸ hV_coe.symm)
    (hV_coe ▸ hangle)
  rwa [← Set.ncard_coe_finset V, hV_coe] at hle

/-! ### Main Cardinality Bound under Obtuse Angle Bounds -/

private lemma angle_eq_pi_of_fin_one_lt_lt {x y z : EuclideanSpace ℝ (Fin 1)}
    (hxy : x 0 < y 0) (hyz : y 0 < z 0) :
    InnerProductGeometry.angle (x - y) (z - y) = Real.pi := by
  have hrel : z - y = ((z 0 - y 0) / (x 0 - y 0)) • (x - y) := by
    ext i; fin_cases i; simp [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne)]
  have hneg : (z 0 - y 0) / (x 0 - y 0) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hx_ne : x ≠ y := fun h ↦ hxy.ne (congr_arg (fun v ↦ v 0) h)
  rw [hrel, InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
    InnerProductGeometry.angle_self_neg_of_ne_zero (sub_ne_zero.mpr hx_ne)]

private lemma no_three_of_fin_one {B : Set (EuclideanSpace ℝ (Fin 1))} {θ : ℝ}
    (hB : angleBound B ≤ θ) (hθ : θ < Real.pi)
    {P : Finset (EuclideanSpace ℝ (Fin 1))} (hPB : (P : Set _) ⊆ B) (hPcard : P.card = 3) :
    False := by
  rw [Finset.card_eq_three] at hPcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hPcard
  have hab0 : a 0 ≠ b 0 := fun h ↦ hab (by ext i; fin_cases i; exact h)
  have hac0 : a 0 ≠ c 0 := fun h ↦ hac (by ext i; fin_cases i; exact h)
  have hbc0 : b 0 ≠ c 0 := fun h ↦ hbc (by ext i; fin_cases i; exact h)
  have hex_pi : ∃ x ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
      ∃ y ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
      ∃ z ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
      x ≠ y ∧ z ≠ y ∧ InnerProductGeometry.angle (x - y) (z - y) = Real.pi := by
    rcases lt_or_gt_of_ne hab0 with hab_lt | hab_gt <;>
      rcases lt_or_gt_of_ne hac0 with hac_lt | hac_gt <;>
      rcases lt_or_gt_of_ne hbc0 with hbc_lt | hbc_gt
    · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc.symm,
        angle_eq_pi_of_fin_one_lt_lt hab_lt hbc_lt⟩
    · exact ⟨a, by simp, c, by simp, b, by simp, hac, hbc,
        angle_eq_pi_of_fin_one_lt_lt hac_lt hbc_gt⟩
    · linarith
    · exact ⟨c, by simp, a, by simp, b, by simp, hac.symm, hab.symm,
        angle_eq_pi_of_fin_one_lt_lt hac_gt hab_lt⟩
    · exact ⟨b, by simp, a, by simp, c, by simp, hab.symm, hac.symm,
        angle_eq_pi_of_fin_one_lt_lt hab_gt hac_lt⟩
    · linarith
    · exact ⟨b, by simp, c, by simp, a, by simp, hbc, hac,
        angle_eq_pi_of_fin_one_lt_lt hbc_lt hac_gt⟩
    · exact ⟨c, by simp, b, by simp, a, by simp, hbc.symm, hab,
        angle_eq_pi_of_fin_one_lt_lt hbc_gt hab_gt⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzy, hpi⟩ := hex_pi
  have hle := (angle_le_angleBound (hPB hx) (hPB hy) (hPB hz) hxy hzy).trans hB
  linarith

private lemma finite_and_ncard_le_two_of_fin_one {B : Set (EuclideanSpace ℝ (Fin 1))} {θ : ℝ}
    (hB : angleBound B ≤ θ) (hθ : θ < Real.pi) :
    B.Finite ∧ B.ncard ≤ 2 := by
  have hfin : B.Finite := by
    by_contra hinf
    obtain ⟨P, hPB, hPcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    exact no_three_of_fin_one hB hθ hPB hPcard
  refine ⟨hfin, ?_⟩
  by_contra hgt
  have h3 : 3 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
    omega
  obtain ⟨P, hPB, hPcard⟩ := Finset.exists_subset_card_eq h3
  exact no_three_of_fin_one hB hθ ((Finset.coe_subset.mpr hPB).trans
    (by rw [Set.Finite.coe_toFinset])) hPcard

/-- Cardinality bound for point sets obeying a possibly obtuse angle bound:
for `d ≥ 1` and `0 < θ < theta (d + 1)`, every subset `A ⊆ ℝ^{d + 1}` obeying `angleBound A ≤ θ`
is finite and satisfies `A.ncard ≤ invConeCurvatureBound d θ`. -/
theorem card_le_invConeCurvatureBound :
    ∀ d : ℕ, 1 ≤ d → ∀ {θ : ℝ}, 0 < θ → θ < theta (d + 1) →
      ∀ {A : Set (EuclideanSpace ℝ (Fin (d + 1)))}, angleBound A ≤ θ →
        A.Finite ∧ (A.ncard : ℝ) ≤ invConeCurvatureBound d θ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd θ hθ₀ hθ A hA
    let E := EuclideanSpace ℝ (Fin (d + 1))
    by_cases haff : affineSpan ℝ A = ⊤
    · have hInt : (interior (convexHull ℝ A)).Nonempty := by
        rw [(convex_convexHull ℝ A).interior_nonempty_iff_affineSpan_eq_top,
          affineSpan_convexHull A]
        exact haff
      obtain ⟨_, hext, hfin⟩ :=
        isPolytope_convexHull_and_extremePoints_eq_of_angleBound_lt_theta (by omega : 2 ≤ d + 1)
          (hA.trans_lt hθ)
      let V : Finset E := hfin.toFinset
      have hV_coe : (V : Set E) = A := Set.Finite.coe_toFinset hfin
      have hle := polytope_card_le hd hθ₀ (hθ.trans (theta_succ_lt hd)) (V := V)
        (hV_coe.symm ▸ hInt) (by rw [hV_coe]; exact hext) (hV_coe.symm ▸ hA)
      refine ⟨hfin, ?_⟩
      rwa [← Set.ncard_coe_finset V, hV_coe] at hle
    · rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀A⟩
      · have hη := eta_mem_Ioo hd hθ₀ (hθ.trans (theta_succ_lt hd))
        have hpos : 0 ≤ invConeCurvatureBound d θ := by
          rw [invConeCurvatureBound_def]; exact inv_nonneg.mpr (coneCurvature_pos hη).le
        simpa using hpos
      · let W : Submodule ℝ E := (affineSpan ℝ A).direction
        have hW_ne : W ≠ ⊤ := by
          intro htop
          apply haff
          exact (AffineSubspace.direction_eq_top_iff_of_nonempty
            ⟨a₀, subset_affineSpan ℝ A ha₀A⟩).mp htop
        have hW_lt : Module.finrank ℝ W < d + 1 := by
          have h := Submodule.finrank_lt hW_ne
          rwa [finrank_euclideanSpace_fin] at h
        generalize hk_def : Module.finrank ℝ W = k
        rw [hk_def] at hW_lt
        have he_ne : Nonempty (W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) := by
          subst hk_def; exact ⟨(stdOrthonormalBasis ℝ W).repr⟩
        obtain ⟨e⟩ := he_ne
        let fLin : W →ₗᵢ[ℝ] E := ⟨W.subtype, fun _ ↦ rfl⟩
        let f : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] E :=
          (AffineIsometryEquiv.constVAdd ℝ E a₀).toAffineIsometry.comp
            (fLin.comp e.symm.toLinearIsometry).toAffineIsometry
        have hA_range : A ⊆ Set.range f := by
          intro x hxA
          have hxW : x - a₀ ∈ W := by
            change x -ᵥ a₀ ∈ (affineSpan ℝ A).direction
            exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A hxA)
              (subset_affineSpan ℝ A ha₀A)
          refine ⟨e ⟨x - a₀, hxW⟩, ?_⟩
          change a₀ +ᵥ (e.symm (e ⟨x - a₀, hxW⟩) : E) = x
          simp
        let B : Set (EuclideanSpace ℝ (Fin k)) := f ⁻¹' A
        have hfB : f '' B = A := Set.image_preimage_eq_iff.mpr hA_range
        have hB_angle : angleBound B ≤ θ := by
          rwa [← angleBound_image_affineIsometry f B, hfB]
        have h_two_lt := two_lt_invConeCurvatureBound hd hθ₀ (hθ.trans (theta_succ_lt hd))
        rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
        · have hk_eq0 : k = 0 := by omega
          subst hk_eq0
          have hfinB : B.Finite := Set.toFinite B
          have hncB : B.ncard ≤ 1 := by
            calc B.ncard ≤ (Set.univ : Set (EuclideanSpace ℝ (Fin 0))).ncard :=
                  Set.ncard_le_ncard (Set.subset_univ B) (Set.toFinite _)
              _ = 1 := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]
          have hfinA : A.Finite := hfB ▸ hfinB.image f
          have hncA : A.ncard = B.ncard := by
            rw [← hfB, Set.ncard_image_of_injective B f.injective]
          refine ⟨hfinA, ?_⟩
          have hnc_real : (A.ncard : ℝ) ≤ 1 := by exact_mod_cast (hncA ▸ hncB)
          linarith
        · subst hk1
          have hθ_pi : θ < Real.pi := hθ.trans (theta_mem_Ioo (by omega : 2 ≤ d + 1)).2
          obtain ⟨hfinB, hncB⟩ := finite_and_ncard_le_two_of_fin_one hB_angle hθ_pi
          have hfinA : A.Finite := hfB ▸ hfinB.image f
          have hncA : A.ncard = B.ncard := by
            rw [← hfB, Set.ncard_image_of_injective B f.injective]
          refine ⟨hfinA, ?_⟩
          have hnc_real : (A.ncard : ℝ) ≤ 2 := by exact_mod_cast (hncA ▸ hncB)
          linarith
        · let m : ℕ := k - 1
          have hm1 : 1 ≤ m := by omega
          have hm_lt : m < d := by omega
          have hkm : m + 1 = k := by omega
          have hθ_m : θ < theta (m + 1) := by
            by_cases hmd : m + 1 = d + 1
            · rwa [hmd]
            · exact hθ.trans (theta_strictAntiOn (by omega : 1 ≤ m + 1) (by omega : 1 ≤ d + 1)
                (by omega))
          have hfg : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂),
              ∃ g : EuclideanSpace ℝ (Fin k₁) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k₂), True := by
            intro k₁ k₂ hk; subst hk; exact ⟨AffineIsometryEquiv.refl ℝ _, trivial⟩
          obtain ⟨g, -⟩ := hfg hkm
          let fg : EuclideanSpace ℝ (Fin (m + 1)) →ᵃⁱ[ℝ] E := f.comp g.toAffineIsometry
          let B' : Set (EuclideanSpace ℝ (Fin (m + 1))) := g ⁻¹' B
          have hgB' : g '' B' = B := g.image_preimage B
          have hfgB' : fg '' B' = A := by
            change (f ∘ g) '' B' = A
            rw [Set.image_comp, hgB', hfB]
          have hB'_angle : angleBound B' ≤ θ := by
            rwa [← angleBound_image_affineIsometry fg B', hfgB']
          obtain ⟨hfinB', hncB'⟩ := ih m hm_lt hm1 hθ₀ hθ_m hB'_angle
          have hfinA : A.Finite := hfgB' ▸ hfinB'.image fg
          have hncA : A.ncard = B'.ncard := by
            rw [← hfgB', Set.ncard_image_of_injective B' fg.injective]
          have hmono := invConeCurvatureBound_mono_dim hm1 (le_of_lt hm_lt) hθ₀
            (hθ.trans (theta_succ_lt hd))
          refine ⟨hfinA, ?_⟩
          rw [hncA]
          exact hncB'.trans hmono

/-- Extended-cardinality (`Set.encard`) bound under an obtuse angle bound:
for `d ≥ 1` and `0 < θ < theta (d + 1)`, every `A ⊆ ℝ^{d + 1}` with `angleBound A ≤ θ` satisfies
`A.encard ≤ ⌊invConeCurvatureBound d θ⌋₊`. -/
theorem encard_le_invConeCurvatureBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta (d + 1))
    {A : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hA : angleBound A ≤ θ) :
    A.encard ≤ (Nat.floor (invConeCurvatureBound d θ) : ℕ∞) := by
  obtain ⟨hfin, hnc⟩ := card_le_invConeCurvatureBound d hd hθ₀ hθ hA
  rw [hfin.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast]
  have hnc_nat : A.ncard ≤ Nat.floor (invConeCurvatureBound d θ) :=
    Nat.le_floor hnc
  rwa [Set.ncard_eq_toFinset_card A hfin] at hnc_nat

/-- Finite-set (`Finset.card`) cardinality bound for `A ⊆ ℝ^{d + 1}` (`d ≥ 1`) satisfying
`angleBound A ≤ θ` with `0 < θ < theta (d + 1)`. -/
theorem finset_card_le_invConeCurvatureBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta (d + 1))
    {A : Finset (EuclideanSpace ℝ (Fin (d + 1)))}
    (hA : angleBound (A : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≤ θ) :
    (A.card : ℝ) ≤ invConeCurvatureBound d θ := by
  have h := (card_le_invConeCurvatureBound d hd hθ₀ hθ hA).2
  rwa [Set.ncard_coe_finset] at h

private lemma continuous_coneCurvature (d : ℕ) : Continuous (coneCurvature d) := by
  let C : ℝ := (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (d - 1))⁻¹
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ Real.sin t ^ (d - 1)) volume a b :=
    fun a b ↦ (Real.continuous_sin.pow (d - 1)).intervalIntegrable a b
  have hprim : Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.sin t ^ (d - 1)) := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε, hε, fun y hxy ↦ ?_⟩
    have hsub : (∫ t in (0 : ℝ)..y, Real.sin t ^ (d - 1)) -
        (∫ t in (0 : ℝ)..x, Real.sin t ^ (d - 1)) = ∫ t in x..y, Real.sin t ^ (d - 1) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x y)]
    rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (f := fun t ↦
      Real.sin t ^ (d - 1)) (a := x) (b := y) fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
    rw [one_mul, ← Real.dist_eq y x] at hle
    exact hle.trans_lt hxy
  rw [funext (coneCurvature_def d)]
  exact continuous_const.mul (hprim.comp (continuous_const.sub continuous_id))

/-- Upper bound on the extremal cardinality function `maxCardAngle (d + 1) θ` ($N_{d + 1}(\theta)$)
for `d ≥ 1` and `0 < θ < theta (d + 1)`: `maxCardAngle (d + 1) θ ≤ ⌊invConeCurvatureBound d θ⌋₊`. -/
theorem maxCardAngle_succ_le_invConeCurvatureBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < theta (d + 1)) :
    maxCardAngle (d + 1) θ ≤ (Nat.floor (invConeCurvatureBound d θ) : ℕ∞) := by
  rw [maxCardAngle_def]; refine iSup₂_le fun n hn ↦ ?_
  rw [ENat.natCast_le_natCast]; refine Nat.le_floor ?_
  have hcont_eta : Continuous (eta d) := by
    rw [funext (eta_def d)]
    exact Real.continuous_arcsin.comp
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).div_const _)
  have hη : eta d θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    eta_mem_Ioo hd hθ₀ (hθ.trans (theta_succ_lt hd))
  have hcont_inv : ContinuousAt (invConeCurvatureBound d) θ := by
    rw [funext (invConeCurvatureBound_def d)]
    exact ((continuous_coneCurvature d).comp hcont_eta).continuousAt.inv₀ (coneCurvature_pos hη).ne'
  have htend : Tendsto (invConeCurvatureBound d) (𝓝[>] θ) (𝓝 (invConeCurvatureBound d θ)) :=
    hcont_inv.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hθ] with θ' hθ'
  have hle : (n : ℕ∞) ≤ (Nat.floor (invConeCurvatureBound d θ') : ℕ∞) :=
    ((le_maxCardAngle_iff (by omega) hθ₀.le).mpr hn).trans
      ((maxCardAngle_le_sSup_encard_of_lt (by omega) hθ'.1).trans
        (iSup₂_le fun _ hA ↦ encard_le_invConeCurvatureBound hd (hθ₀.trans hθ'.1) hθ'.2 hA))
  have hnn : 0 ≤ invConeCurvatureBound d θ' := by
    rw [invConeCurvatureBound_def]
    exact inv_nonneg.mpr (coneCurvature_pos
      (eta_mem_Ioo hd (hθ₀.trans hθ'.1) (hθ'.2.trans (theta_succ_lt hd)))).le
  exact (Nat.le_floor_iff hnn).mp (ENat.natCast_le_natCast.mp hle)

/-! ### Non-Vacuity Witness: Strictly Obtuse Full-Dimensional Polytope in `ℝ³` -/

private noncomputable def stretchedOctahedronVerts : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 (-1)
  | 2 => EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 1 (-1)
  | 4 => EuclideanSpace.single 2 (3 / 4 : ℝ)
  | 5 => EuclideanSpace.single 2 (-(3 / 4 : ℝ))

private lemma stretchedOctahedronVerts_inj : Function.Injective stretchedOctahedronVerts := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v 0 + 2 * v 1 + 4 * v 2
  have hg : ∀ i : Fin 6, g (stretchedOctahedronVerts i) = ![1, -1, 2, -2, 3, -3] i := fun i ↦ by
    fin_cases i <;> simp [g, stretchedOctahedronVerts] <;> norm_num
  intro i j h; by_cases hij : i = j
  · exact hij
  · exfalso
    have hge : ![1, -1, 2, -2, 3, (-3 : ℝ)] i = ![1, -1, 2, -2, 3, (-3 : ℝ)] j := by
      rw [← hg i, ← hg j, h]
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num at hge

private lemma stretchedOctahedron_cos_ge (i j k : Fin 6) (hij : i ≠ j) (hkj : k ≠ j) :
    -(7 : ℝ) / 25 ≤
      ⟪‖stretchedOctahedronVerts i - stretchedOctahedronVerts j‖⁻¹ •
          (stretchedOctahedronVerts i - stretchedOctahedronVerts j),
        ‖stretchedOctahedronVerts k - stretchedOctahedronVerts j‖⁻¹ •
          (stretchedOctahedronVerts k - stretchedOctahedronVerts j)⟫ := by
  let v := stretchedOctahedronVerts
  change -(7 : ℝ) / 25 ≤ ⟪‖v i - v j‖⁻¹ • (v i - v j), ‖v k - v j‖⁻¹ • (v k - v j)⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  have hden : 0 < ‖v i - v j‖ * ‖v k - v j‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (stretchedOctahedronVerts_inj.ne hij)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (stretchedOctahedronVerts_inj.ne hkj)))
  rw [show ‖v i - v j‖⁻¹ * (‖v k - v j‖⁻¹ * ⟪v i - v j, v k - v j⟫) =
      ⟪v i - v j, v k - v j⟫ / (‖v i - v j‖ * ‖v k - v j‖) by ring, le_div_iff₀ hden]
  by_cases hnonneg : 0 ≤ ⟪v i - v j, v k - v j⟫
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le).trans hnonneg
  · have hneg : ⟪v i - v j, v k - v j⟫ < 0 := not_le.mp hnonneg
    have hsq_le : (25 * (-⟪v i - v j, v k - v j⟫)) ^ 2 ≤
        (7 : ℝ) ^ 2 * (‖v i - v j‖ ^ 2 * ‖v k - v j‖ ^ 2) := by
      fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals
        simp only [v, stretchedOctahedronVerts, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
          PiLp.sub_apply] at hneg ⊢
        try contradiction
      all_goals norm_num at hneg
      all_goals norm_num
    have hsq_root : 25 * (-⟪v i - v j, v k - v j⟫) ≤ 7 * (‖v i - v j‖ * ‖v k - v j‖) :=
      (sq_le_sq₀ (by nlinarith) (by positivity)).mp
        (hsq_le.trans_eq (by ring : _ = (7 * (‖v i - v j‖ * ‖v k - v j‖)) ^ 2))
    have h25 : 25 * (-(7 : ℝ) / 25 * (‖v i - v j‖ * ‖v k - v j‖)) ≤
        25 * ⟪v i - v j, v k - v j⟫ := by linarith
    exact le_of_mul_le_mul_left h25 (by norm_num : (0 : ℝ) < 25)

/-- Intended-domain 3D witness: the 6-vertex stretched octahedron
`{±e₀, ±e₁, ±(3/4) e₂} ⊆ ℝ³` is full-dimensional (hence `convexHull ℝ A` has nonempty interior),
has `angleBound A = arccos (-7 / 25) ∈ (π / 2, theta 3)`, and obeys
`A.ncard = 6 ≤ invConeCurvatureBound 2 (angleBound A)`. -/
theorem stretchedOctahedron_witness :
    ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      A.Finite ∧ A.ncard = 6 ∧ (interior (convexHull ℝ A)).Nonempty ∧
      Real.pi / 2 < angleBound A ∧ angleBound A < theta 3 ∧
      (A.ncard : ℝ) ≤ invConeCurvatureBound 2 (angleBound A) := by
  let v := stretchedOctahedronVerts
  let A : Set (EuclideanSpace ℝ (Fin 3)) := Set.range v
  let θ₀ : ℝ := Real.arccos (-(7 : ℝ) / 25)
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo (Real.pi / 2) (theta 3) := by
    refine ⟨by rw [Real.pi_div_two_lt_arccos]; norm_num, ?_⟩
    rw [theta_def]; refine Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [hθ₀_Ioo.1, Real.pi_pos], hθ₀_Ioo.2.le.trans (theta_le_pi 3)⟩
  have hcos_θ₀ : Real.cos θ₀ = -(7 : ℝ) / 25 := Real.cos_arccos (by norm_num) (by norm_num)
  have hangle_le : angleBound A ≤ θ₀ := by
    rw [angleBound_le_iff_cos hθ₀_Icc]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hkj; rw [hcos_θ₀]
    exact stretchedOctahedron_cos_ge i j k (fun h ↦ hij (congrArg v h)) (fun h ↦ hkj (congrArg v h))
  have h041_cos : ⟪‖v 0 - v 4‖⁻¹ • (v 0 - v 4), ‖v 1 - v 4‖⁻¹ • (v 1 - v 4)⟫ = -(7 : ℝ) / 25 := by
    have hn0 : ‖v 0 - v 4‖ = 5 / 4 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v, stretchedOctahedronVerts, PiLp.sub_apply]; norm_num)
    have hn1 : ‖v 1 - v 4‖ = 5 / 4 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v, stretchedOctahedronVerts, PiLp.sub_apply]; norm_num)
    have hinn : ⟪v 0 - v 4, v 1 - v 4⟫ = -(7 : ℝ) / 16 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      simp [v, stretchedOctahedronVerts, PiLp.sub_apply]; norm_num
    rw [real_inner_smul_left, real_inner_smul_right, hn0, hn1, hinn]; norm_num
  have hne04 : v 0 ≠ v 4 := stretchedOctahedronVerts_inj.ne (by decide)
  have hne14 : v 1 ≠ v 4 := stretchedOctahedronVerts_inj.ne (by decide)
  have hangle_eq : angleBound A = θ₀ := le_antisymm hangle_le <| by
    have hcos_le := cos_angleBound_le_inner (Set.mem_range_self 0) (Set.mem_range_self 4)
      (Set.mem_range_self 1) hne04 hne14
    rw [h041_cos, ← hcos_θ₀] at hcos_le
    exact (Real.strictAntiOn_cos.le_iff_ge (angleBound_mem_Icc A) hθ₀_Icc).mp hcos_le
  have haff_top : affineSpan ℝ A = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ A := by
      convert AffineMap.lineMap_mem (1 / 2 : ℝ) (subset_affineSpan ℝ A (Set.mem_range_self 0))
        (subset_affineSpan ℝ A (Set.mem_range_self 1)) using 1
      ext i; fin_cases i <;> simp [v, stretchedOctahedronVerts, AffineMap.lineMap_apply_module];
        norm_num
    let W := (affineSpan ℝ A).direction
    have hW0 : v 0 ∈ W := by simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A (Set.mem_range_self 0)) h0_mem
    have hW1 : v 2 ∈ W := by simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A (Set.mem_range_self 2)) h0_mem
    have hW2 : v 4 ∈ W := by simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A (Set.mem_range_self 4)) h0_mem
    have hsub_x : x - 0 ∈ W := by
      have hx_decomp : x = x 0 • v 0 + x 1 • v 2 + (4 / 3 * x 2) • v 4 := by
        ext i; fin_cases i <;> simp [v, stretchedOctahedronVerts]; ring
      rw [sub_zero, hx_decomp]
      exact W.add_mem (W.add_mem (W.smul_mem _ hW0) (W.smul_mem _ hW1)) (W.smul_mem _ hW2)
    simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using
      AffineSubspace.vadd_mem_of_mem_direction hsub_x h0_mem
  have hInt : (interior (convexHull ℝ A)).Nonempty := by
    rwa [(convex_convexHull ℝ A).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull A]
  have hnc : A.ncard = 6 := by
    rw [Set.ncard_range_of_injective stretchedOctahedronVerts_inj, Nat.card_fin]
  have hθ₀_pos : 0 < angleBound A := by linarith [hθ₀_Ioo.1, Real.pi_pos, hangle_eq]
  obtain ⟨hfin, hcard_bd⟩ :=
    card_le_invConeCurvatureBound 2 (by decide) hθ₀_pos (hangle_eq ▸ hθ₀_Ioo.2) le_rfl
  exact ⟨A, hfin, hnc, hInt, hangle_eq ▸ hθ₀_Ioo.1, hangle_eq ▸ hθ₀_Ioo.2, hcard_bd⟩

/-! ### Finite-Range Witnesses for Minimax Angle and Line Packing/Covering Profiles -/

/-- Four-point minimax angle in `ℝ³` versus the central tetrahedral angle:
`minimaxAngle 3 4 = π / 3` (attained by a regular tetrahedron), whereas `theta 3 = arccos (-1 / 3)`
exceeds `π / 2`, so `minimaxAngle 3 4 ≠ theta 3`. -/
theorem minimaxAngle_three_four_ne_theta_three :
    minimaxAngle 3 4 = Real.pi / 3 ∧ Real.pi / 2 < theta 3 ∧ minimaxAngle 3 4 ≠ theta 3 := by
  refine ⟨minimaxAngle_three_four, pi_div_two_lt_theta (by decide : 1 ≤ 3), ?_⟩
  rw [minimaxAngle_three_four]; linarith [pi_div_two_lt_theta (by decide : 1 ≤ 3), Real.pi_pos]

/-- Finite-range obstruction for the line-covering parameter choice at `n = 4`:
for every `d ≥ 2`, there exists a positive function `C : ℝ → ℝ` (`∀ r ≥ 0, 0 < C r`) satisfying
`IsLineCoveringProfile d C ρbar` on `ℙ_ℝ(ℝ^d)` for all `ρbar ∈ (0, π)`, yet at `ρbar = π / 2` no
`ρ ∈ (0, π / 2)` satisfies `(C (π / 2) / ρ) ^ (d - 1) ≤ ⌊log_2 (4 - 1)⌋ + 1`. -/
theorem covering_proof_step_counterexample_four {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ → ℝ, (∀ r, 0 ≤ r → 0 < C r) ∧
      (∀ ρbar ∈ Set.Ioo (0 : ℝ) Real.pi, IsLineCoveringProfile d C ρbar) ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ¬ ((C (Real.pi / 2) / ρ) ^ (d - 1) ≤
          (Nat.floor (Real.logb 2 ((4 : ℝ) - 1)) : ℝ) + 1) := by
  let C : ℝ → ℝ := fun r ↦ (d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) *
    (8 * Real.pi * Real.sqrt d + 2 * max r 0)
  have hCpos : ∀ r, 0 ≤ r → 0 < C r := fun r _ ↦ by
    dsimp [C]; have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hcov : ∀ ρbar ∈ Set.Ioo (0 : ℝ) Real.pi, IsLineCoveringProfile d C ρbar := by
    intro ρbar hρbar
    have hcov_orig := (isLineCoveringProfile_def d _ ρbar).mp
      (exists_isLineCoveringProfile hd hρbar.1 hρbar.2)
    rw [isLineCoveringProfile_def]; refine ⟨hcov_orig.1, hcov_orig.2.1, fun ρ hρ0 hρlt ↦ ?_⟩
    simpa [C, max_eq_left hρbar.1.le] using hcov_orig.2.2 ρ hρ0 hρlt
  refine ⟨C, hCpos, hcov, fun ρ hρ ↦ ?_⟩; rw [not_le]
  have hfloor_eq : Nat.floor (Real.logb 2 ((4 : ℝ) - 1)) = 1 := by
    refine (Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) (by norm_num))).mpr ⟨?_, ?_⟩
    · push_cast
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((4 : ℝ) - 1) :=
          le_of_lt (Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num))
    · calc Real.logb 2 ((4 : ℝ) - 1)
          < Real.logb 2 4 := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
        _ = (1 : ℕ) + 1 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
  rw [hfloor_eq]; push_cast
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) (by positivity)
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hC_ge : 8 * Real.pi ≤ C (Real.pi / 2) := by
    dsimp [C]
    have hinner : 8 * Real.pi ≤ 8 * Real.pi * Real.sqrt d + 2 * max (Real.pi / 2) 0 := by
      have hm : 0 ≤ 2 * max (Real.pi / 2) 0 := by positivity
      nlinarith [Real.pi_pos, hsd_ge1]
    calc 8 * Real.pi = 1 * (8 * Real.pi) := (one_mul _).symm
      _ ≤ (d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) *
          (8 * Real.pi * Real.sqrt d + 2 * max (Real.pi / 2) 0) :=
        mul_le_mul hd_ge1 hinner (by positivity) (by positivity)
  have hdiv_gt2 : (2 : ℝ) < C (Real.pi / 2) / ρ := by
    rw [lt_div_iff₀ hρ.1]; linarith [hρ.2, Real.pi_pos]
  calc (1 : ℝ) + 1 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ < (C (Real.pi / 2) / ρ) ^ (d - 1) := pow_lt_pow_left₀ hdiv_gt2 (by positivity) (by omega)

/-- Finite-range counterexample to the single-logarithm packing threshold step:
for `d = 2`, `n = 8`, there exists a positive constant profile `c : ℝ → ℝ` (`∀ r ≥ 0, 0 < c r`)
satisfying `IsLinePackingProfile 2 c ρbar` on `ℙ_ℝ(ℝ²)` for all `ρbar ∈ (0, π / 2)`, yet at
`ρbar = 1 / 100 ∈ (0, π / 2)` one has `(2 - 1) * log_2 (c (1 / 100) / (1 / 100)) < 8`, while
for every `ρ ∈ (0, 1 / 100)` one has `⌈log_2 8⌉ < (c (1 / 100) / ρ) ^ (2 - 1)` rather than
`(c (1 / 100) / ρ) ^ (2 - 1) < ⌈log_2 8⌉`. -/
theorem packing_threshold_step_counterexample :
    ∃ c : ℝ → ℝ, (∀ r, 0 ≤ r → 0 < c r) ∧
      (∀ ρbar ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), IsLinePackingProfile 2 c ρbar) ∧
      ((2 - 1 : ℕ) : ℝ) * Real.logb 2 (c (1 / 100 : ℝ) / (1 / 100 : ℝ)) < (8 : ℝ) ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (1 / 100 : ℝ),
        (Nat.ceil (Real.logb 2 (8 : ℝ)) : ℝ) < (c (1 / 100 : ℝ) / ρ) ^ (2 - 1) := by
  let c : ℝ → ℝ := fun _ ↦ 1 / (8 * Real.sqrt (2 : ℕ))
  have hcpos : ∀ r, 0 ≤ r → 0 < c r := fun _ _ ↦ by dsimp [c]; positivity
  have hpack : ∀ ρbar ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), IsLinePackingProfile 2 c ρbar :=
    fun _ hρbar ↦ exists_isLinePackingProfile (by decide : 2 ≤ 2) hρbar.1 hρbar.2
  have hsqrt2_lt2 : Real.sqrt (2 : ℝ) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt (2 : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hratio_gt6 : (6 : ℝ) < c (1 / 100 : ℝ) / (1 / 100 : ℝ) := by
    dsimp [c]; have hpos : 0 < 8 * Real.sqrt (2 : ℝ) := by positivity
    rw [show (1 / (8 * Real.sqrt (2 : ℝ))) / (1 / 100 : ℝ) =
      100 / (8 * Real.sqrt (2 : ℝ)) by ring, lt_div_iff₀ hpos]; linarith
  have hratio_lt16 : c (1 / 100 : ℝ) / (1 / 100 : ℝ) < 16 := by
    dsimp [c]; have hpos : 0 < 8 * Real.sqrt (2 : ℝ) := by positivity
    rw [show (1 / (8 * Real.sqrt (2 : ℝ))) / (1 / 100 : ℝ) =
      100 / (8 * Real.sqrt (2 : ℝ)) by ring, div_lt_iff₀ hpos]; linarith
  have hlog_lt8 : ((2 - 1 : ℕ) : ℝ) * Real.logb 2 (c (1 / 100 : ℝ) / (1 / 100 : ℝ)) < 8 := by
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlt4 : Real.logb 2 (c (1 / 100 : ℝ) / (1 / 100 : ℝ)) < 4 :=
      h16 ▸ Real.logb_lt_logb (by norm_num) (by linarith) hratio_lt16
    norm_num; linarith
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  refine ⟨c, hcpos, hpack, hlog_lt8, fun ρ hρ ↦ ?_⟩
  rw [hlog8, show Nat.ceil (3 : ℝ) = 3 by norm_num]; norm_num
  linarith [div_lt_div_of_pos_left (hcpos 0 le_rfl) hρ.1 hρ.2]

end Papers.arxiv_2007_13871
