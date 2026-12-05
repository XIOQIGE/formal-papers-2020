module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04488.LocalRadii

/-!
# Local Radius Approximation of Facility Location Cost (Propositions 2.2, 2.3, Lemma 2.4)

This module formalizes Propositions 2.2–2.3 and Lemma 2.4 from Section 2 (`\label{sec:prelim}`) of
Sandeep Silwal, *A Concentration Inequality for the Facility Location Problem*
(`arXiv:2012.04488v2`, lines 217–245) in arbitrary Euclidean dimension `EuclideanSpace ℝ (Fin d)`
and arbitrary domains $D \subseteq \mathbb{R}^d$, together with specializations to $[0, 1]^2$:

1. **Proposition 2.2 (`\label{lem:radii_ub}`)**:
   For any $q \in B(p, r_p) \cap X$, $r_q \le 3 r_p$ (`indexedPointRadius_le_three_mul`,
   `setPointRadius_le_three_mul`, `pointRadius_le_three_mul`).
2. **Proposition 2.3 (`\label{prob:nearby}`)**:
   In any optimal solution $F$ of the facility location objective for points in $D \subseteq
   \mathbb{R}^d$, every $p \in X$ has a facility $f \in F$ within distance $3 r_p$
   (`exists_facility_dist_le_three_mul_indexedPointRadiusIn`,
   `exists_facility_dist_le_three_mul_setPointRadiusIn`,
   `exists_facility_dist_le_three_mul_pointRadiusIn`, and unit-square specializations).
3. **Lemma 2.4 (`\label{lem:const}`)**:
   Constant-factor approximation
   $\frac{1}{3} \sum_{p \in X} r_p \le C_n(X) \le 3 \sum_{p \in X} r_p$
   (`indexedFacilityLocationCostIn_bounds`, `facilityLocationSetCostIn_bounds`,
   `exists_const_facilityLocationSetCostIn_bounds`, `facilityLocationCostIn_bounds`,
   `exists_const_facilityLocationCostIn_bounds`, and unit-square specializations).

## Main declarations

* `Papers.«arxiv-2012.04488».indexedPointRadius_le_three_mul`,
  `Papers.«arxiv-2012.04488».setPointRadius_le_three_mul`,
  `Papers.«arxiv-2012.04488».pointRadius_le_three_mul`
* `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_indexedPointRadiusIn`,
  `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_setPointRadiusIn`,
  `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_pointRadiusIn`
* `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_indexedPointRadius`,
  `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_setPointRadius`,
  `Papers.«arxiv-2012.04488».exists_facility_dist_le_three_mul_pointRadius`
* `Papers.«arxiv-2012.04488».sum_indexedPointRadius_le_three_mul_indexedFacilityCost`,
  `Papers.«arxiv-2012.04488».indexedFacilityLocationCostIn_le_three_mul_sum_indexedPointRadius`,
  `Papers.«arxiv-2012.04488».indexedFacilityLocationCostIn_bounds`,
  `Papers.«arxiv-2012.04488».indexedFacilityLocationCost_bounds`
* `Papers.«arxiv-2012.04488».facilityLocationSetCostIn_bounds`,
  `Papers.«arxiv-2012.04488».exists_const_facilityLocationSetCostIn_bounds`,
  `Papers.«arxiv-2012.04488».facilityLocationSetCost_bounds`,
  `Papers.«arxiv-2012.04488».exists_const_facilityLocationSetCost_bounds`
* `Papers.«arxiv-2012.04488».facilityLocationCostIn_bounds`,
  `Papers.«arxiv-2012.04488».exists_const_facilityLocationCostIn_bounds`,
  `Papers.«arxiv-2012.04488».facilityLocationCost_bounds`,
  `Papers.«arxiv-2012.04488».exists_const_facilityLocationCost_bounds`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - `\label{lem:radii_ub}` (Proposition 2.2, lines 217–223):
    `indexedPointRadius_le_three_mul`, `setPointRadius_le_three_mul`, `pointRadius_le_three_mul`.
  - `\label{prob:nearby}` (Proposition 2.3, lines 225–232):
    `exists_facility_dist_le_three_mul_indexedPointRadiusIn`,
    `exists_facility_dist_le_three_mul_setPointRadiusIn`,
    `exists_facility_dist_le_three_mul_pointRadiusIn`, and unit-square specializations.
  - `\label{lem:const}` (Lemma 2.4, lines 235–245):
    `indexedFacilityLocationCostIn_bounds`, `facilityLocationSetCostIn_bounds`,
    `exists_const_facilityLocationSetCostIn_bounds`, `facilityLocationCostIn_bounds`,
    `exists_const_facilityLocationCostIn_bounds`, and unit-square specializations.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2012_04488

private lemma norm_sub_triangle {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

/-! ### 1. Proposition 2.2 (`\label{lem:radii_ub}`), Proposition 2.3 (`\label{prob:nearby}`),
and Lemma 2.4 (`\label{lem:const}`) in Indexed Form -/

section IndexedApproximation

variable {d : ℕ} {ι : Type*}

/-- **Proposition 2.2 (`\label{lem:radii_ub}`, indexed form)**: if `j ∈ B(X_i, r_{X_i}) ∩ X`,
then `r_{X_j} ≤ 3 r_{X_i}`. -/
theorem indexedPointRadius_le_three_mul {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i j : ι} (hi : i ∈ I)
    (hj : j ∈ indexedBall I X (X i) (indexedPointRadius I X (X i))) :
    indexedPointRadius I X (X j) ≤ 3 * indexedPointRadius I X (X i) := by
  obtain ⟨hjI, hdist⟩ := mem_indexedBall_iff.mp hj
  have hlip := indexedPointRadius_le_norm_sub_add X hjI hi
  rw [norm_sub_rev] at hlip
  have hpos := indexedPointRadius_pos X hi
  linarith

/-- **Proposition 2.3 (`\label{prob:nearby}`, indexed general-domain form)**: in any optimal
solution `F` for `(I, X)` over `D` with `X_i ∈ D` for all `i ∈ I`, every point `X i` (`i ∈ I`)
has some facility `f ∈ F` at distance at most `3 r_{X_i}`. -/
theorem exists_facility_dist_le_three_mul_indexedPointRadiusIn
    {D : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι}
    {X : ι → EuclideanSpace ℝ (Fin d)} (hX : ∀ i ∈ I, X i ∈ D)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : IsOptimalIndexedFacilitySetIn D I X F)
    {i : ι} (hi : i ∈ I) :
    ∃ f ∈ F, ‖X i - f‖ ≤ 3 * indexedPointRadius I X (X i) := by
  classical
  obtain ⟨hF_adm, hF_eq⟩ := isOptimalIndexedFacilitySetIn_iff.mp hF
  obtain ⟨hF_ne, _⟩ := isAdmissibleFacilitySetIn_iff.mp hF_adm
  set r := indexedPointRadius I X (X i)
  have hr_pos : 0 < r := indexedPointRadius_pos X hi
  by_contra hfar
  push Not at hfar
  let F' := insert (X i) F
  have hF'_adm : IsAdmissibleFacilitySetIn D F' := hF_adm.insert (hX i hi)
  have hXi_notMem : X i ∉ F := fun hmem ↦ by
    have h0 : ‖X i - X i‖ ≤ 0 := by simp
    linarith [hfar (X i) hmem]
  have hcard : (F'.card : ℝ) = (F.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hXi_notMem, Nat.cast_add, Nat.cast_one]
  set B := indexedBall I X (X i) r
  have hiB : i ∈ B := mem_indexedBall_self X hi hr_pos.le
  have hB_sub : B ⊆ I := fun _ hj ↦ (mem_indexedBall_iff.mp hj).1
  have hball_decrease : ∀ j ∈ B,
      Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) + r <
        Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))) := fun j hj ↦ by
    have hdist_ij : ‖X i - X j‖ ≤ r := (mem_indexedBall_iff.mp hj).2
    have hF'_le : Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤ r := by
      refine (infDist_le_norm_sub_of_mem (Finset.mem_insert_self (X i) F) (X j)).trans ?_
      rwa [norm_sub_rev]
    obtain ⟨fj, hfjF, hfj_eq⟩ := exists_mem_norm_sub_eq_infDist hF_ne (X j)
    have hfj_gt : 3 * r < ‖X i - fj‖ := hfar fj hfjF
    have htri : ‖X i - fj‖ ≤ ‖X i - X j‖ + ‖X j - fj‖ := norm_sub_triangle (X i) (X j) fj
    rw [← hfj_eq]
    linarith
  have hsum_B : ∑ j ∈ B, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) +
      (B.card : ℝ) * r <
      ∑ j ∈ B, Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))) := by
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨i, hiB⟩ hball_decrease
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
  have hsum_rest : ∑ j ∈ I \ B, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤
      ∑ j ∈ I \ B, Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.sum_le_sum fun j _ ↦
      infDist_le_infDist_of_subset hF_ne (Finset.subset_insert (X i) F) (X j)
  have hBr_ge_one : 1 ≤ (B.card : ℝ) * r := by
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hiB⟩
    exact (div_le_iff₀' hB_pos).mp (inv_card_indexedBall_le_indexedPointRadius X hi)
  have hcost_lt : indexedFacilityCost I X F' < indexedFacilityCost I X F := by
    rw [indexedFacilityCost_def, indexedFacilityCost_def,
      ← Finset.sum_sdiff hB_sub, ← Finset.sum_sdiff hB_sub, hcard]
    linarith
  have hopt_le := indexedFacilityLocationCostIn_le_of_isAdmissible D I X hF'_adm
  linarith

/-- **Proposition 2.3 (`\label{prob:nearby}`, indexed form)**: in any optimal solution `F` of the
facility location problem for `(I, X)` with `X ⊆ [0, 1]^2`, every point `X i` (`i ∈ I`) has some
facility `f ∈ F` at distance at most `3 r_{X_i}`. -/
theorem exists_facility_dist_le_three_mul_indexedPointRadius {I : Finset ι}
    {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i ∈ I, X i ∈ unitSquare)
    {F : Finset (EuclideanSpace ℝ (Fin 2))} (hF : IsOptimalIndexedFacilitySet I X F)
    {i : ι} (hi : i ∈ I) :
    ∃ f ∈ F, ‖X i - f‖ ≤ 3 * indexedPointRadius I X (X i) := by
  have hF' : IsOptimalIndexedFacilitySetIn unitSquare I X F := by
    rw [isOptimalIndexedFacilitySetIn_iff, isAdmissibleFacilitySetIn_iff,
      ← indexedFacilityLocationCost_eq_in]
    rw [isOptimalIndexedFacilitySet_iff, isAdmissibleFacilitySet_iff] at hF
    exact hF
  exact exists_facility_dist_le_three_mul_indexedPointRadiusIn hX hF' hi

/-- Lower bound of Lemma 2.4 (`\label{lem:const}`): for every nonempty facility set `F`,
$\sum_{i \in I} r_{X_i} \le 3 \, \mathrm{indexedFacilityCost}(I, X, F)$. -/
theorem sum_indexedPointRadius_le_three_mul_indexedFacilityCost (I : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF : F.Nonempty) :
    ∑ i ∈ I, indexedPointRadius I X (X i) ≤ 3 * indexedFacilityCost I X F := by
  classical
  set r : ι → ℝ := fun i ↦ indexedPointRadius I X (X i)
  let Sf : EuclideanSpace ℝ (Fin d) → Finset ι :=
    fun f ↦ I.filter (fun i ↦ ‖X i - f‖ ≤ r i / 3)
  have hSf_sum : ∀ f ∈ F, ∑ i ∈ Sf f, r i ≤ 3 := fun f _ ↦ by
    by_cases hne : (Sf f).Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Sf f) r hne
      have hi₀I : i₀ ∈ I := (Finset.mem_filter.mp hi₀).1
      have hri₀_pos : 0 < r i₀ := indexedPointRadius_pos X hi₀I
      have hi₀_dist : ‖X i₀ - f‖ ≤ r i₀ / 3 := (Finset.mem_filter.mp hi₀).2
      have hsub_ball : Sf f ⊆ indexedBall I X (X i₀) (r i₀) := fun j hj ↦ by
        obtain ⟨hjI, hj_dist⟩ := Finset.mem_filter.mp hj
        have hr_le : r j ≤ r i₀ := hmax j hj
        have htri : ‖X i₀ - X j‖ ≤ ‖X i₀ - f‖ + ‖X j - f‖ := by
          rw [norm_sub_rev (X j) f]
          exact norm_sub_triangle (X i₀) f (X j)
        exact mem_indexedBall_iff.mpr ⟨hjI, by linarith⟩
      have hterm_le : ∀ j ∈ Sf f, r j / 3 ≤ r i₀ - ‖X i₀ - X j‖ := fun j hj ↦ by
        obtain ⟨_, hj_dist⟩ := Finset.mem_filter.mp hj
        have hr_le : r j ≤ r i₀ := hmax j hj
        have htri : ‖X i₀ - X j‖ ≤ ‖X i₀ - f‖ + ‖X j - f‖ := by
          rw [norm_sub_rev (X j) f]
          exact norm_sub_triangle (X i₀) f (X j)
        linarith
      have hdiv3 : ∑ j ∈ Sf f, (r j / 3) ≤ 1 :=
        calc ∑ j ∈ Sf f, (r j / 3)
            ≤ ∑ j ∈ Sf f, (r i₀ - ‖X i₀ - X j‖) := Finset.sum_le_sum hterm_le
          _ ≤ ∑ j ∈ indexedBall I X (X i₀) (r i₀), (r i₀ - ‖X i₀ - X j‖) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_ball fun j hj _ ↦
                sub_nonneg.mpr (mem_indexedBall_iff.mp hj).2
          _ = indexedRadiusSum I X (X i₀) (r i₀) :=
              (indexedRadiusSum_def I X (X i₀) (r i₀)).symm
          _ = 1 := indexedRadiusSum_indexedPointRadius X hi₀I
      rw [← Finset.sum_div] at hdiv3
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  let nearSet := I.filter (fun i ↦ Metric.infDist (X i) (↑F : Set _) ≤ r i / 3)
  let farSet := I.filter (fun i ↦ ¬ Metric.infDist (X i) (↑F : Set _) ≤ r i / 3)
  have hsplit : ∑ i ∈ I, r i = (∑ i ∈ nearSet, r i) + ∑ i ∈ farSet, r i :=
    (Finset.sum_filter_add_sum_filter_not I _ r).symm
  have hnear_sub : nearSet ⊆ F.biUnion Sf := fun i hi ↦ by
    obtain ⟨hiI, hi_dist⟩ := Finset.mem_filter.mp hi
    obtain ⟨f, hfF, hf_eq⟩ := exists_mem_norm_sub_eq_infDist hF (X i)
    exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨hiI, by linarith⟩⟩
  have hnear_le : ∑ i ∈ nearSet, r i ≤ 3 * (F.card : ℝ) :=
    calc ∑ i ∈ nearSet, r i
        ≤ ∑ i ∈ F.biUnion Sf, r i :=
          Finset.sum_le_sum_of_subset_of_nonneg hnear_sub
            fun i _ _ ↦ indexedPointRadius_nonneg I X (X i)
      _ ≤ ∑ f ∈ F, ∑ i ∈ Sf f, r i :=
          sum_biUnion_le_sum_of_nonneg F Sf r (fun i ↦ indexedPointRadius_nonneg I X (X i))
      _ ≤ ∑ _f ∈ F, (3 : ℝ) := Finset.sum_le_sum hSf_sum
      _ = 3 * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfar_le : ∑ i ∈ farSet, r i ≤
      3 * ∑ i ∈ I, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ farSet, r i
        ≤ ∑ i ∈ farSet, 3 * Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot : ¬ Metric.infDist (X i) (↑F : Set _) ≤ r i / 3 :=
            (Finset.mem_filter.mp hi).2
          linarith
      _ ≤ ∑ i ∈ I, 3 * Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) fun i _ _ ↦
            mul_nonneg (by norm_num) (Metric.infDist_nonneg (x := X i))
  rw [indexedFacilityCost_def, hsplit]
  linarith

private lemma exists_disjoint_ball_cover (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ P ⊆ I,
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j →
        Disjoint (indexedBall I X (X i) (indexedPointRadius I X (X i)))
          (indexedBall I X (X j) (indexedPointRadius I X (X j)))) ∧
      (∀ j ∈ I, ∃ i ∈ P, ‖X j - X i‖ ≤ 2 * indexedPointRadius I X (X j)) := by
  classical
  set r : ι → ℝ := fun i ↦ indexedPointRadius I X (X i)
  set B : ι → Finset ι := fun i ↦ indexedBall I X (X i) (r i)
  suffices h : ∀ (n : ℕ) (S : Finset ι), S.card = n → S ⊆ I →
      ∃ P ⊆ S,
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ j ∈ S, ∃ i ∈ P, ‖X j - X i‖ ≤ 2 * r j) from
    h I.card I rfl (Finset.Subset.refl I)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSI
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S r hS
      let N := S.filter (fun j ↦ ¬ Disjoint (B i₀) (B j))
      let S' := S \ N
      have hi₀I : i₀ ∈ I := hSI hi₀S
      have hi₀B : i₀ ∈ B i₀ := mem_indexedBall_self X hi₀I (indexedPointRadius_nonneg I X (X i₀))
      have hi₀N : i₀ ∈ N := by
        rw [Finset.mem_filter]
        refine ⟨hi₀S, ?_⟩
        rw [Finset.not_disjoint_iff]
        exact ⟨i₀, hi₀B, hi₀B⟩
      have hS'_sub_S : S' ⊆ S := Finset.sdiff_subset
      have hS'_ssub : S' ⊂ S :=
        Finset.sdiff_ssubset (Finset.filter_subset _ S) ⟨i₀, hi₀N⟩
      have hS'_card : S'.card < n := hcard ▸ Finset.card_lt_card hS'_ssub
      obtain ⟨P', hP'S', hP'_disj, hP'_cov⟩ :=
        ih S'.card hS'_card S' rfl (hS'_sub_S.trans hSI)
      let P := insert i₀ P'
      refine ⟨P, Finset.insert_subset hi₀S (hP'S'.trans hS'_sub_S), ?_, ?_⟩
      · intro i hi j hj hij
        have hi₀_disj : ∀ k ∈ P', Disjoint (B i₀) (B k) := fun k hk ↦ by
          have hk_not_N : k ∉ N := (Finset.mem_sdiff.mp (hP'S' hk)).2
          have hkS : k ∈ S := (Finset.mem_sdiff.mp (hP'S' hk)).1
          by_contra hnot
          exact hk_not_N (Finset.mem_filter.mpr ⟨hkS, hnot⟩)
        rcases Finset.mem_insert.mp hi with rfl | hiP'
        · rcases Finset.mem_insert.mp hj with rfl | hjP'
          · exact (hij rfl).elim
          · exact hi₀_disj j hjP'
        · rcases Finset.mem_insert.mp hj with rfl | hjP'
          · exact (hi₀_disj i hiP').symm
          · exact hP'_disj i hiP' j hjP' hij
      · intro j hjS
        by_cases hjN : j ∈ N
        · refine ⟨i₀, Finset.mem_insert_self i₀ P', ?_⟩
          have hnot_disj : ¬ Disjoint (B i₀) (B j) := (Finset.mem_filter.mp hjN).2
          obtain ⟨q, hqi₀, hqj⟩ := Finset.not_disjoint_iff.mp hnot_disj
          have hdist1 : ‖X i₀ - X q‖ ≤ r i₀ := (mem_indexedBall_iff.mp hqi₀).2
          have hdist2 : ‖X j - X q‖ ≤ r j := (mem_indexedBall_iff.mp hqj).2
          have hr_le : r i₀ ≤ r j := hmin j hjS
          have htri : ‖X j - X i₀‖ ≤ ‖X j - X q‖ + ‖X i₀ - X q‖ := by
            rw [norm_sub_rev (X i₀) (X q)]
            exact norm_sub_triangle (X j) (X q) (X i₀)
          linarith
        · have hjS' : j ∈ S' := Finset.mem_sdiff.mpr ⟨hjS, hjN⟩
          obtain ⟨i, hiP', hdist⟩ := hP'_cov j hjS'
          exact ⟨i, Finset.mem_insert_of_mem hiP', hdist⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩

/-- Upper bound of Lemma 2.4 (`\label{lem:const}`, general-domain indexed form): for every
indexed point configuration `(I, X)` with `X_i ∈ D` for `i ∈ I`,
$\mathrm{indexedFacilityLocationCostIn}(D, I, X) \le 3 \sum_{i \in I} r_{X_i}$ when `I` is
nonempty. -/
theorem indexedFacilityLocationCostIn_le_three_mul_sum_indexedPointRadius
    {D : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι} (hI : I.Nonempty)
    {X : ι → EuclideanSpace ℝ (Fin d)} (hX : ∀ i ∈ I, X i ∈ D) :
    indexedFacilityLocationCostIn D I X ≤ 3 * ∑ i ∈ I, indexedPointRadius I X (X i) := by
  classical
  set r : ι → ℝ := fun i ↦ indexedPointRadius I X (X i)
  set B : ι → Finset ι := fun i ↦ indexedBall I X (X i) (r i)
  obtain ⟨P, hPI, hP_disj, hP_cov⟩ := exists_disjoint_ball_cover I X
  obtain ⟨j₀, hj₀I⟩ := hI
  obtain ⟨i₀, hi₀P, _⟩ := hP_cov j₀ hj₀I
  have hP_ne : P.Nonempty := ⟨i₀, hi₀P⟩
  let F := P.image X
  have hF_adm : IsAdmissibleFacilitySetIn D F := by
    rw [isAdmissibleFacilitySetIn_iff]
    refine ⟨hP_ne.image X, ?_⟩
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨i, hiP, rfl⟩ := hp
    exact hX i (hPI hiP)
  have hB_sum_direct : ∀ i ∈ P, (1 : ℝ) ≤ ∑ j ∈ B i, r j := fun i hiP ↦ by
    have hiI : i ∈ I := hPI hiP
    calc (1 : ℝ) = indexedRadiusSum I X (X i) (r i) :=
          (indexedRadiusSum_indexedPointRadius X hiI).symm
      _ = ∑ j ∈ B i, (r i - ‖X i - X j‖) := by rw [indexedRadiusSum_def]
      _ ≤ ∑ j ∈ B i, r j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjI : j ∈ I := (mem_indexedBall_iff.mp hj).1
          have hlip := indexedPointRadius_le_norm_sub_add X hiI hjI
          linarith
  have hcard_le : (F.card : ℝ) ≤ ∑ i ∈ I, r i := by
    have hFP : (F.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hP_le : (P.card : ℝ) ≤ ∑ i ∈ P, ∑ j ∈ B i, r j := by
      calc (P.card : ℝ) = ∑ _i ∈ P, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ P, ∑ j ∈ B i, r j := Finset.sum_le_sum hB_sum_direct
    have hdisj_biUnion : (∑ i ∈ P, ∑ j ∈ B i, r j) = ∑ j ∈ P.biUnion B, r j := by
      refine (Finset.sum_biUnion ?_).symm
      intro i hi j hj hij
      exact hP_disj i hi j hj hij
    have hbiUnion_sub : P.biUnion B ⊆ I :=
      Finset.biUnion_subset.mpr fun _ _ _ hj ↦ (mem_indexedBall_iff.mp hj).1
    have hbiUnion_le : ∑ j ∈ P.biUnion B, r j ≤ ∑ j ∈ I, r j :=
      Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub
        fun j _ _ ↦ indexedPointRadius_nonneg I X (X j)
    linarith
  have hdist_sum_le :
      ∑ j ∈ I, Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * ∑ j ∈ I, r j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hjI ↦ ?_
    obtain ⟨i, hiP, hdist⟩ := hP_cov j hjI
    have hXi_mem : X i ∈ F := Finset.mem_image_of_mem X hiP
    exact (infDist_le_norm_sub_of_mem hXi_mem (X j)).trans hdist
  calc indexedFacilityLocationCostIn D I X
      ≤ indexedFacilityCost I X F :=
        indexedFacilityLocationCostIn_le_of_isAdmissible D I X hF_adm
    _ = (F.card : ℝ) + ∑ j ∈ I, Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
        indexedFacilityCost_def I X F
    _ ≤ (∑ i ∈ I, r i) + 2 * ∑ i ∈ I, r i := add_le_add hcard_le hdist_sum_le
    _ = 3 * ∑ i ∈ I, r i := by ring

/-- Upper bound of Lemma 2.4 (`\label{lem:const}`): for every indexed point configuration `(I, X)`
with `X ⊆ [0, 1]^2`,
$\mathrm{indexedFacilityLocationCost}(I, X) \le 3 \sum_{i \in I} r_{X_i}$ when `I` is nonempty. -/
theorem indexedFacilityLocationCost_le_three_mul_sum_indexedPointRadius {I : Finset ι}
    (hI : I.Nonempty) {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i ∈ I, X i ∈ unitSquare) :
    indexedFacilityLocationCost I X ≤ 3 * ∑ i ∈ I, indexedPointRadius I X (X i) := by
  rw [indexedFacilityLocationCost_eq_in]
  exact indexedFacilityLocationCostIn_le_three_mul_sum_indexedPointRadius hI hX

/-- Two-sided constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, general-domain indexed
form): for every nonempty index set `I` and `X` with `X_i ∈ D` (`i ∈ I`),
$\frac{1}{3} \sum_{i \in I} r_{X_i} \le C_n(X) \le 3 \sum_{i \in I} r_{X_i}$. -/
theorem indexedFacilityLocationCostIn_bounds {D : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι}
    (hI : I.Nonempty) {X : ι → EuclideanSpace ℝ (Fin d)} (hX : ∀ i ∈ I, X i ∈ D) :
    (1 / 3 : ℝ) * (∑ i ∈ I, indexedPointRadius I X (X i)) ≤ indexedFacilityLocationCostIn D I X ∧
      indexedFacilityLocationCostIn D I X ≤ 3 * ∑ i ∈ I, indexedPointRadius I X (X i) := by
  refine ⟨?_, indexedFacilityLocationCostIn_le_three_mul_sum_indexedPointRadius hI hX⟩
  obtain ⟨j₀, hj₀⟩ := hI
  have hne : (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}).Nonempty :=
    ⟨indexedFacilityCost I X {X j₀}, {X j₀},
      isAdmissibleFacilitySetIn_singleton (hX j₀ hj₀), rfl⟩
  rw [indexedFacilityLocationCostIn_def]
  refine le_csInf hne ?_
  rintro _ ⟨F, hF, rfl⟩
  have h1 := sum_indexedPointRadius_le_three_mul_indexedFacilityCost I X
    (isAdmissibleFacilitySetIn_iff.mp hF).1
  linarith

/-- Two-sided constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, indexed form): for every
nonempty index set `I` and `X ⊆ [0, 1]^2`,
$\frac{1}{3} \sum_{i \in I} r_{X_i} \le C_n(X) \le 3 \sum_{i \in I} r_{X_i}$. -/
theorem indexedFacilityLocationCost_bounds {I : Finset ι} (hI : I.Nonempty)
    {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i ∈ I, X i ∈ unitSquare) :
    (1 / 3 : ℝ) * (∑ i ∈ I, indexedPointRadius I X (X i)) ≤ indexedFacilityLocationCost I X ∧
      indexedFacilityLocationCost I X ≤ 3 * ∑ i ∈ I, indexedPointRadius I X (X i) := by
  rw [indexedFacilityLocationCost_eq_in]
  exact indexedFacilityLocationCostIn_bounds hI hX

end IndexedApproximation

/-! ### 2. Set and Tuple Specializations -/

/-- **Proposition 2.2 (`\label{lem:radii_ub}`, finite point-set form)**: if `q ∈ B(p, r_p) ∩ X`
with `p ∈ X`, then `r_q ≤ 3 r_p`. -/
theorem setPointRadius_le_three_mul {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X)
    (hq : q ∈ ballInSet X p (setPointRadius X p)) :
    setPointRadius X q ≤ 3 * setPointRadius X p := by
  rw [setPointRadius_eq_indexedPointRadius, setPointRadius_eq_indexedPointRadius]
  rw [ballInSet_eq_indexedBall, setPointRadius_eq_indexedPointRadius] at hq
  exact indexedPointRadius_le_three_mul id hp hq

/-- **Proposition 2.3 (`\label{prob:nearby}`, finite point-set general-domain form)**: in any
optimal solution `F` over `D` for a finite point set `X ⊆ D`, every point `p ∈ X` has a facility
`f ∈ F` at distance at most `3 r_p`. -/
theorem exists_facility_dist_le_three_mul_setPointRadiusIn
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : (↑X : Set (EuclideanSpace ℝ (Fin d))) ⊆ D)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : IsOptimalFacilitySetIn D X F)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ X) :
    ∃ f ∈ F, ‖p - f‖ ≤ 3 * setPointRadius X p := by
  rw [setPointRadius_eq_indexedPointRadius]
  exact exists_facility_dist_le_three_mul_indexedPointRadiusIn (fun _ hq ↦ hX hq)
    ((isOptimalFacilitySetIn_iff_indexed D X F).mp hF) hp

/-- **Proposition 2.3 (`\label{prob:nearby}`, finite point-set form)**: in any optimal solution `F`
for a finite point set `X ⊆ [0, 1]^2`, every point `p ∈ X` has a facility `f ∈ F` at distance at
most `3 r_p`. -/
theorem exists_facility_dist_le_three_mul_setPointRadius
    {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : (↑X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare)
    {F : Finset (EuclideanSpace ℝ (Fin 2))} (hF : IsOptimalFacilitySet X F)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ X) :
    ∃ f ∈ F, ‖p - f‖ ≤ 3 * setPointRadius X p := by
  rw [setPointRadius_eq_indexedPointRadius]
  exact exists_facility_dist_le_three_mul_indexedPointRadius (fun _ hq ↦ hX hq)
    ((isOptimalFacilitySet_iff_indexed X F).mp hF) hp

/-- Explicit constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, finite point-set
general-domain form): for every nonempty finite point set `X ⊆ D`,
$\frac{1}{3} \sum_{p \in X} r_p \le C(X) \le 3 \sum_{p \in X} r_p$. -/
theorem facilityLocationSetCostIn_bounds {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty)
    (hX : (↑X : Set (EuclideanSpace ℝ (Fin d))) ⊆ D) :
    (1 / 3 : ℝ) * (∑ p ∈ X, setPointRadius X p) ≤ facilityLocationSetCostIn D X ∧
      facilityLocationSetCostIn D X ≤ 3 * ∑ p ∈ X, setPointRadius X p := by
  simp_rw [setPointRadius_eq_indexedPointRadius]
  rw [facilityLocationSetCostIn_eq_indexed]
  exact indexedFacilityLocationCostIn_bounds hXne fun _ hp ↦ hX hp

/-- **Lemma 2.4 (`\label{lem:const}`, finite point-set general-domain form)**: there exist
universal constants `c, C > 0` such that for every dimension `d`, domain `D ⊆ ℝ^d`, and nonempty
finite point set `X ⊆ D`, $c \sum_{p \in X} r_p \le C(X) \le C \sum_{p \in X} r_p$. -/
theorem exists_const_facilityLocationSetCostIn_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
        (X : Finset (EuclideanSpace ℝ (Fin d))),
        X.Nonempty → (↑X : Set (EuclideanSpace ℝ (Fin d))) ⊆ D →
        c * (∑ p ∈ X, setPointRadius X p) ≤ facilityLocationSetCostIn D X ∧
          facilityLocationSetCostIn D X ≤ C * ∑ p ∈ X, setPointRadius X p :=
  ⟨1 / 3, 3, by norm_num, by norm_num,
    fun _ _ hXne hX ↦ facilityLocationSetCostIn_bounds hXne hX⟩

/-- Explicit constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, finite point-set form): for
every nonempty finite point set `X ⊆ [0, 1]^2`,
$\frac{1}{3} \sum_{p \in X} r_p \le C(X) \le 3 \sum_{p \in X} r_p$. -/
theorem facilityLocationSetCost_bounds {X : Finset (EuclideanSpace ℝ (Fin 2))} (hXne : X.Nonempty)
    (hX : (↑X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare) :
    (1 / 3 : ℝ) * (∑ p ∈ X, setPointRadius X p) ≤ facilityLocationSetCost X ∧
      facilityLocationSetCost X ≤ 3 * ∑ p ∈ X, setPointRadius X p := by
  rw [facilityLocationSetCost_eq_in]
  exact facilityLocationSetCostIn_bounds hXne hX

/-- **Lemma 2.4 (`\label{lem:const}`, finite point-set form)**: there exist universal constants
`c, C > 0` such that for every nonempty finite point set `X ⊆ [0, 1]^2`,
$c \sum_{p \in X} r_p \le C(X) \le C \sum_{p \in X} r_p$. -/
theorem exists_const_facilityLocationSetCost_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))),
        X.Nonempty → (↑X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare →
        c * (∑ p ∈ X, setPointRadius X p) ≤ facilityLocationSetCost X ∧
          facilityLocationSetCost X ≤ C * ∑ p ∈ X, setPointRadius X p :=
  ⟨1 / 3, 3, by norm_num, by norm_num, fun _ hXne hX ↦ facilityLocationSetCost_bounds hXne hX⟩

/-- **Proposition 2.2 (`\label{lem:radii_ub}`, tuple form)**: if `j ∈ B(X_i, r_{X_i}) ∩ X`, then
`r_{X_j} ≤ 3 r_{X_i}`. -/
theorem pointRadius_le_three_mul {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) {i j : Fin n}
    (hj : j ∈ ballIndices X (X i) (pointRadius X (X i))) :
    pointRadius X (X j) ≤ 3 * pointRadius X (X i) := by
  rw [pointRadius_eq_indexedPointRadius, pointRadius_eq_indexedPointRadius]
  rw [ballIndices_eq_indexedBall, pointRadius_eq_indexedPointRadius] at hj
  exact indexedPointRadius_le_three_mul X (Finset.mem_univ i) hj

/-- **Proposition 2.3 (`\label{prob:nearby}`, tuple general-domain form)**: in any optimal
solution `F` over `D` for `X : Fin n → EuclideanSpace ℝ (Fin d)` with `X_i ∈ D`, every point
`X i` has some facility `f ∈ F` at distance at most `3 r_{X_i}`. -/
theorem exists_facility_dist_le_three_mul_pointRadiusIn
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, X i ∈ D)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : IsOptimalTupleFacilitySetIn D X F)
    (i : Fin n) :
    ∃ f ∈ F, ‖X i - f‖ ≤ 3 * pointRadius X (X i) := by
  rw [pointRadius_eq_indexedPointRadius]
  exact exists_facility_dist_le_three_mul_indexedPointRadiusIn (fun j _ ↦ hX j)
    ((isOptimalTupleFacilitySetIn_iff_indexed D X F).mp hF) (Finset.mem_univ i)

/-- **Proposition 2.3 (`\label{prob:nearby}`, tuple form)**: in any optimal solution `F` of the
facility location problem for `X : Fin n → EuclideanSpace ℝ (Fin 2)` with `X_i ∈ [0, 1]^2`, every
point `X i` has some facility `f ∈ F` at distance at most `3 r_{X_i}`. -/
theorem exists_facility_dist_le_three_mul_pointRadius {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare)
    {F : Finset (EuclideanSpace ℝ (Fin 2))} (hF : IsOptimalTupleFacilitySet X F) (i : Fin n) :
    ∃ f ∈ F, ‖X i - f‖ ≤ 3 * pointRadius X (X i) := by
  rw [pointRadius_eq_indexedPointRadius]
  exact exists_facility_dist_le_three_mul_indexedPointRadius (fun j _ ↦ hX j)
    ((isOptimalTupleFacilitySet_iff_indexed X F).mp hF) (Finset.mem_univ i)

/-- Explicit constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, tuple general-domain form):
for `n ≥ 1` and `X : Fin n → EuclideanSpace ℝ (Fin d)` with `X_i ∈ D`,
$\frac{1}{3} \sum_{i=1}^n r_{X_i} \le C_n(X) \le 3 \sum_{i=1}^n r_{X_i}$. -/
theorem facilityLocationCostIn_bounds {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hn : 0 < n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, X i ∈ D) :
    (1 / 3 : ℝ) * (∑ i : Fin n, pointRadius X (X i)) ≤ facilityLocationCostIn D X ∧
      facilityLocationCostIn D X ≤ 3 * ∑ i : Fin n, pointRadius X (X i) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp_rw [pointRadius_eq_indexedPointRadius]
  rw [facilityLocationCostIn_eq_indexed]
  exact indexedFacilityLocationCostIn_bounds Finset.univ_nonempty (fun i _ ↦ hX i)

/-- **Lemma 2.4 (`\label{lem:const}`, tuple general-domain form)**: there exist universal constants
`c, C > 0` such that for every dimension `d`, domain `D ⊆ ℝ^d`, `n ≥ 1`, and
`X : Fin n → EuclideanSpace ℝ (Fin d)` in `D`,
$c \sum_{i=1}^n r_{X_i} \le C_n(X) \le C \sum_{i=1}^n r_{X_i}$. -/
theorem exists_const_facilityLocationCostIn_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ},
        0 < n → ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, X i ∈ D) →
        c * (∑ i : Fin n, pointRadius X (X i)) ≤ facilityLocationCostIn D X ∧
          facilityLocationCostIn D X ≤ C * ∑ i : Fin n, pointRadius X (X i) :=
  ⟨1 / 3, 3, by norm_num, by norm_num, by
    intro _ _ _ hn _ hX
    exact facilityLocationCostIn_bounds hn hX⟩

/-- Explicit constant-factor bounds of Lemma 2.4 (`\label{lem:const}`, tuple form): for `n ≥ 1` and
`X : Fin n → EuclideanSpace ℝ (Fin 2)` with `X_i ∈ [0, 1]^2`,
$\frac{1}{3} \sum_{i=1}^n r_{X_i} \le C_n(X) \le 3 \sum_{i=1}^n r_{X_i}$. -/
theorem facilityLocationCost_bounds {n : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    (1 / 3 : ℝ) * (∑ i : Fin n, pointRadius X (X i)) ≤ facilityLocationCost X ∧
      facilityLocationCost X ≤ 3 * ∑ i : Fin n, pointRadius X (X i) := by
  rw [facilityLocationCost_eq_in]
  exact facilityLocationCostIn_bounds hn hX

/-- **Lemma 2.4 (`\label{lem:const}`, tuple form)**: there exist universal constants `c, C > 0`
such that for every `n ≥ 1` and `X : Fin n → EuclideanSpace ℝ (Fin 2)` in `[0, 1]^2`,
$c \sum_{i=1}^n r_{X_i} \le C_n(X) \le C \sum_{i=1}^n r_{X_i}$. -/
theorem exists_const_facilityLocationCost_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ}, 0 < n → ∀ (X : Fin n → EuclideanSpace ℝ (Fin 2)),
        (∀ i, X i ∈ unitSquare) →
        c * (∑ i : Fin n, pointRadius X (X i)) ≤ facilityLocationCost X ∧
          facilityLocationCost X ≤ C * ∑ i : Fin n, pointRadius X (X i) :=
  ⟨1 / 3, 3, by norm_num, by norm_num, fun hn _ hX ↦ facilityLocationCost_bounds hn hX⟩

end Papers.arxiv_2012_04488
