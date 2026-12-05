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

public import PaperLib.Probability.Concentration.TalagrandTwoLevel
public import Papers.arxiv_2012_04488.GridAndRegularity

/-!
# Weak Concentration via Talagrand's Inequality (`\label{thm:weak}`)

This module formalizes Theorem 3.1 (`\label{thm:talagrand}`) and Theorem 3.2 (`\label{thm:weak}`)
from Section 3 (`\label{sec:concentration}`) of Sandeep Silwal, *A Concentration Inequality for
the Facility Location Problem* (`arXiv:2012.04488v2`, lines 279–323), in arbitrary Euclidean
dimension `EuclideanSpace ℝ (Fin d)` and arbitrary domain $D \subseteq \mathbb{R}^d$, together
with specializations to $[0, 1]^2$:

1. **Local Minimal-Radius Descent and Greedy Ball Cover**:
   - `IsLocallyMinimalRadius`: balls $B(X_w, r_{X_w})$ where every $u \in B(X_w, r_{X_w}) \cap X$
     satisfies $r_w / 2 \le r_u$.
   - `exists_locallyMinimalRadius_near`: terminating recursive descent locating such a $w$ within
     distance $2 r_{X_i}$.
2. **Deterministic Non-Uniform Difference Bound**:
   - `facilityLocationCostIn_le_add_nineteen_mul_sum_ne`:
     $C_n(X) \le C_n(Y) + 19 \sum_{i : X_i \ne Y_i} r_i(X)$ for all $X, Y \in D^n$, and
     unit-square specialization `facilityLocationCost_le_add_nineteen_mul_sum_ne`.
   - `sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds`:
     $\sum_{i=1}^n r_i(X)^2 \le 15 n^{2/3}$ on $[0, 1]^2$.
3. **General-Domain, Distribution-Free, and Uniform Weak Concentration**:
   - `weak_concentration_general_domain`: for any independent distributions on an arbitrary
     domain $D \subseteq \mathbb{R}^d$ with $\sum_{i=1}^n r_i(X)^2 \le s$ on $D^n$,
     $\Pr(|C_n - M| \ge t) \le 2 \exp(-t^2 / (1444 s))$ for all $t \ge 0$, and prefactor-$1$
     large-deviation bound `weak_concentration_general_domain_large_dev`.
   - `weak_concentration_general_product`, `weak_concentration_facilityLocationCost`, and
     large-deviation / existential-constant specializations on $[0, 1]^2$.

## Main declarations

* `Papers.«arxiv-2012.04488».IsLocallyMinimalRadius`,
  `Papers.«arxiv-2012.04488».exists_locallyMinimalRadius_near`
* `Papers.«arxiv-2012.04488».facilityLocationCostIn_le_add_nineteen_mul_sum_ne`,
  `Papers.«arxiv-2012.04488».facilityLocationCost_le_add_nineteen_mul_sum_ne`
* `Papers.«arxiv-2012.04488».sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds`
* `Papers.«arxiv-2012.04488».weak_concentration_general_domain`,
  `Papers.«arxiv-2012.04488».weak_concentration_general_domain_large_dev`
* `Papers.«arxiv-2012.04488».weak_concentration_general_product`,
  `Papers.«arxiv-2012.04488».weak_concentration_general_product_large_dev`
* `Papers.«arxiv-2012.04488».weak_concentration_facilityLocationCost`,
  `Papers.«arxiv-2012.04488».weak_concentration_facilityLocationCost_large_dev`,
  `Papers.«arxiv-2012.04488».exists_const_weak_concentration_facilityLocationCost`,
  `Papers.«arxiv-2012.04488».exists_const_weak_concentration_facilityLocationCost_large_dev`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - `\label{thm:talagrand}` (Theorem 3.1, lines 279–286): instantiated via
    `ProbabilityTheory.talagrand_nonuniform_product_concentration_on` (`PaperLib`).
  - `\label{thm:weak}` (Theorem 3.2, lines 290–323):
    `IsLocallyMinimalRadius`, `exists_locallyMinimalRadius_near`,
    `facilityLocationCostIn_le_add_nineteen_mul_sum_ne`,
    `weak_concentration_general_domain`, `weak_concentration_general_domain_large_dev`,
    `sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds`, `weak_concentration_general_product`,
    `weak_concentration_facilityLocationCost`, and large-deviation corollaries.

## Formalization Notes

See `Papers/arxiv-2012.04488/README.md` and `Papers/arxiv-2012.04488/PrefactorCounterexamples.lean`
(Theorem 3.2 omits the front factor `2` in `exp(-t^2 / s)` for small `t > 0`; it holds with
prefactor `2` for all `t ≥ 0` and with prefactor `1` in the large-deviation regime).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma norm_sub_triangle {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

/-! ### 1. Local Minimal-Radius Descent and Non-Uniform Difference Bound -/

/-- An index `w : Fin n` has locally $1/2$-minimal radius in `X` if every point `u` in the ball
$B(X_w, r_w) \cap X$ satisfies $r_w / 2 \le r_u$. -/
def IsLocallyMinimalRadius {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (w : Fin n) : Prop :=
  ∀ u ∈ ballIndices X (X w) (pointRadius X (X w)),
    pointRadius X (X w) / 2 ≤ pointRadius X (X u)

/-- Definitional unfolding of `IsLocallyMinimalRadius`. -/
theorem isLocallyMinimalRadius_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n) :
    IsLocallyMinimalRadius X w ↔
      ∀ u ∈ ballIndices X (X w) (pointRadius X (X w)),
        pointRadius X (X w) / 2 ≤ pointRadius X (X u) := Iff.rfl

/-- Recursive descent into smaller balls: for every index `i : Fin n`, repeatedly moving to an
index `u ∈ B(X_i, r_i)` with $r_u < r_i / 2$ terminates at a locally minimal index `w : Fin n`
satisfying $r_w \le r_i$ and $\|X_i - X_w\| + 2 r_w \le 2 r_i$. -/
theorem exists_locallyMinimalRadius_near {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    ∃ w : Fin n, IsLocallyMinimalRadius X w ∧
      pointRadius X (X w) ≤ pointRadius X (X i) ∧
      ‖X i - X w‖ + 2 * pointRadius X (X w) ≤ 2 * pointRadius X (X i) := by
  classical
  set r : Fin n → ℝ := fun j ↦ pointRadius X (X j)
  let rank : Fin n → ℕ := fun j ↦ (Finset.univ.filter (fun k : Fin n ↦ r k < r j)).card
  suffices h : ∀ (m : ℕ) (j : Fin n), rank j = m →
      ∃ w : Fin n, IsLocallyMinimalRadius X w ∧ r w ≤ r j ∧
        ‖X j - X w‖ + 2 * r w ≤ 2 * r j from
    h (rank i) i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hrank
    by_cases hmin : IsLocallyMinimalRadius X j
    · exact ⟨j, hmin, le_rfl, by simp⟩
    · simp only [IsLocallyMinimalRadius, not_forall, not_le] at hmin
      obtain ⟨u, hu_ball, hu_lt⟩ := hmin
      have hdist_ju : ‖X j - X u‖ ≤ r j := mem_ballIndices_iff.mp hu_ball
      have hrj_pos : 0 < r j := pointRadius_pos X j
      have hru_lt_rj : r u < r j := by linarith
      have hrank_lt : rank u < m := by
        rw [← hrank]
        refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter] at hk ⊢
          exact ⟨Finset.mem_univ k, hk.2.trans hru_lt_rj⟩
        · have hu_in : u ∈ Finset.univ.filter (fun k : Fin n ↦ r k < r j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru_lt_rj⟩
          exact lt_irrefl (r u) (Finset.mem_filter.mp (hsub hu_in)).2
      obtain ⟨w, hw_min, hrw_le, hdist_uw⟩ := ih (rank u) hrank_lt u rfl
      refine ⟨w, hw_min, hrw_le.trans hru_lt_rj.le, ?_⟩
      have htri : ‖X j - X w‖ ≤ ‖X j - X u‖ + ‖X u - X w‖ := norm_sub_triangle (X j) (X u) (X w)
      linarith

private lemma exists_disjoint_ball_subcover {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    ∃ P ⊆ S,
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j →
        Disjoint (ballIndices X (X i) (pointRadius X (X i)))
          (ballIndices X (X j) (pointRadius X (X j)))) ∧
      (∀ w ∈ S, ∃ c ∈ P, ‖X w - X c‖ ≤ 2 * pointRadius X (X w)) := by
  classical
  set r : Fin n → ℝ := fun i ↦ pointRadius X (X i)
  set B : Fin n → Finset (Fin n) := fun i ↦ ballIndices X (X i) (r i)
  suffices h : ∀ (m : ℕ) (T : Finset (Fin n)), T.card = m →
      ∃ P ⊆ T,
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ w ∈ T, ∃ c ∈ P, ‖X w - X c‖ ≤ 2 * r w) from
    h S.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hcard
    by_cases hT : T.Nonempty
    · obtain ⟨i₀, hi₀T, hmin⟩ := Finset.exists_min_image T r hT
      let N := T.filter (fun j ↦ ¬ Disjoint (B i₀) (B j))
      let T' := T \ N
      have hi₀B : i₀ ∈ B i₀ :=
        mem_ballIndices_iff.mpr (by simpa [r] using pointRadius_nonneg X (X i₀))
      have hi₀N : i₀ ∈ N :=
        Finset.mem_filter.mpr ⟨hi₀T, Finset.not_disjoint_iff.mpr ⟨i₀, hi₀B, hi₀B⟩⟩
      have hT'_sub : T' ⊆ T := Finset.sdiff_subset
      have hT'_card : T'.card < m :=
        hcard ▸ Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ T) ⟨i₀, hi₀N⟩)
      obtain ⟨P', hP'T', hP'_disj, hP'_cov⟩ := ih T'.card hT'_card T' rfl
      refine ⟨insert i₀ P', Finset.insert_subset hi₀T (hP'T'.trans hT'_sub), ?_, ?_⟩
      · intro i hi j hj hij
        have hi₀_disj : ∀ k ∈ P', Disjoint (B i₀) (B k) := fun k hk ↦ by
          have hk_sdiff := Finset.mem_sdiff.mp (hP'T' hk)
          by_contra hnot
          exact hk_sdiff.2 (Finset.mem_filter.mpr ⟨hk_sdiff.1, hnot⟩)
        rcases Finset.mem_insert.mp hi with rfl | hiP'
        · rcases Finset.mem_insert.mp hj with rfl | hjP'
          · exact (hij rfl).elim
          · exact hi₀_disj j hjP'
        · rcases Finset.mem_insert.mp hj with rfl | hjP'
          · exact (hi₀_disj i hiP').symm
          · exact hP'_disj i hiP' j hjP' hij
      · intro w hwT
        by_cases hwN : w ∈ N
        · refine ⟨i₀, Finset.mem_insert_self i₀ P', ?_⟩
          obtain ⟨q, hqi₀, hqw⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hwN).2
          have h1 : ‖X i₀ - X q‖ ≤ r i₀ := mem_ballIndices_iff.mp hqi₀
          have h2 : ‖X w - X q‖ ≤ r w := mem_ballIndices_iff.mp hqw
          have h3 : r i₀ ≤ r w := hmin w hwT
          have htri : ‖X w - X i₀‖ ≤ ‖X w - X q‖ + ‖X i₀ - X q‖ := by
            rw [norm_sub_rev (X i₀) (X q)]; exact norm_sub_triangle (X w) (X q) (X i₀)
          linarith
        · obtain ⟨c, hcP', hdist⟩ := hP'_cov w (Finset.mem_sdiff.mpr ⟨hwT, hwN⟩)
          exact ⟨c, Finset.mem_insert_of_mem hcP', hdist⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩

private lemma exists_facility_dist_le_three_mul_of_near_optimal {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i, Y i ∈ D) {F_Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hFY_adm : IsAdmissibleFacilitySetIn D F_Y) {δ : ℝ}
    (hFY_near : facilityCost Y F_Y < facilityLocationCostIn D Y + δ)
    (k : Fin n) (hδ_lt : δ < 2 * pointRadius Y (Y k)) :
    ∃ f ∈ F_Y, ‖Y k - f‖ ≤ 3 * pointRadius Y (Y k) := by
  classical
  obtain ⟨hFY_ne, _⟩ := isAdmissibleFacilitySetIn_iff.mp hFY_adm
  set r := pointRadius Y (Y k)
  have hr_pos : 0 < r := pointRadius_pos Y k
  by_contra hfar
  push Not at hfar
  let F' := insert (Y k) F_Y
  have hF'_adm : IsAdmissibleFacilitySetIn D F' := hFY_adm.insert (hY k)
  have hYk_notMem : Y k ∉ F_Y := fun hmem ↦ by
    have h0 : ‖Y k - Y k‖ ≤ 0 := by simp
    linarith [hfar (Y k) hmem]
  have hcard : (F'.card : ℝ) = (F_Y.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hYk_notMem, Nat.cast_add, Nat.cast_one]
  set BY := ballIndices Y (Y k) r
  have hkBY : k ∈ BY := mem_ballIndices_iff.mpr (by simpa [r] using hr_pos.le)
  have hBY_sub : BY ⊆ Finset.univ := Finset.subset_univ BY
  have hk_lt : Metric.infDist (Y k) (↑F' : Set (EuclideanSpace ℝ (Fin d))) + 3 * r <
      Metric.infDist (Y k) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := by
    have h0 : Metric.infDist (Y k) (↑F' : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      le_antisymm ((infDist_le_norm_sub_of_mem (Finset.mem_insert_self (Y k) F_Y)
        (Y k)).trans (by simp)) Metric.infDist_nonneg
    obtain ⟨fk, hfkF, hfk_eq⟩ := exists_mem_norm_sub_eq_infDist hFY_ne (Y k)
    have hfk_gt : 3 * r < ‖Y k - fk‖ := hfar fk hfkF
    linarith
  have herase_le :
      ∑ j ∈ BY.erase k, Metric.infDist (Y j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) +
        ((BY.erase k).card : ℝ) * r ≤
        ∑ j ∈ BY.erase k, Metric.infDist (Y j) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := by
    have hterm : ∀ j ∈ BY.erase k,
        Metric.infDist (Y j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) + r ≤
          Metric.infDist (Y j) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := fun j hj ↦ by
      have hjBY : j ∈ BY := Finset.mem_of_mem_erase hj
      have hdist_kj : ‖Y k - Y j‖ ≤ r := mem_ballIndices_iff.mp hjBY
      have hF'_le : Metric.infDist (Y j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤ r := by
        refine (infDist_le_norm_sub_of_mem (Finset.mem_insert_self (Y k) F_Y) (Y j)).trans ?_
        rwa [norm_sub_rev]
      obtain ⟨fj, hfjF, hfj_eq⟩ := exists_mem_norm_sub_eq_infDist hFY_ne (Y j)
      have hfj_gt : 3 * r < ‖Y k - fj‖ := hfar fj hfjF
      have htri : ‖Y k - fj‖ ≤ ‖Y k - Y j‖ + ‖Y j - fj‖ := norm_sub_triangle (Y k) (Y j) fj
      linarith
    have hsum := Finset.sum_le_sum hterm
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_erase : ((BY.erase k).card : ℝ) + 1 = (BY.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hkBY
  have hsum_BY : ∑ j ∈ BY, Metric.infDist (Y j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) +
      (BY.card : ℝ) * r + 2 * r <
      ∑ j ∈ BY, Metric.infDist (Y j) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Finset.add_sum_erase BY _ hkBY,
      ← Finset.add_sum_erase BY (fun j ↦ Metric.infDist (Y j) (↑F_Y : Set _)) hkBY]
    have hmul : (BY.card : ℝ) * r + 2 * r = 3 * r + ((BY.erase k).card : ℝ) * r := by
      rw [← hcard_erase]; ring
    linarith
  have hsum_rest :
      ∑ j ∈ Finset.univ \ BY, Metric.infDist (Y j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ j ∈ Finset.univ \ BY,
          Metric.infDist (Y j) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.sum_le_sum fun j _ ↦
      infDist_le_infDist_of_subset hFY_ne (Finset.subset_insert (Y k) F_Y) (Y j)
  have hBYr_ge_one : 1 ≤ (BY.card : ℝ) * r := by
    have hpos : (0 : ℝ) < (BY.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨k, hkBY⟩
    exact (div_le_iff₀' hpos).mp (inv_card_ballIndices_le_pointRadius Y k)
  have hcost_lt : facilityCost Y F' + 2 * r < facilityCost Y F_Y := by
    rw [facilityCost_def, facilityCost_def,
      ← Finset.sum_sdiff hBY_sub, ← Finset.sum_sdiff hBY_sub, hcard]
    linarith
  have hopt_le := facilityLocationCostIn_le_of_isAdmissible D Y hF'_adm
  linarith

private lemma infDist_le_thirteen_mul_of_half_le_agreeIn {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {X Y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i, Y i ∈ D) {F_Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hFY_adm : IsAdmissibleFacilitySetIn D F_Y) {δ : ℝ}
    (hFY_near : facilityCost Y F_Y < facilityLocationCostIn D Y + δ)
    (hδ_lt : ∀ k : Fin n, δ < 2 * pointRadius Y (Y k)) (w : Fin n)
    (hagree :
      (1 / 2 : ℝ) ≤
        (((ballIndices X (X w) (pointRadius X (X w))).filter (fun j ↦ X j = Y j)).card : ℝ) *
          pointRadius X (X w)) :
    Metric.infDist (X w) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) ≤ 13 * pointRadius X (X w) := by
  set rw := pointRadius X (X w)
  have hrw_pos : 0 < rw := pointRadius_pos X w
  set A := (ballIndices X (X w) rw).filter (fun j ↦ X j = Y j)
  have hA_card_pos : (0 : ℝ) < (A.card : ℝ) := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hrw_pos.le]
  obtain ⟨k, hkA⟩ := Finset.card_pos.mp (by exact_mod_cast hA_card_pos : 0 < A.card)
  have hk_ball : k ∈ ballIndices X (X w) rw := (Finset.mem_filter.mp hkA).1
  have hk_eq : X k = Y k := (Finset.mem_filter.mp hkA).2
  have hdist_wk : ‖X w - X k‖ ≤ rw := mem_ballIndices_iff.mp hk_ball
  have hrY_le : pointRadius Y (Y k) ≤ 4 * rw := by
    rw [pointRadius_eq_indexedPointRadius]
    refine indexedPointRadius_le_of_one_le_indexedRadiusSum Y (Finset.mem_univ k)
      (by positivity) ?_
    rw [indexedRadiusSum_eq_sum_max]
    calc (1 : ℝ) ≤ 2 * ((A.card : ℝ) * rw) := by linarith
      _ = ∑ _j ∈ A, (2 * rw) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ A, max (4 * rw - ‖Y k - Y j‖) 0 := by
          refine Finset.sum_le_sum fun j hjA ↦ ?_
          have hj_ball : j ∈ ballIndices X (X w) rw := (Finset.mem_filter.mp hjA).1
          have hj_eq : X j = Y j := (Finset.mem_filter.mp hjA).2
          have hdist_wj : ‖X w - X j‖ ≤ rw := mem_ballIndices_iff.mp hj_ball
          have htri : ‖Y k - Y j‖ ≤ 2 * rw := by
            rw [← hk_eq, ← hj_eq]
            have h1 := norm_sub_triangle (X k) (X w) (X j)
            rw [norm_sub_rev (X k) (X w)] at h1; linarith
          exact le_trans (by linarith) (le_max_left _ 0)
      _ ≤ ∑ j : Fin n, max (4 * rw - ‖Y k - Y j‖) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ le_max_right _ _
  obtain ⟨f, hfFY, hdf⟩ := exists_facility_dist_le_three_mul_of_near_optimal hY hFY_adm hFY_near k
    (hδ_lt k)
  refine (infDist_le_norm_sub_of_mem hfFY (X w)).trans ?_
  have htri : ‖X w - f‖ ≤ ‖X w - X k‖ + ‖Y k - f‖ := by
    rw [← hk_eq]; exact norm_sub_triangle (X w) (X k) f
  linarith

/-- Deterministic non-uniform difference bound for `facilityLocationCostIn` over an arbitrary domain
`D ⊆ EuclideanSpace ℝ (Fin d)`: for all configurations `X, Y : Fin n → EuclideanSpace ℝ (Fin d)`
with `X_i, Y_i ∈ D`,
$C_n(X) \le C_n(Y) + 19 \sum_{i : X_i \ne Y_i} r_i(X)$. -/
theorem facilityLocationCostIn_le_add_nineteen_mul_sum_ne {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {X Y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, X i ∈ D) (hY : ∀ i, Y i ∈ D) :
    facilityLocationCostIn D X ≤
      facilityLocationCostIn D Y +
        19 * ∑ i : Fin n, Set.indicator {j | X j ≠ Y j} (fun j ↦ pointRadius X (X j)) i := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Subsingleton.elim X Y]; simp
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  set r : Fin n → ℝ := fun i ↦ pointRadius X (X i)
  set B : Fin n → Finset (Fin n) := fun i ↦ ballIndices X (X i) (r i)
  let D_diff : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ X j ≠ Y j)
  have hind_sum :
      (∑ i : Fin n, Set.indicator {j | X j ≠ Y j} (fun j ↦ r j) i) = ∑ i ∈ D_diff, r i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i = Y i <;> simp [h]
  rw [hind_sum]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let mY : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n ↦ pointRadius Y (Y k))
  have hmY_pos : 0 < mY := (Finset.lt_inf'_iff _).mpr fun k _ ↦ pointRadius_pos Y k
  let δ : ℝ := min ε mY
  have hδ_pos : 0 < δ := lt_min hε hmY_pos
  have hδ_lt : ∀ k : Fin n, δ < 2 * pointRadius Y (Y k) := fun k ↦ by
    have hk : mY ≤ pointRadius Y (Y k) := Finset.inf'_le _ (Finset.mem_univ k)
    have hle : δ ≤ mY := min_le_right ε mY
    have hpos : 0 < pointRadius Y (Y k) := pointRadius_pos Y k
    linarith
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hne : (facilityCost Y '' {F | IsAdmissibleFacilitySetIn D F}).Nonempty :=
    ⟨facilityCost Y {Y i₀}, {Y i₀}, isAdmissibleFacilitySetIn_singleton (hY i₀), rfl⟩
  have hbdd : BddBelow (facilityCost Y '' {F | IsAdmissibleFacilitySetIn D F}) :=
    ⟨1, by
      rintro _ ⟨F, hF, rfl⟩
      rw [facilityCost_def]
      have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (isAdmissibleFacilitySetIn_iff.mp hF).1.card_pos
      have hsum : 0 ≤ ∑ i : Fin n, Metric.infDist (Y i) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg
      linarith⟩
  have hlt : facilityLocationCostIn D Y < facilityLocationCostIn D Y + δ :=
    lt_add_of_pos_right _ hδ_pos
  rw [facilityLocationCostIn_def] at hlt
  obtain ⟨_, ⟨F_Y, hFY_adm, rfl⟩, hFY_near⟩ := (csInf_lt_iff hbdd hne).mp hlt
  rw [← facilityLocationCostIn_def] at hFY_near
  obtain ⟨hFY_ne, hFY_sub⟩ := isAdmissibleFacilitySetIn_iff.mp hFY_adm
  let S : Finset (Fin n) := Finset.univ.filter (fun w : Fin n ↦
    IsLocallyMinimalRadius X w ∧ (1 / 2 : ℝ) ≤ (((B w).filter (fun j ↦ X j ≠ Y j)).card : ℝ) * r w)
  obtain ⟨P, hPS, hP_disj, hP_cov⟩ := exists_disjoint_ball_subcover X S
  let F : Finset (EuclideanSpace ℝ (Fin d)) := F_Y ∪ P.image X
  have hF_adm : IsAdmissibleFacilitySetIn D F := by
    rw [isAdmissibleFacilitySetIn_iff]
    refine ⟨hFY_ne.mono Finset.subset_union_left, fun p hp ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_union] at hp
    rcases hp with hpY | hpP
    · exact hFY_sub hpY
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hpP; exact hX c
  have hP_card_le : ((P.image X).card : ℝ) ≤ 4 * ∑ j ∈ D_diff, r j := by
    have h1 : ((P.image X).card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hcell : ∀ c ∈ P, (1 : ℝ) ≤ 4 * ∑ j ∈ B c ∩ D_diff, r j := fun c hcP ↦ by
      have hcS := Finset.mem_filter.mp (hPS hcP)
      have hc_min : IsLocallyMinimalRadius X c := hcS.2.1
      have hc_bad : (1 / 2 : ℝ) ≤ (((B c).filter (fun j ↦ X j ≠ Y j)).card : ℝ) * r c := hcS.2.2
      have hfilter_eq : (B c).filter (fun j ↦ X j ≠ Y j) = B c ∩ D_diff := by
        ext j; simp [D_diff, Finset.mem_inter, Finset.mem_filter]
      rw [hfilter_eq] at hc_bad
      have hsum_ge : ((B c ∩ D_diff).card : ℝ) * (r c / 2) ≤ ∑ j ∈ B c ∩ D_diff, r j := by
        calc ((B c ∩ D_diff).card : ℝ) * (r c / 2)
            = ∑ _j ∈ B c ∩ D_diff, (r c / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ B c ∩ D_diff, r j :=
              Finset.sum_le_sum fun j hj ↦ hc_min j (Finset.mem_inter.mp hj).1
      linarith
    have hdisj_inter : ∀ c₁ ∈ P, ∀ c₂ ∈ P, c₁ ≠ c₂ →
        Disjoint (B c₁ ∩ D_diff) (B c₂ ∩ D_diff) :=
      fun c₁ hc₁ c₂ hc₂ hne ↦
        (hP_disj c₁ hc₁ c₂ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hP_le : (P.card : ℝ) ≤ 4 * ∑ j ∈ P.biUnion (fun c ↦ B c ∩ D_diff), r j := by
      calc (P.card : ℝ) = ∑ _c ∈ P, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ P, (4 * ∑ j ∈ B c ∩ D_diff, r j) := Finset.sum_le_sum hcell
        _ = 4 * ∑ c ∈ P, ∑ j ∈ B c ∩ D_diff, r j := (Finset.mul_sum _ _ _).symm
        _ = 4 * ∑ j ∈ P.biUnion (fun c ↦ B c ∩ D_diff), r j := by
            rw [Finset.sum_biUnion hdisj_inter]
    have hbi_sub : P.biUnion (fun c ↦ B c ∩ D_diff) ⊆ D_diff :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    have hbi_le : ∑ j ∈ P.biUnion (fun c ↦ B c ∩ D_diff), r j ≤ ∑ j ∈ D_diff, r j :=
      Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun j _ _ ↦ pointRadius_nonneg X (X j)
    linarith
  have hpoint_dist : ∀ i : Fin n,
      Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤ 15 * r i := fun i ↦ by
    obtain ⟨w, hw_min, hrw_le, hdist_iw_full⟩ := exists_locallyMinimalRadius_near X i
    have hrw_nn : 0 ≤ r w := pointRadius_nonneg X (X w)
    have hdist_iw : ‖X i - X w‖ ≤ 2 * r i := by linarith
    by_cases hw_bad : (1 / 2 : ℝ) ≤ (((B w).filter (fun j ↦ X j ≠ Y j)).card : ℝ) * r w
    · have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_min, hw_bad⟩
      obtain ⟨c, hcP, hdist_wc⟩ := hP_cov w hwS
      have hXc_mem : X c ∈ F :=
        Finset.mem_union_right F_Y (Finset.mem_image_of_mem X hcP)
      refine (infDist_le_norm_sub_of_mem hXc_mem (X i)).trans ?_
      have htri : ‖X i - X c‖ ≤ ‖X i - X w‖ + ‖X w - X c‖ := norm_sub_triangle (X i) (X w) (X c)
      linarith [pointRadius_nonneg X (X i)]
    · push Not at hw_bad
      have htotal : (1 : ℝ) ≤ ((B w).card : ℝ) * r w := by
        have hwB : w ∈ B w := mem_ballIndices_iff.mpr (by simpa [r] using hrw_nn)
        have hpos : (0 : ℝ) < ((B w).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨w, hwB⟩
        exact (div_le_iff₀' hpos).mp (inv_card_ballIndices_le_pointRadius X w)
      have hcard_split :
          ((B w).card : ℝ) =
            (((B w).filter (fun j ↦ X j = Y j)).card : ℝ) +
              (((B w).filter (fun j ↦ X j ≠ Y j)).card : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := B w)
          (p := fun j ↦ X j = Y j)).symm
      have hagree : (1 / 2 : ℝ) ≤ (((B w).filter (fun j ↦ X j = Y j)).card : ℝ) * r w := by
        nlinarith
      have hFY_dist :=
        infDist_le_thirteen_mul_of_half_le_agreeIn hY hFY_adm hFY_near hδ_lt w hagree
      have hsub_F : Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤
          Metric.infDist (X i) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) :=
        infDist_le_infDist_of_subset hFY_ne Finset.subset_union_left (X i)
      obtain ⟨f, hfFY, hdf⟩ := exists_mem_norm_sub_eq_infDist hFY_ne (X w)
      have hXi_FY : Metric.infDist (X i) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) ≤
          ‖X i - X w‖ + Metric.infDist (X w) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← hdf]
        exact (infDist_le_norm_sub_of_mem hfFY (X i)).trans (norm_sub_triangle (X i) (X w) f)
      linarith
  have hF_card : (F.card : ℝ) ≤ (F_Y.card : ℝ) + ((P.image X).card : ℝ) := by
    exact_mod_cast Finset.card_union_le F_Y (P.image X)
  have hconn_split :
      ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤
        (∑ i : Fin n, Metric.infDist (Y i) (↑F_Y : Set (EuclideanSpace ℝ (Fin d)))) +
          15 * ∑ i ∈ D_diff, r i := by
    have hD_sub : D_diff ⊆ Finset.univ := Finset.subset_univ D_diff
    rw [← Finset.sum_sdiff hD_sub,
      ← Finset.sum_sdiff (s₁ := D_diff) (s₂ := Finset.univ) hD_sub
        (f := fun i ↦ Metric.infDist (Y i) (↑F_Y : Set _))]
    have hsdiff :
        ∑ i ∈ Finset.univ \ D_diff, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤
          ∑ i ∈ Finset.univ \ D_diff,
            Metric.infDist (Y i) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnotD : i ∉ D_diff := (Finset.mem_sdiff.mp hi).2
      have hXY_eq : X i = Y i := by
        by_contra hne; exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hXY_eq]
      exact infDist_le_infDist_of_subset hFY_ne Finset.subset_union_left (Y i)
    have h1 : ∑ i ∈ D_diff, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤
        15 * ∑ i ∈ D_diff, r i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpoint_dist i
    have h2 : 0 ≤ ∑ i ∈ D_diff, Metric.infDist (Y i) (↑F_Y : Set (EuclideanSpace ℝ (Fin d))) :=
      Finset.sum_nonneg fun i _ ↦ Metric.infDist_nonneg
    linarith
  have hle_cost :=
    calc facilityLocationCostIn D X
        ≤ facilityCost Y F_Y + 19 * ∑ i ∈ D_diff, r i := by
          have h1 := facilityLocationCostIn_le_of_isAdmissible D X hF_adm
          rw [facilityCost_def] at h1 ⊢
          linarith
      _ < facilityLocationCostIn D Y + δ + 19 * ∑ i ∈ D_diff, r i := by linarith
  linarith [min_le_left ε mY]

/-- Deterministic non-uniform difference bound for the facility location cost: for all
configurations `X, Y : Fin n → EuclideanSpace ℝ (Fin 2)` in `[0, 1]^2`,
$C_n(X) \le C_n(Y) + 19 \sum_{i : X_i \ne Y_i} r_i(X)$. -/
theorem facilityLocationCost_le_add_nineteen_mul_sum_ne {n : ℕ}
    {X Y : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ i, X i ∈ unitSquare) (hY : ∀ i, Y i ∈ unitSquare) :
    facilityLocationCost X ≤
      facilityLocationCost Y +
        19 * ∑ i : Fin n, Set.indicator {j | X j ≠ Y j} (fun j ↦ pointRadius X (X j)) i := by
  simp_rw [facilityLocationCost_eq_in]
  exact facilityLocationCostIn_le_add_nineteen_mul_sum_ne hX hY

/-- Deterministic $\ell^2$ radius budget bound: since $r_i(X) \le 1$ and
$\sum_{i=1}^n r_i(X) \le 15 n^{2/3}$ for $X \subseteq [0, 1]^2$, we have
$\sum_{i=1}^n r_i(X)^2 \le 15 n^{2/3}$. -/
theorem sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ 15 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_pointRadius_le_fifteen_mul_rpow_two_thirds hX)
  nlinarith [pointRadius_nonneg X (X i), pointRadius_le_one X i]

/-! ### 2. Weak Concentration Bounds (Theorem 3.2) -/

private lemma nonempty_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {D : Set α} (hD : ∀ᵐ x ∂μ, x ∈ D) : D.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hnull : μ Set.univ = 0 := by simpa [hEmpty] using ae_iff.mp hD
  have huniv : μ Set.univ = 1 := measure_univ
  simp [hnull] at huniv

private lemma pos_of_sum_pointRadius_sq_le {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) {s : ℝ}
    (hs : ∀ X : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, X i ∈ D) →
      ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ s) :
    0 < s := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hpos : 0 <
      ∑ i : Fin n, (pointRadius (fun _ : Fin n ↦ x₀) ((fun _ : Fin n ↦ x₀) i)) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ pow_pos (pointRadius_pos _ i) 2) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact hpos.trans_le (hs _ fun _ ↦ hx₀)

private lemma two_mul_exp_le_exp_of_threshold {N C t : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hsq : 2 * C * Real.log 2 * N ≤ t ^ 2) :
    2 * Real.exp (-(t ^ 2) / (C * N)) ≤ Real.exp (-(t ^ 2) / (2 * C * N)) := by
  have hdiv : Real.log 2 ≤ t ^ 2 / (2 * C * N) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hsq])
  have hexp_half : Real.exp (-(t ^ 2) / (2 * C * N)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(t ^ 2) / (2 * C * N)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    exact h1.trans_eq (by norm_num)
  have hsplit : Real.exp (-(t ^ 2) / (C * N)) =
      Real.exp (-(t ^ 2) / (2 * C * N)) * Real.exp (-(t ^ 2) / (2 * C * N)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  nlinarith [Real.exp_pos (-(t ^ 2) / (2 * C * N))]

/-- **Theorem 3.2 (`\label{thm:weak}`, general domain `(d, D, s)`, sharp factor `2`)**: for any
domain `D ⊆ EuclideanSpace ℝ (Fin d)`, any independent probability measures `μ` a.e. supported on
`D`, any upper bound `s` on $\sum_{i=1}^n r_i(X)^2$ over `D^n`, any median `M` of
`facilityLocationCostIn D`, and any $t \ge 0$ (`n ≥ 1`),
$\Pr(|C_n - M| \ge t) \le 2 \exp(-t^2 / (1444 s))$. -/
theorem weak_concentration_general_domain {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ D)
    {s : ℝ} (hs : ∀ X : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, X i ∈ D) →
      ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ s)
    {M t : ℝ} (hM : ((Measure.pi μ).map (facilityLocationCostIn D)).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {X | t ≤ |facilityLocationCostIn D X - M|} ≤
      2 * Real.exp (-(t ^ 2) / (1444 * s)) := by
  have hD : D.Nonempty := nonempty_of_ae_mem (hsupp ⟨0, hn⟩)
  have hs_pos : 0 < s := pos_of_sum_pointRadius_sq_le hn hD hs
  have hnull_compl : ∀ i : Fin n, (μ i) Dᶜ = 0 := fun i ↦ by
    simpa [Set.compl_def] using ae_iff.mp (hsupp i)
  choose N hN_sub hN_meas hN_null using fun i : Fin n ↦
    exists_measurable_superset_of_null (hnull_compl i)
  let S : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ (N i)ᶜ
  have hS_meas : ∀ i : Fin n, MeasurableSet (S i) := fun i ↦ (hN_meas i).compl
  have hS_sub : ∀ i : Fin n, S i ⊆ D := fun i x hx ↦ by
    by_contra hxD
    exact hx (hN_sub i hxD)
  have hS_ae : ∀ i : Fin n, ∀ᵐ x ∂μ i, x ∈ S i := fun i ↦ by
    rw [ae_iff]
    simpa [S] using hN_null i
  set c : ℝ := 361 * s
  have hc_pos : 0 < c := by positivity
  have hbound := talagrand_nonuniform_product_concentration_on μ
    (S := S) hS_meas hS_ae (measurable_facilityLocationCostIn hD n)
    (w := fun X i ↦ 19 * pointRadius X (X i)) hc_pos
    (fun X _ i ↦ mul_nonneg (by norm_num) (pointRadius_nonneg X (X i)))
    (fun X hX Y hY ↦ by
      have h1 := facilityLocationCostIn_le_add_nineteen_mul_sum_ne
        (fun i ↦ hS_sub i (hX i (Set.mem_univ i)))
        (fun i ↦ hS_sub i (hY i (Set.mem_univ i)))
      refine h1.trans_eq ?_
      rw [Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i = Y i <;> simp [h])
    (fun X hX ↦ by
      have hsq : (∑ i : Fin n, (19 * pointRadius X (X i)) ^ 2) =
          361 * ∑ i : Fin n, (pointRadius X (X i)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq]
      have hsum := hs X (fun i ↦ hS_sub i (hX i (Set.mem_univ i)))
      dsimp only [c]; linarith)
    hM ht
  refine hbound.trans_eq ?_
  congr 2; dsimp only [c]; ring

/-- Large-deviation prefactor-1 form of `weak_concentration_general_domain`: when
$\sqrt{2888 (\log 2) s} \le t$,
$\Pr(|C_n - M| \ge t) \le \exp(-t^2 / (2888 s))$. -/
theorem weak_concentration_general_domain_large_dev {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ D)
    {s : ℝ} (hs : ∀ X : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, X i ∈ D) →
      ∑ i : Fin n, (pointRadius X (X i)) ^ 2 ≤ s)
    {M t : ℝ} (hM : ((Measure.pi μ).map (facilityLocationCostIn D)).IsMedian M)
    (ht : Real.sqrt (2888 * Real.log 2 * s) ≤ t) :
    (Measure.pi μ).real {X | t ≤ |facilityLocationCostIn D X - M|} ≤
      Real.exp (-(t ^ 2) / (2888 * s)) := by
  have hD : D.Nonempty := nonempty_of_ae_mem (hsupp ⟨0, hn⟩)
  have hs_pos : 0 < s := pos_of_sum_pointRadius_sq_le hn hD hs
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht_nn : 0 ≤ t := (Real.sqrt_nonneg _).trans ht
  have hbase := weak_concentration_general_domain hn μ hsupp hs hM ht_nn
  have hsq : 2 * 1444 * Real.log 2 * s ≤ t ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (by positivity)] at hpow
    linarith
  have hexp := two_mul_exp_le_exp_of_threshold hs_pos (by norm_num : (0 : ℝ) < 1444) hsq
  refine hbase.trans (hexp.trans_eq ?_)
  congr 2; ring

/-- Distribution-free weak concentration (sharp factor `2`): for any product of independent
probability distributions `μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2))` supported on $[0, 1]^2$,
any median `M` of `facilityLocationCost`, and any $t \ge 0$ (`n ≥ 1`),
$\Pr(|C_n - M| \ge t) \le 2 \exp(-t^2 / (21660 n^{2/3}))$. -/
theorem weak_concentration_general_product {n : ℕ} (hn : 0 < n)
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ unitSquare)
    {M t : ℝ} (hM : ((Measure.pi μ).map facilityLocationCost).IsMedian M) (ht : 0 ≤ t) :
    (Measure.pi μ).real {X | t ≤ |facilityLocationCost X - M|} ≤
      2 * Real.exp (-(t ^ 2) / (21660 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
  have hEq : (facilityLocationCost (n := n)) = facilityLocationCostIn unitSquare :=
    funext facilityLocationCost_eq_in
  rw [hEq] at hM
  simp only [facilityLocationCost_eq_in]
  have hbound := weak_concentration_general_domain hn μ hsupp
    (fun _ hX ↦ sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds hX) hM ht
  refine hbound.trans_eq ?_
  congr 2; ring

/-- Large-deviation prefactor-1 form of `weak_concentration_general_product`: when
$\sqrt{43320 \log 2}\, n^{1/3} \le t$,
$\Pr(|C_n - M| \ge t) \le \exp(-t^2 / (43320 n^{2/3}))$. -/
theorem weak_concentration_general_product_large_dev {n : ℕ} (hn : 0 < n)
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin 2))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ unitSquare)
    {M t : ℝ} (hM : ((Measure.pi μ).map facilityLocationCost).IsMedian M)
    (ht : Real.sqrt (43320 * Real.log 2) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ t) :
    (Measure.pi μ).real {X | t ≤ |facilityLocationCost X - M|} ≤
      Real.exp (-(t ^ 2) / (43320 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht' : Real.sqrt (2888 * Real.log 2 * (15 * (n : ℝ) ^ (2 / 3 : ℝ))) ≤ t := by
    have h23 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hsqrt : Real.sqrt (2888 * Real.log 2 * (15 * (n : ℝ) ^ (2 / 3 : ℝ))) =
        Real.sqrt (43320 * Real.log 2) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show 2888 * Real.log 2 * (15 * (n : ℝ) ^ (2 / 3 : ℝ)) =
            (43320 * Real.log 2) * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 by rw [h23]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
    exact hsqrt.trans_le ht
  have hEq : (facilityLocationCost (n := n)) = facilityLocationCostIn unitSquare :=
    funext facilityLocationCost_eq_in
  rw [hEq] at hM
  simp only [facilityLocationCost_eq_in]
  have hbound := weak_concentration_general_domain_large_dev hn μ hsupp
    (fun _ hX ↦ sum_pointRadius_sq_le_fifteen_mul_rpow_two_thirds hX) hM ht'
  refine hbound.trans_eq ?_
  congr 2; ring

/-- **Theorem 3.2 (`\label{thm:weak}`, sharp constant `2`)**: weak concentration of the facility
location cost around its median for `n ≥ 1` i.i.d. uniform points in $[0, 1]^2$: for any median `M`
of `facilityLocationCost` and any $t \ge 0$,
$\Pr(|C_n - M| \ge t) \le 2 \exp(-t^2 / (21660 n^{2/3}))$. -/
theorem weak_concentration_facilityLocationCost {n : ℕ} (hn : 0 < n)
    {M t : ℝ} (hM : ((uniformSampleMeasure n).map facilityLocationCost).IsMedian M)
    (ht : 0 ≤ t) :
    (uniformSampleMeasure n).real {X | t ≤ |facilityLocationCost X - M|} ≤
      2 * Real.exp (-(t ^ 2) / (21660 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
  rw [uniformSampleMeasure_def] at hM ⊢
  exact weak_concentration_general_product hn (fun _ ↦ uniformSquareMeasure)
    (fun _ ↦ ae_mem_unitSquare_uniformSquareMeasure) hM ht

/-- Large-deviation prefactor-1 form of Theorem 3.2 (`\label{thm:weak}`): when
$\sqrt{43320 \log 2}\, n^{1/3} \le t$,
$\Pr(|C_n - M| \ge t) \le \exp(-t^2 / (43320 n^{2/3}))$. -/
theorem weak_concentration_facilityLocationCost_large_dev {n : ℕ} (hn : 0 < n)
    {M t : ℝ} (hM : ((uniformSampleMeasure n).map facilityLocationCost).IsMedian M)
    (ht : Real.sqrt (43320 * Real.log 2) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ t) :
    (uniformSampleMeasure n).real {X | t ≤ |facilityLocationCost X - M|} ≤
      Real.exp (-(t ^ 2) / (43320 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
  rw [uniformSampleMeasure_def] at hM ⊢
  exact weak_concentration_general_product_large_dev hn (fun _ ↦ uniformSquareMeasure)
    (fun _ ↦ ae_mem_unitSquare_uniformSquareMeasure) hM ht

/-- Existential universal-constant form of Theorem 3.2 (`\label{thm:weak}`): there exists $C > 0$
such that for all `n ≥ 1`, any median `M` under `uniformSampleMeasure n`, and any $t \ge 0$,
$\Pr(|C_n - M| \ge t) \le 2 \exp(-t^2 / (C n^{2/3}))$. -/
theorem exists_const_weak_concentration_facilityLocationCost :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 0 < n → ∀ {M t : ℝ},
        ((uniformSampleMeasure n).map facilityLocationCost).IsMedian M → 0 ≤ t →
        (uniformSampleMeasure n).real {X | t ≤ |facilityLocationCost X - M|} ≤
          2 * Real.exp (-(t ^ 2) / (C * (n : ℝ) ^ (2 / 3 : ℝ))) :=
  ⟨21660, by norm_num, fun hn _ _ hM ht ↦ weak_concentration_facilityLocationCost hn hM ht⟩

/-- Existential universal-constant large-deviation prefactor-1 form of Theorem 3.2: there exist
$C, K > 0$ such that for all `n ≥ 1`, any median `M`, and all $t \ge K n^{1/3}$,
$\Pr(|C_n - M| \ge t) \le \exp(-t^2 / (C n^{2/3}))$. -/
theorem exists_const_weak_concentration_facilityLocationCost_large_dev :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {n : ℕ}, 0 < n → ∀ {M t : ℝ},
        ((uniformSampleMeasure n).map facilityLocationCost).IsMedian M →
        K * (n : ℝ) ^ (1 / 3 : ℝ) ≤ t →
        (uniformSampleMeasure n).real {X | t ≤ |facilityLocationCost X - M|} ≤
          Real.exp (-(t ^ 2) / (C * (n : ℝ) ^ (2 / 3 : ℝ))) :=
  ⟨43320, Real.sqrt (43320 * Real.log 2), by norm_num,
    Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    fun hn _ _ hM ht ↦ weak_concentration_facilityLocationCost_large_dev hn hM ht⟩

end Papers.arxiv_2012_04488
