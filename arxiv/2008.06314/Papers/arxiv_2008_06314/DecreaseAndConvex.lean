module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoa T. Bui, Ryan Loxton, Asghar Moeini, "A
   Note on the Finite Convergence of Alternating Projections", arXiv:2008.06314 (v1),
   https://arxiv.org/abs/2008.06314. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06314.FuzzySumRule

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Distance Decrease, Convex Set-Distance Characterization, and Transversality Conditions

Formalization of Sections 2 and 3 results from Hoa T. Bui, Ryan Loxton, and Asghar Moeini,
*A Note on the Finite Convergence of Alternating Projections* (`arXiv:2008.06314v1`,
`APM_Hv9.tex`):

1. **Open-ball counterexample and repaired distance decrease theorem** (Theorem 2, eq. (1)):
   `distance_decrease_open_ball_counterexample` (showing the open-ball `Metric.ball b ρ` wording
   in `APM_Hv9.tex:220-227` fails on `A = (-∞, 0] ⊆ ℝ`) and `distance_decrease` (repaired on
   `Metric.closedBall b ρ` via Ekeland's variational principle and
   `proximalSubdiff_fuzzy_sum_rule`).
2. **Minimum distance between convex sets** (Proposition 3, eq. (4)):
   `norm_sub_eq_setDist_iff_mem_proximalNormalCone`.
3. **Intrinsic transversality and Conditions 1, 1', 1'', and 2** (Definition 4 (eq. (5)),
   Conditions 1, 1', 1'', Remark 6, and Condition 2):
   `IsIntrinsicallyTransversalAt`, `SatisfiesCondition1`, `SatisfiesCondition1'`,
   `SatisfiesCondition1''`, `SatisfiesCondition2`, and Remark 6 equivalences.

## Formalization Notes

- In Theorem 2 (eq. (1), `APM_Hv9.tex:220-227`), the source states the infimum over the open ball
  `B_\rho(b)` (`Metric.ball b ρ`) with `ρ = ‖a - b‖`; `distance_decrease_open_ball_counterexample`
  shows that `B_\rho(b) ∩ B_\delta(a) ∩ A` can be empty (`sInf ∅ = 0`) while
  `d(b, A) > ‖a - b‖ - α δ`. Using `Metric.closedBall b ρ` repairs the statement
  (`distance_decrease`), and `SatisfiesCondition2` correspondingly uses
  `Metric.closedBall y ‖x - y‖`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2008_06314

/-! ### Auxiliary Variational and Norm Estimates -/

section Helpers

private lemma infDist_pos_of_isClosed_notMem {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty) {b : X} (hb : b ∉ A) :
    0 < Metric.infDist b A := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hA.isOpen_compl.mem_nhds hb)
  refine hr.trans_le ((Metric.le_infDist hAne).2 fun x hx ↦ ?_)
  by_contra hlt
  exact hball (Metric.mem_ball.2 (by rw [dist_comm]; exact not_le.1 hlt)) hx

private lemma sub_mem_proximalNormalCone_of_mem_nearestPts_inter_closedBall
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A : Set X} {a b : X} {r : ℝ} (hr : 0 < r)
    (hnear : a ∈ VariationalAnalysis.nearestPts (A ∩ Metric.closedBall a r) b) :
    b - a ∈ proximalNormalCone A a := by
  by_cases hba : b = a
  · rw [hba, sub_self]
    exact zero_mem_proximalNormalCone_iff.2 hnear.1.1
  · set ρ : ℝ := ‖b - a‖
    have hρ : 0 < ρ := norm_sub_pos_iff.2 hba
    set s : ℝ := min 1 (r / (2 * ρ))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hr (by positivity))
    have hs_le_one : s ≤ 1 := min_le_left _ _
    have hs_mul : s * ρ ≤ r / 2 := by
      calc s * ρ ≤ (r / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
        _ = r / 2 := by field_simp [hρ.ne']
    have hmem : a ∈ VariationalAnalysis.nearestPts A (a + s • (b - a)) := by
      rw [VariationalAnalysis.mem_nearestPts_iff]
      refine ⟨hnear.1.1, fun y hyA ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      by_cases hyr : y ∈ Metric.closedBall a r
      · have hdist := hnear.2 y ⟨hyA, hyr⟩
        rw [dist_eq_norm, dist_eq_norm] at hdist
        have hdecomp : b - y = (1 - s) • (b - a) + (a + s • (b - a) - y) := by
          rw [sub_smul, one_smul]
          abel
        have htri : ρ ≤ (1 - s) * ρ + ‖a + s • (b - a) - y‖ := by
          calc ρ = ‖b - a‖ := rfl
            _ ≤ ‖b - y‖ := hdist
            _ = ‖(1 - s) • (b - a) + (a + s • (b - a) - y)‖ := by rw [hdecomp]
            _ ≤ ‖(1 - s) • (b - a)‖ + ‖a + s • (b - a) - y‖ := norm_add_le _ _
            _ = (1 - s) * ρ + ‖a + s • (b - a) - y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs_le_one)]
        linarith
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyr
        have htri : ‖y - a‖ ≤ ‖a + s • (b - a) - y‖ + s * ρ := by
          have h1 := norm_add_le (y - (a + s • (b - a))) (a + s • (b - a) - a)
          rw [sub_add_sub_cancel, norm_sub_rev y (a + s • (b - a)), add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hs_pos.le] at h1
          exact h1
        linarith
    have hcone := sub_mem_proximalNormalCone_of_mem_nearestPts hmem
    rw [add_sub_cancel_left] at hcone
    have hsmul := smul_mem_proximalNormalCone hcone (inv_nonneg.2 hs_pos.le)
    rwa [inv_smul_smul₀ hs_pos.ne'] at hsmul

private lemma norm_sub_unit_le_of_mem_proximalSubdiff_norm_add_norm
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {b x₀ x₂ v₂ : X} (hx₂b : x₂ ≠ b) {α' : ℝ} (hα' : 0 ≤ α')
    (hv₂ : v₂ ∈ proximalSubdiff (fun z ↦ ((‖z - b‖ + α' * ‖z - x₀‖ : ℝ) : EReal)) x₂) :
    ‖v₂ - ‖x₂ - b‖⁻¹ • (x₂ - b)‖ ≤ α' := by
  set u₂ : X := ‖x₂ - b‖⁻¹ • (x₂ - b)
  set w : X := v₂ - u₂
  by_cases hw : w = 0
  · simp [w, hw, hα']
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hb_pos : 0 < ‖x₂ - b‖ := norm_sub_pos_iff.2 hx₂b
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
    obtain ⟨_, _, σ, r₀, hσ, hr₀, hprox⟩ := hv₂
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set D : ℝ := ‖w‖ / ‖x₂ - b‖ + σ * ‖w‖ + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set t : ℝ := min (r₀ / (2 * ‖w‖)) (min (‖x₂ - b‖ / (2 * ‖w‖)) (η / D))
    have ht_pos : 0 < t :=
      lt_min (div_pos hr₀ (by positivity))
        (lt_min (div_pos hb_pos (by positivity)) (div_pos hη hD_pos))
    have ht_r₀ : t * ‖w‖ < r₀ := by
      calc t * ‖w‖ ≤ (r₀ / (2 * ‖w‖)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
        _ = r₀ / 2 := by field_simp [hw_pos.ne']
        _ < r₀ := half_lt_self hr₀
    have ht_b : t * ‖w‖ ≤ ‖x₂ - b‖ / 2 := by
      calc t * ‖w‖ ≤ (‖x₂ - b‖ / (2 * ‖w‖)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hw_pos.le
        _ = ‖x₂ - b‖ / 2 := by field_simp [hw_pos.ne']
    have ht_η : t * D ≤ η := by
      calc t * D ≤ (η / D) * D :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hD_pos.le
        _ = η := div_mul_cancel₀ η hD_pos.ne'
    have hball : x₂ + t • w ∈ Metric.ball x₂ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_r₀
    have hsub := hprox (x₂ + t • w) hball
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left] at hsub
    have hnorm_x₀ : ‖x₂ + t • w - x₀‖ - ‖x₂ - x₀‖ ≤ t * ‖w‖ := by
      have h1 : (x₂ + t • w - x₀) - (x₂ - x₀) = t • w := by abel
      calc ‖x₂ + t • w - x₀‖ - ‖x₂ - x₀‖ ≤ ‖(x₂ + t • w - x₀) - (x₂ - x₀)‖ :=
            norm_sub_norm_le _ _
        _ = ‖t • w‖ := by rw [h1]
        _ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hnorm_b : ‖x₂ + t • w - b‖ - ‖x₂ - b‖ ≤
        t * inner ℝ u₂ w + (t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖ := by
      set M : ℝ := ‖x₂ - b‖ + t * inner ℝ u₂ w + (t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖
      have hinner_abs : |inner ℝ u₂ w| ≤ ‖w‖ := by
        simpa [hu₂_norm] using abs_real_inner_le_norm u₂ w
      have hbase_ge : ‖x₂ - b‖ / 2 ≤ ‖x₂ - b‖ + t * inner ℝ u₂ w := by
        have h1 : -(t * ‖w‖) ≤ t * inner ℝ u₂ w := by
          nlinarith [neg_abs_le (inner ℝ u₂ w)]
        linarith
      have hM_nn : 0 ≤ M := by
        dsimp [M]
        have : 0 ≤ (t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖ := by positivity
        linarith
      have hsq : ‖x₂ + t • w - b‖ ^ 2 ≤ M ^ 2 := by
        have hrew : x₂ + t • w - b = (x₂ - b) + t • w := by abel
        rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have hu₂_inner : inner ℝ (x₂ - b) w = ‖x₂ - b‖ * inner ℝ u₂ w := by
          dsimp [u₂]
          rw [real_inner_smul_left]
          field_simp [hb_pos.ne']
        have hcross : 2 * (‖x₂ - b‖ + t * inner ℝ u₂ w) * ((t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖) ≥
            t ^ 2 * ‖w‖ ^ 2 := by
          have h1 : 2 * (‖x₂ - b‖ / 2) * ((t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖) ≤
              2 * (‖x₂ - b‖ + t * inner ℝ u₂ w) * ((t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h2 : 2 * (‖x₂ - b‖ / 2) * ((t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖) = t ^ 2 * ‖w‖ ^ 2 := by
            field_simp [hb_pos.ne']
          linarith
        dsimp [M]
        nlinarith [sq_nonneg (t * inner ℝ u₂ w), sq_nonneg ((t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖)]
      have hle_M : ‖x₂ + t • w - b‖ ≤ M := by
        nlinarith [norm_nonneg (x₂ + t • w - b)]
      dsimp [M] at hle_M
      linarith
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub
    have hmul_t : t * inner ℝ v₂ w ≤
        t * (inner ℝ u₂ w + α' * ‖w‖ + t * (‖w‖ ^ 2 / ‖x₂ - b‖ + σ * ‖w‖ ^ 2)) := by
      have hα_mul : α' * ‖x₂ + t • w - x₀‖ - α' * ‖x₂ - x₀‖ ≤ α' * (t * ‖w‖) := by
        have := mul_le_mul_of_nonneg_left hnorm_x₀ hα'
        linarith
      have hsq_tw : σ * (t * ‖w‖) ^ 2 = t * (σ * t * ‖w‖ ^ 2) := by ring
      have hmul_rhs : t * (inner ℝ u₂ w + α' * ‖w‖ + t * (‖w‖ ^ 2 / ‖x₂ - b‖ + σ * ‖w‖ ^ 2)) =
          t * inner ℝ u₂ w + α' * (t * ‖w‖) + (t ^ 2 * ‖w‖ ^ 2) / ‖x₂ - b‖ +
            t * (σ * t * ‖w‖ ^ 2) := by
        ring
      linarith
    have hdiv_t := le_of_mul_le_mul_left hmul_t ht_pos
    have hw_sq : ‖w‖ ^ 2 = inner ℝ v₂ w - inner ℝ u₂ w := by
      dsimp [w]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    have hw_le : ‖w‖ ^ 2 ≤ (α' + η) * ‖w‖ := by
      have hquad : t * (‖w‖ ^ 2 / ‖x₂ - b‖ + σ * ‖w‖ ^ 2) =
          (t * (‖w‖ / ‖x₂ - b‖ + σ * ‖w‖)) * ‖w‖ := by ring
      have hD_le : t * (‖w‖ / ‖x₂ - b‖ + σ * ‖w‖) ≤ η := by
        have : ‖w‖ / ‖x₂ - b‖ + σ * ‖w‖ ≤ D := by dsimp [D]; linarith
        exact (mul_le_mul_of_nonneg_left this ht_pos.le).trans ht_η
      nlinarith
    nlinarith

private lemma norm_unit_sub_unit_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p q : X} (hp : p ≠ 0) (hq : q ≠ 0) :
    ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ≤ 2 * ‖p - q‖ / ‖p‖ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hdecomp : ‖p‖⁻¹ • p - ‖q‖⁻¹ • q = ‖p‖⁻¹ • (p - q) + (‖p‖⁻¹ - ‖q‖⁻¹) • q := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ≤ ‖p‖⁻¹ * ‖p - q‖ + |‖p‖⁻¹ - ‖q‖⁻¹| * ‖q‖ := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp_pos.le), Real.norm_eq_abs]
  have h2 : |‖p‖⁻¹ - ‖q‖⁻¹| * ‖q‖ ≤ ‖p - q‖ / ‖p‖ := by
    have hinv : ‖p‖⁻¹ - ‖q‖⁻¹ = (‖q‖ - ‖p‖) / (‖p‖ * ‖q‖) := by
      field_simp [hp_pos.ne', hq_pos.ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hp_pos hq_pos)]
    have hcancel : |‖q‖ - ‖p‖| / (‖p‖ * ‖q‖) * ‖q‖ = |‖q‖ - ‖p‖| / ‖p‖ := by
      field_simp [hp_pos.ne', hq_pos.ne']
    rw [hcancel]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le q p
  have h3 : ‖p‖⁻¹ * ‖p - q‖ = ‖p - q‖ / ‖p‖ := inv_mul_eq_div _ _
  have hring : ‖p - q‖ / ‖p‖ + ‖p - q‖ / ‖p‖ = 2 * ‖p - q‖ / ‖p‖ := by ring
  linarith

end Helpers

/-! ### Theorem 2: Counterexample on Open Ball and Repaired Distance Decrease -/

section DistanceDecrease

/-- **Open-ball counterexample to Theorem 2** (eq. (1), `APM_Hv9.tex:220-227`):
on `A = (-∞, 0] ⊆ ℝ` with `a = 0`, `b = 1`, `ρ = ‖a - b‖ = 1`, `α = 1 / 2`, and `δ = 1`, the
open-ball intersection `Metric.ball b ρ ∩ Metric.ball a δ ∩ A` is empty, while
`Metric.infDist b A = 1 > 1 / 2 = ‖a - b‖ - α * δ`. -/
theorem distance_decrease_open_ball_counterexample :
    ∃ (A : Set ℝ) (a b ρ α δ : ℝ),
      IsClosed A ∧ a ∈ A ∧ b ∉ A ∧ ρ = ‖a - b‖ ∧ 0 < α ∧ 0 < δ ∧
      (Metric.ball b ρ ∩ Metric.ball a δ ∩ A = ∅) ∧
      Metric.infDist b A > ‖a - b‖ - α * δ := by
  refine ⟨Set.Iic (0 : ℝ), 0, 1, 1, 1 / 2, 1,
    isClosed_Iic, Set.mem_Iic.2 le_rfl, by simp, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_Iic,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx0
    rw [abs_lt] at hx1
    linarith
  · have hnorm : ‖(0 : ℝ) - 1‖ - (1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
    have hinf_ge : (1 : ℝ) ≤ Metric.infDist 1 (Set.Iic (0 : ℝ)) := by
      refine (Metric.le_infDist ⟨0, Set.mem_Iic.2 le_rfl⟩).2 fun x hx ↦ ?_
      rw [Set.mem_Iic] at hx
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    rw [gt_iff_lt, hnorm]
    linarith

/-- **Distance decrease lemma** (repaired Theorem 2, eq. (1), `APM_Hv9.tex:220-266`):
in a real Hilbert space `X`, if `A` is closed, `a ∈ A`, `b ∉ A`, `ρ = ‖a - b‖`, `0 < α`, `0 < δ`,
and `d((b - x) / ‖b - x‖, N_A(x)) ≥ α` for every
`x ∈ Metric.closedBall b ρ ∩ Metric.ball a δ ∩ A`, then `d(b, A) ≤ ‖a - b‖ - α * δ`. -/
theorem distance_decrease
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A : Set X} (hA : IsClosed A) {a b : X} (ha : a ∈ A) (hb : b ∉ A)
    {ρ α δ : ℝ} (hρ : ρ = ‖a - b‖) (hα : 0 < α) (hδ : 0 < δ)
    (hinf : α ≤ sInf {r : ℝ | ∃ x ∈ Metric.closedBall b ρ ∩ Metric.ball a δ ∩ A,
      r = Metric.infDist (‖b - x‖⁻¹ • (b - x)) (proximalNormalCone A x)}) :
    Metric.infDist b A ≤ ‖a - b‖ - α * δ := by
  by_contra hnot
  push Not at hnot
  set d₀ : ℝ := Metric.infDist b A
  have hd₀_pos : 0 < d₀ := infDist_pos_of_isClosed_notMem hA ⟨a, ha⟩ hb
  have hd₀_le_ρ : d₀ ≤ ρ := by
    rw [hρ, norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ha
  have hρ_pos : 0 < ρ := hd₀_pos.trans_le hd₀_le_ρ
  have hba_ne : b ≠ a := fun h ↦ hb (h ▸ ha)
  set S : Set ℝ := {r : ℝ | ∃ x ∈ Metric.closedBall b ρ ∩ Metric.ball a δ ∩ A,
    r = Metric.infDist (‖b - x‖⁻¹ • (b - x)) (proximalNormalCone A x)}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact Metric.infDist_nonneg⟩
  have ha_mem_region : a ∈ Metric.closedBall b ρ ∩ Metric.ball a δ ∩ A := by
    refine ⟨⟨?_, Metric.mem_ball_self hδ⟩, ha⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hρ, norm_sub_rev]
  have hα_le_one : α ≤ 1 := by
    have hmem_S : Metric.infDist (‖b - a‖⁻¹ • (b - a)) (proximalNormalCone A a) ∈ S :=
      ⟨a, ha_mem_region, rfl⟩
    have hle_dist : Metric.infDist (‖b - a‖⁻¹ • (b - a)) (proximalNormalCone A a) ≤ 1 := by
      have h1 := Metric.infDist_le_dist_of_mem (zero_mem_proximalNormalCone_iff.2 ha)
        (x := ‖b - a‖⁻¹ • (b - a))
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hba_ne))] at h1
      exact h1
    exact hinf.trans ((csInf_le hS_bdd hmem_S).trans hle_dist)
  set α' : ℝ := max (α / 2) ((α + (ρ - d₀) / δ) / 2)
  have hα'_pos : 0 < α' := lt_of_lt_of_le (half_pos hα) (le_max_left _ _)
  have hα'_lt : α' < α := by
    refine max_lt (half_lt_self hα) ?_
    have hdiv : (ρ - d₀) / δ < α := by
      rw [div_lt_iff₀ hδ]
      linarith [hρ]
    linarith
  have hα'_ineq : ρ - α' * δ < d₀ := by
    have hdiv : (ρ - d₀) / δ < α' := by
      have h1 : (ρ - d₀) / δ < α := by
        rw [div_lt_iff₀ hδ]
        linarith [hρ]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  set r_a : ℝ := min (δ / 2) ((α' * δ - (ρ - d₀)) / (2 * α'))
  have hr_a_pos : 0 < r_a :=
    lt_min (half_pos hδ) (div_pos (by linarith) (by positivity))
  have hr_a_le_half : r_a ≤ δ / 2 := min_le_left _ _
  have hr_a_bound : 2 * α' * r_a ≤ α' * δ - (ρ - d₀) := by
    calc 2 * α' * r_a ≤ 2 * α' * ((α' * δ - (ρ - d₀)) / (2 * α')) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = α' * δ - (ρ - d₀) := by field_simp [hα'_pos.ne']
  set A_loc : Set X := A ∩ Metric.closedBall a r_a
  have hA_loc_ne : A_loc.Nonempty := ⟨a, ha, Metric.mem_closedBall_self hr_a_pos.le⟩
  have hinf_loc_le : Metric.infDist b A_loc ≤ ρ := by
    have := Metric.infDist_le_dist_of_mem (x := b)
      (s := A_loc) ⟨ha, Metric.mem_closedBall_self hr_a_pos.le⟩
    rwa [dist_eq_norm, norm_sub_rev, ← hρ] at this
  by_cases hloc_eq : Metric.infDist b A_loc = ρ
  · have hnear : a ∈ VariationalAnalysis.nearestPts A_loc b := by
      rw [VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist]
      exact ⟨⟨ha, Metric.mem_closedBall_self hr_a_pos.le⟩,
        by rw [dist_eq_norm, norm_sub_rev, ← hρ, hloc_eq]⟩
    have hcone : b - a ∈ proximalNormalCone A a :=
      sub_mem_proximalNormalCone_of_mem_nearestPts_inter_closedBall hr_a_pos hnear
    have hunit_cone : ‖b - a‖⁻¹ • (b - a) ∈ proximalNormalCone A a :=
      smul_mem_proximalNormalCone hcone (inv_nonneg.2 (norm_nonneg _))
    have h0 : Metric.infDist (‖b - a‖⁻¹ • (b - a)) (proximalNormalCone A a) = 0 :=
      Metric.infDist_zero_of_mem hunit_cone
    have hle := hinf.trans (csInf_le hS_bdd ⟨a, ha_mem_region, rfl⟩)
    linarith
  · have hloc_lt : Metric.infDist b A_loc < ρ := lt_of_le_of_ne hinf_loc_le hloc_eq
    obtain ⟨a₁, ha₁_loc, ha₁_lt⟩ := (Metric.infDist_lt_iff hA_loc_ne).1 hloc_lt
    rw [dist_eq_norm, norm_sub_rev] at ha₁_lt
    have ha₁A : a₁ ∈ A := ha₁_loc.1
    have ha₁_ball : ‖a₁ - a‖ ≤ r_a := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha₁_loc.2
    have : CompleteSpace A := hA.completeSpace_coe
    let φ : A → ℝ := fun x ↦ ‖(x : X) - b‖
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_lsc : LowerSemicontinuous φ := hφ_cont.lowerSemicontinuous
    have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    obtain ⟨x₀_sub, hEk1, hEk2⟩ :=
      hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hα'_pos ⟨a₁, ha₁A⟩
    set x₀ : X := x₀_sub.1
    have hx₀A : x₀ ∈ A := x₀_sub.2
    rw [Subtype.dist_eq, dist_eq_norm] at hEk1
    dsimp [φ] at hEk1
    have hx₀_b_lt : ‖x₀ - b‖ < ρ := by
      have hnn : 0 ≤ α' * ‖x₀ - a₁‖ := by positivity
      linarith
    have hd₀_le_x₀ : d₀ ≤ ‖x₀ - b‖ := by
      rw [← norm_sub_rev, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hx₀A
    have hx₀_a_lt : ‖x₀ - a‖ < δ := by
      have h1 : α' * ‖x₀ - a₁‖ ≤ ρ - d₀ := by linarith
      have h2 : α' * ‖x₀ - a₁‖ < α' * (δ - 2 * r_a) := by linarith
      have h3 : ‖x₀ - a₁‖ < δ - 2 * r_a := lt_of_mul_lt_mul_left h2 hα'_pos.le
      have htri : ‖x₀ - a‖ ≤ ‖x₀ - a₁‖ + ‖a₁ - a‖ := by
        have := norm_add_le (x₀ - a₁) (a₁ - a)
        rwa [sub_add_sub_cancel] at this
      linarith
    let f₂ : X → ℝ := fun z ↦ ‖z - b‖ + α' * ‖z - x₀‖
    have h0_sub : (0 : X) ∈ proximalSubdiff (fun z ↦ indicatorEReal A z + (f₂ z : EReal)) x₀ := by
      rw [mem_proximalSubdiff_iff, indicatorEReal_of_mem hx₀A, zero_add]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 0, 1, le_rfl, zero_lt_one, fun y _ ↦ ?_⟩
      by_cases hyA : y ∈ A
      · rw [indicatorEReal_of_mem hyA, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        simp only [inner_zero_left, zero_mul, sub_self, add_zero, f₂, sub_self, norm_zero,
          mul_zero]
        by_cases hyx₀ : y = x₀
        · simp [hyx₀]
        · have hlt := hEk2 ⟨y, hyA⟩ (Subtype.ext_iff.not.2 hyx₀)
          rw [Subtype.dist_eq, dist_eq_norm] at hlt
          dsimp [φ] at hlt
          exact hlt.le
      · rw [indicatorEReal_of_notMem hyA, EReal.top_add_coe]
        exact le_top
    set C_ε : ℝ := 4 / d₀ + 2
    have hC_ε_pos : 0 < C_ε := by dsimp [C_ε]; positivity
    set ε : ℝ := min ((α - α') / C_ε)
      (min ((ρ - ‖x₀ - b‖) / 2) (min ((δ - ‖x₀ - a‖) / 2) (d₀ / 4)))
    have hε_pos : 0 < ε :=
      lt_min (div_pos (by linarith) hC_ε_pos)
        (lt_min (half_pos (by linarith)) (lt_min (half_pos (by linarith)) (by positivity)))
    have hε_α : (4 / d₀ + 1) * ε < α - α' := by
      have h1 : ε ≤ (α - α') / C_ε := min_le_left _ _
      have h2 : C_ε * ε ≤ α - α' := by
        calc C_ε * ε ≤ C_ε * ((α - α') / C_ε) := mul_le_mul_of_nonneg_left h1 hC_ε_pos.le
          _ = α - α' := mul_div_cancel₀ _ hC_ε_pos.ne'
      dsimp [C_ε] at h2
      linarith
    have hε_ρ : ε < ρ - ‖x₀ - b‖ :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (by linarith))
    have hε_δ : ε < δ - ‖x₀ - a‖ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self (by linarith)))
    have hε_d₀ : ε ≤ d₀ / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hf₂_lip : ∀ u ∈ Metric.closedBall x₀ 1, ∀ v ∈ Metric.closedBall x₀ 1,
        |f₂ u - f₂ v| ≤ (1 + α') * ‖u - v‖ := by
      intro u _ v _
      dsimp [f₂]
      have hrew : (‖u - b‖ + α' * ‖u - x₀‖) - (‖v - b‖ + α' * ‖v - x₀‖) =
          (‖u - b‖ - ‖v - b‖) + α' * (‖u - x₀‖ - ‖v - x₀‖) := by ring
      rw [hrew]
      have h1 : |‖u - b‖ - ‖v - b‖| ≤ ‖u - v‖ := by
        have hsub_eq : (u - b) - (v - b) = u - v := by abel
        simpa [hsub_eq] using abs_norm_sub_norm_le (u - b) (v - b)
      have h2 : |‖u - x₀‖ - ‖v - x₀‖| ≤ ‖u - v‖ := by
        have hsub_eq : (u - x₀) - (v - x₀) = u - v := by abel
        simpa [hsub_eq] using abs_norm_sub_norm_le (u - x₀) (v - x₀)
      calc |(‖u - b‖ - ‖v - b‖) + α' * (‖u - x₀‖ - ‖v - x₀‖)|
          ≤ |‖u - b‖ - ‖v - b‖| + |α' * (‖u - x₀‖ - ‖v - x₀‖)| := abs_add_le _ _
        _ = |‖u - b‖ - ‖v - b‖| + α' * |‖u - x₀‖ - ‖v - x₀‖| := by
            rw [abs_mul, abs_of_pos hα'_pos]
        _ ≤ ‖u - v‖ + α' * ‖u - v‖ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hα'_pos.le)
        _ = (1 + α') * ‖u - v‖ := by ring
    obtain ⟨x₁, x₂, v₁, v₂, hx₁_ball, hx₂_ball, _, _, hv₁_sub, hv₂_sub, hsum_lt⟩ :=
      proximalSubdiff_fuzzy_sum_rule (lowerSemicontinuous_indicatorEReal hA)
        (by simp [hx₀A]) (by simp [hx₀A]) (by positivity) zero_lt_one hf₂_lip h0_sub hε_pos
    rw [Metric.mem_ball, dist_eq_norm] at hx₁_ball hx₂_ball
    have hx₁A : x₁ ∈ A := by
      by_contra hnotA
      have htop := hv₁_sub.2.1
      rw [indicatorEReal_of_notMem hnotA] at htop
      exact htop rfl
    have hv₁_cone : v₁ ∈ proximalNormalCone A x₁ := by
      rwa [← proximalSubdiff_indicatorEReal_eq_proximalNormalCone hx₁A]
    have hx₁_b_ge : d₀ ≤ ‖x₁ - b‖ := by
      rw [← norm_sub_rev, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hx₁A
    have hx₁_b_ne : x₁ - b ≠ 0 := norm_pos_iff.1 (hd₀_pos.trans_le hx₁_b_ge)
    have hx₁_bx_ne : b - x₁ ≠ 0 := neg_ne_zero.1 (by simpa using hx₁_b_ne)
    have hx₂_b_ge : 3 * d₀ / 4 ≤ ‖x₂ - b‖ := by
      have htri : ‖x₀ - b‖ ≤ ‖x₂ - b‖ + ‖x₂ - x₀‖ := by
        have h1 : ‖x₀ - b‖ ≤ ‖x₂ - b‖ + ‖x₀ - x₂‖ := by
          have hrew : x₀ - b = (x₂ - b) + (x₀ - x₂) := by abel
          rw [hrew]
          exact norm_add_le _ _
        rwa [norm_sub_rev x₀ x₂] at h1
      linarith
    have hx₂_b_ne : x₂ ≠ b := sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
    have hv₂_bound : ‖v₂ - ‖x₂ - b‖⁻¹ • (x₂ - b)‖ ≤ α' :=
      norm_sub_unit_le_of_mem_proximalSubdiff_norm_add_norm hx₂_b_ne hα'_pos.le hv₂_sub
    have hunit_diff : ‖‖x₁ - b‖⁻¹ • (x₁ - b) - ‖x₂ - b‖⁻¹ • (x₂ - b)‖ ≤ 4 * ε / d₀ := by
      have h1 := norm_unit_sub_unit_le hx₁_b_ne (sub_ne_zero.2 hx₂_b_ne)
      have h12 : ‖(x₁ - b) - (x₂ - b)‖ ≤ 2 * ε := by
        have hrew : (x₁ - b) - (x₂ - b) = (x₁ - x₀) + (x₀ - x₂) := by abel
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev x₀ x₂]
        linarith
      have hnum : 2 * ‖(x₁ - b) - (x₂ - b)‖ / ‖x₁ - b‖ ≤ 4 * ε / d₀ := by
        calc 2 * ‖(x₁ - b) - (x₂ - b)‖ / ‖x₁ - b‖
            ≤ 2 * (2 * ε) / d₀ :=
              div_le_div₀ (by positivity) (by linarith) hd₀_pos hx₁_b_ge
          _ = 4 * ε / d₀ := by ring
      exact h1.trans hnum
    have hv₁_dist : ‖‖b - x₁‖⁻¹ • (b - x₁) - v₁‖ < α := by
      have hneg : ‖b - x₁‖⁻¹ • (b - x₁) = -(‖x₁ - b‖⁻¹ • (x₁ - b)) := by
        have hbx : b - x₁ = -(x₁ - b) := by abel
        rw [hbx, norm_neg, smul_neg]
      have hdecomp : ‖b - x₁‖⁻¹ • (b - x₁) - v₁ =
          (‖x₂ - b‖⁻¹ • (x₂ - b) - ‖x₁ - b‖⁻¹ • (x₁ - b)) +
            (v₂ - ‖x₂ - b‖⁻¹ • (x₂ - b)) + (0 - (v₁ + v₂)) := by
        rw [hneg]
        abel
      rw [hdecomp]
      have htri1 := norm_add_le
        ((‖x₂ - b‖⁻¹ • (x₂ - b) - ‖x₁ - b‖⁻¹ • (x₁ - b)) + (v₂ - ‖x₂ - b‖⁻¹ • (x₂ - b)))
        (0 - (v₁ + v₂))
      have htri2 := norm_add_le
        (‖x₂ - b‖⁻¹ • (x₂ - b) - ‖x₁ - b‖⁻¹ • (x₁ - b))
        (v₂ - ‖x₂ - b‖⁻¹ • (x₂ - b))
      rw [norm_sub_rev (‖x₂ - b‖⁻¹ • (x₂ - b)) (‖x₁ - b‖⁻¹ • (x₁ - b))] at htri2
      have hε_expand : 4 * ε / d₀ + ε = (4 / d₀ + 1) * ε := by ring
      linarith
    have hx₁_region : x₁ ∈ Metric.closedBall b ρ ∩ Metric.ball a δ ∩ A := by
      refine ⟨⟨?_, ?_⟩, hx₁A⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖x₁ - b‖ ≤ ‖x₁ - x₀‖ + ‖x₀ - b‖ := by
          have := norm_add_le (x₁ - x₀) (x₀ - b)
          rwa [sub_add_sub_cancel] at this
        linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖x₁ - a‖ ≤ ‖x₁ - x₀‖ + ‖x₀ - a‖ := by
          have := norm_add_le (x₁ - x₀) (x₀ - a)
          rwa [sub_add_sub_cancel] at this
        linarith
    have hinf_x₁ : Metric.infDist (‖b - x₁‖⁻¹ • (b - x₁)) (proximalNormalCone A x₁) < α := by
      have hle := Metric.infDist_le_dist_of_mem hv₁_cone (x := ‖b - x₁‖⁻¹ • (b - x₁))
      rw [dist_eq_norm] at hle
      exact hle.trans_lt hv₁_dist
    have hcontra := hinf.trans (csInf_le hS_bdd ⟨x₁, hx₁_region, rfl⟩)
    linarith

end DistanceDecrease

/-! ### Proposition 3: Minimum Distance Between Convex Sets -/

section ConvexSetDist

/-- **Minimum distance between convex sets** (Proposition 3, eq. (4),
`APM_Hv9.tex:270-296`): for convex subsets `A, B` of a real inner product space `X` and points
`a ∈ A`, `b ∈ B`, `‖a - b‖ = setDist A B` if and only if `b - a ∈ proximalNormalCone A a` and
`a - b ∈ proximalNormalCone B b`. -/
theorem norm_sub_eq_setDist_iff_mem_proximalNormalCone
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : Set X} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    ‖a - b‖ = setDist A B ↔ b - a ∈ proximalNormalCone A a ∧ a - b ∈ proximalNormalCone B b := by
  refine ⟨fun hdist ↦ ⟨?_, ?_⟩, fun ⟨hbA, haB⟩ ↦ ?_⟩
  · apply sub_mem_proximalNormalCone_of_mem_nearestPts
    rw [VariationalAnalysis.mem_nearestPts_iff]
    refine ⟨ha, fun x hx ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev b a, hdist, norm_sub_rev b x, ← dist_eq_norm]
    exact setDist_le_dist hx hb
  · apply sub_mem_proximalNormalCone_of_mem_nearestPts
    rw [VariationalAnalysis.mem_nearestPts_iff]
    refine ⟨hb, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hdist, ← dist_eq_norm]
    exact setDist_le_dist ha hy
  · rw [proximalNormalCone_eq_convexNormalCone_of_convex hA] at hbA
    rw [proximalNormalCone_eq_convexNormalCone_of_convex hB] at haB
    refine le_antisymm ?_ ?_
    · rw [le_setDist_iff ⟨a, ha⟩ ⟨b, hb⟩]
      intro x hx y hy
      rw [dist_eq_norm]
      have hdecomp : x - y = (a - b) + ((x - a) + (b - y)) := by abel
      have hsq : ‖a - b‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [hdecomp, norm_add_sq_real, inner_add_right]
        have h1 : inner ℝ (a - b) (x - a) = -inner ℝ (b - a) (x - a) := by
          have : a - b = -(b - a) := by abel
          rw [this, inner_neg_left]
        have h2 : inner ℝ (a - b) (b - y) = -inner ℝ (a - b) (y - b) := by
          have : b - y = -(y - b) := by abel
          rw [this, inner_neg_right]
        have hxa := hbA.2 x hx
        have hyb := haB.2 y hy
        nlinarith [sq_nonneg ‖(x - a) + (b - y)‖]
      nlinarith [norm_nonneg (a - b), norm_nonneg (x - y)]
    · simpa [dist_eq_norm] using setDist_le_dist ha hb

end ConvexSetDist

/-! ### Definition 4, Section 3 Transversality Conditions, and Remark 6 -/

section TransversalityConditions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Intrinsic transversality at a point** (Definition 4, eq. (5),
`APM_Hv9.tex:302-308`): `{A, B}` is intrinsically transversal at `xBar ∈ A ∩ B` with degree
`α ∈ (0, 1)` if there exists `ρ > 0` such that for all `x ∈ (A \ B) ∩ Metric.ball xBar ρ` and
`y ∈ (B \ A) ∩ Metric.ball xBar ρ`,
`max (d((x - y)/‖x - y‖, N_B(y))) (d((y - x)/‖y - x‖, N_A(x))) ≥ α`. -/
def IsIntrinsicallyTransversalAt (A B : Set X) (xBar : X) (α : ℝ) : Prop :=
  xBar ∈ A ∩ B ∧ α ∈ Set.Ioo 0 1 ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (A \ B) ∩ Metric.ball xBar ρ, ∀ y ∈ (B \ A) ∩ Metric.ball xBar ρ,
        α ≤ max
          (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
          (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))

/-- Definitional unfolding of `IsIntrinsicallyTransversalAt`. -/
theorem isIntrinsicallyTransversalAt_def (A B : Set X) (xBar : X) (α : ℝ) :
    IsIntrinsicallyTransversalAt A B xBar α =
      (xBar ∈ A ∩ B ∧ α ∈ Set.Ioo 0 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          ∀ x ∈ (A \ B) ∩ Metric.ball xBar ρ, ∀ y ∈ (B \ A) ∩ Metric.ball xBar ρ,
            α ≤ max
              (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
              (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))) :=
  rfl

/-- Logical characterization of `IsIntrinsicallyTransversalAt`. -/
@[simp, grind =]
theorem isIntrinsicallyTransversalAt_iff {A B : Set X} {xBar : X} {α : ℝ} :
    IsIntrinsicallyTransversalAt A B xBar α ↔
      xBar ∈ A ∩ B ∧ α ∈ Set.Ioo 0 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          ∀ x ∈ (A \ B) ∩ Metric.ball xBar ρ, ∀ y ∈ (B \ A) ∩ Metric.ball xBar ρ,
            α ≤ max
              (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
              (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x)) :=
  Iff.rfl

/-- **Condition 1** (`APM_Hv9.tex:335-338`): global transversality condition with
parameter `α ∈ (0, 1)` for all `x ∈ A \ B` and `y ∈ B` with `d(y, A) > d(A, B)`. -/
def SatisfiesCondition1 (A B : Set X) (α : ℝ) : Prop :=
  α ∈ Set.Ioo 0 1 ∧
    ∀ x ∈ A \ B, ∀ y ∈ B, setDist A B < Metric.infDist y A →
      α ≤ max
        (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
        (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))

/-- Definitional unfolding of `SatisfiesCondition1`. -/
theorem satisfiesCondition1_def (A B : Set X) (α : ℝ) :
    SatisfiesCondition1 A B α =
      (α ∈ Set.Ioo 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ B, setDist A B < Metric.infDist y A →
          α ≤ max
            (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
            (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))) :=
  rfl

/-- Logical characterization of `SatisfiesCondition1`. -/
@[simp, grind =]
theorem satisfiesCondition1_iff {A B : Set X} {α : ℝ} :
    SatisfiesCondition1 A B α ↔
      α ∈ Set.Ioo 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ B, setDist A B < Metric.infDist y A →
          α ≤ max
            (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
            (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x)) :=
  Iff.rfl

/-- **Condition 1'** (`APM_Hv9.tex:340-342`): localized transversality condition around a
minimum-distance pair `(a, b) ∈ A × B` (`‖a - b‖ = d(A, B) = d`) with parameter `α ∈ (0, 1)`. -/
def SatisfiesCondition1' (A B : Set X) (a b : X) (α : ℝ) : Prop :=
  a ∈ A ∧ b ∈ B ∧ ‖a - b‖ = setDist A B ∧ α ∈ Set.Ioo 0 1 ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (A \ B) ∩ Metric.ball b (2 * setDist A B + ρ),
        ∀ y ∈ (B \ A) ∩ Metric.ball a (2 * setDist A B + ρ),
          setDist A B < Metric.infDist y A →
            α ≤ max
              (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
              (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))

/-- Definitional unfolding of `SatisfiesCondition1'`. -/
theorem satisfiesCondition1'_def (A B : Set X) (a b : X) (α : ℝ) :
    SatisfiesCondition1' A B a b α =
      (a ∈ A ∧ b ∈ B ∧ ‖a - b‖ = setDist A B ∧ α ∈ Set.Ioo 0 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          ∀ x ∈ (A \ B) ∩ Metric.ball b (2 * setDist A B + ρ),
            ∀ y ∈ (B \ A) ∩ Metric.ball a (2 * setDist A B + ρ),
              setDist A B < Metric.infDist y A →
                α ≤ max
                  (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
                  (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))) :=
  rfl

/-- Logical characterization of `SatisfiesCondition1'`. -/
@[simp, grind =]
theorem satisfiesCondition1'_iff {A B : Set X} {a b : X} {α : ℝ} :
    SatisfiesCondition1' A B a b α ↔
      a ∈ A ∧ b ∈ B ∧ ‖a - b‖ = setDist A B ∧ α ∈ Set.Ioo 0 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          ∀ x ∈ (A \ B) ∩ Metric.ball b (2 * setDist A B + ρ),
            ∀ y ∈ (B \ A) ∩ Metric.ball a (2 * setDist A B + ρ),
              setDist A B < Metric.infDist y A →
                α ≤ max
                  (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
                  (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x)) :=
  Iff.rfl

/-- **Condition 1''** (`APM_Hv9.tex:348-350`): global intrinsic transversality for intersecting
sets `A ∩ B ≠ ∅` with constant `α ∈ (0, 1)`. -/
def SatisfiesCondition1'' (A B : Set X) (α : ℝ) : Prop :=
  (A ∩ B).Nonempty ∧ α ∈ Set.Ioo 0 1 ∧
    ∀ x ∈ A \ B, ∀ y ∈ B \ A,
      α ≤ max
        (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
        (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))

/-- Definitional unfolding of `SatisfiesCondition1''`. -/
theorem satisfiesCondition1''_def (A B : Set X) (α : ℝ) :
    SatisfiesCondition1'' A B α =
      ((A ∩ B).Nonempty ∧ α ∈ Set.Ioo 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ B \ A,
          α ≤ max
            (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
            (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x))) :=
  rfl

/-- Logical characterization of `SatisfiesCondition1''`. -/
@[simp, grind =]
theorem satisfiesCondition1''_iff {A B : Set X} {α : ℝ} :
    SatisfiesCondition1'' A B α ↔
      (A ∩ B).Nonempty ∧ α ∈ Set.Ioo 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ B \ A,
          α ≤ max
            (Metric.infDist (‖x - y‖⁻¹ • (x - y)) (proximalNormalCone B y))
            (Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x)) :=
  Iff.rfl

/-- **Condition 2** (`APM_Hv9.tex:714-722`, repaired with `Metric.closedBall`
around `y`): projection-based transversality condition with parameters `α ∈ (0, 1)` and
`β ∈ [0, 1]`. -/
def SatisfiesCondition2 (A B : Set X) (α β : ℝ) : Prop :=
  α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Icc 0 1 ∧
    ∀ x ∈ A \ B, ∀ y ∈ VariationalAnalysis.nearestPts B x,
      setDist A B < Metric.infDist y A →
        α ≤ sInf {r : ℝ | ∃ z ∈ A ∩ Metric.closedBall y ‖x - y‖ ∩
          Metric.ball x (α * (‖x - y‖ - β * setDist A B)),
          r = Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z)}

/-- Definitional unfolding of `SatisfiesCondition2`. -/
theorem satisfiesCondition2_def (A B : Set X) (α β : ℝ) :
    SatisfiesCondition2 A B α β =
      (α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Icc 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ VariationalAnalysis.nearestPts B x,
          setDist A B < Metric.infDist y A →
            α ≤ sInf {r : ℝ | ∃ z ∈ A ∩ Metric.closedBall y ‖x - y‖ ∩
              Metric.ball x (α * (‖x - y‖ - β * setDist A B)),
              r = Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z)}) :=
  rfl

/-- Logical characterization of `SatisfiesCondition2`. -/
@[simp, grind =]
theorem satisfiesCondition2_iff {A B : Set X} {α β : ℝ} :
    SatisfiesCondition2 A B α β ↔
      α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Icc 0 1 ∧
        ∀ x ∈ A \ B, ∀ y ∈ VariationalAnalysis.nearestPts B x,
          setDist A B < Metric.infDist y A →
            α ≤ sInf {r : ℝ | ∃ z ∈ A ∩ Metric.closedBall y ‖x - y‖ ∩
              Metric.ball x (α * (‖x - y‖ - β * setDist A B)),
              r = Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z)} :=
  Iff.rfl

/-- **Remark 6 (Condition 1 vs Condition 1'')** (`APM_Hv9.tex:344-350`): when `A` is closed and
`A ∩ B` is nonempty, `setDist A B = 0` and Condition 1 is equivalent to Condition 1''. -/
theorem satisfiesCondition1_iff_satisfiesCondition1''_of_inter_nonempty
    {A B : Set X} (hA : IsClosed A) (hAB : (A ∩ B).Nonempty) (α : ℝ) :
    SatisfiesCondition1 A B α ↔ SatisfiesCondition1'' A B α := by
  have hd : setDist A B = 0 := setDist_eq_zero_of_inter_nonempty hAB
  rcases hAB with ⟨w, hwA, hwB⟩
  refine ⟨fun ⟨hα, h1⟩ ↦ ⟨⟨w, ⟨hwA, hwB⟩⟩, hα, fun x hx y hy ↦ ?_⟩,
    fun ⟨_, hα, h1''⟩ ↦ ⟨hα, fun x hx y hyB hyA ↦ ?_⟩⟩
  · have hy_pos : setDist A B < Metric.infDist y A := by
      rw [hd]
      exact infDist_pos_of_isClosed_notMem hA ⟨w, hwA⟩ hy.2
    exact h1 x hx y hy.1 hy_pos
  · have hynotA : y ∉ A := by
      intro hyA_mem
      rw [hd, Metric.infDist_zero_of_mem hyA_mem] at hyA
      exact lt_irrefl 0 hyA
    exact h1'' x hx y ⟨hyB, hynotA⟩

/-- **Remark 6 (Definition 4 vs Condition 1' at `(xBar, xBar)`)** (`APM_Hv9.tex:344-346`):
when `A` is closed and `xBar ∈ A ∩ B`, intrinsic transversality of `{A, B}` at `xBar` with degree
`α` is equivalent to Condition 1' at `(xBar, xBar)` with constant `α`. -/
theorem isIntrinsicallyTransversalAt_iff_satisfiesCondition1'_self
    {A B : Set X} (hA : IsClosed A) {xBar : X} (hxBar : xBar ∈ A ∩ B) (α : ℝ) :
    IsIntrinsicallyTransversalAt A B xBar α ↔ SatisfiesCondition1' A B xBar xBar α := by
  have hd : setDist A B = 0 := setDist_eq_zero_of_inter_nonempty ⟨xBar, hxBar⟩
  refine ⟨fun ⟨_, hα, ρ, hρ, htr⟩ ↦
    ⟨hxBar.1, hxBar.2, by simp [hd], hα, ρ, hρ, fun x hx y hy _ ↦ ?_⟩,
    fun ⟨_, _, _, hα, ρ, hρ, hc1'⟩ ↦ ⟨hxBar, hα, ρ, hρ, fun x hx y hy ↦ ?_⟩⟩
  · simp only [hd, mul_zero, zero_add] at hx hy
    exact htr x hx y hy
  · have hy_pos : 0 < Metric.infDist y A :=
      infDist_pos_of_isClosed_notMem hA ⟨xBar, hxBar.1⟩ hy.1.2
    simp only [hd, mul_zero, zero_add] at hc1'
    exact hc1' x hx y hy hy_pos

/-- **Remark 6 (Condition 1'' implies Definition 4)** (`APM_Hv9.tex:352`): under Condition 1'',
`{A, B}` is intrinsically transversal at every point `xBar ∈ A ∩ B`. -/
theorem isIntrinsicallyTransversalAt_of_satisfiesCondition1''
    {A B : Set X} {xBar : X} (hxBar : xBar ∈ A ∩ B) {α : ℝ}
    (h : SatisfiesCondition1'' A B α) :
    IsIntrinsicallyTransversalAt A B xBar α := by
  obtain ⟨_, hα, h1''⟩ := h
  exact ⟨hxBar, hα, 1, zero_lt_one, fun x hx y hy ↦ h1'' x hx.1 y hy.1⟩

end TransversalityConditions

end Papers.arxiv_2008_06314
