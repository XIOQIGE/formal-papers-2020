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

public import Papers.arxiv_2008_06314.DecreaseAndConvex

/-!
# Finite and Linear Convergence of Alternating Projections

Formalization of the main convergence theorems from Sections 2 and 3 of Hoa T. Bui, Ryan Loxton,
and Asghar Moeini, *A Note on the Finite Convergence of Alternating Projections*
(`arXiv:2008.06314v1`, `APM_Hv9.tex`):

1. **Key one-step distance reduction lemma** (Lemma 7, eqs. (6)–(7)):
   `infDist_le_one_sub_sq_mul_norm`.
2. **Global finite and linear convergence under Condition 1** (Theorem 8, eqs. (9)–(10)):
   `finite_convergence_of_satisfiesCondition1` (part (i)) and
   `linear_convergence_of_satisfiesCondition1` (part (ii)).
3. **Local one-step finite and linear convergence under Condition 1'** (Theorem 13, eq. (13)):
   `one_step_convergence_of_satisfiesCondition1'` (part (i)) and
   `linear_convergence_of_satisfiesCondition1'` (part (ii)).
4. **Linear convergence under intrinsic transversality** (Theorem 5, Remark 14):
   `linear_convergence_of_isIntrinsicallyTransversalAt`.
5. **Finite and linear convergence under Condition 2 and Remark 16** (Theorem 15, eqs. (14) and
   (17)–(18), Remark 16): `finite_convergence_of_satisfiesCondition2` (part (i)),
   `linear_convergence_of_satisfiesCondition2` (part (ii)), `condition2_radius_lower_bound`,
   and `satisfiesCondition2_zero_of_satisfiesCondition1''`.

## Formalization Notes

- Just as Theorem 2 (eq. (1), `APM_Hv9.tex:220-227`) uses the open ball `B_\rho(b)` instead
  of the closed ball `\overline{B}_\rho(b)`, Condition 2 (`APM_Hv9.tex:714-722`)
  states the infimum over the open ball `B_\rho(y)` (`\rho = ‖x - y‖`). `SatisfiesCondition2`
  in `DecreaseAndConvex.lean` uses `Metric.closedBall y ‖x - y‖`, enabling Theorem 15.
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2008_06314

/-! ### Auxiliary Alternating-Projection and Normal-Cone Lemmas -/

section AuxLemmas

private lemma infDist_pos_of_isClosed_notMem {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty) {b : X} (hb : b ∉ A) :
    0 < Metric.infDist b A := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hA.isOpen_compl.mem_nhds hb)
  refine hr.trans_le ((Metric.le_infDist hAne).2 fun x hx ↦ ?_)
  by_contra hlt
  exact hball (Metric.mem_ball.2 (by rw [dist_comm]; exact not_le.1 hlt)) hx

private lemma IsAlternatingProjSeq.shift {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) :
    IsAlternatingProjSeq B A (fun n ↦ x (n + 1)) := by
  refine ⟨hx.odd_mem 0, fun k ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [hidx]
    exact (hx.2 k).2
  · dsimp only
    have hidx1 : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by ring
    have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hidx1, hidx2]
    exact (hx.2 (k + 1)).1

private lemma IsAlternatingProjSeq.norm_sub_succ_le {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (n : ℕ) :
    ‖x (n + 2) - x (n + 1)‖ ≤ ‖x (n + 1) - x n‖ := by
  simpa only [dist_eq_norm] using hx.dist_succ_le n

private lemma IsAlternatingProjSeq.norm_sub_le_of_le {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) {m n : ℕ} (hmn : m ≤ n) :
    ‖x (n + 1) - x n‖ ≤ ‖x (m + 1) - x m‖ := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (hx.norm_sub_succ_le _).trans ih

private lemma IsAlternatingProjSeq.setDist_le_norm_sub_succ {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (n : ℕ) :
    setDist A B ≤ ‖x (n + 1) - x n‖ := by
  simpa only [dist_eq_norm] using hx.setDist_le_dist_succ n

private lemma IsAlternatingProjSeq.infDist_even_eq_norm {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ) :
    Metric.infDist (x (2 * k)) B = ‖x (2 * k + 1) - x (2 * k)‖ := by
  have h := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 (hx.2 k).1).2
  rw [dist_comm, dist_eq_norm] at h
  exact h.symm

private lemma IsAlternatingProjSeq.infDist_odd_eq_norm {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ) :
    Metric.infDist (x (2 * k + 1)) A = ‖x (2 * k + 2) - x (2 * k + 1)‖ := by
  have h := (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.1 (hx.2 k).2).2
  rw [dist_comm, dist_eq_norm] at h
  exact h.symm

private lemma IsAlternatingProjSeq.infDist_odd_succ_le {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ) :
    Metric.infDist (x (2 * (k + 1) + 1)) A ≤ Metric.infDist (x (2 * k + 1)) A := by
  rw [hx.infDist_odd_eq_norm (k + 1), hx.infDist_odd_eq_norm k]
  simpa [Nat.add_assoc] using hx.norm_sub_le_of_le (show 2 * k + 1 ≤ 2 * (k + 1) + 1 by omega)

private lemma IsAlternatingProjSeq.norm_sub_even_eq_zero {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ)
    (hmem : x (2 * k) ∈ B ∨ x (2 * k + 1) ∈ A) :
    ‖x (2 * k + 2) - x (2 * k + 1)‖ = 0 := by
  have h2 : x (2 * k + 2) = x (2 * k + 1) := by
    rcases hmem with hkB | hk1A
    · have h1 : x (2 * k + 1) = x (2 * k) := by
        have := (hx.2 k).1
        rwa [VariationalAnalysis.nearestPts_eq_singleton_of_mem hkB,
          Set.mem_singleton_iff] at this
      have := (hx.2 k).2
      rw [h1, VariationalAnalysis.nearestPts_eq_singleton_of_mem (hx.even_mem k),
        Set.mem_singleton_iff] at this
      rw [this, h1]
    · have := (hx.2 k).2
      rwa [VariationalAnalysis.nearestPts_eq_singleton_of_mem hk1A, Set.mem_singleton_iff] at this
  rw [h2, sub_self, norm_zero]

private lemma IsAlternatingProjSeq.norm_sub_eq_setDist_of_infDist_odd_eq
    {X : Type*} [NormedAddCommGroup X] {A B : Set X} {x : ℕ → X}
    (hx : IsAlternatingProjSeq A B x) {N : ℕ}
    (hN : Metric.infDist (x (2 * N + 1)) A = setDist A B) {n : ℕ} (hn : 2 * N + 1 ≤ n) :
    ‖x (n + 1) - x n‖ = setDist A B := by
  refine le_antisymm ?_ (hx.setDist_le_norm_sub_succ n)
  calc ‖x (n + 1) - x n‖ ≤ ‖x (2 * N + 1 + 1) - x (2 * N + 1)‖ := hx.norm_sub_le_of_le hn
    _ = ‖x (2 * N + 2) - x (2 * N + 1)‖ := by ring_nf
    _ = Metric.infDist (x (2 * N + 1)) A := (hx.infDist_odd_eq_norm N).symm
    _ = setDist A B := hN

private lemma geom_le_of_step {X : Type*} [NormedAddCommGroup X] {x : ℕ → X} {q : ℝ}
    (hq0 : 0 ≤ q) (hstep : ∀ n : ℕ, ‖x (n + 2) - x (n + 1)‖ ≤ q * ‖x (n + 1) - x n‖) (n : ℕ) :
    ‖x (n + 1) - x n‖ ≤ q ^ n * ‖x 1 - x 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖x (n + 1 + 1) - x (n + 1)‖ ≤ q * ‖x (n + 1) - x n‖ := hstep n
      _ ≤ q * (q ^ n * ‖x 1 - x 0‖) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (n + 1) * ‖x 1 - x 0‖ := by ring

private lemma IsAlternatingProjSeq.exists_mem_inter_tendsto_of_geom
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) {r : ℝ} (hr1 : r < 1)
    (hstep : ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ r ^ n * ‖x 1 - x 0‖) :
    ∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar) := by
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric r ‖x 1 - x 0‖ hr1 fun n ↦ by
    rw [dist_comm, dist_eq_norm, mul_comm]; exact hstep n
  obtain ⟨xStar, htend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left 2 hab)
      fun b ↦ ⟨b, by omega⟩
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
  exact ⟨xStar, ⟨hA.mem_of_tendsto (htend.comp h2k) (Filter.Eventually.of_forall hx.even_mem),
    hB.mem_of_tendsto (htend.comp h2k1) (Filter.Eventually.of_forall hx.odd_mem)⟩, htend⟩

private lemma not_lt_at_floor_log_div {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq0 : 0 < q) (hq1 : q < 1) {D : ℕ → ℝ}
    (hind : ∀ k : ℕ, a < D k → D k ≤ q ^ (k + 1) * b) :
    let N : ℕ := ⌊Real.log (a / b) / Real.log q⌋₊
    ¬ (a < D N) := by
  intro N hDN
  have hb : 0 < b := ha.trans_le hab
  have hlog : Real.log (a / b) < ((N + 1 : ℕ) : ℝ) * Real.log q := by
    simpa [Real.log_pow] using Real.log_lt_log (div_pos ha hb) ((div_lt_iff₀ hb).2
      (hDN.trans_le (hind N hDN)))
  have hdiv : ((N + 1 : ℕ) : ℝ) < Real.log (a / b) / Real.log q :=
    (lt_div_iff_of_neg (Real.log_neg hq0 hq1)).2 hlog
  have hpos : 0 ≤ Real.log (a / b) / Real.log q := by
    have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hfloor : Real.log (a / b) / Real.log q < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.log (a / b) / Real.log q)
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  linarith

private lemma infDist_unit_rayCone_lt_of_mem_nearestPts
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {B : Set X} {x y z : X} (hxy : x ≠ y)
    (hy : y ∈ VariationalAnalysis.nearestPts B x)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hz_ball : z ∈ Metric.ball x (α * ‖x - y‖)) :
    z ∉ B ∧
      Metric.infDist (‖z - y‖⁻¹ • (z - y)) (proximalNormalCone B y) < α := by
  have hx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hz_notB : z ∉ B := by
    intro hzB
    have hmin := hy.2 z hzB
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x z] at hmin
    have hmul_lt : α * ‖x - y‖ < 1 * ‖x - y‖ := mul_lt_mul_of_pos_right hα.2 hx_pos
    linarith
  have hzy : z ≠ y := fun h ↦ hz_notB (h ▸ hy.1)
  have hray_sub : rayCone (x - y) ⊆ proximalNormalCone B y :=
    rayCone_subset_proximalNormalCone (sub_mem_proximalNormalCone_of_mem_nearestPts hy)
  have hle1 : Metric.infDist (‖z - y‖⁻¹ • (z - y)) (proximalNormalCone B y) ≤
      Metric.infDist (‖z - y‖⁻¹ • (z - y)) (rayCone (x - y)) :=
    (Metric.le_infDist (rayCone_nonempty _)).2 fun _ hw ↦
      Metric.infDist_le_dist_of_mem (hray_sub hw)
  have hsymm : Metric.infDist (‖z - y‖⁻¹ • (z - y)) (rayCone (x - y)) =
      Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (z - y)) :=
    infDist_unit_rayCone_symm (sub_ne_zero.2 hxy) (sub_ne_zero.2 hzy)
  have hle2 : Metric.infDist (‖x - y‖⁻¹ • (x - y)) (rayCone (z - y)) ≤
      dist (‖x - y‖⁻¹ • (x - y)) (‖x - y‖⁻¹ • (z - y)) :=
    Metric.infDist_le_dist_of_mem (smul_mem_rayCone (z - y) (inv_nonneg.2 hx_pos.le))
  have hdist_eq : dist (‖x - y‖⁻¹ • (x - y)) (‖x - y‖⁻¹ • (z - y)) =
      ‖x - y‖⁻¹ * ‖z - x‖ := by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), norm_sub_rev x z]
  have hlt_α : ‖x - y‖⁻¹ * ‖z - x‖ < α := by
    calc ‖x - y‖⁻¹ * ‖z - x‖ < ‖x - y‖⁻¹ * (α * ‖x - y‖) :=
          mul_lt_mul_of_pos_left hz_ball (inv_pos.2 hx_pos)
      _ = α := by field_simp [hx_pos.ne']
  exact ⟨hz_notB, hle1.trans_lt (hsymm ▸ hle2.trans_lt (hdist_eq ▸ hlt_α))⟩

end AuxLemmas

/-! ### Lemma 7: One-Step Distance Reduction -/

section Lemma7

/-- **One-step distance reduction** (Lemma 7, eqs. (6)–(7),
`APM_Hv9.tex:360-405`): if `A` is closed, `x ∈ A \ B`, `y ∈ P_B(x)` with `d(y, A) > d(A, B)`,
`α ∈ (0, 1)`, and the transversality lower bound holds on `A ∩ B_{α‖x - y‖}(x) \ B`, then
`d(y, A) ≤ (1 - α²) ‖x - y‖`. -/
theorem infDist_le_one_sub_sq_mul_norm
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) {x y : X} (hx : x ∈ A \ B)
    (hy : y ∈ VariationalAnalysis.nearestPts B x) (hdist : setDist A B < Metric.infDist y A)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hcond : ∀ z ∈ (A ∩ Metric.ball x (α * ‖x - y‖)) \ B,
      α ≤ max
        (Metric.infDist (‖z - y‖⁻¹ • (z - y)) (proximalNormalCone B y))
        (Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z))) :
    Metric.infDist y A ≤ (1 - α ^ 2) * ‖x - y‖ := by
  have hy_pos : 0 < Metric.infDist y A := (setDist_nonneg A B).trans_lt hdist
  have hy_notA : y ∉ A := fun hyA ↦ by
    rw [Metric.infDist_zero_of_mem hyA] at hy_pos; exact lt_irrefl 0 hy_pos
  have hxy : x ≠ y := fun h ↦ hy_notA (h ▸ hx.1)
  set ρ : ℝ := ‖x - y‖
  set δ : ℝ := α * ‖x - y‖
  have hδ_pos : 0 < δ := mul_pos hα.1 (norm_sub_pos_iff.2 hxy)
  set S : Set ℝ := {r : ℝ | ∃ z ∈ Metric.closedBall y ρ ∩ Metric.ball x δ ∩ A,
    r = Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z)}
  have hx_cb : x ∈ Metric.closedBall y ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hS_ne : S.Nonempty :=
    ⟨Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x), x,
      ⟨⟨hx_cb, Metric.mem_ball_self hδ_pos⟩, hx.1⟩, rfl⟩
  have hinf : α ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨z, ⟨⟨_, hz_ball⟩, hzA⟩, rfl⟩
    obtain ⟨hz_notB, hltB⟩ := infDist_unit_rayCone_lt_of_mem_nearestPts hxy hy hα hz_ball
    have hmax := hcond z ⟨⟨hzA, hz_ball⟩, hz_notB⟩
    exact le_of_not_gt fun hltA ↦ not_le_of_gt (max_lt hltB hltA) hmax
  calc Metric.infDist y A ≤ ‖x - y‖ - α * δ :=
        distance_decrease hA hx.1 hy_notA rfl hα.1 hδ_pos hinf
    _ = (1 - α ^ 2) * ‖x - y‖ := by dsimp [δ]; ring

end Lemma7

/-! ### Theorem 8: Global Finite and Linear Convergence Under Condition 1 -/

section Theorem8

private lemma satisfiesCondition1_symm_of_setDist_eq_zero
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : Set X} (hA : IsClosed A) {α : ℝ}
    (hcond : SatisfiesCondition1 A B α) (hd : setDist A B = 0) :
    SatisfiesCondition1 B A α := by
  refine ⟨hcond.1, fun y hy x hxA hx_infDist ↦ ?_⟩
  rw [setDist_symm, hd] at hx_infDist
  have hx_notB : x ∉ B := fun hxB ↦ by
    rw [Metric.infDist_zero_of_mem hxB] at hx_infDist; exact lt_irrefl 0 hx_infDist
  rw [max_comm]
  exact hcond.2 x ⟨hxA, hx_notB⟩ y hy.1
    (hd ▸ infDist_pos_of_isClosed_notMem hA ⟨x, hxA⟩ hy.2)

private lemma even_step_le_of_satisfiesCondition1
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) {α : ℝ} (hcond : SatisfiesCondition1 A B α)
    (hd : setDist A B = 0) {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ) :
    ‖x (2 * k + 2) - x (2 * k + 1)‖ ≤ (1 - α ^ 2) * ‖x (2 * k + 1) - x (2 * k)‖ := by
  obtain ⟨hα, h1⟩ := hcond
  have hq0 : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  by_cases hmem : x (2 * k) ∈ B ∨ x (2 * k + 1) ∈ A
  · rw [hx.norm_sub_even_eq_zero k hmem]; exact mul_nonneg hq0 (norm_nonneg _)
  · push Not at hmem
    have hdist_pos : setDist A B < Metric.infDist (x (2 * k + 1)) A :=
      hd ▸ infDist_pos_of_isClosed_notMem hA ⟨x 0, hx.1⟩ hmem.2
    have hlem := infDist_le_one_sub_sq_mul_norm hA ⟨hx.even_mem k, hmem.1⟩ (hx.2 k).1
      hdist_pos hα fun z ⟨⟨hzA, _⟩, hz_notB⟩ ↦
        h1 z ⟨hzA, hz_notB⟩ (x (2 * k + 1)) (hx.odd_mem k) hdist_pos
    rwa [hx.infDist_odd_eq_norm k, norm_sub_rev (x (2 * k)) (x (2 * k + 1))] at hlem

/-- **Theorem 8(i): Finite convergence under Condition 1** (eq. (9),
`APM_Hv9.tex:418-453`): when `A, B` are closed, `SatisfiesCondition1 A B α`
holds, and `0 < setDist A B`, any alternating projection sequence reaches `setDist A B` in at
most `2 * N + 1` steps, where `N = ⌊log (d(A, B) / d(x 0, B)) / log (1 - α²)⌋₊`. -/
theorem finite_convergence_of_satisfiesCondition1
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (_hB : IsClosed B)
    {α : ℝ} (hcond : SatisfiesCondition1 A B α)
    (hd : 0 < setDist A B) {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) :
    let N : ℕ := ⌊Real.log (setDist A B / Metric.infDist (x 0) B) / Real.log (1 - α ^ 2)⌋₊
    Metric.infDist (x (2 * N + 1)) A = setDist A B ∧
    ∀ n ≥ 2 * N + 1, ‖x (n + 1) - x n‖ = setDist A B := by
  obtain ⟨hα, h1⟩ := hcond
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have hstep : ∀ k : ℕ, setDist A B < Metric.infDist (x (2 * k + 1)) A →
      Metric.infDist (x (2 * k + 1)) A ≤ (1 - α ^ 2) * ‖x (2 * k + 1) - x (2 * k)‖ := by
    intro k hk
    have hnotB : x (2 * k) ∉ B := fun hmem ↦ by
      have hle := setDist_le_dist (hx.even_mem k) hmem; rw [dist_self] at hle; linarith
    have hlem := infDist_le_one_sub_sq_mul_norm hA ⟨hx.even_mem k, hnotB⟩ (hx.2 k).1 hk hα
      fun z ⟨⟨hzA, _⟩, hz_notB⟩ ↦ h1 z ⟨hzA, hz_notB⟩ (x (2 * k + 1)) (hx.odd_mem k) hk
    rwa [norm_sub_rev] at hlem
  have hind : ∀ k : ℕ, setDist A B < Metric.infDist (x (2 * k + 1)) A →
      Metric.infDist (x (2 * k + 1)) A ≤ (1 - α ^ 2) ^ (k + 1) * Metric.infDist (x 0) B := by
    intro k
    induction k with
    | zero => intro hk0; simpa [hx.infDist_even_eq_norm 0] using hstep 0 hk0
    | succ k ih =>
      intro hk1
      have hk : setDist A B < Metric.infDist (x (2 * k + 1)) A :=
        hk1.trans_le (hx.infDist_odd_succ_le k)
      calc Metric.infDist (x (2 * (k + 1) + 1)) A
          ≤ (1 - α ^ 2) * ‖x (2 * (k + 1) + 1) - x (2 * (k + 1))‖ := hstep (k + 1) hk1
        _ ≤ (1 - α ^ 2) * ‖x (2 * k + 2) - x (2 * k + 1)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hq0.le
            have h1' : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
            have h2' : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
            rw [h1', h2']; exact hx.norm_sub_succ_le (2 * k + 1)
        _ = (1 - α ^ 2) * Metric.infDist (x (2 * k + 1)) A := by rw [hx.infDist_odd_eq_norm k]
        _ ≤ (1 - α ^ 2) * ((1 - α ^ 2) ^ (k + 1) * Metric.infDist (x 0) B) :=
            mul_le_mul_of_nonneg_left (ih hk) hq0.le
        _ = (1 - α ^ 2) ^ (k + 1 + 1) * Metric.infDist (x 0) B := by ring
  have hd_le_inf0 : setDist A B ≤ Metric.infDist (x 0) B := by
    rw [setDist_symm]; exact setDist_le_infDist_left (A := B) (B := A) hx.1 ⟨x 1, hx.odd_mem 0⟩
  intro N
  have hnot_gt := not_lt_at_floor_log_div hd hd_le_inf0 hq0 hq1 hind
  have heq : Metric.infDist (x (2 * N + 1)) A = setDist A B :=
    le_antisymm (not_lt.1 hnot_gt) (setDist_le_infDist_left (hx.odd_mem N) ⟨x 0, hx.1⟩)
  exact ⟨heq, fun n hn ↦ hx.norm_sub_eq_setDist_of_infDist_odd_eq heq hn⟩

/-- **Theorem 8(ii): Global linear convergence under Condition 1** (eq. (10),
`APM_Hv9.tex:426-464`): when `A, B` are closed, `SatisfiesCondition1 A B α`
holds, and `setDist A B = 0`, any alternating projection sequence converges to a point
`xStar ∈ A ∩ B` with `‖x (n + 1) - x n‖ ≤ (1 - α²) ^ n ‖x 1 - x 0‖` for all `n : ℕ`. -/
theorem linear_convergence_of_satisfiesCondition1
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {α : ℝ} (hcond : SatisfiesCondition1 A B α)
    (hd : setDist A B = 0) {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) :
    (∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar)) ∧
    ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ (1 - α ^ 2) ^ n * ‖x 1 - x 0‖ := by
  have hq0 : 0 ≤ 1 - α ^ 2 := by nlinarith [hcond.1.1, hcond.1.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hcond.1.1, hcond.1.2]
  have hgeom := geom_le_of_step hq0 fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact even_step_le_of_satisfiesCondition1 hA hcond hd hx k
    · simpa [Nat.add_assoc] using even_step_le_of_satisfiesCondition1 hB
        (satisfiesCondition1_symm_of_setDist_eq_zero hA hcond hd)
        ((setDist_symm B A).trans hd) hx.shift k
  exact ⟨hx.exists_mem_inter_tendsto_of_geom hA hB hq1 hgeom, hgeom⟩

end Theorem8

/-! ### Theorem 13 & Theorem 5: Local Finite and Linear Convergence Under Condition 1' -/

section Theorem13And5

/-- **Theorem 13(i): One-step finite convergence under Condition 1'** (`APM_Hv9.tex:636-670`):
when `A` is closed, `SatisfiesCondition1' A B a b α` holds with
`0 < setDist A B`, any alternating projection sequence initiated in `Metric.ball a κ` (with
`κ = min (α² d(A, B)) (ρ / 2)`) attains `setDist A B` in one step. -/
theorem one_step_convergence_of_satisfiesCondition1'
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) {a b : X} {α : ℝ}
    (hcond : SatisfiesCondition1' A B a b α) (hd : 0 < setDist A B) :
    ∃ κ > 0, ∀ {x : ℕ → X}, IsAlternatingProjSeq A B x → x 0 ∈ Metric.ball a κ →
      Metric.infDist (x 1) A = setDist A B ∧ ∀ n ≥ 1, ‖x (n + 1) - x n‖ = setDist A B := by
  obtain ⟨haA, hbB, hab, hα, ρ, hρ, h1'⟩ := hcond
  set d : ℝ := setDist A B
  have hα_sq0 : 0 < α ^ 2 := sq_pos_of_pos hα.1
  refine ⟨min (α ^ 2 * d) (ρ / 2), lt_min (mul_pos hα_sq0 hd) (half_pos hρ), ?_⟩
  intro x hx hx0
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  have hκ1 : ‖x 0 - a‖ < α ^ 2 * d := hx0.trans_le (min_le_left _ _)
  have hκ2 : ‖x 0 - a‖ < ρ / 2 := hx0.trans_le (min_le_right _ _)
  have hx0_notB : x 0 ∉ B := fun hx0B ↦ by
    have hle := setDist_le_dist hx.1 hx0B; rw [dist_self] at hle; linarith
  have hx1_le_b : ‖x 1 - x 0‖ ≤ ‖b - x 0‖ := by
    have hmin := (hx.2 0).1.2 b hbB
    rwa [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at hmin
  have hb_x0_le : ‖b - x 0‖ ≤ d + ‖x 0 - a‖ := by
    have htri : ‖b - x 0‖ ≤ ‖b - a‖ + ‖a - x 0‖ := by
      have := norm_add_le (b - a) (a - x 0); rwa [sub_add_sub_cancel] at this
    rw [norm_sub_rev b a, norm_sub_rev a (x 0), hab] at htri; exact htri
  have hx1_ball : x 1 ∈ Metric.ball a (2 * d + ρ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖x 1 - a‖ ≤ ‖x 1 - x 0‖ + ‖x 0 - a‖ := by
      have := norm_add_le (x 1 - x 0) (x 0 - a); rwa [sub_add_sub_cancel] at this
    linarith
  have heq : Metric.infDist (x 1) A = d := by
    refine le_antisymm ?_ (setDist_le_infDist_left (hx.odd_mem 0) ⟨a, haA⟩)
    by_contra hgt; push Not at hgt
    have hx1_notA : x 1 ∉ A := fun hx1A ↦ by
      rw [Metric.infDist_zero_of_mem hx1A] at hgt; linarith
    have hlem := infDist_le_one_sub_sq_mul_norm hA ⟨hx.1, hx0_notB⟩ (hx.2 0).1 hgt hα
      fun z ⟨⟨hzA, hz_b0⟩, hz_notB⟩ ↦ by
        have hz_ball : z ∈ Metric.ball b (2 * d + ρ) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hzx : ‖z - x 0‖ < α * ‖x 0 - x 1‖ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz_b0
          have htri : ‖z - b‖ ≤ ‖z - x 0‖ + ‖x 0 - b‖ := by
            have := norm_add_le (z - x 0) (x 0 - b); rwa [sub_add_sub_cancel] at this
          have hx0_x1 : ‖x 0 - x 1‖ ≤ ‖x 0 - b‖ := by
            rwa [norm_sub_rev (x 0) (x 1), norm_sub_rev (x 0) b]
          have hα_mul : α * ‖x 0 - x 1‖ ≤ 1 * ‖x 0 - b‖ :=
            mul_le_mul hα.2.le hx0_x1 (norm_nonneg _) zero_le_one
          rw [norm_sub_rev (x 0) b] at hα_mul htri; linarith
        exact h1' z ⟨⟨hzA, hz_notB⟩, hz_ball⟩ (x 1) ⟨⟨hx.odd_mem 0, hx1_notA⟩, hx1_ball⟩ hgt
    have hd_le_step : d ≤ ‖x 0 - x 1‖ := by
      rw [← dist_eq_norm]; exact setDist_le_dist hx.1 (hx.odd_mem 0)
    have hα_sq_le : α ^ 2 * d ≤ α ^ 2 * ‖x 0 - x 1‖ :=
      mul_le_mul_of_nonneg_left hd_le_step hα_sq0.le
    rw [norm_sub_rev (x 0) (x 1)] at hlem hα_sq_le; linarith
  exact ⟨heq, fun n hn ↦ hx.norm_sub_eq_setDist_of_infDist_odd_eq (N := 0) heq hn⟩

private lemma even_step_le_of_local_ball
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) {a : X} (haA : a ∈ A) (haB : a ∈ B)
    {α ρ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hρ : 0 < ρ)
    (h1' : ∀ u ∈ (A \ B) ∩ Metric.ball a ρ, ∀ v ∈ (B \ A) ∩ Metric.ball a ρ,
      0 < Metric.infDist v A →
        α ≤ max
          (Metric.infDist (‖u - v‖⁻¹ • (u - v)) (proximalNormalCone B v))
          (Metric.infDist (‖v - u‖⁻¹ • (v - u)) (proximalNormalCone A u)))
    {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ)
    (hu_half : ‖x (2 * k) - a‖ < ρ / 2) (hv_half : ‖x (2 * k + 1) - a‖ < ρ / 2) :
    ‖x (2 * k + 2) - x (2 * k + 1)‖ ≤ (1 - α ^ 2) * ‖x (2 * k + 1) - x (2 * k)‖ := by
  have hq0 : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hd : setDist A B = 0 := setDist_eq_zero_of_inter_nonempty ⟨a, haA, haB⟩
  by_cases hmem : x (2 * k) ∈ B ∨ x (2 * k + 1) ∈ A
  · rw [hx.norm_sub_even_eq_zero k hmem]; exact mul_nonneg hq0 (norm_nonneg _)
  · push Not at hmem
    have hv_pos : 0 < Metric.infDist (x (2 * k + 1)) A :=
      infDist_pos_of_isClosed_notMem hA ⟨a, haA⟩ hmem.2
    have hv_ball : x (2 * k + 1) ∈ Metric.ball a ρ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [half_lt_self hρ]
    have huv_le_a : ‖x (2 * k) - x (2 * k + 1)‖ ≤ ‖x (2 * k) - a‖ := by
      have hmin := (hx.2 k).1.2 a haB; rwa [dist_eq_norm, dist_eq_norm] at hmin
    have hlem := infDist_le_one_sub_sq_mul_norm hA ⟨hx.even_mem k, hmem.1⟩ (hx.2 k).1
      (hd ▸ hv_pos) hα fun z ⟨⟨hzA, hz_bk⟩, hz_notB⟩ ↦ by
        have hz_ball : z ∈ Metric.ball a ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hzx : ‖z - x (2 * k)‖ < α * ‖x (2 * k) - x (2 * k + 1)‖ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz_bk
          have htri : ‖z - a‖ ≤ ‖z - x (2 * k)‖ + ‖x (2 * k) - a‖ := by
            have := norm_add_le (z - x (2 * k)) (x (2 * k) - a); rwa [sub_add_sub_cancel] at this
          have hα_mul : α * ‖x (2 * k) - x (2 * k + 1)‖ ≤ 1 * ‖x (2 * k) - a‖ :=
            mul_le_mul hα.2.le huv_le_a (norm_nonneg _) zero_le_one
          linarith
        exact h1' z ⟨⟨hzA, hz_notB⟩, hz_ball⟩
          (x (2 * k + 1)) ⟨⟨hx.odd_mem k, hmem.2⟩, hv_ball⟩ hv_pos
    rwa [hx.infDist_odd_eq_norm k, norm_sub_rev (x (2 * k)) (x (2 * k + 1))] at hlem

private lemma norm_sub_lt_half_of_geom_le {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {a : X} {α ρ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hscale : (1 / α ^ 2 + 1) * ‖x 0 - a‖ < ρ / 2)
    (hx1_le : ‖x 1 - x 0‖ ≤ ‖x 0 - a‖) (k : ℕ)
    (ih : ∀ j < k + 1, ‖x (j + 1) - x j‖ ≤ (1 - α ^ 2) ^ j * ‖x 1 - x 0‖) :
    ‖x (k + 1) - a‖ < ρ / 2 := by
  have hα_sq0 : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have hsum_tri : ∀ m : ℕ, ‖x m - a‖ ≤
      (∑ j ∈ Finset.range m, ‖x (j + 1) - x j‖) + ‖x 0 - a‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      have htri : ‖x (m + 1) - a‖ ≤ ‖x (m + 1) - x m‖ + ‖x m - a‖ := by
        have := norm_add_le (x (m + 1) - x m) (x m - a); rwa [sub_add_sub_cancel] at this
      linarith
  have hsum_geom : (∑ j ∈ Finset.range (k + 1), ‖x (j + 1) - x j‖) ≤
      (∑ j ∈ Finset.range (k + 1), (1 - α ^ 2) ^ j) * ‖x 1 - x 0‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ ih j (Finset.mem_range.1 hj)
  have hgeom_le : (∑ j ∈ Finset.range (k + 1), (1 - α ^ 2) ^ j) ≤ 1 / α ^ 2 := by
    rw [geom_sum_eq hq1.ne]
    have hrew : (1 - α ^ 2) ^ (k + 1) - 1 = -(1 - (1 - α ^ 2) ^ (k + 1)) := by ring
    have hden : 1 - α ^ 2 - 1 = -α ^ 2 := by ring
    rw [hrew, hden, neg_div_neg_eq]
    refine div_le_div_of_nonneg_right ?_ hα_sq0.le
    linarith [pow_nonneg hq0.le (k + 1)]
  have h1 := hsum_tri (k + 1)
  have h2 : (∑ j ∈ Finset.range (k + 1), (1 - α ^ 2) ^ j) * ‖x 1 - x 0‖ ≤
      (1 / α ^ 2) * ‖x 0 - a‖ :=
    mul_le_mul hgeom_le hx1_le (norm_nonneg _) (by positivity)
  linarith

/-- **Theorem 13(ii): Local linear convergence under Condition 1'** (eq. (13),
`APM_Hv9.tex:671-704`): when `A, B` are closed, `SatisfiesCondition1' A B a b α`
holds, and `setDist A B = 0`, any alternating projection sequence initiated in
`Metric.ball a (α² ρ / (2 α² + 2))` converges to a point `xStar ∈ A ∩ B` with
`‖x (n + 1) - x n‖ ≤ (1 - α²) ^ n ‖x 1 - x 0‖` for all `n : ℕ`. -/
theorem linear_convergence_of_satisfiesCondition1'
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {a b : X} {α : ℝ}
    (hcond : SatisfiesCondition1' A B a b α) (hd : setDist A B = 0) :
    ∃ κ > 0, ∀ {x : ℕ → X}, IsAlternatingProjSeq A B x → x 0 ∈ Metric.ball a κ →
      (∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar)) ∧
      ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ (1 - α ^ 2) ^ n * ‖x 1 - x 0‖ := by
  have hab_eq : a = b := sub_eq_zero.1 (norm_eq_zero.1 (hcond.2.2.1.trans hd))
  subst hab_eq
  obtain ⟨haA, haB, _, hα, ρ, hρ, h1'⟩ := hcond
  simp only [hd, mul_zero, zero_add] at h1'
  have h1'BA : ∀ u ∈ (B \ A) ∩ Metric.ball a ρ, ∀ v ∈ (A \ B) ∩ Metric.ball a ρ,
      0 < Metric.infDist v B →
        α ≤ max
          (Metric.infDist (‖u - v‖⁻¹ • (u - v)) (proximalNormalCone A v))
          (Metric.infDist (‖v - u‖⁻¹ • (v - u)) (proximalNormalCone B u)) := by
    intro u hu v hv _
    rw [max_comm]
    exact h1' v hv u hu (infDist_pos_of_isClosed_notMem hA ⟨a, haA⟩ hu.1.2)
  have hα_sq0 : 0 < α ^ 2 := sq_pos_of_pos hα.1
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have hden_pos : 0 < 2 * α ^ 2 + 2 := by positivity
  refine ⟨α ^ 2 * ρ / (2 * α ^ 2 + 2), div_pos (mul_pos hα_sq0 hρ) hden_pos, ?_⟩
  intro x hx hx0
  rw [Metric.mem_ball, dist_eq_norm] at hx0
  have hscale : (1 / α ^ 2 + 1) * ‖x 0 - a‖ < ρ / 2 := by
    have hmul := mul_lt_mul_of_pos_left hx0 (show 0 < 1 / α ^ 2 + 1 by positivity)
    have hid : (1 / α ^ 2 + 1) * (α ^ 2 * ρ / (2 * α ^ 2 + 2)) = ρ / 2 := by
      have hinv : α ^ 2 * (1 / α ^ 2) = 1 := mul_one_div_cancel hα_sq0.ne'
      have hnum : (1 / α ^ 2 + 1) * (α ^ 2 * ρ) = (1 + α ^ 2) * ρ := by
        calc (1 / α ^ 2 + 1) * (α ^ 2 * ρ)
            = (α ^ 2 * (1 / α ^ 2) + α ^ 2) * ρ := by ring
          _ = (1 + α ^ 2) * ρ := by rw [hinv]
      rw [mul_div_assoc', hnum, div_eq_div_iff hden_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    linarith
  have hx0_half : ‖x 0 - a‖ < ρ / 2 := by
    have hle : 1 * ‖x 0 - a‖ ≤ (1 / α ^ 2 + 1) * ‖x 0 - a‖ :=
      mul_le_mul_of_nonneg_right (by linarith [show 0 < 1 / α ^ 2 by positivity]) (norm_nonneg _)
    linarith
  have hx1_le_x0 : ‖x 1 - x 0‖ ≤ ‖x 0 - a‖ := by
    have hmin := (hx.2 0).1.2 a haB; rwa [dist_comm, dist_eq_norm, dist_eq_norm] at hmin
  have hlocal : ∀ n : ℕ,
      ‖x n - a‖ < ρ / 2 ∧ ‖x (n + 1) - x n‖ ≤ (1 - α ^ 2) ^ n * ‖x 1 - x 0‖ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact ⟨hx0_half, by simp⟩
      | succ k =>
        have hxk1_half := norm_sub_lt_half_of_geom_le hα hscale hx1_le_x0 k fun j hj ↦ (ih j hj).2
        have hstep_k : ‖x (k + 2) - x (k + 1)‖ ≤ (1 - α ^ 2) * ‖x (k + 1) - x k‖ := by
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · exact even_step_le_of_local_ball hA haA haB hα hρ h1' hx m
              (ih (2 * m) (Nat.lt_succ_self _)).1 hxk1_half
          · simpa [Nat.add_assoc] using even_step_le_of_local_ball hB haB haA hα hρ h1'BA
              hx.shift m (ih (2 * m + 1) (Nat.lt_succ_self _)).1 hxk1_half
        refine ⟨hxk1_half, ?_⟩
        calc ‖x (k + 1 + 1) - x (k + 1)‖
            ≤ (1 - α ^ 2) * ‖x (k + 1) - x k‖ := hstep_k
          _ ≤ (1 - α ^ 2) * ((1 - α ^ 2) ^ k * ‖x 1 - x 0‖) :=
              mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k)).2 hq0.le
          _ = (1 - α ^ 2) ^ (k + 1) * ‖x 1 - x 0‖ := by ring
  have hgeom : ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ (1 - α ^ 2) ^ n * ‖x 1 - x 0‖ :=
    fun n ↦ (hlocal n).2
  exact ⟨hx.exists_mem_inter_tendsto_of_geom hA hB hq1 hgeom, hgeom⟩

/-- **Theorem 5: Linear convergence under intrinsic transversality** (`APM_Hv9.tex:314-317`;
proved via Remark 14(i) and Theorem 13(ii), `APM_Hv9.tex:707`): if closed
sets `A, B` in a real Hilbert space are intrinsically transversal at `xBar ∈ A ∩ B` with degree
`α`, then for every `c ∈ (0, α)`, alternating projections initiated sufficiently near `xBar`
converge to a point in `A ∩ B` with linear rate `1 - c²`. -/
theorem linear_convergence_of_isIntrinsicallyTransversalAt
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {xBar : X} {α : ℝ}
    (htrans : IsIntrinsicallyTransversalAt A B xBar α) {c : ℝ} (hc : c ∈ Set.Ioo 0 α) :
    ∃ κ > 0, ∀ {x : ℕ → X}, IsAlternatingProjSeq A B x → x 0 ∈ Metric.ball xBar κ →
      (∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar)) ∧
      ∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ (1 - c ^ 2) ^ n * ‖x 1 - x 0‖ := by
  obtain ⟨hxBar, hα, ρ, hρ, htr⟩ := htrans
  have htrans_c : IsIntrinsicallyTransversalAt A B xBar c :=
    ⟨hxBar, ⟨hc.1, hc.2.trans hα.2⟩, ρ, hρ, fun x hx y hy ↦ hc.2.le.trans (htr x hx y hy)⟩
  exact linear_convergence_of_satisfiesCondition1' hA hB
    ((isIntrinsicallyTransversalAt_iff_satisfiesCondition1'_self hA hxBar c).1 htrans_c)
    (setDist_eq_zero_of_inter_nonempty ⟨xBar, hxBar⟩)

end Theorem13And5

/-! ### Theorem 15 & Remark 16: Convergence Under Condition 2 -/

section Theorem15AndRemark16

private lemma condition2_recurrence
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) {α β : ℝ} (hcond : SatisfiesCondition2 A B α β)
    {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) (k : ℕ)
    (hk : setDist A B < Metric.infDist (x (2 * k + 1)) A) :
    Metric.infDist (x (2 * k + 1)) A ≤
      (1 - α ^ 2) ^ (k + 1) * (‖x 1 - x 0‖ - β * setDist A B) + β * setDist A B := by
  obtain ⟨hα, hβ, h2⟩ := hcond
  set d : ℝ := setDist A B
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hstep : ∀ m : ℕ, d < Metric.infDist (x (2 * m + 1)) A →
      Metric.infDist (x (2 * m + 1)) A ≤
        (1 - α ^ 2) * ‖x (2 * m + 1) - x (2 * m)‖ + α ^ 2 * β * d := by
    intro m hm
    have hv_notA : x (2 * m + 1) ∉ A := fun hvA ↦ by
      rw [Metric.infDist_zero_of_mem hvA] at hm; linarith [setDist_nonneg A B]
    have hu_notB : x (2 * m) ∉ B := fun huB ↦ by
      have hv_eq : x (2 * m + 1) = x (2 * m) := by
        have := (hx.2 m).1
        rwa [VariationalAnalysis.nearestPts_eq_singleton_of_mem huB,
          Set.mem_singleton_iff] at this
      exact hv_notA (hv_eq ▸ hx.even_mem m)
    have hd_lt_norm : d < ‖x (2 * m) - x (2 * m + 1)‖ := hm.trans_le
      (by
        rw [← norm_sub_rev, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (hx.even_mem m))
    have hδ_pos : 0 < α * (‖x (2 * m) - x (2 * m + 1)‖ - β * d) :=
      mul_pos hα.1 (by linarith [mul_le_of_le_one_left (setDist_nonneg A B) hβ.2])
    have hinf := h2 (x (2 * m)) ⟨hx.even_mem m, hu_notB⟩ (x (2 * m + 1)) (hx.2 m).1 hm
    have hset : {r : ℝ | ∃ z ∈ Metric.closedBall (x (2 * m + 1)) ‖x (2 * m) - x (2 * m + 1)‖ ∩
          Metric.ball (x (2 * m)) (α * (‖x (2 * m) - x (2 * m + 1)‖ - β * d)) ∩ A,
          r = Metric.infDist (‖x (2 * m + 1) - z‖⁻¹ • (x (2 * m + 1) - z))
            (proximalNormalCone A z)} =
        {r : ℝ | ∃ z ∈ A ∩ Metric.closedBall (x (2 * m + 1)) ‖x (2 * m) - x (2 * m + 1)‖ ∩
          Metric.ball (x (2 * m)) (α * (‖x (2 * m) - x (2 * m + 1)‖ - β * d)),
          r = Metric.infDist (‖x (2 * m + 1) - z‖⁻¹ • (x (2 * m + 1) - z))
            (proximalNormalCone A z)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; grind
    rw [← hset] at hinf
    have hdec := distance_decrease hA (hx.even_mem m) hv_notA rfl hα.1 hδ_pos hinf
    calc Metric.infDist (x (2 * m + 1)) A
        ≤ ‖x (2 * m) - x (2 * m + 1)‖ - α * (α * (‖x (2 * m) - x (2 * m + 1)‖ - β * d)) := hdec
      _ = (1 - α ^ 2) * ‖x (2 * m + 1) - x (2 * m)‖ + α ^ 2 * β * d := by
          rw [norm_sub_rev (x (2 * m)) (x (2 * m + 1))]; ring
  induction k with
  | zero =>
    calc Metric.infDist (x 1) A ≤ (1 - α ^ 2) * ‖x 1 - x 0‖ + α ^ 2 * β * d := hstep 0 hk
      _ = (1 - α ^ 2) ^ (0 + 1) * (‖x 1 - x 0‖ - β * d) + β * d := by ring
  | succ k ih =>
    have hk_prev : d < Metric.infDist (x (2 * k + 1)) A := hk.trans_le (hx.infDist_odd_succ_le k)
    calc Metric.infDist (x (2 * (k + 1) + 1)) A
        ≤ (1 - α ^ 2) * ‖x (2 * (k + 1) + 1) - x (2 * (k + 1))‖ + α ^ 2 * β * d :=
          hstep (k + 1) hk
      _ ≤ (1 - α ^ 2) * ‖x (2 * k + 2) - x (2 * k + 1)‖ + α ^ 2 * β * d := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hq0.le) _
          have h1' : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
          have h2' : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
          rw [h1', h2']; exact hx.norm_sub_succ_le (2 * k + 1)
      _ = (1 - α ^ 2) * Metric.infDist (x (2 * k + 1)) A + α ^ 2 * β * d := by
          rw [hx.infDist_odd_eq_norm k]
      _ ≤ (1 - α ^ 2) * ((1 - α ^ 2) ^ (k + 1) * (‖x 1 - x 0‖ - β * d) + β * d) +
            α ^ 2 * β * d := add_le_add_left (mul_le_mul_of_nonneg_left (ih hk_prev) hq0.le) _
      _ = (1 - α ^ 2) ^ (k + 1 + 1) * (‖x 1 - x 0‖ - β * d) + β * d := by ring

/-- **Theorem 15(i): Finite convergence under Condition 2** (eq. (14),
`APM_Hv9.tex:730-779`): when `A, B` are closed, `SatisfiesCondition2 A B α β` holds with
`β < 1` and `d = setDist A B > 0`, any alternating projection sequence attains `d` in at most
`2 * N + 1` steps, where `N = ⌊log (d (1 - β) / (‖x 1 - x 0‖ - β d)) / log (1 - α²)⌋₊`. -/
theorem finite_convergence_of_satisfiesCondition2
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (_hB : IsClosed B)
    {α β : ℝ} (hcond : SatisfiesCondition2 A B α β)
    (hβ : β < 1) (hd : 0 < setDist A B) {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) :
    let d : ℝ := setDist A B
    let N : ℕ := ⌊Real.log (d * (1 - β) / (‖x 1 - x 0‖ - β * d)) / Real.log (1 - α ^ 2)⌋₊
    Metric.infDist (x (2 * N + 1)) A = d ∧ ∀ n ≥ 2 * N + 1, ‖x (n + 1) - x n‖ = d := by
  intro d N
  have hα := hcond.1
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  have ha_pos : 0 < d * (1 - β) := mul_pos hd (sub_pos.2 hβ)
  have hab : d * (1 - β) ≤ ‖x 1 - x 0‖ - β * d := by linarith [hx.setDist_le_norm_sub_succ 0]
  have hind : ∀ k : ℕ, d * (1 - β) < Metric.infDist (x (2 * k + 1)) A - β * d →
      Metric.infDist (x (2 * k + 1)) A - β * d ≤
        (1 - α ^ 2) ^ (k + 1) * (‖x 1 - x 0‖ - β * d) := fun k hk ↦ by
    linarith [condition2_recurrence hA hcond hx k (by linarith)]
  have hnot_gt := not_lt_at_floor_log_div ha_pos hab hq0 hq1 hind
  have heq : Metric.infDist (x (2 * N + 1)) A = d := by
    refine le_antisymm ?_ (setDist_le_infDist_left (hx.odd_mem N) ⟨x 0, hx.1⟩)
    by_contra hgt; push Not at hgt; exact hnot_gt (by linarith)
  exact ⟨heq, fun n hn ↦ hx.norm_sub_eq_setDist_of_infDist_odd_eq heq hn⟩

/-- **Theorem 15(ii): Linear convergence under Condition 2 when `d(A, B) = 0` or `β = 1`**
(eqs. (17)–(18), `APM_Hv9.tex:737-804`): under
`SatisfiesCondition2 A B α β` with `setDist A B = 0` or `β = 1`,
`‖x (n + 1) - x n‖ - setDist A B` decays linearly with rate `√(1 - α²)`, and when
`setDist A B = 0`, `(x n)` converges to a point in `A ∩ B`. -/
theorem linear_convergence_of_satisfiesCondition2
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {α β : ℝ} (hcond : SatisfiesCondition2 A B α β)
    (hcase : setDist A B = 0 ∨ β = 1) {x : ℕ → X} (hx : IsAlternatingProjSeq A B x) :
    (setDist A B = 0 → ∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar)) ∧
    ∀ n : ℕ, ‖x (n + 1) - x n‖ - setDist A B ≤
      (Real.sqrt (1 - α ^ 2)) ^ n * (‖x 1 - x 0‖ - setDist A B) := by
  set d : ℝ := setDist A B
  have hα := hcond.1
  have hβd : β * d = d := by
    rcases hcase with hd0 | hβ1
    · simp [d, hd0]
    · simp [hβ1]
  have hq0 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hq1 : 1 - α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  set r : ℝ := Real.sqrt (1 - α ^ 2)
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0
  have hr1 : r < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hd_le_0 : 0 ≤ ‖x 1 - x 0‖ - d := sub_nonneg.2 (hx.setDist_le_norm_sub_succ 0)
  have hodd_bound : ∀ k : ℕ,
      Metric.infDist (x (2 * k + 1)) A - d ≤ r ^ (2 * (k + 1)) * (‖x 1 - x 0‖ - d) := by
    intro k
    rw [pow_mul, Real.sq_sqrt hq0.le]
    by_cases hk : d < Metric.infDist (x (2 * k + 1)) A
    · have hrec := condition2_recurrence hA hcond hx k hk
      rw [hβd] at hrec; linarith
    · push Not at hk; linarith [mul_nonneg (pow_nonneg hq0.le (k + 1)) hd_le_0]
  have hrate : ∀ n : ℕ, ‖x (n + 1) - x n‖ - d ≤ r ^ n * (‖x 1 - x 0‖ - d) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by ring
        calc ‖x (2 * k + 1 + 1) - x (2 * k + 1)‖ - d
            = Metric.infDist (x (2 * k + 1)) A - d := by rw [hidx, hx.infDist_odd_eq_norm k]
          _ ≤ r ^ (2 * (k + 1)) * (‖x 1 - x 0‖ - d) := hodd_bound k
          _ ≤ r ^ (2 * k + 1) * (‖x 1 - x 0‖ - d) := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hd_le_0
      · have hidx1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        have hstep := hx.norm_sub_succ_le (2 * k + 1)
        rw [hidx1] at hstep
        calc ‖x (2 * (k + 1) + 1) - x (2 * (k + 1))‖ - d
            ≤ ‖x (2 * k + 1 + 1) - x (2 * k + 1)‖ - d := sub_le_sub_right hstep d
          _ = Metric.infDist (x (2 * k + 1)) A - d := by
              have : 2 * k + 1 + 1 = 2 * k + 2 := by ring
              rw [this, hx.infDist_odd_eq_norm k]
          _ ≤ r ^ (2 * (k + 1)) * (‖x 1 - x 0‖ - d) := hodd_bound k
  refine ⟨fun hd0 ↦ ?_, hrate⟩
  exact hx.exists_mem_inter_tendsto_of_geom hA hB hr1 fun n ↦ by
    have hn := hrate n; rwa [hd0, sub_zero, sub_zero] at hn

/-- **Remark 16(i): Constant positive lower bound on the Condition 2 neighbourhood radius**
(`APM_Hv9.tex:806-807`): when `β < 1`, `d(A, B) > 0`, and `d(y, A) > d(A, B)` for `y ∈ P_B(x)`,
the radius `α (‖x - y‖ - β d(A, B))` is strictly larger than `α (1 - β) d(A, B) > 0`. -/
theorem condition2_radius_lower_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : Set X} {α β : ℝ} (hcond : SatisfiesCondition2 A B α β)
    (hβ : β < 1) (hd : 0 < setDist A B) {x y : X} (hx : x ∈ A \ B)
    (_hy : y ∈ VariationalAnalysis.nearestPts B x) (hdist : setDist A B < Metric.infDist y A) :
    0 < α * (1 - β) * setDist A B ∧
      α * (1 - β) * setDist A B < α * (‖x - y‖ - β * setDist A B) := by
  have hα_pos : 0 < α := hcond.1.1
  have hd_lt_norm : setDist A B < ‖x - y‖ := hdist.trans_le
    (by rw [← norm_sub_rev, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx.1)
  refine ⟨mul_pos (mul_pos hα_pos (sub_pos.2 hβ)) hd, ?_⟩
  have hdiff : α * (‖x - y‖ - β * setDist A B) - α * (1 - β) * setDist A B =
      α * (‖x - y‖ - setDist A B) := by ring
  linarith [mul_pos hα_pos (sub_pos.2 hd_lt_norm)]

/-- **Remark 16(ii): Condition 1'' implies Condition 2 with `β = 0`** (`APM_Hv9.tex:811`):
global intrinsic transversality (`SatisfiesCondition1'' A B α`) implies
`SatisfiesCondition2 A B α 0` whenever `A` is closed. -/
theorem satisfiesCondition2_zero_of_satisfiesCondition1''
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : Set X} (_hA : IsClosed A) {α : ℝ}
    (hcond : SatisfiesCondition1'' A B α) :
    SatisfiesCondition2 A B α 0 := by
  obtain ⟨hAB, hα, h1''⟩ := hcond
  have hd : setDist A B = 0 := setDist_eq_zero_of_inter_nonempty hAB
  refine ⟨hα, ⟨le_rfl, zero_le_one⟩, fun x hx y hy hdist ↦ ?_⟩
  simp only [hd, zero_mul, sub_zero] at hdist ⊢
  have hy_notA : y ∉ A := fun hyA ↦ by
    rw [Metric.infDist_zero_of_mem hyA] at hdist; exact lt_irrefl 0 hdist
  have hxy : x ≠ y := fun h ↦ hy_notA (h ▸ hx.1)
  have hδ_pos : 0 < α * ‖x - y‖ := mul_pos hα.1 (norm_sub_pos_iff.2 hxy)
  set S : Set ℝ := {r : ℝ | ∃ z ∈ A ∩ Metric.closedBall y ‖x - y‖ ∩
    Metric.ball x (α * ‖x - y‖),
    r = Metric.infDist (‖y - z‖⁻¹ • (y - z)) (proximalNormalCone A z)}
  have hS_ne : S.Nonempty :=
    ⟨Metric.infDist (‖y - x‖⁻¹ • (y - x)) (proximalNormalCone A x), x,
      ⟨⟨hx.1, Metric.mem_closedBall.2 (by rw [dist_eq_norm, norm_sub_rev])⟩,
        Metric.mem_ball_self hδ_pos⟩, rfl⟩
  refine le_csInf hS_ne ?_
  rintro _ ⟨z, ⟨⟨hzA, _⟩, hz_ball⟩, rfl⟩
  obtain ⟨hz_notB, hltB⟩ := infDist_unit_rayCone_lt_of_mem_nearestPts hxy hy hα hz_ball
  have hmax := h1'' z ⟨hzA, hz_notB⟩ y ⟨hy.1, hy_notA⟩
  exact le_of_not_gt fun hltA ↦ not_le_of_gt (max_lt hltB hltA) hmax

end Theorem15AndRemark16

end Papers.arxiv_2008_06314
