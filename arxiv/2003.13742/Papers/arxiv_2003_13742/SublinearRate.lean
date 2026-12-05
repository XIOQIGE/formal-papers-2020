module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Khatana, Murti V. Salapaka,
   "DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs",
   arXiv:2003.13742 (v7), https://arxiv.org/abs/2003.13742, DOI:
   https://doi.org/10.1109/TAC.2022.3221856. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13742.FirstOrderOptimality
public import Papers.arxiv_2003_13742.PushSumRate
public import PaperLib.Optimization.ADMM.Convergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries

/-!
# Global Convergence and Sublinear `O(1/k)` Rate for DC-DistADMM (Section IV.A & Appendices H–I)

This module formalizes the Lyapunov energy descent, global iterate convergence (Theorem 3),
`O(1/k)` ergodic convergence rate (Theorem 4),
and agentwise ergodic consensus bounds of Section IV.A and Appendices H–I of Vivek Khatana and
Murti V. Salapaka, *"DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over
Directed Graphs"*, `arXiv:2003.13742v7` (IEEE Transactions on Automatic Control, 2022; DOI
`10.1109/TAC.2022.3221856`), under standard Lean axioms:

1. **Section 1 — Proximal minimization inequality (Lemma 4)**:
   - `Papers.arxiv_2003_13742.lem_prox_convex`,
     `Papers.arxiv_2003_13742.lem_prox_univ`,
     `Papers.arxiv_2003_13742.lem_prox_mul`.
2. **Section 2 — Stepwise Lyapunov bounds**:
   - `Papers.arxiv_2003_13742.dc_lyapunov_step_bound_of_bounded_x`,
     `Papers.arxiv_2003_13742.dc_lyapunov_bounded_of_summable_of_bounded_x`,
     `Papers.arxiv_2003_13742.dc_lyapunov_bounded_of_summable`.
3. **Section 3 — Global iterate convergence (Theorem 3)**:
   - `Papers.arxiv_2003_13742.thm_convergence_of_bounded_x`, `thm_convergence`.
4. **Section 4 — Sublinear `O(1/k)` ergodic rate (Theorem 4)**:
   - `Papers.arxiv_2003_13742.ergodic_saddle_gap_le_of_bounded_x`,
     `thm_order1_div_k_of_bounded_x`, `thm_order1_div_k_of_summable`, `thm_order1_div_k`,
     `tendsto_ergodicAvg_obj`, `tendsto_ergodicAvg_cons`, `tendsto_ergodicAvg_lin`,
     `tendsto_ergodicAvg_agent_consensus`.
5. **Section 5 — Nontrivial constrained 2-agent execution witness and `m > 0` counterexample**:
   - `Papers.arxiv_2003_13742.sublinear_execution_witness`,
     `Papers.arxiv_2003_13742.sublinear_slack_norm_counterexample`.

## Source correspondence

- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  - Section IV.A (`L970-1007`): `\label{eq:summable}`, and Remark on agentwise ergodic consensus
    (`L1001-1007`).
  - Appendix H (`L1402-1526`): Proof of Theorem 3 (`\label{lem:prox}` at `L1457-1467`,
    `\label{eq:for_seq_convg}`–`\label{eq:uk_for_convg2}`).
  - Appendix I (`L1527-1625`): Proof of Theorem 4 (`\label{eq:one}`–`\label{eq:reuse_eq}`).
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset
open scoped InnerProductSpace

/-! ### 0. Shared network-mean, convexity, and p-series helpers -/

private lemma inner_replicateVec_eq_zero_of_sum_eq_zero {V : Type*} [Fintype V] {d : ℕ}
    (z : AgentSpace d) {w : NetworkSpace V d} (hw : ∑ i : V, w i = 0) :
    ⟪replicateVec V z, w⟫_ℝ = 0 := by
  rw [network_inner_eq_sum]; simp_rw [replicateVec_apply]; rw [← inner_sum, hw, inner_zero_right]

private lemma norm_sum_lam_le {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) :
    ‖∑ i : V, lam (k + 1) i‖ ≤ γ * (Fintype.card V : ℝ) * ε (k + 1) ∧
      ‖replicateVec V (networkMeanVec (lam (k + 1)))‖ ≤
        γ * Real.sqrt (Fintype.card V) * ε (k + 1) := by
  have hγ := hrun.gamma_pos
  have hy := (isEpsConsensusOutput_def γ (ε (k + 1)) (x (k + 1)) (lam k) (y (k + 1))).mp
    (hrun.y_update k)
  have hsum_bd : ‖∑ i : V, lam (k + 1) i‖ ≤ γ * (Fintype.card V : ℝ) * ε (k + 1) := by
    rw [hrun.lam_update k, sum_dcDualUpdate_eq_sum_consensusError hγ.ne', norm_smul,
      Real.norm_of_nonneg hγ.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hγ.le
    exact (sum_le_sum fun i _ ↦ by simpa [consensusError_def, PiLp.sub_apply, exactYOpt_def,
      replicateVec_apply, norm_sub_rev] using hy.2 i).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨hsum_bd, ?_⟩
  rcases isEmpty_or_nonempty V with hE | _
  · rw [norm_replicateVec, Fintype.card_eq_zero_iff.mpr hE]; simp
  · have hc : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [norm_replicateVec, networkMeanVec_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hc.le))
      (Real.sqrt_nonneg _)).trans_eq (by field_simp [hc.ne'])

private lemma norm_replicateVec_networkMeanVec_le {V : Type*} [Fintype V] {d : ℕ}
    (v : NetworkSpace V d) : ‖replicateVec V (networkMeanVec v)‖ ≤ ‖v‖ := by
  let vBar : NetworkSpace V d := replicateVec V (networkMeanVec v)
  have hinner : ⟪v - vBar, vBar⟫_ℝ = 0 := by
    rcases isEmpty_or_nonempty V with _ | _
    · rw [network_inner_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
    · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [real_inner_comm]
      exact inner_replicateVec_eq_zero_of_sum_eq_zero _ (by
        simp only [vBar, PiLp.sub_apply, replicateVec_apply]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), networkMeanVec_def, smul_smul,
          mul_inv_cancel₀ hc, one_smul, sub_self])
  have hsq : ‖vBar‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    conv_rhs => rw [show v = (v - vBar) + vBar by abel]
    rw [norm_add_sq_real, hinner, mul_zero, add_zero]; linarith [sq_nonneg ‖v - vBar‖]
  nlinarith [norm_nonneg vBar, norm_nonneg v]

private lemma exactYOpt_eq_split_mean {V : Type*} [Fintype V] {d : ℕ}
    (γ : ℝ) (xNext lam : NetworkSpace V d) :
    exactYOpt γ xNext lam =
      replicateVec V (networkMeanVec xNext) + γ⁻¹ • replicateVec V (networkMeanVec lam) := by
  ext i j; simp [exactYOpt_apply, networkMeanVec_def, PiLp.add_apply, PiLp.smul_apply,
    replicateVec_apply, sum_add_distrib, smul_sum, smul_add, smul_smul, mul_comm]

private lemma norm_replicateVec_mean_x_le {V : Type*} [Fintype V] {d : ℕ}
    {x : NetworkSpace V d} {B : ℝ} (hx : ∀ i : V, ‖x i‖ ≤ B) :
    ‖replicateVec V (networkMeanVec x)‖ ≤ Real.sqrt (Fintype.card V) * B := by
  rcases isEmpty_or_nonempty V with hE | _
  · rw [norm_replicateVec, Fintype.card_eq_zero_iff.mpr hE]; simp
  · have hc : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [norm_replicateVec, networkMeanVec_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    have hsum : ‖∑ i : V, x i‖ ≤ (Fintype.card V : ℝ) * B := (norm_sum_le _ _).trans
      ((sum_le_sum fun i _ ↦ hx i).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le))
      (Real.sqrt_nonneg _)).trans_eq (by field_simp [hc.ne'])

private lemma convexOn_networkFiniteObj {V : Type*} [Fintype V] {p m : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    (hprob : StandingConvexProblem fTilde X) :
    ConvexOn ℝ Set.univ (networkFiniteObj (m := m) fTilde) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, networkFiniteObj_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [show splitHead p m ((a • x + b • y) i) = a • splitHead p m (x i) + b • splitHead p m (y i) by
    simp only [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul]]
  exact (hprob.obj_convexOn i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma tendsto_const_div_natCast_zero {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) {C : ℝ}
    (hC : ∀ k, 0 < k → f k ≤ C / (k : ℝ)) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall hf0) (eventually_gt_atTop 0 |>.mono fun k hk ↦ hC k hk)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_norm_zero_of_scaled_sq {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    {c : ℝ} (hc : 0 < c) (hf : Tendsto (fun k ↦ c * ‖f k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0) := by
    simpa [show ∀ t : ℝ, c⁻¹ * (c * t) = t from fun t ↦ inv_mul_cancel_left₀ hc.ne' t]
      using hf.const_mul c⁻¹
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private lemma summable_succ_mul_rpow {q : ℝ} (hq : 0 < q) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(2 + q))) := by
  have hle : ∀ k : ℕ, (k + 1 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(2 + q)) ≤
      ((k + 1 : ℝ) + 1) ^ (-(1 + q)) := fun k ↦ by
    have hk2 : (0 : ℝ) < (k + 1 : ℝ) + 1 := by positivity
    calc (k + 1 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(2 + q))
        ≤ ((k + 1 : ℝ) + 1) * ((k + 1 : ℝ) + 1) ^ (-(2 + q)) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hk2.le _)
      _ = ((k + 1 : ℝ) + 1) ^ (-(1 + q)) := by
        rw [← Real.rpow_one_add' hk2.le (by linarith)]; ring_nf
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(1 + q)))) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hle
    (by simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1)

private lemma summable_of_pos_mul {ε : ℕ → ℝ} (hε_pos : ∀ k : ℕ, 0 < ε k)
    (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) : Summable ε :=
  (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun k ↦ (hε_pos (k + 1)).le)
    (fun k ↦ le_mul_of_one_le_left (hε_pos (k + 1)).le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
    hsum₂

/-! ### 1. Lemma 4: proximal minimization inequality -/

section LemmaFour

/-- **Lemma 4 (`\label{lem:prox}`, `Arxiv_after_final_submission.tex:1457-1467`), convex-domain
form**: for any convex function `φ` on a convex set `C` in a real inner product space `E`, `γ > 0`,
and proximal minimizer `zHat ∈ C` of `φ z + (1 / (2 * γ)) * ‖z - zTilde‖ ^ 2` over `z ∈ C`, we
have `2 * γ * (φ zHat - φ z) ≤ ‖zTilde - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zTilde‖ ^ 2` for all
`z ∈ C`. -/
theorem lem_prox_convex {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {φ : E → ℝ} (hconv : ConvexOn ℝ C φ) {zTilde zHat : E} {γ : ℝ}
    (hγ : 0 < γ) (hzHat : zHat ∈ C)
    (hmin : ∀ z ∈ C,
      φ zHat + (1 / (2 * γ)) * ‖zHat - zTilde‖ ^ 2 ≤
        φ z + (1 / (2 * γ)) * ‖z - zTilde‖ ^ 2)
    {z : E} (hz : z ∈ C) :
    2 * γ * (φ zHat - φ z) ≤ ‖zTilde - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zTilde‖ ^ 2 := by
  set d : ℝ := φ z - φ zHat + (1 / γ) * ⟪zHat - zTilde, z - zHat⟫_ℝ
  have hd : 0 ≤ d := by
    by_contra hlt
    push Not at hlt
    set q : ℝ := ‖z - zHat‖ ^ 2
    have hq_nonneg : 0 ≤ q := sq_nonneg _
    have hden_pos : 0 < q + 1 := by positivity
    set t : ℝ := min 1 (-γ * d / (q + 1))
    have hnum_pos : 0 < -γ * d := by nlinarith
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hnum_pos hden_pos)
    have ht1 : t ≤ 1 := min_le_left _ _
    set w : E := (1 - t) • zHat + t • z
    have hw_mem : w ∈ C :=
      hconv.1 hzHat hz (sub_nonneg.mpr ht1) ht_pos.le (sub_add_cancel 1 t)
    have hw_conv : φ w ≤ (1 - t) * φ zHat + t * φ z := by
      simpa [w, smul_eq_mul] using
        hconv.2 hzHat hz (sub_nonneg.mpr ht1) ht_pos.le (sub_add_cancel 1 t)
    have hw_min := hmin w hw_mem
    have hw_diff : w - zTilde = (zHat - zTilde) + t • (z - zHat) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hw_diff, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hw_min
    have hcomb : 0 ≤ t * d + (t ^ 2 / (2 * γ)) * q := by
      have hsub : 0 ≤ (φ w - φ zHat) +
          (1 / (2 * γ)) * (2 * t * ⟪zHat - zTilde, z - zHat⟫_ℝ + t ^ 2 * q) := by
        dsimp only [q]; linarith
      have hlin : φ w - φ zHat ≤ t * (φ z - φ zHat) := by linarith
      have halg : t * d + (t ^ 2 / (2 * γ)) * q =
          t * (φ z - φ zHat) +
            (1 / (2 * γ)) * (2 * t * ⟪zHat - zTilde, z - zHat⟫_ℝ + t ^ 2 * q) := by
        dsimp only [d]; field_simp [hγ.ne']; ring
      linarith [hsub, hlin, halg]
    have hdiv : 0 ≤ d + (t / (2 * γ)) * q :=
      nonneg_of_mul_nonneg_right
        (by linarith [show t * d + (t ^ 2 / (2 * γ)) * q = t * (d + (t / (2 * γ)) * q) by ring])
        ht_pos
    have htc : t ≤ -γ * d / (q + 1) := min_le_right _ _
    have hbound : (t / (2 * γ)) * q ≤ (-d / 2) * (q / (q + 1)) := by
      have h1 : t / (2 * γ) ≤ (-γ * d / (q + 1)) / (2 * γ) :=
        div_le_div_of_nonneg_right htc (by positivity)
      have h2 : (-γ * d / (q + 1)) / (2 * γ) * q = (-d / 2) * (q / (q + 1)) := by
        field_simp [hγ.ne', hden_pos.ne']
      calc (t / (2 * γ)) * q
          ≤ ((-γ * d / (q + 1)) / (2 * γ)) * q := mul_le_mul_of_nonneg_right h1 hq_nonneg
        _ = (-d / 2) * (q / (q + 1)) := h2
    have hq_le : q / (q + 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hnegd : 0 ≤ -d / 2 := by linarith
    have hstep : (t / (2 * γ)) * q ≤ -d / 2 := by
      nlinarith [hnegd]
    linarith
  have hmul : 0 ≤ 2 * γ * d := mul_nonneg (by positivity) hd
  have hmul_eq : 2 * γ * d = 2 * γ * (φ z - φ zHat) + 2 * ⟪zHat - zTilde, z - zHat⟫_ℝ := by
    dsimp only [d]
    field_simp [hγ.ne']
  have hnorm_id : ‖zTilde - z‖ ^ 2 =
      ‖zHat - zTilde‖ ^ 2 + 2 * ⟪zHat - zTilde, z - zHat⟫_ℝ + ‖zHat - z‖ ^ 2 := by
    have hsplit : zTilde - z = (zTilde - zHat) + (zHat - z) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev zTilde zHat]
    have hinner : ⟪zTilde - zHat, zHat - z⟫_ℝ = ⟪zHat - zTilde, z - zHat⟫_ℝ := by
      rw [show zTilde - zHat = -(zHat - zTilde) by abel,
        show zHat - z = -(z - zHat) by abel, inner_neg_neg]
    rw [hinner]
  linarith

/-- **Lemma 4, global-domain form (`C = Set.univ`)**: matches
`Arxiv_after_final_submission.tex:1457-1467`. -/
theorem lem_prox_univ {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {zTilde zHat : E} {γ : ℝ} (hγ : 0 < γ)
    (hmin : ∀ z : E,
      φ zHat + (1 / (2 * γ)) * ‖zHat - zTilde‖ ^ 2 ≤
        φ z + (1 / (2 * γ)) * ‖z - zTilde‖ ^ 2)
    (z : E) :
    2 * γ * (φ zHat - φ z) ≤ ‖zTilde - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zTilde‖ ^ 2 :=
  lem_prox_convex hconv hγ (Set.mem_univ zHat) (fun w _ ↦ hmin w) (Set.mem_univ z)

/-- **Lemma 4, ADMM-scaled form**: for proximal minimization with `(γ / 2) * ‖· - zTilde‖ ^ 2`,
`(2 / γ) * (φ zHat - φ z) ≤ ‖zTilde - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zTilde‖ ^ 2`. -/
theorem lem_prox_mul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {φ : E → ℝ} (hconv : ConvexOn ℝ C φ) {zTilde zHat : E} {γ : ℝ}
    (hγ : 0 < γ) (hzHat : zHat ∈ C)
    (hmin : ∀ z ∈ C,
      φ zHat + (γ / 2) * ‖zHat - zTilde‖ ^ 2 ≤
        φ z + (γ / 2) * ‖z - zTilde‖ ^ 2)
    {z : E} (hz : z ∈ C) :
    (2 / γ) * (φ zHat - φ z) ≤ ‖zTilde - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zTilde‖ ^ 2 := by
  have hmin' : ∀ w ∈ C,
      φ zHat + (1 / (2 * γ⁻¹)) * ‖zHat - zTilde‖ ^ 2 ≤
        φ w + (1 / (2 * γ⁻¹)) * ‖w - zTilde‖ ^ 2 := by
    intro w hw
    simpa [one_div, _root_.mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm] using hmin w hw
  have h := lem_prox_convex hconv (inv_pos.mpr hγ) hzHat hmin' hz
  simpa [div_eq_mul_inv] using h

end LemmaFour

/-! ### 2. Stepwise Lyapunov bounds -/

section LyapunovStability

section StepAndBounded

variable {V : Type*} [Fintype V] {p m r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
  {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}

private lemma step_error_terms_bound (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (yStar lamStar : NetworkSpace V (p + m)) {B_x B_ε : ℝ}
    (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x) (hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ k : ℕ, ‖consensusError γ (x (k + 1)) (lam k) (y (k + 1))‖ *
        (γ * ‖exactYOpt γ (x (k + 1)) (lam k) - yStar‖ + ‖lam (k + 1) - lamStar‖) ≤
      C₁ * ε (k + 1) + C₂ * ((k + 1 : ℝ) * ε (k + 1)) := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨i₀⟩⟩
  · exact ⟨0, le_rfl, 0, le_rfl, fun k ↦ by
      simp [Subsingleton.elim (consensusError γ (x (k + 1)) (lam k) (y (k + 1))) 0]⟩
  · have hBx_nn : 0 ≤ B_x := (norm_nonneg (x 1 i₀)).trans (hx 0 i₀)
    have hBε_nn : 0 ≤ B_ε := (hrun.eps_pos 1).le.trans (hε 0)
    have hγ := hrun.gamma_pos; set n : ℝ := (Fintype.card V : ℝ)
    set Q : ℝ := γ * Real.sqrt n * (B_x + B_ε)
    have hQ_nn : 0 ≤ Q := mul_nonneg (mul_nonneg hγ.le (by positivity)) (add_nonneg hBx_nn hBε_nn)
    set C₁ : ℝ := Real.sqrt n * (γ * Real.sqrt n * B_x + γ * ‖yStar‖ + ‖lamStar‖)
    set C₂ : ℝ := 2 * Real.sqrt n * Q
    refine ⟨C₁, by positivity, C₂, by positivity, fun k ↦ ?_⟩
    have hlam_k' : ‖lam k‖ ≤ (k + 1 : ℝ) * Q := (lem_ylambdabound_of_bounded_x hrun hx hε k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hQ_nn)
    have hybar_bd : ‖exactYOpt γ (x (k + 1)) (lam k)‖ ≤
        Real.sqrt n * B_x + γ⁻¹ * ((k + 1 : ℝ) * Q) := by
      rw [exactYOpt_eq_split_mean]
      refine (norm_add_le _ _).trans (add_le_add (norm_replicateVec_mean_x_le (hx k)) ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
      exact mul_le_mul_of_nonneg_left ((norm_replicateVec_networkMeanVec_le (lam k)).trans hlam_k')
        (inv_nonneg.mpr hγ.le)
    have hsum_bd : γ * ‖exactYOpt γ (x (k + 1)) (lam k) - yStar‖ + ‖lam (k + 1) - lamStar‖ ≤
        (γ * Real.sqrt n * B_x + γ * ‖yStar‖ + ‖lamStar‖) + 2 * Q * (k + 1 : ℝ) := by
      have h1 := (norm_sub_le (exactYOpt γ (x (k + 1)) (lam k)) yStar).trans
        (add_le_add hybar_bd le_rfl)
      have h2 := (norm_sub_le (lam (k + 1)) lamStar).trans
        (add_le_add (by simpa using lem_ylambdabound_of_bounded_x hrun hx hε (k + 1)) le_rfl)
      have hgam : γ * (Real.sqrt n * B_x + γ⁻¹ * ((k + 1 : ℝ) * Q) + ‖yStar‖) =
          γ * Real.sqrt n * B_x + (k + 1 : ℝ) * Q + γ * ‖yStar‖ := by field_simp [hγ.ne']
      nlinarith
    exact (mul_le_mul (norm_consensusError_le (hrun.y_update k)) hsum_bd (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (hrun.eps_pos (k + 1)).le)).trans_eq
      (by dsimp only [C₁, C₂]; ring)

/-- Stepwise Lyapunov bound under bounded `x` iterates and bounded tolerances. -/
theorem dc_lyapunov_step_bound_of_bounded_x (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_x B_ε : ℝ} (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ k : ℕ,
      dcLyapunov γ xStar lamStar muStar (y (k + 1)) (lam (k + 1)) (mu (k + 1)) +
          (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 + (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2 ≤
        dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k) +
          C₁ * ε (k + 1) + C₂ * ((k + 1 : ℝ) * ε (k + 1)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, herr⟩ := step_error_terms_bound hrun yStar lamStar hx hε
  refine ⟨C₁, hC₁, C₂, hC₂, fun k ↦ ?_⟩
  have hstep := dc_step_lyapunov_le hprob hsad hrun k
  set e1 := consensusError γ (x (k + 1)) (lam k) (y (k + 1))
  set ybar := exactYOpt γ (x (k + 1)) (lam k)
  have h1 : -(γ * ⟪e1, ybar - yStar⟫_ℝ) ≤ γ * (‖e1‖ * ‖ybar - yStar‖) := by
    rw [← mul_neg, ← inner_neg_right]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans_eq (by rw [norm_neg]))
      hrun.gamma_pos.le
  have h2 : ⟪e1, lam (k + 1) - lamStar⟫_ℝ ≤ ‖e1‖ * ‖lam (k + 1) - lamStar‖ := real_inner_le_norm _ _
  have h3 := herr k; linarith

/-- Uniform Lyapunov boundedness, convergence of `dcLyapunov`, and vanishing primal/dual
differences `x (k + 1) - y k → 0`, `mu (k + 1) - mu k → 0` under bounded `x` and summable
tolerances. -/
theorem dc_lyapunov_bounded_of_summable_of_bounded_x (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_x : ℝ} (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hsum₁ : Summable ε) (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    (∃ M ≥ 0, ∀ k : ℕ, dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k) ≤ M) ∧
      (∃ L₀ : ℝ, Tendsto (fun k ↦ dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k))
        atTop (𝓝 L₀)) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖mu (k + 1) - mu k‖) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hstep⟩ := dc_lyapunov_step_bound_of_bounded_x hprob hsad hrun hx
    (fun k ↦ hsum₁.le_tsum (k + 1) fun j _ ↦ (hrun.eps_pos j).le)
  let a : ℕ → ℝ := fun k ↦ dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k)
  let err : ℕ → ℝ := fun k ↦ C₁ * ε (k + 1) + C₂ * ((k + 1 : ℝ) * ε (k + 1))
  have herr_nn : ∀ k : ℕ, 0 ≤ err k := fun k ↦ add_nonneg (mul_nonneg hC₁ (hrun.eps_pos (k + 1)).le)
    (mul_nonneg hC₂ (mul_nonneg (by positivity) (hrun.eps_pos (k + 1)).le))
  have herr_sum : Summable err :=
    (((summable_nat_add_iff 1).mpr hsum₁).mul_left C₁).add (hsum₂.mul_left C₂)
  let bseq : ℕ → ℝ := fun k ↦ a k + ∑' j : ℕ, err (k + j)
  have hb_anti : Antitone bseq := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [bseq]
    have htail : ∑' j : ℕ, err (k + j) = err k + ∑' j : ℕ, err (k + 1 + j) := by
      simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
        ((summable_nat_add_iff k).mpr herr_sum).tsum_eq_zero_add
    have := hrun.gamma_pos
    linarith [hstep k, show 0 ≤ (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 by positivity,
      show 0 ≤ (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2 by positivity]
  have hb_nn : ∀ k : ℕ, 0 ≤ bseq k := fun k ↦
    add_nonneg (dcLyapunov_nonneg hrun.gamma_pos.le _ _ _ _ _ _) (tsum_nonneg fun j ↦ herr_nn (k +
      j))
  have hb_lim : Tendsto bseq atTop (𝓝 (⨅ k, bseq k)) :=
    tendsto_atTop_ciInf hb_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hb_nn k⟩
  have htail_zero : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, err (k + j)) atTop (𝓝 0) := by
    have hsum_eq (k : ℕ) : ∑' j : ℕ, err (k + j) = (∑' j : ℕ, err j) - ∑ j ∈ range k, err j := by
      have h := herr_sum.sum_add_tsum_nat_add k; simp_rw [Nat.add_comm _ k] at h; linarith
    rw [funext hsum_eq]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, err j)).sub herr_sum.hasSum.tendsto_sum_nat
  have ha_lim : Tendsto a atTop (𝓝 (⨅ k, bseq k)) := by
    rw [show a = fun k ↦ bseq k - ∑' j : ℕ, err (k + j) from funext fun k ↦ by dsimp [bseq]; ring]
    simpa using hb_lim.sub htail_zero
  have hrhs_zero : Tendsto (fun k ↦ a k - a (k + 1) + err k) atTop (𝓝 0) := by
    simpa using (ha_lim.sub (ha_lim.comp (tendsto_add_atTop_nat 1))).add herr_sum.tendsto_atTop_zero
  have hγ := hrun.gamma_pos
  have hvanish {d' : ℕ} (f : ℕ → NetworkSpace V d') {c : ℝ} (hc : 0 < c)
      (hle : ∀ k, c * ‖f k‖ ^ 2 ≤ a k - a (k + 1) + err k) : Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_scaled_sq f hc
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
        (fun _ ↦ by positivity) hle)
  refine ⟨⟨bseq 0, hb_nn 0, fun k ↦ (le_add_of_nonneg_right
    (tsum_nonneg fun j ↦ herr_nn (k + j))).trans (hb_anti (Nat.zero_le k))⟩,
    ⟨⨅ k, bseq k, ha_lim⟩,
    hvanish _ (half_pos hγ) fun k ↦ ?_,
    hvanish _ (by positivity : 0 < 1 / (2 * γ)) fun k ↦ ?_⟩ <;>
    · have := hstep k; have h1 : 0 ≤ (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2 := by positivity
      dsimp only [a, err]; linarith

end StepAndBounded

/-- Uniform Lyapunov boundedness, convergence of `dcLyapunov`, and vanishing primal/dual
differences `x (k + 1) - y k → 0`, `mu (k + 1) - mu k → 0` for arbitrary `(p, m, r)` under
summable tolerances (`Summable (fun k ↦ (k + 1) * ε (k + 1))`), with no `hx_bd` hypothesis. -/
theorem dc_lyapunov_bounded_of_summable {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    (∃ M ≥ 0, ∀ k : ℕ, dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k) ≤ M) ∧
      (∃ L₀ : ℝ, Tendsto (fun k ↦ dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k))
        atTop (𝓝 L₀)) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖mu (k + 1) - mu k‖) atTop (𝓝 0) := by
  have hsum₁ := summable_of_pos_mul hrun.eps_pos hsum₂
  obtain ⟨_, hx_bd⟩ := norm_x_bounded_of_summable hprob hsad hrun hsum₁
  exact dc_lyapunov_bounded_of_summable_of_bounded_x hprob hsad hrun hx_bd hsum₁ hsum₂

end LyapunovStability

/-! ### 2. Theorem 3: global iterate convergence -/

section GlobalConvergence

private lemma tendsto_replicateVec_mean {V : Type*} [Fintype V] {d : ℕ}
    {v : ℕ → NetworkSpace V d} {vInf : NetworkSpace V d} (hv : Tendsto v atTop (𝓝 vInf)) :
    Tendsto (fun t ↦ replicateVec V (networkMeanVec (v t))) atTop
      (𝓝 (replicateVec V (networkMeanVec vInf))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_norm_sub_tendsto_zero.mp hv) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
  rw [show replicateVec V (networkMeanVec (v t)) - replicateVec V (networkMeanVec vInf) =
    replicateVec V (networkMeanVec (v t - vInf)) by
    ext i j; simp [replicateVec_apply, networkMeanVec_def, sum_sub_distrib, smul_sub]]
  exact norm_replicateVec_networkMeanVec_le (v t - vInf)

private lemma tendsto_of_dcLyapunov_zero {V : Type*} [Fintype V] {p m r : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {xInf lamInf : NetworkSpace V (p + m)} {muInf : NetworkSpace V r}
    {y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    (hL₀ : Tendsto (fun k ↦ dcLyapunov γ xInf lamInf muInf (y k) (lam k) (mu k)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 xInf) ∧ Tendsto lam atTop (𝓝 lamInf) ∧ Tendsto mu atTop (𝓝 muInf) := by
  have hterm {d' : ℕ} (f : ℕ → NetworkSpace V d') {c : ℝ} (hc : 0 < c)
      (hle : ∀ k, c * ‖f k‖ ^ 2 ≤ dcLyapunov γ xInf lamInf muInf (y k) (lam k) (mu k)) :
      Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_scaled_sq f hc
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL₀ (fun _ ↦ by positivity) hle)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr <| hterm (fun k ↦ y k - xInf) (half_pos hγ)
      fun k ↦ ?_,
    tendsto_iff_norm_sub_tendsto_zero.mpr <| hterm (fun k ↦ lam k - lamInf)
      (by positivity : 0 < 1 / (2 * γ)) fun k ↦ ?_,
    tendsto_iff_norm_sub_tendsto_zero.mpr <| hterm (fun k ↦ mu k - muInf)
      (by positivity : 0 < 1 / (2 * γ)) fun k ↦ ?_⟩
  all_goals rw [dcLyapunov_def]; linarith [show 0 ≤ (γ / 2) * ‖y k - xInf‖ ^ 2 by positivity,
    show 0 ≤ (1 / (2 * γ)) * ‖lam k - lamInf‖ ^ 2 by positivity,
    show 0 ≤ (1 / (2 * γ)) * ‖mu k - muInf‖ ^ 2 by positivity]

section ConvergenceMain

variable {V : Type*} [Fintype V] [hNV : Nonempty V] {p m r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
  {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
  (hprob : StandingConvexProblem fTilde X)
  (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
  (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)

include hNV hprob hsad hrun

/-- **Theorem 3 (`\label{thm:convergence}`,
`Arxiv_after_final_submission.tex:979-984, 1402-1526`)**, general `(p, m, r)` form with uniform
iterate bound `∀ k i, ‖x (k + 1) i‖ ≤ B_x`: the primal-dual trajectory `(x, y, lam, mu)`
converges to a saddle point `(xInf, yInf, lamInf, muInf)` solving `\label{eq:distOpt_indifunc1}`. -/
theorem thm_convergence_of_bounded_x {B_x : ℝ} (hx_bd : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hsum₁ : Summable ε) (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    ∃ (xInf yInf lamInf : NetworkSpace V (p + m)) (muInf : NetworkSpace V r),
      IsDcSaddlePoint fTilde X A b xInf yInf lamInf muInf ∧
        networkFiniteObj fTilde xInf = networkFiniteObj fTilde xStar ∧
        yInf ∈ epsConsensusSet 0 ∧ xInf = yInf ∧ blockDiag A xInf = toNetwork b ∧
        Tendsto x atTop (𝓝 xInf) ∧ Tendsto y atTop (𝓝 yInf) ∧
        Tendsto lam atTop (𝓝 lamInf) ∧ Tendsto mu atTop (𝓝 muInf) := by
  obtain ⟨⟨M, _, hM⟩, _, hxy_zero, hmu_zero⟩ :=
    dc_lyapunov_bounded_of_summable_of_bounded_x hprob hsad hrun hx_bd hsum₁ hsum₂
  have hγ := hrun.gamma_pos; obtain ⟨i₀⟩ := ‹Nonempty V›
  have hBx_nn : 0 ≤ B_x := (norm_nonneg (x 1 i₀)).trans (hx_bd 0 i₀)
  let R : ℝ := max (Real.sqrt (Fintype.card V) * B_x)
    (max (Real.sqrt (M / (γ / 2)) + ‖xStar‖) (max (Real.sqrt (M / (1 / (2 * γ))) + ‖lamStar‖)
      (Real.sqrt (M / (1 / (2 * γ))) + ‖muStar‖)))
  have hseq_mem : ∀ k : ℕ, (x (k + 1), y k, lam k, mu k) ∈ Metric.closedBall 0 R := fun k ↦ by
    have hx_net : ‖x (k + 1)‖ ≤ Real.sqrt (Fintype.card V) * B_x := by
      have hsq : ‖x (k + 1)‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * B_x) ^ 2 := by
        rw [network_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg (x (k + 1) i), hx_bd k i])
          (hx_bd k i)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
      nlinarith [norm_nonneg (x (k + 1)), mul_nonneg (Real.sqrt_nonneg (Fintype.card V)) hBx_nn]
    have hly := hM k; rw [dcLyapunov_def] at hly
    have hpy : 0 ≤ (γ / 2) * ‖y k - xStar‖ ^ 2 := by positivity
    have hpl : 0 ≤ (1 / (2 * γ)) * ‖lam k - lamStar‖ ^ 2 := by positivity
    have hpm : 0 ≤ (1 / (2 * γ)) * ‖mu k - muStar‖ ^ 2 := by positivity
    have hy_bd := norm_sub_le_of_mul_sq (half_pos hγ)
      (by linarith : (γ / 2) * ‖y k - xStar‖ ^ 2 ≤ M)
    have hlam_bd := norm_sub_le_of_mul_sq (by positivity : 0 < 1 / (2 * γ))
      (by linarith : (1 / (2 * γ)) * ‖lam k - lamStar‖ ^ 2 ≤ M)
    have hmu_bd := norm_sub_le_of_mul_sq (by positivity : 0 < 1 / (2 * γ))
      (by linarith : (1 / (2 * γ)) * ‖mu k - muStar‖ ^ 2 ≤ M)
    rw [Metric.mem_closedBall, dist_zero_right]; simp only [Prod.norm_mk, max_le_iff]
    exact ⟨hx_net.trans (le_max_left _ _), hy_bd.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hlam_bd.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      hmu_bd.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  obtain ⟨⟨xInf, yInf, lamInf, muInf⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall 0 R).tendsto_subseq hseq_mem
  have hx_sub : Tendsto (fun t ↦ x (φ t + 1)) atTop (𝓝 xInf) :=
    continuous_fst.tendsto _ |>.comp hφ_lim
  have hy_sub : Tendsto (fun t ↦ y (φ t)) atTop (𝓝 yInf) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_lim
  have hlam_sub : Tendsto (fun t ↦ lam (φ t)) atTop (𝓝 lamInf) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hφ_lim
  have hmu_sub : Tendsto (fun t ↦ mu (φ t)) atTop (𝓝 muInf) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hφ_lim
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hxInf_eq_yInf : xInf = yInf := tendsto_nhds_unique hx_sub
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (hxy_zero.comp hφ_atTop)).add hy_sub)
  have hmu_sub_zero : Tendsto (fun t ↦ mu (φ t + 1) - mu (φ t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hmu_zero.comp hφ_atTop)
  have hmu_succ_sub : Tendsto (fun t ↦ mu (φ t + 1)) atTop (𝓝 muInf) := by
    simpa using hmu_sub_zero.add hmu_sub
  have hAx_inf : blockDiag A xInf = toNetwork b := by
    have hAx_sub : Tendsto (fun t ↦ blockDiag A (x (φ t + 1)) - toNetwork b) atTop (𝓝 0) := by
      rw [show (fun t ↦ blockDiag A (x (φ t + 1)) - toNetwork b) =
          fun t ↦ γ⁻¹ • (mu (φ t + 1) - mu (φ t)) from funext fun t ↦ by
        rw [hrun.mu_update (φ t), dcMuUpdateNet_def]; simp [smul_smul, inv_mul_cancel₀ hγ.ne']]
      simpa using hmu_sub_zero.const_smul γ⁻¹
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((blockDiag A).continuous.tendsto xInf).comp hx_sub |>.sub tendsto_const_nhds) hAx_sub)
  have hε_zero := hsum₁.tendsto_atTop_zero
  have hyInf_cons : yInf ∈ epsConsensusSet 0 := by
    rw [mem_epsConsensusSet_iff]; intro i j
    have hle : ∀ᶠ t in atTop, ‖y (φ t) i - y (φ t) j‖ ≤ ε (φ t) :=
      (eventually_ge_atTop 1).mono fun t ht ↦ by
        have hφ_pos : 1 ≤ φ t := ht.trans (hφ_mono.id_le t)
        simpa [Nat.sub_add_cancel hφ_pos] using
          ((isEpsConsensusOutput_def _ _ _ _ _).mp (hrun.y_update (φ t - 1))).1 i j
    let π := fun q : V ↦ PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace (p + m)) q
    exact le_of_tendsto_of_tendsto (((π i).sub (π j)).norm.continuousAt.tendsto.comp hy_sub)
      (hε_zero.comp hφ_atTop) hle
  have hlam_mean_zero : replicateVec V (networkMeanVec lamInf) = 0 := by
    have hbd_ev : ∀ᶠ t in atTop, ‖replicateVec V (networkMeanVec (lam (φ t)))‖ ≤
        γ * Real.sqrt (Fintype.card V) * ε (φ t) := (eventually_ge_atTop 1).mono fun t ht ↦ by
      have hφ_pos : 1 ≤ φ t := ht.trans (hφ_mono.id_le t)
      simpa [Nat.sub_add_cancel hφ_pos] using (norm_sum_lam_le hrun (φ t - 1)).2
    exact norm_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto (tendsto_replicateVec_mean hlam_sub).norm
        (by simpa using (hε_zero.comp hφ_atTop).const_mul (γ * Real.sqrt (Fintype.card V))) hbd_ev)
      (norm_nonneg _))
  have hsum_lamInf : ∑ i : V, lamInf i = 0 := by
    have h0 : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, lamInf i = 0 := by
      simpa [networkMeanVec_def, replicateVec_apply] using
        congrArg (fun v : NetworkSpace V (p + m) ↦ v i₀) hlam_mean_zero
    have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simpa [smul_smul, mul_inv_cancel₀ hc] using congrArg (fun z ↦ (Fintype.card V : ℝ) • z) h0
  have hxInf_mem : xInf ∈ productConstraintSet X m := mem_productConstraintSet_iff.mpr fun i ↦
    (isClosed_agentConstraintSet m (hprob.constraint_closed i)).mem_of_tendsto
      ((PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace (p + m)) i).tendsto _ |>.comp hx_sub)
      (Eventually.of_forall fun t ↦
        ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update (φ t) i)).1)
  have hxInf_rep : replicateVec V (networkMeanVec xInf) = xInf := by
    have hconst : ∀ i : V, xInf i = xInf i₀ := fun i ↦ sub_eq_zero.mp
      (norm_le_zero_iff.mp ((mem_epsConsensusSet_iff.mp (hxInf_eq_yInf ▸ hyInf_cons)) i i₀))
    have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmean : networkMeanVec xInf = xInf i₀ := by
      rw [networkMeanVec_def, sum_congr rfl fun i _ ↦ hconst i, sum_const, card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), smul_smul, inv_mul_cancel₀ hc, one_smul]
    ext i j; simp [replicateVec_apply, hmean, hconst i]
  have hy_succ_sub : Tendsto (fun t ↦ y (φ t + 1)) atTop (𝓝 xInf) := by
    have hybar_sub : Tendsto (fun t ↦ exactYOpt γ (x (φ t + 1)) (lam (φ t))) atTop (𝓝 xInf) := by
      simp_rw [exactYOpt_eq_split_mean]
      simpa [hxInf_rep, hlam_mean_zero] using
        (tendsto_replicateVec_mean hx_sub).add ((tendsto_replicateVec_mean hlam_sub).const_smul γ⁻¹)
    have herr0 : Tendsto (fun t ↦ y (φ t + 1) - exactYOpt γ (x (φ t + 1)) (lam (φ t)))
        atTop (𝓝 0) := by
      have hup : Tendsto (fun t ↦ Real.sqrt (Fintype.card V) * ε (φ t + 1)) atTop (𝓝 0) := by
        simpa using (hε_zero.comp ((tendsto_add_atTop_nat 1).comp hφ_atTop)).const_mul
          (Real.sqrt (Fintype.card V))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hup (fun _ ↦ norm_nonneg _) (fun t ↦ by
          simpa [norm_sub_rev,
            consensusError_def] using norm_consensusError_le (hrun.y_update (φ t)))
    convert herr0.add hybar_sub using 1
    · funext t; abel
    · rw [zero_add]
  have hlam_succ_sub : Tendsto (fun t ↦ lam (φ t + 1)) atTop (𝓝 lamInf) := by
    simp_rw [hrun.lam_update _, dcDualUpdate_def]
    simpa using hlam_sub.add ((hx_sub.sub hy_succ_sub).const_smul γ)
  have hxInf_sad : ∀ i : V, -(lamInf i + (A i).adjoint (muInf i)) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
        (agentExtendedObj (fTilde i) (X i) m) (xInf i) := by
    intro i; rw [TauCeti.mem_subdifferential_iff]
    refine ⟨agentExtendedObj_ne_bot _ _ _ _,
      agentExtendedObj_ne_top_iff.mpr (mem_productConstraintSet_iff.mp hxInf_mem i), fun z ↦ ?_⟩
    rw [agentExtendedObj_of_mem (mem_productConstraintSet_iff.mp hxInf_mem i)]
    by_cases hz : z ∈ agentConstraintSet (X i) m
    · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
      change fTilde i (splitHead p m (xInf i)) +
          ⟪z - xInf i, -(lamInf i + (A i).adjoint (muInf i))⟫_ℝ ≤ fTilde i (splitHead p m z)
      let πx := PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace (p + m)) i
      let πr := PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace r) i
      have hcomp_x := πx.continuousAt.tendsto.comp hx_sub
      have hadj_sub := ((A i).adjoint.continuous.tendsto _).comp (πr.tendsto _ |>.comp hmu_succ_sub)
      have hg_lim : Tendsto (fun t ↦ -(lam (φ t + 1) i + γ • (y (φ t + 1) i - y (φ t) i) +
          (A i).adjoint (mu (φ t + 1) i))) atTop (𝓝 (-(lamInf i + (A i).adjoint (muInf i)))) := by
        simpa [hxInf_eq_yInf] using (((πx.tendsto _).comp hlam_succ_sub).add
          ((((πx.tendsto _).comp hy_succ_sub).sub ((πx.tendsto _).comp hy_sub)).const_smul γ)
          |>.add hadj_sub).neg
      have hlhs_lim : Tendsto (fun t ↦ fTilde i (splitHead p m (x (φ t + 1) i)) +
          ⟪-(lam (φ t + 1) i + γ • (y (φ t + 1) i - y (φ t) i) +
            (A i).adjoint (mu (φ t + 1) i)), z - x (φ t + 1) i⟫_ℝ) atTop
          (𝓝 (fTilde i (splitHead p m (xInf i)) +
            ⟪-(lamInf i + (A i).adjoint (muInf i)), z - xInf i⟫_ℝ)) :=
        (((continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ (hprob.obj_convexOn i))).comp
          (splitHead p m).continuous).continuousAt.tendsto.comp hcomp_x).add
          (hg_lim.inner (tendsto_const_nhds.sub hcomp_x))
      rw [real_inner_comm]
      exact le_of_tendsto hlhs_lim (Eventually.of_forall fun t ↦
        isDcDistAdmmRun_x_subgrad_ineq hprob hrun (φ t) i hz)
    · rw [agentExtendedObj_of_notMem hz]; exact le_top
  have hsadInf : IsDcSaddlePoint fTilde X A b xInf yInf lamInf muInf :=
    isDcSaddlePoint_of_kkt hxInf_eq_yInf hAx_inf
      (mem_subdifferential_epsConsensusIndicator_zero_iff.mpr ⟨hyInf_cons, hsum_lamInf⟩) hxInf_sad
  have hobj_eq : networkFiniteObj fTilde xInf = networkFiniteObj fTilde xStar := le_antisymm
    ((isDcSaddlePoint_props hsadInf).2.2.2.2.2.2.2 xStar
      ⟨hsad.x_mem, (isDcSaddlePoint_props hsad).1 ▸ hsad.y_mem⟩ (isDcSaddlePoint_props hsad).2.2.1)
    ((isDcSaddlePoint_props hsad).2.2.2.2.2.2.2 xInf ⟨hxInf_mem,
      hxInf_eq_yInf ▸ hyInf_cons⟩ hAx_inf)
  obtain ⟨_, ⟨L₀, hL₀⟩, _, _⟩ :=
    dc_lyapunov_bounded_of_summable_of_bounded_x hprob hsadInf hrun hx_bd hsum₁ hsum₂
  have hL_sub : Tendsto (fun t ↦ dcLyapunov γ xInf lamInf muInf (y (φ t)) (lam (φ t)) (mu (φ t)))
      atTop (𝓝 0) := by
    rw [← hxInf_eq_yInf] at hy_sub; simp only [dcLyapunov_def]
    simpa using (((hy_sub.sub (tendsto_const_nhds (x := xInf))).norm.pow 2).const_mul (γ / 2) |>.add
      (((hlam_sub.sub (tendsto_const_nhds (x := lamInf))).norm.pow 2).const_mul
        (1 / (2 * γ)))).add
      (((hmu_sub.sub (tendsto_const_nhds (x := muInf))).norm.pow 2).const_mul (1 / (2 * γ)))
  rw [tendsto_nhds_unique (hL₀.comp hφ_atTop) hL_sub] at hL₀
  obtain ⟨hy_conv, hlam_conv, hmu_conv⟩ := tendsto_of_dcLyapunov_zero hγ hL₀
  rw [hxInf_eq_yInf] at hy_conv
  have hx_conv : Tendsto x atTop (𝓝 xInf) := (tendsto_add_atTop_iff_nat 1).mp <| by
    simpa [hxInf_eq_yInf] using (tendsto_zero_iff_norm_tendsto_zero.mpr hxy_zero).add hy_conv
  exact ⟨xInf, yInf, lamInf, muInf, hsadInf, hobj_eq, hyInf_cons, hxInf_eq_yInf, hAx_inf,
    hx_conv, hy_conv, hlam_conv, hmu_conv⟩

/-- **Theorem 3 (`\label{thm:convergence}`, `Arxiv_after_final_submission.tex:979-984`)**,
general `(p, m, r)` form under `\label{eq:summable}` (`Antitone ε` and
`Summable (fun k ↦ (k + 1) * ε (k + 1))`) with zero extra boundedness hypothesis. -/
theorem thm_convergence (_hanti : Antitone ε)
    (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    ∃ (xInf yInf lamInf : NetworkSpace V (p + m)) (muInf : NetworkSpace V r),
      IsDcSaddlePoint fTilde X A b xInf yInf lamInf muInf ∧
        networkFiniteObj fTilde xInf = networkFiniteObj fTilde xStar ∧
        yInf ∈ epsConsensusSet 0 ∧ xInf = yInf ∧ blockDiag A xInf = toNetwork b ∧
        Tendsto x atTop (𝓝 xInf) ∧ Tendsto y atTop (𝓝 yInf) ∧
        Tendsto lam atTop (𝓝 lamInf) ∧ Tendsto mu atTop (𝓝 muInf) := by
  have hsum₁ := summable_of_pos_mul hrun.eps_pos hsum₂
  obtain ⟨_, hx_bd⟩ := norm_x_bounded_of_summable hprob hsad hrun hsum₁
  exact thm_convergence_of_bounded_x hprob hsad hrun hx_bd hsum₁ hsum₂

end ConvergenceMain

end GlobalConvergence

/-! ### 3. Theorem 4: `O(1/k)` ergodic convergence rate -/

section ErgodicRate

private lemma dc_ergodic_step_saddle_gap {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (lam' : NetworkSpace V (p + m)) (mu' : NetworkSpace V r) (s : ℕ) :
    networkFiniteObj fTilde (x (s + 1)) - networkFiniteObj fTilde xStar +
        ⟪lam', x (s + 1) - y (s + 1)⟫_ℝ + ⟪mu', blockDiag A (x (s + 1)) - toNetwork b⟫_ℝ ≤
      dcLyapunov γ xStar lam' mu' (y s) (lam s) (mu s) -
        dcLyapunov γ xStar lam' mu' (y (s + 1)) (lam (s + 1)) (mu (s + 1)) +
        ‖consensusError γ (x (s + 1)) (lam s) (y (s + 1))‖ *
          (γ * ‖exactYOpt γ (x (s + 1)) (lam s) - yStar‖ + ‖lam (s + 1)‖) := by
  obtain ⟨hxy, _, _, _, _, _, _, _⟩ := isDcSaddlePoint_props hsad; have hγ := hrun.gamma_pos
  have hx_ineq := admm_x_obj_diff_le hprob hsad hrun s
  have hy_mono := lambar_y_consensus_mono hsad hrun s
  set ybar := exactYOpt γ (x (s + 1)) (lam s)
  set e1 := consensusError γ (x (s + 1)) (lam s) (y (s + 1))
  have hlam_eq : lam (s + 1) - lam s = γ • (x (s + 1) - y (s + 1)) := by
    rw [hrun.lam_update s, dcDualUpdate_def]; abel
  have hlam_id : ⟪lam (s + 1), xStar - x (s + 1)⟫_ℝ + ⟪lam (s + 1), y (s + 1) - yStar⟫_ℝ +
      ⟪lam', x (s + 1) - y (s + 1)⟫_ℝ = (1 / γ) * ⟪lam' - lam (s + 1), lam (s + 1) - lam s⟫_ℝ := by
    rw [← hxy, show ⟪lam (s + 1), xStar - x (s + 1)⟫_ℝ + ⟪lam (s + 1), y (s + 1) - xStar⟫_ℝ =
        -⟪lam (s + 1), x (s + 1) - y (s + 1)⟫_ℝ by
        rw [← inner_add_right, show xStar - x (s + 1) + (y (s + 1) - xStar) =
          -(x (s + 1) - y (s + 1)) by abel, inner_neg_right],
      neg_add_eq_sub, ← inner_sub_left, hlam_eq, real_inner_smul_right]; field_simp [hγ.ne']
  have hmu_id : ⟪mu (s + 1), toNetwork b - blockDiag A (x (s + 1))⟫_ℝ +
      ⟪mu', blockDiag A (x (s + 1)) - toNetwork b⟫_ℝ =
      (1 / γ) * ⟪mu' - mu (s + 1), mu (s + 1) - mu s⟫_ℝ := by
    rw [show toNetwork b - blockDiag A (x (s + 1)) = -(blockDiag A (x (s + 1)) - toNetwork b) by
      abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
      show mu (s + 1) - mu s = γ • (blockDiag A (x (s + 1)) - toNetwork b) by
        rw [hrun.mu_update s, dcMuUpdateNet_def]; abel, real_inner_smul_right]; field_simp [hγ.ne']
  have herr_cs : ⟪e1, lam (s + 1) - γ • (ybar - yStar)⟫_ℝ ≤
      ‖e1‖ * (γ * ‖ybar - yStar‖ + ‖lam (s + 1)‖) := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg hγ.le, add_comm])) (norm_nonneg _))
  linarith [four_point_lyapunov_comb (mu := mu) hγ.ne' s hlam_eq xStar lam' mu',
    show 0 ≤ (γ / 2) * ‖x (s + 1) - y s‖ ^ 2 by positivity,
    show 0 ≤ (1 / (2 * γ)) * ‖mu (s + 1) - mu s‖ ^ 2 by positivity]

/-- Variational telescoping inequality (`Arxiv_after_final_submission.tex:1596`) for the ergodic
averages `ADMM.ergodicAvg x K` and `ADMM.ergodicAvg y K` with arbitrary dual probes `(lam', mu')`.
-/
theorem ergodic_saddle_gap_le_of_bounded_x {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_x : ℝ} (hx_bd : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hsum₁ : Summable ε) (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    ∃ C_sum ≥ 0, ∀ (lam' : NetworkSpace V (p + m)) (mu' : NetworkSpace V r) {K : ℕ}, 0 < K →
      networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar +
          ⟪lam', ADMM.ergodicAvg x K - ADMM.ergodicAvg y K⟫_ℝ +
          ⟪mu', blockDiag A (ADMM.ergodicAvg x K) - toNetwork b⟫_ℝ ≤
        (dcLyapunov γ xStar lam' mu' (y 0) (lam 0) (mu 0) + C_sum) / (K : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, herr⟩ := step_error_terms_bound hrun yStar 0 hx_bd
    (fun k ↦ hsum₁.le_tsum (k + 1) fun j _ ↦ (hrun.eps_pos j).le)
  have hsum_shift : Summable (fun s : ℕ ↦ ε (s + 1)) := (summable_nat_add_iff 1).mpr hsum₁
  set C_sum : ℝ := C₁ * (∑' s : ℕ, ε (s + 1)) + C₂ * (∑' s : ℕ, (s + 1 : ℝ) * ε (s + 1))
  refine ⟨C_sum, add_nonneg (mul_nonneg hC₁ (tsum_nonneg fun s ↦ (hrun.eps_pos (s + 1)).le))
    (mul_nonneg hC₂ (tsum_nonneg fun s ↦ mul_nonneg (by positivity) (hrun.eps_pos (s + 1)).le)),
    fun lam' mu' {K} hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have herr_sum : ∑ s ∈ range K, ‖consensusError γ (x (s + 1)) (lam s) (y (s + 1))‖ *
      (γ * ‖exactYOpt γ (x (s + 1)) (lam s) - yStar‖ + ‖lam (s + 1)‖) ≤ C_sum :=
    (sum_le_sum fun s _ ↦ by simpa using herr s).trans <| by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
          (hsum_shift.sum_le_tsum (range K) fun s _ ↦ (hrun.eps_pos (s + 1)).le) hC₁)
        (mul_le_mul_of_nonneg_left (hsum₂.sum_le_tsum (range K) fun s _ ↦
          mul_nonneg (by positivity) (hrun.eps_pos (s + 1)).le) hC₂)
  have htele : ∑ s ∈ range K, (dcLyapunov γ xStar lam' mu' (y s) (lam s) (mu s) -
      dcLyapunov γ xStar lam' mu' (y (s + 1)) (lam (s + 1)) (mu (s + 1))) ≤
      dcLyapunov γ xStar lam' mu' (y 0) (lam 0) (mu 0) := by
    rw [sum_range_sub' (fun s ↦ dcLyapunov γ xStar lam' mu' (y s) (lam s) (mu s)) K]
    linarith [dcLyapunov_nonneg hrun.gamma_pos.le xStar lam' mu' (y K) (lam K) (mu K)]
  have hsum_step := (sum_le_sum fun s (_ : s ∈ range K) ↦
    dc_ergodic_step_saddle_gap hprob hsad hrun lam' mu' s).trans
    (sum_add_distrib.trans_le (add_le_add htele herr_sum))
  have hF_K : networkFiniteObj fTilde (ADMM.ergodicAvg x K) * (K : ℝ) ≤
      ∑ s ∈ range K, networkFiniteObj fTilde (x (s + 1)) := by
    have hj := ADMM.convexOn_eval_ergodicAvg (u := x) (convexOn_networkFiniteObj (m := m) hprob) hK
      (fun _ _ ↦ Set.mem_univ _)
    exact (mul_le_mul_of_nonneg_right hj hK_pos.le).trans_eq
      (by rw [mul_comm _ (K : ℝ), ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul])
  have hlam_K : ⟪lam', ADMM.ergodicAvg x K - ADMM.ergodicAvg y K⟫_ℝ * (K : ℝ) =
      ∑ s ∈ range K, ⟪lam', x (s + 1) - y (s + 1)⟫_ℝ := by
    rw [← ADMM.ergodicAvg_sub, ADMM.ergodicAvg_def, real_inner_smul_right, inner_sum]
    field_simp [hK_pos.ne']
  have hmu_K : ⟪mu', blockDiag A (ADMM.ergodicAvg x K) - toNetwork b⟫_ℝ * (K : ℝ) =
      ∑ s ∈ range K, ⟪mu', blockDiag A (x (s + 1)) - toNetwork b⟫_ℝ := by
    rw [ADMM.map_ergodicAvg (blockDiag A)]
    conv_lhs => rw [← ADMM.ergodicAvg_const hK (toNetwork b)]
    rw [← ADMM.ergodicAvg_sub, ADMM.ergodicAvg_def, real_inner_smul_right, inner_sum]
    field_simp [hK_pos.ne']
  refine (le_div_iff₀ hK_pos).mpr (le_trans ?_ hsum_step)
  rw [add_mul, add_mul, sub_mul, show networkFiniteObj fTilde xStar * (K : ℝ) =
    ∑ _s ∈ range K, networkFiniteObj fTilde xStar by simp [mul_comm],
    hlam_K, hmu_K, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  linarith

private lemma dual_probe_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) {b c d K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (z₀ zStar r : H)
    (hgap : ∀ z' : H, a + ⟪z', r⟫_ℝ ≤ (c * ‖z₀ - z'‖ ^ 2 + b) / K)
    (hlow : -(d / K) ≤ a + ⟪zStar, r⟫_ℝ) (hC_nn : 0 ≤ c * (‖z₀ - zStar‖ + 1) ^ 2 + b + d) :
    ‖r‖ ≤ (c * (‖z₀ - zStar‖ + 1) ^ 2 + b + d) / K := by
  by_cases hr : r = 0
  · rw [hr, norm_zero]; exact div_nonneg hC_nn hK.le
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    set z' : H := zStar + ‖r‖⁻¹ • r; have h1 := hgap z'
    have hinner : ⟪z', r⟫_ℝ = ⟪zStar, r⟫_ℝ + ‖r‖ := by
      dsimp [z']; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    have hnorm : ‖z₀ - z'‖ ≤ ‖z₀ - zStar‖ + 1 :=
      (show z₀ - z' = (z₀ - zStar) - ‖r‖⁻¹ • r by dsimp [z']; abel) ▸ (norm_sub_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne'])
    have hsq : ‖z₀ - z'‖ ^ 2 ≤ (‖z₀ - zStar‖ + 1) ^ 2 := by
      nlinarith [norm_nonneg (z₀ - z'), norm_nonneg (z₀ - zStar)]
    have hdiv := div_le_div_of_nonneg_right
      (by nlinarith : c * ‖z₀ - z'‖ ^ 2 + b ≤ c * (‖z₀ - zStar‖ + 1) ^ 2 + b) hK.le
    rw [hinner] at h1
    linarith [show (c * (‖z₀ - zStar‖ + 1) ^ 2 + b) / K + d / K =
      (c * (‖z₀ - zStar‖ + 1) ^ 2 + b + d) / K by ring]

section ErgodicMain

variable {V : Type*} [Fintype V] [hNV : Nonempty V] {p m r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
  {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
  (hprob : StandingConvexProblem fTilde X)
  (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
  (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)

include hNV hprob hsad hrun

/-- **Theorem 4 (`\label{thm:order1/k}`, `Arxiv_after_final_submission.tex:989-1007, 1527-1625`)**,
general `(p, m, r)` form with uniform iterate bound `∀ k i, ‖x (k + 1) i‖ ≤ B_x`: ergodic objective
gap, consensus residual, linear-constraint residual, and agentwise consensus all decay as
`O(1/K)`. -/
theorem thm_order1_div_k_of_bounded_x {B_x : ℝ} (hx_bd : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hsum₁ : Summable ε) (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    ∃ C_obj ≥ 0, ∃ C_cons ≥ 0, ∃ C_lin ≥ 0, ∃ C_agent ≥ 0, ∀ {K : ℕ}, 0 < K →
      (networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar ≤
          C_obj / (K : ℝ) ∧
        |networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar| ≤
          C_obj / (K : ℝ)) ∧
        ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖ ≤ C_cons / (K : ℝ) ∧
        ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖ ≤ C_lin / (K : ℝ) ∧
        ∀ i j : V, ‖(ADMM.ergodicAvg x K) i - (ADMM.ergodicAvg x K) j‖ ≤ C_agent / (K : ℝ) := by
  obtain ⟨C_sum, hC_sum, hgap_all⟩ :=
    ergodic_saddle_gap_le_of_bounded_x hprob hsad hrun hx_bd hsum₁ hsum₂
  have hγ := hrun.gamma_pos; have hsum_shift : Summable (fun s : ℕ ↦ ε (s + 1)) :=
    (summable_nat_add_iff 1).mpr hsum₁
  set S : ℝ := ∑' s : ℕ, ε (s + 1); have hS : 0 ≤ S := tsum_nonneg fun s ↦ (hrun.eps_pos (s + 1)).le
  set S_err : ℝ := Real.sqrt (Fintype.card V) * S
  set C_cons : ℝ := (1 / (2 * γ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
    ((γ / 2) * ‖y 0 - xStar‖ ^ 2 + (1 / (2 * γ)) * ‖mu 0 - muStar‖ ^ 2 + C_sum) + ‖lamStar‖ * S_err
  set C_lin : ℝ := (1 / (2 * γ)) * (‖mu 0 - muStar‖ + 1) ^ 2 +
    ((γ / 2) * ‖y 0 - xStar‖ ^ 2 + (1 / (2 * γ)) * ‖lam 0 - lamStar‖ ^ 2 + C_sum) +
      ‖lamStar‖ * S_err
  set C_up : ℝ := dcLyapunov γ xStar 0 0 (y 0) (lam 0) (mu 0) + C_sum
  set C_low : ℝ := ‖lamStar‖ * (C_cons + S_err) + ‖muStar‖ * C_lin
  set C_obj : ℝ := max C_up C_low; set C_agent : ℝ := 2 * C_cons + S
  refine ⟨C_obj, le_max_of_le_left (add_nonneg (dcLyapunov_nonneg hγ.le _ _ _ _ _ _) hC_sum),
    C_cons, by positivity, C_lin, by positivity, C_agent, by positivity, fun {K} hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hx_avg_feas : ADMM.ergodicAvg x K ∈ productConstraintSet X m :=
    ADMM.ergodicAvg_mem_of_convex (fun a ha b hb u v hu hv huv ↦
      mem_productConstraintSet_iff.mpr fun i ↦ convex_agentConstraintSet m
        (hprob.constraint_convex i) (mem_productConstraintSet_iff.mp ha i)
        (mem_productConstraintSet_iff.mp hb i) hu hv huv) hK
      fun s _ ↦ mem_productConstraintSet_iff.mpr fun i ↦
        ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update s i)).1
  have hlow_sad := isDcSaddlePoint_subgrad_ineq hsad hx_avg_feas
  obtain ⟨_, ⟨x₀, hx₀⟩, _, hsum_lamStar, _, _, _⟩ := isDcSaddlePoint_props hsad
  let z₀ : AgentSpace (p + m) := (K : ℝ)⁻¹ • ∑ s ∈ range K, networkMeanVec (x (s + 1) + γ⁻¹ • lam s)
  have horth : ⟪lamStar, replicateVec V z₀ - xStar⟫_ℝ = 0 := by
    rw [show replicateVec V z₀ - xStar = replicateVec V (z₀ - x₀) by
      rw [hx₀]; ext i j; simp [PiLp.sub_apply, replicateVec_apply], real_inner_comm]
    exact inner_replicateVec_eq_zero_of_sum_eq_zero _ hsum_lamStar
  have herr_avg : ‖replicateVec V z₀ - ADMM.ergodicAvg y K‖ ≤ S_err / (K : ℝ) := by
    rw [show replicateVec V z₀ - ADMM.ergodicAvg y K =
        (K : ℝ)⁻¹ • ∑ s ∈ range K, consensusError γ (x (s + 1)) (lam s) (y (s + 1)) by
      ext i j; simp [z₀, ADMM.ergodicAvg_def, consensusError_def, exactYOpt_def,
        replicateVec_apply, PiLp.sub_apply, PiLp.smul_apply, sum_sub_distrib, smul_sub],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hK_pos.le
    exact ((sum_le_sum fun s _ ↦ norm_consensusError_le (hrun.y_update s)).trans_eq
      (by rw [← mul_sum])).trans (mul_le_mul_of_nonneg_left
        (hsum_shift.sum_le_tsum (range K) fun s _ ↦ (hrun.eps_pos (s + 1)).le) (Real.sqrt_nonneg _))
  have hlow_gap : -(‖lamStar‖ * S_err / (K : ℝ)) ≤
      networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar +
        ⟪lamStar, ADMM.ergodicAvg x K - ADMM.ergodicAvg y K⟫_ℝ +
        ⟪muStar, blockDiag A (ADMM.ergodicAvg x K) - toNetwork b⟫_ℝ := by
    have hsplit : ⟪lamStar, ADMM.ergodicAvg x K - xStar⟫_ℝ =
        ⟪lamStar, ADMM.ergodicAvg x K - ADMM.ergodicAvg y K⟫_ℝ -
          ⟪lamStar, replicateVec V z₀ - ADMM.ergodicAvg y K⟫_ℝ := by
      rw [show ADMM.ergodicAvg x K - xStar = (ADMM.ergodicAvg x K - ADMM.ergodicAvg y K) -
          (replicateVec V z₀ - ADMM.ergodicAvg y K) + (replicateVec V z₀ - xStar) by abel,
        inner_add_right, horth, add_zero, inner_sub_right]
    have hcs : -(‖lamStar‖ * S_err / (K : ℝ)) ≤
        ⟪lamStar, replicateVec V z₀ - ADMM.ergodicAvg y K⟫_ℝ := by
      rw [← neg_le_neg_iff, neg_neg, ← inner_neg_right]
      exact (real_inner_le_norm _ _).trans (by
        rw [norm_neg]
        exact (mul_le_mul_of_nonneg_left herr_avg (norm_nonneg _)).trans_eq (by ring))
    rw [hsplit] at hlow_sad; exact hcs.trans (by linarith)
  have hcons_bd : ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖ ≤ C_cons / (K : ℝ) :=
    dual_probe_norm_le (networkFiniteObj fTilde (ADMM.ergodicAvg x K) -
      networkFiniteObj fTilde xStar + ⟪muStar, blockDiag A (ADMM.ergodicAvg x K) - toNetwork b⟫_ℝ)
      (by positivity) hK_pos (lam 0) lamStar _
      (fun lam' ↦ by have hg := hgap_all lam' muStar hK; rw [dcLyapunov_def] at hg
                     exact (by linarith : _ ≤ _).trans_eq (by ring)) (by linarith) (by positivity)
  have hlin_bd : ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖ ≤ C_lin / (K : ℝ) :=
    dual_probe_norm_le (networkFiniteObj fTilde (ADMM.ergodicAvg x K) -
      networkFiniteObj fTilde xStar + ⟪lamStar, ADMM.ergodicAvg x K - ADMM.ergodicAvg y K⟫_ℝ)
      (by positivity) hK_pos (mu 0) muStar _
      (fun mu' ↦ by have hg := hgap_all lamStar mu' hK; rw [dcLyapunov_def] at hg
                    exact (by linarith : _ ≤ _).trans_eq (by ring)) (by linarith) (by positivity)
  have hobj_up : networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar ≤
      C_obj / (K : ℝ) := by
    have hgap0 := hgap_all 0 0 hK; simp only [inner_zero_left, add_zero] at hgap0
    exact hgap0.trans (div_le_div_of_nonneg_right (le_max_left _ _) hK_pos.le)
  have hobj_abs : |networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar| ≤
      C_obj / (K : ℝ) := by
    have hlam_cs := (real_inner_le_norm lamStar (ADMM.ergodicAvg x K - ADMM.ergodicAvg y K)).trans
      (mul_le_mul_of_nonneg_left hcons_bd (norm_nonneg _))
    have hmu_cs := (real_inner_le_norm muStar _).trans
      (mul_le_mul_of_nonneg_left hlin_bd (norm_nonneg _))
    have halg : C_low / (K : ℝ) = ‖lamStar‖ * (C_cons / (K : ℝ)) +
        ‖muStar‖ * (C_lin / (K : ℝ)) + ‖lamStar‖ * S_err / (K : ℝ) := by dsimp [C_low]; ring
    exact abs_le.mpr ⟨by linarith [div_le_div_of_nonneg_right (le_max_right C_up C_low) hK_pos.le],
      hobj_up⟩
  have hagent_bd : ∀ i j : V,
      ‖(ADMM.ergodicAvg x K) i - (ADMM.ergodicAvg x K) j‖ ≤ C_agent / (K : ℝ) := by
    intro i j
    have hxy_i : ∀ q : V, ‖(ADMM.ergodicAvg x K) q - (ADMM.ergodicAvg y K) q‖ ≤ C_cons / (K : ℝ) :=
      fun q ↦ by simpa [PiLp.sub_apply] using (norm_agent_le_network (ADMM.ergodicAvg x K -
        ADMM.ergodicAvg y K) q).trans hcons_bd
    have hy_ij : ‖(ADMM.ergodicAvg y K) i - (ADMM.ergodicAvg y K) j‖ ≤ S / (K : ℝ) := by
      rw [show (ADMM.ergodicAvg y K) i - (ADMM.ergodicAvg y K) j =
          (K : ℝ)⁻¹ • ∑ s ∈ range K, (y (s + 1) i - y (s + 1) j) by
        simp [ADMM.ergodicAvg_def, PiLp.smul_apply, sum_sub_distrib, smul_sub],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hK_pos.le
      exact (sum_le_sum fun s _ ↦
          ((isEpsConsensusOutput_def _ _ _ _ _).mp (hrun.y_update s)).1 i j).trans
        (hsum_shift.sum_le_tsum (range K) fun s _ ↦ (hrun.eps_pos (s + 1)).le)
    have htri := (norm_sub_le_norm_sub_add_norm_sub ((ADMM.ergodicAvg x K) i)
      ((ADMM.ergodicAvg y K) i) ((ADMM.ergodicAvg x K) j)).trans (add_le_add le_rfl
      (norm_sub_le_norm_sub_add_norm_sub ((ADMM.ergodicAvg y K) i) ((ADMM.ergodicAvg y K) j) _))
    rw [norm_sub_rev ((ADMM.ergodicAvg y K) j)] at htri
    linarith [hxy_i i, hxy_i j,
      show C_agent / (K : ℝ) = 2 * (C_cons / (K : ℝ)) + S / (K : ℝ) by dsimp [C_agent]; ring]
  exact ⟨⟨hobj_up, hobj_abs⟩, hcons_bd, hlin_bd, hagent_bd⟩

/-- **Theorem 4**, general `(p, m, r)` form under summable tolerances
(`Summable (fun k ↦ (k + 1) * ε (k + 1))`), with zero extra boundedness hypothesis. -/
theorem thm_order1_div_k_of_summable
    (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    ∃ C_obj ≥ 0, ∃ C_cons ≥ 0, ∃ C_lin ≥ 0, ∃ C_agent ≥ 0, ∀ {K : ℕ}, 0 < K →
      (networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar ≤
          C_obj / (K : ℝ) ∧
        |networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar| ≤
          C_obj / (K : ℝ)) ∧
        ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖ ≤ C_cons / (K : ℝ) ∧
        ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖ ≤ C_lin / (K : ℝ) ∧
        ∀ i j : V, ‖(ADMM.ergodicAvg x K) i - (ADMM.ergodicAvg x K) j‖ ≤ C_agent / (K : ℝ) := by
  have hsum₁ := summable_of_pos_mul hrun.eps_pos hsum₂
  obtain ⟨_, hx_bd⟩ := norm_x_bounded_of_summable hprob hsad hrun hsum₁
  exact thm_order1_div_k_of_bounded_x hprob hsad hrun hx_bd hsum₁ hsum₂

/-- Asymptotic convergence of `networkFiniteObj fTilde (ergodicAvg x K)` to
`networkFiniteObj fTilde xStar`. -/
theorem tendsto_ergodicAvg_obj (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    Tendsto (fun K ↦ networkFiniteObj fTilde (ADMM.ergodicAvg x K)) atTop
      (𝓝 (networkFiniteObj fTilde xStar)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrate⟩ := thm_order1_div_k_of_summable hprob hsad hrun hsum₂
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [Real.norm_eq_abs]
  exact tendsto_const_div_natCast_zero (fun _ ↦ abs_nonneg _) fun K hK ↦ (hrate hK).1.2

/-- Asymptotic convergence of `‖ergodicAvg x K - ergodicAvg y K‖` to `0`. -/
theorem tendsto_ergodicAvg_cons (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    Tendsto (fun K ↦ ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrate⟩ := thm_order1_div_k_of_summable hprob hsad hrun hsum₂
  exact tendsto_const_div_natCast_zero (fun _ ↦ norm_nonneg _) fun K hK ↦ (hrate hK).2.1

/-- Asymptotic convergence of `‖blockDiag A (ergodicAvg x K) - toNetwork b‖` to `0`. -/
theorem tendsto_ergodicAvg_lin (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) :
    Tendsto (fun K ↦ ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrate⟩ := thm_order1_div_k_of_summable hprob hsad hrun hsum₂
  exact tendsto_const_div_natCast_zero (fun _ ↦ norm_nonneg _) fun K hK ↦ (hrate hK).2.2.1

/-- Asymptotic pairwise agent consensus of `ADMM.ergodicAvg x K`
(`Arxiv_after_final_submission.tex:1004`). -/
theorem tendsto_ergodicAvg_agent_consensus
    (hsum₂ : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1))) (i j : V) :
    Tendsto (fun K ↦ ‖(ADMM.ergodicAvg x K) i - (ADMM.ergodicAvg x K) j‖) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hrate⟩ := thm_order1_div_k_of_summable hprob hsad hrun hsum₂
  exact tendsto_const_div_natCast_zero (fun _ ↦ norm_nonneg _) fun K hK ↦ (hrate hK).2.2.2 i j

end ErgodicMain

/-- **Theorem 4 (`\label{thm:order1/k}`, `Arxiv_after_final_submission.tex:990-1007`)**, exact
power-law specialization `ε k = (k + 1 : ℝ) ^ (-(2 + q))` with `q > 0` for arbitrary `(p, m, r)`. -/
theorem thm_order1_div_k {V : Type*} [Fintype V] [Nonempty V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ q : ℝ} (hq : 0 < q)
    {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ
      (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(2 + q)))) x y lam mu) :
    ∃ C_obj ≥ 0, ∃ C_cons ≥ 0, ∃ C_lin ≥ 0, ∃ C_agent ≥ 0, ∀ {K : ℕ}, 0 < K →
      (networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar ≤
          C_obj / (K : ℝ) ∧
        |networkFiniteObj fTilde (ADMM.ergodicAvg x K) - networkFiniteObj fTilde xStar| ≤
          C_obj / (K : ℝ)) ∧
        ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖ ≤ C_cons / (K : ℝ) ∧
        ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖ ≤ C_lin / (K : ℝ) ∧
        ∀ i j : V, ‖(ADMM.ergodicAvg x K) i - (ADMM.ergodicAvg x K) j‖ ≤ C_agent / (K : ℝ) :=
  thm_order1_div_k_of_summable hprob hsad hrun (summable_succ_mul_rpow hq)

end ErgodicRate

/-! ### 4. Nontrivial constrained 2-agent execution witness -/

section ExecutionWitness

private def wVec1 (c : ℝ) : AgentSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ c
private lemma wVec1_apply (c : ℝ) (j : Fin 1) : (wVec1 c) j = c := rfl
private lemma wVec1_of_agent (v : AgentSpace 1) : wVec1 (v 0) = v := by
  ext j; rw [Fin.eq_zero j]; rfl
private lemma wInner_vec1 (a b : ℝ) : ⟪wVec1 a, wVec1 b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]; simp [wVec1_apply, mul_comm]
private lemma wNorm_sq_vec1 (c : ℝ) : ‖wVec1 c‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [wVec1_apply]
private lemma wNorm_sub_vec1 (z : AgentSpace 1) (c : ℝ) : ‖z - wVec1 c‖ ^ 2 = (z 0 - c) ^ 2 := by
  rw [← wVec1_of_agent (z - wVec1 c), PiLp.sub_apply, wVec1_apply, wNorm_sq_vec1]
private lemma wInner_vec1_sub (c : ℝ) (z : AgentSpace 1) (d : ℝ) :
    ⟪wVec1 c, z - wVec1 d⟫_ℝ = c * (z 0 - d) := by
  rw [← wVec1_of_agent (z - wVec1 d), PiLp.sub_apply, wVec1_apply, wInner_vec1]
private def wNet2 (a b : ℝ) : NetworkSpace (Fin 2) 1 := toNetwork ![wVec1 a, wVec1 b]
private lemma wNet2_zero (a b : ℝ) : (wNet2 a b) 0 = wVec1 a := by rw [wNet2, toNetwork_apply]; rfl
private lemma wNet2_one (a b : ℝ) : (wNet2 a b) 1 = wVec1 b := by rw [wNet2, toNetwork_apply]; rfl
private def wBox (a b : ℝ) : Set (AgentSpace 1) := {z | z 0 ∈ Set.Icc a b}

private lemma exactYOpt_isEpsConsensusOutput {V : Type*} [Fintype V] {d : ℕ} {γ e : ℝ}
    (he : 0 ≤ e) (xNext lamk : NetworkSpace V d) :
    IsEpsConsensusOutput γ e xNext lamk (exactYOpt γ xNext lamk) :=
  (isEpsConsensusOutput_def _ _ _ _ _).mpr ⟨fun _ _ ↦ by simpa [exactYOpt_apply] using he,
    fun _ ↦ by simpa [exactYOpt_def] using he⟩

private lemma wStandingConvexProblem_quadBox {a b : ℝ} (hab : a ≤ b) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (c₁ : Fin 2 → ℝ) (c₀ : ℝ) :
    StandingConvexProblem (fun (i : Fin 2) (z : AgentSpace 1) ↦ c₂ * (z 0) ^ 2 + c₁ i * (z 0) + c₀)
      (fun _ : Fin 2 ↦ wBox a b) := by
  refine ⟨fun _ ↦ ⟨wVec1 a, ⟨le_rfl, hab⟩⟩,
    fun _ ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0),
    fun _ ↦ Metric.isBounded_iff.mpr ⟨b - a, fun _ hx _ hy ↦ by
      rw [dist_eq_norm, ← wVec1_of_agent (_ - _), PiLp.sub_apply, ← Real.sqrt_sq (norm_nonneg _),
        wNorm_sq_vec1, Real.sqrt_sq_eq_abs, abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩,
    fun _ _ hx _ hy _ _ hu hv huv ↦ convex_Icc a b hx hy hu hv huv,
    fun i ↦ ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg hc₂ (mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x 0 - y 0))),
    show u * (c₂ * (x 0) ^ 2 + c₁ i * (x 0) + c₀) + v * (c₂ * (y 0) ^ 2 + c₁ i * (y 0) + c₀) -
      (c₂ * (u * x 0 + v * y 0) ^ 2 + c₁ i * (u * x 0 + v * y 0) + c₀) =
      c₂ * (u * v * (x 0 - y 0) ^ 2) by rw [show u = 1 - v by linarith]; ring]

private lemma wIsDcXUpdate_quadBoxId {a b : ℝ} (hab : a ≤ b) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (c₁ c₀ b₀ γ y lam mu : ℝ) (hγ : 0 < γ) :
    let u₀ := (γ * y + γ * b₀ - lam - mu - c₁) / (2 * c₂ + 2 * γ)
    IsDcXUpdate (m := 0) (fun z : AgentSpace 1 ↦ c₂ * (z 0) ^ 2 + c₁ * (z 0) + c₀)
      (wBox a b) (ContinuousLinearMap.id ℝ (AgentSpace 1)) (wVec1 b₀) γ
      (wVec1 y) (wVec1 lam) (wVec1 mu) (wVec1 (max a (min b u₀))) := by
  dsimp only; set u₀ := (γ * y + γ * b₀ - lam - mu - c₁) / (2 * c₂ + 2 * γ); set m :=
    max a (min b u₀)
  rw [isDcXUpdate_def, mem_agentConstraintSet_iff, splitHead_zero_eq_id]
  refine ⟨⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    by rw [Subsingleton.elim (splitTail 1 0 _) (0 : AgentSpace 0)]; exact zero_mem_nonnegOrthant 0⟩,
    fun z hz ↦ ?_⟩
  rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hz
  have hclamp : 0 ≤ (m - u₀) * (z 0 - m) := by
    rcases le_total b u₀ with hbu | hub
    · rw [show m = b by simp [m, min_eq_left hbu, max_eq_right hab]]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbu) (sub_nonpos.mpr hz.1.2)
    · rcases le_total u₀ a with hua | hau
      · rw [show m = a by simp [m, min_eq_right hub, max_eq_left hua]]
        exact mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr hz.1.1)
      · rw [show m = u₀ by simp [m, min_eq_right hub, max_eq_right hau], sub_self, zero_mul]
  simp only [splitHead_zero_eq_id, ContinuousLinearMap.id_apply]
  rw [wNorm_sub_vec1, wNorm_sub_vec1, wNorm_sub_vec1, wNorm_sub_vec1,
    wInner_vec1_sub, wInner_vec1_sub, wInner_vec1_sub, wInner_vec1_sub, wVec1_apply]
  have hden : 2 * c₂ + 2 * γ ≠ 0 := by linarith
  have hdiff : (c₂ * (z 0) ^ 2 + c₁ * (z 0) + c₀ + lam * (z 0 - y) + (γ / 2) * (z 0 - y) ^ 2 +
        mu * (z 0 - b₀) + (γ / 2) * (z 0 - b₀) ^ 2) -
      (c₂ * m ^ 2 + c₁ * m + c₀ + lam * (m - y) + (γ / 2) * (m - y) ^ 2 +
        mu * (m - b₀) + (γ / 2) * (m - b₀) ^ 2) =
      (c₂ + γ) * (z 0 - m) ^ 2 + (2 * c₂ + 2 * γ) * ((m - u₀) * (z 0 - m)) := by
    dsimp only [u₀]; field_simp [hden]; ring
  nlinarith [mul_nonneg (by linarith : 0 ≤ c₂ + γ) (sq_nonneg (z 0 - m)),
    mul_nonneg (by linarith : 0 ≤ 2 * c₂ + 2 * γ) hclamp]

private lemma quad_subgrad_le (c₂ c₁ c₀ x₀ g t : ℝ) (hc₂ : 0 ≤ c₂) (hg : g = 2 * c₂ * x₀ + c₁) :
    (c₂ * x₀ ^ 2 + c₁ * x₀ + c₀) + g * (t - x₀) ≤ c₂ * t ^ 2 + c₁ * t + c₀ := by
  subst hg; nlinarith [mul_nonneg hc₂ (sq_nonneg (t - x₀))]

private noncomputable def wQuadBoxStepX (a b c₂ : ℝ) (c₁ : Fin 2 → ℝ) (b₀ γ : ℝ)
    (yk lamk muk : NetworkSpace (Fin 2) 1) : NetworkSpace (Fin 2) 1 :=
  wNet2 (max a (min b ((γ * yk 0 0 + γ * b₀ - lamk 0 0 - muk 0 0 - c₁ 0) / (2 * c₂ + 2 * γ))))
    (max a (min b ((γ * yk 1 0 + γ * b₀ - lamk 1 0 - muk 1 0 - c₁ 1) / (2 * c₂ + 2 * γ))))

/-- Nontrivial constrained 2-agent execution witness (`V = Fin 2`, `p = 1`, `m = 0`, `r = 1`,
`A_0 = A_1 = id ≠ 0`, `b_0 = b_1 = 1/2 ≠ 0`, `fTilde 0 ≠ fTilde 1`, `lam 0 = 0`, `y 0 ≠ xStar`,
`x 1 ≠ xStar`, `ε k = (k + 1) ^ (-(5 / 2 : ℝ))`), verifying `StandingConvexProblem`,
`IsDcSaddlePoint`, `IsDcDistAdmmRun`, and the full convergence conclusions of `thm_convergence` and
`thm_order1_div_k`. -/
theorem sublinear_execution_witness :
    ∃ (fTilde : Fin 2 → AgentSpace 1 → ℝ) (X : Fin 2 → Set (AgentSpace 1))
      (A : Fin 2 → (AgentSpace (1 + 0) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1)
      (γ q : ℝ) (x y lam mu : ℕ → NetworkSpace (Fin 2) 1)
      (xStar yStar lamStar muStar : NetworkSpace (Fin 2) 1),
      0 < q ∧ fTilde 0 ≠ fTilde 1 ∧ (∀ i : Fin 2, A i ≠ 0) ∧ (∀ i : Fin 2, b i ≠ 0) ∧
      lam 0 = 0 ∧ y 0 ≠ xStar ∧ x 1 ≠ xStar ∧ StandingConvexProblem fTilde X ∧
      IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar ∧
      IsDcDistAdmmRun fTilde X A b γ (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(2 + q)))) x y lam mu ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 yStar) ∧
      Tendsto (fun K ↦ networkFiniteObj (m := 0) fTilde (ADMM.ergodicAvg x K)) atTop
        (𝓝 (networkFiniteObj (m := 0) fTilde xStar)) ∧
      Tendsto (fun K ↦ ‖ADMM.ergodicAvg x K - ADMM.ergodicAvg y K‖) atTop (𝓝 0) ∧
      Tendsto (fun K ↦ ‖blockDiag A (ADMM.ergodicAvg x K) - toNetwork b‖) atTop (𝓝 0) := by
  let fTilde : Fin 2 → AgentSpace 1 → ℝ := fun i z ↦ 1 * (z 0) ^ 2 + ![-2, 2] i * (z 0) + 1
  let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ wBox (-1) 1
  let A : Fin 2 → (AgentSpace (1 + 0) →L[ℝ] AgentSpace 1) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (AgentSpace 1)
  let b : Fin 2 → AgentSpace 1 := fun _ ↦ wVec1 (1 / 2)
  let stateStep : NetworkSpace (Fin 2) 1 × NetworkSpace (Fin 2) 1 × NetworkSpace (Fin 2) 1 →
      NetworkSpace (Fin 2) 1 × NetworkSpace (Fin 2) 1 × NetworkSpace (Fin 2) 1 := fun st ↦
    let xNext := wQuadBoxStepX (-1) 1 1 ![-2, 2] (1 / 2) 1 st.1 st.2.1 st.2.2
    let yNext := exactYOpt 1 xNext st.2.1
    (yNext, dcDualUpdate 1 xNext yNext st.2.1, dcMuUpdateNet 1 A b xNext st.2.2)
  let traj := fun k ↦ stateStep^[k] (wNet2 0 0, 0, wNet2 0 0)
  let y := fun k ↦ (traj k).1; let lam := fun k ↦ (traj k).2.1; let mu := fun k ↦ (traj k).2.2
  let x : ℕ → NetworkSpace (Fin 2) 1
    | 0 => wNet2 0 0 | k + 1 => wQuadBoxStepX (-1) 1 1 ![-2, 2] (1 / 2) 1 (y k) (lam k) (mu k)
  let xStar := wNet2 (1 / 2) (1 / 2); let yStar := wNet2 (1 / 2) (1 / 2)
  let lamStar := wNet2 2 (-2); let muStar := wNet2 (-1) (-1)
  have hf_ne : fTilde 0 ≠ fTilde 1 := fun h ↦ by
    have := congrArg (fun g : AgentSpace 1 → ℝ ↦ g (wVec1 1)) h
    norm_num [fTilde, wVec1_apply] at this
  have hA_ne : ∀ i : Fin 2, A i ≠ 0 := fun i h ↦ by
    have := congrArg (fun L : AgentSpace 1 →L[ℝ] AgentSpace 1 ↦ L (wVec1 1) 0) h
    norm_num [A, wVec1_apply] at this
  have hb_ne : ∀ i : Fin 2, b i ≠ 0 := fun i h ↦ by
    have := congrArg (fun v : AgentSpace 1 ↦ v 0) h; norm_num [b, wVec1_apply] at this
  have hy0_ne : y 0 ≠ xStar := fun h ↦ by
    have := congrArg (fun v : NetworkSpace (Fin 2) 1 ↦ v 0 0) h
    norm_num [y, traj, wNet2_zero, wVec1_apply, xStar] at this
  have hx1_ne : x 1 ≠ xStar := fun h ↦ by
    have := congrArg (fun v : NetworkSpace (Fin 2) 1 ↦ v 0 0) h
    norm_num [x, wQuadBoxStepX, y, lam, mu, traj, wNet2_zero, wVec1_apply, xStar] at this
  have hprob := wStandingConvexProblem_quadBox (a := -1) (b := 1) (by norm_num) (c₂ :=
    1) (by norm_num)
    ![-2, 2] 1
  have hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar := by
    refine isDcSaddlePoint_of_kkt rfl ?_ ?_ fun i ↦ ?_
    · ext i j; rw [Fin.eq_zero j]; revert i; exact Fin.forall_fin_two.mpr
        ⟨by simp [blockDiag_apply, A, xStar, wNet2_zero, b, toNetwork_apply],
         by simp [blockDiag_apply, A, xStar, wNet2_one, b, toNetwork_apply]⟩
    · refine mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
        ⟨by rw [mem_epsConsensusSet_iff]; intro i j; revert i j
            simp [Fin.forall_fin_two, yStar, wNet2_zero, wNet2_one],
         by ext j; rw [Fin.eq_zero j]
            simp [Fin.sum_univ_two, lamStar, wNet2_zero, wNet2_one, wVec1_apply]⟩
    have hxStar_at : ∀ j : Fin 2, xStar j = wVec1 (1 / 2) :=
      Fin.forall_fin_two.mpr ⟨wNet2_zero _ _, wNet2_one _ _⟩
    have hx_mem : xStar i ∈ agentConstraintSet (X i) 0 := by
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id, hxStar_at i]
      exact ⟨⟨by norm_num [wVec1_apply], by norm_num [wVec1_apply]⟩,
        by rw [Subsingleton.elim (splitTail 1 0 _)
          (0 : AgentSpace 0)]; exact zero_mem_nonnegOrthant 0⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr hx_mem, fun z ↦ ?_⟩
    rw [agentExtendedObj_of_mem hx_mem]
    by_cases hz : z ∈ agentConstraintSet (X i) 0
    · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
      change _ + ⟪z - xStar i, -(lamStar i + (A i).adjoint (muStar i))⟫_ℝ ≤ _
      have hadj : (A i).adjoint (muStar i) = muStar i := by
        dsimp only [A]; rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      rw [hadj, hxStar_at i, ← wVec1_of_agent (z - wVec1 (1 / 2)), PiLp.sub_apply, wVec1_apply]
      simp only [splitHead_zero_eq_id]; clear hx_mem hz hadj
      revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [show -(lamStar 0 + muStar 0) = wVec1 (-1) by
            ext j; rw [Fin.eq_zero j]; norm_num [lamStar, muStar, wNet2_zero, wVec1_apply],
          real_inner_comm, wInner_vec1]
        simpa [fTilde, wVec1_apply] using quad_subgrad_le 1 (-2) 1 (1 / 2) (-1) (z 0)
          (by norm_num) (by norm_num)
      · rw [show -(lamStar 1 + muStar 1) = wVec1 3 by
            ext j; rw [Fin.eq_zero j]; norm_num [lamStar, muStar, wNet2_one, wVec1_apply],
          real_inner_comm, wInner_vec1]
        simpa [fTilde, wVec1_apply] using quad_subgrad_le 1 2 1 (1 / 2) 3 (z 0)
          (by norm_num) (by norm_num)
    · rw [agentExtendedObj_of_notMem hz]; exact le_top
  have hy_eq (k : ℕ) : y (k + 1) = exactYOpt 1 (x (k + 1)) (lam k) := by
    dsimp only [y, traj]; rw [Function.iterate_succ_apply']
  have hrun : IsDcDistAdmmRun fTilde X A b 1
      (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(2 + (1 / 2 : ℝ))))) x y lam mu := by
    refine ⟨one_pos, fun k ↦ Real.rpow_pos_of_pos (by positivity) _, rfl, fun k i ↦ ?_,
      fun k ↦ hy_eq k ▸ exactYOpt_isEpsConsensusOutput (Real.rpow_nonneg (by positivity) _) _ _,
      fun k ↦ by rw [hy_eq k]; dsimp only [lam, traj]; rw [Function.iterate_succ_apply'],
      fun k ↦ by dsimp only [mu, traj]; rw [Function.iterate_succ_apply']⟩
    revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa only [x, wQuadBoxStepX, wNet2_zero, wVec1_of_agent, fTilde, X, A, b,
        Matrix.cons_val_zero] using wIsDcXUpdate_quadBoxId (a := -1) (b := 1) (by norm_num)
          (by norm_num) (-2) 1 (1 / 2) 1 (y k 0 0) (lam k 0 0) (mu k 0 0) one_pos
    · simpa only [x, wQuadBoxStepX, wNet2_one, wVec1_of_agent, fTilde, X, A, b,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using wIsDcXUpdate_quadBoxId (a := -1)
          (b := 1) (by norm_num) (by norm_num) 2 1 (1 / 2) 1 (y k 1 0) (lam k 1 0) (mu k 1 0)
          one_pos
  have hsum₂ := summable_succ_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
  have hanti : Antitone (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(2 + (1 / 2 : ℝ))))) := fun m n hmn ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  obtain ⟨xInf, _, _, _, _, _, _, hxyInf, hAxInf, hx_conv, hy_conv, _, _⟩ :=
    thm_convergence (m := 0) hprob hsad hrun hanti hsum₂
  have hxInf_eq : xInf = xStar := by
    ext i j; rw [Fin.eq_zero j]
    have hAi := congrArg (fun z : NetworkSpace (Fin 2) 1 ↦ z i 0) hAxInf
    have hxStar_i : xStar i 0 = 1 / 2 := by
      revert i; exact Fin.forall_fin_two.mpr
        ⟨by simp [xStar, wNet2_zero, wVec1_apply], by simp [xStar, wNet2_one, wVec1_apply]⟩
    simpa [blockDiag_apply, A, toNetwork_apply, b, wVec1_apply, hxStar_i] using hAi
  rw [hxInf_eq] at hx_conv; rw [← hxyInf, hxInf_eq] at hy_conv
  exact ⟨fTilde, X, A, b, 1, 1 / 2, x, y, lam, mu, xStar, yStar, lamStar, muStar,
    by norm_num, hf_ne, hA_ne, hb_ne, rfl, hy0_ne, hx1_ne, hprob, hsad, hrun,
    hx_conv, hy_conv, tendsto_ergodicAvg_obj (m := 0) hprob hsad hrun hsum₂,
    tendsto_ergodicAvg_cons (m := 0) hprob hsad hrun hsum₂,
    tendsto_ergodicAvg_lin (m := 0) hprob hsad hrun hsum₂⟩

private lemma wIsDcXUpdate_slackZero (b₀ : ℝ) (y l : AgentSpace (1 + 1)) (m : AgentSpace 1) :
    let s₀ := max 0 ((y 1 - l 1 - m 0 + b₀) / 2)
    IsDcXUpdate (m := 1) (fun _ : AgentSpace 1 ↦ (0 : ℝ)) {(0 : AgentSpace 1)}
      (splitTail 1 1) (wVec1 b₀) 1 y l m (joinVec 0 (wVec1 s₀)) := by
  dsimp only; set u₀ := (y 1 - l 1 - m 0 + b₀) / 2; set s₀ := max 0 u₀
  rw [isDcXUpdate_def, joinVec_mem_agentConstraintSet_iff]
  refine ⟨⟨rfl, mem_nonnegOrthant_iff.mpr fun _ ↦ le_max_left 0 u₀⟩, fun z hz ↦ ?_⟩
  rw [mem_agentConstraintSet_iff, Set.mem_singleton_iff] at hz
  have hfn : Fin.natAdd 1 0 = (1 : Fin (1 + 1)) := by decide
  have hfc : Fin.castAdd 1 0 = (0 : Fin (1 + 1)) := by decide
  set xN := joinVec (0 : AgentSpace 1) (wVec1 s₀)
  have hx0 : xN 0 = 0 := by rw [← hfc, ← splitHead_apply, splitHead_joinVec]; rfl
  have hx1 : xN 1 = s₀ := by rw [← hfn, ← splitTail_apply, splitTail_joinVec, wVec1_apply]
  have hz0 : z 0 = 0 := by rw [← hfc, ← splitHead_apply, hz.1]; rfl
  have htx : (splitTail 1 1 xN) 0 = s₀ := by rw [splitTail_joinVec, wVec1_apply]
  have htz : (splitTail 1 1 z) 0 = z 1 := by rw [splitTail_apply, hfn]
  have hclamp : 0 ≤ (s₀ - u₀) * (z 1 - s₀) := by
    rcases le_total u₀ 0 with hu | hu
    · rw [show s₀ = 0 by simp [s₀, hu], sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hu) (htz ▸ mem_nonnegOrthant_iff.mp hz.2 0)
    · rw [show s₀ = u₀ by simp [s₀, hu], sub_self, zero_mul]
  simp only [zero_add, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, wVec1_apply, hx0, hx1, hz0, htx,
    htz, RCLike.inner_apply, conj_trivial, mul_comm]
  nlinarith [sq_nonneg (z 1 - s₀), show (s₀ - y 1) * l 1 + (1 / 2) * (s₀ - y 1) ^ 2 +
    (s₀ - b₀) * m 0 + (1 / 2) * (s₀ - b₀) ^ 2 - ((z 1 - y 1) * l 1 + (1 / 2) * (z 1 - y 1) ^ 2 +
    (z 1 - b₀) * m 0 + (1 / 2) * (z 1 - b₀) ^ 2) =
    -((z 1 - s₀) ^ 2 + 2 * ((s₀ - u₀) * (z 1 - s₀))) by dsimp only [u₀]; ring]

/-- Counterexample (`V = Fin 2`, `p = 1`, `m = 1`, `r = 1`) showing that for `m > 0`, all standing
assumptions hold while `‖x 1 0‖ = 500 > 0 = maxConstraintNormBound X = maxConstraintDiam X`. -/
theorem sublinear_slack_norm_counterexample :
    ∃ (fTilde : Fin 2 → AgentSpace 1 → ℝ) (X : Fin 2 → Set (AgentSpace 1))
      (A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1) (γ : ℝ)
      (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace (Fin 2) (1 + 1)) (mu : ℕ → NetworkSpace (Fin 2) 1)
      (xStar yStar lamStar : NetworkSpace (Fin 2) (1 + 1)) (muStar : NetworkSpace (Fin 2) 1),
      StandingConvexProblem fTilde X ∧ IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar ∧
      IsDcDistAdmmRun fTilde X A b γ ε x y lam mu ∧ Antitone ε ∧
      Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ε (k + 1)) ∧ maxConstraintDiam X = 0 ∧
      maxConstraintNormBound X = 0 ∧ maxConstraintNormBound X < ‖x 1 0‖ ∧ ‖x 1 0‖ = 500 := by
  let fTilde : Fin 2 → AgentSpace 1 → ℝ := fun _ _ ↦ 0
  let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ {0}
  let A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1) := fun _ ↦ splitTail 1 1
  let b : Fin 2 → _ := fun _ ↦ wVec1 1000; let ε : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ (-(5 / 2 : ℝ))
  let step := fun (st : NetworkSpace (Fin 2) 2 × NetworkSpace (Fin 2) 2 ×
      NetworkSpace (Fin 2) 2 × NetworkSpace (Fin 2) 1) ↦
    let xN : NetworkSpace (Fin 2) 2 := toNetwork fun i ↦
      joinVec 0 (wVec1 (max 0 ((st.2.1 i 1 - st.2.2.1 i 1 - st.2.2.2 i 0 + 1000) / 2)))
    (xN, exactYOpt 1 xN st.2.2.1, dcDualUpdate 1 xN (exactYOpt 1 xN st.2.2.1) st.2.2.1,
      dcMuUpdateNet (p := 1) (m := 1) 1 A b xN st.2.2.2)
  let traj := fun k ↦ step^[k] (0, 0, 0, 0); let x := fun k ↦ (traj k).1
  let y := fun k ↦ (traj k).2.1; let lam := fun k ↦ (traj k).2.2.1; let mu := fun k ↦ (traj k).2.2.2
  let xStar : NetworkSpace (Fin 2) 2 := replicateVec (Fin 2) (joinVec 0 (wVec1 1000))
  have hsad : IsDcSaddlePoint fTilde X A b xStar xStar 0 0 := by
    refine isDcSaddlePoint_of_kkt rfl
      (by ext i j; dsimp only [A, xStar, b]; rw [blockDiag_apply, toNetwork_apply,
        replicateVec_apply, splitTail_joinVec])
      (mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
        ⟨replicateVec_mem_epsConsensusSet le_rfl _, by simp⟩) fun i ↦ ?_
    have hmem : xStar i ∈ agentConstraintSet (X i) 1 := by
      dsimp only [xStar, X]; rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff]
      exact ⟨rfl, mem_nonnegOrthant_iff.mpr fun _ ↦ by norm_num [wVec1_apply]⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr hmem, fun z ↦ ?_⟩
    rw [agentExtendedObj_of_mem hmem]
    by_cases hz : z ∈ agentConstraintSet (X i) 1 <;>
      simp [agentExtendedObj_of_mem, agentExtendedObj_of_notMem, hz, fTilde]
  have hstep (k : ℕ) : traj (k + 1) = step (traj k) := Function.iterate_succ_apply' step k _
  have hx1_sq : ‖x 1 0‖ ^ 2 = 500 ^ 2 := by
    rw [show x 1 0 = joinVec 0 (wVec1 500) by simp [x, traj, step, toNetwork_apply]; norm_num,
      norm_sq_joinVec, norm_zero, zero_pow two_ne_zero, zero_add, wNorm_sq_vec1]
  have hnorm_bd : maxConstraintNormBound X = 0 := le_antisymm (maxConstraintNormBound_le le_rfl
    (fun _ ↦ ⟨0, rfl⟩) fun _ _ hx ↦ hx ▸ norm_zero.le) (maxConstraintNormBound_nonneg
    (fun _ ↦ ⟨0, rfl⟩) fun _ ↦ Bornology.isBounded_singleton)
  refine ⟨fTilde, X, A, b, 1, ε, x, y, lam, mu, xStar, xStar, 0, 0,
    ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ isClosed_singleton, fun _ ↦ Bornology.isBounded_singleton,
      fun _ ↦ convex_singleton 0, fun _ ↦ convexOn_const 0 convex_univ⟩, hsad,
    ⟨one_pos, fun k ↦ Real.rpow_pos_of_pos (by positivity) _, rfl, fun k i ↦ by
        simpa [x, y, lam, mu, traj, step, Function.iterate_succ_apply', fTilde, X, A, b] using
          wIsDcXUpdate_slackZero 1000 (y k i) (lam k i) (mu k i),
      fun k ↦ (show y (k + 1) =
        exactYOpt 1 (x (k + 1)) (lam k) by dsimp [x, y, lam, mu]; rw [hstep k]) ▸
        exactYOpt_isEpsConsensusOutput (Real.rpow_nonneg (by positivity) _) _ _,
      fun k ↦ by dsimp only [x, y, lam, mu]; rw [hstep k],
      fun k ↦ by dsimp only [x, y, lam, mu]; rw [hstep k]⟩,
    fun m n hmn ↦ Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num),
    by simpa [ε, show -(5 / 2 : ℝ) = -(2 + (1 / 2 : ℝ)) by norm_num] using
      (summable_succ_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)),
    le_antisymm (maxConstraintDiam_le le_rfl fun _ _ hx _ hy ↦ by rw [hx, hy, sub_self, norm_zero])
      (maxConstraintDiam_nonneg X), hnorm_bd,
    by nlinarith [norm_nonneg (x 1 0), hnorm_bd], by nlinarith [norm_nonneg (x 1 0)]⟩

end ExecutionWitness

end Papers.arxiv_2003_13742
