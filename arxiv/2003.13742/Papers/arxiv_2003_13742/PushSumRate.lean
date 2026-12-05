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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2003_13742.FirstOrderOptimality

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dual Iterate Bound and Push-Sum Convergence Rate (v7 Lemmas 2–3)

This module formalizes Lemmas 2 and 3 of Vivek Khatana and Murti V. Salapaka,
*"DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs"*,
`arXiv:2003.13742v7` (IEEE Transactions on Automatic Control, 2022; DOI
`10.1109/TAC.2022.3221856`), under standard Lean axioms:

1. **Section 1 — Linear dual-variable growth bound (Lemma 2)**:
   - `Papers.arxiv_2003_13742.norm_sub_replicateVec_networkMeanVec_le`,
     `Papers.arxiv_2003_13742.lam_succ_eq_proj`,
     `Papers.arxiv_2003_13742.lem_ylambdabound_of_bounded_x`,
     `Papers.arxiv_2003_13742.lem_ylambdabound`,
     `Papers.arxiv_2003_13742.lem_ylambdabound_eq_only`,
     `Papers.arxiv_2003_13742.lem_ylambdabound_of_antitone_eq_only`:
     orthogonal-projection proof avoiding matrix `z`-transforms (arbitrary `(p, m, r)` under
     Assumptions 2–4 + `Summable ε`, plus equality-only `m = 0` forms).
2. **Section 2 — Geometric push-sum convergence rate and communication complexity (Lemma 3)**:
   - `Papers.arxiv_2003_13742.exists_pushSumW_geom_bound`,
     `Papers.arxiv_2003_13742.pushSumW_geom_bound_of_entry_lb`:
     elementary Dobrushin oscillation contraction for column-stochastic primitive push-sum.
   - `Papers.arxiv_2003_13742.lem_cons_comm_of_rate`,
     `Papers.arxiv_2003_13742.lem_cons_comm_of_sum_rate`,
     `Papers.arxiv_2003_13742.lem_cons_comm`,
     `Papers.arxiv_2003_13742.lem_cons_comm_diam_eq_only`,
     `Papers.arxiv_2003_13742.lem_cons_comm_eq_only`:
     explicit `Nat.ceil` iteration complexity bounds for `y^{k+1}` consensus updates.
3. **Section 3 — Case-1 counterexamples (`m > 0` literal formula & unguarded `(α, β)`)**:
   - `Papers.arxiv_2003_13742.lem_cons_comm_slack_m_pos_counterexample`,
     `Papers.arxiv_2003_13742.lem_cons_comm_rate_counterexample`.

## Source correspondence

- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  - Section IV (`L947-968`), Appendix F (`L1305-1370`), and Appendix G (`L1384-1398`).
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Lemma 2: linear growth bound on `λ^k` -/

section LemmaTwo

private lemma inner_sub_replicateVec_networkMeanVec {V : Type*} [Fintype V] {d : ℕ}
    (v : NetworkSpace V d) (z : AgentSpace d) :
    ⟪v - replicateVec V (networkMeanVec v), replicateVec V z⟫_ℝ = 0 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [network_inner_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [network_inner_eq_sum]
    have hterm : ∀ i : V,
        ⟪(v - replicateVec V (networkMeanVec v)) i, (replicateVec V z) i⟫_ℝ =
          ⟪v i - networkMeanVec v, z⟫_ℝ := fun i ↦ by
      simp [PiLp.sub_apply, replicateVec_apply]
    simp_rw [hterm, ← sum_inner]
    have hsum_zero : ∑ i : V, (v i - networkMeanVec v) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V), networkMeanVec_def, smul_smul,
        mul_inv_cancel₀ hcard, one_smul, sub_self]
    rw [hsum_zero, inner_zero_left]

/-- Orthogonal projection contraction onto the zero-mean subspace:
`‖v - replicateVec V (networkMeanVec v)‖ ≤ ‖v‖`. -/
theorem norm_sub_replicateVec_networkMeanVec_le {V : Type*} [Fintype V] {d : ℕ}
    (v : NetworkSpace V d) :
    ‖v - replicateVec V (networkMeanVec v)‖ ≤ ‖v‖ := by
  let vBar : NetworkSpace V d := replicateVec V (networkMeanVec v)
  have hsplit : v = (v - vBar) + vBar := by abel
  have hinner : ⟪v - vBar, vBar⟫_ℝ = 0 :=
    inner_sub_replicateVec_networkMeanVec v (networkMeanVec v)
  have hsq : ‖v - vBar‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    conv_rhs => rw [hsplit]
    rw [norm_add_sq_real, hinner, mul_zero, add_zero]
    linarith [sq_nonneg ‖vBar‖]
  nlinarith [norm_nonneg (v - vBar), norm_nonneg v]

/-- Exact zero-mean projection recurrence for the dual iterate `lam (k + 1)` along
`IsDcDistAdmmRun`. -/
theorem lam_succ_eq_proj {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) :
    lam (k + 1) =
      (lam k - replicateVec V (networkMeanVec (lam k))) +
        γ • (x (k + 1) - replicateVec V (networkMeanVec (x (k + 1)))) +
        γ • consensusError γ (x (k + 1)) (lam k) (y (k + 1)) := by
  ext i j
  rw [hrun.lam_update k, dcDualUpdate_apply]
  have hy : y (k + 1) i =
      (exactYOpt γ (x (k + 1)) (lam k)) i -
        (consensusError γ (x (k + 1)) (lam k) (y (k + 1))) i := by
    rw [consensusError_def, PiLp.sub_apply]
    abel
  have hexact : (exactYOpt γ (x (k + 1)) (lam k)) i =
      networkMeanVec (x (k + 1)) + γ⁻¹ • networkMeanVec (lam k) := by
    rw [exactYOpt_def, replicateVec_apply, networkMeanVec_def, networkMeanVec_def,
      networkMeanVec_def]
    simp_rw [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [smul_add, smul_comm]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, replicateVec_apply, smul_eq_mul]
  have hyj := congrArg (fun v : AgentSpace (p + m) ↦ v j) hy
  have hexactj := congrArg (fun v : AgentSpace (p + m) ↦ v j) hexact
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hyj hexactj
  rw [hyj, hexactj]
  have hγ : γ ≠ 0 := hrun.gamma_pos.ne'
  field_simp [hγ]
  ring

/-- **Lemma 2, general `m` form**: if the iterates `x (k + 1) i`
are uniformly bounded by `B_x` and tolerances `ε (k + 1)` are uniformly bounded by `B_ε`, then
`‖lam k‖ ≤ k * (γ * √n * (B_x + B_ε))` for all `k : ℕ`. -/
theorem lem_ylambdabound_of_bounded_x {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_x B_ε : ℝ} (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε) (k : ℕ) :
    ‖lam k‖ ≤ (k : ℝ) * (γ * Real.sqrt (Fintype.card V) * (B_x + B_ε)) := by
  set Q : ℝ := γ * Real.sqrt (Fintype.card V) * (B_x + B_ε)
  induction k with
  | zero =>
    rw [hrun.lam_init]
    simp
  | succ k ih =>
    have hx_norm : ‖x (k + 1)‖ ≤ Real.sqrt (Fintype.card V) * B_x := by
      rcases isEmpty_or_nonempty V with hE | ⟨⟨i₀⟩⟩
      · have hsq : ‖x (k + 1)‖ ^ 2 = 0 := by
          rw [network_norm_sq, Finset.univ_eq_empty, Finset.sum_empty]
        have h0 : ‖x (k + 1)‖ = 0 := sq_eq_zero_iff.mp hsq
        rw [h0, Fintype.card_eq_zero]
        simp
      · have hBx_nn : 0 ≤ B_x := (norm_nonneg (x (k + 1) i₀)).trans (hx k i₀)
        have hsq : ‖x (k + 1)‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * B_x) ^ 2 := by
          rw [network_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ i : V, ‖x (k + 1) i‖ ^ 2
              ≤ ∑ _i : V, B_x ^ 2 := Finset.sum_le_sum fun i _ ↦
                sq_le_sq' (by linarith [norm_nonneg (x (k + 1) i), hx k i]) (hx k i)
            _ = (Fintype.card V : ℝ) * B_x ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hnn : 0 ≤ Real.sqrt (Fintype.card V) * B_x :=
          mul_nonneg (Real.sqrt_nonneg _) hBx_nn
        nlinarith [norm_nonneg (x (k + 1))]
    have hproj1 : ‖lam k - replicateVec V (networkMeanVec (lam k))‖ ≤ (k : ℝ) * Q :=
      (norm_sub_replicateVec_networkMeanVec_le (lam k)).trans ih
    have hproj2 : ‖γ • (x (k + 1) - replicateVec V (networkMeanVec (x (k + 1))))‖ ≤
        γ * (Real.sqrt (Fintype.card V) * B_x) := by
      rw [norm_smul, Real.norm_of_nonneg hrun.gamma_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_replicateVec_networkMeanVec_le (x (k + 1))).trans hx_norm)
        hrun.gamma_pos.le
    have herr : ‖γ • consensusError γ (x (k + 1)) (lam k) (y (k + 1))‖ ≤
        γ * (Real.sqrt (Fintype.card V) * B_ε) := by
      rw [norm_smul, Real.norm_of_nonneg hrun.gamma_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hrun.gamma_pos.le
      exact (norm_consensusError_le (hrun.y_update k)).trans
        (mul_le_mul_of_nonneg_left (hε k) (Real.sqrt_nonneg _))
    rw [lam_succ_eq_proj hrun k]
    have htri : ‖(lam k - replicateVec V (networkMeanVec (lam k))) +
          γ • (x (k + 1) - replicateVec V (networkMeanVec (x (k + 1)))) +
          γ • consensusError γ (x (k + 1)) (lam k) (y (k + 1))‖ ≤
        ‖lam k - replicateVec V (networkMeanVec (lam k))‖ +
          ‖γ • (x (k + 1) - replicateVec V (networkMeanVec (x (k + 1))))‖ +
          ‖γ • consensusError γ (x (k + 1)) (lam k) (y (k + 1))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum : (k : ℝ) * Q + γ * (Real.sqrt (Fintype.card V) * B_x) +
          γ * (Real.sqrt (Fintype.card V) * B_ε) =
        ((k + 1 : ℕ) : ℝ) * Q := by
      push_cast
      dsimp only [Q]
      ring
    linarith

/-- **Lemma 2 (`\label{lem:ylambdabound}`, `Arxiv_after_final_submission.tex:947-952`)**,
equality-only (`m = 0`) form: under `StandingConvexProblem` and uniformly bounded tolerances
`∀ k, ε (k + 1) ≤ B_ε`, there exists `Q ≥ 0` independent of `k` such that `‖lam k‖ ≤ k * Q`
for all `k : ℕ`. -/
theorem lem_ylambdabound_eq_only {V : Type*} [Fintype V] {p r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)}
    {mu : ℕ → NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_ε : ℝ} (hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε) :
    ∃ Q ≥ 0, ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q := by
  have hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ maxConstraintNormBound X := fun k i ↦ by
    have hmem : x (k + 1) i ∈ agentConstraintSet (X i) 0 :=
      ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update k i)).1
    rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hmem
    exact norm_le_maxConstraintNormBound hprob.constraint_bounded hmem.1
  have hQ_nn : 0 ≤ γ * Real.sqrt (Fintype.card V) * (maxConstraintNormBound X + B_ε) := by
    have hBx_nn : 0 ≤ maxConstraintNormBound X :=
      maxConstraintNormBound_nonneg hprob.constraint_nonempty hprob.constraint_bounded
    have hBε_nn : 0 ≤ B_ε := (hrun.eps_pos 1).le.trans (hε 0)
    exact mul_nonneg (mul_nonneg hrun.gamma_pos.le (Real.sqrt_nonneg _)) (add_nonneg hBx_nn hBε_nn)
  exact ⟨_, hQ_nn, fun k ↦ lem_ylambdabound_of_bounded_x hrun hx hε k⟩

/-- Corollary of Lemma 2 (`m = 0`) when the tolerance sequence `ε` is antitone. -/
theorem lem_ylambdabound_of_antitone_eq_only {V : Type*} [Fintype V] {p r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)}
    {mu : ℕ → NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hanti : Antitone ε) :
    ∃ Q ≥ 0, ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q :=
  lem_ylambdabound_eq_only hprob hrun fun k ↦ hanti (Nat.zero_le (k + 1))

/-- **Lemma 2 (`\label{lem:ylambdabound}`, `Arxiv_after_final_submission.tex:947-952`), arbitrary
`(p, m, r)` form**: under all standing Section IV assumptions (`StandingConvexProblem` and
`IsDcSaddlePoint`) and `Summable ε` (`L972`), `x (k + 1) i` is uniformly bounded without
restricting `m = 0`, yielding `Q ≥ 0` independent of `k` with `‖lam k‖ ≤ k * Q`. -/
theorem lem_ylambdabound {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hsum₁ : Summable ε) :
    ∃ Q ≥ 0, ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q := by
  obtain ⟨B_x, hx⟩ := norm_x_bounded_of_summable hprob hsad hrun hsum₁
  have hε : ∀ k : ℕ, ε (k + 1) ≤ ∑' j : ℕ, ε j := fun k ↦
    hsum₁.le_tsum (k + 1) fun j _ ↦ (hrun.eps_pos j).le
  set B_ε : ℝ := ∑' j : ℕ, ε j
  have hQ_nn : 0 ≤ γ * Real.sqrt (Fintype.card V) * (max B_x 0 + B_ε) := by
    have hBε_nn : 0 ≤ B_ε := tsum_nonneg fun j ↦ (hrun.eps_pos j).le
    exact mul_nonneg (mul_nonneg hrun.gamma_pos.le (Real.sqrt_nonneg _))
      (add_nonneg (le_max_right _ _) hBε_nn)
  exact ⟨_, hQ_nn, fun k ↦
    lem_ylambdabound_of_bounded_x hrun (fun s i ↦ (hx s i).trans (le_max_left _ _)) hε k⟩

end LemmaTwo

/-! ### 3. Geometric push-sum convergence rate and Lemma 3 -/

section PushSumRate

private lemma pushSumU_add {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : Matrix V V ℝ)
    (u₀ : V → AgentSpace d) (t : ℕ) :
    ∀ (K : ℕ) (i : V), pushSumU P u₀ (t + K) i = ∑ j : V, (P ^ K) i j • pushSumU P u₀ t j
  | 0, i => by simp [Matrix.one_apply]
  | K + 1, i => by
    rw [← add_assoc, pushSumU_succ]
    simp_rw [pushSumU_add P u₀ t K, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, pow_succ', Matrix.mul_apply]

private lemma pushSumV_add {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (t : ℕ) :
    ∀ (K : ℕ) (i : V), pushSumV P (t + K) i = ∑ j : V, (P ^ K) i j * pushSumV P t j
  | 0, i => by simp [Matrix.one_apply]
  | K + 1, i => by
    rw [← add_assoc, pushSumV_succ]
    simp_rw [pushSumV_add P t K, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, pow_succ', Matrix.mul_apply]

private lemma pushSumV_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (t : ℕ) (i : V) : pushSumV P t i ≤ (Fintype.card V : ℝ) := by
  calc pushSumV P t i
      ≤ ∑ j : V, pushSumV P t j :=
        Finset.single_le_sum (fun j _ ↦ (pushSumV_pos hP t j).le) (Finset.mem_univ i)
    _ = (Fintype.card V : ℝ) := sum_pushSumV_eq hP.col_stochastic t

private lemma dobrushin_osc_contraction {V : Type*} [Fintype V] [Nonempty V]
    (M : V → V → ℝ) {η : ℝ} (hM_lb : ∀ i j : V, η ≤ M i j)
    (hM_row : ∀ i : V, ∑ j : V, M i j = 1) (x : V → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : V, M i j * x j) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j : V, M i j * x j) ≤
      (1 - (Fintype.card V : ℝ) * η) *
        (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) := by
  let xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let y : V → ℝ := fun i ↦ ∑ j : V, M i j * x j
  have hpair : ∀ i i' : V, y i - y i' ≤ (1 - (Fintype.card V : ℝ) * η) * (xmax - xmin) := by
    intro i i'
    have hsplit : ∀ a : V, y a = ∑ j : V, (M a j - η) * x j + η * ∑ j : V, x j := fun a ↦ by
      dsimp only [y]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hsum_coeff : ∀ a : V, ∑ j : V, (M a j - η) = 1 - (Fintype.card V : ℝ) * η := fun a ↦ by
      rw [Finset.sum_sub_distrib, hM_row a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hupper : ∑ j : V, (M i j - η) * x j ≤ (1 - (Fintype.card V : ℝ) * η) * xmax := by
      calc ∑ j : V, (M i j - η) * x j
          ≤ ∑ j : V, (M i j - η) * xmax := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ j))
              (sub_nonneg.mpr (hM_lb i j))
        _ = (1 - (Fintype.card V : ℝ) * η) * xmax := by rw [← Finset.sum_mul, hsum_coeff i]
    have hlower : (1 - (Fintype.card V : ℝ) * η) * xmin ≤ ∑ j : V, (M i' j - η) * x j := by
      calc (1 - (Fintype.card V : ℝ) * η) * xmin
          = ∑ j : V, (M i' j - η) * xmin := by rw [← Finset.sum_mul, hsum_coeff i']
        _ ≤ ∑ j : V, (M i' j - η) * x j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ j))
              (sub_nonneg.mpr (hM_lb i' j))
    rw [hsplit i, hsplit i']
    linarith
  have hsup_le : ∀ i' : V,
      Finset.univ.sup' Finset.univ_nonempty y -
          (1 - (Fintype.card V : ℝ) * η) * (xmax - xmin) ≤ y i' := fun i' ↦ by
    have h1 : Finset.univ.sup' Finset.univ_nonempty y ≤
        y i' + (1 - (Fintype.card V : ℝ) * η) * (xmax - xmin) :=
      Finset.sup'_le _ _ fun i _ ↦ by linarith [hpair i i']
    linarith
  have hinf : Finset.univ.sup' Finset.univ_nonempty y -
      (1 - (Fintype.card V : ℝ) * η) * (xmax - xmin) ≤
      Finset.univ.inf' Finset.univ_nonempty y :=
    Finset.le_inf' _ _ fun i' _ ↦ hsup_le i'
  linarith

private lemma pushSumW_add_eq_comb {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (u₀ : V → AgentSpace d) (t K : ℕ) (i : V) :
    pushSumW P u₀ (t + K) i =
      ∑ j : V, (((P ^ K) i j * pushSumV P t j) / pushSumV P (t + K) i) • pushSumW P u₀ t j := by
  have hv_pos : 0 < pushSumV P (t + K) i := pushSumV_pos hP (t + K) i
  rw [pushSumW_def, pushSumU_add P u₀ t K i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj_ne : pushSumV P t j ≠ 0 := (pushSumV_pos hP t j).ne'
  rw [pushSumW_def, smul_smul, smul_smul]
  congr 1
  field_simp [hv_pos.ne', hvj_ne]

private lemma pushSumW_geom_of_pow_lb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    {K : ℕ} (hK_pos : 0 < K) {δ β₀ : ℝ} (hδ_pos : 0 < δ) (hβ₀_pos : 0 < β₀)
    (hpow_lb : ∀ i j : V, δ ≤ (P ^ K) i j) (hv_lb : ∀ (t : ℕ) (i : V), β₀ ≤ pushSumV P t i) :
    let n : ℝ := (Fintype.card V : ℝ)
    let η₀ : ℝ := (δ * β₀) / n
    let θ : ℝ := max (1 / 2 : ℝ) (1 - n * η₀)
    let α : ℝ := θ ^ ((1 : ℝ) / (K : ℝ))
    let C : ℝ := 2 * θ⁻¹
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ C ∧
      ∀ {d : ℕ} (u₀ : V → AgentSpace d) (t : ℕ) (i : V),
        ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ C * α ^ t * ∑ j : V, ‖u₀ j‖ := by
  intro n η₀ θ α C
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hη₀_pos : 0 < η₀ := div_pos (mul_pos hδ_pos hβ₀_pos) hn_pos
  have hθ_ge : (1 / 2 : ℝ) ≤ θ := le_max_left _ _
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_ge
  have hθ_lt : θ < 1 := max_lt (by norm_num) (by linarith [mul_pos hn_pos hη₀_pos])
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hθ_pos _
  have hα_lt : α < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt (div_pos one_pos hK_rpos)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨⟨hα_pos, hα_lt⟩, hC_nn, fun {d} u₀ t i ↦ ?_⟩
  have hsum_coord : ∀ (ℓ : Fin d) (g : V → AgentSpace d),
      (∑ j : V, g j) ℓ = ∑ j : V, g j ℓ := fun ℓ g ↦ by
    classical
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  let osc : Fin d → ℕ → ℝ := fun ℓ s ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ s j ℓ) -
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ s j ℓ)
  have hosc_step_le : ∀ (ℓ : Fin d) (s : ℕ), osc ℓ (s + 1) ≤ osc ℓ s := fun ℓ s ↦ by
    let M' : V → V → ℝ := fun a j ↦ (P a j * pushSumV P s j) / pushSumV P (s + 1) a
    have hM'_nn : ∀ a j : V, 0 ≤ M' a j := fun a j ↦
      div_nonneg (mul_nonneg (hP.nonneg a j) (pushSumV_pos hP s j).le)
        (pushSumV_pos hP (s + 1) a).le
    have hM'_row : ∀ a : V, ∑ j : V, M' a j = 1 := fun a ↦ by
      dsimp only [M']
      rw [← Finset.sum_div, ← pushSumV_succ, div_self (pushSumV_pos hP (s + 1) a).ne']
    have hy : ∀ a : V, pushSumW P u₀ (s + 1) a ℓ = ∑ j : V, M' a j * pushSumW P u₀ s j ℓ :=
      fun a ↦ by
      have hvec := pushSumW_add_eq_comb hP u₀ s 1 a
      rw [pow_one] at hvec
      have hcoord := congrArg (fun v : AgentSpace d ↦ v ℓ) hvec
      rw [hsum_coord ℓ] at hcoord
      simpa only [PiLp.smul_apply, smul_eq_mul, M'] using hcoord
    simpa [osc, hy] using dobrushin_osc_contraction M' hM'_nn hM'_row
      (fun j ↦ pushSumW P u₀ s j ℓ)
  have hosc_anti : ∀ ℓ : Fin d, Antitone (osc ℓ) := fun ℓ ↦
    antitone_nat_of_succ_le (hosc_step_le ℓ)
  have hosc_K : ∀ (ℓ : Fin d) (s : ℕ), osc ℓ (s + K) ≤ θ * osc ℓ s := fun ℓ s ↦ by
    let M : V → V → ℝ := fun a j ↦ ((P ^ K) a j * pushSumV P s j) / pushSumV P (s + K) a
    have hM_lb : ∀ a j : V, η₀ ≤ M a j := fun a j ↦ by
      have hnum : δ * β₀ ≤ (P ^ K) a j * pushSumV P s j :=
        mul_le_mul (hpow_lb a j) (hv_lb s j) hβ₀_pos.le (pow_apply_nonneg hP.nonneg K a j)
      have hnum_nn : 0 ≤ (P ^ K) a j * pushSumV P s j :=
        mul_nonneg (pow_apply_nonneg hP.nonneg K a j) (pushSumV_pos hP s j).le
      calc η₀ = (δ * β₀) / n := rfl
        _ ≤ ((P ^ K) a j * pushSumV P s j) / n :=
            div_le_div_of_nonneg_right hnum hn_pos.le
        _ ≤ ((P ^ K) a j * pushSumV P s j) / pushSumV P (s + K) a :=
            div_le_div_of_nonneg_left hnum_nn (pushSumV_pos hP (s + K) a)
              (pushSumV_le_card hP (s + K) a)
    have hM_row : ∀ a : V, ∑ j : V, M a j = 1 := fun a ↦ by
      dsimp only [M]
      rw [← Finset.sum_div, ← pushSumV_add, div_self (pushSumV_pos hP (s + K) a).ne']
    have hy : ∀ a : V, pushSumW P u₀ (s + K) a ℓ = ∑ j : V, M a j * pushSumW P u₀ s j ℓ :=
      fun a ↦ by
      have hvec := pushSumW_add_eq_comb hP u₀ s K a
      have hcoord := congrArg (fun v : AgentSpace d ↦ v ℓ) hvec
      rw [hsum_coord ℓ] at hcoord
      simpa only [PiLp.smul_apply, smul_eq_mul, M] using hcoord
    have hcon := dobrushin_osc_contraction M hM_lb hM_row
      (fun j ↦ pushSumW P u₀ s j ℓ)
    have hosc_nn : 0 ≤ osc ℓ s := by
      obtain ⟨j₀⟩ := ‹Nonempty V›
      have h1 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ s j ℓ) ≤
          pushSumW P u₀ s j₀ ℓ := Finset.inf'_le _ (Finset.mem_univ j₀)
      have h2 : pushSumW P u₀ s j₀ ℓ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ s j ℓ) :=
        Finset.le_sup' (fun j ↦ pushSumW P u₀ s j ℓ) (Finset.mem_univ j₀)
      dsimp only [osc]
      linarith
    calc osc ℓ (s + K)
        ≤ (1 - n * η₀) * osc ℓ s := by simpa [osc, hy] using hcon
      _ ≤ θ * osc ℓ s := mul_le_mul_of_nonneg_right (le_max_right _ _) hosc_nn
  have hosc_mul_K : ∀ (ℓ : Fin d) (q : ℕ), osc ℓ (q * K) ≤ θ ^ q * osc ℓ 0 := by
    intro ℓ q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, pow_succ']
      calc osc ℓ (q * K + K)
          ≤ θ * osc ℓ (q * K) := hosc_K ℓ (q * K)
        _ ≤ θ * (θ ^ q * osc ℓ 0) := mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = (θ * θ ^ q) * osc ℓ 0 := by ring
  have hosc_t : ∀ ℓ : Fin d, osc ℓ t ≤ θ⁻¹ * α ^ t * osc ℓ 0 := fun ℓ ↦ by
    set q : ℕ := t / K
    have hqK_le : q * K ≤ t := Nat.div_mul_le_self t K
    have hlt : t < (q + 1) * K := by
      have hrem := Nat.div_add_mod t K
      have hmod := Nat.mod_lt t hK_pos
      have hq : q * K = K * (t / K) := Nat.mul_comm _ _
      nlinarith
    have hq_exp : (t : ℝ) / (K : ℝ) - 1 ≤ (q : ℝ) := by
      have h1 : (t : ℝ) < ((q : ℝ) + 1) * (K : ℝ) := by exact_mod_cast hlt
      have h2 : (t : ℝ) / (K : ℝ) < (q : ℝ) + 1 := (div_lt_iff₀ hK_rpos).mpr h1
      linarith
    have hpow_le : θ ^ q ≤ θ⁻¹ * α ^ t := by
      rw [← Real.rpow_natCast θ q]
      have hr1 : θ ^ (q : ℝ) ≤ θ ^ ((t : ℝ) / (K : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt.le hq_exp
      have hr2 : θ ^ ((t : ℝ) / (K : ℝ) - 1) = θ⁻¹ * α ^ t := by
        have h1 : α ^ t = (θ ^ ((1 : ℝ) / (K : ℝ))) ^ (t : ℝ) := (Real.rpow_natCast α t).symm
        have h2 : (θ ^ ((1 : ℝ) / (K : ℝ))) ^ (t : ℝ) = θ ^ (((1 : ℝ) / (K : ℝ)) * (t : ℝ)) :=
          (Real.rpow_mul hθ_pos.le _ _).symm
        rw [h1, h2, one_div, inv_mul_eq_div, Real.rpow_sub hθ_pos, Real.rpow_one, div_eq_inv_mul]
        ring
      exact hr1.trans_eq hr2
    have hosc_nn : 0 ≤ osc ℓ 0 := by
      obtain ⟨j₀⟩ := ‹Nonempty V›
      have h1 := Finset.inf'_le (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
      have h2 := Finset.le_sup' (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
      dsimp only [osc]; linarith
    calc osc ℓ t
        ≤ osc ℓ (q * K) := hosc_anti ℓ hqK_le
      _ ≤ θ ^ q * osc ℓ 0 := hosc_mul_K ℓ q
      _ ≤ (θ⁻¹ * α ^ t) * osc ℓ 0 := mul_le_mul_of_nonneg_right hpow_le hosc_nn
  have hcoord_le : ∀ ℓ : Fin d, |pushSumW P u₀ t i ℓ - networkAvg u₀ ℓ| ≤ osc ℓ t := fun ℓ ↦ by
    have havg : networkAvg u₀ ℓ =
        ∑ j : V, (pushSumV P t j / n) * pushSumW P u₀ t j ℓ := by
      have hvec := networkAvg_eq_convexComb_pushSumW hP u₀ t
      have hcoord := congrArg (fun v : AgentSpace d ↦ v ℓ) hvec
      rw [hsum_coord ℓ] at hcoord
      simpa only [PiLp.smul_apply, smul_eq_mul, n] using hcoord
    have hw_min : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) ≤
        pushSumW P u₀ t i ℓ := Finset.inf'_le _ (Finset.mem_univ i)
    have hw_max : pushSumW P u₀ t i ℓ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) :=
      Finset.le_sup' (fun j ↦ pushSumW P u₀ t j ℓ) (Finset.mem_univ i)
    have hsum1 : ∑ j : V, pushSumV P t j / n = 1 :=
      sum_pushSumV_div_card hP.col_stochastic t
    have havg_min : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) ≤
        networkAvg u₀ ℓ := by
      rw [havg]
      calc Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ)
          = ∑ j : V, (pushSumV P t j / n) *
              Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ j : V, (pushSumV P t j / n) * pushSumW P u₀ t j ℓ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.inf'_le _ (Finset.mem_univ j))
              (div_nonneg (pushSumV_pos hP t j).le hn_pos.le)
    have havg_max : networkAvg u₀ ℓ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) := by
      rw [havg]
      calc ∑ j : V, (pushSumV P t j / n) * pushSumW P u₀ t j ℓ
          ≤ ∑ j : V, (pushSumV P t j / n) *
              Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun a ↦ pushSumW P u₀ t a ℓ) (Finset.mem_univ j))
              (div_nonneg (pushSumV_pos hP t j).le hn_pos.le)
        _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ t j ℓ) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
    rw [abs_le]
    dsimp only [osc]
    constructor <;> linarith
  have hosc0_le : ∀ ℓ : Fin d, osc ℓ 0 ≤ 2 * ∑ j : V, |u₀ j ℓ| := fun ℓ ↦ by
    have hmax : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ 0 j ℓ) ≤
        ∑ j : V, |u₀ j ℓ| := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [pushSumW_zero]
      exact (le_abs_self (u₀ j ℓ)).trans
        (Finset.single_le_sum (fun a _ ↦ abs_nonneg (u₀ a ℓ)) (Finset.mem_univ j))
    have hmin : -(∑ j : V, |u₀ j ℓ|) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pushSumW P u₀ 0 j ℓ) := by
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [pushSumW_zero]
      have h1 : -|u₀ j ℓ| ≤ u₀ j ℓ := neg_abs_le (u₀ j ℓ)
      have h2 : |u₀ j ℓ| ≤ ∑ a : V, |u₀ a ℓ| :=
        Finset.single_le_sum (fun a _ ↦ abs_nonneg (u₀ a ℓ)) (Finset.mem_univ j)
      linarith
    dsimp only [osc]
    linarith
  let absVec : V → AgentSpace d := fun j ↦ WithLp.toLp 2 (fun ℓ ↦ |u₀ j ℓ|)
  have habs_norm : ∀ j : V, ‖absVec j‖ = ‖u₀ j‖ := fun j ↦ by
    have hsq : ‖absVec j‖ ^ 2 = ‖u₀ j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, absVec, Real.norm_eq_abs, abs_abs, sq_abs]
    nlinarith [norm_nonneg (absVec j), norm_nonneg (u₀ j)]
  have hsum_sq : ∑ ℓ : Fin d, (∑ j : V, |u₀ j ℓ|) ^ 2 ≤ (∑ j : V, ‖u₀ j‖) ^ 2 := by
    have hlhs : ∑ ℓ : Fin d, (∑ j : V, |u₀ j ℓ|) ^ 2 = ‖∑ j : V, absVec j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hsum_coord ℓ]
      have hnn : 0 ≤ ∑ j : V, |u₀ j ℓ| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      simp [absVec, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hnorm : ‖∑ j : V, absVec j‖ ≤ ∑ j : V, ‖u₀ j‖ := by
      calc ‖∑ j : V, absVec j‖
          ≤ ∑ j : V, ‖absVec j‖ := norm_sum_le _ _
        _ = ∑ j : V, ‖u₀ j‖ := Finset.sum_congr rfl fun j _ ↦ habs_norm j
    rw [hlhs]
    exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)).2 hnorm
  have hsq_total : ‖pushSumW P u₀ t i - networkAvg u₀‖ ^ 2 ≤
      (C * α ^ t * ∑ j : V, ‖u₀ j‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ ℓ : Fin d, ‖(pushSumW P u₀ t i - networkAvg u₀) ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |pushSumW P u₀ t i ℓ - networkAvg u₀ ℓ| ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ rfl
      _ ≤ ∑ ℓ : Fin d, (osc ℓ t) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hnn : 0 ≤ osc ℓ t := (abs_nonneg _).trans (hcoord_le ℓ)
          exact (sq_le_sq₀ (abs_nonneg _) hnn).2 (hcoord_le ℓ)
      _ ≤ ∑ ℓ : Fin d, (θ⁻¹ * α ^ t * osc ℓ 0) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hnn : 0 ≤ osc ℓ t := (abs_nonneg _).trans (hcoord_le ℓ)
          have hosc0_nn : 0 ≤ osc ℓ 0 := by
            obtain ⟨j₀⟩ := ‹Nonempty V›
            have h1 := Finset.inf'_le (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
            have h2 := Finset.le_sup' (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
            dsimp only [osc]; linarith
          exact (sq_le_sq₀ hnn (by positivity)).2 (hosc_t ℓ)
      _ ≤ ∑ ℓ : Fin d, (C * α ^ t * ∑ j : V, |u₀ j ℓ|) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hosc0_nn : 0 ≤ osc ℓ 0 := by
            obtain ⟨j₀⟩ := ‹Nonempty V›
            have h1 := Finset.inf'_le (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
            have h2 := Finset.le_sup' (fun j ↦ pushSumW P u₀ 0 j ℓ) (Finset.mem_univ j₀)
            dsimp only [osc]; linarith
          have hle : θ⁻¹ * α ^ t * osc ℓ 0 ≤ C * α ^ t * ∑ j : V, |u₀ j ℓ| := by
            calc θ⁻¹ * α ^ t * osc ℓ 0
                ≤ θ⁻¹ * α ^ t * (2 * ∑ j : V, |u₀ j ℓ|) :=
                  mul_le_mul_of_nonneg_left (hosc0_le ℓ) (by positivity)
              _ = C * α ^ t * ∑ j : V, |u₀ j ℓ| := by dsimp only [C]; ring
          have hrhs : 0 ≤ C * α ^ t * ∑ j : V, |u₀ j ℓ| :=
            mul_nonneg (mul_nonneg hC_nn (pow_nonneg hα_pos.le t))
              (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
          exact (sq_le_sq₀ (by positivity) hrhs).2 hle
      _ = (C * α ^ t) ^ 2 * ∑ ℓ : Fin d, (∑ j : V, |u₀ j ℓ|) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ (C * α ^ t) ^ 2 * (∑ j : V, ‖u₀ j‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = (C * α ^ t * ∑ j : V, ‖u₀ j‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ C * α ^ t * ∑ j : V, ‖u₀ j‖ :=
    mul_nonneg (mul_nonneg hC_nn (pow_nonneg hα_pos.le t))
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 hsq_total

/-- **Geometric convergence of push-sum consensus** for any compatible primitive column-stochastic
weight matrix `P`: there exist `α ∈ (0, 1)` and `C ≥ 0` depending only on `(V, P)` (and
independent of dimension `d`, initial vector `u₀`, step `t`, and agent `i`) such that
`‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ C * α ^ t * ∑ j, ‖u₀ j‖`. -/
theorem exists_pushSumW_geom_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0,
      ∀ {d : ℕ} (u₀ : V → AgentSpace d) (t : ℕ) (i : V),
        ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ C * α ^ t * ∑ j : V, ‖u₀ j‖ := by
  obtain ⟨_, K, hK_pos, hK_entry⟩ := hP.primitive
  have hne_pair : (Finset.univ (α := V × V)).Nonempty :=
    Finset.univ_nonempty.product Finset.univ_nonempty
  set δ : ℝ := Finset.univ.inf' hne_pair (fun q : V × V ↦ (P ^ K) q.1 q.2)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro q _
    exact hK_entry q.1 q.2
  have hpow_lb : ∀ i j : V, δ ≤ (P ^ K) i j := fun i j ↦
    Finset.inf'_le (fun q : V × V ↦ (P ^ K) q.1 q.2) (Finset.mem_univ (i, j))
  have hv_ge_K : ∀ (t : ℕ) (i : V), K ≤ t → δ ≤ pushSumV P t i := by
    intro t i ht
    have hdecomp : pushSumV P t i = ∑ j : V, (P ^ K) i j * pushSumV P (t - K) j := by
      simpa [Nat.sub_add_cancel ht] using pushSumV_add P (t - K) K i
    have hsum_ge : δ * (Fintype.card V : ℝ) ≤ pushSumV P t i := by
      rw [hdecomp]
      calc δ * (Fintype.card V : ℝ)
          = δ * ∑ j : V, pushSumV P (t - K) j := by
            rw [sum_pushSumV_eq hP.col_stochastic (t - K)]
        _ = ∑ j : V, δ * pushSumV P (t - K) j := Finset.mul_sum _ _ _
        _ ≤ ∑ j : V, (P ^ K) i j * pushSumV P (t - K) j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hpow_lb i j) (pushSumV_pos hP (t - K) j).le
    have hn_ge : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hne_early : (Finset.range K ×ˢ (Finset.univ : Finset V)).Nonempty :=
    (Finset.nonempty_range_iff.mpr hK_pos.ne').product Finset.univ_nonempty
  set β_early : ℝ := (Finset.range K ×ˢ (Finset.univ : Finset V)).inf' hne_early
    (fun q : ℕ × V ↦ pushSumV P q.1 q.2)
  have hβ_early_pos : 0 < β_early := by
    rw [Finset.lt_inf'_iff]
    intro q _
    exact pushSumV_pos hP q.1 q.2
  set β₀ : ℝ := min δ β_early
  have hβ₀_pos : 0 < β₀ := lt_min hδ_pos hβ_early_pos
  have hv_lb : ∀ (t : ℕ) (i : V), β₀ ≤ pushSumV P t i := by
    intro t i
    rcases lt_or_ge t K with hlt | hge
    · exact (min_le_right _ _).trans (Finset.inf'_le (fun q : ℕ × V ↦ pushSumV P q.1 q.2)
        (Finset.mk_mem_product (Finset.mem_range.mpr hlt) (Finset.mem_univ i)))
    · exact (min_le_left _ _).trans (hv_ge_K t i hge)
  obtain ⟨hα, hC, hbound⟩ := pushSumW_geom_of_pow_lb hP hK_pos hδ_pos hβ₀_pos hpow_lb hv_lb
  exact ⟨_, hα, _, hC, fun {d} u₀ t i ↦ hbound u₀ t i⟩

private lemma arrowWalk_pow_ge {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    {P : Matrix V V ℝ} (hP_nn : ∀ i j : V, 0 ≤ P i j) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_adj : ∀ i j : V, G.Adj i j → c ≤ P i j) {i j : V}
    (p : TauCeti.ArrowWalk G.AdjHom i j) :
    c ^ p.length ≤ (P ^ p.length) i j := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  induction p with
  | nil => simp
  | @cons a b q e ih =>
    change c ^ (q.length + 1) ≤ (P ^ (q.length + 1)) i b
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hterm : c ^ q.length * c ≤ (P ^ q.length) i a * P a b :=
      mul_le_mul ih (hc_adj a b e.down) hc_nn (pow_apply_nonneg hP_nn q.length i a)
    exact hterm.trans (Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (pow_apply_nonneg hP_nn q.length i m) (hP_nn m b))
      (Finset.mem_univ a))

private lemma pow_entry_ge_add_of_diag {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP_nn : ∀ i j : V, 0 ≤ P i j) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc_diag : ∀ j : V, c ≤ P j j) {i j : V} {m : ℕ} (hm : c ^ m ≤ (P ^ m) i j) :
    ∀ k : ℕ, c ^ (m + k) ≤ (P ^ (m + k)) i j
  | 0 => by simpa using hm
  | k + 1 => by
    have ih := pow_entry_ge_add_of_diag hP_nn hc_nn hc_diag hm k
    rw [← add_assoc, pow_succ, pow_succ, Matrix.mul_apply]
    have hterm : c ^ (m + k) * c ≤ (P ^ (m + k)) i j * P j j :=
      mul_le_mul ih (hc_diag j) hc_nn (pow_apply_nonneg hP_nn (m + k) i j)
    exact hterm.trans (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (pow_apply_nonneg hP_nn (m + k) i l) (hP_nn l j))
      (Finset.mem_univ j))

private lemma pushSumV_ge_pow_of_diag {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_diag : ∀ j : V, c ≤ P j j) :
    ∀ (s : ℕ) (a : V), c ^ s ≤ pushSumV P s a
  | 0, a => by simp [pushSumV_zero]
  | s + 1, a => by
    rw [pushSumV_succ, pow_succ]
    have hterm : c ^ s * c ≤ P a a * pushSumV P s a := by
      rw [mul_comm (P a a)]
      exact mul_le_mul (pushSumV_ge_pow_of_diag hP hc_nn hc_diag s a) (hc_diag a) hc_nn
        (pushSumV_pos hP s a).le
    exact hterm.trans (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hP.nonneg a j) (pushSumV_pos hP s j).le) (Finset.mem_univ a))

/-- **Explicit Dobrushin push-sum convergence rate** under uniform positive entry lower bound
`∀ i j, (j = i ∨ G.Adj i j) → c ≤ P i j` (`0 < c`, e.g., `c = 1 / n` for uniform out-degree
weights): `(P ^ n) i j ≥ c ^ n`, `pushSumV P t i ≥ c ^ n`, and `pushSumW` converges with
rate `α = (max (1 / 2) (1 - c ^ (2 * n))) ^ (1 / n) ∈ (0, 1)` and prefactor `≤ 4`. -/
theorem pushSumW_geom_bound_of_entry_lb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ i j : V, (j = i ∨ G.Adj i j) → c ≤ P i j) :
    let n : ℕ := Fintype.card V
    let θ : ℝ := max (1 / 2 : ℝ) (1 - c ^ (2 * n))
    let α : ℝ := θ ^ ((1 : ℝ) / (n : ℝ))
    let C : ℝ := 2 * θ⁻¹
    (∀ i j : V, c ^ n ≤ (P ^ n) i j) ∧
      (∀ (t : ℕ) (i : V), c ^ n ≤ pushSumV P t i) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ C ∧ C ≤ 4 ∧
      ∀ {d : ℕ} (u₀ : V → AgentSpace d) (t : ℕ) (i : V),
        ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ C * α ^ t * ∑ j : V, ‖u₀ j‖ := by
  intro n θ α C
  have hn_pos : 0 < n := Fintype.card_pos
  have hG : G.IsStronglyConnected := isStronglyConnected_of_isCompatibleWeightMatrix hP
  have hc_le_one : c ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hdiag : c ≤ P i₀ i₀ := hc i₀ i₀ (Or.inl rfl)
    have hle_sum : P i₀ i₀ ≤ ∑ i : V, P i i₀ :=
      Finset.single_le_sum (fun i _ ↦ hP.nonneg i i₀) (Finset.mem_univ i₀)
    rw [Matrix.sum_col_of_mem_colStochastic hP.col_stochastic i₀] at hle_sum
    exact hdiag.trans hle_sum
  have hpow_lb : ∀ i j : V, c ^ n ≤ (P ^ n) i j := fun i j ↦ by
    obtain ⟨p, hp, _⟩ := hG.exists_isPath_length_eq_dist i j
    have hcard : p.vertices.length ≤ n := ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
    have hvlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ i j p
    have hlen_le : p.length ≤ n := by omega
    have hwalk : c ^ p.length ≤ (P ^ p.length) i j :=
      arrowWalk_pow_ge hP.nonneg hc_pos.le (fun a b hab ↦ hc a b (Or.inr hab)) p
    have hpad := pow_entry_ge_add_of_diag hP.nonneg hc_pos.le (fun l ↦ hc l l (Or.inl rfl))
      hwalk (n - p.length)
    simpa [Nat.add_sub_of_le hlen_le] using hpad
  have hv_lb : ∀ (t : ℕ) (i : V), c ^ n ≤ pushSumV P t i := fun t i ↦ by
    rcases lt_or_ge t n with hlt | hge
    · exact (pow_le_pow_of_le_one hc_pos.le hc_le_one hlt.le).trans
        (pushSumV_ge_pow_of_diag hP hc_pos.le (fun j ↦ hc j j (Or.inl rfl)) t i)
    · have hdecomp : pushSumV P t i = ∑ j : V, (P ^ n) i j * pushSumV P (t - n) j := by
        simpa [Nat.sub_add_cancel hge] using pushSumV_add P (t - n) n i
      have hsum_ge : c ^ n * (n : ℝ) ≤ pushSumV P t i := by
        rw [hdecomp]
        calc c ^ n * (n : ℝ)
            = c ^ n * ∑ j : V, pushSumV P (t - n) j := by
              rw [sum_pushSumV_eq hP.col_stochastic (t - n)]
          _ = ∑ j : V, c ^ n * pushSumV P (t - n) j := Finset.mul_sum _ _ _
          _ ≤ ∑ j : V, (P ^ n) i j * pushSumV P (t - n) j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hpow_lb i j) (pushSumV_pos hP (t - n) j).le
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hc_pow_nn : 0 ≤ c ^ n := pow_nonneg hc_pos.le n
      nlinarith
  have hgen := pushSumW_geom_of_pow_lb hP hn_pos (pow_pos hc_pos n) (pow_pos hc_pos n)
    hpow_lb hv_lb
  have hη_simp : (Fintype.card V : ℝ) * ((c ^ n * c ^ n) / (Fintype.card V : ℝ)) =
      c ^ (2 * n) := by
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hn_ne]
    rw [sq, ← pow_add, two_mul]
  have hθ_ge : (1 / 2 : ℝ) ≤ θ := le_max_left _ _
  have hC_le : C ≤ 4 := by
    have hinv_le : θ⁻¹ ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ θ := hθ_ge
      nlinarith [inv_mul_cancel₀ (by linarith : θ ≠ 0)]
    dsimp only [C]
    linarith
  dsimp only at hgen
  rw [hη_simp] at hgen
  exact ⟨hpow_lb, hv_lb, hgen.1, hgen.2.1, hC_le, hgen.2.2⟩

private lemma pow_le_of_ceil_log {α A ε' : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hA_pos : 0 < A) (hε_pos : 0 < ε') {t : ℕ}
    (ht : Nat.ceil (Real.log (1 / ε') / (-Real.log α) + Real.log A / (-Real.log α)) ≤ t) :
    A * α ^ t ≤ ε' := by
  have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt
  have hneg_log_pos : 0 < -Real.log α := neg_pos.mpr hlog_neg
  have ht_real : Real.log (1 / ε') / (-Real.log α) + Real.log A / (-Real.log α) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have hmul : Real.log (1 / ε') + Real.log A ≤ (t : ℝ) * (-Real.log α) := by
    have h := mul_le_mul_of_nonneg_right ht_real hneg_log_pos.le
    rwa [add_mul, div_mul_cancel₀ _ hneg_log_pos.ne',
      div_mul_cancel₀ _ hneg_log_pos.ne'] at h
  have hlog_prod : Real.log (A / ε') ≤ -(t : ℝ) * Real.log α := by
    rw [div_eq_mul_inv, Real.log_mul hA_pos.ne' (inv_ne_zero hε_pos.ne'), ← one_div]
    linarith
  have hlog_pow : (t : ℝ) * Real.log α ≤ Real.log (ε' / A) := by
    have hinv : Real.log (ε' / A) = -Real.log (A / ε') := by
      rw [← Real.log_inv (A / ε'), inv_div]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_pow
  have hpow_eq : Real.exp ((t : ℝ) * Real.log α) = α ^ t := by
    rw [Real.exp_nat_mul, Real.exp_log hα_pos]
  rw [hpow_eq, Real.exp_log (div_pos hε_pos hA_pos)] at hexp
  rw [le_div_iff₀ hA_pos, mul_comm] at hexp
  exact hexp

private lemma norm_toNetwork_add_inv_smul_le {V : Type*} [Fintype V] {d : ℕ}
    {xNext lam : NetworkSpace V d} {γ B_x L : ℝ} (hγ : 0 < γ)
    (hx : ∀ i : V, ‖xNext i‖ ≤ B_x) (hlam : ‖lam‖ ≤ L) :
    ‖toNetwork (fun i ↦ xNext i + γ⁻¹ • lam i)‖ ≤
      Real.sqrt (Fintype.card V) * B_x + L / γ := by
  have hx_net : ‖xNext‖ ≤ Real.sqrt (Fintype.card V) * B_x := by
    rcases isEmpty_or_nonempty V with hE | ⟨⟨i₀⟩⟩
    · have hsq : ‖xNext‖ ^ 2 = 0 := by
        rw [network_norm_sq, Finset.univ_eq_empty, Finset.sum_empty]
      rw [sq_eq_zero_iff.mp hsq, Fintype.card_eq_zero]
      simp
    · have hBx_nn : 0 ≤ B_x := (norm_nonneg (xNext i₀)).trans (hx i₀)
      have hsq : ‖xNext‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * B_x) ^ 2 := by
        rw [network_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ i : V, ‖xNext i‖ ^ 2
            ≤ ∑ _i : V, B_x ^ 2 := Finset.sum_le_sum fun i _ ↦
              sq_le_sq' (by linarith [norm_nonneg (xNext i), hx i]) (hx i)
          _ = (Fintype.card V : ℝ) * B_x ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [norm_nonneg xNext, mul_nonneg (Real.sqrt_nonneg (Fintype.card V)) hBx_nn]
  have hvec : toNetwork (fun i ↦ xNext i + γ⁻¹ • lam i) = xNext + γ⁻¹ • lam := by
    ext i j
    simp [toNetwork_apply, PiLp.add_apply, PiLp.smul_apply]
  rw [hvec]
  calc ‖xNext + γ⁻¹ • lam‖
      ≤ ‖xNext‖ + ‖γ⁻¹ • lam‖ := norm_add_le _ _
    _ = ‖xNext‖ + γ⁻¹ * ‖lam‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    _ ≤ Real.sqrt (Fintype.card V) * B_x + γ⁻¹ * L :=
        add_le_add hx_net (mul_le_mul_of_nonneg_left hlam (inv_nonneg.mpr hγ.le))
    _ = Real.sqrt (Fintype.card V) * B_x + L / γ := by rw [div_eq_inv_mul]

private lemma sum_norm_add_inv_smul_le {V : Type*} [Fintype V] {d : ℕ}
    {xNext lam : NetworkSpace V d} {γ B_x L : ℝ} (hγ : 0 < γ)
    (hx : ∀ i : V, ‖xNext i‖ ≤ B_x) (hlam : ‖lam‖ ≤ L) :
    ∑ i : V, ‖xNext i + γ⁻¹ • lam i‖ ≤
      (Fintype.card V : ℝ) * B_x + Real.sqrt (Fintype.card V) * L / γ := by
  have hcs : ∑ i : V, ‖lam i‖ ≤ Real.sqrt (Fintype.card V) * ‖lam‖ := by
    have hsq : (∑ i : V, ‖lam i‖) ^ 2 ≤ (Real.sqrt (Fintype.card V) * ‖lam‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), network_norm_sq]
      have hdiff : (0 : ℝ) ≤ ∑ i : V, ∑ j : V, (‖lam i‖ - ‖lam j‖) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hexpand : ∑ i : V, ∑ j : V, (‖lam i‖ - ‖lam j‖) ^ 2 =
          2 * ((Fintype.card V : ℝ) * ∑ i : V, ‖lam i‖ ^ 2 - (∑ i : V, ‖lam i‖) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (lam i),
      mul_nonneg (Real.sqrt_nonneg (Fintype.card V)) (norm_nonneg lam)]
  calc ∑ i : V, ‖xNext i + γ⁻¹ • lam i‖
      ≤ ∑ i : V, (‖xNext i‖ + γ⁻¹ * ‖lam i‖) := Finset.sum_le_sum fun i _ ↦ by
        calc ‖xNext i + γ⁻¹ • lam i‖
            ≤ ‖xNext i‖ + ‖γ⁻¹ • lam i‖ := norm_add_le _ _
          _ = ‖xNext i‖ + γ⁻¹ * ‖lam i‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    _ = (∑ i : V, ‖xNext i‖) + γ⁻¹ * ∑ i : V, ‖lam i‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Fintype.card V : ℝ) * B_x + γ⁻¹ * (Real.sqrt (Fintype.card V) * L) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hcs.trans ?_) (inv_nonneg.mpr hγ.le))
        · calc ∑ i : V, ‖xNext i‖ ≤ ∑ _i : V, B_x := Finset.sum_le_sum fun i _ ↦ hx i
            _ = (Fintype.card V : ℝ) * B_x := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        · exact mul_le_mul_of_nonneg_left hlam (Real.sqrt_nonneg _)
    _ = (Fintype.card V : ℝ) * B_x + Real.sqrt (Fintype.card V) * L / γ := by
        rw [div_eq_mul_inv]; ring

/-- **Lemma 3 (`\label{lem:cons_comm}`, `Arxiv_after_final_submission.tex:958-965`), stacked-norm
rate form**: given any geometric push-sum convergence rate in terms of `‖toNetwork u₀‖`,
boundedness of `x (k + 1) i` and `lam k`, and any step count `t` exceeding the logarithmic
threshold, `pushSumW` achieves `ε (k + 1)` consensus accuracy. -/
theorem lem_cons_comm_of_rate {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    {P : Matrix V V ℝ} {α β C B_x Q : ℝ}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (hC : 0 < C)
    (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hlam : ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q)
    (hrate : ∀ (u₀ : V → AgentSpace (p + m)) (t : ℕ) (i : V),
      ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ (C / β) * α ^ t * ‖toNetwork u₀‖)
    (k t : ℕ)
    (ht : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
        Real.log ((C * (Real.sqrt (Fintype.card V) * B_x + (k : ℝ) * Q / γ)) / β) /
          (-Real.log α)) ≤ t)
    (i : V) :
    ‖pushSumW P (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j) t i -
        networkAvg (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j)‖ ≤ ε (k + 1) := by
  let u₀ : V → AgentSpace (p + m) := fun j ↦ x (k + 1) j + γ⁻¹ • lam k j
  set M_bd : ℝ := Real.sqrt (Fintype.card V) * B_x + (k : ℝ) * Q / γ
  have hu₀_le : ‖toNetwork u₀‖ ≤ M_bd :=
    norm_toNetwork_add_inv_smul_le hrun.gamma_pos (hx k) (hlam k)
  have hM_nn : 0 ≤ M_bd := (norm_nonneg (toNetwork u₀)).trans hu₀_le
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hu₀_zero : ‖toNetwork u₀‖ = 0 := le_antisymm (hu₀_le.trans hM0.symm.le) (norm_nonneg _)
    calc ‖pushSumW P u₀ t i - networkAvg u₀‖
        ≤ (C / β) * α ^ t * ‖toNetwork u₀‖ := hrate u₀ t i
      _ = 0 := by rw [hu₀_zero, mul_zero]
      _ ≤ ε (k + 1) := (hrun.eps_pos (k + 1)).le
  · have hA_pos : 0 < (C * M_bd) / β := div_pos (mul_pos hC hM_pos) hβ
    have hpow := pow_le_of_ceil_log hα.1 hα.2 hA_pos (hrun.eps_pos (k + 1)) ht
    calc ‖pushSumW P u₀ t i - networkAvg u₀‖
        ≤ (C / β) * α ^ t * ‖toNetwork u₀‖ := hrate u₀ t i
      _ ≤ (C / β) * α ^ t * M_bd :=
          mul_le_mul_of_nonneg_left hu₀_le (mul_nonneg (div_pos hC hβ).le (pow_nonneg hα.1.le t))
      _ = ((C * M_bd) / β) * α ^ t := by ring
      _ ≤ ε (k + 1) := hpow

/-- **Lemma 3, `∑ j, ‖u₀ j‖` rate form**: given any geometric push-sum
rate in terms of `∑ j, ‖u₀ j‖`, boundedness of `x (k + 1) i` and `lam k`, and `t` exceeding the
logarithmic threshold, `pushSumW` achieves `ε (k + 1)` consensus accuracy. -/
theorem lem_cons_comm_of_sum_rate {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    {P : Matrix V V ℝ} {α β C B_x Q : ℝ}
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (hC : 0 < C)
    (hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x)
    (hlam : ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q)
    (hrate : ∀ (u₀ : V → AgentSpace (p + m)) (t : ℕ) (i : V),
      ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ (C / β) * α ^ t * ∑ j : V, ‖u₀ j‖)
    (k t : ℕ)
    (ht : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
        Real.log ((C * ((Fintype.card V : ℝ) * B_x +
          (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ)) / β) / (-Real.log α)) ≤ t)
    (i : V) :
    ‖pushSumW P (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j) t i -
        networkAvg (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j)‖ ≤ ε (k + 1) := by
  let u₀ : V → AgentSpace (p + m) := fun j ↦ x (k + 1) j + γ⁻¹ • lam k j
  set M_bd : ℝ := (Fintype.card V : ℝ) * B_x + (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ
  have hu₀_le : ∑ j : V, ‖u₀ j‖ ≤ M_bd := by
    have h := sum_norm_add_inv_smul_le hrun.gamma_pos (hx k) (hlam k)
    simpa only [M_bd, mul_assoc, mul_left_comm (k : ℝ)] using h
  have hM_nn : 0 ≤ M_bd := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (u₀ j)).trans hu₀_le
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hu₀_zero : ∑ j : V, ‖u₀ j‖ = 0 :=
      le_antisymm (hu₀_le.trans hM0.symm.le) (Finset.sum_nonneg fun j _ ↦ norm_nonneg (u₀ j))
    calc ‖pushSumW P u₀ t i - networkAvg u₀‖
        ≤ (C / β) * α ^ t * ∑ j : V, ‖u₀ j‖ := hrate u₀ t i
      _ = 0 := by rw [hu₀_zero, mul_zero]
      _ ≤ ε (k + 1) := (hrun.eps_pos (k + 1)).le
  · have hA_pos : 0 < (C * M_bd) / β := div_pos (mul_pos hC hM_pos) hβ
    have hpow := pow_le_of_ceil_log hα.1 hα.2 hA_pos (hrun.eps_pos (k + 1)) ht
    calc ‖pushSumW P u₀ t i - networkAvg u₀‖
        ≤ (C / β) * α ^ t * ∑ j : V, ‖u₀ j‖ := hrate u₀ t i
      _ ≤ (C / β) * α ^ t * M_bd :=
          mul_le_mul_of_nonneg_left hu₀_le (mul_nonneg (div_pos hC hβ).le (pow_nonneg hα.1.le t))
      _ = ((C * M_bd) / β) * α ^ t := by ring
      _ ≤ ε (k + 1) := hpow

/-- **Lemma 3 (`\label{lem:cons_comm}`, `Arxiv_after_final_submission.tex:958-965`), exact
diameter formula**: for `m = 0` with `x 0 i ∈ X i`, matching `L959` 1-to-1 with constant
`8 * ((maxConstraintDiam X + ‖x 0‖) * n + k * Real.sqrt n * Q / γ) / β`. -/
theorem lem_cons_comm_diam_eq_only {V : Type*} [Fintype V] {p r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)}
    {mu : ℕ → NetworkSpace V r}
    {P : Matrix V V ℝ} {α β Q : ℝ}
    (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hx0 : ∀ i : V, x 0 i ∈ X i)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hlam : ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q)
    (hrate : ∀ (u₀ : V → AgentSpace (p + 0)) (t : ℕ) (i : V),
      ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤
        (8 * Real.sqrt (Fintype.card V) / β) * α ^ t * ‖toNetwork u₀‖)
    (k t : ℕ)
    (ht : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
        Real.log ((8 * ((maxConstraintDiam X + ‖x 0‖) * (Fintype.card V : ℝ) +
          (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ)) / β) / (-Real.log α)) ≤ t)
    (i : V) :
    ‖pushSumW P (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j) t i -
        networkAvg (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j)‖ ≤ ε (k + 1) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact hE.elim i
  · have hx_bd : ∀ (s : ℕ) (j : V), ‖x (s + 1) j‖ ≤ maxConstraintDiam X + ‖x 0‖ := fun s j ↦ by
      have hmem : x (s + 1) j ∈ agentConstraintSet (X j) 0 :=
        ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update s j)).1
      rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hmem
      have hdiff : ‖x (s + 1) j - x 0 j‖ ≤ maxConstraintDiam X :=
        norm_sub_le_maxConstraintDiam hprob.constraint_bounded hmem.1 (hx0 j)
      have hx0j : ‖x 0 j‖ ≤ ‖x 0‖ := norm_agent_le_network (x 0) j
      calc ‖x (s + 1) j‖
          = ‖(x (s + 1) j - x 0 j) + x 0 j‖ := by congr 1; abel
        _ ≤ ‖x (s + 1) j - x 0 j‖ + ‖x 0 j‖ := norm_add_le _ _
        _ ≤ maxConstraintDiam X + ‖x 0‖ := add_le_add hdiff hx0j
    have hC_pos : 0 < 8 * Real.sqrt (Fintype.card V) := by
      positivity
    have ht' : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
        Real.log (((8 * Real.sqrt (Fintype.card V)) *
          (Real.sqrt (Fintype.card V) * (maxConstraintDiam X + ‖x 0‖) + (k : ℝ) * Q / γ)) / β) /
          (-Real.log α)) ≤ t := by
      have heq : (8 * Real.sqrt (Fintype.card V)) *
            (Real.sqrt (Fintype.card V) * (maxConstraintDiam X + ‖x 0‖) + (k : ℝ) * Q / γ) =
          8 * ((maxConstraintDiam X + ‖x 0‖) * (Fintype.card V : ℝ) +
            (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ) := by
        have hsq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) =
            (Fintype.card V : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc (8 * Real.sqrt (Fintype.card V)) *
              (Real.sqrt (Fintype.card V) * (maxConstraintDiam X + ‖x 0‖) + (k : ℝ) * Q / γ)
            = 8 * ((Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) *
                (maxConstraintDiam X + ‖x 0‖) +
                (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ) := by ring
          _ = 8 * ((maxConstraintDiam X + ‖x 0‖) * (Fintype.card V : ℝ) +
                (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ) := by rw [hsq]; ring
      rwa [heq]
    exact lem_cons_comm_of_rate hrun hα hβ hC_pos hx_bd hlam hrate k t ht' i

/-- **Lemma 3 (`\label{lem:cons_comm}`, `Arxiv_after_final_submission.tex:958-965`)**,
unconditional on standard Lean axioms for `m = 0` under `StandingConvexProblem`,
`IsCompatibleWeightMatrix G P`, and uniformly bounded tolerances `∀ k, ε (k + 1) ≤ B_ε`: there
exist `α ∈ (0, 1)`, `C > 0`, and `Q ≥ 0` independent of `k` such that running push-sum for
`t ≥ ⌈log(1 / ε(k+1)) / (-log α) + log(max 1 (C * (n * maxConstraintNormBound X + k * √n * Q / γ)))`
`/ (-log α)⌉` iterations achieves `ε (k + 1)`-closeness to `networkAvg`. -/
theorem lem_cons_comm_eq_only {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + 0) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + 0)}
    {mu : ℕ → NetworkSpace V r}
    {G : Digraph V} {P : Matrix V V ℝ}
    (hprob : StandingConvexProblem fTilde X)
    (hP : IsCompatibleWeightMatrix G P)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    {B_ε : ℝ} (hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ Q ≥ 0,
      ∀ (k t : ℕ),
        Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
          Real.log (max 1 (C * ((Fintype.card V : ℝ) * maxConstraintNormBound X +
            (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ))) / (-Real.log α)) ≤ t →
        ∀ i : V,
          ‖pushSumW P (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j) t i -
              networkAvg (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j)‖ ≤ ε (k + 1) := by
  obtain ⟨α, hα, C₀, _, hrate⟩ := exists_pushSumW_geom_bound hP
  obtain ⟨Q, hQ, hlam⟩ := lem_ylambdabound_eq_only hprob hrun hε
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ maxConstraintNormBound X := fun k i ↦ by
    have hmem : x (k + 1) i ∈ agentConstraintSet (X i) 0 :=
      ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update k i)).1
    rw [mem_agentConstraintSet_iff, splitHead_zero_eq_id] at hmem
    exact norm_le_maxConstraintNormBound hprob.constraint_bounded hmem.1
  have hrate' : ∀ (u₀ : V → AgentSpace (p + 0)) (t : ℕ) (i : V),
      ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ (C / 1) * α ^ t * ∑ j : V, ‖u₀ j‖ := fun u₀ t i ↦ by
    rw [div_one]
    refine (hrate u₀ t i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hα.1.le t))
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg (u₀ j))
  refine ⟨α, hα, C, hC_pos, Q, hQ, fun k t ht i ↦ ?_⟩
  have hneg_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
  set M_arg : ℝ := C * ((Fintype.card V : ℝ) * maxConstraintNormBound X +
    (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ)
  have hM_nn : 0 ≤ M_arg := by
    have hBx := maxConstraintNormBound_nonneg hprob.constraint_nonempty hprob.constraint_bounded
    have hγ := hrun.gamma_pos
    positivity
  have hht : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
      Real.log (M_arg / 1) / (-Real.log α)) ≤ t := by
    rcases eq_or_lt_of_le hM_nn with h0 | hpos
    · have hceil0 : Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
          Real.log (M_arg / 1) / (-Real.log α)) =
          Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
            Real.log (max 1 M_arg) / (-Real.log α)) := by
        rw [← h0, zero_div, Real.log_zero, zero_div, max_eq_left zero_le_one, Real.log_one,
          zero_div]
      rwa [hceil0]
    · have hle : Real.log (M_arg / 1) ≤ Real.log (max 1 M_arg) := by
        rw [div_one]
        exact Real.log_le_log hpos (le_max_right 1 M_arg)
      have hdiv_le : Real.log (1 / ε (k + 1)) / (-Real.log α) +
          Real.log (M_arg / 1) / (-Real.log α) ≤
          Real.log (1 / ε (k + 1)) / (-Real.log α) +
            Real.log (max 1 M_arg) / (-Real.log α) :=
        add_le_add_right (div_le_div_of_nonneg_right hle hneg_pos.le) _
      exact le_trans (Nat.ceil_mono hdiv_le) ht
  exact lem_cons_comm_of_sum_rate hrun hα zero_lt_one hC_pos hx hlam hrate' k t hht i

/-- **Lemma 3 (`\label{lem:cons_comm}`, `Arxiv_after_final_submission.tex:958-965`), arbitrary
`(p, m, r)` Case-1 repaired form**: under all standing Section IV assumptions
(`StandingConvexProblem`, `IsDcSaddlePoint`), `IsCompatibleWeightMatrix G P`, and `Summable ε`
(`L972`), there exist `α ∈ (0, 1)`, `C > 0`, `B_x ≥ 0`, and `Q ≥ 0` independent of `k` such that
running push-sum for `t ≥ ⌈log(1 / ε(k+1)) / (-log α) + log(max 1 (C * (n * B_x + k * √n * Q / γ)))`
`/ (-log α)⌉` iterations achieves `ε (k + 1)`-closeness to `networkAvg`. -/
theorem lem_cons_comm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)}
    {mu : ℕ → NetworkSpace V r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    {G : Digraph V} {P : Matrix V V ℝ}
    (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hP : IsCompatibleWeightMatrix G P)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (hsum₁ : Summable ε) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ B_x ≥ 0, ∃ Q ≥ 0,
      ∀ (k t : ℕ),
        Nat.ceil (Real.log (1 / ε (k + 1)) / (-Real.log α) +
          Real.log (max 1 (C * ((Fintype.card V : ℝ) * B_x +
            (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ))) / (-Real.log α)) ≤ t →
        ∀ i : V,
          ‖pushSumW P (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j) t i -
              networkAvg (fun j ↦ x (k + 1) j + γ⁻¹ • lam k j)‖ ≤ ε (k + 1) := by
  obtain ⟨α, hα, C₀, _, hrate⟩ := exists_pushSumW_geom_bound hP
  obtain ⟨B₀, hx₀⟩ := norm_x_bounded_of_summable hprob hsad hrun hsum₁
  set B_x : ℝ := max B₀ 1
  have hB_pos : 0 < B_x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx : ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x := fun k i ↦
    (hx₀ k i).trans (le_max_left _ _)
  set B_ε : ℝ := ∑' j : ℕ, ε j
  have hε : ∀ k : ℕ, ε (k + 1) ≤ B_ε := fun k ↦
    hsum₁.le_tsum (k + 1) fun j _ ↦ (hrun.eps_pos j).le
  have hBε_nn : 0 ≤ B_ε := tsum_nonneg fun j ↦ (hrun.eps_pos j).le
  set Q : ℝ := γ * Real.sqrt (Fintype.card V) * (B_x + B_ε)
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hrun.gamma_pos.le (Real.sqrt_nonneg _))
    (add_nonneg hB_pos.le hBε_nn)
  have hlam : ∀ k : ℕ, ‖lam k‖ ≤ (k : ℝ) * Q := fun k ↦
    lem_ylambdabound_of_bounded_x hrun hx hε k
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrate' : ∀ (u₀ : V → AgentSpace (p + m)) (t : ℕ) (i : V),
      ‖pushSumW P u₀ t i - networkAvg u₀‖ ≤ (C / 1) * α ^ t * ∑ j : V, ‖u₀ j‖ := fun u₀ t i ↦ by
    rw [div_one]
    refine (hrate u₀ t i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hα.1.le t))
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg (u₀ j))
  refine ⟨α, hα, C, hC_pos, B_x, hB_pos.le, Q, hQ, fun k t ht i ↦ ?_⟩
  have hneg_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα.2)
  set M_arg : ℝ := C * ((Fintype.card V : ℝ) * B_x +
    (k : ℝ) * Real.sqrt (Fintype.card V) * Q / γ)
  have hγ := hrun.gamma_pos
  have hM_pos : 0 < M_arg := by positivity
  have hdiv_le : Real.log (1 / ε (k + 1)) / (-Real.log α) +
      Real.log (M_arg / 1) / (-Real.log α) ≤
      Real.log (1 / ε (k + 1)) / (-Real.log α) +
        Real.log (max 1 M_arg) / (-Real.log α) := by
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hneg_pos.le) _
    rw [div_one]
    exact Real.log_le_log hM_pos (le_max_right 1 M_arg)
  exact lem_cons_comm_of_sum_rate hrun hα zero_lt_one hC_pos hx hlam hrate' k t
    ((Nat.ceil_mono hdiv_le).trans ht) i

end PushSumRate

/-! ### 4. Counterexamples to unguarded `m > 0` slack and unguarded `(α, β)` rate bounds -/

section Counterexamples

private lemma isCompatible_twoSymm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    IsCompatibleWeightMatrix (⟨fun i j : Fin 2 ↦ i ≠ j⟩) !![a, b; b, a] := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, a]
  have hnn : ∀ i j : Fin 2, 0 ≤ P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P, ha.le, hb.le]
  refine ⟨Matrix.mem_colStochastic.mpr ⟨hnn, ?_⟩,
    ⟨hnn, 1, Nat.one_pos, fun i j ↦ ?_⟩, fun i j hne hnot ↦ ?_⟩
  · ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hab, add_comm]
  · rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [ha, hb]
  · exact False.elim (hnot (mem_inNeighbors_iff.mpr ⟨hne.symm, hne⟩))

private lemma pushSumV_twoSymm {a b : ℝ} (hab : a + b = 1) :
    ∀ (t : ℕ) (i : Fin 2), pushSumV !![a, b; b, a] t i = 1
  | 0, _ => by simp [pushSumV_zero]
  | t + 1, i => by
    have ih := pushSumV_twoSymm hab t
    rw [pushSumV_succ, Fin.sum_univ_two, ih 0, ih 1, mul_one, mul_one]
    fin_cases i
    · simpa using hab
    · simpa [add_comm] using hab

private lemma pushSumU_twoSymm {d : ℕ} {a b : ℝ} (hab : a + b = 1) (m v₀ : AgentSpace d) :
    ∀ t : ℕ,
      pushSumU !![a, b; b, a] (fun i ↦ if i = 0 then m + v₀ else m - v₀) t 0 =
          m + ((a - b) ^ t) • v₀ ∧
        pushSumU !![a, b; b, a] (fun i ↦ if i = 0 then m + v₀ else m - v₀) t 1 =
          m - ((a - b) ^ t) • v₀
  | 0 => by simp [pushSumU_zero]
  | t + 1 => by
    obtain ⟨ih0, ih1⟩ := pushSumU_twoSymm hab m v₀ t
    rw [pushSumU_succ, pushSumU_succ, Fin.sum_univ_two, Fin.sum_univ_two, ih0, ih1]
    constructor <;> ext j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · calc a * (m j + (a - b) ^ t * v₀ j) + b * (m j - (a - b) ^ t * v₀ j)
          = (a + b) * m j + ((a - b) ^ t * (a - b)) * v₀ j := by ring
        _ = m j + (a - b) ^ (t + 1) * v₀ j := by rw [hab, one_mul, ← pow_succ]
    · calc b * (m j + (a - b) ^ t * v₀ j) + a * (m j - (a - b) ^ t * v₀ j)
          = (a + b) * m j - ((a - b) ^ t * (a - b)) * v₀ j := by ring
        _ = m j - (a - b) ^ (t + 1) * v₀ j := by rw [hab, one_mul, ← pow_succ]

private noncomputable def slackAdmmNext
    (A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1)) (b : Fin 2 → AgentSpace 1)
    (s : NetworkSpace (Fin 2) (1 + 1) × NetworkSpace (Fin 2) (1 + 1) ×
      NetworkSpace (Fin 2) (1 + 1) × NetworkSpace (Fin 2) 1) :
    NetworkSpace (Fin 2) (1 + 1) × NetworkSpace (Fin 2) (1 + 1) ×
      NetworkSpace (Fin 2) (1 + 1) × NetworkSpace (Fin 2) 1 :=
  let yk := s.2.1; let lk := s.2.2.1; let mk := s.2.2.2
  let xNext : NetworkSpace (Fin 2) (1 + 1) := toNetwork fun i ↦ if i = 0 then
    joinVec 0 (WithLp.toLp 2 ![max 0 (((yk 0) 1 - (lk 0) 1 - (mk 0) 0 + (b 0) 0) / 2)])
  else joinVec 0 (WithLp.toLp 2 ![max 0 ((yk 1) 1 - (lk 1) 1)])
  let yNext := exactYOpt 1 xNext lk
  (xNext, yNext, dcDualUpdate 1 xNext yNext lk, dcMuUpdateNet 1 A b xNext mk)

private lemma isDcXUpdate_counterex_opt (c : ℝ) (hc : c = 0 ∨ c = 1)
    (yi lami : AgentSpace (1 + 1)) (mui bi : AgentSpace 1) :
    let sOpt : ℝ := max 0 ((yi 1 - lami 1 + c * (bi 0 - mui 0)) / (1 + c ^ 2))
    IsDcXUpdate (fun _ ↦ 0) {(0 : AgentSpace 1)} (c • splitTail 1 1) (c • bi) 1 yi lami mui
      (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![sOpt])) := by
  intro sOpt; rw [isDcXUpdate_def]
  refine ⟨joinVec_mem_agentConstraintSet_iff.mpr ⟨rfl, mem_nonnegOrthant_iff.mpr fun j ↦ by
      fin_cases j; exact le_max_left _ _⟩, fun z hz ↦ ?_⟩
  rw [mem_agentConstraintSet_iff, Set.mem_singleton_iff, mem_nonnegOrthant_iff] at hz
  set u := (yi 1 - lami 1 + c * (bi 0 - mui 0)) / (1 + c ^ 2)
  have htz : (splitTail 1 1 z) 0 = z 1 := by rw [splitTail_apply]; rfl
  have hclamp : 0 ≤ (sOpt - u) * (z 1 - sOpt) := by
    rcases le_total u 0 with h | h
    · rw [show sOpt = 0 from max_eq_left h, sub_zero]; exact mul_nonneg (by linarith) (htz ▸ hz.2 0)
    · rw [show sOpt = u from max_eq_right h, sub_self, zero_mul]
  have hx0 : (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![sOpt])) 0 = 0 := by
    rw [← show Fin.castAdd 1 0 = 0 from rfl, ← splitHead_apply, splitHead_joinVec]; rfl
  have hx1 : (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![sOpt])) 1 = sOpt := by
    rw [← show Fin.natAdd 1 0 = 1 from rfl, ← splitTail_apply, splitTail_joinVec]; rfl
  have hz0 : z 0 = 0 := by rw [← show Fin.castAdd 1 0 = 0 from rfl, ← splitHead_apply, hz.1]; rfl
  have htx : (splitTail 1 1 (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![sOpt]))) 0 = sOpt := by
    rw [splitTail_joinVec]; rfl
  have hid : (sOpt - yi 1) * lami 1 + (1 / 2) * (sOpt - yi 1) ^ 2 +
        (c * sOpt - c * bi 0) * mui 0 + (1 / 2) * (c * sOpt - c * bi 0) ^ 2 -
        ((z 1 - yi 1) * lami 1 + (1 / 2) * (z 1 - yi 1) ^ 2 + (c * z 1 - c * bi 0) * mui 0 +
          (1 / 2) * (c * z 1 - c * bi 0) ^ 2) =
      -((1 + c ^ 2) / 2 * (z 1 - sOpt) ^ 2 + (1 + c ^ 2) * ((sOpt - u) * (z 1 - sOpt))) := by
    rcases hc with rfl | rfl <;> · dsimp only [u]; ring
  simp only [zero_add, smul_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Nat.reduceAdd,
    Fin.sum_univ_two, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, hx0, hx1, hz0, htx, htz]
  have hden : 0 ≤ (1 + c ^ 2) / 2 := by positivity
  have hden2 : 0 ≤ 1 + c ^ 2 := by positivity
  nlinarith [hden, hden2, sq_nonneg (z 1 - sOpt)]

/-- **Counterexample to literal Lemmas 2–3 (`L958-965`, `L1365`, `L1394`) for `m > 0`**:
on `V = Fin 2`, `p = 1`, `m = 1`, `r = 1`, `X_i = {0}` (`maxConstraintDiam X = 0`,
`maxConstraintNormBound X = 0`), `A_0(u, s) = s`, `A_1 = 0`, `b_0 = 1000`, `b_1 = 0` (feasible
saddle point `(x^*, y^*, 0, 0)` with `x^*_i = (0, 1000)`), `γ = 1`, `ε ≡ 1/2`, feasible `x⁰` with
`‖x⁰‖ = 1/64`, `y⁰ = λ⁰ = μ⁰ = 0`, exact `x`-update produces `‖x¹‖ = 500`, `‖x_0¹ - \overline{x}¹‖`
`= 250 > √2 * maxConstraintDiam X`, and push-sum at literal `L959` `t₀` violates `ε_1`-consensus. -/
theorem lem_cons_comm_slack_m_pos_counterexample :
    let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
    let fTilde : Fin 2 → AgentSpace 1 → ℝ := fun _ _ ↦ 0
    let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ {(0 : AgentSpace 1)}
    let A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1) :=
      fun i ↦ if i = 0 then splitTail 1 1 else 0
    let b : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (1000 : ℝ) else 0]
    let ε : ℕ → ℝ := fun _ ↦ 1 / 2
    StandingConvexProblem fTilde X ∧ IsCompatibleWeightMatrix G P ∧
      (∃ xStar yStar lamStar : NetworkSpace (Fin 2) (1 + 1),
        ∃ muStar : NetworkSpace (Fin 2) 1,
          IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar) ∧
      maxConstraintDiam X = 0 ∧ maxConstraintNormBound X = 0 ∧
      ∃ x y lam : ℕ → NetworkSpace (Fin 2) (1 + 1), ∃ mu : ℕ → NetworkSpace (Fin 2) 1,
        x 0 ∈ productConstraintSet X 1 ∧ ‖x 0‖ = 1 / 64 ∧
        y 0 = 0 ∧ lam 0 = 0 ∧ mu 0 = 0 ∧
        IsDcDistAdmmRun fTilde X A b 1 ε x y lam mu ∧
        ‖x 1 0 - networkMeanVec (x 1)‖ = 250 ∧
        Real.sqrt 2 * maxConstraintDiam X < ‖x 1 0 - networkMeanVec (x 1)‖ ∧
        Real.sqrt 2 * (maxConstraintDiam X + ‖x 0‖) < ‖x 1‖ ∧
        let t₀ : ℕ := Nat.ceil
          (Real.log (1 / ε 1) / (-Real.log (3 / 4)) +
            Real.log (8 * ((maxConstraintDiam X + ‖x 0‖) * 2) / (1 / 4)) / (-Real.log (3 / 4)))
        ε 1 < ‖pushSumW P (fun i ↦ x 1 i + (1 : ℝ)⁻¹ • lam 0 i) t₀ 0 -
          networkAvg (fun i ↦ x 1 i + (1 : ℝ)⁻¹ • lam 0 i)‖ := by
  dsimp only
  let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
  let fTilde : Fin 2 → AgentSpace 1 → ℝ := fun _ _ ↦ 0
  let X : Fin 2 → Set (AgentSpace 1) := fun _ ↦ {(0 : AgentSpace 1)}
  let A : Fin 2 → (AgentSpace (1 + 1) →L[ℝ] AgentSpace 1) :=
    fun i ↦ if i = 0 then splitTail 1 1 else 0
  let b : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (1000 : ℝ) else 0]
  let ε : ℕ → ℝ := fun _ ↦ 1 / 2
  have hprob : StandingConvexProblem fTilde X := ⟨fun _ ↦ Set.singleton_nonempty 0,
    fun _ ↦ isClosed_singleton, fun _ ↦ Bornology.isBounded_singleton,
    fun _ ↦ convex_singleton 0, fun _ ↦ convexOn_const 0 convex_univ⟩
  have hP : IsCompatibleWeightMatrix G P :=
    isCompatible_twoSymm (by norm_num) (by norm_num) (by norm_num)
  let xStar : NetworkSpace (Fin 2) (1 + 1) :=
    replicateVec (Fin 2) (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![1000]))
  have hxStar_mem : xStar ∈ productConstraintSet X 1 := mem_productConstraintSet_iff.mpr fun _ ↦ by
    dsimp only [xStar]; rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff]
    exact ⟨rfl, mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num⟩
  have hyStar_mem : xStar ∈ epsConsensusSet 0 := replicateVec_mem_epsConsensusSet le_rfl _
  have hAx_star : blockDiag A xStar = toNetwork b := by
    ext i j; fin_cases j; fin_cases i
    · have h0 : splitTail 1 1 (joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![1000])) =
          WithLp.toLp 2 ![1000] := splitTail_joinVec _ _
      simp [A, b, xStar, blockDiag_apply, toNetwork_apply, replicateVec_apply, h0]
    · simp [A, b, xStar, blockDiag_apply, toNetwork_apply]
  have hsad : IsDcSaddlePoint fTilde X A b xStar xStar 0 0 := by
    refine ⟨hxStar_mem, hyStar_mem, fun _ _ ↦ by simp [dcLag_def, networkExtendedObj_of_mem
        hxStar_mem, epsConsensusIndicator_of_mem hyStar_mem, hAx_star], fun x' y' ↦ ?_⟩
    rw [dcLag_def, networkExtendedObj_of_mem hxStar_mem, epsConsensusIndicator_of_mem hyStar_mem]
    by_cases hx' : x' ∈ productConstraintSet X 1
    · by_cases hy' : y' ∈ epsConsensusSet 0
      · simp [dcLag_def, networkExtendedObj_of_mem hx', epsConsensusIndicator_of_mem hy',
          networkFiniteObj_apply, fTilde]
      · rw [dcLag_def, networkExtendedObj_of_mem hx', epsConsensusIndicator_of_notMem hy',
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [dcLag_def, networkExtendedObj_of_notMem hx',
        EReal.top_add_of_ne_bot (epsConsensusIndicator_def .. ▸
          VariationalAnalysis.charIndicator_ne_bot _ _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hdiam : maxConstraintDiam X = 0 := le_antisymm (maxConstraintDiam_le le_rfl fun _ x hx y hy ↦
    by simp only [X, Set.mem_singleton_iff] at hx hy; simp [hx, hy]) (maxConstraintDiam_nonneg X)
  have hnorm : maxConstraintNormBound X = 0 := le_antisymm (maxConstraintNormBound_le le_rfl
    hprob.constraint_nonempty fun _ x hx ↦ by simp only [X, Set.mem_singleton_iff] at hx; simp [hx])
    (maxConstraintNormBound_nonneg hprob.constraint_nonempty hprob.constraint_bounded)
  let seq := fun k ↦ (slackAdmmNext A b)^[k] (0, 0, 0, 0)
  let x0Init : NetworkSpace (Fin 2) (1 + 1) :=
    toNetwork ![joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![1 / 64]), 0]
  let x : ℕ → NetworkSpace (Fin 2) (1 + 1) := fun k ↦ if k = 0 then x0Init else (seq k).1
  let y := fun k ↦ (seq k).2.1; let lam := fun k ↦ (seq k).2.2.1; let mu := fun k ↦ (seq k).2.2.2
  have hx0_mem : x 0 ∈ productConstraintSet X 1 := mem_productConstraintSet_iff.mpr <|
    Fin.forall_fin_two.mpr ⟨by
      rw [show x 0 0 = joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![1 / 64]) by simp [x, x0Init],
        joinVec_mem_agentConstraintSet_iff]
      exact ⟨rfl, mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num⟩, by
      rw [show x 0 1 = 0 by simp [x, x0Init], mem_agentConstraintSet_iff, map_zero, map_zero]
      exact ⟨rfl, zero_mem_nonnegOrthant 1⟩⟩
  have hx0_norm : ‖x 0‖ = 1 / 64 := by
    have hsq : ‖x 0‖ ^ 2 = (1 / 64 : ℝ) ^ 2 := by
      rw [network_norm_sq, Fin.sum_univ_two,
        show x 0 0 = joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![1 / 64]) by simp [x, x0Init],
        show x 0 1 = 0 by simp [x, x0Init], norm_zero, zero_pow two_ne_zero, add_zero,
        norm_sq_joinVec, norm_zero, zero_pow two_ne_zero, zero_add,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
    nlinarith [norm_nonneg (x 0)]
  have hrun : IsDcDistAdmmRun fTilde X A b 1 ε x y lam mu := by
    refine ⟨one_pos, fun _ ↦ by norm_num [ε], rfl, fun k i ↦ ?_, fun k ↦ ?_,
      fun k ↦ by simp [lam, x, y, seq, Function.iterate_succ_apply', slackAdmmNext],
      fun k ↦ by simp [mu, x, seq, Function.iterate_succ_apply', slackAdmmNext]⟩
    · fin_cases i
      · have h := isDcXUpdate_counterex_opt 1 (Or.inr rfl) (y k 0) (lam k 0) (mu k 0) (b 0)
        rw [one_smul, one_smul, show ((y k 0) 1 - (lam k 0) 1 + 1 * ((b 0) 0 - (mu k 0) 0)) /
          (1 + 1 ^ 2) = ((y k 0) 1 - (lam k 0) 1 - (mu k 0) 0 + (b 0) 0) / 2 by ring] at h
        simpa [x, y, lam, mu, seq, Function.iterate_succ_apply', slackAdmmNext, A] using h
      · have h := isDcXUpdate_counterex_opt 0 (Or.inl rfl) (y k 1) (lam k 1) (mu k 1) (b 1)
        have hb1 : b 1 = 0 := by ext j; fin_cases j; simp [b]
        rw [show (0 : ℝ) • splitTail 1 1 = 0 by ext z; simp,
          show (0 : ℝ) • b 1 = 0 from zero_smul ℝ _,
          show ((y k 1) 1 - (lam k 1) 1 + 0 * ((b 1) 0 - (mu k 1) 0)) /
            (1 + 0 ^ 2) = (y k 1) 1 - (lam k 1) 1 by ring] at h
        simpa [x, y, lam, mu, seq, Function.iterate_succ_apply', slackAdmmNext, A, hb1] using h
    · have hy_eq : y (k + 1) = exactYOpt 1 (x (k + 1)) (lam k) := by
        simp [y, x, lam, seq, Function.iterate_succ_apply', slackAdmmNext]
      rw [isEpsConsensusOutput_def, hy_eq]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;> simp [exactYOpt_def, replicateVec_apply, ε]
  have hx10 : x 1 0 = joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![500]) := by
    simp only [x, Nat.one_ne_zero, ↓reduceIte, seq, Function.iterate_one, slackAdmmNext,
      toNetwork_apply, PiLp.zero_apply]; congr 2; ext j; fin_cases j; simp [b]; norm_num
  have hx11 : x 1 1 = 0 := by
    rw [← joinVec_split (x 1 1), show x 1 1 = joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![0]) by
        simp [x, seq, slackAdmmNext],
      splitHead_joinVec, splitTail_joinVec, ← joinVec_split (0 : AgentSpace (1 + 1)), map_zero,
      map_zero]; congr 1; ext j; fin_cases j; simp
  let mVec : AgentSpace (1 + 1) := joinVec (0 : AgentSpace 1) (WithLp.toLp 2 ![250])
  have hmean : networkMeanVec (x 1) = mVec := by
    rw [networkMeanVec_def, Fin.sum_univ_two, hx10, hx11, add_zero, ← joinVec_split (_ • _),
      map_smul, map_smul, splitHead_joinVec, splitTail_joinVec, smul_zero]
    congr 1; ext j; fin_cases j; simp; norm_num
  have hdiff_norm : ‖x 1 0 - networkMeanVec (x 1)‖ = 250 := by
    nlinarith [norm_nonneg (x 1 0 - networkMeanVec (x 1)), show ‖x 1 0 - networkMeanVec (x 1)‖ ^ 2 =
      250 ^ 2 by rw [hmean, norm_sq_eq_split, map_sub, map_sub, hx10, splitHead_joinVec,
        splitHead_joinVec, splitTail_joinVec, splitTail_joinVec, sub_self, norm_zero, sq, mul_zero,
        zero_add, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]; norm_num]
  have hx1_norm : ‖x 1‖ = 500 := by
    nlinarith [norm_nonneg (x 1), show ‖x 1‖ ^ 2 = 500 ^ 2 by
      rw [network_norm_sq, Fin.sum_univ_two, hx11, norm_zero, zero_pow two_ne_zero, add_zero,
        hx10, norm_sq_joinVec, norm_zero, zero_pow two_ne_zero, zero_add,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp]
  refine ⟨hprob, hP, ⟨xStar, xStar, 0, 0, hsad⟩, hdiam, hnorm, x, y, lam, mu,
    hx0_mem, hx0_norm, rfl, rfl, rfl, hrun, hdiff_norm, ?_, ?_, ?_⟩
  · rw [hdiam, mul_zero, hdiff_norm]; norm_num
  · have hrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdiam, hx0_norm, hx1_norm, zero_add]; nlinarith
  · set t₀ : ℕ := Nat.ceil (Real.log (1 / ε 1) / (-Real.log (3 / 4)) +
      Real.log (8 * ((maxConstraintDiam X + ‖x 0‖) * 2) / (1 / 4)) / (-Real.log (3 / 4)))
    have ht₀_le : t₀ ≤ 3 := Nat.ceil_le.mpr <| by
      rw [hdiam, hx0_norm]
      have hneg : 0 < -Real.log (3 / 4) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
      have hle : Real.log 2 ≤ 3 * Real.log (4 / 3) := by
        rw [show (3 : ℝ) * Real.log (4 / 3) = ((3 : ℕ) : ℝ) * Real.log (4 / 3) by norm_num,
          ← Real.log_pow]; exact Real.log_le_log (by norm_num) (by norm_num)
      have hlog1 : Real.log (8 * ((0 + (1 / 64 : ℝ)) * 2) / (1 / 4)) = 0 := by
        rw [show (8 : ℝ) * ((0 + (1 / 64 : ℝ)) * 2) / (1 / 4) = 1 by norm_num, Real.log_one]
      rw [hlog1, zero_div, add_zero, show (1 / ε 1 : ℝ) = 2 by norm_num [ε], div_le_iff₀ hneg,
        show -Real.log (3 / 4) = Real.log (4 / 3) by rw [← Real.log_inv]; norm_num]
      exact_mod_cast hle
    let u₀ : Fin 2 → AgentSpace (1 + 1) := fun i ↦ x 1 i + (1 : ℝ)⁻¹ • lam 0 i
    have hmVec_add : mVec + mVec = x 1 0 := by
      rw [← joinVec_split (mVec + mVec), map_add, map_add, hx10]
      simp only [mVec, splitHead_joinVec, splitTail_joinVec, add_zero]
      congr 1; ext j; fin_cases j; simp; norm_num
    have hu₀ : u₀ = fun i ↦ if i = 0 then mVec + mVec else mVec - mVec := by
      ext i j; fin_cases i <;>
        simp [u₀, show (lam 0 : NetworkSpace (Fin 2) (1 + 1)) = 0 from rfl, hmVec_add, hx11]
    have havg : networkAvg u₀ = mVec := by
      rw [networkAvg_def, hu₀, Fin.sum_univ_two]; simp only [↓reduceIte, Fin.isValue, one_ne_zero]
      rw [show (mVec + mVec) + (mVec - mVec) = (2 : ℝ) • mVec by module, smul_smul]; norm_num
    have hw : pushSumW P u₀ t₀ 0 - networkAvg u₀ = ((1 / 2 : ℝ) ^ t₀) • mVec := by
      rw [pushSumW_def, pushSumV_twoSymm (by norm_num) t₀ 0, inv_one, one_smul]
      conv_lhs => rw [hu₀, (pushSumU_twoSymm (by norm_num) mVec mVec t₀).1, ← hu₀, havg]
      norm_num
    have hmVec_norm : ‖mVec‖ = 250 := by
      nlinarith [norm_nonneg mVec, show ‖mVec‖ ^ 2 = 250 ^ 2 by
        rw [norm_sq_joinVec, norm_zero, zero_pow two_ne_zero, zero_add,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp]
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), hmVec_norm]
    linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht₀_le]

/-- **Counterexample to unguarded `α ≤ 1 - 1 / n ^ n`, `β ≥ 1 / n ^ n` rate in Lemma 3
(`L964`, `L1387`)**: on `V = Fin 2` (`n = 2`), complete 2-cycle `G`, and compatible matrix
`P = !![15/16, 1/16; 1/16, 15/16]`, push-sum contracts at rate `7/8 > 3/4 = 1 - 1/2^2`, so at
`t = 30` the consensus error strictly exceeds `(8 * √2 * α^t / β) * ‖toNetwork u₀‖` for every
`α ∈ (0, 1 - 1/2^2]` and `β ≥ 1/2^2`. -/
theorem lem_cons_comm_rate_counterexample :
    let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(15 / 16 : ℝ), 1 / 16; 1 / 16, 15 / 16]
    let u₀ : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1]
    IsCompatibleWeightMatrix G P ∧ networkAvg u₀ = 0 ∧
      ∀ α β : ℝ, α ∈ Set.Ioc (0 : ℝ) (1 - 1 / (2 : ℝ) ^ 2) → 1 / (2 : ℝ) ^ 2 ≤ β →
        ∃ t : ℕ, (8 * Real.sqrt 2 * α ^ t / β) * ‖toNetwork u₀‖ <
          ‖pushSumW P u₀ t 0 - networkAvg u₀‖ := by
  dsimp only
  let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(15 / 16 : ℝ), 1 / 16; 1 / 16, 15 / 16]
  let u₀ : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1]
  have hP : IsCompatibleWeightMatrix G P :=
    isCompatible_twoSymm (by norm_num) (by norm_num) (by norm_num)
  have havg : networkAvg u₀ = 0 := by
    rw [networkAvg_def, Fin.sum_univ_two]; ext j; fin_cases j; simp [u₀]
  have hu₀_norm : ‖toNetwork u₀‖ = Real.sqrt 2 := by
    have hsq : ‖toNetwork u₀‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [network_norm_sq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp [u₀, EuclideanSpace.norm_sq_eq]; norm_num
    nlinarith [norm_nonneg (toNetwork u₀), Real.sqrt_nonneg 2]
  refine ⟨hP, havg, fun α β hα hβ ↦ ⟨30, ?_⟩⟩
  have hu₀_split : u₀ = fun i ↦ if i = 0 then 0 + u₀ 0 else 0 - u₀ 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u₀]
  have hu00_norm : ‖u₀ 0‖ = 1 := by
    nlinarith [norm_nonneg (u₀ 0),
      show ‖u₀ 0‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [u₀]]
  have hpushW : ‖pushSumW P u₀ 30 0 - networkAvg u₀‖ = (7 / 8 : ℝ) ^ 30 := by
    rw [havg, sub_zero, pushSumW_def, pushSumV_twoSymm (by norm_num) 30 0, inv_one, one_smul,
      hu₀_split, (pushSumU_twoSymm (by norm_num) 0 (u₀ 0) 30).1, zero_add, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu00_norm, mul_one]; norm_num
  have hpow : α ^ 30 ≤ (3 / 4 : ℝ) ^ 30 := pow_le_pow_left₀ hα.1.le (by linarith [hα.2]) 30
  have hrhs_eq : (8 * Real.sqrt 2 * α ^ 30 / β) * ‖toNetwork u₀‖ = 16 * α ^ 30 / β := by
    rw [hu₀_norm, show (8 * Real.sqrt 2 * α ^ 30 / β) * Real.sqrt 2 =
      8 * (Real.sqrt 2 ^ 2) * α ^ 30 / β by ring, Real.sq_sqrt (by norm_num)]; ring
  rw [hpushW, hrhs_eq]
  exact lt_of_le_of_lt (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith)) (by norm_num)
end Counterexamples
end Papers.arxiv_2003_13742
