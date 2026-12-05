module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, and
   Amir G. Aghdam, "Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
   Linear Quadratic Mean-Field Teams", arXiv:2012.00260 (v1), https://arxiv.org/abs/2012.00260.
   Original paper copyright (c) 2020 Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2012_00260.NearOptimality

/-!
# Exact Performance Discrepancy Identity and Lyapunov Trace Evaluation

Formalization of the exact aggregate LQR completion-of-squares gap and the unconditional
quadratic/Lyapunov performance discrepancy formulas for Baharloo, Arabneydi, and Aghdam,
*Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic
Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **Aggregate LQR completion-of-squares cost gap**:
  `Papers.arxiv_2012_00260.agg_lqr_gap_of_strategy`.
- **Exact performance discrepancy and Lyapunov trace evaluation (general $D^0_t$)**:
  `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_hatQ`,
  `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_trace_hatM`,
  `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_nonneg`.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III:
  - `\label{Lemma: Error cost function}` (lines 345–361):
    `teamCost_sub_optimalTeamCost_eq_hatQ` (exact discrepancy in terms of $\hat{Q}_t$ for general
    $D^0_t$; specialized to $\tilde{Q}_t$ when $D^0_t = 0$ in `MainTheorems.lean`).
  - `\label{eq: delta J}`, `\label{eq:lyapunov}` (lines 601–625):
    `teamCost_sub_optimalTeamCost_eq_trace_hatM` and `teamCost_sub_optimalTeamCost_nonneg`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

section AggregateAndPerformanceGap

variable {Ω dx du : Type*} [MeasurableSpace Ω] [Fintype dx] [Fintype du] [DecidableEq du]

omit [MeasurableSpace Ω] [DecidableEq du] in
private lemma ensembleMean_followerRollout_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (hn : 0 < n) (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ)
    (u : ℕ → Fin n → Ω → du → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ensembleMean (fun i ↦ followerRollout M prim u0 u (t + 1) i ω) =
      M.a t *ᵥ ensembleMean (fun i ↦ followerRollout M prim u0 u t i ω) +
      M.b t *ᵥ ensembleMean (fun i ↦ u t i ω) +
      M.d t *ᵥ ensembleMean (fun i ↦ followerRollout M prim u0 u t i ω) +
      M.e t *ᵥ leaderRollout M prim u0 u t ω +
      ensembleMean (fun i ↦ prim.w t i ω) := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext r
  simp only [ensembleMean_apply, followerRollout_succ M prim u0 u ht, Pi.add_apply,
    Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
  have hsumA : ∀ (A : Matrix dx dx ℝ) (f : Fin n → dx → ℝ),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ c : dx, A r c * f i c =
        ∑ c : dx, A r c * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i c) := fun A f ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
  have hsumB : ∀ (B : Matrix dx du ℝ) (f : Fin n → du → ℝ),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ c : du, B r c * f i c =
        ∑ c : du, B r c * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i c) := fun B f ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
  have hconst : ∀ x : ℝ, (n : ℝ)⁻¹ * ∑ _ : Fin n, x = x := fun x ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hnNe, one_mul]
  simp only [hsumA (M.a t), hsumB (M.b t), hconst]

omit [MeasurableSpace Ω] in
private lemma ensembleMean_optFollowerControl_eq (M : LeaderFollowerModel dx du) {n : ℕ}
    (hn : 0 < n) (prim : PrimitiveVars Ω dx n) (T t : ℕ) (ω : Ω) :
    ensembleMean (fun i ↦ optFollowerControl M prim T t i ω) =
      M.barL21 T t *ᵥ optLeaderState M prim T t ω +
        M.barL22 T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω) := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext r
  simp only [ensembleMean_apply, optFollowerControl_def, Pi.add_apply, Finset.sum_add_distrib,
    mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
    ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul, Matrix.sub_mulVec]
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (M.breveL T t *ᵥ optFollowerState M prim T t i ω) r =
      (M.breveL T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω)) r := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [← Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Pi.sub_apply]; ring

omit [MeasurableSpace Ω] in
private lemma ensembleMean_propFollowerControl_eq (M : LeaderFollowerModel dx du) {n : ℕ}
    (hn : 0 < n) (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) :
    ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω) =
      M.breveL T t *ᵥ ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω) +
        M.barL21 T t *ᵥ propLeaderState M prim T μx t ω +
        (M.barL22 T t - M.breveL T t) *ᵥ approxZ M prim T μx t ω := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext r
  simp only [ensembleMean_apply, propFollowerControl_apply M prim T μx ht, Pi.add_apply,
    Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
    ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul]
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (M.breveL T t *ᵥ propFollowerState M prim T μx t i ω) r =
      (M.breveL T t *ᵥ ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω)) r := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [← Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]

private lemma measurable_sumElim_vec {α β γ : Type*} [MeasurableSpace α]
    {f : α → β → ℝ} {g' : α → γ → ℝ}
    (hf : Measurable f) (hg' : Measurable g') : Measurable fun v ↦ Sum.elim (f v) (g' v) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rcases k with k | k
  · exact (measurable_pi_apply k).comp hf
  · exact (measurable_pi_apply k).comp hg'

/-- Exact aggregate LQR completion-of-squares cost difference between any admissible
decentralized strategy `g` and the centralized optimal strategy. -/
theorem agg_lqr_gap_of_strategy {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    (g : DecentralizedStrategy dx du n) (hg : IsAdmissibleStrategy P M prim T g) :
    (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
        (Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)))) ∂P) -
    (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) ∂P) =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)) +
          Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ
            Sum.elim (closedLoopLeaderState M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
        (Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ
          (Sum.elim (closedLoopLeaderControl M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)) +
            Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ
              Sum.elim (closedLoopLeaderState M prim g t ω)
                (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω)))) ∂P := by
  let yG : ℕ → Ω → (dx ⊕ dx) → ℝ := fun t ω ↦ Sum.elim (closedLoopLeaderState M prim g t ω)
    (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))
  let uG : ℕ → Ω → (du ⊕ du) → ℝ := fun t ω ↦ Sum.elim (closedLoopLeaderControl M prim g t ω)
    (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))
  let yS : ℕ → Ω → (dx ⊕ dx) → ℝ := fun t ω ↦ Sum.elim (optLeaderState M prim T t ω)
    (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))
  let uS : ℕ → Ω → (du ⊕ du) → ℝ := fun t ω ↦ Sum.elim (optLeaderControl M prim T t ω)
    (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))
  let eta : ℕ → Ω → (dx ⊕ dx) → ℝ := fun t ω ↦
    Sum.elim (prim.w0 t ω) (ensembleMean (fun i ↦ prim.w t i ω))
  have hy1 : yG 1 = yS 1 := by
    funext ω; ext (k | k) <;> simp [yG, yS]
  have hQ : ∀ t ∈ Finset.Icc 1 T, (M.barQ t).PosSemidef := fun t ht ↦ (hPos.2 t ht).2.1
  have hR : ∀ t ∈ Finset.Icc 1 T, (M.barR t).PosDef := fun t ht ↦ M.posDef_barR hPos ht
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hLpEta : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ k, MemLp (fun ω ↦ eta t ω k) 2 P := fun t ht k ↦ by
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    rcases k with k | k
    · exact (hw0 t htIcc).1 k
    · exact memLp_ensembleMean (fun i ↦ (hw t htIcc i).1) k
  have hMeanEta : ∀ t ∈ Finset.Icc 1 (T - 1), vecMean P (eta t) = 0 := fun t ht ↦ by
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    ext (k | k)
    · simpa [eta, vecMean_apply] using congrFun (hw0 t htIcc).2 k
    · have hm := vecMean_ensembleMean hn.ne'
        (fun i k' ↦ ((hw t htIcc i).1 k').integrable one_le_two) (fun i ↦ (hw t htIcc i).2.1)
      simpa [eta, vecMean_apply] using congrFun hm k
  have hStepG : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω,
      yG (t + 1) ω = M.barA t *ᵥ yG t ω + M.barB t *ᵥ uG t ω + eta t ω := by
    intro t ht ω; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hF := ensembleMean_followerRollout_succ M hn prim (closedLoopLeaderControl M prim g)
      (fun s i ω' ↦ closedLoopFollowerControl M prim g s i ω') ht1 ω
    ext (k | k)
    · simp only [yG, uG, eta, LeaderFollowerModel.barA_def, LeaderFollowerModel.barB_def,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl, Pi.add_apply,
        closedLoopLeaderState_succ M prim g ht1 ω]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring
    · simp only [yG, uG, eta, LeaderFollowerModel.barA_def, LeaderFollowerModel.barB_def,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_inr, Pi.add_apply,
        Matrix.add_mulVec, closedLoopLeaderState_eq_leaderRollout M prim g,
        closedLoopFollowerState_eq_followerRollout M prim g, hF]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring
  have hStepS : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω,
      yS (t + 1) ω = M.barA t *ᵥ yS t ω + M.barB t *ᵥ uS t ω + eta t ω := by
    intro t ht ω; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hF := ensembleMean_followerRollout_succ M hn prim (optLeaderControl M prim T)
      (fun s i ω' ↦ optFollowerControl M prim T s i ω') ht1 ω
    simp_rw [← optLeaderState_eq_leaderRollout, ← optFollowerState_eq_followerRollout] at hF
    ext (k | k)
    · simp only [yS, uS, eta, LeaderFollowerModel.barA_def, LeaderFollowerModel.barB_def,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl, Pi.add_apply,
        optLeaderState_succ M prim T ht1 ω]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring
    · simp only [yS, uS, eta, LeaderFollowerModel.barA_def, LeaderFollowerModel.barB_def,
        Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_inr, Pi.add_apply,
        Matrix.add_mulVec, hF]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring
  have hLpUG : ∀ t ∈ Finset.Icc 1 T, ∀ j, MemLp (fun ω ↦ uG t ω j) 2 P := fun t ht j ↦ by
    rcases (isAdmissibleStrategy_iff P M prim T g).mp hg t ht with ⟨_, _, hU0, hU⟩
    rcases j with j | j
    · exact hU0 j
    · exact memLp_ensembleMean (fun i ↦ hU i) j
  have hLpYG1 : ∀ k, MemLp (fun ω ↦ yG 1 ω k) 2 P := fun k ↦ by
    rcases k with k | k
    · simpa [yG] using hx0 k
    · simpa [yG] using memLp_ensembleMean (fun i ↦ (hx i).1) k
  have hLpYG : ∀ t ∈ Finset.Icc 1 T, ∀ k, MemLp (fun ω ↦ yG t ω k) 2 P := fun t ht k ↦
    memLp_of_linear_step_Icc M.barA
      (fun s hs ω ↦ by ext k'; rw [hStepG s hs ω]; simp only [Pi.add_apply]; ring) hLpYG1
      (fun s hs k' ↦ (memLp_mulVec (M.barB s) (hLpUG s (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩)) k').add
        (hLpEta s hs k')) ht k
  have hLpYS : ∀ t ∈ Finset.Icc 1 T, ∀ k, MemLp (fun ω ↦ yS t ω k) 2 P := fun t ht k ↦ by
    rcases memLp_opt_all M prim hNoiseAll ht with ⟨hL, hF, _, _⟩
    rcases k with k | k
    · exact hL k
    · exact memLp_ensembleMean hF k
  have hLpUS : ∀ t ∈ Finset.Icc 1 T, ∀ j, MemLp (fun ω ↦ uS t ω j) 2 P := fun t ht j ↦ by
    rcases memLp_opt_all M prim hNoiseAll ht with ⟨_, _, hV0, hV⟩
    rcases j with j | j
    · exact hV0 j
    · exact memLp_ensembleMean (fun i ↦ hV i) j
  have hUncorrG : ∀ t ∈ Finset.Icc 1 (T - 1),
      IsVecUncorrelated P (yG t) (eta t) ∧ IsVecUncorrelated P (uG t) (eta t) := by
    intro t ht
    rcases closedLoop_factors_pastIdx M prim g
      (fun s hs ↦ ((isAdmissibleStrategy_iff P M prim T g).mp hg s hs).1)
      (fun s hs ↦ ((isAdmissibleStrategy_iff P M prim T g).mp hg s hs).2.1) ht with
      ⟨f0, fF, fu0, fu, hf0, hfF, hfu0, hfu, hEq0, hEqF, hEqu0, hEqu⟩
    rcases stepNoise_factors_stepIdx prim ht with ⟨fw0, fw, hfw0, hfw, hEqw0, hEqw⟩
    have hEqF' : ∀ ω, (fun i ↦ closedLoopFollowerState M prim g t i ω) =
        fF (restrictPrim prim T (pastIdx T n t) ω) := fun ω ↦ congrFun hEqF ω
    have hEqu' : ∀ ω, (fun i ↦ closedLoopFollowerControl M prim g t i ω) =
        fu (restrictPrim prim T (pastIdx T n t) ω) := fun ω ↦ congrFun hEqu ω
    have hEqw' : ∀ ω, (fun i ↦ prim.w t i ω) =
        fw (restrictPrim prim T (stepIdx T n t) ω) := fun ω ↦ congrFun hEqw ω
    have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
    have hEtaF : eta t = (fun v ↦ Sum.elim (fw0 v) (ensembleMean (fw v))) ∘
        restrictPrim prim T (stepIdx T n t) := by
      funext ω; simp [eta, hEqw0, hEqw']
    have hEtaM : Measurable fun v ↦ Sum.elim (fw0 v) (ensembleMean (fw v)) :=
      measurable_sumElim_vec hfw0 (measurable_ensembleMean.comp hfw)
    have hyGF : yG t = (fun v ↦ Sum.elim (f0 v) (ensembleMean (fF v))) ∘
        restrictPrim prim T (pastIdx T n t) := by
      funext ω; simp [yG, hEq0, hEqF']
    have huGF : uG t = (fun v ↦ Sum.elim (fu0 v) (ensembleMean (fu v))) ∘
        restrictPrim prim T (pastIdx T n t) := by
      funext ω; simp [uG, hEqu0, hEqu']
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    refine ⟨?_, ?_⟩
    · rw [hyGF, hEtaF]
      exact (hInd.comp (measurable_sumElim_vec hf0 (measurable_ensembleMean.comp hfF))
        hEtaM).isVecUncorrelated (fun k ↦ by simpa [hyGF] using hLpYG t htIcc k)
        (fun k ↦ by simpa [hEtaF] using hLpEta t ht k)
    · rw [huGF, hEtaF]
      exact (hInd.comp (measurable_sumElim_vec hfu0 (measurable_ensembleMean.comp hfu))
        hEtaM).isVecUncorrelated (fun j ↦ by simpa [huGF] using hLpUG t htIcc j)
        (fun k ↦ by simpa [hEtaF] using hLpEta t ht k)
  have hUncorrS : ∀ t ∈ Finset.Icc 1 (T - 1),
      IsVecUncorrelated P (yS t) (eta t) ∧ IsVecUncorrelated P (uS t) (eta t) := by
    intro t ht
    rcases opt_factors_pastIdx M prim ht with ⟨f0, fF, hf0, hfF, hEq0, hEqF⟩
    rcases stepNoise_factors_stepIdx prim ht with ⟨fw0, fw, hfw0, hfw, hEqw0, hEqw⟩
    have hEqF' : ∀ ω, (fun i ↦ optFollowerState M prim T t i ω) =
        fF (restrictPrim prim T (pastIdx T n t) ω) := fun ω ↦ congrFun hEqF ω
    have hEqw' : ∀ ω, (fun i ↦ prim.w t i ω) =
        fw (restrictPrim prim T (stepIdx T n t) ω) := fun ω ↦ congrFun hEqw ω
    have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
    have hEtaF : eta t = (fun v ↦ Sum.elim (fw0 v) (ensembleMean (fw v))) ∘
        restrictPrim prim T (stepIdx T n t) := by
      funext ω; simp [eta, hEqw0, hEqw']
    have hEtaM : Measurable fun v ↦ Sum.elim (fw0 v) (ensembleMean (fw v)) :=
      measurable_sumElim_vec hfw0 (measurable_ensembleMean.comp hfw)
    have hySF : yS t = (fun v ↦ Sum.elim (f0 v) (ensembleMean (fF v))) ∘
        restrictPrim prim T (pastIdx T n t) := by
      funext ω; simp [yS, hEq0, hEqF']
    have huSF : uS t = ((fun v ↦
        -Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ v) ∘
          fun v ↦ Sum.elim (f0 v) (ensembleMean (fF v))) ∘ restrictPrim prim T (pastIdx T n t) := by
      funext ω
      have hm := ensembleMean_optFollowerControl_eq M hn prim T t ω
      have hGain : -Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) =
          M.barL T t := rfl
      simp only [Function.comp_apply, hGain, M.barL_eq_fromBlocks]
      ext (j | j)
      · simp [uS, optLeaderControl_def, hEq0, hEqF', Matrix.fromBlocks_mulVec]
      · dsimp only [uS, Sum.elim_inr]
        rw [hm, hEq0, hEqF']
        simp [Matrix.fromBlocks_mulVec]
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    refine ⟨?_, ?_⟩
    · rw [hySF, hEtaF]
      exact (hInd.comp (measurable_sumElim_vec hf0 (measurable_ensembleMean.comp hfF))
        hEtaM).isVecUncorrelated (fun k ↦ by simpa [hySF] using hLpYS t htIcc k)
        (fun k ↦ by simpa [hEtaF] using hLpEta t ht k)
    · rw [huSF, hEtaF]
      exact (hInd.comp ((measurable_mulVec _).comp
        (measurable_sumElim_vec hf0 (measurable_ensembleMean.comp hfF))) hEtaM).isVecUncorrelated
        (fun j ↦ by simpa [huSF] using hLpUS t htIcc j)
        (fun k ↦ by simpa [hEtaF] using hLpEta t ht k)
  have hCompG := stochastic_lqr_completion_of_squares hT M.barA M.barB hQ hR hStepG
    hLpYG hLpUG hLpEta hMeanEta (fun t ht ↦ (hUncorrG t ht).1) (fun t ht ↦ (hUncorrG t ht).2)
  have hCompS := stochastic_lqr_completion_of_squares hT M.barA M.barB hQ hR hStepS
    hLpYS hLpUS hLpEta hMeanEta (fun t ht ↦ (hUncorrS t ht).1) (fun t ht ↦ (hUncorrS t ht).2)
  have hGainNeg : ∀ t : ℕ,
      Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) = -M.barL T t :=
    fun t ↦ by rw [LeaderFollowerModel.barL_def, neg_neg]
  have hOptZero : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      uS t ω + Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t)
        (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ yS t ω = 0 := by
    intro t _ ω
    rw [← LeaderFollowerModel.barM_def, hGainNeg, Matrix.neg_mulVec, M.barL_eq_fromBlocks]
    have hm := ensembleMean_optFollowerControl_eq M hn prim T t ω
    ext (j | j)
    · simp [uS, yS, optLeaderControl_def, Matrix.fromBlocks_mulVec]
    · dsimp only [uS, yS, Sum.elim_inl, Sum.elim_inr]
      rw [hm]
      simp [Matrix.fromBlocks_mulVec]
  dsimp only [yG, uG, yS, uS] at hCompG hCompS hOptZero hy1
  have hZeroInt : (∫ ω, ∑ t ∈ Finset.Icc 1 T,
      (Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)) +
        Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t)
          (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
          Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
      (Matrix.lqrControlHessian (M.barB t) (M.barR t)
        (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)) +
          Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t)
            (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
            Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω)))) ∂P) = 0 := by
    have hpt : ∀ ω, (∑ t ∈ Finset.Icc 1 T,
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)) +
          Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t)
            (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
            Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
        (Matrix.lqrControlHessian (M.barB t) (M.barR t)
          (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
          (Sum.elim (optLeaderControl M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)) +
            Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t)
              (lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) (t + 1)) *ᵥ
              Sum.elim (optLeaderState M prim T t ω)
                (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))))) = 0 := fun ω ↦
      Finset.sum_eq_zero fun t ht ↦ by
        rw [hOptZero t ht ω, Matrix.mulVec_zero, dotProduct_zero]
    simp_rw [hpt, integral_zero]
  have hy1' : ∀ ω,
      Sum.elim (closedLoopLeaderState M prim g 1 ω)
        (ensembleMean (fun i ↦ closedLoopFollowerState M prim g 1 i ω)) =
      Sum.elim (optLeaderState M prim T 1 ω)
        (ensembleMean (fun i ↦ optFollowerState M prim T 1 i ω)) :=
    fun ω ↦ congrFun hy1 ω
  rw [hCompG, hCompS, hZeroInt]
  simp only [hy1', ← LeaderFollowerModel.barM_def]
  ring

/-- **Exact performance discrepancy identity (general $D^0_t$)**: for every $n > 0$ and $T \ge 1$,
the cost difference $J_T(\mathbf{g}^*_\varepsilon) - J_T^*$ equals the quadratic form of the
proposed mean-field tracking error $\zeta_t = \bar{x}_t - z_t$ weighted by $\hat{Q}_t$. -/
theorem teamCost_sub_optimalTeamCost_eq_hatQ {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    teamCost P M prim T (proposedStrategy M T n μx) - optimalTeamCost P M prim T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        errPropMean M prim T μx t ω ⬝ᵥ (M.hatQ T t *ᵥ errPropMean M prim T μx t ω) ∂P := by
  have hOptEq : optimalTeamCost P M prim T = ∫ ω, (∑ t ∈ Finset.Icc 1 T, stageCost M t
      (optLeaderState M prim T t ω) (fun i ↦ optFollowerState M prim T t i ω)
      (optLeaderControl M prim T t ω) (fun i ↦ optFollowerControl M prim T t i ω)) ∂P := by
    rw [optimalTeamCost_def, processTeamCost_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← optLeaderState_eq_leaderRollout]; congr 1; funext i
    exact (optFollowerState_eq_followerRollout M prim T t i ω).symm
  have hPropSplit : ∀ ω, (∑ t ∈ Finset.Icc 1 T, stageCost M t
      (closedLoopLeaderState M prim (proposedStrategy M T n μx) t ω)
      (fun i ↦ closedLoopFollowerState M prim (proposedStrategy M T n μx) t i ω)
      (closedLoopLeaderControl M prim (proposedStrategy M T n μx) t ω)
      (fun i ↦ closedLoopFollowerControl M prim (proposedStrategy M T n μx) t i ω)) =
      ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
        (Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) := fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ by
      simp_rw [← propLeaderState_def, ← propFollowerState_def, ← propLeaderControl_def,
        ← propFollowerControl_def]
      rw [stageCost_eq_bar_add_breve M hn (hPos.1 t ht)]
      simp_rw [← breveX_def, ← breveU_def,
        breveX_eq_breveS M hn prim T μx (Finset.mem_Icc.mp ht).1,
        breveU_eq_breveV M hn prim T μx (Finset.mem_Icc.mp ht).1]
  have hOptSplit : ∀ ω, (∑ t ∈ Finset.Icc 1 T, stageCost M t
      (optLeaderState M prim T t ω) (fun i ↦ optFollowerState M prim T t i ω)
      (optLeaderControl M prim T t ω) (fun i ↦ optFollowerControl M prim T t i ω)) =
      ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) := fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ by
      rw [stageCost_eq_bar_add_breve M hn (hPos.1 t ht)]
      rfl
  rw [teamCost_def, hOptEq]
  simp_rw [hPropSplit, hOptSplit]
  have hAdm := isAdmissibleStrategy_proposedStrategy M prim hNoise
  have hGap :=
    agg_lqr_gap_of_strategy M hn prim hT hPos hIndep hNoise (proposedStrategy M T n μx) hAdm
  have hIntAggProp : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      ((Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
      (Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦ ?_
    rcases memLp_proposed_all M prim hNoise ht with ⟨hL, hF, _, hU0, hU⟩
    refine (integrable_dotProduct_mulVec (M.barQ t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.barR t) ?_ ?_)
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (j | j); exacts [hU0 j, memLp_ensembleMean hU j]
    · rintro (j | j); exacts [hU0 j, memLp_ensembleMean hU j]
  have hIntAggOpt : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      ((Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
      (Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦ ?_
    rcases memLp_opt_all M prim hNoise ht with ⟨hL, hF, hV0, hV⟩
    refine (integrable_dotProduct_mulVec (M.barQ t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.barR t) ?_ ?_)
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
  have hIntBreve : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
          breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    rcases memLp_opt_all M prim hNoise ht with ⟨_, hF, _, hV⟩
    refine (integrable_dotProduct_mulVec (M.q t + M.p t + M.h t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.r t) ?_ ?_)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun j ↦ (hV i j).sub (memLp_ensembleMean hV j)
    · exact fun j ↦ (hV i j).sub (memLp_ensembleMean hV j)
  have hIntSplitProp : (∫ ω, ∑ t ∈ Finset.Icc 1 T,
      (((Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
      (Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)))) +
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
          breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) ∂P) =
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
        (Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)))) ∂P) +
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) := by
    rw [← integral_add hIntAggProp hIntBreve]
    exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) (funext fun ω ↦ Finset.sum_add_distrib)
  have hIntSplitOpt : (∫ ω, ∑ t ∈ Finset.Icc 1 T,
      (((Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
      (Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) +
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
          breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) ∂P) =
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) ∂P) +
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) := by
    rw [← integral_add hIntAggOpt hIntBreve]
    exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) (funext fun ω ↦ Finset.sum_add_distrib)
  rw [hIntSplitProp, hIntSplitOpt]
  have hMatch : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)) +
        Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ
          Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω)) =
      M.hatGainDiff T t *ᵥ errPropMean M prim T μx t ω := by
    intro t ht ω; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hm := ensembleMean_propFollowerControl_eq M hn prim T μx ht1 ω
    have hGain : Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) =
        -M.barL T t := by rw [LeaderFollowerModel.barL_def, neg_neg]
    rw [M.hatGainDiff_mulVec, hGain, Matrix.neg_mulVec, M.barL_eq_fromBlocks]
    ext (j | j)
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Sum.elim_inl,
        propLeaderControl_apply M prim T μx ht1 ω, Matrix.fromBlocks_mulVec, errPropMean_def,
        Matrix.mulVec_sub]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      abel
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Sum.elim_inr, hm,
        Matrix.fromBlocks_mulVec, errPropMean_def, Matrix.sub_mulVec, Matrix.mulVec_sub]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      abel
  have hQuadEq : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      (M.hatGainDiff T t *ᵥ errPropMean M prim T μx t ω) ⬝ᵥ
        (Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1)) *ᵥ
          (M.hatGainDiff T t *ᵥ errPropMean M prim T μx t ω)) =
      errPropMean M prim T μx t ω ⬝ᵥ (M.hatQ T t *ᵥ errPropMean M prim T μx t ω) := by
    intro t _ ω
    rw [LeaderFollowerModel.hatQ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (M.hatGainDiff T t)ᵀ,
      Matrix.vecMul_transpose]
  simp_rw [← propLeaderState_def, ← propFollowerState_def, ← propLeaderControl_def,
    ← propFollowerControl_def] at hGap
  rw [add_sub_add_right_eq_sub, hGap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ ?_)
  rw [hMatch t ht ω, hQuadEq t ht ω]

/-- **Exact Lyapunov trace evaluation of the performance discrepancy (general $D^0_t$)**:
$J_T(\mathbf{g}^*_\varepsilon) - J_T^* = \frac{1}{n}\big(\mathrm{tr}(\Sigma_x \hat{M}_1) +
\sum_{t=1}^{T-1}\mathrm{tr}(\Sigma_w \hat{M}_{t+1})\big)$. -/
theorem teamCost_sub_optimalTeamCost_eq_trace_hatM {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    teamCost P M prim T (proposedStrategy M T n μx) - optimalTeamCost P M prim T =
      (n : ℝ)⁻¹ * ((SigmaX * M.hatM T 1).trace +
        ∑ t ∈ Finset.Icc 1 (T - 1), (SigmaW * M.hatM T (t + 1)).trace) := by
  rw [teamCost_sub_optimalTeamCost_eq_hatQ M hn prim hT hPos hIndep hNoise]
  let Acl : ℕ → Matrix dx dx ℝ := fun t ↦ M.a t + M.b t * M.breveL T t + M.d t
  have hLyap : lyapunovBackwardTV Acl (M.hatQ T) T = M.hatM T := by
    funext t
    suffices h : ∀ d s, T - s = d → lyapunovBackwardTV Acl (M.hatQ T) T s = M.hatM T s from
      h (T - t) t rfl
    intro d; induction d with
    | zero =>
      intro s hs
      have hge : T ≤ s := Nat.sub_eq_zero_iff_le.mp hs
      rw [lyapunovBackwardTV_of_ge Acl (M.hatQ T) hge, LeaderFollowerModel.hatM_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hge)]
    | succ d ih =>
      intro s hs
      have hlt : s < T := by omega
      rw [lyapunovBackwardTV_of_lt Acl (M.hatQ T) hlt, LeaderFollowerModel.hatM_of_lt M hlt,
        ih (s + 1) (by omega)]
  have hSymmHatQ : ∀ t ∈ Finset.Icc 1 T, (M.hatQ T t).IsSymm := by
    intro t ht
    have htIcc : ∀ s ∈ Finset.Icc (t + 1) T,
        (M.barQ s).PosSemidef ∧ (M.barR s).PosDef := fun s hs ↦ by
      have hs1 : s ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht hs ⊢; omega
      exact ⟨(hPos.2 s hs1).2.1, M.posDef_barR hPos hs1⟩
    have hPosM : (M.barM T (t + 1)).PosSemidef :=
      posSemidef_lqrCostToGoTV_of_Icc M.barA M.barB (fun s hs ↦ (htIcc s hs).1)
        (fun s hs ↦ (htIcc s hs).2)
    have hSymmH : (Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1))).IsSymm :=
      (Matrix.posDef_lqrControlHessian (M.barB t) (M.posDef_barR hPos ht) hPosM).isHermitian.isSymm
    rw [LeaderFollowerModel.hatQ_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSymmH.eq, Matrix.mul_assoc]
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hLp1 : ∀ k, MemLp (fun ω ↦ errPropMean M prim T μx 1 ω k) 2 P := fun k ↦ by
    simp only [errPropMean_def, propFollowerState_one, approxZ_one]
    exact (memLp_ensembleMean (fun i ↦ (hx i).1) k).sub (memLp_const (μx k))
  have hMean1 : vecMean P (errPropMean M prim T μx 1) = 0 := by
    ext k
    have hm := vecMean_ensembleMean hn.ne'
      (fun i k' ↦ ((hx i).1 k').integrable one_le_two) (fun i ↦ (hx i).2.1)
    simp only [errPropMean_def, propFollowerState_one, approxZ_one, vecMean_apply, Pi.sub_apply,
      Pi.zero_apply]
    rw [integral_sub ((memLp_ensembleMean (fun i ↦ (hx i).1) k).integrable one_le_two)
      (integrable_const (μx k)), integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hmk : ∫ ω, ensembleMean (fun i ↦ prim.xInit i ω) k ∂P = μx k := by
      simpa [vecMean_apply] using congrFun hm k
    linarith
  have hLpNu : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ k,
      MemLp (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω) k) 2 P := fun t ht k ↦ by
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    exact memLp_ensembleMean (fun i ↦ (hw t htIcc i).1) k
  have hMeanNu : ∀ t ∈ Finset.Icc 1 (T - 1),
      vecMean P (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) = 0 := fun t ht ↦ by
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    exact vecMean_ensembleMean hn.ne'
      (fun i k' ↦ ((hw t htIcc i).1 k').integrable one_le_two) (fun i ↦ (hw t htIcc i).2.1)
  have hUncorr : ∀ t ∈ Finset.Icc 1 (T - 1),
      IsVecUncorrelated P (errPropMean M prim T μx t)
        (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) := by
    intro t ht
    have hPast : ∀ s : ℕ, 1 ≤ s → s ≤ t →
        ∃ (f0 : (pastIdx T n t → dx → ℝ) → dx → ℝ)
          (fF : (pastIdx T n t → dx → ℝ) → Fin n → dx → ℝ)
          (fz : (pastIdx T n t → dx → ℝ) → dx → ℝ),
          Measurable f0 ∧ Measurable fF ∧ Measurable fz ∧
          propLeaderState M prim T μx s = f0 ∘ restrictPrim prim T (pastIdx T n t) ∧
          (fun ω i ↦ propFollowerState M prim T μx s i ω) =
            fF ∘ restrictPrim prim T (pastIdx T n t) ∧
          approxZ M prim T μx s = fz ∘ restrictPrim prim T (pastIdx T n t) := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro hs1 hst
        rcases s with _ | k
        · omega
        · rcases eq_or_ne k 0 with rfl | hk0
          · have h0 : (Sum.inl none : PrimIdx T n) ∈ pastIdx T n t := by simp
            have hi : ∀ i : Fin n, (Sum.inl (some i) : PrimIdx T n) ∈ pastIdx T n t :=
              fun _ ↦ by simp
            refine ⟨fun v ↦ v ⟨Sum.inl none, h0⟩, fun v i ↦ v ⟨Sum.inl (some i), hi i⟩,
              fun _ ↦ μx, measurable_pi_apply _,
              measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _, measurable_const,
              funext fun ω ↦ by simp, funext fun ω ↦ funext fun i ↦ by simp,
              funext fun ω ↦ by simp⟩
          · have hk1 : 1 ≤ k := by omega
            have hkt : k ≤ t := by omega
            have hkLt : k < t := by omega
            rcases ih k (by omega) hk1 hkt with
              ⟨f0k, fFk, fzk, hf0k, hfFk, hfzk, hEq0k, hEqFk, hEqzk⟩
            have hEqFk' : ∀ i ω, propFollowerState M prim T μx k i ω =
                fFk (restrictPrim prim T (pastIdx T n t) ω) i :=
              fun i ω ↦ congrFun (congrFun hEqFk ω) i
            let fu0k : (pastIdx T n t → dx → ℝ) → du → ℝ := fun v ↦
              M.barL11 T k *ᵥ f0k v + M.barL12 T k *ᵥ fzk v
            have hfu0k : Measurable fu0k := ((measurable_mulVec (M.barL11 T k)).comp hf0k).add
              ((measurable_mulVec (M.barL12 T k)).comp hfzk)
            let fuk : (pastIdx T n t → dx → ℝ) → Fin n → du → ℝ := fun v i ↦
              M.breveL T k *ᵥ fFk v i + M.barL21 T k *ᵥ f0k v +
                (M.barL22 T k - M.breveL T k) *ᵥ fzk v
            have hfuk : Measurable fuk := measurable_pi_iff.mpr fun i ↦
              (((measurable_mulVec (M.breveL T k)).comp ((measurable_pi_apply i).comp hfFk)).add
                ((measurable_mulVec (M.barL21 T k)).comp hf0k)).add
                ((measurable_mulVec (M.barL22 T k - M.breveL T k)).comp hfzk)
            have hw0Mem :
                (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, none) :
                  PrimIdx T n) ∈ pastIdx T n t := by simp [Nat.sub_add_cancel hk1, hkLt]
            have hwMem : ∀ i : Fin n,
                (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, some i) :
                  PrimIdx T n) ∈ pastIdx T n t := fun _ ↦ by simp [Nat.sub_add_cancel hk1, hkLt]
            refine ⟨fun v ↦ M.a0 k *ᵥ f0k v + M.b0 k *ᵥ fu0k v + M.d0 k *ᵥ ensembleMean (fFk v) +
                v ⟨_, hw0Mem⟩,
              fun v i ↦ M.a k *ᵥ fFk v i + M.b k *ᵥ fuk v i + M.d k *ᵥ ensembleMean (fFk v) +
                M.e k *ᵥ f0k v + v ⟨_, hwMem i⟩,
              fun v ↦ (M.a k + M.b k * M.barL22 T k + M.d k) *ᵥ fzk v +
                (M.b k * M.barL21 T k + M.e k) *ᵥ f0k v,
              (((measurable_mulVec (M.a0 k)).comp hf0k).add
                ((measurable_mulVec (M.b0 k)).comp hfu0k) |>.add
                ((measurable_mulVec (M.d0 k)).comp (measurable_ensembleMean.comp hfFk))).add
                (measurable_pi_apply _),
              measurable_pi_iff.mpr fun i ↦
                ((((measurable_mulVec (M.a k)).comp ((measurable_pi_apply i).comp hfFk)).add
                  ((measurable_mulVec (M.b k)).comp ((measurable_pi_apply i).comp hfuk))).add
                  ((measurable_mulVec (M.d k)).comp (measurable_ensembleMean.comp hfFk)) |>.add
                  ((measurable_mulVec (M.e k)).comp hf0k)).add (measurable_pi_apply _),
              ((measurable_mulVec _).comp hfzk).add ((measurable_mulVec _).comp hf0k),
              funext fun ω ↦ ?_, funext fun ω ↦ funext fun i ↦ ?_, funext fun ω ↦ ?_⟩
            · rw [propLeaderState_succ M prim T μx hk1 ω,
                propLeaderControl_apply M prim T μx hk1 ω]
              have hw0 : prim.w0 k ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hw0Mem⟩ := by
                simp [Nat.sub_add_cancel hk1]
              simp only [Function.comp_apply, hEq0k, hEqFk', hEqzk, hw0]; rfl
            · rw [propFollowerState_succ M prim T μx hk1 i ω,
                propFollowerControl_apply M prim T μx hk1 i ω]
              have hw : prim.w k i ω = restrictPrim prim T (pastIdx T n t) ω ⟨_, hwMem i⟩ := by
                simp [Nat.sub_add_cancel hk1]
              simp only [Function.comp_apply, hEq0k, hEqFk', hEqzk, hw]; rfl
            · rw [approxZ_succ M prim T μx hk1 ω]
              simp only [Function.comp_apply, hEq0k, hEqzk]
    rcases hPast t (Finset.mem_Icc.mp ht).1 le_rfl with ⟨_, fF, fz, _, hfF, hfz, _, hEqF, hEqz⟩
    rcases stepNoise_factors_stepIdx prim ht with ⟨_, fw, _, hfw, _, hEqw⟩
    have hEqF' : ∀ ω, (fun i ↦ propFollowerState M prim T μx t i ω) =
        fF (restrictPrim prim T (pastIdx T n t) ω) := fun ω ↦ congrFun hEqF ω
    have hEqw' : ∀ ω, (fun i ↦ prim.w t i ω) =
        fw (restrictPrim prim T (stepIdx T n t) ω) := fun ω ↦ congrFun hEqw ω
    have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
    have hZetaF : errPropMean M prim T μx t =
        (fun v ↦ ensembleMean (fF v) - fz v) ∘ restrictPrim prim T (pastIdx T n t) := by
      funext ω; simp [errPropMean_def, hEqF', hEqz]
    have hNuF : (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) =
        (fun v ↦ ensembleMean (fw v)) ∘ restrictPrim prim T (stepIdx T n t) := by
      funext ω; simp [hEqw']
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    have hLpZeta : ∀ k, MemLp (fun ω ↦ errPropMean M prim T μx t ω k) 2 P := fun k ↦
      (memLp_ensembleMean (memLp_proposed_all M prim hNoiseAll htIcc).2.1 k).sub
        ((memLp_proposed_all M prim hNoiseAll htIcc).2.2.1 k)
    have hLpZeta' : ∀ k, MemLp (fun ω ↦
        ((fun v ↦ ensembleMean (fF v) - fz v) ∘ restrictPrim prim T (pastIdx T n t)) ω k) 2 P :=
      fun k ↦ by rw [← hZetaF]; exact hLpZeta k
    have hLpNu' : ∀ k, MemLp (fun ω ↦
        ((fun v ↦ ensembleMean (fw v)) ∘ restrictPrim prim T (stepIdx T n t)) ω k) 2 P :=
      fun k ↦ by rw [← hNuF]; exact hLpNu t ht k
    rw [hZetaF, hNuF]
    exact (hInd.comp ((measurable_ensembleMean.comp hfF).sub hfz)
        (measurable_ensembleMean.comp hfw)).isVecUncorrelated hLpZeta' hLpNu'
  have hTrace := stochastic_lyapunov_trace hT Acl (M.hatQ T) hSymmHatQ
    (fun t ht ω ↦ errPropMean_succ_eq M hn prim T μx (Finset.mem_Icc.mp ht).1 ω)
    hLp1 hMean1 hLpNu hMeanNu hUncorr
  rw [hLyap] at hTrace
  have hIndepAll := (isPrimitiveIndep_iff _ _ _).mp hIndep
  have hCovX1 : vecCov P (errPropMean M prim T μx 1) = (n : ℝ)⁻¹ • SigmaX := by
    have hSub : vecCov P (errPropMean M prim T μx 1) =
        vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω)) := by
      ext i j
      simp only [vecCov_apply, errPropMean_def, propFollowerState_one, approxZ_one, Pi.sub_apply]
      have hIntJ : Integrable (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω) j) P :=
        (memLp_ensembleMean (fun m ↦ (hx m).1) j).integrable one_le_two
      have hIntI : Integrable (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω) i) P :=
        (memLp_ensembleMean (fun m ↦ (hx m).1) i).integrable one_le_two
      rw [covariance_sub_const_left hIntI, covariance_sub_const_right hIntJ]
    rw [hSub]
    exact vecCov_ensembleMean_of_indep hn (fun i ↦ (hx i).1) (fun i ↦ (hx i).2.2)
      fun i j hij ↦ by
        have h := hIndepAll.indepFun
          (show (Sum.inl (some i) : PrimIdx T n) ≠ Sum.inl (some j) from
            fun h' ↦ hij (Option.some.inj (Sum.inl.inj h')))
        simpa using h
  have hCovWt : ∀ t ∈ Finset.Icc 1 (T - 1),
      vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) = (n : ℝ)⁻¹ • SigmaW := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t - 1 < T := by have := (Finset.mem_Icc.mp ht).2; omega
    have htIcc : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
    exact vecCov_ensembleMean_of_indep hn (fun i ↦ (hw t htIcc i).1) (fun i ↦ (hw t htIcc i).2.2)
      fun i j hij ↦ by
        have h := hIndepAll.indepFun
          (show (Sum.inr (⟨t - 1, htT⟩, some i) : PrimIdx T n) ≠
              Sum.inr (⟨t - 1, htT⟩, some j) from
            fun h' ↦ hij (Option.some.inj (Prod.mk.inj (Sum.inr.inj h')).2))
        simpa [PrimitiveVars.family_inr_some, Nat.sub_add_cancel ht1] using h
  rw [hTrace, hCovX1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hSum : ∑ t ∈ Finset.Icc 1 (T - 1),
      (vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) * M.hatM T (t + 1)).trace =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1), (SigmaW * M.hatM T (t + 1)).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hCovWt t ht, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hSum, ← mul_add]

/-- Nonnegativity of the performance discrepancy $J_T(\mathbf{g}^*_\varepsilon) - J_T^* \ge 0$
under `SatisfiesPosAssump`. -/
theorem teamCost_sub_optimalTeamCost_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    0 ≤ teamCost P M prim T (proposedStrategy M T n μx) - optimalTeamCost P M prim T := by
  rw [teamCost_sub_optimalTeamCost_eq_hatQ M hn prim hT hPos hIndep hNoise]
  refine integral_nonneg fun ω ↦ Finset.sum_nonneg fun t ht ↦ ?_
  have htIcc : ∀ s ∈ Finset.Icc (t + 1) T,
      (M.barQ s).PosSemidef ∧ (M.barR s).PosDef := fun s hs ↦ by
    have hs1 : s ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht hs ⊢; omega
    exact ⟨(hPos.2 s hs1).2.1, M.posDef_barR hPos hs1⟩
  have hPosM : (M.barM T (t + 1)).PosSemidef :=
    posSemidef_lqrCostToGoTV_of_Icc M.barA M.barB (fun s hs ↦ (htIcc s hs).1)
      (fun s hs ↦ (htIcc s hs).2)
  have hPosH : (Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1))).PosDef :=
    Matrix.posDef_lqrControlHessian (M.barB t) (M.posDef_barR hPos ht) hPosM
  rw [LeaderFollowerModel.hatQ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (M.hatGainDiff T t)ᵀ,
    Matrix.vecMul_transpose]
  simpa only [star_trivial] using hPosH.posSemidef.dotProduct_mulVec_nonneg _

end AggregateAndPerformanceGap

end Papers.arxiv_2012_00260
