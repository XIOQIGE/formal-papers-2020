module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12842.MatrixBounds
public import Papers.arxiv_2012_12842.ValueIteration

import PaperLib.Analysis.Complex.UnitDiskStability
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Value Iteration Monotonicity, Slope Estimates, and Suboptimality Bounds

Comparison inequalities, trace-Lipschitz slope estimates, and infinite-horizon suboptimality
bounds for point-based approximate value iteration (`arXiv:2012.12842v1`, Sections V.B–D, VI):

- Loewner monotonicity of $J_k, \hat{J}_k, J^*, \hat{J}^*$ and sandwich bounds
  $J_k \le \bar{J}_k \le \hat{J}_k$, $J^* \le J_{\Theta_{\mathrm{gen}}}^* \le \hat{J}^*$.
- Slope sequences `slopeSeq`, `unitSlopeSeq`, trace-slope bounds for $\hat{J}_k$, Bellman defect
  bounds for $\hat{T}\hat{J}_k - T\hat{J}_k$, gap recursion `gapSeq`, and uniform / `limsup` /
  fixed-point bounds for $J_k, \bar{J}_k, \hat{J}_k, J^*, \bar{J}^*, \hat{J}^*, J_{\Theta''}^*$.
- Greedy policy guarantees ($J^* \le J^{\pi'}$, $J^{\pi'} \le \bar{J}^*$ under quantizer-step
  monotonicity or $|\iota| \le 1$, unconditional $O(\beta\epsilon n^2/(1-\beta)^3)$ bound) and
  the 2D multi-sensor joint witness `nonvacuous_twoDim_multiSensor_bounds`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - V.B, Lemma 2 (`\label{lem:monotone}`, L562–579): `stepBellmanOp_iterate_const_mono`,
    `bellmanOp_iterate_const_mono`, `optimalValFun_mono`, `upperBellmanOp_iterate_const_mono`,
    `upperOptimalValFun_mono`.
  - V.B, Prop. 3 (`\label{prop:j_bar_hat}`, L581–615): `hasQuantizerInvariantSensor_of_sandwich`,
    `bellmanOp_iterate_const_le_stepBellmanOp_iterate`,
    `stepBellmanOp_iterate_const_le_upperBellmanOp_iterate`,
    `bellmanOp_iterate_const_le_modifiedBellmanOp_iterate`,
    `modifiedBellmanOp_iterate_const_le_upperBellmanOp_iterate`,
    `optimalValFun_le_stepOptimalValFun_and_le_upperOptimalValFun`,
    `optimalValFun_le_modifiedOptimalValFun`, `modifiedOptimalValFun_le_upperOptimalValFun`.
  - V.C, L623 & Prop. 4 (`\label{prop:ub}`, L628–676): `slopeSeq`, `unitSlopeSeq`,
    `slopeSeq_nonneg`, `slopeSeq_le_inv_one_sub`, `slopeSeq_lt_inv_one_sub`,
    `unitSlopeSeq_nonneg`, `unitSlopeSeq_le_inv_one_sub`, `unitSlopeSeq_lt_inv_one_sub`,
    `upperBellmanOp_iterate_add_le_of_gainBounded`, `upperBellmanOp_iterate_add_le`.
  - V.C, Prop. 5 (`\label{prop:l_ub}`, L681–723): `bellmanOp_le_upperBellmanOp_iterate_const`,
    `upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded`,
    `upperBellmanOp_sub_bellmanOp_iterate_le`,
    `norm_upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded`,
    `norm_upperBellmanOp_sub_bellmanOp_iterate_le`.
  - V.C, Eq. `\ref{eq:6_2}` (L752) & Prop. 6 (`\label{prop:j_hat}`, L725–761): `gapSeq`,
    `gapSeq_le`, `norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_gapSeq`,
    `norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded`,
    `norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le`,
    `limsup_norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded`,
    `limsup_norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le`,
    `norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded`,
    `norm_optimalValFun_sub_upperOptimalValFun_le`.
  - V.D, Theorem 1 (`\label{theo:main}`, L767–792), Remark 1 (L346–363), VI (L851):
    `posSemidef_operatorOmega_sub_quantizerThetaDoublePrime`,
    `norm_bellmanOp_iterate_sub_modifiedBellmanOp_iterate_le`,
    `norm_optimalValFun_sub_stepOptimalValFun_le`,
    `norm_optimalValFun_sub_modifiedOptimalValFun_le_of_gainBounded`,
    `norm_optimalValFun_sub_modifiedOptimalValFun_le`,
    `limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le_of_gainBounded`,
    `limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le`,
    `norm_optimalValFun_sub_quantizerThetaDoublePrime_optimal_le`.
  - V.D, Theorem 2 (`\label{theo:policy}`, L794–840): `optimalValFun_le_suboptimalPolicyValFun`,
    `suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono`,
    `norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_step_mono`,
    `posSemidef_quantizerTheta_mono_of_subsingleton`,
    `modifiedOptimalValFun_mono_of_subsingleton`,
    `suboptimalPolicyValFun_le_modifiedOptimalValFun_of_subsingleton`,
    `norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_subsingleton`,
    `suboptimalPolicyValFun_le_optimalValFun_add`,
    `norm_suboptimalPolicyValFun_sub_optimalValFun_le_of_gainBounded`,
    `norm_suboptimalPolicyValFun_sub_optimalValFun_le`, `nonvacuous_twoDim_multiSensor_bounds`.

## Formalization notes

- Prop. 4 (L628–676): evaluating $\hat{J}_k(\Omega(f(P,S)) + \Delta f)$ needs
  `IsUniformGainBoundedOn` and `IsUniformOmegaInvariant`; we induct on
  $\Delta_{\mathrm{act}} = f(P + \Delta P, S) - f(P, S)$ in $\mathbb{S}_+^n(\gamma)$. At L626,
  $L_k < 1/(1-\beta)$ requires $\beta > 0$ ($L_1 = 1$), while $L_k \le 1/(1-\beta)$ holds for
  all $0 \le \beta < 1$.
- Remark 1 (L354): $\Theta'(X) \preceq \Theta(X)$ fails for $n \ge 2$, whereas $\Theta''$
  satisfies $X \preceq \Theta''(X) \preceq \Theta(X) \preceq \Omega(X)$.
- Theorem 2 (L831): the proof conflates $(T\bar{J}_k)(P)$ with
  $(\bar{T}\bar{J}_k)(P)$; for $n \ge 2$, $\Theta$ is not Loewner-monotone, so
  $J^{\pi'} \le \bar{J}^*$ requires quantizer-step monotonicity or $|\iota| \le 1$, whereas
  $J^* \le J^{\pi'}$ and $\|J^{\pi'} - J^*\|_\infty \le 2\beta\epsilon n^2/(1-\beta)^3$ hold
  unconditionally.
-/

public section

open Filter Matrix
open scoped MatrixOrder Topology

namespace Papers.arxiv_2012_12842

/-! ### Pointwise convergence, Loewner monotonicity, and sandwich bounds -/

section MonotonicityAndSandwich

variable {ι κ : Type*} [Fintype ι]

private lemma tendsto_apply_of_tendsto_boundedValFun {γ : ℝ} {F : ℕ → BoundedValFun ι γ}
    {J : BoundedValFun ι γ} (hF : Tendsto F atTop (𝓝 J)) (P : traceBoundedPSD ι γ) :
    Tendsto (fun k ↦ F k P) atTop (𝓝 (J P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_sub_apply_le_norm (F k) J P) hF

private lemma apply_le_apply_of_tendsto {γ : ℝ} {F G : ℕ → BoundedValFun ι γ}
    {J K : BoundedValFun ι γ} {P Q : traceBoundedPSD ι γ} (hF : Tendsto F atTop (𝓝 J))
    (hG : Tendsto G atTop (𝓝 K)) (hFG : ∀ k, F k P ≤ G k Q) : J P ≤ K Q :=
  le_of_tendsto_of_tendsto (tendsto_apply_of_tendsto_boundedValFun hF P)
    (tendsto_apply_of_tendsto_boundedValFun hG Q) (Eventually.of_forall hFG)

/-- Generic Loewner monotonicity of `stepBellmanOp` iterates from a constant function. -/
theorem stepBellmanOp_iterate_const_mono {admissible : Finset (Finset κ)} {γ : ℝ}
    {Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ}
    (hFeas : ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible, Φ P S ∈ traceBoundedPSD ι γ)
    (hΦ_psd : ∀ P : Matrix ι ι ℝ, P.PosSemidef → ∀ S ∈ admissible, (Φ P S).PosSemidef)
    (hΦ_mono : ∀ P Q : Matrix ι ι ℝ, P.PosSemidef → (Q - P).PosSemidef →
      ∀ S ∈ admissible, (Φ Q S - Φ P S).PosSemidef)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ)
    {P Q : traceBoundedPSD ι γ} (hPQ : (Q.1 - P.1).PosSemidef) :
    ((stepBellmanOp hFeas g β)^[k] (constBoundedValFun c)) P ≤
      ((stepBellmanOp hFeas g β)^[k] (constBoundedValFun c)) Q := by
  induction k generalizing P Q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; refine le_stepBellmanOp hFeas g β _ Q fun S hS hΦQ ↦ ?_
    have hP := (mem_traceBoundedPSD_iff.mp P.2).1; have hsub := hΦ_mono P.1 Q.1 hP hPQ S hS
    have hΦP := mem_traceBoundedPSD_of_le (hΦ_psd P.1 hP S hS) hsub hΦQ
    exact (stepBellmanOp_le hFeas g β _ P hS hΦP).trans
      (add_le_add (stageCost_mono g hPQ S) (mul_le_mul_of_nonneg_left (ih hsub) hβ₀))

variable [DecidableEq ι] [DecidableEq κ]
variable {admissible : Finset (Finset κ)} {ε γ : ℝ}
  {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}

/-- Loewner monotonicity $(T^k J_0)(P) \le (T^k J_0)(Q)$ for $P \preceq Q$ and constant $J_0$. -/
theorem bellmanOp_iterate_const_mono (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (c : ℝ) (k : ℕ) {P Q : traceBoundedPSD ι γ} (hPQ : (Q.1 - P.1).PosSemidef) :
    ((bellmanOp hadm hAsmp1 g β)^[k] (constBoundedValFun c)) P ≤
      ((bellmanOp hadm hAsmp1 g β)^[k] (constBoundedValFun c)) Q := by
  rw [show bellmanOp hadm hAsmp1 g β = stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β
      from funext (bellmanOp_def hadm hAsmp1 g β)]
  exact stepBellmanOp_iterate_const_mono _ (fun _ hP S _ ↦ posSemidef_covUpdate A C hW hV hP S)
    (fun _ _ hP hS S _ ↦ posSemidef_covUpdate_mono A C hW hV hP hS S) g hβ₀ c k hPQ

/-- Loewner monotonicity $J^*(P) \le J^*(Q)$ for $P \preceq Q$ in $\mathbb{S}_+^n(\gamma)$. -/
theorem optimalValFun_mono (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {P Q : traceBoundedPSD ι γ} (hPQ : (Q.1 - P.1).PosSemidef) :
    optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P ≤ optimalValFun hadm hAsmp1 g hβ₀ hβ₁ Q :=
  apply_le_apply_of_tendsto (tendsto_iterate_bellmanOp hadm hAsmp1 g hβ₀ hβ₁ _)
    (tendsto_iterate_bellmanOp hadm hAsmp1 g hβ₀ hβ₁ _)
    (fun k ↦ bellmanOp_iterate_const_mono hadm hW hV hAsmp1 g hβ₀ 0 k hPQ)

/-- Loewner monotonicity $(\hat{T}^k J_0)(P) \le (\hat{T}^k J_0)(Q)$ for $P \preceq Q$. -/
theorem upperBellmanOp_iterate_const_mono (hW : W.PosDef) (hV : V.PosDef) (hε : 0 ≤ ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) {P Q : traceBoundedPSD ι γ} (hPQ : (Q.1 - P.1).PosSemidef) :
    ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) P ≤
      ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) Q := by
  rw [show upperBellmanOp hAsmp2 g β = stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g β
      from funext (upperBellmanOp_def hAsmp2 g β)]
  exact stepBellmanOp_iterate_const_mono _
    (fun _ hP S _ ↦ posSemidef_operatorOmega hε (posSemidef_covUpdate A C hW hV hP S))
    (fun _ _ hP hS S _ ↦
      posSemidef_operatorOmega_mono ε (posSemidef_covUpdate_mono A C hW hV hP hS S))
    g hβ₀ c k hPQ

/-- Loewner monotonicity $\hat{J}^*(P) \le \hat{J}^*(Q)$ in $\mathbb{S}_+^n(\gamma)$. -/
theorem upperOptimalValFun_mono (hW : W.PosDef) (hV : V.PosDef) (hε : 0 ≤ ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {P Q : traceBoundedPSD ι γ} (hPQ : (Q.1 - P.1).PosSemidef) :
    upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P ≤ upperOptimalValFun hAsmp2 g hβ₀ hβ₁ Q :=
  apply_le_apply_of_tendsto (tendsto_iterate_upperBellmanOp hAsmp2 g hβ₀ hβ₁ _)
    (tendsto_iterate_upperBellmanOp hAsmp2 g hβ₀ hβ₁ _)
    (fun k ↦ upperBellmanOp_iterate_const_mono hW hV hε hAsmp2 g hβ₀ 0 k hPQ)

/-- Forward feasibility of $\Theta_{\mathrm{gen}} \circ f$ for
$X \preceq \Theta_{\mathrm{gen}}(X) \preceq \Omega(X)$. -/
theorem hasQuantizerInvariantSensor_of_sandwich (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    {Θ_gen : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hΘ_lo : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (Θ_gen X - X).PosSemidef)
    (hΘ_hi : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (operatorOmega ε X - Θ_gen X).PosSemidef) :
    ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, Θ_gen (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by
  intro P hP; obtain ⟨S, hS, hΩ⟩ := hasOmegaInvariantSensor_iff.mp hAsmp2 P hP
  have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp hP).1 S
  have hΘ : (Θ_gen (covUpdate A W C V P S)).PosSemidef :=
    sub_add_cancel (Θ_gen (covUpdate A W C V P S)) _ ▸ (hΘ_lo _ hcov).add hcov
  exact ⟨S, hS, mem_traceBoundedPSD_of_le hΘ (hΘ_hi _ hcov) hΩ⟩

/-- Lower sandwich $(T^k J_0)(P) \le (T_{\Theta_{\mathrm{gen}}}^k J_0)(P)$ when
$X \preceq \Theta_{\mathrm{gen}}(X)$. -/
theorem bellmanOp_iterate_const_le_stepBellmanOp_iterate (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hAsmp1 : HasInvariantPolicy admissible γ A W C V)
    {Θ_gen : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hΘ_lo : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (Θ_gen X - X).PosSemidef)
    (hFeasΘ : ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, Θ_gen (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    ((bellmanOp hadm hAsmp1 g β)^[k] (constBoundedValFun c)) P ≤
      ((stepBellmanOp hFeasΘ g β)^[k] (constBoundedValFun c)) P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine le_stepBellmanOp hFeasΘ g β _ P fun S hS hΘP ↦ ?_
    have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp P.2).1 S
    have hlo := hΘ_lo _ hcov; have hmem := mem_traceBoundedPSD_of_le hcov hlo hΘP
    exact (bellmanOp_le hadm hAsmp1 g β _ P hS hmem).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((bellmanOp_iterate_const_mono hadm hW hV hAsmp1 g hβ₀ c k
        (P := ⟨covUpdate A W C V P.1 S, hmem⟩) (Q := ⟨Θ_gen _, hΘP⟩) hlo).trans (ih _)) hβ₀))

/-- Upper sandwich $(T_{\Theta_{\mathrm{gen}}}^k J_0)(P) \le (\hat{T}^k J_0)(P)$ when
$X \preceq \Theta_{\mathrm{gen}}(X) \preceq \Omega(X)$. -/
theorem stepBellmanOp_iterate_const_le_upperBellmanOp_iterate (hW : W.PosDef) (hV : V.PosDef)
    (hε : 0 ≤ ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    {Θ_gen : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hΘ_lo : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (Θ_gen X - X).PosSemidef)
    (hΘ_hi : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (operatorOmega ε X - Θ_gen X).PosSemidef)
    (hFeasΘ : ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, Θ_gen (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    ((stepBellmanOp hFeasΘ g β)^[k] (constBoundedValFun c)) P ≤
      ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine le_upperBellmanOp hAsmp2 g β _ P fun S hS hΩP ↦ ?_
    have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp P.2).1 S
    have hΘ : (Θ_gen (covUpdate A W C V P.1 S)).PosSemidef :=
      sub_add_cancel (Θ_gen (covUpdate A W C V P.1 S)) _ ▸ (hΘ_lo _ hcov).add hcov
    have hhi := hΘ_hi _ hcov; have hmem := mem_traceBoundedPSD_of_le hΘ hhi hΩP
    exact (stepBellmanOp_le hFeasΘ g β _ P hS hmem).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((ih _).trans (upperBellmanOp_iterate_const_mono hW hV hε
        hAsmp2 g hβ₀ c k (P := ⟨Θ_gen _, hmem⟩) (Q := ⟨operatorOmega ε _, hΩP⟩) hhi)) hβ₀))

/-- Value-iteration lower sandwich $J_k(P) \le \bar{J}_k(P)$ from constant $J_0 \equiv c$. -/
theorem bellmanOp_iterate_const_le_modifiedBellmanOp_iterate (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    ((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
        g β)^[k] (constBoundedValFun c)) P ≤
      ((modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] (constBoundedValFun c)) P := by
  rw [show modifiedBellmanOp hε hW hV hAsmp2 g β =
    stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β from
      funext (modifiedBellmanOp_def hε hW hV hAsmp2 g β)]
  exact bellmanOp_iterate_const_le_stepBellmanOp_iterate hadm hW hV _
    (fun _ hX ↦ posSemidef_quantizerTheta_sub hε hX) _ g hβ₀ c k P

/-- Value-iteration upper sandwich $\bar{J}_k(P) \le \hat{J}_k(P)$ from $J_0 \equiv c$. -/
theorem modifiedBellmanOp_iterate_const_le_upperBellmanOp_iterate (hW : W.PosDef) (hV : V.PosDef)
    (hε : 0 < ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    ((modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] (constBoundedValFun c)) P ≤
      ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) P := by
  rw [show modifiedBellmanOp hε hW hV hAsmp2 g β =
    stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β from
      funext (modifiedBellmanOp_def hε hW hV hAsmp2 g β)]
  exact stepBellmanOp_iterate_const_le_upperBellmanOp_iterate hW hV hε.le hAsmp2
    (fun _ hX ↦ posSemidef_quantizerTheta_sub hε hX)
    (fun _ hX ↦ posSemidef_operatorOmega_sub_quantizerTheta hε hX) _ g hβ₀ c k P

/-- Fixed-point sandwich $J^*(P) \le J_{\Theta_{\mathrm{gen}}}^*(P) \le \hat{J}^*(P)$ for
$X \preceq \Theta_{\mathrm{gen}}(X) \preceq \Omega(X)$. -/
theorem optimalValFun_le_stepOptimalValFun_and_le_upperOptimalValFun (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 ≤ ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    {Θ_gen : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hΘ_lo : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (Θ_gen X - X).PosSemidef)
    (hΘ_hi : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (operatorOmega ε X - Θ_gen X).PosSemidef)
    (hFeasΘ : ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, Θ_gen (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV hAsmp2)
        g hβ₀ hβ₁ P ≤ stepOptimalValFun hFeasΘ g hβ₀ hβ₁ P ∧
      stepOptimalValFun hFeasΘ g hβ₀ hβ₁ P ≤ upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P :=
  ⟨apply_le_apply_of_tendsto (tendsto_iterate_bellmanOp hadm _ g hβ₀ hβ₁ _)
      (tendsto_iterate_stepBellmanOp hFeasΘ g hβ₀ hβ₁ _)
      fun k ↦ bellmanOp_iterate_const_le_stepBellmanOp_iterate hadm hW hV _ hΘ_lo hFeasΘ
        g hβ₀ 0 k P,
    apply_le_apply_of_tendsto (tendsto_iterate_stepBellmanOp hFeasΘ g hβ₀ hβ₁ _)
      (tendsto_iterate_upperBellmanOp hAsmp2 g hβ₀ hβ₁ _)
      fun k ↦ stepBellmanOp_iterate_const_le_upperBellmanOp_iterate hW hV hε hAsmp2 hΘ_lo hΘ_hi
        hFeasΘ g hβ₀ 0 k P⟩

/-- Fixed-point lower sandwich $J^*(P) \le \bar{J}^*(P)$ on $\mathbb{S}_+^n(\gamma)$. -/
theorem optimalValFun_le_modifiedOptimalValFun (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hε : 0 < ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
        g hβ₀ hβ₁ P ≤ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P :=
  apply_le_apply_of_tendsto (tendsto_iterate_bellmanOp hadm _ g hβ₀ hβ₁ _)
    (tendsto_iterate_modifiedBellmanOp hε hW hV hAsmp2 g hβ₀ hβ₁ _)
    fun k ↦ bellmanOp_iterate_const_le_modifiedBellmanOp_iterate hadm hW hV hε hAsmp2 g hβ₀ 0 k P

/-- Fixed-point upper sandwich $\bar{J}^*(P) \le \hat{J}^*(P)$ on $\mathbb{S}_+^n(\gamma)$. -/
theorem modifiedOptimalValFun_le_upperOptimalValFun (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P ≤
      upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P :=
  apply_le_apply_of_tendsto (tendsto_iterate_modifiedBellmanOp hε hW hV hAsmp2 g hβ₀ hβ₁ _)
    (tendsto_iterate_upperBellmanOp hAsmp2 g hβ₀ hβ₁ _)
    fun k ↦ modifiedBellmanOp_iterate_const_le_upperBellmanOp_iterate hW hV hε hAsmp2 g hβ₀ 0 k P

end MonotonicityAndSandwich

/-! ### Slope sequences, trace-Lipschitz upper bounds, and Bellman defect bounds -/

section SlopeAndDefectBounds

/-- Slope sequence $L_0(\alpha, \beta) = 0$,
$L_{k+1}(\alpha, \beta) = 1 + \alpha \beta L_k(\alpha, \beta)$. -/
def slopeSeq (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + α * β * slopeSeq α β k

@[simp, grind =] lemma slopeSeq_zero (α β : ℝ) : slopeSeq α β 0 = 0 := by rfl
@[simp, grind =] lemma slopeSeq_succ (α β : ℝ) (k : ℕ) :
    slopeSeq α β (k + 1) = 1 + α * β * slopeSeq α β k := by rfl

/-- Unit-gain slope sequence $L_k = L_k(1, \beta)$ with $L_0 = 0$, $L_{k+1} = 1 + \beta L_k$. -/
def unitSlopeSeq (β : ℝ) : ℕ → ℝ := slopeSeq 1 β

lemma unitSlopeSeq_def (β : ℝ) : unitSlopeSeq β = slopeSeq 1 β := by rfl
@[simp, grind =] lemma unitSlopeSeq_zero (β : ℝ) : unitSlopeSeq β 0 = 0 := by rfl
@[simp, grind =] lemma unitSlopeSeq_succ (β : ℝ) (k : ℕ) :
    unitSlopeSeq β (k + 1) = 1 + β * unitSlopeSeq β k := by simp [unitSlopeSeq_def]

/-- Nonnegativity of `slopeSeq α β k` when $\alpha \beta \ge 0$. -/
theorem slopeSeq_nonneg {α β : ℝ} (hαβ : 0 ≤ α * β) (k : ℕ) : 0 ≤ slopeSeq α β k := by
  induction k with | zero => simp | succ k ih => rw [slopeSeq_succ]; positivity

/-- Geometric-series bound $L_k(\alpha, \beta) \le 1 / (1 - \alpha \beta)$ for
$0 \le \alpha \beta < 1$. -/
theorem slopeSeq_le_inv_one_sub {α β : ℝ} (h₀ : 0 ≤ α * β) (h₁ : α * β < 1) (k : ℕ) :
    slopeSeq α β k ≤ 1 / (1 - α * β) := by
  have hden : 0 < 1 - α * β := sub_pos.mpr h₁
  have hid : 1 + α * β * (1 / (1 - α * β)) = 1 / (1 - α * β) := by field_simp [hden.ne']; ring
  induction k with
  | zero => simpa using (div_pos zero_lt_one hden).le
  | succ k ih => rw [slopeSeq_succ]; linarith [mul_le_mul_of_nonneg_left ih h₀]

/-- Strict geometric-series bound $L_k(\alpha, \beta) < 1 / (1 - \alpha \beta)$ for
$0 < \alpha \beta < 1$. -/
theorem slopeSeq_lt_inv_one_sub {α β : ℝ} (h₀ : 0 < α * β) (h₁ : α * β < 1) (k : ℕ) :
    slopeSeq α β k < 1 / (1 - α * β) := by
  have hden : 0 < 1 - α * β := sub_pos.mpr h₁
  have hid : 1 + α * β * (1 / (1 - α * β)) = 1 / (1 - α * β) := by field_simp [hden.ne']; ring
  induction k with
  | zero => simpa using div_pos zero_lt_one hden
  | succ k ih => rw [slopeSeq_succ]; linarith [mul_lt_mul_of_pos_left ih h₀]

/-- Nonnegativity of `unitSlopeSeq β k` for $\beta \ge 0$. -/
theorem unitSlopeSeq_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (k : ℕ) : 0 ≤ unitSlopeSeq β k := by
  rw [unitSlopeSeq_def]; exact slopeSeq_nonneg (by simpa using hβ₀) k

/-- Geometric-series bound $L_k \le 1 / (1 - \beta)$ for $0 \le \beta < 1$. -/
theorem unitSlopeSeq_le_inv_one_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (k : ℕ) :
    unitSlopeSeq β k ≤ 1 / (1 - β) := by
  rw [unitSlopeSeq_def]; simpa using slopeSeq_le_inv_one_sub (α := 1) (by simpa) (by simpa) k

/-- Strict geometric-series bound $L_k < 1 / (1 - \beta)$ for $0 < \beta < 1$. -/
theorem unitSlopeSeq_lt_inv_one_sub {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    unitSlopeSeq β k < 1 / (1 - β) := by
  rw [unitSlopeSeq_def]; simpa using slopeSeq_lt_inv_one_sub (α := 1) (by simpa) (by simpa) k

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable {admissible : Finset (Finset κ)} {ε γ α : ℝ}
  {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}

/-- Trace-slope bound $\hat{J}_k(P + \Delta P) \le \hat{J}_k(P) + L_k(\alpha, \beta)\,
\mathrm{Tr}(\Delta P)$ under uniform $\Omega$-invariance and gain bound $\alpha$. -/
theorem upperBellmanOp_iterate_add_le_of_gainBounded (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) {ΔP : Matrix ι ι ℝ}
    (hΔP : ΔP.PosSemidef) (hPΔ : P.1 + ΔP ∈ traceBoundedPSD ι γ) :
    ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))
        ⟨P.1 + ΔP, hPΔ⟩ ≤
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P +
        slopeSeq α β k * ΔP.trace := by
  have hαβ : 0 ≤ α * β := mul_nonneg hα hβ₀
  induction k generalizing P ΔP with
  | zero => simp
  | succ k ih =>
    rw [slopeSeq_succ, Function.iterate_succ_apply', ← sub_le_iff_le_add]
    refine le_upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β _ P fun S hS hΩ₀ ↦ ?_
    have hΩ₁ := isUniformOmegaInvariant_iff.mp hUnif (P.1 + ΔP) hPΔ S hS
    set Δact := covUpdate A W C V (P.1 + ΔP) S - covUpdate A W C V P.1 S
    have hP_psd := (mem_traceBoundedPSD_iff.mp P.2).1
    have hΔact_psd := posSemidef_covUpdate_mono A C (Q := P.1 + ΔP) hW hV hP_psd
      ((add_sub_cancel_left P.1 ΔP).symm ▸ hΔP) S
    have hΩ_eq : operatorOmega ε (covUpdate A W C V P.1 S) + Δact =
        operatorOmega ε (covUpdate A W C V (P.1 + ΔP) S) := by
      rw [← operatorOmega_add, add_sub_cancel]
    obtain ⟨Δf, _, hΔf_le, hΔf_tr⟩ := exists_posSemidef_covUpdate_add_le_of_gainBounded
      A C hW hV hP_psd hΔP S (isUniformGainBoundedOn_iff.mp hGain P.1 P.2 S hS)
    have hΔact_tr : Δact.trace ≤ α * ΔP.trace :=
      (trace_le_of_posSemidef_sub ((by dsimp only [Δact]; abel : Δf - Δact =
        covUpdate A W C V P.1 S + Δf - covUpdate A W C V (P.1 + ΔP) S) ▸ hΔf_le)).trans hΔf_tr
    have hih := ih ⟨operatorOmega ε (covUpdate A W C V P.1 S), hΩ₀⟩ hΔact_psd (hΩ_eq ▸ hΩ₁)
    rw [show (⟨operatorOmega ε (covUpdate A W C V P.1 S) + Δact, hΩ_eq ▸ hΩ₁⟩ :
        traceBoundedPSD ι γ) = ⟨operatorOmega ε (covUpdate A W C V (P.1 + ΔP) S), hΩ₁⟩ from
      Subtype.ext hΩ_eq] at hih
    have hstep := upperBellmanOp_le (hUnif.hasOmegaInvariantSensor hadm) g β
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))
      ⟨P.1 + ΔP, hPΔ⟩ hS hΩ₁
    rw [stageCost_add] at hstep
    have h1 := mul_le_mul_of_nonneg_left hih hβ₀
    have h2 := mul_le_mul_of_nonneg_left hΔact_tr (mul_nonneg hβ₀ (slopeSeq_nonneg hαβ k))
    linarith

/-- Unit-rate trace-slope bound
$\hat{J}_k(P + \Delta P) \le \hat{J}_k(P) + L_k\,\mathrm{Tr}(\Delta P)$. -/
theorem upperBellmanOp_iterate_add_le (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) {ΔP : Matrix ι ι ℝ}
    (hΔP : ΔP.PosSemidef) (hPΔ : P.1 + ΔP ∈ traceBoundedPSD ι γ) :
    ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))
        ⟨P.1 + ΔP, hPΔ⟩ ≤
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P +
        unitSlopeSeq β k * ΔP.trace :=
  upperBellmanOp_iterate_add_le_of_gainBounded hadm hW hV hUnif hGain zero_le_one g hβ₀ c k P
    hΔP hPΔ

/-- One-step Bellman defect lower bound $(T\hat{J}_k)(P) \le (\hat{T}\hat{J}_k)(P)$. -/
theorem bellmanOp_le_upperBellmanOp_iterate_const (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hε : 0 ≤ ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV hAsmp2) g β
        ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) P ≤
      upperBellmanOp hAsmp2 g β ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)) P := by
  refine le_upperBellmanOp hAsmp2 g β _ P fun S hS hΩ ↦ ?_
  have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp P.2).1 S
  have hsub :
      (operatorOmega ε (covUpdate A W C V P.1 S) - covUpdate A W C V P.1 S).PosSemidef := by
    rw [operatorOmega_def, add_sub_cancel_left]; exact Matrix.PosSemidef.one.smul (by positivity)
  have hmem := mem_traceBoundedPSD_of_le hcov hsub hΩ
  exact (bellmanOp_le hadm _ g β _ P hS hmem).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (upperBellmanOp_iterate_const_mono hW hV hε hAsmp2 g hβ₀ c k
      (P := ⟨covUpdate A W C V P.1 S, hmem⟩) (Q := ⟨operatorOmega ε _, hΩ⟩) hsub) hβ₀))

/-- Two-sided one-step Bellman defect bound
$0 \le (\hat{T}\hat{J}_k)(P) - (T\hat{J}_k)(P) \le 2\epsilon n^2 / (1 - \alpha\beta)$. -/
theorem upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hαβ : α * β < 1) (c : ℝ) (k : ℕ)
    (P : traceBoundedPSD ι γ) :
    0 ≤ upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β ((upperBellmanOp
          (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P -
        bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β ((upperBellmanOp
            (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P ∧
      upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β ((upperBellmanOp
          (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P -
        bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β ((upperBellmanOp
            (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - α * β)) := by
  let hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV hAsmp2
  let Jk := (upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)
  refine ⟨sub_nonneg.mpr
    (bellmanOp_le_upperBellmanOp_iterate_const hadm hW hV hε hAsmp2 g hβ₀ c k P), ?_⟩
  rw [sub_le_iff_le_add']
  obtain ⟨S, hS_feas, hmin⟩ := exists_mem_feasibleSensors_eq_bellmanOp hadm hAsmp1 g β Jk P
  have hS_adm := (mem_feasibleSensors_iff.mp hS_feas).1
  have hcov_mem := (mem_feasibleSensors_iff.mp hS_feas).2
  have hΩ_mem := isUniformOmegaInvariant_iff.mp hUnif P.1 P.2 S hS_adm
  set ΔQ : Matrix ι ι ℝ := (2 * ε * (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)
  have hΔQ_tr : ΔQ.trace = 2 * ε * (Fintype.card ι : ℝ) ^ 2 := by
    dsimp only [ΔQ]; rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; ring
  have hQ_add : covUpdate A W C V P.1 S + ΔQ = operatorOmega ε (covUpdate A W C V P.1 S) :=
    (operatorOmega_def ε _).symm
  have hprop4 := upperBellmanOp_iterate_add_le_of_gainBounded hadm hW hV hUnif hGain hα g hβ₀ c k
    ⟨covUpdate A W C V P.1 S, hcov_mem⟩ (Matrix.PosSemidef.one.smul (by positivity))
    (hQ_add ▸ hΩ_mem)
  rw [show (⟨covUpdate A W C V P.1 S + ΔQ, hQ_add ▸ hΩ_mem⟩ : traceBoundedPSD ι γ) =
      ⟨operatorOmega ε (covUpdate A W C V P.1 S), hΩ_mem⟩ from Subtype.ext hQ_add,
    hΔQ_tr] at hprop4
  have hupper := upperBellmanOp_le hAsmp2 g β Jk P hS_adm hΩ_mem
  have hslope_le : β * slopeSeq α β k ≤ 1 / (1 - α * β) :=
    (mul_le_of_le_one_left (slopeSeq_nonneg (mul_nonneg hα hβ₀) k) hβ₁).trans
      (slopeSeq_le_inv_one_sub (mul_nonneg hα hβ₀) hαβ k)
  have h1 := mul_le_mul_of_nonneg_left hprop4 hβ₀
  have h2 := mul_le_mul_of_nonneg_right hslope_le (show 0 ≤ 2 * ε * (Fintype.card ι : ℝ) ^ 2 by
    positivity)
  rw [hmin]; linarith

/-- Unit-rate one-step Bellman defect bound
$0 \le (\hat{T}\hat{J}_k)(P) - (T\hat{J}_k)(P) \le 2\epsilon n^2 / (1 - \beta)$. -/
theorem upperBellmanOp_sub_bellmanOp_iterate_le (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (c : ℝ) (k : ℕ) (P : traceBoundedPSD ι γ) :
    0 ≤ upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β ((upperBellmanOp
          (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P -
        bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β ((upperBellmanOp
            (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P ∧
      upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β ((upperBellmanOp
          (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P -
        bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β ((upperBellmanOp
            (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) P ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - β)) := by
  simpa using upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε hGain
    zero_le_one g hβ₀ hβ₁.le (by simpa using hβ₁) c k P

/-- Supremum-norm one-step Bellman defect bound $\|\hat{T}\hat{J}_k - T\hat{J}_k\|_\infty \le
2\epsilon n^2 / (1 - \alpha\beta)$. -/
theorem norm_upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hαβ : α * β < 1) (c : ℝ) (k : ℕ) :
    ‖upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β
        ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) -
      bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
        (hUnif.hasOmegaInvariantSensor hadm)) g β
        ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - α * β)) := by
  refine norm_sub_le_of_forall_abs_le
    (mul_nonneg (by positivity) (div_nonneg zero_le_one (sub_pos.mpr hαβ).le)) fun P ↦ ?_
  have h := upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε hGain hα g
    hβ₀ hβ₁ hαβ c k P
  exact (abs_of_nonneg h.1).trans_le h.2

/-- Unit-rate supremum-norm one-step Bellman defect bound. -/
theorem norm_upperBellmanOp_sub_bellmanOp_iterate_le (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (c : ℝ) (k : ℕ) :
    ‖upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β
        ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c)) -
      bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
        (hUnif.hasOmegaInvariantSensor hadm)) g β
        ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - β)) := by
  simpa using norm_upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
    hGain zero_le_one g hβ₀ hβ₁.le (by simpa using hβ₁) c k

end SlopeAndDefectBounds

/-! ### Gap recursion and suboptimality bounds for value iterates and fixed points -/

section GapAndValueBounds

/-- Error gap recursion $\ell_0(\beta, B) = 0$,
$\ell_{k+1}(\beta, B) = \beta \ell_k(\beta, B) + B$. -/
def gapSeq (β B : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => β * gapSeq β B k + B

@[simp, grind =] lemma gapSeq_zero (β B : ℝ) : gapSeq β B 0 = 0 := by rfl
@[simp, grind =] lemma gapSeq_succ (β B : ℝ) (k : ℕ) :
    gapSeq β B (k + 1) = β * gapSeq β B k + B := by rfl

/-- Uniform upper bound $\ell_k(\beta, B) \le B / (1 - \beta)$ for $B \ge 0$ and
$0 \le \beta < 1$. -/
theorem gapSeq_le {β B : ℝ} (hB : 0 ≤ B) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (k : ℕ) :
    gapSeq β B k ≤ B / (1 - β) := by
  have hden : 0 < 1 - β := sub_pos.mpr hβ₁
  have hid : β * (B / (1 - β)) + B = B / (1 - β) := by field_simp [hden.ne']; ring
  induction k with
  | zero => simp [div_nonneg hB hden.le]
  | succ k ih => rw [gapSeq_succ]; linarith [mul_le_mul_of_nonneg_left ih hβ₀]

variable {ι : Type*} [Fintype ι]

private lemma norm_sub_le_of_sandwich {γ : ℝ} {L M U : BoundedValFun ι γ}
    (hLM : ∀ P, L P ≤ M P) (hMU : ∀ P, M P ≤ U P) : ‖L - M‖ ≤ ‖L - U‖ := by
  refine norm_sub_le_of_forall_abs_le (norm_nonneg _) fun P ↦ ?_
  have h1 : 0 ≤ M P - L P := sub_nonneg.mpr (hLM P)
  have h2 : M P - L P ≤ U P - L P := sub_le_sub_right (hMU P) _
  have h3 : U P - L P ≤ |L P - U P| := by rw [abs_sub_comm]; exact le_abs_self _
  rw [abs_sub_comm, abs_of_nonneg h1]; exact h2.trans (h3.trans (abs_sub_apply_le_norm L U P))

/-- Loewner upper sandwich $\Theta''(X) \preceq \Omega(X)$ on $\mathbb{S}_+^n$ for nonempty
$\iota$ and $\epsilon > 0$. -/
theorem posSemidef_operatorOmega_sub_quantizerThetaDoublePrime [DecidableEq ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    (operatorOmega ε X - quantizerThetaDoublePrime ε X).PosSemidef := by
  have heq : operatorOmega ε X - quantizerThetaDoublePrime ε X =
      (operatorOmega ε X - quantizerTheta ε X) +
        (quantizerTheta ε X - quantizerThetaDoublePrime ε X) := by abel
  exact heq ▸ (posSemidef_operatorOmega_sub_quantizerTheta hε hX).add
    (posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime hε hX)

variable {κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {admissible : Finset (Finset κ)} {ε γ α : ℝ}
  {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}

/-- Finite-horizon bound $\|J_k - \hat{J}_k\|_\infty \le \ell_k(\beta, 2\epsilon n^2 / (1 -
\alpha\beta))$. -/
theorem norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_gapSeq (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hαβ : α * β < 1) (c : ℝ) (k : ℕ) :
    ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β)^[k] (constBoundedValFun c)) -
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖ ≤
      gapSeq β (2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - α * β))) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gapSeq_succ]
    let hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
    let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV hAsmp2
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (bellmanOp hadm hAsmp1 g β ((bellmanOp hadm hAsmp1 g β)^[k] (constBoundedValFun c)))
      (bellmanOp hadm hAsmp1 g β ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)))
      (upperBellmanOp hAsmp2 g β ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c)))
    have h1 := norm_bellmanOp_sub_le hadm hAsmp1 g hβ₀
      ((bellmanOp hadm hAsmp1 g β)^[k] (constBoundedValFun c))
      ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c))
    have h2 := norm_upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
      hGain hα g hβ₀ hβ₁ hαβ c k
    rw [norm_sub_rev] at h2; linarith [mul_le_mul_of_nonneg_left ih hβ₀]

/-- Uniform-in-$k$ bound $\|J_k - \hat{J}_k\|_\infty \le 2\epsilon n^2 / ((1 - \beta)(1 -
\alpha\beta))$. -/
theorem norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) (c : ℝ) (k : ℕ) :
    ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β)^[k] (constBoundedValFun c)) -
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) := by
  have hB : 0 ≤ 2 * ε * (Fintype.card ι : ℝ) ^ 2 * (1 / (1 - α * β)) :=
    mul_nonneg (by positivity) (div_nonneg zero_le_one (sub_pos.mpr hαβ).le)
  refine (norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_gapSeq hadm hW hV hUnif hε hGain
    hα g hβ₀ hβ₁.le hαβ c k).trans ((gapSeq_le hB hβ₀ hβ₁ k).trans_eq ?_)
  field_simp [(sub_pos.mpr hβ₁).ne', (sub_pos.mpr hαβ).ne']

/-- Unit-rate uniform-in-$k$ bound
$\|J_k - \hat{J}_k\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$. -/
theorem norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (c : ℝ) (k : ℕ) :
    ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g β)^[k] (constBoundedValFun c)) -
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε hGain
    zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁) c k).trans_eq (by ring)

/-- Asymptotic bound $\limsup_{k \to \infty} \|J_k - \hat{J}_k\|_\infty \le
2\epsilon n^2 / ((1 - \beta)(1 - \alpha\beta))$. -/
theorem limsup_norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) (c : ℝ) :
    Filter.limsup (fun k ↦ ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm
        hε hW hV (hUnif.hasOmegaInvariantSensor hadm)) g β)^[k] (constBoundedValFun c)) -
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖)
        atTop ≤ 2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) :=
  Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦
      norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
        hGain hα g hβ₀ hβ₁ hαβ c k)

/-- Unit-rate asymptotic bound $\limsup_{k \to \infty} \|J_k - \hat{J}_k\|_\infty \le
2\epsilon n^2 / (1 - \beta)^2$. -/
theorem limsup_norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (c : ℝ) :
    Filter.limsup (fun k ↦ ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm
        hε hW hV (hUnif.hasOmegaInvariantSensor hadm)) g β)^[k] (constBoundedValFun c)) -
      ((upperBellmanOp (hUnif.hasOmegaInvariantSensor hadm) g β)^[k] (constBoundedValFun c))‖)
        atTop ≤ 2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (limsup_norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
    hGain zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁) c).trans_eq (by ring)

/-- Fixed-point supremum-norm gap $\|J^* - \hat{J}^*\|_\infty \le
2\epsilon n^2 / ((1 - \beta)(1 - \alpha\beta))$. -/
theorem norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 ≤ ε) (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        upperOptimalValFun (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) := by
  let hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV hAsmp2
  exact le_of_tendsto (((tendsto_iterate_bellmanOp hadm hAsmp1 g hβ₀ hβ₁
      (constBoundedValFun 0)).sub
    (tendsto_iterate_upperBellmanOp hAsmp2 g hβ₀ hβ₁ (constBoundedValFun 0))).norm)
    (Eventually.of_forall fun k ↦
      norm_bellmanOp_iterate_sub_upperBellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
        hGain hα g hβ₀ hβ₁ hαβ 0 k)

/-- Unit-rate fixed-point supremum-norm gap $\|J^* - \hat{J}^*\|_\infty \le
2\epsilon n^2 / (1 - \beta)^2$. -/
theorem norm_optimalValFun_sub_upperOptimalValFun_le (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        upperOptimalValFun (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε hGain
    zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁)).trans_eq (by ring)

/-- Sandwich norm comparison $\|J_k - \bar{J}_k\|_\infty \le \|J_k - \hat{J}_k\|_\infty$. -/
theorem norm_bellmanOp_iterate_sub_modifiedBellmanOp_iterate_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (c : ℝ) (k : ℕ) :
    ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
          g β)^[k] (constBoundedValFun c)) -
        ((modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] (constBoundedValFun c))‖ ≤
      ‖((bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
            g β)^[k] (constBoundedValFun c)) -
          ((upperBellmanOp hAsmp2 g β)^[k] (constBoundedValFun c))‖ :=
  norm_sub_le_of_sandwich
    (bellmanOp_iterate_const_le_modifiedBellmanOp_iterate hadm hW hV hε hAsmp2 g hβ₀ c k)
    (modifiedBellmanOp_iterate_const_le_upperBellmanOp_iterate hW hV hε hAsmp2 g hβ₀ c k)

/-- General quantizer fixed-point suboptimality bound
$\|J^* - J_{\Theta_{\mathrm{gen}}}^*\|_\infty \le 2\epsilon n^2 / ((1 - \beta)(1 - \alpha\beta))$
when $X \preceq \Theta_{\mathrm{gen}}(X) \preceq \Omega(X)$. -/
theorem norm_optimalValFun_sub_stepOptimalValFun_le (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 ≤ ε)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V)
    {Θ_gen : Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hΘ_lo : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (Θ_gen X - X).PosSemidef)
    (hΘ_hi : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (operatorOmega ε X - Θ_gen X).PosSemidef)
    (hFeasΘ : ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, Θ_gen (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ)
    (hα : 0 ≤ α) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        stepOptimalValFun hFeasΘ g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) :=
  (norm_sub_le_of_sandwich
    (fun P ↦ (optimalValFun_le_stepOptimalValFun_and_le_upperOptimalValFun hadm hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) hΘ_lo hΘ_hi hFeasΘ g hβ₀ hβ₁ P).1)
    (fun P ↦ (optimalValFun_le_stepOptimalValFun_and_le_upperOptimalValFun hadm hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) hΘ_lo hΘ_hi hFeasΘ g hβ₀ hβ₁ P).2)).trans
    (norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε hGain hα g
      hβ₀ hβ₁ hαβ)

/-- Modified optimal value suboptimality bound $\|J^* - \bar{J}^*\|_\infty \le
2\epsilon n^2 / ((1 - \beta)(1 - \alpha\beta))$. -/
theorem norm_optimalValFun_sub_modifiedOptimalValFun_le_of_gainBounded
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 < ε)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        modifiedOptimalValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) :=
  (norm_sub_le_of_sandwich
    (optimalValFun_le_modifiedOptimalValFun hadm hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁)
    (modifiedOptimalValFun_le_upperOptimalValFun hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁)).trans
    (norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε.le hGain hα g
      hβ₀ hβ₁ hαβ)

/-- Unit-rate modified optimal value suboptimality bound $\|J^* - \bar{J}^*\|_\infty \le
2\epsilon n^2 / (1 - \beta)^2$. -/
theorem norm_optimalValFun_sub_modifiedOptimalValFun_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 < ε) (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        modifiedOptimalValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (norm_optimalValFun_sub_modifiedOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε hGain
    zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁)).trans_eq (by ring)

/-- Asymptotic suboptimality bound $\limsup_{k \to \infty} \|J^* - \bar{T}^k J_0\|_\infty \le
2\epsilon n^2 / ((1 - \beta)(1 - \alpha\beta))$. -/
theorem limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le_of_gainBounded
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 < ε)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) (c : ℝ) :
    Filter.limsup (fun k ↦ ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm
        hε.le hW hV (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
      (modifiedBellmanOp hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g β)^[k]
        (constBoundedValFun c)‖) atTop ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β)) := by
  let hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2
  rw [(((tendsto_const_nhds (x := optimalValFun hadm hAsmp1 g hβ₀ hβ₁)).sub
    (tendsto_iterate_modifiedBellmanOp hε hW hV hAsmp2 g hβ₀ hβ₁
      (constBoundedValFun c))).norm).limsup_eq]
  exact norm_optimalValFun_sub_modifiedOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε hGain
    hα g hβ₀ hβ₁ hαβ

/-- Unit-rate asymptotic suboptimality bound
$\limsup_{k \to \infty} \|J^* - \bar{T}^k J_0\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$. -/
theorem limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hε : 0 < ε) (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (c : ℝ) :
    Filter.limsup (fun k ↦ ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm
        hε.le hW hV (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
      (modifiedBellmanOp hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g β)^[k]
        (constBoundedValFun c)‖) atTop ≤ 2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le_of_gainBounded hadm hW hV hUnif hε
    hGain zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁) c).trans_eq (by ring)

/-- Suboptimality bound $\|J^* - J_{\Theta''}^*\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$ for
the optimal diagonal-shift quantizer $\Theta''$ on nonempty $\iota$. -/
theorem norm_optimalValFun_sub_quantizerThetaDoublePrime_optimal_le [Nonempty ι]
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V) (hε : 0 < ε)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        stepOptimalValFun (hasQuantizerInvariantSensor_of_sandwich hW hV
          (hUnif.hasOmegaInvariantSensor hadm)
          (fun _ hX ↦ posSemidef_quantizerThetaDoublePrime_sub hε hX)
          (fun _ hX ↦ posSemidef_operatorOmega_sub_quantizerThetaDoublePrime hε hX)) g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (norm_optimalValFun_sub_stepOptimalValFun_le hadm hW hV hUnif hε.le hGain
    (fun _ hX ↦ posSemidef_quantizerThetaDoublePrime_sub hε hX)
    (fun _ hX ↦ posSemidef_operatorOmega_sub_quantizerThetaDoublePrime hε hX) _ zero_le_one g hβ₀
    hβ₁ (by simpa using hβ₁)).trans_eq (by ring)

end GapAndValueBounds

/-! ### Suboptimal greedy policy guarantees -/

section PolicySuboptimality

section SubsingletonQuantizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `[Subsingleton ι]`, the mesh quantizer $\Theta$ is unconditionally Loewner-monotone. -/
theorem posSemidef_quantizerTheta_mono_of_subsingleton [Subsingleton ι] {ε : ℝ} (hε : 0 < ε)
    {P Q : Matrix ι ι ℝ} (hPQ : (Q - P).PosSemidef) :
    (quantizerTheta ε Q - quantizerTheta ε P).PosSemidef := by
  let d : ι → ℝ := fun i ↦
    ε * ((roundNearest (ε⁻¹ * Q i i) : ℝ) - (roundNearest (ε⁻¹ * P i i) : ℝ))
  have hd : 0 ≤ d := fun i ↦ mul_nonneg hε.le <| sub_nonneg.mpr <| Int.cast_le.mpr <|
    roundNearest_mono <| mul_le_mul_of_nonneg_left (sub_nonneg.mp hPQ.diag_nonneg)
      (inv_nonneg.mpr hε.le)
  have heq : quantizerTheta ε Q - quantizerTheta ε P = Matrix.diagonal d := by
    ext i j; cases Subsingleton.elim i j
    simp only [Matrix.sub_apply, quantizerTheta_apply, ↓reduceIte, Matrix.diagonal_apply_eq, d]
    ring
  exact heq ▸ Matrix.PosSemidef.diagonal hd

end SubsingletonQuantizer

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable {admissible : Finset (Finset κ)} {ε γ α : ℝ}
  {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}

/-- Unconditional policy lower bound $J^*(P) \le J^{\pi'}(P)$ on $\mathbb{S}_+^n(\gamma)$. -/
theorem optimalValFun_le_suboptimalPolicyValFun (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hε : 0 < ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
        g hβ₀ hβ₁ P ≤ suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P := by
  rw [suboptimalPolicyValFun_def]
  exact optimalValFun_le_policyValFun hadm _ g hβ₀ hβ₁
    (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P

/-- Repaired policy upper bound $J^{\pi'}(P) \le \bar{J}^*(P)$ under quantizer-step monotonicity
$\bar{J}^*(f(P, S)) \le \bar{J}^*(\Theta(f(P, S)))$. -/
theorem suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hStepMono : ∀ P : traceBoundedPSD ι γ, ∀ S ∈ admissible,
      ∀ (hcov : covUpdate A W C V P.1 S ∈ traceBoundedPSD ι γ)
        (hΘ : quantizerTheta ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ),
        modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ ⟨covUpdate A W C V P.1 S, hcov⟩ ≤
          modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
            ⟨quantizerTheta ε (covUpdate A W C V P.1 S), hΘ⟩)
    (P : traceBoundedPSD ι γ) :
    suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P ≤
      modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P := by
  let hπ := isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁
  let Jbar := modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
  have hstep : ∀ Q : traceBoundedPSD ι γ, policyBellmanOp hπ g β Jbar Q ≤ Jbar Q := fun Q ↦ by
    dsimp only [Jbar]
    rw [policyBellmanOp_apply, suboptimalPolicy_min_eq, ← congrArg (fun F ↦ F Q)
      (modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁)]
    refine le_modifiedBellmanOp hε hW hV hAsmp2 g β _ Q fun S hS hΘ ↦ ?_
    have hcov_psd := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp Q.2).1 S
    have hcov := mem_traceBoundedPSD_of_le hcov_psd (posSemidef_quantizerTheta_sub hε hcov_psd) hΘ
    exact (bellmanOp_le hadm _ g β _ Q hS hcov).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hStepMono Q S hS hcov hΘ) hβ₀))
  have hiter : ∀ k Q, ((policyBellmanOp hπ g β)^[k] Jbar) Q ≤ Jbar Q := fun k ↦ by
    induction k with
    | zero => intro Q; simp
    | succ k ih =>
      intro Q; rw [Function.iterate_succ_apply']
      exact (policyBellmanOp_mono hπ g hβ₀ ih Q).trans (hstep Q)
  rw [suboptimalPolicyValFun_def]
  exact le_of_tendsto (tendsto_apply_of_tendsto_boundedValFun
    (tendsto_iterate_policyBellmanOp hπ g hβ₀ hβ₁ Jbar) P)
    (Eventually.of_forall fun k ↦ hiter k P)

/-- Policy suboptimality bound $\|J^* - J^{\pi'}\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$
under quantizer-step monotonicity. -/
theorem norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_step_mono (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hStepMono : ∀ P : traceBoundedPSD ι γ, ∀ S ∈ admissible,
      ∀ (hcov : covUpdate A W C V P.1 S ∈ traceBoundedPSD ι γ)
        (hΘ : quantizerTheta ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ),
        modifiedOptimalValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁
            ⟨covUpdate A W C V P.1 S, hcov⟩ ≤
          modifiedOptimalValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁
            ⟨quantizerTheta ε (covUpdate A W C V P.1 S), hΘ⟩) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        suboptimalPolicyValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) hadm g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  (norm_sub_le_of_sandwich
    (optimalValFun_le_suboptimalPolicyValFun hadm hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁)
    (suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono hadm hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁ hStepMono)).trans
    (norm_optimalValFun_sub_modifiedOptimalValFun_le hadm hW hV hUnif hε hGain g hβ₀ hβ₁)

/-- Loewner monotonicity of $\bar{J}^*$ on `[Subsingleton ι]`. -/
theorem modifiedOptimalValFun_mono_of_subsingleton [Subsingleton ι] (hW : W.PosDef)
    (hV : V.PosDef) (hε : 0 < ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {P Q : traceBoundedPSD ι γ}
    (hPQ : (Q.1 - P.1).PosSemidef) :
    modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P ≤
      modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ Q := by
  have hmod : modifiedBellmanOp hε hW hV hAsmp2 g β =
      stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β :=
    funext (modifiedBellmanOp_def hε hW hV hAsmp2 g β)
  exact apply_le_apply_of_tendsto (tendsto_iterate_modifiedBellmanOp hε hW hV hAsmp2 g hβ₀ hβ₁ _)
    (tendsto_iterate_modifiedBellmanOp hε hW hV hAsmp2 g hβ₀ hβ₁ _) (fun k ↦ by
      rw [hmod]; exact stepBellmanOp_iterate_const_mono _
        (fun _ hP S _ ↦ posSemidef_quantizerTheta hε (posSemidef_covUpdate A C hW hV hP S))
        (fun _ _ hP hSub S _ ↦ posSemidef_quantizerTheta_mono_of_subsingleton hε
          (posSemidef_covUpdate_mono A C hW hV hP hSub S)) g hβ₀ 0 k hPQ)

/-- Unconditional scalar ($|\iota| \le 1$) policy sandwich
$J^*(P) \le J^{\pi'}(P) \le \bar{J}^*(P)$. -/
theorem suboptimalPolicyValFun_le_modifiedOptimalValFun_of_subsingleton [Subsingleton ι]
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
        g hβ₀ hβ₁ P ≤ suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P ∧
      suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P ≤
        modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P :=
  ⟨optimalValFun_le_suboptimalPolicyValFun hadm hW hV hε hAsmp2 g hβ₀ hβ₁ P,
    suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono hadm hW hV hε hAsmp2 g hβ₀ hβ₁
      (fun Q S _ _ _ ↦ modifiedOptimalValFun_mono_of_subsingleton hW hV hε hAsmp2 g hβ₀ hβ₁
        (posSemidef_quantizerTheta_sub hε
          (posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp Q.2).1 S))) P⟩

/-- Unconditional scalar ($|\iota| \le 1$) policy suboptimality bound
$\|J^* - J^{\pi'}\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$. -/
theorem norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_subsingleton [Subsingleton ι]
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁ -
        suboptimalPolicyValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) hadm g hβ₀ hβ₁‖ ≤
      2 * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 2 :=
  norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_step_mono hadm hW hV hε hUnif hGain g hβ₀
    hβ₁ (fun Q S _ _ _ ↦ modifiedOptimalValFun_mono_of_subsingleton hW hV hε
      (hUnif.hasOmegaInvariantSensor hadm) g hβ₀ hβ₁
      (posSemidef_quantizerTheta_sub hε
        (posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp Q.2).1 S)))

/-- Unconditional arbitrary-dimension policy performance loss
$J^{\pi'}(P) \le J^*(P) + (\beta / (1 - \beta)) \|\bar{J}^* - J^*\|_\infty$. -/
theorem suboptimalPolicyValFun_le_optimalValFun_add (hadm : admissible.Nonempty) (hW : W.PosDef)
    (hV : V.PosDef) (hε : 0 < ε) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P ≤
      optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
          g hβ₀ hβ₁ P +
        (β / (1 - β)) * ‖modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ -
          optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
            hAsmp2) g hβ₀ hβ₁‖ := by
  let hAsmp1 := hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2
  let Jstar := optimalValFun hadm hAsmp1 g hβ₀ hβ₁
  let Jbar := modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
  let hπ := isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁
  let Jpi := suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁
  have hstep : ∀ Q : traceBoundedPSD ι γ,
      Jpi Q - Jstar Q ≤ β * ‖Jpi - Jstar‖ + β * ‖Jbar - Jstar‖ := fun Q ↦ by
    have hpi_eq := suboptimalPolicyValFun_eq hε hW hV hAsmp2 hadm g hβ₀ hβ₁ Q
    obtain ⟨S, hS_feas, hstar_eq⟩ :=
      exists_mem_feasibleSensors_eq_bellmanOp hadm hAsmp1 g β Jstar Q
    rw [congrArg (fun F ↦ F Q) (bellmanOp_optimalValFun hadm hAsmp1 g hβ₀ hβ₁)] at hstar_eq
    have hgreedy := suboptimalPolicy_le hε hW hV hAsmp2 hadm g hβ₀ hβ₁ Q
      (mem_feasibleSensors_iff.mp hS_feas).1 (mem_feasibleSensors_iff.mp hS_feas).2
    let Qpi : traceBoundedPSD ι γ :=
      ⟨covUpdate A W C V Q.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ Q.1),
        (isInvariantPolicy_iff.mp hπ Q.1 Q.2).2⟩
    let Qstar : traceBoundedPSD ι γ :=
      ⟨covUpdate A W C V Q.1 S, (mem_feasibleSensors_iff.mp hS_feas).2⟩
    have hm1 := mul_le_mul_of_nonneg_left
      (optimalValFun_le_modifiedOptimalValFun hadm hW hV hε hAsmp2 g hβ₀ hβ₁ Qpi) hβ₀
    have hm2 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_sub_apply_le_norm Jpi Jstar Qpi)) hβ₀
    have hm3 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_sub_apply_le_norm Jbar Jstar Qstar)) hβ₀
    dsimp only [Jstar, Jbar, Jpi] at *; linarith
  have hnorm : ‖Jpi - Jstar‖ ≤ (β / (1 - β)) * ‖Jbar - Jstar‖ := by
    have hle := norm_sub_le_of_forall_abs_le (by positivity) fun Q ↦
      (abs_of_nonneg (sub_nonneg.mpr
        (optimalValFun_le_suboptimalPolicyValFun hadm hW hV hε hAsmp2 g hβ₀ hβ₁ Q))).trans_le
        (hstep Q)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hβ₁), mul_comm]; linarith
  have hpt := (le_abs_self (Jpi P - Jstar P)).trans (abs_sub_apply_le_norm Jpi Jstar P)
  dsimp only [Jstar, Jbar, Jpi] at *; linarith

/-- Unconditional arbitrary-dimension policy suboptimality bound $\|J^{\pi'} - J^*\|_\infty \le
2\beta\epsilon n^2 / ((1 - \beta)^2 (1 - \alpha\beta))$. -/
theorem norm_suboptimalPolicyValFun_sub_optimalValFun_le_of_gainBounded
    (hadm : admissible.Nonempty) (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ α A W C V) (hα : 0 ≤ α) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hαβ : α * β < 1) :
    ‖suboptimalPolicyValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) hadm g hβ₀ hβ₁ -
        optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁‖ ≤
      2 * β * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) ^ 2 * (1 - α * β)) := by
  let hAsmp2 := hUnif.hasOmegaInvariantSensor hadm
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1αβ : 0 < 1 - α * β := sub_pos.mpr hαβ
  refine norm_sub_le_of_forall_abs_le (div_nonneg (by positivity) (by positivity)) fun P ↦ ?_
  have hlo := optimalValFun_le_suboptimalPolicyValFun hadm hW hV hε hAsmp2 g hβ₀ hβ₁ P
  have hhi := suboptimalPolicyValFun_le_optimalValFun_add hadm hW hV hε hAsmp2 g hβ₀ hβ₁ P
  have hmain := norm_optimalValFun_sub_modifiedOptimalValFun_le_of_gainBounded hadm hW hV hUnif hε
    hGain hα g hβ₀ hβ₁ hαβ
  rw [norm_sub_rev] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg hβ₀ h1β.le)
  have halg : (β / (1 - β)) * (2 * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) * (1 - α * β))) =
      2 * β * ε * (Fintype.card ι : ℝ) ^ 2 / ((1 - β) ^ 2 * (1 - α * β)) := by
    field_simp [h1β.ne', h1αβ.ne']
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

/-- Unconditional unit-rate arbitrary-dimension policy suboptimality bound
$\|J^{\pi'} - J^*\|_\infty \le 2\beta\epsilon n^2 / (1 - \beta)^3$. -/
theorem norm_suboptimalPolicyValFun_sub_optimalValFun_le (hadm : admissible.Nonempty)
    (hW : W.PosDef) (hV : V.PosDef) (hε : 0 < ε)
    (hUnif : IsUniformOmegaInvariant admissible ε γ A W C V)
    (hGain : IsUniformGainBoundedOn admissible γ 1 A W C V) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ‖suboptimalPolicyValFun hε hW hV (hUnif.hasOmegaInvariantSensor hadm) hadm g hβ₀ hβ₁ -
        optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV
          (hUnif.hasOmegaInvariantSensor hadm)) g hβ₀ hβ₁‖ ≤
      2 * β * ε * (Fintype.card ι : ℝ) ^ 2 / (1 - β) ^ 3 :=
  (norm_suboptimalPolicyValFun_sub_optimalValFun_le_of_gainBounded hadm hW hV hε hUnif hGain
    zero_le_one g hβ₀ hβ₁ (by simpa using hβ₁)).trans_eq (by ring)

end PolicySuboptimality

/-! ### Concrete two-dimensional multi-sensor joint non-vacuity witness -/

section NonVacuityWitness

private noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 5, 1 / 10], ![0, 1 / 5]]

private noncomputable def witnessC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 1]]

private lemma witness_posSemidef_AAt :
    ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessA * witnessAᵀ).PosSemidef := by
  have heq : (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessA * witnessAᵀ =
      Matrix.of ![![(1 / 20 : ℝ), (-1 / 50 : ℝ)], ![(-1 / 50 : ℝ), (3 / 50 : ℝ)]] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [witnessA] <;> norm_num
  exact heq ▸ (Matrix.posSemidef_fin_two_ofReal_iff (1 / 20) (-1 / 50) (3 / 50)).mpr (by norm_num)

private lemma witness_posSemidef_AtA :
    ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessAᵀ * witnessA).PosSemidef := by
  have heq : (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessAᵀ * witnessA =
      Matrix.of ![![(3 / 50 : ℝ), (-1 / 50 : ℝ)], ![(-1 / 50 : ℝ), (1 / 20 : ℝ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact heq ▸ (Matrix.posSemidef_fin_two_ofReal_iff (3 / 50) (-1 / 50) (1 / 20)).mpr (by norm_num)

/-- Joint multi-dimensional multi-sensor non-vacuity witness: there exist a coupled Schur-stable
$2 \times 2$ state matrix $A$, two distinct sensors $C \in \mathbb{R}^{2 \times 2}$, $W = I_2$,
$V = I_2$, `singleSensorAdmissible (Fin 2)`, $\beta = 1/2$, $\epsilon = 1/10$, and $\gamma = 10$
simultaneously satisfying `IsUniformOmegaInvariant`, unit-rate `IsUniformGainBoundedOn`,
`HasOmegaInvariantSensor`, and `HasInvariantPolicy`, with
$\|J^* - \bar{J}^*\|_\infty \le 16/5$ and $\|J^{\pi'} - J^*\|_\infty \le 16/5$. -/
theorem nonvacuous_twoDim_multiSensor_bounds :
    ∃ (A W C V : Matrix (Fin 2) (Fin 2) ℝ),
      A 0 1 ≠ 0 ∧ C 0 ≠ C 1 ∧ A.IsSchurStable ∧
      ∃ (hW : W.PosDef) (hV : V.PosDef) (hadm : (singleSensorAdmissible (Fin 2)).Nonempty)
        (hUnif : IsUniformOmegaInvariant (singleSensorAdmissible (Fin 2)) (1 / 10) 10 A W C V),
        IsUniformGainBoundedOn (singleSensorAdmissible (Fin 2)) 10 1 A W C V ∧
        HasOmegaInvariantSensor (singleSensorAdmissible (Fin 2)) (1 / 10) 10 A W C V ∧
        HasInvariantPolicy (singleSensorAdmissible (Fin 2)) 10 A W C V ∧
        ‖optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm (by norm_num)
            hW hV (hUnif.hasOmegaInvariantSensor hadm)) cardSensorCost
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) -
          modifiedOptimalValFun (by norm_num : (0 : ℝ) < 1 / 10) hW hV
            (hUnif.hasOmegaInvariantSensor hadm) cardSensorCost
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)‖ ≤ 16 / 5 ∧
        ‖suboptimalPolicyValFun (by norm_num : (0 : ℝ) < 1 / 10) hW hV
            (hUnif.hasOmegaInvariantSensor hadm) hadm cardSensorCost
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) -
          optimalValFun hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm (by norm_num)
            hW hV (hUnif.hasOmegaInvariantSensor hadm)) cardSensorCost
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)‖ ≤ 16 / 5 := by
  have hA01 : witnessA 0 1 ≠ 0 := by simp [witnessA]
  have hC : witnessC 0 ≠ witnessC 1 := by
    intro h; have h01 := congrFun h 1; norm_num [witnessC] at h01
  have hSchur : witnessA.IsSchurStable := by
    rw [Matrix.isSchurStable_fin_two_iff]
    simp [witnessA, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  have hW : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hadm : (singleSensorAdmissible (Fin 2)).Nonempty :=
    ⟨{0}, mem_singleSensorAdmissible_iff.mpr (Finset.card_singleton 0)⟩
  have hUnif : IsUniformOmegaInvariant (singleSensorAdmissible (Fin 2)) (1 / 10) 10
      witnessA 1 witnessC 1 :=
    isUniformOmegaInvariant_of_contraction (by norm_num) witnessC (ρ := 1 / 10) (by norm_num)
      (by norm_num) witness_posSemidef_AtA hW hV (by simp [Matrix.trace_one]; norm_num)
  have hGain : IsUniformGainBoundedOn (singleSensorAdmissible (Fin 2)) 10 1
      witnessA 1 witnessC 1 :=
    isUniformGainBoundedOn_of_conditioned_contraction (singleSensorAdmissible (Fin 2)) witnessC
      (w₀ := 1) (w₁ := 1) (ρ₁ := 1 / 10) (ρ₂ := 1 / 10) zero_lt_one
      (by simpa using Matrix.PosSemidef.zero) (by simpa using Matrix.PosSemidef.zero)
      hV (by norm_num) witness_posSemidef_AAt witness_posSemidef_AtA (by norm_num)
  refine ⟨witnessA, 1, witnessC, 1, hA01, hC, hSchur, hW, hV, hadm, hUnif, hGain,
    hUnif.hasOmegaInvariantSensor hadm,
    hasInvariantPolicy_of_hasOmegaInvariantSensor hadm (by norm_num) hW hV
      (hUnif.hasOmegaInvariantSensor hadm),
    (norm_optimalValFun_sub_modifiedOptimalValFun_le hadm hW hV hUnif (by norm_num) hGain
      cardSensorCost (by norm_num) (by norm_num)).trans (by norm_num),
    (norm_suboptimalPolicyValFun_sub_optimalValFun_le hadm hW hV (by norm_num) hUnif hGain
      cardSensorCost (by norm_num) (by norm_num)).trans (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2012_12842
