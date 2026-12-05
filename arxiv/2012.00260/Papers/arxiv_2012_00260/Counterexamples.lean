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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2012_00260.ErrorDynamics
public import Papers.arxiv_2012_00260.StochasticLQR

/-!
# Standing-Assumption Counterexamples for Coupled-Leader Error Formulas and Finite-Horizon Deviation

Explicit counterexamples on genuine product probability spaces satisfying every standing and local
assumption of `arXiv:2012.00260v1` (*Near-Optimal Control Strategy in Leader-Follower Networks: A
Case Study for Linear Quadratic Mean-Field Teams*):

1. **Coupled-leader (`d0 ≠ 0`) discrepancy in the quadratic error and Lyapunov trace formulas**:
   `coupledCounterexampleModel` (`dx = du = Fin 1`, $D^0_t = 1$) satisfies `SatisfiesPosAssump`,
   and for every $n \in \mathbb{N}$ its coin-flip product measure `coupledCounterexampleMeasure n`
   and Rademacher initial states `coupledCounterexamplePrim n` satisfy `IsPrimitiveIndep`,
   `SatisfiesNoiseAssump` ($\mu_x = 0$, $\Sigma_x = 1$, $\Sigma_w = 0$), and
   `IsAdmissibleStrategy`. For every $n > 0$ at $T = 2$, the true cost discrepancy equals
   $+7 / (12 n) > 0$, whereas both the unguarded relative-error integral and the unguarded
   Lyapunov trace evaluate to $-19 / (12 n) < 0$.
2. **Non-vanishing individual follower deviation at fixed finite horizon in the leaderless case**:
   `leaderlessCounterexampleModel` satisfies `IsLeaderless` and `SatisfiesPosAssump` on `ℕ → Bool`
   equipped with `leaderlessCounterexampleMeasure`. At $T = 2$ with i.i.d. Rademacher initial
   states, follower `0`'s terminal squared deviation equals $1 / 9$ for all $n \ge 1$ under
   $x^0_t \equiv \mu_x$ and $\frac{1}{9}(1 - n^{-1}) \ge 1 / 18$ for all $n \ge 2$ under
   $x^0_t \equiv \bar{x}_1$, refuting $L^2$ and in-probability convergence as $n \to \infty$.

## Main declarations

- **Coupled-leader counterexample**: `Papers.arxiv_2012_00260.coupledCounterexampleModel`,
  `Papers.arxiv_2012_00260.satisfiesPosAssump_coupledCounterexampleModel`,
  `Papers.arxiv_2012_00260.coupledCounterexampleMeasure`,
  `Papers.arxiv_2012_00260.coupledCounterexamplePrim`,
  `Papers.arxiv_2012_00260.coupledCounterexample_isPrimitiveIndep`,
  `Papers.arxiv_2012_00260.coupledCounterexample_satisfiesNoiseAssump`,
  `Papers.arxiv_2012_00260.coupledCounterexample_isAdmissibleStrategy`,
  `Papers.arxiv_2012_00260.coupledCounterexampleCovLift`,
  `Papers.arxiv_2012_00260.coupledCounterexample_teamCost_sub_optimalTeamCost`,
  `Papers.arxiv_2012_00260.coupledCounterexample_integral_errVec_tildeQ`,
  `Papers.arxiv_2012_00260.coupledCounterexample_trace_tildeM`,
  `Papers.arxiv_2012_00260.coupledCounterexample_refutes_unguarded_lemma3_and_theorem1`.
- **Leaderless finite-horizon counterexample**:
  `Papers.arxiv_2012_00260.leaderlessCounterexampleModel`,
  `Papers.arxiv_2012_00260.isLeaderless_leaderlessCounterexampleModel`,
  `Papers.arxiv_2012_00260.satisfiesPosAssump_leaderlessCounterexampleModel`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMeasure`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMeanPrim`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmpPrim`,
  `Papers.arxiv_2012_00260.leaderlessCounterexample_isPrimitiveIndep`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_satisfiesNoiseAssump`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_satisfiesNoiseAssump`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_propLeaderState_eq`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_propLeaderState_eq`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_secondMoment_eq`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_not_tendsto_l2`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_not_tendstoInMeasure`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_secondMoment_eq`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_secondMoment_ge`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_not_tendsto_l2`,
  `Papers.arxiv_2012_00260.leaderlessCounterexampleEmp_not_tendstoInMeasure`.

## Source correspondence
- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III: `\label{Lemma: Error cost function}`,
  `\label{eq:lyapunov}` (lines 345–361, 599,
  601–625), and `\label{remark:leaderless}` with the consensus corollary (lines 138–140, 662–665).

## Formalization Notes
- Statement discrepancy in `\label{Lemma: Error cost function}` and `\label{eq: delta J}`
  (`arXiv:2012.00260v1`, `Finalextended.tex` lines 345–361, 599, 601–625): when $D^0_1 \neq 0$,
  $x^0_2$ depends on $\bar{x}_1$ and correlates with $(e^0_2, e_2, \zeta_2)$, so the cross terms in
  `\eqref{eq:proof_sentence4}` need not vanish and the unguarded formulas can become negative.
- Statement discrepancy in the leaderless consensus corollary (`arXiv:2012.00260v1`,
  `Finalextended.tex` lines 662–665): at fixed finite horizon $T$, positive control penalty
  $R_t \succ 0$ prevents individual follower states $x^i_T$ from converging to $\bar{x}_1$ or
  $\mu_x$ as $n \to \infty$, even though the empirical mean $\bar{x}_t$ converges.
-/

@[expose] public section
open scoped Matrix ENNReal Topology
namespace Papers.arxiv_2012_00260
open ProbabilityTheory

section PrivateHelpers
open MeasureTheory
private noncomputable abbrev fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev radVec (b : Bool) : Fin 1 → ℝ := fun _ ↦ if b then 1 else -1
private lemma radVec_sq (b : Bool) : (radVec b 0) ^ 2 = 1 := by cases b <;> norm_num [radVec]
private lemma radVec_mul_self (b : Bool) : radVec b 0 * radVec b 0 = 1 := by
  cases b <;> norm_num [radVec]
private lemma abs_radVec (b : Bool) : |radVec b 0| = 1 := by cases b <;> norm_num [radVec]
private lemma memLp_radVec_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {e : Ω → Bool} (he : Measurable e) (k : Fin 1) :
    MemLp (fun ω ↦ radVec (e ω) k) 2 P :=
  MemLp.of_bound ((measurable_pi_apply k).comp
    ((measurable_of_finite radVec).comp he) |>.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Subsingleton.elim k 0, Real.norm_eq_abs, abs_radVec])
private lemma vecMean_radVec_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → Bool} (hmp : MeasurePreserving e P fairCoin) :
    vecMean P (fun ω ↦ radVec (e ω)) = 0 := by
  ext k; rw [Subsingleton.elim k 0, vecMean_apply, Pi.zero_apply]
  have hmap : ∫ b, radVec b 0 ∂(P.map e) = ∫ ω, radVec (e ω) 0 ∂P :=
    integral_map hmp.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable
  rw [← hmap, hmp.map_eq, fairCoin, integral_bernoulliMeasure]; norm_num [radVec]
private lemma vecCov_radVec_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → Bool} (hmp : MeasurePreserving e P fairCoin) :
    vecCov P (fun ω ↦ radVec (e ω)) = 1 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, vecCov_apply]
  have hLp := memLp_radVec_comp P hmp.measurable 0
  have hMean : ∫ ω, radVec (e ω) 0 ∂P = 0 := by
    simpa [vecMean_apply] using congrFun (vecMean_radVec_comp hmp) 0
  rw [covariance_eq_sub hLp hLp]
  simp only [Pi.mul_apply, radVec_mul_self, integral_const, probReal_univ, smul_eq_mul, mul_one,
    hMean, mul_zero, sub_zero, Matrix.one_apply_eq]
private lemma satisfiesNoiseAssump_of_radVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (prim : PrimitiveVars Ω (Fin 1) n) (T : ℕ)
    (e : Fin n → Ω → Bool) (hx : ∀ i, prim.xInit i = fun ω ↦ radVec (e i ω))
    (hw : ∀ t i, prim.w t i = 0) (hw0 : ∀ t, prim.w0 t = 0)
    (hmp : ∀ i, MeasurePreserving (e i) P fairCoin)
    (hx0 : ∀ k, MemLp (fun ω ↦ prim.x0Init ω k) 2 P) :
    SatisfiesNoiseAssump P prim T 0 1 0 := by
  rw [satisfiesNoiseAssump_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun t₁ _ t₂ _ i j ↦ ?_, fun t _ i ↦ ?_, hx0, fun t _ ↦ ?_⟩
  · rw [hx i, hx j]
    refine ⟨((measurable_of_finite radVec).comp (hmp i).measurable).aemeasurable,
      ((measurable_of_finite radVec).comp (hmp j).measurable).aemeasurable, ?_⟩
    change P.map (radVec ∘ e i) = P.map (radVec ∘ e j)
    rw [← Measure.map_map (measurable_of_finite _) (hmp i).measurable, (hmp i).map_eq,
      ← Measure.map_map (measurable_of_finite _) (hmp j).measurable, (hmp j).map_eq]
  · rw [hx i]; exact ⟨memLp_radVec_comp P (hmp i).measurable, vecMean_radVec_comp (hmp i),
      vecCov_radVec_comp (hmp i)⟩
  · rw [hw t₁ i, hw t₂ j]; exact IdentDistrib.refl aemeasurable_const
  · rw [hw t i]
    exact ⟨fun _ ↦ MemLp.zero, by ext k; simp [vecMean_apply], by ext k l; simp [vecCov_apply]⟩
  · rw [hw0 t]; exact ⟨fun _ ↦ MemLp.zero, by ext k; simp [vecMean_apply]⟩
private lemma integral_sq_ensembleMean_radVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → Fin 1 → ℝ}
    (hLp : ∀ i k, MemLp (fun ω ↦ X i ω k) 2 P) (hMean : ∀ i, vecMean P (X i) = 0)
    (hCov : ∀ i, vecCov P (X i) = 1) (hIndep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∫ ω, (ensembleMean (fun i ↦ X i ω) 0) ^ 2 ∂P = (n : ℝ)⁻¹ := by
  let barX : Ω → Fin 1 → ℝ := fun ω ↦ ensembleMean (fun i ↦ X i ω)
  have hBarLp : MemLp (fun ω ↦ barX ω 0) 2 P := memLp_ensembleMean hLp 0
  have hBarMean : ∫ ω, barX ω 0 ∂P = 0 := by
    simpa [vecMean_apply, barX] using congrFun
      (vecMean_ensembleMean hn.ne' (fun i k ↦ (hLp i k).integrable one_le_two) hMean) 0
  have hBarCov : cov[fun ω ↦ barX ω 0, fun ω ↦ barX ω 0; P] = (n : ℝ)⁻¹ := by
    simpa [vecCov_apply, barX] using
      congrFun (congrFun (vecCov_ensembleMean_of_indep hn hLp hCov hIndep) 0) 0
  rw [covariance_eq_sub hBarLp hBarLp] at hBarCov
  simp only [Pi.mul_apply, hBarMean, mul_zero, sub_zero] at hBarCov
  simpa only [sq] using hBarCov
private lemma sum_idx2 (f : Fin 1 ⊕ Fin 1 → ℝ) :
    (∑ r : Fin 1 ⊕ Fin 1, f r) = f (Sum.inl 0) + f (Sum.inr 0) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
private lemma sum_idx3 (f : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ) :
    (∑ r : (Fin 1 ⊕ Fin 1) ⊕ Fin 1, f r) =
      f (Sum.inl (Sum.inl 0)) + f (Sum.inl (Sum.inr 0)) + f (Sum.inr 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one]
private lemma satisfiesPosAssump_unit_fin1 (M : LeaderFollowerModel (Fin 1) (Fin 1))
    {c0 cq : ℝ} (hc0 : 0 ≤ c0) (hcq : 0 ≤ cq) (hq0 : ∀ t, M.q0 t = c0 • 1)
    (hq : ∀ t, M.q t = cq • 1) (hf : ∀ t, M.f t = 1) (hr0 : ∀ t, M.r0 t = 1)
    (hp : ∀ t, M.p t = 1) (hr : ∀ t, M.r t = 1) (hh : ∀ t, M.h t = 1) (T : ℕ) :
    M.SatisfiesPosAssump T := by
  have hSymmS : ∀ c : ℝ, (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := fun c ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hSymm : M.IsSymmetricCost T := by
    rw [LeaderFollowerModel.isSymmetricCost_iff]; intro t _; rw [hq0, hf, hr0, hq, hp, hr, hh]
    exact ⟨hSymmS c0, Matrix.isSymm_one, Matrix.isSymm_one, hSymmS cq, Matrix.isSymm_one,
      Matrix.isSymm_one, Matrix.isSymm_one⟩
  rw [LeaderFollowerModel.satisfiesPosAssump_iff]
  refine ⟨hSymm, fun t ht ↦ ⟨?_, ?_, hr t ▸ Matrix.PosDef.one, hr0 t ▸ Matrix.PosDef.one⟩⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (M.isSymm_q_add_p_add_h hSymm ht)) fun v ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, hq, hp, hh,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    nlinarith [sq_nonneg (v 0)]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (M.isSymm_barQ hSymm ht)) fun v ↦ ?_
    rw [LeaderFollowerModel.barQ_def]
    simp only [star_trivial, dotProduct, Matrix.mulVec, sum_idx2, hq0, hp, hf, hq,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inr 0)), sq_nonneg (v (Sum.inl 0)),
      sq_nonneg (v (Sum.inr 0))]
private def decodePrimIdx {n : ℕ} : PrimIdx 2 n → Bool → (Fin 1 → ℝ)
  | Sum.inl (some _), b => radVec b | Sum.inl none, _ => 0 | Sum.inr _, _ => 0
private lemma breveL_one_unit (M : LeaderFollowerModel (Fin 1) (Fin 1)) {c : ℝ}
    (h1 : 0 < c + 1) (ha : ∀ t, M.a t = 1) (hb : ∀ t, M.b t = 1) (hr : ∀ t, M.r t = 1)
    (hqph : M.q 2 + M.p 2 + M.h 2 = c • 1) : M.breveL 2 1 = (-c / (c + 1)) • 1 := by
  have hM2 : M.breveM 2 2 = c • 1 := by
    rw [M.breveM_of_le (by omega), M.breveM_succ_T, Matrix.riccatiStep_def, hqph]; simp
  rw [LeaderFollowerModel.breveL_def, hM2, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  have hH : M.r 1 + (M.b 1)ᵀ * (c • 1) * M.b 1 = (c + 1) • 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hr, hb, add_comm]
  rw [hH, matrix_inv_smul_real h1.ne', inv_one]
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [ha, hb, div_eq_inv_mul, mul_comm]
private lemma not_tendstoInMeasure_zero_of_sq_integral_lb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hMeas : ∀ n, Measurable (Z n)) (hBound : ∀ n ≥ 1, ∀ ω, |Z n ω| ≤ 2 / 3)
    (hLB : ∀ n ≥ 1, (1 / 18 : ℝ) ≤ ∫ ω, (Z n ω) ^ 2 ∂P) :
    ¬ MeasureTheory.TendstoInMeasure P Z Filter.atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_dist]; intro hTendsto
  have hGe : ∀ n ≥ 1, (1 / 16 : ℝ) ≤ P.real {ω | (1 / 6 : ℝ) ≤ dist (Z n ω) 0} := by
    intro n hn; set S : Set Ω := {ω | (1 / 6 : ℝ) ≤ dist (Z n ω) 0}
    have hS : MeasurableSet S := measurableSet_le measurable_const ((hMeas n).dist measurable_const)
    have hZInt : Integrable (fun ω ↦ (Z n ω) ^ 2) P :=
      Integrable.of_bound ((hMeas n).pow_const 2).aestronglyMeasurable (4 / 9)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]; nlinarith [hBound n hn ω, abs_nonneg (Z n ω)])
    have hPt : ∀ ω, (Z n ω) ^ 2 ≤ (1 / 36 : ℝ) + S.indicator (fun _ ↦ (4 / 9 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, ← sq_abs (Z n ω)]
        nlinarith [hBound n hn ω, abs_nonneg (Z n ω)]
      · rw [Set.indicator_of_notMem hω, add_zero, ← sq_abs (Z n ω)]
        have hlt : |Z n ω| < 1 / 6 := by simpa [S, Real.dist_eq, sub_zero, not_le] using hω
        nlinarith [abs_nonneg (Z n ω)]
    have hIntLe : ∫ ω, (Z n ω) ^ 2 ∂P ≤
        ∫ ω, ((1 / 36 : ℝ) + S.indicator (fun _ ↦ (4 / 9 : ℝ)) ω) ∂P :=
      integral_mono hZInt ((integrable_const _).add ((integrable_const _).indicator hS)) hPt
    have hRhsEq : ∫ ω, ((1 / 36 : ℝ) + S.indicator (fun _ ↦ (4 / 9 : ℝ)) ω) ∂P =
        1 / 36 + P.real S * (4 / 9) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
        integral_indicator hS]
      simp only [integral_const, measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul,
        one_mul]
    rw [hRhsEq] at hIntLe; linarith [hLB n hn]
  have hLim := ge_of_tendsto (hTendsto (1 / 6) (by norm_num)) (Filter.eventually_atTop.mpr ⟨1, hGe⟩)
  norm_num at hLim
end PrivateHelpers

/-! ### Section 1: Coupled-leader (`d0 ≠ 0`) counterexample -/

section CoupledCounterexample
open MeasureTheory

/-- Explicit time-invariant scalar leader-follower model (`dx = du = Fin 1`) with coupled leader
dynamics $D^0_t = 1$, $A^0_t = B^0_t = A_t = B_t = 1$, $D_t = E_t = \frac{1}{2}$, and unit cost
matrices $Q^0_t = F_t = R^0_t = Q_t = P_t = R_t = H_t = 1$. -/
@[simps] noncomputable def coupledCounterexampleModel : LeaderFollowerModel (Fin 1) (Fin 1) :=
  { a0 := fun _ ↦ 1, b0 := fun _ ↦ 1, d0 := fun _ ↦ 1, a := fun _ ↦ 1, b := fun _ ↦ 1,
    d := fun _ ↦ (1 / 2 : ℝ) • 1, e := fun _ ↦ (1 / 2 : ℝ) • 1, q0 := fun _ ↦ 1,
    f := fun _ ↦ 1, r0 := fun _ ↦ 1, q := fun _ ↦ 1, p := fun _ ↦ 1, r := fun _ ↦ 1,
    h := fun _ ↦ 1 }

/-- `coupledCounterexampleModel` satisfies `SatisfiesPosAssump T` for every horizon `T : ℕ`. -/
theorem satisfiesPosAssump_coupledCounterexampleModel (T : ℕ) :
    coupledCounterexampleModel.SatisfiesPosAssump T :=
  satisfiesPosAssump_unit_fin1 coupledCounterexampleModel zero_le_one zero_le_one
    (fun _ ↦ (one_smul ℝ _).symm) (fun _ ↦ (one_smul ℝ _).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) T
/-- Product fair-coin probability measure on `PrimIdx 2 n → Bool` for the $n$-follower coupled
counterexample at horizon $T = 2$. -/
noncomputable def coupledCounterexampleMeasure (n : ℕ) : Measure (PrimIdx 2 n → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
/-- Definitional formula for `coupledCounterexampleMeasure`. -/
lemma coupledCounterexampleMeasure_def (n : ℕ) : coupledCounterexampleMeasure n =
    Measure.pi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := rfl
/-- `coupledCounterexampleMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureCoupledCounterexampleMeasure (n : ℕ) :
    IsProbabilityMeasure (coupledCounterexampleMeasure n) := by
  rw [coupledCounterexampleMeasure_def]; infer_instance
/-- Primitive random variables on `PrimIdx 2 n → Bool`: zero leader initial state and process
noises, and i.i.d. symmetric Rademacher ($\pm 1$) follower initial states. -/
@[simps] def coupledCounterexamplePrim (n : ℕ) : PrimitiveVars (PrimIdx 2 n → Bool) (Fin 1) n :=
  { x0Init := fun _ ↦ 0, xInit := fun i ω _ ↦ if ω (Sum.inl (some i)) then 1 else -1,
    w0 := fun _ _ ↦ 0, w := fun _ _ _ ↦ 0 }
/-- Mutual independence of all primitive random variables in `coupledCounterexamplePrim n` over
horizon $T = 2$. -/
theorem coupledCounterexample_isPrimitiveIndep (n : ℕ) :
    IsPrimitiveIndep (coupledCounterexampleMeasure n) (coupledCounterexamplePrim n) 2 := by
  rw [isPrimitiveIndep_iff, coupledCounterexampleMeasure_def]
  have hfam : (coupledCounterexamplePrim n).family 2 = fun idx ω ↦ decodePrimIdx idx (ω idx) := by
    ext ((_ | i) | ⟨s, (_ | i)⟩) ω k <;> rfl
  rw [hfam]; exact iIndepFun_pi fun idx ↦ (measurable_of_finite (decodePrimIdx idx)).aemeasurable
/-- `coupledCounterexamplePrim n` satisfies `SatisfiesNoiseAssump` over $T = 2$ with
$n$-independent parameters $\mu_x = 0$, $\Sigma_x = 1$, and $\Sigma_w = 0$. -/
theorem coupledCounterexample_satisfiesNoiseAssump (n : ℕ) :
    SatisfiesNoiseAssump (coupledCounterexampleMeasure n)
      (coupledCounterexamplePrim n) 2 0 1 0 :=
  satisfiesNoiseAssump_of_radVec (coupledCounterexamplePrim n) 2
    (fun i ↦ Function.eval (Sum.inl (some i))) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun i ↦ by rw [coupledCounterexampleMeasure_def]; exact measurePreserving_eval _ _)
    (fun _ ↦ MemLp.zero)

/-- Admissibility of `proposedStrategy coupledCounterexampleModel 2 n 0` on
`coupledCounterexampleMeasure n` for every `n : ℕ`. -/
theorem coupledCounterexample_isAdmissibleStrategy (n : ℕ) :
    IsAdmissibleStrategy (coupledCounterexampleMeasure n) coupledCounterexampleModel
      (coupledCounterexamplePrim n) 2 (proposedStrategy coupledCounterexampleModel 2 n 0) := by
  rw [isAdmissibleStrategy_iff]
  have hMeasZ : ∀ t : ℕ, Measurable (approxZFromHist coupledCounterexampleModel 2 0 t) := by
    intro t; induction t with
    | zero => exact measurable_const
    | succ k ih =>
      cases k with
      | zero => exact measurable_const
      | succ m =>
        rw [funext (approxZFromHist_succ coupledCounterexampleModel 2 0 (t := m + 1) (by omega))]
        have hSub : Measurable (fun (hist : Fin (m + 2) → Fin 1 → ℝ) (s : Fin (m + 1)) ↦
            hist s.castSucc) := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
        fun_prop
  intro t ht; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hg0 := funext (proposedStrategy_g0 coupledCounterexampleModel 2 n 0 ht1)
  have hgi : ∀ i : Fin n, Function.uncurry
      ((proposedStrategy coupledCounterexampleModel 2 n 0).gi i t) = fun p ↦
        coupledCounterexampleModel.breveL 2 t *ᵥ p.1 +
          coupledCounterexampleModel.barL21 2 t *ᵥ
            p.2 ⟨t - 1, Nat.sub_lt ht1 Nat.zero_lt_one⟩ +
          (coupledCounterexampleModel.barL22 2 t - coupledCounterexampleModel.breveL 2 t) *ᵥ
            approxZFromHist coupledCounterexampleModel 2 0 t p.2 :=
    fun i ↦ funext fun ⟨xi, hist⟩ ↦
      proposedStrategy_gi coupledCounterexampleModel 2 n 0 i ht1 xi hist
  have hZ := hMeasZ t
  exact ⟨by rw [hg0]; fun_prop, fun i ↦ by rw [hgi i]; fun_prop,
    fun _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete⟩

/-- Block-matrix lift mapping a matrix `S` on `dx` to the $3 \times 3$ block matrix
$\begin{bmatrix} 0 & 0 & 0 \\ 0 & S & S \\ 0 & S & S \end{bmatrix}$ on `(dx ⊕ dx) ⊕ dx`. -/
def coupledCounterexampleCovLift {dx : Type*} (S : Matrix dx dx ℝ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (Sum.inl _), _ => 0 | _, Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => S i j | Sum.inl (Sum.inr i), Sum.inr j => S i j
    | Sum.inr i, Sum.inl (Sum.inr j) => S i j | Sum.inr i, Sum.inr j => S i j
/-- Definitional formula for `coupledCounterexampleCovLift`. -/
lemma coupledCounterexampleCovLift_def {dx : Type*} (S : Matrix dx dx ℝ) :
    coupledCounterexampleCovLift S = Matrix.of fun r c ↦ match r, c with
      | Sum.inl (Sum.inl _), _ => 0 | _, Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => S i j | Sum.inl (Sum.inr i), Sum.inr j => S i j
      | Sum.inr i, Sum.inl (Sum.inr j) => S i j | Sum.inr i, Sum.inr j => S i j := rfl
@[simp, grind =] lemma coupledCounterexampleCovLift_zero {dx : Type*} :
    coupledCounterexampleCovLift (0 : Matrix dx dx ℝ) = 0 := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl
private lemma coupled_breveL_two : coupledCounterexampleModel.breveL 2 2 = 0 := by
  rw [LeaderFollowerModel.breveL_def, coupledCounterexampleModel.breveM_succ_T, Matrix.lqrGain_def,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero]
private lemma coupled_breveL_one : coupledCounterexampleModel.breveL 2 1 = (-3 / 4 : ℝ) • 1 := by
  simpa only [show (-3 / (3 + 1 : ℝ)) = -3 / 4 by norm_num] using
    breveL_one_unit coupledCounterexampleModel (c := 3) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num)
private lemma coupled_barL_two : coupledCounterexampleModel.barL 2 2 = 0 := by
  rw [LeaderFollowerModel.barL_def, coupledCounterexampleModel.barM_succ_T, Matrix.lqrGain_def,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero]
private lemma coupled_barL_one : coupledCounterexampleModel.barL 2 1 =
    Matrix.fromBlocks ((-7 / 12 : ℝ) • 1) ((-5 / 12 : ℝ) • 1)
      ((-1 / 6 : ℝ) • 1) ((-5 / 6 : ℝ) • 1) := by
  have hM2 : coupledCounterexampleModel.barM 2 2 = coupledCounterexampleModel.barQ 2 := by
    rw [coupledCounterexampleModel.barM_of_le (by omega),
      coupledCounterexampleModel.barM_succ_T, Matrix.riccatiStep_def]; simp
  rw [LeaderFollowerModel.barL_def, hM2, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  set H := coupledCounterexampleModel.barR 1 +
    (coupledCounterexampleModel.barB 1)ᵀ * coupledCounterexampleModel.barQ 2 *
      coupledCounterexampleModel.barB 1
  set Hinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((1 / 3 : ℝ) • 1) ((1 / 6 : ℝ) • 1) ((1 / 6 : ℝ) • 1) ((1 / 3 : ℝ) • 1)
  have hInv : H⁻¹ = Hinv := Matrix.inv_eq_left_inv <| by
    ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
      simp [H, Hinv, LeaderFollowerModel.barR_def, LeaderFollowerModel.barB_def,
        LeaderFollowerModel.barQ_def, Matrix.mul_apply] <;> norm_num
  rw [hInv]; ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
    simp [Hinv, LeaderFollowerModel.barB_def, LeaderFollowerModel.barQ_def,
      LeaderFollowerModel.barA_def, Matrix.mul_apply] <;> norm_num
private lemma coupled_integral_mean_sq {n : ℕ} (hn : 0 < n) :
    ∫ ω, (ensembleMean (fun i ↦ (coupledCounterexamplePrim n).xInit i ω) 0) ^ 2
      ∂(coupledCounterexampleMeasure n) = (n : ℝ)⁻¹ := by
  have hNoise := (satisfiesNoiseAssump_iff _ _ _ _ _ _).mp
    (coupledCounterexample_satisfiesNoiseAssump n)
  have hIndep := (isPrimitiveIndep_iff _ _ _).mp (coupledCounterexample_isPrimitiveIndep n)
  exact integral_sq_ensembleMean_radVec hn (fun i ↦ (hNoise.2.1 i).1)
    (fun i ↦ (hNoise.2.1 i).2.1) (fun i ↦ (hNoise.2.1 i).2.2) fun i j hij ↦ by
      simpa using hIndep.indepFun (show (Sum.inl (some i) : PrimIdx 2 n) ≠ Sum.inl (some j) from
        fun h ↦ hij (Option.some.inj (Sum.inl.inj h)))
/-- Exact positive cost discrepancy $J_2(\mathbf{g}^*_\varepsilon) - J_2^* = \frac{7}{12 n}$ for
`coupledCounterexampleModel` at horizon $T = 2$ for every $n > 0$. -/
theorem coupledCounterexample_teamCost_sub_optimalTeamCost {n : ℕ} (hn : 0 < n) :
    teamCost (coupledCounterexampleMeasure n) coupledCounterexampleModel
        (coupledCounterexamplePrim n) 2 (proposedStrategy coupledCounterexampleModel 2 n 0) -
      optimalTeamCost (coupledCounterexampleMeasure n) coupledCounterexampleModel
        (coupledCounterexamplePrim n) 2 = 7 / (12 * (n : ℝ)) := by
  let P := coupledCounterexampleMeasure n; let prim := coupledCounterexamplePrim n
  let M := coupledCounterexampleModel
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hL12_1 : M.barL12 2 1 = (-5 / 12 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL12_def, coupled_barL_one]; rfl
  have hL22_1 : M.barL22 2 1 = (-5 / 6 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL22_def, coupled_barL_one]; rfl
  have hL11_2 : M.barL11 2 2 = 0 := by rw [LeaderFollowerModel.barL11_def, coupled_barL_two]; rfl
  have hL12_2 : M.barL12 2 2 = 0 := by rw [LeaderFollowerModel.barL12_def, coupled_barL_two]; rfl
  have hL21_2 : M.barL21 2 2 = 0 := by rw [LeaderFollowerModel.barL21_def, coupled_barL_two]; rfl
  have hL22_2 : M.barL22 2 2 = 0 := by rw [LeaderFollowerModel.barL22_def, coupled_barL_two]; rfl
  have hDiffSample : (fun ω ↦
      (∑ t ∈ Finset.Icc 1 2, stageCost M t (propLeaderState M prim 2 0 t ω)
        (fun i ↦ propFollowerState M prim 2 0 t i ω) (propLeaderControl M prim 2 0 t ω)
        (fun i ↦ propFollowerControl M prim 2 0 t i ω)) -
      (∑ t ∈ Finset.Icc 1 2, stageCost M t (optLeaderState M prim 2 t ω)
        (fun i ↦ optFollowerState M prim 2 t i ω) (optLeaderControl M prim 2 t ω)
        (fun i ↦ optFollowerControl M prim 2 t i ω))) =
      fun ω ↦ (7 / 12 : ℝ) * (ensembleMean (fun i ↦ prim.xInit i ω) 0) ^ 2 := by
    funext ω; set ξ : Fin n → ℝ := fun i ↦ prim.xInit i ω 0
    set m : ℝ := ensembleMean (fun i ↦ prim.xInit i ω) 0
    have hm : (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i = m := rfl
    have hx0 : prim.x0Init ω = 0 := rfl
    have hLin : ∀ a b : ℝ, (n : ℝ)⁻¹ * (∑ i : Fin n, (a * ξ i + b)) = a * m + b := fun a b ↦ by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← hm]; field_simp
    have hu0_1 : propLeaderControl M prim 2 0 1 ω = 0 := by
      rw [propLeaderControl_apply M prim 2 0 le_rfl ω, propLeaderState_one, approxZ_one, hx0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hui_1 : ∀ i, propFollowerControl M prim 2 0 1 i ω 0 = (-3 / 4 : ℝ) * ξ i := fun i ↦ by
      have hc := congrFun (propFollowerControl_apply M prim 2 0 le_rfl i ω) 0
      have hBL : M.breveL 2 1 = (-3 / 4 : ℝ) • 1 := coupled_breveL_one
      rw [propFollowerState_one, propLeaderState_one, approxZ_one, hx0, hBL] at hc
      simp only [Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul] at hc
      exact hc
    have hv0_1 : optLeaderControl M prim 2 1 ω 0 = (-5 / 12 : ℝ) * m := by
      have hc := congrFun (optLeaderControl_def M prim 2 1 ω) 0
      rw [optLeaderState_one, hx0, hL12_1] at hc
      simp only [optFollowerState_one, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        zero_add, Pi.smul_apply, smul_eq_mul] at hc
      exact hc
    have hvi_1 : ∀ i, optFollowerControl M prim 2 1 i ω 0 =
        (-3 / 4 : ℝ) * ξ i + (-1 / 12 : ℝ) * m := fun i ↦ by
      have hc := congrFun (optFollowerControl_def M prim 2 1 i ω) 0
      have hBL : M.breveL 2 1 = (-3 / 4 : ℝ) • 1 := coupled_breveL_one
      rw [optFollowerState_one, optLeaderState_one, hx0, hBL, hL22_1] at hc
      simp only [optFollowerState_one, Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, add_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
      rw [hc]; dsimp only [ξ, m]; ring
    have hx0_2 : propLeaderState M prim 2 0 2 ω 0 = m := by
      have hc := congrFun (propLeaderState_succ M prim 2 0 le_rfl ω) 0
      rw [propLeaderState_one, hx0, hu0_1] at hc; simpa [M, prim, m] using hc
    have hs0_2 : optLeaderState M prim 2 2 ω 0 = (7 / 12 : ℝ) * m := by
      have hc := congrFun (optLeaderState_succ M prim 2 le_rfl ω) 0
      have hw0 : prim.w0 1 ω 0 = 0 := rfl
      rw [optLeaderState_one, hx0] at hc
      simp only [optFollowerState_one, M, coupledCounterexampleModel_a0,
        coupledCounterexampleModel_b0, coupledCounterexampleModel_d0, Matrix.mulVec_zero,
        Matrix.one_mulVec, zero_add, Pi.add_apply, hv0_1, hw0] at hc
      rw [hc]; dsimp only [m]; ring
    have hxi_2 : ∀ i, propFollowerState M prim 2 0 2 i ω 0 = (1 / 4 : ℝ) * ξ i + (1 / 2 : ℝ) * m :=
      fun i ↦ by
        have hc := congrFun (propFollowerState_succ M prim 2 0 le_rfl i ω) 0
        have hw : prim.w 1 i ω 0 = 0 := rfl
        rw [propLeaderState_one, hx0] at hc
        simp only [propFollowerState_one, M, coupledCounterexampleModel_a,
          coupledCounterexampleModel_b, coupledCounterexampleModel_d, coupledCounterexampleModel_e,
          Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_zero, add_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hui_1 i, hw] at hc
        rw [hc]; dsimp only [ξ, m]; ring
    have hsi_2 : ∀ i, optFollowerState M prim 2 2 i ω 0 = (1 / 4 : ℝ) * ξ i + (5 / 12 : ℝ) * m :=
      fun i ↦ by
        have hc := congrFun (optFollowerState_succ M prim 2 le_rfl i ω) 0
        have hw : prim.w 1 i ω 0 = 0 := rfl
        rw [optLeaderState_one, hx0] at hc
        simp only [optFollowerState_one, M, coupledCounterexampleModel_a,
          coupledCounterexampleModel_b, coupledCounterexampleModel_d, coupledCounterexampleModel_e,
          Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_zero, add_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hvi_1 i, hw] at hc
        rw [hc]; dsimp only [ξ, m]; ring
    have hu0_2 : propLeaderControl M prim 2 0 2 ω 0 = 0 := by
      rw [propLeaderControl_apply M prim 2 0 (by omega) ω, hL11_2, hL12_2]; simp
    have hui_2 : ∀ i, propFollowerControl M prim 2 0 2 i ω 0 = 0 := fun i ↦ by
      rw [propFollowerControl_apply M prim 2 0 (by omega) i ω, coupled_breveL_two, hL21_2, hL22_2]
      simp
    have hv0_2 : optLeaderControl M prim 2 2 ω 0 = 0 := by
      rw [optLeaderControl_def, hL11_2, hL12_2]; simp
    have hvi_2 : ∀ i, optFollowerControl M prim 2 2 i ω 0 = 0 := fun i ↦ by
      rw [optFollowerControl_def, coupled_breveL_two, hL21_2, hL22_2]; simp
    have hxBar2 : ensembleMean (fun i ↦ propFollowerState M prim 2 0 2 i ω) 0 =
        (3 / 4 : ℝ) * m := by simp only [ensembleMean_apply, hxi_2]; rw [hLin]; ring
    have hsBar2 : ensembleMean (fun i ↦ optFollowerState M prim 2 2 i ω) 0 =
        (2 / 3 : ℝ) * m := by simp only [ensembleMean_apply, hsi_2]; rw [hLin]; ring
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [stageCost_def, propLeaderState_one, propFollowerState_one, optLeaderState_one,
      optFollowerState_one, M, coupledCounterexampleModel_q0, coupledCounterexampleModel_f,
      coupledCounterexampleModel_r0, coupledCounterexampleModel_q, coupledCounterexampleModel_p,
      coupledCounterexampleModel_r, coupledCounterexampleModel_h, hx0,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.zero_apply, sub_zero,
      congrFun hu0_1 0, hv0_1, hx0_2, hs0_2, hu0_2, hv0_2, hxBar2, hsBar2, ← sq]
    have hSub1 : (n : ℝ)⁻¹ * (∑ i, (prim.xInit i ω 0 ^ 2 + prim.xInit i ω 0 ^ 2 +
          propFollowerControl M prim 2 0 1 i ω 0 ^ 2)) -
        (n : ℝ)⁻¹ * (∑ i, (prim.xInit i ω 0 ^ 2 + prim.xInit i ω 0 ^ 2 +
          optFollowerControl M prim 2 1 i ω 0 ^ 2)) = (-1 / 8 * m) * m + (-1 / 144 * m ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have h1 : ∀ i, (prim.xInit i ω 0 ^ 2 + prim.xInit i ω 0 ^ 2 +
            propFollowerControl M prim 2 0 1 i ω 0 ^ 2) -
          (prim.xInit i ω 0 ^ 2 + prim.xInit i ω 0 ^ 2 + optFollowerControl M prim 2 1 i ω 0 ^ 2) =
          (-1 / 8 * m) * ξ i + (-1 / 144 * m ^ 2) := fun i ↦ by rw [hui_1 i, hvi_1 i]; ring
      simp_rw [h1]; exact hLin _ _
    have hSub2 : (n : ℝ)⁻¹ * (∑ i, (propFollowerState M prim 2 0 2 i ω 0 ^ 2 +
          (propFollowerState M prim 2 0 2 i ω 0 - m) ^ 2 +
          propFollowerControl M prim 2 0 2 i ω 0 ^ 2)) -
        (n : ℝ)⁻¹ * (∑ i, (optFollowerState M prim 2 2 i ω 0 ^ 2 +
          (optFollowerState M prim 2 2 i ω 0 - 7 / 12 * m) ^ 2 +
          optFollowerControl M prim 2 2 i ω 0 ^ 2)) = (-1 / 8 * m) * m + (43 / 144 * m ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have h2 : ∀ i, (propFollowerState M prim 2 0 2 i ω 0 ^ 2 +
            (propFollowerState M prim 2 0 2 i ω 0 - m) ^ 2 +
            propFollowerControl M prim 2 0 2 i ω 0 ^ 2) -
          (optFollowerState M prim 2 2 i ω 0 ^ 2 +
            (optFollowerState M prim 2 2 i ω 0 - 7 / 12 * m) ^ 2 +
            optFollowerControl M prim 2 2 i ω 0 ^ 2) =
          (-1 / 8 * m) * ξ i + (43 / 144 * m ^ 2) := fun i ↦ by
        rw [hxi_2 i, hsi_2 i, hui_2 i, hvi_2 i]; ring
      simp_rw [h2]; exact hLin _ _
    have hDbl2 : (∑ i, ∑ j, (propFollowerState M prim 2 0 2 i ω 0 -
          propFollowerState M prim 2 0 2 j ω 0) ^ 2) =
        ∑ i, ∑ j, (optFollowerState M prim 2 2 i ω 0 - optFollowerState M prim 2 2 j ω 0) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hxi_2 i, hxi_2 j, hsi_2 i, hsi_2 j]; ring
    rw [hDbl2]; dsimp only [m] at hSub1 hSub2 ⊢; linear_combination hSub1 + hSub2
  have hOptEq : optimalTeamCost P M prim 2 = ∫ ω, (∑ t ∈ Finset.Icc 1 2, stageCost M t
      (optLeaderState M prim 2 t ω) (fun i ↦ optFollowerState M prim 2 t i ω)
      (optLeaderControl M prim 2 t ω) (fun i ↦ optFollowerControl M prim 2 t i ω)) ∂P := by
    rw [optimalTeamCost_def, processTeamCost_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← optLeaderState_eq_leaderRollout]; congr 1; funext i
    exact (optFollowerState_eq_followerRollout M prim 2 t i ω).symm
  rw [teamCost_def, hOptEq]
  simp_rw [← propLeaderState_def, ← propFollowerState_def, ← propLeaderControl_def,
    ← propFollowerControl_def]
  rw [← integral_sub Integrable.of_finite Integrable.of_finite, hDiffSample, integral_const_mul,
    coupled_integral_mean_sq hn]; ring

private lemma coupled_tildeM_block_sum :
    let K := coupledCounterexampleModel.tildeM 2 1
    K (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 0)) + K (Sum.inl (Sum.inr 0)) (Sum.inr 0) +
      K (Sum.inr 0) (Sum.inl (Sum.inr 0)) + K (Sum.inr 0) (Sum.inr 0) = -19 / 12 := by
  intro K
  have hL11 : coupledCounterexampleModel.barL11 2 1 = (-7 / 12 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL11_def, coupled_barL_one]; rfl
  have hL12 : coupledCounterexampleModel.barL12 2 1 = (-5 / 12 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL12_def, coupled_barL_one]; rfl
  have hL21 : coupledCounterexampleModel.barL21 2 1 = (-1 / 6 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL21_def, coupled_barL_one]; rfl
  have hL22 : coupledCounterexampleModel.barL22 2 1 = (-5 / 6 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL22_def, coupled_barL_one]; rfl
  dsimp only [K]
  rw [coupledCounterexampleModel.tildeM_of_lt (by omega : 1 < 2),
    coupledCounterexampleModel.tildeM_T]
  simp only [Matrix.mul_apply, sum_idx3, sum_idx2, Fin.sum_univ_one,
    LeaderFollowerModel.tildeA_def, LeaderFollowerModel.tildeQ_def, LeaderFollowerModel.barQ_def,
    LeaderFollowerModel.barR_def, coupled_barL_one, coupled_barL_two, coupled_breveL_one,
    coupled_breveL_two, hL11, hL12, hL21, hL22, coupledCounterexampleModel_a0,
    coupledCounterexampleModel_b0, coupledCounterexampleModel_d0, coupledCounterexampleModel_a,
    coupledCounterexampleModel_b, coupledCounterexampleModel_d, coupledCounterexampleModel_e,
    coupledCounterexampleModel_q0, coupledCounterexampleModel_p, coupledCounterexampleModel_f,
    coupledCounterexampleModel_q, coupledCounterexampleModel_r0, coupledCounterexampleModel_r,
    Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.zero_apply, smul_eq_mul]
  norm_num
/-- Exact negative evaluation $-\frac{19}{12 n}$ of the unguarded relative-error quadratic integral
for `coupledCounterexampleModel` at horizon $T = 2$ for every $n > 0$. -/
theorem coupledCounterexample_integral_errVec_tildeQ {n : ℕ} (hn : 0 < n) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 2,
        errVec coupledCounterexampleModel (coupledCounterexamplePrim n) 2 0 t ω ⬝ᵥ
          (coupledCounterexampleModel.tildeQ 2 t *ᵥ
            errVec coupledCounterexampleModel (coupledCounterexamplePrim n) 2 0 t ω))
      ∂(coupledCounterexampleMeasure n) = -19 / (12 * (n : ℝ)) := by
  let prim := coupledCounterexamplePrim n; let M := coupledCounterexampleModel
  have hSample : (fun ω ↦ ∑ t ∈ Finset.Icc 1 2,
      errVec M prim 2 0 t ω ⬝ᵥ (M.tildeQ 2 t *ᵥ errVec M prim 2 0 t ω)) =
      fun ω ↦ (-19 / 12 : ℝ) * (ensembleMean (fun i ↦ prim.xInit i ω) 0) ^ 2 := by
    funext ω; rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      errVec_succ_eq M hn prim 2 0 le_rfl ω]
    have hNoise0 : errNoise prim 1 ω = 0 := by
      ext ((k | k) | k) <;> simp [errNoise_def, ensembleMean_apply, prim]
    have he1 : errVec M prim 2 0 1 ω =
        Sum.elim (Sum.elim (0 : Fin 1 → ℝ) (ensembleMean fun i ↦ prim.xInit i ω))
          (ensembleMean fun i ↦ prim.xInit i ω) := by
      ext ((k | k) | k) <;> simp [errVec_def, errLeader_def, errOptMean_def, errPropMean_def]
    have hStep : errVec M prim 2 0 1 ω ⬝ᵥ (M.tildeQ 2 1 *ᵥ errVec M prim 2 0 1 ω) +
        (M.tildeA 2 1 *ᵥ errVec M prim 2 0 1 ω) ⬝ᵥ
          (M.tildeQ 2 2 *ᵥ (M.tildeA 2 1 *ᵥ errVec M prim 2 0 1 ω)) =
        errVec M prim 2 0 1 ω ⬝ᵥ (M.tildeM 2 1 *ᵥ errVec M prim 2 0 1 ω) := by
      rw [M.tildeM_of_lt (by omega : 1 < 2), M.tildeM_T, Matrix.add_mulVec, dotProduct_add,
        add_comm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec _ (M.tildeA 2 1)ᵀ, Matrix.vecMul_transpose]
    rw [hNoise0, add_zero, hStep, he1]
    simp only [dotProduct, Matrix.mulVec, sum_idx3, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, mul_zero, zero_add]
    linear_combination (ensembleMean (fun i ↦ prim.xInit i ω) 0) ^ 2 * coupled_tildeM_block_sum
  rw [hSample, integral_const_mul, coupled_integral_mean_sq hn]; ring
/-- Exact negative evaluation $-\frac{19}{12 n}$ of the unguarded Lyapunov trace expression for
`coupledCounterexampleModel` at horizon $T = 2$ for every $n > 0$. -/
theorem coupledCounterexample_trace_tildeM {n : ℕ} (hn : 0 < n) :
    (coupledCounterexampleCovLift
        (vecCov (coupledCounterexampleMeasure n)
          (fun ω ↦ ensembleMean (fun i ↦ (coupledCounterexamplePrim n).xInit i ω))) *
        coupledCounterexampleModel.tildeM 2 1).trace +
      ∑ t ∈ Finset.Icc 1 (2 - 1),
        (coupledCounterexampleCovLift
            (vecCov (coupledCounterexampleMeasure n)
              (fun ω ↦ ensembleMean (fun i ↦ (coupledCounterexamplePrim n).w t i ω))) *
          coupledCounterexampleModel.tildeM 2 (t + 1)).trace = -19 / (12 * (n : ℝ)) := by
  have hNoise := (satisfiesNoiseAssump_iff _ _ _ _ _ _).mp
    (coupledCounterexample_satisfiesNoiseAssump n)
  have hIndep := (isPrimitiveIndep_iff _ _ _).mp (coupledCounterexample_isPrimitiveIndep n)
  have hCovX : vecCov (coupledCounterexampleMeasure n)
      (fun ω ↦ ensembleMean (fun i ↦ (coupledCounterexamplePrim n).xInit i ω)) =
      (n : ℝ)⁻¹ • 1 :=
    vecCov_ensembleMean_of_indep hn (fun i ↦ (hNoise.2.1 i).1) (fun i ↦ (hNoise.2.1 i).2.2)
      fun i j hij ↦ by
        simpa using hIndep.indepFun (show (Sum.inl (some i) : PrimIdx 2 n) ≠ Sum.inl (some j) from
          fun h ↦ hij (Option.some.inj (Sum.inl.inj h)))
  have hCovW : ∀ t : ℕ, vecCov (coupledCounterexampleMeasure n)
      (fun ω ↦ ensembleMean (fun i ↦ (coupledCounterexamplePrim n).w t i ω)) = 0 := by
    intro t; ext i j; simp [vecCov_apply, ensembleMean_apply]
  rw [hCovX]
  simp only [hCovW, coupledCounterexampleCovLift_zero, Matrix.zero_mul, Matrix.trace_zero,
    Finset.sum_const_zero, add_zero]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_idx3,
    coupledCounterexampleCovLift_def, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, zero_mul, add_zero, zero_add]
  linear_combination (n : ℝ)⁻¹ * coupled_tildeM_block_sum
/-- For every $n > 0$, `coupledCounterexampleModel` satisfies all standing assumptions while its
true performance discrepancy ($+7 / (12 n) > 0$) strictly disagrees with both the unguarded
relative-error quadratic formula and the unguarded Lyapunov trace formula ($-19 / (12 n) < 0$). -/
theorem coupledCounterexample_refutes_unguarded_lemma3_and_theorem1 {n : ℕ} (hn : 0 < n) :
    let P := coupledCounterexampleMeasure n; let prim := coupledCounterexamplePrim n
    let M := coupledCounterexampleModel
    let trueDiscrepancy :=
      teamCost P M prim 2 (proposedStrategy M 2 n 0) - optimalTeamCost P M prim 2
    let quadFormula := ∫ ω, (∑ t ∈ Finset.Icc 1 2,
      errVec M prim 2 0 t ω ⬝ᵥ (M.tildeQ 2 t *ᵥ errVec M prim 2 0 t ω)) ∂P
    let traceFormula :=
      (coupledCounterexampleCovLift
          (vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω))) * M.tildeM 2 1).trace +
        ∑ t ∈ Finset.Icc 1 (2 - 1),
          (coupledCounterexampleCovLift
              (vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω))) *
            M.tildeM 2 (t + 1)).trace
    0 < trueDiscrepancy ∧ quadFormula < 0 ∧ traceFormula < 0 ∧
      trueDiscrepancy ≠ quadFormula ∧ trueDiscrepancy ≠ traceFormula := by
  intro P prim M trueDiscrepancy quadFormula traceFormula
  have hTrue : trueDiscrepancy = 7 / (12 * (n : ℝ)) :=
    coupledCounterexample_teamCost_sub_optimalTeamCost hn
  have hQuad : quadFormula = -19 / (12 * (n : ℝ)) := coupledCounterexample_integral_errVec_tildeQ hn
  have hTrace : traceFormula = -19 / (12 * (n : ℝ)) := coupledCounterexample_trace_tildeM hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPos : 0 < trueDiscrepancy := by rw [hTrue]; positivity
  have hNegQ : quadFormula < 0 := by rw [hQuad, div_lt_iff₀ (by positivity)]; linarith
  have hNegT : traceFormula < 0 := by rw [hTrace, div_lt_iff₀ (by positivity)]; linarith
  exact ⟨hPos, hNegQ, hNegT, ne_of_gt (lt_trans hNegQ hPos), ne_of_gt (lt_trans hNegT hPos)⟩
end CoupledCounterexample

/-! ### Section 2: Leaderless finite-horizon individual deviation counterexample -/

section LeaderlessCounterexample
open MeasureTheory

/-- Explicit time-invariant scalar leaderless consensus model (`dx = du = Fin 1`) with
$A^0_t = 1$, $B^0_t = D^0_t = Q^0_t = 0$, $A_t = B_t = 1$, $D_t = E_t = Q_t = 0$, and
$F_t = R^0_t = P_t = R_t = H_t = 1$. -/
@[simps] def leaderlessCounterexampleModel : LeaderFollowerModel (Fin 1) (Fin 1) :=
  { a0 := fun _ ↦ 1, b0 := fun _ ↦ 0, d0 := fun _ ↦ 0, a := fun _ ↦ 1, b := fun _ ↦ 1,
    d := fun _ ↦ 0, e := fun _ ↦ 0, q0 := fun _ ↦ 0, f := fun _ ↦ 1, r0 := fun _ ↦ 1,
    q := fun _ ↦ 0, p := fun _ ↦ 1, r := fun _ ↦ 1, h := fun _ ↦ 1 }
/-- `leaderlessCounterexampleModel` satisfies `LeaderFollowerModel.IsLeaderless T` for all `T`. -/
theorem isLeaderless_leaderlessCounterexampleModel (T : ℕ) :
    leaderlessCounterexampleModel.IsLeaderless T := by
  rw [LeaderFollowerModel.isLeaderless_iff]; exact fun _ _ ↦ ⟨rfl, rfl, rfl⟩
/-- `leaderlessCounterexampleModel` satisfies `LeaderFollowerModel.SatisfiesPosAssump T` for all
`T : ℕ`. -/
theorem satisfiesPosAssump_leaderlessCounterexampleModel (T : ℕ) :
    leaderlessCounterexampleModel.SatisfiesPosAssump T :=
  satisfiesPosAssump_unit_fin1 leaderlessCounterexampleModel le_rfl le_rfl
    (fun _ ↦ (zero_smul ℝ _).symm) (fun _ ↦ (zero_smul ℝ _).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) T
/-- Common countable infinite-product coin-flip probability measure on `ℕ → Bool` supporting the
entire sequence of $n$-follower leaderless consensus networks simultaneously. -/
noncomputable def leaderlessCounterexampleMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
/-- Definitional formula for `leaderlessCounterexampleMeasure`. -/
lemma leaderlessCounterexampleMeasure_def : leaderlessCounterexampleMeasure =
    Measure.infinitePi fun _ ↦
      bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := rfl
/-- `leaderlessCounterexampleMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureLeaderlessCounterexampleMeasure :
    IsProbabilityMeasure leaderlessCounterexampleMeasure := by
  rw [leaderlessCounterexampleMeasure_def]; infer_instance
/-- Primitive variables on `ℕ → Bool` for the leaderless reference $x^0_1 = \mu_x = 0$ with i.i.d.
Rademacher follower initial states and zero process noises. -/
@[simps] def leaderlessCounterexampleMeanPrim (n : ℕ) : PrimitiveVars (ℕ → Bool) (Fin 1) n :=
  { x0Init := fun _ ↦ 0, xInit := fun i ω _ ↦ if ω i.1 then 1 else -1,
    w0 := fun _ _ ↦ 0, w := fun _ _ _ ↦ 0 }
/-- Primitive variables on `ℕ → Bool` for the leaderless empirical-mean reference
$x^0_1 = \bar{x}_1$ with i.i.d. Rademacher follower initial states and zero process noises. -/
@[simps] noncomputable def leaderlessCounterexampleEmpPrim (n : ℕ) :
    PrimitiveVars (ℕ → Bool) (Fin 1) n :=
  { x0Init := fun ω ↦ ensembleMean (fun i : Fin n ↦ fun _ ↦ if ω i.1 then 1 else -1),
    xInit := fun i ω _ ↦ if ω i.1 then 1 else -1, w0 := fun _ _ ↦ 0, w := fun _ _ _ ↦ 0 }
private def primIdxToNat {n : ℕ} : PrimIdx 2 n → ℕ
  | Sum.inl (some i) => i.1 | Sum.inl none => n
  | Sum.inr (s, none) => n + 1 + s.1 | Sum.inr (s, some i) => n + 3 + 2 * i.1 + s.1
private lemma primIdxToNat_injective (n : ℕ) : Function.Injective (primIdxToNat (n := n)) := by
  intro a b h
  rcases a with ((_ | i) | ⟨s₁, (_ | i)⟩) <;> rcases b with ((_ | j) | ⟨s₂, (_ | j)⟩) <;>
    simp only [primIdxToNat] at h <;>
    (try have hi := i.2) <;> (try have hj := j.2) <;>
    (try have hs₁ := s₁.2) <;> (try have hs₂ := s₂.2) <;> try omega
  · rfl
  · exact congrArg (Sum.inl ∘ some) (Fin.ext h)
  · exact congrArg (fun x ↦ Sum.inr (x, none)) (Fin.ext (by omega))
  · exact congrArg₂ (fun x y ↦ Sum.inr (x, some y)) (Fin.ext (by omega)) (Fin.ext (by omega))
/-- Mutual independence `IsPrimitiveIndep` of `leaderlessCounterexampleMeanPrim n` under
`leaderlessCounterexampleMeasure` at horizon $T = 2$ for every `n : ℕ`. -/
theorem leaderlessCounterexample_isPrimitiveIndep (n : ℕ) :
    IsPrimitiveIndep leaderlessCounterexampleMeasure (leaderlessCounterexampleMeanPrim n) 2 := by
  rw [isPrimitiveIndep_iff, leaderlessCounterexampleMeasure_def]
  have hCoins : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) (Measure.infinitePi fun _ ↦ fairCoin) :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hPre := (hCoins.precomp (primIdxToNat_injective n)).comp decodePrimIdx
    fun idx ↦ measurable_of_finite (decodePrimIdx idx)
  have hFam : (leaderlessCounterexampleMeanPrim n).family 2 =
      fun idx ↦ decodePrimIdx idx ∘ fun (ω : ℕ → Bool) ↦ ω (primIdxToNat idx) := by
    ext ((_ | i) | ⟨s, (_ | i)⟩) ω k <;> rfl
  rwa [hFam]
private lemma leaderless_eval_mp (k : ℕ) :
    MeasurePreserving (Function.eval k) leaderlessCounterexampleMeasure fairCoin := by
  rw [leaderlessCounterexampleMeasure_def]; exact measurePreserving_eval_infinitePi _ k
/-- `leaderlessCounterexampleMeanPrim n` satisfies `SatisfiesNoiseAssump` with $\mu_x = 0$,
$\Sigma_x = 1$, and $\Sigma_w = 0$ for every `n : ℕ`. -/
theorem leaderlessCounterexampleMean_satisfiesNoiseAssump (n : ℕ) :
    SatisfiesNoiseAssump leaderlessCounterexampleMeasure
      (leaderlessCounterexampleMeanPrim n) 2 0 1 0 :=
  satisfiesNoiseAssump_of_radVec _ 2 (fun i ↦ Function.eval i.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun i ↦ leaderless_eval_mp i.1) fun _ ↦ MemLp.zero
/-- `leaderlessCounterexampleEmpPrim n` satisfies `SatisfiesNoiseAssump` with $\mu_x = 0$,
$\Sigma_x = 1$, and $\Sigma_w = 0$ for every `n : ℕ`. -/
theorem leaderlessCounterexampleEmp_satisfiesNoiseAssump (n : ℕ) :
    SatisfiesNoiseAssump leaderlessCounterexampleMeasure
      (leaderlessCounterexampleEmpPrim n) 2 0 1 0 :=
  satisfiesNoiseAssump_of_radVec _ 2 (fun i ↦ Function.eval i.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun i ↦ leaderless_eval_mp i.1) <|
    memLp_ensembleMean fun i ↦ memLp_radVec_comp _ (leaderless_eval_mp i.1).measurable
private lemma leaderless_propLeaderState_const {Ω : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω (Fin 1) n) (hw0 : ∀ t, prim.w0 t = 0) (T : ℕ) (μx : Fin 1 → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    propLeaderState leaderlessCounterexampleModel prim T μx t ω = prim.x0Init ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [propLeaderState_succ leaderlessCounterexampleModel prim T μx (by omega) ω, hw0 (k + 1)]
    simp [ih (by omega)]
/-- Stationarity $x^0_t = \mu_x = 0$ of the reference trajectory under
`leaderlessCounterexampleMeanPrim n` for every $t \ge 1$. -/
theorem leaderlessCounterexampleMean_propLeaderState_eq (n : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Bool) :
    propLeaderState leaderlessCounterexampleModel
      (leaderlessCounterexampleMeanPrim n) 2 0 t ω = 0 := by
  rw [leaderless_propLeaderState_const _ (fun _ ↦ rfl) 2 0 ht ω]; rfl
/-- Stationarity $x^0_t = \bar{x}_1$ of the reference trajectory under
`leaderlessCounterexampleEmpPrim n` for every $t \ge 1$. -/
theorem leaderlessCounterexampleEmp_propLeaderState_eq (n : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Bool) :
    propLeaderState leaderlessCounterexampleModel
      (leaderlessCounterexampleEmpPrim n) 2 0 t ω =
      ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim n).xInit i ω) := by
  rw [leaderless_propLeaderState_const _ (fun _ ↦ rfl) 2 0 ht ω]; rfl
private lemma leaderless_breveL_one :
    leaderlessCounterexampleModel.breveL 2 1 = (-2 / 3 : ℝ) • 1 := by
  simpa only [show (-2 / (2 + 1 : ℝ)) = -2 / 3 by norm_num] using
    breveL_one_unit leaderlessCounterexampleModel (c := 2) (by norm_num) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num)
private lemma leaderless_barL_one :
    leaderlessCounterexampleModel.barL 2 1 =
      Matrix.fromBlocks 0 0 ((2 / 3 : ℝ) • 1) ((-2 / 3 : ℝ) • 1) := by
  have hM2 : leaderlessCounterexampleModel.barM 2 2 = leaderlessCounterexampleModel.barQ 2 := by
    rw [leaderlessCounterexampleModel.barM_of_le (by omega),
      leaderlessCounterexampleModel.barM_succ_T, Matrix.riccatiStep_def]; simp
  rw [LeaderFollowerModel.barL_def, hM2, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  set H := leaderlessCounterexampleModel.barR 1 +
    (leaderlessCounterexampleModel.barB 1)ᵀ * leaderlessCounterexampleModel.barQ 2 *
      leaderlessCounterexampleModel.barB 1
  set Hinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 0 ((1 / 3 : ℝ) • 1)
  have hInv : H⁻¹ = Hinv := Matrix.inv_eq_left_inv <| by
    ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
      simp [H, Hinv, LeaderFollowerModel.barR_def, LeaderFollowerModel.barB_def,
        LeaderFollowerModel.barQ_def, Matrix.mul_apply]; norm_num
  rw [hInv]; ext (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
    simp [Hinv, LeaderFollowerModel.barB_def, LeaderFollowerModel.barQ_def,
      LeaderFollowerModel.barA_def, Matrix.mul_apply] <;> norm_num

private lemma leaderless_propFollowerState_two {Ω : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω (Fin 1) n) (hw : prim.w 1 = 0) (i : Fin n) (ω : Ω) :
    propFollowerState leaderlessCounterexampleModel prim 2 0 2 i ω 0 =
      (1 / 3 : ℝ) * prim.xInit i ω 0 + (2 / 3 : ℝ) * prim.x0Init ω 0 := by
  have hL21 : leaderlessCounterexampleModel.barL21 2 1 = (2 / 3 : ℝ) • 1 := by
    rw [LeaderFollowerModel.barL21_def, leaderless_barL_one]; rfl
  have h := congrFun (propFollowerState_succ leaderlessCounterexampleModel prim 2 0 le_rfl i ω) 0
  rw [propFollowerControl_apply leaderlessCounterexampleModel prim 2 0 le_rfl i ω,
    propFollowerState_one, propLeaderState_one, approxZ_one, Matrix.mulVec_zero, add_zero,
    leaderless_breveL_one, hL21, hw] at h
  simp only [leaderlessCounterexampleModel_a, leaderlessCounterexampleModel_b,
    leaderlessCounterexampleModel_d, leaderlessCounterexampleModel_e, Matrix.one_mulVec,
    Matrix.zero_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at h
  rw [h]; ring

/-- Under the stationary prior-mean reference $x^0_t \equiv \mu_x = 0$, follower `0`'s terminal
squared deviation at $T = 2$ equals $1 / 9$ for every population size $n > 0$. -/
theorem leaderlessCounterexampleMean_secondMoment_eq {n : ℕ} (hn : 0 < n) :
    ∫ ω, (propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleMeanPrim n) 2 0 2 ⟨0, hn⟩ ω 0 - 0) ^ 2
      ∂leaderlessCounterexampleMeasure = 1 / 9 := by
  have hpt : (fun ω ↦ (propFollowerState leaderlessCounterexampleModel
      (leaderlessCounterexampleMeanPrim n) 2 0 2 ⟨0, hn⟩ ω 0 - 0) ^ 2) = fun _ ↦ (1 / 9 : ℝ) := by
    funext ω; rw [leaderless_propFollowerState_two _ rfl ⟨0, hn⟩ ω]
    have hx : (leaderlessCounterexampleMeanPrim n).xInit ⟨0, hn⟩ ω 0 = radVec (ω 0) 0 := rfl
    have hx0 : (leaderlessCounterexampleMeanPrim n).x0Init ω 0 = 0 := rfl
    rw [hx, hx0]; linear_combination (1 / 9 : ℝ) * radVec_sq (ω 0)
  rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Under $x^0_t \equiv \mu_x = 0$, follower `0`'s terminal $L^2$ deviation at fixed horizon $T = 2$
does not converge to $0$ as the population size grows to infinity. -/
theorem leaderlessCounterexampleMean_not_tendsto_l2 :
    ¬ Filter.Tendsto (fun n : ℕ ↦ ∫ ω,
        (propFollowerState leaderlessCounterexampleModel
          (leaderlessCounterexampleMeanPrim (n + 1)) 2 0 2 0 ω 0 - 0) ^ 2
        ∂leaderlessCounterexampleMeasure) Filter.atTop (nhds 0) := by
  have hConst : (fun n : ℕ ↦ ∫ ω,
      (propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleMeanPrim (n + 1)) 2 0 2 0 ω 0 - 0) ^ 2
      ∂leaderlessCounterexampleMeasure) = fun _ ↦ (1 / 9 : ℝ) :=
    funext fun n ↦ leaderlessCounterexampleMean_secondMoment_eq (Nat.succ_pos n)
  rw [hConst, tendsto_const_nhds_iff]; norm_num

/-- Under $x^0_t \equiv \mu_x = 0$, follower `0`'s terminal state at fixed horizon $T = 2$ does not
converge in probability to $\mu_x = 0$ on `leaderlessCounterexampleMeasure` as $n \to \infty$. -/
theorem leaderlessCounterexampleMean_not_tendstoInMeasure :
    ¬ MeasureTheory.TendstoInMeasure leaderlessCounterexampleMeasure
      (fun (n : ℕ) ω ↦ propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleMeanPrim (n + 1)) 2 0 2 0 ω 0) Filter.atTop 0 := by
  have hForm : ∀ (n : ℕ) ω, propFollowerState leaderlessCounterexampleModel
      (leaderlessCounterexampleMeanPrim (n + 1)) 2 0 2 0 ω 0 =
      (1 / 3 : ℝ) * radVec (ω 0) 0 := fun n ω ↦ by
    have h := leaderless_propFollowerState_two (leaderlessCounterexampleMeanPrim (n + 1)) rfl 0 ω
    have hx : (leaderlessCounterexampleMeanPrim (n + 1)).xInit 0 ω 0 = radVec (ω 0) 0 := rfl
    have hx0 : (leaderlessCounterexampleMeanPrim (n + 1)).x0Init ω 0 = 0 := rfl
    rw [hx, hx0] at h; linarith
  refine not_tendstoInMeasure_zero_of_sq_integral_lb
    (fun n ↦ by
      simp_rw [hForm n]; exact measurable_const.mul ((measurable_pi_apply 0).comp
        ((measurable_of_finite radVec).comp (measurable_pi_apply 0))))
    (fun n _ ω ↦ by rw [hForm n ω, abs_mul, abs_radVec]; norm_num) (fun n _ ↦ ?_)
  have hInt := leaderlessCounterexampleMean_secondMoment_eq (Nat.succ_pos n)
  simp only [Fin.zero_eta, sub_zero] at hInt; linarith

/-- Under the stationary empirical-mean reference $x^0_t \equiv \bar{x}_1$, follower `0`'s terminal
squared deviation from $\bar{x}_1$ at $T = 2$ equals $\frac{1}{9}(1 - n^{-1})$ for all $n > 0$. -/
theorem leaderlessCounterexampleEmp_secondMoment_eq {n : ℕ} (hn : 0 < n) :
    ∫ ω, (propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleEmpPrim n) 2 0 2 ⟨0, hn⟩ ω 0 -
      ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim n).xInit i ω) 0) ^ 2
      ∂leaderlessCounterexampleMeasure = (1 / 9 : ℝ) * (1 - (n : ℝ)⁻¹) := by
  let P := leaderlessCounterexampleMeasure; let prim := leaderlessCounterexampleEmpPrim n
  let m : (ℕ → Bool) → ℝ := fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω) 0
  have hNoise := (satisfiesNoiseAssump_iff _ _ _ _ _ _).mp
    (leaderlessCounterexampleEmp_satisfiesNoiseAssump n)
  have hIndepMean := (isPrimitiveIndep_iff _ _ _).mp (leaderlessCounterexample_isPrimitiveIndep n)
  have hIndepX : Pairwise fun i j : Fin n ↦ prim.xInit i ⟂ᵢ[P] prim.xInit j := fun i j hij ↦ by
    change (leaderlessCounterexampleMeanPrim n).xInit i ⟂ᵢ[leaderlessCounterexampleMeasure]
      (leaderlessCounterexampleMeanPrim n).xInit j
    simpa using hIndepMean.indepFun
      (show (Sum.inl (some i) : PrimIdx 2 n) ≠ Sum.inl (some j) from
        fun h ↦ hij (Option.some.inj (Sum.inl.inj h)))
  have hMeanSq : ∫ ω, (m ω) ^ 2 ∂P = (n : ℝ)⁻¹ :=
    integral_sq_ensembleMean_radVec hn (fun i ↦ (hNoise.2.1 i).1)
      (fun i ↦ (hNoise.2.1 i).2.1) (fun i ↦ (hNoise.2.1 i).2.2) hIndepX
  have hCross : ∫ ω, prim.xInit ⟨0, hn⟩ ω 0 * m ω ∂P = (n : ℝ)⁻¹ := by
    have hProdInt : ∀ j : Fin n, Integrable (fun ω ↦ prim.xInit ⟨0, hn⟩ ω 0 * prim.xInit j ω 0) P :=
      fun j ↦ ((hNoise.2.1 ⟨0, hn⟩).1 0).integrable_mul ((hNoise.2.1 j).1 0)
    have hExpand : (fun ω ↦ prim.xInit ⟨0, hn⟩ ω 0 * m ω) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, prim.xInit ⟨0, hn⟩ ω 0 * prim.xInit j ω 0 := by
      funext ω; simp only [m, ensembleMean_apply]; rw [mul_left_comm, Finset.mul_sum]
    rw [hExpand, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hProdInt j,
      Finset.sum_eq_single ⟨0, hn⟩]
    · have h1 : (fun ω ↦ prim.xInit ⟨0, hn⟩ ω 0 * prim.xInit ⟨0, hn⟩ ω 0) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ radVec_mul_self (ω 0)
      rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
    · intro j _ hj0
      simpa only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one] using
        integral_dotProduct_mulVec_eq_zero_of_indepFun (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (hNoise.2.1 ⟨0, hn⟩).1 (hNoise.2.1 j).1 (hIndepX hj0.symm) (hNoise.2.1 j).2.1
    · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
  have hPt : (fun ω ↦ (propFollowerState leaderlessCounterexampleModel prim 2 0 2 ⟨0, hn⟩ ω 0 -
      m ω) ^ 2) = fun ω ↦ (1 / 9 : ℝ) * ((1 - 2 * (prim.xInit ⟨0, hn⟩ ω 0 * m ω)) + (m ω) ^ 2) := by
    funext ω; rw [leaderless_propFollowerState_two prim rfl ⟨0, hn⟩ ω]
    have hx0 : prim.x0Init ω 0 = m ω := rfl
    have hsq : (prim.xInit ⟨0, hn⟩ ω 0) ^ 2 = 1 := radVec_sq (ω 0)
    rw [hx0]; linear_combination (1 / 9 : ℝ) * hsq
  have hIntCross : Integrable (fun ω ↦ prim.xInit ⟨0, hn⟩ ω 0 * m ω) P :=
    ((hNoise.2.1 ⟨0, hn⟩).1 0).integrable_mul (memLp_ensembleMean (fun i ↦ (hNoise.2.1 i).1) 0)
  have hIntM2 : Integrable (fun ω ↦ (m ω) ^ 2) P :=
    (memLp_ensembleMean (fun i ↦ (hNoise.2.1 i).1) 0).integrable_sq
  rw [hPt, integral_const_mul, integral_add (f := fun ω ↦ 1 - 2 * (prim.xInit ⟨0, hn⟩ ω 0 * m ω))
      (g := fun ω ↦ (m ω) ^ 2) ((integrable_const 1).sub (hIntCross.const_mul 2)) hIntM2,
    integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ 2 * (prim.xInit ⟨0, hn⟩ ω 0 * m ω))
      (integrable_const 1) (hIntCross.const_mul 2), integral_const, probReal_univ,
    integral_const_mul, hCross, hMeanSq]
  simp only [smul_eq_mul, mul_one]; ring

/-- Uniform positive lower bound $\ge 1 / 18$ on follower `0`'s terminal squared deviation from
$\bar{x}_1$ at $T = 2$ for every $n \ge 2$. -/
theorem leaderlessCounterexampleEmp_secondMoment_ge {n : ℕ} (hn : 2 ≤ n) :
    (1 / 18 : ℝ) ≤ ∫ ω, (propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleEmpPrim n) 2 0 2 ⟨0, by omega⟩ ω 0 -
      ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim n).xInit i ω) 0) ^ 2
      ∂leaderlessCounterexampleMeasure := by
  rw [leaderlessCounterexampleEmp_secondMoment_eq (by omega)]
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hInvLe : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Under $x^0_t \equiv \bar{x}_1$, follower `0`'s terminal $L^2$ deviation from $\bar{x}_1$ at
fixed horizon $T = 2$ does not converge to $0$ as the population size grows to infinity. -/
theorem leaderlessCounterexampleEmp_not_tendsto_l2 :
    ¬ Filter.Tendsto (fun n : ℕ ↦ ∫ ω,
        (propFollowerState leaderlessCounterexampleModel
          (leaderlessCounterexampleEmpPrim (n + 1)) 2 0 2 0 ω 0 -
        ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim (n + 1)).xInit i ω) 0) ^ 2
        ∂leaderlessCounterexampleMeasure) Filter.atTop (nhds 0) := by
  intro hTendsto
  have hGe : ∀ n ≥ 1, (1 / 18 : ℝ) ≤ ∫ ω,
      (propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleEmpPrim (n + 1)) 2 0 2 0 ω 0 -
      ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim (n + 1)).xInit i ω) 0) ^ 2
      ∂leaderlessCounterexampleMeasure := fun n hn ↦ by
    simpa only [Fin.zero_eta] using
      leaderlessCounterexampleEmp_secondMoment_ge (n := n + 1) (by omega)
  have hLim := ge_of_tendsto hTendsto (Filter.eventually_atTop.mpr ⟨1, hGe⟩)
  norm_num at hLim

/-- Under $x^0_t \equiv \bar{x}_1$, follower `0`'s terminal state deviation from $\bar{x}_1$ at
fixed horizon $T = 2$ does not converge in probability to $0$ on `leaderlessCounterexampleMeasure`
as $n \to \infty$. -/
theorem leaderlessCounterexampleEmp_not_tendstoInMeasure :
    ¬ MeasureTheory.TendstoInMeasure leaderlessCounterexampleMeasure
      (fun (n : ℕ) ω ↦ propFollowerState leaderlessCounterexampleModel
        (leaderlessCounterexampleEmpPrim (n + 1)) 2 0 2 0 ω 0 -
        ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim (n + 1)).xInit i ω) 0)
      Filter.atTop 0 := by
  have hDiff : ∀ (n : ℕ) ω,
      propFollowerState leaderlessCounterexampleModel
          (leaderlessCounterexampleEmpPrim (n + 1)) 2 0 2 0 ω 0 -
        ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim (n + 1)).xInit i ω) 0 =
      (1 / 3 : ℝ) * (radVec (ω 0) 0 -
        ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0) := fun n ω ↦ by
    have h2 := leaderless_propFollowerState_two (leaderlessCounterexampleEmpPrim (n + 1)) rfl 0 ω
    have hx : (leaderlessCounterexampleEmpPrim (n + 1)).xInit 0 ω 0 = radVec (ω 0) 0 := rfl
    have hx0 : (leaderlessCounterexampleEmpPrim (n + 1)).x0Init ω 0 =
      ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0 := rfl
    have hm : ensembleMean (fun i ↦ (leaderlessCounterexampleEmpPrim (n + 1)).xInit i ω) 0 =
      ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0 := rfl
    rw [hx, hx0] at h2; rw [h2, hm]; ring
  refine not_tendstoInMeasure_zero_of_sq_integral_lb
    (fun n ↦ ?_) (fun n _ ω ↦ ?_) (fun n hn ↦ ?_)
  · simp_rw [hDiff n]
    have hMeasMean : Measurable (fun ω : ℕ → Bool ↦
        ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0) := by
      simp only [ensembleMean_apply]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply 0).comp ((measurable_of_finite radVec).comp (measurable_pi_apply i.1)))
    exact measurable_const.mul (((measurable_pi_apply 0).comp
      ((measurable_of_finite radVec).comp (measurable_pi_apply 0))).sub hMeasMean)
  · rw [hDiff n ω, abs_mul]
    have hSumLe : |∑ i : Fin (n + 1), radVec (ω i.1) 0| ≤ ((n + 1 : ℕ) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_radVec])
    have hnPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hMeanLe : |ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0| ≤ 1 := by
      simp only [ensembleMean_apply]; rw [abs_mul, abs_inv, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr hnPos.le)).trans_eq
        (inv_mul_cancel₀ hnPos.ne')
    have hTri := abs_sub (radVec (ω 0) 0) (ensembleMean (fun i : Fin (n + 1) ↦ radVec (ω i.1)) 0)
    rw [abs_radVec] at hTri; norm_num at *; linarith
  · simpa only [Fin.zero_eta] using
      leaderlessCounterexampleEmp_secondMoment_ge (n := n + 1) (by omega)

end LeaderlessCounterexample

end Papers.arxiv_2012_00260
