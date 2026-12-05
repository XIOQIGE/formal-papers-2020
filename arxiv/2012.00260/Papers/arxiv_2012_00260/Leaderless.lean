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

public import Papers.arxiv_2012_00260.MainTheorems

/-!
# Leaderless Multi-Agent Specialization (Remark 3 and Corollary 1)

Formalization of Remark 3 (`\label{remark:leaderless}`, lines 138–140) and Corollary 1
(Section III `\label{sec:main}`, lines 662–665) of Baharloo, Arabneydi, and Aghdam,
*Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic
Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **Remark 3 (`\label{remark:leaderless}`, communication-free leaderless specialization)**:
  - `Papers.arxiv_2012_00260.leaderless_barB_eq`,
    `Papers.arxiv_2012_00260.leaderless_barQ_eq`: simplification of $\bar{B}_t$ and $\bar{Q}_t$
    when $B^0_t = 0$, $D^0_t = 0$, and $Q^0_t = 0$.
  - `Papers.arxiv_2012_00260.leaderless_barL11_eq_zero`,
    `Papers.arxiv_2012_00260.leaderless_barL12_eq_zero`: vanishing of the leader Riccati gains
    $\bar{L}^{1,1}_t = 0$ and $\bar{L}^{1,2}_t = 0$.
  - `Papers.arxiv_2012_00260.leaderless_propLeaderControl_eq_zero` and
    `Papers.arxiv_2012_00260.leaderless_propLeaderState_eq`: vanishing of $u^0_t$ and
    deterministic invariance $x^0_t = x^0_1$ for a constant reference ($A^0_t = I$, $w^0_t = 0$),
    eliminating all communication between agents and the virtual leader.
- **Corollary 1 (Section III `\label{sec:main}`, mean-field consensus & SLLN)**:
  - `Papers.arxiv_2012_00260.leaderless_proposedStrategy_isEpsOptimal`: $O(1/n)$ near-optimality
    for the decoupled leaderless network via Theorem 2.
  - `Papers.arxiv_2012_00260.leaderless_slln_empMean_tendsto_ae` and
    `Papers.arxiv_2012_00260.leaderless_meanField_tracking_cov_bound`: strong law of large
    numbers $\bar{x}_1(\omega) \to \mu_x$ a.s. and covariance bound
    $\mathrm{Cov}(\bar{x}_1 - \mu_x) = n^{-1}\Sigma_x$ justifying replacing $\bar{x}_1$ by $\mu_x$
    when the empirical initial mean is unknown (see `README.md#formalization-notes` and
    `Papers.arxiv_2012_00260.leaderlessCounterexampleMean_not_tendsto_l2` for why individual
    follower states retain $O(1)$ variance at fixed $T$ when $R_t \succ 0$).

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`):
  - Remark 3 (`\label{remark:leaderless}`, lines 138–140):
    `leaderless_barB_eq`, `leaderless_barQ_eq`, `leaderless_barL11_eq_zero`,
    `leaderless_barL12_eq_zero`, `leaderless_propLeaderControl_eq_zero`,
    `leaderless_propLeaderState_eq`.
  - Section III, Corollary 1 (lines 662–665):
    `leaderless_proposedStrategy_isEpsOptimal`, `leaderless_slln_empMean_tendsto_ae`,
    `leaderless_meanField_tracking_cov_bound`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

section Remark3LeaderlessStructure

variable {Ω dx du : Type*}

/-- **Remark 3 (aggregate control matrix)**: in a leaderless network ($B^0_t = 0$),
$\bar{B}_t = \mathrm{diag}(0, B_t)$. -/
theorem leaderless_barB_eq (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    M.barB t = Matrix.fromBlocks 0 0 0 (M.b t) := by
  rw [LeaderFollowerModel.barB_def, (hLL t ht).1]

/-- **Remark 3 (aggregate state-cost matrix)**: in a leaderless network ($Q^0_t = 0$),
$\bar{Q}_t$ has diagonal blocks $P_t + F_t$ and $Q_t + P_t + F_t$ and off-diagonal blocks
$-(P_t + F_t)$. -/
theorem leaderless_barQ_eq (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    M.barQ t = Matrix.fromBlocks (M.p t + M.f t) (-(M.p t + M.f t))
      (-(M.p t + M.f t)) (M.q t + M.p t + M.f t) := by
  rw [LeaderFollowerModel.barQ_def, (hLL t ht).2.2, zero_add, neg_add, sub_eq_add_neg]

private lemma leaderless_hessian_eq_fromBlocks [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    (M.barB t).lqrControlHessian (M.barR t) (M.barM T (t + 1)) =
      Matrix.fromBlocks (M.r0 t) 0 0
        (M.r t + (M.b t)ᵀ * (M.barM T (t + 1)).toBlocks₂₂ * M.b t) := by
  ext r c
  cases r <;> cases c <;>
    simp [LeaderFollowerModel.barR_def, LeaderFollowerModel.barB_def,
      (hLL t ht).1, Matrix.mul_apply, Fintype.sum_sum_type];
    rfl

private lemma leaderless_gain_rhs_eq_fromBlocks [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    (M.barB t)ᵀ * M.barM T (t + 1) * M.barA t =
      Matrix.fromBlocks 0 0
        ((M.b t)ᵀ * (M.barM T (t + 1)).toBlocks₂₁ * (M.barA t).toBlocks₁₁ +
          (M.b t)ᵀ * (M.barM T (t + 1)).toBlocks₂₂ * (M.barA t).toBlocks₂₁)
        ((M.b t)ᵀ * (M.barM T (t + 1)).toBlocks₂₁ * (M.barA t).toBlocks₁₂ +
          (M.b t)ᵀ * (M.barM T (t + 1)).toBlocks₂₂ * (M.barA t).toBlocks₂₂) := by
  ext r c
  cases r <;> cases c <;>
    simp [LeaderFollowerModel.barB_def, (hLL t ht).1, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    rfl

private lemma leaderless_barL_top_blocks_eq_zero [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T t : ℕ} (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    M.barL11 T t = 0 ∧ M.barL12 T t = 0 := by
  have htIcc : ∀ s ∈ Finset.Icc (t + 1) T,
      (M.barQ s).PosSemidef ∧ (M.barR s).PosDef := fun s hs ↦ by
    have hs1 : s ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht hs ⊢; omega
    exact ⟨(hPos.2 s hs1).2.1, M.posDef_barR hPos hs1⟩
  have hPosM : (M.barM T (t + 1)).PosSemidef :=
    posSemidef_lqrCostToGoTV_of_Icc M.barA M.barB (fun s hs ↦ (htIcc s hs).1)
      (fun s hs ↦ (htIcc s hs).2)
  have hPosH : ((M.barB t).lqrControlHessian (M.barR t) (M.barM T (t + 1))).PosDef :=
    Matrix.posDef_lqrControlHessian (M.barB t) (M.posDef_barR hPos ht) hPosM
  set H := (M.barB t).lqrControlHessian (M.barR t) (M.barM T (t + 1))
  set K := (M.barB t)ᵀ * M.barM T (t + 1) * M.barA t
  have hHK : H * (H⁻¹ * K) = K :=
    Matrix.mul_nonsing_inv_cancel_left H K (isUnit_iff_ne_zero.mpr hPosH.det_pos.ne')
  dsimp only [H, K] at hHK
  nth_rw 1 [leaderless_hessian_eq_fromBlocks M hLL ht] at hHK
  nth_rw 2 [leaderless_gain_rhs_eq_fromBlocks M hLL ht] at hHK
  have h11 : M.r0 t * (H⁻¹ * K).toBlocks₁₁ = 0 := by
    ext r c
    have hrc := congrFun (congrFun hHK (Sum.inl r)) (Sum.inl c)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hrc
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero] at hrc
    exact hrc
  have h12 : M.r0 t * (H⁻¹ * K).toBlocks₁₂ = 0 := by
    ext r c
    have hrc := congrFun (congrFun hHK (Sum.inl r)) (Sum.inr c)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hrc
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero] at hrc
    exact hrc
  have hR0Unit : IsUnit (M.r0 t).det :=
    isUnit_iff_ne_zero.mpr (hPos.2 t ht).2.2.2.det_pos.ne'
  have hL11 : (H⁻¹ * K).toBlocks₁₁ = 0 := by
    have := congrArg ((M.r0 t)⁻¹ * ·) h11
    rwa [Matrix.nonsing_inv_mul_cancel_left _ _ hR0Unit, Matrix.mul_zero] at this
  have hL12 : (H⁻¹ * K).toBlocks₁₂ = 0 := by
    have := congrArg ((M.r0 t)⁻¹ * ·) h12
    rwa [Matrix.nonsing_inv_mul_cancel_left _ _ hR0Unit, Matrix.mul_zero] at this
  refine ⟨?_, ?_⟩
  · ext r c
    simp only [LeaderFollowerModel.barL11_def, LeaderFollowerModel.barL_def,
      Matrix.lqrGain_def, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.neg_apply]
    exact neg_eq_zero.mpr (congrFun (congrFun hL11 r) c)
  · ext r c
    simp only [LeaderFollowerModel.barL12_def, LeaderFollowerModel.barL_def,
      Matrix.lqrGain_def, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.neg_apply]
    exact neg_eq_zero.mpr (congrFun (congrFun hL12 r) c)

/-- **Remark 3 (vanishing leader gain $\bar{L}^{1,1}_t = 0$)**: when $B^0_t = 0$, the leader
state-feedback gain $\bar{L}^{1,1}_t$ vanishes identically. -/
theorem leaderless_barL11_eq_zero [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T t : ℕ} (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    M.barL11 T t = 0 :=
  (leaderless_barL_top_blocks_eq_zero M hPos hLL ht).1

/-- **Remark 3 (vanishing leader mean-field gain $\bar{L}^{1,2}_t = 0$)**: when $B^0_t = 0$, the
leader mean-field gain $\bar{L}^{1,2}_t$ vanishes identically. -/
theorem leaderless_barL12_eq_zero [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T t : ℕ} (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) :
    M.barL12 T t = 0 :=
  (leaderless_barL_top_blocks_eq_zero M hPos hLL ht).2

/-- **Remark 3 (vanishing proposed leader control)**: in a leaderless network,
$u^0_t(\omega) = 0$ for every $t \in \{1, \dots, T\}$. -/
theorem leaderless_propLeaderControl_eq_zero [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) {T t : ℕ} (μx : dx → ℝ) (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T) (ht : t ∈ Finset.Icc 1 T) (ω : Ω) :
    propLeaderControl M prim T μx t ω = 0 := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  rw [propLeaderControl_apply M prim T μx ht1 ω,
    leaderless_barL11_eq_zero M hPos hLL ht, leaderless_barL12_eq_zero M hPos hLL ht,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero]

/-- **Remark 3 (constant virtual leader / reference trajectory)**: when $B^0_s = 0$, $D^0_s = 0$,
$A^0_s = 1$, and $w^0_s(\omega) = 0$ on $1 \le s < t$, the virtual leader trajectory remains fixed
at $x^0_t(\omega) = x^0_1(\omega)$ for all $1 \le t \le T$, so followers need neither leader
measurements nor inter-follower communication. -/
theorem leaderless_propLeaderState_eq [Fintype dx] [Fintype du] [DecidableEq dx] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) {T : ℕ} (μx : dx → ℝ) (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T)
    (hA0 : ∀ s ∈ Finset.Icc 1 (T - 1), M.a0 s = 1)
    (hw0 : ∀ s ∈ Finset.Icc 1 (T - 1), ∀ ω, prim.w0 s ω = 0) :
    ∀ t ∈ Finset.Icc 1 T, ∀ ω, propLeaderState M prim T μx t ω = prim.x0Init ω := by
  intro t ht ω
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  suffices h : ∀ s : ℕ, 1 ≤ s → s ≤ T → propLeaderState M prim T μx s ω = prim.x0Init ω from
    h t ht1 htT
  intro s
  induction s with
  | zero => intro h0; omega
  | succ m ih =>
    intro hm1 hmT
    rcases eq_or_ne m 0 with rfl | hm0
    · exact propLeaderState_one M prim T μx ω
    · have hm1' : 1 ≤ m := by omega
      have hmIcc : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm1', by omega⟩
      have hmSub : m ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨hm1', by omega⟩
      rw [propLeaderState_succ M prim T μx hm1' ω,
        leaderless_propLeaderControl_eq_zero M prim μx hPos hLL hmIcc ω,
        (hLL m hmIcc).2.1, hA0 m hmSub, hw0 m hmSub ω,
        Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, add_zero, add_zero,
        ih hm1' (by omega)]

end Remark3LeaderlessStructure

section Corollary1LeaderlessNearOptimalityAndSLLN

variable {dx du : Type*}

/-- **Corollary 1 (Section III `\label{sec:main}`, $O(1/n)$ near-optimality)**: every leaderless
network automatically satisfies $D^0_t = 0$, so `proposedStrategy` is $\varepsilon(n)$-optimal
with explicit Lyapunov discrepancy rate $\varepsilon(n) = C_{\mathrm{dec}}/n \to 0$ without any
inter-agent communication. -/
theorem leaderless_proposedStrategy_isEpsOptimal [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    (hLL : M.IsLeaderless T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (prim : ∀ n, PrimitiveVars (Ω n) dx n)
    (hIndep : ∀ n, 0 < n → IsPrimitiveIndep (P n) (prim n) T)
    (hNoise : ∀ n, 0 < n → SatisfiesNoiseAssump (P n) (prim n) T μx SigmaX SigmaW) :
    IsEpsOptimalStrategyFamily M T Ω P prim (fun n ↦ proposedStrategy M T n μx)
      (fun n ↦ decoupledDiscrepancyCoeff M T SigmaX SigmaW / (n : ℝ)) :=
  proposedStrategy_isEpsOptimalStrategyFamily_of_d0_eq_zero M hT hPos
    (fun t ht ↦ (hLL t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)).2.1)
    Ω P prim hIndep hNoise

/-- **Corollary 1 (Section III `\label{sec:main}`, Strong Law of Large Numbers)**: for i.i.d.
initial follower states $(x^i_1)_{i \in \mathbb{N}}$ with common mean $\mu_x$, the empirical
initial mean $\bar{x}_1(\omega) = \frac{1}{n}\sum_{i=1}^n x^i_1(\omega)$ converges $P$-almost
surely to $\mu_x$ as $n \to \infty$, justifying replacing an unknown $\bar{x}_1$ by $\mu_x$. -/
theorem leaderless_slln_empMean_tendsto_ae [Finite dx] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (xInit : ℕ → Ω → dx → ℝ) {μx : dx → ℝ}
    (hLp : ∀ i k, MemLp (fun ω ↦ xInit i ω k) 2 P)
    (hMean : ∀ i, vecMean P (xInit i) = μx)
    (hIndep : Pairwise fun i j ↦ xInit i ⟂ᵢ[P] xInit j)
    (hIdent : ∀ i, IdentDistrib (xInit i) (xInit 0) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ ensembleMean (fun k : Fin n ↦ xInit k.1 ω))
      Filter.atTop (nhds μx) := by
  have hSLLN := strong_law_ae_ensembleMean xInit
    (fun k ↦ (hLp 0 k).integrable one_le_two) hIndep hIdent
  rwa [hMean 0] at hSLLN

/-- **Corollary 1 (Section III `\label{sec:main}`, $L^2$ reference-substitution variance bound)**:
for any finite population $n > 0$ of independent initial follower states with mean $\mu_x$ and
covariance $\Sigma_x$, the discrepancy $\bar{x}_1 - \mu_x$ is zero-mean and has covariance
$\mathrm{Cov}_P(\bar{x}_1 - \mu_x) = n^{-1} \Sigma_x = O(1/n)$. -/
theorem leaderless_meanField_tracking_cov_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (xInit : Fin n → Ω → dx → ℝ)
    {μx : dx → ℝ} {SigmaX : Matrix dx dx ℝ}
    (hLp : ∀ i k, MemLp (fun ω ↦ xInit i ω k) 2 P)
    (hMean : ∀ i, vecMean P (xInit i) = μx)
    (hCov : ∀ i, vecCov P (xInit i) = SigmaX)
    (hIndep : Pairwise fun i j ↦ xInit i ⟂ᵢ[P] xInit j) :
    vecMean P (fun ω ↦ ensembleMean (fun i ↦ xInit i ω) - μx) = 0 ∧
      vecCov P (fun ω ↦ ensembleMean (fun i ↦ xInit i ω) - μx) = (n : ℝ)⁻¹ • SigmaX := by
  refine ⟨?_, ?_⟩
  · have hm := vecMean_ensembleMean hn.ne'
      (fun i k ↦ (hLp i k).integrable one_le_two) hMean
    ext k
    simp only [vecMean_apply, Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub ((memLp_ensembleMean hLp k).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have hmk : ∫ ω, ensembleMean (fun i ↦ xInit i ω) k ∂P = μx k := by
      simpa [vecMean_apply] using congrFun hm k
    linarith
  · have hSub : vecCov P (fun ω ↦ ensembleMean (fun i ↦ xInit i ω) - μx) =
        vecCov P (fun ω ↦ ensembleMean (fun i ↦ xInit i ω)) := by
      ext r c
      simp only [vecCov_apply, Pi.sub_apply]
      have hIntR : Integrable (fun ω ↦ ensembleMean (fun m ↦ xInit m ω) r) P :=
        (memLp_ensembleMean hLp r).integrable one_le_two
      have hIntC : Integrable (fun ω ↦ ensembleMean (fun m ↦ xInit m ω) c) P :=
        (memLp_ensembleMean hLp c).integrable one_le_two
      rw [covariance_sub_const_left hIntR, covariance_sub_const_right hIntC]
    rw [hSub]
    exact vecCov_ensembleMean_of_indep hn hLp hCov hIndep

end Corollary1LeaderlessNearOptimalityAndSLLN

end Papers.arxiv_2012_00260
