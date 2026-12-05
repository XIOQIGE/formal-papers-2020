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

public import Papers.arxiv_2012_00260.PerformanceGap
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Decoupled-Leader Error Cost and Lyapunov Trace Theorem ($D^0_t = 0$)

Formalization of Lemma 3 and Theorem 1 of Baharloo, Arabneydi,
and Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear
Quadratic Mean-Field Teams* (`arXiv:2012.00260v1`), under the decoupled-leader condition
$D^0_t = 0$ ($1 \le t \le T - 1$) required for statistical independence of $(x^0_t, z_t)$ from
the relative error vector $[e^0_t, e_t, \zeta_t]^\top$.

## Main declarations

- **Stacked relative-error covariance blocks**:
  `Papers.arxiv_2012_00260.stackedErrorInitCov`,
  `Papers.arxiv_2012_00260.stackedErrorNoiseCov`.
- **Leader/follower primitive factorization under $D^0_t = 0$**:
  `Papers.arxiv_2012_00260.propLeader_approxZ_factors_leaderIdx_of_d0_eq_zero`,
  `Papers.arxiv_2012_00260.errVec_factors_followerIdx`.
- **Lemma 3 under $D^0_t = 0$**:
  `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero`.
- **Theorem 1 under $D^0_t = 0$**:
  `Papers.arxiv_2012_00260.teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero`.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III:
  - `\label{Lemma: Error cost function}` (lines 345–600):
    `teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero`.
  - `\label{eq: delta J}`, `\label{eq:lyapunov}` (lines 601–645):
    `teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

section BlockCovariances

variable {dx : Type*}

/-- Initial covariance matrix $\mathrm{diag}(0, \Sigma_x \otimes \mathbf{1}_{2\times 2})$ of the
stacked relative error $[e^0_1, e_1, \zeta_1]^\top$ on `(dx ⊕ dx) ⊕ dx`. -/
def stackedErrorInitCov (SigmaX : Matrix dx dx ℝ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (Sum.inl _), _ => 0
    | _, Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => SigmaX i j
    | Sum.inl (Sum.inr i), Sum.inr j => SigmaX i j
    | Sum.inr i, Sum.inl (Sum.inr j) => SigmaX i j
    | Sum.inr i, Sum.inr j => SigmaX i j

/-- Definitional entry formula for `stackedErrorInitCov`. -/
lemma stackedErrorInitCov_apply (SigmaX : Matrix dx dx ℝ) (r c : (dx ⊕ dx) ⊕ dx) :
    stackedErrorInitCov SigmaX r c = match r, c with
      | Sum.inl (Sum.inl _), _ => 0
      | _, Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => SigmaX i j
      | Sum.inl (Sum.inr i), Sum.inr j => SigmaX i j
      | Sum.inr i, Sum.inl (Sum.inr j) => SigmaX i j
      | Sum.inr i, Sum.inr j => SigmaX i j := by
  cases r <;> cases c <;> rfl

/-- Step-noise covariance matrix $\mathrm{diag}(0, \Sigma_w \otimes \mathbf{1}_{2\times 2})$ of
$[0, \bar{w}_t, \bar{w}_t]^\top$ on `(dx ⊕ dx) ⊕ dx`. -/
def stackedErrorNoiseCov (SigmaW : Matrix dx dx ℝ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (Sum.inl _), _ => 0
    | _, Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => SigmaW i j
    | Sum.inl (Sum.inr i), Sum.inr j => SigmaW i j
    | Sum.inr i, Sum.inl (Sum.inr j) => SigmaW i j
    | Sum.inr i, Sum.inr j => SigmaW i j

/-- Definitional entry formula for `stackedErrorNoiseCov`. -/
lemma stackedErrorNoiseCov_apply (SigmaW : Matrix dx dx ℝ) (r c : (dx ⊕ dx) ⊕ dx) :
    stackedErrorNoiseCov SigmaW r c = match r, c with
      | Sum.inl (Sum.inl _), _ => 0
      | _, Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => SigmaW i j
      | Sum.inl (Sum.inr i), Sum.inr j => SigmaW i j
      | Sum.inr i, Sum.inl (Sum.inr j) => SigmaW i j
      | Sum.inr i, Sum.inr j => SigmaW i j := by
  cases r <;> cases c <;> rfl

end BlockCovariances

section DecoupledLeaderFactorization

variable {Ω dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

private lemma measurable_sumElim_vec {α β γ : Type*} [MeasurableSpace α]
    {f : α → β → ℝ} {g' : α → γ → ℝ}
    (hf : Measurable f) (hg' : Measurable g') : Measurable fun v ↦ Sum.elim (f v) (g' v) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rcases k with k | k
  · exact (measurable_pi_apply k).comp hf
  · exact (measurable_pi_apply k).comp hg'

/-- When $D^0_t = 0$ for all $t \in \{1, \dots, T-1\}$, the leader state $x^0_t$ and mean-field
estimate $z_t$ depend measurably only on the leader's primitive variables `leaderIdx T n`. -/
lemma propLeader_approxZ_factors_leaderIdx_of_d0_eq_zero
    (M : LeaderFollowerModel dx du) {n T : ℕ} (prim : PrimitiveVars Ω dx n) (μx : dx → ℝ)
    (hd0 : ∀ t ∈ Finset.Icc 1 (T - 1), M.d0 t = 0)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∃ (f0 : (leaderIdx T n → dx → ℝ) → dx → ℝ)
      (fz : (leaderIdx T n → dx → ℝ) → dx → ℝ),
      Measurable f0 ∧ Measurable fz ∧
      propLeaderState M prim T μx t = f0 ∘ restrictPrim prim T (leaderIdx T n) ∧
      approxZ M prim T μx t = fz ∘ restrictPrim prim T (leaderIdx T n) := by
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  suffices h : ∀ s : ℕ, 1 ≤ s → s ≤ T →
      ∃ (f0 : (leaderIdx T n → dx → ℝ) → dx → ℝ)
        (fz : (leaderIdx T n → dx → ℝ) → dx → ℝ),
        Measurable f0 ∧ Measurable fz ∧
        propLeaderState M prim T μx s = f0 ∘ restrictPrim prim T (leaderIdx T n) ∧
        approxZ M prim T μx s = fz ∘ restrictPrim prim T (leaderIdx T n) from
    h t ht1 htT
  intro s
  induction s with
  | zero => intro h0; omega
  | succ k ih =>
    intro hk1 hkT
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : (Sum.inl none : PrimIdx T n) ∈ leaderIdx T n := by simp
      refine ⟨fun v ↦ v ⟨Sum.inl none, h0⟩, fun _ ↦ μx, measurable_pi_apply _, measurable_const,
        funext fun ω ↦ by simp, funext fun ω ↦ by simp⟩
    · have hk1' : 1 ≤ k := by omega
      have hkT' : k ≤ T := by omega
      have hkSub : k ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨hk1', by omega⟩
      rcases ih hk1' hkT' with ⟨f0k, fzk, hf0k, hfzk, hEq0k, hEqzk⟩
      have hw0Mem :
          (Sum.inr (⟨k - 1, by omega⟩, none) : PrimIdx T n) ∈ leaderIdx T n := by simp
      let fu0k : (leaderIdx T n → dx → ℝ) → du → ℝ := fun v ↦
        M.barL11 T k *ᵥ f0k v + M.barL12 T k *ᵥ fzk v
      have hfu0k : Measurable fu0k := ((measurable_mulVec (M.barL11 T k)).comp hf0k).add
        ((measurable_mulVec (M.barL12 T k)).comp hfzk)
      refine ⟨fun v ↦ M.a0 k *ᵥ f0k v + M.b0 k *ᵥ fu0k v + v ⟨_, hw0Mem⟩,
        fun v ↦ (M.a k + M.b k * M.barL22 T k + M.d k) *ᵥ fzk v +
          (M.b k * M.barL21 T k + M.e k) *ᵥ f0k v,
        (((measurable_mulVec (M.a0 k)).comp hf0k).add ((measurable_mulVec (M.b0 k)).comp hfu0k)).add
          (measurable_pi_apply _),
        ((measurable_mulVec _).comp hfzk).add ((measurable_mulVec _).comp hf0k),
        funext fun ω ↦ ?_, funext fun ω ↦ ?_⟩
      · rw [propLeaderState_succ M prim T μx hk1' ω, propLeaderControl_apply M prim T μx hk1' ω,
          hd0 k hkSub, Matrix.zero_mulVec, add_zero]
        have hw0 : prim.w0 k ω = restrictPrim prim T (leaderIdx T n) ω ⟨_, hw0Mem⟩ := by
          simp [Nat.sub_add_cancel hk1']
        simp only [Function.comp_apply, hEq0k, hEqzk, hw0]; rfl
      · rw [approxZ_succ M prim T μx hk1' ω]
        simp only [Function.comp_apply, hEq0k, hEqzk]

/-- For every `0 < n` and `t ∈ Finset.Icc 1 T`, the stacked relative error `errVec M prim T μx t`
factors measurably through the followers' primitive variables `followerIdx T n`. -/
lemma errVec_factors_followerIdx (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∃ fe : (followerIdx T n → dx → ℝ) → (dx ⊕ dx) ⊕ dx → ℝ,
      Measurable fe ∧ errVec M prim T μx t = fe ∘ restrictPrim prim T (followerIdx T n) := by
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  suffices h : ∀ s : ℕ, 1 ≤ s → s ≤ T →
      ∃ fe : (followerIdx T n → dx → ℝ) → (dx ⊕ dx) ⊕ dx → ℝ,
        Measurable fe ∧ errVec M prim T μx s = fe ∘ restrictPrim prim T (followerIdx T n) from
    h t ht1 htT
  intro s
  induction s with
  | zero => intro h0; omega
  | succ k ih =>
    intro hk1 hkT
    rcases eq_or_ne k 0 with rfl | hk0
    · have hi : ∀ i : Fin n, (Sum.inl (some i) : PrimIdx T n) ∈ followerIdx T n :=
        fun _ ↦ by simp
      let fInit : (followerIdx T n → dx → ℝ) → dx → ℝ := fun v ↦
        ensembleMean (fun i ↦ v ⟨Sum.inl (some i), hi i⟩) - μx
      have hfInit : Measurable fInit :=
        (measurable_ensembleMean.comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)).sub measurable_const
      refine ⟨fun v ↦ Sum.elim (Sum.elim (0 : dx → ℝ) (fInit v)) (fInit v),
        measurable_sumElim_vec (measurable_sumElim_vec measurable_const hfInit) hfInit,
        funext fun ω ↦ ?_⟩
      simp [errVec_def, errLeader_def, errOptMean_def, errPropMean_def, fInit]
    · have hk1' : 1 ≤ k := by omega
      have hkT' : k ≤ T := by omega
      rcases ih hk1' hkT' with ⟨fek, hfek, hEqk⟩
      have hwMem : ∀ i : Fin n,
          (Sum.inr (⟨k - 1, by omega⟩, some i) : PrimIdx T n) ∈ followerIdx T n :=
        fun _ ↦ by simp
      let fwMean : (followerIdx T n → dx → ℝ) → dx → ℝ := fun v ↦
        ensembleMean (fun i ↦ v ⟨Sum.inr (⟨k - 1, by omega⟩, some i), hwMem i⟩)
      have hfwMean : Measurable fwMean :=
        measurable_ensembleMean.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
      let fNoise : (followerIdx T n → dx → ℝ) → (dx ⊕ dx) ⊕ dx → ℝ := fun v ↦
        Sum.elim (Sum.elim (0 : dx → ℝ) (fwMean v)) (fwMean v)
      have hfNoise : Measurable fNoise :=
        measurable_sumElim_vec (measurable_sumElim_vec measurable_const hfwMean) hfwMean
      refine ⟨fun v ↦ M.tildeA T k *ᵥ fek v + fNoise v,
        ((measurable_mulVec (M.tildeA T k)).comp hfek).add hfNoise, funext fun ω ↦ ?_⟩
      rw [errVec_succ_eq M hn prim T μx hk1' ω]
      have hw : ensembleMean (fun i ↦ prim.w k i ω) =
          fwMean (restrictPrim prim T (followerIdx T n) ω) := by
        simp [fwMean, Nat.sub_add_cancel hk1']
      simp only [Function.comp_apply, hEqk, errNoise_def, fNoise, hw]

end DecoupledLeaderFactorization

section DecoupledErrorCostAndTrace

variable {Ω dx du : Type*} [MeasurableSpace Ω] [Fintype dx] [Fintype du] [DecidableEq du]

omit [Fintype dx] in
private lemma memLp_errNoise_of_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (prim : PrimitiveVars Ω dx n)
    {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    ∀ t ∈ Finset.Icc 1 (T - 1), ∀ idx, MemLp (fun ω ↦ errNoise prim t ω idx) 2 P := by
  rcases hNoise with ⟨_, _, _, hw, _, _⟩
  intro t ht
  have htIcc : t ∈ Finset.Icc 1 T :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
  rintro ((k | k) | k)
  · simp only [errNoise_def, Sum.elim_inl, Pi.zero_apply]; exact memLp_const 0
  · simp only [errNoise_def, Sum.elim_inl, Sum.elim_inr]
    exact memLp_ensembleMean (fun i ↦ (hw t htIcc i).1) k
  · simp only [errNoise_def, Sum.elim_inr]
    exact memLp_ensembleMean (fun i ↦ (hw t htIcc i).1) k

omit [Fintype dx] in
private lemma vecMean_errNoise_of_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    ∀ t ∈ Finset.Icc 1 (T - 1), vecMean P (errNoise prim t) = 0 := by
  rcases hNoise with ⟨_, _, _, hw, _, _⟩
  intro t ht
  have htIcc : t ∈ Finset.Icc 1 T :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
  have hm := vecMean_ensembleMean hn.ne'
    (fun i k' ↦ ((hw t htIcc i).1 k').integrable one_le_two) (fun i ↦ (hw t htIcc i).2.1)
  ext ((k | k) | k)
  · simp [vecMean_apply, errNoise_def]
  · simpa [vecMean_apply, errNoise_def] using congrFun hm k
  · simpa [vecMean_apply, errNoise_def] using congrFun hm k

private lemma memLp_errVec_all {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    ∀ t ∈ Finset.Icc 1 T, ∀ idx, MemLp (fun ω ↦ errVec M prim T μx t ω idx) 2 P := by
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, _, _, _⟩
  have hLp1 : ∀ idx, MemLp (fun ω ↦ errVec M prim T μx 1 ω idx) 2 P := by
    rintro ((k | k) | k)
    · simp only [errVec_def, errLeader_def, optLeaderState_one, propLeaderState_one, sub_self]
      exact memLp_const 0
    · simp only [errVec_def, errOptMean_def, optFollowerState_one, approxZ_one]
      exact (memLp_ensembleMean (fun i ↦ (hx i).1) k).sub (memLp_const (μx k))
    · simp only [errVec_def, errPropMean_def, propFollowerState_one, approxZ_one]
      exact (memLp_ensembleMean (fun i ↦ (hx i).1) k).sub (memLp_const (μx k))
  exact fun t ht ↦ memLp_of_linear_step_Icc (M.tildeA T)
    (fun s hs ω ↦ errVec_succ_eq M hn prim T μx (Finset.mem_Icc.mp hs).1 ω)
    hLp1 (memLp_errNoise_of_Icc prim hNoiseAll) ht

private lemma vecMean_errVec_all {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW) :
    ∀ t ∈ Finset.Icc 1 T, vecMean P (errVec M prim T μx t) = 0 := by
  intro t ht
  have hT : 1 ≤ T := (Finset.mem_Icc.mp ht).1.trans (Finset.mem_Icc.mp ht).2
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, _, _, _⟩
  have hLp1 : ∀ idx, MemLp (fun ω ↦ errVec M prim T μx 1 ω idx) 2 P :=
    memLp_errVec_all M hn prim hNoiseAll 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  have hMean1 : vecMean P (errVec M prim T μx 1) = 0 := by
    have hm := vecMean_ensembleMean hn.ne'
      (fun i k' ↦ ((hx i).1 k').integrable one_le_two) (fun i ↦ (hx i).2.1)
    ext ((k | k) | k)
    · simp [vecMean_apply, errVec_def, errLeader_def]
    · simp only [vecMean_apply, errVec_def, errOptMean_def, optFollowerState_one, approxZ_one,
        Pi.zero_apply]
      dsimp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
      rw [integral_sub ((memLp_ensembleMean (fun i ↦ (hx i).1) k).integrable one_le_two)
        (integrable_const (μx k)), integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hmk : ∫ ω, ensembleMean (fun i ↦ prim.xInit i ω) k ∂P = μx k := by
        simpa [vecMean_apply] using congrFun hm k
      linarith
    · simp only [vecMean_apply, errVec_def, errPropMean_def, propFollowerState_one, approxZ_one,
        Pi.zero_apply]
      dsimp only [Sum.elim_inr, Pi.sub_apply]
      rw [integral_sub ((memLp_ensembleMean (fun i ↦ (hx i).1) k).integrable one_le_two)
        (integrable_const (μx k)), integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hmk : ∫ ω, ensembleMean (fun i ↦ prim.xInit i ω) k ∂P = μx k := by
        simpa [vecMean_apply] using congrFun hm k
      linarith
  exact vecMean_eq_zero_of_linear_step_Icc (M.tildeA T)
    (fun s hs ω ↦ errVec_succ_eq M hn prim T μx (Finset.mem_Icc.mp hs).1 ω)
    hLp1 hMean1 (memLp_errNoise_of_Icc prim hNoiseAll)
    (vecMean_errNoise_of_Icc hn prim hNoiseAll) ht

/-- **Lemma 3 under $D^0_t = 0$**: when the leader
dynamics are decoupled from the follower mean field ($D^0_t = 0$ for $1 \le t \le T - 1$), the
performance discrepancy $\Delta J = J_T(\mathbf{g}^*_\varepsilon) - J_T^*$ equals the quadratic form
$\mathbb{E}\big[\sum_{t=1}^T [e^0_t, e_t, \zeta_t]^\top \tilde{Q}_t [e^0_t, e_t, \zeta_t]\big]$.
-/
theorem teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    (hd0 : ∀ t ∈ Finset.Icc 1 (T - 1), M.d0 t = 0) :
    teamCost P M prim T (proposedStrategy M T n μx) - optimalTeamCost P M prim T =
      ∫ ω, (∑ t ∈ Finset.Icc 1 T,
        errVec M prim T μx t ω ⬝ᵥ (M.tildeQ T t *ᵥ errVec M prim T μx t ω)) ∂P := by
  have hNoiseAll := hNoise
  have hOptEq : optimalTeamCost P M prim T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, stageCost M t
        (optLeaderState M prim T t ω) (fun i ↦ optFollowerState M prim T t i ω)
        (optLeaderControl M prim T t ω) (fun i ↦ optFollowerControl M prim T t i ω) ∂P := by
    rw [optimalTeamCost_def, processTeamCost_def]
    congr 1; funext ω; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← optLeaderState_eq_leaderRollout]
    congr 1; funext i; exact (optFollowerState_eq_followerRollout M prim T t i ω).symm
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
  have hLpOpt := fun (t : ℕ) (ht : t ∈ Finset.Icc 1 T) ↦ memLp_opt_all M prim hNoiseAll ht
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
    rcases memLp_proposed_all M prim hNoiseAll ht with ⟨hL, hF, _, hU0, hU⟩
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
    rcases hLpOpt t ht with ⟨hL, hF, hV0, hV⟩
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
    rcases hLpOpt t ht with ⟨_, hF, _, hV⟩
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
  rw [hIntSplitProp, hIntSplitOpt, add_sub_add_right_eq_sub, ← integral_sub hIntAggProp hIntAggOpt]
  have hLpErr := memLp_errVec_all M hn prim hNoiseAll
  have hMeanErr := vecMean_errVec_all M hn prim hNoiseAll
  simp_rw [← Finset.sum_sub_distrib]
  have hIntDiff : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦
      ((Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
      (Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
          (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)))) -
      ((Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
      (Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
          (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))))) P := by
    intro t ht
    rcases memLp_proposed_all M prim hNoiseAll ht with ⟨hL, hF, _, hU0, hU⟩
    rcases hLpOpt t ht with ⟨hLs, hFs, hV0, hV⟩
    refine ((integrable_dotProduct_mulVec (M.barQ t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.barR t) ?_ ?_)).sub
      ((integrable_dotProduct_mulVec (M.barQ t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.barR t) ?_ ?_))
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (j | j); exacts [hU0 j, memLp_ensembleMean hU j]
    · rintro (j | j); exacts [hU0 j, memLp_ensembleMean hU j]
    · rintro (k | k); exacts [hLs k, memLp_ensembleMean hFs k]
    · rintro (k | k); exacts [hLs k, memLp_ensembleMean hFs k]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
  rw [integral_finsetSum (Finset.Icc 1 T) hIntDiff,
    integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
      integrable_dotProduct_mulVec (M.tildeQ T t) (hLpErr t ht) (hLpErr t ht)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hSymm := hPos.1 t ht
    let yz : Ω → dx ⊕ dx → ℝ := fun ω ↦
      Sum.elim (propLeaderState M prim T μx t ω) (approxZ M prim T μx t ω)
    have hLpyz : ∀ k, MemLp (fun ω ↦ yz ω k) 2 P := by
      rcases memLp_proposed_all M prim hNoiseAll ht with ⟨hL, _, hz, _, _⟩
      rintro (k | k); exacts [hL k, hz k]
    rcases propLeader_approxZ_factors_leaderIdx_of_d0_eq_zero M prim μx hd0 ht with
      ⟨f0, fz, hf0, hfz, hEq0, hEqz⟩
    rcases errVec_factors_followerIdx M hn prim T μx ht with ⟨fe, hfe, hEqe⟩
    have hyzF : yz = (fun v ↦ Sum.elim (f0 v) (fz v)) ∘ restrictPrim prim T (leaderIdx T n) := by
      funext ω; simp [yz, hEq0, hEqz]
    have hInd := indepFun_restrictPrim hIndep hNoiseAll
      (disjoint_leaderIdx_followerIdx T n).symm
    have hUncorr : IsVecUncorrelated P yz (errVec M prim T μx t) := by
      rw [hyzF, hEqe]
      exact (hInd.symm.comp (measurable_sumElim_vec hf0 hfz) hfe).isVecUncorrelated
        (fun k ↦ by rw [← hyzF]; exact hLpyz k)
        (fun idx ↦ by rw [← hEqe]; exact hLpErr t ht idx)
    let Kcross : Matrix ((dx ⊕ dx) ⊕ dx) (dx ⊕ dx) ℝ :=
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl r', c' =>
            (-2 : ℝ) * (M.barQ t + (M.barL T t)ᵀ * M.barR t * M.barL T t) r' c'
        | Sum.inr i, c' =>
            2 * M.barQ t (Sum.inr i) c' +
              2 * ((M.breveL T t)ᵀ * M.r t *
                Matrix.of fun (r' : du) (c'' : dx ⊕ dx) ↦ M.barL T t (Sum.inr r') c'') i c'
    have hCrossZero : ∫ ω, errVec M prim T μx t ω ⬝ᵥ (Kcross *ᵥ yz ω) ∂P = 0 := by
      have hSwap : ∀ ω, errVec M prim T μx t ω ⬝ᵥ (Kcross *ᵥ yz ω) =
          yz ω ⬝ᵥ (Kcrossᵀ *ᵥ errVec M prim T μx t ω) := fun ω ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, dotProduct_comm,
          Matrix.transpose_transpose]
      simp_rw [hSwap]
      exact integral_dotProduct_mulVec_eq_zero_of_isVecUncorrelated Kcrossᵀ hLpyz (hLpErr t ht)
        hUncorr (hMeanErr t ht)
    have hPt : ∀ ω,
        ((Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
        (Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
            (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)))) -
        ((Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) =
        errVec M prim T μx t ω ⬝ᵥ (M.tildeQ T t *ᵥ errVec M prim T μx t ω) +
          errVec M prim T μx t ω ⬝ᵥ (Kcross *ᵥ yz ω) := by
      intro ω
      have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hxMean : ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω) =
          errPropMean M prim T μx t ω + approxZ M prim T μx t ω := by
        rw [errPropMean_def]; abel
      have hs0 : optLeaderState M prim T t ω =
          errLeader M prim T μx t ω + propLeaderState M prim T μx t ω := by
        rw [errLeader_def]; abel
      have hsMean : ensembleMean (fun i ↦ optFollowerState M prim T t i ω) =
          errOptMean M prim T μx t ω + approxZ M prim T μx t ω := by
        rw [errOptMean_def]; abel
      have huMean : ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω) =
          M.breveL T t *ᵥ errPropMean M prim T μx t ω +
            (M.barL21 T t *ᵥ propLeaderState M prim T μx t ω +
              M.barL22 T t *ᵥ approxZ M prim T μx t ω) := by
        ext r
        simp only [ensembleMean_apply, propFollowerControl_apply M prim T μx ht1, Pi.add_apply,
          Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, errPropMean_def, Matrix.mulVec_sub]
        rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
          ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul]
        have hsum :
            (n : ℝ)⁻¹ * ∑ i : Fin n, (M.breveL T t *ᵥ propFollowerState M prim T μx t i ω) r =
            (M.breveL T t *ᵥ ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω)) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply]; ring
      have hvMean : ensembleMean (fun i ↦ optFollowerControl M prim T t i ω) =
          M.barL21 T t *ᵥ optLeaderState M prim T t ω +
            M.barL22 T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω) := by
        ext r
        simp only [ensembleMean_apply, optFollowerControl_def, Pi.add_apply,
          Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
          ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul, Matrix.sub_mulVec]
        have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (M.breveL T t *ᵥ optFollowerState M prim T t i ω) r =
            (M.breveL T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω)) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, Pi.sub_apply]; ring
      let w0 : dx → ℝ := propLeaderState M prim T μx t ω
      let wz : dx → ℝ := approxZ M prim T μx t ω
      let e0 : dx → ℝ := errLeader M prim T μx t ω
      let ee : dx → ℝ := errOptMean M prim T μx t ω
      let ez : dx → ℝ := errPropMean M prim T μx t ω
      let y : dx ⊕ dx → ℝ := Sum.elim w0 wz
      let dx' : dx ⊕ dx → ℝ := Sum.elim 0 ez
      let ds' : dx ⊕ dx → ℝ := Sum.elim e0 ee
      let du' : du ⊕ du → ℝ := Sum.elim 0 (M.breveL T t *ᵥ ez)
      have hV1 : Sum.elim w0 (ez + wz) = y + dx' := by ext (i | i) <;> simp [y, dx', add_comm]
      have hV2 : Sum.elim (M.barL11 T t *ᵥ w0 + M.barL12 T t *ᵥ wz)
          (M.breveL T t *ᵥ ez + (M.barL21 T t *ᵥ w0 + M.barL22 T t *ᵥ wz)) =
          M.barL T t *ᵥ y + du' := by
        ext (j | j) <;> simp [y, du', M.barL_eq_fromBlocks, Matrix.fromBlocks_mulVec, add_comm]
      have hV3 : Sum.elim (e0 + w0) (ee + wz) = y + ds' := by
        ext (i | i) <;> simp [y, ds', add_comm]
      have hV4 : Sum.elim (M.barL11 T t *ᵥ (e0 + w0) + M.barL12 T t *ᵥ (ee + wz))
          (M.barL21 T t *ᵥ (e0 + w0) + M.barL22 T t *ᵥ (ee + wz)) =
          M.barL T t *ᵥ y + M.barL T t *ᵥ ds' := by
        rw [← Matrix.mulVec_add, ← hV3]
        ext (j | j) <;> simp [M.barL_eq_fromBlocks, Matrix.fromBlocks_mulVec]
      have hQuad :
          (Sum.elim w0 (ez + wz) ⬝ᵥ (M.barQ t *ᵥ Sum.elim w0 (ez + wz)) +
            Sum.elim (M.barL11 T t *ᵥ w0 + M.barL12 T t *ᵥ wz)
              (M.breveL T t *ᵥ ez + (M.barL21 T t *ᵥ w0 + M.barL22 T t *ᵥ wz)) ⬝ᵥ
              (M.barR t *ᵥ Sum.elim (M.barL11 T t *ᵥ w0 + M.barL12 T t *ᵥ wz)
                (M.breveL T t *ᵥ ez + (M.barL21 T t *ᵥ w0 + M.barL22 T t *ᵥ wz)))) -
          (Sum.elim (e0 + w0) (ee + wz) ⬝ᵥ (M.barQ t *ᵥ Sum.elim (e0 + w0) (ee + wz)) +
            Sum.elim (M.barL11 T t *ᵥ (e0 + w0) + M.barL12 T t *ᵥ (ee + wz))
              (M.barL21 T t *ᵥ (e0 + w0) + M.barL22 T t *ᵥ (ee + wz)) ⬝ᵥ
              (M.barR t *ᵥ Sum.elim (M.barL11 T t *ᵥ (e0 + w0) + M.barL12 T t *ᵥ (ee + wz))
                (M.barL21 T t *ᵥ (e0 + w0) + M.barL22 T t *ᵥ (ee + wz)))) =
          Sum.elim (Sum.elim e0 ee) ez ⬝ᵥ
            (M.tildeQ T t *ᵥ Sum.elim (Sum.elim e0 ee) ez) +
          Sum.elim (Sum.elim e0 ee) ez ⬝ᵥ (Kcross *ᵥ Sum.elim w0 wz) := by
        rw [hV1, hV2, hV3, hV4,
          Matrix.IsSymm.add_dotProduct_mulVec_add (M.isSymm_barQ hPos.1 ht) y dx',
          Matrix.IsSymm.add_dotProduct_mulVec_add (M.isSymm_barR hPos.1 ht) (M.barL T t *ᵥ y) du',
          Matrix.IsSymm.add_dotProduct_mulVec_add (M.isSymm_barQ hPos.1 ht) y ds',
          Matrix.IsSymm.add_dotProduct_mulVec_add (M.isSymm_barR hPos.1 ht)
            (M.barL T t *ᵥ y) (M.barL T t *ᵥ ds')]
        have hTilde : Sum.elim ds' ez ⬝ᵥ (M.tildeQ T t *ᵥ Sum.elim ds' ez) =
            (dx' ⬝ᵥ (M.barQ t *ᵥ dx') + du' ⬝ᵥ (M.barR t *ᵥ du')) -
              (ds' ⬝ᵥ (M.barQ t *ᵥ ds') +
                (M.barL T t *ᵥ ds') ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ ds'))) := by
          have hQ1 : ds' ⬝ᵥ (((M.barL T t)ᵀ * M.barR t * M.barL T t) *ᵥ ds') =
              (M.barL T t *ᵥ ds') ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ ds')) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
          have hQ2 : ez ⬝ᵥ (((M.breveL T t)ᵀ * M.r t * M.breveL T t) *ᵥ ez) =
              (M.breveL T t *ᵥ ez) ⬝ᵥ (M.r t *ᵥ (M.breveL T t *ᵥ ez)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
          rw [LeaderFollowerModel.tildeQ_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
            Matrix.zero_mulVec, add_zero, zero_add, Matrix.dotProduct_block,
            Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
            Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg,
            Matrix.add_mulVec, dotProduct_add, hQ1, hQ2]
          have hBlockX : dx' ⬝ᵥ (M.barQ t *ᵥ dx') = ez ⬝ᵥ ((M.q t + M.p t + M.f t) *ᵥ ez) := by
            simp [dx', LeaderFollowerModel.barQ_def, Matrix.fromBlocks_mulVec,
              Matrix.dotProduct_block]
          have hBlockU : du' ⬝ᵥ (M.barR t *ᵥ du') =
              (M.breveL T t *ᵥ ez) ⬝ᵥ (M.r t *ᵥ (M.breveL T t *ᵥ ez)) := by
            simp [du', LeaderFollowerModel.barR_def, Matrix.fromBlocks_mulVec,
              Matrix.dotProduct_block]
          rw [hBlockX, hBlockU, Matrix.add_mulVec, dotProduct_add]
          ring
        have hCross : Sum.elim ds' ez ⬝ᵥ (Kcross *ᵥ y) =
            2 * (dx' ⬝ᵥ (M.barQ t *ᵥ y)) + 2 * (du' ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y))) -
              (2 * (ds' ⬝ᵥ (M.barQ t *ᵥ y)) +
                2 * ((M.barL T t *ᵥ ds') ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y)))) := by
          have h1 : ds' ⬝ᵥ ((-2 : ℝ) • ((M.barQ t + (M.barL T t)ᵀ * M.barR t * M.barL T t) *ᵥ y)) =
              -(2 * (ds' ⬝ᵥ (M.barQ t *ᵥ y)) +
                2 * ((M.barL T t *ᵥ ds') ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y)))) := by
            rw [dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add,
              ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            ring
          have h2 : ez ⬝ᵥ ((Matrix.of fun (i : dx) (c' : dx ⊕ dx) ↦
              2 * M.barQ t (Sum.inr i) c' + 2 * ((M.breveL T t)ᵀ * M.r t *
                Matrix.of fun (r' : du) (c'' : dx ⊕ dx) ↦ M.barL T t (Sum.inr r') c'') i c') *ᵥ y) =
              2 * (dx' ⬝ᵥ (M.barQ t *ᵥ y)) + 2 * (du' ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y))) := by
            rw [LeaderFollowerModel.barR_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
              Matrix.zero_mulVec, add_zero, zero_add]
            simp only [dx', du']
            rw [Matrix.dotProduct_block, Matrix.dotProduct_block, Sum.elim_comp_inl,
              Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_dotProduct,
              zero_dotProduct, zero_add, zero_add]
            simp only [Function.comp_apply, Sum.elim_inr, dotProduct, Matrix.mulVec,
              Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_add]
            refine congrArg₂ (· + ·) ?_ ?_
            · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
            · have hA :
                  (∑ i : dx, ∑ c' : dx ⊕ dx, ∑ x1 : du, ∑ x2 : du,
                    ez i * (2 * (M.breveL T t x2 i * M.r t x2 x1 *
                      M.barL T t (Sum.inr x1) c') * y c')) =
                  ∑ c' : dx ⊕ dx, ∑ x1 : du, ∑ x2 : du, ∑ i : dx,
                    ez i * (2 * (M.breveL T t x2 i * M.r t x2 x1 *
                      M.barL T t (Sum.inr x1) c') * y c') := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c' _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x1 _ ↦ ?_
                rw [Finset.sum_comm]
              have hB :
                  (∑ c' : dx ⊕ dx, ∑ x1 : du, ∑ x2 : du, ∑ i : dx,
                    ez i * (2 * (M.breveL T t x2 i * M.r t x2 x1 *
                      M.barL T t (Sum.inr x1) c') * y c')) =
                  ∑ x1 : du, ∑ x2 : du, ∑ c' : dx ⊕ dx, ∑ i : dx,
                    ez i * (2 * (M.breveL T t x2 i * M.r t x2 x1 *
                      M.barL T t (Sum.inr x1) c') * y c') := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x1 _ ↦ ?_
                rw [Finset.sum_comm]
              rw [hA, hB, Finset.sum_comm]
              exact Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
                Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          have hSplit : Sum.elim ds' ez ⬝ᵥ (Kcross *ᵥ y) =
              ds' ⬝ᵥ ((-2 : ℝ) • ((M.barQ t + (M.barL T t)ᵀ * M.barR t * M.barL T t) *ᵥ y)) +
              ez ⬝ᵥ ((Matrix.of fun (i : dx) (c' : dx ⊕ dx) ↦
                2 * M.barQ t (Sum.inr i) c' + 2 * ((M.breveL T t)ᵀ * M.r t *
                  Matrix.of fun (r' : du) (c'' : dx ⊕ dx) ↦
                    M.barL T t (Sum.inr r') c'') i c') *ᵥ y) := by
            rw [Matrix.dotProduct_block]
            simp only [Kcross, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
              dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum, mul_assoc]
          rw [hSplit, h1, h2]; ring
        change _ = Sum.elim ds' ez ⬝ᵥ (M.tildeQ T t *ᵥ Sum.elim ds' ez) +
          Sum.elim ds' ez ⬝ᵥ (Kcross *ᵥ y)
        have hS1 : y ⬝ᵥ (M.barQ t *ᵥ dx') = dx' ⬝ᵥ (M.barQ t *ᵥ y) :=
          Matrix.IsSymm.dotProduct_mulVec_comm (M.isSymm_barQ hPos.1 ht)
        have hS2 : y ⬝ᵥ (M.barQ t *ᵥ ds') = ds' ⬝ᵥ (M.barQ t *ᵥ y) :=
          Matrix.IsSymm.dotProduct_mulVec_comm (M.isSymm_barQ hPos.1 ht)
        have hS3 : (M.barL T t *ᵥ y) ⬝ᵥ (M.barR t *ᵥ du') =
            du' ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y)) :=
          Matrix.IsSymm.dotProduct_mulVec_comm (M.isSymm_barR hPos.1 ht)
        have hS4 : (M.barL T t *ᵥ y) ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ ds')) =
            (M.barL T t *ᵥ ds') ⬝ᵥ (M.barR t *ᵥ (M.barL T t *ᵥ y)) :=
          Matrix.IsSymm.dotProduct_mulVec_comm (M.isSymm_barR hPos.1 ht)
        rw [hTilde, hCross, hS1, hS2, hS3, hS4]
        ring
      have hLHS :
          ((Sum.elim (propLeaderState M prim T μx t ω)
              (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) ⬝ᵥ
            (M.barQ t *ᵥ Sum.elim (propLeaderState M prim T μx t ω)
              (ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω))) +
          (Sum.elim (propLeaderControl M prim T μx t ω)
              (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω))) ⬝ᵥ
            (M.barR t *ᵥ Sum.elim (propLeaderControl M prim T μx t ω)
              (ensembleMean (fun i ↦ propFollowerControl M prim T μx t i ω)))) -
          ((Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
            (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
          (Sum.elim (optLeaderControl M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
            (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) =
          (Sum.elim w0 (ez + wz) ⬝ᵥ (M.barQ t *ᵥ Sum.elim w0 (ez + wz)) +
            Sum.elim (M.barL11 T t *ᵥ w0 + M.barL12 T t *ᵥ wz)
              (M.breveL T t *ᵥ ez + (M.barL21 T t *ᵥ w0 + M.barL22 T t *ᵥ wz)) ⬝ᵥ
              (M.barR t *ᵥ Sum.elim (M.barL11 T t *ᵥ w0 + M.barL12 T t *ᵥ wz)
                (M.breveL T t *ᵥ ez + (M.barL21 T t *ᵥ w0 + M.barL22 T t *ᵥ wz)))) -
          (Sum.elim (e0 + w0) (ee + wz) ⬝ᵥ (M.barQ t *ᵥ Sum.elim (e0 + w0) (ee + wz)) +
            Sum.elim (M.barL11 T t *ᵥ (e0 + w0) + M.barL12 T t *ᵥ (ee + wz))
              (M.barL21 T t *ᵥ (e0 + w0) + M.barL22 T t *ᵥ (ee + wz)) ⬝ᵥ
              (M.barR t *ᵥ Sum.elim (M.barL11 T t *ᵥ (e0 + w0) + M.barL12 T t *ᵥ (ee + wz))
                (M.barL21 T t *ᵥ (e0 + w0) + M.barL22 T t *ᵥ (ee + wz)))) := by
        rw [propLeaderControl_apply M prim T μx ht1 ω, optLeaderControl_def, huMean, hvMean,
          hxMean, hs0, hsMean]
      rw [hLHS, hQuad]
      rfl
    have hInt1 : Integrable (fun ω ↦
        errVec M prim T μx t ω ⬝ᵥ (M.tildeQ T t *ᵥ errVec M prim T μx t ω)) P :=
      integrable_dotProduct_mulVec (M.tildeQ T t) (hLpErr t ht) (hLpErr t ht)
    have hInt2 : Integrable (fun ω ↦
        errVec M prim T μx t ω ⬝ᵥ (Kcross *ᵥ yz ω)) P :=
      integrable_dotProduct_mulVec Kcross (hLpErr t ht) hLpyz
    simp_rw [hPt]
    rw [integral_add hInt1 hInt2, hCrossZero, add_zero]

/-- **Theorem 1 under $D^0_t = 0$**: for every
$n > 0$ and $T \ge 1$, when $D^0_t = 0$ for $1 \le t \le T - 1$,
$$J_T(\mathbf{g}^*_\varepsilon) - J_T^* = \frac{1}{n}\Big(
\mathrm{tr}(\Sigma^{(0)}_x \tilde{M}_1) +
\sum_{t=1}^{T-1}\mathrm{tr}(\Sigma^{(0)}_w \tilde{M}_{t+1})\Big),$$
where $\tilde{M}_t$ solves the discrete-time Lyapunov recursion
$\tilde{M}_t = \tilde{A}_t^\top \tilde{M}_{t+1} \tilde{A}_t + \tilde{Q}_t$ with
$\tilde{M}_T = \tilde{Q}_T$. -/
theorem teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    (hd0 : ∀ t ∈ Finset.Icc 1 (T - 1), M.d0 t = 0) :
    teamCost P M prim T (proposedStrategy M T n μx) - optimalTeamCost P M prim T =
      (n : ℝ)⁻¹ * ((stackedErrorInitCov SigmaX * M.tildeM T 1).trace +
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (stackedErrorNoiseCov SigmaW * M.tildeM T (t + 1)).trace) := by
  rw [teamCost_sub_optimalTeamCost_eq_tildeQ_of_d0_eq_zero M hn prim hPos hIndep hNoise hd0]
  have hLyap : lyapunovBackwardTV (M.tildeA T) (M.tildeQ T) T = M.tildeM T := by
    funext t
    suffices h : ∀ d s, T - s = d →
        lyapunovBackwardTV (M.tildeA T) (M.tildeQ T) T s = M.tildeM T s from
      h (T - t) t rfl
    intro d; induction d with
    | zero =>
      intro s hs
      have hge : T ≤ s := Nat.sub_eq_zero_iff_le.mp hs
      rw [lyapunovBackwardTV_of_ge (M.tildeA T) (M.tildeQ T) hge, LeaderFollowerModel.tildeM_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hge)]
    | succ d ih =>
      intro s hs
      have hlt : s < T := by omega
      rw [lyapunovBackwardTV_of_lt (M.tildeA T) (M.tildeQ T) hlt,
        LeaderFollowerModel.tildeM_of_lt M hlt, ih (s + 1) (by omega)]
  have hSymmTildeQ : ∀ t ∈ Finset.Icc 1 T, (M.tildeQ T t).IsSymm := by
    intro t ht
    have hSymm := hPos.1 t ht
    rw [LeaderFollowerModel.tildeQ_def]
    refine Matrix.IsSymm.fromBlocks
      ((M.isSymm_barQ hPos.1 ht).neg.sub ?_) Matrix.transpose_zero
      (((hSymm.2.2.2.1.add hSymm.2.2.2.2.1).add hSymm.2.1).add ?_)
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (M.isSymm_barR hPos.1 ht).eq, Matrix.mul_assoc]
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hSymm.2.2.2.2.2.1.eq, Matrix.mul_assoc]
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, hw, _, _⟩
  have hLpErr := memLp_errVec_all M hn prim hNoiseAll
  have hMeanErr := vecMean_errVec_all M hn prim hNoiseAll
  have hLp1 : ∀ idx, MemLp (fun ω ↦ errVec M prim T μx 1 ω idx) 2 P :=
    hLpErr 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  have hMean1 : vecMean P (errVec M prim T μx 1) = 0 :=
    hMeanErr 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  have hLpNu := memLp_errNoise_of_Icc prim hNoiseAll
  have hMeanNu := vecMean_errNoise_of_Icc hn prim hNoiseAll
  have hUncorr : ∀ t ∈ Finset.Icc 1 (T - 1),
      IsVecUncorrelated P (errVec M prim T μx t) (errNoise prim t) := by
    intro t ht
    have htIcc : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
    rcases stepNoise_factors_stepIdx prim ht with ⟨_, fw, _, hfw, _, hEqw⟩
    have hEqw' : ∀ ω, (fun i ↦ prim.w t i ω) =
        fw (restrictPrim prim T (stepIdx T n t) ω) := fun ω ↦ congrFun hEqw ω
    have hPast : ∀ s : ℕ, 1 ≤ s → s ≤ t →
        ∃ fes : (pastIdx T n t → dx → ℝ) → (dx ⊕ dx) ⊕ dx → ℝ,
          Measurable fes ∧ errVec M prim T μx s = fes ∘ restrictPrim prim T (pastIdx T n t) := by
      intro s
      induction s with
      | zero => intro h0; omega
      | succ k ih =>
        intro hk1 hkt
        rcases eq_or_ne k 0 with rfl | hk0
        · have hi : ∀ i : Fin n, (Sum.inl (some i) : PrimIdx T n) ∈ pastIdx T n t :=
            fun _ ↦ by simp
          let fInit : (pastIdx T n t → dx → ℝ) → dx → ℝ := fun v ↦
            ensembleMean (fun i ↦ v ⟨Sum.inl (some i), hi i⟩) - μx
          have hfInit : Measurable fInit :=
            (measurable_ensembleMean.comp
              (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)).sub measurable_const
          refine ⟨fun v ↦ Sum.elim (Sum.elim (0 : dx → ℝ) (fInit v)) (fInit v),
            measurable_sumElim_vec (measurable_sumElim_vec measurable_const hfInit) hfInit,
            funext fun ω ↦ ?_⟩
          simp [errVec_def, errLeader_def, errOptMean_def, errPropMean_def, fInit]
        · have hk1' : 1 ≤ k := by omega
          have hkLt : k < t := by omega
          rcases ih hk1' (by omega) with ⟨fek, hfek, hEqk⟩
          have hwMem : ∀ i : Fin n,
              (Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩, some i) :
                PrimIdx T n) ∈ pastIdx T n t := fun _ ↦ by simp [Nat.sub_add_cancel hk1', hkLt]
          let fwMean : (pastIdx T n t → dx → ℝ) → dx → ℝ := fun v ↦
            ensembleMean (fun i ↦ v ⟨Sum.inr (⟨k - 1, by have := (Finset.mem_Icc.mp ht).2; omega⟩,
              some i), hwMem i⟩)
          have hfwMean : Measurable fwMean :=
            measurable_ensembleMean.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
          let fNoise : (pastIdx T n t → dx → ℝ) → (dx ⊕ dx) ⊕ dx → ℝ := fun v ↦
            Sum.elim (Sum.elim (0 : dx → ℝ) (fwMean v)) (fwMean v)
          have hfNoise : Measurable fNoise :=
            measurable_sumElim_vec (measurable_sumElim_vec measurable_const hfwMean) hfwMean
          refine ⟨fun v ↦ M.tildeA T k *ᵥ fek v + fNoise v,
            ((measurable_mulVec (M.tildeA T k)).comp hfek).add hfNoise, funext fun ω ↦ ?_⟩
          rw [errVec_succ_eq M hn prim T μx hk1' ω]
          have hw : ensembleMean (fun i ↦ prim.w k i ω) =
              fwMean (restrictPrim prim T (pastIdx T n t) ω) := by
            simp [fwMean, Nat.sub_add_cancel hk1']
          simp only [Function.comp_apply, hEqk, errNoise_def, fNoise, hw]
    rcases hPast t (Finset.mem_Icc.mp ht).1 le_rfl with ⟨fet, hfet, hEqt⟩
    have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
    have hNoiseF : errNoise prim t =
        (fun v ↦ Sum.elim (Sum.elim (0 : dx → ℝ) (ensembleMean (fw v))) (ensembleMean (fw v))) ∘
          restrictPrim prim T (stepIdx T n t) := by
      funext ω; simp [errNoise_def, hEqw']
    have hNoiseM : Measurable fun v ↦
        Sum.elim (Sum.elim (0 : dx → ℝ) (ensembleMean (fw v))) (ensembleMean (fw v)) :=
      measurable_sumElim_vec
        (measurable_sumElim_vec measurable_const (measurable_ensembleMean.comp hfw))
        (measurable_ensembleMean.comp hfw)
    rw [hEqt, hNoiseF]
    exact (hInd.comp hfet hNoiseM).isVecUncorrelated
      (fun idx ↦ by rw [← hEqt]; exact hLpErr t htIcc idx)
      (fun idx ↦ by rw [← hNoiseF]; exact hLpNu t ht idx)
  have hTrace := stochastic_lyapunov_trace hT (M.tildeA T) (M.tildeQ T) hSymmTildeQ
    (fun t ht ω ↦ errVec_succ_eq M hn prim T μx (Finset.mem_Icc.mp ht).1 ω)
    hLp1 hMean1 hLpNu hMeanNu hUncorr
  rw [hLyap] at hTrace
  have hIndepAll := (isPrimitiveIndep_iff _ _ _).mp hIndep
  have hCovX1 : vecCov P (errVec M prim T μx 1) = (n : ℝ)⁻¹ • stackedErrorInitCov SigmaX := by
    have hMeanCov : vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω) - μx) =
        (n : ℝ)⁻¹ • SigmaX := by
      have hSub : vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω) - μx) =
          vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.xInit i ω)) := by
        ext i j
        simp only [vecCov_apply, Pi.sub_apply]
        have hIntI : Integrable (fun ω ↦ ensembleMean (fun m ↦ prim.xInit m ω) i) P :=
          (memLp_ensembleMean (fun m ↦ (hx m).1) i).integrable one_le_two
        have hIntJ : Integrable (fun ω ↦ ensembleMean (fun m ↦ prim.xInit m ω) j) P :=
          (memLp_ensembleMean (fun m ↦ (hx m).1) j).integrable one_le_two
        rw [covariance_sub_const_left hIntI, covariance_sub_const_right hIntJ]
      rw [hSub]
      exact vecCov_ensembleMean_of_indep hn (fun i ↦ (hx i).1) (fun i ↦ (hx i).2.2)
        fun i j hij ↦ by
          have h := hIndepAll.indepFun
            (show (Sum.inl (some i) : PrimIdx T n) ≠ Sum.inl (some j) from
              fun h' ↦ hij (Option.some.inj (Sum.inl.inj h')))
          simpa using h
    have hEntryX : ∀ r c : dx,
        covariance (fun ω ↦ ((ensembleMean fun i ↦ prim.xInit i ω) - μx) r)
          (fun ω ↦ ((ensembleMean fun i ↦ prim.xInit i ω) - μx) c) P =
          (n : ℝ)⁻¹ * SigmaX r c := by
      intro r c
      have h := congrFun₂ hMeanCov r c
      simp only [vecCov_apply, Matrix.smul_apply, smul_eq_mul] at h
      exact h
    ext ((r | r) | r) ((c | c) | c) <;>
      simp only [vecCov_apply, stackedErrorInitCov_apply, Matrix.smul_apply, smul_eq_mul,
        errVec_def, errLeader_def, errOptMean_def, errPropMean_def,
        Sum.elim_inl, Sum.elim_inr, optLeaderState_one, propLeaderState_one,
        optFollowerState_one, propFollowerState_one, approxZ_one, sub_self, Pi.zero_apply,
        covariance_const_left, covariance_const_right, hEntryX, mul_zero]
  have hCovWt : ∀ t ∈ Finset.Icc 1 (T - 1),
      vecCov P (errNoise prim t) = (n : ℝ)⁻¹ • stackedErrorNoiseCov SigmaW := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t - 1 < T := by have := (Finset.mem_Icc.mp ht).2; omega
    have htIcc : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
    have hMeanCov : vecCov P (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω)) = (n : ℝ)⁻¹ • SigmaW :=
      vecCov_ensembleMean_of_indep hn (fun i ↦ (hw t htIcc i).1) (fun i ↦ (hw t htIcc i).2.2)
        fun i j hij ↦ by
          have h := hIndepAll.indepFun
            (show (Sum.inr (⟨t - 1, htT⟩, some i) : PrimIdx T n) ≠
                Sum.inr (⟨t - 1, htT⟩, some j) from
              fun h' ↦ hij (Option.some.inj (Prod.mk.inj (Sum.inr.inj h')).2))
          simpa [PrimitiveVars.family_inr_some, Nat.sub_add_cancel ht1] using h
    have hEntry : ∀ r c : dx,
        covariance (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω) r)
          (fun ω ↦ ensembleMean (fun i ↦ prim.w t i ω) c) P = (n : ℝ)⁻¹ * SigmaW r c := by
      intro r c
      have h := congrFun₂ hMeanCov r c
      simp only [vecCov_apply, Matrix.smul_apply, smul_eq_mul] at h
      exact h
    ext ((r | r) | r) ((c | c) | c) <;>
      simp only [vecCov_apply, stackedErrorNoiseCov_apply, Matrix.smul_apply, smul_eq_mul,
        errNoise_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        covariance_const_left, covariance_const_right, hEntry, mul_zero]
  rw [hTrace, hCovX1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hSum : ∑ t ∈ Finset.Icc 1 (T - 1),
      (vecCov P (errNoise prim t) * M.tildeM T (t + 1)).trace =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
        (stackedErrorNoiseCov SigmaW * M.tildeM T (t + 1)).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hCovWt t ht, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hSum, ← mul_add]

end DecoupledErrorCostAndTrace

end Papers.arxiv_2012_00260
