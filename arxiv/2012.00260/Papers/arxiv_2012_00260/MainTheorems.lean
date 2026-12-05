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

public import Papers.arxiv_2012_00260.DecoupledErrorCost

/-!
# Global Optimality and $O(1/n)$ Near-Optimality of the Proposed Strategy

Formalization of global optimality of the centralized LQR reference cost $J_T^*$ and Theorem 2
(`\label{theorem2}`, $O(1/n)$ near-optimality) of Section III of Baharloo,
Arabneydi, and Aghdam, *Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
Linear Quadratic Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **Global optimality of the centralized LQR reference cost**:
  `Papers.arxiv_2012_00260.optimalTeamCost_le_teamCost` proves $J_T^* \le J_T(\mathbf{g})$ for
  every admissible decentralized strategy $\mathbf{g}$ by combining the aggregate LQR
  completion-of-squares gap with $n$ decoupled follower-deviation LQR completions of squares.
- **Population-independent $O(1/n)$ discrepancy constants**:
  `Papers.arxiv_2012_00260.generalDiscrepancyCoeff`,
  `Papers.arxiv_2012_00260.decoupledDiscrepancyCoeff`.
- **Theorem 2 (`\label{theorem2}`, $O(1/n)$ near-optimality)**:
  `Papers.arxiv_2012_00260.proposedStrategy_isEpsOptimalStrategyFamily` (general $D^0_t$) and
  `Papers.arxiv_2012_00260.proposedStrategy_isEpsOptimalStrategyFamily_of_d0_eq_zero` (decoupled
  $D^0_t = 0$).

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III:
  - `\label{theorem2}` (lines 647–661):
    `optimalTeamCost_le_teamCost`, `proposedStrategy_isEpsOptimalStrategyFamily`, and
    `proposedStrategy_isEpsOptimalStrategyFamily_of_d0_eq_zero`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

section GlobalOptimalityAndNearOptimality

variable {Ω dx du : Type*} [MeasurableSpace Ω] [Fintype dx] [Fintype du] [DecidableEq du]

/-- **Global optimality of the centralized LQR reference cost**: for every $n > 0$, $T \ge 1$, and
every admissible decentralized strategy $\mathbf{g}$, $J_T^* \le J_T(\mathbf{g})$. -/
theorem optimalTeamCost_le_teamCost {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n) (prim : PrimitiveVars Ω dx n)
    {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (hIndep : IsPrimitiveIndep P prim T)
    (hNoise : SatisfiesNoiseAssump P prim T μx SigmaX SigmaW)
    (g : DecentralizedStrategy dx du n) (hg : IsAdmissibleStrategy P M prim T g) :
    optimalTeamCost P M prim T ≤ teamCost P M prim T g := by
  have hNoiseAll := hNoise
  rcases hNoise with ⟨_, hx, _, hw, hx0, hw0⟩
  have hOptEq : optimalTeamCost P M prim T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, stageCost M t
        (optLeaderState M prim T t ω) (fun i ↦ optFollowerState M prim T t i ω)
        (optLeaderControl M prim T t ω) (fun i ↦ optFollowerControl M prim T t i ω) ∂P := by
    rw [optimalTeamCost_def, processTeamCost_def]
    congr 1; funext ω; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← optLeaderState_eq_leaderRollout]
    congr 1; funext i; exact (optFollowerState_eq_followerRollout M prim T t i ω).symm
  let breveXG : ℕ → Fin n → Ω → dx → ℝ := fun t i ω ↦
    closedLoopFollowerState M prim g t i ω -
      ensembleMean (fun j ↦ closedLoopFollowerState M prim g t j ω)
  let breveUG : ℕ → Fin n → Ω → du → ℝ := fun t i ω ↦
    closedLoopFollowerControl M prim g t i ω -
      ensembleMean (fun j ↦ closedLoopFollowerControl M prim g t j ω)
  have hGSplit : ∀ ω, (∑ t ∈ Finset.Icc 1 T, stageCost M t
      (closedLoopLeaderState M prim g t ω) (fun i ↦ closedLoopFollowerState M prim g t i ω)
      (closedLoopLeaderControl M prim g t ω)
      (fun i ↦ closedLoopFollowerControl M prim g t i ω)) =
      ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
        (Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
            breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω))) := fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ stageCost_eq_bar_add_breve M hn (hPos.1 t ht) _ _ _ _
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
      rw [stageCost_eq_bar_add_breve M hn (hPos.1 t ht)]; rfl
  have hLpG : ∀ t ∈ Finset.Icc 1 T,
      (∀ k, MemLp (fun ω ↦ closedLoopLeaderState M prim g t ω k) 2 P) ∧
      (∀ (i : Fin n) (k : dx), MemLp (fun ω ↦ closedLoopFollowerState M prim g t i ω k) 2 P) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    suffices h : ∀ s : ℕ, 1 ≤ s → s ≤ T →
        (∀ k, MemLp (fun ω ↦ closedLoopLeaderState M prim g s ω k) 2 P) ∧
        (∀ (i : Fin n) (k : dx), MemLp (fun ω ↦ closedLoopFollowerState M prim g s i ω k) 2 P) from
      h t ht1 htT
    intro s
    induction s with
    | zero => intro h0; omega
    | succ m ih =>
      intro hm1 hmT
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨fun k ↦ by simpa using hx0 k, fun i k ↦ by simpa using (hx i).1 k⟩
      · have hm1' : 1 ≤ m := by omega
        have hmIcc : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm1', by omega⟩
        rcases ih hm1' (by omega) with ⟨hL, hF⟩
        rcases (isAdmissibleStrategy_iff P M prim T g).mp hg m hmIcc with ⟨_, _, hU0, hU⟩
        refine ⟨fun k ↦ ?_, fun i k ↦ ?_⟩
        · simp only [closedLoopLeaderState_succ M prim g hm1', Pi.add_apply]
          exact (((memLp_mulVec (M.a0 m) hL k).add (memLp_mulVec (M.b0 m) hU0 k)).add
            (memLp_mulVec (M.d0 m) (memLp_ensembleMean hF) k)).add ((hw0 m hmIcc).1 k)
        · simp only [closedLoopFollowerState_succ M prim g hm1', Pi.add_apply]
          exact ((((memLp_mulVec (M.a m) (hF i) k).add (memLp_mulVec (M.b m) (hU i) k)).add
            (memLp_mulVec (M.d m) (memLp_ensembleMean hF) k)).add
            (memLp_mulVec (M.e m) hL k)).add ((hw m hmIcc i).1 k)
  have hLpOpt := fun {t : ℕ} (ht : t ∈ Finset.Icc 1 T) ↦ memLp_opt_all M prim hNoiseAll ht
  have hQbreve : ∀ t ∈ Finset.Icc 1 T, (M.q t + M.p t + M.h t).PosSemidef :=
    fun t ht ↦ (hPos.2 t ht).1
  have hRbreve : ∀ t ∈ Finset.Icc 1 T, (M.r t).PosDef := fun t ht ↦ (hPos.2 t ht).2.2.1
  have hIntAggG : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      ((Sum.elim (closedLoopLeaderState M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
      (Sum.elim (closedLoopLeaderControl M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦ ?_
    rcases hLpG t ht with ⟨hL, hF⟩
    rcases (isAdmissibleStrategy_iff P M prim T g).mp hg t ht with ⟨_, _, hU0, hU⟩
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
    rcases hLpOpt ht with ⟨hL, hF, hV0, hV⟩
    refine (integrable_dotProduct_mulVec (M.barQ t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.barR t) ?_ ?_)
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (k | k); exacts [hL k, memLp_ensembleMean hF k]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
    · rintro (j | j); exacts [hV0 j, memLp_ensembleMean hV j]
  have hIntBreveG : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
          breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    rcases hLpG t ht with ⟨_, hF⟩
    rcases (isAdmissibleStrategy_iff P M prim T g).mp hg t ht with ⟨_, _, _, hU⟩
    refine (integrable_dotProduct_mulVec (M.q t + M.p t + M.h t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.r t) ?_ ?_)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun j ↦ (hU i j).sub (memLp_ensembleMean hU j)
    · exact fun j ↦ (hU i j).sub (memLp_ensembleMean hU j)
  have hIntBreveOpt : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
          breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω))) P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    rcases hLpOpt ht with ⟨_, hF, _, hV⟩
    refine (integrable_dotProduct_mulVec (M.q t + M.p t + M.h t) ?_ ?_).add
      (integrable_dotProduct_mulVec (M.r t) ?_ ?_)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun k ↦ (hF i k).sub (memLp_ensembleMean hF k)
    · exact fun j ↦ (hV i j).sub (memLp_ensembleMean hV j)
    · exact fun j ↦ (hV i j).sub (memLp_ensembleMean hV j)
  have hGap := agg_lqr_gap_of_strategy M hn prim hT hPos hIndep hNoiseAll g hg
  have hAggLe :
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
        (Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
            (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) ∂P) ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
        (Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)))) ∂P := by
    have hPosGap : 0 ≤
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          ((Sum.elim (closedLoopLeaderState M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
            (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
          (Sum.elim (closedLoopLeaderControl M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
            (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
              (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)))) ∂P) -
        ∫ ω, ∑ t ∈ Finset.Icc 1 T,
          ((Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) ⬝ᵥ
            (M.barQ t *ᵥ Sum.elim (optLeaderState M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerState M prim T t i ω))) +
          (Sum.elim (optLeaderControl M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω))) ⬝ᵥ
            (M.barR t *ᵥ Sum.elim (optLeaderControl M prim T t ω)
              (ensembleMean (fun i ↦ optFollowerControl M prim T t i ω)))) ∂P := by
      rw [hGap]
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
      simpa only [star_trivial] using hPosH.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  have hBreveLe :
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
            breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P := by
    have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hSwapOpt :
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
              breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P := by
      have hInt : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin n,
          Integrable (fun ω ↦
            breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
              breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) P := by
        intro t ht i
        rcases hLpOpt ht with ⟨_, hF, _, hV⟩
        exact (integrable_dotProduct_mulVec _ (fun k ↦ (hF i k).sub (memLp_ensembleMean hF k))
          (fun k ↦ (hF i k).sub (memLp_ensembleMean hF k))).add
          (integrable_dotProduct_mulVec _ (fun j ↦ (hV i j).sub (memLp_ensembleMean hV j))
            (fun j ↦ (hV i j).sub (memLp_ensembleMean hV j)))
      rw [integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
        (integrable_finsetSum Finset.univ fun i _ ↦ hInt t ht i).const_mul _]
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      refine congrArg ((n : ℝ)⁻¹ * ·) ?_
      have hSw : ∀ t ∈ Finset.Icc 1 T,
          (∫ ω, ∑ i : Fin n,
            (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
              breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) =
          ∑ i : Fin n, ∫ ω,
            (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
              breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P :=
        fun t ht ↦ integral_finsetSum Finset.univ fun i _ ↦ hInt t ht i
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum (Finset.Icc 1 T) fun t ht ↦ hInt t ht i).symm
    have hSwapG :
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
              breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
            breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P := by
      have hInt : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin n,
          Integrable (fun ω ↦
            breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
              breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) P := by
        intro t ht i
        rcases hLpG t ht with ⟨_, hF⟩
        rcases (isAdmissibleStrategy_iff P M prim T g).mp hg t ht with ⟨_, _, _, hU⟩
        exact (integrable_dotProduct_mulVec _ (fun k ↦ (hF i k).sub (memLp_ensembleMean hF k))
          (fun k ↦ (hF i k).sub (memLp_ensembleMean hF k))).add
          (integrable_dotProduct_mulVec _ (fun j ↦ (hU i j).sub (memLp_ensembleMean hU j))
            (fun j ↦ (hU i j).sub (memLp_ensembleMean hU j)))
      rw [integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
        (integrable_finsetSum Finset.univ fun i _ ↦ hInt t ht i).const_mul _]
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      refine congrArg ((n : ℝ)⁻¹ * ·) ?_
      have hSw : ∀ t ∈ Finset.Icc 1 T,
          (∫ ω, ∑ i : Fin n,
            (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
              breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P) =
          ∑ i : Fin n, ∫ ω,
            (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
              breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P :=
        fun t ht ↦ integral_finsetSum Finset.univ fun i _ ↦ hInt t ht i
      rw [Finset.sum_congr rfl hSw, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum (Finset.Icc 1 T) fun t ht ↦ hInt t ht i).symm
    rw [hSwapOpt, hSwapG]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    let breveW : ℕ → Ω → dx → ℝ := fun t ω ↦
      prim.w t i ω - ensembleMean (fun j ↦ prim.w t j ω)
    have hLpBreveW : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ k, MemLp (fun ω ↦ breveW t ω k) 2 P := by
      intro t ht k
      have htIcc : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
      exact ((hw t htIcc i).1 k).sub (memLp_ensembleMean (fun j ↦ (hw t htIcc j).1) k)
    have hMeanBreveW : ∀ t ∈ Finset.Icc 1 (T - 1), vecMean P (breveW t) = 0 := by
      intro t ht
      have htIcc : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
      have hm := vecMean_ensembleMean hn.ne'
        (fun j k' ↦ ((hw t htIcc j).1 k').integrable one_le_two) (fun j ↦ (hw t htIcc j).2.1)
      ext k
      simp only [breveW, vecMean_apply, Pi.sub_apply, Pi.zero_apply]
      rw [integral_sub (((hw t htIcc i).1 k).integrable one_le_two)
        ((memLp_ensembleMean (fun j ↦ (hw t htIcc j).1) k).integrable one_le_two)]
      have h1 : ∫ ω, prim.w t i ω k ∂P = 0 := by
        simpa [vecMean_apply] using congrFun ((hw t htIcc i).2.1) k
      have h2 : ∫ ω, ensembleMean (fun j ↦ prim.w t j ω) k ∂P = 0 := by
        simpa [vecMean_apply] using congrFun hm k
      linarith
    have hStepXG : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω,
        breveXG (t + 1) i ω = M.a t *ᵥ breveXG t i ω + M.b t *ᵥ breveUG t i ω + breveW t ω := by
      intro t ht ω
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      ext r
      simp only [breveXG, breveUG, breveW, Pi.sub_apply, Pi.add_apply,
        closedLoopFollowerState_succ M prim g ht1, ensembleMean_apply, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
        ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul]
      have hsumA : (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : dx,
          M.a t r c * closedLoopFollowerState M prim g t j ω c =
          ∑ c : dx, M.a t r c * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            closedLoopFollowerState M prim g t j ω c) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
      have hsumB : (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : du,
          M.b t r c * closedLoopFollowerControl M prim g t j ω c =
          ∑ c : du, M.b t r c * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            closedLoopFollowerControl M prim g t j ω c) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
      rw [hsumA, hsumB]
      simp only [mul_sub, Finset.sum_sub_distrib]
      abel
    have hStepXS : ∀ t ∈ Finset.Icc 1 (T - 1), ∀ ω,
        breveS M prim T (t + 1) i ω =
          M.a t *ᵥ breveS M prim T t i ω + M.b t *ᵥ breveV M prim T t i ω + breveW t ω := by
      intro t ht ω
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      ext r
      simp only [breveS_def, breveV_def, breveW, Pi.sub_apply, Pi.add_apply,
        optFollowerState_succ M prim T ht1, ensembleMean_apply, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
        ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul]
      have hsumA : (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : dx,
          M.a t r c * optFollowerState M prim T t j ω c =
          ∑ c : dx, M.a t r c * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            optFollowerState M prim T t j ω c) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
      have hsumB : (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : du,
          M.b t r c * optFollowerControl M prim T t j ω c =
          ∑ c : du, M.b t r c * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            optFollowerControl M prim T t j ω c) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.mul_sum]; ring
      rw [hsumA, hsumB]
      simp only [mul_sub, Finset.sum_sub_distrib]
      abel
    have hUncorrG : ∀ t ∈ Finset.Icc 1 (T - 1),
        IsVecUncorrelated P (fun ω ↦ breveXG t i ω) (breveW t) ∧
        IsVecUncorrelated P (fun ω ↦ breveUG t i ω) (breveW t) := by
      intro t ht
      rcases closedLoop_factors_pastIdx M prim g
        (fun s hs ↦ ((isAdmissibleStrategy_iff P M prim T g).mp hg s hs).1)
        (fun s hs ↦ ((isAdmissibleStrategy_iff P M prim T g).mp hg s hs).2.1) ht with
        ⟨_, fF, _, fu, _, hfF, _, hfu, _, hEqF, _, hEqu⟩
      rcases stepNoise_factors_stepIdx prim ht with ⟨_, fw, _, hfw, _, hEqw⟩
      have hEqF' : ∀ ω j, closedLoopFollowerState M prim g t j ω =
          fF (restrictPrim prim T (pastIdx T n t) ω) j := fun ω j ↦ congrFun (congrFun hEqF ω) j
      have hEqu' : ∀ ω j, closedLoopFollowerControl M prim g t j ω =
          fu (restrictPrim prim T (pastIdx T n t) ω) j := fun ω j ↦ congrFun (congrFun hEqu ω) j
      have hEqw' : ∀ ω j, prim.w t j ω =
          fw (restrictPrim prim T (stepIdx T n t) ω) j := fun ω j ↦ congrFun (congrFun hEqw ω) j
      have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
      have hWF : breveW t =
          (fun v ↦ fw v i - ensembleMean (fw v)) ∘ restrictPrim prim T (stepIdx T n t) := by
        funext ω
        simp only [breveW, Function.comp_apply, hEqw']
      have hWM : Measurable fun v ↦ fw v i - ensembleMean (fw v) :=
        ((measurable_pi_apply i).comp hfw).sub (measurable_ensembleMean.comp hfw)
      have hXF : (fun ω ↦ breveXG t i ω) =
          (fun v ↦ fF v i - ensembleMean (fF v)) ∘ restrictPrim prim T (pastIdx T n t) := by
        funext ω
        simp only [breveXG, Function.comp_apply, hEqF']
      have hUF : (fun ω ↦ breveUG t i ω) =
          (fun v ↦ fu v i - ensembleMean (fu v)) ∘ restrictPrim prim T (pastIdx T n t) := by
        funext ω
        simp only [breveUG, Function.comp_apply, hEqu']
      have htIcc : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
      rcases hLpG t htIcc with ⟨_, hF⟩
      rcases (isAdmissibleStrategy_iff P M prim T g).mp hg t htIcc with ⟨_, _, _, hU⟩
      refine ⟨?_, ?_⟩
      · rw [hXF, hWF]
        exact (hInd.comp (((measurable_pi_apply i).comp hfF).sub
          (measurable_ensembleMean.comp hfF)) hWM).isVecUncorrelated
          (fun k ↦ by
            convert (hF i k).sub (memLp_ensembleMean hF k) using 1
            ext ω; exact congrFun (congrFun hXF ω).symm k)
          (fun k ↦ by
            convert hLpBreveW t ht k using 1
            ext ω; exact congrFun (congrFun hWF ω).symm k)
      · rw [hUF, hWF]
        exact (hInd.comp (((measurable_pi_apply i).comp hfu).sub
          (measurable_ensembleMean.comp hfu)) hWM).isVecUncorrelated
          (fun j ↦ by
            convert (hU i j).sub (memLp_ensembleMean hU j) using 1
            ext ω; exact congrFun (congrFun hUF ω).symm j)
          (fun k ↦ by
            convert hLpBreveW t ht k using 1
            ext ω; exact congrFun (congrFun hWF ω).symm k)
    have hUncorrS : ∀ t ∈ Finset.Icc 1 (T - 1),
        IsVecUncorrelated P (fun ω ↦ breveS M prim T t i ω) (breveW t) ∧
        IsVecUncorrelated P (fun ω ↦ breveV M prim T t i ω) (breveW t) := by
      intro t ht
      rcases opt_factors_pastIdx M prim ht with ⟨_, fF, _, hfF, _, hEqF⟩
      rcases stepNoise_factors_stepIdx prim ht with ⟨_, fw, _, hfw, _, hEqw⟩
      have hEqF' : ∀ ω j, optFollowerState M prim T t j ω =
          fF (restrictPrim prim T (pastIdx T n t) ω) j := fun ω j ↦ congrFun (congrFun hEqF ω) j
      have hEqw' : ∀ ω j, prim.w t j ω =
          fw (restrictPrim prim T (stepIdx T n t) ω) j := fun ω j ↦ congrFun (congrFun hEqw ω) j
      have hInd := indepFun_restrictPrim hIndep hNoiseAll (disjoint_pastIdx_stepIdx T n t)
      have hWF : breveW t =
          (fun v ↦ fw v i - ensembleMean (fw v)) ∘ restrictPrim prim T (stepIdx T n t) := by
        funext ω
        simp only [breveW, Function.comp_apply, hEqw']
      have hWM : Measurable fun v ↦ fw v i - ensembleMean (fw v) :=
        ((measurable_pi_apply i).comp hfw).sub (measurable_ensembleMean.comp hfw)
      have hSF : (fun ω ↦ breveS M prim T t i ω) =
          (fun v ↦ fF v i - ensembleMean (fF v)) ∘ restrictPrim prim T (pastIdx T n t) := by
        funext ω
        simp only [breveS_def, Function.comp_apply, hEqF']
      have hVF : (fun ω ↦ breveV M prim T t i ω) =
          ((fun v ↦ M.breveL T t *ᵥ v) ∘ fun v ↦ fF v i - ensembleMean (fF v)) ∘
            restrictPrim prim T (pastIdx T n t) := by
        funext ω
        have hm : ensembleMean (fun j ↦ optFollowerControl M prim T t j ω) =
            M.barL21 T t *ᵥ optLeaderState M prim T t ω +
              M.barL22 T t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω) := by
          ext r
          simp only [ensembleMean_apply, optFollowerControl_def, Pi.add_apply,
            Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
            ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul, Matrix.sub_mulVec]
          have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n, (M.breveL T t *ᵥ optFollowerState M prim T t j ω) r =
              (M.breveL T t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω)) r := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
            rw [Finset.sum_comm]
            simp_rw [mul_left_comm ((n : ℝ)⁻¹)]
          rw [hsum, Pi.sub_apply]; ring
        simp only [Function.comp_apply, breveV_def]
        rw [hm, optFollowerControl_def]
        simp only [hEqF']
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
      have htIcc : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
      rcases hLpOpt htIcc with ⟨_, hF, _, hV⟩
      refine ⟨?_, ?_⟩
      · rw [hSF, hWF]
        exact (hInd.comp (((measurable_pi_apply i).comp hfF).sub
          (measurable_ensembleMean.comp hfF)) hWM).isVecUncorrelated
          (fun k ↦ by
            convert (hF i k).sub (memLp_ensembleMean hF k) using 1
            ext ω; exact congrFun (congrFun hSF ω).symm k)
          (fun k ↦ by
            convert hLpBreveW t ht k using 1
            ext ω; exact congrFun (congrFun hWF ω).symm k)
      · rw [hVF, hWF]
        exact (hInd.comp ((measurable_mulVec _).comp
          (((measurable_pi_apply i).comp hfF).sub (measurable_ensembleMean.comp hfF)))
          hWM).isVecUncorrelated
          (fun j ↦ by
            convert (hV i j).sub (memLp_ensembleMean hV j) using 1
            ext ω; exact congrFun (congrFun hVF ω).symm j)
          (fun k ↦ by
            convert hLpBreveW t ht k using 1
            ext ω; exact congrFun (congrFun hWF ω).symm k)
    have hCompXG := stochastic_lqr_completion_of_squares hT M.a M.b hQbreve hRbreve hStepXG
      (fun t ht k ↦ (hLpG t ht).2 i k |>.sub (memLp_ensembleMean (hLpG t ht).2 k))
      (fun t ht j ↦
        ((isAdmissibleStrategy_iff P M prim T g).mp hg t ht).2.2.2 i j |>.sub
          (memLp_ensembleMean ((isAdmissibleStrategy_iff P M prim T g).mp hg t ht).2.2.2 j))
      hLpBreveW hMeanBreveW (fun t ht ↦ (hUncorrG t ht).1) (fun t ht ↦ (hUncorrG t ht).2)
    have hCompXS := stochastic_lqr_completion_of_squares hT M.a M.b hQbreve hRbreve hStepXS
      (fun t ht k ↦ (hLpOpt ht).2.1 i k |>.sub (memLp_ensembleMean (hLpOpt ht).2.1 k))
      (fun t ht j ↦ (hLpOpt ht).2.2.2 i j |>.sub (memLp_ensembleMean (hLpOpt ht).2.2.2 j))
      hLpBreveW hMeanBreveW (fun t ht ↦ (hUncorrS t ht).1) (fun t ht ↦ (hUncorrS t ht).2)
    have hOptBreveZero : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
        breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
          (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
          breveS M prim T t i ω = 0 := by
      intro t _ ω
      have hGain : Matrix.lqrGain (M.a t) (M.b t) (M.r t)
          (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) =
          -M.breveL T t := by
        rw [LeaderFollowerModel.breveL_def, LeaderFollowerModel.breveM_def, neg_neg]
      have hm : ensembleMean (fun j ↦ optFollowerControl M prim T t j ω) =
          M.barL21 T t *ᵥ optLeaderState M prim T t ω +
            M.barL22 T t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω) := by
        ext r
        simp only [ensembleMean_apply, optFollowerControl_def, Pi.add_apply,
          Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul,
          ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hnNe, one_mul, Matrix.sub_mulVec]
        have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n, (M.breveL T t *ᵥ optFollowerState M prim T t j ω) r =
            (M.breveL T t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω)) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ensembleMean_apply]
          rw [Finset.sum_comm]
          simp_rw [mul_left_comm ((n : ℝ)⁻¹)]
        rw [hsum, Pi.sub_apply]; ring
      rw [hGain, Matrix.neg_mulVec, breveV_def, breveS_def, optFollowerControl_def, hm,
        Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    have hInitEq : ∀ ω, breveXG 1 i ω = breveS M prim T 1 i ω := fun ω ↦ by
      simp [breveXG, breveS_def]
    have hCompXG' :
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
            breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P) =
        (∫ ω, breveXG 1 i ω ⬝ᵥ
            (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) 1 *ᵥ
              breveXG 1 i ω) ∂P) +
        (∑ t ∈ Finset.Icc 1 (T - 1),
          (vecCov P (breveW t) *
            lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)).trace) +
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveUG t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              breveXG t i ω) ⬝ᵥ
            (Matrix.lqrControlHessian (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              (breveUG t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
                breveXG t i ω)) ∂P) := hCompXG
    have hCompXS' :
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveS M prim T t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveS M prim T t i ω) +
            breveV M prim T t i ω ⬝ᵥ (M.r t *ᵥ breveV M prim T t i ω)) ∂P) =
        (∫ ω, breveS M prim T 1 i ω ⬝ᵥ
            (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) 1 *ᵥ
              breveS M prim T 1 i ω) ∂P) +
        (∑ t ∈ Finset.Icc 1 (T - 1),
          (vecCov P (breveW t) *
            lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)).trace) +
        (∫ ω, ∑ t ∈ Finset.Icc 1 T,
          (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              breveS M prim T t i ω) ⬝ᵥ
            (Matrix.lqrControlHessian (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
                breveS M prim T t i ω)) ∂P) := hCompXS
    rw [hCompXG', hCompXS']
    have hZeroS : (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
            (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
            breveS M prim T t i ω) ⬝ᵥ
          (Matrix.lqrControlHessian (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
            (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              breveS M prim T t i ω)) ∂P) = 0 := by
      have hpt : ∀ ω, (∑ t ∈ Finset.Icc 1 T,
          (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              breveS M prim T t i ω) ⬝ᵥ
            (Matrix.lqrControlHessian (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              (breveV M prim T t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
                (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
                breveS M prim T t i ω))) = 0 := fun ω ↦
        Finset.sum_eq_zero fun t ht ↦ by
          rw [hOptBreveZero t ht ω, Matrix.mulVec_zero, dotProduct_zero]
      simp_rw [hpt, integral_zero]
    rw [hZeroS, add_zero]
    simp_rw [hInitEq]
    have hNonnegG : 0 ≤ ∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (breveUG t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
            (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
            breveXG t i ω) ⬝ᵥ
          (Matrix.lqrControlHessian (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
            (breveUG t i ω + Matrix.lqrGain (M.a t) (M.b t) (M.r t)
              (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)) *ᵥ
              breveXG t i ω)) ∂P := by
      refine integral_nonneg fun ω ↦ Finset.sum_nonneg fun t ht ↦ ?_
      have htIcc : ∀ s ∈ Finset.Icc (t + 1) T,
          (M.q s + M.p s + M.h s).PosSemidef ∧ (M.r s).PosDef := fun s hs ↦ by
        have hs1 : s ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht hs ⊢; omega
        exact ⟨hQbreve s hs1, hRbreve s hs1⟩
      have hPosM :
          (lqrCostToGoTV M.a M.b
            (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1)).PosSemidef :=
        posSemidef_lqrCostToGoTV_of_Icc M.a M.b (fun s hs ↦ (htIcc s hs).1)
          (fun s hs ↦ (htIcc s hs).2)
      have hPosH : (Matrix.lqrControlHessian (M.b t) (M.r t)
          (lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) (t + 1))).PosDef :=
        Matrix.posDef_lqrControlHessian (M.b t) (hRbreve t ht) hPosM
      simpa only [star_trivial] using hPosH.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  rw [teamCost_def, hOptEq]
  have hIntSplitG : (∫ ω, ∑ t ∈ Finset.Icc 1 T,
      (((Sum.elim (closedLoopLeaderState M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
        (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
      (Sum.elim (closedLoopLeaderControl M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
        (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
          (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)))) +
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
          breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω))) ∂P) =
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        ((Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) ⬝ᵥ
          (M.barQ t *ᵥ Sum.elim (closedLoopLeaderState M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω))) +
        (Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω))) ⬝ᵥ
          (M.barR t *ᵥ Sum.elim (closedLoopLeaderControl M prim g t ω)
            (ensembleMean (fun i ↦ closedLoopFollowerControl M prim g t i ω)))) ∂P) +
      (∫ ω, ∑ t ∈ Finset.Icc 1 T,
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (breveXG t i ω ⬝ᵥ ((M.q t + M.p t + M.h t) *ᵥ breveXG t i ω) +
            breveUG t i ω ⬝ᵥ (M.r t *ᵥ breveUG t i ω)) ∂P) := by
    rw [← integral_add hIntAggG hIntBreveG]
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
    rw [← integral_add hIntAggOpt hIntBreveOpt]
    exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) (funext fun ω ↦ Finset.sum_add_distrib)
  simp_rw [hGSplit, hOptSplit]
  rw [hIntSplitG, hIntSplitOpt]
  linarith

/-- Population-independent trace constant
$C_{\mathrm{gen}} := \max\big(0,\, \mathrm{tr}(\Sigma_x \hat{M}_1) +
\sum_{t=1}^{T-1}\mathrm{tr}(\Sigma_w \hat{M}_{t+1})\big)$ governing the $O(1/n)$ near-optimality
rate for general $D^0_t$. -/
noncomputable def generalDiscrepancyCoeff (M : LeaderFollowerModel dx du) (T : ℕ)
    (SigmaX SigmaW : Matrix dx dx ℝ) : ℝ :=
  max 0 ((SigmaX * M.hatM T 1).trace +
    ∑ t ∈ Finset.Icc 1 (T - 1), (SigmaW * M.hatM T (t + 1)).trace)

/-- Population-independent trace constant
$C_{\mathrm{dec}} := \max\big(0,\, \mathrm{tr}(\Sigma^{(0)}_x \tilde{M}_1) +
\sum_{t=1}^{T-1}\mathrm{tr}(\Sigma^{(0)}_w \tilde{M}_{t+1})\big)$ governing the $O(1/n)$
near-optimality rate when $D^0_t = 0$. -/
noncomputable def decoupledDiscrepancyCoeff (M : LeaderFollowerModel dx du) (T : ℕ)
    (SigmaX SigmaW : Matrix dx dx ℝ) : ℝ :=
  max 0 ((stackedErrorInitCov SigmaX * M.tildeM T 1).trace +
    ∑ t ∈ Finset.Icc 1 (T - 1),
      (stackedErrorNoiseCov SigmaW * M.tildeM T (t + 1)).trace)

/-- **Theorem 2 (`\label{theorem2}`, $O(1/n)$ near-optimality)**: under Assumptions 1–3
(`SatisfiesPosAssump`, `SatisfiesNoiseAssump`, and population-independent model/covariance
parameters), the proposed decentralized strategy family `fun n ↦ proposedStrategy M T n μx` is
$\varepsilon(n)$-optimal with $\varepsilon(n) = C_{\mathrm{gen}} / n \in O(1/n)$, i.e.,
$\varepsilon(n) \ge 0$, $\lim_{n \to \infty} \varepsilon(n) = 0$, and
$J_T(\mathbf{g}^*_\varepsilon) \le J_T(\mathbf{g}) + \varepsilon(n)$ for every admissible
decentralized strategy $\mathbf{g}$. -/
theorem proposedStrategy_isEpsOptimalStrategyFamily
    (M : LeaderFollowerModel dx du) {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (prim : ∀ n, PrimitiveVars (Ω n) dx n)
    (hIndep : ∀ n, 0 < n → IsPrimitiveIndep (P n) (prim n) T)
    (hNoise : ∀ n, 0 < n → SatisfiesNoiseAssump (P n) (prim n) T μx SigmaX SigmaW) :
    IsEpsOptimalStrategyFamily M T Ω P prim (fun n ↦ proposedStrategy M T n μx)
      (fun n ↦ generalDiscrepancyCoeff M T SigmaX SigmaW / (n : ℝ)) := by
  let C : ℝ := generalDiscrepancyCoeff M T SigmaX SigmaW
  have hC0 : 0 ≤ C := le_max_left 0 _
  have hLim : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) Filter.atTop (nhds (C * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h0
    simpa [div_eq_mul_inv] using h0
  refine ⟨fun n _ ↦ div_nonneg hC0 (Nat.cast_nonneg n), hLim, fun n hn ↦ ?_⟩
  refine ⟨isAdmissibleStrategy_proposedStrategy M (prim n) (hNoise n hn), fun g hg ↦ ?_⟩
  have hDiff := teamCost_sub_optimalTeamCost_eq_trace_hatM M hn (prim n) hT hPos
    (hIndep n hn) (hNoise n hn)
  have hOptLe := optimalTeamCost_le_teamCost M hn (prim n) hT hPos
    (hIndep n hn) (hNoise n hn) g hg
  have hBound :
      (n : ℝ)⁻¹ * ((SigmaX * M.hatM T 1).trace +
        ∑ t ∈ Finset.Icc 1 (T - 1), (SigmaW * M.hatM T (t + 1)).trace) ≤ C / (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)
  linarith

/-- **Theorem 2 in the decoupled case $D^0_t = 0$**: when $D^0_t = 0$ for
$1 \le t \le T - 1$, `proposedStrategy` is $\varepsilon(n)$-optimal with the explicit Lyapunov
rate $\varepsilon(n) = C_{\mathrm{dec}} / n \to 0$ governed by $\tilde{M}_t$. -/
theorem proposedStrategy_isEpsOptimalStrategyFamily_of_d0_eq_zero
    (M : LeaderFollowerModel dx du) {T : ℕ} (hT : 1 ≤ T) (hPos : M.SatisfiesPosAssump T)
    (hd0 : ∀ t ∈ Finset.Icc 1 (T - 1), M.d0 t = 0)
    {μx : dx → ℝ} {SigmaX SigmaW : Matrix dx dx ℝ}
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (prim : ∀ n, PrimitiveVars (Ω n) dx n)
    (hIndep : ∀ n, 0 < n → IsPrimitiveIndep (P n) (prim n) T)
    (hNoise : ∀ n, 0 < n → SatisfiesNoiseAssump (P n) (prim n) T μx SigmaX SigmaW) :
    IsEpsOptimalStrategyFamily M T Ω P prim (fun n ↦ proposedStrategy M T n μx)
      (fun n ↦ decoupledDiscrepancyCoeff M T SigmaX SigmaW / (n : ℝ)) := by
  let C : ℝ := decoupledDiscrepancyCoeff M T SigmaX SigmaW
  have hC0 : 0 ≤ C := le_max_left 0 _
  have hLim : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) Filter.atTop (nhds (C * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h0
    simpa [div_eq_mul_inv] using h0
  refine ⟨fun n _ ↦ div_nonneg hC0 (Nat.cast_nonneg n), hLim, fun n hn ↦ ?_⟩
  refine ⟨isAdmissibleStrategy_proposedStrategy M (prim n) (hNoise n hn), fun g hg ↦ ?_⟩
  have hDiff := teamCost_sub_optimalTeamCost_eq_trace_tildeM_of_d0_eq_zero M hn (prim n) hT hPos
    (hIndep n hn) (hNoise n hn) hd0
  have hOptLe := optimalTeamCost_le_teamCost M hn (prim n) hT hPos
    (hIndep n hn) (hNoise n hn) g hg
  have hBound :
      (n : ℝ)⁻¹ * ((stackedErrorInitCov SigmaX * M.tildeM T 1).trace +
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (stackedErrorNoiseCov SigmaW * M.tildeM T (t + 1)).trace) ≤ C / (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)
  linarith

end GlobalOptimalityAndNearOptimality

end Papers.arxiv_2012_00260
