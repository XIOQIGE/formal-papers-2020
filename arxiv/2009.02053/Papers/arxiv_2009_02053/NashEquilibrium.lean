module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.ReducedGame

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Stage-0 Equilibrium Fixed-Point System and Nash Equilibrium Existence/Uniqueness

This module formalizes the coupled stage-0 equilibrium fixed-point system, unconditional
existence and uniqueness via constructive active-set water-filling recursion, pure Nash
equilibrium sufficiency in both the reduced and full stochastic games, and sharp reduced-game
uniqueness for `arXiv:2009.02053v1`.

## Main declarations

- **Stage-0 best-response fixed-point system**: `lockZeroGrossValue`, `lockZeroMarginalWeight`,
  `lockZeroBestResponseMap`, `IsLockZeroFixedPoint`, and `equilibriumThresholdProfile`.
- **Unconditional existence and uniqueness of the coupled stage-0 fixed point**:
  `existsUnique_isLockZeroFixedPoint`, constructed explicitly by an active-set / water-filling
  recursion over players (`waterfill`) under standard Lean axioms.
- **Equilibrium sufficiency in the reduced and full stochastic games**:
  `lockZeroEquilibriumThresholds`, `nashEquilibriumThresholds`, and `thm_unique_NE_existence`.
- **Sharp reduced-game uniqueness**:
  `lockZeroThresholds_eq_of_isReducedGameNashEquilibrium` and `thm_unique_NE`, establishing
  uniqueness of the pure Nash equilibrium in the reduced game $G$ whenever post-lock-1 rewards
  exceed the trade-off parameter $\nu$ and $c_1^i + \Upsilon_2^{i*}(0) > \nu$.

## Source correspondence

- `ReducedGame.tex:327-337`: Eq. (19) and Theorem 7.

## Implementation notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for multiple equilibria in degenerate
single-lock / flat-plateau regimes (`erratum_thm7_multiple_reduced_and_full_NE`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Stage-0 Marginal Weight, Best-Response Map, and Fixed-Point System -/

/-- Gross stage-0 reward plus optimal continuation value $c_1^i + \Upsilon_2^{i*}(t)$ for
player `i` upon winning lock 0 at epoch `t`. -/
noncomputable def lockZeroGrossValue (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (t : ℝ) : ℝ :=
  lockReward p i 0 + upsilonOptimal p i t

/-- Definitional unfolding of `lockZeroGrossValue`. -/
theorem lockZeroGrossValue_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (t : ℝ) :
    lockZeroGrossValue p i t = lockReward p i 0 + upsilonOptimal p i t :=
  rfl

/-- Effective stage-0 marginal weight
$$(c_1^i + \Upsilon_2^{i*}(t))\,e^{-\sum_{m \ne i} \beta^m (t \wedge \theta_1^m)}$$
defining the coupled stage-0 best-response threshold equation. -/
noncomputable def lockZeroMarginalWeight (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ₁ : Fin p.numPlayers → ℝ) (t : ℝ) : ℝ :=
  lockZeroGrossValue p i t *
    Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m))

/-- Definitional unfolding of `lockZeroMarginalWeight`. -/
theorem lockZeroMarginalWeight_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ₁ : Fin p.numPlayers → ℝ) (t : ℝ) :
    lockZeroMarginalWeight p i θ₁ t =
      lockZeroGrossValue p i t *
        Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m)) :=
  rfl

/-- Stage-0 best-response threshold map
$$\theta_1^{i*} = \inf \{ t \in [0, T] : (\Upsilon_2^{i*}(t) + c_1^i)
  e^{-\sum_{m \ne i} \beta^m (t \wedge \theta_1^m)} \le \nu \} \wedge T.$$ -/
noncomputable def lockZeroBestResponseMap (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) : ℝ :=
  optimalStageThreshold (lockZeroMarginalWeight p i θ₁) p.tradeoff p.horizon

/-- Definitional unfolding of `lockZeroBestResponseMap`. -/
theorem lockZeroBestResponseMap_def (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) :
    lockZeroBestResponseMap p θ₁ i =
      optimalStageThreshold (lockZeroMarginalWeight p i θ₁) p.tradeoff p.horizon :=
  rfl

/-- Fixed-point predicate for the coupled stage-0 threshold system on $[0, T]^n$. -/
def IsLockZeroFixedPoint (p : AcquisitionGameParams) (θ₁ : Fin p.numPlayers → ℝ) : Prop :=
  (∀ i, θ₁ i ∈ Set.Icc 0 p.horizon) ∧ ∀ i, θ₁ i = lockZeroBestResponseMap p θ₁ i

/-- Definitional unfolding of `IsLockZeroFixedPoint`. -/
theorem isLockZeroFixedPoint_def (p : AcquisitionGameParams) (θ₁ : Fin p.numPlayers → ℝ) :
    IsLockZeroFixedPoint p θ₁ =
      ((∀ i, θ₁ i ∈ Set.Icc 0 p.horizon) ∧ ∀ i, θ₁ i = lockZeroBestResponseMap p θ₁ i) :=
  rfl

/-- Full $M$-lock threshold profile induced by stage-0 thresholds `θ₁` together with the
backward-optimal post-lock-1 thresholds `thetaOptPost`. -/
noncomputable def equilibriumThresholdProfile (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) (k : Fin p.numLocks) : ℝ :=
  if k.1 = 0 then θ₁ i else thetaOptPost p i k.1

/-- Definitional unfolding of `equilibriumThresholdProfile`. -/
theorem equilibriumThresholdProfile_def (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) (k : Fin p.numLocks) :
    equilibriumThresholdProfile p θ₁ i k = if k.1 = 0 then θ₁ i else thetaOptPost p i k.1 :=
  rfl

@[simp]
theorem equilibriumThresholdProfile_zero (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) (h0 : 0 < p.numLocks) :
    equilibriumThresholdProfile p θ₁ i ⟨0, h0⟩ = θ₁ i :=
  ite_eq_left rfl

@[simp]
theorem equilibriumThresholdProfile_of_pos (p : AcquisitionGameParams)
    (θ₁ : Fin p.numPlayers → ℝ) (i : Fin p.numPlayers) {k : Fin p.numLocks} (hk : 1 ≤ k.1) :
    equilibriumThresholdProfile p θ₁ i k = thetaOptPost p i k.1 :=
  ite_eq_right (by omega)

/-! ### Regularity, Monotonicity, and Characterization of Stage-0 Weights -/

private lemma barUpsilon_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    0 ≤ barUpsilon p i k t := by
  by_cases hM : k < p.numLocks
  · exact (Thm_Upsilon_two_part1 hp i hM).2.2 t ht
  · rw [barUpsilon_def, Nat.sub_eq_zero_of_le (not_lt.mp hM), barUpsilonAux_zero]

theorem lockZeroGrossValue_eq_add_barUpsilon {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    lockZeroGrossValue p i t = lockReward p i 0 + barUpsilon p i 1 t := by
  rw [lockZeroGrossValue_def, Thm_Upsilon_two_part2 hp i ht]

theorem lockZeroGrossValue_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    0 ≤ lockZeroGrossValue p i t := by
  rw [lockZeroGrossValue_eq_add_barUpsilon hp i ht]
  exact add_nonneg (lockReward_nonneg hp i 0) (barUpsilon_nonneg hp i 1 ht)

theorem continuousOn_lockZeroGrossValue {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) :
    ContinuousOn (lockZeroGrossValue p i) (Set.Icc 0 p.horizon) :=
  ((continuousOn_const (c := lockReward p i 0)).add (continuousOn_barUpsilon hp i 1)).congr
    fun _ ht ↦ lockZeroGrossValue_eq_add_barUpsilon hp i ht

theorem antitoneOn_lockZeroGrossValue {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) :
    AntitoneOn (lockZeroGrossValue p i) (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ by
  rw [lockZeroGrossValue_eq_add_barUpsilon hp i hx, lockZeroGrossValue_eq_add_barUpsilon hp i hy]
  exact add_le_add le_rfl (antitoneOn_barUpsilon hp i 1 hx hy hxy)

theorem continuousOn_lockZeroMarginalWeight {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (θ₁ : Fin p.numPlayers → ℝ) :
    ContinuousOn (lockZeroMarginalWeight p i θ₁) (Set.Icc 0 p.horizon) :=
  (continuousOn_lockZeroGrossValue hp i).mul (Real.continuous_exp.comp
    (Continuous.neg (continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (continuous_id.min continuous_const)))).continuousOn

theorem antitoneOn_lockZeroMarginalWeight {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (θ₁ : Fin p.numPlayers → ℝ) :
    AntitoneOn (lockZeroMarginalWeight p i θ₁) (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ by
  rw [lockZeroMarginalWeight_def, lockZeroMarginalWeight_def]
  refine mul_le_mul (antitoneOn_lockZeroGrossValue hp i hx hy hxy) ?_
    (Real.exp_pos _).le (lockZeroGrossValue_nonneg hp i hx)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (min_le_min hxy le_rfl) (hp.maxRate_pos m).le

theorem lockZeroMarginalWeight_zero {p : AcquisitionGameParams} (i : Fin p.numPlayers)
    {θ₁ : Fin p.numPlayers → ℝ} (hθ₁ : ∀ m, 0 ≤ θ₁ m) :
    lockZeroMarginalWeight p i θ₁ 0 = lockZeroGrossValue p i 0 := by
  rw [lockZeroMarginalWeight_def, Finset.sum_eq_zero fun m _ ↦ by
    rw [min_eq_left (hθ₁ m), mul_zero], neg_zero, Real.exp_zero, mul_one]

theorem reducedOneDimPayoff_eq_reducedStageIntegral {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (θ₁ : ℝ)
    (θ_opp : Fin p.numPlayers → ℝ) :
    reducedOneDimPayoff p i θ₁ θ_opp =
      reducedStageIntegral (lockZeroMarginalWeight p i θ_opp) p.tradeoff (p.maxRate i) 0 θ₁ := by
  rw [reducedOneDimPayoff_def, dite_eq_left hp.numLocks_pos]
  congr 1; ext t
  rw [lockZeroMarginalWeight_def, lockZeroGrossValue_def, lockReward_of_lt p i hp.numLocks_pos]

/-! ### Unconditional Uniqueness of the Stage-0 Fixed Point -/

private lemma false_of_lt_at_min_fixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ φ : Fin p.numPlayers → ℝ}
    (hθ : IsLockZeroFixedPoint p θ) (hφ : IsLockZeroFixedPoint p φ)
    {i₀ : Fin p.numPlayers} (hlt : φ i₀ < θ i₀)
    (hmin : ∀ m, θ m ≠ φ m → φ i₀ ≤ min (θ m) (φ m)) : False := by
  have htT : φ i₀ < p.horizon := hlt.trans_le (hθ.1 i₀).2
  have hgt_ν : p.tradeoff < lockZeroMarginalWeight p i₀ θ (φ i₀) :=
    lt_of_lt_optimalStageThreshold ⟨(hφ.1 i₀).1, htT.le⟩
      (by rw [← lockZeroBestResponseMap_def, ← hθ.2 i₀]; exact hlt)
  have hle_ν : lockZeroMarginalWeight p i₀ φ (φ i₀) ≤ p.tradeoff := by
    have hspec := optimalStageThreshold_spec_of_lt hp.horizon_nonneg
      (continuousOn_lockZeroMarginalWeight hp i₀ φ)
      (by rw [← lockZeroBestResponseMap_def, ← hφ.2 i₀]; exact htT)
    rwa [← lockZeroBestResponseMap_def, ← hφ.2 i₀] at hspec
  have hw_eq : lockZeroMarginalWeight p i₀ θ (φ i₀) =
      lockZeroMarginalWeight p i₀ φ (φ i₀) := by
    rw [lockZeroMarginalWeight_def, lockZeroMarginalWeight_def]; congr 2; rw [neg_inj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
    by_cases hm : θ m = φ m
    · rw [hm]
    · have hm_le := hmin m hm
      rw [min_eq_left (hm_le.trans (min_le_left _ _)), min_eq_left (hm_le.trans (min_le_right _ _))]
  linarith

/-- Unconditional uniqueness of fixed points of the coupled stage-0 threshold system. -/
theorem isLockZeroFixedPoint_unique {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {θ φ : Fin p.numPlayers → ℝ}
    (hθ : IsLockZeroFixedPoint p θ) (hφ : IsLockZeroFixedPoint p φ) : θ = φ := by
  by_contra hne
  let S : Finset (Fin p.numPlayers) := Finset.univ.filter fun i ↦ θ i ≠ φ i
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image (fun i ↦ min (θ i) (φ i)) hS_ne
  have hmin_all : ∀ m, θ m ≠ φ m → min (θ i₀) (φ i₀) ≤ min (θ m) (φ m) :=
    fun m hm ↦ hi₀_min m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi₀_mem).2 with hlt | hgt
  · exact false_of_lt_at_min_fixedPoint hp hφ hθ hlt fun m hm ↦ by
      rw [min_comm]; have h := hmin_all m hm.symm; rwa [min_eq_left hlt.le] at h
  · exact false_of_lt_at_min_fixedPoint hp hθ hφ hgt fun m hm ↦ by
      have h := hmin_all m hm; rwa [min_eq_right hgt.le] at h

/-! ### Constructive Active-Set / Water-Filling Existence of Stage-0 Fixed Point -/

private noncomputable def activeCandidateWeight (p : AcquisitionGameParams)
    (F : Finset (Fin p.numPlayers)) (θ₀ : Fin p.numPlayers → ℝ)
    (j : Fin p.numPlayers) (t : ℝ) : ℝ :=
  lockZeroGrossValue p j t * Real.exp (-((∑ m ∈ F.erase j, p.maxRate m * θ₀ m) +
    (∑ m ∈ (Finset.univ \ F).erase j, p.maxRate m * t)))

private lemma continuousOn_activeCandidateWeight {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (F : Finset (Fin p.numPlayers))
    (θ₀ : Fin p.numPlayers → ℝ) (j : Fin p.numPlayers) :
    ContinuousOn (activeCandidateWeight p F θ₀ j) (Set.Icc 0 p.horizon) := by
  have hsum : ContinuousOn (fun t : ℝ ↦ ∑ m ∈ (Finset.univ \ F).erase j, p.maxRate m * t)
      (Set.Icc 0 p.horizon) := by
    rw [show (fun t : ℝ ↦ ∑ m ∈ (Finset.univ \ F).erase j, p.maxRate m * t) =
      fun t ↦ (∑ m ∈ (Finset.univ \ F).erase j, p.maxRate m) * t from
      funext fun t ↦ (Finset.sum_mul _ _ t).symm]
    exact continuousOn_const.mul continuousOn_id
  exact (continuousOn_lockZeroGrossValue hp j).mul
    (Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.add hsum)))

private lemma lockZeroMarginalWeight_eq_activeCandidateWeight {p : AcquisitionGameParams}
    (F : Finset (Fin p.numPlayers)) (θ₀ θ : Fin p.numPlayers → ℝ)
    (hagree : ∀ m ∈ F, θ m = θ₀ m) {τ t : ℝ} (hF_le : ∀ m ∈ F, θ₀ m ≤ τ)
    (hτt : τ ≤ t) (hU_ge : ∀ m ∉ F, t ≤ θ m) (j : Fin p.numPlayers) :
    lockZeroMarginalWeight p j θ t = activeCandidateWeight p F θ₀ j t := by
  rw [lockZeroMarginalWeight_def, activeCandidateWeight]; congr 2; rw [neg_inj]
  have hpart : Finset.univ.erase j = F.erase j ∪ (Finset.univ \ F).erase j := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (F.erase j) ((Finset.univ \ F).erase j) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm2).2).2 (Finset.mem_erase.mp hm1).2
  rw [hpart, Finset.sum_union hdisj]; congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmF := (Finset.mem_erase.mp hm).2
    rw [hagree m hmF, min_eq_right ((hF_le m hmF).trans hτt)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [min_eq_left (hU_ge m (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2)]

private noncomputable def nextCandidateStop (p : AcquisitionGameParams)
    (F : Finset (Fin p.numPlayers)) (θ₀ : Fin p.numPlayers → ℝ) (τ : ℝ)
    (j : Fin p.numPlayers) : ℝ :=
  sInf ({ t ∈ Set.Icc τ p.horizon | activeCandidateWeight p F θ₀ j t ≤ p.tradeoff } ∪
    {p.horizon})

private lemma nextCandidateStop_mem_Icc {p : AcquisitionGameParams}
    (F : Finset (Fin p.numPlayers)) (θ₀ : Fin p.numPlayers → ℝ)
    {τ : ℝ} (hτT : τ ≤ p.horizon) (j : Fin p.numPlayers) :
    nextCandidateStop p F θ₀ τ j ∈ Set.Icc τ p.horizon := by
  have hsub : { t ∈ Set.Icc τ p.horizon | activeCandidateWeight p F θ₀ j t ≤ p.tradeoff } ∪
      {p.horizon} ⊆ Set.Icc τ p.horizon := by
    rintro t (ht | rfl); exacts [ht.1, ⟨hτT, le_rfl⟩]
  exact ⟨le_csInf ⟨p.horizon, Or.inr rfl⟩ fun t ht ↦ (hsub ht).1,
    csInf_le ⟨τ, fun t ht ↦ (hsub ht).1⟩ (Or.inr rfl)⟩

private lemma lt_activeCandidateWeight_of_lt_nextCandidateStop {p : AcquisitionGameParams}
    (F : Finset (Fin p.numPlayers)) (θ₀ : Fin p.numPlayers → ℝ) {τ : ℝ}
    {j : Fin p.numPlayers} {t : ℝ} (ht : t ∈ Set.Icc τ p.horizon)
    (hlt : t < nextCandidateStop p F θ₀ τ j) :
    p.tradeoff < activeCandidateWeight p F θ₀ j t := by
  by_contra hle
  exact not_le.mpr hlt (csInf_le
    ⟨τ, fun _ hu ↦ hu.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ ht.1.trans ht.2)⟩
    (Or.inl ⟨ht, not_lt.mp hle⟩))

private lemma activeCandidateWeight_nextCandidateStop_le {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (F : Finset (Fin p.numPlayers))
    (θ₀ : Fin p.numPlayers → ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ p.horizon)
    {j : Fin p.numPlayers} (hlt : nextCandidateStop p F θ₀ τ j < p.horizon) :
    activeCandidateWeight p F θ₀ j (nextCandidateStop p F θ₀ τ j) ≤ p.tradeoff := by
  have hcont := (continuousOn_activeCandidateWeight hp F θ₀ j).mono (Set.Icc_subset_Icc_left hτ0)
  have hclosed : IsClosed
      ({ t ∈ Set.Icc τ p.horizon | activeCandidateWeight p F θ₀ j t ≤ p.tradeoff } ∪
        {p.horizon}) :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union isClosed_singleton
  have hbdd : BddBelow
      ({ t ∈ Set.Icc τ p.horizon | activeCandidateWeight p F θ₀ j t ≤ p.tradeoff } ∪
        {p.horizon}) := ⟨τ, fun _ ht ↦ ht.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ hτT)⟩
  rcases hclosed.csInf_mem ⟨p.horizon, Or.inr rfl⟩ hbdd with h1 | h2
  · exact h1.2
  · exact absurd (Set.mem_singleton_iff.mp h2) hlt.ne

private noncomputable def waterfill (p : AcquisitionGameParams) :
    ℕ → Finset (Fin p.numPlayers) → (Fin p.numPlayers → ℝ) → ℝ → Fin p.numPlayers → ℝ
  | 0, _, θ₀, _ => θ₀
  | fuel + 1, F, θ₀, τ =>
    if hU : (Finset.univ \ F).Nonempty then
      let hmin := (Finset.univ \ F).exists_min_image (nextCandidateStop p F θ₀ τ) hU
      let iStar := Classical.choose hmin
      let τ' := nextCandidateStop p F θ₀ τ iStar
      let _ := Classical.propDecidable (τ' < p.horizon)
      if τ' < p.horizon then
        waterfill p fuel (insert iStar F) (Function.update θ₀ iStar τ') τ'
      else
        fun j ↦ if j ∈ F then θ₀ j else p.horizon
    else
      θ₀

private lemma waterfill_spec {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    ∀ (fuel : ℕ) (F : Finset (Fin p.numPlayers)) (θ₀ : Fin p.numPlayers → ℝ) (τ : ℝ),
      (Finset.univ \ F).card ≤ fuel → 0 ≤ τ → τ ≤ p.horizon →
      (∀ m ∈ F, θ₀ m ∈ Set.Icc 0 τ) →
      let θ := waterfill p fuel F θ₀ τ
      (∀ m ∈ F, θ m = θ₀ m) ∧ (∀ m ∉ F, θ m ∈ Set.Icc τ p.horizon) ∧
      (∀ i ∉ F, θ i < p.horizon → lockZeroMarginalWeight p i θ (θ i) ≤ p.tradeoff) ∧
      (∀ i ∉ F, ∀ t ∈ Set.Ico τ (θ i), p.tradeoff < lockZeroMarginalWeight p i θ t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F θ₀ τ hcard _ _ _
    have hU : Finset.univ \ F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hmem : ∀ m, m ∈ F := fun m ↦ by
      by_contra hm; exact Finset.notMem_empty m (hU ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩)
    exact ⟨fun _ _ ↦ rfl, fun m hm ↦ absurd (hmem m) hm,
      fun i hi _ ↦ absurd (hmem i) hi, fun i hi _ ↦ absurd (hmem i) hi⟩
  | succ fuel ih =>
    intro F θ₀ τ hcard hτ0 hτT hF_mem
    by_cases hU : (Finset.univ \ F).Nonempty
    · set hmin := (Finset.univ \ F).exists_min_image (nextCandidateStop p F θ₀ τ) hU
      set iStar := Classical.choose hmin
      have hiStar_spec := Classical.choose_spec hmin
      have hiStar_notF : iStar ∉ F := (Finset.mem_sdiff.mp hiStar_spec.1).2
      have hiStar_min : ∀ j ∉ F,
          nextCandidateStop p F θ₀ τ iStar ≤ nextCandidateStop p F θ₀ τ j :=
        fun j hj ↦ hiStar_spec.2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      set τ' := nextCandidateStop p F θ₀ τ iStar
      have hτ'_mem := nextCandidateStop_mem_Icc F θ₀ hτT iStar
      change (∀ m ∈ F, waterfill p (fuel + 1) F θ₀ τ m = θ₀ m) ∧ _
      have hwf : waterfill p (fuel + 1) F θ₀ τ =
          @ite _ (τ' < p.horizon) (Classical.propDecidable (τ' < p.horizon))
            (waterfill p fuel (insert iStar F) (Function.update θ₀ iStar τ') τ')
            (fun j ↦ if j ∈ F then θ₀ j else p.horizon) := by rw [waterfill, dite_eq_left hU]
      rw [hwf]
      by_cases hτ'_lt : τ' < p.horizon
      · rw [ite_eq_left hτ'_lt]
        set F' := insert iStar F; set θ₀' := Function.update θ₀ iStar τ'
        have hcard' : (Finset.univ \ F').card ≤ fuel := by
          have hsdiff : Finset.univ \ F' = (Finset.univ \ F).erase iStar := by
            ext m; simp only [F', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_erase, true_and]; tauto
          rw [hsdiff, Finset.card_erase_of_mem hiStar_spec.1]; omega
        have hF'_mem : ∀ m ∈ F', θ₀' m ∈ Set.Icc 0 τ' := fun m hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hmF
          · simpa only [θ₀', Function.update_self] using ⟨hτ0.trans hτ'_mem.1, le_rfl⟩
          · have hmi : m ≠ iStar := by rintro rfl; exact hiStar_notF hmF
            simpa only [θ₀', Function.update_of_ne hmi] using
              ⟨(hF_mem m hmF).1, (hF_mem m hmF).2.trans hτ'_mem.1⟩
        have ih' := ih F' θ₀' τ' hcard' (hτ0.trans hτ'_mem.1) hτ'_lt.le hF'_mem
        set θ := waterfill p fuel F' θ₀' τ'
        have hθ_agreeF : ∀ m ∈ F, θ m = θ₀ m := fun m hm ↦ by
          rw [ih'.1 m (Finset.mem_insert_of_mem hm)]
          exact Function.update_of_ne (show m ≠ iStar by rintro rfl; exact hiStar_notF hm) τ' θ₀
        have hθ_iStar : θ iStar = τ' := by
          rw [ih'.1 iStar (Finset.mem_insert_self iStar F)]
          exact Function.update_self iStar τ' θ₀
        have hθ_ge_τ' : ∀ m ∉ F, τ' ≤ θ m := fun m hmF ↦ by
          by_cases hm : m = iStar
          · subst hm; exact hθ_iStar.ge
          · exact (ih'.2.1 m (fun h ↦ (Finset.mem_insert.mp h).elim hm hmF)).1
        have hθ_le_T : ∀ m ∉ F, θ m ≤ p.horizon := fun m hmF ↦ by
          by_cases hm : m = iStar
          · subst hm; exact hθ_iStar ▸ hτ'_mem.2
          · exact (ih'.2.1 m (fun h ↦ (Finset.mem_insert.mp h).elim hm hmF)).2
        have hbridge : ∀ j, ∀ t ∈ Set.Icc τ τ',
            lockZeroMarginalWeight p j θ t = activeCandidateWeight p F θ₀ j t :=
          fun j t ht ↦ lockZeroMarginalWeight_eq_activeCandidateWeight F θ₀ θ hθ_agreeF
            (fun m hm ↦ (hF_mem m hm).2) ht.1 (fun m hm ↦ ht.2.trans (hθ_ge_τ' m hm)) j
        refine ⟨hθ_agreeF, fun m hmF ↦ ⟨hτ'_mem.1.trans (hθ_ge_τ' m hmF), hθ_le_T m hmF⟩,
          fun i hiF hlt ↦ ?_, fun i hiF t ht ↦ ?_⟩
        · by_cases hi : i = iStar
          · subst hi; rw [hθ_iStar, hbridge iStar τ' ⟨hτ'_mem.1, le_rfl⟩]
            exact activeCandidateWeight_nextCandidateStop_le hp F θ₀ hτ0 hτT hτ'_lt
          · exact ih'.2.2.1 i (fun h ↦ (Finset.mem_insert.mp h).elim hi hiF) hlt
        · rcases lt_or_ge t τ' with htτ' | hτ't
          · rw [hbridge i t ⟨ht.1, htτ'.le⟩]
            exact lt_activeCandidateWeight_of_lt_nextCandidateStop F θ₀
              ⟨ht.1, htτ'.le.trans hτ'_mem.2⟩ (htτ'.trans_le (hiStar_min i hiF))
          · exact ih'.2.2.2 i (fun h ↦ (Finset.mem_insert.mp h).elim
              (fun heq ↦ by subst heq; linarith [ht.2, hθ_iStar]) hiF) t ⟨hτ't, ht.2⟩
      · rw [ite_eq_right hτ'_lt]
        have hagree : ∀ m ∈ F, (if m ∈ F then θ₀ m else p.horizon) = θ₀ m :=
          fun _ hm ↦ ite_eq_left hm
        have hnot : ∀ m ∉ F, (if m ∈ F then θ₀ m else p.horizon) = p.horizon :=
          fun _ hm ↦ ite_eq_right hm
        refine ⟨hagree, fun m hmF ↦ by rw [hnot m hmF]; exact ⟨hτT, le_rfl⟩,
          fun i hiF hlt ↦ by rw [hnot i hiF] at hlt; exact absurd hlt (lt_irrefl _),
          fun i hiF t ht ↦ ?_⟩
        rw [hnot i hiF] at ht
        rw [lockZeroMarginalWeight_eq_activeCandidateWeight F θ₀ _ hagree
          (fun m hm ↦ (hF_mem m hm).2) ht.1 (fun m hm ↦ by rw [hnot m hm]; exact ht.2.le) i]
        exact lt_activeCandidateWeight_of_lt_nextCandidateStop F θ₀ ⟨ht.1, ht.2.le⟩
          (ht.2.trans_le ((le_antisymm hτ'_mem.2 (not_lt.mp hτ'_lt)) ▸ hiStar_min i hiF))
    · have hmem : ∀ m, m ∈ F := fun m ↦ by
        by_contra hm; exact hU ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩⟩
      have hwf : waterfill p (fuel + 1) F θ₀ τ = θ₀ := by rw [waterfill, dite_eq_right hU]
      change (∀ m ∈ F, waterfill p (fuel + 1) F θ₀ τ m = θ₀ m) ∧ _
      rw [hwf]
      exact ⟨fun _ _ ↦ rfl, fun m hm ↦ absurd (hmem m) hm,
        fun i hi _ ↦ absurd (hmem i) hi, fun i hi _ ↦ absurd (hmem i) hi⟩

/-- Unconditional existence of a stage-0 fixed point constructed via active-set water-filling
recursion (`waterfill`). -/
theorem exists_isLockZeroFixedPoint {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    ∃ θ₁ : Fin p.numPlayers → ℝ, IsLockZeroFixedPoint p θ₁ := by
  let θ₁ := waterfill p p.numPlayers ∅ (fun _ ↦ 0) 0
  have hcard : (Finset.univ \ (∅ : Finset (Fin p.numPlayers))).card ≤ p.numPlayers := by
    rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
  have hspec := waterfill_spec hp p.numPlayers ∅ (fun _ ↦ 0) 0 hcard le_rfl hp.horizon_nonneg
    fun _ hm ↦ absurd hm (Finset.notMem_empty _)
  refine ⟨θ₁, fun i ↦ hspec.2.1 i (Finset.notMem_empty i), fun i ↦ ?_⟩
  rw [lockZeroBestResponseMap_def, optimalStageThreshold_def]
  let S : Set ℝ :=
    { t ∈ Set.Icc 0 p.horizon | lockZeroMarginalWeight p i θ₁ t ≤ p.tradeoff } ∪ {p.horizon}
  have hθ_mem : θ₁ i ∈ Set.Icc 0 p.horizon := hspec.2.1 i (Finset.notMem_empty i)
  apply le_antisymm
  · refine le_csInf ⟨p.horizon, Or.inr rfl⟩ ?_
    rintro t (⟨ht, hle⟩ | rfl)
    · by_contra! hlt; linarith [hspec.2.2.2 i (Finset.notMem_empty i) t ⟨ht.1, hlt⟩]
    · exact hθ_mem.2
  · have hS_bdd : BddBelow S :=
      ⟨0, fun t ht ↦ ht.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ hp.horizon_nonneg)⟩
    rcases eq_or_lt_of_le hθ_mem.2 with hT | hlt
    · rw [hT]; exact csInf_le hS_bdd (Or.inr rfl)
    · exact csInf_le hS_bdd (Or.inl ⟨hθ_mem, hspec.2.2.1 i (Finset.notMem_empty i) hlt⟩)

/-- Unconditional existence and uniqueness of the coupled stage-0 fixed point:
for every valid game `(hp : IsValidGameParams p)`, there exists a unique stage-0 threshold
vector `θ₁ : Fin p.numPlayers → ℝ` solving `IsLockZeroFixedPoint p θ₁`. -/
theorem existsUnique_isLockZeroFixedPoint {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    ∃! θ₁ : Fin p.numPlayers → ℝ, IsLockZeroFixedPoint p θ₁ := by
  obtain ⟨θ₁, hθ₁⟩ := exists_isLockZeroFixedPoint hp
  exact ⟨θ₁, hθ₁, fun φ hφ ↦ (isLockZeroFixedPoint_unique hp hθ₁ hφ).symm⟩

/-! ### Canonical Equilibrium Profile and Sufficiency -/

/-- Canonical stage-0 Nash equilibrium thresholds solving the coupled fixed-point system
(defaulting to `0` when parameters are invalid). -/
noncomputable def lockZeroEquilibriumThresholds (p : AcquisitionGameParams) :
    Fin p.numPlayers → ℝ :=
  let _ := Classical.propDecidable
  if hp : IsValidGameParams p then
    Classical.choose (existsUnique_isLockZeroFixedPoint hp).exists
  else
    fun _ ↦ 0

theorem isLockZeroFixedPoint_lockZeroEquilibriumThresholds {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) :
    IsLockZeroFixedPoint p (lockZeroEquilibriumThresholds p) := by
  classical
  rw [lockZeroEquilibriumThresholds, dite_eq_left hp]
  exact Classical.choose_spec (existsUnique_isLockZeroFixedPoint hp).exists

theorem eq_lockZeroEquilibriumThresholds_of_isLockZeroFixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ₁ : Fin p.numPlayers → ℝ}
    (hθ₁ : IsLockZeroFixedPoint p θ₁) :
    θ₁ = lockZeroEquilibriumThresholds p :=
  isLockZeroFixedPoint_unique hp hθ₁ (isLockZeroFixedPoint_lockZeroEquilibriumThresholds hp)

/-- Canonical $M$-lock equilibrium threshold profile $(\theta_1^{i*}, \theta_2^{i*}, \dots,
\theta_M^{i*})$ built from `lockZeroEquilibriumThresholds` and `thetaOptPost`. -/
noncomputable def nashEquilibriumThresholds (p : AcquisitionGameParams) :
    Fin p.numPlayers → Fin p.numLocks → ℝ :=
  equilibriumThresholdProfile p (lockZeroEquilibriumThresholds p)

theorem equilibriumThresholdProfile_mem_reducedStrategySet {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ₁ : Fin p.numPlayers → ℝ}
    (hθ₁ : ∀ i, θ₁ i ∈ Set.Icc 0 p.horizon) (i : Fin p.numPlayers) :
    equilibriumThresholdProfile p θ₁ i ∈ reducedStrategySet p i := fun k ↦ by
  rw [equilibriumThresholdProfile_def]; split_ifs
  · exact hθ₁ i
  · exact thetaOptPost_mem_Icc hp i k.1

/-- Any fixed point `θ₁` of `IsLockZeroFixedPoint` induces a pure Nash equilibrium
`equilibriumThresholdProfile p θ₁` of the reduced game $G$. -/
theorem isReducedGameNashEquilibrium_of_isLockZeroFixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ₁ : Fin p.numPlayers → ℝ}
    (hθ₁ : IsLockZeroFixedPoint p θ₁) :
    IsReducedGameNashEquilibrium p (equilibriumThresholdProfile p θ₁) := by
  rw [isReducedGameNashEquilibrium_iff_forall_bestResponse]; intro i
  set θ := equilibriumThresholdProfile p θ₁
  refine (isReducedGameBestResponse_of_oneDim hp i
    (equilibriumThresholdProfile_mem_reducedStrategySet hp hθ₁.1) (hθ₁.1 i)).mpr fun θ₁' hθ₁' ↦ ?_
  have hcont := continuousOn_lockZeroMarginalWeight hp i θ₁
  rw [show (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) = θ₁ from funext fun m ↦ by simp [θ],
    reducedOneDimPayoff_eq_reducedStageIntegral hp i θ₁',
    reducedOneDimPayoff_eq_reducedStageIntegral hp i (θ₁ i), hθ₁.2 i, lockZeroBestResponseMap_def,
    reducedStageIntegral_optimalStageThreshold le_rfl hp.horizon_nonneg (hp.maxRate_pos i).le hcont]
  exact reducedStageIntegral_le_closedFormReducedValue le_rfl hp.horizon_nonneg hθ₁'.2
    (hp.maxRate_pos i).le hcont (antitoneOn_lockZeroMarginalWeight hp i θ₁)

/-- Any fixed point `θ₁` of `IsLockZeroFixedPoint` induces a pure Nash equilibrium of the full
infinite-dimensional stochastic acquisition game. -/
theorem isFullGameNashEquilibrium_of_isLockZeroFixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ₁ : Fin p.numPlayers → ℝ}
    (hθ₁ : IsLockZeroFixedPoint p θ₁) :
    IsFullGameNashEquilibrium p
      (fun i ↦ mtStrategy p i (equilibriumThresholdProfile p θ₁ i)) :=
  (isFullGameNashEquilibrium_mtStrategy_iff_reduced hp
    (equilibriumThresholdProfile_mem_reducedStrategySet hp hθ₁.1)).mpr
    (isReducedGameNashEquilibrium_of_isLockZeroFixedPoint hp hθ₁)

/-- Existence and fixed-point characterization of pure Nash equilibria:
for every valid game `(hp : IsValidGameParams p)`:
1. `lockZeroEquilibriumThresholds p` solves `IsLockZeroFixedPoint` and is its unique solution;
2. `nashEquilibriumThresholds p` is a pure Nash equilibrium of the reduced game $G$;
3. `fun i ↦ mtStrategy p i (nashEquilibriumThresholds p i)` is a pure Nash equilibrium of the
   full stochastic acquisition game. -/
theorem thm_unique_NE_existence {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    IsLockZeroFixedPoint p (lockZeroEquilibriumThresholds p) ∧
      (∀ θ₁, IsLockZeroFixedPoint p θ₁ → θ₁ = lockZeroEquilibriumThresholds p) ∧
      IsReducedGameNashEquilibrium p (nashEquilibriumThresholds p) ∧
      IsFullGameNashEquilibrium p
        (fun i ↦ mtStrategy p i (nashEquilibriumThresholds p i)) :=
  ⟨isLockZeroFixedPoint_lockZeroEquilibriumThresholds hp,
    fun _ hθ₁ ↦ eq_lockZeroEquilibriumThresholds_of_isLockZeroFixedPoint hp hθ₁,
    isReducedGameNashEquilibrium_of_isLockZeroFixedPoint hp
      (isLockZeroFixedPoint_lockZeroEquilibriumThresholds hp),
    isFullGameNashEquilibrium_of_isLockZeroFixedPoint hp
      (isLockZeroFixedPoint_lockZeroEquilibriumThresholds hp)⟩

/-! ### Sharp Uniqueness of Lock-1 Thresholds and Reduced-Game Pure Nash Equilibrium -/

private lemma eq_optimalStageThreshold_of_strictAntiOn {h : ℝ → ℝ} {ν β T x : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hx : x ∈ Set.Icc 0 T)
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hh_anti : StrictAntiOn h (Set.Icc 0 T))
    (heq : reducedStageIntegral h ν β 0 x = closedFormReducedValue h ν β T 0) :
    x = optimalStageThreshold h ν T := by
  set θ_star := optimalStageThreshold h ν T
  have hθ_star_mem : θ_star ∈ Set.Icc 0 T := optimalStageThreshold_mem_Icc hT
  have hcf0 : closedFormReducedValue h ν β T 0 =
      ∫ u in (0 : ℝ)..θ_star, (h u - ν) * β * Real.exp (-β * u) := by
    rw [closedFormReducedValue_eq_integral_shift hθ_star_mem.1]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_zero]
  have hint_sub : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      IntervalIntegrable (fun u ↦ (h u - ν) * β * Real.exp (-β * u)) volume a b :=
    fun ha hb hab ↦ (((hh_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).sub continuousOn_const).mul
      continuousOn_const |>.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id))).intervalIntegrable_of_Icc hab
  have hred_eq : ∀ {y : ℝ}, 0 < y → reducedStageIntegral h ν β 0 y =
      ∫ u in (0 : ℝ)..y, (h u - ν) * β * Real.exp (-β * u) := fun hy ↦ by
    rw [reducedStageIntegral_def, ite_eq_left hy]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_zero]
  rcases lt_trichotomy x θ_star with hlt | rfl | hgt
  · exfalso; rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
    · have hpos0 := closedFormReducedValue_pos_of_lt hT hβ hh_cont le_rfl (hx.1.trans_lt hlt)
      rw [← hx0, reducedStageIntegral_of_le le_rfl] at heq; linarith
    · have hpos_x := closedFormReducedValue_pos_of_lt hT hβ hh_cont hx.1 hlt
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub ⟨le_rfl, hT⟩ hx hx.1) (hint_sub hx hθ_star_mem hlt.le)
      have htail_eq : (∫ u in x..θ_star, (h u - ν) * β * Real.exp (-β * u)) =
          Real.exp (-β * x) * closedFormReducedValue h ν β T x := by
        rw [closedFormReducedValue_eq_integral_shift hlt.le, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          rw [show Real.exp (-β * u) = Real.exp (-β * x) * Real.exp (-β * (u - x)) from by
            rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hred_eq hx_pos, hcf0, ← hsplit, htail_eq] at heq
      linarith [mul_pos (Real.exp_pos (-β * x)) hpos_x]
  · rfl
  · exfalso
    have hθ_star_le := optimalStageThreshold_spec_of_lt hT hh_cont (hgt.trans_le hx.2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub ⟨le_rfl, hT⟩ hθ_star_mem hθ_star_mem.1) (hint_sub hθ_star_mem hx hgt.le)
    rw [hred_eq (hθ_star_mem.1.trans_lt hgt), hcf0, ← hsplit] at heq
    have hneg_zero : ∫ u in θ_star..x, (ν - h u) * β * Real.exp (-β * u) = 0 := by
      have hcongr : (∫ u in θ_star..x, (ν - h u) * β * Real.exp (-β * u)) =
          -(∫ u in θ_star..x, (h u - ν) * β * Real.exp (-β * u)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    rw [intervalIntegral.integral_of_le hgt.le] at hneg_zero
    have hcont_pos : ContinuousOn (fun u ↦ (ν - h u) * β * Real.exp (-β * u)) (Set.Icc θ_star x) :=
      ((continuousOn_const.sub (hh_cont.mono (Set.Icc_subset_Icc hθ_star_mem.1 hx.2))).mul
        continuousOn_const).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hzero_on := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr
        ((hh_anti.antitoneOn hθ_star_mem ⟨hθ_star_mem.1.trans hu.1.le, hu.2.trans hx.2⟩
          hu.1.le).trans hθ_star_le)) hβ.le) (Real.exp_pos _).le)
      (hcont_pos.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hneg_zero
    have _ : (ae (volume.restrict (Set.Ioo θ_star x))).NeBot := by
      rw [ae_neBot]; simp [Real.volume_Ioo, hgt]
    have hboth : ∀ᵐ u ∂(volume.restrict (Set.Ioo θ_star x)),
        (ν - h u) * β * Real.exp (-β * u) = 0 ∧ u ∈ Set.Ioo θ_star x := by
      filter_upwards [ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hzero_on,
        ae_restrict_mem measurableSet_Ioo] with u h1 h2; exact ⟨h1, h2⟩
    obtain ⟨u, hu_zero, hu_mem⟩ := hboth.exists
    have hsub_zero : ν - h u = 0 := (mul_eq_zero.mp hu_zero).elim
      (fun h1 ↦ (mul_eq_zero.mp h1).resolve_right hβ.ne') (fun h2 ↦ absurd h2 (Real.exp_ne_zero _))
    linarith [hh_anti hθ_star_mem ⟨hθ_star_mem.1.trans hu_mem.1.le, hu_mem.2.le.trans hx.2⟩
      hu_mem.1]

private lemma strictAntiOn_lockZeroMarginalWeight_of_strictAntiOn {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    (hstrict : StrictAntiOn (lockZeroGrossValue p i) (Set.Icc 0 p.horizon))
    (θ₁ : Fin p.numPlayers → ℝ) :
    StrictAntiOn (lockZeroMarginalWeight p i θ₁) (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ by
  rw [lockZeroMarginalWeight_def, lockZeroMarginalWeight_def]
  have h2 : Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min y (θ₁ m)) ≤
      Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min x (θ₁ m)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (min_le_min hxy.le le_rfl) (hp.maxRate_pos m).le
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hstrict hx hy hxy) h2
    (lockZeroGrossValue_nonneg hp i hy) (Real.exp_pos _)

private lemma thetaOptPost_eq_horizon_of_reward_gt {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : ℕ)
    (hrew : p.tradeoff < lockReward p i k) : thetaOptPost p i k = p.horizon := by
  rw [thetaOptPost_def, optimalStageThreshold_def]
  have hS_eq : { s ∈ Set.Icc 0 p.horizon |
      lockReward p i k + barUpsilon p i (k + 1) s ≤ p.tradeoff } ∪ {p.horizon} = {p.horizon} := by
    ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ Or.inr h⟩; rintro (⟨hs, hle⟩ | rfl)
    · linarith [barUpsilon_nonneg hp i (k + 1) hs]
    · rfl
  rw [hS_eq, csInf_singleton]

private lemma strictAntiOn_lockZeroGrossValue_of_reward_gt {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (hM : 1 < p.numLocks)
    (hrew1 : p.tradeoff < lockReward p i 1) :
    StrictAntiOn (lockZeroGrossValue p i) (Set.Icc 0 p.horizon) := by
  have hpart1 := (Thm_Upsilon_two_part1 hp i hM).1
  rw [thetaOptPost_eq_horizon_of_reward_gt hp i 1 hrew1] at hpart1
  intro x hx y hy hxy
  rw [lockZeroGrossValue_eq_add_barUpsilon hp i hx, lockZeroGrossValue_eq_add_barUpsilon hp i hy]
  exact add_lt_add_right (hpart1 hx hy hxy) (lockReward p i 0)

private lemma lockZeroThresholds_eq_of_strictAntiOn {p : AcquisitionGameParams}
    (hp : IsValidGameParams p)
    (hstrict : ∀ i, StrictAntiOn (lockZeroGrossValue p i) (Set.Icc 0 p.horizon))
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : IsReducedGameNashEquilibrium p θ) :
    (fun i ↦ θ i ⟨0, hp.numLocks_pos⟩) = lockZeroEquilibriumThresholds p ∧
      ∀ i, reducedPayoff p i θ = reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
  rw [isReducedGameNashEquilibrium_iff_forall_bestResponse] at hθ
  have hθ_mem : ∀ m, θ m ∈ reducedStrategySet p m := fun m ↦ (hθ m).1
  set θ₁ : Fin p.numPlayers → ℝ := fun m ↦ θ m ⟨0, hp.numLocks_pos⟩
  have hpair : ∀ i, θ₁ i = lockZeroBestResponseMap p θ₁ i ∧
      reducedPayoff p i θ = reducedOneDimPayoff p i (θ₁ i) θ₁ := fun i ↦ by
    set b := lockZeroBestResponseMap p θ₁ i
    set θi_cand : Fin p.numLocks → ℝ := fun k ↦ if k.1 = 0 then b else thetaOptPost p i k.1
    have hθi_cand_mem : θi_cand ∈ reducedStrategySet p i := fun k ↦ by
      dsimp only [θi_cand]; split_ifs
      exacts [optimalStageThreshold_mem_Icc hp.horizon_nonneg, thetaOptPost_mem_Icc hp i k.1]
    have hupd_mem : ∀ m, Function.update θ i θi_cand m ∈ reducedStrategySet p m := fun m ↦ by
      by_cases hm : m = i
      · subst hm; simpa using hθi_cand_mem
      · simpa [hm] using hθ_mem m
    have hpay_cand : reducedPayoff p i (Function.update θ i θi_cand) =
        reducedOneDimPayoff p i b θ₁ := by
      rw [reducedPayoff_eq_reducedOneDimPayoff_of_post hp i hupd_mem (fun k hk ↦ by
          rw [Function.update_self]; exact ite_eq_right (by omega)),
        Function.update_self, show θi_cand ⟨0, hp.numLocks_pos⟩ = b from ite_eq_left rfl,
        reducedOneDimPayoff_def, reducedOneDimPayoff_def, dite_eq_left hp.numLocks_pos,
        dite_eq_left hp.numLocks_pos]
      congr 1; ext t; congr 2; rw [neg_inj]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1, θ₁]
    have hle_br : reducedPayoff p i (Function.update θ i θi_cand) ≤ reducedPayoff p i θ := by
      simpa [Function.update_eq_self] using (hθ i).2 θi_cand hθi_cand_mem
    have hle_1d := reducedPayoff_le_reducedOneDimPayoff hp i hθ_mem
    have hcont := continuousOn_lockZeroMarginalWeight hp i θ₁
    have hle_cf : reducedOneDimPayoff p i (θ₁ i) θ₁ ≤ reducedOneDimPayoff p i b θ₁ := by
      rw [reducedOneDimPayoff_eq_reducedStageIntegral hp i (θ₁ i),
        reducedOneDimPayoff_eq_reducedStageIntegral hp i b]
      exact (reducedStageIntegral_le_closedFormReducedValue le_rfl hp.horizon_nonneg
          (hθ_mem i ⟨0, hp.numLocks_pos⟩).2 (hp.maxRate_pos i).le hcont
          (antitoneOn_lockZeroMarginalWeight hp i θ₁)).trans_eq
        (reducedStageIntegral_optimalStageThreshold le_rfl hp.horizon_nonneg
          (hp.maxRate_pos i).le hcont).symm
    have heq_cf : reducedStageIntegral (lockZeroMarginalWeight p i θ₁) p.tradeoff (p.maxRate i)
        0 (θ₁ i) = closedFormReducedValue (lockZeroMarginalWeight p i θ₁) p.tradeoff
          (p.maxRate i) p.horizon 0 := by
      rw [← reducedOneDimPayoff_eq_reducedStageIntegral hp i (θ₁ i),
        show reducedOneDimPayoff p i (θ₁ i) θ₁ = reducedOneDimPayoff p i b θ₁ by linarith,
        reducedOneDimPayoff_eq_reducedStageIntegral hp i b]
      exact reducedStageIntegral_optimalStageThreshold le_rfl hp.horizon_nonneg
        (hp.maxRate_pos i).le hcont
    exact ⟨eq_optimalStageThreshold_of_strictAntiOn hp.horizon_nonneg (hp.maxRate_pos i)
      (hθ_mem i ⟨0, hp.numLocks_pos⟩) hcont
      (strictAntiOn_lockZeroMarginalWeight_of_strictAntiOn hp i (hstrict i) θ₁) heq_cf,
      by linarith⟩
  exact ⟨eq_lockZeroEquilibriumThresholds_of_isLockZeroFixedPoint hp
    ⟨fun i ↦ hθ_mem i ⟨0, hp.numLocks_pos⟩, fun i ↦ (hpair i).1⟩, fun i ↦ (hpair i).2⟩

/-- **Lock-1 Equilibrium Threshold Uniqueness**:
if $M > 1$ and $c_2^i > \nu$ for every player $i$ (so that $\Upsilon_2^{i*}$ is strictly
decreasing on the whole horizon $[0, T]$), then **every** pure Nash equilibrium $\theta$ of the
reduced game $G$ has first-lock thresholds equal to `lockZeroEquilibriumThresholds p`. -/
theorem lockZeroThresholds_eq_of_isReducedGameNashEquilibrium {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (hM : 1 < p.numLocks)
    (hrew1 : ∀ i, p.tradeoff < lockReward p i 1)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : IsReducedGameNashEquilibrium p θ) :
    (fun i ↦ θ i ⟨0, hp.numLocks_pos⟩) = lockZeroEquilibriumThresholds p :=
  (lockZeroThresholds_eq_of_strictAntiOn hp
    (fun i ↦ strictAntiOn_lockZeroGrossValue_of_reward_gt hp i hM (hrew1 i)) hθ).1

/-! ### Post-Lock-1 Uniqueness and Full Theorem 7 (`thm_unique_NE`) -/

private lemma lipschitzOnWith_reducedStageIntegral {h : ℝ → ℝ} {ν β T θ : ℝ}
    (hβ : 0 ≤ β) (hθ : θ ∈ Set.Icc 0 T) (hh : ContinuousOn h (Set.Icc 0 T)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun τ ↦ reducedStageIntegral h ν β τ θ) (Set.Icc 0 T) := by
  have hT0 : 0 ≤ T := hθ.1.trans hθ.2
  let f : ℝ → ℝ := fun t ↦ (h t - ν) * β * Real.exp (-β * t)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := ((hh.sub continuousOn_const).mul
    continuousOn_const).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT0⟩)
  let G : ℝ → ℝ := fun τ ↦ if τ ≤ θ then ∫ t in τ..θ, f t else 0
  have hG_lip : LipschitzOnWith (Real.toNNReal B) G (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro τ₁ hτ₁ τ₂ hτ₂
    wlog hτ₁₂ : τ₁ ≤ τ₂ generalizing τ₁ τ₂
    · simpa [dist_comm] using this τ₂ hτ₂ τ₁ hτ₁ (le_of_not_ge hτ₁₂)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm τ₁ τ₂, abs_of_nonneg (sub_nonneg.mpr hτ₁₂),
      Real.coe_toNNReal _ hB_nn]
    have hnorm : ∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
        |∫ t in a..b, f t| ≤ B * (b - a) := fun a b ha hb hab ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := B)
        fun t ht ↦ by
          rw [Set.uIoc_of_le hab] at ht; exact hB t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hle
    by_cases h₂ : τ₂ ≤ θ
    · have h12 := (hf_cont.mono (Set.Icc_subset_Icc hτ₁.1 hτ₂.2)).intervalIntegrable_of_Icc
        (μ := volume) hτ₁₂
      have h2t := (hf_cont.mono (Set.Icc_subset_Icc hτ₂.1 hθ.2)).intervalIntegrable_of_Icc
        (μ := volume) h₂
      have hsub : G τ₁ - G τ₂ = ∫ t in τ₁..τ₂, f t := by
        dsimp only [G]; rw [ite_eq_left (hτ₁₂.trans h₂), ite_eq_left h₂]
        linarith [intervalIntegral.integral_add_adjacent_intervals h12 h2t]
      rw [hsub]; exact hnorm τ₁ τ₂ hτ₁ hτ₂ hτ₁₂
    · by_cases h₁ : τ₁ ≤ θ
      · have hsub : G τ₁ - G τ₂ = ∫ t in τ₁..θ, f t := by
          dsimp only [G]; rw [ite_eq_left h₁, ite_eq_right h₂, sub_zero]
        rw [hsub]; exact (hnorm τ₁ θ hτ₁ hθ h₁).trans
          (mul_le_mul_of_nonneg_left (by linarith [not_le.mp h₂]) hB_nn)
      · have hsub : G τ₁ - G τ₂ = 0 := by
          dsimp only [G]; rw [ite_eq_right h₁, ite_eq_right h₂, sub_zero]
        rw [hsub, abs_zero]; exact mul_nonneg hB_nn (sub_nonneg.mpr hτ₁₂)
  have hKe : LipschitzOnWith (Real.toNNReal (β * Real.exp (β * T)))
      (fun t : ℝ ↦ Real.exp (β * t)) (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · simpa [dist_comm] using this y hy x hx (le_of_not_ge hxy)
    rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
    have hderiv : ∀ t ∈ Set.Icc x y,
        HasDerivAt (fun u : ℝ ↦ Real.exp (β * u)) (β * Real.exp (β * t)) t := fun t _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul β).exp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ Real.exp (β * u))
      (fun u ↦ β * Real.exp (β * u)) hlt (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hsub : Real.exp (β * y) - Real.exp (β * x) = β * Real.exp (β * c) * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [Real.dist_eq, abs_sub_comm, hsub, abs_mul,
      abs_of_nonneg (mul_nonneg hβ (Real.exp_pos _).le), abs_of_pos (sub_pos.mpr hlt),
      Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt),
      Real.coe_toNNReal _ (mul_nonneg hβ (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc.2.le.trans hy.2) hβ)) hβ)
      (sub_pos.mpr hlt).le
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn hKe.continuousOn
  have hMe_nn : 0 ≤ Me := (abs_nonneg _).trans (hMe 0 ⟨le_rfl, hT0⟩)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_lip.continuousOn
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0 ⟨le_rfl, hT0⟩)
  refine ⟨Real.toNNReal (β * Real.exp (β * T)) * Real.toNNReal Mg +
    Real.toNNReal Me * Real.toNNReal B, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  have heq_f : ∀ τ, reducedStageIntegral h ν β τ θ = Real.exp (β * τ) * G τ := fun τ ↦ by
    dsimp only [G]; rw [reducedStageIntegral_def]
    rcases lt_trichotomy τ θ with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_left hlt.le, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [f]; rw [show Real.exp (-β * (t - τ)) = Real.exp (β * τ) * Real.exp (-β * t)
          from by rw [← Real.exp_add]; congr 1; ring]; ring
    · simp
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_le.mpr hgt), mul_zero]
  have h1 : |Real.exp (β * x) - Real.exp (β * y)| ≤
      (Real.toNNReal (β * Real.exp (β * T)) : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hKe.dist_le_mul x hx y hy
  have h2 : |G x - G y| ≤ B * |x - y| := by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hB_nn] using hG_lip.dist_le_mul x hx y hy
  rw [heq_f x, heq_f y, Real.dist_eq, Real.dist_eq]
  calc |Real.exp (β * x) * G x - Real.exp (β * y) * G y|
      = |(Real.exp (β * x) - Real.exp (β * y)) * G y + Real.exp (β * x) * (G x - G y)| := by
          congr 1; ring
    _ ≤ |Real.exp (β * x) - Real.exp (β * y)| * |G y| + |Real.exp (β * x)| * |G x - G y| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ ((Real.toNNReal (β * Real.exp (β * T)) : ℝ) * |x - y|) * Mg + Me * (B * |x - y|) :=
          add_le_add (mul_le_mul h1 (hMg y hy) (abs_nonneg _) (by positivity))
            (mul_le_mul (hMe x hx) h2 (abs_nonneg _) (by positivity))
    _ = ((Real.toNNReal (β * Real.exp (β * T)) * Real.toNNReal Mg +
          Real.toNNReal Me * Real.toNNReal B : ℝ≥0) : ℝ) * |x - y| := by
          push_cast; rw [Real.coe_toNNReal _ hMg_nn, Real.coe_toNNReal _ hMe_nn,
            Real.coe_toNNReal _ hB_nn]; ring

private lemma reducedSuffixAux_props_loc {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numLocks → ℝ} (hθ : θ ∈ reducedStrategySet p i)
    {rem : ℕ} (hrem : rem < p.numLocks) :
    (∃ K : ℝ≥0, LipschitzOnWith K (reducedSuffixAux p i θ rem) (Set.Icc 0 p.horizon)) ∧
      ContinuousOn (reducedSuffixAux p i θ rem) (Set.Icc 0 p.horizon) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, reducedSuffixAux p i θ rem t ≤ barUpsilonAux p i rem t) ∧
      ((∀ k : Fin p.numLocks, 1 ≤ k.1 → θ k = thetaOptPost p i k.1) →
        ∀ t ∈ Set.Icc 0 p.horizon, reducedSuffixAux p i θ rem t = barUpsilonAux p i rem t) := by
  induction rem with
  | zero => exact ⟨⟨0, by rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _; simp⟩,
      continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩
  | succ rem ih =>
    have ih' := ih (Nat.lt_of_succ_lt hrem)
    have hk : p.numLocks - (rem + 1) < p.numLocks := by omega
    set k : Fin p.numLocks := ⟨p.numLocks - (rem + 1), hk⟩
    let g : ℝ → ℝ := fun s ↦ p.reward i k + reducedSuffixAux p i θ rem s
    let h : ℝ → ℝ := fun s ↦ lockReward p i k.1 + barUpsilonAux p i rem s
    have hgh_eq : p.reward i k = lockReward p i k.1 := (lockReward_of_lt p i hk).symm
    have hg_cont : ContinuousOn g (Set.Icc 0 p.horizon) := continuousOn_const.add ih'.2.1
    have hbar_eq : barUpsilon p i (p.numLocks - rem) = barUpsilonAux p i rem := by
      ext t; rw [barUpsilon_def, show p.numLocks - (p.numLocks - rem) = rem by omega]
    have hh_cont : ContinuousOn h (Set.Icc 0 p.horizon) :=
      continuousOn_const.add (hbar_eq ▸ continuousOn_barUpsilon hp i (p.numLocks - rem))
    have hh_anti : AntitoneOn h (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦
      add_le_add le_rfl ((hbar_eq ▸ antitoneOn_barUpsilon hp i (p.numLocks - rem)) hx hy hxy)
    obtain ⟨K, hK⟩ := lipschitzOnWith_reducedStageIntegral (ν := p.tradeoff)
      (hp.maxRate_pos i).le (hθ k) hg_cont
    have heq_succ : reducedSuffixAux p i θ (rem + 1) =
        fun τ ↦ reducedStageIntegral g p.tradeoff (p.maxRate i) τ (θ k) :=
      funext fun t ↦ by rw [reducedSuffixAux_succ, dite_eq_left hk]
    have hK' : LipschitzOnWith K (reducedSuffixAux p i θ (rem + 1)) (Set.Icc 0 p.horizon) :=
      heq_succ ▸ hK
    refine ⟨⟨K, hK'⟩, hK'.continuousOn, fun t ht ↦ ?_, fun hopt t ht ↦ ?_⟩
    · rw [reducedSuffixAux_succ, dite_eq_left hk, barUpsilonAux_succ]
      exact (reducedStageIntegral_mono_integrand ht.1 (hθ k).2 (hp.maxRate_pos i).le hg_cont
        hh_cont fun s hs ↦ by
          dsimp only [g, h]; rw [hgh_eq]; exact add_le_add le_rfl (ih'.2.2.1 s hs)).trans
        (reducedStageIntegral_le_closedFormReducedValue ht.1 ht.2 (hθ k).2 (hp.maxRate_pos i).le
          hh_cont hh_anti)
    · rw [reducedSuffixAux_succ, dite_eq_left hk, barUpsilonAux_succ]
      change reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ k) =
        closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t
      rw [hopt k (by dsimp only [k]; omega)]
      have hcongr : reducedStageIntegral g p.tradeoff (p.maxRate i) t (thetaOptPost p i k.1) =
          reducedStageIntegral h p.tradeoff (p.maxRate i) t (thetaOptPost p i k.1) := by
        rw [reducedStageIntegral_def, reducedStageIntegral_def]; split_ifs with hlt
        · refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hlt.le] at hs; dsimp only [g, h]
          rw [hgh_eq,
            ih'.2.2.2 hopt s ⟨ht.1.trans hs.1, hs.2.trans (thetaOptPost_mem_Icc hp i k.1).2⟩]
        · rfl
      have hth_eq : thetaOptPost p i k.1 = optimalStageThreshold h p.tradeoff p.horizon := by
        rw [thetaOptPost_def]; congr 1; ext s; dsimp only [h]
        rw [barUpsilon_def, show p.numLocks - (k.1 + 1) = rem by dsimp only [k]; omega]
      rw [hcongr, hth_eq]
      exact reducedStageIntegral_optimalStageThreshold ht.1 ht.2 (hp.maxRate_pos i).le hh_cont

private noncomputable def mtContValue (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θi : Fin p.numLocks → ℝ) (k : ℕ) (z : DecisionState) : ℝ :=
  if z.successful ∧ 0 ≤ z.prevContact ∧ z.prevContact ≤ p.horizon then
    reducedSuffixAux p i θi (p.numLocks - k) z.prevContact
  else 0

private lemma mtContValue_of_ge (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θi : Fin p.numLocks → ℝ) {k : ℕ} (hk : p.numLocks ≤ k) (z : DecisionState) :
    mtContValue p i θi k z = 0 := by
  rw [mtContValue, Nat.sub_eq_zero_of_le hk, reducedSuffixAux_zero]; split_ifs <;> rfl

private lemma mtContValue_of_false (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θi : Fin p.numLocks → ℝ) (k : ℕ) (s : ℝ) :
    mtContValue p i θi k ⟨false, s⟩ = 0 := by simp [mtContValue]

private lemma measurable_and_bound_mtContValue {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ} (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let π := fun m ↦ mtStrategy p m (θ m)
    Measurable (fun ω ↦ mtContValue p i (θ i) k (decisionStateProcess p i π k ω)) ∧
      ∃ B : ℝ, ∀ ω, ‖mtContValue p i (θ i) k (decisionStateProcess p i π k ω)‖ ≤ B := by
  intro π
  have hm_z := measurable_decisionStateProcess hp i
    (fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩) k
  by_cases hk_lt : p.numLocks ≤ k
  · have hzero : (fun ω ↦ mtContValue p i (θ i) k (decisionStateProcess p i π k ω)) =
        fun _ ↦ 0 := funext fun ω ↦ mtContValue_of_ge p i (θ i) hk_lt _
    exact ⟨hzero ▸ measurable_const, 0,
      fun ω ↦ by rw [mtContValue_of_ge p i (θ i) hk_lt, norm_zero]⟩
  · have hrem : p.numLocks - k < p.numLocks := by omega
    have hcont := (reducedSuffixAux_props_loc hp i (hθ i) hrem).2.1
    have hcont_proj : Continuous (fun t : ℝ ↦
        reducedSuffixAux p i (θ i) (p.numLocks - k)
          (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).comp continuous_projIcc
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hp.horizon_nonneg⟩)
    have hcond : MeasurableSet { ω : GameSampleSpace p.numPlayers p.numLocks |
        (decisionStateProcess p i π k ω).successful = true ∧
        0 ≤ (decisionStateProcess p i π k ω).prevContact ∧
        (decisionStateProcess p i π k ω).prevContact ≤ p.horizon } := by
      rw [Set.ofPred_and, Set.ofPred_and]
      exact (hm_z.1 (measurableSet_singleton true)).inter
        ((measurableSet_le measurable_const hm_z.2).inter
          (measurableSet_le hm_z.2 measurable_const))
    have heq : (fun ω ↦ mtContValue p i (θ i) k (decisionStateProcess p i π k ω)) =
        fun ω ↦ if (decisionStateProcess p i π k ω).successful = true ∧
            0 ≤ (decisionStateProcess p i π k ω).prevContact ∧
            (decisionStateProcess p i π k ω).prevContact ≤ p.horizon then
          reducedSuffixAux p i (θ i) (p.numLocks - k)
            (Set.projIcc 0 p.horizon hp.horizon_nonneg
              (decisionStateProcess p i π k ω).prevContact)
        else 0 := funext fun ω ↦ by
      dsimp only [mtContValue]; split_ifs with h
      · rw [Set.projIcc_of_mem hp.horizon_nonneg ⟨h.2.1, h.2.2⟩]
      · rfl
    refine ⟨heq ▸ Measurable.ite hcond (hcont_proj.measurable.comp hm_z.2) measurable_const,
      B, fun ω ↦ ?_⟩
    dsimp only [mtContValue]; split_ifs with h
    · exact hB _ ⟨h.2.1, h.2.2⟩
    · simp [hB_nn]

private lemma integrable_mtContValue {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) {k : ℕ} (hk1 : 1 ≤ k) :
    let π := fun m ↦ mtStrategy p m (θ m)
    Integrable (fun ω ↦ mtContValue p i (θ i) k (decisionStateProcess p i π k ω))
      (gameMeasure p.numPlayers p.numLocks) :=
  have _ := instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hm := measurable_and_bound_mtContValue hp i hθ hk1
  Integrable.of_bound hm.1.aestronglyMeasurable _ (ae_of_all _ hm.2.choose_spec)

private lemma single_stage_mt_eq {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (m : ℕ) (hm_lt : m + 1 < p.numLocks)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ} (hθ : ∀ r, θ r ∈ reducedStrategySet p r) :
    let π := fun r ↦ mtStrategy p r (θ r)
    (∫ ω, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π ω +
        mtContValue p i (θ i) (m + 2) (decisionStateProcess p i π (m + 2) ω))
      ∂(gameMeasure p.numPlayers p.numLocks)) =
      ∫ ω, mtContValue p i (θ i) (m + 1) (decisionStateProcess p i π (m + 1) ω)
        ∂(gameMeasure p.numPlayers p.numLocks) := by
  intro π
  have hπ : ∀ r, IsAdmissibleStrategy p r (π r) :=
    fun r ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ r, hθ r, rfl⟩
  have _ := isProbabilityMeasure_expMeasure one_pos
  have _ := instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  set q₀ : Fin p.numPlayers × Fin p.numLocks := (i, ⟨m + 1, hm_lt⟩)
  set P : Fin p.numPlayers × Fin p.numLocks → Prop := fun q ↦ q ≠ q₀
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ (expMeasure 1 : Measure ℝ)) P
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ ℝ) P
  let e_self : ℝ ≃ᵐ ({ q : Fin p.numPlayers × Fin p.numLocks // ¬P q } → ℝ) :=
    { toFun := fun x _ ↦ x
      invFun := fun y ↦ y ⟨q₀, not_not.mpr rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext ⟨q, hq⟩; have hqq := not_not.mp hq; subst hqq; rfl
      measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
      measurable_invFun := measurable_pi_apply _ }
  have hmp_self : MeasurePreserving e_self (expMeasure 1)
      (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦ expMeasure 1) := by
    refine ⟨e_self.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have hpre : e_self ⁻¹' Set.pi Set.univ s = s ⟨q₀, not_not.mpr rfl⟩ := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, e_self, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      exact ⟨fun h ↦ h _, fun h ⟨q, hq⟩ ↦ by have hqq := not_not.mp hq; subst hqq; exact h⟩
    rw [e_self.map_apply, hpre]
    have hprod1 : (∏ q : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q },
        (expMeasure 1) (s q)) = (expMeasure 1) (s ⟨q₀, not_not.mpr rfl⟩) :=
      Finset.prod_eq_single (⟨q₀, not_not.mpr rfl⟩ :
          { q : Fin p.numPlayers × Fin p.numLocks // ¬P q })
        (fun ⟨q, hq⟩ _ hqq ↦ by have hq2 := not_not.mp hq; subst hq2; exact absurd rfl hqq)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    exact hprod1.symm
  have hz_indep : ∀ (ω_rest : { q // P q } → ℝ) (x : ℝ),
      decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self x)) =
        decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)) := fun ω_rest x ↦ by
    have hcoord : ∀ (m' : Fin p.numPlayers) (l' : Fin p.numLocks), l'.1 < m + 1 →
        e.symm (ω_rest, e_self x) (m', l') = e.symm (ω_rest, e_self 0) (m', l') := by
      intro m' l' hl'
      have hne : (m', l') ≠ q₀ := fun h ↦ by
        have hl_eq : l' = ⟨m + 1, hm_lt⟩ := (Prod.ext_iff.mp h).2
        rw [hl_eq] at hl'; exact Nat.lt_irrefl _ hl'
      simp [e, P, hne]
    have hrec : ∀ k' ≤ m + 1, decisionStateProcess p i π k' (e.symm (ω_rest, e_self x)) =
        decisionStateProcess p i π k' (e.symm (ω_rest, e_self 0)) := by
      intro k' hk'; induction k' with
      | zero => rfl
      | succ k' ih' =>
        cases k' with
        | zero =>
          rw [decisionStateProcess_one, decisionStateProcess_one]
          have hs0 : ∀ r, stageZeroContact p r π (e.symm (ω_rest, e_self x)) =
              stageZeroContact p r π (e.symm (ω_rest, e_self 0)) := fun r ↦ by
            rw [stageZeroContact_def, stageZeroContact_def]; split_ifs with h0
            exacts [congr_arg _ (hcoord r ⟨0, h0⟩ (Nat.succ_pos m)), rfl]
          simp_rw [hs0]
        | succ k' =>
          have hk'' : k' + 1 < p.numLocks := lt_of_lt_of_le (Nat.lt_of_succ_le hk') hm_lt.le
          rw [decisionStateProcess_succ_succ_eq hp i π hk'',
            decisionStateProcess_succ_succ_eq hp i π hk'', ih' (Nat.le_of_succ_le hk')]
          split_ifs
          · rw [hcoord i ⟨k' + 1, hk''⟩ hk']
          · rfl
    exact hrec (m + 1) le_rfl
  have hm_r := measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ
  have hint_lhs : Integrable (fun ω ↦ realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π ω +
      mtContValue p i (θ i) (m + 2) (decisionStateProcess p i π (m + 2) ω))
      (gameMeasure p.numPlayers p.numLocks) :=
    (Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2)).add
      (integrable_mtContValue hp i hθ (by omega))
  have hint_rhs := integrable_mtContValue hp i hθ (by omega : 1 ≤ m + 1)
  have h_inner_eq : ∀ (ω_rest : { q // P q } → ℝ),
      (∫ x : ℝ, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x)) +
          mtContValue p i (θ i) (m + 2)
            (decisionStateProcess p i π (m + 2) (e.symm (ω_rest, e_self x))))
        ∂(expMeasure 1)) =
      mtContValue p i (θ i) (m + 1)
        (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0))) := fun ω_rest ↦ by
    set z := decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0))
    by_cases hsuc : z.successful = true
    · have hs0 := decisionStateProcess_prevContact_nonneg hp i π (m + 1)
        (e.symm (ω_rest, e_self 0))
      have hsT := decisionStateProcess_prevContact_le_of_successful hp i π (m + 1)
        (e.symm (ω_rest, e_self 0)) hsuc
      set s := z.prevContact; set a := π i ⟨m + 1, hm_lt⟩ z
      have ha_adm : IsAdmissibleControl p i s a := (hπ i).control ⟨m + 1, hm_lt⟩ z
      have ha_eq : a = thresholdControl (p.maxRate i) s (θ i ⟨m + 1, hm_lt⟩) := by
        dsimp only [a, π]; rw [mtStrategy_apply, ite_eq_left hsuc]
      set rem := p.numLocks - (m + 2)
      have hrem_lt : rem < p.numLocks := by dsimp only [rem]; omega
      let g : ℝ → ℝ := fun t ↦ p.reward i ⟨m + 1, hm_lt⟩ + reducedSuffixAux p i (θ i) rem t
      have hfn_x : ∀ x : ℝ,
          realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x)) +
            mtContValue p i (θ i) (m + 2)
              (decisionStateProcess p i π (m + 2) (e.symm (ω_rest, e_self x))) =
          (if contactTime p.horizon s a x ≤ p.horizon then
            g (contactTime p.horizon s a x) else 0) -
            p.tradeoff * cumRate a s (min p.horizon (contactTime p.horizon s a x)) := fun x ↦ by
        rw [realizedStagePayoff_def, hz_indep ω_rest x, ite_eq_left hsuc]
        have hstep := decisionStateProcess_succ_succ_eq hp i π hm_lt (e.symm (ω_rest, e_self x))
        rw [hz_indep ω_rest x, ite_eq_left hsuc] at hstep
        have hself_x : e.symm (ω_rest, e_self x) q₀ = x := by simp [e, P, e_self]
        rw [hstep, hself_x]; dsimp only
        set τ := contactTime p.horizon s a x
        by_cases hτ : τ ≤ p.horizon
        · rw [ite_eq_left (decide_eq_true hτ), ite_eq_left hτ, mtContValue,
            ite_eq_left ⟨decide_eq_true hτ, hs0.trans (contactTime_ge_of_nonneg hsT _), hτ⟩]
          dsimp only [g, rem, s, a]; ring
        · rw [ite_eq_right (Bool.not_eq_true _ ▸ decide_eq_false hτ), ite_eq_right hτ,
            decide_eq_false hτ, mtContValue_of_false]; dsimp only [s, a]; ring
      simp_rw [hfn_x]
      obtain ⟨Kg, hKg_0⟩ := (reducedSuffixAux_props_loc hp i (hθ i) hrem_lt).1
      have hKg : LipschitzOnWith Kg g (Set.Icc s p.horizon) := by
        simpa [g] using ((LipschitzWith.const (p.reward i ⟨m + 1, hm_lt⟩)).lipschitzOnWith.add
          hKg_0).mono (Set.Icc_subset_Icc_left hs0)
      have hg_cont : ContinuousOn g (Set.Icc 0 p.horizon) :=
        continuousOn_const.add (reducedSuffixAux_props_loc hp i (hθ i) hrem_lt).2.1
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hKg.continuousOn
      have hint1 : Integrable (fun x : ℝ ↦
          if contactTime p.horizon s a x ≤ p.horizon then
            g (contactTime p.horizon s a x) else 0) (expMeasure 1) := by
        refine Integrable.of_bound ?_ Mg (ae_of_all _ fun x ↦ ?_)
        · have hcp : Continuous (fun t : ℝ ↦ g (Set.projIcc s p.horizon hsT t)) :=
            (continuousOn_iff_continuous_domRestrict.mp hKg.continuousOn).comp continuous_projIcc
          have hm_ite : Measurable (fun x : ℝ ↦ if contactTime p.horizon s a x ≤ p.horizon then
              g (Set.projIcc s p.horizon hsT (min p.horizon (contactTime p.horizon s a x)))
              else 0) := Measurable.ite
            (measurableSet_le (measurable_contactTime p.horizon s a) measurable_const)
            (hcp.measurable.comp (measurable_const.min (measurable_contactTime p.horizon s a)))
            measurable_const
          refine hm_ite.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ ?_)
          dsimp only; by_cases hle : contactTime p.horizon s a x ≤ p.horizon
          · rw [ite_eq_left hle, ite_eq_left hle, min_eq_right hle,
              Set.projIcc_of_mem hsT ⟨contactTime_ge_of_nonneg hsT _, hle⟩]
          · rw [ite_eq_right hle, ite_eq_right hle]
        · by_cases hle : contactTime p.horizon s a x ≤ p.horizon
          · rw [ite_eq_left hle]; exact hMg _ ⟨contactTime_ge_of_nonneg hsT _, hle⟩
          · rw [ite_eq_right hle, norm_zero]; exact (abs_nonneg _).trans (hMg s ⟨le_rfl, hsT⟩)
      have hint2 : Integrable (fun x : ℝ ↦
          p.tradeoff * cumRate a s (min p.horizon (contactTime p.horizon s a x)))
          (expMeasure 1) := by
        refine Integrable.const_mul (Integrable.of_bound ?_ (p.maxRate i * p.horizon)
          (ae_of_all _ fun x ↦ ?_)) _
        · have hcp : Continuous (fun t : ℝ ↦ cumRate a s (Set.projIcc s p.horizon hsT t)) :=
            (continuousOn_iff_continuous_domRestrict.mp
              (continuousOn_cumRate hp ha_adm hsT)).comp continuous_projIcc
          have heq_proj : (fun x : ℝ ↦ cumRate a s (min p.horizon (contactTime p.horizon s a x))) =
              fun x : ℝ ↦ cumRate a s (Set.projIcc s p.horizon hsT
                (min p.horizon (contactTime p.horizon s a x))) := funext fun x ↦ by
            rw [Set.projIcc_of_mem hsT
              ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩]
          exact heq_proj ▸ (hcp.measurable.comp
            (measurable_const.min (measurable_contactTime p.horizon s a))).aestronglyMeasurable
        · have hm : min p.horizon (contactTime p.horizon s a x) ∈ Set.Icc s p.horizon :=
            ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩
          rw [Real.norm_of_nonneg
            (cumRate_nonneg hm.1 fun u hu ↦ ha_adm.nonneg ⟨hu.1, hu.2.trans hm.2⟩)]
          have hsub := cumRate_sub_le le_rfl hm.1 (ha_adm.intervalIntegrable le_rfl hm.1 hm.2)
            fun u hu ↦ ha_adm.le_maxRate ⟨hu.1, hu.2.trans hm.2⟩
          rw [cumRate_self, sub_zero] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_left (by linarith [hm.2]) (hp.maxRate_pos i).le)
      have hcont_uIcc : ContinuousOn g (Set.uIcc s p.horizon) := by
        rw [Set.uIcc_of_le hsT]; exact hg_cont.mono (Set.Icc_subset_Icc_left hs0)
      have hint_w : IntervalIntegrable
          (fun t ↦ g t * Real.exp (-cumRate a s t) * a t) volume s p.horizon :=
        (intervalIntegrable_congr fun t _ ↦ by ring).mp
          ((intervalIntegrable_exp_neg_cumRate_mul hp hsT ha_adm).continuousOn_mul hcont_uIcc)
      have h_sub_int : (∫ t in s..p.horizon, g t * Real.exp (-cumRate a s t) * a t) -
          (∫ t in s..p.horizon, p.tradeoff * (Real.exp (-cumRate a s t) * a t)) =
          ∫ t in s..p.horizon, (g t - p.tradeoff) * a t * Real.exp (-cumRate a s t) := by
        rw [← intervalIntegral.integral_sub hint_w
          ((intervalIntegrable_exp_neg_cumRate_mul hp hsT ha_adm).const_mul p.tradeoff)]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [integral_sub hint1 hint2, integral_indicator_contactTime_of_lipschitz hp hsT ha_adm hKg,
        integral_const_mul,
        integral_min_contactTime_of_lipschitz hp hsT ha_adm (lipschitzOnWith_cumRate hp ha_adm hsT),
        ← expectedCost_def, expectedCost_eq_one_sub_exp hsT ha_adm,
        ← integral_exp_neg_cumRate_mul hsT ha_adm, ← intervalIntegral.integral_const_mul,
        h_sub_int, ← stageControlObjective_zero_eq hsT (hp.maxRate_pos i).le
          (hg_cont.mono (Set.Icc_subset_Icc_left hs0))
          ((isStageAdmissibleControl_iff_isAdmissibleControl i s a).mpr ha_adm),
        ha_eq, ← reducedStageIntegral_eq_stageControlObjective hs0 hsT (hθ i ⟨m + 1, hm_lt⟩).2
          (hp.maxRate_pos i).le hg_cont]
      have hk_lt : p.numLocks - (rem + 1) < p.numLocks := by dsimp only [rem]; omega
      rw [mtContValue, ite_eq_left ⟨hsuc, hs0, hsT⟩,
        show p.numLocks - (m + 1) = rem + 1 by dsimp only [rem]; omega,
        reducedSuffixAux_succ, dite_eq_left hk_lt]
      dsimp only [g, s]; rw [show (⟨p.numLocks - (rem + 1), hk_lt⟩ : Fin p.numLocks) =
        ⟨m + 1, hm_lt⟩ from Fin.ext (by dsimp only [rem]; omega)]
    · have hz_false : z = ⟨false, z.prevContact⟩ :=
        DecisionState.ext (Bool.eq_false_iff.mpr hsuc) rfl
      have hfn_x : ∀ x : ℝ,
          realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x)) +
            mtContValue p i (θ i) (m + 2)
              (decisionStateProcess p i π (m + 2) (e.symm (ω_rest, e_self x))) = 0 := fun x ↦ by
        rw [realizedStagePayoff_def, hz_indep ω_rest x, ite_eq_right hsuc]
        have hstep := decisionStateProcess_succ_succ_eq hp i π hm_lt (e.symm (ω_rest, e_self x))
        rw [hz_indep ω_rest x, ite_eq_right hsuc] at hstep
        rw [hstep, mtContValue_of_false, add_zero]
      simp_rw [hfn_x, integral_zero]; rw [hz_false, mtContValue_of_false]
  have hrew_both : ∀ g : GameSampleSpace p.numPlayers p.numLocks → ℝ,
      Integrable g (gameMeasure p.numPlayers p.numLocks) →
      (∫ ω, g ω ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω_rest : { q // P q } → ℝ, (∫ x : ℝ, g (e.symm (ω_rest, e_self x)) ∂(expMeasure 1))
          ∂(Measure.pi fun _ : { q // P q } ↦ expMeasure 1) := fun g hg_int ↦ by
    have hg_prod := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa [gameMeasure_def] using hg_int)
    rw [gameMeasure_def, ← hmp.symm.integral_comp' g]
    change (∫ z, (g ∘ e.symm) z ∂_) = _; rw [integral_prod _ hg_prod]
    refine integral_congr_ae (ae_of_all _ fun ω_rest ↦ ?_)
    simp only [Function.comp_apply]; rw [← hmp_self.integral_comp']
  rw [hrew_both _ hint_lhs, hrew_both _ hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun ω_rest ↦ ?_)
  dsimp only; rw [h_inner_eq ω_rest]
  rw [show (fun x : ℝ ↦ mtContValue p i (θ i) (m + 1)
      (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self x)))) =
      fun _ ↦ mtContValue p i (θ i) (m + 1)
        (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0))) from
    funext fun x ↦ by rw [hz_indep ω_rest x], integral_const, probReal_univ, one_smul]

private lemma suffix_realized_eq_mtContValue {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ} (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    let π := fun m ↦ mtStrategy p m (θ m)
    (∑ k ∈ Finset.Ico 1 p.numLocks,
        if hk : k < p.numLocks then
          ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
        else 0) =
      ∫ ω, mtContValue p i (θ i) 1 (decisionStateProcess p i π 1 ω)
        ∂(gameMeasure p.numPlayers p.numLocks) := by
  intro π
  have _ := instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hπ : ∀ m, IsAdmissibleStrategy p m (π m) :=
    fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
  have hrec : ∀ (n : ℕ) (hn : n + 1 ≤ p.numLocks),
      (∑ k ∈ Finset.Ico 1 (n + 1), if hk : k < p.numLocks then
          ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks) else 0) +
        (∫ ω, mtContValue p i (θ i) (n + 1) (decisionStateProcess p i π (n + 1) ω)
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, mtContValue p i (θ i) 1 (decisionStateProcess p i π 1 ω)
          ∂(gameMeasure p.numPlayers p.numLocks) := by
    intro n; induction n with
    | zero => intro _; rw [zero_add, Finset.Ico_self, Finset.sum_empty, zero_add]
    | succ m ih =>
      intro hn; have hm_lt : m + 1 < p.numLocks := by omega
      have ih' := ih (by omega); have hstep := single_stage_mt_eq hp i m hm_lt hθ
      dsimp only at hstep
      have hm_r := measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ
      rw [integral_add (Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2))
        (integrable_mtContValue hp i hθ (by omega : 1 ≤ m + 2))] at hstep
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), dite_eq_left hm_lt]; linarith
  have hfull := hrec (p.numLocks - 1) (by have := hp.numLocks_pos; omega)
  rw [show p.numLocks - 1 + 1 = p.numLocks by have := hp.numLocks_pos; omega] at hfull
  simpa only [mtContValue_of_ge p i (θ i) le_rfl, integral_zero, add_zero] using hfull

private lemma expMeasure_Ioo_pos {r : ℝ} (hr : 0 < r) : 0 < (expMeasure 1) (Set.Ioo 0 r) := by
  by_contra hnot
  have h0 : (expMeasure 1) (Set.Ioo 0 r) = 0 := le_antisymm (not_lt.mp hnot) bot_le
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 r ∪ Set.Ioi (r / 2) := fun x hx ↦
    (lt_or_ge x r).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr (show r / 2 < x by linarith))
  have hle : (expMeasure 1) (Set.Ioi (0 : ℝ)) ≤
      (expMeasure 1) (Set.Ioo 0 r) + (expMeasure 1) (Set.Ioi (r / 2)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [h0, zero_add, measure_Ioi_expMeasure one_pos 0, measure_Ioi_expMeasure one_pos (r / 2),
    ite_eq_left le_rfl, ite_eq_left (half_pos hr).le, mul_zero, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, one_mul] at hle
  have hexp_lt : ENNReal.ofReal (Real.exp (-(r / 2))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact not_le.mpr hexp_lt hle

private lemma eq_thetaOptPost_of_eq_reducedOneDimPayoff {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    (hnd : ∀ k : ℕ, 1 ≤ k → k < p.numLocks →
      0 < thetaOptPost p i k ∧ lockReward p i k ≠ p.tradeoff)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ} (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    (hpos0 : 0 < θ i ⟨0, hp.numLocks_pos⟩)
    (heq : reducedPayoff p i θ =
      reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩)) :
    ∀ k : Fin p.numLocks, 1 ≤ k.1 → θ i k = thetaOptPost p i k.1 := by
  let θ_opt := Function.update θ i
    (fun k ↦ if k.1 = 0 then θ i ⟨0, hp.numLocks_pos⟩ else thetaOptPost p i k.1)
  have hθ_opt_mem : ∀ m, θ_opt m ∈ reducedStrategySet p m := fun m ↦ by
    by_cases hm : m = i
    · subst hm; intro k; dsimp only [θ_opt]; rw [Function.update_self]; split_ifs
      exacts [hθ m ⟨0, hp.numLocks_pos⟩, thetaOptPost_mem_Icc hp m k.1]
    · dsimp only [θ_opt]; rw [Function.update_of_ne hm]; exact hθ m
  have hθ_opt_post : ∀ k : Fin p.numLocks, 1 ≤ k.1 → θ_opt i k = thetaOptPost p i k.1 :=
    fun k hk ↦ by dsimp only [θ_opt]; rw [Function.update_self]; exact ite_eq_right (by omega)
  have hθ_opt_zero : ∀ m, θ_opt m ⟨0, hp.numLocks_pos⟩ = θ m ⟨0, hp.numLocks_pos⟩ := fun m ↦ by
    by_cases hm : m = i
    · subst hm; dsimp only [θ_opt]; rw [Function.update_self]; exact ite_eq_left rfl
    · dsimp only [θ_opt]; rw [Function.update_of_ne hm]
  have hopt_pay : reducedPayoff p i θ_opt =
      reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
    rw [reducedPayoff_eq_reducedOneDimPayoff_of_post hp i hθ_opt_mem hθ_opt_post]
    simp_rw [hθ_opt_zero]
  let π := fun m ↦ mtStrategy p m (θ m); let π_opt := fun m ↦ mtStrategy p m (θ_opt m)
  have hπ : ∀ m, IsAdmissibleStrategy p m (π m) :=
    fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
  have _ := isProbabilityMeasure_expMeasure one_pos
  have _ := instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hd1 : ∀ ω, decisionStateProcess p i π 1 ω = decisionStateProcess p i π_opt 1 ω := fun ω ↦ by
    have hs0 : ∀ m, stageZeroContact p m π ω = stageZeroContact p m π_opt ω := fun m ↦ by
      rw [stageZeroContact_def, stageZeroContact_def, dite_eq_left hp.numLocks_pos,
        dite_eq_left hp.numLocks_pos]
      dsimp only [π, π_opt]; rw [mtStrategy_apply, mtStrategy_apply,
        ite_eq_left initialState_successful, ite_eq_left initialState_successful, hθ_opt_zero m]
    rw [decisionStateProcess_one, decisionStateProcess_one]; simp_rw [hs0]
  have h0_eq : ∀ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω =
      realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π_opt ω := fun ω ↦ by
    have ha0 : π i ⟨0, hp.numLocks_pos⟩ initialState =
        π_opt i ⟨0, hp.numLocks_pos⟩ initialState := by
      dsimp only [π, π_opt]; rw [mtStrategy_apply, mtStrategy_apply,
        ite_eq_left initialState_successful, ite_eq_left initialState_successful, hθ_opt_zero i]
    rw [realizedStagePayoff_def, realizedStagePayoff_def]
    dsimp only; rw [decisionStateProcess_zero, decisionStateProcess_zero, hd1 ω, ha0]
  have hsplit_gen : ∀ (φ : Fin p.numPlayers → Fin p.numLocks → ℝ),
      (∀ m, φ m ∈ reducedStrategySet p m) → reducedPayoff p i φ =
        (∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ (fun m ↦ mtStrategy p m (φ m)) ω
            ∂(gameMeasure p.numPlayers p.numLocks)) +
          ∫ ω, mtContValue p i (φ i) 1
              (decisionStateProcess p i (fun m ↦ mtStrategy p m (φ m)) 1 ω)
            ∂(gameMeasure p.numPlayers p.numLocks) := fun φ hφ ↦ by
    rw [← suffix_realized_eq_mtContValue hp i hφ, reducedPayoff_def, acquisitionGamePayoff_def,
      integral_finsetSum, Finset.sum_fin_eq_sum_range (β := ℝ)]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.numLocks_pos),
        dite_eq_left hp.numLocks_pos, show (Finset.range p.numLocks).erase 0 =
          Finset.Ico 1 p.numLocks from by ext k; simp [Finset.mem_Ico]; omega]
    · intro k _; have h := measurable_and_bound_realizedStagePayoff hp i k
        (fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨φ m, hφ m, rfl⟩)
      exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)
  have htail_eq :
      (∫ ω, mtContValue p i (θ i) 1 (decisionStateProcess p i π 1 ω)
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π 1 ω)
          ∂(gameMeasure p.numPlayers p.numLocks) := by
    have hs1 := hsplit_gen θ hθ; have hs2 := hsplit_gen θ_opt hθ_opt_mem
    have h0_int : (∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π_opt ω
          ∂(gameMeasure p.numPlayers p.numLocks) := integral_congr_ae (ae_of_all _ h0_eq)
    have h1_int : (∫ ω, mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π_opt 1 ω)
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π 1 ω)
          ∂(gameMeasure p.numPlayers p.numLocks) :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hd1 ω])
    change reducedPayoff p i θ = _ at hs1
    change reducedPayoff p i θ_opt = _ at hs2; linarith
  have hrem : p.numLocks - 1 < p.numLocks := by have := hp.numLocks_pos; omega
  have hprops := reducedSuffixAux_props_loc hp i (hθ i) hrem
  have hθ_opt_val : ∀ t ∈ Set.Icc 0 p.horizon,
      reducedSuffixAux p i (θ_opt i) (p.numLocks - 1) t = barUpsilon p i 1 t :=
    (reducedSuffixAux_props_loc hp i (hθ_opt_mem i) hrem).2.2.2 hθ_opt_post
  have hdiff0 : reducedSuffixAux p i (θ i) (p.numLocks - 1) 0 = barUpsilon p i 1 0 := by
    by_contra hne0
    have hle0 : reducedSuffixAux p i (θ i) (p.numLocks - 1) 0 ≤ barUpsilon p i 1 0 := by
      rw [barUpsilon_def]; exact hprops.2.2.1 0 ⟨le_rfl, hp.horizon_nonneg⟩
    have hlt0 : 0 < barUpsilon p i 1 0 - reducedSuffixAux p i (θ i) (p.numLocks - 1) 0 :=
      sub_pos.mpr (lt_of_le_of_ne hle0 hne0)
    let Δ : ℝ → ℝ := fun t ↦ barUpsilon p i 1 t - reducedSuffixAux p i (θ i) (p.numLocks - 1) t
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousWithinAt_iff.mp
      (((continuousOn_barUpsilon hp i 1).sub hprops.2.1) 0 ⟨le_rfl, hp.horizon_nonneg⟩)
      (Δ 0 / 2) (half_pos hlt0)
    set δ := min (δ₁ / 2) (θ i ⟨0, hp.numLocks_pos⟩)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hpos0
    have hδ_le_T : δ ≤ p.horizon := (min_le_right _ _).trans (hθ i ⟨0, hp.numLocks_pos⟩).2
    let S_coord : Fin p.numPlayers × Fin p.numLocks → Set ℝ := fun q ↦
      if q = (i, ⟨0, hp.numLocks_pos⟩) then Set.Ioo 0 (p.maxRate i * δ)
      else if q.2.1 = 0 then Set.Ioi (p.maxRate q.1 * p.horizon) else Set.univ
    let E : Set (GameSampleSpace p.numPlayers p.numLocks) := Set.pi Set.univ S_coord
    have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun q ↦ by
      dsimp only [S_coord]; split_ifs
      exacts [measurableSet_Ioo, measurableSet_Ioi, MeasurableSet.univ]
    have hE_pos : 0 < (gameMeasure p.numPlayers p.numLocks).real E := by
      have hmeas_ne : (gameMeasure p.numPlayers p.numLocks) E ≠ 0 := by
        rw [gameMeasure_def, Measure.pi_pi]
        refine Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
        dsimp only [S_coord]; split_ifs
        · exact (expMeasure_Ioo_pos (mul_pos (hp.maxRate_pos i) hδ_pos)).ne'
        · rw [measure_Ioi_expMeasure one_pos,
            ite_eq_left (mul_nonneg (hp.maxRate_pos q.1).le hp.horizon_nonneg), one_mul]
          exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        · rw [measure_univ]; exact one_ne_zero
      rw [measureReal_def]; exact ENNReal.toReal_pos hmeas_ne (measure_ne_top _ _)
    let F : GameSampleSpace p.numPlayers p.numLocks → ℝ := fun ω ↦
      mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π 1 ω) -
        mtContValue p i (θ i) 1 (decisionStateProcess p i π 1 ω)
    have hint1 := integrable_mtContValue hp i hθ le_rfl
    have hm2 := measurable_and_bound_mtContValue hp i hθ_opt_mem (k := 1) le_rfl
    have hint2 : Integrable (fun ω ↦
        mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π 1 ω))
        (gameMeasure p.numPlayers p.numLocks) := by
      have hm_2' : Measurable (fun ω ↦
          mtContValue p i (θ_opt i) 1 (decisionStateProcess p i π 1 ω)) := by
        simpa only [hd1] using hm2.1
      exact Integrable.of_bound hm_2'.aestronglyMeasurable hm2.2.choose
        (ae_of_all _ fun ω ↦ by simpa only [hd1] using hm2.2.choose_spec ω)
    have hF_int : Integrable F (gameMeasure p.numPlayers p.numLocks) := hint2.sub hint1
    have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦ by
      dsimp only [F, mtContValue]; split_ifs with h
      · rw [hθ_opt_val _ ⟨h.2.1, h.2.2⟩, barUpsilon_def]
        exact sub_nonneg.mpr (hprops.2.2.1 _ ⟨h.2.1, h.2.2⟩)
      · rw [sub_self]
    have hF_int_zero : ∫ ω, F ω ∂(gameMeasure p.numPlayers p.numLocks) = 0 := by
      rw [integral_sub hint2 hint1, htail_eq, sub_self]
    have hF_on_E : ∀ ω ∈ E, Δ 0 / 2 ≤ F ω := fun ω hω ↦ by
      have hmem_i := hω (i, ⟨0, hp.numLocks_pos⟩) (Set.mem_univ _)
      dsimp only [S_coord] at hmem_i; rw [ite_eq_left rfl] at hmem_i
      have hcum_i : cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0 δ = p.maxRate i * δ := by
        dsimp only [π]
        rw [mtStrategy_apply, ite_eq_left initialState_successful, initialState_prevContact,
          cumRate_thresholdControl_of_le hδ_pos.le (hθ i ⟨0, hp.numLocks_pos⟩).1,
          min_eq_left (min_le_right _ _), sub_zero]
      have hτi_lt : stageZeroContact p i π ω < δ := by
        rw [stageZeroContact_def, dite_eq_left hp.numLocks_pos]
        exact (contactTime_lt_iff hp hp.horizon_nonneg
          ((hπ i).control ⟨0, hp.numLocks_pos⟩ initialState) ⟨hδ_pos, hδ_le_T⟩ _).mpr
          (hcum_i ▸ hmem_i.2)
      have hτi_0 : 0 ≤ stageZeroContact p i π ω := by
        rw [stageZeroContact_def, dite_eq_left hp.numLocks_pos]
        exact contactTime_ge_of_nonneg hp.horizon_nonneg _
      have hτi_lt_T := lt_of_lt_of_le hτi_lt hδ_le_T
      have hopp_gt : ∀ m ∈ Finset.univ.erase i,
          stageZeroContact p i π ω < stageZeroContact p m π ω := fun m hm ↦ by
        have hmem_m := hω (m, ⟨0, hp.numLocks_pos⟩) (Set.mem_univ _)
        dsimp only [S_coord] at hmem_m
        have hne_q : (m, (⟨0, hp.numLocks_pos⟩ : Fin p.numLocks)) ≠
            (i, ⟨0, hp.numLocks_pos⟩) := fun h ↦ (Finset.mem_erase.mp hm).1 (Prod.ext_iff.mp h).1
        rw [ite_eq_right hne_q, ite_eq_left rfl] at hmem_m
        have hcum_m : cumRate (π m ⟨0, hp.numLocks_pos⟩ initialState) 0 p.horizon ≤
            p.maxRate m * p.horizon := by
          dsimp only [π]
          rw [mtStrategy_apply, ite_eq_left initialState_successful, initialState_prevContact,
            cumRate_thresholdControl_of_le hp.horizon_nonneg (hθ m ⟨0, hp.numLocks_pos⟩).1,
            sub_zero]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hp.maxRate_pos m).le
        have hnot_le : ¬ stageZeroContact p m π ω ≤ p.horizon := by
          rw [stageZeroContact_def, dite_eq_left hp.numLocks_pos,
            contactTime_le_horizon_iff hp hp.horizon_nonneg
              ((hπ m).control ⟨0, hp.numLocks_pos⟩ initialState)]
          linarith [show p.maxRate m * p.horizon < ω (m, ⟨0, hp.numLocks_pos⟩) from hmem_m]
        exact lt_trans hτi_lt_T (lt_of_not_ge hnot_le)
      have hsuc1 : (decisionStateProcess p i π 1 ω).successful = true := by
        rw [decisionStateProcess_one]; exact decide_eq_true ⟨hτi_lt_T.le, hopp_gt⟩
      have hprev1 : (decisionStateProcess p i π 1 ω).prevContact = stageZeroContact p i π ω := rfl
      have hs_mem : (decisionStateProcess p i π 1 ω).prevContact ∈ Set.Icc 0 p.horizon :=
        ⟨hprev1 ▸ hτi_0, hprev1 ▸ hτi_lt_T.le⟩
      have hF_eq : F ω = Δ (decisionStateProcess p i π 1 ω).prevContact := by
        dsimp only [F, mtContValue, Δ]
        rw [ite_eq_left ⟨hsuc1, hs_mem.1, hs_mem.2⟩, ite_eq_left ⟨hsuc1, hs_mem.1, hs_mem.2⟩,
          hθ_opt_val _ hs_mem]
      rw [hF_eq]
      have hdist : dist (decisionStateProcess p i π 1 ω).prevContact 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_mem.1, hprev1]
        exact hτi_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
      have hball := hδ₁_ball hs_mem hdist
      rw [Real.dist_eq] at hball
      change |Δ (decisionStateProcess p i π 1 ω).prevContact - Δ 0| < Δ 0 / 2 at hball
      linarith [(abs_sub_lt_iff.mp hball).2]
    have hlow : (Δ 0 / 2) * (gameMeasure p.numPlayers p.numLocks).real E ≤
        ∫ ω in E, F ω ∂(gameMeasure p.numPlayers p.numLocks) := by
      have hconst : (Δ 0 / 2) * (gameMeasure p.numPlayers p.numLocks).real E =
          ∫ _ in E, (Δ 0 / 2) ∂(gameMeasure p.numPlayers p.numLocks) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hF_int.integrableOn hE_meas hF_on_E
    have hle_tot := setIntegral_le_integral (s := E) hF_int (ae_of_all _ hF_nn)
    linarith [mul_pos (half_pos hlt0) hE_pos]
  exact Thm_Upsilon_two_unique hp i le_rfl hnd (hθ i) hdiff0

/-- Sharp existence and uniqueness of pure Nash equilibrium in the reduced game $G$:
whenever $M > 1$, every post-lock-0 reward exceeds the trade-off parameter ($c_{k+1}^i > \nu$ for
all $1 \le k < M$ and all $i$), and $c_1^i + \Upsilon_2^{i*}(0) > \nu$ for every player $i$,
`nashEquilibriumThresholds p` is the unique pure Nash equilibrium of the reduced game $G$. -/
theorem thm_unique_NE {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (hM : 1 < p.numLocks)
    (hrew : ∀ i (k : ℕ), 1 ≤ k → k < p.numLocks → p.tradeoff < lockReward p i k)
    (h0 : ∀ i, p.tradeoff < lockZeroGrossValue p i 0)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) :
    IsReducedGameNashEquilibrium p θ ↔ θ = nashEquilibriumThresholds p := by
  constructor
  · intro hθ
    have hθ_ne := hθ; rw [isReducedGameNashEquilibrium_iff_forall_bestResponse] at hθ_ne
    have hθ_mem : ∀ m, θ m ∈ reducedStrategySet p m := fun m ↦ (hθ_ne m).1
    obtain ⟨h0_eq, hpay_eq⟩ := lockZeroThresholds_eq_of_strictAntiOn hp
      (fun i ↦ strictAntiOn_lockZeroGrossValue_of_reward_gt hp i hM (hrew i 1 le_rfl hM)) hθ
    have hpos0 : ∀ i, 0 < θ i ⟨0, hp.numLocks_pos⟩ := fun i ↦ by
      have hfp := isLockZeroFixedPoint_lockZeroEquilibriumThresholds hp
      rw [congr_fun h0_eq i]; by_contra hle0
      have hzero : lockZeroEquilibriumThresholds p i = 0 :=
        le_antisymm (not_lt.mp hle0) (hfp.1 i).1
      have hle_ν := optimalStageThreshold_spec_of_lt hp.horizon_nonneg
        (continuousOn_lockZeroMarginalWeight hp i (lockZeroEquilibriumThresholds p))
        (by rw [← lockZeroBestResponseMap_def, ← hfp.2 i, hzero]; exact hp.horizon_pos)
      rw [← lockZeroBestResponseMap_def, ← hfp.2 i, hzero,
        lockZeroMarginalWeight_zero i (fun m ↦ (hfp.1 m).1)] at hle_ν
      exact not_le.mpr (h0 i) hle_ν
    have hpost : ∀ i (k : Fin p.numLocks), 1 ≤ k.1 → θ i k = thetaOptPost p i k.1 := fun i ↦
      eq_thetaOptPost_of_eq_reducedOneDimPayoff hp i (fun k hk1 hk_lt ↦
        ⟨(thetaOptPost_eq_horizon_of_reward_gt hp i k (hrew i k hk1 hk_lt)).symm ▸ hp.horizon_pos,
          (hrew i k hk1 hk_lt).ne'⟩) hθ_mem (hpos0 i) (hpay_eq i)
    ext i k
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, hp.numLocks_pos⟩ from Fin.ext hk0, congr_fun h0_eq i,
        nashEquilibriumThresholds, equilibriumThresholdProfile_zero]
    · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
      rw [hpost i k hk1, nashEquilibriumThresholds, equilibriumThresholdProfile_of_pos _ _ _ hk1]
  · rintro rfl; exact (thm_unique_NE_existence hp).2.2.1

end Papers.arxiv_2009_02053

end
