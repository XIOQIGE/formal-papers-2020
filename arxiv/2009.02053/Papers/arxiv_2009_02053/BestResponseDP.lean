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

public import Papers.arxiv_2009_02053.BellmanVerification

/-!
# Best-Response Characterization: Threshold Policies, Coincidence, and $MT$-Optimality

This module formalizes best-response existence for threshold ($T$-) and $M$-thresholds ($MT$-)
policies, time-coincidence of optimal stage controls, and finite open-loop generators of optimal
feedback strategies for `arXiv:2009.02053v1`.

## Main declarations

- `dpOptimalThreshold` and `dpOptimalMTStrategy`: stagewise optimal thresholds
  $\theta_k^{i*}(\pi^{-i})$ and the resulting $M$-thresholds ($MT$) strategy.
- `dpValueFun_eq_sSup_acquisitionGamePayoff`: exact supremum characterization of $v_0^i((1, 0))$
  over `admissibleStrategySet p i`.
- **Theorem 1 (`Thm_threshold_policy`)**: existence of an optimal threshold ($T$-) best response
  for every player against any admissible opponent profile.
- **Theorem 4 (`theoerem_coincidence`)**: time-coincidence of optimal stage controls
  $a_{\mathrm{opt}, t}(s) = a_{\mathrm{opt}, \tau}(s)$ for all $s \in [\tau, T]$ whenever
  $0 \le t \le \tau \le T$.
- **Corollary 5 (`cor_finite_collection`)**: generation of an optimal feedback policy from the
  finite collection of $M$ open-loop threshold policies $\Gamma_{\theta_k^{i*}; 0}$.
- **Theorem 2 (`thm_monotonocity_of_thrshold`)**: existence of an optimal $M$-thresholds ($MT$-)
  best response for every player.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Sections 2–3: Theorem 1 (`CDC_Partial_2M_Locks.tex:272-277`),
  Theorem 2 (`CDC_Partial_2M_Locks.tex:281-284`), Theorem 4 (`CDC_Partial_2M_Locks.tex:488-493`),
  and Corollary 5 (`CDC_Partial_2M_Locks.tex:527-537`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Stagewise Optimal Thresholds and $MT$-Strategy Best Response -/

/-- Optimal switching threshold $\theta_k^{i*}(\pi^{-i})$ for player `i` at stage `k` against
opponent strategy profile `π`. -/
noncomputable def dpOptimalThreshold (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℝ :=
  optimalStageThreshold (dpWeight p i k π) p.tradeoff p.horizon

/-- Definitional unfolding of `dpOptimalThreshold`. -/
theorem dpOptimalThreshold_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpOptimalThreshold p i k π = optimalStageThreshold (dpWeight p i k π) p.tradeoff p.horizon :=
  rfl

theorem dpOptimalThreshold_mem_Icc {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpOptimalThreshold p i k π ∈ Set.Icc 0 p.horizon :=
  optimalStageThreshold_mem_Icc hp.horizon_nonneg

/-- Optimal $M$-thresholds ($MT$-) best-response strategy for player `i` against `π`. -/
noncomputable def dpOptimalMTStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : PlayerStrategy p.numLocks :=
  mtStrategy p i (fun k ↦ dpOptimalThreshold p i k.1 π)

/-- Definitional unfolding of `dpOptimalMTStrategy`. -/
theorem dpOptimalMTStrategy_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpOptimalMTStrategy p i π = mtStrategy p i (fun k ↦ dpOptimalThreshold p i k.1 π) :=
  rfl

theorem isMTStrategy_dpOptimalMTStrategy {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    IsMTStrategy p i (dpOptimalMTStrategy p i π) :=
  ⟨fun k ↦ dpOptimalThreshold p i k.1 π, fun k ↦ dpOptimalThreshold_mem_Icc hp i k.1 π, rfl⟩

theorem isStageOptimalStrategy_dpOptimalMTStrategy {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    IsStageOptimalStrategy p i π (dpOptimalMTStrategy p i π) := by
  refine ⟨(isMTStrategy_dpOptimalMTStrategy hp i π).isAdmissibleStrategy hp, fun k s hs ↦ ?_⟩
  rw [dpOptimalMTStrategy_def, mtStrategy_apply]
  dsimp only
  rw [ite_eq_left rfl, dpOptimalThreshold_def]
  exact isOptimalStageControl_thresholdControl hs.1 hs.2 (hp.maxRate_pos i).le
    (continuousOn_dpWeight hp i k.1 hπ) (antitoneOn_dpWeight hp i k.1 hπ) 0

/-- Dynamic programming value function supremum identity: for any valid game, player `i`, and
admissible profile $\pi$,
$$v_0^i((1, 0); \pi^{-i}) = \sup_{\sigma \in S^i} \phi^i(\sigma, \pi^{-i}).$$ -/
theorem dpValueFun_eq_sSup_acquisitionGamePayoff {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    dpValueFun p i 0 initialState π =
      sSup { r : ℝ | ∃ σ, IsAdmissibleStrategy p i σ ∧
        r = acquisitionGamePayoff p i (Function.update π i σ) } := by
  let S : Set ℝ := { r : ℝ | ∃ σ, IsAdmissibleStrategy p i σ ∧
    r = acquisitionGamePayoff p i (Function.update π i σ) }
  have hS_bdd : BddAbove S := by
    refine ⟨dpValueFun p i 0 initialState π, ?_⟩
    rintro r ⟨σ, hσ, rfl⟩
    exact acquisitionGamePayoff_le_dpValueFun hp i hπ hσ
  have hopt := isStageOptimalStrategy_dpOptimalMTStrategy hp i hπ
  apply le_antisymm
  · rw [← acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal hp i hπ hopt]
    exact le_csSup hS_bdd ⟨dpOptimalMTStrategy p i π, hopt.1, rfl⟩
  · refine csSup_le ⟨_, ⟨dpOptimalMTStrategy p i π, hopt.1, rfl⟩⟩ ?_
    rintro r ⟨σ, hσ, rfl⟩
    exact acquisitionGamePayoff_le_dpValueFun hp i hπ hσ

/-- `dpOptimalMTStrategy p i π` is a full-game best response for player `i` against `π`. -/
theorem isFullGameBestResponse_dpOptimalMTStrategy {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    IsFullGameBestResponse p i π (dpOptimalMTStrategy p i π) := by
  have hopt := isStageOptimalStrategy_dpOptimalMTStrategy hp i hπ
  refine ⟨hopt.1, fun σ hσ ↦ ?_⟩
  rw [acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal hp i hπ hopt]
  exact acquisitionGamePayoff_le_dpValueFun hp i hπ hσ

/-! ### Threshold, $MT$-Strategy, Time-Coincidence, and Finite-Generator Best Responses -/

/-- Existence of a threshold ($T$-) best response: against any admissible opponent strategy profile
$\pi^{-i}$, player `i` admits a best response that is a threshold policy. -/
theorem Thm_threshold_policy {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ σ, IsThresholdStrategy p i σ ∧ IsFullGameBestResponse p i π σ :=
  ⟨dpOptimalMTStrategy p i π,
    (isMTStrategy_dpOptimalMTStrategy hp i π).isThresholdStrategy,
    isFullGameBestResponse_dpOptimalMTStrategy hp i hπ⟩

/-- Optimality of $M$-thresholds ($MT$-) policies: for any player `i` and admissible opponent
strategy profile $\pi^{-i}$, there exists a state-independent $M$-thresholds policy
$\sigma \in S_{MT}^i$ that is a full-game best response to $\pi^{-i}$. -/
theorem thm_monotonocity_of_thrshold {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ σ, IsMTStrategy p i σ ∧ IsFullGameBestResponse p i π σ :=
  ⟨dpOptimalMTStrategy p i π,
    isMTStrategy_dpOptimalMTStrategy hp i π,
    isFullGameBestResponse_dpOptimalMTStrategy hp i hπ⟩

/-- Time-coincidence of optimal stage controls: for any stage $k$, initial cumulative rate
$x \in \mathbb{R}$, and $0 \le t \le \tau \le T$, the optimal open-loop threshold controls
$a_{\mathrm{opt}, t} = \Gamma_{\theta_k^{i*}; t}$ and
$a_{\mathrm{opt}, \tau} = \Gamma_{\theta_k^{i*}; \tau}$ solve the stage-$k$ optimal control
problems starting at $(t, x)$ and $(\tau, x)$ respectively, and coincide on $[\tau, T]$:
$$a_{\mathrm{opt}, t}(s) = a_{\mathrm{opt}, \tau}(s) \quad \forall s \ge \tau.$$ -/
theorem theoerem_coincidence {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : Fin p.numLocks)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ p.horizon) :
    let aOpt := fun r : ℝ ↦ thresholdControl (p.maxRate i) r (dpOptimalThreshold p i k.1 π)
    (∀ x : ℝ, IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) t p.horizon x
      (aOpt t)) ∧
    (∀ x : ℝ, IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) τ p.horizon x
      (aOpt τ)) ∧
    (∀ s : ℝ, τ ≤ s → aOpt t s = aOpt τ s) := by
  intro aOpt
  have hcont := continuousOn_dpWeight hp i k.1 hπ
  have hanti := antitoneOn_dpWeight hp i k.1 hπ
  refine ⟨fun x ↦ isOptimalStageControl_thresholdControl ht0 (htτ.trans hτT)
      (hp.maxRate_pos i).le hcont hanti x,
    fun x ↦ isOptimalStageControl_thresholdControl (ht0.trans htτ) hτT
      (hp.maxRate_pos i).le hcont hanti x,
    fun s hτs ↦ ?_⟩
  simp only [aOpt, thresholdControl_apply, htτ.trans hτs, hτs]

/-- Finite collection of `M = p.numLocks` open-loop policies
$a_{0, k}^i = \Gamma_{\theta_k^{i*}; 0}$ starting at time `0`. -/
noncomputable def finiteBestResponseFamily (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (k : Fin p.numLocks) : OpenLoopPolicy :=
  thresholdControl (p.maxRate i) 0 (dpOptimalThreshold p i k.1 π)

/-- Feedback strategy constructed by truncating the finite open-loop family `a₀` at the previous
contact epoch $s = z.\mathrm{prevContact}$. -/
noncomputable def truncatedFamilyStrategy (p : AcquisitionGameParams)
    (a₀ : Fin p.numLocks → OpenLoopPolicy) : PlayerStrategy p.numLocks :=
  fun k z ↦
    if z.successful ∧ 0 ≤ z.prevContact then
      fun u ↦ if z.prevContact ≤ u then a₀ k u else 0
    else
      fun _ ↦ 0

/-- Finite open-loop generator of an optimal feedback best response: there exists a finite
collection of `p.numLocks` open-loop policies $(a_{0, k}^i)_{k=0}^{M-1}$
(`finiteBestResponseFamily p i π`) such that the truncated feedback policy
$\sigma_k(1, s)(u) = \mathbf{1}_{\{u \ge s\}} a_{0, k}^i(u)$ is admissible, stagewise optimal,
agrees with `dpOptimalMTStrategy p i π` on every state $z$ with `0 ≤ z.prevContact`, and is a
full-game best response to $\pi^{-i}$. -/
theorem cor_finite_collection {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ a₀ : Fin p.numLocks → OpenLoopPolicy,
      (∀ k, IsAdmissibleControl p i 0 (a₀ k)) ∧
      let σ := truncatedFamilyStrategy p a₀
      (∀ k z, 0 ≤ z.prevContact → σ k z = dpOptimalMTStrategy p i π k z) ∧
      IsAdmissibleStrategy p i σ ∧
      IsStageOptimalStrategy p i π σ ∧
      IsFullGameBestResponse p i π σ := by
  refine ⟨finiteBestResponseFamily p i π,
    fun k ↦ isAdmissibleControl_thresholdControl hp i 0 (dpOptimalThreshold p i k.1 π), ?_⟩
  intro σ
  have hagree : ∀ k z, 0 ≤ z.prevContact → σ k z = dpOptimalMTStrategy p i π k z := by
    intro k z hz0
    ext u
    dsimp only [σ, truncatedFamilyStrategy, finiteBestResponseFamily]
    rw [dpOptimalMTStrategy_def, mtStrategy_apply]
    by_cases hsuc : z.successful = true
    · rw [ite_eq_left ⟨hsuc, hz0⟩, ite_eq_left hsuc]
      simp only [thresholdControl_apply]
      by_cases hsu : z.prevContact ≤ u
      · have hu0 : 0 ≤ u := hz0.trans hsu
        simp [hsu, hu0]
      · simp [hsu]
    · rw [ite_eq_right (fun h ↦ hsuc h.1), ite_eq_right hsuc]
  have hadm : IsAdmissibleStrategy p i σ := by
    have hadm_mt := (isMTStrategy_dpOptimalMTStrategy hp i π).isAdmissibleStrategy hp
    refine ⟨fun k z ↦ ?_, fun k b ↦ ?_⟩
    · by_cases hz0 : 0 ≤ z.prevContact
      · rw [hagree k z hz0]
        exact hadm_mt.control k z
      · have hfn : σ k z = fun _ ↦ 0 := by
          dsimp only [σ, truncatedFamilyStrategy]
          exact ite_eq_right fun h ↦ hz0 h.2
        rw [hfn]
        exact ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, (hp.maxRate_pos i).le⟩⟩
    · cases b
      · have hfn : (fun q : ℝ × ℝ ↦ σ k ⟨false, q.1⟩ q.2) = fun _ ↦ 0 := by
          ext q; dsimp only [σ, truncatedFamilyStrategy]; simp
        rw [hfn]
        exact measurable_const
      · have hfn : (fun q : ℝ × ℝ ↦ σ k ⟨true, q.1⟩ q.2) =
            fun q ↦ if 0 ≤ q.1 then
              dpOptimalMTStrategy p i π k ⟨true, q.1⟩ q.2 else 0 := by
          ext q
          by_cases hq0 : 0 ≤ q.1
          · rw [ite_eq_left hq0, hagree k ⟨true, q.1⟩ hq0]
          · rw [ite_eq_right hq0]
            dsimp only [σ, truncatedFamilyStrategy]
            simp [hq0]
        rw [hfn]
        exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
          (hadm_mt.measurable_uncurry k true) measurable_const
  have hstage : IsStageOptimalStrategy p i π σ := by
    refine ⟨hadm, fun k s hs ↦ ?_⟩
    rw [hagree k ⟨true, s⟩ hs.1]
    exact (isStageOptimalStrategy_dpOptimalMTStrategy hp i hπ).2 k s hs
  refine ⟨hagree, hadm, hstage, ⟨hadm, fun σ' hσ' ↦ ?_⟩⟩
  rw [acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal hp i hπ hstage]
  exact acquisitionGamePayoff_le_dpValueFun hp i hπ hσ'

end Papers.arxiv_2009_02053

end
