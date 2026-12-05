module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
   Systems with Direct Links", arXiv:2012.07030 (v1), https://arxiv.org/abs/2012.07030. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07030.RandomPhase

/-!
# Sum-Rate Optimization, 4-User Geometric Benchmark, and Non-Vacuity Witnesses (Section IV)

This module formalizes Section IV of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang,
*"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems
with Direct Links"* (`arXiv:2012.07030v1`):

- Multi-user uplink sum ergodic data rate objective $R(\mathbf{\Phi}) =
  \sum_{k=1}^K R_k(\mathbf{\Phi})$ (`sumErgodicRate`, Algorithm 1, Step 3) and existence of a
  global maximizer $\theta^\star \in [0, 2\pi]^N$ (`exists_isMaxOn_sumErgodicRate`).
- The Section IV 4-user geometric simulation setup (`benchmarkUserBsDistSq`, `benchmarkAlpha`,
  `benchmarkBeta`, `benchmarkGamma`, line 298), together with exact evaluation of Theorem 1
  (`benchmarkMomentRatioErgodicRate_eq`) and existence of an optimal phase configuration
  (`benchmarkExistsIsMaxOnSumErgodicRate`).
- Explicit non-vacuity witnesses demonstrating joint satisfiability of Theorem 1 (`theorem1_uspa`),
  Corollary 3 (`pureNlosRate_gt_withoutRisRate_iff_snr_lt`), Corollary 4 USPA decorrelation
  (`tendsto_avgRandomPhaseRate_uspa_atTop`), and Corollary 5
  (`randomPhaseRate_gt_withoutRisRate_iff`).

## Main declarations

- `sumErgodicRate`, `sumErgodicRate_def`, `exists_isMaxOn_sumErgodicRate`
- `benchmarkUserBsDistSq`, `benchmarkAlpha`, `benchmarkBeta`, `benchmarkGamma`,
  `benchmarkMomentRatioErgodicRate_eq`, `benchmarkExistsIsMaxOnSumErgodicRate`
- `witness_theorem1_uspa`, `witness_corollary3_pureNlos_beats_withoutRis`,
  `witness_corollary4_uspa_decorrelation`, `witness_corollary5_randomPhase_beats_withoutRis`

## Source correspondence

- Section IV, Algorithm 1, Step 3: `sumErgodicRate`, `exists_isMaxOn_sumErgodicRate`.
- Section IV, geometric simulation parameters (line 298): `benchmarkUserBsDistSq`,
  `benchmarkAlpha`, `benchmarkBeta`, `benchmarkGamma`, `benchmarkMomentRatioErgodicRate_eq`,
  `benchmarkExistsIsMaxOnSumErgodicRate`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2012_07030

/-! ### 1. Section IV Sum-Rate Maximization Objective and Existence -/

section SumRateOptimization

variable {M N K : ℕ}

/-- Multi-user uplink sum ergodic data rate objective $R(\mathbf{\Phi}) =
\sum_{k=1}^K R_k(\mathbf{\Phi})$ in Section IV, Algorithm 1, Step 3. -/
def sumErgodicRate (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin K, approxErgodicRate M N c δ σSq ε γ p aNt hbar Φ k

theorem sumErgodicRate_def (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    sumErgodicRate M N c δ σSq ε γ p aNt hbar Φ =
      ∑ k : Fin K, approxErgodicRate M N c δ σSq ε γ p aNt hbar Φ k := by rfl

/-- **Existence of an Optimal Statistical-CSI RIS Phase-Shift Vector (Section IV, Problem
Formulation)**:
Since the compact phase-shift domain $[0, 2\pi]^N$ is nonempty and compact and the sum ergodic
rate $\theta \mapsto \sum_{k=1}^K R_k(\mathbf{\Phi}(\theta))$ is continuous whenever $\sigma^2 > 0$
and $\gamma_k > 0$, there exists an optimal phase-shift vector $\theta^\star \in [0, 2\pi]^N$
maximizing the sum ergodic rate. -/
theorem exists_isMaxOn_sumErgodicRate {M N K : ℕ} (hM : 0 < M)
    {c : Fin K → ℝ} {δ σSq : ℝ} {ε γ p : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hδ : 0 ≤ δ) (hσ : 0 < σSq)
    (hε : ∀ k, 0 ≤ ε k) (hγ : ∀ k, 0 < γ k) (hp : ∀ k, 0 ≤ p k)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) :
    ∃ θ_opt ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      IsMaxOn (fun θ : Fin N → ℝ ↦
        sumErgodicRate M N c δ σSq ε γ p aNt hbar (risConfigMatrix θ))
        (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) θ_opt := by
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi))).Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩
  have hfk (k : Fin K) : Continuous (fun θ : Fin N → ℝ ↦
      losBeamGain aNt (hbar k) (risConfigMatrix θ)) :=
    continuous_losBeamGain_risConfigMatrix aNt (hbar k)
  have hsig (k : Fin K) : Continuous (fun θ : Fin N → ℝ ↦
      signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))) := by
    simp only [signalTerm_def]; have := hfk k; fun_prop
  have hnoise (k : Fin K) : Continuous (fun θ : Fin N → ℝ ↦
      noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))) := by
    simp only [noiseTerm_def]; have := hfk k; fun_prop
  have hint (k i : Fin K) : Continuous (fun θ : Fin N → ℝ ↦
      interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
        (losBeamGain aNt (hbar k) (risConfigMatrix θ))
        (losBeamGain aNt (hbar i) (risConfigMatrix θ))
        (hermInner (hbar k) (hbar i))) := by
    simp only [interferenceTerm_def]; have hk := hfk k; have hi := hfk i; fun_prop
  have hden_pos (k : Fin K) (θ : Fin N → ℝ) :
      0 < (∑ i ∈ Finset.univ.erase k,
          p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
            (losBeamGain aNt (hbar k) (risConfigMatrix θ))
            (losBeamGain aNt (hbar i) (risConfigMatrix θ))
            (hermInner (hbar k) (hbar i))) +
        σSq * noiseTerm M N (c k) δ (ε k) (γ k)
          (losBeamGain aNt (hbar k) (risConfigMatrix θ)) := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
          (losBeamGain aNt (hbar k) (risConfigMatrix θ))
          (losBeamGain aNt (hbar i) (risConfigMatrix θ))
          (hermInner (hbar k) (hbar i)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i)
        (interferenceTerm_nonneg (hc k) (hc i) hδ (hε k) (hε i) (hγ k).le (hγ i).le _ _ _)
    have hn_pos : 0 < σSq * noiseTerm M N (c k) δ (ε k) (γ k)
        (losBeamGain aNt (hbar k) (risConfigMatrix θ)) :=
      mul_pos hσ (noiseTerm_pos hM (hc k) hδ (hε k) (hγ k) _)
    linarith
  have hsinr_nonneg (k : Fin K) (θ : Fin N → ℝ) :
      0 ≤ approxSinr M N c δ σSq ε γ p aNt hbar (risConfigMatrix θ) k := by
    rw [approxSinr_def]
    exact div_nonneg (mul_nonneg (hp k)
      (signalTerm_nonneg (hc k) hδ (hε k) (hγ k).le _)) (hden_pos k θ).le
  have hsinr_cont (k : Fin K) : Continuous (fun θ : Fin N → ℝ ↦
      approxSinr M N c δ σSq ε γ p aNt hbar (risConfigMatrix θ) k) := by
    simp only [approxSinr_def]
    refine Continuous.div (continuous_const.mul (hsig k)) ?_ (fun θ ↦ (hden_pos k θ).ne')
    exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hint k i)).add
      (continuous_const.mul (hnoise k))
  have hcont : Continuous (fun θ : Fin N → ℝ ↦
      sumErgodicRate M N c δ σSq ε γ p aNt hbar (risConfigMatrix θ)) := by
    simp only [sumErgodicRate_def, approxErgodicRate_def, Real.logb]
    refine continuous_finsetSum _ fun k _ ↦ ?_
    refine (Continuous.log (continuous_const.add (hsinr_cont k)) fun θ ↦ ?_).div_const _
    dsimp; linarith [hsinr_nonneg k θ]
  exact hcomp.exists_isMaxOn hne hcont.continuousOn

end SumRateOptimization

/-! ### 2. Section IV 4-User Geometric Benchmark Instantiation -/

section BenchmarkSetup

/-- Squared distance $(d_k^{\mathrm{UB}})^2$ between user $k \in \{1, 2, 3, 4\}$ (indexed by
`k : Fin 4` with 1-based user index `k.val + 1`) and the BS in the Section IV geometric simulation
setup (line 298). -/
def benchmarkUserBsDistSq (dIB dUI : ℝ) (k : Fin 4) : ℝ :=
  (dIB - dUI * Real.sin (Real.pi / 5 * ((k.val : ℝ) + 1))) ^ 2 +
    (dUI * Real.cos (Real.pi / 5 * ((k.val : ℝ) + 1))) ^ 2

theorem benchmarkUserBsDistSq_def (dIB dUI : ℝ) (k : Fin 4) :
    benchmarkUserBsDistSq dIB dUI k =
      (dIB - dUI * Real.sin (Real.pi / 5 * ((k.val : ℝ) + 1))) ^ 2 +
        (dUI * Real.cos (Real.pi / 5 * ((k.val : ℝ) + 1))) ^ 2 := by rfl

theorem benchmarkUserBsDistSq_pos {dIB dUI : ℝ} (hd : dUI < dIB) (hdUI : 0 ≤ dUI) (k : Fin 4) :
    0 < benchmarkUserBsDistSq dIB dUI k := by
  rw [benchmarkUserBsDistSq_def]
  have hsin : dUI * Real.sin (Real.pi / 5 * ((k.val : ℝ) + 1)) ≤ dUI :=
    mul_le_of_le_one_right hdUI (Real.sin_le_one _)
  have hpos : 0 < dIB - dUI * Real.sin (Real.pi / 5 * ((k.val : ℝ) + 1)) := by linarith
  positivity

/-- Section IV user-to-RIS path-loss coefficient $\alpha_k = 10^{-3} d_{\mathrm{UI}}^{-2}$
(line 298). -/
def benchmarkAlpha (dUI : ℝ) (_k : Fin 4) : ℝ :=
  (10 : ℝ) ^ (-3 : ℤ) * dUI ^ (-2 : ℤ)

theorem benchmarkAlpha_def (dUI : ℝ) (k : Fin 4) :
    benchmarkAlpha dUI k = (10 : ℝ) ^ (-3 : ℤ) * dUI ^ (-2 : ℤ) := by rfl

/-- Section IV RIS-to-BS path-loss coefficient $\beta = 10^{-3} d_{\mathrm{IB}}^{-2.5}$
(line 298). -/
def benchmarkBeta (dIB : ℝ) : ℝ :=
  (10 : ℝ) ^ (-3 : ℤ) * dIB ^ (-(5 / 2 : ℝ))

theorem benchmarkBeta_def (dIB : ℝ) :
    benchmarkBeta dIB = (10 : ℝ) ^ (-3 : ℤ) * dIB ^ (-(5 / 2 : ℝ)) := by rfl

/-- Section IV direct-link path-loss coefficient $\gamma_k = 10^{-3} (d_k^{\mathrm{UB}})^{-4} =
10^{-3} ((d_k^{\mathrm{UB}})^2)^{-2}$ (line 298). -/
def benchmarkGamma (dIB dUI : ℝ) (k : Fin 4) : ℝ :=
  (10 : ℝ) ^ (-3 : ℤ) * (benchmarkUserBsDistSq dIB dUI k) ^ (-2 : ℤ)

theorem benchmarkGamma_def (dIB dUI : ℝ) (k : Fin 4) :
    benchmarkGamma dIB dUI k =
      (10 : ℝ) ^ (-3 : ℤ) * (benchmarkUserBsDistSq dIB dUI k) ^ (-2 : ℤ) := by rfl

/-- **Section IV Concrete 4-User Geometric Benchmark Instantiation**:
On the Section IV 4-user geometric benchmark ($K = 4$, $d_{\mathrm{IB}} = 1000$,
$d_{\mathrm{UI}} = 20$, $\delta = 1$, $\varepsilon_k = 10$, e.g. $M = N = 49$), all hypotheses of
Theorem 1 (`theorem1_uspa`) are jointly satisfied for every USPA angle configuration and every RIS
phase-shift vector $\theta \in \mathbb{R}^N$. -/
theorem benchmarkMomentRatioErgodicRate_eq (M N : ℕ) (σSq : ℝ) (p : Fin 4 → ℝ)
    (d lam φBr_a φBr_e φt_a φt_e : ℝ) (φkr_a φkr_e : Fin 4 → ℝ)
    (θ : Fin N → ℝ) (k : Fin 4) :
    momentRatioErgodicRate (M := M) (N := N) (K := 4)
        (benchmarkBeta 1000) 1 σSq (benchmarkAlpha 20) (fun _ ↦ 10) (benchmarkGamma 1000 20) p
        (losRisBsMatrix d lam φBr_a φBr_e φt_a φt_e M N)
        (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)
        (risConfigMatrix θ) k =
      approxErgodicRate M N
        (fun j ↦ cascadedScale (benchmarkBeta 1000) (benchmarkAlpha 20 j) 1 10)
        1 σSq (fun _ ↦ 10) (benchmarkGamma 1000 20) p
        (uspaSteeringVec d lam φt_a φt_e N)
        (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)
        (risConfigMatrix θ) k := by
  have hβ : 0 ≤ benchmarkBeta 1000 := by rw [benchmarkBeta_def]; positivity
  have hα (j : Fin 4) : 0 ≤ benchmarkAlpha 20 j := by rw [benchmarkAlpha_def]; positivity
  have hγ (j : Fin 4) : 0 ≤ benchmarkGamma 1000 20 j := by
    rw [benchmarkGamma_def]
    have hdist := benchmarkUserBsDistSq_pos (dIB := 1000) (dUI := 20) (by norm_num) (by norm_num) j
    positivity
  exact theorem1_uspa σSq p d lam φBr_a φBr_e φt_a φt_e φkr_a φkr_e θ k
    hβ zero_le_one hα (fun _ ↦ by norm_num) hγ

/-- **Section IV Concrete 4-User Sum-Rate Maximizer Existence**:
On the Section IV default benchmark parameters ($K = 4$, $d_{\mathrm{IB}} = 1000$,
$d_{\mathrm{UI}} = 20$, $\delta = 1$, $\varepsilon_k = 10$, $M > 0$, $\sigma^2 > 0$, $p_k \ge 0$),
an optimal RIS phase-shift vector $\theta^\star \in [0, 2\pi]^N$ maximizing `sumErgodicRate`
exists for every USPA angle configuration. -/
theorem benchmarkExistsIsMaxOnSumErgodicRate {M N : ℕ} (hM : 0 < M) {σSq : ℝ} (hσ : 0 < σSq)
    {p : Fin 4 → ℝ} (hp : ∀ j, 0 ≤ p j) (d lam φt_a φt_e : ℝ) (φkr_a φkr_e : Fin 4 → ℝ) :
    ∃ θ_opt ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      IsMaxOn (fun θ : Fin N → ℝ ↦
        sumErgodicRate M N
          (fun j ↦ cascadedScale (benchmarkBeta 1000) (benchmarkAlpha 20 j) 1 10)
          1 σSq (fun _ ↦ 10) (benchmarkGamma 1000 20) p
          (uspaSteeringVec d lam φt_a φt_e N)
          (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)
          (risConfigMatrix θ))
        (Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) θ_opt := by
  have hc (j : Fin 4) :
      0 ≤ cascadedScale (benchmarkBeta 1000) (benchmarkAlpha 20 j) 1 10 := by
    refine cascadedScale_nonneg ?_ ?_ zero_le_one (by norm_num)
    · rw [benchmarkBeta_def]; positivity
    · rw [benchmarkAlpha_def]; positivity
  have hγ (j : Fin 4) : 0 < benchmarkGamma 1000 20 j := by
    rw [benchmarkGamma_def]
    have hdist := benchmarkUserBsDistSq_pos (dIB := 1000) (dUI := 20) (by norm_num) (by norm_num) j
    positivity
  exact exists_isMaxOn_sumErgodicRate hM hc zero_le_one hσ (fun _ ↦ by norm_num) hγ hp
    (uspaSteeringVec d lam φt_a φt_e N)
    (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)

end BenchmarkSetup

/-! ### 3. Joint Non-Vacuity Witnesses (Theorem 1 and Corollaries 3–5) -/

section NonVacuityWitnesses

/-- **Non-Vacuity Witness (Section III Theorem 1 & Section IV Benchmark, $M = N = 49$, $K = 4$)**:
Exhibits concrete non-degenerate Section IV benchmark parameters ($M = N = 49$, $K = 4$,
$p_k = 1\text{ W}$, $\sigma^2 = 10^{-13.4}\text{ W}$, $\theta = 0$) where Theorem 1 evaluates
the closed-form ergodic rate and an optimal phase configuration exists. -/
theorem witness_theorem1_uspa :
    let σSq : ℝ := (10 : ℝ) ^ (-13.4 : ℝ)
    let p : Fin 4 → ℝ := fun _ ↦ 1
    let φkr_a : Fin 4 → ℝ := fun j ↦ Real.pi / 5 * ((j.val : ℝ) + 1)
    let φkr_e : Fin 4 → ℝ := fun _ ↦ Real.pi / 4
    (∀ k : Fin 4,
      momentRatioErgodicRate (M := 49) (N := 49) (K := 4)
          (benchmarkBeta 1000) 1 σSq (benchmarkAlpha 20) (fun _ ↦ 10) (benchmarkGamma 1000 20) p
          (losRisBsMatrix 1 2 0 0 0 0 49 49)
          (fun j ↦ losUserRisVec 1 2 (φkr_a j) (φkr_e j) 49)
          (risConfigMatrix 0) k =
        approxErgodicRate 49 49
          (fun j ↦ cascadedScale (benchmarkBeta 1000) (benchmarkAlpha 20 j) 1 10)
          1 σSq (fun _ ↦ 10) (benchmarkGamma 1000 20) p
          (uspaSteeringVec 1 2 0 0 49)
          (fun j ↦ losUserRisVec 1 2 (φkr_a j) (φkr_e j) 49)
          (risConfigMatrix 0) k) ∧
    (∃ θ_opt ∈ Set.pi Set.univ (fun _ : Fin 49 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      IsMaxOn (fun θ : Fin 49 → ℝ ↦
        sumErgodicRate 49 49
          (fun j ↦ cascadedScale (benchmarkBeta 1000) (benchmarkAlpha 20 j) 1 10)
          1 σSq (fun _ ↦ 10) (benchmarkGamma 1000 20) p
          (uspaSteeringVec 1 2 0 0 49)
          (fun j ↦ losUserRisVec 1 2 (φkr_a j) (φkr_e j) 49)
          (risConfigMatrix θ))
        (Set.pi Set.univ (fun _ : Fin 49 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) θ_opt) := by
  dsimp only
  refine ⟨fun k ↦ benchmarkMomentRatioErgodicRate_eq 49 49 _ _ 1 2 0 0 0 0
      (fun j ↦ Real.pi / 5 * ((j.val : ℝ) + 1)) (fun _ ↦ Real.pi / 4) 0 k, ?_⟩
  exact benchmarkExistsIsMaxOnSumErgodicRate (M := 49) (N := 49) (by norm_num)
    (by positivity) (fun _ ↦ zero_le_one) 1 2 0 0
    (fun j ↦ Real.pi / 5 * ((j.val : ℝ) + 1)) (fun _ ↦ Real.pi / 4)

/-- **Non-Vacuity Witness (Section III Corollary 3, Eq. (13))**:
Exhibits concrete strictly positive two-user rich-scattering parameters ($M = 4, N = 16, c = 1,
\gamma = 1, p = 1, \sigma^2 = 10$) satisfying all hypotheses of Corollary 3 and yielding strict
superiority $R_0^{(\mathrm{w})} < R_0^{(\mathrm{NL})}$. -/
theorem witness_corollary3_pureNlos_beats_withoutRis :
    withoutRisRate 4 10 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 0 <
      pureNlosRate 4 16 (fun _ : Fin 2 ↦ 1) 10 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 0 := by
  rw [pureNlosRate_gt_withoutRisRate_iff_snr_lt (M := 4) (N := 16) (by norm_num) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num)]
  norm_num

/-- **Non-Vacuity Witness (Section III Corollary 4, USPA Spatial Decorrelation)**:
Exhibits concrete distinct two-user USPA elevation angles ($\varphi_{0r}^e = 0$,
$\varphi_{1r}^e = \pi / 2$, $d / \lambda = 1 / 2$, $M = 4$, $\delta = 1$) where the spatial
decorrelation hypothesis of `tendsto_avgRandomPhaseRate_uspa_atTop` holds jointly with all
positivity assumptions. -/
theorem witness_corollary4_uspa_decorrelation :
    let φkr_a : Fin 2 → ℝ := fun _ ↦ 0
    let φkr_e : Fin 2 → ℝ := ![0, Real.pi / 2]
    Tendsto (fun S : ℕ ↦ avgRandomPhaseRate 4 (S ^ 2)
        (fun j ↦ cascadedScale 1 ((fun _ : Fin 2 ↦ (1 : ℝ)) j) 1 ((fun _ : Fin 2 ↦ (1 : ℝ)) j))
        1 10 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (fun i ↦ hermInner (losUserRisVec 1 2 (φkr_a 0) (φkr_e 0) (S ^ 2))
          (losUserRisVec 1 2 (φkr_a i) (φkr_e i) (S ^ 2))) 0)
      atTop (nhds (randomPhaseRate 4 1 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 0)) := by
  dsimp only
  refine tendsto_avgRandomPhaseRate_uspa_atTop (M := 4) (by norm_num) 10
    (fun _ : Fin 2 ↦ 1) 1 2 (fun _ ↦ 0) ![0, Real.pi / 2]
    one_ne_zero zero_le_one (fun _ ↦ zero_le_one) one_ne_zero (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) ?_ ?_
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, one_nsmul]
    norm_num
  · intro i hi
    right
    fin_cases i
    · exact False.elim ((Finset.ne_of_mem_erase hi) rfl)
    · have h0 : (![0, Real.pi / 2] : Fin 2 → ℝ) 0 = 0 := by rfl
      have h1 : (![0, Real.pi / 2] : Fin 2 → ℝ) ⟨1, by omega⟩ = Real.pi / 2 := by rfl
      change Complex.exp (Complex.I * ((2 * Real.pi * (1 / 2) *
          (Real.cos ((![0, Real.pi / 2] : Fin 2 → ℝ) ⟨1, by omega⟩) -
            Real.cos ((![0, Real.pi / 2] : Fin 2 → ℝ) 0)) : ℝ) : ℂ)) ≠ 1
      rw [h0, h1]
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (1 / 2) *
          (Real.cos (Real.pi / 2) - Real.cos 0) : ℝ) : ℂ)) = -1 := by
        have harg : (2 * Real.pi * (1 / 2) * (Real.cos (Real.pi / 2) - Real.cos 0) : ℝ) =
            -Real.pi := by
          rw [Real.cos_pi_div_two, Real.cos_zero]; ring
        rw [harg, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        norm_num
      rw [hexp]
      norm_num

/-- **Non-Vacuity Witness (Section III Corollary 5, Eq. (15))**:
Exhibits concrete strictly positive two-user parameters ($M = 4, \alpha = 1, \gamma = 1, p = 1,
\sigma^2 = 10, \delta = 1$) satisfying all hypotheses of Corollary 5 and yielding strict
superiority $R_0^{(\mathrm{w})} < R_0^{(\mathrm{rm})}$. -/
theorem witness_corollary5_randomPhase_beats_withoutRis :
    withoutRisRate 4 10 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 0 <
      randomPhaseRate 4 1 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 0 := by
  rw [randomPhaseRate_gt_withoutRisRate_iff (M := 4) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_lt_one]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2012_07030
