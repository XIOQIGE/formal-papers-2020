module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.GlobalConvergence
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.ResidualErrorBound
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Linear Convergence Rate under Tight Majorization and Metric Subregularity

Auxiliary linear convergence rate of the majorized semi-proximal alternating coordinate method
(`mspACM`) under tight majorization at saddle points and local metric subregularity
(`\label{ass-MSR}`, `\label{ab1a}`) in `arXiv:2012.11502v1`
(`Majorized-spADM-minmax-Dec22.tex`) under standard Lean axioms,
together with metric projection attainment onto closed sets and unconditional specializations to
unmajorized problems (`Sf = 0`, `Sg = 0`) and quadratic-bilinear couplings with exact Hessian
majorizers (`quadBilinearCoupling`).

## Main declarations

* `exists_mem_saddlePointSet_metricNorm_eq_metricInfDist`: attainment of the `G`-weighted infimal
  distance `metricInfDist G z S_set` on any nonempty closed subset of a finite-dimensional product
  Hilbert space.
* `mspACMIter_linear_convergence_of_tightMajorization`: geometric `ρ ^ m` decay of
  `metricInfDist (lyapunovG Sf Sg S T σ) z^{N+m} (saddlePointSet f g K)` (proved via per-step
  Q-linear contraction for `k ≥ N`) and R-linear convergence of
  `metricNorm (lyapunovG Sf Sg S T σ) (z^{N+m} - zBar)` under tight majorization at saddle points,
  `IsGlobalConvergenceParam`, and local metric subregularity (`IsLocallyMetricallySubregularAt`).
* `mspACMIter_linear_convergence_of_zero`: specialization to unmajorized convex-concave problems
  (`Sf = 0`, `Sg = 0`).
* `mspACMIter_linear_convergence_of_quadBilinearCoupling`: specialization to quadratic-bilinear
  couplings `quadBilinearCoupling Sf Sg A bx by_` with exact majorizers `(Sf, Sg)`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* Projection attainment in the proof of Theorem 4.1 (`\label{gconR}`, line 859):
  `exists_mem_saddlePointSet_metricNorm_eq_metricInfDist`.
* Section 4 linear convergence argument (`\label{ab1a}`, `\label{ass-MSR}`, and auxiliary
  tight-majorization counterparts of Theorem 4.1 `\label{gconR}`):
  `mspACMIter_linear_convergence_of_tightMajorization`, `mspACMIter_linear_convergence_of_zero`,
  `mspACMIter_linear_convergence_of_quadBilinearCoupling`.

## Formalization notes

* Literal Theorem 4.1 (`\label{gconR}`) omits any tight-majorization hypothesis preventing
  over-majorization and uses the unscaled residual bound `\label{eq:REs}`; it is formally refuted
  under all its stated hypotheses in `Papers/arxiv-2012.11502/TheoremRefutations.lean`
  (`not_theorem_4_1_gconR`).
* Using the `\sigma`-exact Proposition 4.1 residual bound
  (`norm_saddleResidual_mspACMIter_succ_sq_le` in
  `Papers.«arxiv-2012.11502».ResidualErrorBound`), the Lyapunov operators `G(\sigma)`, `N(\sigma)`,
  `H(\sigma)` (`IsGlobalConvergenceParam`), and tight majorization at saddle points
  (`0 \le -\widehat{\Phi}_L(z^*, z; z)`, automatically satisfied when `\widehat{\Sigma} = 0` or
  for `quadBilinearCoupling` with exact majorizers `(Sf, Sg)`), local metric subregularity yields
  both Q-linear distance decay and R-linear iterate convergence.
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Tight-Majorization Linear Rate under Local Metric Subregularity -/

section LinearConvergenceRate
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Attainment of the `G`-weighted infimal distance `metricInfDist G z S_set` on any nonempty
closed set `S_set` in a finite-dimensional product Hilbert space. -/
theorem exists_mem_saddlePointSet_metricNorm_eq_metricInfDist [Nontrivial (WithLp 2 (X × Y))]
    {G : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y)} (hG : IsPosDefOp G)
    {S_set : Set (WithLp 2 (X × Y))} (hS_ne : S_set.Nonempty) (hS_closed : IsClosed S_set)
    (z : WithLp 2 (X × Y)) :
    ∃ zProj ∈ S_set,
      MonotoneOperator.metricNorm G (z - zProj) = MonotoneOperator.metricInfDist G z S_set := by
  obtain ⟨w₀, hw₀⟩ := hS_ne
  set R : ℝ := MonotoneOperator.metricNorm G (z - w₀) / Real.sqrt (rayleighMin G)
  have hlam : 0 < rayleighMin G := hG.rayleighMin_pos
  have hsqrt_pos : 0 < Real.sqrt (rayleighMin G) := Real.sqrt_pos.mpr hlam
  have hw₀_ball : w₀ ∈ S_set ∩ Metric.closedBall z R := by
    refine ⟨hw₀, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm, dist_eq_norm, le_div_iff₀' hsqrt_pos]
    exact hG.sqrt_rayleighMin_mul_norm_le_metricNorm (z - w₀)
  have hcomp : IsCompact (S_set ∩ Metric.closedBall z R) :=
    (isCompact_closedBall z R).inter_left hS_closed
  have hcont : Continuous (fun w : WithLp 2 (X × Y) ↦ MonotoneOperator.metricNorm G (z - w)) :=
    (MonotoneOperator.continuous_metricNorm G).comp (continuous_const.sub continuous_id)
  obtain ⟨zProj, hzProj_mem, hzProj_min⟩ :=
    hcomp.exists_isMinOn ⟨w₀, hw₀_ball⟩ hcont.continuousOn
  refine ⟨zProj, hzProj_mem.1, le_antisymm
    (MonotoneOperator.le_metricInfDist G ⟨w₀, hw₀⟩ fun w hw ↦ ?_)
    (MonotoneOperator.metricInfDist_le_metricNorm G (x := z) hzProj_mem.1)⟩
  by_cases hw_ball : w ∈ Metric.closedBall z R
  · exact hzProj_min ⟨hw, hw_ball⟩
  · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le, div_lt_iff₀' hsqrt_pos] at hw_ball
    exact (hzProj_min hw₀_ball).trans
      (hw_ball.le.trans (hG.sqrt_rayleighMin_mul_norm_le_metricNorm (z - w)))

/-- Auxiliary linear rate of convergence for `mspACM` under tight majorization at saddle points
(`htight`) and local metric subregularity (`hMSR`): geometric `ρ ^ m` decay of
`metricInfDist (lyapunovG ...) z^{N+m} (saddlePointSet f g K)` (proved internally via per-step
Q-linear contraction `hone_step` for `k ≥ N`) and R-linear convergence of
`metricNorm (lyapunovG ...) (z^{N+m} - zBar)`. Note that literal Theorem 4.1 (`\label{gconR}`)
omits `htight` and is refuted by `not_theorem_4_1_gconR` in `TheoremRefutations.lean`. -/
theorem mspACMIter_linear_convergence_of_tightMajorization [Nontrivial (WithLp 2 (X × Y))]
    {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hΩ : (saddlePointSet f g K).Nonempty) (hσ : 0 < σ)
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    (htight : ∀ zStar ∈ saddlePointSet f g K, ∀ z ∈ effDomProd f g,
      0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hMSR : ∀ zStar ∈ saddlePointSet f g K, IsLocallyMetricallySubregularAt f g K zStar)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g K, ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 (N + m)) (saddlePointSet f g K) ≤
        ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 N) (saddlePointSet f g K)) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 (N + m) - zBar) ≤
        2 * ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 N) (saddlePointSet f g K)) := by
  obtain ⟨zBar, hzBar, hlim, _⟩ :=
    exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization
      hf hg hK hLip hΩ hσ hparam htight hz0
  obtain ⟨ε₀, hε₀, κ₀, hκ₀, hsubreg⟩ := hMSR zBar hzBar
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε₀ hε₀
  have hST := hparam.isSemiProximalPair hK.isPositive_left hK.isPositive_right hLip.pos hσ
  have hG := hparam.isPosDefOp_lyapunovG hLip.pos hσ
  have hH := hparam.isPosDefOp_lyapunovH
  have hN_pd := hparam.isPosDefOp_lyapunovN hK.isPositive_left hK.isPositive_right hσ
  have hΩ_closed : IsClosed (saddlePointSet f g K) := isClosed_saddlePointSet hf hg hK hLip
  obtain ⟨cN, hcN, hN_coerc⟩ := (isPosDefOp_iff_exists_pos_le.mp hN_pd).2
  obtain ⟨cH, hcH, hH_coerc⟩ := (isPosDefOp_iff_exists_pos_le.mp hH).2
  set Sigma_hat := MonotoneOperator.prodMetricOp Sf Sg
  set Θ := MonotoneOperator.prodMetricOp S T
  set A₁ := (6 * η₀ ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) +
    (3 : ℝ) • ((Sigma_hat + σ⁻¹ • Θ).adjoint.comp (Sigma_hat + σ⁻¹ • Θ))
  set A₂ := (3 : ℝ) • ((σ⁻¹ • Θ).adjoint.comp (σ⁻¹ • Θ))
  set μ : ℝ := max (‖A₁‖ / cN) (‖A₂‖ / cH) + 1
  have hμ : 0 < μ := by
    have h1 : 0 ≤ ‖A₁‖ / cN := div_nonneg (norm_nonneg A₁) hcN.le
    linarith [le_max_left (‖A₁‖ / cN) (‖A₂‖ / cH)]
  set C : ℝ := κ₀ ^ 2 * μ * rayleighMax (lyapunovG Sf Sg S T σ)
  have hC : 0 < C := mul_pos (mul_pos (sq_pos_of_pos hκ₀) hμ) hG.rayleighMax_pos
  set ρ : ℝ := Real.sqrt (C / (1 + C))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hC (by linarith))
  have hρ_lt : ρ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith
  have hone_step : ∀ k : ℕ, N ≤ k →
      MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 (k + 1)) (saddlePointSet f g K) ≤
      ρ * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 k) (saddlePointSet f g K) := by
    intro k hk
    set zk := mspACMIter f g K Sf Sg σ S T z0 k
    set zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    set zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    obtain ⟨zProj, hzProj, hproj_eq⟩ :=
      exists_mem_saddlePointSet_metricNorm_eq_metricInfDist hG hΩ hΩ_closed zk
    have hres := norm_saddleResidual_mspACMIter_succ_sq_le hf hg hLip hK.isPositive_left
      hK.isPositive_right hST hσ hz0 k
    dsimp only at hres
    have hA₁_le :
        opQuadForm A₁ (zn - zh) ≤ μ * opQuadForm (lyapunovN Sf Sg S T η₀ σ) (zn - zh) := by
      have h1 := (le_abs_self _).trans (abs_opQuadForm_le A₁ (zn - zh))
      have h2 : ‖A₁‖ ≤ μ * cN := by
        rw [← div_le_iff₀ hcN]
        linarith [le_max_left (‖A₁‖ / cN) (‖A₂‖ / cH)]
      nlinarith [hN_coerc (zn - zh), sq_nonneg ‖zn - zh‖]
    have hA₂_le :
        opQuadForm A₂ (zh - zk) ≤ μ * opQuadForm (lyapunovH Sf Sg S T η₀ σ) (zh - zk) := by
      have h1 := (le_abs_self _).trans (abs_opQuadForm_le A₂ (zh - zk))
      have h2 : ‖A₂‖ ≤ μ * cH := by
        rw [← div_le_iff₀ hcH]
        linarith [le_max_right (‖A₁‖ / cN) (‖A₂‖ / cH)]
      nlinarith [hH_coerc (zh - zk), sq_nonneg ‖zh - zk‖]
    have hdesc := opQuadForm_lyapunovG_step_le hf hg hK hLip hσ hparam hzProj
      (htight zProj hzProj) hz0 k
    dsimp only at hdesc
    have hzn_ball : zn ∈ Metric.ball zBar ε₀ := hN (k + 1) (Nat.le_succ_of_le hk)
    have hmsr_zn := hsubreg zn hzn_ball
    have hdist_cmp :
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ≤
          Real.sqrt (rayleighMax (lyapunovG Sf Sg S T σ)) *
            Metric.infDist zn (saddlePointSet f g K) :=
      MonotoneOperator.metricInfDist_le_sqrt_upper_mul_infDist hG.isMetricOperator hΩ zn
    have hdist_sq :
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ^ 2 ≤
          C * (opQuadForm (lyapunovG Sf Sg S T σ) (zk - zProj) -
            opQuadForm (lyapunovG Sf Sg S T σ) (zn - zProj)) := by
      have h1 :
          MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ^ 2 ≤
            rayleighMax (lyapunovG Sf Sg S T σ) * (κ₀ * ‖saddleResidual f g K zn‖) ^ 2 := by
        have h1a : MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn
            (saddlePointSet f g K) ^ 2 ≤
            (Real.sqrt (rayleighMax (lyapunovG Sf Sg S T σ)) *
              Metric.infDist zn (saddlePointSet f g K)) ^ 2 := by
          nlinarith [MonotoneOperator.metricInfDist_nonneg (lyapunovG Sf Sg S T σ) zn
            (saddlePointSet f g K)]
        have h1b : Metric.infDist zn (saddlePointSet f g K) ^ 2 ≤
            (κ₀ * ‖saddleResidual f g K zn‖) ^ 2 := by
          nlinarith [Metric.infDist_nonneg (x := zn) (s := saddlePointSet f g K)]
        rw [mul_pow, Real.sq_sqrt hG.rayleighMax_pos.le] at h1a
        nlinarith [hG.rayleighMax_pos]
      have h2 : ‖saddleResidual f g K zn‖ ^ 2 ≤
          μ * (opQuadForm (lyapunovG Sf Sg S T σ) (zk - zProj) -
            opQuadForm (lyapunovG Sf Sg S T σ) (zn - zProj)) := by
        nlinarith
      calc MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ^ 2
          ≤ rayleighMax (lyapunovG Sf Sg S T σ) * (κ₀ * ‖saddleResidual f g K zn‖) ^ 2 := h1
        _ = (κ₀ ^ 2 * rayleighMax (lyapunovG Sf Sg S T σ)) *
              ‖saddleResidual f g K zn‖ ^ 2 := by ring
        _ ≤ (κ₀ ^ 2 * rayleighMax (lyapunovG Sf Sg S T σ)) *
              (μ * (opQuadForm (lyapunovG Sf Sg S T σ) (zk - zProj) -
                opQuadForm (lyapunovG Sf Sg S T σ) (zn - zProj))) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg κ₀) hG.rayleighMax_pos.le)
        _ = C * (opQuadForm (lyapunovG Sf Sg S T σ) (zk - zProj) -
              opQuadForm (lyapunovG Sf Sg S T σ) (zn - zProj)) := by dsimp only [C]; ring
    have hinf_le_proj :
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ^ 2 ≤
          opQuadForm (lyapunovG Sf Sg S T σ) (zn - zProj) := by
      rw [← metricNorm_sq_eq_opQuadForm hG.isPositive]
      have hle := MonotoneOperator.metricInfDist_le_metricNorm (lyapunovG Sf Sg S T σ)
        (x := zn) hzProj
      nlinarith [MonotoneOperator.metricInfDist_nonneg (lyapunovG Sf Sg S T σ) zn
        (saddlePointSet f g K)]
    rw [← metricNorm_sq_eq_opQuadForm hG.isPositive, hproj_eq] at hdist_sq
    have hsq_final :
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zn (saddlePointSet f g K) ^ 2 ≤
          (ρ * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zk
            (saddlePointSet f g K)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hC.le (by linarith))]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq_final
      (mul_nonneg hρ_pos.le (MonotoneOperator.metricInfDist_nonneg _ _ _))).2
  have hdecay : ∀ m : ℕ,
      MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 (N + m)) (saddlePointSet f g K) ≤
      ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 N) (saddlePointSet f g K) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (hone_step (N + m) (Nat.le_add_right N m)).trans
        (mul_le_mul_of_nonneg_left ih hρ_pos.le)
  refine ⟨zBar, hzBar, N, ρ, hρ_pos, hρ_lt, hlim, hdecay, fun m ↦ ?_⟩
  set zm := mspACMIter f g K Sf Sg σ S T z0 (N + m)
  obtain ⟨zProj, hzProj, hproj_eq⟩ :=
    exists_mem_saddlePointSet_metricNorm_eq_metricInfDist hG hΩ hΩ_closed zm
  have hant_proj := antitone_metricNorm_lyapunovG_sub hf hg hK hLip hσ hparam hzProj
    (htight zProj hzProj) hz0
  have hsplit_sub (a b c : WithLp 2 (X × Y)) : a - b = (a - c) + -(b - c) := by abel
  have htri_j (j : ℕ) :
      MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
        (zm - mspACMIter f g K Sf Sg σ S T z0 (N + m + j)) ≤
      2 * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zm (saddlePointSet f g K) := by
    rw [hsplit_sub zm _ zProj]
    have h1 := MonotoneOperator.metricNorm_add_le hG.isMetricOperator
      (zm - zProj) (-(mspACMIter f g K Sf Sg σ S T z0 (N + m + j) - zProj))
    rw [MonotoneOperator.metricNorm_neg] at h1
    have h2 := hant_proj (Nat.le_add_right (N + m) j)
    dsimp only at h2
    linarith [hproj_eq]
  have hlim_j : Tendsto (fun j ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
      (zm - mspACMIter f g K Sf Sg σ S T z0 (N + m + j))) atTop
      (nhds (MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ) (zm - zBar))) := by
    have hcont : Continuous (fun w : WithLp 2 (X × Y) ↦
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ) (zm - w)) :=
      (MonotoneOperator.continuous_metricNorm _).comp (continuous_const.sub continuous_id)
    exact (hcont.tendsto zBar).comp
      (hlim.comp ((tendsto_add_atTop_nat (N + m)).congr (fun j ↦ Nat.add_comm j (N + m))))
  have hle_zBar : MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ) (zm - zBar) ≤
      2 * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ) zm (saddlePointSet f g K) :=
    le_of_tendsto' hlim_j htri_j
  exact hle_zBar.trans
    ((mul_le_mul_of_nonneg_left (hdecay m) zero_le_two).trans_eq (mul_assoc _ _ _).symm)

/-- Linear convergence rate of `mspACM` for unmajorized convex-concave problems (`Sf = 0`,
`Sg = 0`) under local metric subregularity and `IsGlobalConvergenceParam 0 0 S T η₀ σ`. -/
theorem mspACMIter_linear_convergence_of_zero [Nontrivial (WithLp 2 (X × Y))]
    {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K 0 0) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hΩ : (saddlePointSet f g K).Nonempty) (hσ : 0 < σ)
    (hparam : IsGlobalConvergenceParam 0 0 S T η₀ σ)
    (hMSR : ∀ zStar ∈ saddlePointSet f g K, IsLocallyMetricallySubregularAt f g K zStar)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g K, ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      Tendsto (mspACMIter f g K 0 0 σ S T z0) atTop (nhds zBar) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricInfDist (lyapunovG 0 0 S T σ)
          (mspACMIter f g K 0 0 σ S T z0 (N + m)) (saddlePointSet f g K) ≤
        ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG 0 0 S T σ)
          (mspACMIter f g K 0 0 σ S T z0 N) (saddlePointSet f g K)) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricNorm (lyapunovG 0 0 S T σ)
          (mspACMIter f g K 0 0 σ S T z0 (N + m) - zBar) ≤
        2 * ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG 0 0 S T σ)
          (mspACMIter f g K 0 0 σ S T z0 N) (saddlePointSet f g K)) :=
  mspACMIter_linear_convergence_of_tightMajorization hf hg hK hLip hΩ hσ hparam
    (fun _ hzStar _ hz ↦ neg_majorizedDiffL_saddlePoint_nonneg_of_zero hf hg hK hzStar hz)
    hMSR hz0

/-- Linear convergence rate of `mspACM` for quadratic-bilinear couplings
`quadBilinearCoupling Sf Sg A bx by_` with exact majorizers `(Sf, Sg)` under local metric
subregularity and `IsGlobalConvergenceParam Sf Sg S T η₀ σ`. -/
theorem mspACMIter_linear_convergence_of_quadBilinearCoupling [Nontrivial (WithLp 2 (X × Y))]
    {f : X → EReal} {g : Y → EReal} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) {η₀ σ : ℝ} (hη₀ : 0 < η₀)
    (hbound : ‖Sf‖ + ‖Sg‖ + 2 * ‖A‖ ≤ η₀)
    (hΩ : (saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_)).Nonempty)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    (hMSR : ∀ zStar ∈ saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_),
      IsLocallyMetricallySubregularAt f g (quadBilinearCoupling Sf Sg A bx by_) zStar)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_),
      ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      Tendsto (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0) atTop
        (nhds zBar) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0 (N + m))
          (saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_)) ≤
        ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0 N)
          (saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_))) ∧
      (∀ m : ℕ,
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0 (N + m) - zBar) ≤
        2 * ρ ^ m * MonotoneOperator.metricInfDist (lyapunovG Sf Sg S T σ)
          (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0 N)
          (saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_))) :=
  mspACMIter_linear_convergence_of_tightMajorization hf hg
    (isMajorizedConvexConcaveOn_quadBilinearCoupling f g hSf hSg A bx by_)
    (hasLipschitzFDerivOn_quadBilinearCoupling f g hSf.isSymmetric hSg.isSymmetric A bx by_ hη₀
      hbound)
    hΩ hσ hparam
    (fun _ hzStar _ hz ↦ neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling
      hSf.isSymmetric hSg.isSymmetric A bx by_ hf hg hzStar hz)
    hMSR hz0
end LinearConvergenceRate

end Papers.arxiv_2012_11502

end
