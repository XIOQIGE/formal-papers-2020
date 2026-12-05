module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Papers.arxiv_2011_11096.Dictionaries
public import Papers.arxiv_2011_11096.ModelExistence

/-!
# Deterministic and Pathwise Perturbation Stability of the NAED Classifier

This module formalizes global ODE well-posedness for Lipschitz dictionaries, deterministic $L^1$
perturbation stability, and pathwise Wiener perturbation stability of the Non-Autonomous Equation
Discovery (NAED) method from R. Yoon, H. S. Bhat, and B. Osting, *"A non-autonomous equation
discovery method for time signal classification"* (`arXiv:2011.11096v1`), under standard Lean
axioms:

1. **Signal Semi-Norms, Global NAED Trajectory, and ODE Well-Posedness**:
   - Bochner $L^p$ / $L^1$ semi-norms `signalLpNorm`, `signalL1Norm`, forcing paths
     `integratedForcingPath` and `wienerForcingPath`, global trajectories `naedTrajectory` and
     `naedWienerTrajectory`, and classifiers `naedClassifier` and `naedWienerClassifier`.
   - Equivalence of `naedTrajectory` with classical ODE solutions `IsNAEDSolutionOn` on $[0, T]$
     (`hasDerivAt_naedTrajectory`, `isNAEDSolutionOn_naedTrajectory`,
     `eqOn_naedTrajectory_of_isNAEDSolutionOn`) and global existence/uniqueness for Fourier and
     linear Taylor polynomial dictionaries (`naed_fourier_existsUnique_global_solution`,
     `naed_linearPoly_existsUnique_global_solution`), together with the 2D Fourier Lipschitz
     bound `norm_naedDictMap_fourierM2K1_sub_le`.
   - Grönwall constant `naedGronwallConst` ($C = \|B\| e^{\mathcal{L} T \|\beta\|}$) and stability
     constant `naedStabilityConst` ($L = L_\sigma C$).

2. **Deterministic Perturbation Stability**:
   - Integral Grönwall bounds `norm_sub_of_solvesNAEDIntegralEq` and `norm_naedTrajectory_sub_le`;
     classifier $L^1$-Lipschitz stability `naed_deterministic_stability_of_lipschitz_readout` and
     `naed_deterministic_stability` ($L_\sigma = \|A\|$).

3. **Pathwise Wiener Perturbation Stability**:
   - Pathwise running supremum `pathRunningSupNorm`, `norm_naedWienerTrajectory_sub_le`,
     `naed_wiener_pathwise_stability_of_lipschitz_readout`, and `naed_wiener_pathwise_stability`.

## Source correspondence

- Section 2.3 (lines 361–365), Section 2.4 (, lines 367–394), and Appendix A
  (lines 1216–1265) of `onefile.tex`.
-/

public section

namespace Papers.arxiv_2011_11096

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 2.4: Bochner $L^p$ / $L^1$ Signal Semi-Norms and Pathwise NAED Classifier -/

/-- The Bochner $L^p([0, T]; \mathbb{R}^n)$ signal semi-norm
$\|x\|_{L^p([0, T]; \mathbb{R}^n)} = \left(\int_0^T \|x(t)\|^p\,dt\right)^{1/p}$ for a
continuous-time signal $x : \mathbb{R} \to \mathbb{R}^n$. -/
noncomputable def signalLpNorm {n : ℕ} (p T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ t in (0 : ℝ)..T, ‖x t‖ ^ p) ^ (1 / p)

theorem signalLpNorm_def {n : ℕ} (p T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    signalLpNorm p T x = (∫ t in (0 : ℝ)..T, ‖x t‖ ^ p) ^ (1 / p) := by rfl

/-- The Bochner $L^1([0, T]; \mathbb{R}^n)$ signal semi-norm
$\|x\|_{L^1([0, T]; \mathbb{R}^n)} = \int_0^T \|x(t)\|\,dt$. -/
noncomputable def signalL1Norm {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖x t‖

theorem signalL1Norm_def {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    signalL1Norm T x = ∫ t in (0 : ℝ)..T, ‖x t‖ := by rfl

/-- At $p = 1$, `signalLpNorm 1 T x` coincides with `signalL1Norm T x`. -/
@[simp, grind =]
theorem signalLpNorm_one_eq_signalL1Norm {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    signalLpNorm 1 T x = signalL1Norm T x := by
  simp [signalLpNorm, signalL1Norm]

/-- At horizon $T = 0$, the $L^1$ signal semi-norm vanishes. -/
@[simp, grind =]
theorem signalL1Norm_zero_horizon {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    signalL1Norm 0 x = 0 := by simp [signalL1Norm]

/-- For the identically zero signal, the $L^1$ signal semi-norm vanishes. -/
@[simp, grind =]
theorem signalL1Norm_zero_signal {n : ℕ} (T : ℝ) :
    signalL1Norm T (0 : ℝ → EuclideanSpace ℝ (Fin n)) = 0 := by simp [signalL1Norm]

/-- For $0 \le T$, the $L^1([0, T]; \mathbb{R}^n)$ signal semi-norm is nonnegative. -/
theorem signalL1Norm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ signalL1Norm T x :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ norm_nonneg (x t)

/-- Monotonicity of `signalL1Norm t x` with respect to $t \le T$ when $x$ is continuous. -/
theorem signalL1Norm_mono_horizon {n : ℕ} {t T : ℝ} (htT : t ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    signalL1Norm t x ≤ signalL1Norm T x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun τ ↦ ‖x τ‖) volume a b :=
    fun a b ↦ hx.norm.intervalIntegrable a b
  rw [signalL1Norm_def, signalL1Norm_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t T)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) htT fun τ _ ↦ norm_nonneg (x τ)]

/-- The integrated deterministic input forcing path $w(t) = \int_0^t B x(\tau)\,d\tau$ appearing in
the integral formulation of the NAED hidden-state ODE. -/
noncomputable def integratedForcingPath {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∫ τ in (0 : ℝ)..t, B (x τ)

theorem integratedForcingPath_def {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    integratedForcingPath B x t = ∫ τ in (0 : ℝ)..t, B (x τ) := by rfl

@[simp, grind =]
theorem integratedForcingPath_zero {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : integratedForcingPath B x 0 = 0 := by
  simp [integratedForcingPath]

/-- When the input signal $x$ is continuous, `integratedForcingPath B x` is continuous on
$\mathbb{R}$. -/
theorem continuous_integratedForcingPath {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    Continuous (integratedForcingPath B x) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (B.continuous.comp hx).intervalIntegrable a b) 0

/-- The additive-Wiener input forcing path
$w_W(t) = \left(\int_0^t B x(\tau)\,d\tau\right) + B W(t)$ for an input signal $x$ corrupted by
Gaussian white noise $\eta(t)\,dt = dW_t$. -/
noncomputable def wienerForcingPath {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (∫ τ in (0 : ℝ)..t, B (x τ)) + B (W t)

theorem wienerForcingPath_def {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    wienerForcingPath B x W t = (∫ τ in (0 : ℝ)..t, B (x τ)) + B (W t) := by rfl

/-- Decomposition of `wienerForcingPath` into `integratedForcingPath` plus $B W(t)$. -/
theorem wienerForcingPath_eq_integratedForcingPath_add {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    wienerForcingPath B x W t = integratedForcingPath B x t + B (W t) := by rfl

@[simp, grind =]
theorem wienerForcingPath_zero {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x W : ℝ → EuclideanSpace ℝ (Fin n)) : wienerForcingPath B x W 0 = B (W 0) := by
  simp [wienerForcingPath]

/-- When both $x$ and $W$ are continuous, `wienerForcingPath B x W` is continuous on
$\mathbb{R}$. -/
theorem continuous_wienerForcingPath {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {x W : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hW : Continuous W) :
    Continuous (wienerForcingPath B x W) :=
  (continuous_integratedForcingPath B hx).add (B.continuous.comp hW)

/-- Global NAED hidden-state trajectory $h(t)$ solving the integral equation
$h(t) = h_0 + \int_0^t \beta \Xi(h(\tau))\,d\tau + \int_0^t B x(\tau)\,d\tau$ via
`ProbabilityTheory.pathwiseFlow`. -/
noncomputable def naedTrajectory {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h)) (integratedForcingPath B x) h₀ t

theorem naedTrajectory_def {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    naedTrajectory Ξ β B h₀ x t =
      ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h)) (integratedForcingPath B x) h₀ t := by rfl

@[simp, grind =]
theorem naedTrajectory_zero {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    naedTrajectory Ξ β B h₀ x 0 = h₀ :=
  ProbabilityTheory.pathwiseFlow_zero _ _ _

/-- Global Wiener-perturbed NAED hidden-state trajectory $\tilde{h}(t)$ solving the integral
equation $\tilde{h}(t) = h_0 + \int_0^t \beta \Xi(\tilde{h}(\tau))\,d\tau +
\int_0^t B x(\tau)\,d\tau + B(W(t) - W(0))$. -/
noncomputable def naedWienerTrajectory {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h)) (wienerForcingPath B x W) h₀ t

theorem naedWienerTrajectory_def {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    naedWienerTrajectory Ξ β B h₀ x W t =
      ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h)) (wienerForcingPath B x W) h₀ t := by rfl

@[simp, grind =]
theorem naedWienerTrajectory_zero {m n d : ℕ}
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x W : ℝ → EuclideanSpace ℝ (Fin n)) :
    naedWienerTrajectory Ξ β B h₀ x W 0 = h₀ :=
  ProbabilityTheory.pathwiseFlow_zero _ _ _

/-- The NAED classification mapping $\mathscr{C}(x) = \sigma(A h(T) + b)$ evaluating the softmax
readout at the terminal hidden state $h(T)$. -/
noncomputable def naedClassifier {m n d : ℕ} {Y : Type*} [Fintype Y]
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ Y :=
  naedReadout A b (naedTrajectory Ξ β B h₀ x T)

theorem naedClassifier_def {m n d : ℕ} {Y : Type*} [Fintype Y]
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    naedClassifier Ξ β B A b h₀ T x = naedReadout A b (naedTrajectory Ξ β B h₀ x T) := by rfl

/-- The Wiener-perturbed NAED classification mapping $\mathscr{C}(\tilde{x}) =
\sigma(A \tilde{h}(T) + b)$ for a time signal corrupted by additive Wiener noise. -/
noncomputable def naedWienerClassifier {m n d : ℕ} {Y : Type*} [Fintype Y]
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x W : ℝ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ Y :=
  naedReadout A b (naedWienerTrajectory Ξ β B h₀ x W T)

theorem naedWienerClassifier_def {m n d : ℕ} {Y : Type*} [Fintype Y]
    (Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x W : ℝ → EuclideanSpace ℝ (Fin n)) :
    naedWienerClassifier Ξ β B A b h₀ T x W =
      naedReadout A b (naedWienerTrajectory Ξ β B h₀ x W T) := by rfl

/-- The hidden-state Grönwall amplification factor $C = \|B\| e^{\mathcal{L} T \|\beta\|}$ from
Appendix A. -/
noncomputable def naedGronwallConst {m n d : ℕ} (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖B‖ * Real.exp (L_Ξ * T * ‖β‖)

theorem naedGronwallConst_def {m n d : ℕ} (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedGronwallConst L_Ξ T β B = ‖B‖ * Real.exp (L_Ξ * T * ‖β‖) := by rfl

/-- `naedGronwallConst` is always nonnegative. -/
theorem naedGronwallConst_nonneg {m n d : ℕ} (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 ≤ naedGronwallConst L_Ξ T β B :=
  mul_nonneg (norm_nonneg B) (Real.exp_pos _).le

/-- When the input operator $B$ is nonzero, `naedGronwallConst L_Ξ T β B` is strictly positive. -/
theorem naedGronwallConst_pos {m n d : ℕ} (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hB : B ≠ 0) :
    0 < naedGronwallConst L_Ξ T β B :=
  mul_pos (norm_pos_iff.mpr hB) (Real.exp_pos _)

/-- The NAED classifier Lipschitz constant
$L = L_\sigma C = L_\sigma \|B\| e^{\mathcal{L} T \|\beta\|}$ combining the readout Lipschitz
constant $L_\sigma$ with `naedGronwallConst`. -/
noncomputable def naedStabilityConst {m n d : ℕ} (L_σ L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  L_σ * naedGronwallConst L_Ξ T β B

theorem naedStabilityConst_def {m n d : ℕ} (L_σ L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    naedStabilityConst L_σ L_Ξ T β B = L_σ * naedGronwallConst L_Ξ T β B := by rfl

/-- For $L_\sigma \ge 0$, `naedStabilityConst L_σ L_Ξ T β B` is nonnegative. -/
theorem naedStabilityConst_nonneg {m n d : ℕ} {L_σ : ℝ} (hLσ : 0 ≤ L_σ) (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 ≤ naedStabilityConst L_σ L_Ξ T β B :=
  mul_nonneg hLσ (naedGronwallConst_nonneg L_Ξ T β B)

/-- When $L_\sigma > 0$ and $B \ne 0$, `naedStabilityConst L_σ L_Ξ T β B` is strictly positive. -/
theorem naedStabilityConst_pos {m n d : ℕ} {L_σ : ℝ} (hLσ : 0 < L_σ) (L_Ξ T : ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hB : B ≠ 0) :
    0 < naedStabilityConst L_σ L_Ξ T β B :=
  mul_pos hLσ (naedGronwallConst_pos L_Ξ T β hB)

/-! ### Section 2.4 & Appendix A: Deterministic Perturbation Stability -/

/-- If the dictionary $\Xi : \mathbb{R}^m \to \mathbb{R}^d$ is $\mathcal{L}$-Lipschitz
($\mathcal{L} \ge 0$), then the autonomous drift $h \mapsto \beta \Xi(h)$ is globally Lipschitz with
constant $\mathcal{L} \|\beta\|$. -/
theorem lipschitzWith_naedDrift {m d : ℕ}
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)} {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    LipschitzWith ⟨L_Ξ * ‖β‖, mul_nonneg hL (norm_nonneg β)⟩ (fun h ↦ β (Ξ h)) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  simp only [dist_eq_norm]
  calc ‖β (Ξ h₁) - β (Ξ h₂)‖
      = ‖β (Ξ h₁ - Ξ h₂)‖ := by rw [← map_sub]
    _ ≤ ‖β‖ * ‖Ξ h₁ - Ξ h₂‖ := β.le_opNorm _
    _ ≤ ‖β‖ * (L_Ξ * ‖h₁ - h₂‖) := mul_le_mul_of_nonneg_left (hΞ h₁ h₂) (norm_nonneg β)
    _ = L_Ξ * ‖β‖ * ‖h₁ - h₂‖ := by ring

/-- For an $\mathcal{L}$-Lipschitz dictionary $\Xi$ and continuous input signal $x$,
`naedTrajectory Ξ β B h₀ x` solves the additive integral equation on $[0, T]$. -/
theorem solvesAdditiveIntegralEqOn_naedTrajectory {m n d : ℕ} (T : ℝ)
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)} {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    ProbabilityTheory.SolvesAdditiveIntegralEqOn T (fun h ↦ β (Ξ h))
      (integratedForcingPath B x) h₀ (naedTrajectory Ξ β B h₀ x) :=
  ProbabilityTheory.solvesAdditiveIntegralEqOn_pathwiseFlow T
    (lipschitzWith_naedDrift hL hΞ β) (continuous_integratedForcingPath B hx) h₀

/-- For a globally $\mathcal{L}$-Lipschitz dictionary `naedDictMap ξ` ($\mathcal{L} \ge 0$) and
continuous input signal $x$, `naedTrajectory (naedDictMap ξ) β B h₀ x` is everywhere differentiable
with derivative $\beta \Xi(h(t)) + B x(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_naedTrajectory {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {L_Ξ : ℝ} (hL : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    (t : ℝ) :
    HasDerivAt (naedTrajectory (naedDictMap ξ) β B h₀ x)
      (naedVectorField ξ β B (naedTrajectory (naedDictMap ξ) β B h₀ x t) (x t)) t := by
  let h := naedTrajectory (naedDictMap ξ) β B h₀ x
  change HasDerivAt h (naedVectorField ξ β B (h t) (x t)) t
  have hlip := lipschitzWith_naedDrift hL hΞ β
  have hw := continuous_integratedForcingPath B hx
  have hh_cont : Continuous h := ProbabilityTheory.continuous_pathwiseFlow _ hw h₀
  have hg_cont : Continuous (fun s ↦ naedVectorField ξ β B (h s) (x s)) :=
    (hlip.continuous.comp hh_cont).add (B.continuous.comp hx)
  have hh_eq : ∀ u : ℝ, h u = h₀ + ∫ s in (0 : ℝ)..u, naedVectorField ξ β B (h s) (x s) :=
    fun u ↦ by
    have hint := ProbabilityTheory.pathwiseFlow_eq_integral hlip hw h₀ u
    change h u = h₀ + (∫ s in (0 : ℝ)..u, β (naedDictMap ξ (h s))) +
      (integratedForcingPath B x u - integratedForcingPath B x 0) at hint
    have hi₁ : IntervalIntegrable (fun s ↦ β (naedDictMap ξ (h s))) volume 0 u :=
      (hlip.continuous.comp hh_cont).intervalIntegrable 0 u
    have hi₂ : IntervalIntegrable (fun s ↦ B (x s)) volume 0 u :=
      (B.continuous.comp hx).intervalIntegrable 0 u
    rw [integratedForcingPath_zero, sub_zero, integratedForcingPath_def, add_assoc,
      ← intervalIntegral.integral_add hi₁ hi₂] at hint
    exact hint
  have hderiv : HasDerivAt (fun u ↦ h₀ + ∫ s in (0 : ℝ)..u, naedVectorField ξ β B (h s) (x s))
      (naedVectorField ξ β B (h t) (x t)) t := by
    have hd := (hasDerivAt_const t h₀).add (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt)
    rw [zero_add] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ hh_eq u)

/-- For a globally $\mathcal{L}$-Lipschitz dictionary `naedDictMap ξ` ($\mathcal{L} \ge 0$),
$T \ge 0$, and continuous input signal $x$, `naedTrajectory (naedDictMap ξ) β B h₀ x` solves the
NAED initial value problem `IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T)` on $[0, T]$. -/
theorem isNAEDSolutionOn_naedTrajectory {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) (naedTrajectory (naedDictMap ξ) β B h₀ x) := by
  have hsol := solvesAdditiveIntegralEqOn_naedTrajectory T hL hΞ β B h₀ hx
  exact IsNAEDSolutionOn.of_hasDerivWithinAt (hsol.apply_zero hT)
    fun t _ ↦ (hasDerivAt_naedTrajectory ξ hL hΞ β B h₀ hx t).hasDerivWithinAt

/-- Uniqueness of global NAED trajectories: any classical solution $h'$ satisfying
`IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h'` agrees with `naedTrajectory (naedDictMap ξ) β B h₀ x`
on $[0, T]$. -/
theorem eqOn_naedTrajectory_of_isNAEDSolutionOn {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {h' : ℝ → EuclideanSpace ℝ (Fin m)} (hh' : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h') :
    EqOn h' (naedTrajectory (naedDictMap ξ) β B h₀ x) (Icc 0 T) := by
  have hlip := lipschitzWith_naedDrift hL hΞ β
  have hg_cont : ContinuousOn (fun s ↦ naedVectorField ξ β B (h' s) (x s)) (Icc 0 T) :=
    (hlip.continuous.comp_continuousOn hh'.continuousOn).add (B.continuous.comp hx).continuousOn
  have hsol : ProbabilityTheory.SolvesAdditiveIntegralEqOn T
      (fun w ↦ β (naedDictMap ξ w)) (integratedForcingPath B x) h₀ h' := by
    rw [ProbabilityTheory.solvesAdditiveIntegralEqOn_iff]
    refine ⟨hh'.continuousOn, fun t ht ↦ ?_⟩
    have huIcc : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hh'.continuousOn.mono huIcc) (fun s hs ↦ ?_) (hg_cont.mono huIcc).intervalIntegrable
    · have hi₁ : IntervalIntegrable (fun s ↦ β (naedDictMap ξ (h' s))) volume 0 t :=
        ((hlip.continuous.comp_continuousOn hh'.continuousOn).mono huIcc).intervalIntegrable
      have hi₂ : IntervalIntegrable (fun s ↦ B (x s)) volume 0 t :=
        (B.continuous.comp hx).intervalIntegrable 0 t
      have hadd := intervalIntegral.integral_add hi₁ hi₂
      change (∫ s in (0 : ℝ)..t, β (naedDictMap ξ (h' s)) + B (x s)) = _ at hadd
      simp_rw [naedVectorField_def, hh'.init] at hftc
      rw [hadd] at hftc
      rw [integratedForcingPath_zero, sub_zero, integratedForcingPath_def, add_assoc, hftc,
        add_sub_cancel]
    · rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact (hh'.hasDerivWithinAt s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
          fun u hu ↦ ⟨hu.1.le, hu.2.le.trans ht.2⟩))
  exact ProbabilityTheory.eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
    hlip (continuous_integratedForcingPath B hx) hsol

private lemma naed_existsUnique_global_solution_of_lipschitz {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h ∧
      ∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
        IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h' → EqOn h' h (Icc 0 T) :=
  ⟨naedTrajectory (naedDictMap ξ) β B h₀ x,
    isNAEDSolutionOn_naedTrajectory ξ hL hT hΞ β B h₀ hx,
    fun _ hh' ↦ eqOn_naedTrajectory_of_isNAEDSolutionOn ξ hL hT hΞ β B h₀ hx hh'⟩

/-- **Global Existence and Uniqueness for the Fourier Dictionary NAED System**: for period
$L > 0$, frequency bound $K$, finite mode table `modes : Fin d → Fin m → ℕ` with
`modes j i ≤ 2 * K`, $T \ge 0$, and continuous $x$, the Fourier NAED IVP admits a unique solution
on $[0, T]$. -/
theorem naed_fourier_existsUnique_global_solution {m n d : ℕ}
    {L : ℝ} (hL : 0 < L) (K : ℕ) (modes : Fin d → Fin m → ℕ)
    (hmodes : ∀ j i, modes j i ≤ 2 * K)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    let ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ := fun j h ↦ fourierDictElem L (modes j) h
    ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h ∧
      ∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
        IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h' → EqOn h' h (Icc 0 T) := by
  intro ξ
  have hC : 0 ≤ 2 * Real.pi * (K : ℝ) / L := by positivity
  have hξ : ∀ j : Fin d, ∀ h₁ ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      ∀ h₂ ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      |ξ j h₁ - ξ j h₂| ≤ ((m : ℝ) * (2 * Real.pi * (K : ℝ) / L)) * ‖h₁ - h₂‖ :=
    fun j h₁ _ h₂ _ ↦ by
      have hlip := (lipschitzWith_fourierDictElem hL K (modes j) (hmodes j)).dist_le_mul h₁ h₂
      rwa [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hC, Real.dist_eq,
        dist_eq_norm] at hlip
  exact naed_existsUnique_global_solution_of_lipschitz ξ (by positivity) hT
    (fun h₁ h₂ ↦ (norm_naedDictMap_sub_le ξ (by positivity) hξ (mem_univ h₁) (mem_univ h₂)).1)
    β B h₀ hx

/-- Helper bound: for every $j \in \mathrm{Fin}\ 9$ and $i \in \mathrm{Fin}\ 2$, the 2D Fourier
mode pair $(j / 3, j \bmod 3)$ satisfies $\mathrm{mode}_i \le 2 \cdot 1 = 2$. -/
private lemma fourierModePairM2K1_le_two (j : Fin 9) (i : Fin 2) :
    (![j.val / 3, j.val % 3] : Fin 2 → ℕ) i ≤ 2 * 1 := by
  have hj : j.val < 9 := j.isLt
  fin_cases i
  · change j.val / 3 ≤ 2 * 1; omega
  · change j.val % 3 ≤ 2 * 1; omega

/-- Global Lipschitz bound for the 9-element 2D Fourier dictionary map
`naedDictMap (fun j h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h)` with period $L = 10$ and
max frequency $K = 1$: for all $h_1, h_2 \in \mathbb{R}^2$,
$\|\Xi(h_1) - \Xi(h_2)\|_2 \le (6\pi / 5) \|h_1 - h_2\|_2$. -/
theorem norm_naedDictMap_fourierM2K1_sub_le (h₁ h₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖naedDictMap (fun (j : Fin 9) h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h) h₁ -
        naedDictMap (fun (j : Fin 9) h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h) h₂‖ ≤
      (6 * Real.pi / 5) * ‖h₁ - h₂‖ := by
  have hCnonneg : 0 ≤ 2 * Real.pi * ((1 : ℕ) : ℝ) / 10 := by positivity
  have hξ : ∀ j : Fin 9, ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ v ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      |fourierDictElem 10 ![j.val / 3, j.val % 3] u -
        fourierDictElem 10 ![j.val / 3, j.val % 3] v| ≤
        (2 * (2 * Real.pi * ((1 : ℕ) : ℝ) / 10)) * ‖u - v‖ := by
    intro j u _ v _
    have hlip := (lipschitzWith_fourierDictElem (by norm_num : (0 : ℝ) < 10) 1
      ![j.val / 3, j.val % 3] (fourierModePairM2K1_le_two j)).dist_le_mul u v
    rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hCnonneg,
      Real.dist_eq, dist_eq_norm] at hlip
    exact hlip.trans_eq (by norm_num)
  have hdict := (norm_naedDictMap_sub_le
    (fun (j : Fin 9) h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h)
    (by positivity : 0 ≤ 2 * (2 * Real.pi * ((1 : ℕ) : ℝ) / 10)) hξ
    (mem_univ h₁) (mem_univ h₂)).1
  have hs9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hdict.trans_eq (by rw [hs9]; ring)

/-- **Global Existence and Uniqueness for the Linear Taylor Polynomial NAED System**: for any
multi-index table `α : Fin d → Fin m → ℕ` of total degree $\sum_{i=1}^m \alpha_{j,i} \le 1$,
$T \ge 0$, and continuous $x$, the linear Taylor polynomial NAED IVP admits a unique solution on
$[0, T]$. -/
theorem naed_linearPoly_existsUnique_global_solution {m n d : ℕ}
    (α : Fin d → Fin m → ℕ) (hα : ∀ j, ∑ i : Fin m, α j i ≤ 1)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    let ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ := fun j h ↦ taylorMonomial (α j) h
    ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
      IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h ∧
      ∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
        IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h' → EqOn h' h (Icc 0 T) := by
  intro ξ
  have hξ : ∀ j : Fin d, ∀ h₁ ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      ∀ h₂ ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      |ξ j h₁ - ξ j h₂| ≤ (1 : ℝ) * ‖h₁ - h₂‖ := fun j h₁ _ h₂ _ ↦ by
    simpa [ξ, Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_taylorMonomial_of_sum_le_one (α j) (hα j)).dist_le_mul h₁ h₂
  exact naed_existsUnique_global_solution_of_lipschitz ξ (by positivity) hT
    (fun h₁ h₂ ↦ (norm_naedDictMap_sub_le ξ zero_le_one hξ (mem_univ h₁) (mem_univ h₂)).1)
    β B h₀ hx

/-- Helper bound on the difference of integrated forcing paths: for continuous $x, \eta$ and
$t \in [0, T]$, $\|\int_0^t B(x(\tau) + \eta(\tau))\,d\tau - \int_0^t B x(\tau)\,d\tau\| \le
\|B\| \|\eta\|_{L^1([0, T]; \mathbb{R}^n)}$. -/
private lemma norm_integratedForcingPath_add_sub_le {m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {x η : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hη : Continuous η)
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(integratedForcingPath B (x + η) t - integratedForcingPath B (x + η) 0) -
      (integratedForcingPath B x t - integratedForcingPath B x 0)‖ ≤
      ‖B‖ * signalL1Norm T η := by
  rw [integratedForcingPath_zero, integratedForcingPath_zero, sub_zero, sub_zero,
    integratedForcingPath_def, integratedForcingPath_def]
  have hi₁ : IntervalIntegrable (fun τ ↦ B ((x + η) τ)) volume 0 t :=
    (B.continuous.comp (hx.add hη)).intervalIntegrable 0 t
  have hi₂ : IntervalIntegrable (fun τ ↦ B (x τ)) volume 0 t :=
    (B.continuous.comp hx).intervalIntegrable 0 t
  have hinorm : IntervalIntegrable (fun τ ↦ ‖B‖ * ‖η τ‖) volume 0 t :=
    (hη.norm.const_mul ‖B‖).intervalIntegrable 0 t
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  have hcongr : (fun τ ↦ B ((x + η) τ) - B (x τ)) = fun τ ↦ B (η τ) := by
    ext τ; simp [Pi.add_apply, map_add]
  rw [hcongr]
  calc ‖∫ τ in (0 : ℝ)..t, B (η τ)‖
      ≤ ∫ τ in (0 : ℝ)..t, ‖B‖ * ‖η τ‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (.of_forall fun τ _ ↦ B.le_opNorm (η τ)) hinorm
    _ = ‖B‖ * signalL1Norm t η := by
        rw [intervalIntegral.integral_const_mul, signalL1Norm_def]
    _ ≤ ‖B‖ * signalL1Norm T η :=
        mul_le_mul_of_nonneg_left (signalL1Norm_mono_horizon ht.2 hη) (norm_nonneg B)

/-- Integral Grönwall hidden-state perturbation estimate: for any two continuous solutions $h$ and
$\tilde{h}$ of the NAED integral equation on $[0, T]$ ($T \ge 0$) driven by $x$ and $x + \eta$
with the same initial state $h_0$ and $\mathcal{L}$-Lipschitz dictionary $\Xi$,
$\|\tilde{h}(T) - h(T)\| \le C \|\eta\|_{L^1([0, T]; \mathbb{R}^n)}$ where
$C = \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem norm_sub_of_solvesNAEDIntegralEq {m n d : ℕ}
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {x η : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hη : Continuous η)
    {h h_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hh : ProbabilityTheory.SolvesAdditiveIntegralEqOn T (fun w ↦ β (Ξ w))
      (integratedForcingPath B x) h₀ h)
    (hh_tilde : ProbabilityTheory.SolvesAdditiveIntegralEqOn T (fun w ↦ β (Ξ w))
      (integratedForcingPath B (x + η)) h₀ h_tilde) :
    ‖h_tilde T - h T‖ ≤ naedGronwallConst L_Ξ T β B * signalL1Norm T η := by
  have hlip := lipschitzWith_naedDrift hL hΞ β
  have hgron := ProbabilityTheory.norm_sub_le_of_solvesAdditiveIntegralEqOn
    (T := T) (L := L_Ξ * ‖β‖) (δ_φ := 0) (δ_w := ‖B‖ * signalL1Norm T η)
    (φ₁ := fun w ↦ β (Ξ w)) (ψ₁ := fun w ↦ β (Ξ w))
    (w₁ := integratedForcingPath B (x + η)) (w₂ := integratedForcingPath B x)
    (x₁ := h₀) (x₂ := h₀) (γ₁ := h_tilde) (γ₂ := h)
    (mul_nonneg hL (norm_nonneg β)) le_rfl hlip.continuous hlip.continuous
    hlip.norm_sub_le (fun _ ↦ by simp)
    (fun t ht ↦ norm_integratedForcingPath_add_sub_le B hx hη ht)
    hh_tilde hh T ⟨hT, le_rfl⟩
  refine hgron.trans_eq ?_
  rw [sub_self, norm_zero, zero_mul, zero_add, zero_add, naedGronwallConst_def]
  ring_nf

/-- Hidden-state perturbation bound for `naedTrajectory`: if $\Xi$ is $\mathcal{L}$-Lipschitz
($\mathcal{L} \ge 0$), $T \ge 0$, and $x, \eta$ are continuous, then
$\|\mathrm{naedTrajectory}\ \Xi\ \beta\ B\ h_0\ (x + \eta)\ T -
\mathrm{naedTrajectory}\ \Xi\ \beta\ B\ h_0\ x\ T\| \le
\mathrm{naedGronwallConst}\ \mathcal{L}\ T\ \beta\ B \cdot \mathrm{signalL1Norm}\ T\ \eta$. -/
theorem norm_naedTrajectory_sub_le {m n d : ℕ}
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {x η : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hη : Continuous η) :
    ‖naedTrajectory Ξ β B h₀ (x + η) T - naedTrajectory Ξ β B h₀ x T‖ ≤
      naedGronwallConst L_Ξ T β B * signalL1Norm T η :=
  norm_sub_of_solvesNAEDIntegralEq hL hT hΞ β B h₀ hx hη
    (solvesAdditiveIntegralEqOn_naedTrajectory T hL hΞ β B h₀ hx)
    (solvesAdditiveIntegralEqOn_naedTrajectory T hL hΞ β B h₀ (hx.add hη))

/-- **Deterministic perturbation stability of the NAED classifier (general $L_\sigma$-Lipschitz
readout form)**: if $\Xi$ is $\mathcal{L}$-Lipschitz ($\mathcal{L} \ge 0$), `naedReadout A b` is
$L_\sigma$-Lipschitz ($L_\sigma \ge 0$), $T \ge 0$, and $x, \eta$ are continuous, then
$\|\mathscr{C}(x + \eta) - \mathscr{C}(x)\| \le L \|\eta\|_{L^1([0, T]; \mathbb{R}^n)}$ with
$L = L_\sigma \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem naed_deterministic_stability_of_lipschitz_readout {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_σ L_Ξ T : ℝ} (hLσ : 0 ≤ L_σ) (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (hreadout : ∀ h₁ h₂, ‖naedReadout A b h₁ - naedReadout A b h₂‖ ≤ L_σ * ‖h₁ - h₂‖)
    {x η : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hη : Continuous η) :
    ‖naedClassifier Ξ β B A b h₀ T (x + η) - naedClassifier Ξ β B A b h₀ T x‖ ≤
      naedStabilityConst L_σ L_Ξ T β B * signalL1Norm T η := by
  calc ‖naedClassifier Ξ β B A b h₀ T (x + η) - naedClassifier Ξ β B A b h₀ T x‖
      ≤ L_σ * ‖naedTrajectory Ξ β B h₀ (x + η) T - naedTrajectory Ξ β B h₀ x T‖ := hreadout _ _
    _ ≤ L_σ * (naedGronwallConst L_Ξ T β B * signalL1Norm T η) :=
        mul_le_mul_of_nonneg_left (norm_naedTrajectory_sub_le hL hT hΞ β B h₀ hx hη) hLσ
    _ = naedStabilityConst L_σ L_Ξ T β B * signalL1Norm T η := by
        rw [naedStabilityConst_def, mul_assoc]

/-- **Deterministic perturbation stability of the NAED classifier**: for any NAED classifier with
$\mathcal{L}$-Lipschitz dictionary $\Xi : \mathbb{R}^m \to \mathbb{R}^d$ ($\mathcal{L} \ge 0$),
$T \ge 0$, and continuous input signal $x$ and deterministic noise perturbation $\eta$,
$\|\mathscr{C}(x + \eta) - \mathscr{C}(x)\| \le L \|\eta\|_{L^1([0, T]; \mathbb{R}^n)}$ where
$L = \|A\| \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem naed_deterministic_stability {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x η : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hη : Continuous η) :
    ‖naedClassifier Ξ β B A b h₀ T (x + η) - naedClassifier Ξ β B A b h₀ T x‖ ≤
      naedStabilityConst ‖A‖ L_Ξ T β B * signalL1Norm T η :=
  naed_deterministic_stability_of_lipschitz_readout (norm_nonneg A) hL hT hΞ β B A b h₀
    (norm_naedReadout_sub_le A b) hx hη

/-! ### Section 2.4 & Appendix A: Pathwise Wiener Perturbation Stability -/

/-- Pathwise running supremum norm $\sup_{0 \le s \le T} \|W(s)\|_2$ of a vector-valued path
$W : \mathbb{R} \to \mathbb{R}^n$ over $[0, T]$. -/
noncomputable def pathRunningSupNorm {n : ℕ} (T : ℝ) (W : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun s ↦ ‖W s‖) '' Icc 0 T)

theorem pathRunningSupNorm_def {n : ℕ} (T : ℝ) (W : ℝ → EuclideanSpace ℝ (Fin n)) :
    pathRunningSupNorm T W = sSup ((fun s ↦ ‖W s‖) '' Icc 0 T) := by rfl

/-- On a continuous path $W$, `pathRunningSupNorm T W` is attained at some $s \in [0, T]$ whenever
$0 \le T$. -/
theorem exists_mem_Icc_eq_pathRunningSupNorm {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {W : ℝ → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) :
    ∃ s ∈ Icc 0 T, ‖W s‖ = pathRunningSupNorm T W :=
  (isCompact_Icc.image_of_continuousOn hW.norm.continuousOn).sSup_mem
    ((nonempty_Icc.mpr hT).image _)

/-- Pointwise bound $\|W(s)\| \le \mathrm{pathRunningSupNorm}\ T\ W$ for $s \in [0, T]$ on a
continuous path $W$. -/
theorem le_pathRunningSupNorm_of_mem_Icc {n : ℕ} {T s : ℝ} (hs : s ∈ Icc 0 T)
    {W : ℝ → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) :
    ‖W s‖ ≤ pathRunningSupNorm T W :=
  le_csSup (isCompact_Icc.image_of_continuousOn hW.norm.continuousOn).bddAbove ⟨s, hs, rfl⟩

/-- Nonnegativity of `pathRunningSupNorm T W` on a continuous path $W$ for $0 \le T$. -/
theorem pathRunningSupNorm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {W : ℝ → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) :
    0 ≤ pathRunningSupNorm T W :=
  (norm_nonneg (W 0)).trans (le_pathRunningSupNorm_of_mem_Icc ⟨le_rfl, hT⟩ hW)

/-- Upper-bound characterization $\mathrm{pathRunningSupNorm}\ T\ W \le r \iff
\forall s \in [0, T], \|W(s)\| \le r$ on a continuous path $W$ for $0 \le T$. -/
theorem pathRunningSupNorm_le_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {W : ℝ → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) (r : ℝ) :
    pathRunningSupNorm T W ≤ r ↔ ∀ s ∈ Icc 0 T, ‖W s‖ ≤ r := by
  refine ⟨fun h s hs ↦ (le_pathRunningSupNorm_of_mem_Icc hs hW).trans h, fun h ↦ ?_⟩
  obtain ⟨s, hs, heq⟩ := exists_mem_Icc_eq_pathRunningSupNorm hT hW
  exact heq ▸ h s hs

/-- Pathwise Wiener hidden-state stability bound: for an $\mathcal{L}$-Lipschitz dictionary $\Xi$
($\mathcal{L} \ge 0$), continuous $x, W$ with $W(0) = 0$, and $T \ge 0$,
$\|\tilde{h}(T) - h(T)\| \le C \sup_{0 \le s \le T} \|W_s\|$ where
$C = \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem norm_naedWienerTrajectory_sub_le {m n d : ℕ}
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {x W : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hW : Continuous W) (hW0 : W 0 = 0) :
    ‖naedWienerTrajectory Ξ β B h₀ x W T - naedTrajectory Ξ β B h₀ x T‖ ≤
      naedGronwallConst L_Ξ T β B * pathRunningSupNorm T W := by
  have hlip := lipschitzWith_naedDrift hL hΞ β
  have hw_bound : ∀ t ∈ Icc 0 T,
      ‖(wienerForcingPath B x W t - wienerForcingPath B x W 0) -
        (integratedForcingPath B x t - integratedForcingPath B x 0)‖ ≤
        ‖B‖ * pathRunningSupNorm T W := by
    intro t ht
    rw [wienerForcingPath_zero, hW0, map_zero, integratedForcingPath_zero, sub_zero, sub_zero,
      wienerForcingPath_eq_integratedForcingPath_add, add_sub_cancel_left]
    exact (B.le_opNorm (W t)).trans
      (mul_le_mul_of_nonneg_left (le_pathRunningSupNorm_of_mem_Icc ht hW) (norm_nonneg B))
  have hgron := ProbabilityTheory.norm_pathwiseFlow_sub_le
    (T := T) (δ_φ := 0) (δ_w := ‖B‖ * pathRunningSupNorm T W)
    le_rfl hlip hlip (fun _ ↦ by simp)
    (continuous_wienerForcingPath B hx hW) (continuous_integratedForcingPath B hx)
    hw_bound h₀ h₀ ⟨hT, le_rfl⟩
  refine hgron.trans_eq ?_
  change (‖h₀ - h₀‖ + 0 * T + ‖B‖ * pathRunningSupNorm T W) * Real.exp ((L_Ξ * ‖β‖) * T) =
    naedGronwallConst L_Ξ T β B * pathRunningSupNorm T W
  rw [sub_self, norm_zero, zero_mul, zero_add, zero_add, naedGronwallConst_def]
  ring_nf

/-- **Pathwise Wiener perturbation stability of the NAED classifier (general $L_\sigma$-Lipschitz
readout form)**: for continuous $x, W$ with $W(0) = 0$ and $T \ge 0$,
$\|\mathscr{C}(\tilde{x}) - \mathscr{C}(x)\| \le L \sup_{0 \le s \le T} \|W_s\|$. -/
theorem naed_wiener_pathwise_stability_of_lipschitz_readout {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_σ L_Ξ T : ℝ} (hLσ : 0 ≤ L_σ) (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    (hreadout : ∀ h₁ h₂, ‖naedReadout A b h₁ - naedReadout A b h₂‖ ≤ L_σ * ‖h₁ - h₂‖)
    {x W : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hW : Continuous W) (hW0 : W 0 = 0) :
    ‖naedWienerClassifier Ξ β B A b h₀ T x W - naedClassifier Ξ β B A b h₀ T x‖ ≤
      naedStabilityConst L_σ L_Ξ T β B * pathRunningSupNorm T W := by
  calc ‖naedWienerClassifier Ξ β B A b h₀ T x W - naedClassifier Ξ β B A b h₀ T x‖
      ≤ L_σ * ‖naedWienerTrajectory Ξ β B h₀ x W T - naedTrajectory Ξ β B h₀ x T‖ := hreadout _ _
    _ ≤ L_σ * (naedGronwallConst L_Ξ T β B * pathRunningSupNorm T W) :=
        mul_le_mul_of_nonneg_left
          (norm_naedWienerTrajectory_sub_le hL hT hΞ β B h₀ hx hW hW0) hLσ
    _ = naedStabilityConst L_σ L_Ξ T β B * pathRunningSupNorm T W := by
        rw [naedStabilityConst_def, mul_assoc]

/-- **Pathwise Wiener perturbation stability of the NAED classifier**: for an
$\mathcal{L}$-Lipschitz dictionary $\Xi$ ($\mathcal{L} \ge 0$), continuous $x, W$ with $W(0) = 0$,
and $T \ge 0$, $\|\mathscr{C}(\tilde{x}) - \mathscr{C}(x)\| \le L \sup_{0 \le s \le T} \|W_s\|$
where $L = \|A\| \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem naed_wiener_pathwise_stability {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x W : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hW : Continuous W) (hW0 : W 0 = 0) :
    ‖naedWienerClassifier Ξ β B A b h₀ T x W - naedClassifier Ξ β B A b h₀ T x‖ ≤
      naedStabilityConst ‖A‖ L_Ξ T β B * pathRunningSupNorm T W :=
  naed_wiener_pathwise_stability_of_lipschitz_readout (norm_nonneg A) hL hT hΞ β B A b h₀
    (norm_naedReadout_sub_le A b) hx hW hW0

end Papers.arxiv_2011_11096
