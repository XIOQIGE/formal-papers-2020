module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2011_08473.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Zero-Forcing Digital Beamforming and Quadratic-Transform Power Allocation

This module formalizes the digital beamforming design and fractional power allocation algorithm
for reconfigurable intelligent surface (RIS) aided cell-free MIMO downlink communications under
standard Lean axioms (`arXiv:2011.08473v1`).

Given a fixed RIS phase-shift matrix and cascade channel $\mathbf{H} \in \mathbb{C}^{K \times
NN_a}$ with invertible Gram matrix $\mathbf{H}\mathbf{H}^H$, the base stations employ zero-forcing
(ZF) linear precoding $\mathbf{V}_D = \widetilde{\mathbf{V}}_D \mathbf{P}^{1/2}$ with
$\widetilde{\mathbf{V}}_D = \mathbf{H}^H (\mathbf{H}\mathbf{H}^H)^{-1}$ and user power allocation
$\mathbf{P} = \mathrm{diag}(p_1, \dots, p_K)$:

* **Interference Cancellation and Rate Reduction**: Proves $\mathbf{H}\mathbf{V}_D =
  \mathbf{P}^{1/2}$, exact elimination of cross-user channel gains and inter-user interference,
  and closed-form user SINR and sum-rate expressions.
* **System Energy Efficiency vs. Power-Allocation Objective**: Expresses true system energy
  efficiency under ZF precoding in terms of $\mathrm{Tr}(\mathbf{P}^{1/2}
  (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2})$, proves exact agreement with $B$ times the
  reduced power-allocation objective when $\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$, and provides a
  concrete feasible multi-BS counterexample when $\mathbf{H}\mathbf{H}^H \neq \mathbf{I}_K$.
* **Quadratic Transform, Concavity, and Exact ZF Formulation**: Uses the scalar quadratic
  transform (`quadraticTransform`, `quadraticTransformOpt`) to prove completion
  of squares, multiplier optimality, concavity, and equivalence for both the reduced
  power-allocation surrogate $\eta(\mathbf{P}, y)$ and the exact ZF system energy-efficiency
  surrogate for arbitrary invertible $\mathbf{H}\mathbf{H}^H$.
* **Compactness and Concrete Algorithm 1 Convergence**: Proves nonemptiness, closedness, and
  compactness of the ZF feasible power set, existence of an exact maximizer at each concave
  subproblem step, and feasibility, monotonicity, and convergence of the concrete alternating
  maximizer sequence `digitalAlgOptIter` (with no abstract step callbacks).

## Main declarations

* `Papers.arxiv_2011_08473.zfBaseBeamformer`, `powerDiag`, `sqrtPowerDiag`, `invSqrtPowerDiag`,
  `zfBeamformer`: Zero-forcing digital precoder and diagonal user power matrices, with
  `mul_zfBeamformer`, `interUserInterference_zfBeamformer`, `userSINR_zfBeamformer`, and
  `sumRate_zfBeamformer`.
* `Papers.arxiv_2011_08473.bsTransmitPower_zfBeamformer`, `bsTransmitPower_zfBeamformer_eq_sum`,
  `IsFeasibleZFPower`, `convex_isFeasibleZFPower`, `isCompact_isFeasibleZFPower`: Per-BS transmit
  power expansion, convexity, and compactness of the feasible power allocation set.
* `Papers.arxiv_2011_08473.zfPowerAllocNum`, `zfPowerAllocDen`, `zfPowerAllocObj`,
  `energyEfficiency_zfBeamformer_eq`,
  `energyEfficiency_zfBeamformer_eq_mul_zfPowerAllocObj_of_mul_conjTranspose_eq_one`,
  `exists_counterexample_zfPowerAllocDen_ne_totalPower`: Reduced fractional power-allocation
  objective and its exact relationship to `energyEfficiency`.
* `Papers.arxiv_2011_08473.zfQuadTransformObj`, `optimalQuadMultiplier`, `paperQuadMultiplier`,
  `zfQuadTransformObj_eq_sub_sq`, `zfPowerAllocObj_max_iff_zfQuadTransformObj_max`,
  `concaveOn_zfQuadTransformObj`, `exists_counterexample_paperQuadMultiplier`: Quadratic-transform
  equivalence, concavity in user powers, and multiplier counterexample.
* `Papers.arxiv_2011_08473.exactZFQuadTransformObj`, `exactZFOptimalQuadMultiplier`,
  `energyEfficiency_zfBeamformer_max_iff_exactZFQuadTransformObj_max`,
  `concaveOn_exactZFQuadTransformObj`: Quadratic-transform equivalence and concavity directly on
  exact ZF `energyEfficiency` for arbitrary invertible $\mathbf{H}\mathbf{H}^H$.
* `Papers.arxiv_2011_08473.exists_isMaxOn_zfQuadTransformObj`, `digitalAlgOptStep`,
  `digitalAlgOptIter`, `digitalAlgOptOutput`, `isFeasibleZFPower_digitalAlgOptIter`,
  `isTwoBlockAlternatingTrajectory_digitalAlgOptIter`,
  `zfPowerAllocObj_digitalAlgOptIter_monotone`, `zfPowerAllocObj_digitalAlgOptIter_tendsto`,
  `exists_subseq_tendsto_digitalAlgOptIter`:
  Concrete callback-free Algorithm 1 iterates, feasibility, two-block alternating trajectory,
  monotonicity, objective convergence, and subsequence compactness.

## Source correspondence

* `arXiv:2011.08473v1`, Section IV-A, Equations (13)–(15)
  (lines 377–404): `zfBaseBeamformer`, `powerDiag`, `sqrtPowerDiag`, `invSqrtPowerDiag`,
  `zfBeamformer`, `userChannelGain_zfBeamformer_same`, `userChannelGain_zfBeamformer_ne`,
  `sumRate_zfBeamformer`, `bsTransmitPower_zfBeamformer`, `IsFeasibleZFPower`, `zfPowerAllocObj`,
  `energyEfficiency_zfBeamformer_eq`,
  `energyEfficiency_zfBeamformer_eq_mul_zfPowerAllocObj_of_mul_conjTranspose_eq_one`.
* `arXiv:2011.08473v1`, Section IV-A, Lemma 1, Equations (16a)–(17)
  (lines 405–421): `zfQuadTransformObj`, `optimalQuadMultiplier`, `paperQuadMultiplier`,
  `zfQuadTransformObj_eq_sub_sq`, `zfPowerAllocObj_max_iff_zfQuadTransformObj_max`,
  `concaveOn_zfQuadTransformObj`, `exactZFQuadTransformObj`, `exactZFOptimalQuadMultiplier`,
  `energyEfficiency_zfBeamformer_max_iff_exactZFQuadTransformObj_max`,
  `concaveOn_exactZFQuadTransformObj`, `convex_isFeasibleZFPower`.
* `arXiv:2011.08473v1`, Section IV-A, Algorithm 1 (lines 422–437):
  `isCompact_isFeasibleZFPower`, `exists_isMaxOn_zfQuadTransformObj`, `digitalAlgOptStep`,
  `digitalAlgOptIter`, `digitalAlgOptOutput`, `isFeasibleZFPower_digitalAlgOptIter`,
  `isTwoBlockAlternatingTrajectory_digitalAlgOptIter`,
  `zfPowerAllocObj_digitalAlgOptIter_monotone`, `zfPowerAllocObj_digitalAlgOptIter_tendsto`,
  `exists_subseq_tendsto_digitalAlgOptIter`.

## Formalization notes

* `arXiv:2011.08473v1`, Section IV-A, Equation (15a) (line 398): Under ZF precoding
  $\mathbf{V}_D = \mathbf{H}^H (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}$ with uniform
  amplifier weight $\omega$, total BS transmit power equals
  $\mathrm{Re}(\mathrm{Tr}(\mathbf{P}^{1/2} (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}))$,
  which simplifies to $\sum_{k=1}^K p_k$ when $\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$
  (`energyEfficiency_zfBeamformer_eq_mul_zfPowerAllocObj_of_mul_conjTranspose_eq_one`) but differs
  in general when $\mathbf{H}\mathbf{H}^H \neq \mathbf{I}_K$
  (`exists_counterexample_zfPowerAllocDen_ne_totalPower`), alongside omitting bandwidth factor $B$.
* `arXiv:2011.08473v1`, Section IV-A, Lemma 1, Equation (17) (line 416): The printed
  multiplier formula omits the square-root exponent $\frac{1}{2}$ on the numerator (and writes
  upper limit $k$ instead of $K$). Completing the square gives unique maximizer
  $y^\star = R^{1/2} / \mathcal{P}$ (`optimalQuadMultiplier`), whereas `paperQuadMultiplier`
  strictly underestimates $R / \mathcal{P}$ whenever $R \notin \{0, 1\}$
  (`exists_counterexample_paperQuadMultiplier`).
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### Zero-Forcing Digital Precoder and Interference Cancellation -/

/-- The unnormalized zero-forcing base precoder
$\widetilde{\mathbf{V}}_D = \mathbf{H}^H (\mathbf{H}\mathbf{H}^H)^{-1} \in
\mathbb{C}^{NN_a \times K}$. -/
noncomputable def zfBaseBeamformer {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) : Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  Hᴴ * (H * Hᴴ)⁻¹

theorem zfBaseBeamformer_def {K N Na : ℕ} (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) :
    zfBaseBeamformer H = Hᴴ * (H * Hᴴ)⁻¹ := by rfl

/-- The $K \times K$ diagonal user power allocation matrix $\mathbf{P} = \mathrm{diag}(p_k)$. -/
def powerDiag {K : ℕ} (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun k ↦ (p k : ℂ))

theorem powerDiag_def {K : ℕ} (p : Fin K → ℝ) :
    powerDiag p = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by rfl

@[simp]
theorem powerDiag_apply_same {K : ℕ} (p : Fin K → ℝ) (k : Fin K) :
    powerDiag p k k = (p k : ℂ) := by simp [powerDiag]

theorem powerDiag_apply_ne {K : ℕ} (p : Fin K → ℝ) {k k' : Fin K} (h : k ≠ k') :
    powerDiag p k k' = 0 := by simp [powerDiag, h]

@[simp]
theorem powerDiag_conjTranspose {K : ℕ} (p : Fin K → ℝ) :
    (powerDiag p)ᴴ = powerDiag p := by
  ext i j; by_cases h : i = j
  · subst h; simp [powerDiag]
  · simp [powerDiag, h, Ne.symm h]

/-- Trace real part of the diagonal user power matrix $\mathbf{P} = \mathrm{diag}(p_k)$ equals
$\sum_{k=1}^K p_k$. -/
@[simp]
theorem trace_powerDiag_re {K : ℕ} (p : Fin K → ℝ) :
    (powerDiag p).trace.re = ∑ k : Fin K, p k := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  simp

/-- The $K \times K$ diagonal square-root power matrix
$\mathbf{P}^{1/2} = \mathrm{diag}(\sqrt{p_k})$. -/
noncomputable def sqrtPowerDiag {K : ℕ} (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ))

theorem sqrtPowerDiag_def {K : ℕ} (p : Fin K → ℝ) :
    sqrtPowerDiag p = Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ)) := by rfl

@[simp]
theorem sqrtPowerDiag_apply_same {K : ℕ} (p : Fin K → ℝ) (k : Fin K) :
    sqrtPowerDiag p k k = (Real.sqrt (p k) : ℂ) := by simp [sqrtPowerDiag]

theorem sqrtPowerDiag_apply_ne {K : ℕ} (p : Fin K → ℝ) {k k' : Fin K} (h : k ≠ k') :
    sqrtPowerDiag p k k' = 0 := by simp [sqrtPowerDiag, h]

@[simp]
theorem sqrtPowerDiag_conjTranspose {K : ℕ} (p : Fin K → ℝ) :
    (sqrtPowerDiag p)ᴴ = sqrtPowerDiag p := by
  ext i j; by_cases h : i = j
  · subst h; simp [sqrtPowerDiag]
  · simp [sqrtPowerDiag, h, Ne.symm h]

/-- For non-negative user powers $p_k \ge 0$, $\mathbf{P}^{1/2} \mathbf{P}^{1/2} = \mathbf{P}$. -/
theorem sqrtPowerDiag_mul_self {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) :
    sqrtPowerDiag p * sqrtPowerDiag p = powerDiag p := by
  rw [sqrtPowerDiag, powerDiag, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]

/-- The $K \times K$ diagonal inverse square-root power matrix
$\mathbf{P}^{-1/2} = \mathrm{diag}(p_k^{-1/2})$. -/
noncomputable def invSqrtPowerDiag {K : ℕ} (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun k ↦ ((Real.sqrt (p k))⁻¹ : ℂ))

theorem invSqrtPowerDiag_def {K : ℕ} (p : Fin K → ℝ) :
    invSqrtPowerDiag p = Matrix.diagonal (fun k ↦ ((Real.sqrt (p k))⁻¹ : ℂ)) := by rfl

@[simp]
theorem invSqrtPowerDiag_apply_same {K : ℕ} (p : Fin K → ℝ) (k : Fin K) :
    invSqrtPowerDiag p k k = ((Real.sqrt (p k))⁻¹ : ℂ) := by simp [invSqrtPowerDiag]

theorem invSqrtPowerDiag_apply_ne {K : ℕ} (p : Fin K → ℝ) {k k' : Fin K} (h : k ≠ k') :
    invSqrtPowerDiag p k k' = 0 := by simp [invSqrtPowerDiag, h]

@[simp]
theorem invSqrtPowerDiag_conjTranspose {K : ℕ} (p : Fin K → ℝ) :
    (invSqrtPowerDiag p)ᴴ = invSqrtPowerDiag p := by
  ext i j; by_cases h : i = j
  · subst h; simp [invSqrtPowerDiag]
  · simp [invSqrtPowerDiag, h, Ne.symm h]

theorem sqrtPowerDiag_mul_invSqrtPowerDiag {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    sqrtPowerDiag p * invSqrtPowerDiag p = 1 := by
  rw [sqrtPowerDiag, invSqrtPowerDiag, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun k ↦ (Real.sqrt (p k) : ℂ) * ((Real.sqrt (p k))⁻¹ : ℂ)) = fun _ ↦ 1 := by
    ext k; exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (hp k)).ne')
  rw [hdiag, Matrix.diagonal_one]

theorem invSqrtPowerDiag_mul_sqrtPowerDiag {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 < p k) :
    invSqrtPowerDiag p * sqrtPowerDiag p = 1 := by
  rw [invSqrtPowerDiag, sqrtPowerDiag, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun k ↦ ((Real.sqrt (p k))⁻¹ : ℂ) * (Real.sqrt (p k) : ℂ)) = fun _ ↦ 1 := by
    ext k; exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (hp k)).ne')
  rw [hdiag, Matrix.diagonal_one]

/-- The zero-forcing digital beamformer with power allocation
$\mathbf{V}_D = \widetilde{\mathbf{V}}_D \mathbf{P}^{1/2} =
\mathbf{H}^H (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}$. -/
noncomputable def zfBeamformer {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) :
    Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  zfBaseBeamformer H * sqrtPowerDiag p

theorem zfBeamformer_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) :
    zfBeamformer H p = zfBaseBeamformer H * sqrtPowerDiag p := by rfl

/-- Right-inverse property of the base zero-forcing precoder: when $\mathbf{H}\mathbf{H}^H$ is
invertible, $\mathbf{H}\widetilde{\mathbf{V}}_D = \mathbf{I}_K$. -/
theorem mul_zfBaseBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) :
    H * zfBaseBeamformer H = 1 := by
  rw [zfBaseBeamformer, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (H * Hᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hH)

/-- Under zero-forcing digital beamforming with invertible $\mathbf{H}\mathbf{H}^H$,
$\mathbf{H}\mathbf{V}_D = \mathbf{P}^{1/2}$. -/
theorem mul_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) (p : Fin K → ℝ) :
    H * zfBeamformer H p = sqrtPowerDiag p := by
  rw [zfBeamformer, ← Matrix.mul_assoc, mul_zfBaseBeamformer hH, Matrix.one_mul]

/-- Desired-user channel gain under zero-forcing beamforming:
$\mathbf{H}_k \mathbf{V}_{D,k} = \sqrt{p_k}$. -/
theorem userChannelGain_zfBeamformer_same {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) (k : Fin K) :
    userChannelGain H (zfBeamformer H p) k k = (Real.sqrt (p k) : ℂ) := by
  rw [userChannelGain_def, mul_zfBeamformer hH, sqrtPowerDiag_apply_same]

/-- Magnitude of the desired-user channel gain under zero-forcing beamforming:
$|\mathbf{H}_k \mathbf{V}_{D,k}| = \sqrt{p_k}$. -/
theorem norm_userChannelGain_zfBeamformer_same {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) (k : Fin K) :
    ‖userChannelGain H (zfBeamformer H p) k k‖ = Real.sqrt (p k) := by
  rw [userChannelGain_zfBeamformer_same hH, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Complete elimination of cross-user channel gains under zero-forcing beamforming:
$\mathbf{H}_k \mathbf{V}_{D,k'} = 0$ for all $k' \neq k$. -/
theorem userChannelGain_zfBeamformer_ne {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k) :
    userChannelGain H (zfBeamformer H p) k k' = 0 := by
  rw [userChannelGain_def, mul_zfBeamformer hH, sqrtPowerDiag_apply_ne p hne.symm]

/-- Vanishing cross-user channel gain magnitude under zero-forcing beamforming:
$|\mathbf{H}_k \mathbf{V}_{D,k'}| = 0$ for all $k' \neq k$. -/
theorem norm_userChannelGain_zfBeamformer_ne {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k) :
    ‖userChannelGain H (zfBeamformer H p) k k'‖ = 0 := by
  rw [userChannelGain_zfBeamformer_ne hH p hne, norm_zero]

/-- Complete elimination of inter-user interference signal under zero-forcing beamforming. -/
theorem interUserInterference_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) :
    interUserInterference H (zfBeamformer H p) s k = 0 := by
  rw [interUserInterference_def]; refine Finset.sum_eq_zero (fun k' hk' ↦ ?_)
  rw [userChannelGain_zfBeamformer_ne hH p (Finset.ne_of_mem_erase hk'), zero_mul]

/-- Complete elimination of inter-user interference power under zero-forcing beamforming:
$\sum_{k' \neq k} |\mathbf{H}_k \mathbf{V}_{D,k'}|^2 = 0$. -/
theorem interferencePower_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (p : Fin K → ℝ) (k : Fin K) :
    interferencePower H (zfBeamformer H p) k = 0 := by
  rw [interferencePower_def]; refine Finset.sum_eq_zero (fun k' hk' ↦ ?_)
  rw [norm_userChannelGain_zfBeamformer_ne hH p (Finset.ne_of_mem_erase hk'), sq, mul_zero]

/-- User $k$ SINR under zero-forcing beamforming with $p_k \ge 0$:
$\mathrm{SINR}_k = p_k \sigma^{-2}$. -/
theorem userSINR_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} {k : Fin K} (hpk : 0 ≤ p k) (σ : ℝ) :
    userSINR H (zfBeamformer H p) σ k = p k * σ ^ (-2 : ℤ) := by
  rw [userSINR_def, norm_userChannelGain_zfBeamformer_same hH, interferencePower_zfBeamformer hH,
    zero_add, Real.sq_sqrt hpk, div_eq_mul_inv, zpow_neg, zpow_ofNat]

/-- User $k$ SINR under zero-forcing beamforming written as a quotient $p_k / \sigma^2$. -/
theorem userSINR_zfBeamformer_eq_div {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} {k : Fin K} (hpk : 0 ≤ p k) (σ : ℝ) :
    userSINR H (zfBeamformer H p) σ k = p k / σ ^ 2 := by
  rw [userSINR_def, norm_userChannelGain_zfBeamformer_same hH, interferencePower_zfBeamformer hH,
    zero_add, Real.sq_sqrt hpk]

/-- Achievable data rate of user $k$ under zero-forcing beamforming with $p_k \ge 0$:
$R_k = \log_2(1 + p_k \sigma^{-2})$. -/
theorem userRate_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} {k : Fin K} (hpk : 0 ≤ p k) (σ : ℝ) :
    userRate H (zfBeamformer H p) σ k = Real.logb 2 (1 + p k * σ ^ (-2 : ℤ)) := by
  rw [userRate_def, userSINR_zfBeamformer hH hpk]

/-- System sum rate across all $K$ users under zero-forcing beamforming with $p_k \ge 0$:
$R = \sum_{k=1}^K \log_2(1 + p_k \sigma^{-2})$. -/
theorem sumRate_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (σ : ℝ) :
    sumRate H (zfBeamformer H p) σ = ∑ k : Fin K, Real.logb 2 (1 + p k * σ ^ (-2 : ℤ)) := by
  rw [sumRate_def]; exact Finset.sum_congr rfl (fun k _ ↦ userRate_zfBeamformer hH (hp k) σ)

/-! ### Per-BS Transmit Power, System Energy Efficiency, and Power-Allocation Reduction -/

/-- The $n$-th BS block of the zero-forcing digital beamformer factors as
$\mathbf{V}_{D,n} = \widetilde{\mathbf{V}}_{D,n} \mathbf{P}^{1/2}$. -/
theorem bsBeamformerBlock_zfBeamformer {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) (n : Fin N) :
    bsBeamformerBlock (zfBeamformer H p) n =
      bsBeamformerBlock (zfBaseBeamformer H) n * sqrtPowerDiag p := by
  ext a k; simp [zfBeamformer, Matrix.mul_apply]

/-- The transmit power at BS $n$ under zero-forcing digital beamforming equals
$\mathrm{Re}(\mathrm{Tr}(\mathbf{P}^{1/2} \widetilde{\mathbf{V}}_{D,n}^H
\widetilde{\mathbf{V}}_{D,n} \mathbf{P}^{1/2}))$. -/
theorem bsTransmitPower_zfBeamformer {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) (n : Fin N) :
    bsTransmitPower (zfBeamformer H p) n =
      (sqrtPowerDiag p * (bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
        bsBeamformerBlock (zfBaseBeamformer H) n * sqrtPowerDiag p).trace.re := by
  rw [bsTransmitPower_def, bsBeamformerBlock_zfBeamformer, Matrix.conjTranspose_mul,
    sqrtPowerDiag_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- For non-negative user powers $p_k \ge 0$, the transmit power at BS $n$ under zero-forcing
beamforming is $\sum_{k=1}^K p_k \mathrm{Re}((\widetilde{\mathbf{V}}_{D,n}^H
\widetilde{\mathbf{V}}_{D,n})_{k,k})$. -/
theorem bsTransmitPower_zfBeamformer_eq_sum {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (n : Fin N) :
    bsTransmitPower (zfBeamformer H p) n =
      ∑ k : Fin K, p k *
        (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
          bsBeamformerBlock (zfBaseBeamformer H) n) k k).re := by
  rw [bsTransmitPower_zfBeamformer]
  have htr :
      (sqrtPowerDiag p * (bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
          bsBeamformerBlock (zfBaseBeamformer H) n * sqrtPowerDiag p).trace =
        (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
          bsBeamformerBlock (zfBaseBeamformer H) n) * powerDiag p).trace := by
    calc (sqrtPowerDiag p * (bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n * sqrtPowerDiag p).trace
        = (sqrtPowerDiag p * (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n) * sqrtPowerDiag p)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n) *
            (sqrtPowerDiag p * sqrtPowerDiag p)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n) * powerDiag p).trace := by
          rw [sqrtPowerDiag_mul_self hp]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Matrix.diag_apply, powerDiag, Matrix.mul_diagonal, mul_comm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- When $\mathbf{H}\mathbf{H}^H$ is invertible,
$\mathbf{V}_D^H \mathbf{V}_D = \mathbf{P}^{1/2} (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}$. -/
theorem conjTranspose_mul_zfBeamformer {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) (p : Fin K → ℝ) :
    (zfBeamformer H p)ᴴ * zfBeamformer H p =
      sqrtPowerDiag p * (H * Hᴴ)⁻¹ * sqrtPowerDiag p := by
  have hHerm : (H * Hᴴ)ᴴ = H * Hᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hInvHerm : ((H * Hᴴ)⁻¹)ᴴ = (H * Hᴴ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHerm]
  calc (zfBeamformer H p)ᴴ * zfBeamformer H p
      = sqrtPowerDiag p * ((H * Hᴴ)⁻¹)ᴴ * (H * (Hᴴ * (H * Hᴴ)⁻¹)) * sqrtPowerDiag p := by
        simp only [zfBeamformer, zfBaseBeamformer, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, sqrtPowerDiag_conjTranspose, Matrix.mul_assoc]
    _ = sqrtPowerDiag p * (H * Hᴴ)⁻¹ * 1 * sqrtPowerDiag p := by
        rw [hInvHerm, ← zfBaseBeamformer_def, mul_zfBaseBeamformer hH]
    _ = sqrtPowerDiag p * (H * Hᴴ)⁻¹ * sqrtPowerDiag p := by rw [Matrix.mul_one]

/-- Feasibility of a user power allocation vector $p \in \mathbb{R}^K$ under zero-forcing digital
beamforming. -/
def IsFeasibleZFPower {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ) (p : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ p k) ∧ IsFeasibleDigital P_T (zfBeamformer H p)

theorem isFeasibleZFPower_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ) (p : Fin K → ℝ) :
    IsFeasibleZFPower H P_T p ↔
      (∀ k : Fin K, 0 ≤ p k) ∧ IsFeasibleDigital P_T (zfBeamformer H p) := by rfl

/-- The sum-rate numerator $\sum_{k=1}^K \log_2(1 + p_k \sigma^{-2})$ of the zero-forcing power
allocation problem. -/
noncomputable def zfPowerAllocNum {K : ℕ} (p : Fin K → ℝ) (σ : ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + p k * σ ^ (-2 : ℤ))

theorem zfPowerAllocNum_def {K : ℕ} (p : Fin K → ℝ) (σ : ℝ) :
    zfPowerAllocNum p σ = ∑ k : Fin K, Real.logb 2 (1 + p k * σ ^ (-2 : ℤ)) := by rfl

theorem zfPowerAllocNum_eq_sumRate {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (σ : ℝ) :
    zfPowerAllocNum p σ = sumRate H (zfBeamformer H p) σ :=
  (sumRate_zfBeamformer hH hp σ).symm

theorem zfPowerAllocNum_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (σ : ℝ) :
    0 ≤ zfPowerAllocNum p σ := by
  rw [zfPowerAllocNum]
  refine Finset.sum_nonneg (fun k _ ↦ Real.logb_nonneg (by norm_num) ?_)
  have hterm : 0 ≤ p k * σ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]; exact mul_nonneg (hp k) (inv_nonneg.mpr (sq_nonneg σ))
  linarith

/-- The denominator $\omega \sum_{k=1}^K p_k + \mathcal{P}_s$ of the zero-forcing power allocation
problem. -/
def zfPowerAllocDen {K : ℕ} (p : Fin K → ℝ) (ω P_s : ℝ) : ℝ := ω * (∑ k : Fin K, p k) + P_s

theorem zfPowerAllocDen_def {K : ℕ} (p : Fin K → ℝ) (ω P_s : ℝ) :
    zfPowerAllocDen p ω P_s = ω * (∑ k : Fin K, p k) + P_s := by rfl

theorem zfPowerAllocDen_pos {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ω P_s : ℝ} (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    0 < zfPowerAllocDen p ω P_s := by
  rw [zfPowerAllocDen]
  have hsum : 0 ≤ ∑ k : Fin K, p k := Finset.sum_nonneg (fun k _ ↦ hp k)
  nlinarith

/-- The fractional objective of the zero-forcing power allocation problem. -/
noncomputable def zfPowerAllocObj {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) : ℝ :=
  zfPowerAllocNum p σ / zfPowerAllocDen p ω P_s

theorem zfPowerAllocObj_def {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) :
    zfPowerAllocObj p σ ω P_s = zfPowerAllocNum p σ / zfPowerAllocDen p ω P_s := by rfl

/-- Exact representation of the system energy efficiency under zero-forcing digital beamforming and
uniform power-amplifier weight $\omega$: the numerator equals $B$ times `zfPowerAllocNum`, while
the denominator equals $\omega \, \mathrm{Re}(\mathrm{Tr}(\mathbf{P}^{1/2}
(\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2})) + \mathcal{P}_s$. -/
theorem energyEfficiency_zfBeamformer_eq {K N Na M : ℕ}
    (B : ℝ) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U =
      B * zfPowerAllocNum p σ /
        (ω * (sqrtPowerDiag p * (H * Hᴴ)⁻¹ * sqrtPowerDiag p).trace.re +
          staticPower P_B P_R L P_U) := by
  rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ,
    totalPower_const_omega, conjTranspose_mul_zfBeamformer hH p]

/-- When the cascade channel rows are orthonormal ($\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$) and
$p_k \ge 0$, $\mathbf{V}_D^H \mathbf{V}_D = \mathbf{P}$, total BS transmit power equals
$\sum_{k=1}^K p_k$, and the system energy efficiency under uniform amplifier weight $\omega$ equals
$B$ times `zfPowerAllocObj`. -/
theorem energyEfficiency_zfBeamformer_eq_mul_zfPowerAllocObj_of_mul_conjTranspose_eq_one
    {K N Na M : ℕ} (B : ℝ) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hHH : H * Hᴴ = 1)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    (zfBeamformer H p)ᴴ * zfBeamformer H p = powerDiag p ∧
    ((zfBeamformer H p)ᴴ * zfBeamformer H p).trace.re = ∑ k : Fin K, p k ∧
    energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U =
      B * zfPowerAllocObj p σ ω (staticPower P_B P_R L P_U) := by
  have hUnit : IsUnit (H * Hᴴ) := by rw [hHH]; exact isUnit_one
  have hGram : (zfBeamformer H p)ᴴ * zfBeamformer H p = powerDiag p := by
    rw [conjTranspose_mul_zfBeamformer hUnit p, hHH, inv_one, Matrix.mul_one,
      sqrtPowerDiag_mul_self hp]
  have hTrace : ((zfBeamformer H p)ᴴ * zfBeamformer H p).trace.re = ∑ k : Fin K, p k := by
    rw [hGram, trace_powerDiag_re]
  refine ⟨hGram, hTrace, ?_⟩
  rw [energyEfficiency_zfBeamformer_eq B hUnit hp σ ω P_B P_R L P_U, hHH, inv_one,
    Matrix.mul_one, sqrtPowerDiag_mul_self hp, trace_powerDiag_re, zfPowerAllocObj_def,
    zfPowerAllocDen_def, mul_div_assoc]

/-- Concrete feasible $K = 2, N = 2, N_a = 1, M = 2, L = 2$ counterexample with non-unit Gram
matrix $\mathbf{H}\mathbf{H}^H = 4 \mathbf{I}_2 \neq \mathbf{I}_2$, showing that total BS transmit
power $\sum_{n=1}^N p_t^{(n)} = \frac{3}{2}$ differs from $\sum_{k=1}^K p_k = 6$, so `totalPower`
and `energyEfficiency` differ from `zfPowerAllocDen` and `zfPowerAllocObj`. -/
theorem exists_counterexample_zfPowerAllocDen_ne_totalPower :
    ∃ (H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ) (P_T : Fin 2 → ℝ) (p : Fin 2 → ℝ)
      (P_B P_R P_U : Fin 2 → ℝ),
      IsUnit (H * Hᴴ) ∧ H * Hᴴ ≠ 1 ∧
      (∀ n, 0 < P_T n) ∧ (∀ n, 0 < P_B n) ∧ (∀ m, 0 < P_R m) ∧ (∀ k, 0 < P_U k) ∧
      (∀ k, 0 < p k) ∧ IsFeasibleZFPower H P_T p ∧
      (∑ n : Fin 2, bsTransmitPower (zfBeamformer H p) n) = (3 : ℝ) / 2 ∧
      (∑ k : Fin 2, p k) = 6 ∧
      totalPower (fun _ ↦ 1) P_B P_R 2 P_U (zfBeamformer H p) ≠
        zfPowerAllocDen p 1 (staticPower P_B P_R 2 P_U) ∧
      energyEfficiency 1 H (zfBeamformer H p) 1 (fun _ ↦ 1) P_B P_R 2 P_U ≠
        zfPowerAllocObj p 1 1 (staticPower P_B P_R 2 P_U) := by
  let H₀ : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
    Matrix.of (fun k na ↦ if k = na.1 then 1 else 0)
  let H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ := (2 : ℂ) • H₀
  let P_T : Fin 2 → ℝ := fun _ ↦ 10
  let p : Fin 2 → ℝ := fun _ ↦ 3
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  have hHH : H * Hᴴ = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [H₀] <;> norm_num
  have hInv : (H * Hᴴ)⁻¹ = (4⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hHH]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hUnit : IsUnit (H * Hᴴ) := by
    rw [hHH]; refine ⟨⟨(4 : ℂ) • 1, (4⁻¹ : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  have hNeOne : H * Hᴴ ≠ 1 := by
    intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hHH.symm.trans hEq)
    simp at h00
  have hp_pos : ∀ k : Fin 2, 0 < p k := fun _ ↦ by norm_num [p]
  have hp_nonneg : ∀ k : Fin 2, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hPT_pos : ∀ n : Fin 2, 0 < P_T n := fun _ ↦ by norm_num [P_T]
  have hOnes_pos : ∀ i : Fin 2, 0 < ones i := fun _ ↦ by norm_num [ones]
  have hBase : zfBaseBeamformer H = (2⁻¹ : ℂ) • H₀ᴴ := by
    rw [zfBaseBeamformer, hInv, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul]
    norm_num
  have hFeas : IsFeasibleZFPower H P_T p := by
    refine ⟨hp_nonneg, fun n ↦ ?_⟩
    rw [bsTransmitPower_zfBeamformer_eq_sum H hp_nonneg n, hBase]
    fin_cases n <;> simp [H₀, P_T, p, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
  have hTxSum : (∑ n : Fin 2, bsTransmitPower (zfBeamformer H p) n) = (3 : ℝ) / 2 := by
    rw [sum_bsTransmitPower_eq_trace_re, conjTranspose_mul_zfBeamformer hUnit p, hInv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sqrtPowerDiag_mul_self hp_nonneg,
      Matrix.trace_smul, smul_eq_mul]
    simp [p, Matrix.trace]
    norm_num
  have hPSum : (∑ k : Fin 2, p k) = 6 := by norm_num [p, Fin.sum_univ_two]
  have hStatic : staticPower ones ones 2 ones = 8 := by
    simp [ones, staticPower_const]; norm_num
  have hTotP : totalPower (fun _ ↦ 1) ones ones 2 ones (zfBeamformer H p) = 19 / 2 := by
    rw [totalPower_eq_weighted_transmit_add_staticPower]
    simp only [one_mul, hTxSum, hStatic]; norm_num
  have hDen : zfPowerAllocDen p 1 (staticPower ones ones 2 ones) = 14 := by
    rw [zfPowerAllocDen, hPSum, hStatic]; norm_num
  have hNum : zfPowerAllocNum p 1 = 4 := by
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have harg : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [harg, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num [zfPowerAllocNum, p, Fin.sum_univ_two, hlog4]
  refine ⟨H, P_T, p, ones, ones, ones, hUnit, hNeOne, hPT_pos, hOnes_pos, hOnes_pos,
    hOnes_pos, hp_pos, hFeas, hTxSum, hPSum, by linarith, ?_⟩
  rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hUnit hp_nonneg 1, hTotP,
    zfPowerAllocObj_def, hDen, hNum]
  norm_num

/-! ### Quadratic-Transform Equivalence, Concavity, and Multiplier Optimality -/

/-- Scalar quadratic transform `2 * z * √a - z ^ 2 * b` decoupling numerator `a ≥ 0` and
denominator `b > 0` via auxiliary variable `z ∈ ℝ`. -/
noncomputable def quadraticTransform (a b z : ℝ) : ℝ :=
  2 * z * Real.sqrt a - z ^ 2 * b

theorem quadraticTransform_apply (a b z : ℝ) :
    quadraticTransform a b z = 2 * z * Real.sqrt a - z ^ 2 * b := by rfl

/-- Optimal auxiliary multiplier `√a / b` attaining equality in `quadraticTransform`. -/
noncomputable def quadraticTransformOpt (a b : ℝ) : ℝ :=
  Real.sqrt a / b

theorem quadraticTransformOpt_apply (a b : ℝ) :
    quadraticTransformOpt a b = Real.sqrt a / b := by rfl

private theorem quadraticTransform_sub_div {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) (z : ℝ) :
    quadraticTransform a b z - a / b = -b * (z - Real.sqrt a / b) ^ 2 := by
  calc
    quadraticTransform a b z - a / b
      = (2 * z * Real.sqrt a - z ^ 2 * b) - Real.sqrt a ^ 2 / b := by
        rw [quadraticTransform_apply, Real.sq_sqrt ha]
    _ = -b * (z - Real.sqrt a / b) ^ 2 := by
        field_simp [hb]; ring

private theorem quadraticTransform_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    quadraticTransform a b z ≤ a / b := by
  linarith [quadraticTransform_sub_div ha hb.ne' z,
    mul_nonneg hb.le (sq_nonneg (z - Real.sqrt a / b))]

private theorem quadraticTransform_opt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) :
    quadraticTransform a b (quadraticTransformOpt a b) = a / b := by
  have h := quadraticTransform_sub_div ha hb (quadraticTransformOpt a b)
  rw [quadraticTransformOpt_apply, sub_self, sq, mul_zero, mul_zero, sub_eq_zero] at h; exact h

private theorem quadraticTransform_eq_div_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    quadraticTransform a b z = a / b ↔ z = quadraticTransformOpt a b := by
  constructor
  · intro heq
    have hmul : b * (z - Real.sqrt a / b) ^ 2 = 0 := by
      linarith [quadraticTransform_sub_div ha hb.ne' z]
    rcases mul_eq_zero.mp hmul with hb0 | hsq0
    · exact absurd hb0 hb.ne'
    · rw [quadraticTransformOpt_apply]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl; exact quadraticTransform_opt_eq ha hb.ne'

/-- Two-block alternating maximization trajectory `(x n, y n)` for `f : α → β → ℝ` over `S` and
`T`. -/
structure IsTwoBlockAlternatingTrajectory {α β : Type*}
    (f : α → β → ℝ) (S : Set α) (T : Set β) (x : ℕ → α) (y : ℕ → β) : Prop where
  /-- Every left-block iterate lies in `S`. -/
  mem_left : ∀ n, x n ∈ S
  /-- Every right-block iterate lies in `T`. -/
  mem_right : ∀ n, y n ∈ T
  /-- Each left update maximizes `f · (y n)` over `S`. -/
  opt_left : ∀ n, ∀ x' ∈ S, f x' (y n) ≤ f (x (n + 1)) (y n)
  /-- Each right update maximizes `f (x (n + 1)) ·` over `T`. -/
  opt_right : ∀ n, ∀ y' ∈ T, f (x (n + 1)) y' ≤ f (x (n + 1)) (y (n + 1))

/-- Every two-block alternating maximization trajectory has monotonically non-decreasing values. -/
theorem IsTwoBlockAlternatingTrajectory.monotone_value {α β : Type*}
    {f : α → β → ℝ} {S : Set α} {T : Set β} {x : ℕ → α} {y : ℕ → β}
    (htraj : IsTwoBlockAlternatingTrajectory f S T x y) :
    Monotone (fun n ↦ f (x n) (y n)) :=
  monotone_nat_of_le_succ fun n ↦
    (htraj.opt_left n (x n) (htraj.mem_left n)).trans (htraj.opt_right n (y n) (htraj.mem_right n))

/-- A bounded two-block alternating maximization trajectory converges to its finite supremum. -/
theorem IsTwoBlockAlternatingTrajectory.tendsto_value {α β : Type*}
    {f : α → β → ℝ} {S : Set α} {T : Set β} {x : ℕ → α} {y : ℕ → β}
    (htraj : IsTwoBlockAlternatingTrajectory f S T x y)
    {U : ℝ} (hbdd : ∀ n, f (x n) (y n) ≤ U) :
    Filter.Tendsto (fun n ↦ f (x n) (y n)) Filter.atTop (nhds (⨆ n, f (x n) (y n))) :=
  tendsto_atTop_ciSup htraj.monotone_value ⟨U, Set.forall_mem_range.mpr hbdd⟩

/-- The quadratic-transform surrogate objective
$\eta(\mathbf{P}, y) = 2 y \left(\sum_{k=1}^K \log_2(1 + p_k \sigma^{-2})\right)^{1/2} -
y^2 \left(\omega \sum_{k=1}^K p_k + \mathcal{P}_s\right)$. -/
noncomputable def zfQuadTransformObj {K : ℕ} (p : Fin K → ℝ) (y σ ω P_s : ℝ) : ℝ :=
  quadraticTransform (zfPowerAllocNum p σ) (zfPowerAllocDen p ω P_s) y

theorem zfQuadTransformObj_def {K : ℕ} (p : Fin K → ℝ) (y σ ω P_s : ℝ) :
    zfQuadTransformObj p y σ ω P_s =
      2 * y * Real.sqrt (zfPowerAllocNum p σ) - y ^ 2 * zfPowerAllocDen p ω P_s :=
  quadraticTransform_apply _ _ _

theorem zfQuadTransformObj_eq_quadraticTransform {K : ℕ} (p : Fin K → ℝ) (y σ ω P_s : ℝ) :
    zfQuadTransformObj p y σ ω P_s =
      quadraticTransform (zfPowerAllocNum p σ) (zfPowerAllocDen p ω P_s) y := by
  rfl

/-- The unique optimal auxiliary multiplier
$y^\star = \frac{\left(\sum_{k=1}^K \log_2(1 + p_k \sigma^{-2})\right)^{1/2}}
{\omega \sum_{k=1}^K p_k + \mathcal{P}_s}$
maximizing the quadratic-transform surrogate $\eta(\mathbf{P}, y)$ over $y \in \mathbb{R}$. -/
noncomputable def optimalQuadMultiplier {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) : ℝ :=
  quadraticTransformOpt (zfPowerAllocNum p σ) (zfPowerAllocDen p ω P_s)

theorem optimalQuadMultiplier_def {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) :
    optimalQuadMultiplier p σ ω P_s =
      Real.sqrt (zfPowerAllocNum p σ) / zfPowerAllocDen p ω P_s :=
  quadraticTransformOpt_apply _ _

theorem optimalQuadMultiplier_eq_quadraticTransformOpt {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) :
    optimalQuadMultiplier p σ ω P_s =
      quadraticTransformOpt (zfPowerAllocNum p σ) (zfPowerAllocDen p ω P_s) := by
  rfl

theorem optimalQuadMultiplier_nonneg {K : ℕ} {p : Fin K → ℝ} {σ ω P_s : ℝ}
    (hDen : 0 ≤ zfPowerAllocDen p ω P_s) :
    0 ≤ optimalQuadMultiplier p σ ω P_s := by
  rw [optimalQuadMultiplier_def]
  exact div_nonneg (Real.sqrt_nonneg _) hDen

/-- The literal auxiliary multiplier formula printed without the square-root exponent $\frac{1}{2}$
on the numerator. -/
noncomputable def paperQuadMultiplier {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) : ℝ :=
  zfPowerAllocNum p σ / zfPowerAllocDen p ω P_s

theorem paperQuadMultiplier_def {K : ℕ} (p : Fin K → ℝ) (σ ω P_s : ℝ) :
    paperQuadMultiplier p σ ω P_s = zfPowerAllocNum p σ / zfPowerAllocDen p ω P_s := by rfl

/-- Completion-of-squares identity for the quadratic-transform surrogate:
$\eta(\mathbf{P}, y) = \frac{R}{\mathcal{P}} -
\mathcal{P} \left(y - \frac{\sqrt{R}}{\mathcal{P}}\right)^2$. -/
theorem zfQuadTransformObj_eq_sub_sq {K : ℕ} {p : Fin K → ℝ} {y σ ω P_s : ℝ}
    (hNum : 0 ≤ zfPowerAllocNum p σ) (hDen : zfPowerAllocDen p ω P_s ≠ 0) :
    zfQuadTransformObj p y σ ω P_s =
      zfPowerAllocObj p σ ω P_s -
        zfPowerAllocDen p ω P_s * (y - optimalQuadMultiplier p σ ω P_s) ^ 2 := by
  have hsub := quadraticTransform_sub_div hNum hDen y
  rw [zfQuadTransformObj_eq_quadraticTransform, zfPowerAllocObj_def, optimalQuadMultiplier_def]
  linarith

/-- The quadratic-transform surrogate is globally bounded above by the fractional power allocation
objective for all $y \in \mathbb{R}$. -/
theorem zfQuadTransformObj_le_zfPowerAllocObj {K : ℕ} {p : Fin K → ℝ} (y : ℝ) {σ ω P_s : ℝ}
    (hNum : 0 ≤ zfPowerAllocNum p σ) (hDen : 0 < zfPowerAllocDen p ω P_s) :
    zfQuadTransformObj p y σ ω P_s ≤ zfPowerAllocObj p σ ω P_s :=
  quadraticTransform_le_div hNum hDen y

/-- Evaluating the quadratic-transform surrogate at `optimalQuadMultiplier` recovers the exact
fractional power allocation objective. -/
theorem zfQuadTransformObj_optimalQuadMultiplier {K : ℕ} {p : Fin K → ℝ} {σ ω P_s : ℝ}
    (hNum : 0 ≤ zfPowerAllocNum p σ) (hDen : zfPowerAllocDen p ω P_s ≠ 0) :
    zfQuadTransformObj p (optimalQuadMultiplier p σ ω P_s) σ ω P_s =
      zfPowerAllocObj p σ ω P_s :=
  quadraticTransform_opt_eq hNum hDen

/-- The quadratic-transform surrogate attains the fractional power allocation objective at $y$ if
and only if $y = \mathrm{optimalQuadMultiplier}\ p\ \sigma\ \omega\ P_s$. -/
theorem zfQuadTransformObj_eq_zfPowerAllocObj_iff {K : ℕ} {p : Fin K → ℝ} {y σ ω P_s : ℝ}
    (hNum : 0 ≤ zfPowerAllocNum p σ) (hDen : 0 < zfPowerAllocDen p ω P_s) :
    zfQuadTransformObj p y σ ω P_s = zfPowerAllocObj p σ ω P_s ↔
      y = optimalQuadMultiplier p σ ω P_s :=
  quadraticTransform_eq_div_iff hNum hDen y

/-- Equivalence between maximizing the fractional zero-forcing power allocation objective over all
feasible user power vectors and jointly maximizing the quadratic-transform surrogate over all
feasible user power vectors and auxiliary multipliers $y \in \mathbb{R}$. -/
theorem zfPowerAllocObj_max_iff_zfQuadTransformObj_max {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ)
    {p_star : Fin K → ℝ} (hFeas_star : IsFeasibleZFPower H P_T p_star)
    (σ : ℝ) {ω P_s : ℝ} (hω : 0 ≤ ω) (hPs : 0 < P_s) :
    (∀ p, IsFeasibleZFPower H P_T p →
      zfPowerAllocObj p σ ω P_s ≤ zfPowerAllocObj p_star σ ω P_s) ↔
    (∀ p, IsFeasibleZFPower H P_T p → ∀ y : ℝ,
      zfQuadTransformObj p y σ ω P_s ≤
        zfQuadTransformObj p_star (optimalQuadMultiplier p_star σ ω P_s) σ ω P_s) := by
  have hNum_star : 0 ≤ zfPowerAllocNum p_star σ := zfPowerAllocNum_nonneg hFeas_star.1 σ
  have hDen_star : 0 < zfPowerAllocDen p_star ω P_s := zfPowerAllocDen_pos hFeas_star.1 hω hPs
  rw [zfQuadTransformObj_optimalQuadMultiplier hNum_star hDen_star.ne']
  constructor
  · intro hMax p hFeas y
    exact (zfQuadTransformObj_le_zfPowerAllocObj y (zfPowerAllocNum_nonneg hFeas.1 σ)
      (zfPowerAllocDen_pos hFeas.1 hω hPs)).trans (hMax p hFeas)
  · intro hMax p hFeas
    rw [← zfQuadTransformObj_optimalQuadMultiplier (zfPowerAllocNum_nonneg hFeas.1 σ)
      (zfPowerAllocDen_pos hFeas.1 hω hPs).ne']
    exact hMax p hFeas (optimalQuadMultiplier p σ ω P_s)

/-- Concavity of the zero-forcing sum-rate numerator $p \mapsto \sum_{k=1}^K \log_2(1 + p_k
\sigma^{-2})$ on the non-negative orthant $\{p \in \mathbb{R}^K \mid \forall k,\, p_k \ge 0\}$. -/
theorem concaveOn_zfPowerAllocNum {K : ℕ} (σ : ℝ) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} (fun p ↦ zfPowerAllocNum p σ) := by
  have hConv : Convex ℝ {p : Fin K → ℝ | ∀ k : Fin K, 0 ≤ p k} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _ k
    exact add_nonneg (mul_nonneg ha (hp₁ k)) (mul_nonneg hb (hp₂ k))
  refine ⟨hConv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [zfPowerAllocNum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  have hc : 0 ≤ σ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]; exact inv_nonneg.mpr (sq_nonneg σ)
  set u₁ := 1 + p₁ k * σ ^ (-2 : ℤ)
  set u₂ := 1 + p₂ k * σ ^ (-2 : ℤ)
  have hu₁ : u₁ ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + p₁ k * σ ^ (-2 : ℤ); nlinarith [hp₁ k]
  have hu₂ : u₂ ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + p₂ k * σ ^ (-2 : ℤ); nlinarith [hp₂ k]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ ha hb hab
  have hcomb : a • u₁ + b • u₂ = 1 + (a • p₁ + b • p₂) k * σ ^ (-2 : ℤ) := by
    simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hab
  rw [hcomb] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hlog hlog2.le

/-- Concavity of the quadratic-transform surrogate $p \mapsto \eta(\mathbf{P}, y)$ on the
non-negative orthant $\{p \in \mathbb{R}^K \mid \forall k,\, p_k \ge 0\}$ for fixed $y \ge 0$. -/
theorem concaveOn_zfQuadTransformObj {K : ℕ} {y : ℝ} (hy : 0 ≤ y) (σ ω P_s : ℝ) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k}
      (fun p ↦ zfQuadTransformObj p y σ ω P_s) := by
  obtain ⟨hConv, hNumConc⟩ := concaveOn_zfPowerAllocNum (K := K) σ
  refine ⟨hConv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hNum₁ : 0 ≤ zfPowerAllocNum p₁ σ := zfPowerAllocNum_nonneg hp₁ σ
  have hNum₂ : 0 ≤ zfPowerAllocNum p₂ σ := zfPowerAllocNum_nonneg hp₂ σ
  have hSqrt₁ := Real.strictConcaveOn_sqrt.concaveOn.2 hNum₁ hNum₂ ha hb hab
  have hSqrt₂ := Real.sqrt_le_sqrt (hNumConc hp₁ hp₂ ha hb hab)
  have hSqrt : a * Real.sqrt (zfPowerAllocNum p₁ σ) + b * Real.sqrt (zfPowerAllocNum p₂ σ) ≤
      Real.sqrt (zfPowerAllocNum (a • p₁ + b • p₂) σ) := hSqrt₁.trans hSqrt₂
  have hDenAff : zfPowerAllocDen (a • p₁ + b • p₂) ω P_s =
      a * zfPowerAllocDen p₁ ω P_s + b * zfPowerAllocDen p₂ ω P_s := by
    simp only [zfPowerAllocDen, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -P_s * hab
  simp only [zfQuadTransformObj_def, smul_eq_mul, hDenAff]
  have hMul := mul_le_mul_of_nonneg_left hSqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hy)
  linarith

/-- Convexity of the feasible user power allocation set
$\{p \in \mathbb{R}^K \mid \mathrm{IsFeasibleZFPower}\ \mathbf{H}\ P_T\ p\}$. -/
theorem convex_isFeasibleZFPower {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ) :
    Convex ℝ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hnn : ∀ k : Fin K, 0 ≤ (a • p₁ + b • p₂) k := fun k ↦
    add_nonneg (mul_nonneg ha (hp₁.1 k)) (mul_nonneg hb (hp₂.1 k))
  refine ⟨hnn, fun n ↦ ?_⟩
  rw [bsTransmitPower_zfBeamformer_eq_sum H hnn n]
  have hlin :
      (∑ k : Fin K, (a • p₁ + b • p₂) k *
          (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n) k k).re) =
        a * bsTransmitPower (zfBeamformer H p₁) n +
          b * bsTransmitPower (zfBeamformer H p₂) n := by
    rw [bsTransmitPower_zfBeamformer_eq_sum H hp₁.1 n,
      bsTransmitPower_zfBeamformer_eq_sum H hp₂.1 n, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  calc a * bsTransmitPower (zfBeamformer H p₁) n + b * bsTransmitPower (zfBeamformer H p₂) n
      ≤ a * P_T n + b * P_T n :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 n) ha)
          (mul_le_mul_of_nonneg_left (hp₂.2 n) hb)
    _ = (a + b) * P_T n := by ring
    _ = P_T n := by rw [hab, one_mul]

/-- Monotone objective improvement of one alternating step of the digital beamforming power
allocation algorithm. -/
theorem zfPowerAllocObj_mono_of_quadTransform_step {K : ℕ}
    {p_old p_new : Fin K → ℝ} {σ ω P_s : ℝ}
    (hNum_old : 0 ≤ zfPowerAllocNum p_old σ) (hNum_new : 0 ≤ zfPowerAllocNum p_new σ)
    (hDen_old : 0 < zfPowerAllocDen p_old ω P_s) (hDen_new : 0 < zfPowerAllocDen p_new ω P_s)
    (hStep : zfQuadTransformObj p_old (optimalQuadMultiplier p_old σ ω P_s) σ ω P_s ≤
      zfQuadTransformObj p_new (optimalQuadMultiplier p_old σ ω P_s) σ ω P_s) :
    zfPowerAllocObj p_old σ ω P_s ≤ zfPowerAllocObj p_new σ ω P_s := by
  calc zfPowerAllocObj p_old σ ω P_s
      = zfQuadTransformObj p_old (optimalQuadMultiplier p_old σ ω P_s) σ ω P_s :=
        (zfQuadTransformObj_optimalQuadMultiplier hNum_old hDen_old.ne').symm
    _ ≤ zfQuadTransformObj p_new (optimalQuadMultiplier p_old σ ω P_s) σ ω P_s := hStep
    _ ≤ zfPowerAllocObj p_new σ ω P_s :=
        zfQuadTransformObj_le_zfPowerAllocObj _ hNum_new hDen_new

/-- Whenever $\mathrm{zfPowerAllocNum}\ p\ \sigma \notin \{0, 1\}$ and
$\mathrm{zfPowerAllocDen}\ p\ \omega\ P_s > 0$, `paperQuadMultiplier` strictly underestimates
`zfPowerAllocObj`. -/
theorem zfQuadTransformObj_paperQuadMultiplier_lt {K : ℕ} {p : Fin K → ℝ} {σ ω P_s : ℝ}
    (hNum_pos : 0 < zfPowerAllocNum p σ) (hNum_ne_one : zfPowerAllocNum p σ ≠ 1)
    (hDen : 0 < zfPowerAllocDen p ω P_s) :
    zfQuadTransformObj p (paperQuadMultiplier p σ ω P_s) σ ω P_s <
      zfPowerAllocObj p σ ω P_s := by
  rw [zfQuadTransformObj_eq_sub_sq hNum_pos.le hDen.ne']
  have hne : paperQuadMultiplier p σ ω P_s ≠ optimalQuadMultiplier p σ ω P_s := by
    rw [paperQuadMultiplier_def, optimalQuadMultiplier_def, ne_eq, div_left_inj₀ hDen.ne']
    intro hEq
    have hsq : zfPowerAllocNum p σ ^ 2 = (Real.sqrt (zfPowerAllocNum p σ)) ^ 2 :=
      congrArg (fun x : ℝ ↦ x ^ 2) hEq
    rw [Real.sq_sqrt hNum_pos.le] at hsq
    have hfac : zfPowerAllocNum p σ * (zfPowerAllocNum p σ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact hNum_pos.ne' h0
    · exact hNum_ne_one (sub_eq_zero.mp h1)
  have hpos : 0 < zfPowerAllocDen p ω P_s *
      (paperQuadMultiplier p σ ω P_s - optimalQuadMultiplier p σ ω P_s) ^ 2 :=
    mul_pos hDen (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Concrete feasible $K = 2, N = 2, N_a = 1$ multi-antenna counterexample showing that the literal
multiplier formula `paperQuadMultiplier` fails to maximize the quadratic-transform surrogate over
$y \in \mathbb{R}$ and strictly underestimates the fractional power allocation objective. -/
theorem exists_counterexample_paperQuadMultiplier :
    ∃ (H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ) (P_T : Fin 2 → ℝ) (p : Fin 2 → ℝ)
      (σ ω P_s : ℝ),
      IsUnit (H * Hᴴ) ∧ (∀ n, 0 < P_T n) ∧ (∀ k, 0 < p k) ∧
      IsFeasibleZFPower H P_T p ∧
      0 < σ ∧ 0 < ω ∧ 0 < P_s ∧
      paperQuadMultiplier p σ ω P_s ≠ optimalQuadMultiplier p σ ω P_s ∧
      zfQuadTransformObj p (paperQuadMultiplier p σ ω P_s) σ ω P_s <
        zfQuadTransformObj p (optimalQuadMultiplier p σ ω P_s) σ ω P_s ∧
      zfQuadTransformObj p (paperQuadMultiplier p σ ω P_s) σ ω P_s <
        zfPowerAllocObj p σ ω P_s := by
  let H : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
    Matrix.of (fun k na ↦ if k = na.1 then 1 else 0)
  let P_T : Fin 2 → ℝ := fun _ ↦ 10
  let p : Fin 2 → ℝ := fun _ ↦ 3
  have hHH : H * Hᴴ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [H]
  have hUnit : IsUnit (H * Hᴴ) := by rw [hHH]; exact isUnit_one
  have hBase : zfBaseBeamformer H = Hᴴ := by rw [zfBaseBeamformer, hHH, inv_one, Matrix.mul_one]
  have hp_pos : ∀ k : Fin 2, 0 < p k := fun _ ↦ by norm_num [p]
  have hPT_pos : ∀ n : Fin 2, 0 < P_T n := fun _ ↦ by norm_num [P_T]
  have hFeas : IsFeasibleZFPower H P_T p := by
    refine ⟨fun k ↦ (hp_pos k).le, fun n ↦ ?_⟩
    rw [bsTransmitPower_zfBeamformer_eq_sum H (fun k ↦ (hp_pos k).le) n, hBase]
    fin_cases n <;> simp [H, P_T, p, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
  have hNum : zfPowerAllocNum p 1 = 4 := by
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have harg : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [harg, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num [zfPowerAllocNum, p, Fin.sum_univ_two, hlog4]
  have hDen : zfPowerAllocDen p 1 2 = 8 := by norm_num [zfPowerAllocDen, p, Fin.sum_univ_two]
  have hNum_pos : 0 < zfPowerAllocNum p 1 := by linarith
  have hNum_ne_one : zfPowerAllocNum p 1 ≠ 1 := by linarith
  have hDen_pos : 0 < zfPowerAllocDen p 1 2 := by linarith
  have hlt := zfQuadTransformObj_paperQuadMultiplier_lt hNum_pos hNum_ne_one hDen_pos
  have hOpt := zfQuadTransformObj_optimalQuadMultiplier hNum_pos.le hDen_pos.ne'
  refine ⟨H, P_T, p, 1, 1, 2, hUnit, hPT_pos, hp_pos, hFeas,
    by norm_num, by norm_num, by norm_num, ?_, ?_, hlt⟩
  · intro hEq; rw [hEq, hOpt] at hlt; exact lt_irrefl _ hlt
  · rwa [hOpt]

/-! ### Compactness and Concrete Algorithm 1 Convergence -/

/-- Global upper bound on the fractional power-allocation objective for positive amplifier weight
$\omega > 0$ and positive static power $\mathcal{P}_s > 0$: using $\ln(1 + x) \le x$ for $x \ge 0$,
$\mathrm{zfPowerAllocObj}\ p\ \sigma\ \omega\ P_s \le \frac{\sigma^{-2}}{\omega \ln 2}$ for every
non-negative user power vector $p \ge 0$. -/
theorem zfPowerAllocObj_le_of_pos_omega {K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (σ : ℝ) {ω P_s : ℝ} (hω : 0 < ω) (hPs : 0 < P_s) :
    zfPowerAllocObj p σ ω P_s ≤ σ ^ (-2 : ℤ) / (ω * Real.log 2) := by
  have hDen_pos : 0 < zfPowerAllocDen p ω P_s := zfPowerAllocDen_pos hp hω.le hPs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ σ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]; exact inv_nonneg.mpr (sq_nonneg σ)
  have hNum_le : zfPowerAllocNum p σ ≤ (σ ^ (-2 : ℤ) / Real.log 2) * ∑ k : Fin K, p k := by
    rw [zfPowerAllocNum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    have hx : 0 ≤ p k * σ ^ (-2 : ℤ) := mul_nonneg (hp k) hc
    have hlog_le : Real.log (1 + p k * σ ^ (-2 : ℤ)) ≤ p k * σ ^ (-2 : ℤ) := by
      have hexp := Real.add_one_le_exp (p k * σ ^ (-2 : ℤ))
      rw [add_comm] at hexp
      have h1 := Real.log_le_log (by linarith) hexp
      rwa [Real.log_exp] at h1
    rw [Real.logb, div_mul_eq_mul_div, mul_comm (σ ^ (-2 : ℤ)) (p k)]
    exact div_le_div_of_nonneg_right hlog_le hlog2.le
  rw [zfPowerAllocObj, div_le_iff₀ hDen_pos]
  have hRhs :
      σ ^ (-2 : ℤ) / (ω * Real.log 2) * zfPowerAllocDen p ω P_s =
        (σ ^ (-2 : ℤ) / Real.log 2) * (∑ k : Fin K, p k) +
          σ ^ (-2 : ℤ) / (ω * Real.log 2) * P_s := by
    rw [zfPowerAllocDen]; field_simp [hω.ne', hlog2.ne']
  have hExtra : 0 ≤ σ ^ (-2 : ℤ) / (ω * Real.log 2) * P_s :=
    mul_nonneg (div_nonneg hc (mul_pos hω hlog2).le) hPs.le
  linarith

private theorem continuousOn_sum_fin {K : ℕ} {X : Type*} [TopologicalSpace X] {u : Set X}
    {f : Fin K → X → ℝ} (hf : ∀ k, ContinuousOn (f k) u) :
    ContinuousOn (fun x ↦ ∑ k : Fin K, f k x) u := by
  classical
  have h : ∀ s : Finset (Fin K), ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) u := fun s ↦
    Finset.induction_on s (by simpa using continuousOn_const) fun a s ha ih ↦ by
      have hsum : (fun x ↦ ∑ k ∈ insert a s, f k x) = f a + fun x ↦ ∑ k ∈ s, f k x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]; exact (hf a).add ih
  exact h Finset.univ

private theorem continuous_sum_fin {K : ℕ} {X : Type*} [TopologicalSpace X]
    {f : Fin K → X → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k : Fin K, f k x) :=
  continuousOn_univ.mp (continuousOn_sum_fin fun k ↦ (hf k).continuousOn)

private theorem bsBlock_gram_diag_re_eq_sum_norm_sq {K N Na : ℕ}
    (V : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) (k : Fin K) :
    (((bsBeamformerBlock V n)ᴴ * bsBeamformerBlock V n) k k).re =
      ∑ a : Fin Na, ‖V (n, a) k‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bsBeamformerBlock_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem sum_zfBaseBeamformer_block_diag_re_pos {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) (k : Fin K) :
    0 < ∑ n : Fin N,
      (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
        bsBeamformerBlock (zfBaseBeamformer H) n) k k).re := by
  have hEq :
      (∑ n : Fin N,
          (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
            bsBeamformerBlock (zfBaseBeamformer H) n) k k).re) =
        ∑ na : Fin N × Fin Na, ‖zfBaseBeamformer H na k‖ ^ 2 := by
    simp only [bsBlock_gram_diag_re_eq_sum_norm_sq]
    exact (Fintype.sum_prod_type (fun na : Fin N × Fin Na ↦ ‖zfBaseBeamformer H na k‖ ^ 2)).symm
  rw [hEq]
  have hnn : ∀ na : Fin N × Fin Na, 0 ≤ ‖zfBaseBeamformer H na k‖ ^ 2 := fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (Finset.sum_nonneg fun na _ ↦ hnn na) fun hZero ↦ ?_
  have hAllZero : ∀ na : Fin N × Fin Na, zfBaseBeamformer H na k = 0 := fun na ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hZero.symm na
      (Finset.mem_univ na)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hOne : (H * zfBaseBeamformer H) k k = 1 := by
    rw [mul_zfBaseBeamformer hH, Matrix.one_apply_eq]
  have hMulZero : (H * zfBaseBeamformer H) k k = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun na _ ↦ by rw [hAllZero na, mul_zero]
  exact one_ne_zero (hOne.symm.trans hMulZero)

/-- The zero power allocation $p = 0$ is feasible under ZF beamforming when $P_T^{(n)} \ge 0$. -/
theorem isFeasibleZFPower_zero {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) :
    IsFeasibleZFPower H P_T 0 := by
  refine ⟨fun _ ↦ le_rfl, fun n ↦ ?_⟩
  rw [bsTransmitPower_zfBeamformer_eq_sum H (p := 0) (fun _ ↦ le_rfl) n]
  simpa using hPT n

/-- The feasible ZF user power set is nonempty whenever $P_T^{(n)} \ge 0$ for all BSs $n$. -/
theorem nonempty_isFeasibleZFPower {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) :
    {p : Fin K → ℝ | IsFeasibleZFPower H P_T p}.Nonempty :=
  ⟨0, isFeasibleZFPower_zero H hPT⟩

/-- Closedness of the feasible ZF user power allocation set. -/
theorem isClosed_isFeasibleZFPower {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (P_T : Fin N → ℝ) :
    IsClosed {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} := by
  let c : Fin N → Fin K → ℝ := fun n k ↦
    (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
      bsBeamformerBlock (zfBaseBeamformer H) n) k k).re
  have hEq :
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} =
        (⋂ k : Fin K, {p : Fin K → ℝ | 0 ≤ p k}) ∩
          (⋂ n : Fin N, {p : Fin K → ℝ | ∑ k : Fin K, p k * c n k ≤ P_T n}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isFeasibleZFPower_def,
      isFeasibleDigital_def]
    refine ⟨fun ⟨hp, hbs⟩ ↦ ⟨hp, fun n ↦ by
      simpa [c, bsTransmitPower_zfBeamformer_eq_sum H hp n] using hbs n⟩,
      fun ⟨hp, hlin⟩ ↦ ⟨hp, fun n ↦ by
        rw [bsTransmitPower_zfBeamformer_eq_sum H hp n]; exact hlin n⟩⟩
  rw [hEq]
  refine IsClosed.inter
    (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    (isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const)
  exact continuous_sum_fin fun k ↦ (continuous_apply k).mul continuous_const

/-- Compactness of the feasible ZF user power allocation set when $\mathbf{H}\mathbf{H}^H$ is
invertible: every feasible $p_k$ lies in a closed bounded interval $[0, M_k]$. -/
theorem isCompact_isFeasibleZFPower {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) (P_T : Fin N → ℝ) :
    IsCompact {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} := by
  let c : Fin N → Fin K → ℝ := fun n k ↦
    (((bsBeamformerBlock (zfBaseBeamformer H) n)ᴴ *
      bsBeamformerBlock (zfBaseBeamformer H) n) k k).re
  let M : Fin K → ℝ := fun k ↦ (∑ n : Fin N, P_T n) / (∑ n : Fin N, c n k)
  refine (isCompact_univ_pi fun k : Fin K ↦ isCompact_Icc (a := 0) (b := M k)).of_isClosed_subset
    (isClosed_isFeasibleZFPower H P_T) ?_
  intro p hp k _
  refine ⟨hp.1 k, ?_⟩
  rw [le_div_iff₀ (sum_zfBaseBeamformer_block_diag_re_pos hH k), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hc_nn : ∀ k' : Fin K, 0 ≤ c n k' := fun k' ↦ by
    simp only [c, bsBlock_gram_diag_re_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc p k * c n k ≤ ∑ k' : Fin K, p k' * c n k' :=
        Finset.single_le_sum (f := fun k' ↦ p k' * c n k')
          (fun k' _ ↦ mul_nonneg (hp.1 k') (hc_nn k')) (Finset.mem_univ k)
    _ = bsTransmitPower (zfBeamformer H p) n := (bsTransmitPower_zfBeamformer_eq_sum H hp.1 n).symm
    _ ≤ P_T n := hp.2 n

/-- Continuity of $p \mapsto \mathrm{zfPowerAllocNum}\ p\ \sigma$ on $\{p \mid \forall k,\,
p_k \ge 0\}$. -/
theorem continuousOn_zfPowerAllocNum {K : ℕ} (σ : ℝ) :
    ContinuousOn (fun p : Fin K → ℝ ↦ zfPowerAllocNum p σ) {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hc : 0 ≤ σ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]; exact inv_nonneg.mpr (sq_nonneg σ)
  refine continuousOn_sum_fin fun k ↦ ?_
  simp only [Real.logb]
  refine ContinuousOn.div_const
    (ContinuousOn.log
      (continuousOn_const.add ((continuous_apply k).continuousOn.mul continuousOn_const))
      fun p hp ↦ (by nlinarith [hp k] : 0 < 1 + p k * σ ^ (-2 : ℤ)).ne') (Real.log 2)

/-- Continuity of $p \mapsto \mathrm{zfQuadTransformObj}\ p\ y\ \sigma\ \omega\ P_s$ on
$\{p \mid \forall k,\, p_k \ge 0\}$. -/
theorem continuousOn_zfQuadTransformObj {K : ℕ} (y σ ω P_s : ℝ) :
    ContinuousOn (fun p : Fin K → ℝ ↦ zfQuadTransformObj p y σ ω P_s)
      {p : Fin K → ℝ | ∀ k, 0 ≤ p k} := by
  have hEq :
      (fun p : Fin K → ℝ ↦ zfQuadTransformObj p y σ ω P_s) =
        fun p ↦ 2 * y * Real.sqrt (zfPowerAllocNum p σ) -
          y ^ 2 * (ω * (∑ k : Fin K, p k) + P_s) := by
    ext p; rw [zfQuadTransformObj_def, zfPowerAllocDen_def]
  rw [hEq]
  refine ContinuousOn.sub
    (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_zfPowerAllocNum σ)))
    (continuousOn_const.mul
      ((continuousOn_const.mul (continuousOn_sum_fin fun k ↦ (continuous_apply k).continuousOn)).add
        continuousOn_const))

/-- Existence of a global maximizer for the concave quadratic-transform subproblem over the compact
nonempty feasible ZF power set whenever $\mathbf{H}\mathbf{H}^H$ is invertible and $P_T^{(n)} \ge
0$. -/
theorem exists_isMaxOn_zfQuadTransformObj {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (y σ ω P_s : ℝ) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      IsMaxOn (fun p ↦ zfQuadTransformObj p y σ ω P_s)
        {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} p_star :=
  (isCompact_isFeasibleZFPower hH P_T).exists_isMaxOn (nonempty_isFeasibleZFPower H hPT)
    ((continuousOn_zfQuadTransformObj y σ ω P_s).mono fun _ hp ↦ hp.1)

/-- Concrete Algorithm 1 maximizer step selecting an exact feasible maximizer of
$p \mapsto \mathrm{zfQuadTransformObj}\ p\ y\ \sigma\ \omega\ P_s$ over the feasible ZF set. -/
noncomputable def digitalAlgOptStep {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s y : ℝ) : Fin K → ℝ :=
  Classical.choose (exists_isMaxOn_zfQuadTransformObj hH hPT y σ ω P_s)

theorem isFeasibleZFPower_digitalAlgOptStep {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s y : ℝ) :
    IsFeasibleZFPower H P_T (digitalAlgOptStep hH hPT σ ω P_s y) :=
  (Classical.choose_spec (exists_isMaxOn_zfQuadTransformObj hH hPT y σ ω P_s)).1

theorem isMaxOn_digitalAlgOptStep {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s y : ℝ) :
    IsMaxOn (fun p ↦ zfQuadTransformObj p y σ ω P_s)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} (digitalAlgOptStep hH hPT σ ω P_s y) :=
  (Classical.choose_spec (exists_isMaxOn_zfQuadTransformObj hH hPT y σ ω P_s)).2

/-- Concrete Algorithm 1 power-allocation iterate sequence alternating the closed-form multiplier
update with the exact compactness-backed maximizer `digitalAlgOptStep`. -/
noncomputable def digitalAlgOptIter {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ) (p₀ : Fin K → ℝ) : ℕ → (Fin K → ℝ)
  | 0 => p₀
  | n + 1 =>
    digitalAlgOptStep hH hPT σ ω P_s
      (optimalQuadMultiplier (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s)

@[simp]
theorem digitalAlgOptIter_zero {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ) (p₀ : Fin K → ℝ) :
    digitalAlgOptIter hH hPT σ ω P_s p₀ 0 = p₀ := by rfl

@[simp]
theorem digitalAlgOptIter_succ {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ) (p₀ : Fin K → ℝ) (n : ℕ) :
    digitalAlgOptIter hH hPT σ ω P_s p₀ (n + 1) =
      digitalAlgOptStep hH hPT σ ω P_s
        (optimalQuadMultiplier (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s) := by rfl

/-- Digital beamformer output of the concrete Algorithm 1 iterate sequence after `numIter` steps. -/
noncomputable def digitalAlgOptOutput {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ)
    (p₀ : Fin K → ℝ) (numIter : ℕ) : Matrix (Fin N × Fin Na) (Fin K) ℂ :=
  zfBeamformer H (digitalAlgOptIter hH hPT σ ω P_s p₀ numIter)

theorem digitalAlgOptOutput_def {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ)
    (p₀ : Fin K → ℝ) (numIter : ℕ) :
    digitalAlgOptOutput hH hPT σ ω P_s p₀ numIter =
      zfBeamformer H (digitalAlgOptIter hH hPT σ ω P_s p₀ numIter) := by rfl

/-- Feasibility of every iterate of the concrete Algorithm 1 sequence `digitalAlgOptIter` and its
associated ZF precoder `digitalAlgOptOutput`, with no abstract step-function callback. -/
theorem isFeasibleZFPower_digitalAlgOptIter {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) (n : ℕ) :
    IsFeasibleZFPower H P_T (digitalAlgOptIter hH hPT σ ω P_s p₀ n) ∧
    IsFeasibleDigital P_T (digitalAlgOptOutput hH hPT σ ω P_s p₀ n) := by
  have hIter : IsFeasibleZFPower H P_T (digitalAlgOptIter hH hPT σ ω P_s p₀ n) := by
    cases n with
    | zero => exact hp₀
    | succ _ => exact isFeasibleZFPower_digitalAlgOptStep hH hPT σ ω P_s _
  exact ⟨hIter, hIter.2⟩

/-- The concrete Algorithm 1 iterate pair `(p_n, y_n)` forms a two-block alternating maximization
trajectory (`IsTwoBlockAlternatingTrajectory`) for `zfQuadTransformObj`. -/
theorem isTwoBlockAlternatingTrajectory_digitalAlgOptIter {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) {p₀ : Fin K → ℝ}
    (hp₀ : IsFeasibleZFPower H P_T p₀) :
    IsTwoBlockAlternatingTrajectory
      (fun p y ↦ zfQuadTransformObj p y σ ω P_s)
      {p : Fin K → ℝ | IsFeasibleZFPower H P_T p} Set.univ
      (digitalAlgOptIter hH hPT σ ω P_s p₀)
      (fun n ↦ optimalQuadMultiplier (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s) := by
  refine ⟨fun n ↦ (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ n).1,
    fun _ ↦ Set.mem_univ _, fun n p' hp' ↦ isMaxOn_digitalAlgOptStep hH hPT σ ω P_s _ hp',
    fun n y' _ ↦ ?_⟩
  have hFeas := (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ (n + 1)).1
  have hNum := zfPowerAllocNum_nonneg hFeas.1 σ
  have hDen := zfPowerAllocDen_pos hFeas.1 hω hPs
  rw [zfQuadTransformObj_optimalQuadMultiplier hNum hDen.ne']
  exact zfQuadTransformObj_le_zfPowerAllocObj y' hNum hDen

private theorem zfPowerAllocObj_digitalAlgOptIter_eq {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) {p₀ : Fin K → ℝ}
    (hp₀ : IsFeasibleZFPower H P_T p₀) :
    (fun n : ℕ ↦ zfPowerAllocObj (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s) =
      fun n : ℕ ↦
        zfQuadTransformObj (digitalAlgOptIter hH hPT σ ω P_s p₀ n)
          (optimalQuadMultiplier (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s) σ ω P_s := by
  ext n
  have hFeas := (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ n).1
  exact (zfQuadTransformObj_optimalQuadMultiplier
    (zfPowerAllocNum_nonneg hFeas.1 σ) (zfPowerAllocDen_pos hFeas.1 hω hPs).ne').symm

/-- Monotone non-decreasing objective sequence along the concrete Algorithm 1 iterates
`digitalAlgOptIter`, with no abstract step callbacks. -/
theorem zfPowerAllocObj_digitalAlgOptIter_monotone {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 ≤ ω) (hPs : 0 < P_s) {p₀ : Fin K → ℝ}
    (hp₀ : IsFeasibleZFPower H P_T p₀) :
    Monotone (fun n : ℕ ↦ zfPowerAllocObj (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s) := by
  rw [zfPowerAllocObj_digitalAlgOptIter_eq hH hPT σ hω hPs hp₀]
  exact (isTwoBlockAlternatingTrajectory_digitalAlgOptIter hH hPT σ hω hPs hp₀).monotone_value

/-- Unconditional convergence of the fractional objective sequence generated by the concrete
Algorithm 1 iterates `digitalAlgOptIter` to its finite supremum whenever $\omega > 0$ and
$\mathcal{P}_s > 0$, with no abstract step callbacks. -/
theorem zfPowerAllocObj_digitalAlgOptIter_tendsto {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ : ℝ) {ω P_s : ℝ}
    (hω : 0 < ω) (hPs : 0 < P_s) {p₀ : Fin K → ℝ}
    (hp₀ : IsFeasibleZFPower H P_T p₀) :
    Filter.Tendsto
      (fun n : ℕ ↦ zfPowerAllocObj (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s)
      Filter.atTop
      (nhds (⨆ n : ℕ, zfPowerAllocObj (digitalAlgOptIter hH hPT σ ω P_s p₀ n) σ ω P_s)) := by
  have hEq := zfPowerAllocObj_digitalAlgOptIter_eq hH hPT σ hω.le hPs hp₀
  rw [hEq]
  refine (isTwoBlockAlternatingTrajectory_digitalAlgOptIter hH hPT σ hω.le hPs hp₀).tendsto_value
    (U := σ ^ (-2 : ℤ) / (ω * Real.log 2)) fun n ↦ ?_
  rw [← congrFun hEq n]
  exact zfPowerAllocObj_le_of_pos_omega
    (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ n).1.1 σ hω hPs

/-- Sequential compactness extraction for the concrete Algorithm 1 iterates: `digitalAlgOptIter`
admits a strictly monotone subsequence converging to a feasible cluster point. -/
theorem exists_subseq_tendsto_digitalAlgOptIter {K N Na : ℕ}
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) (σ ω P_s : ℝ)
    {p₀ : Fin K → ℝ} (hp₀ : IsFeasibleZFPower H P_T p₀) :
    ∃ p_star ∈ {p : Fin K → ℝ | IsFeasibleZFPower H P_T p},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (digitalAlgOptIter hH hPT σ ω P_s p₀ ∘ φ) Filter.atTop (nhds p_star) :=
  (isCompact_isFeasibleZFPower hH P_T).tendsto_subseq
    fun n ↦ (isFeasibleZFPower_digitalAlgOptIter hH hPT σ ω P_s hp₀ n).1

/-! ### Exact Zero-Forcing Energy-Efficiency Quadratic Transform -/

/-- Quadratic-transform surrogate directly for the exact ZF system energy efficiency
`energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U` for arbitrary invertible
$\mathbf{H}\mathbf{H}^H$. -/
noncomputable def exactZFQuadTransformObj {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ)
    (y σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) : ℝ :=
  quadraticTransform (B * zfPowerAllocNum p σ)
    (totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p)) y

theorem exactZFQuadTransformObj_def {K N Na M : ℕ} (B : ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) (y σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U =
      quadraticTransform (B * zfPowerAllocNum p σ)
        (totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p)) y := by rfl

/-- Unique optimal auxiliary multiplier for the exact ZF energy-efficiency quadratic transform. -/
noncomputable def exactZFOptimalQuadMultiplier {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ)
    (σ ω : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) : ℝ :=
  quadraticTransformOpt (B * zfPowerAllocNum p σ)
    (totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p))

theorem exactZFOptimalQuadMultiplier_def {K N Na M : ℕ} (B : ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (p : Fin K → ℝ) (σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U =
      quadraticTransformOpt (B * zfPowerAllocNum p σ)
        (totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p)) := by rfl

/-- Global upper bound relating `exactZFQuadTransformObj` to exact ZF `energyEfficiency`. -/
theorem exactZFQuadTransformObj_le_energyEfficiency {K N Na M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (y σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {L : ℕ} {P_U : Fin K → ℝ} (hs : 0 < staticPower P_B P_R L P_U) :
    exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U ≤
      energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U := by
  rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ, exactZFQuadTransformObj_def]
  exact quadraticTransform_le_div (mul_nonneg hB (zfPowerAllocNum_nonneg hp σ))
    (totalPower_pos (zfBeamformer H p) (fun _ ↦ hω) hs) y

/-- Evaluating `exactZFQuadTransformObj` at `exactZFOptimalQuadMultiplier` recovers exact ZF
`energyEfficiency`. -/
theorem exactZFQuadTransformObj_optimal {K N Na M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {L : ℕ} {P_U : Fin K → ℝ} (hs : 0 < staticPower P_B P_R L P_U) :
    exactZFQuadTransformObj B H p
        (exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U) σ ω P_B P_R L P_U =
      energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U := by
  rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ, exactZFQuadTransformObj_def,
    exactZFOptimalQuadMultiplier_def]
  exact quadraticTransform_opt_eq (mul_nonneg hB (zfPowerAllocNum_nonneg hp σ))
    (totalPower_pos (zfBeamformer H p) (fun _ ↦ hω) hs).ne'

/-- Exact attainment characterization for `exactZFQuadTransformObj` on exact ZF
`energyEfficiency`. -/
theorem exactZFQuadTransformObj_eq_energyEfficiency_iff {K N Na M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (y σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ}
    {L : ℕ} {P_U : Fin K → ℝ} (hs : 0 < staticPower P_B P_R L P_U) :
    exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U =
        energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U ↔
      y = exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U := by
  rw [energyEfficiency_def, ← zfPowerAllocNum_eq_sumRate hH hp σ, exactZFQuadTransformObj_def,
    exactZFOptimalQuadMultiplier_def]
  exact quadraticTransform_eq_div_iff (mul_nonneg hB (zfPowerAllocNum_nonneg hp σ))
    (totalPower_pos (zfBeamformer H p) (fun _ ↦ hω) hs) y

/-- Quadratic-transform equivalence directly on exact ZF `energyEfficiency` for arbitrary
invertible $\mathbf{H}\mathbf{H}^H$. -/
theorem energyEfficiency_zfBeamformer_max_iff_exactZFQuadTransformObj_max {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) {H : Matrix (Fin K) (Fin N × Fin Na) ℂ} (hH : IsUnit (H * Hᴴ))
    (P_T : Fin N → ℝ) {p_star : Fin K → ℝ} (hFeas_star : IsFeasibleZFPower H P_T p_star)
    (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) {P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hs : 0 < staticPower P_B P_R L P_U) :
    (∀ p, IsFeasibleZFPower H P_T p →
      energyEfficiency B H (zfBeamformer H p) σ (fun _ ↦ ω) P_B P_R L P_U ≤
        energyEfficiency B H (zfBeamformer H p_star) σ (fun _ ↦ ω) P_B P_R L P_U) ↔
    (∀ p, IsFeasibleZFPower H P_T p → ∀ y : ℝ,
      exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U ≤
        exactZFQuadTransformObj B H p_star
          (exactZFOptimalQuadMultiplier B H p_star σ ω P_B P_R L P_U)
          σ ω P_B P_R L P_U) := by
  rw [exactZFQuadTransformObj_optimal hB hH hFeas_star.1 σ hω hs]
  refine ⟨fun hMax p hFeas y ↦
    (exactZFQuadTransformObj_le_energyEfficiency hB hH hFeas.1 y σ hω hs).trans (hMax p hFeas),
    fun hMax p hFeas ↦ ?_⟩
  rw [← exactZFQuadTransformObj_optimal hB hH hFeas.1 σ hω hs]
  exact hMax p hFeas (exactZFOptimalQuadMultiplier B H p σ ω P_B P_R L P_U)

/-- Concavity of the exact ZF energy-efficiency quadratic-transform surrogate
$p \mapsto \mathrm{exactZFQuadTransformObj}\ B\ \mathbf{H}\ p\ y\ \sigma\ \omega\ P_B\ P_R\ L\
P_U$ on $\{p \in \mathbb{R}^K \mid \forall k,\, p_k \ge 0\}$ for $B \ge 0$ and $y \ge 0$. -/
theorem concaveOn_exactZFQuadTransformObj {K N Na M : ℕ}
    {B : ℝ} (hB : 0 ≤ B) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    {y : ℝ} (hy : 0 ≤ y) (σ ω : ℝ)
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k}
      (fun p ↦ exactZFQuadTransformObj B H p y σ ω P_B P_R L P_U) := by
  obtain ⟨hConv, hNumConc⟩ := concaveOn_zfPowerAllocNum (K := K) σ
  refine ⟨hConv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hnn : ∀ k : Fin K, 0 ≤ (a • p₁ + b • p₂) k := fun k ↦
    add_nonneg (mul_nonneg ha (hp₁ k)) (mul_nonneg hb (hp₂ k))
  have hBConc :
      a * (B * zfPowerAllocNum p₁ σ) + b * (B * zfPowerAllocNum p₂ σ) ≤
        B * zfPowerAllocNum (a • p₁ + b • p₂) σ := by
    have h := mul_le_mul_of_nonneg_left (hNumConc hp₁ hp₂ ha hb hab) hB
    simp only [smul_eq_mul] at h; linarith
  have hSqrt :
      a * Real.sqrt (B * zfPowerAllocNum p₁ σ) + b * Real.sqrt (B * zfPowerAllocNum p₂ σ) ≤
        Real.sqrt (B * zfPowerAllocNum (a • p₁ + b • p₂) σ) :=
    (Real.strictConcaveOn_sqrt.concaveOn.2 (mul_nonneg hB (zfPowerAllocNum_nonneg hp₁ σ))
      (mul_nonneg hB (zfPowerAllocNum_nonneg hp₂ σ)) ha hb hab).trans (Real.sqrt_le_sqrt hBConc)
  have hDenAff :
      totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H (a • p₁ + b • p₂)) =
        a * totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p₁) +
          b * totalPower (fun _ ↦ ω) P_B P_R L P_U (zfBeamformer H p₂) := by
    simp only [totalPower_eq_weighted_transmit_add_staticPower]
    have hSumAff :
        (∑ n : Fin N, ω * bsTransmitPower (zfBeamformer H (a • p₁ + b • p₂)) n) =
          a * (∑ n : Fin N, ω * bsTransmitPower (zfBeamformer H p₁) n) +
            b * (∑ n : Fin N, ω * bsTransmitPower (zfBeamformer H p₂) n) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [bsTransmitPower_zfBeamformer_eq_sum H hnn n, bsTransmitPower_zfBeamformer_eq_sum H hp₁ n,
        bsTransmitPower_zfBeamformer_eq_sum H hp₂ n, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hSumAff]; linear_combination -(staticPower P_B P_R L P_U) * hab
  simp only [exactZFQuadTransformObj_def, quadraticTransform_apply, smul_eq_mul,
    hDenAff]
  have hMul := mul_le_mul_of_nonneg_left hSqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hy)
  linarith

end Papers.arxiv_2011_08473

end
