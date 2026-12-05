module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.HMC
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2006_03795.KernelPseudoMetric
public import Papers.arxiv_2006_03795.KoopmanKernel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Koopman Hamiltonian Monte Carlo and Parallel Zero-Potential Pre-Runs

This module formalizes Section IV.C and Section IV.D of Srinivasan and Takeishi (*An MCMC Method for
Uncertainty Set Generation via Operator-Theoretic Metrics*, `arXiv:2006.03795v1`, lines 291–309)
under standard Lean axioms:

1. **Euclidean phase-space identification (`matEuclideanEquiv`)**:
   The Frobenius-norm linear isometric equivalence
   `Papers.arxiv_2006_03795.matEuclideanEquiv` between `Matrix (Fin d) (Fin d) ℝ` and
   `EuclideanSpace ℝ (Fin d × Fin d)`, identifying the Euclidean inner product with the matrix
   trace inner product $\langle A, B \rangle = \mathrm{Tr}(A^{\mathsf{T}} B)$ and the unit-mass
   kinetic energy with $\frac{1}{2}\mathrm{Tr}(R^{\mathsf{T}} R)$.
2. **Koopman potential, separable Hamiltonian, and global regularity (Eqs. (8)–(9))**:
   `Papers.arxiv_2006_03795.koopmanPotential` and
   `Papers.arxiv_2006_03795.koopmanHamiltonian`, exact equality with
   `ProbabilityTheory.separableHamiltonian` on `EuclideanSpace ℝ (Fin d × Fin d)` with identity
   mass matrix, Boltzmann exponential recovery $\exp(-U(K)) = \mathcal{L}(K \mid K_0)$, and
   closed-form evaluation and global continuity of $U(K)$ under the truncated exponential distance
   density on continuous kernels (including `featureKernel` and the discounted Koopman kernel
   `koopmanKernel`).
3. **HMC reversibility and stationary posterior invariance (Section IV.C)**:
   `Papers.arxiv_2006_03795.koopmanHmcKernel`, Markov conservation, detailed balance, and exact
   stationarity of the kernel-likelihood target measure
   $\mathcal{L}(K \mid K_0)\,\mathrm{d}K$.
4. **Zero-potential HMC and parallel independent chains (Section IV.D)**:
   Closed-form free-particle leapfrog dynamics
   $\Phi_{\delta, L}(q, p) = (q + L\delta p, p)$ when $U \equiv 0$ and $\nabla U = 0$, exact
   Hamiltonian conservation, unit acceptance probability, Lebesgue volume invariance, and product
   invariance for $k$ parallel independent HMC chains on `Measure.pi`.

## Main declarations

* `Papers.arxiv_2006_03795.matEuclideanEquiv`,
  `Papers.arxiv_2006_03795.inner_matEuclideanEquiv_eq_trace`,
  `Papers.arxiv_2006_03795.hmcKineticEnergy_one_matEuclideanEquiv`.
* `Papers.arxiv_2006_03795.koopmanPotential`,
  `Papers.arxiv_2006_03795.koopmanHamiltonian`,
  `Papers.arxiv_2006_03795.koopmanHamiltonian_eq_separableHamiltonian`,
  `Papers.arxiv_2006_03795.exp_neg_koopmanPotential_eq_kernelLikelihood`,
  `Papers.arxiv_2006_03795.koopmanPotential_truncExp`,
  `Papers.arxiv_2006_03795.continuous_koopmanPotential_truncExp`.
* `Papers.arxiv_2006_03795.koopmanHmcKernel`,
  `Papers.arxiv_2006_03795.isMarkovKernel_koopmanHmcKernel`,
  `Papers.arxiv_2006_03795.isReversible_koopmanHmcKernel`,
  `Papers.arxiv_2006_03795.invariant_koopmanHmcKernel`,
  `Papers.arxiv_2006_03795.invariant_koopmanHmcKernel_likelihood`.
* `Papers.arxiv_2006_03795.leapfrogStep_zero_grad`,
  `Papers.arxiv_2006_03795.leapfrogTrajectory_zero_grad`,
  `Papers.arxiv_2006_03795.separableHamiltonian_zero_potential_leapfrogTrajectory`,
  `Papers.arxiv_2006_03795.hmcHamiltonianAcceptProb_zero_potential_leapfrogTrajectory`,
  `Papers.arxiv_2006_03795.invariant_zeroPotential_hmcKernel`,
  `Papers.arxiv_2006_03795.parallelChainKernel`,
  `Papers.arxiv_2006_03795.invariant_parallelChainKernel`,
  `Papers.arxiv_2006_03795.invariant_parallelZeroPotentialHmcKernel`.

## Source correspondence

* `root.tex` (`arXiv:2006.03795v1`, Section IV.C–IV.D, lines 291–309):
  * Eqs. (8)–(9) (lines 299–300): `Papers.arxiv_2006_03795.koopmanPotential`,
    `Papers.arxiv_2006_03795.koopmanHamiltonian`,
    `Papers.arxiv_2006_03795.koopmanHamiltonian_eq_separableHamiltonian`.
  * Line 302 (global definition and continuity of $U$):
    `Papers.arxiv_2006_03795.koopmanPotential_truncExp`,
    `Papers.arxiv_2006_03795.continuous_koopmanPotential_truncExp`.
  * Lines 292–303 (stationary likelihood posterior under HMC):
    `Papers.arxiv_2006_03795.koopmanHmcKernel`,
    `Papers.arxiv_2006_03795.isReversible_koopmanHmcKernel`,
    `Papers.arxiv_2006_03795.invariant_koopmanHmcKernel`,
    `Papers.arxiv_2006_03795.invariant_koopmanHmcKernel_likelihood`.
  * Lines 305–309 (zero-potential HMC pre-run and parallel HMC chains):
    `Papers.arxiv_2006_03795.leapfrogStep_zero_grad`,
    `Papers.arxiv_2006_03795.leapfrogTrajectory_zero_grad`,
    `Papers.arxiv_2006_03795.invariant_zeroPotential_hmcKernel`,
    `Papers.arxiv_2006_03795.parallelChainKernel`,
    `Papers.arxiv_2006_03795.invariant_parallelZeroPotentialHmcKernel`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2006_03795

section MatrixEuclideanPhaseSpace

/-- Frobenius-norm linear isometric equivalence identifying `d × d` real matrices with
`EuclideanSpace ℝ (Fin d × Fin d)`. -/
noncomputable def matEuclideanEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun A := WithLp.toLp 2 (V := ∀ _ : Fin d × Fin d, ℝ) (fun p : Fin d × Fin d ↦ A p.1 p.2)
  invFun x := Matrix.of (fun i j ↦ x (i, j))
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl
  left_inv A := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    simp_rw [Real.rpow_two]
    exact Fintype.sum_prod_type fun p : Fin d × Fin d ↦ ‖A p.1 p.2‖ ^ 2

/-- Coordinate evaluation of `Papers.arxiv_2006_03795.matEuclideanEquiv`. -/
@[simp, grind =]
theorem matEuclideanEquiv_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d × Fin d) :
    matEuclideanEquiv d A p = A p.1 p.2 := rfl

/-- Entry evaluation of the inverse `(Papers.arxiv_2006_03795.matEuclideanEquiv d).symm`. -/
@[simp, grind =]
theorem matEuclideanEquiv_symm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d × Fin d))
    (i j : Fin d) :
    (matEuclideanEquiv d).symm x i j = x (i, j) := rfl

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin d × Fin d)` corresponds under
`Papers.arxiv_2006_03795.matEuclideanEquiv` to the matrix trace inner product
$\langle A, B \rangle = \mathrm{Tr}(A^{\mathsf{T}} B)$. -/
theorem inner_matEuclideanEquiv_eq_trace (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    inner ℝ (matEuclideanEquiv d A) (matEuclideanEquiv d B) = (Aᵀ * B).trace := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, matEuclideanEquiv_apply]
  simp_rw [mul_comm (B _ _)]
  rw [Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Under `Papers.arxiv_2006_03795.matEuclideanEquiv`, the unit-mass kinetic energy
`ProbabilityTheory.hmcKineticEnergy 1` equals $\frac{1}{2}\mathrm{Tr}(R^{\mathsf{T}} R)$. -/
theorem hmcKineticEnergy_one_matEuclideanEquiv (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityTheory.hmcKineticEnergy (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
      (matEuclideanEquiv d R) = (1 / 2 : ℝ) * (Rᵀ * R).trace := by
  rw [ProbabilityTheory.hmcKineticEnergy_def, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    inner_matEuclideanEquiv_eq_trace]

/-- Measurability of `Papers.arxiv_2006_03795.matEuclideanEquiv`. -/
theorem measurable_matEuclideanEquiv (d : ℕ) : Measurable (matEuclideanEquiv d) := by
  change Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦
    WithLp.toLp 2 (V := ∀ _ : Fin d × Fin d, ℝ) (fun p : Fin d × Fin d ↦ A p.1 p.2)
  fun_prop

/-- Measurability of `(Papers.arxiv_2006_03795.matEuclideanEquiv d).symm`. -/
theorem measurable_matEuclideanEquiv_symm (d : ℕ) : Measurable (matEuclideanEquiv d).symm := by
  change Measurable fun x : EuclideanSpace ℝ (Fin d × Fin d) ↦
    Matrix.of (fun i j ↦ x (i, j))
  fun_prop

end MatrixEuclideanPhaseSpace

section KoopmanHamiltonian

/-- Negative log-likelihood potential $U(K) = -\log \mathcal{L}(K \mid K_0) =
-\log p_D(d_k(K, K_0))$ from Eq. (8). -/
noncomputable def koopmanPotential {α : Type*} (p_D : ℝ → ℝ) (k : α → α → ℝ) (K₀ K : α) : ℝ :=
  -Real.log (kernelLikelihood p_D k K₀ K)

/-- Definitional unfolding of `Papers.arxiv_2006_03795.koopmanPotential`. -/
theorem koopmanPotential_def {α : Type*} (p_D : ℝ → ℝ) (k : α → α → ℝ) (K₀ K : α) :
    koopmanPotential p_D k K₀ K = -Real.log (kernelLikelihood p_D k K₀ K) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2006_03795.koopmanPotential`. -/
@[simp, grind =]
theorem koopmanPotential_apply {α : Type*} (p_D : ℝ → ℝ) (k : α → α → ℝ) (K₀ K : α) :
    koopmanPotential p_D k K₀ K = -Real.log (p_D (kernelPseudoMetric k K K₀)) := rfl

/-- Separable Koopman Hamiltonian $H(K, R) = U(K) + \frac{1}{2}\mathrm{Tr}(R^{\mathsf{T}} R)$ on
`d × d` position and momentum matrices from Eq. (9). -/
noncomputable def koopmanHamiltonian {d : ℕ} (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ K R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  koopmanPotential p_D k K₀ K + (1 / 2 : ℝ) * (Rᵀ * R).trace

/-- Definitional unfolding of `Papers.arxiv_2006_03795.koopmanHamiltonian`. -/
theorem koopmanHamiltonian_def {d : ℕ} (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ K R : Matrix (Fin d) (Fin d) ℝ) :
    koopmanHamiltonian p_D k K₀ K R =
      koopmanPotential p_D k K₀ K + (1 / 2 : ℝ) * (Rᵀ * R).trace := rfl

/-- Pointwise evaluation of `Papers.arxiv_2006_03795.koopmanHamiltonian`. -/
@[simp, grind =]
theorem koopmanHamiltonian_apply {d : ℕ} (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ K R : Matrix (Fin d) (Fin d) ℝ) :
    koopmanHamiltonian p_D k K₀ K R =
      koopmanPotential p_D k K₀ K + (1 / 2 : ℝ) * (Rᵀ * R).trace := rfl

/-- Exact identification of `Papers.arxiv_2006_03795.koopmanHamiltonian` with
`ProbabilityTheory.separableHamiltonian` on `EuclideanSpace ℝ (Fin d × Fin d)` with identity
mass matrix `M = 1`. -/
theorem koopmanHamiltonian_eq_separableHamiltonian {d : ℕ} (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ K R : Matrix (Fin d) (Fin d) ℝ) :
    koopmanHamiltonian p_D k K₀ K R =
      ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
        (fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))
        (matEuclideanEquiv d K, matEuclideanEquiv d R) := by
  rw [koopmanHamiltonian_def, ProbabilityTheory.separableHamiltonian_mk,
    LinearIsometryEquiv.symm_apply_apply, hmcKineticEnergy_one_matEuclideanEquiv]

/-- Boltzmann exponential identity $\exp(-U(K)) = \mathcal{L}(K \mid K_0)$ whenever
$\mathcal{L}(K \mid K_0) > 0$. -/
theorem exp_neg_koopmanPotential_eq_kernelLikelihood {α : Type*} {p_D : ℝ → ℝ}
    {k : α → α → ℝ} {K₀ K : α} (hpos : 0 < kernelLikelihood p_D k K₀ K) :
    Real.exp (-koopmanPotential p_D k K₀ K) = kernelLikelihood p_D k K₀ K := by
  rw [koopmanPotential_def, neg_neg, Real.exp_log hpos]

/-- On the positivity locus $\mathcal{L}(K \mid K_0) > 0$, `ProbabilityTheory.hmcBoltzmannDensity`
for `Papers.arxiv_2006_03795.koopmanPotential` equals `ENNReal.ofReal (kernelLikelihood ...)`. -/
theorem hmcBoltzmannDensity_koopmanPotential_eq_ofReal {α : Type*} {p_D : ℝ → ℝ}
    {k : α → α → ℝ} {K₀ K : α} (hpos : 0 < kernelLikelihood p_D k K₀ K) :
    ProbabilityTheory.hmcBoltzmannDensity (koopmanPotential p_D k K₀) K =
      ENNReal.ofReal (kernelLikelihood p_D k K₀ K) := by
  rw [ProbabilityTheory.hmcBoltzmannDensity_def,
    exp_neg_koopmanPotential_eq_kernelLikelihood hpos]

/-- Measurability of `Papers.arxiv_2006_03795.koopmanPotential` when $p_D$ and
$K \mapsto d_k(K, K_0)$ are measurable. -/
theorem measurable_koopmanPotential {α : Type*} [MeasurableSpace α] {p_D : ℝ → ℝ}
    {k : α → α → ℝ} {K₀ : α} (hp : Measurable p_D)
    (hd : Measurable fun K ↦ kernelPseudoMetric k K K₀) :
    Measurable (koopmanPotential p_D k K₀) :=
  (Real.measurable_log.comp (measurable_kernelLikelihood hp hd)).neg

private lemma one_sub_exp_neg_pos' {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))

/-- Strict positivity of `Papers.arxiv_2006_03795.truncExpDistanceDensity` on $[0, 1]$ for
every rate $r > 0$. -/
theorem truncExpDistanceDensity_pos {r d : ℝ} (hr : 0 < r) (hd : d ∈ Icc (0 : ℝ) 1) :
    0 < truncExpDistanceDensity r d := by
  rw [truncExpDistanceDensity_of_mem hd]
  exact mul_pos (div_pos hr (one_sub_exp_neg_pos' hr)) (Real.exp_pos _)

/-- Strict positivity of the truncated-exponential kernel likelihood whenever
$d_k(K, K_0) \in [0, 1]$ and $r > 0$. -/
theorem kernelLikelihood_truncExp_pos {α : Type*} {r : ℝ} (hr : 0 < r) {k : α → α → ℝ}
    {K₀ K : α} (hd : kernelPseudoMetric k K K₀ ∈ Icc (0 : ℝ) 1) :
    0 < kernelLikelihood (truncExpDistanceDensity r) k K₀ K :=
  truncExpDistanceDensity_pos hr hd

/-- Closed-form potential for the truncated exponential distance density $p_D(d) =
\frac{r}{1 - e^{-r}} e^{-r d}$ on $[0, 1]$:
$U(K) = -\log\bigl(\frac{r}{1 - e^{-r}}\bigr) + r\,d_k(K, K_0)$. -/
theorem koopmanPotential_truncExp {α : Type*} {r : ℝ} (hr : 0 < r) {k : α → α → ℝ}
    {K₀ K : α} (hd : kernelPseudoMetric k K K₀ ∈ Icc (0 : ℝ) 1) :
    koopmanPotential (truncExpDistanceDensity r) k K₀ K =
      -Real.log (r / (1 - Real.exp (-r))) + r * kernelPseudoMetric k K K₀ := by
  have hc : 0 < r / (1 - Real.exp (-r)) := div_pos hr (one_sub_exp_neg_pos' hr)
  rw [koopmanPotential_apply, truncExpDistanceDensity_of_mem hd,
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Continuity of $K \mapsto d_k(K, K_0)$ whenever $K \mapsto k(K, K_0)$ and $K \mapsto k(K, K)$
are continuous and $k(K, K) > 0$ everywhere. -/
theorem continuous_kernelPseudoMetric {α : Type*} [TopologicalSpace α] {k : α → α → ℝ} (K₀ : α)
    (hk₁ : Continuous fun K ↦ k K K₀) (hk₂ : Continuous fun K ↦ k K K)
    (hk_pos : ∀ K, 0 < k K K) :
    Continuous fun K ↦ kernelPseudoMetric k K K₀ := by
  simp_rw [kernelPseudoMetric_def]
  refine Real.continuous_sqrt.comp (continuous_const.sub ((hk₁.pow 2).div (hk₂.mul continuous_const)
    fun K ↦ ?_))
  exact mul_ne_zero (hk_pos K).ne' (hk_pos K₀).ne'

/-- Global continuity of `Papers.arxiv_2006_03795.koopmanPotential` for the truncated
exponential distance density $r > 0$ on any continuous kernel $k$ with $k(K, K) > 0$ and
$d_k(K, K_0) \in [0, 1]$ everywhere. -/
theorem continuous_koopmanPotential_truncExp {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : 0 < r)
    {k : α → α → ℝ} (K₀ : α) (hk₁ : Continuous fun K ↦ k K K₀)
    (hk₂ : Continuous fun K ↦ k K K) (hk_pos : ∀ K, 0 < k K K)
    (hd : ∀ K, kernelPseudoMetric k K K₀ ∈ Icc (0 : ℝ) 1) :
    Continuous (koopmanPotential (truncExpDistanceDensity r) k K₀) := by
  have heq : koopmanPotential (truncExpDistanceDensity r) k K₀ =
      fun K ↦ -Real.log (r / (1 - Real.exp (-r))) + r * kernelPseudoMetric k K K₀ :=
    funext fun K ↦ koopmanPotential_truncExp hr (hd K)
  rw [heq]
  exact continuous_const.add
    (continuous_const.mul (continuous_kernelPseudoMetric K₀ hk₁ hk₂ hk_pos))

/-- Global continuity of `Papers.arxiv_2006_03795.koopmanPotential` for a continuous
nowhere-vanishing feature map $\Phi : \alpha \to \iota \to \mathbb{R}$ and truncated exponential
distance density $r > 0$. -/
theorem continuous_koopmanPotential_truncExp_featureKernel {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] {r : ℝ} (hr : 0 < r) {Φ : α → ι → ℝ} (hΦ : Continuous Φ)
    (hΦ_ne : ∀ K, Φ K ≠ 0) (K₀ : α) :
    Continuous (koopmanPotential (truncExpDistanceDensity r) (featureKernel Φ) K₀) := by
  refine continuous_koopmanPotential_truncExp hr K₀ ?_ ?_
    (fun K ↦ featureKernel_self_pos (hΦ_ne K))
    (fun K ↦ ⟨kernelPseudoMetric_nonneg _ K K₀,
      kernelPseudoMetric_le_one (hΦ_ne K) (hΦ_ne K₀)⟩)
  · simp only [featureKernel_apply]
    fun_prop
  · simp only [featureKernel_apply]
    fun_prop

/-- For positive horizon $1 \le T$ and exterior degree $m \le d$, the cosine-similarity
pseudo-metric induced by the discounted Koopman kernel `koopmanKernel m T lambda` lies in $[0, 1]$
everywhere. -/
theorem kernelPseudoMetric_koopmanKernel_mem_Icc {m d T : ℕ} (hT : 1 ≤ T) (hm : m ≤ d)
    (lambda : ℝ) (K K₀ : Matrix (Fin d) (Fin d) ℝ) :
    kernelPseudoMetric (koopmanKernel m T lambda) K K₀ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨kernelPseudoMetric_nonneg _ K K₀, ?_⟩
  have hK : 0 < koopmanKernel m T lambda K K :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.choose_pos hm))
      (choose_le_koopmanKernel_self hT lambda K)
  have hK₀ : 0 < koopmanKernel m T lambda K₀ K₀ :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.choose_pos hm))
      (choose_le_koopmanKernel_self hT lambda K₀)
  have hden : 0 < koopmanKernel m T lambda K K * koopmanKernel m T lambda K₀ K₀ :=
    mul_pos hK hK₀
  have hquot : 0 ≤ (koopmanKernel m T lambda K K₀) ^ 2 /
      (koopmanKernel m T lambda K K * koopmanKernel m T lambda K₀ K₀) :=
    div_nonneg (sq_nonneg _) hden.le
  rw [kernelPseudoMetric_def]
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one

end KoopmanHamiltonian

section KoopmanHmcKernel

/-- HMC transition kernel on `EuclideanSpace ℝ (Fin d × Fin d)` with identity mass matrix `M = 1`
and negative log-likelihood potential $U(K) = -\log p_D(d_k(K, K_0))$ (Section IV.C). -/
noncomputable def koopmanHmcKernel (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (δ : ℝ) (L : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d × Fin d)) (EuclideanSpace ℝ (Fin d × Fin d)) :=
  ProbabilityTheory.hmcBoltzmannKernel 1
    (fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x)) gradU δ L

/-- Definitional unfolding of `Papers.arxiv_2006_03795.koopmanHmcKernel`. -/
theorem koopmanHmcKernel_def (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
    (δ : ℝ) (L : ℕ) :
    koopmanHmcKernel d p_D k K₀ gradU δ L =
      ProbabilityTheory.hmcBoltzmannKernel 1
        (fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x)) gradU δ L := rfl

/-- Markov conservation for `Papers.arxiv_2006_03795.koopmanHmcKernel`. -/
theorem isMarkovKernel_koopmanHmcKernel (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hU : Measurable fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))
    (hgrad : Measurable gradU) (δ : ℝ) (L : ℕ) :
    IsMarkovKernel (koopmanHmcKernel d p_D k K₀ gradU δ L) :=
  ProbabilityTheory.isMarkovKernel_hmcBoltzmannKernel 1 hU hgrad δ L

/-- Detailed balance (`ProbabilityTheory.Kernel.IsReversible`) of
`Papers.arxiv_2006_03795.koopmanHmcKernel` with respect to the Boltzmann target measure
`volume.withDensity (ProbabilityTheory.hmcBoltzmannDensity ...)`. -/
theorem isReversible_koopmanHmcKernel (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hU : Measurable fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))
    (hgrad : Measurable gradU) (δ : ℝ) (L : ℕ) :
    (koopmanHmcKernel d p_D k K₀ gradU δ L).IsReversible
      (volume.withDensity
        (ProbabilityTheory.hmcBoltzmannDensity
          fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))) :=
  ProbabilityTheory.isReversible_hmcBoltzmannKernel Matrix.PosDef.one hU hgrad δ L

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the Boltzmann target measure under
`Papers.arxiv_2006_03795.koopmanHmcKernel`. -/
theorem invariant_koopmanHmcKernel (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hU : Measurable fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))
    (hgrad : Measurable gradU) (δ : ℝ) (L : ℕ) :
    (koopmanHmcKernel d p_D k K₀ gradU δ L).Invariant
      (volume.withDensity
        (ProbabilityTheory.hmcBoltzmannDensity
          fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))) :=
  ProbabilityTheory.invariant_hmcBoltzmannKernel Matrix.PosDef.one hU hgrad δ L

/-- Exact stationarity of the kernel-likelihood target measure
$\mathcal{L}(K \mid K_0)\,\mathrm{d}K$ under `Papers.arxiv_2006_03795.koopmanHmcKernel`
whenever $\mathcal{L}(K \mid K_0) > 0$ everywhere. -/
theorem invariant_koopmanHmcKernel_likelihood (d : ℕ) (p_D : ℝ → ℝ)
    (k : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hU : Measurable fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x))
    (hgrad : Measurable gradU) (hpos : ∀ K, 0 < kernelLikelihood p_D k K₀ K)
    (δ : ℝ) (L : ℕ) :
    (koopmanHmcKernel d p_D k K₀ gradU δ L).Invariant
      (volume.withDensity
        fun x ↦ ENNReal.ofReal (kernelLikelihood p_D k K₀ ((matEuclideanEquiv d).symm x))) := by
  have hdens :
      ProbabilityTheory.hmcBoltzmannDensity
          (fun x ↦ koopmanPotential p_D k K₀ ((matEuclideanEquiv d).symm x)) =
        fun x ↦ ENNReal.ofReal (kernelLikelihood p_D k K₀ ((matEuclideanEquiv d).symm x)) :=
    funext fun x ↦ hmcBoltzmannDensity_koopmanPotential_eq_ofReal (hpos _)
  rw [← hdens]
  exact invariant_koopmanHmcKernel d p_D k K₀ hU hgrad δ L

end KoopmanHmcKernel

section ZeroPotentialAndParallelHmc

/-- Single-step Störmer–Verlet leapfrog update for zero potential gradient (`gradU = 0`) and
identity mass matrix (`M = 1`): $\Phi_{\delta, 1}(q, p) = (q + \delta p, p)$. -/
theorem leapfrogStep_zero_grad {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ)
    (q p : EuclideanSpace ℝ ι) :
    ProbabilityTheory.leapfrogStep (1 : Matrix ι ι ℝ) 0 δ (q, p) = (q + δ • p, p) := by
  ext : 1 <;> simp

/-- $L$-step Störmer–Verlet leapfrog trajectory for zero potential gradient (`gradU = 0`) and
identity mass matrix (`M = 1`): $\Phi_{\delta, L}(q, p) = (q + (L\delta) p, p)$. -/
theorem leapfrogTrajectory_zero_grad {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) (L : ℕ)
    (q p : EuclideanSpace ℝ ι) :
    ProbabilityTheory.leapfrogTrajectory (1 : Matrix ι ι ℝ) 0 δ L (q, p) =
      (q + ((L : ℝ) * δ) • p, p) := by
  induction L with
  | zero => simp [ProbabilityTheory.leapfrogTrajectory_zero]
  | succ L ih =>
    rw [ProbabilityTheory.leapfrogTrajectory_succ, Function.comp_apply, ih,
      leapfrogStep_zero_grad]
    push_cast
    rw [add_assoc, ← add_smul, add_mul, one_mul]

/-- Exact Hamiltonian conservation along $L$-step leapfrog trajectories for zero potential
$U \equiv 0$ and zero gradient $\nabla U = 0$. -/
theorem separableHamiltonian_zero_potential_leapfrogTrajectory
    {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ProbabilityTheory.separableHamiltonian (1 : Matrix ι ι ℝ) (fun _ ↦ 0)
        (ProbabilityTheory.leapfrogTrajectory (1 : Matrix ι ι ℝ) 0 δ L z) =
      ProbabilityTheory.separableHamiltonian (1 : Matrix ι ι ℝ) (fun _ ↦ 0) z := by
  rcases z with ⟨q, p⟩
  rw [leapfrogTrajectory_zero_grad, ProbabilityTheory.separableHamiltonian_mk,
    ProbabilityTheory.separableHamiltonian_mk]

/-- Unit Hamiltonian acceptance probability along any $L$-step leapfrog proposal when
$U \equiv 0$ and $\nabla U = 0$. -/
theorem hmcHamiltonianAcceptProb_zero_potential_leapfrogTrajectory
    {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ProbabilityTheory.hmcHamiltonianAcceptProb (1 : Matrix ι ι ℝ) (fun _ ↦ 0) z
        (ProbabilityTheory.leapfrogTrajectory (1 : Matrix ι ι ℝ) 0 δ L z) = 1 := by
  rw [ProbabilityTheory.hmcHamiltonianAcceptProb_def,
    separableHamiltonian_zero_potential_leapfrogTrajectory, sub_self, Real.exp_zero,
    ENNReal.ofReal_one, min_self]

/-- The Boltzmann density of the zero potential $U \equiv 0$ is identically $1$. -/
theorem hmcBoltzmannDensity_zero_eq_one {Θ : Type*} :
    ProbabilityTheory.hmcBoltzmannDensity (fun _ : Θ ↦ (0 : ℝ)) = 1 := by
  ext θ
  simp [ProbabilityTheory.hmcBoltzmannDensity_def]

/-- Detailed balance of the zero-potential HMC kernel (`U ≡ 0`, `gradU = 0`, `M = 1`) with
respect to Lebesgue measure `volume`. -/
theorem isReversible_zeroPotential_hmcKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (L : ℕ) :
    (ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix ι ι ℝ) (fun _ ↦ 0) 0 δ L).IsReversible
      volume := by
  have hrev := ProbabilityTheory.isReversible_hmcBoltzmannKernel
    (M := (1 : Matrix ι ι ℝ)) (U := fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ))
    (g := (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    Matrix.PosDef.one measurable_const measurable_const δ L
  simpa only [hmcBoltzmannDensity_zero_eq_one, withDensity_one] using hrev

/-- Lebesgue volume invariance of the zero-potential HMC kernel (`U ≡ 0`, `gradU = 0`, `M = 1`),
modeling the uniform-prior pre-run in Section IV.D. -/
theorem invariant_zeroPotential_hmcKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (L : ℕ) :
    (ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix ι ι ℝ) (fun _ ↦ 0) 0 δ L).Invariant
      volume := by
  have hinv := ProbabilityTheory.invariant_hmcBoltzmannKernel
    (M := (1 : Matrix ι ι ℝ)) (U := fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ))
    (g := (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    Matrix.PosDef.one measurable_const measurable_const δ L
  simpa only [hmcBoltzmannDensity_zero_eq_one, withDensity_one] using hinv

/-- $k$-fold parallel product of a transition kernel $\kappa : \mathrm{Kernel}\,\alpha\,\beta$ on
state tuples `Fin k → α`, running $k$ independent copies in parallel via
`ProbabilityTheory.Kernel.parallelComp` (`∥ₖ`). -/
noncomputable def parallelChainKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (k : ℕ) → Kernel α β → Kernel (Fin k → α) (Fin k → β)
  | 0, _ => ProbabilityTheory.Kernel.const (Fin 0 → α) (Measure.dirac Fin.elim0)
  | k + 1, κ =>
      ((κ ∥ₖ parallelChainKernel k κ).comap
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0)
          (MeasurableEquiv.measurable _)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ β) 0).symm

/-- Markov conservation for `Papers.arxiv_2006_03795.parallelChainKernel`. -/
theorem isMarkovKernel_parallelChainKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (k : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] :
    IsMarkovKernel (parallelChainKernel k κ) := by
  induction k with
  | zero =>
    rw [parallelChainKernel]
    infer_instance
  | succ k ih =>
    rw [parallelChainKernel]
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.univ,
      Set.preimage_univ, ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.parallelComp_apply_univ]
    have hprob := ih.isProbabilityMeasure
      ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0 x).2)
    rw [measure_univ, measure_univ, mul_one]

/-- Pointwise evaluation of `Papers.arxiv_2006_03795.parallelChainKernel k κ` as the finite
product measure `Measure.pi (fun i ↦ κ (x i))`. -/
theorem parallelChainKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (k : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] (x : Fin k → α) :
    parallelChainKernel k κ x = Measure.pi fun i : Fin k ↦ κ (x i) := by
  induction k with
  | zero =>
    rw [parallelChainKernel, ProbabilityTheory.Kernel.const_apply, Measure.pi_of_empty]
    congr 1
  | succ k ih =>
    have : IsMarkovKernel (parallelChainKernel k κ) := isMarkovKernel_parallelChainKernel k κ
    rw [parallelChainKernel, ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _),
      ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.parallelComp_apply,
      MeasurableEquiv.piFinSuccAbove_apply, ih]
    exact (measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ κ (x i)) 0).symm.map_eq

/-- Evaluation of `Papers.arxiv_2006_03795.parallelChainKernel k κ x` on measurable rectangles
`Set.univ.pi s`. -/
theorem parallelChainKernel_apply_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {k : ℕ} (κ : Kernel α β) [IsMarkovKernel κ] (x : Fin k → α)
    (s : Fin k → Set β) :
    parallelChainKernel k κ x (Set.pi univ s) = ∏ i : Fin k, κ (x i) (s i) := by
  rw [parallelChainKernel_apply, Measure.pi_pi]

/-- Tonelli/Fubini factorization of the Lebesgue integral of a product function
$x \mapsto \prod_{i < k} f_i(x_i)$ against `Measure.pi μ`. -/
theorem lintegral_fintype_prod_fin {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : Fin k → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → α, ∏ i : Fin k, f i (x i) ∂Measure.pi μ =
      ∏ i : Fin k, ∫⁻ a : α, f i a ∂μ i := by
  induction k with
  | zero =>
    rw [Measure.pi_of_empty, lintegral_dirac' _ (by fun_prop)]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hmeas_prod : Measurable fun x : Fin (k + 1) → α ↦ ∏ i : Fin (k + 1), f i (x i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
    have hsplit : (fun y : α × (Fin k → α) ↦ ∏ i : Fin (k + 1), f i (e.symm y i)) =
        fun y : α × (Fin k → α) ↦ f 0 y.1 * ∏ j : Fin k, f (Fin.succ j) (y.2 j) := by
      ext y
      rw [Fin.prod_univ_succ]
      simp [e]
    have hmeas_tail : Measurable fun z : Fin k → α ↦ ∏ j : Fin k, f (Fin.succ j) (z j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf (Fin.succ j)).comp (measurable_pi_apply j)
    rw [hsplit, lintegral_prod _ (by fun_prop)]
    dsimp only
    simp only [Fin.succAbove_zero]
    have hinner :
        (fun a : α ↦ ∫⁻ z : Fin k → α, f 0 a * ∏ j : Fin k, f (Fin.succ j) (z j)
          ∂Measure.pi fun j ↦ μ (Fin.succ j)) =
        fun a : α ↦ f 0 a * ∫⁻ z : Fin k → α, ∏ j : Fin k, f (Fin.succ j) (z j)
          ∂Measure.pi fun j ↦ μ (Fin.succ j) :=
      funext fun a ↦ lintegral_const_mul _ hmeas_tail
    rw [hinner, lintegral_mul_const _ (hf 0),
      ih (fun j ↦ μ (Fin.succ j)) (fun j ↦ f (Fin.succ j)) (fun j ↦ hf (Fin.succ j)),
      Fin.prod_univ_succ]

/-- Product-measure invariance of $k$ parallel independent Markov kernels: if each $\kappa$ leaves
$\mu_i$ invariant, then `Papers.arxiv_2006_03795.parallelChainKernel k κ` leaves `Measure.pi μ`
invariant. -/
theorem invariant_parallelChainKernel {α : Type*} [MeasurableSpace α] {k : ℕ}
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Fin k → Measure α} [∀ i, SigmaFinite (μ i)]
    (hinv : ∀ i, κ.Invariant (μ i)) :
    (parallelChainKernel k κ).Invariant (Measure.pi μ) := by
  have : IsMarkovKernel (parallelChainKernel k κ) := isMarkovKernel_parallelChainKernel k κ
  rw [ProbabilityTheory.Kernel.Invariant]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (ProbabilityTheory.Kernel.aemeasurable _)]
  simp_rw [parallelChainKernel_apply_pi κ _ s]
  rw [lintegral_fintype_prod_fin μ (fun i a ↦ κ a (s i))
    (fun i ↦ ProbabilityTheory.Kernel.measurable_coe κ (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.bind_apply (hs i) (ProbabilityTheory.Kernel.aemeasurable _), (hinv i).def]

/-- Identical-marginal specialization of `Papers.arxiv_2006_03795.invariant_parallelChainKernel`:
$k$ parallel copies of $\kappa$ preserve the $k$-fold product measure `Measure.pi (fun _ ↦ ν)`. -/
theorem invariant_parallelChainKernel_const {α : Type*} [MeasurableSpace α] (k : ℕ)
    {κ : Kernel α α} [IsMarkovKernel κ] {ν : Measure α} [SigmaFinite ν]
    (hinv : κ.Invariant ν) :
    (parallelChainKernel k κ).Invariant (Measure.pi fun _ : Fin k ↦ ν) :=
  invariant_parallelChainKernel fun _ ↦ hinv

/-- Product Lebesgue invariance for $k$ parallel independent zero-potential HMC chains
(Section IV.D). -/
theorem invariant_parallelZeroPotentialHmcKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (L : ℕ) :
    (parallelChainKernel k
        (ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix ι ι ℝ) (fun _ ↦ 0) 0 δ L)).Invariant
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ ι))) := by
  have : IsMarkovKernel
      (ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix ι ι ℝ) (fun _ ↦ 0) 0 δ L) :=
    ProbabilityTheory.isMarkovKernel_hmcBoltzmannKernel 1 measurable_const measurable_const δ L
  exact invariant_parallelChainKernel_const k (invariant_zeroPotential_hmcKernel δ L)

/-- Ambient product-space `volume` invariance for $k$ parallel independent zero-potential HMC
chains on `Fin k → EuclideanSpace ℝ ι`. -/
theorem invariant_parallelZeroPotentialHmcKernel_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (L : ℕ) :
    (parallelChainKernel k
        (ProbabilityTheory.hmcBoltzmannKernel (1 : Matrix ι ι ℝ) (fun _ ↦ 0) 0 δ L)).Invariant
      (volume : Measure (Fin k → EuclideanSpace ℝ ι)) := by
  rw [volume_pi]
  exact invariant_parallelZeroPotentialHmcKernel k δ L

/-- Product-posterior invariance for $k$ parallel independent Koopman HMC chains initialized from
the zero-potential pre-run (Section IV.D). -/
theorem invariant_parallelKoopmanHmcKernel (k d : ℕ) (p_D : ℝ → ℝ)
    (k_mat : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {gradU : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d)}
    (hU : Measurable fun x ↦ koopmanPotential p_D k_mat K₀ ((matEuclideanEquiv d).symm x))
    (hgrad : Measurable gradU) (δ : ℝ) (L : ℕ) :
    (parallelChainKernel k (koopmanHmcKernel d p_D k_mat K₀ gradU δ L)).Invariant
      (Measure.pi fun _ : Fin k ↦
        volume.withDensity
          (ProbabilityTheory.hmcBoltzmannDensity
            fun x ↦ koopmanPotential p_D k_mat K₀ ((matEuclideanEquiv d).symm x))) := by
  have : IsMarkovKernel (koopmanHmcKernel d p_D k_mat K₀ gradU δ L) :=
    isMarkovKernel_koopmanHmcKernel d p_D k_mat K₀ hU hgrad δ L
  have : SigmaFinite
      (volume.withDensity
        (ProbabilityTheory.hmcBoltzmannDensity
          fun x ↦ koopmanPotential p_D k_mat K₀ ((matEuclideanEquiv d).symm x))) :=
    SigmaFinite.withDensity_of_ne_top' (ProbabilityTheory.hmcBoltzmannDensity_ne_top _)
  exact invariant_parallelChainKernel_const k
    (invariant_koopmanHmcKernel d p_D k_mat K₀ hU hgrad δ L)

end ZeroPotentialAndParallelHmc

end Papers.arxiv_2006_03795
