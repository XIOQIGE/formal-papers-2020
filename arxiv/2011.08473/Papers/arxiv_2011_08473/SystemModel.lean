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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# RIS-Aided Cell-Free MIMO System Model and Hybrid Beamforming Formulation

This module formalizes the system model, channel decomposition, hybrid beamforming signal model,
achievable data rate, power consumption model, and energy efficiency maximization problem
formulation for a reconfigurable intelligent surface (RIS) aided cell-free MIMO downlink system
under standard Lean axioms (`arXiv:2011.08473v1`).

In this architecture, $N$ base stations (BSs) each equipped with $N_a$ antennas coordinate with
$M$ passive RISs each containing $L$ reconfigurable elements to serve $K$ single-antenna users:

* **RIS Reflection Model**: Each element $(m, l)$ is controlled by a $b$-bit quantizer selecting a
  discrete phase shift $\theta_{m,l} = i_{m,l}\pi / 2^{b-1}$ with
  $i_{m,l} \in \{0, \dots, 2^b - 1\}$ and unit-modulus reflection response
  $q_{m,l} = e^{j\theta_{m,l}}$. The collective response is represented by the $ML \times ML$
  diagonal phase-shift matrix $\mathbf{Q}$ satisfying $\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$.
* **Equivalent Channel Model**: The cascade channel $\mathbf{H} \in \mathbb{C}^{K \times NN_a}$
  combines the direct BS-user channel $\mathbf{H}_D$ and the RIS-reflected channel
  $\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$.
* **Hybrid Beamforming Signal Model**: BSs apply a digital precoder
  $\mathbf{V}_D \in \mathbb{C}^{NN_a \times K}$ to the user symbol vector $\mathbf{s}$, yielding
  received signal $z_k$ decomposed into desired signal, inter-user interference, and additive
  noise $\omega_k$.
* **Energy Efficiency Maximization and Decomposition**: Defines per-user SINR, per-user and sum
  achievable rates, per-BS transmit power $p_t^{(n)} = \mathrm{Re}(\mathrm{Tr}(\mathbf{V}_{D,n}^H
  \mathbf{V}_{D,n}))$, static and total hardware power consumption $\mathcal{P}$, system energy
  efficiency $\eta = B R / \mathcal{P}$, and the joint hybrid beamforming optimization problem
  together with its decomposition into digital and RIS-based analog beamforming subproblems.

## Main declarations

* `Papers.arxiv_2011_08473.discretePhaseShift`, `discretePhaseShift_eq_of_pos`,
  `discretePhaseSet`: Discrete $b$-bit phase shift values $\theta = i \pi / 2^{b-1}$ and the
  finite set of $2^b$ quantized phase shifts.
* `Papers.arxiv_2011_08473.risElementResponse`: Unit-modulus frequency response $e^{j\theta}$.
* `Papers.arxiv_2011_08473.phaseShiftMatrix`, `phaseShiftMatrixFlat`: Diagonal RIS reflection
  matrices $\mathbf{Q}$ indexed over $\mathrm{Fin}\ M \times \mathrm{Fin}\ L$ or flattened index
  $\mathrm{Fin}\ J$, together with unitarity theorems `phaseShiftMatrix_mul_conjTranspose` and
  `conjTranspose_mul_phaseShiftMatrix`.
* `Papers.arxiv_2011_08473.reflectedChannel`, `equivChannel`: Reflected channel
  $\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$ and total equivalent channel
  $\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$, with entrywise
  $M \times L$ path expansion `equivChannel_phaseShiftMatrix_apply`.
* `Papers.arxiv_2011_08473.transmittedSignal`, `userChannelGain`, `desiredSignal`,
  `interUserInterference`, `receivedSignal`: Downlink signal model and decomposition theorem
  `receivedSignal_eq_desired_add_interference`.
* `Papers.arxiv_2011_08473.interferencePower`, `userSINR`, `userRate`, `sumRate`: Achievable
  rate definitions and equivalent-channel expansion `userRate_equivChannel_eq`.
* `Papers.arxiv_2011_08473.bsBeamformerBlock`, `bsTransmitPower`, `staticPower`, `totalPower`,
  `energyEfficiency`: Power consumption and energy efficiency definitions with trace and norm-square
  identities `bsTransmitPower_eq_sum_norm_sq`, `sum_bsTransmitPower_eq_trace_re`, and
  `totalPower_const_omega`.
* `Papers.arxiv_2011_08473.IsFeasibleDigital`, `IsFeasibleRIS`, `IsFeasibleHBF`: Feasibility
  predicates for the joint energy efficiency maximization problem and its two subproblems.

## Source correspondence

* `arXiv:2011.08473v1`, Section II-B, Equations (1)–(2) (lines 242–255):
  `discretePhaseShift`, `discretePhaseShift_eq_of_pos`, `discretePhaseSet`, `risElementResponse`,
  `phaseShiftMatrix`, `phaseShiftMatrixFlat`.
* `arXiv:2011.08473v1`, Section II-C, Equation (3) (lines 256–270):
  `reflectedChannel`, `equivChannel`, `equivChannel_phaseShiftMatrix_apply`.
* `arXiv:2011.08473v1`, Section III-A, Equations (4) and (5)
  (lines 276–302): `transmittedSignal`, `userChannelGain`, `desiredSignal`, `interUserInterference`,
  `receivedSignal`, `receivedSignal_eq_desired_add_interference`.
* `arXiv:2011.08473v1`, Section III-B, Equations (6)–(8) and (10) (lines 303–342):
  `interferencePower`, `userSINR`, `userRate`,
  `userRate_equivChannel_eq`, `sumRate`, `bsBeamformerBlock`, `bsTransmitPower`, `staticPower`,
  `totalPower`, `energyEfficiency`, `IsFeasibleHBF`.
* `arXiv:2011.08473v1`, Section III-C, Equations (11a) and (12a)
  (lines 343–369): `IsFeasibleDigital`, `IsFeasibleRIS`, `hbf_joint_le_iff_subproblems`,
  `isOptimalHBF_imp_subproblems`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### Section II-B: RIS Reflection Model -/

/-- The discrete phase shift $\theta = i \pi / 2^{b-1}$ corresponding to quantization index $i$
under $b$-bit phase quantization. -/
noncomputable def discretePhaseShift (b i : ℕ) : ℝ :=
  (i : ℝ) * Real.pi / (2 : ℝ) ^ ((b : ℤ) - 1)

theorem discretePhaseShift_def (b i : ℕ) :
    discretePhaseShift b i = (i : ℝ) * Real.pi / (2 : ℝ) ^ ((b : ℤ) - 1) := by
  rfl

/-- Algebraic reformulation $\frac{i \pi}{2^{b-1}} = \frac{2 i \pi}{2^b}$ avoiding negative
integer exponents when $b = 0$. -/
theorem discretePhaseShift_eq_two_mul_pi_div (b i : ℕ) :
    discretePhaseShift b i = 2 * (i : ℝ) * Real.pi / (2 : ℝ) ^ b := by
  rw [discretePhaseShift, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one,
    div_div_eq_mul_div]
  ring

/-- For positive bit width $b \ge 1$, `discretePhaseShift b i` equals $\frac{i \pi}{2^{b-1}}$. -/
theorem discretePhaseShift_eq_of_pos {b i : ℕ} (hb : 0 < b) :
    discretePhaseShift b i = (i : ℝ) * Real.pi / (2 : ℝ) ^ (b - 1) := by
  rw [discretePhaseShift_def, ← Nat.cast_pred hb, zpow_natCast]

@[simp]
theorem discretePhaseShift_zero (b : ℕ) : discretePhaseShift b 0 = 0 := by
  simp [discretePhaseShift]

theorem discretePhaseShift_nonneg (b i : ℕ) : 0 ≤ discretePhaseShift b i := by
  rw [discretePhaseShift]
  positivity

/-- The discrete phase shift map $i \mapsto \frac{i \pi}{2^{b-1}}$ is strictly increasing. -/
theorem discretePhaseShift_strictMono (b : ℕ) : StrictMono (discretePhaseShift b) := by
  intro i j hij
  rw [discretePhaseShift, discretePhaseShift]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ((b : ℤ) - 1) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' hpi) hpow

/-- The discrete phase shift map $i \mapsto \frac{i \pi}{2^{b-1}}$ is injective. -/
theorem discretePhaseShift_injective (b : ℕ) : Function.Injective (discretePhaseShift b) :=
  (discretePhaseShift_strictMono b).injective

/-- For every quantization index $i < 2^b$, the discrete phase shift lies strictly below $2\pi$. -/
theorem discretePhaseShift_lt_two_pi {b i : ℕ} (hi : i < 2 ^ b) :
    discretePhaseShift b i < 2 * Real.pi := by
  rw [discretePhaseShift_eq_two_mul_pi_div]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [div_lt_iff₀ hpow]
  have hi' : (i : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast hi
  nlinarith [Real.pi_pos]

/-- The finite set of $2^b$ admissible discrete phase shifts
$\left\{\frac{i \pi}{2^{b-1}} \;\middle|\; i \in \{0, 1, \dots, 2^b - 1\}\right\}$. -/
noncomputable def discretePhaseSet (b : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ b)).image (discretePhaseShift b)

theorem discretePhaseSet_def (b : ℕ) :
    discretePhaseSet b = (Finset.range (2 ^ b)).image (discretePhaseShift b) := by
  rfl

@[simp]
theorem mem_discretePhaseSet_iff (b : ℕ) (θ : ℝ) :
    θ ∈ discretePhaseSet b ↔ ∃ i < 2 ^ b, discretePhaseShift b i = θ := by
  simp [discretePhaseSet]

/-- The set of $b$-bit discrete phase shifts has cardinality $2^b$. -/
@[simp]
theorem card_discretePhaseSet (b : ℕ) : (discretePhaseSet b).card = 2 ^ b := by
  rw [discretePhaseSet, Finset.card_image_of_injective _ (discretePhaseShift_injective b),
    Finset.card_range]

/-- The unit-modulus complex frequency response $q = e^{j\theta}$ of an RIS element with phase
shift $\theta$. -/
noncomputable def risElementResponse (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

theorem risElementResponse_def (θ : ℝ) :
    risElementResponse θ = Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

@[simp]
theorem risElementResponse_zero : risElementResponse 0 = 1 := by
  simp [risElementResponse]

/-- Each RIS element is configured with unit reflection amplitude $|e^{j\theta}| = 1$. -/
@[simp]
theorem norm_risElementResponse (θ : ℝ) : ‖risElementResponse θ‖ = 1 := by
  rw [risElementResponse, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- The squared complex modulus of an RIS element response is $1$. -/
@[simp]
theorem normSq_risElementResponse (θ : ℝ) : Complex.normSq (risElementResponse θ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_risElementResponse, one_pow]

/-- The complex conjugate of the RIS element response $e^{j\theta}$ is $e^{-j\theta}$. -/
theorem star_risElementResponse (θ : ℝ) :
    star (risElementResponse θ) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [risElementResponse, Complex.star_def, ← Complex.exp_conj]
  simp

theorem risElementResponse_mul_star (θ : ℝ) :
    risElementResponse θ * star (risElementResponse θ) = 1 := by
  rw [star_risElementResponse, risElementResponse, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

theorem star_mul_risElementResponse (θ : ℝ) :
    star (risElementResponse θ) * risElementResponse θ = 1 := by
  rw [mul_comm, risElementResponse_mul_star]

theorem risElementResponse_ne_zero (θ : ℝ) : risElementResponse θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- The $ML \times ML$ diagonal phase-shift matrix
$\mathbf{Q} = \mathrm{diag}(\{e^{j\theta_{m,l}}\})$ for $M$ RISs each having $L$ elements, indexed
by $\mathrm{Fin}\ M \times \mathrm{Fin}\ L$. -/
noncomputable def phaseShiftMatrix {M L : ℕ} (θ : Fin M × Fin L → ℝ) :
    Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ :=
  Matrix.diagonal (fun ml ↦ risElementResponse (θ ml))

theorem phaseShiftMatrix_def {M L : ℕ} (θ : Fin M × Fin L → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal (fun ml ↦ risElementResponse (θ ml)) := by
  rfl

/-- The $J \times J$ diagonal phase-shift matrix $\mathbf{Q} = \mathrm{diag}(\{e^{j\theta_j}\})$
indexed by a flattened element index $j \in \mathrm{Fin}\ J$. -/
noncomputable def phaseShiftMatrixFlat {J : ℕ} (θ : Fin J → ℝ) :
    Matrix (Fin J) (Fin J) ℂ :=
  Matrix.diagonal (fun j ↦ risElementResponse (θ j))

theorem phaseShiftMatrixFlat_def {J : ℕ} (θ : Fin J → ℝ) :
    phaseShiftMatrixFlat θ = Matrix.diagonal (fun j ↦ risElementResponse (θ j)) := by
  rfl

@[simp]
theorem phaseShiftMatrix_apply_same {M L : ℕ} (θ : Fin M × Fin L → ℝ) (ml : Fin M × Fin L) :
    phaseShiftMatrix θ ml ml = risElementResponse (θ ml) := by
  simp [phaseShiftMatrix]

theorem phaseShiftMatrix_apply_ne {M L : ℕ} (θ : Fin M × Fin L → ℝ)
    {ml₁ ml₂ : Fin M × Fin L} (h : ml₁ ≠ ml₂) :
    phaseShiftMatrix θ ml₁ ml₂ = 0 := by
  simp [phaseShiftMatrix, h]

theorem phaseShiftMatrix_conjTranspose {M L : ℕ} (θ : Fin M × Fin L → ℝ) :
    (phaseShiftMatrix θ)ᴴ = Matrix.diagonal (fun ml ↦ star (risElementResponse (θ ml))) := by
  rw [phaseShiftMatrix, Matrix.diagonal_conjTranspose]
  rfl

/-- Unitarity of the diagonal phase-shift matrix: $\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$. -/
@[simp]
theorem phaseShiftMatrix_mul_conjTranspose {M L : ℕ} (θ : Fin M × Fin L → ℝ) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix, Matrix.diagonal_mul_diagonal]
  simp only [risElementResponse_mul_star, Matrix.diagonal_one]

/-- Unitarity of the diagonal phase-shift matrix: $\mathbf{Q}^H\mathbf{Q} = \mathbf{I}$. -/
@[simp]
theorem conjTranspose_mul_phaseShiftMatrix {M L : ℕ} (θ : Fin M × Fin L → ℝ) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix, Matrix.diagonal_mul_diagonal]
  simp only [star_mul_risElementResponse, Matrix.diagonal_one]

@[simp]
theorem phaseShiftMatrixFlat_apply_same {J : ℕ} (θ : Fin J → ℝ) (j : Fin J) :
    phaseShiftMatrixFlat θ j j = risElementResponse (θ j) := by
  simp [phaseShiftMatrixFlat]

theorem phaseShiftMatrixFlat_apply_ne {J : ℕ} (θ : Fin J → ℝ)
    {j₁ j₂ : Fin J} (h : j₁ ≠ j₂) :
    phaseShiftMatrixFlat θ j₁ j₂ = 0 := by
  simp [phaseShiftMatrixFlat, h]

theorem phaseShiftMatrixFlat_conjTranspose {J : ℕ} (θ : Fin J → ℝ) :
    (phaseShiftMatrixFlat θ)ᴴ = Matrix.diagonal (fun j ↦ star (risElementResponse (θ j))) := by
  rw [phaseShiftMatrixFlat, Matrix.diagonal_conjTranspose]
  rfl

/-- Unitarity of the flattened diagonal phase-shift matrix:
$\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$. -/
@[simp]
theorem phaseShiftMatrixFlat_mul_conjTranspose {J : ℕ} (θ : Fin J → ℝ) :
    phaseShiftMatrixFlat θ * (phaseShiftMatrixFlat θ)ᴴ = 1 := by
  rw [phaseShiftMatrixFlat_conjTranspose, phaseShiftMatrixFlat, Matrix.diagonal_mul_diagonal]
  simp only [risElementResponse_mul_star, Matrix.diagonal_one]

/-- Unitarity of the flattened diagonal phase-shift matrix:
$\mathbf{Q}^H\mathbf{Q} = \mathbf{I}$. -/
@[simp]
theorem conjTranspose_mul_phaseShiftMatrixFlat {J : ℕ} (θ : Fin J → ℝ) :
    (phaseShiftMatrixFlat θ)ᴴ * phaseShiftMatrixFlat θ = 1 := by
  rw [phaseShiftMatrixFlat_conjTranspose, phaseShiftMatrixFlat, Matrix.diagonal_mul_diagonal]
  simp only [star_mul_risElementResponse, Matrix.diagonal_one]

/-! ### Section II-C: Channel Model -/

/-- The cascaded RIS-reflected channel matrix
$\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} \in \mathbb{C}^{K \times NN_a}$ via $M$ RISs each
having $L$ elements. -/
def reflectedChannel {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    Matrix (Fin K) (Fin N × Fin Na) ℂ :=
  H_RUᴴ * Q * H_BR

theorem reflectedChannel_def {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    reflectedChannel H_RU Q H_BR = H_RUᴴ * Q * H_BR := by
  rfl

/-- The equivalent downlink channel matrix
$\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR} \in
\mathbb{C}^{K \times NN_a}$, superimposing the direct BS-user link $\mathbf{H}_D$ and the
RIS-reflected links $\mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$. -/
def equivChannel {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    Matrix (Fin K) (Fin N × Fin Na) ℂ :=
  H_D + H_RUᴴ * Q * H_BR

theorem equivChannel_def {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    equivChannel H_D H_RU Q H_BR = H_D + H_RUᴴ * Q * H_BR := by
  rfl

theorem equivChannel_eq_add_reflectedChannel {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    equivChannel H_D H_RU Q H_BR = H_D + reflectedChannel H_RU Q H_BR := by
  rfl

@[simp]
theorem equivChannel_zero_direct {K M L N Na : ℕ}
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    equivChannel 0 H_RU Q H_BR = H_RUᴴ * Q * H_BR := by
  simp [equivChannel]

@[simp]
theorem equivChannel_zero_phase {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ) :
    equivChannel H_D H_RU 0 H_BR = H_D := by
  simp [equivChannel]

/-- Each entry $(\mathbf{H})_{k, (n, a)}$ of the equivalent channel with diagonal phase-shift
matrix $\mathbf{Q} = \mathrm{diag}(\{e^{j\theta_{m,l}}\})$ decomposes into the direct link
$(\mathbf{H}_D)_{k, (n, a)}$ plus the sum of $M \times L$ reflected links through all RIS
elements $(m, l) \in \mathrm{Fin}\ M \times \mathrm{Fin}\ L$. -/
theorem equivChannel_phaseShiftMatrix_apply {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (k : Fin K) (na : Fin N × Fin Na) :
    equivChannel H_D H_RU (phaseShiftMatrix θ) H_BR k na =
      H_D k na + ∑ ml : Fin M × Fin L,
        star (H_RU ml k) * risElementResponse (θ ml) * H_BR ml na := by
  have hmul :
      (H_RUᴴ * phaseShiftMatrix θ * H_BR) k na =
        ∑ ml : Fin M × Fin L, star (H_RU ml k) * risElementResponse (θ ml) * H_BR ml na := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun ml _ ↦ ?_)
    rw [phaseShiftMatrix, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [equivChannel, Matrix.add_apply, hmul]

/-! ### Section III-A: Hybrid Beamforming Scheme -/

/-- The signal vector $\mathbf{x} = \mathbf{V}_D \mathbf{s} \in \mathbb{C}^{NN_a}$ transmitted
across all $N$ BSs ($N_a$ antennas each), obtained by applying the digital beamformer
$\mathbf{V}_D \in \mathbb{C}^{NN_a \times K}$ to the user symbol vector $\mathbf{s} \in
\mathbb{C}^K$. -/
def transmittedSignal {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (s : Fin K → ℂ) : Fin N × Fin Na → ℂ :=
  V_D *ᵥ s

theorem transmittedSignal_def {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (s : Fin K → ℂ) :
    transmittedSignal V_D s = V_D *ᵥ s := by
  rfl

/-- The effective scalar channel gain
$\mathbf{H}_k \mathbf{V}_{D,k'} = (\mathbf{H}\mathbf{V}_D)_{k,k'}$ from the $k'$-th beamforming
stream to user $k$. -/
def userChannelGain {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k k' : Fin K) : ℂ :=
  (H * V_D) k k'

theorem userChannelGain_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k k' : Fin K) :
    userChannelGain H V_D k k' = (H * V_D) k k' := by
  rfl

/-- The effective channel gain $\mathbf{H}_k \mathbf{V}_{D,k'}$ is the dot product of row $k$ of
the channel matrix $\mathbf{H}$ and column $k'$ of the digital beamformer $\mathbf{V}_D$. -/
theorem userChannelGain_eq_dotProduct {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k k' : Fin K) :
    userChannelGain H V_D k k' = dotProduct (H k) (fun na ↦ V_D na k') := by
  rfl

/-- For the equivalent channel $\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q}
\mathbf{H}_{BR}$, the effective channel gain splits into the direct-link contribution
$\mathbf{H}_{D,k} \mathbf{V}_{D,k'}$ and the RIS-reflected contribution
$\mathbf{H}_{RU,k}^H \mathbf{Q} \mathbf{H}_{BR} \mathbf{V}_{D,k'}$. -/
theorem userChannelGain_equivChannel {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k k' : Fin K) :
    userChannelGain (equivChannel H_D H_RU Q H_BR) V_D k k' =
      (H_D * V_D) k k' + (H_RUᴴ * Q * H_BR * V_D) k k' := by
  simp [userChannelGain, equivChannel, Matrix.add_mul]

/-- The desired signal component $\mathbf{H}_k \mathbf{V}_{D,k} s_k$ intended for user $k$. -/
def desiredSignal {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s : Fin K → ℂ) (k : Fin K) : ℂ :=
  userChannelGain H V_D k k * s k

theorem desiredSignal_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s : Fin K → ℂ) (k : Fin K) :
    desiredSignal H V_D s k = userChannelGain H V_D k k * s k := by
  rfl

/-- The inter-user interference $\sum_{k' \neq k} \mathbf{H}_k \mathbf{V}_{D,k'} s_{k'}$
experienced by user $k$ from data streams transmitted to other users $k' \neq k$. -/
def interUserInterference {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ k' ∈ Finset.univ.erase k, userChannelGain H V_D k k' * s k'

theorem interUserInterference_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s : Fin K → ℂ) (k : Fin K) :
    interUserInterference H V_D s k =
      ∑ k' ∈ Finset.univ.erase k, userChannelGain H V_D k k' * s k' := by
  rfl

/-- The received baseband signal $z_k = (\mathbf{H}\mathbf{x})_k + \omega_k$ at user $k$, where
$\mathbf{x} = \mathbf{V}_D \mathbf{s}$ is the transmitted signal and $\omega_k$ is the additive
noise at user $k$. -/
def receivedSignal {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s ω : Fin K → ℂ) (k : Fin K) : ℂ :=
  (H *ᵥ transmittedSignal V_D s) k + ω k

theorem receivedSignal_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s ω : Fin K → ℂ) (k : Fin K) :
    receivedSignal H V_D s ω k = (H *ᵥ transmittedSignal V_D s) k + ω k := by
  rfl

/-- The received signal at user $k$ decomposes into the desired signal
$\mathbf{H}_k \mathbf{V}_{D,k} s_k$, the inter-user interference
$\sum_{k' \neq k} \mathbf{H}_k \mathbf{V}_{D,k'} s_{k'}$, and the additive noise $\omega_k$. -/
theorem receivedSignal_eq_desired_add_interference {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (s ω : Fin K → ℂ) (k : Fin K) :
    receivedSignal H V_D s ω k =
      desiredSignal H V_D s k + interUserInterference H V_D s k + ω k := by
  rw [receivedSignal, transmittedSignal, Matrix.mulVec_mulVec]
  have hmul : ((H * V_D) *ᵥ s) k = ∑ k' : Fin K, userChannelGain H V_D k k' * s k' := by
    simp [Matrix.mulVec, dotProduct, userChannelGain]
  rw [hmul, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rfl

/-! ### Section III-B: Achievable Rate, Power Consumption, and Energy Efficiency -/

/-- The inter-user interference power $\sum_{k' \neq k} |\mathbf{H}_k \mathbf{V}_{D,k'}|^2$ at
user $k$ under unit-variance independent data symbols. -/
noncomputable def interferencePower {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k : Fin K) : ℝ :=
  ∑ k' ∈ Finset.univ.erase k, ‖userChannelGain H V_D k k'‖ ^ 2

theorem interferencePower_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k : Fin K) :
    interferencePower H V_D k =
      ∑ k' ∈ Finset.univ.erase k, ‖userChannelGain H V_D k k'‖ ^ 2 := by
  rfl

theorem interferencePower_nonneg {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (k : Fin K) : 0 ≤ interferencePower H V_D k :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- The signal-to-interference-plus-noise ratio (SINR)
$\frac{|\mathbf{H}_k \mathbf{V}_{D,k}|^2}{\sum_{k' \neq k} |\mathbf{H}_k \mathbf{V}_{D,k'}|^2 +
\sigma^2}$ at user $k$. -/
noncomputable def userSINR {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) : ℝ :=
  ‖userChannelGain H V_D k k‖ ^ 2 / (interferencePower H V_D k + σ ^ 2)

theorem userSINR_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) :
    userSINR H V_D σ k = ‖userChannelGain H V_D k k‖ ^ 2 / (interferencePower H V_D k + σ ^ 2) := by
  rfl

theorem userSINR_nonneg {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) : 0 ≤ userSINR H V_D σ k := by
  rw [userSINR]
  exact div_nonneg (sq_nonneg _) (add_nonneg (interferencePower_nonneg H V_D k) (sq_nonneg σ))

/-- The achievable data rate $R_k = \log_2(1 + \mathrm{SINR}_k)$ (in bps/Hz) of user $k$. -/
noncomputable def userRate {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + userSINR H V_D σ k)

theorem userRate_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) :
    userRate H V_D σ k = Real.logb 2 (1 + userSINR H V_D σ k) := by
  rfl

/-- Equivalence of the compact and expanded forms of the user data rate $R_k$ when
$\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$. -/
theorem userRate_equivChannel_eq {K M L N Na : ℕ}
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) :
    userRate (equivChannel H_D H_RU Q H_BR) V_D σ k =
      Real.logb 2 (1 + ‖(H_D * V_D) k k + (H_RUᴴ * Q * H_BR * V_D) k k‖ ^ 2 /
        ((∑ k' ∈ Finset.univ.erase k,
          ‖(H_D * V_D) k k' + (H_RUᴴ * Q * H_BR * V_D) k k'‖ ^ 2) + σ ^ 2)) := by
  simp only [userRate, userSINR, interferencePower, userChannelGain_equivChannel]

theorem userRate_nonneg {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) (k : Fin K) : 0 ≤ userRate H V_D σ k := by
  rw [userRate]
  exact Real.logb_nonneg (by norm_num) (by linarith [userSINR_nonneg H V_D σ k])

/-- The system sum rate $R = \sum_{k=1}^K R_k$ across all $K$ users. -/
noncomputable def sumRate {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) : ℝ :=
  ∑ k : Fin K, userRate H V_D σ k

theorem sumRate_def {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) :
    sumRate H V_D σ = ∑ k : Fin K, userRate H V_D σ k := by
  rfl

theorem sumRate_nonneg {K N Na : ℕ}
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (σ : ℝ) : 0 ≤ sumRate H V_D σ :=
  Finset.sum_nonneg (fun k _ ↦ userRate_nonneg H V_D σ k)

/-- The $n$-th block $\mathbf{V}_{D,n} \in \mathbb{C}^{N_a \times K}$ of the digital beamformer
$\mathbf{V}_D \in \mathbb{C}^{NN_a \times K}$, representing the digital precoder at BS $n$. -/
def bsBeamformerBlock {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    Matrix (Fin Na) (Fin K) ℂ :=
  Matrix.of (fun a k ↦ V_D (n, a) k)

theorem bsBeamformerBlock_def {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    bsBeamformerBlock V_D n = Matrix.of (fun a k ↦ V_D (n, a) k) := by
  rfl

@[simp]
theorem bsBeamformerBlock_apply {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) (a : Fin Na) (k : Fin K) :
    bsBeamformerBlock V_D n a k = V_D (n, a) k := by
  rfl

/-- The transmit power $p_t^{(n)} = \mathrm{Re}(\mathrm{Tr}(\mathbf{V}_{D,n}^H \mathbf{V}_{D,n}))$
at BS $n$. Since $\mathbf{V}_{D,n}^H \mathbf{V}_{D,n}$ is positive semidefinite Hermitian, its
trace is real and non-negative. -/
noncomputable def bsTransmitPower {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) : ℝ :=
  ((bsBeamformerBlock V_D n)ᴴ * bsBeamformerBlock V_D n).trace.re

theorem bsTransmitPower_def {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    bsTransmitPower V_D n = ((bsBeamformerBlock V_D n)ᴴ * bsBeamformerBlock V_D n).trace.re := by
  rfl

/-- The transmit power $p_t^{(n)}$ at BS $n$ equals the Frobenius squared norm
$\sum_{a, k} |(\mathbf{V}_{D,n})_{a,k}|^2$ of its beamforming block. -/
theorem bsTransmitPower_eq_sum_norm_sq {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    bsTransmitPower V_D n = ∑ a : Fin Na, ∑ k : Fin K, ‖V_D (n, a) k‖ ^ 2 := by
  rw [bsTransmitPower, Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bsBeamformerBlock_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun a _ ↦ ?_))
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem bsTransmitPower_nonneg {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    0 ≤ bsTransmitPower V_D n := by
  rw [bsTransmitPower_eq_sum_norm_sq]
  exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- The trace $\mathrm{Tr}(\mathbf{V}_{D,n}^H \mathbf{V}_{D,n})$ has zero imaginary part. -/
theorem trace_bsBeamformerBlock_conjTranspose_mul_im_eq_zero {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (n : Fin N) :
    ((bsBeamformerBlock V_D n)ᴴ * bsBeamformerBlock V_D n).trace.im = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bsBeamformerBlock_apply, Complex.im_sum]
  refine Finset.sum_eq_zero (fun k _ ↦ Finset.sum_eq_zero (fun a _ ↦ ?_))
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

/-- The sum of per-BS transmit powers $\sum_{n=1}^N p_t^{(n)}$ equals the total transmit power
$\mathrm{Re}(\mathrm{Tr}(\mathbf{V}_D^H \mathbf{V}_D))$. -/
theorem sum_bsTransmitPower_eq_trace_re {K N Na : ℕ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    (∑ n : Fin N, bsTransmitPower V_D n) = (V_Dᴴ * V_D).trace.re := by
  simp only [bsTransmitPower, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, bsBeamformerBlock_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [← Fintype.sum_prod_type']

/-- The total hardware static power consumption
$\mathcal{P}_s = \sum_{n=1}^N P_B^{(n)} + \sum_{m=1}^M \sum_{l=1}^L P_R^{(m,b)} +
\sum_{k=1}^K P_U^{(k)}$ across all BSs, RIS elements, and users. -/
def staticPower {N M K : ℕ}
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) : ℝ :=
  (∑ n : Fin N, P_B n) + (∑ m : Fin M, ∑ _l : Fin L, P_R m) + (∑ k : Fin K, P_U k)

theorem staticPower_def {N M K : ℕ}
    (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    staticPower P_B P_R L P_U =
      (∑ n : Fin N, P_B n) + (∑ m : Fin M, ∑ _l : Fin L, P_R m) + (∑ k : Fin K, P_U k) := by
  rfl

/-- When per-BS, per-RIS-element, and per-user static powers are uniform constants $p_B, p_R, p_U$,
the hardware static power simplifies to $N p_B + M L p_R + K p_U$. -/
theorem staticPower_const {N M K : ℕ} (pB pR : ℝ) (L : ℕ) (pU : ℝ) :
    staticPower (fun _ : Fin N ↦ pB) (fun _ : Fin M ↦ pR) L (fun _ : Fin K ↦ pU) =
      (N : ℝ) * pB + (M : ℝ) * (L : ℝ) * pR + (K : ℝ) * pU := by
  simp [staticPower, mul_assoc]

/-- The total system power consumption
$\mathcal{P} = \sum_{n=1}^N (\omega_n p_t^{(n)} + P_B^{(n)}) +
\sum_{m=1}^M \sum_{l=1}^L P_R^{(m,b)} + \sum_{k=1}^K P_U^{(k)}$. -/
noncomputable def totalPower {K N Na M : ℕ}
    (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) : ℝ :=
  (∑ n : Fin N, (ω n * bsTransmitPower V_D n + P_B n)) +
    (∑ m : Fin M, ∑ _l : Fin L, P_R m) + (∑ k : Fin K, P_U k)

theorem totalPower_def {K N Na M : ℕ}
    (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    totalPower ω P_B P_R L P_U V_D =
      (∑ n : Fin N, (ω n * bsTransmitPower V_D n + P_B n)) +
        (∑ m : Fin M, ∑ _l : Fin L, P_R m) + (∑ k : Fin K, P_U k) := by
  rfl

/-- The total power consumption decomposes into the weighted BS transmit power
$\sum_{n=1}^N \omega_n p_t^{(n)}$ plus the hardware static power $\mathcal{P}_s$. -/
theorem totalPower_eq_weighted_transmit_add_staticPower {K N Na M : ℕ}
    (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    totalPower ω P_B P_R L P_U V_D =
      (∑ n : Fin N, ω n * bsTransmitPower V_D n) + staticPower P_B P_R L P_U := by
  simp only [totalPower, staticPower, Finset.sum_add_distrib]
  ring

/-- When all BSs share a uniform power amplifier efficiency factor $\omega_n = \omega_0$, the
total power consumption is $\mathcal{P} = \omega_0 \mathrm{Re}(\mathrm{Tr}(\mathbf{V}_D^H
\mathbf{V}_D)) + \mathcal{P}_s$. -/
theorem totalPower_const_omega {K N Na M : ℕ}
    (ω₀ : ℝ) (P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    totalPower (fun _ ↦ ω₀) P_B P_R L P_U V_D =
      ω₀ * (V_Dᴴ * V_D).trace.re + staticPower P_B P_R L P_U := by
  rw [totalPower_eq_weighted_transmit_add_staticPower, ← Finset.mul_sum,
    sum_bsTransmitPower_eq_trace_re]

/-- If the power amplifier weights $\omega_n$ are non-negative and the hardware static power
$\mathcal{P}_s$ is strictly positive, then the total power consumption $\mathcal{P}$ is strictly
positive for every digital beamformer $\mathbf{V}_D$. -/
theorem totalPower_pos {K N Na M : ℕ}
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (hω : ∀ n, 0 ≤ ω n) (hs : 0 < staticPower P_B P_R L P_U) :
    0 < totalPower ω P_B P_R L P_U V_D := by
  rw [totalPower_eq_weighted_transmit_add_staticPower]
  have htx : 0 ≤ ∑ n : Fin N, ω n * bsTransmitPower V_D n :=
    Finset.sum_nonneg (fun n _ ↦ mul_nonneg (hω n) (bsTransmitPower_nonneg V_D n))
  linarith

/-- The system energy efficiency $\eta = \frac{B R}{\mathcal{P}}$ (in bits/Joule), where $B$ is
the transmission bandwidth, $R$ is the sum rate, and $\mathcal{P}$ is the total power
consumption. -/
noncomputable def energyEfficiency {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (σ : ℝ)
    (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) : ℝ :=
  B * sumRate H V_D σ / totalPower ω P_B P_R L P_U V_D

theorem energyEfficiency_def {K N Na M : ℕ}
    (B : ℝ) (H : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (σ : ℝ)
    (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (L : ℕ) (P_U : Fin K → ℝ) :
    energyEfficiency B H V_D σ ω P_B P_R L P_U =
      B * sumRate H V_D σ / totalPower ω P_B P_R L P_U V_D := by
  rfl

theorem energyEfficiency_nonneg {K N Na M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) (σ : ℝ)
    {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {L : ℕ} {P_U : Fin K → ℝ}
    (hP : 0 ≤ totalPower ω P_B P_R L P_U V_D) :
    0 ≤ energyEfficiency B H V_D σ ω P_B P_R L P_U := by
  rw [energyEfficiency]
  exact div_nonneg (mul_nonneg hB (sumRate_nonneg H V_D σ)) hP

/-! ### Section III-B & III-C: Problem Formulation and Subproblem Decomposition -/

/-- Feasibility of a digital beamformer $\mathbf{V}_D$ under per-BS transmit power budgets
$P_T^{(n)}$: $p_t^{(n)} \le P_T^{(n)}$ for all $n \in \{1, \dots, N\}$. -/
@[expose] def IsFeasibleDigital {K N Na : ℕ}
    (P_T : Fin N → ℝ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) : Prop :=
  ∀ n : Fin N, bsTransmitPower V_D n ≤ P_T n

theorem isFeasibleDigital_def {K N Na : ℕ}
    (P_T : Fin N → ℝ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ) :
    IsFeasibleDigital P_T V_D ↔ ∀ n : Fin N, bsTransmitPower V_D n ≤ P_T n := by
  rfl

/-- The zero digital beamformer is feasible whenever all BS transmit power budgets $P_T^{(n)}$ are
non-negative. -/
theorem isFeasibleDigital_zero {K N Na : ℕ} {P_T : Fin N → ℝ} (hPT : ∀ n, 0 ≤ P_T n) :
    IsFeasibleDigital P_T (0 : Matrix (Fin N × Fin Na) (Fin K) ℂ) := by
  intro n
  rw [bsTransmitPower_eq_sum_norm_sq]
  simpa using hPT n

/-- Feasibility of an RIS phase-shift matrix $\mathbf{Q}$ under $b$-bit discrete phase
quantization: $\mathbf{Q} = \mathrm{diag}(\{e^{j\theta_{m,l}}\})$ where each
$\theta_{m,l} = i_{m,l}\pi / 2^{b-1}$ for some $i_{m,l} \in \{0, \dots, 2^b - 1\}$. -/
@[expose] def IsFeasibleRIS {M L : ℕ} (b : ℕ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) : Prop :=
  ∃ i : Fin M × Fin L → Fin (2 ^ b),
    Q = phaseShiftMatrix (fun ml ↦ discretePhaseShift b (i ml).val)

theorem isFeasibleRIS_def {M L : ℕ} (b : ℕ) (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    IsFeasibleRIS b Q ↔
      ∃ i : Fin M × Fin L → Fin (2 ^ b),
        Q = phaseShiftMatrix (fun ml ↦ discretePhaseShift b (i ml).val) := by
  rfl

/-- The identity matrix $\mathbf{I}$ is a feasible $b$-bit RIS phase-shift matrix (corresponding
to quantization index $i_{m,l} = 0$ at every element). -/
theorem isFeasibleRIS_one {M L : ℕ} (b : ℕ) :
    IsFeasibleRIS b (1 : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) := by
  have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
  refine ⟨fun _ ↦ ⟨0, hpos⟩, ?_⟩
  ext ml₁ ml₂
  by_cases h : ml₁ = ml₂
  · subst h; simp [phaseShiftMatrix]
  · simp [phaseShiftMatrix, h]

/-- Every feasible RIS phase-shift matrix is unitary: $\mathbf{Q}\mathbf{Q}^H = \mathbf{I}$. -/
theorem IsFeasibleRIS.mul_conjTranspose {M L : ℕ} {b : ℕ}
    {Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ} (hQ : IsFeasibleRIS b Q) :
    Q * Qᴴ = 1 := by
  rcases hQ with ⟨i, rfl⟩
  exact phaseShiftMatrix_mul_conjTranspose _

/-- Joint feasibility of a hybrid beamformer pair $(\mathbf{V}_D, \mathbf{Q})$ for the energy
efficiency maximization problem: $\mathbf{V}_D$ satisfies the per-BS transmit power constraints
and $\mathbf{Q}$ satisfies the $b$-bit discrete phase-shift constraints. -/
@[expose] def IsFeasibleHBF {K N Na M L : ℕ} (P_T : Fin N → ℝ) (b : ℕ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) : Prop :=
  IsFeasibleDigital P_T V_D ∧ IsFeasibleRIS b Q

theorem isFeasibleHBF_iff {K N Na M L : ℕ} (P_T : Fin N → ℝ) (b : ℕ)
    (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ) :
    IsFeasibleHBF P_T b V_D Q ↔ IsFeasibleDigital P_T V_D ∧ IsFeasibleRIS b Q := by
  rfl

/-- Decomposition equivalence between the joint energy efficiency maximization problem over
$(\mathbf{V}_D, \mathbf{Q})$ satisfying `IsFeasibleHBF P_T b V_D Q` and the two decoupled
subproblems (digital beamforming over `IsFeasibleDigital P_T V_D` for fixed $\mathbf{Q}$, and
RIS-based analog beamforming over `IsFeasibleRIS b Q` for fixed $\mathbf{V}_D$): an upper bound
$\bar{\eta}$ dominates the joint objective over all feasible pairs $(\mathbf{V}_D, \mathbf{Q})$ if
and only if for every feasible RIS matrix $\mathbf{Q}$, $\bar{\eta}$ dominates the digital
beamforming subproblem objective over all feasible $\mathbf{V}_D$. -/
theorem hbf_joint_le_iff_subproblems {K N Na M L : ℕ}
    (P_T : Fin N → ℝ) (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (σ : ℝ) (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (P_U : Fin K → ℝ) (η_max : ℝ) :
    (∀ V_D Q, IsFeasibleHBF P_T b V_D Q →
      energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U ≤ η_max) ↔
    (∀ Q, IsFeasibleRIS b Q → ∀ V_D, IsFeasibleDigital P_T V_D →
      energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U ≤ η_max) :=
  ⟨fun h Q hQ V_D hV ↦ h V_D Q ⟨hV, hQ⟩, fun h V_D Q ⟨hV, hQ⟩ ↦ h Q hQ V_D hV⟩

/-- Any jointly optimal solution $(\mathbf{V}_D^\star, \mathbf{Q}^\star)$ of the joint energy
efficiency maximization problem simultaneously solves the digital beamforming subproblem for fixed
$\mathbf{Q}^\star$ and the RIS-based analog beamforming subproblem for fixed
$\mathbf{V}_D^\star$. -/
theorem isOptimalHBF_imp_subproblems {K N Na M L : ℕ}
    (P_T : Fin N → ℝ) (b : ℕ) (B : ℝ)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (σ : ℝ) (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (P_U : Fin K → ℝ)
    {V_D_star : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q_star : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hFeas : IsFeasibleHBF P_T b V_D_star Q_star)
    (hOpt : ∀ V_D Q, IsFeasibleHBF P_T b V_D Q →
      energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U ≤
        energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D_star σ ω P_B P_R L P_U) :
    (IsFeasibleDigital P_T V_D_star ∧
      ∀ V_D, IsFeasibleDigital P_T V_D →
        energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D_star σ ω P_B P_R L P_U) ∧
    (IsFeasibleRIS b Q_star ∧
      ∀ Q, IsFeasibleRIS b Q →
        energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D_star σ ω P_B P_R L P_U ≤
          energyEfficiency B (equivChannel H_D H_RU Q_star H_BR) V_D_star σ ω P_B P_R L P_U) :=
  ⟨⟨hFeas.1, fun V_D hV ↦ hOpt V_D Q_star ⟨hV, hFeas.2⟩⟩,
   ⟨hFeas.2, fun Q hQ ↦ hOpt V_D_star Q ⟨hFeas.1, hQ⟩⟩⟩

end Papers.arxiv_2011_08473

end
