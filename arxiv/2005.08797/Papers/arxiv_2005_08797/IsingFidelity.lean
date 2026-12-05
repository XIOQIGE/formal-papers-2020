module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youle Wang, Guangxi Li, Xin Wang,
   "Variational quantum Gibbs state preparation with a truncated Taylor series",
   arXiv:2005.08797 (v1), https://arxiv.org/abs/2005.08797v1, DOI:
   https://doi.org/10.1103/PhysRevApplied.16.054035. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import Papers.arxiv_2005_08797.IsingChain
public import Papers.arxiv_2005_08797.TruncatedEntropy

import PaperLib.InformationTheory.QuantumEntropy.PowersStormer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ising Variational Loss Landscapes, Global Minimizers, and Gibbs State Fidelity Bounds

This module formalizes the variational free-energy and truncated-free-energy landscapes on the
one-parameter Ising ansatz state $\rho_B(\theta)$, their exact derivatives and global minimizers
$\theta = \pi / 2 + k \pi$ ($k \in \mathbb{Z}$), the exact Uhlmann–Jozsa root fidelity
(`Matrix.rootFidelity`) between $\rho_B(\theta)$ and diagonal/Ising Gibbs states, maximization of
Gibbs fidelity over the circuit at $\theta = \pi / 2 + k \pi$, the spectral-gap fidelity lower
bound, quantitative $> 95\%$, $> 95.3\%$, and $> 99\%$ fidelity guarantees, and the sharp
chain-length threshold showing that at $\beta = 5 / 4$ the fidelity exceeds $95\%$ for
$2 \le n \le 6$ and drops strictly below $95\%$ for all $n \ge 7$ (all proved under standard Lean
axioms).

## Main declarations

- `Papers.arxiv_2005_08797.re_trace_diagonal_mul_isingAnsatzState`,
  `Papers.arxiv_2005_08797.re_trace_isingHamiltonian_mul_isingAnsatzState`,
  `Papers.arxiv_2005_08797.vonNeumannEntropy_isingAnsatzState`,
  `Papers.arxiv_2005_08797.freeEnergy_isingAnsatzState_diagonal`,
  `Papers.arxiv_2005_08797.truncatedEntropy_isingAnsatzState`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_two_isingAnsatzState_diagonal`.
- `Papers.arxiv_2005_08797.hasDerivAt_freeEnergy_isingAnsatzState`,
  `Papers.arxiv_2005_08797.deriv_freeEnergy_isingAnsatzState`,
  `Papers.arxiv_2005_08797.hasDerivAt_truncatedFreeEnergy_two_isingAnsatzState`,
  `Papers.arxiv_2005_08797.deriv_truncatedFreeEnergy_two_isingAnsatzState`,
  `Papers.arxiv_2005_08797.deriv_truncatedFreeEnergy_two_ne_twice`.
- `Papers.arxiv_2005_08797.cos_half_sq_eq_half_iff`,
  `Papers.arxiv_2005_08797.freeEnergy_isingAnsatzState_ge_pi_div_two`,
  `Papers.arxiv_2005_08797.freeEnergy_isingAnsatzState_eq_min_iff`,
  `Papers.arxiv_2005_08797.forall_freeEnergy_isingAnsatzState_le_iff`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_isingAnsatzState_ge_pi_div_two`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_isingAnsatzState_eq_min_iff`,
  `Papers.arxiv_2005_08797.forall_truncatedFreeEnergy_isingAnsatzState_le_iff`.
- `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_diagonal`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_pi_div_two_diagonal`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_isingHamiltonian`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_le_pi_div_two`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_eq_max_iff`,
  `Papers.arxiv_2005_08797.forall_rootFidelity_isingAnsatzState_ge_iff`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_ge_of_spectralGap`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_isingHamiltonian_ge_spectralGap`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_isingHamiltonian_ge`.
- `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_gt_95_percent`,
  `Papers.arxiv_2005_08797.isingPartition_five_eq`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_five_gt_953_permille`,
  `Papers.arxiv_2005_08797.isingPartition_six_eq`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_six_gt_95_percent`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_le_six_gt_95_percent`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_five_gt_99_percent`,
  `Papers.arxiv_2005_08797.rootFidelity_isingAnsatzState_lt_95_percent_of_seven_le`,
  `Papers.arxiv_2005_08797.exists_isingChain_fidelity_lt_95_percent`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`):
- Proposition `\ref{prop:circuit_with_1_para}` (lines 463–470) and Appendix B.5
  (lines 1735–1770, Eqs. `(S24)`–`(S28)` / `\eqref{EQ:48}`–`\eqref{EQ:49}`):
  `freeEnergy_isingAnsatzState_diagonal`, `truncatedFreeEnergy_two_isingAnsatzState_diagonal`,
  `hasDerivAt_freeEnergy_isingAnsatzState`, `deriv_freeEnergy_isingAnsatzState`,
  `hasDerivAt_truncatedFreeEnergy_two_isingAnsatzState`,
  `deriv_truncatedFreeEnergy_two_isingAnsatzState`, `deriv_truncatedFreeEnergy_two_ne_twice`,
  `freeEnergy_isingAnsatzState_ge_pi_div_two`, `freeEnergy_isingAnsatzState_eq_min_iff`,
  `forall_freeEnergy_isingAnsatzState_le_iff`,
  `truncatedFreeEnergy_isingAnsatzState_ge_pi_div_two`,
  `truncatedFreeEnergy_isingAnsatzState_eq_min_iff`,
  `forall_truncatedFreeEnergy_isingAnsatzState_le_iff`,
  `rootFidelity_isingAnsatzState_le_pi_div_two`,
  `rootFidelity_isingAnsatzState_eq_max_iff`,
  `rootFidelity_isingAnsatzState_gt_95_percent`,
  `rootFidelity_isingAnsatzState_five_gt_953_permille`,
  `rootFidelity_isingAnsatzState_le_six_gt_95_percent`,
  `rootFidelity_isingAnsatzState_lt_95_percent_of_seven_le`.
- Section III.A numerical fidelity benchmarks at $\beta \ge 2$ (lines 452–457):
  `rootFidelity_isingAnsatzState_five_gt_99_percent`.
- Proposition `\ref{prop:Fid_lower_bound}` (lines 476–484, Eq. `\eqref{EQ:fidelity:beta}`) and
  Appendix B.6 (lines 1779–1813, Eq. `\eqref{EQ:fidelity:beta_appendix}`):
  `rootFidelity_isingAnsatzState_diagonal`,
  `rootFidelity_isingAnsatzState_pi_div_two_diagonal`,
  `rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian`,
  `rootFidelity_isingAnsatzState_ge_of_spectralGap`,
  `rootFidelity_isingAnsatzState_isingHamiltonian_ge_spectralGap`,
  `rootFidelity_isingAnsatzState_isingHamiltonian_ge`.

## Formalization Notes

1. In the remark following Proposition 1 (line 470), global optimality of `θ = π / 2 + k * π`
   holds for all `n_B ≥ 1`, whereas the `> 95%` fidelity threshold at `β = 5 / 4` holds for
   `2 ≤ n_B ≤ 6` (`rootFidelity_isingAnsatzState_le_six_gt_95_percent`) and fails for every
   `n_B ≥ 7` (`rootFidelity_isingAnsatzState_lt_95_percent_of_seven_le`).
2. In Appendix B.5 Eq. `\eqref{EQ:49}` (line 1762), the derivative of `F_2(θ)` has prefactor
   `5 * β⁻¹ / 4` rather than `5 * β⁻¹ / 2` (`deriv_truncatedFreeEnergy_two_ne_twice`), leaving
   the stationary points and global minimizers unchanged. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Filter Matrix Topology

/-! ### Section 1: Variational Loss Landscapes, Exact Derivatives, and Global Minimizers -/

section LossLandscapesAndMinimizers

private lemma truncatedEntropy_diagonal_ofReal (m : Type*) [Fintype m] [DecidableEq m]
    (K : ℕ) (d : m → ℝ) :
    truncatedEntropy K (diagonal fun i ↦ (d i : ℂ)) =
      ∑ i, d i * ∑ k ∈ Finset.Icc 1 K, (1 - d i) ^ k / k := by
  rw [truncatedEntropy_apply]
  let D : Matrix m m ℂ := diagonal fun i ↦ (d i : ℂ)
  have htr : ∀ k : ℕ, RCLike.re (((D - 1) ^ k * D).trace) = ∑ i, (d i - 1) ^ k * d i := by
    intro k
    have hD1 : D - 1 = diagonal fun i ↦ ((d i - 1 : ℝ) : ℂ) := by
      rw [← diagonal_one, diagonal_sub]; ext i j; simp
    have hprod : (D - 1) ^ k * D = diagonal fun i ↦ (((d i - 1) ^ k * d i : ℝ) : ℂ) := by
      rw [hD1, diagonal_pow, diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hprod, trace_diagonal, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hswap : ∑ k ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((D - 1) ^ k * D).trace) =
      ∑ k ∈ Finset.Icc 1 K, ∑ i, d i * ((1 - d i) ^ k / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [htr k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (-1 : ℝ) ^ k * (d i - 1) ^ k = (1 - d i) ^ k := by
      rw [← mul_pow]; congr 1; ring
    calc ((-1 : ℝ) ^ k / (k : ℝ)) * ((d i - 1) ^ k * d i)
        = d i * (((-1 : ℝ) ^ k * (d i - 1) ^ k) / (k : ℝ)) := by ring
      _ = d i * ((1 - d i) ^ k / (k : ℝ)) := by rw [hpow]
  rw [hswap, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Expected energy of `isingAnsatzState n θ` (`n ≥ 1`) with respect to any computational-basis
diagonal Hamiltonian `diag(E)`. -/
theorem re_trace_diagonal_mul_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (E : QubitConfig n → ℝ)
    (θ : ℝ) :
    RCLike.re ((diagonal fun x ↦ (E x : ℂ)) * isingAnsatzState n θ).trace =
      E (allZeroConfig n) * Real.cos (θ / 2) ^ 2 +
        E (allOneConfig n) * Real.sin (θ / 2) ^ 2 := by
  rw [isingAnsatzState_eq_diagonal hn, diagonal_mul_diagonal, trace_diagonal, map_sum]
  have hterm : (fun x ↦ RCLike.re ((E x : ℂ) * (isingAnsatzWeight n θ x : ℂ))) =
      fun x ↦ E x * isingAnsatzWeight n θ x :=
    funext fun x ↦ by rw [← Complex.ofReal_mul]; exact Complex.ofReal_re _
  rw [hterm,
    sum_two_configs hn fun x hx₀ hx₁ ↦ by rw [isingAnsatzWeight_of_ne θ hx₀ hx₁, mul_zero]]
  simp [isingAnsatzWeight_allOne hn]

/-- For every angle `θ` and `n ≥ 1`, the expected Ising energy of `isingAnsatzState n θ` is
identically `-n`. -/
theorem re_trace_isingHamiltonian_mul_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    RCLike.re (isingHamiltonian n * isingAnsatzState n θ).trace = -(n : ℝ) := by
  rw [isingHamiltonian_eq_diagonal, re_trace_diagonal_mul_isingAnsatzState hn,
    isingEnergy_allZero, isingEnergy_allOne]
  linear_combination -(n : ℝ) * Real.cos_sq_add_sin_sq (θ / 2)

/-- Closed-form von Neumann entropy of `isingAnsatzState n θ` (`n ≥ 1`). -/
theorem vonNeumannEntropy_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (isingAnsatzState n θ).vonNeumannEntropy =
      Real.negMulLog (Real.cos (θ / 2) ^ 2) + Real.negMulLog (Real.sin (θ / 2) ^ 2) := by
  rw [isingAnsatzState_eq_diagonal hn, vonNeumannEntropy_diagonal_ofReal,
    sum_two_configs hn fun x hx₀ hx₁ ↦ by
      rw [isingAnsatzWeight_of_ne θ hx₀ hx₁, Real.negMulLog_zero]]
  simp [isingAnsatzWeight_allOne hn]

/-- Closed-form Helmholtz free energy of `isingAnsatzState n θ` (`n ≥ 1`) for a diagonal
Hamiltonian `diag(E)`: `F(θ) = E(|0^n⟩) a + E(|1^n⟩) b + β⁻¹ (a log a + b log b)` with
`a = cos²(θ/2)` and `b = sin²(θ/2)`. -/
theorem freeEnergy_isingAnsatzState_diagonal {n : ℕ} (hn : 1 ≤ n) (E : QubitConfig n → ℝ)
    (β θ : ℝ) :
    freeEnergy (diagonal fun x ↦ (E x : ℂ)) β (isingAnsatzState n θ) =
      E (allZeroConfig n) * Real.cos (θ / 2) ^ 2 +
        E (allOneConfig n) * Real.sin (θ / 2) ^ 2 +
        β⁻¹ * (Real.cos (θ / 2) ^ 2 * Real.log (Real.cos (θ / 2) ^ 2) +
          Real.sin (θ / 2) ^ 2 * Real.log (Real.sin (θ / 2) ^ 2)) := by
  rw [freeEnergy_apply, re_trace_diagonal_mul_isingAnsatzState hn,
    vonNeumannEntropy_isingAnsatzState hn,
    congrFun Real.negMulLog_def (Real.cos (θ / 2) ^ 2),
    congrFun Real.negMulLog_def (Real.sin (θ / 2) ^ 2)]
  ring

/-- Closed-form `K`-truncated von Neumann entropy of `isingAnsatzState n θ` (`n ≥ 1`). -/
theorem truncatedEntropy_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (K : ℕ) (θ : ℝ) :
    truncatedEntropy K (isingAnsatzState n θ) =
      Real.cos (θ / 2) ^ 2 * (∑ k ∈ Finset.Icc 1 K, (1 - Real.cos (θ / 2) ^ 2) ^ k / k) +
        Real.sin (θ / 2) ^ 2 * (∑ k ∈ Finset.Icc 1 K, (1 - Real.sin (θ / 2) ^ 2) ^ k / k) := by
  rw [isingAnsatzState_eq_diagonal hn, truncatedEntropy_diagonal_ofReal,
    sum_two_configs hn fun x hx₀ hx₁ ↦ by rw [isingAnsatzWeight_of_ne θ hx₀ hx₁, zero_mul]]
  simp [isingAnsatzWeight_allOne hn]

/-- Closed-form second-order (`K = 2`) truncated free energy of `isingAnsatzState n θ` (`n ≥ 1`)
for a diagonal Hamiltonian `diag(E)`:
`F_2(θ) = E(|0^n⟩) a + E(|1^n⟩) b + β⁻¹ (2 a² + 2 b² - (a³ + b³) / 2 - 3 / 2)`. -/
theorem truncatedFreeEnergy_two_isingAnsatzState_diagonal {n : ℕ} (hn : 1 ≤ n)
    (E : QubitConfig n → ℝ) (β θ : ℝ) :
    truncatedFreeEnergy 2 (diagonal fun x ↦ (E x : ℂ)) β (isingAnsatzState n θ) =
      E (allZeroConfig n) * Real.cos (θ / 2) ^ 2 +
        E (allOneConfig n) * Real.sin (θ / 2) ^ 2 +
        β⁻¹ * (2 * (Real.cos (θ / 2) ^ 2) ^ 2 + 2 * (Real.sin (θ / 2) ^ 2) ^ 2 -
          ((Real.cos (θ / 2) ^ 2) ^ 3 + (Real.sin (θ / 2) ^ 2) ^ 3) / 2 - 3 / 2) := by
  rw [truncatedFreeEnergy_apply, re_trace_diagonal_mul_isingAnsatzState hn,
    truncatedEntropy_isingAnsatzState hn]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  set a : ℝ := Real.cos (θ / 2) ^ 2
  set b : ℝ := Real.sin (θ / 2) ^ 2
  have hb_eq : b = 1 - a := by linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat, hb_eq]
  ring

private lemma hasDerivAt_sq_mul_log_sq (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (fun t ↦ f t ^ 2 * Real.log (f t ^ 2))
      (2 * f x * f' x * (Real.log (f x ^ 2) + 1)) x := by
  by_cases hfx : f x = 0
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : f x ^ 2 * Real.log (f x ^ 2) = 0 := by simp [hfx]
    have hderiv0 : 2 * f x * f' x * (Real.log (f x ^ 2) + 1) = 0 := by simp [hfx]
    simp only [h0, sub_zero, hderiv0, smul_eq_mul]
    have hslope : Tendsto (fun t ↦ (f (x + t) - f x) / t) (𝓝[≠] 0) (𝓝 (f' x)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hf x)
    have hcont_f : Tendsto (fun t ↦ f (x + t)) (𝓝[≠] 0) (𝓝 0) := by
      have hc := (hf x).continuousAt.tendsto.comp
        ((continuous_const.add continuous_id).tendsto' 0 x (add_zero x))
      rw [hfx] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have hcont_nml : Tendsto (fun t ↦ Real.negMulLog |f (x + t)|) (𝓝[≠] 0) (𝓝 0) :=
      (Real.continuous_negMulLog.tendsto' 0 0 Real.negMulLog_zero).comp
        ((continuous_abs.tendsto' 0 0 abs_zero).comp hcont_f)
    have hprod := hslope.mul hcont_nml; rw [mul_zero] at hprod
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hprod (ε / 2) (half_pos hε),
      self_mem_nhdsWithin] with t ht ht_ne
    set R : ℝ := ((f (x + t) - f x) / t) * Real.negMulLog |f (x + t)|
    rw [Real.dist_eq, sub_zero] at ht ⊢
    have heq : t⁻¹ * (f (x + t) ^ 2 * Real.log (f (x + t) ^ 2)) =
        (-2 * (f (x + t) / |f (x + t)|)) * R := by
      dsimp [R]; rw [hfx, sub_zero]
      by_cases hft : f (x + t) = 0
      · simp [hft]
      · have habs_pos : |f (x + t)| ≠ 0 := abs_ne_zero.mpr hft
        rw [(sq_abs (f (x + t))).symm, Real.log_pow, congrFun Real.negMulLog_def |f (x + t)|]
        field_simp [ht_ne, habs_pos]; rw [sq_abs]; ring
    rw [heq, abs_mul]
    have hsign_le : |-2 * (f (x + t) / |f (x + t)|)| ≤ 2 := by
      rw [abs_mul, abs_div, abs_abs]
      by_cases hft : f (x + t) = 0
      · simp [hft]
      · rw [div_self (abs_ne_zero.mpr hft)]; norm_num
    calc |-2 * (f (x + t) / |f (x + t)|)| * |R|
        ≤ 2 * |R| := mul_le_mul_of_nonneg_right hsign_le (abs_nonneg R)
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left ht (by norm_num)
      _ = ε := mul_div_cancel₀ ε (by norm_num)
  · have hsq : HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f' x) x := by
      convert (hf x).pow 2 using 1; ring
    refine ((Real.hasDerivAt_mul_log (pow_ne_zero 2 hfx)).comp x hsq).congr_deriv ?_
    ring

/-- Exact derivative (`HasDerivAt`) of
`θ ↦ freeEnergy (isingHamiltonian n) β (isingAnsatzState n θ)` at every angle `θ : ℝ` (`n ≥ 1`):
`∂_θ F(θ) = (β⁻¹ / 2) * sin θ * (log(sin²(θ/2)) - log(cos²(θ/2)))`. -/
theorem hasDerivAt_freeEnergy_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    HasDerivAt (fun t ↦ freeEnergy (isingHamiltonian n) β (isingAnsatzState n t))
      ((β⁻¹ / 2) * Real.sin θ *
        (Real.log (Real.sin (θ / 2) ^ 2) - Real.log (Real.cos (θ / 2) ^ 2))) θ := by
  have hfun : (fun t ↦ freeEnergy (isingHamiltonian n) β (isingAnsatzState n t)) =
      fun t ↦ -(n : ℝ) + β⁻¹ *
        (Real.cos (t / 2) ^ 2 * Real.log (Real.cos (t / 2) ^ 2) +
          Real.sin (t / 2) ^ 2 * Real.log (Real.sin (t / 2) ^ 2)) := by
    ext t
    rw [isingHamiltonian_eq_diagonal, freeEnergy_isingAnsatzState_diagonal hn,
      isingEnergy_allZero, isingEnergy_allOne]
    linear_combination -(n : ℝ) * Real.cos_sq_add_sin_sq (t / 2)
  rw [hfun]
  have hcos : ∀ t, HasDerivAt (fun s ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
    fun t ↦ ((hasDerivAt_id' t).div_const 2).cos
  have hsin : ∀ t, HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
    fun t ↦ ((hasDerivAt_id' t).div_const 2).sin
  have hd_all := (((hasDerivAt_sq_mul_log_sq _ _ hcos θ).add
    (hasDerivAt_sq_mul_log_sq _ _ hsin θ)).const_mul β⁻¹).const_add (-(n : ℝ))
  refine hd_all.congr_deriv ?_
  have hsin_two : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  rw [hsin_two]; ring

/-- Closed-form `deriv` of the Ising free energy along `isingAnsatzState n` (`n ≥ 1`). -/
theorem deriv_freeEnergy_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    deriv (fun t ↦ freeEnergy (isingHamiltonian n) β (isingAnsatzState n t)) θ =
      (β⁻¹ / 2) * Real.sin θ *
        (Real.log (Real.sin (θ / 2) ^ 2) - Real.log (Real.cos (θ / 2) ^ 2)) :=
  (hasDerivAt_freeEnergy_isingAnsatzState hn β θ).deriv

/-- Exact derivative (`HasDerivAt`) of
`θ ↦ truncatedFreeEnergy 2 (isingHamiltonian n) β (isingAnsatzState n θ)` (`n ≥ 1`):
`∂_θ F_2(θ) = (5 * β⁻¹ / 4) * sin θ * (sin²(θ/2) - cos²(θ/2))`. -/
theorem hasDerivAt_truncatedFreeEnergy_two_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    HasDerivAt (fun t ↦ truncatedFreeEnergy 2 (isingHamiltonian n) β (isingAnsatzState n t))
      ((5 * β⁻¹ / 4) * Real.sin θ * (Real.sin (θ / 2) ^ 2 - Real.cos (θ / 2) ^ 2)) θ := by
  have hfun : (fun t ↦ truncatedFreeEnergy 2 (isingHamiltonian n) β (isingAnsatzState n t)) =
      fun t ↦ -(n : ℝ) - (5 * β⁻¹ / 8) * Real.sin t ^ 2 := by
    ext t
    rw [isingHamiltonian_eq_diagonal, truncatedFreeEnergy_two_isingAnsatzState_diagonal hn,
      isingEnergy_allZero, isingEnergy_allOne]
    have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
    set a : ℝ := Real.cos (t / 2) ^ 2
    set b : ℝ := Real.sin (t / 2) ^ 2
    have hb : b = 1 - a := by linarith [Real.cos_sq_add_sin_sq (t / 2)]
    have hsin_sq : Real.sin t ^ 2 = 4 * a * b := by
      rw [hsin2]; dsimp [a, b]; ring
    rw [hsin_sq, hb]; ring
  rw [hfun]
  have hd_sin2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
  have hd_all := (hasDerivAt_const θ (-(n : ℝ))).sub (hd_sin2.const_mul (5 * β⁻¹ / 8))
  refine hd_all.congr_deriv ?_
  have hcos_two : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  rw [hcos_two]; ring

/-- Closed-form `deriv` of the second-order (`K = 2`) truncated Ising free energy along
`isingAnsatzState n` (`n ≥ 1`). -/
theorem deriv_truncatedFreeEnergy_two_isingAnsatzState {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    deriv (fun t ↦ truncatedFreeEnergy 2 (isingHamiltonian n) β (isingAnsatzState n t)) θ =
      (5 * β⁻¹ / 4) * Real.sin θ * (Real.sin (θ / 2) ^ 2 - Real.cos (θ / 2) ^ 2) :=
  (hasDerivAt_truncatedFreeEnergy_two_isingAnsatzState hn β θ).deriv

/-- Concrete witness at `n = 2`, `β = 1`, `θ = π / 4` showing that the derivative of the
second-order truncated Ising free energy has prefactor `5 * β⁻¹ / 4` rather than `5 * β⁻¹ / 2`
(`-5 / 8 ≠ -5 / 4`). -/
theorem deriv_truncatedFreeEnergy_two_ne_twice :
    deriv (fun t ↦ truncatedFreeEnergy 2 (isingHamiltonian 2) 1 (isingAnsatzState 2 t))
        (Real.pi / 4) ≠
      (5 * (1 : ℝ)⁻¹ / 2) * Real.sin (Real.pi / 4) *
        (Real.sin ((Real.pi / 4) / 2) ^ 2 - Real.cos ((Real.pi / 4) / 2) ^ 2) := by
  rw [deriv_truncatedFreeEnergy_two_isingAnsatzState (by decide) 1 (Real.pi / 4)]
  have hcos : Real.cos (Real.pi / 4) = Real.cos ((Real.pi / 4) / 2) ^ 2 -
      Real.sin ((Real.pi / 4) / 2) ^ 2 := by
    conv_lhs => rw [show (Real.pi / 4 : ℝ) = 2 * ((Real.pi / 4) / 2) by ring, Real.cos_two_mul']
  have hb_sub_a : Real.sin ((Real.pi / 4) / 2) ^ 2 - Real.cos ((Real.pi / 4) / 2) ^ 2 =
      -Real.cos (Real.pi / 4) := by linarith
  rw [hb_sub_a, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  intro heq; linarith

/-- Trigonometric characterization: `cos²(θ / 2) = 1 / 2 ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem cos_half_sq_eq_half_iff (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 = 1 / 2 ↔ ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
  have hzero : Real.cos (θ / 2) ^ 2 = 1 / 2 ↔ Real.cos θ = 0 := by
    rw [hcos]; constructor <;> intro h <;> linarith
  rw [hzero, Real.cos_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩

private lemma pi_div_two_half_sq_and_sin_sq (θ : ℝ) :
    Real.cos ((Real.pi / 2) / 2) ^ 2 = 1 / 2 ∧
      Real.sin ((Real.pi / 2) / 2) ^ 2 = 1 / 2 ∧
      Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
  have hpi : Real.cos ((Real.pi / 2) / 2) ^ 2 = 1 / 2 :=
    (cos_half_sq_eq_half_iff (Real.pi / 2)).mpr ⟨0, by simp⟩
  exact ⟨hpi, by linarith [Real.cos_sq_add_sin_sq ((Real.pi / 2) / 2)],
    by linarith [Real.cos_sq_add_sin_sq (θ / 2)]⟩

private lemma negMulLog_half : Real.negMulLog (1 / 2) = (1 / 2) * Real.log 2 := by
  rw [congrFun Real.negMulLog_def (1 / 2), one_div, Real.log_inv]; ring

private lemma negMulLog_pair_le_log_two {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.negMulLog a + Real.negMulLog (1 - a) ≤ Real.log 2 ∧
      (Real.negMulLog a + Real.negMulLog (1 - a) = Real.log 2 ↔ a = 1 / 2) := by
  have hhalf : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (1 - a) = 1 / 2 := by
    simp only [smul_eq_mul]; ring
  constructor
  · have hmid := Real.strictConcaveOn_negMulLog.concaveOn.2 (ha0 : a ∈ Set.Ici 0)
      (sub_nonneg.mpr ha1 : 1 - a ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hhalf, negMulLog_half] at hmid; simp only [smul_eq_mul] at hmid; linarith
  · refine ⟨fun heq ↦ ?_, fun h ↦ by
      rw [h, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, negMulLog_half]; ring⟩
    by_contra hne
    have hstrict := Real.strictConcaveOn_negMulLog.2 (ha0 : a ∈ Set.Ici 0)
      (sub_nonneg.mpr ha1 : 1 - a ∈ Set.Ici 0) (fun h ↦ hne (by linarith))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hhalf, negMulLog_half] at hstrict; simp only [smul_eq_mul] at hstrict; linarith

private lemma freeEnergy_isingAnsatzState_sub_pi_div_two {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    freeEnergy (isingHamiltonian n) β (isingAnsatzState n θ) -
        freeEnergy (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) =
      β⁻¹ * (Real.log 2 - (Real.negMulLog (Real.cos (θ / 2) ^ 2) +
        Real.negMulLog (1 - Real.cos (θ / 2) ^ 2))) := by
  obtain ⟨hpi, hsin_pi, hb_eq⟩ := pi_div_two_half_sq_and_sin_sq θ
  rw [freeEnergy_apply, freeEnergy_apply,
    re_trace_isingHamiltonian_mul_isingAnsatzState hn,
    re_trace_isingHamiltonian_mul_isingAnsatzState hn,
    vonNeumannEntropy_isingAnsatzState hn, vonNeumannEntropy_isingAnsatzState hn,
    hpi, hsin_pi, negMulLog_half, hb_eq]
  ring

/-- Global optimality of `θ = π / 2` for the Ising Helmholtz free energy (`n ≥ 1`, `β > 0`). -/
theorem freeEnergy_isingAnsatzState_ge_pi_div_two {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (θ : ℝ) :
    freeEnergy (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) ≤
      freeEnergy (isingHamiltonian n) β (isingAnsatzState n θ) := by
  have hsub := freeEnergy_isingAnsatzState_sub_pi_div_two hn β θ
  have hle := (negMulLog_pair_le_log_two (sq_nonneg (Real.cos (θ / 2)))
    (Real.cos_sq_le_one (θ / 2))).1
  have hnn : 0 ≤ β⁻¹ * (Real.log 2 - (Real.negMulLog (Real.cos (θ / 2) ^ 2) +
      Real.negMulLog (1 - Real.cos (θ / 2) ^ 2))) :=
    mul_nonneg (inv_pos.mpr hβ).le (sub_nonneg.mpr hle)
  linarith

/-- Characterization of angles achieving the minimum Ising free energy (`n ≥ 1`, `β > 0`):
`F(ρ_B(θ)) = F(ρ_B(π / 2)) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem freeEnergy_isingAnsatzState_eq_min_iff {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (θ : ℝ) :
    freeEnergy (isingHamiltonian n) β (isingAnsatzState n θ) =
        freeEnergy (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hsub := freeEnergy_isingAnsatzState_sub_pi_div_two hn β θ
  rw [← sub_eq_zero, hsub, mul_eq_zero, or_iff_right (inv_ne_zero hβ.ne'), sub_eq_zero, eq_comm,
    (negMulLog_pair_le_log_two (sq_nonneg (Real.cos (θ / 2))) (Real.cos_sq_le_one (θ / 2))).2,
    cos_half_sq_eq_half_iff]

/-- Exact characterization of global minimizers of the Ising free energy over all circuit angles
(`n ≥ 1`, `β > 0`): `(∀ φ, F(ρ_B(θ)) ≤ F(ρ_B(φ))) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem forall_freeEnergy_isingAnsatzState_le_iff {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (θ : ℝ) :
    (∀ φ : ℝ, freeEnergy (isingHamiltonian n) β (isingAnsatzState n θ) ≤
        freeEnergy (isingHamiltonian n) β (isingAnsatzState n φ)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi :=
  ⟨fun hall ↦ (freeEnergy_isingAnsatzState_eq_min_iff hn hβ θ).mp
      (le_antisymm (hall (Real.pi / 2)) (freeEnergy_isingAnsatzState_ge_pi_div_two hn hβ θ)),
    fun hk φ ↦ ((freeEnergy_isingAnsatzState_eq_min_iff hn hβ θ).mpr hk).trans_le
      (freeEnergy_isingAnsatzState_ge_pi_div_two hn hβ φ)⟩

private def truncPoly (K : ℕ) (y : ℝ) : ℝ :=
  (1 - y) * ∑ k ∈ Finset.Icc 1 K, y ^ k / k

private lemma hasDerivAt_truncPoly (K : ℕ) (y : ℝ) :
    HasDerivAt (truncPoly K) (1 - y ^ K - ∑ k ∈ Finset.Icc 1 K, y ^ k / k) y := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, t ^ k / (k : ℝ))
      (∑ k ∈ Finset.Icc 1 K, y ^ (k - 1)) y := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact ((hasDerivAt_pow k y).div_const (k : ℝ)).congr_deriv (by field_simp [hk0])
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := (hasDerivAt_id y).const_sub 1
  refine (h1.mul hsum).congr_deriv ?_
  have hgeom : (1 - y) * ∑ k ∈ Finset.Icc 1 K, y ^ (k - 1) = 1 - y ^ K := by
    have hidx : ∑ k ∈ Finset.Icc 1 K, y ^ (k - 1) = ∑ i ∈ Finset.range K, y ^ i := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, add_comm K 1,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hidx, mul_comm, geom_sum_mul_neg]
  linarith

private lemma strictAntiOn_truncPoly_symm {K : ℕ} (hK : 1 ≤ K) :
    StrictAntiOn (fun t : ℝ ↦ truncPoly K (1 / 2 - t) + truncPoly K (1 / 2 + t))
      (Set.Icc 0 (1 / 2)) := by
  let ψ : ℝ → ℝ := fun t ↦ truncPoly K (1 / 2 - t) + truncPoly K (1 / 2 + t)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (-(1 - (1 / 2 - t) ^ K - ∑ k ∈ Finset.Icc 1 K, (1 / 2 - t) ^ k / k) +
        (1 - (1 / 2 + t) ^ K - ∑ k ∈ Finset.Icc 1 K, (1 / 2 + t) ^ k / k)) t := by
    intro t
    have hm : HasDerivAt (fun s : ℝ ↦ 1 / 2 - s) (-1) t := (hasDerivAt_id t).const_sub (1 / 2)
    have hp : HasDerivAt (fun s : ℝ ↦ 1 / 2 + s) 1 t := (hasDerivAt_id t).const_add (1 / 2)
    have h1 := HasDerivAt.comp t (hasDerivAt_truncPoly K (1 / 2 - t)) hm
    have h2 := HasDerivAt.comp t (hasDerivAt_truncPoly K (1 / 2 + t)) hp
    exact (h1.add h2).congr_deriv (by ring)
  have hdiff : Differentiable ℝ ψ := fun t ↦ (hderiv t).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) hdiff.continuous.continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hderiv t).deriv]
  have hnn : 0 ≤ 1 / 2 - t := by linarith [ht.2]
  have hlt : 1 / 2 - t < 1 / 2 + t := by linarith [ht.1]
  have hpow_lt : (1 / 2 - t) ^ K < (1 / 2 + t) ^ K := pow_lt_pow_left₀ hlt hnn (by omega)
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, (1 / 2 - t) ^ k / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 / 2 + t) ^ k / (k : ℝ) :=
    Finset.sum_le_sum fun k _ ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hlt.le k) (by positivity)
  linarith

private lemma truncPoly_pair_le {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    truncPoly K (1 - a) + truncPoly K a ≤ 2 * truncPoly K (1 / 2) ∧
      (truncPoly K (1 - a) + truncPoly K a = 2 * truncPoly K (1 / 2) ↔ a = 1 / 2) := by
  set t : ℝ := |a - 1 / 2|
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hpair : truncPoly K (1 - a) + truncPoly K a =
      truncPoly K (1 / 2 - t) + truncPoly K (1 / 2 + t) := by
    rcases le_or_gt (1 / 2 : ℝ) a with hge | hlt
    · have ht_eq : t = a - 1 / 2 := abs_of_nonneg (sub_nonneg.mpr hge)
      rw [show 1 / 2 - t = 1 - a by linarith, show 1 / 2 + t = a by linarith]
    · have ht_eq : t = -(a - 1 / 2) := abs_of_neg (sub_neg.mpr hlt)
      rw [show 1 / 2 - t = a by linarith, show 1 / 2 + t = 1 - a by linarith, add_comm]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hanti := strictAntiOn_truncPoly_symm hK
  have hval0 : truncPoly K (1 / 2 - 0) + truncPoly K (1 / 2 + 0) = 2 * truncPoly K (1 / 2) := by
    norm_num; ring
  rw [hpair]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
    · rw [← ht0, hval0]
    · exact (hanti h0_mem ht_mem ht_pos).le.trans_eq hval0
  · intro heq; by_contra hne
    have hlt := (hanti h0_mem ht_mem (abs_pos.mpr (sub_ne_zero.mpr hne))).trans_eq hval0
    linarith
  · rintro rfl
    have ht0 : t = 0 := by simp [t]
    rw [ht0, hval0]

private lemma truncatedFreeEnergy_isingAnsatzState_sub_pi_div_two {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (β θ : ℝ) :
    truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n θ) -
        truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) =
      β⁻¹ * (2 * truncPoly K (1 / 2) -
        (truncPoly K (1 - Real.cos (θ / 2) ^ 2) + truncPoly K (Real.cos (θ / 2) ^ 2))) := by
  obtain ⟨hpi, hsin_pi, hb_eq⟩ := pi_div_two_half_sq_and_sin_sq θ
  rw [truncatedFreeEnergy_apply, truncatedFreeEnergy_apply,
    re_trace_isingHamiltonian_mul_isingAnsatzState hn,
    re_trace_isingHamiltonian_mul_isingAnsatzState hn,
    truncatedEntropy_isingAnsatzState hn, truncatedEntropy_isingAnsatzState hn,
    hpi, hsin_pi, hb_eq]
  have hSK_eq : Real.cos (θ / 2) ^ 2 *
        (∑ k ∈ Finset.Icc 1 K, (1 - Real.cos (θ / 2) ^ 2) ^ k / (k : ℝ)) +
      (1 - Real.cos (θ / 2) ^ 2) *
        (∑ k ∈ Finset.Icc 1 K, (1 - (1 - Real.cos (θ / 2) ^ 2)) ^ k / (k : ℝ)) =
      truncPoly K (1 - Real.cos (θ / 2) ^ 2) + truncPoly K (Real.cos (θ / 2) ^ 2) := by
    dsimp [truncPoly]; ring_nf
  have hSK_pi : (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 - (1 / 2 : ℝ)) ^ k / (k : ℝ)) +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 K, (1 - (1 / 2 : ℝ)) ^ k / (k : ℝ)) =
      2 * truncPoly K (1 / 2) := by
    dsimp [truncPoly]; norm_num; ring
  rw [hSK_eq, hSK_pi]
  ring

/-- Global optimality of `θ = π / 2` for the `K`-truncated Ising free energy (`n ≥ 1`, `K ≥ 1`,
`β > 0`), covering in particular `K = 2` and all higher truncation orders. -/
theorem truncatedFreeEnergy_isingAnsatzState_ge_pi_div_two {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) ≤
      truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n θ) := by
  have hsub := truncatedFreeEnergy_isingAnsatzState_sub_pi_div_two hn K β θ
  have hle := (truncPoly_pair_le hK (sq_nonneg (Real.cos (θ / 2)))
    (Real.cos_sq_le_one (θ / 2))).1
  have hnn : 0 ≤ β⁻¹ * (2 * truncPoly K (1 / 2) -
      (truncPoly K (1 - Real.cos (θ / 2) ^ 2) + truncPoly K (Real.cos (θ / 2) ^ 2))) :=
    mul_nonneg (inv_pos.mpr hβ).le (sub_nonneg.mpr hle)
  linarith

/-- Characterization of angles achieving the minimum `K`-truncated Ising free energy (`n ≥ 1`,
`K ≥ 1`, `β > 0`): `F_K(ρ_B(θ)) = F_K(ρ_B(π / 2)) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem truncatedFreeEnergy_isingAnsatzState_eq_min_iff {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n θ) =
        truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n (Real.pi / 2)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hsub := truncatedFreeEnergy_isingAnsatzState_sub_pi_div_two hn K β θ
  rw [← sub_eq_zero, hsub, mul_eq_zero, or_iff_right (inv_ne_zero hβ.ne'), sub_eq_zero, eq_comm,
    (truncPoly_pair_le hK (sq_nonneg (Real.cos (θ / 2))) (Real.cos_sq_le_one (θ / 2))).2,
    cos_half_sq_eq_half_iff]

/-- Exact characterization of global minimizers of the `K`-truncated Ising free energy over all
circuit angles (`n ≥ 1`, `K ≥ 1`, `β > 0`):
`(∀ φ, F_K(ρ_B(θ)) ≤ F_K(ρ_B(φ))) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem forall_truncatedFreeEnergy_isingAnsatzState_le_iff {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (∀ φ : ℝ, truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n θ) ≤
        truncatedFreeEnergy K (isingHamiltonian n) β (isingAnsatzState n φ)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi :=
  ⟨fun hall ↦ (truncatedFreeEnergy_isingAnsatzState_eq_min_iff hn hK hβ θ).mp
      (le_antisymm (hall (Real.pi / 2))
        (truncatedFreeEnergy_isingAnsatzState_ge_pi_div_two hn hK hβ θ)),
    fun hk φ ↦ ((truncatedFreeEnergy_isingAnsatzState_eq_min_iff hn hK hβ θ).mpr hk).trans_le
      (truncatedFreeEnergy_isingAnsatzState_ge_pi_div_two hn hK hβ φ)⟩

end LossLandscapesAndMinimizers

/-! ### Section 2: Exact Root Fidelity, Circuit Optimality, and Spectral-Gap Lower Bounds -/

section QuantumFidelityAndSpectralGap

/-- Exact Uhlmann–Jozsa root fidelity between `isingAnsatzState n θ` (`n ≥ 1`) and the Gibbs
state of a diagonal Hamiltonian `diag(E)` satisfying `E(|0^n⟩) = E(|1^n⟩)`:
`F(ρ_B(θ), ρ_G) = (|cos(θ/2)| + |sin(θ/2)|) * √(exp(-β E(|0^n⟩)) / ∑_x exp(-β E(x)))`. -/
theorem rootFidelity_isingAnsatzState_diagonal {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ)
    {E : QubitConfig n → ℝ} (hE : E (allZeroConfig n) = E (allOneConfig n)) :
    rootFidelity (isingAnsatzState n θ)
        (gibbsDensity (diagonal fun x ↦ (E x : ℂ)) β⁻¹) =
      (|Real.cos (θ / 2)| + |Real.sin (θ / 2)|) *
        Real.sqrt (Real.exp (-β * E (allZeroConfig n)) /
          ∑ x : QubitConfig n, Real.exp (-β * E x)) := by
  have hboltz_nonneg (x : QubitConfig n) :
      0 ≤ Real.exp (-β * E x) / ∑ y : QubitConfig n, Real.exp (-β * E y) :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [isingAnsatzState_eq_diagonal hn, gibbsDensity_diagonal_ofReal]
  refine (Matrix.rootFidelity_diagonal (𝕜 := ℂ)
    (isingAnsatzWeight_nonneg n θ) hboltz_nonneg).trans ?_
  rw [sum_two_configs hn fun x hx₀ hx₁ ↦ by
      rw [isingAnsatzWeight_of_ne θ hx₀ hx₁, zero_mul, Real.sqrt_zero],
    isingAnsatzWeight_allZero, isingAnsatzWeight_allOne hn, ← hE,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← add_mul]

private lemma abs_cos_add_abs_sin_pi_div_four :
    |Real.cos ((Real.pi / 2) / 2)| + |Real.sin ((Real.pi / 2) / 2)| = Real.sqrt 2 := by
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
  ring

/-- At `θ = π / 2`, the Uhlmann–Jozsa root fidelity between `isingAnsatzState n (π / 2)`
(`n ≥ 1`) and the Gibbs state of `diag(E)` (`E(|0^n⟩) = E(|1^n⟩)`) equals
`√(2 * exp(-β E(|0^n⟩)) / Z)`. -/
theorem rootFidelity_isingAnsatzState_pi_div_two_diagonal {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    {E : QubitConfig n → ℝ} (hE : E (allZeroConfig n) = E (allOneConfig n)) :
    rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (diagonal fun x ↦ (E x : ℂ)) β⁻¹) =
      Real.sqrt (2 * (Real.exp (-β * E (allZeroConfig n)) /
        ∑ x : QubitConfig n, Real.exp (-β * E x))) := by
  rw [rootFidelity_isingAnsatzState_diagonal hn β (Real.pi / 2) hE,
    abs_cos_add_abs_sin_pi_div_four, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact Uhlmann–Jozsa root fidelity between `isingAnsatzState n θ` (`n ≥ 1`) and the periodic
Ising chain Gibbs state `gibbsDensity (isingHamiltonian n) β⁻¹` for any angle `θ : ℝ`. -/
theorem rootFidelity_isingAnsatzState_isingHamiltonian {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    rootFidelity (isingAnsatzState n θ) (gibbsDensity (isingHamiltonian n) β⁻¹) =
      (|Real.cos (θ / 2)| + |Real.sin (θ / 2)|) *
        Real.sqrt (Real.exp ((n : ℝ) * β) /
          ∑ x : QubitConfig n, Real.exp (-β * isingEnergy n x)) := by
  rw [isingHamiltonian_eq_diagonal,
    rootFidelity_isingAnsatzState_diagonal hn β θ
      (by rw [isingEnergy_allZero, isingEnergy_allOne]),
    isingEnergy_allZero]
  congr 3; ring

/-- Exact Uhlmann–Jozsa root fidelity between `isingAnsatzState n (π / 2)` (`n ≥ 1`) and the
periodic Ising chain Gibbs state `gibbsDensity (isingHamiltonian n) β⁻¹`:
`F(ρ_B(π/2), ρ_G) = √(2 * exp(n β) / ∑_x exp(-β E(x)))`. -/
theorem rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian {n : ℕ} (hn : 1 ≤ n)
    (β : ℝ) :
    rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) =
      Real.sqrt (2 * (Real.exp ((n : ℝ) * β) /
        ∑ x : QubitConfig n, Real.exp (-β * isingEnergy n x))) := by
  rw [isingHamiltonian_eq_diagonal,
    rootFidelity_isingAnsatzState_pi_div_two_diagonal hn β
      (by rw [isingEnergy_allZero, isingEnergy_allOne]),
    isingEnergy_allZero]
  congr 3; ring

private lemma abs_cos_add_abs_sin_le_sqrt_two (φ : ℝ) :
    |Real.cos φ| + |Real.sin φ| ≤ Real.sqrt 2 ∧
      (|Real.cos φ| + |Real.sin φ| = Real.sqrt 2 ↔ Real.cos φ ^ 2 = 1 / 2) := by
  set c : ℝ := |Real.cos φ|
  set s : ℝ := |Real.sin φ|
  have hc_sq : c ^ 2 = Real.cos φ ^ 2 := sq_abs (Real.cos φ)
  have hs_sq : s ^ 2 = Real.sin φ ^ 2 := sq_abs (Real.sin φ)
  have hsum_sq : c ^ 2 + s ^ 2 = 1 := by rw [hc_sq, hs_sq]; exact Real.cos_sq_add_sin_sq φ
  have hid : (c + s) ^ 2 + (c - s) ^ 2 = 2 := by linear_combination 2 * hsum_sq
  have hcs_nn : 0 ≤ c + s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · refine (sq_le_sq₀ hcs_nn (Real.sqrt_nonneg 2)).mp ?_
    have hdiff_nn : 0 ≤ (c - s) ^ 2 := sq_nonneg (c - s)
    linarith
  · rw [← sq_eq_sq₀ hcs_nn (Real.sqrt_nonneg 2), hsqrt2_sq]
    constructor
    · intro h2
      have hdiff0 : (c - s) ^ 2 = 0 := by linarith
      have hcs_eq : c = s := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
      have hsq_eq : c ^ 2 = s ^ 2 := by rw [hcs_eq]
      linarith
    · intro hcos_half
      have hcs_eq_sq : c ^ 2 = s ^ 2 := by linarith
      have hcs_eq : c = s := (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hcs_eq_sq
      have hdiff0 : (c - s) ^ 2 = 0 := by rw [hcs_eq, sub_self, sq, mul_zero]
      linarith

/-- Among all output states `isingAnsatzState n θ` (`n ≥ 1`) of the one-parameter circuit,
`θ = π / 2` maximizes the Uhlmann–Jozsa root fidelity with the Ising Gibbs state. -/
theorem rootFidelity_isingAnsatzState_le_pi_div_two {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    rootFidelity (isingAnsatzState n θ) (gibbsDensity (isingHamiltonian n) β⁻¹) ≤
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) := by
  rw [rootFidelity_isingAnsatzState_isingHamiltonian hn β θ,
    rootFidelity_isingAnsatzState_isingHamiltonian hn β (Real.pi / 2),
    abs_cos_add_abs_sin_pi_div_four]
  exact mul_le_mul_of_nonneg_right (abs_cos_add_abs_sin_le_sqrt_two (θ / 2)).1
    (Real.sqrt_nonneg _)

/-- Exact characterization of angles maximizing Gibbs fidelity on the one-parameter Ising circuit
(`n ≥ 1`): `F(ρ_B(θ), ρ_G) = F(ρ_B(π/2), ρ_G) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem rootFidelity_isingAnsatzState_eq_max_iff {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    rootFidelity (isingAnsatzState n θ) (gibbsDensity (isingHamiltonian n) β⁻¹) =
        rootFidelity (isingAnsatzState n (Real.pi / 2))
          (gibbsDensity (isingHamiltonian n) β⁻¹) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hw_pos : 0 < Real.sqrt (Real.exp ((n : ℝ) * β) /
      ∑ x : QubitConfig n, Real.exp (-β * isingEnergy n x)) :=
    Real.sqrt_pos.mpr (div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
  rw [rootFidelity_isingAnsatzState_isingHamiltonian hn β θ,
    rootFidelity_isingAnsatzState_isingHamiltonian hn β (Real.pi / 2),
    abs_cos_add_abs_sin_pi_div_four, mul_right_cancel_iff_of_pos hw_pos,
    (abs_cos_add_abs_sin_le_sqrt_two (θ / 2)).2, cos_half_sq_eq_half_iff]

/-- Global maximizers of Uhlmann–Jozsa root fidelity to the Ising Gibbs state over all circuit
angles (`n ≥ 1`): `(∀ φ, F(ρ_B(φ), ρ_G) ≤ F(ρ_B(θ), ρ_G)) ↔ ∃ k : ℤ, θ = π / 2 + k * π`. -/
theorem forall_rootFidelity_isingAnsatzState_ge_iff {n : ℕ} (hn : 1 ≤ n) (β θ : ℝ) :
    (∀ φ : ℝ, rootFidelity (isingAnsatzState n φ) (gibbsDensity (isingHamiltonian n) β⁻¹) ≤
        rootFidelity (isingAnsatzState n θ) (gibbsDensity (isingHamiltonian n) β⁻¹)) ↔
      ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi :=
  ⟨fun hall ↦ (rootFidelity_isingAnsatzState_eq_max_iff hn β θ).mp
      (le_antisymm (rootFidelity_isingAnsatzState_le_pi_div_two hn β θ) (hall (Real.pi / 2))),
    fun hk φ ↦ (rootFidelity_isingAnsatzState_le_pi_div_two hn β φ).trans_eq
      ((rootFidelity_isingAnsatzState_eq_max_iff hn β θ).mpr hk).symm⟩

/-- Spectral-gap fidelity lower bound for any diagonal Hamiltonian `diag(E)` (`n ≥ 1`, `β ≥ 0`)
with doubly degenerate ground energy `E(|0^n⟩) = E(|1^n⟩) = E₀` and excited-state gap `Δ`:
`1 / √(1 + (2^n / 2 - 1) exp(-β Δ)) ≤ F(ρ_B(π/2), ρ_G)`. -/
theorem rootFidelity_isingAnsatzState_ge_of_spectralGap {n : ℕ} (hn : 1 ≤ n)
    {E : QubitConfig n → ℝ} {E₀ Δ β : ℝ} (hβ : 0 ≤ β)
    (h₀ : E (allZeroConfig n) = E₀) (h₁ : E (allOneConfig n) = E₀)
    (hgap : ∀ x, x ≠ allZeroConfig n → x ≠ allOneConfig n → E₀ + Δ ≤ E x) :
    1 / Real.sqrt (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ)) ≤
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (diagonal fun x ↦ (E x : ℂ)) β⁻¹) := by
  have h := Real.sqrt_le_sqrt (two_mul_ground_boltzmann_ge hn hβ h₀ h₁ hgap)
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  rwa [rootFidelity_isingAnsatzState_pi_div_two_diagonal hn β (h₀.trans h₁.symm), h₀]

/-- Spectral-gap fidelity lower bound for the periodic Ising chain (`n ≥ 2`, `β ≥ 0`) stated in
terms of `hamiltonianSpectralGap (isingHamiltonian_isHermitian n)`:
`1 / √(1 + (2^n / 2 - 1) exp(-β Δ)) ≤ F(ρ_B(π/2), gibbsDensity (isingHamiltonian n) β⁻¹)`. -/
theorem rootFidelity_isingAnsatzState_isingHamiltonian_ge_spectralGap {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 / Real.sqrt (1 + ((2 ^ n : ℝ) / 2 - 1) *
        Real.exp (-β * hamiltonianSpectralGap (isingHamiltonian_isHermitian n))) ≤
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) := by
  rw [hamiltonianSpectralGap_isingHamiltonian hn, isingHamiltonian_eq_diagonal]
  exact rootFidelity_isingAnsatzState_ge_of_spectralGap (by omega) hβ
    (isingEnergy_allZero n) (isingEnergy_allOne n) fun x hx₀ hx₁ ↦ isingEnergy_excited_ge hx₀ hx₁

/-- Closed-form spectral-gap fidelity lower bound (`Δ = 4`) for the periodic Ising chain
(`n ≥ 2`, `β ≥ 0`):
`1 / √(1 + (2^n / 2 - 1) exp(-4 β)) ≤ F(ρ_B(π/2), gibbsDensity (isingHamiltonian n) β⁻¹)`. -/
theorem rootFidelity_isingAnsatzState_isingHamiltonian_ge {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    1 / Real.sqrt (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-4 * β)) ≤
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) := by
  have h := rootFidelity_isingAnsatzState_isingHamiltonian_ge_spectralGap hn hβ
  rwa [hamiltonianSpectralGap_isingHamiltonian hn, show -β * 4 = -4 * β by ring] at h

end QuantumFidelityAndSpectralGap

/-! ### Section 3: Quantitative Fidelity Guarantees and Sharp Chain-Length Threshold -/

section QuantitativeBoundsAndThreshold

private lemma exp_neg_le_inv_pow {k : ℕ} {x c : ℝ} (hc_pos : 0 < c) (hc : c < Real.exp 1)
    (hx : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ (c ^ k)⁻¹ := by
  have hpow : c ^ k ≤ Real.exp (k : ℝ) := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hc_pos.le hc.le k
  have hexp_ge : Real.exp (k : ℝ) ≤ Real.exp x := Real.exp_le_exp.mpr hx
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos hc_pos k) (hpow.trans hexp_ge)

private lemma lt_one_div_sqrt_of_sq_mul_lt_one {q d : ℝ} (hq : 0 ≤ q) (hd : 0 < d)
    (hlt : q ^ 2 * d < 1) :
    q < 1 / Real.sqrt d := by
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [lt_div_iff₀ hsqrt_pos]
  refine (sq_lt_sq₀ (mul_nonneg hq hsqrt_pos.le) zero_le_one).mp ?_
  rwa [mul_pow, Real.sq_sqrt hd.le, one_pow]

/-- Quantitative `> 95%` fidelity guarantee from the spectral-gap lower bound: for chain lengths
`2 ≤ n ≤ 5` and inverse temperatures `β ≥ 5 / 4` (`1.25`),
`95 / 100 < F(ρ_B(π/2), gibbsDensity (isingHamiltonian n) β⁻¹)`. -/
theorem rootFidelity_isingAnsatzState_gt_95_percent {n : ℕ} (hn₂ : 2 ≤ n) (hn₅ : n ≤ 5)
    {β : ℝ} (hβ : 5 / 4 ≤ β) :
    95 / 100 <
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) := by
  have hge := rootFidelity_isingAnsatzState_isingHamiltonian_ge hn₂ (by linarith : 0 ≤ β)
  refine lt_of_lt_of_le ?_ hge
  have hpow_n : (2 ^ n : ℝ) ≤ 32 := by
    have : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide : 0 < 2) hn₅
    exact_mod_cast this
  have hexp : Real.exp (-4 * β) ≤ ((271 / 100 : ℝ) ^ 5)⁻¹ := by
    rw [show -4 * β = -(4 * β) by ring]
    exact exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9])
      (by norm_num; linarith)
  have hden_le : 1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-4 * β) ≤
      1 + 15 * ((271 / 100 : ℝ) ^ 5)⁻¹ := by
    have h1 : ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-4 * β) ≤ 15 * Real.exp (-4 * β) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : 15 * Real.exp (-4 * β) ≤ 15 * ((271 / 100 : ℝ) ^ 5)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    linarith
  have hden_pos : 0 < 1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-4 * β) := by
    have hge4 : (4 : ℝ) ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn₂
      exact_mod_cast this
    have hnn : 0 ≤ ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-4 * β) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  exact lt_one_div_sqrt_of_sq_mul_lt_one (by norm_num) hden_pos (by nlinarith)

private def natToConfig (L : ℕ) (m : Fin (2 ^ L)) : QubitConfig L :=
  fun i ↦ m.1.testBit i.1

private lemma natToConfig_injective (L : ℕ) : Function.Injective (natToConfig L) := by
  intro m₁ m₂ h
  apply Fin.ext
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < L
  · exact congrFun h ⟨k, hk⟩
  · have h1 : m₁.1 < 2 ^ k :=
      lt_of_lt_of_le m₁.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have h2 : m₂.1 < 2 ^ k :=
      lt_of_lt_of_le m₂.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private def natWalls (L m : ℕ) : ℕ :=
  (List.finRange L).countP fun i ↦ bne (m.testBit i.1) (m.testBit ((i.1 + 1) % L))

private lemma isingEnergy_natToConfig (L : ℕ) (m : Fin (2 ^ L)) :
    isingEnergy L (natToConfig L m) = -(L : ℝ) + 2 * (natWalls L m.1 : ℝ) := by
  rw [isingEnergy_def, ← Finset.sum_neg_distrib]
  have hterm (i : Fin L) :
      -(QuantumInformation.bitSpin (natToConfig L m i) *
          QuantumInformation.bitSpin (natToConfig L m (nextSite i))) =
        (-1 : ℝ) +
          (if bne (m.1.testBit i.1) (m.1.testBit ((i.1 + 1) % L)) then (1 : ℝ) else 0) * 2 := by
    rw [bitSpin_mul_bitSpin]
    simp only [natToConfig, val_nextSite]
    cases m.1.testBit i.1 <;> cases m.1.testBit ((i.1 + 1) % L) <;> norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcnt : (∑ i : Fin L,
      if bne (m.1.testBit i.1) (m.1.testBit ((i.1 + 1) % L)) then (1 : ℝ) else 0) =
      (natWalls L m.1 : ℝ) := by
    let p : Fin L → Bool := fun i ↦ bne (m.1.testBit i.1) (m.1.testBit ((i.1 + 1) % L))
    have hsum : ∀ l : List (Fin L),
        (l.map fun i ↦ if p i then (1 : ℝ) else 0).sum = (l.countP p : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases p hd <;> simp [add_comm]
    rw [Fin.sum_univ_def]
    exact hsum (List.finRange L)
  rw [hcnt]; simp [mul_comm _ (2 : ℝ)]

private lemma list_sum_ite_eq {s : List ℕ} (hs : s.Nodup) {w : ℕ} (hw : w ∈ s) (g : ℕ → ℝ) :
    (s.map fun k ↦ (if w == k then (1 : ℝ) else 0) * g k).sum = g w := by
  induction s with
  | nil => cases hw
  | cons hd tl ih =>
    obtain ⟨hnot_mem, htl_nodup⟩ := List.nodup_cons.mp hs
    rcases List.mem_cons.mp hw with rfl | hmem_tl
    · simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, one_mul]
      have hzero : (tl.map fun k ↦ (if w == k then (1 : ℝ) else 0) * g k).sum = 0 := by
        refine List.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
        have hne : w ≠ k := fun h ↦ hnot_mem (h ▸ hk)
        simp [hne]
      rw [hzero, add_zero]
    · have hne : (w == hd) = false := beq_false_of_ne (fun h ↦ hnot_mem (h ▸ hmem_tl))
      rw [List.map_cons, List.sum_cons, hne, ih htl_nodup hmem_tl]
      simp

private lemma sum_boltzmann_eq_of_natWalls (L : ℕ) {s : List ℕ} (hs : s.Nodup)
    (hmem : ∀ m ∈ List.finRange (2 ^ L), natWalls L m.1 ∈ s) (β : ℝ) :
    ∑ x : QubitConfig L, Real.exp (-β * isingEnergy L x) =
      (s.map fun k ↦
        (((List.finRange (2 ^ L)).countP fun m ↦ natWalls L m.1 == k) : ℝ) *
          Real.exp (((L : ℝ) - 2 * (k : ℝ)) * β)).sum := by
  let emb : Fin (2 ^ L) ↪ QubitConfig L := ⟨natToConfig L, natToConfig_injective L⟩
  have huniv : (Finset.univ : Finset (QubitConfig L)) = Finset.univ.map emb :=
    (Finset.eq_univ_of_card _ (by simp)).symm
  conv_lhs => rw [huniv, Finset.sum_map]
  have hcongr : ∑ m : Fin (2 ^ L), Real.exp (-β * isingEnergy L (emb m)) =
      ∑ m : Fin (2 ^ L), Real.exp (((L : ℝ) - 2 * (natWalls L m.1 : ℝ)) * β) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change Real.exp (-β * isingEnergy L (natToConfig L m)) = _
    rw [isingEnergy_natToConfig]; congr 1; ring
  rw [hcongr, Fin.sum_univ_def]
  let g : ℕ → ℝ := fun k ↦ Real.exp (((L : ℝ) - 2 * (k : ℝ)) * β)
  suffices ∀ l : List (Fin (2 ^ L)), (∀ m ∈ l, natWalls L m.1 ∈ s) →
      (l.map fun m ↦ g (natWalls L m.1)).sum =
        (s.map fun k ↦ ((l.countP fun m ↦ natWalls L m.1 == k) : ℝ) * g k).sum from
    this (List.finRange (2 ^ L)) hmem
  intro l hl
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih fun m hm ↦ hl m (List.mem_cons_of_mem _ hm),
      ← list_sum_ite_eq hs (hl hd List.mem_cons_self) g, ← List.sum_map_add]
    congr 1; congr 1; funext k
    rw [List.countP_cons]
    cases natWalls L hd.1 == k <;> simp [add_mul, add_comm]

/-- Exact 32-state partition function of the 5-qubit periodic Ising chain: `2` ground states of
energy `-5`, `20` first-excited states of energy `-1`, and `10` second-excited states of energy
`3`. -/
theorem isingPartition_five_eq (β : ℝ) :
    ∑ x : QubitConfig 5, Real.exp (-β * isingEnergy 5 x) =
      2 * Real.exp (5 * β) + 20 * Real.exp β + 10 * Real.exp (-3 * β) := by
  have hmem : ∀ m ∈ List.finRange (2 ^ 5), natWalls 5 m.1 ∈ ([0, 2, 4] : List ℕ) := by decide
  have hc0 : ((List.finRange (2 ^ 5)).countP fun m ↦ natWalls 5 m.1 == 0) = 2 := by decide
  have hc2 : ((List.finRange (2 ^ 5)).countP fun m ↦ natWalls 5 m.1 == 2) = 20 := by decide
  have hc4 : ((List.finRange (2 ^ 5)).countP fun m ↦ natWalls 5 m.1 == 4) = 10 := by decide
  rw [sum_boltzmann_eq_of_natWalls 5 (by decide) hmem β]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc0, hc2, hc4]
  norm_num; ring_nf

/-- Exact 64-state partition function of the 6-qubit periodic Ising chain: `2` ground states of
energy `-6`, `30` states of energy `-2`, `30` states of energy `2`, and `2` antiferromagnetic
states of energy `6`. -/
theorem isingPartition_six_eq (β : ℝ) :
    ∑ x : QubitConfig 6, Real.exp (-β * isingEnergy 6 x) =
      2 * Real.exp (6 * β) + 30 * Real.exp (2 * β) +
        30 * Real.exp (-2 * β) + 2 * Real.exp (-6 * β) := by
  have hmem : ∀ m ∈ List.finRange (2 ^ 6), natWalls 6 m.1 ∈ ([0, 2, 4, 6] : List ℕ) := by decide
  have hc0 : ((List.finRange (2 ^ 6)).countP fun m ↦ natWalls 6 m.1 == 0) = 2 := by decide
  have hc2 : ((List.finRange (2 ^ 6)).countP fun m ↦ natWalls 6 m.1 == 2) = 30 := by decide
  have hc4 : ((List.finRange (2 ^ 6)).countP fun m ↦ natWalls 6 m.1 == 4) = 30 := by decide
  have hc6 : ((List.finRange (2 ^ 6)).countP fun m ↦ natWalls 6 m.1 == 6) = 2 := by decide
  rw [sum_boltzmann_eq_of_natWalls 6 (by decide) hmem β]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hc0, hc2, hc4, hc6]
  norm_num; ring_nf

/-- Quantitative `> 95.3%` fidelity bound for the 5-qubit periodic Ising chain at `β ≥ 5 / 4`
(`1.25`): `953 / 1000 < F(ρ_B(π/2), gibbsDensity (isingHamiltonian 5) β⁻¹)`. -/
theorem rootFidelity_isingAnsatzState_five_gt_953_permille {β : ℝ} (hβ : 5 / 4 ≤ β) :
    953 / 1000 <
      rootFidelity (isingAnsatzState 5 (Real.pi / 2))
        (gibbsDensity (isingHamiltonian 5) β⁻¹) := by
  rw [rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian (by decide) β,
    isingPartition_five_eq β, Nat.cast_ofNat]
  have hfact : 2 * Real.exp (5 * β) + 20 * Real.exp β + 10 * Real.exp (-3 * β) =
      Real.exp (5 * β) * (2 + 20 * Real.exp (-(4 * β)) + 10 * Real.exp (-(8 * β))) := by
    rw [mul_add, mul_add, mul_comm (Real.exp (5 * β)) 2,
      mul_left_comm (Real.exp (5 * β)) 20, mul_left_comm (Real.exp (5 * β)) 10,
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hratio : 2 * (Real.exp (5 * β) /
      (2 * Real.exp (5 * β) + 20 * Real.exp β + 10 * Real.exp (-3 * β))) =
      1 / (1 + 10 * Real.exp (-(4 * β)) + 5 * Real.exp (-(8 * β))) := by
    rw [hfact]
    have hexp_ne : Real.exp (5 * β) ≠ 0 := (Real.exp_pos _).ne'
    have hden_pos : 0 < 2 + 20 * Real.exp (-(4 * β)) + 10 * Real.exp (-(8 * β)) := by positivity
    have hden2_pos : 0 < 1 + 10 * Real.exp (-(4 * β)) + 5 * Real.exp (-(8 * β)) := by positivity
    field_simp [hexp_ne, hden_pos.ne', hden2_pos.ne']
    ring
  rw [hratio, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have he4 : Real.exp (-(4 * β)) ≤ ((271 / 100 : ℝ) ^ 5)⁻¹ :=
    exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by norm_num; linarith)
  have he8 : Real.exp (-(8 * β)) ≤ ((271 / 100 : ℝ) ^ 10)⁻¹ :=
    exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by norm_num; linarith)
  have hden_pos : 0 < 1 + 10 * Real.exp (-(4 * β)) + 5 * Real.exp (-(8 * β)) := by positivity
  exact lt_one_div_sqrt_of_sq_mul_lt_one (by norm_num) hden_pos (by nlinarith)

/-- Sharp positive boundary case `n = 6` at `β ≥ 5 / 4` (`1.25`): the exact 6-qubit Ising Gibbs
fidelity still exceeds `95%` (`95 / 100 < F(ρ_B(π/2), ρ_G)`). -/
theorem rootFidelity_isingAnsatzState_six_gt_95_percent {β : ℝ} (hβ : 5 / 4 ≤ β) :
    95 / 100 <
      rootFidelity (isingAnsatzState 6 (Real.pi / 2))
        (gibbsDensity (isingHamiltonian 6) β⁻¹) := by
  rw [rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian (by decide) β,
    isingPartition_six_eq β, Nat.cast_ofNat]
  have hfact : 2 * Real.exp (6 * β) + 30 * Real.exp (2 * β) +
        30 * Real.exp (-2 * β) + 2 * Real.exp (-6 * β) =
      Real.exp (6 * β) * (2 + 30 * Real.exp (-(4 * β)) +
        30 * Real.exp (-(8 * β)) + 2 * Real.exp (-(12 * β))) := by
    have h62 : Real.exp (2 * β) = Real.exp (6 * β) * Real.exp (-(4 * β)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h6m2 : Real.exp (-2 * β) = Real.exp (6 * β) * Real.exp (-(8 * β)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h6m6 : Real.exp (-6 * β) = Real.exp (6 * β) * Real.exp (-(12 * β)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h62, h6m2, h6m6]; ring
  have hratio : 2 * (Real.exp (6 * β) /
      (2 * Real.exp (6 * β) + 30 * Real.exp (2 * β) +
        30 * Real.exp (-2 * β) + 2 * Real.exp (-6 * β))) =
      1 / (1 + 15 * Real.exp (-(4 * β)) +
        15 * Real.exp (-(8 * β)) + Real.exp (-(12 * β))) := by
    rw [hfact]
    have hexp_ne : Real.exp (6 * β) ≠ 0 := (Real.exp_pos _).ne'
    have hden_pos : 0 < 2 + 30 * Real.exp (-(4 * β)) +
        30 * Real.exp (-(8 * β)) + 2 * Real.exp (-(12 * β)) := by positivity
    have hden2_pos : 0 < 1 + 15 * Real.exp (-(4 * β)) +
        15 * Real.exp (-(8 * β)) + Real.exp (-(12 * β)) := by positivity
    field_simp [hexp_ne, hden_pos.ne', hden2_pos.ne']
    ring
  rw [hratio, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have he4 : Real.exp (-(4 * β)) ≤ ((271 / 100 : ℝ) ^ 5)⁻¹ :=
    exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by norm_num; linarith)
  have he8 : Real.exp (-(8 * β)) ≤ ((271 / 100 : ℝ) ^ 10)⁻¹ :=
    exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by norm_num; linarith)
  have he12 : Real.exp (-(12 * β)) ≤ ((271 / 100 : ℝ) ^ 15)⁻¹ :=
    exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by norm_num; linarith)
  have hden_pos : 0 < 1 + 15 * Real.exp (-(4 * β)) +
      15 * Real.exp (-(8 * β)) + Real.exp (-(12 * β)) := by positivity
  exact lt_one_div_sqrt_of_sq_mul_lt_one (by norm_num) hden_pos (by nlinarith)

/-- Sharp chain-length domain (`2 ≤ n ≤ 6`) for the `> 95%` Ising Gibbs fidelity bound at all
inverse temperatures `β ≥ 5 / 4` (`1.25`). -/
theorem rootFidelity_isingAnsatzState_le_six_gt_95_percent {n : ℕ} (hn₂ : 2 ≤ n) (hn₆ : n ≤ 6)
    {β : ℝ} (hβ : 5 / 4 ≤ β) :
    95 / 100 <
      rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) β⁻¹) := by
  rcases eq_or_lt_of_le hn₆ with rfl | hlt
  · exact rootFidelity_isingAnsatzState_six_gt_95_percent hβ
  · exact rootFidelity_isingAnsatzState_gt_95_percent hn₂ (by omega) hβ

/-- Quantitative `> 99%` fidelity bound for the 5-qubit periodic Ising chain at `β ≥ 2`:
`99 / 100 < F(ρ_B(π/2), gibbsDensity (isingHamiltonian 5) β⁻¹)`. -/
theorem rootFidelity_isingAnsatzState_five_gt_99_percent {β : ℝ} (hβ : 2 ≤ β) :
    99 / 100 <
      rootFidelity (isingAnsatzState 5 (Real.pi / 2))
        (gibbsDensity (isingHamiltonian 5) β⁻¹) := by
  have hge := rootFidelity_isingAnsatzState_isingHamiltonian_ge (n := 5) (by decide)
    (by linarith : 0 ≤ β)
  refine lt_of_lt_of_le ?_ hge
  have hexp : Real.exp (-4 * β) ≤ ((271 / 100 : ℝ) ^ 8)⁻¹ := by
    rw [show -4 * β = -(4 * β) by ring]
    exact exp_neg_le_inv_pow (by norm_num) (by linarith [Real.exp_one_gt_d9])
      (by norm_num; linarith)
  have hden_pos : 0 < 1 + ((2 ^ 5 : ℝ) / 2 - 1) * Real.exp (-4 * β) := by positivity
  exact lt_one_div_sqrt_of_sq_mul_lt_one (by norm_num) hden_pos (by norm_num at *; linarith)

/-- Counterexample to unrestricted chain-length scaling at `β = 5 / 4` (`1.25`): for every chain
length `n ≥ 7`, the Uhlmann–Jozsa root fidelity between `isingAnsatzState n (π / 2)` and the
Ising Gibbs state is strictly below `95%` (`F(ρ_B(π/2), ρ_G) < 95 / 100`). -/
theorem rootFidelity_isingAnsatzState_lt_95_percent_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    rootFidelity (isingAnsatzState n (Real.pi / 2))
        (gibbsDensity (isingHamiltonian n) (5 / 4 : ℝ)⁻¹) <
      95 / 100 := by
  rw [rootFidelity_isingAnsatzState_pi_div_two_isingHamiltonian (by omega) (5 / 4)]
  have hZ_ge := isingPartition_ge_of_seven_le hn (5 / 4)
  have hexp_pos : 0 < Real.exp ((n : ℝ) * (5 / 4 : ℝ)) := Real.exp_pos _
  have hden_pos : 0 < 2 + 42 * Real.exp (-4 * (5 / 4 : ℝ)) := by positivity
  have hfrac_le : 2 * (Real.exp ((n : ℝ) * (5 / 4 : ℝ)) /
        ∑ x : QubitConfig n, Real.exp (-(5 / 4 : ℝ) * isingEnergy n x)) ≤
      2 / (2 + 42 * Real.exp (-5)) := by
    rw [show (-5 : ℝ) = -4 * (5 / 4 : ℝ) by norm_num]
    have h1 : Real.exp ((n : ℝ) * (5 / 4 : ℝ)) /
          ∑ x : QubitConfig n, Real.exp (-(5 / 4 : ℝ) * isingEnergy n x) ≤
        Real.exp ((n : ℝ) * (5 / 4 : ℝ)) /
          (Real.exp ((n : ℝ) * (5 / 4 : ℝ)) * (2 + 42 * Real.exp (-4 * (5 / 4 : ℝ)))) :=
      div_le_div_of_nonneg_left hexp_pos.le (mul_pos hexp_pos hden_pos) hZ_ge
    have h2 : 2 * (Real.exp ((n : ℝ) * (5 / 4 : ℝ)) /
          (Real.exp ((n : ℝ) * (5 / 4 : ℝ)) * (2 + 42 * Real.exp (-4 * (5 / 4 : ℝ))))) =
        2 / (2 + 42 * Real.exp (-4 * (5 / 4 : ℝ))) := by
      field_simp [hexp_pos.ne', hden_pos.ne']
    linarith
  have hexp5_lt : Real.exp 5 < (272 / 100 : ℝ) ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
  have hexp_neg5_gt : ((272 / 100 : ℝ) ^ 5)⁻¹ < Real.exp (-5) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 5) hexp5_lt
  have hfrac_lt_sq : 2 / (2 + 42 * Real.exp (-5)) < (95 / 100 : ℝ) ^ 2 := by
    have hd_pos : 0 < 2 + 42 * Real.exp (-5) := by positivity
    rw [div_lt_iff₀ hd_pos]
    nlinarith
  have hsqrt_lt : Real.sqrt (2 * (Real.exp ((n : ℝ) * (5 / 4 : ℝ)) /
        ∑ x : QubitConfig n, Real.exp (-(5 / 4 : ℝ) * isingEnergy n x))) <
      Real.sqrt ((95 / 100 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (hfrac_le.trans_lt hfrac_lt_sq)
  rwa [Real.sqrt_sq (by norm_num)] at hsqrt_lt

/-- Existential witness (`n = 7`) at `β = 5 / 4` (`1.25`) where `F(ρ_B(π/2), ρ_G) < 95 / 100`. -/
theorem exists_isingChain_fidelity_lt_95_percent :
    ∃ n : ℕ, 7 ≤ n ∧
      rootFidelity (isingAnsatzState n (Real.pi / 2))
          (gibbsDensity (isingHamiltonian n) (5 / 4 : ℝ)⁻¹) <
        95 / 100 :=
  ⟨7, le_rfl, rootFidelity_isingAnsatzState_lt_95_percent_of_seven_le le_rfl⟩

end QuantitativeBoundsAndThreshold

end Papers.arxiv_2005_08797
