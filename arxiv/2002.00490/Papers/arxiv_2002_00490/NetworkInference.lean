

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Melvyn Tyloo, "Network
   Inference using Sinusoidal Probing", arXiv:2002.00490v2, https://arxiv.org/abs/2002.00490, DOI:
   https://doi.org/10.1016/j.ifacol.2021.06.131. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00490.LinearProbing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Network Inference via Sinusoidal Probing: Estimators, Error Bounds, and Exact Recovery

Formalization of the sinusoidal network-inference estimator, shift-invariant Laplacian
reconstruction, quantitative finite-time and low-frequency accuracy bounds, graph topology
recovery, off-diagonal-only identifiability analysis, and non-diffusive (`λ₁ > 0`) direct inverse
remark from Sections 2 and 6 of Robin Delabays and Melvyn Tyloo,
*Network Inference using Sinusoidal Probing* (`arXiv:2002.00490v2`).

## Main declarations

* `Papers.arxiv_2002_00490.estimatedPinvEntry`, `Papers.arxiv_2002_00490.estimatedPinvMatrix`,
  `Papers.arxiv_2002_00490.inferredLaplacian`: pseudoinverse entry/matrix estimators from a
  single-time probing measurement and consensus-projected symmetrized Laplacian reconstruction.
* `Papers.arxiv_2002_00490.estimatedPinvEntry_asymptotic_add_const`,
  `Papers.arxiv_2002_00490.inferredLaplacian_asymptotic_add_const_eq`: exact recovery of `L_N` from
  the asymptotic probing response regardless of an unknown uniform constant shift `c`.
* `Papers.arxiv_2002_00490.probingPinvErrorBound`,
  `Papers.arxiv_2002_00490.abs_estimatedPinvMatrix_sub_le`,
  `Papers.arxiv_2002_00490.l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le`: quantitative
  entrywise and projected `ℓ²` operator-norm pseudoinverse estimation bounds.
* `Papers.arxiv_2002_00490.inferredLaplacian_l2_opNorm_sub_le`,
  `Papers.arxiv_2002_00490.inferredLaplacian_frobenius_sub_le`,
  `Papers.arxiv_2002_00490.laplacianMatrix_frobenius_pos`,
  `Papers.arxiv_2002_00490.inferredLaplacian_rel_frobenius_sub_le`,
  `Papers.arxiv_2002_00490.inferredLaplacian_entry_sub_le`: operator-norm, Frobenius, relative
  Frobenius, and entrywise Laplacian reconstruction error bounds.
* `Papers.arxiv_2002_00490.supportGraph_adj_iff_of_abs_sub_lt`,
  `Papers.arxiv_2002_00490.inferredLaplacian_supportGraph_recovery`,
  `Papers.arxiv_2002_00490.tendsto_inferredLaplacian_phaseLocked`: exact edge-threshold graph
  recovery and phase-locked convergence as `ω₀ → 0⁺` and `k → ∞` along `t = (θ + 2π k) / ω₀`.
* `Papers.arxiv_2002_00490.completeOffDiagZeroSum`,
  `Papers.arxiv_2002_00490.inferredLaplacian_offDiag_zero_shift_eq`,
  `Papers.arxiv_2002_00490.erratum_offDiag_shift_nonidentifiable_k3`: exact off-diagonal-only
  recovery when `c = 0` and three-vertex non-identifiability counterexample when `c ≠ 0`.
* `Papers.arxiv_2002_00490.posDef_direct_inverse_inference`: direct inverse approximation for
  positive-definite (`λ₁ > 0`) couplings without consensus subtraction or projection.
* `Papers.arxiv_2002_00490.k3UnequalNetwork`,
  `Papers.arxiv_2002_00490.k3UnequalNetwork_spectralGap_ge_three`,
  `Papers.arxiv_2002_00490.k3UnequalNetwork_minEigenvalue_pinv_add_consensus_ge`,
  `Papers.arxiv_2002_00490.k3UnequalNetwork_inferredLaplacian_recovery`: concrete spectral bounds
  and end-to-end graph recovery on the unequal-weight three-vertex Kuramoto network.

## Source correspondence

* `ntw_inf.tex` (`arXiv:2002.00490v2`):
  * Section 2 (`Preliminaries`, lines 98–100): remark on non-diffusive (`λ₁ > 0`) couplings.
  * Section 6 (`Network inference`, Eq. (12), lines 226–270, Figs. 3–4):
    pseudoinverse estimator, shift-invariant consensus projection and Laplacian reconstruction,
    Frobenius / relative Frobenius / entrywise accuracy, and graph recovery.

## Implementation notes

* **Off-diagonal-only identifiability under unknown constant shifts (Section 6, line 227)**: The
  text states that probing only the `n(n - 1) / 2` off-diagonal pairs `1 ≤ i < j ≤ n` suffices for
  network reconstruction even when trajectories contain an unknown uniform constant shift `c`.
  While off-diagonal measurements determine `L_N` uniquely when `c = 0`
  (`Papers.arxiv_2002_00490.inferredLaplacian_offDiag_zero_shift_eq`), at any fixed single
  measurement time `t` an unknown shift `c` adds `c / (a₀ sin (ω₀ t))` uniformly to all entries,
  making distinct connected Kuramoto networks indistinguishable from off-diagonal observations
  alone (`Papers.arxiv_2002_00490.erratum_offDiag_shift_nonidentifiable_k3`); including the
  diagonal measurements `(i, i)` (`i = 1, ..., n`) restores exact shift-invariant recovery
  (`Papers.arxiv_2002_00490.inferredLaplacian_asymptotic_add_const_eq`).
-/

public section

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2002_00490

/-! ### 1. Pseudoinverse Estimator and Exact Shift-Invariant Reconstruction -/

section EstimatorAndExactRecovery

/-- Pseudoinverse entry estimator
`(xMeas - (a₀ / (n * ω₀)) * (1 - cos (ω₀ * t))) / (a₀ * sin (ω₀ * t))` from a single-time
probing measurement `xMeas`. -/
noncomputable def estimatedPinvEntry (xMeas a₀ n ω₀ t : ℝ) : ℝ :=
  (xMeas - (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * t))) / (a₀ * Real.sin (ω₀ * t))

theorem estimatedPinvEntry_def :
    estimatedPinvEntry = fun xMeas a₀ n ω₀ t ↦
      (xMeas - (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * t))) / (a₀ * Real.sin (ω₀ * t)) := by rfl

@[simp, grind =]
theorem estimatedPinvEntry_apply (xMeas a₀ n ω₀ t : ℝ) :
    estimatedPinvEntry xMeas a₀ n ω₀ t =
      (xMeas - (a₀ / (n * ω₀)) * (1 - Real.cos (ω₀ * t))) / (a₀ * Real.sin (ω₀ * t)) := by rfl

/-- Matrix of pseudoinverse estimates formed entrywise from pairwise probing measurements
`xMeas : V → V → ℝ`. -/
noncomputable def estimatedPinvMatrix {V : Type*} (xMeas : V → V → ℝ) (a₀ n ω₀ t : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ estimatedPinvEntry (xMeas i j) a₀ n ω₀ t

theorem estimatedPinvMatrix_def {V : Type*} (xMeas : V → V → ℝ) (a₀ n ω₀ t : ℝ) :
    estimatedPinvMatrix xMeas a₀ n ω₀ t =
      Matrix.of fun i j ↦ estimatedPinvEntry (xMeas i j) a₀ n ω₀ t := by rfl

@[simp, grind =]
theorem estimatedPinvMatrix_apply {V : Type*} (xMeas : V → V → ℝ) (a₀ n ω₀ t : ℝ) (i j : V) :
    estimatedPinvMatrix xMeas a₀ n ω₀ t i j = estimatedPinvEntry (xMeas i j) a₀ n ω₀ t := by rfl

/-- Consensus-projected symmetrized Laplacian estimator
`reconstructLaplacian (symmetrizeMatrix (estimatedPinvMatrix xMeas a₀ n ω₀ t))`. -/
noncomputable def inferredLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (xMeas : V → V → ℝ) (a₀ n ω₀ t : ℝ) : Matrix V V ℝ :=
  reconstructLaplacian (symmetrizeMatrix (estimatedPinvMatrix xMeas a₀ n ω₀ t))

theorem inferredLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (xMeas : V → V → ℝ) (a₀ n ω₀ t : ℝ) :
    inferredLaplacian xMeas a₀ n ω₀ t =
      reconstructLaplacian
        (symmetrizeMatrix (estimatedPinvMatrix xMeas a₀ n ω₀ t)) := by rfl

/-- Evaluating `estimatedPinvEntry` on the shifted asymptotic probing response recovers
`L_N⁺ i j + c / (a₀ * sin (ω₀ * t))`. -/
theorem estimatedPinvEntry_asymptotic_add_const {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hsin : Real.sin (ω₀ * t) ≠ 0) (hn : (Fintype.card V : ℝ) ≠ 0) (c : ℝ) (i j : V) :
    estimatedPinvEntry (asymptoticProbingResponse N a₀ ω₀ i j t + c)
        a₀ (Fintype.card V) ω₀ t =
      N.laplacianMatrix.pinv i j + c / (a₀ * Real.sin (ω₀ * t)) := by
  simp only [estimatedPinvEntry_apply, asymptoticProbingResponse_apply]
  have hden1 : (Fintype.card V : ℝ) * ω₀ ≠ 0 := mul_ne_zero hn hω₀
  have hden2 : a₀ * Real.sin (ω₀ * t) ≠ 0 := mul_ne_zero ha₀ hsin
  field_simp [hden1, hden2]; ring

/-- On shifted asymptotic probing measurements, `inferredLaplacian` recovers `N.laplacianMatrix`
exactly for every constant shift `c`. -/
theorem inferredLaplacian_asymptotic_add_const_eq {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hsin : Real.sin (ω₀ * t) ≠ 0) (hn : (Fintype.card V : ℝ) ≠ 0) (c : ℝ) :
    inferredLaplacian (fun i j ↦ asymptoticProbingResponse N a₀ ω₀ i j t + c)
        a₀ (Fintype.card V) ω₀ t = N.laplacianMatrix := by
  have hest :
      estimatedPinvMatrix (fun i j ↦ asymptoticProbingResponse N a₀ ω₀ i j t + c)
          a₀ (Fintype.card V) ω₀ t =
        N.laplacianMatrix.pinv +
          (c / (a₀ * Real.sin (ω₀ * t))) • ElectricalNetwork.allOnesMatrix V := by
    ext i j
    simp only [estimatedPinvMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ElectricalNetwork.allOnesMatrix_apply, mul_one]
    exact estimatedPinvEntry_asymptotic_add_const N ha₀ hω₀ hsin hn c i j
  rw [inferredLaplacian_def, hest,
    symmetrizeMatrix_eq_self (isHermitian_pinv_add_smul_allOnes N _),
    reconstructLaplacian_pinv_add_smul_allOnes N]

end EstimatorAndExactRecovery

/-! ### 2. Quantitative Finite-Time & Low-Frequency Network Reconstruction -/

section QuantitativeReconstruction

/-- Entrywise pseudoinverse estimation error bound in terms of the spectral gap `lam₂`, probing
frequency `ω₀`, and measurement time `t`. -/
noncomputable def probingPinvErrorBound (lam₂ ω₀ t : ℝ) : ℝ :=
  (ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
    ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2)) / |Real.sin (ω₀ * t)|

theorem probingPinvErrorBound_def :
    probingPinvErrorBound = fun lam₂ ω₀ t ↦
      (ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
        ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2)) / |Real.sin (ω₀ * t)| := by rfl

@[simp, grind =]
theorem probingPinvErrorBound_apply (lam₂ ω₀ t : ℝ) :
    probingPinvErrorBound lam₂ ω₀ t =
      (ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
        ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2)) / |Real.sin (ω₀ * t)| := by rfl

/-- Nonnegativity of `probingPinvErrorBound` for `0 < lam₂` and `0 ≤ ω₀`. -/
theorem probingPinvErrorBound_nonneg {lam₂ ω₀ t : ℝ} (hlam : 0 < lam₂) (hω₀ : 0 ≤ ω₀) :
    0 ≤ probingPinvErrorBound lam₂ ω₀ t := by
  rw [probingPinvErrorBound_apply]
  positivity

/-- Entrywise bound on the difference between `estimatedPinvMatrix` from finite-time linear
probing measurements and the shifted pseudoinverse `L_N⁺ + (c / (a₀ sin (ω₀ t))) • J`. -/
theorem abs_estimatedPinvMatrix_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) (i j : V) :
    |estimatedPinvMatrix
        (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
        a₀ (Fintype.card V) ω₀ t i j -
      (N.laplacianMatrix.pinv +
        (c / (a₀ * Real.sin (ω₀ * t))) • ElectricalNetwork.allOnesMatrix V) i j| ≤
      probingPinvErrorBound (spectralGap N hcard) ω₀ t := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq := estimatedPinvEntry_asymptotic_add_const N ha₀ hω₀.ne' hsin hn c i j
  simp only [estimatedPinvMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ElectricalNetwork.allOnesMatrix_apply, mul_one]
  rw [← heq]
  rw [show estimatedPinvEntry (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j + c)
        a₀ (Fintype.card V) ω₀ t -
      estimatedPinvEntry (asymptoticProbingResponse N a₀ ω₀ i j t + c)
        a₀ (Fintype.card V) ω₀ t =
      (probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        asymptoticProbingResponse N a₀ ω₀ i j t) / (a₀ * Real.sin (ω₀ * t)) by
    simp only [estimatedPinvEntry_apply]; ring, abs_div, abs_mul]
  have hbound := abs_probingResponse_sub_asymptoticProbingResponse_le hconn hcard a₀ hω₀ ht i j
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀
  have hsin_pos : 0 < |Real.sin (ω₀ * t)| := abs_pos.mpr hsin
  calc |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
          asymptoticProbingResponse N a₀ ω₀ i j t| / (|a₀| * |Real.sin (ω₀ * t)|)
      ≤ (|a₀| * (ω₀ ^ 2 / (spectralGap N hcard * ((spectralGap N hcard) ^ 2 + ω₀ ^ 2)) +
          ω₀ * (Real.exp (-(spectralGap N hcard) * t) + 1) /
            ((spectralGap N hcard) ^ 2 + ω₀ ^ 2))) / (|a₀| * |Real.sin (ω₀ * t)|) :=
        div_le_div_of_nonneg_right hbound (mul_nonneg ha₀_pos.le hsin_pos.le)
    _ = probingPinvErrorBound (spectralGap N hcard) ω₀ t := by
        rw [probingPinvErrorBound_apply]; field_simp [ha₀_pos.ne']

/-- Projected `ℓ²` operator-norm bound on `P * (symmetrizeMatrix (estimatedPinvMatrix ...) -
(L_N⁺ + κ • J)) * P` for finite-time linear probing measurements. -/
theorem l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) :
    ‖Matrix.consensusProjMatrix V *
        (symmetrizeMatrix (estimatedPinvMatrix
          (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
          a₀ (Fintype.card V) ω₀ t) -
          (N.laplacianMatrix.pinv +
            (c / (a₀ * Real.sin (ω₀ * t))) • ElectricalNetwork.allOnesMatrix V)) *
        Matrix.consensusProjMatrix V‖ ≤
      (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t := by
  have hgap : 0 < spectralGap N hcard := spectralGap_pos hconn hcard
  have herr_nn : 0 ≤ probingPinvErrorBound (spectralGap N hcard) ω₀ t :=
    probingPinvErrorBound_nonneg hgap hω₀.le
  set M := estimatedPinvMatrix
    (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
    a₀ (Fintype.card V) ω₀ t
  set A := N.laplacianMatrix.pinv +
    (c / (a₀ * Real.sin (ω₀ * t))) • ElectricalNetwork.allOnesMatrix V
  have hsym : symmetrizeMatrix M - A = symmetrizeMatrix (M - A) := by
    rw [symmetrizeMatrix_sub,
      symmetrizeMatrix_eq_self (isHermitian_pinv_add_smul_allOnes N _)]
  rw [hsym]
  calc ‖Matrix.consensusProjMatrix V * symmetrizeMatrix (M - A) *
          Matrix.consensusProjMatrix V‖
      ≤ ‖symmetrizeMatrix (M - A)‖ := l2_opNorm_consensusProjMatrix_conj_le _
    _ ≤ ‖M - A‖ := l2_opNorm_symmetrizeMatrix_le _
    _ ≤ (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t := by
        refine Matrix.l2_opNorm_le_card_mul_of_entry_le herr_nn fun i j ↦ ?_
        simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
          abs_estimatedPinvMatrix_sub_le hconn hcard ha₀ hω₀ ht hsin c i j

private lemma proj_opNorm_div_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b : ℝ} (hb : b < 1) :
    ‖Matrix.consensusProjMatrix V *
        (symmetrizeMatrix (estimatedPinvMatrix
          (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
          a₀ (Fintype.card V) ω₀ t) -
          (N.laplacianMatrix.pinv +
            (c / (a₀ * Real.sin (ω₀ * t))) • ElectricalNetwork.allOnesMatrix V)) *
        Matrix.consensusProjMatrix V‖ /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) ≤
      ((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) :=
  div_le_div_of_nonneg_right
    (l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le hconn hcard ha₀ hω₀ ht hsin c)
    (mul_nonneg (sub_pos.mpr hb).le (sq_nonneg _))

/-- Quantitative `ℓ²` operator-norm error bound for `inferredLaplacian` on a connected resistor
network under finite-time and low-frequency sinusoidal probing. -/
theorem inferredLaplacian_l2_opNorm_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b : ℝ} (hb : b < 1)
    (hsmall : (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue) :
    ‖inferredLaplacian
        (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
        a₀ (Fintype.card V) ω₀ t - N.laplacianMatrix‖ ≤
      ((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) := by
  rw [inferredLaplacian_def]
  exact (reconstructLaplacian_posDef_and_l2_opNorm_sub_le hconn
    (isHermitian_symmetrizeMatrix _) (c / (a₀ * Real.sin (ω₀ * t))) hb
    ((l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le hconn hcard ha₀ hω₀ ht hsin c).trans
      hsmall)).2.trans (proj_opNorm_div_le hconn hcard ha₀ hω₀ ht hsin c hb)

/-- Quantitative Frobenius-norm error bound for `inferredLaplacian` on a connected resistor network
under finite-time and low-frequency sinusoidal probing. -/
theorem inferredLaplacian_frobenius_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b : ℝ} (hb : b < 1)
    (hsmall : (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue) :
    Real.sqrt (∑ i : V, ∑ j : V,
        (inferredLaplacian
          (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
          a₀ (Fintype.card V) ω₀ t i j - N.laplacianMatrix i j) ^ 2) ≤
      Real.sqrt (Fintype.card V : ℝ) *
        (((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
          ((1 - b) *
            (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2)) := by
  rw [inferredLaplacian_def]
  exact (sqrt_sum_sq_sub_laplacian_le hconn (isHermitian_symmetrizeMatrix _)
    (c / (a₀ * Real.sin (ω₀ * t))) hb
    ((l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le hconn hcard ha₀ hω₀ ht hsin c).trans
      hsmall)).trans (mul_le_mul_of_nonneg_left
    (proj_opNorm_div_le hconn hcard ha₀ hω₀ ht hsin c hb) (Real.sqrt_nonneg _))

/-- Strictly positive Frobenius norm of `N.laplacianMatrix` for any connected resistor network
with at least two vertices. -/
theorem laplacianMatrix_frobenius_pos {V : Type*} [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < Real.sqrt (∑ i : V, ∑ j : V, N.laplacianMatrix i j ^ 2) := by
  have hrank : N.laplacianMatrix.rank = Fintype.card V - 1 :=
    N.rank_laplacianMatrix_of_connected hconn
  have hne0 : N.laplacianMatrix ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hrank
    omega
  have hex : ∃ i j : V, N.laplacianMatrix i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne0 (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hterm : 0 < N.laplacianMatrix i₀ j₀ ^ 2 := sq_pos_of_ne_zero hij₀
  have hle_row : N.laplacianMatrix i₀ j₀ ^ 2 ≤ ∑ j : V, N.laplacianMatrix i₀ j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hle_sum : ∑ j : V, N.laplacianMatrix i₀ j ^ 2 ≤
      ∑ i : V, ∑ j : V, N.laplacianMatrix i j ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact Real.sqrt_pos.mpr (hterm.trans_le (hle_row.trans hle_sum))

/-- Quantitative relative Frobenius-norm error bound for `inferredLaplacian` on a connected
resistor network. -/
theorem inferredLaplacian_rel_frobenius_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b : ℝ} (hb : b < 1)
    (hsmall : (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue) :
    Real.sqrt (∑ i : V, ∑ j : V,
        (inferredLaplacian
          (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
          a₀ (Fintype.card V) ω₀ t i j - N.laplacianMatrix i j) ^ 2) /
        Real.sqrt (∑ i : V, ∑ j : V, N.laplacianMatrix i j ^ 2) ≤
      (Real.sqrt (Fintype.card V : ℝ) *
        (((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
          ((1 - b) *
            (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2))) /
        Real.sqrt (∑ i : V, ∑ j : V, N.laplacianMatrix i j ^ 2) :=
  div_le_div_of_nonneg_right
    (inferredLaplacian_frobenius_sub_le hconn hcard ha₀ hω₀ ht hsin c hb hsmall)
    (laplacianMatrix_frobenius_pos hconn hcard).le

/-- Quantitative entrywise error bound for `inferredLaplacian` on a connected resistor network. -/
theorem inferredLaplacian_entry_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b : ℝ} (hb : b < 1)
    (hsmall : (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue)
    (i j : V) :
    |inferredLaplacian
        (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
        a₀ (Fintype.card V) ω₀ t i j - N.laplacianMatrix i j| ≤
      ((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) := by
  rw [inferredLaplacian_def]
  exact (abs_reconstructLaplacian_sub_laplacianMatrix_le hconn
    (isHermitian_symmetrizeMatrix _) (c / (a₀ * Real.sin (ω₀ * t))) hb
    ((l2_opNorm_proj_symmetrize_estimatedPinvMatrix_sub_le hconn hcard ha₀ hω₀ ht hsin c).trans
      hsmall) i j).trans (proj_opNorm_div_le hconn hcard ha₀ hω₀ ht hsin c hb)

/-- Exact support-graph edge criterion from any Laplacian approximation `M` with entrywise error
strictly less than `δ_min / 2`, where `δ_min` lower-bounds positive edge conductances. -/
theorem supportGraph_adj_iff_of_abs_sub_lt {V : Type*} [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} {M : Matrix V V ℝ} {δ_min : ℝ}
    (hmin : ∀ i j, N.supportGraph.Adj i j → δ_min ≤ N.conductance i j)
    (herr : ∀ i j, |M i j - N.laplacianMatrix i j| < δ_min / 2) {i j : V} (hij : i ≠ j) :
    N.supportGraph.Adj i j ↔ δ_min / 2 < -(M i j) := by
  have habs := abs_lt.mp (herr i j)
  rw [N.laplacianMatrix_apply_ne hij] at habs
  constructor
  · intro hadj
    linarith [hmin i j hadj]
  · intro hlt
    rw [N.supportGraph_adj]
    linarith

/-- Exact support-graph topology recovery from `inferredLaplacian` by thresholding `-L_hat i j >
δ_min / 2` when the quantitative entrywise reconstruction error is below `δ_min / 2`. -/
theorem inferredLaplacian_supportGraph_recovery {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (c : ℝ) {b δ_min : ℝ} (hb : b < 1)
    (hsmall : (Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue)
    (hmin : ∀ i j, N.supportGraph.Adj i j → δ_min ≤ N.conductance i j)
    (herr : ((Fintype.card V : ℝ) * probingPinvErrorBound (spectralGap N hcard) ω₀ t) /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) <
      δ_min / 2)
    {i j : V} (hij : i ≠ j) :
    N.supportGraph.Adj i j ↔
      δ_min / 2 < -(inferredLaplacian
        (fun r s ↦ probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ r t s + c)
        a₀ (Fintype.card V) ω₀ t i j) :=
  supportGraph_adj_iff_of_abs_sub_lt hmin
    (fun r s ↦ (inferredLaplacian_entry_sub_le hconn hcard ha₀ hω₀ ht hsin c hb hsmall r s).trans_lt
      herr)
    hij

private lemma probingPinvErrorBound_le_of_phaseLocked {lam₂ ω₀ θ : ℝ} {k : ℕ}
    (hlam : 0 < lam₂) (hω₀ : 0 < ω₀) (hk : 0 ≤ θ + 2 * Real.pi * (k : ℝ)) :
    probingPinvErrorBound lam₂ ω₀ ((θ + 2 * Real.pi * (k : ℝ)) / ω₀) ≤
      (ω₀ ^ 2 / lam₂ ^ 3 + 2 * ω₀ / lam₂ ^ 2) / |Real.sin θ| := by
  let t : ℝ := (θ + 2 * Real.pi * (k : ℝ)) / ω₀
  have ht : 0 ≤ t := div_nonneg hk hω₀.le
  have hmul : ω₀ * t = θ + (k : ℝ) * (2 * Real.pi) := by
    dsimp only [t]
    field_simp [hω₀.ne']
  have hsin_eq : Real.sin (ω₀ * t) = Real.sin θ := by
    rw [hmul, Real.sin_add_nat_mul_two_pi]
  have h1 : ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) ≤ ω₀ ^ 2 / lam₂ ^ 3 :=
    div_le_div_of_nonneg_left (sq_nonneg ω₀) (by positivity) (by nlinarith [sq_nonneg ω₀])
  have hexp : Real.exp (-lam₂ * t) + 1 ≤ 2 := by
    have hle1 : Real.exp (-lam₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h2 : ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2) ≤ 2 * ω₀ / lam₂ ^ 2 := by
    have hnum : ω₀ * (Real.exp (-lam₂ * t) + 1) ≤ 2 * ω₀ := by nlinarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg ω₀]))
  rw [probingPinvErrorBound_apply, hsin_eq]
  exact div_le_div_of_nonneg_right (add_le_add h1 h2) (abs_nonneg _)

/-- Phase-locked convergence theorem: as `ω₀ → 0⁺` and `k → ∞` along `t = (θ + 2π k) / ω₀` with
`sin θ ≠ 0`, `inferredLaplacian` converges to `N.laplacianMatrix` for every nonzero amplitude `a₀`
and every constant shift `c`. -/
theorem tendsto_inferredLaplacian_phaseLocked {V : Type*} [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (c θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    Filter.Tendsto
      (fun p : ℝ × ℕ ↦
        inferredLaplacian
          (fun i j ↦ probingResponse N.isHermitian_laplacianMatrix a₀ p.1 i
            ((θ + 2 * Real.pi * (p.2 : ℝ)) / p.1) j + c)
          a₀ (Fintype.card V) p.1 ((θ + 2 * Real.pi * (p.2 : ℝ)) / p.1))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop)
      (𝓝 N.laplacianMatrix) := by
  have : Nonempty V := hconn.nonempty
  set lam₂ := spectralGap N hcard
  set lamMin := (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue
  have hgap : 0 < lam₂ := spectralGap_pos hconn hcard
  have hlamMin : 0 < lamMin := (posDef_pinv_add_consensus_of_connected hconn).minEigenvalue_pos
  let bound : ℝ → ℝ := fun ω₀ ↦
    (Fintype.card V : ℝ) * ((ω₀ ^ 2 / lam₂ ^ 3 + 2 * ω₀ / lam₂ ^ 2) / |Real.sin θ|)
  let g : ℝ → ℝ := fun ω₀ ↦ bound ω₀ / ((1 - (1 / 2 : ℝ)) * lamMin ^ 2)
  have hcont_b : Continuous bound := by fun_prop
  have hb0 : bound 0 = 0 := by simp [bound]
  have htb : Filter.Tendsto (fun p : ℝ × ℕ ↦ bound p.1)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop) (𝓝 0) := by
    have h0 := (hcont_b.continuousAt (x := (0 : ℝ))).tendsto
    rw [hb0] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_fst
  have htg : Filter.Tendsto (fun p : ℝ × ℕ ↦ g p.1)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop) (𝓝 0) := by
    have hcont_g : Continuous g := hcont_b.div_const _
    have h0 := (hcont_g.continuousAt (x := (0 : ℝ))).tendsto
    simp only [g, hb0, zero_div] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_fst
  have hev_ω : ∀ᶠ p : ℝ × ℕ in nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop, 0 < p.1 :=
    Filter.tendsto_fst (eventually_mem_nhdsWithin)
  have hev_k : ∀ᶠ p : ℝ × ℕ in nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop,
      0 ≤ θ + 2 * Real.pi * (p.2 : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (-θ / (2 * Real.pi))
    have hk_ev : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ θ + 2 * Real.pi * (k : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hlt : -θ / (2 * Real.pi) < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
      have hmul : -θ < 2 * Real.pi * (k : ℝ) := (div_lt_iff₀' (by positivity)).mp hlt
      linarith
    exact Filter.tendsto_snd.eventually hk_ev
  have hev_small : ∀ᶠ p : ℝ × ℕ in nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop,
      bound p.1 ≤ (1 / 2 : ℝ) * lamMin :=
    htb.eventually (ge_mem_nhds (by positivity))
  have hev_norm : ∀ᶠ p : ℝ × ℕ in nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop,
      ‖inferredLaplacian
          (fun i j ↦ probingResponse N.isHermitian_laplacianMatrix a₀ p.1 i
            ((θ + 2 * Real.pi * (p.2 : ℝ)) / p.1) j + c)
          a₀ (Fintype.card V) p.1 ((θ + 2 * Real.pi * (p.2 : ℝ)) / p.1) -
        N.laplacianMatrix‖ ≤ g p.1 := by
    filter_upwards [hev_ω, hev_k, hev_small] with p hpω hpk hpsmall
    let t : ℝ := (θ + 2 * Real.pi * (p.2 : ℝ)) / p.1
    have ht : 0 ≤ t := div_nonneg hpk hpω.le
    have hsin_pt : Real.sin (p.1 * t) ≠ 0 := by
      have hmul : p.1 * t = θ + (p.2 : ℝ) * (2 * Real.pi) := by
        dsimp only [t]
        field_simp [hpω.ne']
      rw [hmul, Real.sin_add_nat_mul_two_pi]
      exact hsin
    have hperr := probingPinvErrorBound_le_of_phaseLocked hgap hpω hpk
    have hcard_err :
        (Fintype.card V : ℝ) * probingPinvErrorBound lam₂ p.1 t ≤ bound p.1 :=
      mul_le_mul_of_nonneg_left hperr (Nat.cast_nonneg _)
    have hle_b := inferredLaplacian_l2_opNorm_sub_le hconn hcard ha₀ hpω ht hsin_pt c
      (b := 1 / 2) (by norm_num) (hcard_err.trans hpsmall)
    have hden_pos : 0 ≤ (1 - (1 / 2 : ℝ)) * lamMin ^ 2 := by positivity
    exact hle_b.trans (div_le_div_of_nonneg_right hcard_err hden_pos)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_norm htg

end QuantitativeReconstruction

/-! ### 3. Off-Diagonal-Only Identifiability & Non-Diffusive (`λ₁ > 0`) Remark -/

section OffDiagAndNonDiffusive

/-- Zero-row-sum off-diagonal completion of a square matrix `M`: keeps `M i j` for `i ≠ j` and sets
diagonal entry `(i, i)` to `-∑ k ∈ Finset.univ.erase i, M i k`. -/
def completeOffDiagZeroSum {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, M i k else M i j

theorem completeOffDiagZeroSum_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    completeOffDiagZeroSum M =
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, M i k else M i j := by rfl

@[simp, grind =]
theorem completeOffDiagZeroSum_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (i j : V) :
    completeOffDiagZeroSum M i j =
      if i = j then -∑ k ∈ Finset.univ.erase i, M i k else M i j := by rfl

/-- When the constant shift vanishes (`c = 0`), reconstructing from `completeOffDiagZeroSum` using
only off-diagonal asymptotic measurements (`i ≠ j`) recovers `N.laplacianMatrix` exactly. -/
theorem inferredLaplacian_offDiag_zero_shift_eq {V : Type*} [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) {xMeas : V → V → ℝ} {a₀ ω₀ t : ℝ}
    (ha₀ : a₀ ≠ 0) (hω₀ : ω₀ ≠ 0) (hsin : Real.sin (ω₀ * t) ≠ 0)
    (hn : (Fintype.card V : ℝ) ≠ 0)
    (hx : ∀ i j, i ≠ j → xMeas i j = asymptoticProbingResponse N a₀ ω₀ i j t) :
    reconstructLaplacian
        (symmetrizeMatrix
          (completeOffDiagZeroSum (estimatedPinvMatrix xMeas a₀ (Fintype.card V) ω₀ t))) =
      N.laplacianMatrix := by
  have hoff : ∀ i k : V, i ≠ k →
      estimatedPinvMatrix xMeas a₀ (Fintype.card V) ω₀ t i k = N.laplacianMatrix.pinv i k := by
    intro i k hik
    rw [estimatedPinvMatrix_apply, hx i k hik]
    simpa only [add_zero, zero_div] using
      estimatedPinvEntry_asymptotic_add_const N ha₀ hω₀ hsin hn 0 i k
  have hcomp :
      completeOffDiagZeroSum (estimatedPinvMatrix xMeas a₀ (Fintype.card V) ω₀ t) =
        N.laplacianMatrix.pinv := by
    ext i j
    rw [completeOffDiagZeroSum_apply]
    by_cases hij : i = j
    · subst hij
      have hsum0 : ∑ k : V, N.laplacianMatrix.pinv i k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (laplacianMatrix_pinv_mulVec_const N 1) i
      have hsplit : N.laplacianMatrix.pinv i i +
          ∑ k ∈ Finset.univ.erase i, N.laplacianMatrix.pinv i k = 0 := by
        rwa [Finset.add_sum_erase _ (fun k ↦ N.laplacianMatrix.pinv i k) (Finset.mem_univ i)]
      have hcongr : ∑ k ∈ Finset.univ.erase i,
            estimatedPinvMatrix xMeas a₀ (Fintype.card V) ω₀ t i k =
          ∑ k ∈ Finset.univ.erase i, N.laplacianMatrix.pinv i k :=
        Finset.sum_congr rfl fun k hk ↦ hoff i k (Finset.ne_of_mem_erase hk).symm
      simp only [↓reduceIte, hcongr]
      linarith
    · simp only [hij, ↓reduceIte]
      exact hoff i j hij
  have hzero_pinv : N.laplacianMatrix.pinv =
      N.laplacianMatrix.pinv + (0 : ℝ) • ElectricalNetwork.allOnesMatrix V := by
    simp
  rw [hcomp, hzero_pinv,
    symmetrizeMatrix_eq_self (isHermitian_pinv_add_smul_allOnes N 0),
    reconstructLaplacian_pinv_add_smul_allOnes N]

private lemma pinv_eq_smul_of_sq_eq {V : Type*} [Fintype V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {μ : ℝ} (hμ : μ ≠ 0) (hsq : L * L = μ • L) :
    L.pinv = (μ ^ 2)⁻¹ • L := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc L * ((μ ^ 2)⁻¹ • L) * L
        = (μ ^ 2)⁻¹ • (L * L * L) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = ((μ ^ 2)⁻¹ * (μ * μ)) • L := by
          rw [hsq, Matrix.smul_mul, hsq, smul_smul, smul_smul, mul_assoc]
      _ = L := by rw [show (μ ^ 2)⁻¹ * (μ * μ) = 1 by field_simp [hμ], one_smul]
  · calc ((μ ^ 2)⁻¹ • L) * L * ((μ ^ 2)⁻¹ • L)
        = ((μ ^ 2)⁻¹ * (μ ^ 2)⁻¹) • (L * L * L) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((μ ^ 2)⁻¹ * (μ ^ 2)⁻¹ * (μ * μ)) • L := by
          rw [hsq, Matrix.smul_mul, hsq, smul_smul, smul_smul, mul_assoc]
      _ = (μ ^ 2)⁻¹ • L := by
          rw [show (μ ^ 2)⁻¹ * (μ ^ 2)⁻¹ * (μ * μ) = (μ ^ 2)⁻¹ by field_simp [hμ]]
  · rw [Matrix.mul_smul, hsq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      star_trivial, hL.eq]
  · rw [Matrix.smul_mul, hsq, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      star_trivial, hL.eq]

/-- **Off-diagonal non-identifiability under unknown constant shifts**: on `Fin 3` (`G = ⊤`,
Kuramoto coupling with uniform weights `1` vs `2` around `y^* = 0`, `ω = 0`), both networks
satisfy all standing assumptions (`Connected`, `IsOddSymmetricCoupling`, `IsLocallyAttractive`,
`IsEquilibrium`, `IsAttractiveAt`), have distinct Laplacians `L₁ ≠ L₂`, yet with shifts `κ₁ = 0`
and `κ₂ = -1 / 18` the shifted pseudoinverses `L₁⁺ + κ₁ J` and `L₂⁺ + κ₂ J` (and the
corresponding shifted asymptotic off-diagonal responses) agree identically on all off-diagonal
pairs `i ≠ j`. -/
theorem erratum_offDiag_shift_nonidentifiable_k3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let ω : Fin 3 → ℝ := 0
    let yStar : Fin 3 → ℝ := 0
    let f₁ := kuramotoCoupling (fun (_ _ : Fin 3) ↦ (1 : ℝ))
    let f₂ := kuramotoCoupling (fun (_ _ : Fin 3) ↦ (2 : ℝ))
    let hodd₁ : IsOddSymmetricCoupling f₁ := isOddSymmetricCoupling_kuramotoCoupling fun _ _ ↦ rfl
    let hodd₂ : IsOddSymmetricCoupling f₂ := isOddSymmetricCoupling_kuramotoCoupling fun _ _ ↦ rfl
    let hattr₁ : IsAttractiveAt G f₁ yStar :=
      isAttractiveAt_kuramotoCoupling (fun _ _ _ ↦ one_pos)
        (fun _ _ _ ↦ by simpa [yStar] using Real.pi_div_two_pos)
    let hattr₂ : IsAttractiveAt G f₂ yStar :=
      isAttractiveAt_kuramotoCoupling (fun _ _ _ ↦ by norm_num)
        (fun _ _ _ ↦ by simpa [yStar] using Real.pi_div_two_pos)
    let N₁ := couplingNetwork G f₁ yStar hodd₁ hattr₁.isStableAt
    let N₂ := couplingNetwork G f₂ yStar hodd₂ hattr₂.isStableAt
    G.Connected ∧
      IsOddSymmetricCoupling f₁ ∧ IsLocallyAttractive f₁ ∧
      IsEquilibrium G ω f₁ yStar ∧ IsAttractiveAt G f₁ yStar ∧ N₁.Connected ∧
      IsOddSymmetricCoupling f₂ ∧ IsLocallyAttractive f₂ ∧
      IsEquilibrium G ω f₂ yStar ∧ IsAttractiveAt G f₂ yStar ∧ N₂.Connected ∧
      N₁.laplacianMatrix ≠ N₂.laplacianMatrix ∧
      (∀ i j : Fin 3, i ≠ j →
        (N₁.laplacianMatrix.pinv + (0 : ℝ) • ElectricalNetwork.allOnesMatrix (Fin 3)) i j =
          (N₂.laplacianMatrix.pinv + (-1 / 18 : ℝ) • ElectricalNetwork.allOnesMatrix (Fin 3)) i j) ∧
      (∀ (a₀ ω₀ t : ℝ) (i j : Fin 3), i ≠ j →
        asymptoticProbingResponse N₁ a₀ ω₀ i j t + 0 =
          asymptoticProbingResponse N₂ a₀ ω₀ i j t + (-1 / 18 : ℝ) * (a₀ * Real.sin (ω₀ * t))) := by
  intro G ω yStar f₁ f₂ hodd₁ hodd₂ hattr₁ hattr₂ N₁ N₂
  have hconnG : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable huv
  have hloc₁ : IsLocallyAttractive f₁ := isLocallyAttractive_kuramotoCoupling fun _ _ ↦ one_pos
  have hloc₂ : IsLocallyAttractive f₂ :=
    isLocallyAttractive_kuramotoCoupling fun _ _ ↦ by norm_num
  have heq₁ : IsEquilibrium G ω f₁ yStar := isEquilibrium_zero_of_odd G hodd₁
  have heq₂ : IsEquilibrium G ω f₂ yStar := isEquilibrium_zero_of_odd G hodd₂
  have hconn₁ : N₁.Connected := couplingNetwork_connected hconnG hodd₁ hattr₁
  have hconn₂ : N₂.Connected := couplingNetwork_connected hconnG hodd₂ hattr₂
  have hL₂_eq : N₂.laplacianMatrix = (2 : ℝ) • N₁.laplacianMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₁, N₂, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply,
        couplingNetwork_conductance, adjacencyWeight_apply, f₁, f₂, yStar, Fin.sum_univ_three,
        G] <;> norm_num
  have hL₁_sq : N₁.laplacianMatrix * N₁.laplacianMatrix = (3 : ℝ) • N₁.laplacianMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₁, Matrix.mul_apply, Fin.sum_univ_three,
        ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, couplingNetwork_conductance,
        adjacencyWeight_apply, f₁, yStar, G] <;> norm_num
  have hL₂_sq : N₂.laplacianMatrix * N₂.laplacianMatrix = (6 : ℝ) • N₂.laplacianMatrix := by
    rw [hL₂_eq, Matrix.smul_mul, Matrix.mul_smul, hL₁_sq, smul_smul, smul_smul, smul_smul]
    congr 1; norm_num
  have hpinv₁ : N₁.laplacianMatrix.pinv = (1 / 9 : ℝ) • N₁.laplacianMatrix := by
    simpa [show ((3 : ℝ) ^ 2)⁻¹ = (1 / 9 : ℝ) by norm_num] using
      pinv_eq_smul_of_sq_eq N₁.isHermitian_laplacianMatrix (by norm_num) hL₁_sq
  have hpinv₂ : N₂.laplacianMatrix.pinv = (1 / 36 : ℝ) • N₂.laplacianMatrix := by
    simpa [show ((6 : ℝ) ^ 2)⁻¹ = (1 / 36 : ℝ) by norm_num] using
      pinv_eq_smul_of_sq_eq N₂.isHermitian_laplacianMatrix (by norm_num) hL₂_sq
  have hne : N₁.laplacianMatrix ≠ N₂.laplacianMatrix := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 1
    simp [N₁, N₂, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply,
      couplingNetwork_conductance, adjacencyWeight_apply, f₁, f₂, yStar, G] at h00
  have hpinv_off : ∀ i j : Fin 3, i ≠ j →
      (N₁.laplacianMatrix.pinv + (0 : ℝ) • ElectricalNetwork.allOnesMatrix (Fin 3)) i j =
        (N₂.laplacianMatrix.pinv + (-1 / 18 : ℝ) •
          ElectricalNetwork.allOnesMatrix (Fin 3)) i j := by
    intro i j hij; rw [hpinv₁, hpinv₂, hL₂_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ElectricalNetwork.allOnesMatrix_apply, mul_one, add_zero]
    simp [N₁, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, hij,
      couplingNetwork_conductance, adjacencyWeight_apply, f₁, yStar, G]
    norm_num
  have hasymp_off : ∀ (a₀ ω₀ t : ℝ) (i j : Fin 3), i ≠ j →
      asymptoticProbingResponse N₁ a₀ ω₀ i j t + 0 =
        asymptoticProbingResponse N₂ a₀ ω₀ i j t + (-1 / 18 : ℝ) * (a₀ * Real.sin (ω₀ * t)) := by
    intro a₀ ω₀ t i j hij
    have hp := hpinv_off i j hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ElectricalNetwork.allOnesMatrix_apply, mul_one, add_zero] at hp
    simp only [asymptoticProbingResponse_apply]
    linarith [show N₁.laplacianMatrix.pinv i j * a₀ * Real.sin (ω₀ * t) =
      (N₂.laplacianMatrix.pinv i j + -1 / 18) * (a₀ * Real.sin (ω₀ * t)) by rw [← hp]; ring]
  exact ⟨hconnG, hodd₁, hloc₁, heq₁, hattr₁, hconn₁, hodd₂, hloc₂, heq₂, hattr₂, hconn₂,
    hne, hpinv_off, hasymp_off⟩

/-- Direct inverse inference for positive-definite couplings (`λ₁ > 0`, no zero mode):
`probingResponse hL.isHermitian a₀ ω₀ i t j / (a₀ * sin (ω₀ * t))` directly approximates `L⁻¹ i j`
with error bounded by `probingPinvErrorBound hL.isHermitian.minEigenvalue ω₀ t`, without
subtracting a consensus term or projecting off the all-ones mode. -/
theorem posDef_direct_inverse_inference {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL : L.PosDef) {a₀ ω₀ t : ℝ} (ha₀ : a₀ ≠ 0) (hω₀ : 0 < ω₀) (ht : 0 ≤ t)
    (hsin : Real.sin (ω₀ * t) ≠ 0) (i j : V) :
    |probingResponse hL.isHermitian a₀ ω₀ i t j / (a₀ * Real.sin (ω₀ * t)) - L⁻¹ i j| ≤
      probingPinvErrorBound hL.isHermitian.minEigenvalue ω₀ t := by
  let hH := hL.isHermitian
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  have hinv_eq : L⁻¹ i j = ∑ k : V, (hH.eigenvalues k)⁻¹ * U i k * U j k := by
    rw [← Matrix.IsUnit.pinv_eq_inv hL.isUnit, pinv_apply_eq_sum_eigenvalues hH i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [(hL.eigenvalues_pos k).ne', ↓reduceIte]
    rfl
  have hdiff_num :
      probingResponse hH a₀ ω₀ i t j - L⁻¹ i j * (a₀ * Real.sin (ω₀ * t)) =
        ∑ k : V, U i k * U j k * a₀ *
          (probingModeKernel (hH.eigenvalues k) ω₀ t -
            (hH.eigenvalues k)⁻¹ * Real.sin (ω₀ * t)) := by
    rw [probingResponse_apply, hinv_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let B : ℝ :=
    ω₀ ^ 2 / (hH.minEigenvalue * (hH.minEigenvalue ^ 2 + ω₀ ^ 2)) +
      ω₀ * (Real.exp (-hH.minEigenvalue * t) + 1) / (hH.minEigenvalue ^ 2 + ω₀ ^ 2)
  have hmin_pos : 0 < hH.minEigenvalue := hL.minEigenvalue_pos
  have hnum_abs :
      |probingResponse hH a₀ ω₀ i t j - L⁻¹ i j * (a₀ * Real.sin (ω₀ * t))| ≤ |a₀| * B := by
    rw [hdiff_num]
    calc |∑ k : V, U i k * U j k * a₀ *
            (probingModeKernel (hH.eigenvalues k) ω₀ t -
              (hH.eigenvalues k)⁻¹ * Real.sin (ω₀ * t))|
        ≤ ∑ k : V, |U i k * U j k * a₀ *
            (probingModeKernel (hH.eigenvalues k) ω₀ t -
              (hH.eigenvalues k)⁻¹ * Real.sin (ω₀ * t))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : V, |U i k * U j k| * (|a₀| * B) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk_le := abs_probingModeKernel_sub_inv_le hmin_pos
            (hH.minEigenvalue_le_eigenvalues k) hω₀.le ht
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk_le (abs_nonneg a₀)) (abs_nonneg _)
      _ = (∑ k : V, |U i k * U j k|) * (|a₀| * B) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (|a₀| * B) :=
          mul_le_mul_of_nonneg_right (sum_abs_eigenvectorUnitary_mul_le_one hH i j)
            (by positivity)
      _ = |a₀| * B := one_mul _
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀
  have hsin_pos : 0 < |Real.sin (ω₀ * t)| := abs_pos.mpr hsin
  have hden : a₀ * Real.sin (ω₀ * t) ≠ 0 := mul_ne_zero ha₀ hsin
  rw [show probingResponse hH a₀ ω₀ i t j / (a₀ * Real.sin (ω₀ * t)) - L⁻¹ i j =
      (probingResponse hH a₀ ω₀ i t j - L⁻¹ i j * (a₀ * Real.sin (ω₀ * t))) /
        (a₀ * Real.sin (ω₀ * t)) by field_simp [hden], abs_div, abs_mul]
  calc |probingResponse hH a₀ ω₀ i t j - L⁻¹ i j * (a₀ * Real.sin (ω₀ * t))| /
        (|a₀| * |Real.sin (ω₀ * t)|)
      ≤ (|a₀| * B) / (|a₀| * |Real.sin (ω₀ * t)|) :=
        div_le_div_of_nonneg_right hnum_abs (mul_nonneg ha₀_pos.le hsin_pos.le)
    _ = probingPinvErrorBound hH.minEigenvalue ω₀ t := by
        rw [probingPinvErrorBound_apply]; dsimp only [B]; field_simp [ha₀_pos.ne']

end OffDiagAndNonDiffusive

/-! ### 4. End-to-End Concrete Kuramoto Witness (`k3UnequalWeight`) -/

section ConcreteKuramotoWitness

/-- Connected unequal-weight `K₃` Kuramoto resistor network around equilibrium `y^* = 0`. -/
noncomputable def k3UnequalNetwork : ElectricalNetwork.ResistorNetwork (Fin 3) :=
  couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
    isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt

theorem k3UnequalNetwork_def :
    k3UnequalNetwork =
      couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
        isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt := by rfl

/-- `k3UnequalNetwork` is connected. -/
theorem k3UnequalNetwork_connected : k3UnequalNetwork.Connected :=
  k3Unequal_kuramoto_witness.2.2.2.2.1

/-- The support graph of `k3UnequalNetwork` is the complete graph `⊤` on `Fin 3`. -/
theorem k3UnequalNetwork_supportGraph : k3UnequalNetwork.supportGraph = ⊤ :=
  couplingNetwork_supportGraph_eq isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal

private lemma k3UnequalNetwork_conductance_vals :
    k3UnequalNetwork.conductance 0 1 = 1 ∧ k3UnequalNetwork.conductance 0 2 = 2 ∧
      k3UnequalNetwork.conductance 1 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [k3UnequalNetwork_def, couplingNetwork_conductance, adjacencyWeight_apply,
      k3UnequalWeight_apply]

private lemma k3UnequalNetwork_dotProduct_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ k3UnequalNetwork.laplacianMatrix *ᵥ x =
      (x 0 - x 1) ^ 2 + 2 * (x 0 - x 2) ^ 2 + 3 * (x 1 - x 2) ^ 2 := by
  have hc := k3UnequalNetwork_conductance_vals
  rw [k3UnequalNetwork.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, k3UnequalNetwork.conductance_self, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero,
    k3UnequalNetwork.conductance_symm 1 0, k3UnequalNetwork.conductance_symm 2 0,
    k3UnequalNetwork.conductance_symm 2 1, hc.1, hc.2.1, hc.2.2]
  ring

/-- Quadratic-form lower bound `3 (x ⬝ᵥ x) ≤ xᵀ L x` on the disagreement subspace `∑ x = 0` for
`k3UnequalNetwork`. -/
theorem k3UnequalNetwork_dotProduct_ge_of_sum_eq_zero {x : Fin 3 → ℝ} (hx : ∑ i : Fin 3, x i = 0) :
    3 * (x ⬝ᵥ x) ≤ x ⬝ᵥ k3UnequalNetwork.laplacianMatrix *ᵥ x := by
  rw [k3UnequalNetwork_dotProduct_eq]
  simp only [dotProduct, Fin.sum_univ_three] at hx ⊢
  have hx2 : x 2 = -x 0 - x 1 := by linarith
  rw [hx2]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

/-- Global quadratic-form upper bound `xᵀ L x ≤ 9 (x ⬝ᵥ x)` for `k3UnequalNetwork`. -/
theorem k3UnequalNetwork_dotProduct_le (x : Fin 3 → ℝ) :
    x ⬝ᵥ k3UnequalNetwork.laplacianMatrix *ᵥ x ≤ 9 * (x ⬝ᵥ x) := by
  rw [k3UnequalNetwork_dotProduct_eq]
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (2 * x 0 + x 2), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
    sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete spectral-gap lower bound `3 ≤ spectralGap k3UnequalNetwork (by decide)`. -/
theorem k3UnequalNetwork_spectralGap_ge_three :
    3 ≤ spectralGap k3UnequalNetwork (by decide) := by
  let hL := k3UnequalNetwork.isHermitian_laplacianMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let m : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  let v : Fin 3 → ℝ := ⇑(hL.eigenvectorBasis (e m))
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hL.eigenvectorBasis (e m)‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 (e m), one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simpa only [dotProduct, sq, v] using h1
  have hv_eig : k3UnequalNetwork.laplacianMatrix *ᵥ v =
      (spectralGap k3UnequalNetwork (by decide)) • v := by
    have heig := hL.mulVec_eigenvectorBasis (e m)
    have hval : hL.eigenvalues (e m) = spectralGap k3UnequalNetwork (by decide) := by
      rw [spectralGap_def,
        Matrix.secondSmallestEigenvalue_def]
      dsimp only [e, m]
      simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact congrArg hL.eigenvalues₀ (Fin.ext (by simp))
    rwa [hval] at heig
  have hgap_ne : spectralGap k3UnequalNetwork (by decide) ≠ 0 :=
    (spectralGap_pos k3UnequalNetwork_connected (by decide)).ne'
  have hv_sum : ∑ i : Fin 3, v i = 0 := by
    have hmul : spectralGap k3UnequalNetwork (by decide) * ∑ i : Fin 3, v i = 0 := by
      calc spectralGap k3UnequalNetwork (by decide) * ∑ i : Fin 3, v i
          = ∑ i : Fin 3, (spectralGap k3UnequalNetwork (by decide) • v) i := by
            rw [Finset.mul_sum]; rfl
        _ = ∑ i : Fin 3, (k3UnequalNetwork.laplacianMatrix *ᵥ v) i := by rw [hv_eig]
        _ = 0 := k3UnequalNetwork.sum_laplacianMatrix_mulVec_eq_zero v
    exact (mul_eq_zero.mp hmul).resolve_left hgap_ne
  have hge := k3UnequalNetwork_dotProduct_ge_of_sum_eq_zero hv_sum
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hge
  linarith

/-- Concrete lower bound `1 / 9 ≤ λ_min(L⁺ + 3⁻¹ • J)` for `k3UnequalNetwork`. -/
theorem k3UnequalNetwork_minEigenvalue_pinv_add_consensus_ge :
    (1 / 9 : ℝ) ≤
      (posDef_pinv_add_consensus_of_connected
        k3UnequalNetwork_connected).isHermitian.minEigenvalue := by
  have hA₀ := posDef_pinv_add_consensus_of_connected k3UnequalNetwork_connected
  let hS := hA₀.inv.isHermitian
  have hmax_pos : 0 < hS.maxEigenvalue :=
    hA₀.inv.minEigenvalue_pos.trans_le hS.minEigenvalue_le_maxEigenvalue
  have hmax_le : hS.maxEigenvalue ≤ 9 := by
    obtain ⟨i₀, hi₀⟩ := hS.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : Fin 3 → ℝ := ⇑(hS.eigenvectorBasis i₀)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hS.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hS.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      simpa only [dotProduct, sq, v] using h1
    have hquad_eig :
        v ⬝ᵥ (k3UnequalNetwork.laplacianMatrix +
          (3 : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 3)) *ᵥ v = hS.maxEigenvalue := by
      have heig : (k3UnequalNetwork.laplacianMatrix.pinv +
          (Fintype.card (Fin 3) : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 3))⁻¹ *ᵥ v =
          hS.maxEigenvalue • v := by
        simpa only [hi₀] using hS.mulVec_eigenvectorBasis i₀
      have hquad : v ⬝ᵥ (k3UnequalNetwork.laplacianMatrix.pinv +
          (Fintype.card (Fin 3) : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 3))⁻¹ *ᵥ v =
          hS.maxEigenvalue := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      have hinv := inv_pinv_add_consensus_of_connected k3UnequalNetwork_connected
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hinv hquad
      rwa [← hinv]
    have hquad_le :
        v ⬝ᵥ (k3UnequalNetwork.laplacianMatrix +
          (3 : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 3)) *ᵥ v ≤ 9 * (v ⬝ᵥ v) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ElectricalNetwork.dotProduct_allOnesMatrix_mulVec, k3UnequalNetwork_dotProduct_eq]
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (2 * (v 0 + v 1) + (v 0 + 2 * v 1)),
        sq_nonneg (v 0 + v 2), sq_nonneg (2 * v 1 + 4 / 3 * v 2), sq_nonneg (v 0),
        sq_nonneg (v 2)]
    rw [hquad_eig, hv_norm, mul_one] at hquad_le
    exact hquad_le
  have hinv_eq : hS.maxEigenvalue = hA₀.isHermitian.minEigenvalue⁻¹ := hA₀.maxEigenvalue_inv
  have hle_inv : (9 : ℝ)⁻¹ ≤ hS.maxEigenvalue⁻¹ := inv_anti₀ hmax_pos hmax_le
  rw [hinv_eq, inv_inv] at hle_inv
  simpa only [one_div] using hle_inv

/-- Full end-to-end network inference instantiation on `k3UnequalNetwork` at probing frequency
`ω₀ = 1 / 1000` and phase-locked time `t = π / (2 ω₀)` for any nonzero amplitude `a₀` and
arbitrary constant shift `c`: `inferredLaplacian` stays within `81 / 500 < 1 / 2` of
`k3UnequalNetwork.laplacianMatrix` in `ℓ²` operator norm, and thresholding at `1 / 2` recovers
`⊤ : SimpleGraph (Fin 3)` identically. -/
theorem k3UnequalNetwork_inferredLaplacian_recovery {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (c : ℝ) :
    let ω₀ : ℝ := 1 / 1000
    let t : ℝ := Real.pi / (2 * ω₀)
    let Lhat := inferredLaplacian
      (fun i j ↦ probingResponse k3UnequalNetwork.isHermitian_laplacianMatrix a₀ ω₀ i t j + c)
      a₀ (Fintype.card (Fin 3)) ω₀ t
    ‖Lhat - k3UnequalNetwork.laplacianMatrix‖ ≤ 81 / 500 ∧
      (∀ i j : Fin 3, i ≠ j → ((⊤ : SimpleGraph (Fin 3)).Adj i j ↔ 1 / 2 < -(Lhat i j))) := by
  intro ω₀ t Lhat
  have hω₀ : 0 < ω₀ := by norm_num [ω₀]
  have ht : 0 ≤ t := by positivity
  have hsin1 : Real.sin (ω₀ * t) = 1 := by
    rw [show ω₀ * t = Real.pi / 2 by dsimp only [t, ω₀]; ring, Real.sin_pi_div_two]
  have hsin : Real.sin (ω₀ * t) ≠ 0 := by rw [hsin1]; exact one_ne_zero
  have hgap3 : 3 ≤ spectralGap k3UnequalNetwork (by decide) :=
    k3UnequalNetwork_spectralGap_ge_three
  have hmin9 : (1 / 9 : ℝ) ≤
      (posDef_pinv_add_consensus_of_connected
        k3UnequalNetwork_connected).isHermitian.minEigenvalue :=
    k3UnequalNetwork_minEigenvalue_pinv_add_consensus_ge
  have herr_bnd : probingPinvErrorBound (spectralGap k3UnequalNetwork (by decide)) ω₀ t ≤
      1 / 3000 := by
    have h1 : ω₀ ^ 2 / (spectralGap k3UnequalNetwork (by decide) *
        ((spectralGap k3UnequalNetwork (by decide)) ^ 2 + ω₀ ^ 2)) ≤ ω₀ ^ 2 / 3 ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg ω₀) (by norm_num) (by nlinarith [sq_nonneg ω₀])
    have hexp : Real.exp (-(spectralGap k3UnequalNetwork (by decide)) * t) + 1 ≤ 2 := by
      have hle1 : Real.exp (-(spectralGap k3UnequalNetwork (by decide)) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have h2 : ω₀ * (Real.exp (-(spectralGap k3UnequalNetwork (by decide)) * t) + 1) /
        ((spectralGap k3UnequalNetwork (by decide)) ^ 2 + ω₀ ^ 2) ≤ 2 * ω₀ / 3 ^ 2 :=
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith [sq_nonneg ω₀]))
    rw [probingPinvErrorBound_apply, hsin1, abs_one, div_one]
    exact (add_le_add h1 h2).trans (by norm_num [ω₀])
  have hcard_err :
      (Fintype.card (Fin 3) : ℝ) *
        probingPinvErrorBound (spectralGap k3UnequalNetwork (by decide)) ω₀ t ≤ 1 / 1000 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  have hsmall :
      (Fintype.card (Fin 3) : ℝ) *
          probingPinvErrorBound (spectralGap k3UnequalNetwork (by decide)) ω₀ t ≤
        (1 / 2 : ℝ) * (posDef_pinv_add_consensus_of_connected
          k3UnequalNetwork_connected).isHermitian.minEigenvalue :=
    hcard_err.trans (by linarith)
  have hden_ge : (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ 2 ≤
      (1 - (1 / 2 : ℝ)) * (posDef_pinv_add_consensus_of_connected
        k3UnequalNetwork_connected).isHermitian.minEigenvalue ^ 2 := by nlinarith
  have hratio_le :
      ((Fintype.card (Fin 3) : ℝ) *
          probingPinvErrorBound (spectralGap k3UnequalNetwork (by decide)) ω₀ t) /
        ((1 - (1 / 2 : ℝ)) * (posDef_pinv_add_consensus_of_connected
          k3UnequalNetwork_connected).isHermitian.minEigenvalue ^ 2) ≤ 81 / 500 := by
    calc _ ≤ (1 / 1000 : ℝ) / ((1 - (1 / 2 : ℝ)) *
          (posDef_pinv_add_consensus_of_connected
            k3UnequalNetwork_connected).isHermitian.minEigenvalue ^ 2) :=
          div_le_div_of_nonneg_right hcard_err (by positivity)
      _ ≤ (1 / 1000 : ℝ) / ((1 / 2 : ℝ) * (1 / 9 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
      _ = 81 / 500 := by norm_num
  have hnorm := inferredLaplacian_l2_opNorm_sub_le k3UnequalNetwork_connected (by decide)
    ha₀ hω₀ ht hsin c (b := 1 / 2) (by norm_num) hsmall
  have hmin_cond : ∀ i j : Fin 3, k3UnequalNetwork.supportGraph.Adj i j →
      (1 : ℝ) ≤ k3UnequalNetwork.conductance i j := by
    intro i j hij
    rw [k3UnequalNetwork_supportGraph, SimpleGraph.top_adj] at hij
    fin_cases i <;> fin_cases j <;> simp_all [k3UnequalNetwork_def, couplingNetwork_conductance,
      adjacencyWeight_apply, k3UnequalWeight_apply]
  have hrec := fun {i j : Fin 3} (hij : i ≠ j) ↦
    inferredLaplacian_supportGraph_recovery k3UnequalNetwork_connected (by decide) ha₀ hω₀ ht
      hsin c (b := 1 / 2) (δ_min := 1) (by norm_num) hsmall hmin_cond
      (hratio_le.trans_lt (by norm_num)) hij
  refine ⟨hnorm.trans hratio_le, fun i j hij ↦ ?_⟩
  simpa only [k3UnequalNetwork_supportGraph, one_div] using hrec hij

end ConcreteKuramotoWitness

end Papers.arxiv_2002_00490

end
