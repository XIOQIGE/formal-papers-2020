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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Truncated von Neumann Entropy, Free Energy, and Truncation Error Bound

This module formalizes the $K$-truncated von Neumann entropy $S_K(\rho)$, the Helmholtz free
energy $\mathcal{F}(\rho)$, the $K$-truncated free energy $\mathcal{F}_K(\rho)$, the exact
relative-entropy identity for the Gibbs state, the spectral representation of $S_K(\rho)$,
nonnegativity of the truncation gap $S(\rho) - S_K(\rho)$, and the rank-dependent truncation error
bound (all proved under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2005_08797.truncCoeff`: Taylor-series trace coefficients $C_j$ for $S_K(\rho)$.
- `Papers.arxiv_2005_08797.truncatedEntropy`: $K$-truncated entropy $S_K(\rho)$.
- `Papers.arxiv_2005_08797.truncatedEntropy_eq_sum_truncCoeff`,
  `Papers.arxiv_2005_08797.truncatedEntropy_two_eq`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.truncatedEntropy_two_eq`.
- `Papers.arxiv_2005_08797.freeEnergy`, `Papers.arxiv_2005_08797.truncatedFreeEnergy`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_two_eq`,
  `Papers.arxiv_2005_08797.freeEnergy_eq_gibbsFreeEnergy_add_relativeEntropy`.
- `Papers.arxiv_2005_08797.IsHermitian.truncatedEntropy_eq_sum_eigenvalues`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_nonneg`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.rank_eq_card_eigenvalues_ne_zero`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le`.
- `Papers.arxiv_2005_08797.exists_delta_of_truncOrder_two`,
  `Papers.arxiv_2005_08797.exists_delta_of_truncOrder_ten`,
  `Papers.arxiv_2005_08797.exists_densityMatrix_strict_truncationError`,
  `Papers.arxiv_2005_08797.exists_pure_densityMatrix_zero_truncationError`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`):
- Eq. `\eqref{EQ:13}` (lines 230–233): `truncCoeff`, `truncCoeff_eq_sum`.
- Eq. `\eqref{EQ:12}` (line 226): `truncatedEntropy`, `truncatedEntropy_eq_sum_truncCoeff`.
- Eq. `\eqref{eq:free_energy}` (line 144), Eq. `\eqref{EQ:40}` (line 221):
  `freeEnergy`, `truncatedFreeEnergy`.
- Line 279 (`F(rho) = F(rho_G) + beta^{-1} S(rho || rho_G)`):
  `relativeEntropy_gibbsDensity_eq_freeEnergy_sub`,
  `freeEnergy_eq_gibbsFreeEnergy_add_relativeEntropy`.
- Eq. `\eqref{EQ:35}` (line 325): `truncatedFreeEnergy_two_eq`.
- Appendix B.1 Eq. `\eqref{eq:proof:entropy}` (lines 1529–1536):
  `IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_nonneg`,
  `IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg`,
  `exists_pure_densityMatrix_zero_truncationError`.
- Lemma `\ref{PR:3}` (lines 300–308, proof lines 1563–1615):
  `IsHermitian.truncatedEntropy_eq_sum_eigenvalues`,
  `IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_nonneg`,
  `IsDensityMatrix.rank_eq_card_eigenvalues_ne_zero`,
  `IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le`.

## Formalization Notes

1. In Appendix B.1 Eq. `\eqref{eq:proof:entropy}` (lines 1529–1536), the truncation gap on an
   arbitrary density operator satisfies `0 ≤ S(ρ) - S_K(ρ)` and `0 ≤ F_K(ρ) - F(ρ)` rather than
   strict positivity `> 0`: on any pure density state
   (`exists_pure_densityMatrix_zero_truncationError`), `S(ρ) = S_K(ρ) = 0` and
   `F_K(ρ) - F(ρ) = 0` (leaving Lemma 2's non-strict inequality `F(ρ_G) ≤ F_K(θ_0)` unchanged;
   see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Filter Matrix Topology

/-! ### Section 1: Coefficients and K-Truncated Entropy -/

section TruncatedEntropyDef

/-- Coefficients in the polynomial-in-traces expansion of the truncated von Neumann entropy. -/
def truncCoeff (K j : ℕ) : ℝ :=
  if j = 0 then ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k
  else if j < K then ∑ k ∈ Finset.Icc j K, (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / k
  else if 1 ≤ K ∧ j = K then (-1 : ℝ) ^ K / K
  else 0

theorem truncCoeff_def :
    truncCoeff = fun K j : ℕ ↦
      if j = 0 then ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k
      else if j < K then ∑ k ∈ Finset.Icc j K, (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / k
      else if 1 ≤ K ∧ j = K then (-1 : ℝ) ^ K / K
      else 0 := by rfl

theorem truncCoeff_apply (K j : ℕ) :
    truncCoeff K j =
      if j = 0 then ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k
      else if j < K then ∑ k ∈ Finset.Icc j K, (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / k
      else if 1 ≤ K ∧ j = K then (-1 : ℝ) ^ K / K
      else 0 := by rfl

@[simp, grind =] theorem truncCoeff_zero_left (j : ℕ) : truncCoeff 0 j = 0 := by
  rw [truncCoeff_apply]
  split_ifs
  · simp
  · omega
  · omega
  · rfl

@[simp, grind =] theorem truncCoeff_of_lt {K j : ℕ} (h : K < j) : truncCoeff K j = 0 := by
  rw [truncCoeff_apply]
  split_ifs <;> first | rfl | omega

theorem truncCoeff_zero_right (K : ℕ) :
    truncCoeff K 0 = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
  rw [truncCoeff_apply]
  split_ifs <;> first | rfl | contradiction

theorem truncCoeff_of_pos_of_lt {K j : ℕ} (hj₀ : 0 < j) (hjK : j < K) :
    truncCoeff K j = ∑ k ∈ Finset.Icc j K, (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / k := by
  rw [truncCoeff_apply]
  split_ifs <;> first | rfl | omega

theorem truncCoeff_self {K : ℕ} (hK : 1 ≤ K) : truncCoeff K K = (-1 : ℝ) ^ K / K := by
  rw [truncCoeff_apply]
  split_ifs <;> first | rfl | omega

/-- Unified binomial-sum formula for `truncCoeff K j` when `1 ≤ K` and `j ≤ K`. -/
theorem truncCoeff_eq_sum {K j : ℕ} (hK : 1 ≤ K) (hj : j ≤ K) :
    truncCoeff K j =
      ∑ k ∈ Finset.Icc (max 1 j) K, (Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / k := by
  rcases eq_or_ne j 0 with rfl | hj₀
  · rw [truncCoeff_zero_right, max_eq_left (by decide : (0 : ℕ) ≤ 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · rw [max_eq_right (Nat.pos_of_ne_zero hj₀)]
    rcases lt_or_eq_of_le hj with hjK | rfl
    · exact truncCoeff_of_pos_of_lt (Nat.pos_of_ne_zero hj₀) hjK
    · rw [truncCoeff_self hK, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self]
      simp

theorem truncCoeff_two_zero : truncCoeff 2 0 = 3 / 2 := by
  rw [truncCoeff_zero_right]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num

theorem truncCoeff_two_one : truncCoeff 2 1 = -2 := by
  rw [truncCoeff_of_pos_of_lt (by decide) (by decide)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num

theorem truncCoeff_two_two : truncCoeff 2 2 = 1 / 2 := by
  rw [truncCoeff_self (by decide)]
  norm_num

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The truncated von Neumann entropy obtained by truncating the Taylor series of
`-Tr (ρ log (1 - (1 - ρ)))` at order `K`. -/
def truncatedEntropy (K : ℕ) (ρ : Matrix m m 𝕜) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((ρ - 1) ^ k * ρ).trace)

theorem truncatedEntropy_def :
    truncatedEntropy (𝕜 := 𝕜) (m := m) =
      fun (K : ℕ) (ρ : Matrix m m 𝕜) ↦
        ∑ k ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((ρ - 1) ^ k * ρ).trace) :=
  by rfl

theorem truncatedEntropy_apply (K : ℕ) (ρ : Matrix m m 𝕜) :
    truncatedEntropy K ρ =
      ∑ k ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((ρ - 1) ^ k * ρ).trace) :=
  by rfl

@[simp, grind =] theorem truncatedEntropy_zero (ρ : Matrix m m 𝕜) :
    truncatedEntropy 0 ρ = 0 := by
  rw [truncatedEntropy_apply]
  simp

@[simp, grind =] theorem truncatedEntropy_zero_matrix (K : ℕ) :
    truncatedEntropy K (0 : Matrix m m 𝕜) = 0 := by
  rw [truncatedEntropy_apply]
  simp

@[simp, grind =] theorem truncatedEntropy_one (K : ℕ) :
    truncatedEntropy K (1 : Matrix m m 𝕜) = 0 := by
  rw [truncatedEntropy_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [zero_pow hk0]

/-- Expansion of the truncated von Neumann entropy as a linear combination of trace moments
`RCLike.re (ρ ^ (j + 1)).trace` with coefficients `truncCoeff K j`. -/
theorem truncatedEntropy_eq_sum_truncCoeff (K : ℕ) (ρ : Matrix m m 𝕜) :
    truncatedEntropy K ρ =
      ∑ j ∈ Finset.range (K + 1), truncCoeff K j * RCLike.re ((ρ ^ (j + 1)).trace) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  rw [truncatedEntropy_apply]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((ρ - 1) ^ k * ρ).trace) =
        ∑ j ∈ Finset.range (K + 1),
          ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / (k : ℝ)) * RCLike.re ((ρ ^ (j + 1)).trace) := by
    intro k hk
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hcomm : Commute ρ (-1 : Matrix m m 𝕜) := (Commute.one_right ρ).neg_right
    have hpow : (ρ - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) • ρ ^ j := by
      rw [sub_eq_add_neg, hcomm.add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : (-1 : Matrix m m 𝕜) = algebraMap ℝ (Matrix m m 𝕜) (-1) := by simp
      have hch : (Nat.choose k j : Matrix m m 𝕜) =
          algebraMap ℝ (Matrix m m 𝕜) (Nat.choose k j) := by simp
      rw [hneg, ← map_pow, hch, mul_assoc, ← map_mul, ← Algebra.commutes, ← Algebra.smul_def,
        mul_comm ((-1 : ℝ) ^ _)]
    have hmul : (ρ - 1) ^ k * ρ = ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) • ρ ^ (j + 1) := by
      rw [hpow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, ← pow_succ]
    have htr : RCLike.re (((ρ - 1) ^ k * ρ).trace) = ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) * RCLike.re ((ρ ^ (j + 1)).trace) := by
      rw [hmul, trace_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    rw [htr, Finset.mul_sum]
    have hsub : ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ k / (k : ℝ)) *
          (((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) * RCLike.re ((ρ ^ (j + 1)).trace)) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ j / (k : ℝ)) * RCLike.re ((ρ ^ (j + 1)).trace) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ j := by
        calc
          (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j)
              = (-1 : ℝ) ^ ((k - j) + j) * (-1 : ℝ) ^ (k - j) := by
                rw [Nat.sub_add_cancel hjk]
          _ = ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - j)) * (-1 : ℝ) ^ j := by
                rw [pow_add]; ring
          _ = ((-1 : ℝ) * (-1 : ℝ)) ^ (k - j) * (-1 : ℝ) ^ j := by rw [mul_pow]
          _ = (-1 : ℝ) ^ j := by norm_num
      have hl : ((-1 : ℝ) ^ k / (k : ℝ)) *
          (((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) * RCLike.re ((ρ ^ (j + 1)).trace)) =
          ((Nat.choose k j : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j)) / (k : ℝ)) *
            RCLike.re ((ρ ^ (j + 1)).trace) := by ring
      rw [hl, hsign]
    rw [hsub]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk_le)) fun j hj₁ hj₂ ↦ ?_
    have hkj : k < j := by simp only [Finset.mem_range] at hj₁ hj₂; omega
    simp [Nat.choose_eq_zero_of_lt hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_mul, truncCoeff_eq_sum hK hjK]
  congr 1
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (le_max_left 1 j) le_rfl) fun k hk₁ hk₂ ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk₁ hk₂
  have hlt : k < max 1 j := by
    by_contra h
    exact absurd (hk₂ (not_lt.mp h)) (not_lt.mpr hk₁.2)
  have hkj : k < j := by have : 1 ≤ k := hk₁.1; omega
  simp [Nat.choose_eq_zero_of_lt hkj]

/-- Explicit second-order (`K = 2`) formula for the truncated entropy of an arbitrary matrix. -/
theorem truncatedEntropy_two_eq (ρ : Matrix m m 𝕜) :
    truncatedEntropy 2 ρ =
      (3 / 2 : ℝ) * RCLike.re ρ.trace - 2 * RCLike.re (ρ ^ 2).trace +
        (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace := by
  rw [truncatedEntropy_eq_sum_truncCoeff, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [truncCoeff_two_zero, truncCoeff_two_one, truncCoeff_two_two]
  simp only [zero_add, pow_one]
  ring

/-- Explicit second-order (`K = 2`) formula for the truncated entropy of a density matrix. -/
theorem IsDensityMatrix.truncatedEntropy_two_eq {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    truncatedEntropy 2 ρ =
      3 / 2 - 2 * RCLike.re (ρ ^ 2).trace + (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace := by
  rw [_root_.Papers.arxiv_2005_08797.truncatedEntropy_two_eq, hρ.re_trace, mul_one]

end TruncatedEntropyDef

/-! ### Section 2: Free Energy and K-Truncated Free Energy -/

section FreeEnergy

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The Helmholtz free energy `F(H, β, ρ) = Re Tr(H * ρ) - β⁻¹ * S(ρ)` of a state `ρ` at
inverse temperature `β` for Hamiltonian `H`. -/
def freeEnergy (H : Matrix m m 𝕜) (β : ℝ) (ρ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (H * ρ).trace - β⁻¹ * ρ.vonNeumannEntropy

theorem freeEnergy_def :
    freeEnergy (𝕜 := 𝕜) (m := m) =
      fun H β ρ ↦ RCLike.re (H * ρ).trace - β⁻¹ * ρ.vonNeumannEntropy := by rfl

@[simp, grind =] theorem freeEnergy_apply (H : Matrix m m 𝕜) (β : ℝ) (ρ : Matrix m m 𝕜) :
    freeEnergy H β ρ = RCLike.re (H * ρ).trace - β⁻¹ * ρ.vonNeumannEntropy := by rfl

/-- The `K`-truncated free energy `F_K(H, β, ρ) = Re Tr(H * ρ) - β⁻¹ * S_K(ρ)`. -/
def truncatedFreeEnergy (K : ℕ) (H : Matrix m m 𝕜) (β : ℝ) (ρ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (H * ρ).trace - β⁻¹ * truncatedEntropy K ρ

theorem truncatedFreeEnergy_def :
    truncatedFreeEnergy (𝕜 := 𝕜) (m := m) =
      fun K H β ρ ↦ RCLike.re (H * ρ).trace - β⁻¹ * truncatedEntropy K ρ := by rfl

@[simp, grind =] theorem truncatedFreeEnergy_apply (K : ℕ) (H : Matrix m m 𝕜) (β : ℝ)
    (ρ : Matrix m m 𝕜) :
    truncatedFreeEnergy K H β ρ = RCLike.re (H * ρ).trace - β⁻¹ * truncatedEntropy K ρ := by rfl

/-- Explicit `K = 2` truncated free energy formula for a density matrix `ρ`. -/
theorem truncatedFreeEnergy_two_eq (H : Matrix m m 𝕜) (β : ℝ) {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    truncatedFreeEnergy 2 H β ρ =
      RCLike.re (H * ρ).trace +
        β⁻¹ * (2 * RCLike.re (ρ ^ 2).trace - (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace - 3 / 2) := by
  rw [truncatedFreeEnergy_apply, IsDensityMatrix.truncatedEntropy_two_eq hρ]
  ring

/-- The Helmholtz free energy evaluated at the Gibbs state `gibbsDensity H β⁻¹` equals
`gibbsFreeEnergy H β⁻¹`. -/
theorem freeEnergy_gibbsDensity_eq [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    freeEnergy H β (gibbsDensity H β⁻¹) = gibbsFreeEnergy H β⁻¹ := by
  rw [freeEnergy_apply]
  exact hH.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy (inv_pos.mpr hβ)

/-- Exact relative-entropy expression in terms of free energy difference:
`S(ρ ‖ ρ_G) = β * (F(H, β, ρ) - F(H, β, ρ_G))`. -/
theorem relativeEntropy_gibbsDensity_eq_freeEnergy_sub {H ρ : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (hρ : ρ.IsDensityMatrix) :
    relativeEntropy ρ (gibbsDensity H β⁻¹) =
      ((β * (freeEnergy H β ρ - freeEnergy H β (gibbsDensity H β⁻¹)) : ℝ) : EReal) := by
  have : Nonempty m := hρ.nonempty
  rw [hH.relativeEntropy_gibbsDensity (inv_pos.mpr hβ) hρ, inv_inv,
    freeEnergy_gibbsDensity_eq hH hβ, freeEnergy_apply]

/-- Free-energy decomposition via Umegaki relative entropy to the Gibbs state:
`F(H, β, ρ) = F(H, β, ρ_G) + β⁻¹ * S(ρ ‖ ρ_G)`. -/
theorem freeEnergy_eq_gibbsFreeEnergy_add_relativeEntropy {H ρ : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (hρ : ρ.IsDensityMatrix) :
    freeEnergy H β ρ =
      freeEnergy H β (gibbsDensity H β⁻¹) +
        β⁻¹ * (relativeEntropy ρ (gibbsDensity H β⁻¹)).toReal := by
  rw [relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ hρ, EReal.toReal_coe]
  field_simp [hβ.ne']
  ring

/-- Variational characterization of the Gibbs state in terms of `freeEnergy`. -/
theorem freeEnergy_gibbsDensity_le {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) (hρ : ρ.IsDensityMatrix) :
    freeEnergy H β (gibbsDensity H β⁻¹) ≤ freeEnergy H β ρ := by
  have : Nonempty m := hρ.nonempty
  rw [freeEnergy_gibbsDensity_eq hH hβ, freeEnergy_apply]
  exact hH.gibbsFreeEnergy_le (inv_pos.mpr hβ) hρ

end FreeEnergy

/-! ### Section 3: Spectral Representation and Truncation Error Bound -/

section SpectralAndErrorBound

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Spectral representation of the `K`-truncated von Neumann entropy of a Hermitian matrix. -/
theorem IsHermitian.truncatedEntropy_eq_sum_eigenvalues {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (K : ℕ) :
    truncatedEntropy K ρ =
      ∑ i, hρ.eigenvalues i * ∑ k ∈ Finset.Icc 1 K, (1 - hρ.eigenvalues i) ^ k / k := by
  rw [truncatedEntropy_apply]
  have hU : (hρ.eigenvectorUnitary : Matrix m m 𝕜)ᴴ *
      (hρ.eigenvectorUnitary : Matrix m m 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hρ.eigenvectorUnitary.2
  let D : Matrix m m 𝕜 := diagonal (RCLike.ofReal ∘ hρ.eigenvalues)
  have htr : ∀ k : ℕ, RCLike.re (((ρ - 1) ^ k * ρ).trace) =
      ∑ i, (hρ.eigenvalues i - 1) ^ k * hρ.eigenvalues i := by
    intro k
    have hconj : (ρ - 1) ^ k * ρ =
        Unitary.conjStarAlgAut 𝕜 _ hρ.eigenvectorUnitary ((D - 1) ^ k * D) := by
      have hspec : ρ = Unitary.conjStarAlgAut 𝕜 _ hρ.eigenvectorUnitary D := hρ.spectral_theorem
      rw [map_mul, map_pow, map_sub, map_one, ← hspec]
    have hdiag : (D - 1) ^ k * D =
        diagonal fun i : m ↦ (((hρ.eigenvalues i - 1) ^ k * hρ.eigenvalues i : ℝ) : 𝕜) := by
      have hD1 : D - 1 = diagonal fun i : m ↦ ((hρ.eigenvalues i - 1 : ℝ) : 𝕜) := by
        rw [← diagonal_one, diagonal_sub]
        ext i j
        simp
      rw [hD1, diagonal_pow, diagonal_mul_diagonal]
      ext i j
      simp
    have htr_conj :
        (Unitary.conjStarAlgAut 𝕜 _ hρ.eigenvectorUnitary ((D - 1) ^ k * D)).trace =
          ((D - 1) ^ k * D).trace := by
      change ((hρ.eigenvectorUnitary : Matrix m m 𝕜) * ((D - 1) ^ k * D) *
        (hρ.eigenvectorUnitary : Matrix m m 𝕜)ᴴ).trace = ((D - 1) ^ k * D).trace
      exact trace_conj_of_conjTranspose_mul_self hU _
    rw [hconj, htr_conj, hdiag, trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact RCLike.ofReal_re _
  have hswap : ∑ k ∈ Finset.Icc 1 K,
      ((-1 : ℝ) ^ k / (k : ℝ)) * RCLike.re (((ρ - 1) ^ k * ρ).trace) =
      ∑ k ∈ Finset.Icc 1 K, ∑ i,
        hρ.eigenvalues i * ((1 - hρ.eigenvalues i) ^ k / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [htr k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (-1 : ℝ) ^ k * (hρ.eigenvalues i - 1) ^ k = (1 - hρ.eigenvalues i) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      ((-1 : ℝ) ^ k / (k : ℝ)) * ((hρ.eigenvalues i - 1) ^ k * hρ.eigenvalues i)
          = hρ.eigenvalues i * (((-1 : ℝ) ^ k * (hρ.eigenvalues i - 1) ^ k) / (k : ℝ)) := by ring
      _ = hρ.eigenvalues i * ((1 - hρ.eigenvalues i) ^ k / (k : ℝ)) := by rw [hpow]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Every eigenvalue of a density matrix lies in `[0, 1]`. -/
theorem IsDensityMatrix.eigenvalues_mem_Icc {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (i : m) :
    hρ.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ hρ.isHermitian.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
  have hsum : ∑ j, hρ.isHermitian.eigenvalues j = 1 := by
    have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at htr
    simpa [RCLike.ofReal_re] using htr.symm
  have h1 : hρ.isHermitian.eigenvalues i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact ⟨h0, h1⟩

private lemma sum_Icc_one_eq_range (K : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ n ∈ Finset.range K, f (n + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, add_comm K 1,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_comm 1 n]

private lemma negMulLog_sub_taylor_eq_tsum (K : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / k =
      x * ∑' n : ℕ, (1 - x) ^ (n + K + 1) / (n + K + 1 : ℝ) := by
  have habs : |1 - x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ := fun n ↦ (1 - x) ^ (n + 1) / (n + 1 : ℝ)
  have hf : HasSum f (-Real.log x) := by
    simpa [f, sub_sub_cancel] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsplit : (∑ n ∈ Finset.range K, f n) + ∑' n : ℕ, f (n + K) = -Real.log x := by
    simpa [hf.tsum_eq] using hf.summable.sum_add_tsum_nat_add K
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) = ∑ n ∈ Finset.range K, f n := by
    simpa [f] using sum_Icc_one_eq_range K fun k ↦ (1 - x) ^ k / (k : ℝ)
  rw [Real.negMulLog_eq_neg]
  dsimp only
  rw [neg_mul_eq_mul_neg, hsum_eq, ← hsplit]
  have hfK : ∀ n : ℕ, f (n + K) = (1 - x) ^ (n + K + 1) / (n + K + 1 : ℝ) := fun n ↦ by
    simp only [f, Nat.cast_add]
  simp_rw [hfK]
  ring

private lemma negMulLog_sub_taylor_nonneg (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / k := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · have hzero : ∑ k ∈ Finset.Icc 1 K, (1 - (1 : ℝ)) ^ k / (k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [zero_pow hk0]
    rw [Real.negMulLog_one, hzero, mul_zero, sub_zero]
  rw [negMulLog_sub_taylor_eq_tsum K hx_pos hx_lt]
  refine mul_nonneg hx0 (tsum_nonneg fun n ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hx1) _) ?_)
  positivity

/-- The `K`-truncated entropy is always at most the true von Neumann entropy for any density
matrix `ρ`. -/
theorem IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_nonneg {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (K : ℕ) :
    0 ≤ ρ.vonNeumannEntropy - truncatedEntropy K ρ := by
  rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    IsHermitian.truncatedEntropy_eq_sum_eigenvalues hρ.isHermitian K, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmem := IsDensityMatrix.eigenvalues_mem_Icc hρ i
  exact negMulLog_sub_taylor_nonneg K hmem.1 hmem.2

/-- For inverse temperature `β > 0`, the `K`-truncated free energy upper bounds the true free
energy for every density matrix `ρ`. -/
theorem IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (K : ℕ) (H : Matrix m m 𝕜) {β : ℝ} (hβ : 0 < β) :
    0 ≤ truncatedFreeEnergy K H β ρ - freeEnergy H β ρ := by
  have hdiff : truncatedFreeEnergy K H β ρ - freeEnergy H β ρ =
      β⁻¹ * (ρ.vonNeumannEntropy - truncatedEntropy K ρ) := by
    rw [truncatedFreeEnergy_apply, freeEnergy_apply]
    ring
  rw [hdiff]
  exact mul_nonneg (inv_pos.mpr hβ).le (vonNeumannEntropy_sub_truncatedEntropy_nonneg hρ K)

/-- The matrix rank of a Hermitian matrix equals the number of its nonzero eigenvalues. -/
theorem IsHermitian.rank_eq_card_eigenvalues_ne_zero {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) :
    ρ.rank = (Finset.univ.filter fun i : m ↦ hρ.eigenvalues i ≠ 0).card := by
  rw [hρ.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- The rank of a density matrix equals the number of its nonzero eigenvalues. -/
theorem IsDensityMatrix.rank_eq_card_eigenvalues_ne_zero {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.rank = (Finset.univ.filter fun i : m ↦ hρ.isHermitian.eigenvalues i ≠ 0).card :=
  IsHermitian.rank_eq_card_eigenvalues_ne_zero hρ.isHermitian

private lemma negMulLog_sub_taylor_le_pow_div (K : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.negMulLog x - x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / k ≤
      (1 - x) ^ (K + 1) / (K + 1 : ℝ) := by
  rw [negMulLog_sub_taylor_eq_tsum K hx0 hx1]
  have habs : |1 - x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ := fun n ↦ (1 - x) ^ (n + 1) / (n + 1 : ℝ)
  have hf : Summable f := (Real.hasSum_pow_div_log_of_abs_lt_one habs).summable
  let g : ℕ → ℝ := fun n ↦ (1 - x) ^ (n + K + 1) / (n + K + 1 : ℝ)
  have hg_eq : ∀ n : ℕ, g n = f (n + K) := fun n ↦ by
    simp only [g, f, Nat.cast_add]
  have hg_sum : Summable (fun n ↦ g n) := by
    simp_rw [hg_eq]
    exact (summable_nat_add_iff K).mpr hf
  have hg1_sum : Summable (fun n ↦ g (n + 1)) := (summable_nat_add_iff 1).mpr hg_sum
  have hdiff_sum : Summable (fun n ↦ g n - g (n + 1)) := hg_sum.sub hg1_sum
  have htsum_eq : ∑' n : ℕ, (g n - g (n + 1)) = g 0 := by
    have htend1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (g n - g (n + 1)))
        atTop (𝓝 (∑' n : ℕ, (g n - g (n + 1)))) := hdiff_sum.hasSum.tendsto_sum_nat
    have htend2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (g n - g (n + 1)))
        atTop (𝓝 (g 0)) := by
      have h0 : Tendsto (fun N ↦ g 0 - g N) atTop (𝓝 (g 0 - 0)) :=
        tendsto_const_nhds.sub hg_sum.tendsto_atTop_zero
      simpa only [Finset.sum_range_sub', sub_zero] using h0
    exact tendsto_nhds_unique htend1 htend2
  have hle : ∀ n : ℕ, x * g n ≤ g n - g (n + 1) := by
    intro n
    have hpow_nonneg : 0 ≤ (1 - x) ^ (n + K + 2) := pow_nonneg (sub_nonneg.mpr hx1.le) _
    have hden_pos : (0 : ℝ) < (n + K + 1 : ℝ) := by positivity
    have hden_le : (n + K + 1 : ℝ) ≤ (n + K + 2 : ℝ) := by linarith
    have hdiv : g (n + 1) ≤ (1 - x) * g n := by
      have hg_next : g (n + 1) = (1 - x) ^ (n + K + 2) / (n + K + 2 : ℝ) := by
        simp only [g, Nat.cast_add, Nat.cast_one]
        ring_nf
      have hg_mul : (1 - x) * g n = (1 - x) ^ (n + K + 2) / (n + K + 1 : ℝ) := by
        simp only [g]
        rw [mul_div_assoc', ← pow_succ']
      rw [hg_next, hg_mul]
      exact div_le_div_of_nonneg_left hpow_nonneg hden_pos hden_le
    linarith
  have htsum_le : x * ∑' n : ℕ, g n ≤ (1 - x) ^ (K + 1) / (K + 1 : ℝ) := by
    rw [← tsum_mul_left]
    calc
      ∑' n : ℕ, x * g n ≤ ∑' n : ℕ, (g n - g (n + 1)) :=
        (hg_sum.mul_left x).tsum_le_tsum hle hdiff_sum
      _ = g 0 := htsum_eq
      _ = (1 - x) ^ (K + 1) / (K + 1 : ℝ) := by simp [g]
  exact htsum_le

private lemma monotoneOn_negMulLog_Icc_exp_neg_one :
    MonotoneOn Real.negMulLog (Set.Icc (0 : ℝ) (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact Real.differentiableOn_negMulLog.mono fun x hx ↦ hx.1.ne'
  · intro x hx
    rw [interior_Icc] at hx
    rw [Real.deriv_negMulLog hx.1.ne']
    have hlog : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx.1).mpr hx.2.le
    linarith

/-- **Truncation error bound**: for a density matrix `ρ`, truncation order `K ≥ 1`, and threshold
`Δ ∈ (0, exp (-1))` satisfying `-Δ * log Δ < (1 - Δ) ^ (K + 1) / (K + 1)`, the truncation error
satisfies `S(ρ) - S_K(ρ) ≤ (rank ρ / (K + 1)) * (1 - Δ) ^ (K + 1)`. -/
theorem IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) {K : ℕ} (hK : 1 ≤ K) {Δ : ℝ} (hΔ₀ : 0 < Δ)
    (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    ρ.vonNeumannEntropy - truncatedEntropy K ρ ≤
      (ρ.rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1) := by
  rcases K with _ | K
  · exact absurd hK (by norm_num)
  simp only [Nat.cast_add, Nat.cast_one] at hΔ_cond ⊢
  rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    IsHermitian.truncatedEntropy_eq_sum_eigenvalues hρ.isHermitian (K + 1),
    ← Finset.sum_sub_distrib, rank_eq_card_eigenvalues_ne_zero hρ]
  let S : Finset m := Finset.univ.filter fun i : m ↦ hρ.isHermitian.eigenvalues i ≠ 0
  have hsum_filter :
      ∑ i : m, (Real.negMulLog (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i *
          ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k) =
      ∑ i ∈ S, (Real.negMulLog (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i *
          ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    have hi0 : hρ.isHermitian.eigenvalues i = 0 := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hiS
    simp [hi0]
  rw [hsum_filter]
  have hbound : ∀ i ∈ S,
      Real.negMulLog (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i *
          ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k ≤
        (1 - Δ) ^ (K + 1 + 1) / (↑K + 1 + 1) := by
    intro i hiS
    have hmem := IsDensityMatrix.eigenvalues_mem_Icc hρ i
    have hi_ne : hρ.isHermitian.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hi_pos : 0 < hρ.isHermitian.eigenvalues i := lt_of_le_of_ne hmem.1 hi_ne.symm
    rcases le_or_gt Δ (hρ.isHermitian.eigenvalues i) with hΔ_le | h_lt_Δ
    · have h1_sub : 0 ≤ 1 - hρ.isHermitian.eigenvalues i := sub_nonneg.mpr hmem.2
      have h1_le : 1 - hρ.isHermitian.eigenvalues i ≤ 1 - Δ := sub_le_sub_left hΔ_le 1
      have hpow_le : (1 - hρ.isHermitian.eigenvalues i) ^ (K + 1 + 1) / (↑K + 1 + 1) ≤
          (1 - Δ) ^ (K + 1 + 1) / (↑K + 1 + 1) := by
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ h1_sub h1_le _) (by positivity)
      rcases eq_or_lt_of_le hmem.2 with hi1 | hi_lt_one
      · have hzero : Real.negMulLog (hρ.isHermitian.eigenvalues i) -
            hρ.isHermitian.eigenvalues i *
              ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k = 0 := by
          rw [hi1, Real.negMulLog_one, one_mul, zero_sub]
          refine neg_eq_zero.mpr <| Finset.sum_eq_zero fun k hk ↦ ?_
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [zero_pow hk0]
        rw [hzero]
        have hΔ1 : Δ < 1 := hΔ₁.trans (Real.exp_lt_one_iff.mpr (by norm_num))
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hΔ1.le) _) (by positivity)
      · have hsub := negMulLog_sub_taylor_le_pow_div (K + 1) hi_pos hi_lt_one
        simp only [Nat.cast_add, Nat.cast_one] at hsub
        exact hsub.trans hpow_le
    · have htail_nonneg : 0 ≤ hρ.isHermitian.eigenvalues i *
          ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k := by
        refine mul_nonneg hi_pos.le (Finset.sum_nonneg fun k _ ↦ ?_)
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hmem.2) _) (by positivity)
      have hmono : Real.negMulLog (hρ.isHermitian.eigenvalues i) ≤ Real.negMulLog Δ :=
        monotoneOn_negMulLog_Icc_exp_neg_one
          ⟨hi_pos.le, h_lt_Δ.le.trans hΔ₁.le⟩ ⟨hΔ₀.le, hΔ₁.le⟩ h_lt_Δ.le
      have hneg_eq : Real.negMulLog Δ = -Δ * Real.log Δ := by rw [Real.negMulLog_def]
      linarith
  have hsum_le : ∑ i ∈ S,
      (Real.negMulLog (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i *
          ∑ k ∈ Finset.Icc 1 (K + 1), (1 - hρ.isHermitian.eigenvalues i) ^ k / k) ≤
      ∑ _i ∈ S, (1 - Δ) ^ (K + 1 + 1) / (↑K + 1 + 1) :=
    Finset.sum_le_sum hbound
  refine hsum_le.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end SpectralAndErrorBound

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

open scoped ComplexOrder

private lemma exp_neg_one_gt_inv_three : (3 : ℝ)⁻¹ < Real.exp (-1) := by
  rw [Real.exp_neg]
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr (Real.exp_one_lt_d9.trans (by norm_num))

private lemma neg_hundredth_mul_log_hundredth_lt :
    -(1 / 100 : ℝ) * Real.log (1 / 100) < 1 / 20 := by
  have hexp5 : (100 : ℝ) < Real.exp 5 := by
    have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h27 : (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
    have hexp : (Real.exp 1) ^ 5 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hlog : Real.log 100 < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp5
  have hlog_inv : -(1 / 100 : ℝ) * Real.log (1 / 100) = Real.log 100 / 100 := by
    rw [one_div, Real.log_inv]
    ring
  rw [hlog_inv]
  linarith

/-- Non-vacuity check: for truncation order `K = 2`, there exists a valid threshold `Δ` (namely
`Δ = 1 / 100`) satisfying all hypotheses of the truncation error bound. -/
theorem exists_delta_of_truncOrder_two :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < Real.exp (-1) ∧
      -Δ * Real.log Δ < (1 - Δ) ^ (2 + 1) / (2 + 1 : ℝ) := by
  refine ⟨1 / 100, by norm_num, ?_, ?_⟩
  · exact (by norm_num : (1 / 100 : ℝ) < 3⁻¹).trans exp_neg_one_gt_inv_three
  · refine neg_hundredth_mul_log_hundredth_lt.trans (by norm_num)

/-- Non-vacuity check: for truncation order `K = 10`, there exists a valid threshold `Δ` (namely
`Δ = 1 / 100`) satisfying all hypotheses of the truncation error bound. -/
theorem exists_delta_of_truncOrder_ten :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < Real.exp (-1) ∧
      -Δ * Real.log Δ < (1 - Δ) ^ (10 + 1) / (10 + 1 : ℝ) := by
  refine ⟨1 / 100, by norm_num, ?_, ?_⟩
  · exact (by norm_num : (1 / 100 : ℝ) < 3⁻¹).trans exp_neg_one_gt_inv_three
  · refine neg_hundredth_mul_log_hundredth_lt.trans (by norm_num)

/-- Non-vacuity check on `Fin 2` over `ℂ`: the maximally mixed qubit state `ρ = (1/2) • I` is a
full-rank density matrix satisfying all hypotheses of the truncation error bound at `K = 2` with
`Δ = 1 / 100`, with strictly positive truncation error `0 < S(ρ) - S_2(ρ)`. -/
theorem exists_densityMatrix_strict_truncationError :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (Δ : ℝ),
      ρ.IsDensityMatrix ∧ ρ.rank = 2 ∧
      0 < Δ ∧ Δ < Real.exp (-1) ∧
      -Δ * Real.log Δ < (1 - Δ) ^ (2 + 1) / (2 + 1 : ℝ) ∧
      0 < ρ.vonNeumannEntropy - truncatedEntropy 2 ρ ∧
      ρ.vonNeumannEntropy - truncatedEntropy 2 ρ ≤
        (ρ.rank : ℝ) / (2 + 1 : ℝ) * (1 - Δ) ^ (2 + 1) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ : ρ.IsDensityMatrix := by
    simpa [ρ] using isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  have hrank : ρ.rank = 2 := by
    have hdiag : ρ = Matrix.diagonal (fun _ : Fin 2 ↦ (2⁻¹ : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.diagonal, Complex.real_smul]
    rw [hdiag, Matrix.rank_diagonal]
    simp
  have hS : ρ.vonNeumannEntropy = Real.log 2 := by
    simpa [ρ] using vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  have hSK : truncatedEntropy 2 ρ = 5 / 8 := by
    rw [IsDensityMatrix.truncatedEntropy_two_eq hρ]
    have h2 : RCLike.re (ρ ^ 2).trace = 1 / 2 := by
      have hpow : ρ ^ 2 = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [ρ, smul_pow, one_pow]
        ext i j; simp [Complex.real_smul]; norm_num
      rw [hpow, trace_smul, trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul]
      norm_num
    have h3 : RCLike.re (ρ ^ 3).trace = 1 / 4 := by
      have hpow : ρ ^ 3 = (8⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [ρ, smul_pow, one_pow]
        ext i j; simp [Complex.real_smul]; norm_num
      rw [hpow, trace_smul, trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul]
      norm_num
    rw [h2, h3]
    norm_num
  have hpos : 0 < ρ.vonNeumannEntropy - truncatedEntropy 2 ρ := by
    rw [hS, hSK, sub_pos]
    have hexp : Real.exp (5 / 8) < 2 := by
      have h8 : (Real.exp (5 / 8)) ^ 8 < (2 : ℝ) ^ 8 := by
        have hexp5 : (Real.exp (5 / 8)) ^ 8 = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        have hlt3 : (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
            (by norm_num)
        have h35 : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
        linarith
      exact lt_of_pow_lt_pow_left₀ 8 (by positivity) h8
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  obtain ⟨Δ, hΔ₀, hΔ₁, hΔ_cond⟩ := exists_delta_of_truncOrder_two
  exact ⟨ρ, Δ, hρ, hrank, hΔ₀, hΔ₁, hΔ_cond, hpos,
    IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le hρ (by decide) hΔ₀ hΔ₁ hΔ_cond⟩

/-- Counterexample to strict positivity `F_K(ρ) - F(ρ) > 0` (Appendix B.1
Eq. `\eqref{eq:proof:entropy}`, lines 1529–1536) on arbitrary density operators: the pure qubit
state `ρ = diag(1, 0)` on `Fin 2` over `ℂ` is a genuine rank-`1` density matrix for which
`S(ρ) - S_K(ρ) = 0` and `F_K(H, β, ρ) - F(H, β, ρ) = 0` (hence `¬ (0 < S(ρ) - S_K(ρ))` and
`¬ (0 < F_K(H, β, ρ) - F(H, β, ρ))`) for every truncation order `K : ℕ`, Hermitian `H`, and
`β > 0`. -/
theorem exists_pure_densityMatrix_zero_truncationError :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ ρ.rank = 1 ∧
      (∀ K : ℕ, ρ.vonNeumannEntropy - truncatedEntropy K ρ = 0 ∧
        ¬ (0 < ρ.vonNeumannEntropy - truncatedEntropy K ρ)) ∧
      ∀ (K : ℕ) (H : Matrix (Fin 2) (Fin 2) ℂ) {β : ℝ}, H.IsHermitian → 0 < β →
        truncatedFreeEnergy K H β ρ - freeEnergy H β ρ = 0 ∧
        ¬ (0 < truncatedFreeEnergy K H β ρ - freeEnergy H β ρ) := by
  let p₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (p₀ i : ℂ)
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [W, Matrix.mul_apply]
  have hWρ : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ = ρ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, ρ, p₀, Matrix.mul_apply, Matrix.diagonal]
  have hWW : W * Wᴴ = ρ := by simpa only [Matrix.mul_one] using hWρ
  have hρ : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hWW ▸ posSemidef_self_mul_conjTranspose W, ?_⟩
    rw [show ρ.trace = ∑ i : Fin 2, (p₀ i : ℂ) from trace_diagonal _, Fin.sum_univ_two]
    simp [p₀]
  have hrank : ρ.rank = 1 := by
    rw [Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ((p₀ i : ℂ) ≠ 0)) = {0} := by
      ext i; fin_cases i <;> simp [p₀]
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i : Fin 2 ↦ ((p₀ i : ℂ) ≠ 0))
      (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))]
    rw [hfilt, Finset.card_singleton]
  have hS : ρ.vonNeumannEntropy = 0 := by
    rw [← hWρ, vonNeumannEntropy_conj_of_conjTranspose_mul_self hW, vonNeumannEntropy_one]
  have hSK : ∀ K : ℕ, truncatedEntropy K ρ = 0 := fun K ↦ by
    rw [truncatedEntropy_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hterm0 : (ρ - 1) ^ k * ρ = 0 := by
      have hsub : ρ - 1 = Matrix.diagonal fun i : Fin 2 ↦ ((p₀ i - 1 : ℝ) : ℂ) := by
        dsimp only [ρ]
        rw [← diagonal_one, diagonal_sub]
        ext i j; simp
      rw [hsub, diagonal_pow, diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p₀, Matrix.diagonal, zero_pow hk0]
    simp [hterm0]
  refine ⟨ρ, hρ, hrank, fun K ↦ ?_, fun K H β _ _ ↦ ?_⟩
  · rw [hS, hSK K, sub_self]
    exact ⟨rfl, lt_irrefl 0⟩
  · rw [truncatedFreeEnergy_apply, freeEnergy_apply, hS, hSK K, sub_self]
    exact ⟨rfl, lt_irrefl 0⟩

end Witnesses

end Papers.arxiv_2005_08797
