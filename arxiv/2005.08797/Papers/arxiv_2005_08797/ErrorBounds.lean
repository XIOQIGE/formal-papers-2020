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

public import PaperLib.InformationTheory.QuantumEntropy.QuantumPinsker
public import Papers.arxiv_2005_08797.TruncatedEntropy

import PaperLib.Analysis.Matrix.TraceConvexity
import PaperLib.InformationTheory.QuantumEntropy.PowersStormer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Error Analysis and Fidelity Bounds for Truncated-Entropy Variational Gibbs Preparation

This module formalizes the variational uniqueness of the quantum Gibbs state, the overlap-loss
decomposition of the $K$-truncated free energy, the relative-entropy-to-fidelity bound via
Fuchs–van de Graaf and Quantum Pinsker (`Matrix.rootFidelity`), boundedness below and approximate
minimization of the truncated free-energy loss functional, the two-sided loss sandwich, the
relative-entropy error bounds, the repaired rank-and-dimension fidelity guarantee together with its
full-rank specialization and qubit non-vacuity witness, and a genuine quantum-state counterexample
on `Matrix (Fin 20000) (Fin 20000) ℂ` refuting the unamended pure-$2r$ formula when the output state
has low rank $r = 1 < d$ (all proved under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2005_08797.freeEnergy_eq_gibbsDensity_iff`: variational uniqueness of the Gibbs
  state for the Helmholtz free energy.
- `Papers.arxiv_2005_08797.IsDensityMatrix.abs_vonNeumannEntropy_sub_truncatedEntropy_eq`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.abs_vonNeumannEntropy_sub_truncatedEntropy_le`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.abs_truncatedFreeEnergy_sub_freeEnergy_eq`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.truncatedFreeEnergy_eq_sum_overlap_loss`.
- `Papers.arxiv_2005_08797.fidelity_ge_of_relativeEntropy_le`,
  `Papers.arxiv_2005_08797.fidelity_ge_one_sub_sqrt_half_of_relativeEntropy_le`.
- `Papers.arxiv_2005_08797.IsDensityMatrix.truncatedEntropy_nonneg`,
  `Papers.arxiv_2005_08797.IsDensityMatrix.truncatedEntropy_le_truncCoeff_zero`,
  `Papers.arxiv_2005_08797.bddBelow_truncatedFreeEnergy_isDensityMatrix`,
  `Papers.arxiv_2005_08797.bddBelow_range_truncatedFreeEnergy`,
  `Papers.arxiv_2005_08797.approxMin_iInf_iff`,
  `Papers.arxiv_2005_08797.freeEnergy_gibbsDensity_le_truncatedFreeEnergy`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_bounds_of_approxMin`,
  `Papers.arxiv_2005_08797.truncatedFreeEnergy_bounds_of_mem_range`,
  `Papers.arxiv_2005_08797.toReal_relativeEntropy_gibbsDensity_eq_mul_abs`,
  `Papers.arxiv_2005_08797.toReal_relativeEntropy_gibbsDensity_le_of_approxMin`,
  `Papers.arxiv_2005_08797.toReal_relativeEntropy_gibbsDensity_le`,
  `Papers.arxiv_2005_08797.toReal_relativeEntropy_gibbsDensity_le_add_of_approxMin`,
  `Papers.arxiv_2005_08797.toReal_relativeEntropy_gibbsDensity_le_add`.
- `Papers.arxiv_2005_08797.rank_gibbsDensity`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_of_approxMin`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_of_mem_range`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_card_of_approxMin`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_card_of_mem_range`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_two_mul_rank_of_approxMin`,
  `Papers.arxiv_2005_08797.fidelity_gibbsDensity_ge_two_mul_rank_of_mem_range`,
  `Papers.arxiv_2005_08797.exists_theorem1_nontrivial_witness`,
  `Papers.arxiv_2005_08797.exists_counterexample_unamended_theorem1_two_mul_rank`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`):
- Eq. (2) (lines 147–149): `freeEnergy_eq_gibbsDensity_iff`.
- Algorithm S1 (, lines 1496–1505):
  `IsDensityMatrix.truncatedFreeEnergy_eq_sum_overlap_loss`.
- Eq. `\eqref{EQ:5}` (line 238): `bddBelow_truncatedFreeEnergy_isDensityMatrix`,
  `bddBelow_range_truncatedFreeEnergy`, `approxMin_iInf_iff`.
- Lemma 1 (, lines 265–275): `fidelity_ge_of_relativeEntropy_le`,
  `fidelity_ge_one_sub_sqrt_half_of_relativeEntropy_le`.
- Lemma 2 (, lines 291–297, proof lines 1518–1547):
  `freeEnergy_gibbsDensity_le_truncatedFreeEnergy`,
  `truncatedFreeEnergy_bounds_of_approxMin`, `truncatedFreeEnergy_bounds_of_mem_range`.
- Eq. `\eqref{EQ:6}` (lines 279–287): `IsDensityMatrix.abs_truncatedFreeEnergy_sub_freeEnergy_eq`,
  `toReal_relativeEntropy_gibbsDensity_eq_mul_abs`,
  `toReal_relativeEntropy_gibbsDensity_le_of_approxMin`,
  `toReal_relativeEntropy_gibbsDensity_le`,
  `toReal_relativeEntropy_gibbsDensity_le_add_of_approxMin`,
  `toReal_relativeEntropy_gibbsDensity_le_add`.
- Theorem 1 (, lines 248–258, Eq. `\eqref{EQ:fidelity}`):
  `rank_gibbsDensity`, `fidelity_gibbsDensity_ge_of_approxMin`,
  `fidelity_gibbsDensity_ge_of_mem_range`, `fidelity_gibbsDensity_ge_card_of_approxMin`,
  `fidelity_gibbsDensity_ge_card_of_mem_range`,
  `fidelity_gibbsDensity_ge_two_mul_rank_of_approxMin`,
  `fidelity_gibbsDensity_ge_two_mul_rank_of_mem_range`,
  `exists_theorem1_nontrivial_witness`,
  `exists_counterexample_unamended_theorem1_two_mul_rank` (see `README.md#formalization-notes`).

## Formalization Notes

In `Theorem 1` (, Eq. `\eqref{EQ:fidelity}`, lines 248–258), combining
Eq. `\eqref{EQ:6}` with Lemma 3 introduces both `rank(ρ(θ₀)) = r` and `rank(ρ_G) = card m = d`,
giving `(r + d) / (K + 1)` (or the sharper `d / (K + 1)` from `F(ρ) ≤ F_K(ρ)`) rather than
`2r / (K + 1)` when `r < d`; see `exists_counterexample_unamended_theorem1_two_mul_rank` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Filter Matrix Topology
open scoped ComplexOrder

/-! ### Section 1: Gibbs Variational Uniqueness, Absolute Truncation Error & Overlap Loss -/

section VariationalAndLossDecomposition

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Variational uniqueness of the Gibbs state: for a Hermitian Hamiltonian `H` and inverse
temperature `β > 0`, a density matrix `ρ` attains the minimum free energy
`freeEnergy H β (gibbsDensity H β⁻¹)` if and only if `ρ = gibbsDensity H β⁻¹`. -/
theorem freeEnergy_eq_gibbsDensity_iff {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (hρ : ρ.IsDensityMatrix) :
    freeEnergy H β ρ = freeEnergy H β (gibbsDensity H β⁻¹) ↔ ρ = gibbsDensity H β⁻¹ := by
  have : Nonempty m := hρ.nonempty
  rw [← hρ.relativeEntropy_eq_zero_iff (hH.isDensityMatrix_gibbsDensity β⁻¹),
    relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ hρ, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff, mul_eq_zero, or_iff_right hβ.ne', sub_eq_zero]

/-- Because `S_K(ρ) ≤ S(ρ)` for every density matrix `ρ`, the absolute entropy truncation error
equals `S(ρ) - S_K(ρ)`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_truncatedEntropy_eq {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (K : ℕ) :
    |ρ.vonNeumannEntropy - truncatedEntropy K ρ| =
      ρ.vonNeumannEntropy - truncatedEntropy K ρ :=
  abs_of_nonneg (IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_nonneg hρ K)

/-- Rank-dependent upper bound on the absolute entropy truncation error `|S(ρ) - S_K(ρ)|` of a
density matrix `ρ`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_truncatedEntropy_le {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) {K : ℕ} (hK : 1 ≤ K) {Δ : ℝ} (hΔ₀ : 0 < Δ)
    (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    |ρ.vonNeumannEntropy - truncatedEntropy K ρ| ≤
      (ρ.rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1) := by
  rw [IsDensityMatrix.abs_vonNeumannEntropy_sub_truncatedEntropy_eq hρ K]
  exact IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le hρ hK hΔ₀ hΔ₁ hΔ_cond

/-- For `β > 0` and a density matrix `ρ`, the absolute difference between the `K`-truncated free
energy and the exact Helmholtz free energy equals `β⁻¹ * (S(ρ) - S_K(ρ))`. -/
theorem IsDensityMatrix.abs_truncatedFreeEnergy_sub_freeEnergy_eq {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (K : ℕ) (H : Matrix m m 𝕜) {β : ℝ} (hβ : 0 < β) :
    |truncatedFreeEnergy K H β ρ - freeEnergy H β ρ| =
      β⁻¹ * (ρ.vonNeumannEntropy - truncatedEntropy K ρ) := by
  rw [abs_of_nonneg (IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg hρ K H hβ),
    truncatedFreeEnergy_apply, freeEnergy_apply]
  ring

/-- Decomposition of the `K`-truncated free energy of a density matrix `ρ` into expected energy
`Re Tr(H * ρ)`, higher-order state-overlap terms `-β⁻¹ * C_{k-1} * Re Tr(ρ ^ k)` for
`k ∈ {2, ..., K + 1}`, and the constant offset `-β⁻¹ * C_0`. -/
theorem IsDensityMatrix.truncatedFreeEnergy_eq_sum_overlap_loss (K : ℕ) (H : Matrix m m 𝕜)
    (β : ℝ) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    truncatedFreeEnergy K H β ρ =
      RCLike.re (H * ρ).trace +
        (∑ k ∈ Finset.Icc 2 (K + 1), -β⁻¹ * truncCoeff K (k - 1) * RCLike.re (ρ ^ k).trace) -
        β⁻¹ * truncCoeff K 0 := by
  rw [truncatedFreeEnergy_apply, truncatedEntropy_eq_sum_truncCoeff,
    Finset.sum_range_succ', zero_add, pow_one, hρ.re_trace, mul_one]
  have hshift :
      ∑ i ∈ Finset.range K, truncCoeff K (i + 1) * RCLike.re (ρ ^ (i + 1 + 1)).trace =
        ∑ k ∈ Finset.Icc 2 (K + 1), truncCoeff K (k - 1) * RCLike.re (ρ ^ k).trace := by
    refine Finset.sum_bij (fun i _ ↦ i + 2) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have h1 : i + 2 - 1 = i + 1 := by omega
      have h2 : i + 1 + 1 = i + 2 := by omega
      rw [h1, h2]
  rw [hshift]
  have hmul :
      ∑ k ∈ Finset.Icc 2 (K + 1), -β⁻¹ * truncCoeff K (k - 1) * RCLike.re (ρ ^ k).trace =
        -β⁻¹ * ∑ k ∈ Finset.Icc 2 (K + 1), truncCoeff K (k - 1) * RCLike.re (ρ ^ k).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  ring

end VariationalAndLossDecomposition

/-! ### Section 2: Relative-Entropy Lower Bounds on Quantum Fidelity -/

section RelativeEntropyToFidelity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Relative-entropy lower bound on Uhlmann–Jozsa root fidelity (`Matrix.rootFidelity`): if two
density matrices `ρ` and `σ` satisfy `relativeEntropy ρ σ ≤ δ`, chaining the Fuchs–van de Graaf
inequality `1 - F(ρ, σ) ≤ T(ρ, σ)` with Quantum Pinsker's inequality `T(ρ, σ) ≤ √(2 * S(ρ ‖ σ))`
yields `1 - √(2 * δ) ≤ rootFidelity ρ σ`. -/
theorem fidelity_ge_of_relativeEntropy_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {δ : ℝ}
    (hrel : relativeEntropy ρ σ ≤ (δ : EReal)) :
    1 - Real.sqrt (2 * δ) ≤ rootFidelity ρ σ := by
  have hfin : relativeEntropy ρ σ ≠ ⊤ := fun htop ↦ absurd (htop ▸ hrel) (by simp)
  have hnn : 0 ≤ relativeEntropy ρ σ := hρ.relativeEntropy_nonneg hσ
  have htoReal : (relativeEntropy ρ σ).toReal ≤ δ := by
    simpa using EReal.toReal_le_toReal hrel
      (fun hbot ↦ absurd (hbot ▸ hnn) (by simp)) (EReal.coe_ne_top δ)
  have hfvdg := hρ.one_sub_rootFidelity_le_traceDist hσ
  have hpinsker := hρ.traceDist_le_sqrt_two_mul_relativeEntropy hσ hfin
  calc
    1 - Real.sqrt (2 * δ)
        ≤ 1 - Real.sqrt (2 * (relativeEntropy ρ σ).toReal) :=
          sub_le_sub_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htoReal (by norm_num))) 1
    _ ≤ 1 - traceDist ρ σ := sub_le_sub_left hpinsker 1
    _ ≤ rootFidelity ρ σ := by linarith

/-- Sharpened relative-entropy lower bound on Uhlmann–Jozsa root fidelity using the optimal Quantum
Pinsker constant `T(ρ, σ) ≤ √(S(ρ ‖ σ) / 2)`: if `relativeEntropy ρ σ ≤ δ`, then
`1 - √(δ / 2) ≤ rootFidelity ρ σ`. -/
theorem fidelity_ge_one_sub_sqrt_half_of_relativeEntropy_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {δ : ℝ}
    (hrel : relativeEntropy ρ σ ≤ (δ : EReal)) :
    1 - Real.sqrt (δ / 2) ≤ rootFidelity ρ σ := by
  have hfin : relativeEntropy ρ σ ≠ ⊤ := fun htop ↦ absurd (htop ▸ hrel) (by simp)
  have hnn : 0 ≤ relativeEntropy ρ σ := hρ.relativeEntropy_nonneg hσ
  have htoReal : (relativeEntropy ρ σ).toReal ≤ δ := by
    simpa using EReal.toReal_le_toReal hrel
      (fun hbot ↦ absurd (hbot ▸ hnn) (by simp)) (EReal.coe_ne_top δ)
  have hfvdg := hρ.one_sub_rootFidelity_le_traceDist hσ
  have hpinsker := hρ.traceDist_le_sqrt_half_relativeEntropy hσ hfin
  calc
    1 - Real.sqrt (δ / 2)
        ≤ 1 - Real.sqrt ((relativeEntropy ρ σ).toReal / 2) :=
          sub_le_sub_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htoReal (by norm_num))) 1
    _ ≤ 1 - traceDist ρ σ := sub_le_sub_left hpinsker 1
    _ ≤ rootFidelity ρ σ := by linarith

end RelativeEntropyToFidelity

/-! ### Section 3: Boundedness Below, Approximate Minimization & Two-Sided Loss Bounds -/

section LossBounds

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- For every density matrix `ω` and truncation order `K`, the `K`-truncated von Neumann entropy is
nonnegative. -/
theorem IsDensityMatrix.truncatedEntropy_nonneg {ω : Matrix m m 𝕜} (hω : ω.IsDensityMatrix)
    (K : ℕ) : 0 ≤ truncatedEntropy K ω := by
  rw [IsHermitian.truncatedEntropy_eq_sum_eigenvalues hω.isHermitian K]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmem := IsDensityMatrix.eigenvalues_mem_Icc hω i
  refine mul_nonneg hmem.1 (Finset.sum_nonneg fun k _ ↦ ?_)
  exact div_nonneg (pow_nonneg (sub_nonneg.mpr hmem.2) _) (Nat.cast_nonneg k)

/-- For every density matrix `ω` and truncation order `K`, `truncatedEntropy K ω` is bounded above
by the harmonic sum `truncCoeff K 0 = ∑ k ∈ Icc 1 K, 1 / k`. -/
theorem IsDensityMatrix.truncatedEntropy_le_truncCoeff_zero {ω : Matrix m m 𝕜}
    (hω : ω.IsDensityMatrix) (K : ℕ) :
    truncatedEntropy K ω ≤ truncCoeff K 0 := by
  rw [IsHermitian.truncatedEntropy_eq_sum_eigenvalues hω.isHermitian K, truncCoeff_zero_right]
  have hsum_eig : ∑ i : m, hω.isHermitian.eigenvalues i = 1 := by
    have htr := congrArg RCLike.re hω.isHermitian.trace_eq_sum_eigenvalues
    rw [hω.re_trace, map_sum] at htr
    simpa [RCLike.ofReal_re] using htr.symm
  calc
    ∑ i : m, hω.isHermitian.eigenvalues i *
        ∑ k ∈ Finset.Icc 1 K, (1 - hω.isHermitian.eigenvalues i) ^ k / (k : ℝ)
        ≤ ∑ i : m, hω.isHermitian.eigenvalues i * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmem := IsDensityMatrix.eigenvalues_mem_Icc hω i
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hmem.1
          have hpow : (1 - hω.isHermitian.eigenvalues i) ^ k ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hmem.2) (by linarith [hmem.1])
          simpa only [one_div] using div_le_div_of_nonneg_right hpow (Nat.cast_nonneg k)
    _ = (∑ i : m, hω.isHermitian.eigenvalues i) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k :=
          (Finset.sum_mul _ _ _).symm
    _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by rw [hsum_eig, one_mul]

/-- The `K`-truncated free energy `truncatedFreeEnergy K H β` is bounded below on the set of all
density matrices `{ω : Matrix m m 𝕜 | ω.IsDensityMatrix}`. -/
theorem bddBelow_truncatedFreeEnergy_isDensityMatrix (K : ℕ) (H : Matrix m m 𝕜) (β : ℝ) :
    BddBelow (truncatedFreeEnergy K H β '' {ω : Matrix m m 𝕜 | ω.IsDensityMatrix}) := by
  refine ⟨-schattenNorm 2 (-H) - |β⁻¹| * truncCoeff K 0, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  have hω_sn1 : schattenNorm 1 ω = 1 := hω.schattenNorm_one
  have hω_sn2 : schattenNorm 2 ω ≤ 1 :=
    (schattenNorm_anti_left one_pos (by norm_num : (1 : ℝ) ≤ 2) ω).trans_eq hω_sn1
  have htr : -schattenNorm 2 (-H) ≤ RCLike.re (H * ω).trace := by
    have h1 : RCLike.re ((-H) * ω).trace ≤ schattenNorm 2 (-H) := calc
      RCLike.re ((-H) * ω).trace ≤ schattenNorm 1 ((-H) * ω) :=
        re_trace_le_schattenNorm_one ((-H) * ω)
      _ ≤ schattenNorm 2 (-H) * schattenNorm 2 ω := schattenNorm_one_mul_le_schattenNorm_two (-H) ω
      _ ≤ schattenNorm 2 (-H) * 1 :=
        mul_le_mul_of_nonneg_left hω_sn2 (schattenNorm_nonneg 2 (-H))
      _ = schattenNorm 2 (-H) := mul_one _
    rw [neg_mul, trace_neg, map_neg] at h1
    linarith
  have hent_nn : 0 ≤ truncatedEntropy K ω := IsDensityMatrix.truncatedEntropy_nonneg hω K
  have hent_le : truncatedEntropy K ω ≤ truncCoeff K 0 :=
    IsDensityMatrix.truncatedEntropy_le_truncCoeff_zero hω K
  have hβ_term : -(|β⁻¹| * truncCoeff K 0) ≤ -(β⁻¹ * truncatedEntropy K ω) := by
    have habs : |β⁻¹ * truncatedEntropy K ω| ≤ |β⁻¹| * truncCoeff K 0 := by
      rw [abs_mul, abs_of_nonneg hent_nn]
      exact mul_le_mul_of_nonneg_left hent_le (abs_nonneg _)
    linarith [(abs_le.mp habs).2]
  rw [truncatedFreeEnergy_apply]
  linarith

/-- For any parameterized family of density matrices `ρ : Θ → Matrix m m 𝕜`, the range of the
`K`-truncated free energy `θ ↦ truncatedFreeEnergy K H β (ρ θ)` is bounded below. -/
theorem bddBelow_range_truncatedFreeEnergy {Θ : Type*} (K : ℕ) (H : Matrix m m 𝕜) (β : ℝ)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) :
    BddBelow (Set.range fun θ ↦ truncatedFreeEnergy K H β (ρ θ)) := by
  refine (bddBelow_truncatedFreeEnergy_isDensityMatrix K H β).mono ?_
  rintro _ ⟨θ, rfl⟩
  exact ⟨ρ θ, hρ θ, rfl⟩

/-- Pointwise characterization of an `ε`-approximate global minimizer `θ₀` of the `K`-truncated
free energy over a parameterized family of density matrices `ρ : Θ → Matrix m m 𝕜`. -/
theorem approxMin_iInf_iff {Θ : Type*} (K : ℕ) (H : Matrix m m 𝕜) (β : ℝ)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) (θ₀ : Θ) (ε : ℝ) :
    truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε ↔
      ∀ θ, truncatedFreeEnergy K H β (ρ θ₀) ≤ truncatedFreeEnergy K H β (ρ θ) + ε := by
  have : Nonempty Θ := ⟨θ₀⟩
  rw [← sub_le_iff_le_add, le_ciInf_iff (bddBelow_range_truncatedFreeEnergy K H β hρ)]
  simp only [sub_le_iff_le_add]

/-- Any tolerance `ε` admitting an `ε`-approximate minimizer `θ₀` of `truncatedFreeEnergy` is
necessarily nonnegative. -/
theorem approxMin_nonneg {Θ : Type*} {K : ℕ} {H : Matrix m m 𝕜} {β ε : ℝ}
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε) :
    0 ≤ ε := by
  have hle := ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θ₀
  linarith

/-- Lower loss inequality: for a Hermitian Hamiltonian `H`, inverse temperature `β > 0`, and any
density matrix `ω`, the exact Gibbs free energy `freeEnergy H β (gibbsDensity H β⁻¹)` is bounded
above by `truncatedFreeEnergy K H β ω`. -/
theorem freeEnergy_gibbsDensity_le_truncatedFreeEnergy (K : ℕ) {H ω : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (hω : ω.IsDensityMatrix) :
    freeEnergy H β (gibbsDensity H β⁻¹) ≤ truncatedFreeEnergy K H β ω :=
  (freeEnergy_gibbsDensity_le hH hβ hω).trans
    (sub_nonneg.mp (IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg hω K H hβ))

/-- Two-sided loss sandwich under variational expressiveness
`⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`: for an `ε`-approximate minimizer `θ₀` and Gibbs-state
entropy truncation bound `S(ρ_G) - S_K(ρ_G) ≤ δ₀`,
`F(ρ_G) ≤ F_K(ρ θ₀) ≤ F(ρ_G) + β⁻¹ * δ₀ + ε`. -/
theorem truncatedFreeEnergy_bounds_of_approxMin {Θ : Type*} {K : ℕ} {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β ε δ₀ : ℝ} (hβ : 0 < β) {ρ : Θ → Matrix m m 𝕜}
    (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹))
    (hδG : (gibbsDensity H β⁻¹).vonNeumannEntropy -
      truncatedEntropy K (gibbsDensity H β⁻¹) ≤ δ₀) :
    freeEnergy H β (gibbsDensity H β⁻¹) ≤ truncatedFreeEnergy K H β (ρ θ₀) ∧
      truncatedFreeEnergy K H β (ρ θ₀) ≤
        freeEnergy H β (gibbsDensity H β⁻¹) + β⁻¹ * δ₀ + ε := by
  refine ⟨freeEnergy_gibbsDensity_le_truncatedFreeEnergy K hH hβ (hρ θ₀), ?_⟩
  have hgapG : truncatedFreeEnergy K H β (gibbsDensity H β⁻¹) -
      freeEnergy H β (gibbsDensity H β⁻¹) =
      β⁻¹ * ((gibbsDensity H β⁻¹).vonNeumannEntropy -
        truncatedEntropy K (gibbsDensity H β⁻¹)) := by
    rw [truncatedFreeEnergy_apply, freeEnergy_apply]
    ring
  have hmul : β⁻¹ * ((gibbsDensity H β⁻¹).vonNeumannEntropy -
      truncatedEntropy K (gibbsDensity H β⁻¹)) ≤ β⁻¹ * δ₀ :=
    mul_le_mul_of_nonneg_left hδG (inv_pos.mpr hβ).le
  linarith

/-- Two-sided loss sandwich when the parameterized family `ρ` can prepare the target Gibbs state
(`gibbsDensity H β⁻¹ ∈ Set.range ρ`). -/
theorem truncatedFreeEnergy_bounds_of_mem_range {Θ : Type*} {K : ℕ} {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β ε δ₀ : ℝ} (hβ : 0 < β) {ρ : Θ → Matrix m m 𝕜}
    (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ)
    (hδG : (gibbsDensity H β⁻¹).vonNeumannEntropy -
      truncatedEntropy K (gibbsDensity H β⁻¹) ≤ δ₀) :
    freeEnergy H β (gibbsDensity H β⁻¹) ≤ truncatedFreeEnergy K H β (ρ θ₀) ∧
      truncatedFreeEnergy K H β (ρ θ₀) ≤
        freeEnergy H β (gibbsDensity H β⁻¹) + β⁻¹ * δ₀ + ε := by
  obtain ⟨θG, hθG⟩ := hgibbs
  have hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹) := by
    rw [← hθG]
    exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG
  exact truncatedFreeEnergy_bounds_of_approxMin hH hβ hρ hopt hexpr hδG

/-- Absolute-value free-energy representation of the relative entropy to the Gibbs state:
`(relativeEntropy ρ (gibbsDensity H β⁻¹)).toReal = β * |F(ρ) - F(gibbsDensity H β⁻¹)|`. -/
theorem toReal_relativeEntropy_gibbsDensity_eq_mul_abs {H ρ : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) (hρ : ρ.IsDensityMatrix) :
    (relativeEntropy ρ (gibbsDensity H β⁻¹)).toReal =
      β * |freeEnergy H β ρ - freeEnergy H β (gibbsDensity H β⁻¹)| := by
  rw [relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ hρ, EReal.toReal_coe,
    abs_of_nonneg (sub_nonneg.mpr (freeEnergy_gibbsDensity_le hH hβ hρ))]

/-- Sharpened relative-entropy bound under `⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`: because
`F(ρ θ₀) ≤ F_K(ρ θ₀)`, the output state's own truncation gap drops out with negative sign, leaving
`S(ρ θ₀ ‖ ρ_G) ≤ (S(ρ_G) - S_K(ρ_G)) + β * ε`. -/
theorem toReal_relativeEntropy_gibbsDensity_le_of_approxMin {Θ : Type*} {K : ℕ}
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹)) :
    (relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹)).toReal ≤
      ((gibbsDensity H β⁻¹).vonNeumannEntropy -
        truncatedEntropy K (gibbsDensity H β⁻¹)) + β * ε := by
  have hrel := relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ (hρ θ₀)
  have htoReal : (relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹)).toReal =
      β * (freeEnergy H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹)) := by
    rw [hrel, EReal.toReal_coe]
  have hle_trunc : freeEnergy H β (ρ θ₀) ≤ truncatedFreeEnergy K H β (ρ θ₀) :=
    sub_nonneg.mp (IsDensityMatrix.truncatedFreeEnergy_sub_freeEnergy_nonneg (hρ θ₀) K H hβ)
  have hbounds := (truncatedFreeEnergy_bounds_of_approxMin hH hβ hρ hopt hexpr le_rfl).2
  have hdiff : freeEnergy H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹) ≤
      β⁻¹ * ((gibbsDensity H β⁻¹).vonNeumannEntropy -
        truncatedEntropy K (gibbsDensity H β⁻¹)) + ε := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hβ.le
  rw [htoReal]
  refine hmul.trans_eq ?_
  field_simp [hβ.ne']

/-- Sharpened relative-entropy bound when `gibbsDensity H β⁻¹ ∈ Set.range ρ`. -/
theorem toReal_relativeEntropy_gibbsDensity_le {Θ : Type*} {K : ℕ} {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β ε : ℝ} (hβ : 0 < β) {ρ : Θ → Matrix m m 𝕜}
    (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ) :
    (relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹)).toReal ≤
      ((gibbsDensity H β⁻¹).vonNeumannEntropy -
        truncatedEntropy K (gibbsDensity H β⁻¹)) + β * ε := by
  obtain ⟨θG, hθG⟩ := hgibbs
  refine toReal_relativeEntropy_gibbsDensity_le_of_approxMin hH hβ hρ hopt ?_
  rw [← hθG]
  exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG

/-- Triangle-inequality relative-entropy bound under `⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`:
if `S(ρ θ₀) - S_K(ρ θ₀) ≤ δ_out` and `S(ρ_G) - S_K(ρ_G) ≤ δ_G`, splitting
`|F(ρ θ₀) - F(ρ_G)| ≤ |F(ρ θ₀) - F_K(ρ θ₀)| + |F_K(ρ θ₀) - F(ρ_G)|` yields
`S(ρ θ₀ ‖ ρ_G) ≤ δ_out + δ_G + β * ε`. -/
theorem toReal_relativeEntropy_gibbsDensity_le_add_of_approxMin {Θ : Type*} {K : ℕ}
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε δ_out δ_G : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹))
    (hδ_out : (ρ θ₀).vonNeumannEntropy - truncatedEntropy K (ρ θ₀) ≤ δ_out)
    (hδ_G : (gibbsDensity H β⁻¹).vonNeumannEntropy -
      truncatedEntropy K (gibbsDensity H β⁻¹) ≤ δ_G) :
    (relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹)).toReal ≤ δ_out + δ_G + β * ε := by
  rw [toReal_relativeEntropy_gibbsDensity_eq_mul_abs hH hβ (hρ θ₀)]
  have htri : |freeEnergy H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹)| ≤
      |freeEnergy H β (ρ θ₀) - truncatedFreeEnergy K H β (ρ θ₀)| +
        |truncatedFreeEnergy K H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹)| :=
    abs_sub_le _ _ _
  have h1 : β * |freeEnergy H β (ρ θ₀) - truncatedFreeEnergy K H β (ρ θ₀)| ≤ δ_out := by
    rw [abs_sub_comm, IsDensityMatrix.abs_truncatedFreeEnergy_sub_freeEnergy_eq (hρ θ₀) K H hβ,
      ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    exact hδ_out
  have hsand := truncatedFreeEnergy_bounds_of_approxMin hH hβ hρ hopt hexpr hδ_G
  have h2 : β * |truncatedFreeEnergy K H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹)| ≤
      δ_G + β * ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr hsand.1)]
    have hsub : truncatedFreeEnergy K H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹) ≤
        β⁻¹ * δ_G + ε := by linarith [hsand.2]
    calc
      β * (truncatedFreeEnergy K H β (ρ θ₀) - freeEnergy H β (gibbsDensity H β⁻¹))
          ≤ β * (β⁻¹ * δ_G + ε) := mul_le_mul_of_nonneg_left hsub hβ.le
      _ = δ_G + β * ε := by field_simp [hβ.ne']
  have hmul := mul_le_mul_of_nonneg_left htri hβ.le
  linarith

/-- Triangle-inequality relative-entropy bound when `gibbsDensity H β⁻¹ ∈ Set.range ρ`. -/
theorem toReal_relativeEntropy_gibbsDensity_le_add {Θ : Type*} {K : ℕ} {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) {β ε δ_out δ_G : ℝ} (hβ : 0 < β) {ρ : Θ → Matrix m m 𝕜}
    (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ)
    (hδ_out : (ρ θ₀).vonNeumannEntropy - truncatedEntropy K (ρ θ₀) ≤ δ_out)
    (hδ_G : (gibbsDensity H β⁻¹).vonNeumannEntropy -
      truncatedEntropy K (gibbsDensity H β⁻¹) ≤ δ_G) :
    (relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹)).toReal ≤ δ_out + δ_G + β * ε := by
  obtain ⟨θG, hθG⟩ := hgibbs
  refine toReal_relativeEntropy_gibbsDensity_le_add_of_approxMin hH hβ hρ hopt ?_ hδ_out hδ_G
  rw [← hθG]
  exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG

end LossBounds

/-! ### Section 4: Repaired Fidelity Guarantee, Full-Rank Specialization & Non-Vacuity -/

section RepairedFidelityGuarantee

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Because `gibbsDensity H t` is strictly positive definite on a nonempty index type `m`, its
matrix rank equals the full Hilbert-space dimension `Fintype.card m`. -/
theorem rank_gibbsDensity [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) (t : ℝ) :
    (gibbsDensity H t).rank = Fintype.card m := by
  have hpd := hH.posDef_gibbsDensity t
  rw [IsHermitian.rank_eq_card_eigenvalues_ne_zero hpd.isHermitian,
    Finset.filter_true_of_mem fun i _ ↦ (hpd.eigenvalues_pos i).ne', Finset.card_univ]

/-- Repaired two-term fidelity lower bound under variational expressiveness
`⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`: combining the output-state rank `(ρ θ₀).rank` and the
Gibbs-state rank `Fintype.card m` yields
`1 - √(2 * (β * ε + ((rank (ρ θ₀) + card m) / (K + 1)) * (1 - Δ) ^ (K + 1))) ≤ F(ρ θ₀, ρ_G)`. -/
theorem fidelity_gibbsDensity_ge_of_approxMin {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹))
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    1 - Real.sqrt (2 * (β * ε +
      (((ρ θ₀).rank + Fintype.card m : ℝ) / (K + 1 : ℝ)) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  have : Nonempty m := (hρ θ₀).nonempty
  have hρG : (gibbsDensity H β⁻¹).IsDensityMatrix := hH.isDensityMatrix_gibbsDensity β⁻¹
  have hδ_out :=
    IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le (hρ θ₀) hK hΔ₀ hΔ₁ hΔ_cond
  have hδ_G :=
    IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le hρG hK hΔ₀ hΔ₁ hΔ_cond
  rw [rank_gibbsDensity hH β⁻¹] at hδ_G
  have hrel_toReal :=
    toReal_relativeEntropy_gibbsDensity_le_add_of_approxMin hH hβ hρ hopt hexpr hδ_out hδ_G
  have hrel_eq := relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ (hρ θ₀)
  have hrel_le : relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹) ≤
      ((β * ε + (((ρ θ₀).rank + Fintype.card m : ℝ) / (K + 1 : ℝ)) *
        (1 - Δ) ^ (K + 1) : ℝ) : EReal) := by
    rw [hrel_eq] at hrel_toReal ⊢
    rw [EReal.toReal_coe] at hrel_toReal
    rw [EReal.coe_le_coe_iff]
    linarith [show ((ρ θ₀).rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1) +
        (Fintype.card m : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1) =
        (((ρ θ₀).rank + Fintype.card m : ℝ) / (K + 1 : ℝ)) * (1 - Δ) ^ (K + 1) by ring]
  exact fidelity_ge_of_relativeEntropy_le (hρ θ₀) hρG hrel_le

/-- Repaired two-term fidelity lower bound when `gibbsDensity H β⁻¹ ∈ Set.range ρ`. -/
theorem fidelity_gibbsDensity_ge_of_mem_range {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ)
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    1 - Real.sqrt (2 * (β * ε +
      (((ρ θ₀).rank + Fintype.card m : ℝ) / (K + 1 : ℝ)) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  obtain ⟨θG, hθG⟩ := hgibbs
  refine fidelity_gibbsDensity_ge_of_approxMin hK hH hβ hρ hopt ?_ hΔ₀ hΔ₁ hΔ_cond
  rw [← hθG]
  exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG

/-- Sharpened dimension-only fidelity lower bound under `⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`:
using `F(ρ θ₀) ≤ F_K(ρ θ₀)` directly avoids incurring the output-state truncation error, yielding
`1 - √(2 * (β * ε + (card m / (K + 1)) * (1 - Δ) ^ (K + 1))) ≤ F(ρ θ₀, ρ_G)`. -/
theorem fidelity_gibbsDensity_ge_card_of_approxMin {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹))
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    1 - Real.sqrt (2 * (β * ε +
      (Fintype.card m : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  have : Nonempty m := (hρ θ₀).nonempty
  have hρG : (gibbsDensity H β⁻¹).IsDensityMatrix := hH.isDensityMatrix_gibbsDensity β⁻¹
  have hδ_G :=
    IsDensityMatrix.vonNeumannEntropy_sub_truncatedEntropy_le hρG hK hΔ₀ hΔ₁ hΔ_cond
  rw [rank_gibbsDensity hH β⁻¹] at hδ_G
  have hrel_toReal := toReal_relativeEntropy_gibbsDensity_le_of_approxMin hH hβ hρ hopt hexpr
  have hrel_eq := relativeEntropy_gibbsDensity_eq_freeEnergy_sub hH hβ (hρ θ₀)
  have hrel_le : relativeEntropy (ρ θ₀) (gibbsDensity H β⁻¹) ≤
      ((β * ε + (Fintype.card m : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1) : ℝ) : EReal) := by
    rw [hrel_eq] at hrel_toReal ⊢
    rw [EReal.toReal_coe] at hrel_toReal
    rw [EReal.coe_le_coe_iff]
    linarith
  exact fidelity_ge_of_relativeEntropy_le (hρ θ₀) hρG hrel_le

/-- Sharpened dimension-only fidelity lower bound when `gibbsDensity H β⁻¹ ∈ Set.range ρ`. -/
theorem fidelity_gibbsDensity_ge_card_of_mem_range {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ)
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ)) :
    1 - Real.sqrt (2 * (β * ε +
      (Fintype.card m : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  obtain ⟨θG, hθG⟩ := hgibbs
  refine fidelity_gibbsDensity_ge_card_of_approxMin hK hH hβ hρ hopt ?_ hΔ₀ hΔ₁ hΔ_cond
  rw [← hθG]
  exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG

/-- Full-rank specialization under `⨅ θ, F_K(ρ θ) ≤ F_K(gibbsDensity H β⁻¹)`: when the output
state `ρ θ₀` has full rank `(ρ θ₀).rank = Fintype.card m`, the literal `2 * (ρ θ₀).rank` fidelity
bound holds verbatim. -/
theorem fidelity_gibbsDensity_ge_two_mul_rank_of_approxMin {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hexpr : (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) ≤
      truncatedFreeEnergy K H β (gibbsDensity H β⁻¹))
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ))
    (hr : (ρ θ₀).rank = Fintype.card m) :
    1 - Real.sqrt (2 * (β * ε +
      (2 * (ρ θ₀).rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  have h := fidelity_gibbsDensity_ge_of_approxMin hK hH hβ hρ hopt hexpr hΔ₀ hΔ₁ hΔ_cond
  rw [← hr] at h
  refine le_trans (le_of_eq ?_) h
  congr 3
  ring

/-- Full-rank specialization when `gibbsDensity H β⁻¹ ∈ Set.range ρ`: if
`(ρ θ₀).rank = Fintype.card m`, the literal `2 * (ρ θ₀).rank` fidelity bound holds verbatim. -/
theorem fidelity_gibbsDensity_ge_two_mul_rank_of_mem_range {Θ : Type*} {K : ℕ} (hK : 1 ≤ K)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {β ε Δ : ℝ} (hβ : 0 < β)
    {ρ : Θ → Matrix m m 𝕜} (hρ : ∀ θ, (ρ θ).IsDensityMatrix) {θ₀ : Θ}
    (hopt : truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε)
    (hgibbs : gibbsDensity H β⁻¹ ∈ Set.range ρ)
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < Real.exp (-1))
    (hΔ_cond : -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ))
    (hr : (ρ θ₀).rank = Fintype.card m) :
    1 - Real.sqrt (2 * (β * ε +
      (2 * (ρ θ₀).rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1))) ≤
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  obtain ⟨θG, hθG⟩ := hgibbs
  refine fidelity_gibbsDensity_ge_two_mul_rank_of_approxMin hK hH hβ hρ hopt ?_ hΔ₀ hΔ₁ hΔ_cond hr
  rw [← hθG]
  exact ciInf_le (bddBelow_range_truncatedFreeEnergy K H β hρ) θG

/-- Joint non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℂ`: for the non-scalar Hermitian qubit
Hamiltonian `H = diag(0, 1)` at truncation order `K = 10`, inverse temperature `β = 1`,
optimization tolerance `ε = 1 / 100`, and threshold `Δ = 1 / 100`, all hypotheses of the repaired
fidelity theorem hold simultaneously over the full qubit density-matrix manifold, and the resulting
fidelity lower bound is strictly positive. -/
theorem exists_theorem1_nontrivial_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (Θ : Type) (_ : Nonempty Θ)
      (ρ : Θ → Matrix (Fin 2) (Fin 2) ℂ) (θ₀ : Θ) (K : ℕ) (β ε Δ : ℝ),
      1 ≤ K ∧ 0 < ε ∧ 0 < β ∧ H.IsHermitian ∧ H 0 0 ≠ H 1 1 ∧
      (∀ θ, (ρ θ).IsDensityMatrix) ∧
      gibbsDensity H β⁻¹ ∈ Set.range ρ ∧
      truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε ∧
      0 < Δ ∧ Δ < Real.exp (-1) ∧
      -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ) ∧
      0 < 1 - Real.sqrt (2 * (β * ε +
        (((ρ θ₀).rank + Fintype.card (Fin 2) : ℝ) / (K + 1 : ℝ)) * (1 - Δ) ^ (K + 1))) ∧
      1 - Real.sqrt (2 * (β * ε +
        (((ρ θ₀).rank + Fintype.card (Fin 2) : ℝ) / (K + 1 : ℝ)) * (1 - Δ) ^ (K + 1))) ≤
        rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_ns : H 0 0 ≠ H 1 1 := by simp [H]
  let Θ : Type := {ω : Matrix (Fin 2) (Fin 2) ℂ // ω.IsDensityMatrix}
  let ρ : Θ → Matrix (Fin 2) (Fin 2) ℂ := Subtype.val
  have hρ : ∀ θ : Θ, (ρ θ).IsDensityMatrix := fun θ ↦ θ.2
  let θG : Θ := ⟨gibbsDensity H (1 : ℝ)⁻¹, hH.isDensityMatrix_gibbsDensity (1 : ℝ)⁻¹⟩
  have hΘ_ne : Nonempty Θ := ⟨θG⟩
  have hlt : (⨅ θ : Θ, truncatedFreeEnergy 10 H 1 (ρ θ)) <
      (⨅ θ : Θ, truncatedFreeEnergy 10 H 1 (ρ θ)) + (1 / 100 : ℝ) := by linarith
  obtain ⟨θ₀, hθ₀⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨Δ, hΔ₀, hΔ₁, hΔ_cond⟩ := exists_delta_of_truncOrder_ten
  have hrank_le : (ρ θ₀).rank ≤ 2 := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (ρ θ₀)
  have hΔ_lt_one : Δ < 1 := hΔ₁.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpow_le : (1 - Δ) ^ (10 + 1) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hΔ_lt_one.le) (by linarith)
  have harg_lt_one :
      2 * ((1 : ℝ) * (1 / 100) +
        (((ρ θ₀).rank + Fintype.card (Fin 2) : ℝ) / (10 + 1 : ℝ)) *
          (1 - Δ) ^ (10 + 1)) < 1 := by
    have hr_cast : ((ρ θ₀).rank : ℝ) ≤ 2 := by exact_mod_cast hrank_le
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    have hterm : (((ρ θ₀).rank + 2 : ℝ) / (10 + 1 : ℝ)) * (1 - Δ) ^ (10 + 1) ≤ 4 / 11 := by
      calc
        (((ρ θ₀).rank + 2 : ℝ) / (10 + 1 : ℝ)) * (1 - Δ) ^ (10 + 1)
            ≤ ((2 + 2 : ℝ) / 11) * 1 := by
              refine mul_le_mul (by linarith) hpow_le
                (pow_nonneg (sub_nonneg.mpr hΔ_lt_one.le) _) (by norm_num)
        _ = 4 / 11 := by norm_num
    linarith
  have hpos_bound :
      0 < 1 - Real.sqrt (2 * ((1 : ℝ) * (1 / 100) +
        (((ρ θ₀).rank + Fintype.card (Fin 2) : ℝ) / (10 + 1 : ℝ)) *
          (1 - Δ) ^ (10 + 1))) := by
    have hsqrt_lt : Real.sqrt (2 * ((1 : ℝ) * (1 / 100) +
        (((ρ θ₀).rank + Fintype.card (Fin 2) : ℝ) / (10 + 1 : ℝ)) *
          (1 - Δ) ^ (10 + 1))) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using harg_lt_one)
    linarith
  have hfid := fidelity_gibbsDensity_ge_of_mem_range (K := 10) (by decide) hH
    (by norm_num : (0 : ℝ) < 1) hρ hθ₀.le ⟨θG, rfl⟩ hΔ₀ hΔ₁ hΔ_cond
  exact ⟨H, Θ, hΘ_ne, ρ, θ₀, 10, 1, 1 / 100, Δ, by decide, by norm_num, by norm_num,
    hH, hH_ns, hρ, ⟨θG, rfl⟩, hθ₀.le, hΔ₀, hΔ₁, hΔ_cond, hpos_bound, hfid⟩

end RepairedFidelityGuarantee

/-! ### Section 5: Genuine-Carrier Counterexample to the Unamended `2r` Formula -/

section Counterexample

private def negTruncScalar10 (x : ℝ) : ℝ :=
  -x * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - x) ^ k / (k : ℝ)

private lemma sum_Icc_one_ten_eq_range (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10, g k = ∑ n ∈ Finset.range 10, g (n + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, add_comm 10 1,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm 1 n]

private lemma convexOn_negTruncScalar10 :
    ConvexOn ℝ (Set.Icc 0 1) negTruncScalar10 := by
  let f' : ℝ → ℝ :=
    fun x ↦ 1 - (1 - x) ^ 10 - ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - x) ^ k / (k : ℝ)
  let f'' : ℝ → ℝ :=
    fun x ↦ 10 * (1 - x) ^ 9 + ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - x) ^ (k - 1)
  have hcont : ContinuousOn negTruncScalar10 (Set.Icc 0 1) := by
    unfold negTruncScalar10
    fun_prop
  have hsum : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - y) ^ k / (k : ℝ))
      (∑ k ∈ Finset.Icc (1 : ℕ) 10, -(1 - x) ^ (k - 1)) x := fun x ↦ by
    have h1mx := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert ((h1mx.fun_pow k).div_const (k : ℝ)) using 1
    field_simp [hk_ne]
    ring
  refine Matrix.convexOn_Icc_of_hasDerivAt2_nonneg (f' := f') (f'' := f'') hcont
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · unfold negTruncScalar10
    have hnx := (hasDerivAt_id' x).fun_neg
    convert hnx.fun_mul (hsum x) using 1
    dsimp only [f']
    rw [sum_Icc_one_ten_eq_range, sum_Icc_one_ten_eq_range]
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · dsimp only [f']
    have h1mx := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hpow10 := (hasDerivAt_const x (1 : ℝ)).fun_sub (h1mx.fun_pow 10)
    convert hpow10.fun_sub (hsum x) using 1
    dsimp only [f'']
    rw [Finset.sum_neg_distrib]
    ring
  · have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    refine add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx1 9)) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact pow_nonneg hx1 _

private lemma harmonic_ten_lt_three : ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 : ℝ) / (k : ℝ) < 3 := by
  rw [sum_Icc_one_ten_eq_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma neg_negTruncScalar10_le_three_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -negTruncScalar10 x ≤ 3 * x := by
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - x) ^ k / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpow : (1 - x) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg k)
  have hlt3 := hsum.trans harmonic_ten_lt_three.le
  have heq : -negTruncScalar10 x = x * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - x) ^ k / (k : ℝ) := by
    unfold negTruncScalar10; ring
  rw [heq]
  nlinarith [hx.1]

private lemma neg_negTruncScalar10_le_three_mul_one_sub {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -negTruncScalar10 p ≤ 3 * (1 - p) := by
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - p) ^ k / (k : ℝ) ≤
      (1 - p) * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : (1 - p) ^ k ≤ 1 - p := by
      calc
        (1 - p) ^ k = (1 - p) * (1 - p) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])) (sub_nonneg.mpr hp.2)
        _ = 1 - p := mul_one _
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg k)
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hle3 : (1 - p) * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 : ℝ) / (k : ℝ) ≤ 3 * (1 - p) := by
    nlinarith [harmonic_ten_lt_three]
  have heq : -negTruncScalar10 p = p * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - p) ^ k / (k : ℝ) := by
    unfold negTruncScalar10; ring
  rw [heq]
  have hprod : p * ∑ k ∈ Finset.Icc (1 : ℕ) 10, (1 - p) ^ k / (k : ℝ) ≤ p * (3 * (1 - p)) :=
    mul_le_mul_of_nonneg_left (hsum.trans hle3) hp.1
  nlinarith [hp.2]

private lemma truncatedEntropy_ten_le_six_mul_one_sub_diag_zero
    {ω : Matrix (Fin 20000) (Fin 20000) ℂ} (hω : ω.IsDensityMatrix) :
    truncatedEntropy 10 ω ≤ 6 * (1 - RCLike.re (ω 0 0)) := by
  have htr_cfc : RCLike.re (cfc negTruncScalar10 ω).trace = -truncatedEntropy 10 ω := by
    rw [hω.isHermitian.trace_cfc, map_sum,
      IsHermitian.truncatedEntropy_eq_sum_eigenvalues hω.isHermitian 10, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
    unfold negTruncScalar10
    ring
  have hpeierls := hω.isHermitian.sum_re_diag_le_re_trace_cfc convexOn_negTruncScalar10
    hω.spectrum_subset_Icc_zero_one
  rw [htr_cfc] at hpeierls
  have hsum_le : truncatedEntropy 10 ω ≤
      ∑ i : Fin 20000, -negTruncScalar10 (RCLike.re (ω i i)) := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hdiag_nn : ∀ i : Fin 20000, 0 ≤ RCLike.re (ω i i) := fun i ↦
    (RCLike.nonneg_iff.mp hω.posSemidef.diag_nonneg).1
  have hdiag_sum : ∑ i : Fin 20000, RCLike.re (ω i i) = 1 := by
    have htr := hω.re_trace
    rwa [Matrix.trace, map_sum] at htr
  have hdiag_mem : ∀ i : Fin 20000, RCLike.re (ω i i) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨hdiag_nn i, ?_⟩
    rw [← hdiag_sum]
    exact Finset.single_le_sum (fun j _ ↦ hdiag_nn j) (Finset.mem_univ i)
  have hsplit_f :
      ∑ i : Fin 20000, -negTruncScalar10 (RCLike.re (ω i i)) =
        -negTruncScalar10 (RCLike.re (ω 0 0)) +
          ∑ i ∈ Finset.univ.erase (0 : Fin 20000), -negTruncScalar10 (RCLike.re (ω i i)) :=
    (Finset.add_sum_erase Finset.univ (fun i : Fin 20000 ↦ -negTruncScalar10 (RCLike.re (ω i i)))
      (Finset.mem_univ 0)).symm
  have hsplit_tr :
      RCLike.re (ω 0 0) + ∑ i ∈ Finset.univ.erase (0 : Fin 20000), RCLike.re (ω i i) = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i : Fin 20000 ↦ RCLike.re (ω i i))
      (Finset.mem_univ 0), hdiag_sum]
  have herase_le :
      ∑ i ∈ Finset.univ.erase (0 : Fin 20000), -negTruncScalar10 (RCLike.re (ω i i)) ≤
        3 * (1 - RCLike.re (ω 0 0)) := by
    calc
      ∑ i ∈ Finset.univ.erase (0 : Fin 20000), -negTruncScalar10 (RCLike.re (ω i i))
          ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 20000), 3 * RCLike.re (ω i i) :=
            Finset.sum_le_sum fun i _ ↦ neg_negTruncScalar10_le_three_mul (hdiag_mem i)
      _ = 3 * ∑ i ∈ Finset.univ.erase (0 : Fin 20000), RCLike.re (ω i i) :=
            (Finset.mul_sum _ _ _).symm
      _ = 3 * (1 - RCLike.re (ω 0 0)) := by linarith
  have h0_le := neg_negTruncScalar10_le_three_mul_one_sub (hdiag_mem 0)
  linarith

/-- Genuine quantum-state counterexample on `Matrix (Fin 20000) (Fin 20000) ℂ`: for the diagonal
Hamiltonian `H = diag(0, 7, ..., 7)` at inverse temperature `β = 1`, truncation order `K = 10`,
optimization tolerance `ε = 1 / 100`, and full density-matrix ansatz `Θ` containing
`gibbsDensity H β⁻¹`, the rank-`1` ground-state projector `ρ θ₀ = diag(1, 0, ..., 0)` is the exact
global minimizer of `truncatedFreeEnergy K H β` over `Θ`, yet
`rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) < 1 / 3` while the unamended `2r` expression exceeds
`1 / 3`, refuting the unamended `2r` formula when `r = 1 < d`. -/
theorem exists_counterexample_unamended_theorem1_two_mul_rank :
    ∃ (H : Matrix (Fin 20000) (Fin 20000) ℂ) (Θ : Type) (_ : Nonempty Θ)
      (ρ : Θ → Matrix (Fin 20000) (Fin 20000) ℂ) (θ₀ : Θ) (K : ℕ) (β ε Δ : ℝ),
      1 ≤ K ∧ 0 < ε ∧ 0 < β ∧ H.IsHermitian ∧
      (∀ θ, (ρ θ).IsDensityMatrix) ∧
      gibbsDensity H β⁻¹ ∈ Set.range ρ ∧
      (∀ θ, truncatedFreeEnergy K H β (ρ θ₀) ≤ truncatedFreeEnergy K H β (ρ θ)) ∧
      truncatedFreeEnergy K H β (ρ θ₀) ≤ (⨅ θ, truncatedFreeEnergy K H β (ρ θ)) + ε ∧
      0 < Δ ∧ Δ < Real.exp (-1) ∧
      -Δ * Real.log Δ < (1 - Δ) ^ (K + 1) / (K + 1 : ℝ) ∧
      (ρ θ₀).rank = 1 ∧
      rootFidelity (ρ θ₀) (gibbsDensity H β⁻¹) <
        1 - Real.sqrt (2 * (β * ε +
          (2 * (ρ θ₀).rank : ℝ) / (K + 1 : ℝ) * (1 - Δ) ^ (K + 1))) := by
  let hDiag : Fin 20000 → ℝ := fun i ↦ if i = 0 then 0 else 7
  let H : Matrix (Fin 20000) (Fin 20000) ℂ := Matrix.diagonal fun i ↦ (hDiag i : ℂ)
  have hH : H.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [H, Matrix.diagonal]
    · simp [H, Matrix.diagonal, hij, Ne.symm hij]
  let p₀ : Fin 20000 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ₀ : Matrix (Fin 20000) (Fin 20000) ℂ := Matrix.diagonal fun i ↦ (p₀ i : ℂ)
  have hp₀_nn : ∀ i : Fin 20000, 0 ≤ p₀ i := fun i ↦ by
    by_cases hi : i = 0 <;> simp [p₀, hi]
  have hρ₀ : ρ₀.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨posSemidef_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
    · exact_mod_cast hp₀_nn i
    · rw [trace_diagonal, Fintype.sum_eq_single (0 : Fin 20000)]
      · simp [p₀]
      · intro i hi
        simp [p₀, hi]
  have hrank₀ : ρ₀.rank = 1 := by
    rw [Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun i : Fin 20000 ↦ ((p₀ i : ℂ) ≠ 0)) = {0} := by
      ext i
      by_cases hi : i = 0 <;> simp [p₀, hi]
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i : Fin 20000 ↦ ((p₀ i : ℂ) ≠ 0))
      (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))]
    rw [hfilt, Finset.card_singleton]
  let Θ : Type := {ω : Matrix (Fin 20000) (Fin 20000) ℂ // ω.IsDensityMatrix}
  let ρ : Θ → Matrix (Fin 20000) (Fin 20000) ℂ := Subtype.val
  let θ₀ : Θ := ⟨ρ₀, hρ₀⟩
  have hΘ_ne : Nonempty Θ := ⟨θ₀⟩
  have hρ : ∀ θ : Θ, (ρ θ).IsDensityMatrix := fun θ ↦ θ.2
  have hgibbs_mem : gibbsDensity H (1 : ℝ)⁻¹ ∈ Set.range ρ :=
    ⟨⟨gibbsDensity H (1 : ℝ)⁻¹, hH.isDensityMatrix_gibbsDensity (1 : ℝ)⁻¹⟩, rfl⟩
  have hF0 : truncatedFreeEnergy 10 H 1 ρ₀ = 0 := by
    have hHρ0 : H * ρ₀ = 0 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0 <;> simp [hDiag, p₀, hi]
      · simp [Matrix.diagonal, hij]
    have hSK0 : truncatedEntropy 10 ρ₀ = 0 := by
      rw [truncatedEntropy_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      have hterm0 : (ρ₀ - 1) ^ k * ρ₀ = 0 := by
        have hsub : ρ₀ - 1 = Matrix.diagonal fun i : Fin 20000 ↦ ((p₀ i - 1 : ℝ) : ℂ) := by
          dsimp only [ρ₀]
          rw [← diagonal_one, diagonal_sub]
          ext i j
          simp
        rw [hsub, diagonal_pow, diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = 0 <;> simp [p₀, hi, zero_pow hk0]
        · simp [Matrix.diagonal, hij]
      simp [hterm0]
    rw [truncatedFreeEnergy_apply, hHρ0, trace_zero, map_zero, hSK0]
    ring
  have hmin : ∀ θ : Θ, truncatedFreeEnergy 10 H 1 (ρ θ₀) ≤ truncatedFreeEnergy 10 H 1 (ρ θ) := by
    intro θ
    change truncatedFreeEnergy 10 H 1 ρ₀ ≤ truncatedFreeEnergy 10 H 1 θ.1
    rw [hF0, truncatedFreeEnergy_apply]
    have hω := θ.2
    have hsum_ω :
        RCLike.re (θ.1 0 0) + ∑ i ∈ Finset.univ.erase (0 : Fin 20000), RCLike.re (θ.1 i i) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun i : Fin 20000 ↦ RCLike.re (θ.1 i i))
        (Finset.mem_univ 0)]
      have htr := hω.re_trace
      rwa [Matrix.trace, map_sum] at htr
    have htrH : RCLike.re (H * θ.1).trace = 7 * (1 - RCLike.re (θ.1 0 0)) := by
      have htr1 : RCLike.re (H * θ.1).trace =
          ∑ i : Fin 20000, hDiag i * RCLike.re (θ.1 i i) := by
        rw [Matrix.trace, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [H, Matrix.diagonal_mul]
      rw [htr1, ← Finset.add_sum_erase Finset.univ
        (fun i : Fin 20000 ↦ hDiag i * RCLike.re (θ.1 i i)) (Finset.mem_univ 0)]
      have heraseH : ∑ i ∈ Finset.univ.erase (0 : Fin 20000), hDiag i * RCLike.re (θ.1 i i) =
          7 * ∑ i ∈ Finset.univ.erase (0 : Fin 20000), RCLike.re (θ.1 i i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [hDiag, hi0]
      have h0 : hDiag 0 * RCLike.re (θ.1 0 0) = 0 := by simp [hDiag]
      rw [h0, zero_add, heraseH]
      linarith
    have hSK := truncatedEntropy_ten_le_six_mul_one_sub_diag_zero hω
    have herase_nn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 20000), RCLike.re (θ.1 i i) :=
      Finset.sum_nonneg fun j _ ↦ (RCLike.nonneg_iff.mp hω.posSemidef.diag_nonneg).1
    linarith
  have hopt :
      truncatedFreeEnergy 10 H 1 (ρ θ₀) ≤
        (⨅ θ : Θ, truncatedFreeEnergy 10 H 1 (ρ θ)) + (1 / 100 : ℝ) := by
    rw [approxMin_iInf_iff 10 H 1 hρ θ₀ (1 / 100)]
    intro θ
    linarith [hmin θ]
  let Z : ℝ := 1 + 19999 * Real.exp (-7)
  have hZ_pos : 0 < Z := by positivity
  have hexpH : NormedSpace.exp (-(((1 : ℝ)⁻¹)⁻¹ • H)) =
      Matrix.diagonal fun i : Fin 20000 ↦ ((Real.exp (-hDiag i) : ℝ) : ℂ) := by
    have hneg : -(((1 : ℝ)⁻¹)⁻¹ • H) =
        Matrix.diagonal fun i : Fin 20000 ↦ ((-hDiag i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [H, Matrix.diagonal]
      · simp [H, Matrix.diagonal, hij]
    rw [hneg, Matrix.exp_diagonal]
    congr 1; funext i
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hZ_eq : RCLike.re (NormedSpace.exp (-(((1 : ℝ)⁻¹)⁻¹ • H))).trace = Z := by
    rw [hexpH, trace_diagonal, map_sum]
    have hre : ∑ i : Fin 20000, RCLike.re ((Real.exp (-hDiag i) : ℝ) : ℂ) =
        ∑ i : Fin 20000, Real.exp (-hDiag i) :=
      Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
    rw [hre, ← Finset.add_sum_erase Finset.univ (fun i : Fin 20000 ↦ Real.exp (-hDiag i))
      (Finset.mem_univ 0)]
    have h0 : Real.exp (-hDiag 0) = 1 := by simp [hDiag]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin 20000), Real.exp (-hDiag i) =
        19999 * Real.exp (-7) := by
      have hcongr : ∑ i ∈ Finset.univ.erase (0 : Fin 20000), Real.exp (-hDiag i) =
          ∑ _i ∈ Finset.univ.erase (0 : Fin 20000), Real.exp (-7) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hDiag, (Finset.mem_erase.mp hi).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [h0, herase]
  have hgibbs_diag : gibbsDensity H (1 : ℝ)⁻¹ =
      Matrix.diagonal fun i : Fin 20000 ↦ ((Real.exp (-hDiag i) / Z : ℝ) : ℂ) := by
    rw [gibbsDensity_def, hZ_eq, hexpH]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, Complex.real_smul, div_eq_inv_mul]
    · simp [Matrix.diagonal, hij]
  have hfid_eq : rootFidelity (ρ θ₀) (gibbsDensity H (1 : ℝ)⁻¹) = Real.sqrt (1 / Z) := by
    change rootFidelity ρ₀ (gibbsDensity H (1 : ℝ)⁻¹) = Real.sqrt (1 / Z)
    rw [hgibbs_diag]
    refine (Matrix.rootFidelity_diagonal (𝕜 := ℂ) hp₀_nn
      (fun i ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le)).trans ?_
    rw [Fintype.sum_eq_single (0 : Fin 20000)]
    · simp [p₀, hDiag]
    · intro i hi
      simp [p₀, hi]
  have hZ_gt_nine : 9 < Z := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp7 : Real.exp 7 < 2187 := by
      have hpow : (Real.exp 1) ^ 7 < (3 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      have heq7 : (Real.exp 1) ^ 7 = Real.exp 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (3 : ℝ) ^ 7 = 2187 by norm_num]
    have hexp_neg7 : (2187 : ℝ)⁻¹ < Real.exp (-7) := by
      rw [Real.exp_neg]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 7)).mpr hexp7
    dsimp only [Z]
    linarith
  have hfid_lt_third : rootFidelity (ρ θ₀) (gibbsDensity H (1 : ℝ)⁻¹) < 1 / 3 := by
    rw [hfid_eq]
    have hdiv : 1 / Z < (1 / 3 : ℝ) ^ 2 := by
      have h9 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
      rw [h9]
      exact one_div_lt_one_div_of_lt (by norm_num) hZ_gt_nine
    exact (Real.sqrt_lt' (by norm_num)).mpr hdiv
  obtain ⟨Δ, hΔ₀, hΔ₁, hΔ_cond⟩ := exists_delta_of_truncOrder_ten
  have hΔ_lt_one : Δ < 1 := hΔ₁.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpow_le : (1 - Δ) ^ (10 + 1) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hΔ_lt_one.le) (by linarith)
  have hrhs_gt_third :
      (1 / 3 : ℝ) < 1 - Real.sqrt (2 * ((1 : ℝ) * (1 / 100) +
        (2 * ((ρ θ₀).rank : ℝ)) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1))) := by
    change (1 / 3 : ℝ) < 1 - Real.sqrt (2 * ((1 : ℝ) * (1 / 100) +
      (2 * (ρ₀.rank : ℝ)) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1)))
    rw [hrank₀, Nat.cast_one]
    have harg_lt : 2 * ((1 : ℝ) * (1 / 100) + (2 * 1) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1)) <
        (2 / 3 : ℝ) ^ 2 := by
      have hterm : (2 * 1 : ℝ) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1) ≤ 2 / 11 := by
        calc
          (2 * 1 : ℝ) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1)
              ≤ (2 / 11 : ℝ) * 1 := by
                refine mul_le_mul (by norm_num) hpow_le
                  (pow_nonneg (sub_nonneg.mpr hΔ_lt_one.le) _) (by norm_num)
          _ = 2 / 11 := by norm_num
      linarith [show ((2 / 3 : ℝ) ^ 2) = 4 / 9 by norm_num]
    have hsqrt_lt :
        Real.sqrt (2 * ((1 : ℝ) * (1 / 100) + (2 * 1) / (10 + 1 : ℝ) * (1 - Δ) ^ (10 + 1))) <
          2 / 3 :=
      (Real.sqrt_lt' (by norm_num)).mpr harg_lt
    linarith
  exact ⟨H, Θ, hΘ_ne, ρ, θ₀, 10, 1, 1 / 100, Δ, by decide, by norm_num, by norm_num,
    hH, hρ, hgibbs_mem, hmin, hopt, hΔ₀, hΔ₁, hΔ_cond, hrank₀,
    hfid_lt_third.trans hrhs_gt_third⟩

end Counterexample

end Papers.arxiv_2005_08797
